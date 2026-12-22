/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.BidualExposedFactor
public import PaperLib.Analysis.JordanBanach.SpinCliffordEmbed

import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce

/-!
# Peirce Calculus, Maximal Minimal Projections, and Type $I_1$ / $I_2$ Factor Representations

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), Chapters 5–6,
this module establishes the Peirce-decomposition and symmetry-exchange toolkit for Type I
JBW-factors `FactorCompress A z hz`, constructs a maximal pairwise orthogonal strongly connected
family of minimal projections summing to `1`, and constructs separating $C^*$-representations in
the rank-1 (Type $I_1$) and rank-2 (Type $I_2$, spin factor) cases.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §5.2–5.3 and §6.1–6.2.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open JBAlgebra.OrderStateCone PaperLib.JBAlgebra.BidualJBW PaperLib.JBAlgebra.BidualExposedFactor
open scoped JordanAlgHom InnerProductSpace JBAlgebra.SpinCliffordEmbed

namespace PaperLib.JBAlgebra.TypeIFactorPeirce

/-! ### 1. General Peirce Decomposition and Symmetry Automorphisms -/

section PeirceAndSymmetries

variable {M : Type*} [JBAlgebra M]

theorem quadOp_one_apply (x : M) : CommJordan.quadOp ℝ x 1 = x * x := by
  rw [CommJordan.quadOp_apply, mul_one, mul_one, two_smul]; abel

theorem quadOp_proj_eq_peirceProjOne {p : M} (hp : p * p = p) (x : M) :
    CommJordan.quadOp ℝ p x = CommJordan.peirceProjOne ℝ p x := by
  rw [CommJordan.quadOp_apply, hp, CommJordan.peirceProjOne_apply]

theorem peirceProjZero_eq_quadOp_one_sub {p : M} (hp : p * p = p) (x : M) :
    CommJordan.peirceProjZero ℝ p x = CommJordan.quadOp ℝ (1 - p) x := by
  have h1p : (1 - p) * (1 - p) = 1 - p := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp]; abel
  rw [CommJordan.quadOp_apply, h1p, CommJordan.peirceProjZero_apply, sub_mul, sub_mul, one_mul,
    one_mul, mul_sub]
  module

theorem mul_peirceProjOne {p : M} (hp : p * p = p) (x : M) :
    p * CommJordan.peirceProjOne ℝ p x = CommJordan.peirceProjOne ℝ p x :=
  (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.peirceProjOne_mem_peirceOne ℝ hp x)

theorem mul_peirceProjHalf {p : M} (hp : p * p = p) (x : M) :
    p * CommJordan.peirceProjHalf ℝ p x = (1 / 2 : ℝ) • CommJordan.peirceProjHalf ℝ p x := by
  have h := (CommJordan.mem_peirceHalf_iff ℝ).mp (CommJordan.peirceProjHalf_mem_peirceHalf ℝ hp x)
  simpa [one_div] using h

theorem mul_peirceProjZero {p : M} (hp : p * p = p) (x : M) :
    p * CommJordan.peirceProjZero ℝ p x = 0 :=
  (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.peirceProjZero_mem_peirceZero ℝ hp x)

theorem mul_eq_zero_of_orthog_proj_mem {p q : M} (hq : q * q = q) (hpq : p * q = 0)
    {x : M} (hx : q * x = x) : p * x = 0 := by
  have hq_mem : x ∈ CommJordan.peirceOne ℝ q := (CommJordan.mem_peirceOne_iff ℝ).mpr hx
  have hp_mem : p ∈ CommJordan.peirceZero ℝ q :=
    (CommJordan.mem_peirceZero_iff ℝ).mpr (by rwa [mul_comm])
  rw [mul_comm]
  exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hq hq_mem hp_mem

theorem quadOp_orthog_proj {p q : M} (hp : p * p = p) (hq : q * q = q) (hpq : p * q = 0)
    (x : M) : CommJordan.quadOp ℝ p (CommJordan.quadOp ℝ q x) = 0 := by
  have hqx : q * CommJordan.quadOp ℝ q x = CommJordan.quadOp ℝ q x := by
    rw [quadOp_proj_eq_peirceProjOne hq]; exact mul_peirceProjOne hq x
  have h0 : p * CommJordan.quadOp ℝ q x = 0 := mul_eq_zero_of_orthog_proj_mem hq hpq hqx
  rw [CommJordan.quadOp_apply, hp, h0, mul_zero, smul_zero, sub_zero]

/-- Orthogonal projections operator-commute: `p * (q * x) = q * (p * x)`. -/
theorem mul_mul_comm_of_orthog_proj {p q : M} (hp : p * p = p) (hpq : p * q = 0) (x : M) :
    p * (q * x) = q * (p * x) := by
  have hq0 : q ∈ CommJordan.peirceZero ℝ p := (CommJordan.mem_peirceZero_iff ℝ).mpr hpq
  set x₁ := CommJordan.peirceProjOne ℝ p x
  set xh := CommJordan.peirceProjHalf ℝ p x
  set x₀ := CommJordan.peirceProjZero ℝ p x
  have hx : x = x₁ + xh + x₀ :=
    CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p x
  have hx₁ : x₁ ∈ CommJordan.peirceOne ℝ p := CommJordan.peirceProjOne_mem_peirceOne ℝ hp x
  have hxh : xh ∈ CommJordan.peirceHalf ℝ p := CommJordan.peirceProjHalf_mem_peirceHalf ℝ hp x
  have hx₀ : x₀ ∈ CommJordan.peirceZero ℝ p := CommJordan.peirceProjZero_mem_peirceZero ℝ hp x
  have h1 : q * x₁ = 0 := by
    rw [mul_comm]; exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hp hx₁ hq0
  have hh : p * (q * xh) = (1 / 2 : ℝ) • (q * xh) := by
    have hmem := CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hp hxh hq0
    rw [mul_comm xh q] at hmem
    simpa [one_div] using (CommJordan.mem_peirceHalf_iff ℝ).mp hmem
  have h0 : p * (q * x₀) = 0 :=
    (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hp hq0 hx₀)
  have hpx₁ : p * x₁ = x₁ := (CommJordan.mem_peirceOne_iff ℝ).mp hx₁
  have hpxh : p * xh = (1 / 2 : ℝ) • xh := by
    simpa [one_div] using (CommJordan.mem_peirceHalf_iff ℝ).mp hxh
  have hpx₀ : p * x₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hx₀
  have hqx : q * x = q * xh + q * x₀ := by rw [hx, mul_add, mul_add, h1, zero_add]
  have hL : p * (q * x) = (1 / 2 : ℝ) • (q * xh) := by rw [hqx, mul_add, hh, h0, add_zero]
  have hpx : p * x = x₁ + (1 / 2 : ℝ) • xh := by
    rw [hx, mul_add, mul_add, hpx₁, hpxh, hpx₀, add_zero]
  have hR : q * (p * x) = (1 / 2 : ℝ) • (q * xh) := by
    rw [hpx, mul_add, h1, zero_add, mul_smul_comm]
  rw [hL, hR]

/-- A projection `p` is central if and only if its Peirce `1/2`-projection vanishes. -/
theorem isCentral_iff_peirceProjHalf_eq_zero {p : M} (hp : p * p = p) :
    (∀ x y : M, p * (x * y) = (p * x) * y) ↔ ∀ x : M, CommJordan.peirceProjHalf ℝ p x = 0 := by
  constructor
  · intro hcent x
    set w := CommJordan.peirceProjHalf ℝ p x
    have hw : p * w = (1 / 2 : ℝ) • w := mul_peirceProjHalf hp x
    have h1 : p * (p * w) = (p * p) * w := hcent p w
    rw [hp, hw, mul_smul_comm, hw, smul_smul] at h1
    have h2 : ((1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ)) • w = 0 := by
      rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · intro hhalf x y
    have hx : x = CommJordan.peirceProjOne ℝ p x + CommJordan.peirceProjZero ℝ p x := by
      have := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p x
      rw [hhalf x, add_zero] at this; exact this
    have hy : y = CommJordan.peirceProjOne ℝ p y + CommJordan.peirceProjZero ℝ p y := by
      have := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p y
      rw [hhalf y, add_zero] at this; exact this
    set x₁ := CommJordan.peirceProjOne ℝ p x
    set x₀ := CommJordan.peirceProjZero ℝ p x
    set y₁ := CommJordan.peirceProjOne ℝ p y
    set y₀ := CommJordan.peirceProjZero ℝ p y
    have hx₁ : x₁ ∈ CommJordan.peirceOne ℝ p := CommJordan.peirceProjOne_mem_peirceOne ℝ hp x
    have hx₀ : x₀ ∈ CommJordan.peirceZero ℝ p := CommJordan.peirceProjZero_mem_peirceZero ℝ hp x
    have hy₁ : y₁ ∈ CommJordan.peirceOne ℝ p := CommJordan.peirceProjOne_mem_peirceOne ℝ hp y
    have hy₀ : y₀ ∈ CommJordan.peirceZero ℝ p := CommJordan.peirceProjZero_mem_peirceZero ℝ hp y
    have h10 : x₁ * y₀ = 0 :=
      CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hp hx₁ hy₀
    have h01 : x₀ * y₁ = 0 := by
      rw [mul_comm]
      exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hp hy₁ hx₀
    have h11 : p * (x₁ * y₁) = x₁ * y₁ :=
      (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.mul_mem_peirceOne ℝ hp hx₁ hy₁)
    have h00 : p * (x₀ * y₀) = 0 :=
      (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hp hx₀ hy₀)
    have hpx : p * x = x₁ := by
      rw [hx, mul_add, (CommJordan.mem_peirceOne_iff ℝ).mp hx₁,
        (CommJordan.mem_peirceZero_iff ℝ).mp hx₀, add_zero]
    rw [hpx]
    have hxy : x * y = x₁ * y₁ + x₀ * y₀ := by
      rw [hx, hy, add_mul, mul_add, mul_add, h10, add_zero, h01, zero_add]
    rw [hxy, mul_add, h11, h00, add_zero]
    conv_rhs => rw [hy, mul_add, h10, add_zero]

/-- For a symmetry `s` (`s * s = 1`), `quadOp ℝ s` is an involution. -/
theorem quadOp_symm_involutive {s : M} (hs : s * s = 1) (x : M) :
    CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ s x) = x := by
  have h := DFunLike.congr_fun (CommJordan.quadOp_mul_self ℝ s) x
  rw [hs, CommJordan.quadOp_one] at h
  exact h.symm

/-- For a symmetry `s` (`s * s = 1`), `quadOp ℝ s` preserves squares. -/
theorem quadOp_symm_mul_self {s : M} (hs : s * s = 1) (x : M) :
    CommJordan.quadOp ℝ s (x * x) = CommJordan.quadOp ℝ s x * CommJordan.quadOp ℝ s x := by
  have h1 : CommJordan.quadOp ℝ s 1 = 1 := by rw [quadOp_one_apply, hs]
  have h := CommJordan.quadOp_quadOp_apply ℝ s x 1
  rw [h1, quadOp_one_apply, quadOp_one_apply] at h
  exact h.symm

/-- For a symmetry `s` (`s * s = 1`), `quadOp ℝ s` preserves the Jordan product. -/
theorem quadOp_symm_mul {s : M} (hs : s * s = 1) (x y : M) :
    CommJordan.quadOp ℝ s (x * y) = CommJordan.quadOp ℝ s x * CommJordan.quadOp ℝ s y := by
  have hpol : ∀ u v : M, (2 : ℝ) • (u * v) = (u + v) * (u + v) - u * u - v * v := fun u v ↦ by
    rw [add_mul, mul_add, mul_add, mul_comm v u, two_smul]; abel
  have h2 : (2 : ℝ) • CommJordan.quadOp ℝ s (x * y) =
      (2 : ℝ) • (CommJordan.quadOp ℝ s x * CommJordan.quadOp ℝ s y) := by
    rw [← map_smul, hpol x y, map_sub, map_sub, quadOp_symm_mul_self hs,
      quadOp_symm_mul_self hs, quadOp_symm_mul_self hs, map_add, ← hpol]
  have hsub : (2 : ℝ) • (CommJordan.quadOp ℝ s (x * y) -
      CommJordan.quadOp ℝ s x * CommJordan.quadOp ℝ s y) = 0 := by
    rw [smul_sub, h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

/-- The unital Jordan automorphism `U_s` associated to a symmetry `s` (`s * s = 1`). -/
def symmHom {s : M} (hs : s * s = 1) : M →ⱼ[ℝ] M where
  toFun := CommJordan.quadOp ℝ s
  map_zero' := map_zero _
  map_one' := by rw [quadOp_one_apply, hs]
  map_add' := map_add _
  map_mul' := quadOp_symm_mul hs
  map_smul' := map_smul _

/-- Contraction bound `‖U_p x‖ ≤ ‖x‖` for any projection `p` in any JB-algebra. -/
theorem norm_quadOp_proj_le {p : M} (hp : p * p = p) (x : M) :
    ‖CommJordan.quadOp ℝ p x‖ ≤ ‖x‖ := by
  have h1p : IsPos (1 - p) := by
    refine ⟨1 - p, ?_⟩
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp]; abel
  have hqp : CommJordan.quadOp ℝ p 1 = p := by rw [quadOp_one_apply, hp]
  have hsub : IsPos (‖x‖ • (1 : M) - CommJordan.quadOp ℝ p x) := by
    have h1 := isPos_quadOp p (isPos_norm_smul_one_sub x)
    rw [map_sub, map_smul, hqp] at h1
    have h2 := isPos_add h1 (isPos_smul (norm_nonneg x) h1p)
    have heq : ‖x‖ • p - CommJordan.quadOp ℝ p x + ‖x‖ • (1 - p) =
        ‖x‖ • (1 : M) - CommJordan.quadOp ℝ p x := by
      rw [smul_sub]; abel
    rwa [heq] at h2
  have hadd : IsPos (‖x‖ • (1 : M) + CommJordan.quadOp ℝ p x) := by
    have h1 := isPos_quadOp p (isPos_norm_smul_one_add x)
    rw [map_add, map_smul, hqp] at h1
    have h2 := isPos_add h1 (isPos_smul (norm_nonneg x) h1p)
    have heq : ‖x‖ • p + CommJordan.quadOp ℝ p x + ‖x‖ • (1 - p) =
        ‖x‖ • (1 : M) + CommJordan.quadOp ℝ p x := by
      rw [smul_sub]; abel
    rwa [heq] at h2
  exact norm_le_of_isPos_sub_of_isPos_add (norm_nonneg x) hsub hadd

/-- Every symmetry automorphism `U_s` (`s * s = 1`) is an isometry. -/
theorem norm_quadOp_symm {s : M} (hs : s * s = 1) (x : M) :
    ‖CommJordan.quadOp ℝ s x‖ = ‖x‖ := by
  have hle : ∀ y : M, ‖CommJordan.quadOp ℝ s y‖ ≤ ‖y‖ := fun y ↦ by
    have h1 : CommJordan.quadOp ℝ s 1 = 1 := by rw [quadOp_one_apply, hs]
    have hsub := isPos_quadOp s (isPos_norm_smul_one_sub y)
    have hadd := isPos_quadOp s (isPos_norm_smul_one_add y)
    rw [map_sub, map_smul, h1] at hsub
    rw [map_add, map_smul, h1] at hadd
    exact norm_le_of_isPos_sub_of_isPos_add (norm_nonneg y) hsub hadd
  apply le_antisymm (hle x)
  calc
    ‖x‖ = ‖CommJordan.quadOp ℝ s (CommJordan.quadOp ℝ s x)‖ := by rw [quadOp_symm_involutive hs]
    _ ≤ ‖CommJordan.quadOp ℝ s x‖ := hle _

theorem norm_proj_eq_one {p : M} (hp : p * p = p) (hp0 : p ≠ 0) : ‖p‖ = 1 := by
  have hsq := JBAlgebra.norm_mul_self p
  rw [hp] at hsq
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  nlinarith

end PeirceAndSymmetries

/-! ### 2. Minimal Projections and Peirce-Half Exchange -/

section MinimalProjections

variable {M : Type*} [JBAlgebra M]

/-- A projection `e : M` is **minimal** if `e * e = e`, `e ≠ 0`, and `U_e(M) = ℝ • e`. -/
@[expose] def IsMinimalProj (e : M) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ y : M, ∃ r : ℝ, CommJordan.quadOp ℝ e y = r • e

/-- The unique scalar coefficient `φ_e(y)` with `U_e y = φ_e(y) • e`. -/
def minCoeff {e : M} (he : IsMinimalProj e) (y : M) : ℝ :=
  Classical.choose (he.2.2 y)

theorem quadOp_eq_minCoeff {e : M} (he : IsMinimalProj e) (y : M) :
    CommJordan.quadOp ℝ e y = minCoeff he y • e :=
  Classical.choose_spec (he.2.2 y)

theorem minCoeff_eq_of_quadOp {e : M} (he : IsMinimalProj e) {y : M} {r : ℝ}
    (h : CommJordan.quadOp ℝ e y = r • e) : minCoeff he y = r := by
  have hsub : (minCoeff he y - r) • e = 0 := by
    rw [sub_smul, ← quadOp_eq_minCoeff he y, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he.2.1)

theorem minCoeff_add {e : M} (he : IsMinimalProj e) (x y : M) :
    minCoeff he (x + y) = minCoeff he x + minCoeff he y :=
  minCoeff_eq_of_quadOp he (by
    rw [map_add, quadOp_eq_minCoeff he x, quadOp_eq_minCoeff he y, add_smul])

theorem minCoeff_smul {e : M} (he : IsMinimalProj e) (c : ℝ) (x : M) :
    minCoeff he (c • x) = c * minCoeff he x :=
  minCoeff_eq_of_quadOp he (by
    rw [map_smul, quadOp_eq_minCoeff he x, smul_smul])

theorem minCoeff_zero {e : M} (he : IsMinimalProj e) : minCoeff he 0 = 0 :=
  minCoeff_eq_of_quadOp he (by simp)

theorem minCoeff_one {e : M} (he : IsMinimalProj e) : minCoeff he 1 = 1 :=
  minCoeff_eq_of_quadOp he (by rw [quadOp_one_apply, he.1, one_smul])

theorem minCoeff_self {e : M} (he : IsMinimalProj e) : minCoeff he e = 1 :=
  minCoeff_eq_of_quadOp he (by
    rw [CommJordan.quadOp_apply, he.1, he.1, two_smul, one_smul]; abel)

theorem minCoeff_nonneg {e : M} (he : IsMinimalProj e) {y : M} (hy : IsPos y) :
    0 ≤ minCoeff he y := by
  by_contra hlt
  push Not at hlt
  have h1 : IsPos (minCoeff he y • e) := by
    rw [← quadOp_eq_minCoeff he y]; exact isPos_quadOp e hy
  have h2 : IsPos (-(minCoeff he y • e)) := by
    rw [← neg_smul]; exact isPos_smul (neg_nonneg.mpr hlt.le) ⟨e, he.1.symm⟩
  have h0 : minCoeff he y • e = 0 := isPos_antisymm h1 h2
  exact he.2.1 ((smul_eq_zero.mp h0).resolve_left hlt.ne)

theorem abs_minCoeff_le_norm {e : M} (he : IsMinimalProj e) (y : M) :
    |minCoeff he y| ≤ ‖y‖ := by
  have h1 := norm_quadOp_proj_le he.1 y
  rw [quadOp_eq_minCoeff he y, norm_smul, Real.norm_eq_abs, norm_proj_eq_one he.1 he.2.1,
    mul_one] at h1
  exact h1

theorem minCoeff_mul_self_proj {e : M} (he : IsMinimalProj e) (y : M) :
    minCoeff he (e * y) = minCoeff he y := by
  refine minCoeff_eq_of_quadOp he ?_
  have h1 : CommJordan.quadOp ℝ e (e * y) = e * CommJordan.quadOp ℝ e y := by
    rw [CommJordan.quadOp_apply, CommJordan.quadOp_apply, he.1, mul_sub, mul_smul_comm]
  rw [h1, quadOp_eq_minCoeff he y, mul_smul_comm, he.1]

/-- Minimal projections are preserved by symmetry automorphisms `U_s`. -/
theorem IsMinimalProj.of_symm {s e : M} (hs : s * s = 1) (he : IsMinimalProj e) :
    IsMinimalProj (CommJordan.quadOp ℝ s e) := by
  refine ⟨by rw [← quadOp_symm_mul_self hs, he.1], fun h0 ↦ he.2.1 ?_, fun y ↦ ?_⟩
  · have := congrArg (CommJordan.quadOp ℝ s) h0
    rwa [quadOp_symm_involutive hs, map_zero] at this
  · refine ⟨minCoeff he (CommJordan.quadOp ℝ s y), ?_⟩
    rw [CommJordan.quadOp_quadOp_apply, quadOp_eq_minCoeff he, map_smul]

/-- **Peirce-half splitting and minimal-projection generation**: if `f` is a minimal projection,
`q` is an orthogonal projection (`f * q = 0`), and `w ≠ 0` lies in `M_{1/2}(f) ∩ M_{1/2}(q)`,
then `w` normalizes to a partial symmetry `s` connecting `f` to a minimal projection `g ≤ q`. -/
theorem exists_minimal_proj_of_peirceHalf_ne_zero {f q w : M}
    (hf : IsMinimalProj f) (hq : q * q = q) (hfq : f * q = 0)
    (hw0 : w ≠ 0) (hfw : f * w = (1 / 2 : ℝ) • w) (hqw : q * w = (1 / 2 : ℝ) • w) :
    ∃ g s : M,
      IsMinimalProj g ∧ q * g = g ∧ f * g = 0 ∧
      f * s = (1 / 2 : ℝ) • s ∧ g * s = (1 / 2 : ℝ) • s ∧
      s * s = f + g ∧ w = ‖w‖ • s ∧
      CommJordan.quadOp ℝ s f = g ∧ CommJordan.quadOp ℝ s g = f := by
  have hfq_idem : (f + q) * (f + q) = f + q := by
    rw [add_mul, mul_add, mul_add, hf.1, hq, hfq, mul_comm q f, hfq, add_zero, zero_add]
  have hfq_w : (f + q) * w = w := by
    rw [add_mul, hfw, hqw, ← add_smul]; norm_num
  have hww_fq : (f + q) * (w * w) = w * w := by
    have hmem : w ∈ CommJordan.peirceOne ℝ (f + q) :=
      (CommJordan.mem_peirceOne_iff ℝ).mpr hfq_w
    exact (CommJordan.mem_peirceOne_iff ℝ).mp (CommJordan.mul_mem_peirceOne ℝ hfq_idem hmem hmem)
  have hww_f_split : w * w = CommJordan.quadOp ℝ f (w * w) + CommJordan.quadOp ℝ q (w * w) := by
    have hwf : w ∈ CommJordan.peirceHalf ℝ f :=
      (CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfw)
    have hmem := CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hf.1 hwf hwf
    obtain ⟨u₁, hu₁, u₀, hu₀, hsum⟩ := Submodule.mem_sup.mp hmem
    have hu₁' : f * u₁ = u₁ := (CommJordan.mem_peirceOne_iff ℝ).mp hu₁
    have hu₀' : f * u₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hu₀
    have hqf_u₁ : q * u₁ = 0 := mul_eq_zero_of_orthog_proj_mem hf.1 (by rwa [mul_comm]) hu₁'
    have hqu₀ : q * u₀ = u₀ := by
      have h1 : (f + q) * (u₁ + u₀) = u₁ + u₀ := by rw [hsum, hww_fq]
      rw [add_mul, mul_add, mul_add, hu₁', hu₀', hqf_u₁, add_zero, zero_add] at h1
      exact add_left_cancel h1
    have hUf : CommJordan.quadOp ℝ f (w * w) = u₁ := by
      rw [← hsum, map_add, CommJordan.quadOp_apply, hf.1, hu₁', hu₁',
        CommJordan.quadOp_apply, hf.1, hu₀', mul_zero, smul_zero, sub_self, add_zero, two_smul]
      abel
    have hUq : CommJordan.quadOp ℝ q (w * w) = u₀ := by
      rw [← hsum, map_add, CommJordan.quadOp_apply, hq, hqf_u₁, mul_zero, smul_zero, sub_self,
        zero_add, CommJordan.quadOp_apply, hq, hqu₀, hqu₀, two_smul]
      abel
    rw [hUf, hUq, hsum]
  set α : ℝ := minCoeff hf (w * w)
  set gRaw : M := CommJordan.quadOp ℝ q (w * w)
  have hww_eq : w * w = α • f + gRaw := by
    rw [hww_f_split, quadOp_eq_minCoeff hf (w * w)]
  have hq_gRaw : q * gRaw = gRaw := by
    dsimp only [gRaw]; rw [quadOp_proj_eq_peirceProjOne hq]; exact mul_peirceProjOne hq _
  have hf_gRaw : f * gRaw = 0 := mul_eq_zero_of_orthog_proj_mem hq hfq hq_gRaw
  have hgRaw_w : gRaw * w = (α / 2) • w := by
    have hj : (w * w) * (f * w) = (f * (w * w)) * w := by
      have := IsCommJordan.lmul_comm_rmul_rmul w f
      simpa only [mul_comm] using this
    rw [hww_eq, hfw, mul_smul_comm, add_mul, smul_mul_assoc, hfw, mul_add, mul_smul_comm,
      hf.1, hf_gRaw, add_zero, smul_mul_assoc, hfw] at hj
    have h2 : (1 / 2 : ℝ) • (gRaw * w) = (α / 4) • w := by
      rw [smul_add, smul_smul, smul_smul] at hj
      have hlin : (1 / 2 : ℝ) • (gRaw * w) = ((α * (1 / 2)) - (1 / 2 * (α * (1 / 2)))) • w := by
        rw [sub_smul]; linear_combination (norm := module) hj
      rw [hlin]; congr 1; ring
    have hmul := congrArg (fun x : M ↦ (2 : ℝ) • x) h2
    rw [smul_smul, smul_smul] at hmul
    have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2' : (2 : ℝ) * (α / 4) = α / 2 := by ring
    rw [h1, one_smul, h2'] at hmul
    exact hmul
  have hα_pos : 0 < α := by
    have hα_nonneg : 0 ≤ α := minCoeff_nonneg hf ⟨w, rfl⟩
    refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ hw0 ?_
    have hα0' : α = 0 := hα0.symm
    have hwww : (w * w) * w = 0 := by
      rw [hww_eq, add_mul, smul_mul_assoc, hfw, hgRaw_w, hα0', zero_smul, zero_div, zero_smul,
        add_zero]
    have hw4 : (w * w) * (w * w) = 0 := by
      have hj := IsCommJordan.lmul_comm_rmul_rmul w w
      rw [mul_comm w (w * w), hwww, mul_zero] at hj
      exact hj
    have hnorm4 : ‖w * w‖ ^ 2 = 0 := by
      rw [← JBAlgebra.norm_mul_self (w * w), hw4, norm_zero]
    have hnorm2 : ‖w‖ ^ 2 = 0 := by
      rw [← JBAlgebra.norm_mul_self w, sq_eq_zero_iff.mp hnorm4]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm2)
  let s : M := (Real.sqrt α)⁻¹ • w
  let g : M := α⁻¹ • gRaw
  have hsqα : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hα_pos.le]
  have hss : s * s = f + g := by
    dsimp only [s, g]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hsqα, hww_eq, smul_add, smul_smul,
      inv_mul_cancel₀ hα_pos.ne', one_smul]
  have hfs : f * s = (1 / 2 : ℝ) • s := by
    dsimp only [s]; rw [mul_smul_comm, hfw, smul_comm]
  have hgs : g * s = (1 / 2 : ℝ) • s := by
    dsimp only [g, s]
    rw [smul_mul_assoc, mul_smul_comm, hgRaw_w, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp [hα_pos.ne']
  have hqg : q * g = g := by
    dsimp only [g]; rw [mul_smul_comm, hq_gRaw]
  have hfg : f * g = 0 := by
    dsimp only [g]; rw [mul_smul_comm, hf_gRaw, smul_zero]
  have hUs_f : CommJordan.quadOp ℝ s f = g := by
    rw [CommJordan.quadOp_apply, hss, mul_comm s f, hfs, mul_smul_comm, hss, add_mul, hf.1,
      mul_comm g f, hfg, add_zero, smul_smul]
    norm_num
  have hUs_1 : CommJordan.quadOp ℝ s 1 = f + g := by rw [quadOp_one_apply, hss]
  have hUf_fg : CommJordan.quadOp ℝ f (f + g) = f := by
    rw [map_add, CommJordan.quadOp_apply, hf.1, hf.1, CommJordan.quadOp_apply, hf.1, hfg,
      mul_zero, smul_zero, sub_self, add_zero, two_smul]
    abel
  have hg_idem : g * g = g := by
    have h := CommJordan.quadOp_quadOp_apply ℝ s f 1
    rw [hUs_f, quadOp_one_apply, hUs_1, hUf_fg, hUs_f] at h
    exact h
  have hUs_g : CommJordan.quadOp ℝ s g = f := by
    rw [CommJordan.quadOp_apply, hss, mul_comm s g, hgs, mul_smul_comm, hss, add_mul, hfg,
      hg_idem, zero_add, smul_smul]
    norm_num
  have hg_ne : g ≠ 0 := fun hg0 ↦ hf.2.1 (by rw [← hUs_g, hg0, map_zero])
  have hg_min : IsMinimalProj g := by
    refine ⟨hg_idem, hg_ne, fun y ↦ ?_⟩
    refine ⟨minCoeff hf (CommJordan.quadOp ℝ s y), ?_⟩
    have h := CommJordan.quadOp_quadOp_apply ℝ s f y
    rw [hUs_f, quadOp_eq_minCoeff hf, map_smul, hUs_f] at h
    exact h
  have hs_norm : ‖s‖ = 1 := by
    have hfg_idem : (f + g) * (f + g) = f + g := by
      rw [add_mul, mul_add, mul_add, hf.1, hg_idem, hfg, mul_comm g f, hfg, add_zero, zero_add]
    have hfg_ne : f + g ≠ 0 := fun h0 ↦ hf.2.1 (by
      have := congrArg (fun x : M ↦ f * x) h0
      rw [mul_add, hf.1, hfg, add_zero, mul_zero] at this; exact this)
    have hsq := JBAlgebra.norm_mul_self s
    rw [hss, norm_proj_eq_one hfg_idem hfg_ne] at hsq
    nlinarith [norm_nonneg s]
  have hw_eq : w = ‖w‖ • s := by
    have hw_s : w = Real.sqrt α • s := by
      dsimp only [s]
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hα_pos).ne', one_smul]
    have hwnorm : ‖w‖ = Real.sqrt α := by
      rw [hw_s, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α), hs_norm, mul_one]
    rw [hwnorm]; exact hw_s
  exact ⟨g, s, hg_min, hqg, hfg, hfs, hgs, hss, hw_eq, hUs_f, hUs_g⟩

/-- For two orthogonal minimal projections `f, g` and `w ∈ M_{1/2}(f) ∩ M_{1/2}(g)`,
`w * w = ‖w‖ ^ 2 • (f + g)`. -/
theorem mul_self_of_peirceHalf_minimal_pair {f g w : M}
    (hf : IsMinimalProj f) (hg : IsMinimalProj g) (hfg : f * g = 0)
    (hfw : f * w = (1 / 2 : ℝ) • w) (hgw : g * w = (1 / 2 : ℝ) • w) :
    w * w = (‖w‖ ^ 2) • (f + g) := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · obtain ⟨g', s, hg', hgg', _, _, _, hss, hw_eq, _, _⟩ :=
      exists_minimal_proj_of_peirceHalf_ne_zero hf hg.1 hfg hw0 hfw hgw
    have hg'_eq : g' = g := by
      have h1 : CommJordan.quadOp ℝ g g' = g' := by
        rw [CommJordan.quadOp_apply, hg.1, hgg', hgg', two_smul]; abel
      rw [quadOp_eq_minCoeff hg g'] at h1
      have hc : minCoeff hg g' ≠ 0 := fun h0 ↦ hg'.2.1 (by rw [← h1, h0, zero_smul])
      have h2 := hg'.1
      rw [← h1, smul_mul_assoc, mul_smul_comm, smul_smul, hg.1] at h2
      have h3 : (minCoeff hg g' * minCoeff hg g' - minCoeff hg g') • g = 0 := by
        rw [sub_smul, h2, sub_self]
      have h4 := (smul_eq_zero.mp h3).resolve_right hg.2.1
      have hfac : minCoeff hg g' * (minCoeff hg g' - 1) = 0 := by linarith
      have hc1 : minCoeff hg g' = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hc)
      rw [← h1, hc1, one_smul]
    conv_lhs => rw [hw_eq]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hss, hg'_eq]

/-- **Exchange symmetry** associated to orthogonal projections `f, g` and a partial symmetry `s`
with `f * s = (1/2) • s`, `g * s = (1/2) • s`, and `s * s = f + g`:
`t = (1 - f - g) + s` satisfies `t * t = 1`, `U_t f = g`, `U_t g = f`, `U_t s = s`,
and `U_t x = x` for every `x` orthogonal to `f` and `g`. -/
theorem exchangeSymm_props {f g s : M} (hf : f * f = f) (hg : g * g = g) (hfg : f * g = 0)
    (hfs : f * s = (1 / 2 : ℝ) • s) (hgs : g * s = (1 / 2 : ℝ) • s) (hss : s * s = f + g) :
    let t : M := (1 - f - g) + s
    t * t = 1 ∧
      CommJordan.quadOp ℝ t f = g ∧
      CommJordan.quadOp ℝ t g = f ∧
      CommJordan.quadOp ℝ t s = s ∧
      ∀ x : M, f * x = 0 → g * x = 0 → CommJordan.quadOp ℝ t x = x := by
  intro t
  set r : M := 1 - f - g
  have hrf : r * f = 0 := by
    dsimp only [r]; rw [sub_mul, sub_mul, one_mul, hf, mul_comm g f, hfg, sub_self, sub_zero]
  have hrg : r * g = 0 := by
    dsimp only [r]; rw [sub_mul, sub_mul, one_mul, hfg, hg, sub_zero, sub_self]
  have hrr : r * r = r := by
    dsimp only [r]
    rw [sub_mul, sub_mul, one_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_one, mul_one,
      hf, hg, hfg, mul_comm g f, hfg]
    abel
  have hrs : r * s = 0 := by
    dsimp only [r]; rw [sub_mul, sub_mul, one_mul, hfs, hgs]; module
  have htt : t * t = 1 := by
    dsimp only [t]
    rw [add_mul, mul_add, mul_add, hrr, hrs, mul_comm s r, hrs, hss]
    dsimp only [r]; abel
  have htf : CommJordan.quadOp ℝ t f = g := by
    rw [CommJordan.quadOp_apply, htt, one_mul]
    have h1 : t * f = (1 / 2 : ℝ) • s := by
      dsimp only [t]; rw [add_mul, hrf, zero_add, mul_comm, hfs]
    have h2 : t * ((1 / 2 : ℝ) • s) = (1 / 2 : ℝ) • (f + g) := by
      dsimp only [t]; rw [mul_smul_comm, add_mul, hrs, zero_add, hss]
    rw [h1, h2, smul_smul]; norm_num
  have htg : CommJordan.quadOp ℝ t g = f := by
    rw [CommJordan.quadOp_apply, htt, one_mul]
    have h1 : t * g = (1 / 2 : ℝ) • s := by
      dsimp only [t]; rw [add_mul, hrg, zero_add, mul_comm, hgs]
    have h2 : t * ((1 / 2 : ℝ) • s) = (1 / 2 : ℝ) • (f + g) := by
      dsimp only [t]; rw [mul_smul_comm, add_mul, hrs, zero_add, hss]
    rw [h1, h2, smul_smul]; norm_num
  have hts : CommJordan.quadOp ℝ t s = s := by
    rw [CommJordan.quadOp_apply, htt, one_mul]
    have h1 : t * s = f + g := by dsimp only [t]; rw [add_mul, hrs, zero_add, hss]
    have h2 : t * (f + g) = s := by
      dsimp only [t]; rw [add_mul, mul_add, mul_add, hrf, hrg, add_zero, zero_add,
        mul_comm s f, hfs, mul_comm s g, hgs]; module
    rw [h1, h2, two_smul]; abel
  refine ⟨htt, htf, htg, hts, fun x hfx hgx ↦ ?_⟩
  have hfg_idem : (f + g) * (f + g) = f + g := by
    rw [add_mul, mul_add, mul_add, hf, hg, hfg, mul_comm g f, hfg, add_zero, zero_add]
  have hsx : s * x = 0 := by
    have hmem_s : s ∈ CommJordan.peirceOne ℝ (f + g) :=
      (CommJordan.mem_peirceOne_iff ℝ).mpr (by rw [add_mul, hfs, hgs]; module)
    have hmem_x : x ∈ CommJordan.peirceZero ℝ (f + g) :=
      (CommJordan.mem_peirceZero_iff ℝ).mpr (by rw [add_mul, hfx, hgx, add_zero])
    exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hfg_idem hmem_s hmem_x
  have hrx : r * x = x := by
    dsimp only [r]; rw [sub_mul, sub_mul, one_mul, hfx, hgx, sub_zero, sub_zero]
  have htx : t * x = x := by
    dsimp only [t]; rw [add_mul, hrx, hsx, add_zero]
  rw [CommJordan.quadOp_apply, htt, one_mul, htx, htx, two_smul]; abel

end MinimalProjections

/-! ### 3. Maximal Orthogonal Minimal Projections in a Type I JBW-Factor -/

section MaximalFamily

variable {A : Type*} [JBAlgebra A] {z : Bidual A} {hz : IsCentralProj z}

/-- Finite sums of pairwise orthogonal projections are projections. -/
theorem sum_orthog_proj_idem {ι : Type*} (s : Finset ι) (f : ι → FactorCompress A z hz)
    (hidem : ∀ i ∈ s, f i * f i = f i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * f j = 0) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · exact hidem i hi
  · intro j hj hji; exact horth i hi j hj hji.symm
  · intro hi'; exact absurd hi hi'

/-- Supremum projection of a family of pairwise orthogonal projections in
`FactorCompress A z hz`. -/
theorem exists_sup_orthog_projs {F : Set (FactorCompress A z hz)} (hne : F.Nonempty)
    (hidem : ∀ f ∈ F, f * f = f) (horth : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → f * g = 0) :
    ∃ p : FactorCompress A z hz,
      p * p = p ∧
      (∀ f ∈ F, p * f = f) ∧
      (∀ f ∈ F, IsPos (p - f)) ∧
      (∀ x : FactorCompress A z hz, (∀ f ∈ F, f * x = 0) → p * x = 0) := by
  classical
  let S : Set (FactorCompress A z hz) :=
    {y | ∃ K : Finset (FactorCompress A z hz), K.Nonempty ∧ (↑K : Set _) ⊆ F ∧ y = ∑ f ∈ K, f}
  obtain ⟨f₀, hf₀⟩ := hne
  have hSne : S.Nonempty := ⟨f₀, {f₀}, Finset.singleton_nonempty f₀, by simpa using hf₀, by simp⟩
  have hSproj : ∀ y ∈ S, y * y = y := by
    rintro _ ⟨K, _, hKF, rfl⟩
    exact sum_orthog_proj_idem K id (fun f hf ↦ hidem f (hKF hf))
      (fun f hf g hg hfg ↦ horth f (hKF hf) g (hKF hg) hfg)
  have hSdir : DirectedOn (fun x y : FactorCompress A z hz ↦ IsPos (y - x)) S := by
    rintro _ ⟨K₁, hK₁ne, hK₁F, rfl⟩ _ ⟨K₂, _, hK₂F, rfl⟩
    have hU : (↑(K₁ ∪ K₂) : Set (FactorCompress A z hz)) ⊆ F := by
      rw [Finset.coe_union]; exact Set.union_subset hK₁F hK₂F
    refine ⟨∑ f ∈ K₁ ∪ K₂, f, ⟨K₁ ∪ K₂, hK₁ne.mono Finset.subset_union_left, hU, rfl⟩, ?_, ?_⟩
    · change IsPos (∑ f ∈ K₁ ∪ K₂, f - ∑ f ∈ K₁, f)
      have hsub : ∑ f ∈ K₁ ∪ K₂, f - ∑ f ∈ K₁, f = ∑ f ∈ (K₁ ∪ K₂) \ K₁, f := by
        rw [← Finset.sum_sdiff Finset.subset_union_left, add_sub_cancel_right]
      rw [hsub]
      refine ⟨∑ f ∈ (K₁ ∪ K₂) \ K₁, f, (sum_orthog_proj_idem _ id
        (fun f hf ↦ hidem f (hU (Finset.sdiff_subset hf)))
        (fun f hf g hg hfg ↦
          horth f (hU (Finset.sdiff_subset hf)) g (hU (Finset.sdiff_subset hg)) hfg)).symm⟩
    · change IsPos (∑ f ∈ K₁ ∪ K₂, f - ∑ f ∈ K₂, f)
      have hsub : ∑ f ∈ K₁ ∪ K₂, f - ∑ f ∈ K₂, f = ∑ f ∈ (K₁ ∪ K₂) \ K₂, f := by
        rw [← Finset.sum_sdiff Finset.subset_union_right, add_sub_cancel_right]
      rw [hsub]
      refine ⟨∑ f ∈ (K₁ ∪ K₂) \ K₂, f, (sum_orthog_proj_idem _ id
        (fun f hf ↦ hidem f (hU (Finset.sdiff_subset hf)))
        (fun f hf g hg hfg ↦
          horth f (hU (Finset.sdiff_subset hf)) g (hU (Finset.sdiff_subset hg)) hfg)).symm⟩
  obtain ⟨p, hp_idem, hp_ub, _, hp_ann⟩ :=
    FactorCompress.exists_monotone_sup_proj hSne hSdir hSproj
  have hp_ge : ∀ f ∈ F, IsPos (p - f) := fun f hf ↦
    hp_ub f ⟨{f}, Finset.singleton_nonempty f, by simpa using hf, by simp⟩
  have hp_mul : ∀ f ∈ F, p * f = f := fun f hf ↦ by
    have h1mf : IsPos (1 - p) := ⟨1 - p, by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp_idem]; abel⟩
    have hq0 : CommJordan.quadOp ℝ f (1 - p) = 0 := by
      have hpos1 : IsPos (CommJordan.quadOp ℝ f (1 - p)) := isPos_quadOp f h1mf
      have hpos2 : IsPos (CommJordan.quadOp ℝ f (p - f)) := isPos_quadOp f (hp_ge f hf)
      have hqf1 : CommJordan.quadOp ℝ f 1 = f := by rw [quadOp_one_apply, hidem f hf]
      have hqff : CommJordan.quadOp ℝ f f = f := by
        rw [CommJordan.quadOp_apply, hidem f hf, hidem f hf, two_smul]; abel
      rw [map_sub, hqf1] at hpos1
      rw [map_sub, hqff] at hpos2
      have hneg : -(f - CommJordan.quadOp ℝ f p) = CommJordan.quadOp ℝ f p - f := by abel
      rw [← hneg] at hpos2
      have := isPos_antisymm hpos1 hpos2
      rw [map_sub, hqf1]; exact this
    have h1p_idem : (1 - p) * (1 - p) = 1 - p := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp_idem]; abel
    have hprod0 : (1 - p) * f = 0 := by
      have hq1 := CommJordan.quadOp_quadOp_apply ℝ (1 - p) f (1 - p)
      have hq1' : CommJordan.quadOp ℝ (1 - p) (CommJordan.quadOp ℝ f (1 - p)) = 0 := by
        rw [hq0, map_zero]
      have hleft : CommJordan.quadOp ℝ (CommJordan.quadOp ℝ (1 - p) f) 1 =
          CommJordan.quadOp ℝ (1 - p) f * CommJordan.quadOp ℝ (1 - p) f := quadOp_one_apply _
      have h1 : CommJordan.quadOp ℝ (1 - p) f = 0 := by
        have hpos_a : IsPos (CommJordan.quadOp ℝ (1 - p) f) :=
          isPos_quadOp (1 - p) ⟨f, (hidem f hf).symm⟩
        have hsq0 : CommJordan.quadOp ℝ (1 - p) f * CommJordan.quadOp ℝ (1 - p) f = 0 := by
          have := CommJordan.quadOp_quadOp_apply ℝ (1 - p) f 1
          rw [quadOp_one_apply, quadOp_one_apply, h1p_idem, hq0, map_zero] at this
          exact this
        have hnorm : ‖CommJordan.quadOp ℝ (1 - p) f‖ ^ 2 = 0 := by
          rw [← JBAlgebra.norm_mul_self, hsq0, norm_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
      have h2 : ((1 - p) * f) * ((1 - p) * f) = 0 := by
        have hsplit := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (1 - p) f
        have hp1 : CommJordan.peirceProjOne ℝ (1 - p) f = 0 := by
          rw [← quadOp_proj_eq_peirceProjOne h1p_idem, h1]
        have hpf : (1 - p) * f = (1 / 2 : ℝ) • CommJordan.peirceProjHalf ℝ (1 - p) f := by
          conv_lhs => rw [hsplit, hp1, zero_add, mul_add, mul_peirceProjHalf h1p_idem,
            mul_peirceProjZero h1p_idem, add_zero]
        have hwh := CommJordan.peirceProjHalf_mem_peirceHalf ℝ h1p_idem f
        have hqf_h : CommJordan.quadOp ℝ f (1 - p) = 0 := hq0
        have hff : CommJordan.quadOp ℝ (1 - p) (f * f) = 0 := by rw [hidem f hf, h1]
        have hsq_split : CommJordan.quadOp ℝ (1 - p)
            (CommJordan.peirceProjHalf ℝ (1 - p) f *
              CommJordan.peirceProjHalf ℝ (1 - p) f) = 0 := by
          have hmem_z := CommJordan.peirceProjZero_mem_peirceZero ℝ h1p_idem f
          have hzz := CommJordan.mul_mem_peirceZero ℝ h1p_idem hmem_z hmem_z
          have hhz : CommJordan.peirceProjZero ℝ (1 - p) f *
              CommJordan.peirceProjHalf ℝ (1 - p) f ∈ CommJordan.peirceHalf ℝ (1 - p) := by
            rw [mul_comm]
            exact CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ h1p_idem hwh hmem_z
          have hf_eq : f = CommJordan.peirceProjHalf ℝ (1 - p) f +
              CommJordan.peirceProjZero ℝ (1 - p) f := by
            conv_lhs => rw [hsplit, hp1, zero_add]
          have hmul_eq : f * f =
              CommJordan.peirceProjHalf ℝ (1 - p) f * CommJordan.peirceProjHalf ℝ (1 - p) f +
              (2 : ℝ) • (CommJordan.peirceProjZero ℝ (1 - p) f *
                CommJordan.peirceProjHalf ℝ (1 - p) f) +
              CommJordan.peirceProjZero ℝ (1 - p) f * CommJordan.peirceProjZero ℝ (1 - p) f := by
            conv_lhs => rw [hf_eq]
            rw [add_mul, mul_add, mul_add, mul_comm (CommJordan.peirceProjHalf ℝ (1 - p) f)
              (CommJordan.peirceProjZero ℝ (1 - p) f), two_smul]
            abel
          have hU_hz : CommJordan.quadOp ℝ (1 - p)
              (CommJordan.peirceProjZero ℝ (1 - p) f *
                CommJordan.peirceProjHalf ℝ (1 - p) f) = 0 := by
            rw [quadOp_proj_eq_peirceProjOne h1p_idem]
            exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceHalf ℝ hhz
          have hU_zz : CommJordan.quadOp ℝ (1 - p)
              (CommJordan.peirceProjZero ℝ (1 - p) f *
                CommJordan.peirceProjZero ℝ (1 - p) f) = 0 := by
            rw [quadOp_proj_eq_peirceProjOne h1p_idem]
            exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceZero ℝ hzz
          rw [hmul_eq, map_add, map_add, map_smul, hU_hz, smul_zero, hU_zz, add_zero,
            add_zero] at hff
          exact hff
        -- `w := P_{1/2}(1-p) f` satisfies `U_{1-p}(w*w) = 0`, and `U_p(w*w) ≥ 0`; since `f * f = f`
        -- and `U_{1-p}(f) = 0`, `w = 0` directly from `((1-p)*f)` via `w * w ∈ M₁(1-p) ⊕ M₀(1-p)`.
        have hw_zero : CommJordan.peirceProjHalf ℝ (1 - p) f = 0 := by
          set w := CommJordan.peirceProjHalf ℝ (1 - p) f
          have hw_eq : (1 - p) * w = (1 / 2 : ℝ) • w := mul_peirceProjHalf h1p_idem f
          have hww_mem := CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ h1p_idem
            hwh hwh
          obtain ⟨u₁, hu₁, u₀, hu₀, hsum⟩ := Submodule.mem_sup.mp hww_mem
          have hu₁0 : u₁ = 0 := by
            have := hsq_split
            rw [← hsum, map_add, quadOp_proj_eq_peirceProjOne h1p_idem,
              quadOp_proj_eq_peirceProjOne h1p_idem,
              CommJordan.peirceProjOne_eq_self_of_mem_peirceOne ℝ hu₁,
              CommJordan.peirceProjOne_eq_zero_of_mem_peirceZero ℝ hu₀, add_zero] at this
            exact this
          have hww_z : (1 - p) * (w * w) = 0 := by
            rw [← hsum, hu₁0, zero_add]
            exact (CommJordan.mem_peirceZero_iff ℝ).mp hu₀
          have hj : (w * w) * ((1 - p) * w) = ((1 - p) * (w * w)) * w := by
            have := IsCommJordan.lmul_comm_rmul_rmul w (1 - p)
            simpa only [mul_comm] using this
          rw [hw_eq, mul_smul_comm, hww_z, zero_mul] at hj
          have hwww : (w * w) * w = 0 := (smul_eq_zero.mp hj).resolve_left (by norm_num)
          have hw4 : (w * w) * (w * w) = 0 := by
            have := IsCommJordan.lmul_comm_rmul_rmul w w
            rw [mul_comm w (w * w), hwww, mul_zero] at this; exact this
          have hnorm4 : ‖w * w‖ ^ 2 = 0 := by
            rw [← JBAlgebra.norm_mul_self (w * w), hw4, norm_zero]
          have hnorm2 : ‖w‖ ^ 2 = 0 := by
            rw [← JBAlgebra.norm_mul_self w, sq_eq_zero_iff.mp hnorm4]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm2)
        rw [hpf, hw_zero, smul_zero, zero_mul]
      have hnorm : ‖(1 - p) * f‖ ^ 2 = 0 := by
        rw [← JBAlgebra.norm_mul_self, h2, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    rw [sub_mul, one_mul, sub_eq_zero] at hprod0
    exact hprod0.symm
  refine ⟨p, hp_idem, hp_mul, hp_ge, fun x hx ↦ ?_⟩
  refine hp_ann x ?_
  rintro _ ⟨K, _, hKF, rfl⟩
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun f hf ↦ hx f (hKF hf)

/-- **Maximal strongly connected orthogonal family of minimal projections** in a Type I
JBW-factor `FactorCompress A z hz`: there exists a family `F` of pairwise orthogonal minimal
projections containing `e` with supremum `1` such that every pair `f, g ∈ F` (`f ≠ g`) is
strongly connected by a partial symmetry `s`. -/
theorem exists_maximal_orthogonal_minimal_projs {e : FactorCompress A z hz}
    (he : IsMinimalProj e)
    (hfac : ∀ w : FactorCompress A z hz, w * w = w →
      (∀ u v : FactorCompress A z hz, w * (u * v) = (w * u) * v) → w = 0 ∨ w = 1) :
    ∃ F : Set (FactorCompress A z hz),
      e ∈ F ∧
      (∀ f ∈ F, IsMinimalProj f) ∧
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g → f * g = 0) ∧
      (∀ x : FactorCompress A z hz, (∀ f ∈ F, f * x = 0) → x = 0) ∧
      (∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        ∃ s : FactorCompress A z hz,
          f * s = (1 / 2 : ℝ) • s ∧ g * s = (1 / 2 : ℝ) • s ∧ s * s = f + g) := by
  let Valid : Set (Set (FactorCompress A z hz)) :=
    {F | e ∈ F ∧ (∀ f ∈ F, IsMinimalProj f) ∧ (∀ f ∈ F, ∀ g ∈ F, f ≠ g → f * g = 0)}
  have hsingle : ({e} : Set (FactorCompress A z hz)) ∈ Valid :=
    ⟨Set.mem_singleton e, by rintro f rfl; exact he, by rintro f rfl g rfl h; exact absurd rfl h⟩
  have hchain : ∀ c ⊆ Valid, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ Valid, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch hcne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hcne; exact Set.mem_sUnion.mpr ⟨s, hs, (hc hs).1⟩
    · rintro f ⟨s, hs, hfs⟩; exact (hc hs).2.1 f hfs
    · rintro f ⟨s₁, hs₁, hfs₁⟩ g ⟨s₂, hs₂, hgs₂⟩ hfg
      rcases hch.total hs₁ hs₂ with h12 | h21
      · exact (hc hs₂).2.2 f (h12 hfs₁) g hgs₂ hfg
      · exact (hc hs₁).2.2 f hfs₁ g (h21 hgs₂) hfg
  obtain ⟨F, _, hF_max⟩ := zorn_subset_nonempty Valid hchain {e} hsingle
  obtain ⟨heF, hF_min, hF_orth⟩ := hF_max.prop
  obtain ⟨p, hp_idem, hp_mul, hp_ge, hp_ann⟩ :=
    exists_sup_orthog_projs ⟨e, heF⟩ (fun f hf ↦ (hF_min f hf).1) hF_orth
  have hp_ne0 : p ≠ 0 := fun hp0 ↦ he.2.1 (by rw [← hp_mul e heF, hp0, zero_mul])
  have hp_cent : ∀ u v : FactorCompress A z hz, p * (u * v) = (p * u) * v := by
    rw [isCentral_iff_peirceProjHalf_eq_zero hp_idem]
    intro x
    by_contra hw0
    set w := CommJordan.peirceProjHalf ℝ p x
    have hpw : p * w = (1 / 2 : ℝ) • w := mul_peirceProjHalf hp_idem x
    have h1p_idem : (1 - p) * (1 - p) = 1 - p := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp_idem]; abel
    have h1pw : (1 - p) * w = (1 / 2 : ℝ) • w := by
      rw [sub_mul, one_mul, hpw]; module
    have hex_f : ∃ f ∈ F, f * w ≠ 0 := by
      by_contra! hall
      have h0 := hp_ann w hall
      rw [hpw] at h0
      exact hw0 ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    obtain ⟨f, hfF, hfw_ne⟩ := hex_f
    have hpf : p * f = f := hp_mul f hfF
    have hf1p : f * (1 - p) = 0 := by rw [mul_sub, mul_one, mul_comm, hpf, sub_self]
    have hUf_w : CommJordan.quadOp ℝ f w = 0 := by
      have hUp_f : CommJordan.quadOp ℝ p f = f := by
        rw [CommJordan.quadOp_apply, hp_idem, hpf, hpf, two_smul]; abel
      have hUp_w : CommJordan.quadOp ℝ p w = 0 := by
        rw [quadOp_proj_eq_peirceProjOne hp_idem]
        exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceHalf ℝ
          (CommJordan.peirceProjHalf_mem_peirceHalf ℝ hp_idem x)
      have h := CommJordan.quadOp_quadOp_apply ℝ p f w
      rw [hUp_f, hUp_w, map_zero, map_zero] at h
      exact h
    set v : FactorCompress A z hz := CommJordan.peirceProjHalf ℝ f w
    have hfv : f * v = (1 / 2 : ℝ) • v := mul_peirceProjHalf (hF_min f hfF).1 w
    have hv_eq : v = (2 : ℝ) • (f * w) := by
      have hsplit := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f w
      have hp1 : CommJordan.peirceProjOne ℝ f w = 0 := by
        rw [← quadOp_proj_eq_peirceProjOne (hF_min f hfF).1, hUf_w]
      have hfw' : f * w = (1 / 2 : ℝ) • v := by
        conv_lhs => rw [hsplit, hp1, zero_add, mul_add, mul_peirceProjHalf (hF_min f hfF).1,
          mul_peirceProjZero (hF_min f hfF).1, add_zero]
      rw [hfw', smul_smul]; norm_num
    have hv0 : v ≠ 0 := by
      rw [hv_eq]; intro h0; exact hfw_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    have h1pv : (1 - p) * v = (1 / 2 : ℝ) • v := by
      rw [hv_eq, mul_smul_comm,
        mul_mul_comm_of_orthog_proj h1p_idem (by rw [mul_comm]; exact hf1p) w,
        h1pw, mul_smul_comm, smul_comm]
    obtain ⟨g, _, hg_min, h1pg, _, _, _, _, _, _, _⟩ :=
      exists_minimal_proj_of_peirceHalf_ne_zero (hF_min f hfF) h1p_idem hf1p hv0 hfv h1pv
    have hpg : p * g = 0 := by
      rw [sub_mul, one_mul, sub_eq_self] at h1pg; exact h1pg
    have hg_orth : ∀ f' ∈ F, f' * g = 0 := fun f' hf' ↦ by
      rw [mul_comm]
      exact mul_eq_zero_of_orthog_proj_mem hp_idem (by rw [mul_comm, hpg]) (hp_mul f' hf')
    have hg_not_mem : g ∉ F := fun hgF ↦ hg_min.2.1 (by
      have := hg_orth g hgF; rwa [hg_min.1] at this)
    have hins_valid : insert g F ∈ Valid := by
      refine ⟨Set.mem_insert_of_mem g heF, ?_, ?_⟩
      · rintro f' (rfl | hf')
        · exact hg_min
        · exact hF_min f' hf'
      · rintro f₁ (rfl | hf₁) f₂ (rfl | hf₂) hne'
        · exact absurd rfl hne'
        · rw [mul_comm]; exact hg_orth f₂ hf₂
        · exact hg_orth f₁ hf₁
        · exact hF_orth f₁ hf₁ f₂ hf₂ hne'
    have hsub : F ⊆ insert g F := Set.subset_insert g F
    have heq := hF_max.eq_of_subset hins_valid hsub
    exact hg_not_mem (heq ▸ Set.mem_insert g F)
  have hp1 : p = 1 := (hfac p hp_idem hp_cent).resolve_left hp_ne0
  have hann_F : ∀ x : FactorCompress A z hz, (∀ f ∈ F, f * x = 0) → x = 0 := fun x hx ↦ by
    have := hp_ann x hx
    rwa [hp1, one_mul] at this
  -- Strong connectivity of every pair in `F`:
  let Conn (f g : FactorCompress A z hz) : Prop :=
    ∃ s : FactorCompress A z hz,
      f * s = (1 / 2 : ℝ) • s ∧ g * s = (1 / 2 : ℝ) • s ∧ s * s = f + g
  have hConn_symm : ∀ {f g}, Conn f g → Conn g f := fun ⟨s, h1, h2, h3⟩ ↦
    ⟨s, h2, h1, by rwa [add_comm]⟩
  have hConn_trans : ∀ {f₁ f₂ f₃}, f₁ ∈ F → f₂ ∈ F → f₃ ∈ F →
      f₁ ≠ f₂ → f₂ ≠ f₃ → f₁ ≠ f₃ → Conn f₁ f₂ → Conn f₂ f₃ → Conn f₁ f₃ := by
    intro f₁ f₂ f₃ hf₁ hf₂ hf₃ h12 h23 h13 ⟨s₁₂, h1s, h2s, hss12⟩ ⟨s₂₃, h2t, h3t, hss23⟩
    obtain ⟨htt, htf₂, htf₃, _, htx⟩ :=
      exchangeSymm_props (hF_min f₂ hf₂).1 (hF_min f₃ hf₃).1 (hF_orth f₂ hf₂ f₃ hf₃ h23)
        h2t h3t hss23
    set t := (1 - f₂ - f₃) + s₂₃
    set s₁₃ := CommJordan.quadOp ℝ t s₁₂
    have htf₁ : CommJordan.quadOp ℝ t f₁ = f₁ :=
      htx f₁ (hF_orth f₂ hf₂ f₁ hf₁ h12.symm) (hF_orth f₃ hf₃ f₁ hf₁ h13.symm)
    refine ⟨s₁₃, ?_, ?_, ?_⟩
    · rw [← htf₁, ← quadOp_symm_mul htt, h1s, map_smul]
    · rw [← htf₂, ← quadOp_symm_mul htt, h2s, map_smul]
    · rw [← quadOp_symm_mul_self htt, hss12, map_add, htf₁, htf₂]
  let F_conn : Set (FactorCompress A z hz) := {g ∈ F | g = e ∨ Conn e g}
  obtain ⟨q, hq_idem, hq_mul, _, hq_ann⟩ := exists_sup_orthog_projs (F := F_conn)
    ⟨e, heF, Or.inl rfl⟩ (fun f hf ↦ (hF_min f hf.1).1) (fun f hf g hg ↦ hF_orth f hf.1 g hg.1)
  have hq_ne0 : q ≠ 0 := fun hq0 ↦ he.2.1 (by rw [← hq_mul e ⟨heF, Or.inl rfl⟩, hq0, zero_mul])
  have hq_cent : ∀ u v : FactorCompress A z hz, q * (u * v) = (q * u) * v := by
    rw [isCentral_iff_peirceProjHalf_eq_zero hq_idem]
    intro x
    by_contra hw0
    set w := CommJordan.peirceProjHalf ℝ q x
    have hqw : q * w = (1 / 2 : ℝ) • w := mul_peirceProjHalf hq_idem x
    have h1q_idem : (1 - q) * (1 - q) = 1 - q := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hq_idem]; abel
    have h1qw : (1 - q) * w = (1 / 2 : ℝ) • w := by rw [sub_mul, one_mul, hqw]; module
    have hex_f : ∃ f ∈ F_conn, f * w ≠ 0 := by
      by_contra! hall
      have h0 := hq_ann w hall
      rw [hqw] at h0
      exact hw0 ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    obtain ⟨f, hfC, hfw_ne⟩ := hex_f
    have hqf : q * f = f := hq_mul f hfC
    have hf1q : f * (1 - q) = 0 := by rw [mul_sub, mul_one, mul_comm, hqf, sub_self]
    have hUf_w : CommJordan.quadOp ℝ f w = 0 := by
      have hUq_f : CommJordan.quadOp ℝ q f = f := by
        rw [CommJordan.quadOp_apply, hq_idem, hqf, hqf, two_smul]; abel
      have hUq_w : CommJordan.quadOp ℝ q w = 0 := by
        rw [quadOp_proj_eq_peirceProjOne hq_idem]
        exact CommJordan.peirceProjOne_eq_zero_of_mem_peirceHalf ℝ
          (CommJordan.peirceProjHalf_mem_peirceHalf ℝ hq_idem x)
      have h := CommJordan.quadOp_quadOp_apply ℝ q f w
      rw [hUq_f, hUq_w, map_zero, map_zero] at h; exact h
    set v := CommJordan.peirceProjHalf ℝ f w
    have hfv : f * v = (1 / 2 : ℝ) • v := mul_peirceProjHalf (hF_min f hfC.1).1 w
    have hv_eq : v = (2 : ℝ) • (f * w) := by
      have hsplit := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f w
      have hp1' : CommJordan.peirceProjOne ℝ f w = 0 := by
        rw [← quadOp_proj_eq_peirceProjOne (hF_min f hfC.1).1, hUf_w]
      have hfw' : f * w = (1 / 2 : ℝ) • v := by
        conv_lhs => rw [hsplit, hp1', zero_add, mul_add, mul_peirceProjHalf (hF_min f hfC.1).1,
          mul_peirceProjZero (hF_min f hfC.1).1, add_zero]
      rw [hfw', smul_smul]; norm_num
    have hv0 : v ≠ 0 := by
      rw [hv_eq]; intro h0; exact hfw_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    have h1qv : (1 - q) * v = (1 / 2 : ℝ) • v := by
      rw [hv_eq, mul_smul_comm,
        mul_mul_comm_of_orthog_proj h1q_idem (by rw [mul_comm]; exact hf1q) w,
        h1qw, mul_smul_comm, smul_comm]
    -- Since `v ≠ 0` and `F` sums to `1`, there exists `g ∈ F` with `g * v ≠ 0`;
    -- any `g ∈ F_conn` has `g ≤ q` so `g * v` would be orthogonal to `1 - q`.
    have hqv : q * v = (1 / 2 : ℝ) • v := by
      rw [sub_mul, one_mul] at h1qv
      have : q * v = v - (1 / 2 : ℝ) • v := by linear_combination (norm := module) -h1qv
      rw [this]; module
    have hex_g : ∃ g ∈ F, g ∉ F_conn ∧ g * v ≠ 0 := by
      obtain ⟨g₀, s₀, hg₀_min, h1qg₀, _, _, _, hs₀s₀, hv_eq_s₀, _, _⟩ :=
        exists_minimal_proj_of_peirceHalf_ne_zero (hF_min f hfC.1) h1q_idem hf1q hv0 hfv h1qv
      have hqg₀ : q * g₀ = 0 := by
        rw [sub_mul, one_mul, sub_eq_self] at h1qg₀; exact h1qg₀
      have hex_g₀ : ∃ g ∈ F, g * g₀ ≠ 0 := by
        by_contra! hall
        exact hg₀_min.2.1 (hann_F g₀ hall)
      obtain ⟨g, hgF, hgg₀⟩ := hex_g₀
      have hgNC : g ∉ F_conn := fun hgC ↦ hgg₀ (by
        rw [mul_comm]
        exact mul_eq_zero_of_orthog_proj_mem hq_idem (by rw [mul_comm, hqg₀]) (hq_mul g hgC))
      have hfg : f * g = 0 := hF_orth f hfC.1 g hgF (fun h ↦ hgNC (h ▸ hfC))
      have hgv : g * v ≠ 0 := fun h0 ↦ by
        have hvv_mem := CommJordan.mul_mem_peirceZero ℝ (hF_min g hgF).1
          ((CommJordan.mem_peirceZero_iff ℝ).mpr h0)
          ((CommJordan.mem_peirceZero_iff ℝ).mpr h0)
        have hgvv : g * (v * v) = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp hvv_mem
        have hvv_eq : v * v = (‖v‖ ^ 2) • (f + g₀) := by
          conv_lhs => rw [hv_eq_s₀]
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hs₀s₀]
        rw [hvv_eq, mul_smul_comm, mul_add, mul_comm g f, hfg, zero_add] at hgvv
        exact hgg₀ ((smul_eq_zero.mp hgvv).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv0)))
      exact ⟨g, hgF, hgNC, hgv⟩
    obtain ⟨g, hgF, hgNC, hgv_ne⟩ := hex_g
    have hqg0 : q * g = 0 := hq_ann g (fun f' hf' ↦
      hF_orth f' hf'.1 g hgF (fun h ↦ hgNC (h ▸ hf')))
    have hfg : f * g = 0 := hF_orth f hfC.1 g hgF (fun h ↦ hgNC (h ▸ hfC))
    have hUg_v : CommJordan.quadOp ℝ g v = 0 := by
      have h1q_g : (1 - q) * g = g := by rw [sub_mul, one_mul, hqg0, sub_zero]
      have hU1q_g : CommJordan.quadOp ℝ (1 - q) g = g := by
        rw [CommJordan.quadOp_apply, h1q_idem, h1q_g, h1q_g, two_smul]; abel
      have hU1q_v : CommJordan.quadOp ℝ (1 - q) v = 0 := by
        rw [CommJordan.quadOp_apply, h1q_idem, h1qv, mul_smul_comm, h1qv, smul_smul]; module
      have h := CommJordan.quadOp_quadOp_apply ℝ (1 - q) g v
      rw [hU1q_g, hU1q_v, map_zero, map_zero] at h; exact h
    set u := CommJordan.peirceProjHalf ℝ g v
    have hgu : g * u = (1 / 2 : ℝ) • u := mul_peirceProjHalf (hF_min g hgF).1 v
    have hu_eq : u = (2 : ℝ) • (g * v) := by
      have hsplit := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ g v
      have hp1' : CommJordan.peirceProjOne ℝ g v = 0 := by
        rw [← quadOp_proj_eq_peirceProjOne (hF_min g hgF).1, hUg_v]
      have hgv' : g * v = (1 / 2 : ℝ) • u := by
        conv_lhs => rw [hsplit, hp1', zero_add, mul_add, mul_peirceProjHalf (hF_min g hgF).1,
          mul_peirceProjZero (hF_min g hgF).1, add_zero]
      rw [hgv', smul_smul]; norm_num
    have hu0 : u ≠ 0 := by
      rw [hu_eq]; intro h0; exact hgv_ne ((smul_eq_zero.mp h0).resolve_left (by norm_num))
    have hfu : f * u = (1 / 2 : ℝ) • u := by
      rw [hu_eq, mul_smul_comm, mul_mul_comm_of_orthog_proj (hF_min f hfC.1).1 hfg v, hfv,
        mul_smul_comm, smul_comm]
    obtain ⟨g', s, hg'_min, hgg', _, hfs, hg's, hss, _, _, _⟩ :=
      exists_minimal_proj_of_peirceHalf_ne_zero (hF_min f hfC.1) (hF_min g hgF).1 hfg hu0 hfu hgu
    have hg'_eq : g' = g := by
      have h1 : CommJordan.quadOp ℝ g g' = g' := by
        rw [CommJordan.quadOp_apply, (hF_min g hgF).1, hgg', hgg', two_smul]; abel
      rw [quadOp_eq_minCoeff (hF_min g hgF) g'] at h1
      set c := minCoeff (hF_min g hgF) g'
      have hc : c ≠ 0 := fun h0 ↦ hg'_min.2.1 (by rw [← h1, h0, zero_smul])
      have h2 := hg'_min.1
      rw [← h1, smul_mul_assoc, mul_smul_comm, smul_smul, (hF_min g hgF).1] at h2
      have h3 : (c * c - c) • g = 0 := by rw [sub_smul, h2, sub_self]
      have h4 : c * c - c = 0 := (smul_eq_zero.mp h3).resolve_right (hF_min g hgF).2.1
      have h4' : c * (c - 1) = 0 := by linarith
      have hc1 : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h4').resolve_left hc)
      rw [← h1, hc1, one_smul]
    rw [hg'_eq] at hg's hss
    have hCfg : Conn f g := ⟨s, hfs, hg's, hss⟩
    have hCeg : Conn e g := by
      rcases hfC.2 with rfl | hCef
      · exact hCfg
      · exact hConn_trans heF hfC.1 hgF
          (fun h ↦ by subst h; exact hgNC ⟨hgF, Or.inr hCfg⟩)
          (fun h ↦ hgNC (h ▸ hfC))
          (fun h ↦ hgNC ⟨hgF, Or.inl h.symm⟩) hCef hCfg
    exact hgNC ⟨hgF, Or.inr hCeg⟩
  have hq1 : q = 1 := (hfac q hq_idem hq_cent).resolve_left hq_ne0
  have hall_conn : ∀ g ∈ F, g ∈ F_conn := fun g hgF ↦ by
    by_contra hgNC
    have hqg0 : q * g = 0 := hq_ann g (fun f' hf' ↦
      hF_orth f' hf'.1 g hgF (fun h ↦ hgNC (h ▸ hf')))
    rw [hq1, one_mul] at hqg0
    exact (hF_min g hgF).2.1 hqg0
  refine ⟨F, heF, hF_min, hF_orth, hann_F, fun f hfF g hgF hfg ↦ ?_⟩
  by_cases hfe : f = e
  · subst hfe
    exact (hall_conn g hgF).2.resolve_left hfg.symm
  · by_cases hge : g = e
    · subst hge
      exact hConn_symm ((hall_conn f hfF).2.resolve_left hfe)
    · exact hConn_trans hfF heF hgF hfe (Ne.symm hge) hfg
        (hConn_symm ((hall_conn f hfF).2.resolve_left hfe))
        ((hall_conn g hgF).2.resolve_left hge)

end MaximalFamily

/-! ### 4. Type $I_1$ and Type $I_2$ (Spin-Factor) Separating $C^*$-Representations -/

section RankOneAndTwo

/-- Any unital Jordan homomorphism out of `ClosedJordanSubalgebra.adjoinTwo ℝ a b` into a
JB-algebra `W` maps `adjoinTwo ℝ a b` into `adjoinTwo ℝ (φ a') (φ b')`. -/
theorem map_mem_adjoinTwo {A W : Type*} [JBAlgebra A] [JBAlgebra W] (a b : A)
    (φ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ] W)
    (u : ClosedJordanSubalgebra.adjoinTwo ℝ a b) :
    φ u ∈ ClosedJordanSubalgebra.adjoinTwo ℝ
      (φ ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩)
      (φ ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩) := by
  let J := ClosedJordanSubalgebra.adjoinTwo ℝ a b
  let a' : J := ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' : J := ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  let K := ClosedJordanSubalgebra.adjoinTwo ℝ (φ a') (φ b')
  let U : Set J := {v : J | φ v ∈ K}
  have hU_closed : IsClosed U := K.isClosed.preimage (continuous_jordanAlgHom φ)
  have hT_closed : IsClosed (Subtype.val '' U : Set A) :=
    (J.isClosed.isClosedEmbedding_subtypeVal.isClosedMap) U hU_closed
  let T_sub : Submodule ℝ A :=
    { carrier := Subtype.val '' U
      zero_mem' := ⟨0, by change φ 0 ∈ K; rw [map_zero]; exact K.zero_mem, rfl⟩
      add_mem' := by
        rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ + v₂, by change φ (v₁ + v₂) ∈ K; rw [map_add]; exact K.add_mem hv₁ hv₂, rfl⟩
      smul_mem' := by
        rintro c _ ⟨v, hv, rfl⟩
        exact ⟨c • v, by change φ (c • v) ∈ K; rw [map_smul]; exact K.smul_mem c hv, rfl⟩ }
  let T : ClosedJordanSubalgebra ℝ A :=
    ⟨T_sub,
      ⟨1, by change φ 1 ∈ K; rw [map_one]; exact K.one_mem, rfl⟩,
      by
        rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
        exact ⟨v₁ * v₂, by change φ (v₁ * v₂) ∈ K; rw [map_mul]; exact K.mul_mem hv₁ hv₂, rfl⟩,
      hT_closed⟩
  have hle : J ≤ T := by
    refine ClosedJordanSubalgebra.adjoin_le ℝ ?_
    rintro y (rfl | rfl)
    · exact ⟨a', ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ (φ a') (φ b'), rfl⟩
    · exact ⟨b', ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ (φ a') (φ b'), rfl⟩
  obtain ⟨v, hv, hvu⟩ := hle u.property
  have hv_eq : v = u := Subtype.ext hvu
  exact hv_eq ▸ hv

/-- **Type $I_1$ case**: if `e` is a minimal projection with `e = 1` in a JB-algebra `M : Type u`,
then `M` admits an injective unital Jordan homomorphism into `CStarAlgebra.selfAdjointSubalgebra B`
for a unital complex $C^*$-algebra `B : Type u`. -/
theorem exists_injective_cstar_of_rank_one.{u} {M : Type u} [JBAlgebra M] {e : M}
    (he : IsMinimalProj e) (he1 : e = 1) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (ψ : M →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B),
      Function.Injective ψ := by
  let H := EuclideanSpace ℂ (ULift.{u} (Fin 1))
  let B := H →L[ℂ] H
  have h_id_ne : (1 : B) ≠ 0 := by
    intro h0
    let v : H := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    have hv := congrArg (fun T : B ↦ (T v).ofLp (ULift.up 0)) h0
    change (v).ofLp (ULift.up 0) = 0 at hv
    simp [v] at hv
  have hy_eq : ∀ y : M, y = minCoeff he y • (1 : M) := fun y ↦ by
    set c : ℝ := minCoeff he y
    have h : CommJordan.quadOp ℝ e y = c • e := quadOp_eq_minCoeff he y
    rw [he1, CommJordan.quadOp_apply, one_mul, one_mul, one_mul, two_smul] at h
    simpa [add_sub_cancel_right] using h
  have hmul : ∀ x y : M, minCoeff he (x * y) = minCoeff he x * minCoeff he y := fun x y ↦ by
    conv_lhs => rw [hy_eq x, hy_eq y]
    rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, minCoeff_smul, minCoeff_one, mul_one]
  let ψ : M →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B :=
    { toFun := fun y ↦
        ⟨NormSymAlg.toNormSym ℝ (((minCoeff he y : ℝ) : ℂ) • (1 : B)),
          CStarAlgebra.mem_selfAdjointSubalgebra.mpr (by
            rw [NormSymAlg.ofNormSym_toNormSym]
            change star (((minCoeff he y : ℝ) : ℂ) • (1 : B)) = _
            rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal])⟩
      map_zero' := by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) = NormSymAlg.ofNormSym 0
        rw [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_zero, minCoeff_zero,
          Complex.ofReal_zero, zero_smul]
      map_one' := by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) = NormSymAlg.ofNormSym 1
        rw [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_one, minCoeff_one,
          Complex.ofReal_one, one_smul]
      map_add' := fun x y ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _ + NormSymAlg.toNormSym ℝ _)
        rw [NormSymAlg.ofNormSym_add, NormSymAlg.ofNormSym_toNormSym,
          NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
          minCoeff_add, Complex.ofReal_add, add_smul]
      map_smul' := fun c x ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (c • NormSymAlg.toNormSym ℝ _)
        rw [NormSymAlg.ofNormSym_smul, NormSymAlg.ofNormSym_toNormSym,
          NormSymAlg.ofNormSym_toNormSym, minCoeff_smul, Complex.ofReal_mul, mul_smul]
        rfl
      map_mul' := fun x y ↦ by
        ext1; apply NormSymAlg.ext
        change NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _) =
          NormSymAlg.ofNormSym (NormSymAlg.toNormSym ℝ _ * NormSymAlg.toNormSym ℝ _)
        rw [NormSymAlg.ofNormSym_mul, NormSymAlg.ofNormSym_toNormSym,
          NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym,
          hmul, Complex.ofReal_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_one,
          mul_comm ((minCoeff he y : ℝ) : ℂ), ← two_smul ℝ, smul_smul, invOf_eq_inv,
          inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] }
  refine ⟨B, inferInstance, ψ, fun x y hxy ↦ ?_⟩
  have h1 : (((minCoeff he x - minCoeff he y : ℝ) : ℂ)) • (1 : B) = 0 := by
    have h0 : NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym ℝ (((minCoeff he x : ℝ) : ℂ) • (1 : B))) =
        NormSymAlg.ofNormSym
          (NormSymAlg.toNormSym ℝ (((minCoeff he y : ℝ) : ℂ) • (1 : B))) :=
      congrArg (fun z : CStarAlgebra.selfAdjointSubalgebra B ↦ NormSymAlg.ofNormSym z.val) hxy
    rw [NormSymAlg.ofNormSym_toNormSym, NormSymAlg.ofNormSym_toNormSym] at h0
    rw [Complex.ofReal_sub, sub_smul, sub_eq_zero]
    exact h0
  have hc0 : ((minCoeff he x - minCoeff he y : ℝ) : ℂ) = 0 :=
    (smul_eq_zero.mp h1).resolve_right h_id_ne
  have hreq : minCoeff he x = minCoeff he y := sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hc0)
  rw [hy_eq x, hy_eq y, hreq]

/-- Trace-zero subspace of a rank-2 Type $I_2$ JB-algebra, packaged as a structure to avoid
norm/metric diamonds when equipping it with its canonical real Hilbert-space inner product. -/
structure SpinVec.{u} {M : Type u} [JBAlgebra M] {e₁ e₂ : M}
    (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (_he₁₂ : e₁ * e₂ = 0) (_hsum : e₁ + e₂ = 1) : Type u where
  /-- Underlying element of `M`. -/
  val : M
  /-- Trace-zero condition `φ_{e₁}(val) + φ_{e₂}(val) = 0`. -/
  trace_zero : minCoeff he₁ val + minCoeff he₂ val = 0

namespace SpinVec

variable {M : Type*} [JBAlgebra M] {e₁ e₂ : M}
  {he₁ : IsMinimalProj e₁} {he₂ : IsMinimalProj e₂}
  {he₁₂ : e₁ * e₂ = 0} {hsum : e₁ + e₂ = 1}

@[ext]
theorem ext {u v : SpinVec he₁ he₂ he₁₂ hsum} (h : u.val = v.val) : u = v := by
  cases u; cases v; simp only at h; subst h; rfl

/-- Normalized trace `τ(y) = (φ_{e₁}(y) + φ_{e₂}(y)) / 2` on a rank-2 JB-algebra. -/
def tr (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂) (y : M) : ℝ :=
  (minCoeff he₁ y + minCoeff he₂ y) / 2

theorem tr_add (u v : M) : tr he₁ he₂ (u + v) = tr he₁ he₂ u + tr he₁ he₂ v := by
  dsimp only [tr]; rw [minCoeff_add, minCoeff_add]; ring

theorem tr_smul (c : ℝ) (u : M) : tr he₁ he₂ (c • u) = c * tr he₁ he₂ u := by
  dsimp only [tr]; rw [minCoeff_smul, minCoeff_smul]; ring

theorem tr_zero : tr he₁ he₂ (0 : M) = 0 := by
  dsimp only [tr]; rw [minCoeff_zero, minCoeff_zero]; norm_num

theorem tr_one : tr he₁ he₂ (1 : M) = 1 := by
  dsimp only [tr]; rw [minCoeff_one, minCoeff_one]; norm_num

theorem mul_self_of_tr_zero (he₁₂ : e₁ * e₂ = 0) (hsum : e₁ + e₂ = 1)
    {v : M} (hvτ : tr he₁ he₂ v = 0) :
    v * v = tr he₁ he₂ (v * v) • (1 : M) ∧ tr he₁ he₂ (v * v) = ‖v‖ ^ 2 := by
  have h1e₁ : 1 - e₁ = e₂ := by rw [← hsum, add_sub_cancel_left]
  have hnorm1 : ‖(1 : M)‖ = 1 :=
    norm_proj_eq_one (mul_one (1 : M)) (fun h0 ↦ he₁.2.1 (by rw [← mul_one e₁, h0, mul_zero]))
  have hα : minCoeff he₂ v = -minCoeff he₁ v := by
    dsimp only [tr] at hvτ; linarith
  set α := minCoeff he₁ v
  set w := CommJordan.peirceProjHalf ℝ e₁ v
  have hveq : v = α • (e₁ - e₂) + w := by
    have hsplit := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e₁ v
    have h1 : CommJordan.peirceProjOne ℝ e₁ v = α • e₁ := by
      rw [← quadOp_proj_eq_peirceProjOne he₁.1, quadOp_eq_minCoeff he₁ v]
    have h0 : CommJordan.peirceProjZero ℝ e₁ v = (-α) • e₂ := by
      rw [peirceProjZero_eq_quadOp_one_sub he₁.1, h1e₁, quadOp_eq_minCoeff he₂ v, hα]
    rw [h1, h0] at hsplit
    rw [hsplit, smul_sub, neg_smul]; abel
  have he₁w : e₁ * w = (1 / 2 : ℝ) • w := mul_peirceProjHalf he₁.1 v
  have he₂w : e₂ * w = (1 / 2 : ℝ) • w := by
    rw [← h1e₁, sub_mul, one_mul, he₁w]; module
  have hsw : (e₁ - e₂) * w = 0 := by rw [sub_mul, he₁w, he₂w, sub_self]
  have hss : (e₁ - e₂) * (e₁ - e₂) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, he₁.1, he₂.1, he₁₂, mul_comm e₂ e₁, he₁₂, sub_zero, zero_sub,
      sub_neg_eq_add, hsum]
  have hww : w * w = (‖w‖ ^ 2) • (1 : M) := by
    rw [← hsum]
    exact mul_self_of_peirceHalf_minimal_pair he₁ he₂ he₁₂ he₁w he₂w
  have hvv : v * v = (α ^ 2 + ‖w‖ ^ 2) • (1 : M) := by
    conv_lhs => rw [hveq]
    rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hss,
      smul_mul_assoc, hsw, smul_zero, mul_comm w _, smul_mul_assoc, hsw, smul_zero, hww,
      add_zero, zero_add, ← add_smul, ← sq]
  have hτvv : tr he₁ he₂ (v * v) = α ^ 2 + ‖w‖ ^ 2 := by
    rw [hvv, tr_smul, tr_one, mul_one]
  have hvv' : v * v = tr he₁ he₂ (v * v) • (1 : M) := by
    rw [hτvv]; exact hvv
  have hnorm_sq : ‖v‖ ^ 2 = tr he₁ he₂ (v * v) := by
    rw [hτvv, ← JBAlgebra.norm_mul_self v, hvv, norm_smul,
      Real.norm_of_nonneg (by positivity), hnorm1, mul_one]
  exact ⟨hvv', hnorm_sq.symm⟩

theorem mul_of_tr_zero (he₁₂ : e₁ * e₂ = 0) (hsum : e₁ + e₂ = 1)
    {u v : M} (hu : tr he₁ he₂ u = 0) (hv : tr he₁ he₂ v = 0) :
    u * v = tr he₁ he₂ (u * v) • (1 : M) := by
  have huv0 : tr he₁ he₂ (u + v) = 0 := by rw [tr_add, hu, hv, add_zero]
  have hpol : (2 : ℝ) • (u * v) = (u + v) * (u + v) - u * u - v * v := by
    rw [add_mul, mul_add, mul_add, mul_comm v u, two_smul]; abel
  have h1 := (mul_self_of_tr_zero he₁₂ hsum huv0).1
  have h2 := (mul_self_of_tr_zero he₁₂ hsum hu).1
  have h3 := (mul_self_of_tr_zero he₁₂ hsum hv).1
  rw [h1, h2, h3, ← sub_smul, ← sub_smul] at hpol
  have h2τ : 2 * tr he₁ he₂ (u * v) =
      tr he₁ he₂ ((u + v) * (u + v)) - tr he₁ he₂ (u * u) - tr he₁ he₂ (v * v) := by
    have := congrArg (tr he₁ he₂) hpol
    rw [tr_smul, tr_smul, tr_one, mul_one] at this
    exact this
  rw [← h2τ] at hpol
  have hfin := congrArg (fun z : M ↦ (1 / 2 : ℝ) • z) hpol
  rw [smul_smul, smul_smul] at hfin
  have h1' : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have h2' : (1 / 2 : ℝ) * (2 * tr he₁ he₂ (u * v)) = tr he₁ he₂ (u * v) := by ring
  rwa [h1', one_smul, h2'] at hfin

instance instNormedAddCommGroup : NormedAddCommGroup (SpinVec he₁ he₂ he₁₂ hsum) where
  zero := ⟨0, by rw [minCoeff_zero, minCoeff_zero, add_zero]⟩
  add u v := ⟨u.val +
      v.val, by rw [minCoeff_add, minCoeff_add]; linarith [u.trace_zero, v.trace_zero]⟩
  neg u := ⟨-u.val, by
    have h1 : minCoeff he₁ (-u.val) = -minCoeff he₁ u.val := by
      rw [← neg_one_smul ℝ, minCoeff_smul]; ring
    have h2 : minCoeff he₂ (-u.val) = -minCoeff he₂ u.val := by
      rw [← neg_one_smul ℝ, minCoeff_smul]; ring
    linarith [u.trace_zero]⟩
  sub u v := ⟨u.val - v.val, by
    have h1 : minCoeff he₁ (u.val - v.val) = minCoeff he₁ u.val - minCoeff he₁ v.val := by
      rw [sub_eq_add_neg, minCoeff_add, ← neg_one_smul ℝ, minCoeff_smul]; ring
    have h2 : minCoeff he₂ (u.val - v.val) = minCoeff he₂ u.val - minCoeff he₂ v.val := by
      rw [sub_eq_add_neg, minCoeff_add, ← neg_one_smul ℝ, minCoeff_smul]; ring
    linarith [u.trace_zero, v.trace_zero]⟩
  nsmul n u := ⟨n • u.val, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, minCoeff_smul, minCoeff_smul]; linear_combination
        (n : ℝ) * u.trace_zero⟩
  zsmul n u := ⟨n • u.val, by
    rw [← Int.cast_smul_eq_zsmul ℝ, minCoeff_smul, minCoeff_smul]; linear_combination
        (n : ℝ) * u.trace_zero⟩
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  nsmul_zero u := ext (zero_nsmul u.val)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  zsmul_zero' u := ext (zero_zsmul u.val)
  zsmul_succ' n u := ext (by
    change ((n.succ : ℤ) • u.val) = (n : ℤ) • u.val + u.val
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change (Int.negSucc n • u.val) = -(((n + 1 : ℕ) : ℤ) • u.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  neg_add_cancel u := ext (neg_add_cancel u.val)
  add_comm u v := ext (add_comm u.val v.val)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.val v.val)
  norm u := ‖u.val‖
  dist u v := dist u.val v.val
  edist u v := edist u.val v.val
  dist_self u := dist_self u.val
  dist_comm u v := dist_comm u.val v.val
  dist_triangle u v w := dist_triangle u.val v.val w.val
  edist_dist u v := edist_dist u.val v.val
  eq_of_dist_eq_zero h := ext (eq_of_dist_eq_zero h)
  dist_eq u v := by
    change dist u.val v.val = ‖-u.val + v.val‖
    rw [dist_eq_norm, norm_sub_rev, sub_eq_add_neg, add_comm]

instance instNormedSpace : NormedSpace ℝ (SpinVec he₁ he₂ he₁₂ hsum) where
  smul c u := ⟨c • u.val, by rw [minCoeff_smul, minCoeff_smul]; linear_combination c * u.trace_zero⟩
  one_smul u := ext (one_smul ℝ u.val)
  mul_smul c d u := ext (mul_smul c d u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul c d u := ext (add_smul c d u.val)
  zero_smul u := ext (zero_smul ℝ u.val)
  norm_smul_le c u := norm_smul_le c u.val

@[simp] theorem val_zero : (0 : SpinVec he₁ he₂ he₁₂ hsum).val = 0 := rfl

@[simp] theorem val_add (u v : SpinVec he₁ he₂ he₁₂ hsum) : (u + v).val = u.val + v.val := rfl

@[simp] theorem val_neg (u : SpinVec he₁ he₂ he₁₂ hsum) : (-u).val = -u.val := rfl

@[simp] theorem val_sub (u v : SpinVec he₁ he₂ he₁₂ hsum) : (u - v).val = u.val - v.val := rfl

@[simp] theorem val_smul (c : ℝ) (u : SpinVec he₁ he₂ he₁₂ hsum) : (c • u).val = c • u.val := rfl

@[simp] theorem norm_eq_val (u : SpinVec he₁ he₂ he₁₂ hsum) : ‖u‖ = ‖u.val‖ := rfl

instance instInnerProductSpace : InnerProductSpace ℝ (SpinVec he₁ he₂ he₁₂ hsum) where
  inner u v := tr he₁ he₂ (u.val * v.val)
  norm_sq_eq_re_inner u := by
    have hu : tr he₁ he₂ u.val = 0 := by dsimp only [tr]; linarith [u.trace_zero]
    rw [norm_eq_val]
    exact (mul_self_of_tr_zero he₁₂ hsum hu).2.symm
  conj_inner_symm u v := by simp [mul_comm]
  add_left u v w := by
    change tr he₁ he₂ ((u + v).val * w.val) =
        tr he₁ he₂ (u.val * w.val) + tr he₁ he₂ (v.val * w.val)
    rw [val_add, add_mul, tr_add]
  smul_left u v r := by
    change tr he₁ he₂ ((r • u).val * v.val) = (starRingEnd ℝ) r * tr he₁ he₂ (u.val * v.val)
    rw [val_smul, smul_mul_assoc, tr_smul, conj_trivial]

theorem inner_def (u v : SpinVec he₁ he₂ he₁₂ hsum) :
    inner ℝ u v = tr he₁ he₂ (u.val * v.val) := rfl

instance instCompleteSpace : CompleteSpace (SpinVec he₁ he₂ he₁₂ hsum) := by
  have hτ_cont : Continuous (tr he₁ he₂) := by
    have h_lin : ∀ y z : M, |tr he₁ he₂ y - tr he₁ he₂ z| ≤ ‖y - z‖ := fun y z ↦ by
      have hsub : tr he₁ he₂ y - tr he₁ he₂ z = tr he₁ he₂ (y - z) := by
        rw [sub_eq_add_neg y z, tr_add, ← neg_one_smul ℝ z, tr_smul]; ring
      rw [hsub]
      dsimp only [tr]
      have h1 := abs_minCoeff_le_norm he₁ (y - z)
      have h2 := abs_minCoeff_le_norm he₂ (y - z)
      have habs : |(minCoeff he₁ (y - z) + minCoeff he₂ (y - z)) / 2| ≤
          (|minCoeff he₁ (y - z)| + |minCoeff he₂ (y - z)|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      linarith
    exact continuous_iff_continuousAt.mpr fun y ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun {z} hz ↦ (Real.dist_eq _ _).trans_lt
        ((h_lin z y).trans_lt ((dist_eq_norm z y).symm ▸ hz))⟩
  have hcl : IsClosed {v : M | tr he₁ he₂ v = 0} := isClosed_eq hτ_cont continuous_const
  have hisom : Isometry (SpinVec.val : SpinVec he₁ he₂ he₁₂ hsum → M) :=
    AddMonoidHomClass.isometry_of_norm
      ({ toFun := SpinVec.val
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : SpinVec he₁ he₂ he₁₂ hsum →+ M)
      (fun _ ↦ rfl)
  have hrange : Set.range (SpinVec.val : SpinVec he₁ he₂ he₁₂ hsum → M) =
      {v : M | tr he₁ he₂ v = 0} := by
    ext v
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hv ↦ ⟨⟨v, ?_⟩, rfl⟩⟩
    · change (minCoeff he₁ v + minCoeff he₂ v) / 2 = 0
      rw [← hu]; linarith [u.trace_zero]
    · change (minCoeff he₁ v + minCoeff he₂ v) / 2 = 0 at hv
      linarith
  exact (completeSpace_iff_isComplete_range hisom.isUniformInducing).mpr
    (hrange.symm ▸ hcl.isComplete)

end SpinVec

/-- **Type $I_2$ (spin-factor) case**: if `e₁, e₂` are orthogonal minimal projections summing to `1`
in a JB-algebra `M : Type u`, then for any two-generated JB-algebra `J = adjoinTwo ℝ a b` (with
`A : Type u`), any unital Jordan homomorphism `π : J →ⱼ[ℝ] M`, and any `x : J` with `π x ≠ 0`,
there exists a unital complex $C^*$-algebra `B : Type u` and `ρ : J →ⱼ[ℝ] selfAdjointSubalgebra B`
with `ρ x ≠ 0`. -/
theorem exists_cstar_rep_ne_zero_of_rank_two.{u} {A M : Type u} [JBAlgebra A] [JBAlgebra M]
    (a b : A) (π : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ] M)
    {x : ClosedJordanSubalgebra.adjoinTwo ℝ a b} (hπx : π x ≠ 0)
    {e₁ e₂ : M} (he₁ : IsMinimalProj e₁) (he₂ : IsMinimalProj e₂)
    (he₁₂ : e₁ * e₂ = 0) (hsum : e₁ + e₂ = 1) :
    ∃ (B : Type u) (_ : CStarAlgebra B)
      (ρ : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ] CStarAlgebra.selfAdjointSubalgebra B),
      ρ x ≠ 0 := by
  let τ := SpinVec.tr he₁ he₂
  let toSpin : M →ⱼ[ℝ] SpinFactor (JBAlgebra.SpinCliffordEmbed.innerBilin
      (SpinVec he₁ he₂ he₁₂ hsum)) :=
    { toFun := fun y ↦
        ⟨τ y, ⟨y - τ y • (1 : M), by
          have hsub1 : minCoeff he₁ (y - τ y • (1 : M)) = minCoeff he₁ y - τ y := by
            rw [sub_eq_add_neg, minCoeff_add, ← neg_one_smul ℝ, minCoeff_smul, minCoeff_smul,
              minCoeff_one]; ring
          have hsub2 : minCoeff he₂ (y - τ y • (1 : M)) = minCoeff he₂ y - τ y := by
            rw [sub_eq_add_neg, minCoeff_add, ← neg_one_smul ℝ, minCoeff_smul, minCoeff_smul,
              minCoeff_one]; ring
          dsimp only [τ, SpinVec.tr] at hsub1 hsub2 ⊢; linarith⟩⟩
      map_zero' :=
        SpinFactor.ext SpinVec.tr_zero (SpinVec.ext (by simp [τ, SpinVec.tr_zero]))
      map_one' :=
        SpinFactor.ext SpinVec.tr_one (SpinVec.ext (by simp [τ, SpinVec.tr_one]))
      map_add' := fun y₁ y₂ ↦ SpinFactor.ext (SpinVec.tr_add y₁ y₂) (SpinVec.ext (by
        change (y₁ + y₂) - τ (y₁ + y₂) • (1 : M) =
          (y₁ - τ y₁ • (1 : M)) + (y₂ - τ y₂ • (1 : M))
        dsimp only [τ]
        rw [SpinVec.tr_add, add_smul]; abel))
      map_smul' := fun c y ↦ SpinFactor.ext (SpinVec.tr_smul c y) (SpinVec.ext (by
        change c • y - τ (c • y) • (1 : M) = c • (y - τ y • (1 : M))
        dsimp only [τ]
        rw [SpinVec.tr_smul, smul_sub, smul_smul]))
      map_mul' := fun y₁ y₂ ↦ by
        set u : M := y₁ - τ y₁ • (1 : M)
        set v : M := y₂ - τ y₂ • (1 : M)
        have huτ : τ u = 0 := by
          dsimp only [u, τ]
          rw [sub_eq_add_neg, SpinVec.tr_add, ← neg_one_smul ℝ, SpinVec.tr_smul, SpinVec.tr_smul,
            SpinVec.tr_one]; ring
        have hvτ : τ v = 0 := by
          dsimp only [v, τ]
          rw [sub_eq_add_neg, SpinVec.tr_add, ← neg_one_smul ℝ, SpinVec.tr_smul, SpinVec.tr_smul,
            SpinVec.tr_one]; ring
        have hy₁ : y₁ = τ y₁ • (1 : M) + u := by dsimp only [u]; abel
        have hy₂ : y₂ = τ y₂ • (1 : M) + v := by dsimp only [v]; abel
        have hprod : y₁ * y₂ = (τ y₁ * τ y₂ + τ (u * v)) • (1 : M) + (τ y₁ • v + τ y₂ • u) := by
          conv_lhs =>
            rw [hy₁, hy₂, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
              smul_smul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
              SpinVec.mul_of_tr_zero he₁₂ hsum huτ hvτ]
          rw [add_smul]; abel
        have hτprod : τ (y₁ * y₂) = τ y₁ * τ y₂ + τ (u * v) := by
          dsimp only [τ] at huτ hvτ ⊢
          rw [hprod, SpinVec.tr_add, SpinVec.tr_smul, SpinVec.tr_one, mul_one, SpinVec.tr_add,
            SpinVec.tr_smul, hvτ, mul_zero, SpinVec.tr_smul, huτ, mul_zero, add_zero, add_zero]
        refine SpinFactor.ext ?_ (SpinVec.ext ?_)
        · change τ (y₁ * y₂) = τ y₁ * τ y₂ +
            inner ℝ (⟨u, _⟩ : SpinVec he₁ he₂ he₁₂ hsum) ⟨v, _⟩
          exact hτprod
        · change y₁ * y₂ - τ (y₁ * y₂) • (1 : M) = τ y₁ • v + τ y₂ • u
          rw [hτprod, hprod, add_sub_cancel_left] }
  have htoSpin_inj : Function.Injective toSpin := fun y₁ y₂ h ↦ by
    have hs : τ y₁ = τ y₂ := congrArg SpinFactor.scalar h
    have hv : y₁ - τ y₁ • (1 : M) = y₂ - τ y₂ • (1 : M) :=
      congrArg (fun z ↦ z.vec.val) h
    rw [hs] at hv
    exact sub_left_inj.mp hv
  let φ := toSpin.comp π
  let a' := φ ⟨a, ClosedJordanSubalgebra.left_mem_adjoinTwo ℝ a b⟩
  let b' := φ ⟨b, ClosedJordanSubalgebra.right_mem_adjoinTwo ℝ a b⟩
  let φ_res : ClosedJordanSubalgebra.adjoinTwo ℝ a b →ⱼ[ℝ]
      ClosedJordanSubalgebra.adjoinTwo ℝ a' b' :=
    { toFun := fun u ↦ ⟨φ u, map_mem_adjoinTwo a b φ u⟩
      map_zero' := Subtype.ext (map_zero φ)
      map_one' := Subtype.ext (map_one φ)
      map_add' := fun u v ↦ Subtype.ext (map_add φ u v)
      map_smul' := fun c u ↦ Subtype.ext (map_smul φ c u)
      map_mul' := fun u v ↦ Subtype.ext (map_mul φ u v) }
  obtain ⟨B, hB, Φ, hΦ_isom⟩ :=
    JBAlgebra.SpinCliffordEmbed.shirshovCohn_spinFactor_innerBilin.{u} a' b'
  refine ⟨B, hB, Φ.comp φ_res, fun h0 ↦ hπx ?_⟩
  have h1 : Φ (φ_res x) = Φ 0 := by rw [map_zero]; exact h0
  have h2 : φ_res x = 0 := hΦ_isom.injective h1
  have h3 : toSpin (π x) = toSpin 0 := by
    rw [map_zero]; exact congrArg Subtype.val h2
  exact htoSpin_inj h3

end RankOneAndTwo

end PaperLib.JBAlgebra.TypeIFactorPeirce

end
