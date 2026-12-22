/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.CoordFrame

import Mathlib.Tactic.Positivity
import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce

/-!
# Coordinate Real Hilbert Associative `*-Algebra` for Type I Factors

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), §5.2–§5.3 and
§6.2, this module equips `D = M_{1/2}(e₀) ∩ M_{1/2}(e₁)` (for a rank `≥ 4` frame `CoordFrame M`)
with its canonical real Hilbert-space inner product, involution, and associative multiplication
`cmul` (proved associative via the fourth projection `e₃`), and proves the multiplicative and
inner-product transport laws.

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §5.2–§5.3 and §6.2.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib.JBAlgebra.TypeIFactorPeirce PaperLib.JBAlgebra.TypeIFactorCoordFrame
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.TypeIFactorCoordAlg

/-! ### 3. Coordinate Real Hilbert Associative `*-Algebra` `CoordAlg fr` -/

/-- The coordinate subspace `D = M_{1/2}(e₀) ∩ M_{1/2}(e₁)` of a rank `≥ 4` JB-algebra frame,
equipped with its canonical real Hilbert-space inner product, involution, and associative
multiplication. -/
structure CoordAlg.{u} {M : Type u} [JBAlgebra M] (fr : CoordFrame M) : Type u where
  /-- Underlying element of `M`. -/
  val : M
  /-- `e₀ * val = (1 / 2) • val`. -/
  mul_e0 : fr.e₀.val * val = (1 / 2 : ℝ) • val
  /-- `e₁ * val = (1 / 2) • val`. -/
  mul_e1 : fr.e₁.val * val = (1 / 2 : ℝ) • val

namespace CoordAlg

variable {M : Type*} [JBAlgebra M] {fr : CoordFrame M}

@[ext]
theorem ext {u v : CoordAlg fr} (h : u.val = v.val) : u = v := by
  cases u; cases v; cases h; rfl

theorem minCoeff_e0_e0 : minCoeff (fr.min_of fr.e₀) fr.e₀.val = 1 := by
  have h := quadOp_eq_minCoeff (fr.min_of fr.e₀) fr.e₀.val
  have h1 : CommJordan.quadOp ℝ fr.e₀.val fr.e₀.val = fr.e₀.val := by
    rw [CommJordan.quadOp_apply, fr.idem_of fr.e₀, fr.idem_of fr.e₀, two_smul]; abel
  rw [h1] at h
  have hsub : (minCoeff (fr.min_of fr.e₀) fr.e₀.val - 1) • fr.e₀.val = 0 := by
    rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (fr.min_of fr.e₀).2.1)

theorem minCoeff_e0_e1 : minCoeff (fr.min_of fr.e₀) fr.e₁.val = 0 := by
  have h := quadOp_eq_minCoeff (fr.min_of fr.e₀) fr.e₁.val
  have h0 : CommJordan.quadOp ℝ fr.e₀.val fr.e₁.val = 0 := by
    rw [CommJordan.quadOp_apply, fr.idem_of fr.e₀, fr.orth_of fr.h01, mul_zero, smul_zero, sub_self]
  rw [h0] at h
  exact (smul_eq_zero.mp h.symm).resolve_right (fr.min_of fr.e₀).2.1

theorem mul_self_val (u : CoordAlg fr) :
    u.val * u.val = (‖u.val‖ ^ 2) • (fr.e₀.val + fr.e₁.val) :=
  mul_self_of_peirceHalf_minimal_pair (fr.min_of fr.e₀) (fr.min_of fr.e₁)
    (fr.orth_of fr.h01) u.mul_e0 u.mul_e1

theorem minCoeff_mul_self (u : CoordAlg fr) :
    minCoeff (fr.min_of fr.e₀) (u.val * u.val) = ‖u.val‖ ^ 2 := by
  rw [mul_self_val, minCoeff_smul, minCoeff_add, minCoeff_e0_e0, minCoeff_e0_e1, add_zero, mul_one]

instance instAddCommGroup : AddCommGroup (CoordAlg fr) where
  zero := ⟨0, by simp, by simp⟩
  add u v := ⟨u.val + v.val, by rw [mul_add, u.mul_e0, v.mul_e0, smul_add],
    by rw [mul_add, u.mul_e1, v.mul_e1, smul_add]⟩
  neg u := ⟨-u.val, by rw [mul_neg, u.mul_e0, smul_neg],
    by rw [mul_neg, u.mul_e1, smul_neg]⟩
  sub u v := ⟨u.val - v.val, by rw [mul_sub, u.mul_e0, v.mul_e0, smul_sub],
    by rw [mul_sub, u.mul_e1, v.mul_e1, smul_sub]⟩
  nsmul n u := ⟨n • u.val,
    by rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, u.mul_e0, smul_comm],
    by rw [← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, u.mul_e1, smul_comm]⟩
  zsmul n u := ⟨n • u.val,
    by rw [← Int.cast_smul_eq_zsmul ℝ, mul_smul_comm, u.mul_e0, smul_comm],
    by rw [← Int.cast_smul_eq_zsmul ℝ, mul_smul_comm, u.mul_e1, smul_comm]⟩
  add_assoc u v w := ext (add_assoc u.val v.val w.val)
  zero_add u := ext (zero_add u.val)
  add_zero u := ext (add_zero u.val)
  add_comm u v := ext (add_comm u.val v.val)
  neg_add_cancel u := ext (neg_add_cancel u.val)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.val v.val)
  nsmul_zero u := ext (zero_nsmul u.val)
  nsmul_succ n u := ext (succ_nsmul u.val n)
  zsmul_zero' u := ext (zero_zsmul u.val)
  zsmul_succ' n u := ext (by
    change (↑n + 1 : ℤ) • u.val = (↑n : ℤ) • u.val + u.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n u := ext (by
    change (-(↑n + 1 : ℤ)) • u.val = -((↑n.succ : ℤ) • u.val)
    rw [neg_zsmul, Nat.cast_succ])

instance instNorm : Norm (CoordAlg fr) where
  norm u := ‖u.val‖

instance instNormedAddCommGroup : NormedAddCommGroup (CoordAlg fr) :=
  { instAddCommGroup, instNorm with
    dist := fun u v ↦ ‖u.val - v.val‖
    edist := fun u v ↦ ENNReal.ofReal ‖u.val - v.val‖
    dist_self := fun u ↦ by simp
    dist_comm := fun u v ↦ norm_sub_rev u.val v.val
    dist_triangle := fun u v w ↦ norm_sub_le_norm_sub_add_norm_sub u.val v.val w.val
    edist_dist := fun u v ↦ rfl
    eq_of_dist_eq_zero := fun {u v} h ↦ ext (sub_eq_zero.mp (norm_eq_zero.mp h))
    dist_eq := fun u v ↦ by
      change ‖u.val - v.val‖ = ‖-u.val + v.val‖
      rw [show -u.val + v.val = -(u.val - v.val) by abel, norm_neg] }

@[simp] theorem val_zero : (0 : CoordAlg fr).val = 0 := by rfl

@[simp] theorem val_add (u v : CoordAlg fr) : (u + v).val = u.val + v.val := by rfl

@[simp] theorem val_neg (u : CoordAlg fr) : (-u).val = -u.val := by rfl

@[simp] theorem val_sub (u v : CoordAlg fr) : (u - v).val = u.val - v.val := by rfl

theorem norm_def (u : CoordAlg fr) : ‖u‖ = ‖u.val‖ := by rfl

instance instNormedSpace : NormedSpace ℝ (CoordAlg fr) where
  smul c u := ⟨c • u.val,
    by rw [mul_smul_comm, u.mul_e0, smul_comm],
    by rw [mul_smul_comm, u.mul_e1, smul_comm]⟩
  one_smul u := ext (one_smul ℝ u.val)
  mul_smul a b u := ext (mul_smul a b u.val)
  smul_zero c := ext (smul_zero c)
  smul_add c u v := ext (smul_add c u.val v.val)
  add_smul a b u := ext (add_smul a b u.val)
  zero_smul u := ext (zero_smul ℝ u.val)
  norm_smul_le c u := by rw [norm_def, norm_def]; exact norm_smul_le c u.val

@[simp] theorem val_smul (c : ℝ) (u : CoordAlg fr) : (c • u).val = c • u.val := by rfl

instance instInnerProductSpace : InnerProductSpace ℝ (CoordAlg fr) where
  inner u v := minCoeff (fr.min_of fr.e₀) (u.val * v.val)
  norm_sq_eq_re_inner u := by
    rw [norm_def, RCLike.re_to_real]
    exact (minCoeff_mul_self u).symm
  conj_inner_symm u v := by simp [mul_comm]
  add_left u v w := by
    change minCoeff (fr.min_of fr.e₀) ((u + v).val * w.val) =
      minCoeff (fr.min_of fr.e₀) (u.val * w.val) + minCoeff (fr.min_of fr.e₀) (v.val * w.val)
    rw [val_add, add_mul, minCoeff_add]
  smul_left u v r := by
    change minCoeff (fr.min_of fr.e₀) ((r • u).val * v.val) =
      (starRingEnd ℝ) r * minCoeff (fr.min_of fr.e₀) (u.val * v.val)
    rw [val_smul, smul_mul_assoc, minCoeff_smul, conj_trivial]

theorem inner_def (u v : CoordAlg fr) :
    inner ℝ u v = minCoeff (fr.min_of fr.e₀) (u.val * v.val) := by rfl

theorem mul_val_eq_inner (u v : CoordAlg fr) :
    u.val * v.val = (inner ℝ u v) • (fr.e₀.val + fr.e₁.val) := by
  have hpol : (2 : ℝ) • (u.val * v.val) =
      (u + v).val * (u + v).val - u.val * u.val - v.val * v.val := by
    rw [val_add, add_mul, mul_add, mul_add, mul_comm v.val u.val, two_smul]; abel
  rw [mul_self_val (u + v), mul_self_val u, mul_self_val v, ← sub_smul, ← sub_smul] at hpol
  have h2 : (2 : ℝ) * inner ℝ u v = ‖(u + v).val‖ ^ 2 - ‖u.val‖ ^ 2 - ‖v.val‖ ^ 2 := by
    have := congrArg (minCoeff (fr.min_of fr.e₀)) hpol
    rw [minCoeff_smul, minCoeff_smul, minCoeff_add, minCoeff_e0_e0, minCoeff_e0_e1, add_zero,
      mul_one] at this
    exact this
  rw [← h2] at hpol
  have hfin := congrArg (fun x : M ↦ (1 / 2 : ℝ) • x) hpol
  rw [smul_smul, smul_smul] at hfin
  have h1' : (1 / 2 : ℝ) * 2 = 1 := by norm_num
  have h2' : (1 / 2 : ℝ) * (2 * inner ℝ u v) = inner ℝ u v := by ring
  rwa [h1', one_smul, h2'] at hfin

instance instCompleteSpace : CompleteSpace (CoordAlg fr) := by
  have hcl0 : IsClosed {x : M | fr.e₀.val * x = (1 / 2 : ℝ) • x} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_const.smul continuous_id)
  have hcl1 : IsClosed {x : M | fr.e₁.val * x = (1 / 2 : ℝ) • x} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_const.smul continuous_id)
  have hisom : Isometry (CoordAlg.val : CoordAlg fr → M) :=
    AddMonoidHomClass.isometry_of_norm
      ({ toFun := CoordAlg.val
         map_zero' := val_zero
         map_add' := val_add } : CoordAlg fr →+ M)
      (fun u ↦ (norm_def u).symm)
  have hrange : Set.range (CoordAlg.val : CoordAlg fr → M) =
      {x : M | fr.e₀.val * x = (1 / 2 : ℝ) • x} ∩ {x : M | fr.e₁.val * x = (1 / 2 : ℝ) • x} := by
    ext x
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ ⟨u.mul_e0, u.mul_e1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨x, h0, h1⟩, rfl⟩⟩
  exact (completeSpace_iff_isComplete_range hisom.isUniformInducing).mpr
    (hrange.symm ▸ (hcl0.inter hcl1).isComplete)

/-- Canonical unit `1_D = s_{e₀, e₁}` of the coordinate algebra `CoordAlg fr`. -/
def one (fr : CoordFrame M) : CoordAlg fr :=
  ⟨fr.symmFrame fr.e₀ fr.e₁, (fr.symmFrame_props fr.h01).1, (fr.symmFrame_props fr.h01).2.1⟩

@[simp] theorem val_one : (one fr).val = fr.symmFrame fr.e₀ fr.e₁ := by rfl

theorem norm_one : ‖one fr‖ = 1 := by
  have hsq : ‖one fr‖ ^ 2 = 1 := by
    rw [norm_def, ← minCoeff_mul_self (one fr), val_one, (fr.symmFrame_props fr.h01).2.2,
      minCoeff_add, minCoeff_e0_e0, minCoeff_e0_e1, add_zero]
  nlinarith [norm_nonneg (one fr)]

variable [DecidableEq ↥fr.F]

/-- Canonical involution `u* = U_{swapSymm e₀ e₁}(u)` on `CoordAlg fr`. -/
def conj (u : CoordAlg fr) : CoordAlg fr :=
  ⟨fr.swapQuad fr.e₀ fr.e₁ u.val,
    by
      have := fr.swapQuad_mul fr.e₀ fr.e₁ fr.e₁.val u.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_right, u.mul_e1, map_smul] at this
      exact this.symm,
    by
      have := fr.swapQuad_mul fr.e₀ fr.e₁ fr.e₀.val u.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_left, u.mul_e0, map_smul] at this
      exact this.symm⟩

@[simp] theorem val_conj (u : CoordAlg fr) : (conj u).val = fr.swapQuad fr.e₀ fr.e₁ u.val := by rfl

theorem conj_conj (u : CoordAlg fr) : conj (conj u) = u :=
  ext (fr.swapQuad_involutive fr.e₀ fr.e₁ u.val)

theorem conj_zero : conj (0 : CoordAlg fr) = 0 := ext (map_zero _)

theorem conj_add (u v : CoordAlg fr) : conj (u + v) = conj u + conj v :=
  ext (map_add _ _ _)

theorem conj_smul (c : ℝ) (u : CoordAlg fr) : conj (c • u) = c • conj u :=
  ext (map_smul _ _ _)

theorem conj_one : conj (one fr) = one fr := by
  apply ext
  change fr.swapQuad fr.e₀ fr.e₁ (fr.symmFrame fr.e₀ fr.e₁) = fr.symmFrame fr.e₀ fr.e₁
  rw [fr.swapQuad_symmFrame, Equiv.swap_apply_left, Equiv.swap_apply_right, fr.symmFrame_comm]

theorem conj_eq_reflect (u : CoordAlg fr) :
    conj u = ((2 : ℝ) * inner ℝ (one fr) u) • one fr - u := by
  apply ext
  change fr.swapQuad fr.e₀ fr.e₁ u.val =
    ((2 : ℝ) * inner ℝ (one fr) u) • fr.symmFrame fr.e₀ fr.e₁ - u.val
  rw [fr.swapQuad_apply, fr.swapSymm_of_ne fr.h01]
  set s := fr.symmFrame fr.e₀ fr.e₁
  set t := (1 - fr.e₀.val - fr.e₁.val) + s
  obtain ⟨hs0, hs1, hss⟩ := fr.symmFrame_props fr.h01
  obtain ⟨htt, _, _, _, _⟩ :=
    exchangeSymm_props (fr.idem_of fr.e₀) (fr.idem_of fr.e₁) (fr.orth_of fr.h01) hs0 hs1 hss
  have h1 : t * u.val = (inner ℝ (one fr) u) • (fr.e₀.val + fr.e₁.val) := by
    have hr : (1 - fr.e₀.val - fr.e₁.val) * u.val = 0 := by
      rw [sub_mul, sub_mul, one_mul, u.mul_e0, u.mul_e1]; module
    dsimp only [t]
    rw [add_mul, hr, zero_add]
    exact mul_val_eq_inner (one fr) u
  have h2 : t * (fr.e₀.val + fr.e₁.val) = s := by
    have hr : (1 - fr.e₀.val - fr.e₁.val) * (fr.e₀.val + fr.e₁.val) = 0 := by
      rw [sub_mul, sub_mul, one_mul, mul_add, mul_add, fr.idem_of fr.e₀, fr.idem_of fr.e₁,
        fr.orth_of fr.h01, mul_comm fr.e₁.val fr.e₀.val, fr.orth_of fr.h01]; abel
    dsimp only [t]
    rw [add_mul, hr, zero_add, mul_add, mul_comm s fr.e₀.val, hs0, mul_comm s fr.e₁.val, hs1];
        module
  rw [CommJordan.quadOp_apply, htt, one_mul, h1, mul_smul_comm, h2, smul_smul]

theorem inner_conj_conj (u v : CoordAlg fr) : inner ℝ (conj u) (conj v) = inner ℝ u v := by
  have h1 : inner ℝ (one fr) (one fr) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
  rw [conj_eq_reflect u, conj_eq_reflect v, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
    h1, real_inner_comm v (one fr), real_inner_comm (one fr) u]
  ring

theorem inner_conj_left (u v : CoordAlg fr) : inner ℝ (conj u) v = inner ℝ u (conj v) := by
  rw [← inner_conj_conj (conj u) v, conj_conj]

/-- Canonical associative multiplication `a ⋆ b = 2 • (swapQuad e₁ e₂ a * swapQuad e₀ e₂ b)` on
`CoordAlg fr`. -/
def cmul (a b : CoordAlg fr) : CoordAlg fr :=
  ⟨(2 : ℝ) • (fr.swapQuad fr.e₁ fr.e₂ a.val * fr.swapQuad fr.e₀ fr.e₂ b.val),
    by
      have ha0 : fr.e₀.val * fr.swapQuad fr.e₁ fr.e₂ a.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₁ fr.e₂ a.val := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val a.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          a.mul_e0, map_smul] at this
        exact this.symm
      have hb2 : fr.e₂.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
        have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₀.val b.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_left, b.mul_e0, map_smul] at this
        exact this.symm
      have hb1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
        have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₁.val b.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12, b.mul_e1,
          map_smul] at this
        exact this.symm
      have hb0 : fr.e₀.val * fr.swapQuad fr.e₀ fr.e₂ b.val = 0 :=
        fr.mul_eq_zero_of_peirceHalf_pair fr.h12.symm fr.h02.symm fr.h01.symm hb2 hb1
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of fr.e₀)
          ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa only [invOf_eq_inv, one_div] using ha0))
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hb0))
      rw [invOf_eq_inv, ← one_div] at h
      rw [mul_smul_comm, h, smul_comm],
    by
      have ha0 : fr.e₀.val * fr.swapQuad fr.e₁ fr.e₂ a.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₁ fr.e₂ a.val := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val a.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          a.mul_e0, map_smul] at this
        exact this.symm
      have ha2 : fr.e₂.val * fr.swapQuad fr.e₁ fr.e₂ a.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₁ fr.e₂ a.val := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₁.val a.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_left, a.mul_e1, map_smul] at this
        exact this.symm
      have ha1 : fr.e₁.val * fr.swapQuad fr.e₁ fr.e₂ a.val = 0 :=
        fr.mul_eq_zero_of_peirceHalf_pair fr.h02 fr.h01 fr.h12.symm ha0 ha2
      have hb1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
        have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₁.val b.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12, b.mul_e1,
          map_smul] at this
        exact this.symm
      have h := (CommJordan.mem_peirceHalf_iff ℝ).mp
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of fr.e₁)
          ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa only [invOf_eq_inv, one_div] using hb1))
          ((CommJordan.mem_peirceZero_iff ℝ).mpr ha1))
      rw [invOf_eq_inv, ← one_div, mul_comm (fr.swapQuad fr.e₀ fr.e₂ b.val)] at h
      rw [mul_smul_comm, h, smul_comm]⟩

theorem val_cmul (a b : CoordAlg fr) :
    (cmul a b).val = (2 : ℝ) • (fr.swapQuad fr.e₁ fr.e₂ a.val * fr.swapQuad fr.e₀ fr.e₂ b.val) := by
  rfl

theorem cmul_zero (a : CoordAlg fr) : cmul a 0 = 0 := by
  apply ext; simp [val_cmul]

theorem zero_cmul (b : CoordAlg fr) : cmul 0 b = 0 := by
  apply ext; simp [val_cmul]

theorem cmul_add (a b c : CoordAlg fr) : cmul a (b + c) = cmul a b + cmul a c := by
  apply ext; simp [val_cmul, mul_add, smul_add]

theorem add_cmul (a b c : CoordAlg fr) : cmul (a + b) c = cmul a c + cmul b c := by
  apply ext; simp [val_cmul, add_mul, smul_add]

theorem cmul_smul (c : ℝ) (a b : CoordAlg fr) : cmul a (c • b) = c • cmul a b := by
  apply ext
  rw [val_cmul, val_smul, val_smul, map_smul, mul_smul_comm, smul_comm, ← val_cmul]

theorem smul_cmul (c : ℝ) (a b : CoordAlg fr) : cmul (c • a) b = c • cmul a b := by
  apply ext
  rw [val_cmul, val_smul, val_smul, map_smul, smul_mul_assoc, smul_comm, ← val_cmul]

theorem one_cmul (b : CoordAlg fr) : cmul (one fr) b = b := by
  apply ext
  rw [val_cmul, val_one, fr.swapQuad_symmFrame,
    Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02, Equiv.swap_apply_left]
  have hb2 : fr.e₂.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
      (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
    have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₀.val b.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, b.mul_e0, map_smul] at this; exact this.symm
  have hb1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
      (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
    have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₁.val b.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12,
      b.mul_e1, map_smul] at this
    exact this.symm
  obtain ⟨h1, h2, h3⟩ := fr.symmFrame_props fr.h02
  have hact := (fr.exchangeSymm_action_peirceHalf fr.h02 fr.h01 fr.h12.symm h1 h2 h3 hb2 hb1).1
  rw [← hact, ← fr.swapSymm_of_ne fr.h02, ← fr.swapQuad_apply]
  exact fr.swapQuad_involutive fr.e₀ fr.e₂ b.val

theorem conj_cmul (a b : CoordAlg fr) : conj (cmul a b) = cmul (conj b) (conj a) := by
  apply ext
  rw [val_conj, val_cmul, map_smul, fr.swapQuad_mul,
    fr.swapQuad_braid fr.e₀ fr.e₁ fr.e₁ fr.e₂ a.val,
    fr.swapQuad_braid fr.e₀ fr.e₁ fr.e₀ fr.e₂ b.val,
    Equiv.swap_apply_right, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne fr.h02.symm fr.h12.symm, mul_comm, val_cmul, val_conj, val_conj]

theorem cmul_one (a : CoordAlg fr) : cmul a (one fr) = a := by
  rw [← conj_conj (cmul a (one fr)), conj_cmul, conj_one, one_cmul, conj_conj]

/-- For unit-norm `a : CoordAlg fr`, left multiplication `b ↦ a ⋆ b` is the restriction of the
Jordan automorphism `U_{t_a} ∘ swapQuad e₀ e₂`, where `t_a = (1 - e₀ - e₂) + swapQuad e₁ e₂ a`. -/
private theorem cmul_eq_quadOp_of_norm_one {a : CoordAlg fr} (ha : ‖a‖ = 1) (b : CoordAlg fr) :
    (cmul a b).val =
      CommJordan.quadOp ℝ ((1 - fr.e₀.val - fr.e₂.val) + fr.swapQuad fr.e₁ fr.e₂ a.val)
        (fr.swapQuad fr.e₀ fr.e₂ b.val) := by
  set a02 := fr.swapQuad fr.e₁ fr.e₂ a.val
  have ha0 : fr.e₀.val * a02 = (1 / 2 : ℝ) • a02 := by
    have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val a.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02, a.mul_e0, map_smul] at this
    exact this.symm
  have ha2 : fr.e₂.val * a02 = (1 / 2 : ℝ) • a02 := by
    have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₁.val a.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, a.mul_e1, map_smul] at this
    exact this.symm
  have ha_sq : a02 * a02 = fr.e₀.val + fr.e₂.val := by
    rw [← fr.swapQuad_mul, mul_self_val a, ← norm_def, ha, one_pow, one_smul, map_add,
      fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
      Equiv.swap_apply_left]
  have hb2 : fr.e₂.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
      (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
    have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₀.val b.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, b.mul_e0, map_smul] at this; exact this.symm
  have hb1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₂ b.val =
      (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ b.val := by
    have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₁.val b.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12,
      b.mul_e1, map_smul] at this
    exact this.symm
  exact (fr.exchangeSymm_action_peirceHalf fr.h02 fr.h01 fr.h12.symm ha0 ha2 ha_sq hb2 hb1).1.symm

private theorem conj_cmul_eq_quadOp_of_norm_one {a : CoordAlg fr} (ha : ‖a‖ = 1) (b : CoordAlg fr) :
    (cmul (conj a) b).val =
      fr.swapQuad fr.e₀ fr.e₂
        (CommJordan.quadOp ℝ ((1 - fr.e₀.val - fr.e₂.val) +
            fr.swapQuad fr.e₁ fr.e₂ a.val) b.val) := by
  set a02 := fr.swapQuad fr.e₁ fr.e₂ a.val
  have ha0 : fr.e₀.val * a02 = (1 / 2 : ℝ) • a02 := by
    have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val a.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02, a.mul_e0, map_smul] at this
    exact this.symm
  have ha2 : fr.e₂.val * a02 = (1 / 2 : ℝ) • a02 := by
    have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₁.val a.val
    rw [fr.swapQuad_proj, Equiv.swap_apply_left, a.mul_e1, map_smul] at this
    exact this.symm
  have ha_sq : a02 * a02 = fr.e₀.val + fr.e₂.val := by
    rw [← fr.swapQuad_mul, mul_self_val a, ← norm_def, ha, one_pow, one_smul, map_add,
      fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
      Equiv.swap_apply_left]
  have hact := (fr.exchangeSymm_action_peirceHalf fr.h02.symm fr.h12.symm fr.h01
    ha2 ha0 (by rwa [add_comm]) b.mul_e0 b.mul_e1).1
  rw [sub_sub, add_comm fr.e₂.val fr.e₀.val, ← sub_sub] at hact
  rw [hact, map_smul, fr.swapQuad_mul]
  -- Show `swapQuad e₀ e₂ (swapQuad e₁ e₂ a) = swapQuad e₁ e₂ (swapQuad e₀ e₁ a)` via Weyl group!
  have hperm_eq : fr.swapQuad fr.e₀ fr.e₂ (fr.swapQuad fr.e₁ fr.e₂ a.val) =
      fr.swapQuad fr.e₁ fr.e₂ (conj a).val := by
    set L : List (↥fr.F × ↥fr.F) :=
      [(fr.e₀, fr.e₁), (fr.e₁, fr.e₂), (fr.e₀, fr.e₂), (fr.e₁, fr.e₂)]
    have hL0 : fr.permList L fr.e₀ = fr.e₀ := by
      dsimp only [L]
      simp [Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02]
    have hL1 : fr.permList L fr.e₁ = fr.e₁ := by
      dsimp only [L]
      simp [Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02]
    have hfix := fr.listQuad_eq_of_fix_e0_e1 hL0 hL1 a.mul_e0 a.mul_e1
    simp only [L, CoordFrame.listQuad_cons, CoordFrame.listQuad_nil] at hfix
    have h1 := congrArg (fr.swapQuad fr.e₁ fr.e₂) (congrArg (fr.swapQuad fr.e₀ fr.e₁) hfix)
    rw [fr.swapQuad_involutive, fr.swapQuad_involutive] at h1
    exact h1
  rw [hperm_eq]; rfl

omit [DecidableEq ↥fr.F] in
private lemma eq_norm_smul_unit {a : CoordAlg fr} (ha0 : a ≠ 0) :
    ∃ u : CoordAlg fr, ‖u‖ = 1 ∧ a = ‖a‖ • u := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
  refine ⟨‖a‖⁻¹ • a, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr ha0),
      inv_mul_cancel₀ hna]
  · rw [smul_smul, mul_inv_cancel₀ hna, one_smul]

theorem conj_cmul_cmul (a b : CoordAlg fr) :
    cmul (conj a) (cmul a b) = (‖a‖ ^ 2) • b := by
  by_cases ha0 : a = 0
  · subst ha0; simp [conj_zero, zero_cmul]
  · obtain ⟨u, hnu, ha_eq⟩ := eq_norm_smul_unit ha0
    have hu_id : cmul (conj u) (cmul u b) = b := by
      apply ext
      rw [conj_cmul_eq_quadOp_of_norm_one hnu, cmul_eq_quadOp_of_norm_one hnu]
      set u02 := fr.swapQuad fr.e₁ fr.e₂ u.val
      have hu0 : fr.e₀.val * u02 = (1 / 2 : ℝ) • u02 := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val u.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          u.mul_e0, map_smul] at this
        exact this.symm
      have hu2 : fr.e₂.val * u02 = (1 / 2 : ℝ) • u02 := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₁.val u.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_left, u.mul_e1, map_smul] at this
        exact this.symm
      have hu_sq : u02 * u02 = fr.e₀.val + fr.e₂.val := by
        rw [← fr.swapQuad_mul, mul_self_val u, ← norm_def, hnu, one_pow, one_smul, map_add,
          fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          Equiv.swap_apply_left]
      have htt := (exchangeSymm_props (fr.idem_of fr.e₀) (fr.idem_of fr.e₂) (fr.orth_of fr.h02)
        hu0 hu2 hu_sq).1
      rw [quadOp_symm_involutive htt, fr.swapQuad_involutive]
    calc cmul (conj a) (cmul a b)
        = cmul (conj (‖a‖ • u)) (cmul (‖a‖ • u) b) := by rw [← ha_eq]
      _ = (‖a‖ ^ 2) • b := by
          rw [conj_smul, smul_cmul, smul_cmul, cmul_smul, smul_smul, hu_id, sq]

theorem inner_cmul_cmul_left (a b c : CoordAlg fr) :
    inner ℝ (cmul a b) (cmul a c) = ‖a‖ ^ 2 * inner ℝ b c := by
  by_cases ha0 : a = 0
  · subst ha0; simp [zero_cmul]
  · obtain ⟨u, hnu, ha_eq⟩ := eq_norm_smul_unit ha0
    have hu_inner : inner ℝ (cmul u b) (cmul u c) = inner ℝ b c := by
      set u02 := fr.swapQuad fr.e₁ fr.e₂ u.val
      have hu0 : fr.e₀.val * u02 = (1 / 2 : ℝ) • u02 := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₀.val u.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          u.mul_e0, map_smul] at this
        exact this.symm
      have hu2 : fr.e₂.val * u02 = (1 / 2 : ℝ) • u02 := by
        have := fr.swapQuad_mul fr.e₁ fr.e₂ fr.e₁.val u.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_left, u.mul_e1, map_smul] at this
        exact this.symm
      have hu_sq : u02 * u02 = fr.e₀.val + fr.e₂.val := by
        rw [← fr.swapQuad_mul, mul_self_val u, ← norm_def, hnu, one_pow, one_smul, map_add,
          fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h02,
          Equiv.swap_apply_left]
      obtain ⟨htt, _, hte2, _, htx⟩ :=
        exchangeSymm_props (fr.idem_of fr.e₀) (fr.idem_of fr.e₂) (fr.orth_of fr.h02) hu0 hu2 hu_sq
      set t := (1 - fr.e₀.val - fr.e₂.val) + u02
      have hte1 : CommJordan.quadOp ℝ t fr.e₁.val = fr.e₁.val :=
        htx fr.e₁.val (fr.orth_of fr.h01) (fr.orth_of fr.h12.symm)
      have hprod : (cmul u b).val * (cmul u c).val = inner ℝ b c • (fr.e₀.val + fr.e₁.val) := by
        rw [cmul_eq_quadOp_of_norm_one hnu b, cmul_eq_quadOp_of_norm_one hnu c,
          ← quadOp_symm_mul htt, ← fr.swapQuad_mul, mul_val_eq_inner b c, map_smul, map_smul,
          map_add, fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12, map_add, hte2, hte1]
      rw [inner_def, hprod, minCoeff_smul, minCoeff_add, minCoeff_e0_e0, minCoeff_e0_e1, add_zero,
        mul_one]
    calc inner ℝ (cmul a b) (cmul a c)
        = inner ℝ (cmul (‖a‖ • u) b) (cmul (‖a‖ • u) c) := by rw [← ha_eq]
      _ = ‖a‖ ^ 2 * inner ℝ b c := by
          rw [smul_cmul ‖a‖ u b, smul_cmul ‖a‖ u c, inner_smul_left, inner_smul_right,
            conj_trivial, hu_inner]
          ring

theorem norm_cmul (a b : CoordAlg fr) : ‖cmul a b‖ = ‖a‖ * ‖b‖ := by
  have hsq : ‖cmul a b‖ ^ 2 = (‖a‖ * ‖b‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_cmul_cmul_left, real_inner_self_eq_norm_sq, mul_pow]
  have h1 : 0 ≤ ‖cmul a b‖ := norm_nonneg _
  have h2 : 0 ≤ ‖a‖ * ‖b‖ := by positivity
  nlinarith

theorem inner_cmul_left (a b c : CoordAlg fr) :
    inner ℝ (cmul a b) c = inner ℝ b (cmul (conj a) c) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [conj_zero, zero_cmul]
  · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha0
    have h := inner_cmul_cmul_left (conj a) (cmul a b) c
    rw [conj_cmul_cmul, inner_smul_left, conj_trivial,
      show ‖conj a‖ ^ 2 = ‖a‖ ^ 2 from by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conj_conj]] at h
    exact mul_left_cancel₀ (pow_ne_zero 2 hna) h.symm

theorem inner_cmul_right (a b c : CoordAlg fr) :
    inner ℝ (cmul a b) c = inner ℝ a (cmul c (conj b)) := by
  rw [← inner_conj_conj (cmul a b) c, conj_cmul, inner_cmul_left,
    ← inner_conj_conj a (cmul c (conj b)), conj_cmul, conj_conj]

/-- **Associativity of `CoordAlg fr`** (proved in 15 lines using the fourth minimal projection
`e₃` of the frame). -/
theorem cmul_assoc (a b c : CoordAlg fr) :
    cmul (cmul a b) c = cmul a (cmul b c) := by
  by_cases ha0 : a = 0
  · subst ha0; simp [zero_cmul]
  · obtain ⟨u, hnu, ha_eq⟩ := eq_norm_smul_unit ha0
    suffices hassoc : cmul (cmul u b) c = cmul u (cmul b c) by
      calc cmul (cmul a b) c
          = cmul (cmul (‖a‖ • u) b) c := by rw [← ha_eq]
        _ = ‖a‖ • cmul (cmul u b) c := by rw [smul_cmul ‖a‖ u b, smul_cmul ‖a‖ (cmul u b) c]
        _ = ‖a‖ • cmul u (cmul b c) := by rw [hassoc]
        _ = cmul (‖a‖ • u) (cmul b c) := by rw [smul_cmul ‖a‖ u (cmul b c)]
        _ = cmul a (cmul b c) := by rw [← ha_eq]
    -- Symmetry `s = (1 - e₀ - e₃) + swapQuad e₁ e₃ u` exchanges `e₀ ↔ e₃` and fixes `e₁, e₂`.
    set u03 := fr.swapQuad fr.e₁ fr.e₃ u.val
    have hu0 : fr.e₀.val * u03 = (1 / 2 : ℝ) • u03 := by
      have := fr.swapQuad_mul fr.e₁ fr.e₃ fr.e₀.val u.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h03, u.mul_e0, map_smul] at this
      exact this.symm
    have hu3 : fr.e₃.val * u03 = (1 / 2 : ℝ) • u03 := by
      have := fr.swapQuad_mul fr.e₁ fr.e₃ fr.e₁.val u.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_left, u.mul_e1, map_smul] at this
      exact this.symm
    have hu_sq : u03 * u03 = fr.e₀.val + fr.e₃.val := by
      rw [← fr.swapQuad_mul, mul_self_val u, ← norm_def, hnu, one_pow, one_smul, map_add,
        fr.swapQuad_proj, fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01 fr.h03,
        Equiv.swap_apply_left]
    set s := (1 - fr.e₀.val - fr.e₃.val) + u03
    obtain ⟨hss, _, _, _, hsx⟩ :=
      exchangeSymm_props (fr.idem_of fr.e₀) (fr.idem_of fr.e₃) (fr.orth_of fr.h03) hu0 hu3 hu_sq
    -- `U_s` fixes `e₁, e₂, s_{12}`, hence `swapSymm e₁ e₂`, commuting with `swapQuad e₁ e₂`.
    have hs_fix_12 : ∀ w : M, fr.e₁.val * w = (1 / 2 : ℝ) • w → fr.e₂.val * w = (1 / 2 : ℝ) • w →
        CommJordan.quadOp ℝ s w = w := fun w hw1 hw2 ↦
      hsx w (fr.mul_eq_zero_of_peirceHalf_pair fr.h12 fr.h01.symm fr.h02.symm hw1 hw2)
        (fr.mul_eq_zero_of_peirceHalf_pair fr.h12 fr.h13 fr.h23 hw1 hw2)
    have hs_swap12 : CommJordan.quadOp ℝ s (fr.swapSymm fr.e₁ fr.e₂) = fr.swapSymm fr.e₁ fr.e₂ := by
      rw [fr.swapSymm_of_ne fr.h12]
      obtain ⟨h1, h2, _⟩ := fr.symmFrame_props fr.h12
      rw [map_add, map_sub, map_sub, quadOp_one_apply, hss,
        hsx fr.e₁.val (fr.orth_of fr.h01) (fr.orth_of fr.h13.symm),
        hsx fr.e₂.val (fr.orth_of fr.h02) (fr.orth_of fr.h23.symm),
        hs_fix_12 _ h1 h2]
    have hs_comm_12 : ∀ x : M, CommJordan.quadOp ℝ s (fr.swapQuad fr.e₁ fr.e₂ x) =
        fr.swapQuad fr.e₁ fr.e₂ (CommJordan.quadOp ℝ s x) := fun x ↦ by
      rw [fr.swapQuad_apply, fr.swapQuad_apply]
      have h := CommJordan.quadOp_quadOp_apply ℝ s (fr.swapSymm fr.e₁ fr.e₂)
        (CommJordan.quadOp ℝ s x)
      rw [hs_swap12, quadOp_symm_involutive hss] at h
      exact h.symm
    -- For every `x : CoordAlg fr`, `U_s (swapQuad e₀ e₃ x) = cmul u x`!
    have hs_act : ∀ x : CoordAlg fr,
        CommJordan.quadOp ℝ s (fr.swapQuad fr.e₀ fr.e₃ x.val) = (cmul u x).val := fun x ↦ by
      have hx3 : fr.e₃.val * fr.swapQuad fr.e₀ fr.e₃ x.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₃ x.val := by
        have := fr.swapQuad_mul fr.e₀ fr.e₃ fr.e₀.val x.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_left, x.mul_e0, map_smul] at this; exact this.symm
      have hx1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₃ x.val =
          (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₃ x.val := by
        have := fr.swapQuad_mul fr.e₀ fr.e₃ fr.e₁.val x.val
        rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h13, x.mul_e1,
          map_smul] at this
        exact this.symm
      have hact := (fr.exchangeSymm_action_peirceHalf fr.h03 fr.h01 fr.h13.symm
        hu0 hu3 hu_sq hx3 hx1).1
      rw [hact]
      have h23_fix : fr.swapQuad fr.e₂ fr.e₃ (cmul u x).val = (cmul u x).val :=
        fr.swapQuad_fix_of_orth
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h02 fr.h12
            (cmul u x).mul_e0 (cmul u x).mul_e1)
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h03 fr.h13
            (cmul u x).mul_e0 (cmul u x).mul_e1)
      have hu23 : fr.swapQuad fr.e₂ fr.e₃ u.val = u.val :=
        fr.swapQuad_fix_of_orth
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h02 fr.h12 u.mul_e0 u.mul_e1)
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h03 fr.h13 u.mul_e0 u.mul_e1)
      have hx23 : fr.swapQuad fr.e₂ fr.e₃ x.val = x.val :=
        fr.swapQuad_fix_of_orth
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h02 fr.h12 x.mul_e0 x.mul_e1)
          (fr.mul_eq_zero_of_peirceHalf_pair fr.h01 fr.h03 fr.h13 x.mul_e0 x.mul_e1)
      rw [← h23_fix, val_cmul, map_smul, fr.swapQuad_mul,
        fr.swapQuad_braid fr.e₂ fr.e₃ fr.e₁ fr.e₂ u.val,
        fr.swapQuad_braid fr.e₂ fr.e₃ fr.e₀ fr.e₂ x.val,
        Equiv.swap_apply_of_ne_of_ne fr.h12 fr.h13,
        Equiv.swap_apply_of_ne_of_ne fr.h02 fr.h03, Equiv.swap_apply_left, hu23, hx23]
    -- Apply `U_s` to `swapQuad e₀ e₃ (cmul b c)`!
    apply ext
    have hc2 : fr.e₂.val * fr.swapQuad fr.e₀ fr.e₂ c.val =
        (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ c.val := by
      have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₀.val c.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_left, c.mul_e0, map_smul] at this; exact this.symm
    have hc1 : fr.e₁.val * fr.swapQuad fr.e₀ fr.e₂ c.val =
        (1 / 2 : ℝ) • fr.swapQuad fr.e₀ fr.e₂ c.val := by
      have := fr.swapQuad_mul fr.e₀ fr.e₂ fr.e₁.val c.val
      rw [fr.swapQuad_proj, Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h12, c.mul_e1,
        map_smul] at this
      exact this.symm
    have hc_fix03 : fr.swapQuad fr.e₀ fr.e₃ (fr.swapQuad fr.e₀ fr.e₂ c.val) =
        fr.swapQuad fr.e₀ fr.e₂ c.val :=
      fr.swapQuad_fix_of_orth
        (fr.mul_eq_zero_of_peirceHalf_pair fr.h12 fr.h01.symm fr.h02.symm hc1 hc2)
        (fr.mul_eq_zero_of_peirceHalf_pair fr.h12 fr.h13 fr.h23 hc1 hc2)
    have h03_bc : fr.swapQuad fr.e₀ fr.e₃ (cmul b c).val =
        (2 : ℝ) • (fr.swapQuad fr.e₁ fr.e₂ (fr.swapQuad fr.e₀ fr.e₃ b.val) *
          fr.swapQuad fr.e₀ fr.e₂ c.val) := by
      rw [val_cmul, map_smul, fr.swapQuad_mul, fr.swapQuad_braid fr.e₀ fr.e₃ fr.e₁ fr.e₂ b.val,
        Equiv.swap_apply_of_ne_of_ne fr.h01.symm fr.h13,
        Equiv.swap_apply_of_ne_of_ne fr.h02.symm fr.h23, hc_fix03]
    calc (cmul (cmul u b) c).val
        = (2 : ℝ) • (fr.swapQuad fr.e₁ fr.e₂
            (CommJordan.quadOp ℝ s (fr.swapQuad fr.e₀ fr.e₃ b.val)) *
            fr.swapQuad fr.e₀ fr.e₂ c.val) := by rw [val_cmul, hs_act b]
      _ = (2 : ℝ) • (CommJordan.quadOp ℝ s
            (fr.swapQuad fr.e₁ fr.e₂ (fr.swapQuad fr.e₀ fr.e₃ b.val)) *
            CommJordan.quadOp ℝ s (fr.swapQuad fr.e₀ fr.e₂ c.val)) := by
            rw [hs_comm_12, hs_fix_12 _ hc1 hc2]
      _ = CommJordan.quadOp ℝ s (fr.swapQuad fr.e₀ fr.e₃ (cmul b c).val) := by
            rw [h03_bc, map_smul, quadOp_symm_mul hss]
      _ = (cmul u (cmul b c)).val := hs_act (cmul b c)

/-- Pack `fr.transport f g w` as an element of `CoordAlg fr` when `w ∈ M_{f, g}`. -/
def ofTransport {f g : ↥fr.F} (hfg : f ≠ g) {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) : CoordAlg fr :=
  ⟨fr.transport f g w, (fr.transport_mem_e0_e1 hfg hfw hgw).1,
    (fr.transport_mem_e0_e1 hfg hfw hgw).2⟩

@[simp] theorem val_ofTransport {f g : ↥fr.F} (hfg : f ≠ g) {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    (ofTransport hfg hfw hgw).val = fr.transport f g w := by rfl

/-- **Product transport law**: for pairwise distinct `f, g, h ∈ F`, `w ∈ M_{f, g}`, and
`z ∈ M_{g, h}`, `Φ f h (2 • (w * z)) = Φ f g w ⋆ Φ g h z`. -/
theorem transport_two_mul {f g h : ↥fr.F} (hfg : f ≠ g) (hgh : g ≠ h) (hfh : f ≠ h)
    {w z : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w)
    (hgz : g.val * z = (1 / 2 : ℝ) • z) (hhz : h.val * z = (1 / 2 : ℝ) • z) :
    fr.transport f h ((2 : ℝ) • (w * z)) =
      (cmul (ofTransport hfg hfw hgw) (ofTransport hgh hgz hhz)).val := by
  have hstep : ∀ (f' g' h' : ↥fr.F) (hf'g' : f' ≠ g') (hg'h' : g' ≠ h') (hf'h' : f' ≠ h')
      (w' z' : M)
      (hfw' : f'.val * w' = (1 / 2 : ℝ) • w') (hgw' : g'.val * w' = (1 / 2 : ℝ) • w')
      (hgz' : g'.val * z' = (1 / 2 : ℝ) • z') (hhz' : h'.val * z' = (1 / 2 : ℝ) • z')
      (p q : ↥fr.F),
      let τ := Equiv.swap p q
      (fr.transport (τ f') (τ h') ((2 : ℝ) • (fr.swapQuad p q w' * fr.swapQuad p q z')) =
        (cmul (ofTransport (fun he ↦ hf'g' (τ.injective he))
          (by have := fr.swapQuad_mul p q f'.val w'; rw [fr.swapQuad_proj, hfw', map_smul] at this
              exact this.symm)
          (by have := fr.swapQuad_mul p q g'.val w'; rw [fr.swapQuad_proj, hgw', map_smul] at this
              exact this.symm))
          (ofTransport (fun he ↦ hg'h' (τ.injective he))
          (by have := fr.swapQuad_mul p q g'.val z'; rw [fr.swapQuad_proj, hgz', map_smul] at this
              exact this.symm)
          (by have := fr.swapQuad_mul p q h'.val z'; rw [fr.swapQuad_proj, hhz', map_smul] at this
              exact this.symm))).val) →
      fr.transport f' h' ((2 : ℝ) • (w' * z')) =
        (cmul (ofTransport hf'g' hfw' hgw') (ofTransport hg'h' hgz' hhz')).val := by
    intro f' g' h' hf'g' hg'h' hf'h' w' z' hfw' hgw' hgz' hhz' p q τ hrec
    have hwz_f : f'.val * ((2 : ℝ) • (w' * z')) = (1 / 2 : ℝ) • ((2 : ℝ) • (w' * z')) := by
      have hf'z : f'.val * z' = 0 :=
        fr.mul_eq_zero_of_peirceHalf_pair hg'h' hf'g'.symm hf'h'.symm hgz' hhz'
      have h1 := (CommJordan.mem_peirceHalf_iff ℝ).mp
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of f')
          ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa only [invOf_eq_inv, one_div] using hfw'))
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hf'z))
      rw [invOf_eq_inv, ← one_div] at h1
      rw [mul_smul_comm, h1, smul_comm]
    have hwz_h : h'.val * ((2 : ℝ) • (w' * z')) = (1 / 2 : ℝ) • ((2 : ℝ) • (w' * z')) := by
      have hh'w : h'.val * w' = 0 :=
        fr.mul_eq_zero_of_peirceHalf_pair hf'g' hf'h' hg'h' hfw' hgw'
      have h1 := (CommJordan.mem_peirceHalf_iff ℝ).mp
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of h')
          ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa only [invOf_eq_inv, one_div] using hhz'))
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hh'w))
      rw [invOf_eq_inv, ← one_div, mul_comm z' w'] at h1
      rw [mul_smul_comm, h1, smul_comm]
    have hL := fr.transport_equivariant p q hf'h' hwz_f hwz_h
    rw [map_smul, fr.swapQuad_mul] at hL
    have hA : ofTransport (fun he ↦ hf'g' (τ.injective he))
        (by have := fr.swapQuad_mul p q f'.val w'; rw [fr.swapQuad_proj, hfw', map_smul] at this
            exact this.symm)
        (by have := fr.swapQuad_mul p q g'.val w'; rw [fr.swapQuad_proj, hgw', map_smul] at this
            exact this.symm) = ofTransport hf'g' hfw' hgw' :=
      ext (fr.transport_equivariant p q hf'g' hfw' hgw')
    have hB : ofTransport (fun he ↦ hg'h' (τ.injective he))
        (by have := fr.swapQuad_mul p q g'.val z'; rw [fr.swapQuad_proj, hgz', map_smul] at this
            exact this.symm)
        (by have := fr.swapQuad_mul p q h'.val z'; rw [fr.swapQuad_proj, hhz', map_smul] at this
            exact this.symm) = ofTransport hg'h' hgz' hhz' :=
      ext (fr.transport_equivariant p q hg'h' hgz' hhz')
    rw [hA, hB] at hrec
    rw [← hL, hrec]
  apply hstep f g h hfg hgh hfh w z hfw hgw hgz hhz f fr.e₀
  set g₁ := Equiv.swap f fr.e₀ g
  set h₁ := Equiv.swap f fr.e₀ h
  set w₁ := fr.swapQuad f fr.e₀ w
  set z₁ := fr.swapQuad f fr.e₀ z
  have hf1_eq : Equiv.swap f fr.e₀ f = fr.e₀ := Equiv.swap_apply_left f fr.e₀
  have hg₁0 : fr.e₀ ≠ g₁ := fun he ↦ hfg (by
    have := congrArg (Equiv.swap f fr.e₀) he; simpa [g₁] using this)
  have hg₁h₁ : g₁ ≠ h₁ := fun he ↦ hgh ((Equiv.swap f fr.e₀).injective he)
  have hh₁0 : fr.e₀ ≠ h₁ := fun he ↦ hfh (by
    have := congrArg (Equiv.swap f fr.e₀) he; simpa [h₁] using this)
  have hw1_0 : fr.e₀.val * w₁ = (1 / 2 : ℝ) • w₁ := by
    have := fr.swapQuad_mul f fr.e₀ f.val w
    rw [fr.swapQuad_proj, hf1_eq, hfw, map_smul] at this; exact this.symm
  have hw1_g : g₁.val * w₁ = (1 / 2 : ℝ) • w₁ := by
    have := fr.swapQuad_mul f fr.e₀ g.val w
    rw [fr.swapQuad_proj, hgw, map_smul] at this; exact this.symm
  have hz1_g : g₁.val * z₁ = (1 / 2 : ℝ) • z₁ := by
    have := fr.swapQuad_mul f fr.e₀ g.val z
    rw [fr.swapQuad_proj, hgz, map_smul] at this; exact this.symm
  have hz1_h : h₁.val * z₁ = (1 / 2 : ℝ) • z₁ := by
    have := fr.swapQuad_mul f fr.e₀ h.val z
    rw [fr.swapQuad_proj, hhz, map_smul] at this; exact this.symm
  simp only [hf1_eq]
  apply hstep fr.e₀ g₁ h₁ hg₁0 hg₁h₁ hh₁0 w₁ z₁ hw1_0 hw1_g hz1_g hz1_h g₁ fr.e₂
  set h₂ := Equiv.swap g₁ fr.e₂ h₁
  set w₂ := fr.swapQuad g₁ fr.e₂ w₁
  set z₂ := fr.swapQuad g₁ fr.e₂ z₁
  have he0_eq : Equiv.swap g₁ fr.e₂ fr.e₀ = fr.e₀ :=
    Equiv.swap_apply_of_ne_of_ne hg₁0 fr.h02
  have hg2_eq : Equiv.swap g₁ fr.e₂ g₁ = fr.e₂ := Equiv.swap_apply_left g₁ fr.e₂
  have hh₂0 : fr.e₀ ≠ h₂ := fun he ↦ hh₁0 (by
    have := congrArg (Equiv.swap g₁ fr.e₂) he
    simpa [h₂, he0_eq] using this)
  have hh₂2 : fr.e₂ ≠ h₂ := fun he ↦ hg₁h₁ (by
    have := congrArg (Equiv.swap g₁ fr.e₂) he
    simpa [h₂, hg2_eq] using this)
  have hw2_0 : fr.e₀.val * w₂ = (1 / 2 : ℝ) • w₂ := by
    have := fr.swapQuad_mul g₁ fr.e₂ fr.e₀.val w₁
    rw [fr.swapQuad_proj, he0_eq, hw1_0, map_smul] at this; exact this.symm
  have hw2_2 : fr.e₂.val * w₂ = (1 / 2 : ℝ) • w₂ := by
    have := fr.swapQuad_mul g₁ fr.e₂ g₁.val w₁
    rw [fr.swapQuad_proj, hg2_eq, hw1_g, map_smul] at this; exact this.symm
  have hz2_2 : fr.e₂.val * z₂ = (1 / 2 : ℝ) • z₂ := by
    have := fr.swapQuad_mul g₁ fr.e₂ g₁.val z₁
    rw [fr.swapQuad_proj, hg2_eq, hz1_g, map_smul] at this; exact this.symm
  have hz2_h : h₂.val * z₂ = (1 / 2 : ℝ) • z₂ := by
    have := fr.swapQuad_mul g₁ fr.e₂ h₁.val z₁
    rw [fr.swapQuad_proj, hz1_h, map_smul] at this; exact this.symm
  simp only [he0_eq, hg2_eq]
  apply hstep fr.e₀ fr.e₂ h₂ fr.h02 hh₂2 hh₂0 w₂ z₂ hw2_0 hw2_2 hz2_2 hz2_h h₂ fr.e₁
  have he0_eq' : Equiv.swap h₂ fr.e₁ fr.e₀ = fr.e₀ :=
    Equiv.swap_apply_of_ne_of_ne hh₂0 fr.h01
  have he2_eq' : Equiv.swap h₂ fr.e₁ fr.e₂ = fr.e₂ :=
    Equiv.swap_apply_of_ne_of_ne hh₂2 fr.h12.symm
  have hh3_eq : Equiv.swap h₂ fr.e₁ h₂ = fr.e₁ := Equiv.swap_apply_left h₂ fr.e₁
  simp only [he0_eq', he2_eq', hh3_eq]
  -- Base case `(e₀, e₂, e₁)`!
  rw [fr.transport_e0_e1, val_cmul]
  change (2 : ℝ) • (_ * _) =
    (2 : ℝ) • (fr.swapQuad fr.e₁ fr.e₂ (fr.transport fr.e₀ fr.e₂ _) *
      fr.swapQuad fr.e₀ fr.e₂ (fr.transport fr.e₂ fr.e₁ _))
  rw [fr.transport_e0_e2, fr.transport_e2_e1, fr.swapQuad_involutive, fr.swapQuad_involutive]

/-- Inner product of transported off-diagonal elements equals `minCoeff hf (w * z)`. -/
theorem inner_ofTransport {f g : ↥fr.F} (hfg : f ≠ g) {w z : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w)
    (hfz : f.val * z = (1 / 2 : ℝ) • z) (hgz : g.val * z = (1 / 2 : ℝ) • z) :
    inner ℝ (ofTransport hfg hfw hgw) (ofTransport hfg hfz hgz) =
      minCoeff (fr.min_of f) (w * z) := by
  have h1 : CommJordan.quadOp ℝ fr.e₀.val
      (fr.transport f g w * fr.transport f g z) =
      minCoeff (fr.min_of f) (w * z) • fr.e₀.val := by
    have hq := quadOp_eq_minCoeff (fr.min_of f) (w * z)
    have htr := congrArg (fr.transport f g) hq
    rw [fr.transport_apply, fr.transport_apply] at htr
    rw [fr.transport_apply, fr.transport_apply]
    have hcomp_mul : ∀ x y : M,
        fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ (x * y)) =
        fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ x) *
          fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ y) := fun x y ↦ by
      rw [fr.swapQuad_mul, fr.swapQuad_mul]
    have hcomp_f :
        fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ f.val) = fr.e₀.val := by
      have hg'0 : Equiv.swap f fr.e₀ g ≠ fr.e₀ := fun h ↦ hfg (by
        have := congrArg (Equiv.swap f fr.e₀) h; simpa using this.symm)
      rw [fr.swapQuad_proj, Equiv.swap_apply_left, fr.swapQuad_proj,
        Equiv.swap_apply_of_ne_of_ne hg'0.symm fr.h01]
    have hcomp_quad : fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁
        (fr.swapQuad f fr.e₀ (CommJordan.quadOp ℝ f.val (w * z))) =
        CommJordan.quadOp ℝ fr.e₀.val
          (fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ w) *
            fr.swapQuad (Equiv.swap f fr.e₀ g) fr.e₁ (fr.swapQuad f fr.e₀ z)) := by
      rw [CommJordan.quadOp_apply, map_sub, map_smul, map_sub, map_smul,
        hcomp_mul, hcomp_mul, hcomp_mul, hcomp_mul, hcomp_mul, hcomp_mul,
        hcomp_f, CommJordan.quadOp_apply]
    rw [hcomp_quad, map_smul, map_smul, hcomp_f] at htr
    exact htr
  rw [inner_def]
  have h2 := quadOp_eq_minCoeff (fr.min_of fr.e₀)
    ((ofTransport hfg hfw hgw).val * (ofTransport hfg hfz hgz).val)
  change CommJordan.quadOp ℝ fr.e₀.val (fr.transport f g w * fr.transport f g z) =
    minCoeff (fr.min_of fr.e₀) _ • fr.e₀.val at h2
  rw [h1] at h2
  have hsub : (minCoeff (fr.min_of fr.e₀)
      ((ofTransport hfg hfw hgw).val * (ofTransport hfg hfz hgz).val) -
      minCoeff (fr.min_of f) (w * z)) • fr.e₀.val = 0 := by
    rw [sub_smul, ← h2, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (fr.min_of fr.e₀).2.1)

end CoordAlg

end PaperLib.JBAlgebra.TypeIFactorCoordAlg

end
