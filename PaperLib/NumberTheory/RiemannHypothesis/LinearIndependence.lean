module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Data.Rat.Cast.Defs
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic

/-!
# Linear Independence Conjecture for Zeros of the Riemann Zeta Function

This module defines `RiemannZeta.HomogeneousLinearIndependenceConjecture`, the classical
homogeneous Linear Independence Conjecture (Wintner 1941; Ingham 1942) asserting that the positive
ordinates `γ > 0` of critical-line zeros `1/2 + iγ` of the Riemann zeta function are linearly
independent over `ℚ`, together with its strictly stronger inhomogeneous counterpart
`RiemannZeta.LinearIndependenceConjecture`, which adjoins `1` to the positive ordinates, and
proves foundational algebraic consequences of the inhomogeneous form:

1. `RiemannZeta.LinearIndependenceConjecture.to_homogeneous`: the inhomogeneous conjecture implies
   the classical homogeneous conjecture.
2. `RiemannZeta.LinearIndependenceConjecture.ordinate_irrational`: no ordinate `γ` of a
   critical-line zero `1/2 + iγ` is rational.
3. `RiemannZeta.LinearIndependenceConjecture.sub_ne_rat`: no difference `γ₂ - γ₁` between
   ordinates of critical-line zeros `1/2 + iγ₁` and `1/2 + iγ₂` is a nonzero rational.
4. `RiemannZeta.not_linearIndependenceConjecture_of_rat_sub`: contrapositive refutation whenever
   two critical-line zero ordinates differ by a nonzero rational.

## Main declarations

* `RiemannZeta.HomogeneousLinearIndependenceConjecture`: classical Wintner–Ingham linear
  independence conjecture over `ℚ` for the positive critical-line zero ordinates.
* `RiemannZeta.LinearIndependenceConjecture`: inhomogeneous linear independence conjecture
  over `ℚ` for `1` together with the positive critical-line zero ordinates.
* `RiemannZeta.linearIndependenceConjecture_def`, `RiemannZeta.linearIndependenceConjecture_iff`:
  definitional unfolding lemmas.
* `RiemannZeta.LinearIndependenceConjecture.to_homogeneous`: implies the homogeneous form.
* `RiemannZeta.LinearIndependenceConjecture.ordinate_irrational`: irrationality of every
  critical-line zero ordinate.
* `RiemannZeta.LinearIndependenceConjecture.sub_ne_rat`: non-existence of nonzero rational gaps
  between critical-line zero ordinates.
* `RiemannZeta.not_linearIndependenceConjecture_of_rat_sub`: refutation lemma from a rational gap.

## References

* William D. Banks, *Shifting the ordinates of zeros of the Riemann zeta function*,
  arXiv:2405.11084 (2024) (source licensed under CC BY 4.0).
-/

namespace RiemannZeta

/-- The homogeneous Linear Independence Conjecture (Wintner 1941; Ingham 1942): the positive
ordinates `γ > 0` of zeros `1/2 + iγ` of the Riemann zeta function are linearly independent
over `ℚ`. -/
@[expose] public def HomogeneousLinearIndependenceConjecture : Prop :=
  LinearIndependent ℚ
    (Subtype.val :
      {γ : ℝ // 0 < γ ∧ riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} → ℝ)

/-- The inhomogeneous Linear Independence Conjecture: the number `1` together with the positive
ordinates `γ > 0` of zeros `1/2 + iγ` of the Riemann zeta function are linearly independent
over `ℚ`. This strictly strengthens `HomogeneousLinearIndependenceConjecture`. -/
@[expose] public def LinearIndependenceConjecture : Prop :=
  LinearIndependent ℚ
    (Option.elim' (1 : ℝ)
      (Subtype.val :
        {γ : ℝ // 0 < γ ∧ riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} → ℝ))

/-- Definitional unfolding of `LinearIndependenceConjecture`. -/
public theorem linearIndependenceConjecture_def :
    LinearIndependenceConjecture =
      LinearIndependent ℚ
        (Option.elim' (1 : ℝ)
          (Subtype.val :
            {γ : ℝ // 0 < γ ∧ riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} → ℝ)) :=
  rfl

/-- Logical equivalence unfolding `LinearIndependenceConjecture`. -/
public theorem linearIndependenceConjecture_iff :
    LinearIndependenceConjecture ↔
      LinearIndependent ℚ
        (Option.elim' (1 : ℝ)
          (Subtype.val :
            {γ : ℝ // 0 < γ ∧ riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0} → ℝ)) :=
  Iff.rfl

/-- The inhomogeneous linear independence conjecture implies the homogeneous Wintner–Ingham
linear independence conjecture for the positive critical-line zero ordinates. -/
public theorem LinearIndependenceConjecture.to_homogeneous
    (hLIC : LinearIndependenceConjecture) :
    HomogeneousLinearIndependenceConjecture :=
  hLIC.comp Option.some (fun _ _ h ↦ by cases h; rfl)

private abbrev PosCritOrdinate : Type :=
  {γ : ℝ // 0 < γ ∧ riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0}

private theorem riemannZeta_half_ne_zero : riemannZeta (1 / 2 : ℂ) ≠ 0 := by
  have hlt := TauCeti.riemannZeta_lt_zero (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  intro h0
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [hhalf, h0] at hlt
  norm_num at hlt

private theorem riemannZeta_half_sub_mul_I_eq_zero {γ : ℝ}
    (hγ : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) :
    riemannZeta ((1 / 2 : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I) = 0 := by
  have hconj :
      starRingEnd ℂ ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) =
        (1 / 2 : ℂ) + ((-γ : ℝ) : ℂ) * Complex.I := by
    simp [Complex.conj_ofReal, map_ofNat]
  rw [← hconj, riemannZeta_conj, hγ, map_zero]

private theorem ordinate_ne_zero {γ : ℝ}
    (hγ : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) : γ ≠ 0 := by
  intro h0
  rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at hγ
  exact riemannZeta_half_ne_zero hγ

/-- Under `LinearIndependenceConjecture`, no ordinate `γ` of a critical-line zero `1/2 + iγ` is a
rational number. -/
public theorem LinearIndependenceConjecture.ordinate_irrational
    (hLIC : LinearIndependenceConjecture) {γ : ℝ}
    (hγ : riemannZeta ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) = 0) (q : ℚ) :
    γ ≠ (q : ℝ) := by
  intro hq
  have hγ_ne : γ ≠ 0 := ordinate_ne_zero hγ
  suffices hpos : ∀ u : ℝ, 0 < u →
      riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I) = 0 → ∀ r : ℚ, u ≠ (r : ℝ) by
    rcases lt_or_gt_of_ne hγ_ne with hlt | hgt
    · exact hpos (-γ) (neg_pos.mpr hlt) (riemannZeta_half_sub_mul_I_eq_zero hγ) (-q)
        (by push_cast; linarith)
    · exact hpos γ hgt hγ q hq
  intro u hu hu_zero r hur
  let x : PosCritOrdinate := ⟨u, hu, hu_zero⟩
  have hrel : r • Option.elim' (1 : ℝ) Subtype.val (none : Option PosCritOrdinate) +
      (-1 : ℚ) • Option.elim' (1 : ℝ) Subtype.val (some x) = 0 := by
    simp only [Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one, Rat.cast_neg,
      Rat.cast_one, neg_one_mul, x]
    linarith
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (hLIC.comp (fun b : Bool ↦ cond b (none : Option PosCritOrdinate) (some x))
      (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢)))
    (fun b : Bool ↦ cond b r (-1))
    (by simpa [Fintype.sum_bool] using hrel) true
  simp only [Bool.cond_true] at hcoeff
  have hr0 : (r : ℝ) = 0 := by exact_mod_cast hcoeff
  linarith

/-- Under `LinearIndependenceConjecture`, the difference `γ₂ - γ₁` of ordinates of two
critical-line zeros `1/2 + iγ₁` and `1/2 + iγ₂` is never a nonzero rational number. -/
public theorem LinearIndependenceConjecture.sub_ne_rat
    (hLIC : LinearIndependenceConjecture) {γ₁ γ₂ : ℝ}
    (hγ₁ : riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0)
    (hγ₂ : riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0)
    {q : ℚ} (hq : q ≠ 0) :
    γ₂ - γ₁ ≠ (q : ℝ) := by
  intro hsub
  have h1_ne : γ₁ ≠ 0 := ordinate_ne_zero hγ₁
  have h2_ne : γ₂ ≠ 0 := ordinate_ne_zero hγ₂
  have hpos_pair : ∀ (u₁ u₂ : ℝ) (c₁ c₂ : ℚ),
      0 < u₁ → riemannZeta ((1 / 2 : ℂ) + (u₁ : ℂ) * Complex.I) = 0 →
      0 < u₂ → riemannZeta ((1 / 2 : ℂ) + (u₂ : ℂ) * Complex.I) = 0 →
      (q : ℝ) + (c₁ : ℝ) * u₁ + (c₂ : ℝ) * u₂ ≠ 0 := by
    intro u₁ u₂ c₁ c₂ hu₁ hzu₁ hu₂ hzu₂ hlin
    by_cases hu_eq : u₁ = u₂
    · subst hu_eq
      let x : PosCritOrdinate := ⟨u₁, hu₁, hzu₁⟩
      have hrel : q • Option.elim' (1 : ℝ) Subtype.val (none : Option PosCritOrdinate) +
          (c₁ + c₂) • Option.elim' (1 : ℝ) Subtype.val (some x) = 0 := by
        simp only [Option.elim'_none, Option.elim'_some, Rat.smul_def, mul_one, Rat.cast_add, x]
        linarith
      have hcoeff := (Fintype.linearIndependent_iff.mp
        (hLIC.comp (fun b : Bool ↦ cond b (none : Option PosCritOrdinate) (some x))
          (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢)))
        (fun b : Bool ↦ cond b q (c₁ + c₂))
        (by simpa [Fintype.sum_bool] using hrel) true
      simp only [Bool.cond_true] at hcoeff
      exact hq hcoeff
    · let x₁ : PosCritOrdinate := ⟨u₁, hu₁, hzu₁⟩
      let x₂ : PosCritOrdinate := ⟨u₂, hu₂, hzu₂⟩
      have hx12 : x₁ ≠ x₂ := fun h ↦ hu_eq (congrArg Subtype.val h)
      let f : Fin 3 → Option PosCritOrdinate := ![none, some x₁, some x₂]
      have hf_inj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f, hx12, hx12.symm] at hij ⊢
      have hrel : ∑ i : Fin 3, (![q, c₁, c₂] i) • Option.elim' (1 : ℝ) Subtype.val (f i) = 0 := by
        simp only [Fin.sum_univ_three, f, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
          Fin.succ_zero_eq_one, Option.elim'_none, Option.elim'_some, Rat.smul_def,
          mul_one, x₁, x₂]
        linarith
      have hcoeff := (Fintype.linearIndependent_iff.mp (hLIC.comp f hf_inj))
        ![q, c₁, c₂] hrel 0
      simp only [Matrix.cons_val_zero] at hcoeff
      exact hq hcoeff
  rcases lt_or_gt_of_ne h1_ne with h1_neg | h1_pos <;>
    rcases lt_or_gt_of_ne h2_ne with h2_neg | h2_pos
  · exact hpos_pair (-γ₁) (-γ₂) (-1) 1 (neg_pos.mpr h1_neg)
      (riemannZeta_half_sub_mul_I_eq_zero hγ₁) (neg_pos.mpr h2_neg)
      (riemannZeta_half_sub_mul_I_eq_zero hγ₂) (by push_cast; linarith)
  · exact hpos_pair (-γ₁) γ₂ (-1) (-1) (neg_pos.mpr h1_neg)
      (riemannZeta_half_sub_mul_I_eq_zero hγ₁) h2_pos hγ₂ (by push_cast; linarith)
  · exact hpos_pair γ₁ (-γ₂) 1 1 h1_pos hγ₁ (neg_pos.mpr h2_neg)
      (riemannZeta_half_sub_mul_I_eq_zero hγ₂) (by push_cast; linarith)
  · exact hpos_pair γ₁ γ₂ 1 (-1) h1_pos hγ₁ h2_pos hγ₂ (by push_cast; linarith)

/-- Contrapositive witness: if two critical-line zeros `1/2 + iγ₁` and `1/2 + iγ₂` satisfy
`γ₂ - γ₁ = q` for a nonzero rational `q`, then `LinearIndependenceConjecture` is false. -/
public theorem not_linearIndependenceConjecture_of_rat_sub {γ₁ γ₂ : ℝ}
    (hγ₁ : riemannZeta ((1 / 2 : ℂ) + (γ₁ : ℂ) * Complex.I) = 0)
    (hγ₂ : riemannZeta ((1 / 2 : ℂ) + (γ₂ : ℂ) * Complex.I) = 0)
    {q : ℚ} (hq : q ≠ 0) (hsub : γ₂ - γ₁ = (q : ℝ)) :
    ¬ LinearIndependenceConjecture :=
  fun hLIC ↦ hLIC.sub_ne_rat hγ₁ hγ₂ hq hsub

end RiemannZeta
