/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

/- Source paper attribution (adapted work):
Stephen Griffeth, The n! theorem via quaternionic rotation of Cherednik algebras,
https://arxiv.org/abs/2611.27113v2 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted to the real regular representation and the bigraded character calculation.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.DunklOpdam
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
import Mathlib.Algebra.Order.Star.Real

/-!
# Scalar action of the Cherednik centre

A trace argument of Etingof shows that a commuting operator has trace zero against
every nonidentity permutation. For a tuple with vanishing moment map the commutant
is closed under transpose. Applying the trace argument to `Tᵀ * T` shows that the
invariant line detects every operator in the commutant.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, §4.1.
-/

public section

open Equiv Finset Matrix

namespace PaperLib.GarsiaHaiman

namespace CherednikPair

universe u

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {X Y : ι → Matrix (Perm ι) (Perm ι) ℝ}
  (h : CherednikPair regularMatrix X Y)

include h in
private theorem trace_move {A : Matrix (Perm ι) (Perm ι) ℝ}
    (ha : ∀ i, Commute A (X i)) {σ : Perm ι} (hσ : σ ≠ 1) :
    trace (regularMatrix σ * A) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, i ≠ σ i := by
    by_contra! hfix
    exact hσ (Equiv.ext fun j ↦ (hfix j).symm)
  let τ := swap i (σ i) * σ
  have hτ : τ i = i := swap_apply_right _ _
  have hc : Commute (regularMatrix τ * A) (X i) :=
    Commute.mul_left (by rw [Commute, SemiconjBy, h.permX, hτ]) (ha i)
  have hs : regularMatrix σ = (X i * Y (σ i) - Y (σ i) * X i) * regularMatrix τ := by
    rw [h.off i _ hi, ← map_mul, show swap i (σ i) * τ = σ from swap_mul_self_mul _ _ _]
  rw [hs, Matrix.mul_assoc, sub_mul, trace_sub, trace_mul_cycle (X i),
    hc.eq, trace_mul_cycle (X i) (regularMatrix τ * A), sub_self]

include h in
private theorem zero_of_kill_invariants (hz : moment (Sum.elim X Y) = 0)
    {T : Matrix (Perm ι) (Perm ι) ℝ} (hx : ∀ i, Commute T (X i))
    (hy : ∀ i, Commute T (Y i)) (ht : T *ᵥ 1 = 0) : T = 0 := by
  have hc (i : ι) : Commute (Tᵀ * T) (X i) :=
    Commute.mul_left (commute_transpose_of_moment_eq_zero hz
      (Sum.rec hx hy) (.inl i)) (hx i)
  have he : T * (∑ σ : Perm ι, regularMatrix σ) = 0 := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec, sum_regularMatrix_mulVec, mulVec_smul, ht, smul_zero, zero_mulVec]
  have htr := congrArg (fun M ↦ trace (Tᵀ * M)) he
  rw [← Matrix.mul_assoc, mul_zero, trace_zero, Finset.mul_sum, trace_sum,
    sum_eq_single_of_mem 1 (mem_univ _) (fun σ _ hσ ↦
      (trace_mul_comm _ _).trans (h.trace_move hc hσ)), map_one, mul_one] at htr
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp
    (by rw [conjTranspose_eq_transpose_of_trivial, htr])

include h in
/-- Each power sum acts by a scalar in the regular model. -/
theorem powerSum_scalar (hz : moment (Sum.elim X Y) = 0) (k : ℕ) :
    ∃ c : ℝ, ∀ {α : Type u} [LinearOrder α] {r : ι → α}, Function.Injective r →
      ∑ i, dunklOpdam regularMatrix X Y i (univ.filter fun j ↦ r j < r i) ^ k =
        c • (1 : Matrix (Perm ι) (Perm ι) ℝ) := by
  let e := Fintype.equivFin ι
  let A := ∑ i, dunklOpdam regularMatrix X Y i (univ.filter fun j ↦ e j < e i) ^ k
  let c := (A *ᵥ 1) 1
  have he : A *ᵥ 1 = c • (1 : Perm ι → ℝ) := by
    ext σ
    have hc : Commute (regularMatrix σ) A := h.commute_powerSum_perm k e.injective σ
    have ht := congrArg (fun M ↦ (M *ᵥ (1 : Perm ι → ℝ)) σ) hc.eq
    rw [← mulVec_mulVec, ← mulVec_mulVec, regularMatrix_mulVec, regularMatrix_mulVec] at ht
    simpa [c, Pi.one_def] using ht.symm
  have hx (i : ι) : Commute (A - c • 1) (X i) :=
    (h.commute_powerSum_X k e.injective i).sub_left ((Commute.one_left _).smul_left _)
  have hy (i : ι) : Commute (A - c • 1) (Y i) :=
    (h.commute_powerSum_Y k e.injective i).sub_left ((Commute.one_left _).smul_left _)
  refine ⟨c, fun {α} _ {r} hr ↦ (h.powerSum_eq k hr e.injective).trans ?_⟩
  apply sub_eq_zero.mp
  exact h.zero_of_kill_invariants hz hx hy
    (by rw [sub_mulVec, he, smul_mulVec, one_mulVec, sub_self])

end CherednikPair
end PaperLib.GarsiaHaiman
