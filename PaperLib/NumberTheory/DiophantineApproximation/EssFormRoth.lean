/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Dehomogenize
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Hyperplane
public import TauCeti.RingTheory.MvPolynomial.FormIndex.Specialization

import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma.Hyperplane

/-!
# Linear-Form Roth's Lemma

This module provides the canonical multihomogeneous linear-form Roth's lemma
(`PaperLib.NumberTheory.DiophantineApproximation.formIndex_le_of_isMultiHomogeneous_logHeight_le`),
bounding the index `MvPolynomial.formIndex d M P` of a nonzero multihomogeneous polynomial `P` in
`m ≥ 1` blocks of `N ≥ 2` variables along linear forms `M h` over a number field `K` by reduction
to `MvPolynomial.formIndex_le_of_degree_ratio` (in
`TauCeti.NumberTheory.DiophantineApproximation.Subspace.GeneralizedRothLemma`), together with the
backward-compatible `TauCeti.formIndex_le_of_logHeight_le` and
`TauCeti.formIndex_le_of_logHeight_le_sigma` wrappers.

## Main results

* `PaperLib.NumberTheory.DiophantineApproximation.formIndex_le_of_isMultiHomogeneous_logHeight_le`:
  Sharp `(N - 1)`-normalized multihomogeneous linear-form Roth's lemma.
* `TauCeti.formIndex_le_of_logHeight_le`: Linear-form Roth's lemma in terms of `θ`.
* `TauCeti.formIndex_le_of_logHeight_le_sigma`: Convenience form in terms of `σ = θ ^ 2 ^ (m - 1)`.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Lemma 7.5.19.
* J.-H. Evertse, *An improvement of the quantitative subspace theorem*, Compositio Math. 101
  (1996), 225–311.
* J.-H. Evertse and H. P. Schlickewei, *A quantitative version of the Absolute Subspace Theorem*,
  J. reine angew. Math. 548 (2002), 21–127, doi:10.1515/crll.2002.060.
-/

public section

namespace PaperLib.NumberTheory.DiophantineApproximation

open Finset MvPolynomial
open scoped ENNReal

/-- **Multihomogeneous Linear-Form Roth's Lemma** (sharp `(N - 1)`-normalized form).
Let `P ≠ 0` be a multihomogeneous polynomial of multidegree `d` in `m ≥ 1` blocks of `N ≥ 2`
variables over a number field `K`, with positive decreasing degrees `d (h + 1) ≤ σ * d h`
(`0 < σ ≤ 1 / 2`). If the linear forms `M h` satisfy
`σ⁻¹ * (P.logHeight + 4 m d 0 [K : ℚ]) ≤ d h * (Height.logHeight (M h) / (N - 1))` for every `h`,
then `formIndex d M P ≤ ENNReal.ofReal (2 * m * σ ^ (1 / 2 ^ (m - 1)))`. -/
theorem formIndex_le_of_isMultiHomogeneous_logHeight_le {K : Type*} [Field K] [NumberField K]
    {m N : ℕ} [NeZero m] (hN : 2 ≤ N)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    {P : MvPolynomial (Fin m × Fin N) K} (hP : P ≠ 0) (hPhom : P.IsMultiHomogeneous d)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2)
    (hratio : ∀ h h' : Fin m, (h' : ℕ) = h + 1 → (d h' : ℝ) ≤ σ * d h)
    {M : Fin m → Fin N → K}
    (hMh : ∀ h : Fin m,
      σ⁻¹ * (P.logHeight + 4 * (m : ℝ) * (d 0 : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
        (d h : ℝ) * (Height.logHeight (M h) / ((N - 1 : ℕ) : ℝ))) :
    MvPolynomial.formIndex d M P ≤
      ENNReal.ofReal (2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := by
  have : Nontrivial (Fin N) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hn1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine MvPolynomial.formIndex_le_of_degree_ratio hP hPhom (fun _ ↦ le_rfl) hd hσ₀ hσ
    hratio fun h ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hMh h) hn1_pos.le
  rw [show ((N - 1 : ℕ) : ℝ) *
        ((d h : ℝ) * (Height.logHeight (M h) / ((N - 1 : ℕ) : ℝ))) =
      (d h : ℝ) * Height.logHeight (M h) by
    field_simp [hn1_pos.ne']] at h1
  simpa [Fintype.card_fin, Nat.cast_sub (show 1 ≤ N by omega), mul_assoc] using h1

end PaperLib.NumberTheory.DiophantineApproximation

namespace TauCeti

open Finset MvPolynomial
open scoped ENNReal

/-- **Linear-Form Roth's Lemma** (in terms of `θ`, with `σ = θ ^ 2 ^ (m - 1)`).
Let `P ≠ 0` be a multihomogeneous polynomial of multidegree `d` in `m ≥ 1` blocks of `N ≥ 2`
variables over a number field `K`, with rapidly decreasing degrees `d_{h+1} ≤ θ ^ 2 ^ (m - 1) d_h`.
If the linear forms `M h ≠ 0` have relative logarithmic heights satisfying
`h(P) + 4 m d₀ [K : ℚ] ≤ θ ^ 2 ^ (m - 1) d_h (h(M h) / N)` for every `h`, then
`formIndex d M P ≤ 2 m θ`. -/
theorem formIndex_le_of_logHeight_le {K : Type*} [Field K] [NumberField K]
    {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {θ : ℝ} (hθ : 0 < θ) (hθσ : θ ^ 2 ^ (m - 1) ≤ 1 / 2)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    (hd_dec : ∀ h : Fin (m - 1),
      (d ⟨h.val + 1, by omega⟩ : ℝ) ≤ θ ^ 2 ^ (m - 1) * (d ⟨h.val, by omega⟩ : ℝ))
    {M : Fin m → Fin N → K} (hM : ∀ h, M h ≠ 0)
    {P : MvPolynomial (Fin m × Fin N) K} (hP : P ≠ 0)
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ i : Fin N, s (h, i) = d h)
    (hMh : ∀ h : Fin m,
      P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ) ≤
        θ ^ 2 ^ (m - 1) * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ)))) :
    MvPolynomial.formIndex d M P ≤ ENNReal.ofReal (2 * (m : ℝ) * θ) := by
  let _ := hM
  let : NeZero m := ⟨hm.ne'⟩
  set σ : ℝ := θ ^ 2 ^ (m - 1)
  have hσ₀ : 0 < σ := by positivity
  have hratio : ∀ i j : Fin m, (j : ℕ) = i + 1 → (d j : ℝ) ≤ σ * d i := by
    intro i j hij
    have hi_lt : i.val < m - 1 := by omega
    have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
    have hj_eq : (⟨i.val + 1, by omega⟩ : Fin m) = j := Fin.ext hij.symm
    simpa [hi_eq, hj_eq] using hd_dec ⟨i.val, hi_lt⟩
  have hPhom' : P.IsMultiHomogeneous d := isMultiHomogeneous_iff.mpr fun s hs ↦
    hPhom s (mem_support_iff.mpr hs)
  have hMh' : ∀ h : Fin m,
      σ⁻¹ * (P.logHeight + 4 * (m : ℝ) * (d 0 : ℝ) * (Module.finrank ℚ K : ℝ)) ≤
        (d h : ℝ) * (Height.logHeight (M h) / ((N - 1 : ℕ) : ℝ)) := by
    intro h
    have h0 : (0 : Fin m) = ⟨0, hm⟩ := Fin.ext rfl
    have hn1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_ge : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
    have hht_le : Height.logHeight (M h) / (N : ℝ) ≤
        Height.logHeight (M h) / ((N - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Height.logHeight_nonneg _) hn1_pos hN_ge
    rw [inv_mul_le_iff₀ hσ₀, h0]
    calc P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ)
        ≤ σ * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ))) := hMh h
      _ ≤ σ * ((d h : ℝ) * (Height.logHeight (M h) / ((N - 1 : ℕ) : ℝ))) := by gcongr
  have hσ_rpow : σ ^ ((1 : ℝ) / 2 ^ (m - 1)) = θ := by
    dsimp only [σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ.le, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div_cancel (by positivity), Real.rpow_one]
  have h_base :=
    PaperLib.NumberTheory.DiophantineApproximation.formIndex_le_of_isMultiHomogeneous_logHeight_le
      hN hd hP hPhom' hσ₀ hθσ hratio hMh'
  exact h_base.trans_eq (by rw [hσ_rpow])

/-- **Linear-Form Roth's Lemma** (in terms of `σ ∈ (0, 1/2]`). Convenience wrapper around
`TauCeti.formIndex_le_of_logHeight_le` with `θ = σ ^ (1 / 2 ^ (m - 1))`. -/
theorem formIndex_le_of_logHeight_le_sigma {K : Type*} [Field K] [NumberField K]
    {m N : ℕ} (hm : 0 < m) (hN : 2 ≤ N)
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : σ ≤ 1 / 2)
    {d : Fin m → ℕ} (hd : ∀ h, 0 < d h)
    (hd_dec : ∀ h : Fin (m - 1),
      (d ⟨h.val + 1, by omega⟩ : ℝ) ≤ σ * (d ⟨h.val, by omega⟩ : ℝ))
    {M : Fin m → Fin N → K} (hM : ∀ h, M h ≠ 0)
    {P : MvPolynomial (Fin m × Fin N) K} (hP : P ≠ 0)
    (hPhom : ∀ s ∈ P.support, ∀ h : Fin m, ∑ i : Fin N, s (h, i) = d h)
    (hMh : ∀ h : Fin m,
      P.logHeight + 4 * (m : ℝ) * (d ⟨0, hm⟩ : ℝ) * (Module.finrank ℚ K : ℝ) ≤
        σ * ((d h : ℝ) * (Height.logHeight (M h) / (N : ℝ)))) :
    MvPolynomial.formIndex d M P ≤
      ENNReal.ofReal (2 * (m : ℝ) * σ ^ ((1 : ℝ) / 2 ^ (m - 1))) := by
  set θ : ℝ := σ ^ ((1 : ℝ) / 2 ^ (m - 1))
  have hθ : 0 < θ := Real.rpow_pos_of_pos hσ₀ _
  have hθσ : θ ^ 2 ^ (m - 1) = σ := by
    dsimp only [θ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hσ₀.le, Nat.cast_pow, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), Real.rpow_one]
  exact formIndex_le_of_logHeight_le hm hN hθ (hθσ.le.trans hσ) hd
    (fun h ↦ by rw [hθσ]; exact hd_dec h) hM hP hPhom
    (fun h ↦ by rw [hθσ]; exact hMh h)

end TauCeti
