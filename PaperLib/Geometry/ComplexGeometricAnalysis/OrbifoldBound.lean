/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldJet

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chart Invariance, Multipoint Local Cokernel Bounds, and Asymptotic Euler Characteristic Bounds

Establishes:
1. Affine-chart invariance `gradedLoc1_equiv_of_hinv` of degree-zero localizations
   `GradedLoc1 M i` for graded `ℂ[X₀, X₁, X₂]`-modules supported on `D(X₀ X₁ X₂)`.
2. A general multipoint local lower bound `finrank_orbifoldCoker_loc_ge` on
   `Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) j)` (and hence on
   `(cechComplex (orbifoldCoker A n)).eulerChar` in `eulerChar_orbifoldCoker_ge`) for any affine
   chart `j : Fin 3`, symmetric degree `n : ℕ`, and per-point jet truncation order function
   `jetOrder`, proved via line-adapted frames, jet truncations, one-variable Bézout partitions of
   unity, and rank-nullity. Here `orbifoldCoker A n` and `orbifoldSubmodule A n` denote the
   canonical weight-`3/d` arrangement cokernel and submodule from `OrbifoldCoker`.
3. Explicit cubic-leading summation bounds (`orbifold_line_sum_le`, `orbifold_jet_point_sum_ge`,
   `orbifold_coker_term_ge`) for arbitrary rational weights `p / d` (`0 < d`), symmetric degrees
   `N`, and point-jet truncation orders `N_pt`, together with the resulting asymptotic
   Euler-characteristic lower bound `eulerChar_orbifoldSubmodule_lower_bound_all` for all `n : ℕ`
   and its divisible-degree specialization `eulerChar_orbifoldSubmodule_lower_bound`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.Geometry.ComplexGeometricAnalysis.gradedLoc1_equiv_of_hinv`
* `PaperLib.Geometry.ComplexGeometricAnalysis.finrank_orbifoldCoker_loc_eq`
* `PaperLib.Geometry.ComplexGeometricAnalysis.finrank_orbifoldCoker_loc_ge`
* `PaperLib.Geometry.ComplexGeometricAnalysis.finrank_orbifoldCoker_loc2_ge`
* `PaperLib.Geometry.ComplexGeometricAnalysis.eulerChar_orbifoldCoker_ge`
* `PaperLib.Geometry.ComplexGeometricAnalysis.orbifoldExp_bounds`
* `PaperLib.Geometry.ComplexGeometricAnalysis.orbifold_line_sum_le`
* `PaperLib.Geometry.ComplexGeometricAnalysis.orbifold_jet_point_sum_ge`
* `PaperLib.Geometry.ComplexGeometricAnalysis.orbifold_coker_term_ge`
* `PaperLib.Geometry.ComplexGeometricAnalysis.eulerChar_orbifoldSubmodule_lower_bound_all`
* `PaperLib.Geometry.ComplexGeometricAnalysis.eulerChar_orbifoldSubmodule_lower_bound`

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Springer, 2004.
* R. Hartshorne, *Algebraic Geometry*, Springer-Verlag, New York, 1977.
* A. Langer, *Logarithmic orbifold Euler numbers of surfaces with applications*,
  Proc. London Math. Soc. 86 (2003), 358–396.
* Y. Miyaoka, *The maximal number of quotient singularities on surfaces with given numerical
  invariants*, Math. Ann. 268 (1984), 159–171.
-/

public section

namespace PaperLib.Geometry.ComplexGeometricAnalysis

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### Affine-chart invariance on the torus `D(X₀ X₁ X₂)` -/

private lemma castPiece_actHomog (M : GradedP2Module) (d : ℕ) (P : Poly3)
    {k k' : ℤ} (h : k = k') (x : M.piece k) :
    M.actHomog d P k' (M.castPiece h x) =
      M.castPiece (by rw [h]) (M.actHomog d P k x) := by
  subst h; rfl

private lemma actHomog_actPow_comm (M : GradedP2Module) {d : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous d) (j : Fin 3) (r : ℕ) (k : ℤ) (y : M.piece k) :
    M.actHomog d P (k + r) (M.actPow j r k y) =
      M.castPiece (by omega) (M.actPow j r (k + d) (M.actHomog d P k y)) := by
  induction r with
  | zero =>
    simp only [GradedP2Module.actPow_zero]
    rw [castPiece_actHomog, GradedP2Module.castPiece_trans]
  | succ r ihr =>
    rw [GradedP2Module.actPow_succ, castPiece_actHomog]
    have hcomm1 := congrArg (M.castPiece (show (k + r) + d + 1 = k + (r + 1 : ℕ) + d by
      push_cast; omega)) (M.actHomog_act_comm hP j (k + r) (M.actPow j r k y))
    simp only [GradedP2Module.castPiece_trans] at hcomm1
    rw [← hcomm1, ihr, GradedP2Module.castPiece_act, GradedP2Module.actPow_succ,
      GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]

private lemma inv_pow_rel (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : Poly3} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x))
    (m : ℕ) (k : ℤ) (x : M.piece k) :
    M.castPiece (show k + (m * (N + 1) : ℕ) = (k + (m * N : ℕ)) + m by push_cast; ring)
        (M.actPow j (m * (N + 1)) k x) =
      M.actPow i m (k + (m * N : ℕ)) (M.actHomog (m * N) (Q ^ m) k x) := by
  induction m with
  | zero =>
    have h0 : M.actPow j (0 * (N + 1)) k x = M.castPiece (by simp) x := by
      rw [M.actPow_congr j (Nat.zero_mul _), GradedP2Module.actPow_zero,
        GradedP2Module.castPiece_trans]
    have h0' : M.actHomog (0 * N) (Q ^ 0) k x = M.castPiece (by simp) x := by
      have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
          M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
        intro a b hab; subst hab; intro _; rfl
      rw [hcongr (Nat.zero_mul N), pow_zero,
        show (1 : Poly3) = MvPolynomial.monomial 0 1 from rfl,
        M.actHomog_monomial 0 0 1 (by simp), one_smul, GradedP2Module.actMonom_apply,
        GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
      change M.castPiece _ (M.actPow 2 0 _ (M.actPow 1 0 _ (M.actPow 0 0 k x))) = _
      simp only [GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
    rw [h0, h0', GradedP2Module.actPow_zero, GradedP2Module.castPiece_trans]
  | succ m ih =>
    have hmul : M.castPiece (show k + ((m + 1) * (N + 1) : ℕ) =
        (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring)
        (M.actPow j ((m + 1) * (N + 1)) k x) =
        M.castPiece (show (k + (m * (N + 1) : ℕ)) + (N + 1 : ℕ) =
            (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring)
          (M.actPow j (N + 1) (k + (m * (N + 1) : ℕ)) (M.actPow j (m * (N + 1)) k x)) := by
      rw [M.actPow_congr j (show (m + 1) * (N + 1) = m * (N + 1) + (N + 1) by ring),
        M.actPow_add, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_trans]
    have hr := congrArg (M.castPiece (show (k + (m * (N + 1) : ℕ)) + N + 1 =
        (k + ((m + 1) * N : ℕ)) + (m + 1 : ℕ) by push_cast; ring))
      (hrel (k + (m * (N + 1) : ℕ)) (M.actPow j (m * (N + 1)) k x))
    simp only [GradedP2Module.castPiece_trans] at hr
    have ih' := congrArg (M.castPiece (show (k + (m * N : ℕ)) + m =
        k + (m * (N + 1) : ℕ) by push_cast; ring)) ih
    simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at ih'
    have hQm : (Q ^ m).IsHomogeneous (m * N) := by
      have := hQ.pow m; rwa [mul_comm] at this
    have hQmul := M.actHomog_mul hQ hQm k x
    rw [show Q * Q ^ m = Q ^ (m + 1) by rw [pow_succ']] at hQmul
    have hcongr_h : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
        M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
      intro a b hab; subst hab; intro _; rfl
    have hQmul' := congrArg (M.castPiece (show k + (N + m * N : ℕ) =
        (k + (m * N : ℕ)) + N by push_cast; ring)) hQmul
    simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at hQmul'
    rw [hcongr_h (show N + m * N = (m + 1) * N by ring) (Q ^ (m + 1)),
      GradedP2Module.castPiece_trans] at hQmul'
    rw [hmul, hr, ih', castPiece_actHomog, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_trans, actHomog_actPow_comm M hQ i m,
      GradedP2Module.castPiece_act, GradedP2Module.castPiece_trans, ← hQmul',
      GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_act,
      GradedP2Module.castPiece_trans, GradedP2Module.actPow_succ]

private noncomputable def gradedLoc1TransferRaw (M : GradedP2Module) (j : Fin 3)
    (N : ℕ) (Q : Poly3) (p : Σ r : ℕ, M.piece (r * 1 : ℕ)) : GradedLoc1 M j :=
  GradedLoc1.mk j (p.1 * (N + 1))
    (M.castPiece (by push_cast; ring) (M.actHomog (p.1 * N) (Q ^ p.1) (p.1 * 1 : ℕ) p.2))

private lemma gradedLoc1Transfer_shift_eq (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : Poly3} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x))
    {r K : ℕ} (h : r ≤ K) (x : M.piece (r * 1 : ℕ)) :
    gradedLoc1TransferRaw M j N Q ⟨K, shiftTo M 1 (step1 M i) h x⟩ =
      gradedLoc1TransferRaw M j N Q ⟨r, x⟩ := by
  have hpow := inv_pow_rel M i j hQ hrel
  dsimp only [gradedLoc1TransferRaw]
  symm
  rw [GradedLoc1.mk_eq_iff]
  refine ⟨K * (N + 1), Nat.mul_le_mul_right (N + 1) h, le_rfl, ?_⟩
  rw [shiftTo_refl]
  simp only [shiftTo_apply, iterStep_step1, GradedP2Module.castPiece_trans]
  have hm : K * (N + 1) - r * (N + 1) = (K - r) * (N + 1) := by
    rw [← Nat.sub_mul]
  rw [M.actPow_congr j hm, GradedP2Module.castPiece_trans, GradedP2Module.castPiece_actPow,
    GradedP2Module.castPiece_trans]
  have hp := hpow (K - r) ((r * 1 : ℕ) + (r * N : ℕ))
    (M.actHomog (r * N) (Q ^ r) (r * 1 : ℕ) x)
  have hp' := congrArg (M.castPiece (show
      (((r * 1 : ℕ) : ℤ) + (r * N : ℕ) + ((K - r) * N : ℕ)) + ((K - r : ℕ) : ℤ) =
      ((K * (N + 1) * 1 : ℕ) : ℤ) by zify [h]; ring)) hp
  simp only [GradedP2Module.castPiece_trans] at hp'
  rw [hp']
  have hQkr : (Q ^ (K - r)).IsHomogeneous ((K - r) * N) := by
    have := hQ.pow (K - r); rwa [mul_comm] at this
  have hQr : (Q ^ r).IsHomogeneous (r * N) := by
    have := hQ.pow r; rwa [mul_comm] at this
  have hmul := M.actHomog_mul hQkr hQr (r * 1 : ℕ) x
  have hpow_add : Q ^ (K - r) * Q ^ r = Q ^ K := by
    rw [← pow_add, Nat.sub_add_cancel h]
  have hdeg_add : (K - r) * N + r * N = K * N := by
    rw [← Nat.add_mul, Nat.sub_add_cancel h]
  rw [hpow_add] at hmul
  have hcongr_h : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
      M.actHomog a R (r * 1 : ℕ) x =
        M.castPiece (by subst hab; rfl) (M.actHomog b R (r * 1 : ℕ) x) := by
    intro a b hab; subst hab; intro _; rfl
  have hmul' := congrArg (M.castPiece (show
      ((r * 1 : ℕ) : ℤ) + ((K - r) * N + r * N : ℕ) =
      ((r * 1 : ℕ) : ℤ) + (r * N : ℕ) + ((K - r) * N : ℕ) by
    zify [h]; ring)) hmul
  simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at hmul'
  rw [hcongr_h hdeg_add (Q ^ K), GradedP2Module.castPiece_trans] at hmul'
  rw [← hmul', GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
  have hQK : (Q ^ K).IsHomogeneous (K * N) := by
    have := hQ.pow K; rwa [mul_comm] at this
  have hcomm := actHomog_actPow_comm M hQK i (K - r) (r * 1 : ℕ) x
  have hcomm' := congrArg (M.castPiece (show
      (((r * 1 : ℕ) : ℤ) + (K - r : ℕ)) + (K * N : ℕ) =
      ((K * (N + 1) * 1 : ℕ) : ℤ) by
    zify [h]; ring)) hcomm
  simp only [GradedP2Module.castPiece_trans] at hcomm'
  rw [← hcomm', castPiece_actHomog, GradedP2Module.castPiece_trans]

private lemma gradedLoc1Transfer_wd (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : Poly3} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x))
    (p q : Σ r : ℕ, M.piece (r * 1 : ℕ))
    (h : ∃ K, ∃ h1 : p.1 ≤ K, ∃ h2 : q.1 ≤ K,
      shiftTo M 1 (step1 M i) h1 p.2 = shiftTo M 1 (step1 M i) h2 q.2) :
    gradedLoc1TransferRaw M j N Q p = gradedLoc1TransferRaw M j N Q q := by
  rcases h with ⟨K, h1, h2, h⟩
  rw [← gradedLoc1Transfer_shift_eq M i j hQ hrel h1 p.2,
    ← gradedLoc1Transfer_shift_eq M i j hQ hrel h2 q.2, h]

private noncomputable def gradedLoc1Transfer (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : Poly3} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x)) :
    GradedLoc1 M i →ₗ[ℂ] GradedLoc1 M j where
  toFun z := Quotient.lift (gradedLoc1TransferRaw M j N Q)
    (gradedLoc1Transfer_wd M i j hQ hrel) (GradedLoc1.toGradedLoc M i z)
  map_add' a b := by
    induction a using GradedLoc1.ind with | _ r₁ x₁ =>
    induction b using GradedLoc1.ind with | _ r₂ x₂ =>
    change gradedLoc1TransferRaw M j N Q ⟨max r₁ r₂, _⟩ =
      gradedLoc1TransferRaw M j N Q ⟨r₁, x₁⟩ + gradedLoc1TransferRaw M j N Q ⟨r₂, x₂⟩
    rw [← gradedLoc1Transfer_shift_eq M i j hQ hrel (le_max_left r₁ r₂) x₁,
      ← gradedLoc1Transfer_shift_eq M i j hQ hrel (le_max_right r₁ r₂) x₂]
    dsimp only [gradedLoc1TransferRaw]
    rw [map_add, map_add]
    exact (GradedLoc.mk_add_mk_same (max r₁ r₂ * (N + 1)) _ _).symm
  map_smul' c a := by
    induction a using GradedLoc1.ind with | _ r x =>
    change gradedLoc1TransferRaw M j N Q ⟨r, c • x⟩ =
      c • gradedLoc1TransferRaw M j N Q ⟨r, x⟩
    dsimp only [gradedLoc1TransferRaw]
    rw [map_smul, map_smul]; rfl

private lemma gradedLoc1Transfer_mk (M : GradedP2Module) (i j : Fin 3)
    {N : ℕ} {Q : Poly3} (hQ : Q.IsHomogeneous N)
    (hrel : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
        M.act i (k + N) (M.actHomog N Q k x))
    (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    gradedLoc1Transfer M i j hQ hrel (GradedLoc1.mk i r x) =
      GradedLoc1.mk j (r * (N + 1))
        (M.castPiece (by push_cast; ring) (M.actHomog (r * N) (Q ^ r) (r * 1 : ℕ) x)) :=
  rfl

private lemma gradedLoc1Transfer_comp_eq_id (M : GradedP2Module) (i j : Fin 3)
    {N₁ : ℕ} {Q₁ : Poly3} (hQ₁ : Q₁.IsHomogeneous N₁)
    (hrel₁ : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow j (N₁ + 1) k x) =
        M.act i (k + N₁) (M.actHomog N₁ Q₁ k x))
    {N₂ : ℕ} {Q₂ : Poly3} (hQ₂ : Q₂.IsHomogeneous N₂)
    (hrel₂ : ∀ (k : ℤ) (x : M.piece k),
      M.castPiece (by push_cast; omega) (M.actPow i (N₂ + 1) k x) =
        M.act j (k + N₂) (M.actHomog N₂ Q₂ k x))
    (z : GradedLoc1 M i) :
    gradedLoc1Transfer M j i hQ₂ hrel₂ (gradedLoc1Transfer M i j hQ₁ hrel₁ z) = z := by
  induction z using GradedLoc1.ind with | _ r x =>
  rw [gradedLoc1Transfer_mk, gradedLoc1Transfer_mk, GradedLoc1.mk_eq_iff]
  let K : ℕ := r * (N₁ + 1) * (N₂ + 1)
  have hrK : r ≤ K := by
    have h1 : 1 ≤ (N₁ + 1) * (N₂ + 1) :=
      Nat.mul_pos (Nat.succ_pos N₁) (Nat.succ_pos N₂)
    calc r = r * 1 := (mul_one r).symm
      _ ≤ r * ((N₁ + 1) * (N₂ + 1)) := Nat.mul_le_mul_left r h1
      _ = K := by dsimp [K]; ring
  refine ⟨K + r, by dsimp [K]; omega, by omega, ?_⟩
  simp only [shiftTo_apply, iterStep_step1, GradedP2Module.castPiece_trans]
  have hsub1 : K + r - r * (N₁ + 1) * (N₂ + 1) = r := by dsimp [K]; omega
  have hsub2 : K + r - r = K := by omega
  rw [M.actPow_congr i hsub1, M.actPow_congr i hsub2, GradedP2Module.castPiece_trans,
    GradedP2Module.castPiece_trans]
  let m₁ := r * (N₁ + 1)
  have hQ₂pow : (Q₂ ^ m₁).IsHomogeneous (m₁ * N₂) := by
    have := hQ₂.pow m₁; rwa [mul_comm] at this
  have hpow₁ := inv_pow_rel M i j hQ₁ hrel₁ r (r * 1 : ℕ) x
  have hpow₂ := inv_pow_rel M j i hQ₂ hrel₂ m₁ (r * 1 : ℕ) x
  have hcomm := actHomog_actPow_comm M hQ₂pow i r (m₁ * 1 : ℕ)
    (M.castPiece (by dsimp [m₁]; ring)
      (M.actHomog (r * N₁) (Q₁ ^ r) (r * 1 : ℕ) x))
  have hcast_eq : ∀ {a b c : ℤ} (h1 : a = c) (h2 : b = c) {u : M.piece a} {v : M.piece b},
      (∃ h12 : a = b, M.castPiece h12 u = v) → M.castPiece h1 u = M.castPiece h2 v := by
    rintro a b c h1 h2 u v ⟨rfl, rfl⟩; rfl
  refine hcast_eq _ _ ⟨by dsimp [K]; ring, ?_⟩
  rw [GradedP2Module.castPiece_actPow, GradedP2Module.castPiece_trans]
  have hc1 := congrArg (M.castPiece (show
      ((m₁ * 1 : ℕ) : ℤ) + (r : ℤ) + (m₁ * N₂ : ℕ) =
      ((r * 1 : ℕ) : ℤ) + (K : ℤ) by dsimp [K, m₁]; ring)) hcomm.symm
  simp only [GradedP2Module.castPiece_trans] at hc1
  rw [hc1]
  have hp1' := congrArg (M.castPiece (show
      ((r * 1 : ℕ) : ℤ) + (r * N₁ : ℕ) + (r : ℤ) =
      ((r * 1 : ℕ) : ℤ) + (m₁ : ℤ) by dsimp [m₁]; ring)) hpow₁.symm
  simp only [GradedP2Module.castPiece_trans] at hp1'
  have hpow1_rw := hcast_eq (show ((r * 1 : ℕ) : ℤ) + (r * N₁ : ℕ) + (r : ℤ) =
      ((m₁ * 1 : ℕ) : ℤ) + (r : ℤ) by dsimp [m₁]; ring)
    (show ((r * 1 : ℕ) : ℤ) + (m₁ : ℤ) =
      ((m₁ * 1 : ℕ) : ℤ) + (r : ℤ) by dsimp [m₁]; ring)
    ⟨by dsimp [m₁]; ring, hp1'⟩
  have hmid : M.castPiece (show ((m₁ * 1 : ℕ) : ℤ) + (r : ℤ) + (m₁ * N₂ : ℕ) =
        ((r * 1 : ℕ) : ℤ) + (K : ℤ) by dsimp [K, m₁]; ring)
      (M.actHomog (m₁ * N₂) (Q₂ ^ m₁) ((m₁ * 1 : ℕ) + r)
        (M.actPow i r (m₁ * 1 : ℕ)
          (M.castPiece (by dsimp [m₁]; ring)
            (M.actHomog (r * N₁) (Q₁ ^ r) (r * 1 : ℕ) x)))) =
      M.castPiece (show ((r * 1 : ℕ) : ℤ) + (m₁ : ℤ) + (m₁ * N₂ : ℕ) =
        ((r * 1 : ℕ) : ℤ) + (K : ℤ) by dsimp [K, m₁]; ring)
        (M.actHomog (m₁ * N₂) (Q₂ ^ m₁) ((r * 1 : ℕ) + m₁)
          (M.actPow j m₁ (r * 1 : ℕ) x)) := by
    rw [GradedP2Module.castPiece_actPow]
    have hc_in := congrArg (M.actHomog (m₁ * N₂) (Q₂ ^ m₁) ((m₁ * 1 : ℕ) + r)) hpow1_rw
    rw [hc_in, castPiece_actHomog, GradedP2Module.castPiece_trans, castPiece_actHomog,
      GradedP2Module.castPiece_trans]
  have hcomm2 := actHomog_actPow_comm M hQ₂pow j m₁ (r * 1 : ℕ) x
  have hp2' := congrArg (M.castPiece (show
      ((r * 1 : ℕ) : ℤ) + (m₁ * N₂ : ℕ) + (m₁ : ℤ) =
      ((r * 1 : ℕ) : ℤ) + (K : ℤ) by dsimp [K, m₁]; ring)) hpow₂.symm
  simp only [GradedP2Module.castPiece_trans] at hp2'
  have hfin2 := congrArg (M.castPiece (show
      ((r * 1 : ℕ) : ℤ) + (m₁ : ℤ) + (m₁ * N₂ : ℕ) =
      ((r * 1 : ℕ) : ℤ) + (K : ℤ) by dsimp [K, m₁]; ring)) hcomm2
  simp only [GradedP2Module.castPiece_trans] at hfin2
  rw [hmid, hfin2, hp2']
  exact M.castPiece_refl _ _

/-- For any graded `ℂ[X₀, X₁, X₂]`-module `M` supported on the torus `D(X₀ X₁ X₂)` (so each
coordinate variable becomes invertible on every other standard affine chart), all three degree-zero
chart localizations `GradedLoc1 M i` are `ℂ`-linearly isomorphic. -/
theorem gradedLoc1_equiv_of_hinv (M : GradedP2Module)
    (hinv : ∀ i j : Fin 3, ∃ (N : ℕ) (Q : Poly3), Q.IsHomogeneous N ∧
      ∀ (k : ℤ) (x : M.piece k),
        M.castPiece (by push_cast; omega) (M.actPow j (N + 1) k x) =
          M.act i (k + N) (M.actHomog N Q k x))
    (i j : Fin 3) :
    Nonempty (GradedLoc1 M i ≃ₗ[ℂ] GradedLoc1 M j) := by
  rcases hinv i j with ⟨N₁, Q₁, hQ₁, hrel₁⟩
  rcases hinv j i with ⟨N₂, Q₂, hQ₂, hrel₂⟩
  exact ⟨LinearEquiv.ofLinearMap
    (gradedLoc1Transfer M i j hQ₁ hrel₁)
    (gradedLoc1Transfer M j i hQ₂ hrel₂)
    (LinearMap.ext (gradedLoc1Transfer_comp_eq_id M j i hQ₂ hrel₂ hQ₁ hrel₁))
    (LinearMap.ext (gradedLoc1Transfer_comp_eq_id M i j hQ₁ hrel₁ hQ₂ hrel₂))⟩

/-- The `ℂ`-vector space dimension of `GradedLoc1 (orbifoldCoker A n) j` is independent of the
standard affine chart `j : Fin 3`. Here `orbifoldCoker A n` is the canonical weight-`3/d`
arrangement cokernel from `OrbifoldCoker`. -/
theorem finrank_orbifoldCoker_loc_eq {d : ℕ} (A : LineArrangementForms d)
    (n : ℕ) (j : Fin 3) :
    Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) j) =
      Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) := by
  obtain ⟨e⟩ := gradedLoc1_equiv_of_hinv (orbifoldCoker A n) (orbifoldCoker_hinv A n) j 2
  exact e.finrank_eq

/-! ### Multipoint local cokernel lower bound via line-jet truncations and Bézout CRT -/

/-- Multipoint local lower bound on the standard `D(X₂)` localization of the canonical weight-`3/d`
arrangement cokernel `orbifoldCoker A n`, for an arbitrary symmetric power index `n : ℕ` and
arbitrary per-point jet truncation orders `jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ`. -/
theorem finrank_orbifoldCoker_loc2_ge {d : ℕ} (A : LineArrangementForms d)
    (n : ℕ) (jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ) :
    ∑ p ∈ A.pts,
      ((A.mult p : ℤ) *
          ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (jetOrder p)).card : ℤ) -
        (2 * (n : ℤ) + 1) * ((jetIdx (jetOrder p)).card : ℤ)) ≤
      (Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) : ℤ) := by
  classical
  let I : A.pts → Finset (Fin d) := fun p ↦
    Finset.univ.filter fun i : Fin d ↦ p.val.rep ⬝ᵥ A.forms i = 0
  let Np : A.pts → ℕ := fun p ↦ jetOrder p.val
  let Y : A.pts → Type := fun p ↦
    (i : I p) → (u : Fin (2 * n + 1)) → (lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p) → ℂ)
  let evalLineAt : ∀ (p : A.pts) (i : I p),
      GradedLoc1 (E0 n) 2 →ₗ[ℂ]
        ((u : Fin (2 * n + 1)) → lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p) → ℂ) := fun p i ↦
    { toFun := fun x u ↦
        lineJetTrunc (orbifoldExp (2 * n) 3 d u) (Np p)
          (shiftY (lineParam A i.val p.val)
            (lineCoordEquiv A i.val
              (frameLocMap (lineFrame A i.val) n (GradedLoc1.toGradedLoc (E0 n) 2 x) u))),
      map_add' := fun x y ↦ funext fun u ↦ by simp only [map_add, Pi.add_apply],
      map_smul' := fun c x ↦ funext fun u ↦ by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have heval_kill : ∀ (p : A.pts) (i : I p) (r : ℕ) (f : (E0 n).piece (r * 1 : ℕ)),
      f ∈ (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).sub (r * 1 : ℕ) →
      evalLineAt p i (GradedLoc1.mk 2 r f) = 0 := by
    intro p i r f hf
    funext u
    have hdvd := (mem_lineFiltrationSubmodule_iff_frame (A.ne_zero i.val)
      (lineFrame A i.val) (2 * n) 3 d (r * 1 : ℕ) f).mp hf
      (mkTri (2 * n) u.val (2 * n - u.val) (by omega))
    have hu_eq : (⟨triA (mkTri (2 * n) u.val (2 * n - u.val) (by omega)), by
        have := triA_add_triB_add_triC (mkTri (2 * n) u.val (2 * n - u.val) (by omega)); omega⟩ :
        Fin (2 * n + 1)) = u := Fin.ext (triA_mkTri (2 * n) u.val (2 * n - u.val) (by omega))
    rw [hu_eq] at hdvd
    rcases hdvd with ⟨q, hq⟩
    have hdvd2 : MvPolynomial.X 0 ^ orbifoldExp (2 * n) 3 d u ∣
        shiftY (lineParam A i.val p.val)
          (lineCoordEquiv A i.val
            (frameLocMap (lineFrame A i.val) n
              (GradedLoc1.toGradedLoc (E0 n) 2 (GradedLoc1.mk 2 r f)) u)) := by
      refine ⟨shiftY (lineParam A i.val p.val) (lineCoordEquiv A i.val (dehomog2 q)), ?_⟩
      have hq' : frameCoeff (lineFrame A i.val) f (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) =
          (lineFrame A i.val).form 0 ^ orbifoldExp (2 * n) 3 d u * q := hq
      rw [GradedLoc1.toGradedLoc_mk, frameLocMap_mk, hq', map_mul, map_pow, map_mul, map_pow,
        lineCoordEquiv_form0, map_mul, map_pow, shiftY_X0]
    exact lineJetTrunc_eq_zero_of_X0_pow_dvd (orbifoldExp (2 * n) 3 d u) (Np p) hdvd2
  have hdesc_line : ∀ (p : A.pts) (i : I p),
      ∃ L : GradedLoc1 (lineFiltrationQuot (A.ne_zero i.val) (2 * n) 3 d) 2 →ₗ[ℂ]
          ((u : Fin (2 * n + 1)) → lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p) → ℂ),
        ∀ x : GradedLoc1 (E0 n) 2,
          L (GradedLoc1.map (lineQuotMk A n i.val) 2 x) = evalLineAt p i x := by
    intro p i
    have hex :
        Function.Injective
          (GradedLoc1.map (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion 2) ∧
        Function.Surjective (GradedLoc1.map (lineQuotMk A n i.val) 2) ∧
        LinearMap.range
          (GradedLoc1.map (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion 2) =
          LinearMap.ker (GradedLoc1.map (lineQuotMk A n i.val) 2) := by
      have hgen : ∀ (M : GradedP2Module)
          (heq : M = gradedQuot (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d)),
          Function.Injective
            (GradedLoc1.map (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion 2) ∧
          Function.Surjective
            (GradedLoc1.map
              (heq.symm ▸
                gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d)) 2) ∧
          LinearMap.range
            (GradedLoc1.map (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion 2) =
            LinearMap.ker
              (GradedLoc1.map
                (heq.symm ▸
                  gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d)) 2) := by
        rintro _ rfl
        exact GradedLoc1.map_exact 2
          (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion
          (gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d))
          (fun _ _ _ h ↦ Subtype.ext h)
          (fun _ x ↦ by
            change Submodule.Quotient.mk x.val = 0
            rw [Submodule.Quotient.mk_eq_zero]; exact x.property)
          (fun _ y hy ↦ by
            change Submodule.Quotient.mk y = 0 at hy
            rw [Submodule.Quotient.mk_eq_zero] at hy; exact ⟨⟨y, hy⟩, rfl⟩)
          (fun r c ↦ by
            obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
            exact ⟨r, le_rfl, y, (shiftTo_refl _ _ _ _ _).symm⟩)
      exact hgen (lineFiltrationQuot (A.ne_zero i.val) (2 * n) 3 d)
        (lineFiltrationQuot_def (A.ne_zero i.val) (2 * n) 3 d)
    let qm := GradedLoc1.map (lineQuotMk A n i.val) 2
    have hker : LinearMap.ker qm ≤ LinearMap.ker (evalLineAt p i) := by
      intro x hx
      rw [← hex.2.2] at hx
      rcases hx with ⟨z, rfl⟩
      induction z using GradedLoc1.ind with | _ r y =>
      change evalLineAt p i
        (GradedLoc1.map (lineFiltrationSubmodule (A.ne_zero i.val) (2 * n) 3 d).inclusion 2
          (GradedLoc1.mk 2 r y)) = 0
      rw [GradedLoc1.map_mk]
      exact heval_kill p i r y.val y.property
    let e := LinearMap.quotKerEquivOfSurjective qm hex.2.1
    refine ⟨(Submodule.liftQ (LinearMap.ker qm) (evalLineAt p i) hker).comp e.symm.toLinearMap,
      fun x ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have heq : e.symm (qm x) = Submodule.Quotient.mk x := by
      apply e.injective; rw [e.apply_symm_apply]; rfl
    rw [heq]; rfl
  choose Lline hLline using hdesc_line
  let projP : ∀ i : Fin d,
      GradedP2Hom (prodLineQuot A n) (lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d) :=
    fun i ↦ { map := fun _ ↦ LinearMap.proj i, map_act := fun _ _ _ ↦ rfl }
  let prodMap : GradedLoc1 (prodLineQuot A n) 2 →ₗ[ℂ] ((p : A.pts) → Y p) :=
    { toFun := fun z p i ↦ Lline p i (GradedLoc1.map (projP i.val) 2 z),
      map_add' := fun z1 z2 ↦ funext fun p ↦ funext fun i ↦ by
        simp only [map_add, Pi.add_apply],
      map_smul' := fun c z ↦ funext fun p ↦ funext fun i ↦ by
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  let diagLoc : ∀ p : A.pts, GradedLoc1 (E0 n) 2 →ₗ[ℂ] Y p := fun p ↦
    { toFun := fun x i ↦ evalLineAt p i x,
      map_add' := fun x y ↦ funext fun i ↦ map_add _ x y,
      map_smul' := fun c x ↦ funext fun i ↦ map_smul _ c x }
  let Dp : ∀ p : A.pts, Submodule ℂ (Y p) := fun p ↦ LinearMap.range (diagLoc p)
  let quotProd : ((p : A.pts) → Y p) →ₗ[ℂ] ((p : A.pts) → (Y p ⧸ Dp p)) :=
    { toFun := fun v p ↦ Submodule.Quotient.mk (v p),
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hprod_surj : Function.Surjective prodMap := by
    intro target
    have hline_hit : ∀ i : Fin d, ∃ x : GradedLoc1 (E0 n) 2,
        ∀ (p : A.pts) (hp : i ∈ I p), evalLineAt p ⟨i, hp⟩ x = target p ⟨i, hp⟩ := by
      intro i
      let pts_i : Finset A.pts := Finset.univ.filter fun p : A.pts ↦ i ∈ I p
      have hinj : Set.InjOn (fun p : A.pts ↦ lineParam A i p.val) pts_i := by
        intro p hp q hq hlam
        have hpi : p.val.rep ⬝ᵥ A.forms i = 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
        have hqi : q.val.rep ⬝ᵥ A.forms i = 0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hq).2).2
        exact Subtype.ext (lineParam_injOn A i p.property q.property hpi hqi hlam)
      obtain ⟨e, he1, he0⟩ := exists_partition_of_unity_Y pts_i
        (fun p : A.pts ↦ lineParam A i p.val) hinj Np
      have hpoly : ∀ (p : A.pts) (hp : i ∈ I p) (u : Fin (2 * n + 1)),
          ∃ t : Poly2, lineJetTrunc (orbifoldExp (2 * n) 3 d u) (Np p) t = target p ⟨i, hp⟩ u :=
        fun p hp u ↦ lineJetTrunc_surjective _ _ (target p ⟨i, hp⟩ u)
      choose t ht using fun (p : A.pts) (u : Fin (2 * n + 1)) ↦ (by
        by_cases hp : i ∈ I p
        · obtain ⟨tp, htp⟩ := hpoly p hp u; exact ⟨tp, fun _ ↦ htp⟩
        · exact ⟨0, fun h ↦ (hp h).elim⟩ :
        ∃ tp : Poly2, (hp : i ∈ I p) →
          lineJetTrunc (orbifoldExp (2 * n) 3 d u) (Np p) tp = target p ⟨i, hp⟩ u)
      let g : Fin (2 * n + 1) → Poly2 := fun u ↦
        (lineCoordEquiv A i).symm
          (∑ q ∈ pts_i, e q * (shiftY (lineParam A i q.val)).symm (t q u))
      obtain ⟨x0, hx⟩ := frameLocMap_surjective (lineFrame A i) (lineFrame_form2 A i) n g
      refine ⟨(GradedLoc1.toGradedLoc (E0 n) 2).symm x0, fun p hp ↦ funext fun u ↦ ?_⟩
      have hp_mem : p ∈ pts_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      change lineJetTrunc (orbifoldExp (2 * n) 3 d u) (Np p)
        (shiftY (lineParam A i p.val) (lineCoordEquiv A i
          (frameLocMap (lineFrame A i) n
            (GradedLoc1.toGradedLoc (E0 n) 2 ((GradedLoc1.toGradedLoc (E0 n) 2).symm x0)) u))) =
        target p ⟨i, hp⟩ u
      rw [LinearEquiv.apply_symm_apply, congr_fun hx u]
      dsimp only [g]
      rw [AlgEquiv.apply_symm_apply, map_sum]
      have hterm : ∀ q ∈ pts_i,
          lineJetTrunc (orbifoldExp (2 * n) 3 d u) (Np p)
            (shiftY (lineParam A i p.val) (e q * (shiftY (lineParam A i q.val)).symm (t q u))) =
          if q = p then target p ⟨i, hp⟩ u else 0 := by
        intro q hq
        by_cases hqp : q = p
        · subst hqp
          simp only [↓reduceIte, map_mul, AlgEquiv.apply_symm_apply]
          have hsub : shiftY (lineParam A i q.val) (e q) * t q u - t q u =
              shiftY (lineParam A i q.val) (e q - 1) * t q u := by
            rw [map_sub, map_one]; ring
          have hdvd : MvPolynomial.X 1 ^ Np q ∣ shiftY (lineParam A i q.val) (e q - 1) := by
            rcases he1 q hp_mem with ⟨r, hr⟩
            refine ⟨shiftY (lineParam A i q.val) r, ?_⟩
            rw [hr, map_mul, map_pow, shiftY_X1_sub]
          have hvo : VanishOrder (Np q) (shiftY (lineParam A i q.val) (e q) * t q u - t q u) := by
            rw [hsub]
            exact vanishOrder_of_X1_pow_dvd (Np q) (dvd_mul_of_dvd_left hdvd _)
          have hzero := lineJetTrunc_eq_zero_of_vanishOrder
            (orbifoldExp (2 * n) 3 d u) (Np q) hvo
          rw [map_sub, sub_eq_zero] at hzero
          rw [hzero, ht q u hp]
        · simp only [hqp, ↓reduceIte, map_mul]
          have hdvd : MvPolynomial.X 1 ^ Np p ∣ shiftY (lineParam A i p.val) (e q) := by
            rcases he0 q hq p hp_mem hqp with ⟨r, hr⟩
            refine ⟨shiftY (lineParam A i p.val) r, ?_⟩
            rw [hr, map_mul, map_pow, shiftY_X1_sub]
          exact lineJetTrunc_eq_zero_of_vanishOrder (orbifoldExp (2 * n) 3 d u) (Np p)
            (vanishOrder_of_X1_pow_dvd (Np p) (dvd_mul_of_dvd_left hdvd _))
      rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hp_mem]
    choose x hx using hline_hit
    refine ⟨∑ i : Fin d, GradedLoc1.map (singleQuotHom A n i) 2 (x i), ?_⟩
    funext p i
    rw [map_sum]
    have hcomp : ∀ j : Fin d,
        GradedLoc1.map (projP i.val) 2 (GradedLoc1.map (singleQuotHom A n j) 2 (x j)) =
        if h : i.val = j then
          h ▸ GradedLoc1.map (lineQuotMk A n j) 2 (x j)
        else 0 := fun j ↦ by
      generalize x j = z
      induction z using GradedLoc1.ind with | _ r y =>
      rw [GradedLoc1.map_mk, GradedLoc1.map_mk]
      have hproj : (projP i.val).map (r * 1 : ℕ) ((singleQuotHom A n j).map (r * 1 : ℕ) y) =
          (singleQuotHom A n j).map (r * 1 : ℕ) y i.val := rfl
      rw [hproj, singleQuotHom_map_apply]
      by_cases h : i.val = j
      · subst h
        simp only [↓reduceDIte, GradedLoc1.map_mk]
      · simp only [h, ↓reduceDIte]
        change GradedLoc1.mk 2 r 0 = GradedLoc1.mk 2 0 0
        rw [GradedLoc1.mk_eq_iff]; exact ⟨r, le_rfl, Nat.zero_le _, by simp⟩
    have hsum_eval : (∑ j : Fin d,
        prodMap (GradedLoc1.map (singleQuotHom A n j) 2 (x j))) p i =
        ∑ j : Fin d,
          Lline p i (GradedLoc1.map (projP i.val) 2
            (GradedLoc1.map (singleQuotHom A n j) 2 (x j))) := by
      rw [Finset.sum_apply, Finset.sum_apply]; rfl
    rw [hsum_eval]
    have hterm2 : ∀ j : Fin d,
        Lline p i (GradedLoc1.map (projP i.val) 2
          (GradedLoc1.map (singleQuotHom A n j) 2 (x j))) =
        if j = i.val then target p i else 0 := fun j ↦ by
      rw [hcomp j]
      by_cases h : j = i.val
      · subst h
        simp only [↓reduceDIte, ↓reduceIte, hLline p i (x i.val)]
        exact hx i.val p i.property
      · have h' : i.val ≠ j := Ne.symm h
        simp only [h', ↓reduceDIte, h, ↓reduceIte, map_zero]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm2 j, Finset.sum_ite_eq']
    simp
  have hhex_coker :
      Function.Injective (GradedLoc1.map (diagQuotMap A n) 2) ∧
      Function.Surjective (GradedLoc1.map (cokerMkHom A n) 2) ∧
      LinearMap.range (GradedLoc1.map (diagQuotMap A n) 2) =
        LinearMap.ker (GradedLoc1.map (cokerMkHom A n) 2) := by
    have hgen : ∀ (M : GradedP2Module) (heq : M = gradedQuot (diagImageSubmodule A n)),
        Function.Injective (GradedLoc1.map (diagQuotMap A n) 2) ∧
        Function.Surjective
          (GradedLoc1.map (heq.symm ▸ gradedQuotMk (diagImageSubmodule A n)) 2) ∧
        LinearMap.range (GradedLoc1.map (diagQuotMap A n) 2) =
          LinearMap.ker
            (GradedLoc1.map (heq.symm ▸ gradedQuotMk (diagImageSubmodule A n)) 2) := by
      rintro _ rfl
      exact GradedLoc1.map_exact 2
        (diagQuotMap A n) (gradedQuotMk (diagImageSubmodule A n))
        (fun k x y hxy ↦ by
          obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective ((orbifoldSubmodule A n).sub k) x
          obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective ((orbifoldSubmodule A n).sub k) y
          change Submodule.Quotient.mk f = Submodule.Quotient.mk g
          rw [Submodule.Quotient.eq, mem_orbifoldSubmodule_iff]
          intro i
          have hi := congr_fun hxy i
          change Submodule.Quotient.mk f = Submodule.Quotient.mk g at hi
          rw [Submodule.Quotient.eq] at hi; exact hi)
        (fun k x ↦ by
          change Submodule.Quotient.mk ((diagQuotMap A n).map k x) = 0
          rw [Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩)
        (fun k y hy ↦ by
          change Submodule.Quotient.mk y = 0 at hy
          rw [Submodule.Quotient.mk_eq_zero] at hy; exact hy)
        (fun r c ↦ by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
          exact ⟨r, le_rfl, y, (shiftTo_refl _ _ _ _ _).symm⟩)
    exact hgen (orbifoldCoker A n) (orbifoldCoker_def A n)
  let qCoker := GradedLoc1.map (cokerMkHom A n) 2
  have hker_coker : LinearMap.ker qCoker ≤ LinearMap.ker (quotProd.comp prodMap) := by
    intro z hz
    rw [← hhex_coker.2.2] at hz
    rcases hz with ⟨w, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    funext p
    change Submodule.Quotient.mk (prodMap (GradedLoc1.map (diagQuotMap A n) 2 w) p) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    induction w using GradedLoc1.ind with | _ r q =>
    obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective ((orbifoldSubmodule A n).sub _) q
    refine ⟨GradedLoc1.mk 2 r f, funext fun i ↦ ?_⟩
    change evalLineAt p i (GradedLoc1.mk 2 r f) =
      Lline p i (GradedLoc1.map (projP i.val) 2
        (GradedLoc1.map (diagQuotMap A n) 2 (GradedLoc1.mk 2 r q)))
    rw [← hLline p i, GradedLoc1.map_mk, GradedLoc1.map_mk, GradedLoc1.map_mk]
    congr 1; congr 1
    rw [← hf]; rfl
  let eCoker := LinearMap.quotKerEquivOfSurjective qCoker hhex_coker.2.1
  let Ψ : GradedLoc1 (orbifoldCoker A n) 2 →ₗ[ℂ] ((p : A.pts) → (Y p ⧸ Dp p)) :=
    (Submodule.liftQ (LinearMap.ker qCoker) (quotProd.comp prodMap) hker_coker).comp
      eCoker.symm.toLinearMap
  have hΨ_surj : Function.Surjective Ψ := by
    intro v
    have hq_surj : Function.Surjective quotProd := fun w ↦ by
      have hlift : ∀ p : A.pts, ∃ y : Y p, Submodule.Quotient.mk y = w p :=
        fun p ↦ Submodule.Quotient.mk_surjective (Dp p) (w p)
      choose y hy using hlift
      exact ⟨y, funext hy⟩
    obtain ⟨u, rfl⟩ := hq_surj v
    obtain ⟨z, rfl⟩ := hprod_surj u
    refine ⟨qCoker z, ?_⟩
    dsimp only [Ψ]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have heq : eCoker.symm (qCoker z) = Submodule.Quotient.mk z := by
      apply eCoker.injective; rw [eCoker.apply_symm_apply]; rfl
    rw [heq]; rfl
  have hfin_k : FiniteDimensional ℂ (GradedLoc1 (orbifoldCoker A n) 2) :=
    isFiniteDimensional_orbifoldCoker_loc2 A n
  have hfin_dom : Module.finrank ℂ ((p : A.pts) → (Y p ⧸ Dp p)) ≤
      Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) := by
    have hr := LinearMap.finrank_range_le Ψ
    rw [LinearMap.range_eq_top.mpr hΨ_surj, finrank_top] at hr
    exact hr
  have hDp_le : ∀ p : A.pts,
      Module.finrank ℂ (Dp p) ≤ (2 * n + 1) * (jetIdx (Np p)).card := by
    intro p
    let stdJet : GradedLoc1 (E0 n) 2 →ₗ[ℂ] (Fin (2 * n + 1) → jetIdx (Np p) → ℂ) :=
      { toFun := fun x v ↦
          jetTrunc (Np p) (shiftToOrigin (p.val.rep 0 / p.val.rep 2) (p.val.rep 1 / p.val.rep 2)
            (frameLocMap stdFrame n (GradedLoc1.toGradedLoc (E0 n) 2 x) v)),
        map_add' := fun x y ↦ funext fun v ↦ by simp only [map_add, Pi.add_apply],
        map_smul' := fun c x ↦ funext fun v ↦ by
          simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
    have hker_le : LinearMap.ker stdJet ≤ LinearMap.ker (diagLoc p) := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hstd_vo : ∀ v : Fin (2 * n + 1),
          VanishOrder (Np p)
            (shiftToOrigin (p.val.rep 0 / p.val.rep 2) (p.val.rep 1 / p.val.rep 2)
              (frameLocMap stdFrame n (GradedLoc1.toGradedLoc (E0 n) 2 x) v)) :=
        fun v ↦ (vanishOrder_iff_jetTrunc (Np p) _).mpr (congr_fun hx v)
      funext i u
      obtain ⟨C, hC⟩ := frameLocMap_linear_comb_std (lineFrame A i.val)
        (lineFrame_B2 A i.val).1 (lineFrame_B2 A i.val).2 n
      have hframe_vo : VanishOrder (Np p)
          (shiftToOrigin (p.val.rep 0 / p.val.rep 2) (p.val.rep 1 / p.val.rep 2)
            (frameLocMap (lineFrame A i.val) n (GradedLoc1.toGradedLoc (E0 n) 2 x) u)) := by
        rw [hC (GradedLoc1.toGradedLoc (E0 n) 2 x) u, map_sum]
        refine vanishOrder_sum Finset.univ _ fun v _ ↦ ?_
        rw [map_smul]
        exact vanishOrder_smul (C u v) (hstd_vo v)
      have hpi : p.val.rep ⬝ᵥ A.forms i.val = 0 := (Finset.mem_filter.mp i.property).2
      exact lineJetTrunc_eq_zero_of_vanishOrder (orbifoldExp (2 * n) 3 d u) (Np p)
        (vanishOrder_shiftY_lineCoord A i.val p.property hpi (Np p) hframe_vo)
    let φ := Submodule.liftQ (LinearMap.ker stdJet) (diagLoc p) hker_le
    let eStd := LinearMap.quotKerEquivRange stdJet
    have hfin_q : FiniteDimensional ℂ (GradedLoc1 (E0 n) 2 ⧸ LinearMap.ker stdJet) :=
      LinearEquiv.finiteDimensional eStd.symm
    have hrange_eq : LinearMap.range φ = Dp p := by
      ext y; simp only [LinearMap.mem_range, Dp]
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩
    calc Module.finrank ℂ (Dp p)
        = Module.finrank ℂ (LinearMap.range φ) := by rw [hrange_eq]
      _ ≤ Module.finrank ℂ (GradedLoc1 (E0 n) 2 ⧸ LinearMap.ker stdJet) :=
          LinearMap.finrank_range_le φ
      _ = Module.finrank ℂ (LinearMap.range stdJet) := eStd.finrank_eq
      _ ≤ Module.finrank ℂ (Fin (2 * n + 1) → jetIdx (Np p) → ℂ) :=
          Submodule.finrank_le (LinearMap.range stdJet)
      _ = (2 * n + 1) * (jetIdx (Np p)).card := by
          simp [Module.finrank_pi_fintype, Fintype.card_coe]
  have hYp_dim : ∀ p : A.pts,
      Module.finrank ℂ (Y p) =
        A.mult p.val * ∑ u : Fin (2 * n + 1),
          (lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p)).card := by
    intro p
    dsimp only [Y]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]
    have hcard : (I p).card = A.mult p.val := (LineArrangementForms.mult_def A p.val).symm
    rw [hcard]
  have hsum_quot : (Module.finrank ℂ ((p : A.pts) → (Y p ⧸ Dp p)) : ℤ) =
      ∑ p : A.pts, ((Module.finrank ℂ (Y p) : ℤ) - (Module.finrank ℂ (Dp p) : ℤ)) := by
    rw [Module.finrank_pi_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hadd := Submodule.finrank_quotient_add_finrank (Dp p)
    omega
  have hge_sub : ∑ p : A.pts,
      ((A.mult p.val : ℤ) *
          ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p)).card : ℤ) -
        (2 * (n : ℤ) + 1) * ((jetIdx (Np p)).card : ℤ)) ≤
      (Module.finrank ℂ ((p : A.pts) → (Y p ⧸ Dp p)) : ℤ) := by
    rw [hsum_quot]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    have h1 := hYp_dim p
    have h2 := hDp_le p
    have h1z : (Module.finrank ℂ (Y p) : ℤ) =
        (A.mult p.val : ℤ) * ∑ u : Fin (2 * n + 1),
          ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p)).card : ℤ) := by
      rw [h1]; push_cast; rfl
    have h2z : (Module.finrank ℂ (Dp p) : ℤ) ≤
        (2 * (n : ℤ) + 1) * ((jetIdx (Np p)).card : ℤ) := by
      exact_mod_cast h2
    linarith
  have hsum_attach :
      ∑ p ∈ A.pts,
        ((A.mult p : ℤ) *
            ∑ u : Fin (2 * n + 1),
              ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (jetOrder p)).card : ℤ) -
          (2 * (n : ℤ) + 1) * ((jetIdx (jetOrder p)).card : ℤ)) =
      ∑ p : A.pts,
        ((A.mult p.val : ℤ) *
            ∑ u : Fin (2 * n + 1),
              ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (Np p)).card : ℤ) -
          (2 * (n : ℤ) + 1) * ((jetIdx (Np p)).card : ℤ)) :=
    (Finset.sum_coe_sort A.pts _).symm
  rw [hsum_attach]
  exact hge_sub.trans (Int.ofNat_le.mpr hfin_dom)

/-- Multipoint local lower bound on `GradedLoc1 (orbifoldCoker A n) j` on an arbitrary standard
affine chart `j : Fin 3`, for any symmetric power index `n : ℕ` and arbitrary per-point jet
truncation orders `jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ`. -/
theorem finrank_orbifoldCoker_loc_ge {d : ℕ} (A : LineArrangementForms d)
    (j : Fin 3) (n : ℕ) (jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ) :
    ∑ p ∈ A.pts,
      ((A.mult p : ℤ) *
          ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (jetOrder p)).card : ℤ) -
        (2 * (n : ℤ) + 1) * ((jetIdx (jetOrder p)).card : ℤ)) ≤
      (Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) j) : ℤ) := by
  rw [finrank_orbifoldCoker_loc_eq A n j]
  exact finrank_orbifoldCoker_loc2_ge A n jetOrder

/-- Coordinate-free Čech Euler-characteristic lower bound for `orbifoldCoker A n` for any
symmetric power index `n : ℕ` and arbitrary per-point jet truncation orders `jetOrder`. -/
theorem eulerChar_orbifoldCoker_ge {d : ℕ} (A : LineArrangementForms d)
    (n : ℕ) (jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ) :
    ∑ p ∈ A.pts,
      ((A.mult p : ℤ) *
          ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) 3 d u) (jetOrder p)).card : ℤ) -
        (2 * (n : ℤ) + 1) * ((jetIdx (jetOrder p)).card : ℤ)) ≤
      (cechComplex (orbifoldCoker A n)).eulerChar := by
  rw [eulerChar_orbifoldCoker A n]
  exact finrank_orbifoldCoker_loc2_ge A n jetOrder

/-! ### Rational-weight summation bounds and asymptotic Euler characteristic -/

private lemma two_mul_sum_range_sub (A : ℤ) (c : ℕ) :
    2 * ∑ t ∈ Finset.range c, (A - (t : ℤ)) = (c : ℤ) * (2 * A - (c : ℤ) + 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma two_mul_sum_range (K : ℕ) :
    2 * ∑ w ∈ Finset.range (K + 1), (w : ℤ) = (K : ℤ) * ((K : ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma six_mul_sum_sq_range (K : ℕ) :
    6 * ∑ w ∈ Finset.range (K + 1), (w : ℤ) ^ 2 =
      (K : ℤ) * ((K : ℤ) + 1) * (2 * (K : ℤ) + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; ring

private lemma sum_fin_rev (K : ℕ) (f : ℕ → ℤ) :
    ∑ u : Fin (K + 1), f (K - u.val) = ∑ w ∈ Finset.range (K + 1), f w := by
  refine Finset.sum_bij (fun u _ ↦ K - u.val) ?_ ?_ ?_ ?_
  · intro u _; exact Finset.mem_range.mpr (by omega)
  · intro u₁ _ u₂ _ h; apply Fin.ext; omega
  · intro w hw
    have hw' := Finset.mem_range.mp hw
    exact ⟨⟨K - w, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro _ _; rfl

private lemma sum_fin_sub_gen (N : ℕ) :
    2 * ∑ u : Fin (N + 1), ((N - u.val : ℕ) : ℤ) = (N : ℤ) * ((N : ℤ) + 1) := by
  rw [sum_fin_rev N (fun w ↦ (w : ℤ))]
  exact two_mul_sum_range N

private lemma six_mul_sum_fin_sub_gen_sq (N : ℕ) :
    6 * ∑ u : Fin (N + 1), ((N - u.val : ℕ) : ℤ) ^ 2 =
      (N : ℤ) * ((N : ℤ) + 1) * (2 * (N : ℤ) + 1) := by
  rw [sum_fin_rev N (fun w ↦ (w : ℤ) ^ 2)]
  exact six_mul_sum_sq_range N

private lemma sum_fin_sub (n : ℕ) :
    ∑ u : Fin (2 * n + 1), ((2 * n - u.val : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 + (n : ℤ) := by
  have h1 := sum_fin_sub_gen (2 * n)
  push_cast at h1; linarith

private lemma six_mul_sum_fin_sub_sq (n : ℕ) :
    6 * ∑ u : Fin (2 * n + 1), ((2 * n - u.val : ℕ) : ℤ) ^ 2 =
      16 * (n : ℤ) ^ 3 + 12 * (n : ℤ) ^ 2 + 2 * (n : ℤ) := by
  have h1 := six_mul_sum_fin_sub_gen_sq (2 * n)
  push_cast at h1; linarith

/-- Two-sided divisibility bounds for the rational-weight orbifold exponent `orbifoldExp N p d u`
whenever `0 < d`. -/
theorem orbifoldExp_bounds {N p d : ℕ} (hd : 0 < d) (u : Fin (N + 1)) :
    p * (N - u.val) ≤ d * orbifoldExp N p d u ∧
      d * orbifoldExp N p d u ≤ p * (N - u.val) + (d - 1) := by
  rw [orbifoldExp_def]
  have hdiv := Nat.div_add_mod (p * (N - u.val) + d - 1) d
  have hmod := Nat.mod_lt (p * (N - u.val) + d - 1) hd
  omega

/-- Cubic upper bound for the Euler-characteristic sum of a single-line rational-weight orbifold
quotient `lineFiltrationQuot ha N p d`, valid for all `N, p, d : ℕ` with `0 < d`. -/
theorem orbifold_line_sum_le {N p d : ℕ} (hd : 0 < d) :
    12 * (d : ℤ) ^ 2 *
        ∑ u : Fin (N + 1), ∑ t ∈ Finset.range (orbifoldExp N p d u),
          ((N + u.val : ℤ) - t + 1) ≤
      (8 * (d : ℤ) * (p : ℤ) - 2 * (p : ℤ) ^ 2) * (N : ℤ) ^ 3 +
        (84 * (d : ℤ) ^ 2 + 40 * (d : ℤ) * (p : ℤ)) * (N : ℤ) ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    simp [orbifoldExp_zero]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
  have hdz : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hNz : (1 : ℤ) ≤ N := by exact_mod_cast hN1
  have hd0 : (0 : ℤ) ≤ d := by linarith
  have hN0z : (0 : ℤ) ≤ N := by linarith
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hterm : ∀ u : Fin (N + 1),
      12 * (d : ℤ) ^ 2 * ∑ t ∈ Finset.range (orbifoldExp N p d u),
        ((N + u.val : ℤ) - t + 1) ≤
      24 * (d : ℤ) * (p : ℤ) * (N : ℤ) * ((N - u.val : ℕ) : ℤ) -
        (12 * (d : ℤ) * (p : ℤ) + 6 * (p : ℤ) ^ 2) * ((N - u.val : ℕ) : ℤ) ^ 2 +
        (42 * (d : ℤ) ^ 2 + 18 * (d : ℤ) * (p : ℤ)) * (N : ℤ) := by
    intro u
    let w : ℤ := ((N - u.val : ℕ) : ℤ)
    let X : ℤ := (d : ℤ) * (orbifoldExp N p d u : ℤ)
    have hw0 : 0 ≤ w := Int.natCast_nonneg _
    have hwN : w ≤ (N : ℤ) := by
      have : N - u.val ≤ N := Nat.sub_le _ _
      dsimp only [w]; exact_mod_cast this
    have hb := orbifoldExp_bounds (p := p) hd u
    have hXlo : (p : ℤ) * w ≤ X := by dsimp only [w, X]; exact_mod_cast hb.1
    have hXhi : X ≤ (p : ℤ) * w + (d : ℤ) := by
      have hb2 : d * orbifoldExp N p d u ≤ p * (N - u.val) + d := le_trans hb.2 (by omega)
      dsimp only [w, X]; exact_mod_cast hb2
    have hrew : ∑ t ∈ Finset.range (orbifoldExp N p d u), ((N + u.val : ℤ) - t + 1) =
        ∑ t ∈ Finset.range (orbifoldExp N p d u), ((2 * (N : ℤ) - w + 1) - (t : ℤ)) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have huw : (u.val : ℤ) + w = (N : ℤ) := by
        have : u.val + (N - u.val) = N := by omega
        dsimp only [w]; exact_mod_cast this
      linarith
    have h2S : 2 * (d : ℤ) ^ 2 *
        ∑ t ∈ Finset.range (orbifoldExp N p d u), ((N + u.val : ℤ) - t + 1) =
        X * ((d : ℤ) * (4 * (N : ℤ) - 2 * w + 3) - X) := by
      rw [hrew]
      have h := two_mul_sum_range_sub (2 * (N : ℤ) - w + 1) (orbifoldExp N p d u)
      have h' : 2 * (d : ℤ) ^ 2 *
          ∑ t ∈ Finset.range (orbifoldExp N p d u), (2 * (N : ℤ) - w + 1 - (t : ℤ)) =
          (d : ℤ) ^ 2 * (2 * ∑ t ∈ Finset.range (orbifoldExp N p d u),
            (2 * (N : ℤ) - w + 1 - (t : ℤ))) := by ring
      rw [h', h]; dsimp only [X]; ring
    let δ : ℤ := X - (p : ℤ) * w
    have hδ0 : 0 ≤ δ := by linarith
    have hδd : δ ≤ d := by linarith
    have hmain : X * ((d : ℤ) * (4 * (N : ℤ) - 2 * w + 3) - X) ≤
        (p : ℤ) * w * ((d : ℤ) * (4 * (N : ℤ) - 2 * w) - (p : ℤ) * w) +
          (7 * (d : ℤ) ^ 2 + 3 * (d : ℤ) * (p : ℤ)) * (N : ℤ) := by
      have hid : (p : ℤ) * w * ((d : ℤ) * (4 * (N : ℤ) - 2 * w) - (p : ℤ) * w) +
          (7 * (d : ℤ) ^ 2 + 3 * (d : ℤ) * (p : ℤ)) * (N : ℤ) -
          X * ((d : ℤ) * (4 * (N : ℤ) - 2 * w + 3) - X) =
          4 * (d : ℤ) * (N : ℤ) * ((d : ℤ) - δ) +
            3 * (d : ℤ) * ((d : ℤ) * (N : ℤ) - δ) +
            3 * (d : ℤ) * (p : ℤ) * ((N : ℤ) - w) +
            2 * (d : ℤ) * w * δ + 2 * (p : ℤ) * w * δ + δ ^ 2 := by
        dsimp only [δ]; ring
      have hdd : 0 ≤ (d : ℤ) - δ := by linarith
      have hdNd : 0 ≤ (d : ℤ) * (N : ℤ) - δ := by nlinarith
      have hNw : 0 ≤ (N : ℤ) - w := by linarith
      have hp1 : 0 ≤ 4 * (d : ℤ) * (N : ℤ) * ((d : ℤ) - δ) := by positivity
      have hp2 : 0 ≤ 3 * (d : ℤ) * ((d : ℤ) * (N : ℤ) - δ) := by positivity
      have hp3 : 0 ≤ 3 * (d : ℤ) * (p : ℤ) * ((N : ℤ) - w) := by positivity
      have hp4 : 0 ≤ 2 * (d : ℤ) * w * δ + 2 * (p : ℤ) * w * δ + δ ^ 2 := by positivity
      linarith
    have hmul6 : 6 * (2 * (d : ℤ) ^ 2 *
        ∑ t ∈ Finset.range (orbifoldExp N p d u), ((N + u.val : ℤ) - t + 1)) =
        12 * (d : ℤ) ^ 2 * ∑ t ∈ Finset.range (orbifoldExp N p d u),
          ((N + u.val : ℤ) - t + 1) := by ring
    rw [← hmul6, h2S]
    have hstep := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℤ) ≤ 6)
    have hrhs : 6 * ((p : ℤ) * w * ((d : ℤ) * (4 * (N : ℤ) - 2 * w) - (p : ℤ) * w) +
        (7 * (d : ℤ) ^ 2 + 3 * (d : ℤ) * (p : ℤ)) * (N : ℤ)) =
        24 * (d : ℤ) * (p : ℤ) * (N : ℤ) * w -
          (12 * (d : ℤ) * (p : ℤ) + 6 * (p : ℤ) ^ 2) * w ^ 2 +
          (42 * (d : ℤ) ^ 2 + 18 * (d : ℤ) * (p : ℤ)) * (N : ℤ) := by ring
    linarith
  rw [Finset.mul_sum]
  calc ∑ u : Fin (N + 1),
        12 * (d : ℤ) ^ 2 * ∑ t ∈ Finset.range (orbifoldExp N p d u),
          ((N + u.val : ℤ) - t + 1)
      ≤ ∑ u : Fin (N + 1),
          (24 * (d : ℤ) * (p : ℤ) * (N : ℤ) * ((N - u.val : ℕ) : ℤ) -
            (12 * (d : ℤ) * (p : ℤ) + 6 * (p : ℤ) ^ 2) * ((N - u.val : ℕ) : ℤ) ^ 2 +
            (42 * (d : ℤ) ^ 2 + 18 * (d : ℤ) * (p : ℤ)) * (N : ℤ)) :=
        Finset.sum_le_sum fun u _ ↦ hterm u
    _ = 12 * (d : ℤ) * (p : ℤ) * (N : ℤ) *
            (2 * ∑ u : Fin (N + 1), ((N - u.val : ℕ) : ℤ)) -
          (2 * (d : ℤ) * (p : ℤ) + (p : ℤ) ^ 2) *
            (6 * ∑ u : Fin (N + 1), ((N - u.val : ℕ) : ℤ) ^ 2) +
          (42 * (d : ℤ) ^ 2 + 18 * (d : ℤ) * (p : ℤ)) * (N : ℤ) * ((N : ℤ) + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (8 * (d : ℤ) * (p : ℤ) - 2 * (p : ℤ) ^ 2) * (N : ℤ) ^ 3 +
          (84 * (d : ℤ) ^ 2 + 40 * (d : ℤ) * (p : ℤ)) * (N : ℤ) ^ 2 := by
        rw [sum_fin_sub_gen, six_mul_sum_fin_sub_gen_sq]
        have hdiff : ((8 * (d : ℤ) * (p : ℤ) - 2 * (p : ℤ) ^ 2) * (N : ℤ) ^ 3 +
              (84 * (d : ℤ) ^ 2 + 40 * (d : ℤ) * (p : ℤ)) * (N : ℤ) ^ 2) -
            (12 * (d : ℤ) * (p : ℤ) * (N : ℤ) * ((N : ℤ) * ((N : ℤ) + 1)) -
              (2 * (d : ℤ) * (p : ℤ) + (p : ℤ) ^ 2) *
                ((N : ℤ) * ((N : ℤ) + 1) * (2 * (N : ℤ) + 1)) +
              (42 * (d : ℤ) ^ 2 + 18 * (d : ℤ) * (p : ℤ)) * (N : ℤ) * ((N : ℤ) + 1)) =
            (42 * (d : ℤ) ^ 2 + 16 * (d : ℤ) * (p : ℤ)) * ((N : ℤ) ^ 2 - (N : ℤ)) +
              3 * (p : ℤ) ^ 2 * (N : ℤ) ^ 2 + (p : ℤ) ^ 2 * (N : ℤ) := by ring
        have hnn : 0 ≤ (N : ℤ) ^ 2 - (N : ℤ) := by nlinarith
        have hpos : 0 ≤ (42 * (d : ℤ) ^ 2 + 16 * (d : ℤ) * (p : ℤ)) * ((N : ℤ) ^ 2 - (N : ℤ)) +
            3 * (p : ℤ) ^ 2 * (N : ℤ) ^ 2 + (p : ℤ) ^ 2 * (N : ℤ) := by positivity
        linarith

/-- General multipoint local jet-truncation lower bound with explicit quadratic defect
`-12 n (d N_pt - r p n)²` for any weight `p / d` (`0 < d`), multiplicity `r`, symmetric degree
`2 * n`, and truncation order `N_pt` satisfying `2 * p * n ≤ d * N_pt`. -/
theorem orbifold_jet_point_sum_ge {n p d r N_pt : ℕ} (hd : 0 < d) (hN : 2 * p * n ≤ d * N_pt) :
    let Y : ℤ := (d : ℤ) * (N_pt : ℤ)
    (12 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 - 16 * (r : ℤ) * (p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        12 * (n : ℤ) * (Y - (r : ℤ) * (p : ℤ) * (n : ℤ)) ^ 2 +
        (12 * (r : ℤ) * (p : ℤ) * Y * (n : ℤ) -
          12 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 -
          2 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) -
          6 * Y ^ 2 - 12 * (d : ℤ) * (n : ℤ) * Y - 6 * (d : ℤ) * Y) ≤
      12 * (d : ℤ) ^ 2 *
        ((r : ℤ) * ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) -
          (2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ)) := by
  intro Y
  have hdz : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℤ) ≤ d := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  have hY_ge : 2 * (p : ℤ) * (n : ℤ) ≤ Y := by dsimp only [Y]; exact_mod_cast hN
  have hline_pt : ∀ u : Fin (2 * n + 1),
      2 * (p : ℤ) * Y * ((2 * n - u.val : ℕ) : ℤ) -
          (p : ℤ) ^ 2 * ((2 * n - u.val : ℕ) : ℤ) ^ 2 ≤
        2 * (d : ℤ) ^ 2 *
          ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) := by
    intro u
    have hb := orbifoldExp_bounds (p := p) hd u
    have hcu_le : orbifoldExp (2 * n) p d u ≤ N_pt := by
      have h1 : d * orbifoldExp (2 * n) p d u ≤ 2 * p * n + d - 1 := by
        have hsub : 2 * n - u.val ≤ 2 * n := Nat.sub_le _ _
        have hle1 : p * (2 * n - u.val) ≤ p * (2 * n) := Nat.mul_le_mul_left p hsub
        have hle2 : p * (2 * n) = 2 * p * n := by ring
        omega
      by_contra hgt; push Not at hgt
      have hmul1 : d * (N_pt + 1) ≤ d * orbifoldExp (2 * n) p d u := Nat.mul_le_mul_left d hgt
      have hmul2 : d * (N_pt + 1) = d * N_pt + d := by ring
      omega
    have hcard := two_mul_card_lineJetIdx hcu_le
    let w : ℤ := ((2 * n - u.val : ℕ) : ℤ)
    let X : ℤ := (d : ℤ) * (orbifoldExp (2 * n) p d u : ℤ)
    have hw0 : 0 ≤ w := Int.natCast_nonneg _
    have hw2n : w ≤ 2 * (n : ℤ) := by
      have : 2 * n - u.val ≤ 2 * n := Nat.sub_le _ _
      dsimp only [w]; exact_mod_cast this
    have hXlo : (p : ℤ) * w ≤ X := by dsimp only [w, X]; exact_mod_cast hb.1
    have hXhi : X ≤ (p : ℤ) * w + (d : ℤ) := by
      have hb2 : d * orbifoldExp (2 * n) p d u ≤ p * (2 * n - u.val) + d := le_trans hb.2 (by omega)
      dsimp only [w, X]; exact_mod_cast hb2
    have hval : 2 * (d : ℤ) ^ 2 *
        ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) =
        X * (2 * Y - X + (d : ℤ)) := by
      calc 2 * (d : ℤ) ^ 2 * ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ)
          = (d : ℤ) ^ 2 * (2 * ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ)) := by
            ring
        _ = (d : ℤ) ^ 2 * ((orbifoldExp (2 * n) p d u : ℤ) *
              (2 * (N_pt : ℤ) - (orbifoldExp (2 * n) p d u : ℤ) + 1)) := by rw [hcard]
        _ = ((d : ℤ) * (orbifoldExp (2 * n) p d u : ℤ)) *
              (2 * ((d : ℤ) * (N_pt : ℤ)) -
                (d : ℤ) * (orbifoldExp (2 * n) p d u : ℤ) + (d : ℤ)) := by ring
        _ = X * (2 * Y - X + (d : ℤ)) := by dsimp only [X, Y]
    rw [hval]
    let δ : ℤ := X - (p : ℤ) * w
    have hδ0 : 0 ≤ δ := by linarith
    have hδd : δ ≤ d := by linarith
    have hid : X * (2 * Y - X + (d : ℤ)) - (2 * (p : ℤ) * Y * w - (p : ℤ) ^ 2 * w ^ 2) =
        (p : ℤ) * w * ((d : ℤ) - δ) + δ * (2 * Y - (p : ℤ) * w + ((d : ℤ) - δ)) := by
      dsimp only [δ]; ring
    have hdd : 0 ≤ (d : ℤ) - δ := by linarith
    have hY0 : 0 ≤ Y := by dsimp only [Y]; positivity
    have hpw_le : (p : ℤ) * w ≤ 2 * (p : ℤ) * (n : ℤ) := by nlinarith
    have hrem : 0 ≤ 2 * Y - (p : ℤ) * w + ((d : ℤ) - δ) := by linarith
    have hp1 : 0 ≤ (p : ℤ) * w * ((d : ℤ) - δ) := by positivity
    have hp2 : 0 ≤ δ * (2 * Y - (p : ℤ) * w + ((d : ℤ) - δ)) := by positivity
    linarith
  have hline_sum : 24 * (r : ℤ) * (p : ℤ) * Y * (n : ℤ) ^ 2 -
        16 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ^ 3 +
        12 * (r : ℤ) * (p : ℤ) * Y * (n : ℤ) -
        12 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 -
        2 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ≤
      12 * (d : ℤ) ^ 2 * (r : ℤ) * ∑ u : Fin (2 * n + 1),
        ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) := by
    have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hline_pt u) (by linarith : (0 : ℤ) ≤ 6 * (r : ℤ))
    have h2 : ∑ u : Fin (2 * n + 1),
        6 * (r : ℤ) * (2 * (d : ℤ) ^ 2 *
          ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ)) =
        12 * (d : ℤ) ^ 2 * (r : ℤ) * ∑ u : Fin (2 * n + 1),
          ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
    have h3 : ∑ u : Fin (2 * n + 1),
        6 * (r : ℤ) * (2 * (p : ℤ) * Y * ((2 * n - u.val : ℕ) : ℤ) -
          (p : ℤ) ^ 2 * ((2 * n - u.val : ℕ) : ℤ) ^ 2) =
        12 * (r : ℤ) * (p : ℤ) * Y * ∑ u : Fin (2 * n + 1), ((2 * n - u.val : ℕ) : ℤ) -
          (r : ℤ) * (p : ℤ) ^ 2 *
            (6 * ∑ u : Fin (2 * n + 1), ((2 * n - u.val : ℕ) : ℤ) ^ 2) := by
      have hexp : ∀ u : Fin (2 * n + 1),
          6 * (r : ℤ) * (2 * (p : ℤ) * Y * ((2 * n - u.val : ℕ) : ℤ) -
            (p : ℤ) ^ 2 * ((2 * n - u.val : ℕ) : ℤ) ^ 2) =
          12 * (r : ℤ) * (p : ℤ) * Y * ((2 * n - u.val : ℕ) : ℤ) -
            6 * (r : ℤ) * (p : ℤ) ^ 2 * ((2 * n - u.val : ℕ) : ℤ) ^ 2 := fun u ↦ by ring
      rw [Finset.sum_congr rfl fun u _ ↦ hexp u, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      ring
    rw [h2, h3, sum_fin_sub, six_mul_sum_fin_sub_sq] at h1
    linarith
  have hjet : 12 * (d : ℤ) ^ 2 * ((2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ)) =
      12 * (n : ℤ) * Y ^ 2 + 6 * Y ^ 2 + 12 * (d : ℤ) * (n : ℤ) * Y + 6 * (d : ℤ) * Y := by
    have hj := two_mul_card_jetIdx N_pt
    calc 12 * (d : ℤ) ^ 2 * ((2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ))
        = 6 * (2 * (n : ℤ) + 1) * (d : ℤ) ^ 2 * (2 * ((jetIdx N_pt).card : ℤ)) := by ring
      _ = 6 * (2 * (n : ℤ) + 1) * Y * (Y + (d : ℤ)) := by dsimp only [Y]; rw [hj]; ring
      _ = _ := by ring
  have hsq : (12 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 - 16 * (r : ℤ) * (p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
      12 * (n : ℤ) * (Y - (r : ℤ) * (p : ℤ) * (n : ℤ)) ^ 2 =
      24 * (r : ℤ) * (p : ℤ) * Y * (n : ℤ) ^ 2 -
        16 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ^ 3 - 12 * (n : ℤ) * Y ^ 2 := by ring
  have hsub_eq : 12 * (d : ℤ) ^ 2 *
      ((r : ℤ) * ∑ u : Fin (2 * n + 1),
          ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) -
        (2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ)) =
      12 * (d : ℤ) ^ 2 * (r : ℤ) * ∑ u : Fin (2 * n + 1),
          ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) -
        12 * (d : ℤ) ^ 2 * ((2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ)) := by ring
  rw [hsub_eq, hjet]
  linarith

/-- Cubic-leading point contribution lower bound for any multiplicity `r ≥ 2`, weight `p / d`
(`0 < d`), `n ≥ 1`, and point truncation order `N_pt` satisfying `r p n ≤ d N_pt ≤ r p n + d`. -/
theorem orbifold_coker_term_ge {n p d r N_pt : ℕ} (hd : 0 < d) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hlo : r * p * n ≤ d * N_pt) (hhi : d * N_pt ≤ r * p * n + d) :
    (12 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 - 16 * (r : ℤ) * (p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        (14 * (r : ℤ) * (p : ℤ) ^ 2 + 18 * (d : ℤ) * (r : ℤ) * (p : ℤ) +
          36 * (d : ℤ) ^ 2) * (n : ℤ) ^ 2 ≤
      12 * (d : ℤ) ^ 2 *
        ((r : ℤ) * ∑ u : Fin (2 * n + 1),
            ((lineJetIdx (orbifoldExp (2 * n) p d u) N_pt).card : ℤ) -
          (2 * (n : ℤ) + 1) * ((jetIdx N_pt).card : ℤ)) := by
  have h2pn : 2 * p * n ≤ d * N_pt := by
    calc 2 * p * n ≤ r * p * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right p hr)
      _ ≤ d * N_pt := hlo
  have hbase := orbifold_jet_point_sum_ge (r := r) hd h2pn
  let Y : ℤ := (d : ℤ) * (N_pt : ℤ)
  let ε : ℤ := Y - (r : ℤ) * (p : ℤ) * (n : ℤ)
  have hdz : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hnz : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hrz : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  have hd0 : (0 : ℤ) ≤ d := by linarith
  have hn0 : (0 : ℤ) ≤ n := by linarith
  have hr0 : (0 : ℤ) ≤ r := by linarith
  have hYlo : (r : ℤ) * (p : ℤ) * (n : ℤ) ≤ Y := by dsimp only [Y]; exact_mod_cast hlo
  have hYhi : Y ≤ (r : ℤ) * (p : ℤ) * (n : ℤ) + (d : ℤ) := by
    dsimp only [Y]; exact_mod_cast hhi
  have hε0 : 0 ≤ ε := by dsimp only [ε]; linarith
  have hεd : ε ≤ d := by dsimp only [ε]; linarith
  have hdiff : ((12 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 - 16 * (r : ℤ) * (p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        12 * (n : ℤ) * (Y - (r : ℤ) * (p : ℤ) * (n : ℤ)) ^ 2 +
        (12 * (r : ℤ) * (p : ℤ) * Y * (n : ℤ) -
          12 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 -
          2 * (r : ℤ) * (p : ℤ) ^ 2 * (n : ℤ) -
          6 * Y ^ 2 - 12 * (d : ℤ) * (n : ℤ) * Y - 6 * (d : ℤ) * Y)) -
      ((12 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 - 16 * (r : ℤ) * (p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        (14 * (r : ℤ) * (p : ℤ) ^ 2 + 18 * (d : ℤ) * (r : ℤ) * (p : ℤ) +
          36 * (d : ℤ) ^ 2) * (n : ℤ) ^ 2) =
      6 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 +
        (2 * (r : ℤ) * (p : ℤ) ^ 2 + 6 * (d : ℤ) * (r : ℤ) * (p : ℤ)) *
          ((n : ℤ) ^ 2 - (n : ℤ)) +
        12 * (d : ℤ) * (n : ℤ) * ((d : ℤ) - ε) +
        12 * (n : ℤ) * ((d : ℤ) ^ 2 - ε ^ 2) +
        6 * ((d : ℤ) ^ 2 * (n : ℤ) ^ 2 - ε ^ 2) +
        6 * (d : ℤ) * ((d : ℤ) * (n : ℤ) ^ 2 - ε) +
        24 * (d : ℤ) ^ 2 * ((n : ℤ) ^ 2 - (n : ℤ)) := by
    dsimp only [ε]; ring
  have hnn : 0 ≤ (n : ℤ) ^ 2 - (n : ℤ) := by nlinarith
  have hdε : 0 ≤ (d : ℤ) - ε := by linarith
  have hd2ε2 : 0 ≤ (d : ℤ) ^ 2 - ε ^ 2 := by nlinarith
  have hd2n2ε2 : 0 ≤ (d : ℤ) ^ 2 * (n : ℤ) ^ 2 - ε ^ 2 := by nlinarith
  have hdn2ε : 0 ≤ (d : ℤ) * (n : ℤ) ^ 2 - ε := by nlinarith
  have hpos : 0 ≤ 6 * (r : ℤ) ^ 2 * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 +
      (2 * (r : ℤ) * (p : ℤ) ^ 2 + 6 * (d : ℤ) * (r : ℤ) * (p : ℤ)) *
        ((n : ℤ) ^ 2 - (n : ℤ)) +
      12 * (d : ℤ) * (n : ℤ) * ((d : ℤ) - ε) +
      12 * (n : ℤ) * ((d : ℤ) ^ 2 - ε ^ 2) +
      6 * ((d : ℤ) ^ 2 * (n : ℤ) ^ 2 - ε ^ 2) +
      6 * (d : ℤ) * ((d : ℤ) * (n : ℤ) ^ 2 - ε) +
      24 * (d : ℤ) ^ 2 * ((n : ℤ) ^ 2 - (n : ℤ)) := by positivity
  linarith

/-- Asymptotic Euler-characteristic lower bound for `orbifoldSubmodule A n`: there exists
`C : ℤ` depending only on `A` such that for every `n : ℕ`,
`(4 d² - 3 ∑_{p ∈ A.pts} A.mult p ^ 2) * n³ - C * n² ≤ d² * χ(orbifoldSubmodule A n)`.
Here `orbifoldSubmodule A n` is the canonical weight-`3/d` arrangement submodule from
`OrbifoldCoker`. -/
theorem eulerChar_orbifoldSubmodule_lower_bound_all {d : ℕ} (A : LineArrangementForms d) :
    ∃ C : ℤ, ∀ n : ℕ,
      (4 * (d : ℤ) ^ 2 - 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
          C * (n : ℤ) ^ 2 ≤
        (d : ℤ) ^ 2 * (cechComplex (orbifoldSubmodule A n).toModule).eulerChar := by
  let C : ℤ := 28 * (d : ℤ) ^ 3 + 40 * (d : ℤ) ^ 2 +
    ∑ p ∈ A.pts, (11 * (A.mult p : ℤ) + 5 * (d : ℤ) * (A.mult p : ℤ) + 3 * (d : ℤ) ^ 2)
  refine ⟨C, fun n ↦ ?_⟩
  have hd : 3 ≤ d := A.hd
  have hd_pos : 0 < d := by omega
  have hdz : (3 : ℤ) ≤ d := by exact_mod_cast hd
  by_cases hn0 : n = 0
  · subst hn0
    have hchi0 := eulerChar_orbifoldSubmodule_eq A 0
    have hexp0 : ∀ u : Fin (2 * 0 + 1), orbifoldExp (2 * 0) 3 d u = 0 := fun u ↦ by
      rw [orbifoldExp_def]
      have h0 : 2 * 0 - u.val = 0 := by omega
      rw [h0, mul_zero, zero_add]
      exact Nat.div_eq_of_lt (by omega)
    have hsum0 : ∑ u : Fin (2 * 0 + 1),
        ∑ t ∈ Finset.range (orbifoldExp (2 * 0) 3 d u),
          ((u.val : ℤ) - t + 1) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      rw [hexp0 u, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.cast_zero, mul_zero, zero_add] at hchi0
    rw [hsum0, mul_zero, sub_zero] at hchi0
    have hpos_chi : (0 : ℤ) ≤ (cechComplex (orbifoldSubmodule A 0).toModule).eulerChar := by
      have hf : (0 : ℤ) ≤ Module.finrank ℂ (GradedLoc1 (orbifoldCoker A 0) 2) :=
        Int.natCast_nonneg _
      linarith
    have hd2 : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg _
    simpa using mul_nonneg hd2 hpos_chi
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hT1 : 96 * (d : ℤ) ^ 2 * (n : ℤ) ^ 3 ≤
      12 * (d : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 3 := by
    have hdiff : 12 * (d : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 3 -
        96 * (d : ℤ) ^ 2 * (n : ℤ) ^ 3 =
        12 * (d : ℤ) ^ 2 * (12 * (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1) := by ring
    have hpos : (0 : ℤ) ≤ 12 * (d : ℤ) ^ 2 * (12 * (n : ℤ) ^ 2 + 6 * (n : ℤ) + 1) := by
      positivity
    linarith
  have hT2 : 12 * (d : ℤ) ^ 3 *
      ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
        ((2 * n + u.val : ℤ) - t + 1) ≤
      (192 * (d : ℤ) ^ 2 - 144 * (d : ℤ)) * (n : ℤ) ^ 3 +
        (336 * (d : ℤ) ^ 3 + 480 * (d : ℤ) ^ 2) * (n : ℤ) ^ 2 := by
    have hline := orbifold_line_sum_le (N := 2 * n) (p := 3) hd_pos
    have hmul := mul_le_mul_of_nonneg_left hline (by linarith : (0 : ℤ) ≤ (d : ℤ))
    have hL : (d : ℤ) * (12 * (d : ℤ) ^ 2 *
        ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
          (((2 * n : ℕ) + u.val : ℤ) - t + 1)) =
        12 * (d : ℤ) ^ 3 *
          ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
            ((2 * n + u.val : ℤ) - t + 1) := by
      push_cast; ring
    have hR : (d : ℤ) * ((8 * (d : ℤ) * ((3 : ℕ) : ℤ) - 2 * ((3 : ℕ) : ℤ) ^ 2) *
          ((2 * n : ℕ) : ℤ) ^ 3 +
        (84 * (d : ℤ) ^ 2 + 40 * (d : ℤ) * ((3 : ℕ) : ℤ)) * ((2 * n : ℕ) : ℤ) ^ 2) =
        (192 * (d : ℤ) ^ 2 - 144 * (d : ℤ)) * (n : ℤ) ^ 3 +
          (336 * (d : ℤ) ^ 3 + 480 * (d : ℤ) ^ 2) * (n : ℤ) ^ 2 := by
      push_cast; ring
    linarith
  let jetOrder : ℙ ℂ (Fin 3 → ℂ) → ℕ := fun p ↦ (3 * A.mult p * n + d - 1) / d
  have hT3 : ∑ p ∈ A.pts,
      ((108 * (A.mult p : ℤ) ^ 2 - 144 * (A.mult p : ℤ)) * (n : ℤ) ^ 3 -
        (126 * (A.mult p : ℤ) + 54 * (d : ℤ) * (A.mult p : ℤ) + 36 * (d : ℤ) ^ 2) *
          (n : ℤ) ^ 2) ≤
      12 * (d : ℤ) ^ 2 * (Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) : ℤ) := by
    have hfin := finrank_orbifoldCoker_loc2_ge A n jetOrder
    have hmul12 := mul_le_mul_of_nonneg_left hfin (by positivity : (0 : ℤ) ≤ 12 * (d : ℤ) ^ 2)
    refine le_trans ?_ hmul12
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hr2 : 2 ≤ A.mult p := by
      rw [LineArrangementForms.mult_def]; exact (A.mem_pts_iff p).mp hp
    have hdiv := Nat.div_add_mod (3 * A.mult p * n + d - 1) d
    have hmod := Nat.mod_lt (3 * A.mult p * n + d - 1) hd_pos
    have hlo : A.mult p * 3 * n ≤ d * jetOrder p := by
      calc A.mult p * 3 * n = 3 * A.mult p * n := by ring
        _ ≤ d * jetOrder p := by dsimp only [jetOrder]; omega
    have hhi : d * jetOrder p ≤ A.mult p * 3 * n + d := by
      calc d * jetOrder p ≤ 3 * A.mult p * n + d := by dsimp only [jetOrder]; omega
        _ = A.mult p * 3 * n + d := by ring
    have hpt := orbifold_coker_term_ge (n := n) (p := 3) (r := A.mult p) hd_pos hn1 hr2 hlo hhi
    push_cast at hpt
    calc (108 * (A.mult p : ℤ) ^ 2 - 144 * (A.mult p : ℤ)) * (n : ℤ) ^ 3 -
          (126 * (A.mult p : ℤ) + 54 * (d : ℤ) * (A.mult p : ℤ) + 36 * (d : ℤ) ^ 2) *
            (n : ℤ) ^ 2
        = (12 * (A.mult p : ℤ) ^ 2 * 3 ^ 2 - 16 * (A.mult p : ℤ) * 3 ^ 2) * (n : ℤ) ^ 3 -
            (14 * (A.mult p : ℤ) * 3 ^ 2 + 18 * (d : ℤ) * (A.mult p : ℤ) * 3 +
              36 * (d : ℤ) ^ 2) * (n : ℤ) ^ 2 := by ring
      _ ≤ _ := hpt
  have hinc : ∑ p ∈ A.pts, (A.mult p : ℤ) =
      (∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) - (d : ℤ) ^ 2 + (d : ℤ) := by
    have hnat := A.sum_mult_mul_sub_one
    have hz : ∑ p ∈ A.pts, ((A.mult p * (A.mult p - 1) : ℕ) : ℤ) =
        ((d * (d - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    have hl : ∑ p ∈ A.pts, ((A.mult p * (A.mult p - 1) : ℕ) : ℤ) =
        (∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) - ∑ p ∈ A.pts, (A.mult p : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hr2 : 2 ≤ A.mult p := by
        rw [LineArrangementForms.mult_def]; exact (A.mem_pts_iff p).mp hp
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A.mult p)]; push_cast; ring
    have hr : ((d * (d - 1) : ℕ) : ℤ) = (d : ℤ) ^ 2 - (d : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
    linarith
  have hT3_simp : ∑ p ∈ A.pts,
      ((108 * (A.mult p : ℤ) ^ 2 - 144 * (A.mult p : ℤ)) * (n : ℤ) ^ 3 -
        (126 * (A.mult p : ℤ) + 54 * (d : ℤ) * (A.mult p : ℤ) + 36 * (d : ℤ) ^ 2) *
          (n : ℤ) ^ 2) =
      (144 * (d : ℤ) ^ 2 - 144 * (d : ℤ) -
          36 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        (∑ p ∈ A.pts, (126 * (A.mult p : ℤ) +
          54 * (d : ℤ) * (A.mult p : ℤ) + 36 * (d : ℤ) ^ 2)) * (n : ℤ) ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hinc]
    ring
  have hC_ge : (336 * (d : ℤ) ^ 3 + 480 * (d : ℤ) ^ 2) +
      ∑ p ∈ A.pts, (126 * (A.mult p : ℤ) + 54 * (d : ℤ) * (A.mult p : ℤ) +
        36 * (d : ℤ) ^ 2) ≤ 12 * C := by
    have hsum_le : ∑ p ∈ A.pts, (126 * (A.mult p : ℤ) + 54 * (d : ℤ) * (A.mult p : ℤ) +
          36 * (d : ℤ) ^ 2) ≤
        12 * ∑ p ∈ A.pts, (11 * (A.mult p : ℤ) + 5 * (d : ℤ) * (A.mult p : ℤ) +
          3 * (d : ℤ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hr0 : (0 : ℤ) ≤ A.mult p := Int.natCast_nonneg _
      nlinarith
    dsimp only [C]
    nlinarith [sq_nonneg (d : ℤ)]
  have hchi := eulerChar_orbifoldSubmodule_eq A n
  have h12chi : 12 * ((d : ℤ) ^ 2 * (cechComplex (orbifoldSubmodule A n).toModule).eulerChar) =
      12 * (d : ℤ) ^ 2 * (2 * (n : ℤ) + 1) ^ 3 -
        12 * (d : ℤ) ^ 3 * ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
          ((2 * n + u.val : ℤ) - t + 1) +
        12 * (d : ℤ) ^ 2 * (Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) : ℤ) := by
    rw [hchi]; ring
  have h12bound : 12 * ((4 * (d : ℤ) ^ 2 -
        3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
      C * (n : ℤ) ^ 2) ≤
      12 * ((d : ℤ) ^ 2 * (cechComplex (orbifoldSubmodule A n).toModule).eulerChar) := by
    rw [h12chi]
    rw [hT3_simp] at hT3
    have hCn2 : ((336 * (d : ℤ) ^ 3 + 480 * (d : ℤ) ^ 2) +
        ∑ p ∈ A.pts, (126 * (A.mult p : ℤ) +
          54 * (d : ℤ) * (A.mult p : ℤ) + 36 * (d : ℤ) ^ 2)) * (n : ℤ) ^ 2 ≤
        12 * C * (n : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_ge (sq_nonneg (n : ℤ))
    linarith
  linarith

/-- Divisible-degree specialization `n = m * d` (`1 ≤ m`) of
`eulerChar_orbifoldSubmodule_lower_bound_all`. -/
theorem eulerChar_orbifoldSubmodule_lower_bound {d : ℕ} (A : LineArrangementForms d) :
    ∃ C : ℤ, ∀ m : ℕ, 1 ≤ m →
      let n := m * d
      (4 * (d : ℤ) ^ 2 - 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
          C * (n : ℤ) ^ 2 ≤
        (d : ℤ) ^ 2 * (cechComplex (orbifoldSubmodule A n).toModule).eulerChar := by
  obtain ⟨C, hC⟩ := eulerChar_orbifoldSubmodule_lower_bound_all A
  exact ⟨C, fun m _ ↦ hC (m * d)⟩

end PaperLib.Geometry.ComplexGeometricAnalysis

end
