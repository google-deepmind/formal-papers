/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Cohomology and Exact Euler Characteristic of `orbifoldSubmodule`

Proves finite-dimensionality of `(orbifoldCoker A n)_{(X₂)}`, derives finite cohomology of
`orbifoldCoker A n` and `orbifoldSubmodule A n`, and establishes the exact Euler-characteristic
identity expressing `χ(H_n)` via `dim_ℂ (K_n)_{(X₂)}`.
-/

@[expose] public section

namespace Projectivization

open PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Affine localization on `D(X₂)` and finite cohomology of `K_n` -/

/-- Two-variable complex polynomials representing the affine chart `D(X₂) ⊂ ℙ²`. -/
abbrev Poly2 : Type := MvPolynomial (Fin 2) ℂ

/-- Dehomogenization algebra homomorphism `ℂ[X₀, X₁, X₂] →ₐ[ℂ] ℂ[x, y]` setting `X₂ = 1`. -/
noncomputable def dehomog2 : Poly3 →ₐ[ℂ] Poly2 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (1 : Poly2)]

@[simp] theorem dehomog2_X0 : dehomog2 (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [dehomog2]

@[simp] theorem dehomog2_X1 : dehomog2 (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [dehomog2]

@[simp] theorem dehomog2_X2 : dehomog2 (MvPolynomial.X 2) = 1 := by
  simp [dehomog2]

theorem dehomog2_C (c : ℂ) : dehomog2 (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C _ c

private lemma dehomog2_monomial (e : Fin 3 →₀ ℕ) (c : ℂ) :
    dehomog2 (MvPolynomial.monomial e c) =
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) c := by
  rw [MvPolynomial.monomial_eq, map_mul, dehomog2_C,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, map_mul, map_mul,
    map_pow, map_pow, map_pow, dehomog2_X0, dehomog2_X1, dehomog2_X2, one_pow, mul_one]
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp

private lemma dehomog2_eq_zero_of_isHomogeneous {D : ℕ} {p : Poly3}
    (hp : p.IsHomogeneous D) (h0 : dehomog2 p = 0) : p = 0 := by
  classical
  ext u; rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_contra hne
  have hu : u ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
  have hu_deg : u 0 + u 1 + u 2 = D := by
    have := hp hne
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
  let v : Fin 2 →₀ ℕ := Finsupp.single 0 (u 0) + Finsupp.single 1 (u 1)
  have hcoeff : (dehomog2 p).coeff v = 0 := by
    rw [h0, AddMonoidAlgebra.coeff_zero, zero_apply]
  conv_lhs at hcoeff => rw [p.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hsingle : ∀ w ∈ p.support,
      (dehomog2 (MvPolynomial.monomial w (p.coeff w))).coeff v =
        if w = u then p.coeff u else 0 := by
    intro w hw
    rw [dehomog2_monomial, MvPolynomial.coeff_monomial]
    have hw_deg : w 0 + w 1 + w 2 = D := by
      have := hp (MvPolynomial.mem_support_iff.mp hw)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
    by_cases hwu : w = u
    · subst hwu; simp [v]
    · have hne' : Finsupp.single (0 : Fin 2) (w 0) + Finsupp.single 1 (w 1) ≠ v := by
        intro heq; apply hwu; ext t; fin_cases t
        · simpa [v] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        · simpa [v] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
        · have h0' : w 0 = u 0 := by simpa [v] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
          have h1' : w 1 = u 1 := by simpa [v] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
          change w 2 = u 2
          omega
      simp [hne'.symm, hwu]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq'] at hcoeff
  simp only [hu, ↓reduceIte] at hcoeff
  exact hne hcoeff

private noncomputable def homog2 (D : ℕ) (q : Poly2) : Poly3 :=
  ∑ e ∈ q.support,
    MvPolynomial.monomial
      (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (D - e 0 - e 1))
      (q.coeff e)

private lemma homog2_isHomogeneous {D : ℕ} {q : Poly2} (hq : ∀ e ∈ q.support, e 0 + e 1 ≤ D) :
    (homog2 D q).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hle := hq e he
  apply MvPolynomial.isHomogeneous_monomial
  let m : Fin 3 →₀ ℕ :=
    Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) + Finsupp.single 2 (D - e 0 - e 1)
  change ∑ i ∈ m.support, m i = D
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
    Fin.sum_univ_three]
  simp only [m, FunLike.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  omega

private lemma dehomog2_homog2 (D : ℕ) (q : Poly2) : dehomog2 (homog2 D q) = q := by
  dsimp only [homog2]
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [dehomog2_monomial]
  refine congr_arg (fun m ↦ MvPolynomial.monomial m (q.coeff e)) ?_
  ext t; fin_cases t <;> simp

private lemma frameCoeff_shiftTo_step1_two {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    {r K : ℕ} (h : r ≤ K) (f : (E0 n).piece (r * 1 : ℕ)) (idx : TriIndex (2 * n)) :
    dehomog2 (frameCoeff F (shiftTo (E0 n) 1 (step1 (E0 n) 2) h f) idx) =
      dehomog2 (frameCoeff F f idx) := by
  rw [shiftTo_apply, iterStep_step1]
  have hcast : ∀ {u v : ℤ} (huv : u = v) (y : (E0 n).piece u),
      frameCoeff F ((E0 n).castPiece huv y) idx = frameCoeff F y idx := fun huv _ ↦ by
    subst huv; rfl
  have hpow : ∀ (m : ℕ) (k : ℤ) (g : (E0 n).piece k),
      frameCoeff F ((E0 n).actPow 2 m k g) idx = MvPolynomial.X 2 ^ m * frameCoeff F g idx := by
    intro m; induction m with
    | zero => intro k g; rw [GradedP2Module.actPow_zero, hcast, pow_zero, one_mul]
    | succ m ih =>
      intro k g; rw [GradedP2Module.actPow_succ, hcast, frameCoeff_act, ih, pow_succ']; ring
  rw [hcast, hcast, hpow, map_mul, map_pow, dehomog2_X2, one_pow, one_mul]

/-- Dehomogenized frame-coefficient localization map on `D(X₂)` for a `LinearFrame`. -/
noncomputable def frameLocMap {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ) :
    GradedLoc (E0 n) 1 (step1 (E0 n) 2) →ₗ[ℂ] (Fin (2 * n + 1) → Poly2) where
  toFun := Quotient.lift
    (fun p u ↦ dehomog2 (frameCoeff F p.2 (mkTri (2 * n) u.val (2 * n - u.val) (by omega))))
    (fun p q ⟨K, hp, hq, h⟩ ↦ funext fun u ↦ by
      rw [← frameCoeff_shiftTo_step1_two F n hp p.2, h, frameCoeff_shiftTo_step1_two F n hq q.2])
  map_add' x y := by
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    funext u
    change dehomog2 (frameCoeff F (shiftTo (E0 n) 1 (step1 (E0 n) 2) (le_max_left p.1 q.1) p.2 +
      shiftTo (E0 n) 1 (step1 (E0 n) 2) (le_max_right p.1 q.1) q.2) _) =
      dehomog2 (frameCoeff F p.2 _) + dehomog2 (frameCoeff F q.2 _)
    rw [frameCoeff_add, map_add, frameCoeff_shiftTo_step1_two, frameCoeff_shiftTo_step1_two]
  map_smul' c x := by
    induction x using Quotient.ind with | _ p =>
    funext u
    change dehomog2 (frameCoeff F (c • p.2) _) = c • dehomog2 (frameCoeff F p.2 _)
    rw [frameCoeff_smul, map_smul]

@[simp] theorem frameLocMap_mk {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    (r : ℕ) (f : (E0 n).piece (r * 1 : ℕ)) (u : Fin (2 * n + 1)) :
    frameLocMap F n (GradedLoc.mk (T := step1 (E0 n) 2) r f) u =
      dehomog2 (frameCoeff F f (mkTri (2 * n) u.val (2 * n - u.val) (by omega))) := rfl

theorem frameLocMap_surjective {a : Fin 3 → ℂ} (F : LinearFrame a)
    (hF2 : F.form 2 = MvPolynomial.X 2) (n : ℕ) :
    Function.Surjective (frameLocMap F n) := by
  classical
  intro g
  let D : ℕ := 2 * n + ∑ u : Fin (2 * n + 1), ∑ e ∈ (g u).support, (e 0 + e 1)
  have hdeg : ∀ (u : Fin (2 * n + 1)) (e : Fin 2 →₀ ℕ), e ∈ (g u).support → e 0 + e 1 ≤ D := by
    intro u e he
    have h1 : e 0 + e 1 ≤ ∑ e' ∈ (g u).support, (e' 0 + e' 1) :=
      Finset.single_le_sum (f := fun e' : Fin 2 →₀ ℕ ↦ e' 0 + e' 1) (fun _ _ ↦ Nat.zero_le _) he
    have h2 : ∑ e' ∈ (g u).support, (e' 0 + e' 1) ≤
        ∑ u' : Fin (2 * n + 1), ∑ e' ∈ (g u').support, (e' 0 + e' 1) :=
      Finset.single_le_sum (f := fun u' : Fin (2 * n + 1) ↦
        ∑ e' ∈ (g u').support, (e' 0 + e' 1)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    omega
  let h : Fin (2 * n + 1) → Poly3 := fun u ↦ homog2 D (g u)
  have hh_hom : ∀ u, (h u).IsHomogeneous D := fun u ↦ homog2_isHomogeneous (hdeg u)
  let A0 : SymPoly := MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 0 -
    MvPolynomial.C (F.form 0) * MvPolynomial.X 2
  let A1 : SymPoly := MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 1 -
    MvPolynomial.C (F.form 1) * MvPolynomial.X 2
  let Q : SymPoly := ∑ u : Fin (2 * n + 1),
    MvPolynomial.C (((2 * n).choose u.val : ℂ) • h u) * A0 ^ u.val * A1 ^ (2 * n - u.val)
  have hA0_eul : eulerDeriv F.form A0 = 0 := by
    dsimp only [A0]
    rw [map_sub, eulerDeriv_C_mul, eulerDeriv_C_mul, eulerDeriv_X, eulerDeriv_X, hF2,
      ← map_mul, ← map_mul, mul_comm (F.form 0), sub_self]
  have hA1_eul : eulerDeriv F.form A1 = 0 := by
    dsimp only [A1]
    rw [map_sub, eulerDeriv_C_mul, eulerDeriv_C_mul, eulerDeriv_X, eulerDeriv_X, hF2,
      ← map_mul, ← map_mul, mul_comm (F.form 1), sub_self]
  have hQ_eul : eulerDeriv F.form Q = 0 := by
    dsimp only [Q]; rw [map_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [mul_assoc, eulerDeriv_C_mul, eulerDeriv_mul, eulerDeriv_pow, eulerDeriv_pow,
      hA0_eul, hA1_eul]
    simp
  have hA0_hom : A0.IsHomogeneous 1 := by
    have h1 : (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 0 : SymPoly).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (MvPolynomial.X 2 : Poly3)).mul
        (MvPolynomial.isHomogeneous_X Poly3 0)
    have h2 : (MvPolynomial.C (F.form 0) * MvPolynomial.X 2 : SymPoly).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (F.form 0)).mul
        (MvPolynomial.isHomogeneous_X Poly3 2)
    simpa [A0, sub_eq_add_neg] using h1.add h2.neg
  have hA1_hom : A1.IsHomogeneous 1 := by
    have h1 : (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 1 : SymPoly).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (MvPolynomial.X 2 : Poly3)).mul
        (MvPolynomial.isHomogeneous_X Poly3 1)
    have h2 : (MvPolynomial.C (F.form 1) * MvPolynomial.X 2 : SymPoly).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (F.form 1)).mul
        (MvPolynomial.isHomogeneous_X Poly3 2)
    simpa [A1, sub_eq_add_neg] using h1.add h2.neg
  have hQ_hom : Q.IsHomogeneous (2 * n) := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
    have h1 := (MvPolynomial.isHomogeneous_C (Fin 3)
      (((2 * n).choose u.val : ℂ) • h u)).mul (hA0_hom.pow u.val)
    have h2 := h1.mul (hA1_hom.pow (2 * n - u.val))
    rwa [show 0 + 1 * u.val + 1 * (2 * n - u.val) = 2 * n by omega] at h2
  have hA0_deg : ∀ e : Fin 3 →₀ ℕ, (A0.coeff e).IsHomogeneous 1 := fun e ↦ by
    dsimp only [A0]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    have h0 : (if e = Finsupp.single (0 : Fin 3) 1 then
        MvPolynomial.X 2 else (0 : Poly3)).IsHomogeneous 1 := by
      split_ifs
      · exact MvPolynomial.isHomogeneous_X ℂ 2
      · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    have h2 : (if e = Finsupp.single (2 : Fin 3) 1 then
        F.form 0 else (0 : Poly3)).IsHomogeneous 1 := by
      split_ifs
      · exact linearFormPoly_isHomogeneous _
      · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    simpa only [mul_ite, mul_one, mul_zero, sub_eq_add_neg] using h0.add h2.neg
  have hA1_deg : ∀ e : Fin 3 →₀ ℕ, (A1.coeff e).IsHomogeneous 1 := fun e ↦ by
    dsimp only [A1]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    have h1 : (if e = Finsupp.single (1 : Fin 3) 1 then
        MvPolynomial.X 2 else (0 : Poly3)).IsHomogeneous 1 := by
      split_ifs
      · exact MvPolynomial.isHomogeneous_X ℂ 2
      · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    have h2 : (if e = Finsupp.single (2 : Fin 3) 1 then
        F.form 1 else (0 : Poly3)).IsHomogeneous 1 := by
      split_ifs
      · exact linearFormPoly_isHomogeneous _
      · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    simpa only [mul_ite, mul_one, mul_zero, sub_eq_add_neg] using h1.add h2.neg
  have hmul_deg : ∀ (P1 P2 : SymPoly) (d1 d2 : ℕ),
      (∀ e, (P1.coeff e).IsHomogeneous d1) → (∀ e, (P2.coeff e).IsHomogeneous d2) →
      ∀ e, ((P1 * P2).coeff e).IsHomogeneous (d1 + d2) := fun P1 P2 d1 d2 h1 h2 e ↦ by
    rw [MvPolynomial.coeff_mul]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ (h1 x.1).mul (h2 x.2)
  have hpow_deg : ∀ (P1 : SymPoly) (m : ℕ),
      (∀ e, (P1.coeff e).IsHomogeneous 1) → ∀ e, ((P1 ^ m).coeff e).IsHomogeneous m := by
    intro P1 m h1; induction m with
    | zero =>
      intro e; rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs <;> simp [MvPolynomial.isHomogeneous_one, MvPolynomial.isHomogeneous_zero]
    | succ m ih => intro e; rw [pow_succ]; exact hmul_deg _ _ m 1 ih h1 e
  let r : ℕ := D - 2 * n
  have hr_eq : ((r * 1 : ℕ) : ℤ) + 4 * n = ((D + 2 * n : ℕ) : ℤ) := by dsimp [r, D]; omega
  have hQ_coeff : ∀ e : Fin 3 →₀ ℕ, Q.coeff e ∈ homogSubmodule (((r * 1 : ℕ) : ℤ) + 4 * n) := by
    intro e; rw [hr_eq, mem_homogSubmodule_iff_isHomogeneous]
    dsimp only [Q]; rw [MvPolynomial.coeff_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun u _ ↦ ?_
    have hc : ∀ e',
        ((MvPolynomial.C (((2 * n).choose u.val : ℂ) • h u) :
          SymPoly).coeff e').IsHomogeneous D := by
      intro e'; rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [← MvPolynomial.C_mul']
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) ((2 * n).choose u.val : ℂ)).mul (hh_hom u)
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    have hterm := hmul_deg _ _ (D + u.val) (2 * n - u.val)
      (hmul_deg _ _ D u.val hc (hpow_deg A0 u.val hA0_deg))
      (hpow_deg A1 (2 * n - u.val) hA1_deg) e
    rwa [show D + u.val + (2 * n - u.val) = D + 2 * n by omega] at hterm
  let f : (E0 n).piece (r * 1 : ℕ) := ofFrameSymPoly F Q hQ_hom hQ_coeff hQ_eul
  refine ⟨GradedLoc.mk (T := step1 (E0 n) 2) r f, funext fun u0 ↦ ?_⟩
  rw [frameLocMap_mk, frameCoeff_ofFrameSymPoly, symCoeff_def]
  have hpow_c0 : ∀ (c : Poly3) (k : Fin 3) (m : ℕ) (P : SymPoly) (e : Fin 3 →₀ ℕ), e 2 = 0 →
      ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k -
          MvPolynomial.C c * MvPolynomial.X 2) ^ m * P).coeff e =
        ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ m * P).coeff e := by
    intro c k m; induction m with
    | zero => intro P e _; simp
    | succ m ih =>
      intro P e he
      have hsplit : (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k -
            MvPolynomial.C c * MvPolynomial.X 2) ^ (m + 1) * P =
          (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k -
            MvPolynomial.C c * MvPolynomial.X 2) ^ m *
            ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) * P) -
          (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k -
            MvPolynomial.C c * MvPolynomial.X 2) ^ m *
            ((MvPolynomial.C c * MvPolynomial.X 2) * P) := by ring
      have hsplit2 : (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ (m + 1) * P =
          (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ m *
            ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) * P) := by ring
      rw [hsplit, hsplit2, AddMonoidAlgebra.coeff_sub, sub_apply, ih _ e he, ih _ e he]
      have h0 : ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ m *
          (MvPolynomial.C c * MvPolynomial.X 2 * P)).coeff e = 0 := by
        have hrew : (MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ m *
            (MvPolynomial.C c * MvPolynomial.X 2 * P) =
            ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X k) ^ m * P) *
              (MvPolynomial.C c * MvPolynomial.X 2) := by ring
        rw [hrew, MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hadd := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) (Finset.mem_antidiagonal.mp hx)
        simp only [FunLike.coe_add, Pi.add_apply] at hadd
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        split_ifs with hs
        · have hx2 : x.2 2 = 1 := by rw [hs]; simp
          omega
        · simp
      rw [h0, sub_zero]
  have hQ_eval : Q.coeff (triExp (2 * n) (mkTri (2 * n) u0.val (2 * n - u0.val) (by omega))) =
      ((2 * n).choose u0.val : ℂ) • (MvPolynomial.X 2 ^ (2 * n) * h u0) := by
    let e0 := triExp (2 * n) (mkTri (2 * n) u0.val (2 * n - u0.val) (by omega))
    have he0_2 : e0 2 = 0 := by change 2 * n - u0.val - (2 * n - u0.val) = 0; omega
    dsimp only [Q]; rw [MvPolynomial.coeff_sum]
    have hterm : ∀ u : Fin (2 * n + 1),
        (MvPolynomial.C (((2 * n).choose u.val : ℂ) • h u) * A0 ^ u.val * A1 ^ (2 * n -
            u.val)).coeff e0 =
          if u = u0 then
            ((2 * n).choose u0.val : ℂ) • (MvPolynomial.X 2 ^ (2 * n) * h u0) else 0 := by
      intro u
      rw [mul_assoc, MvPolynomial.coeff_C_mul, hpow_c0 (F.form 0) 0 u.val _ e0 he0_2,
        mul_comm ((MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 0) ^ u.val),
        hpow_c0 (F.form 1) 1 (2 * n - u.val) _ e0 he0_2]
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow]
      have hmon : (MvPolynomial.C (MvPolynomial.X 2 ^ (2 * n - u.val)) *
          MvPolynomial.X 1 ^ (2 * n - u.val) *
          (MvPolynomial.C (MvPolynomial.X 2 ^ u.val) * MvPolynomial.X 0 ^ u.val) : SymPoly) =
          MvPolynomial.monomial (triExp (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)))
            (MvPolynomial.X 2 ^ (2 * n)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three]
        have hc2 : triExp (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) 2 = 0 := by
          change 2 * n - u.val - (2 * n - u.val) = 0; omega
        rw [hc2, pow_zero, mul_one, show (MvPolynomial.X 2 : Poly3) ^ (2 * n) =
          MvPolynomial.X 2 ^ (2 * n - u.val) * MvPolynomial.X 2 ^ u.val by
            rw [← pow_add, Nat.sub_add_cancel (by omega)], map_mul]
        change MvPolynomial.C _ * _ * (MvPolynomial.C _ * _) =
          MvPolynomial.C _ * MvPolynomial.C _ *
            (MvPolynomial.X 0 ^ u.val * MvPolynomial.X 1 ^ (2 * n - u.val))
        ring
      rw [hmon, MvPolynomial.coeff_monomial]
      by_cases hu : u = u0
      · subst hu; simp only [↓reduceIte, e0]; rw [smul_mul_assoc, mul_comm (h u)]
      · have hne : triExp (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) ≠ e0 := by
          intro heq; apply hu; apply Fin.ext
          have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) heq
          dsimp only [e0] at h0
          rw [triExp_zero, triExp_zero] at h0
          exact h0
        simp [hne.symm, hu]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq']
    simp
  rw [hQ_eval, triMultinom_cZero (2 * n) u0.val (by omega), smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'), one_smul,
    map_mul, map_pow, dehomog2_X2, one_pow, one_mul, dehomog2_homog2]

/-- The standard coordinate frame on `ℂ³` with `M = B = I`. -/
noncomputable def stdFrame : LinearFrame ![1, 0, 0] where
  M := 1
  B := 1
  row0 := by intro j; fin_cases j <;> simp [Matrix.one_apply]
  mul_MB := Matrix.mul_one 1
  mul_BM := Matrix.mul_one 1

theorem stdFrame_form (j : Fin 3) : stdFrame.form j = MvPolynomial.X j := by
  change linearFormPoly (stdFrame.M j) = MvPolynomial.X j
  simp only [stdFrame, linearFormPoly_def]
  fin_cases j <;> simp [Matrix.one_apply]

theorem stdLocMap_injective (n : ℕ) : Function.Injective (frameLocMap stdFrame n) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Quotient.ind with | _ p =>
  change GradedLoc.mk (T := step1 (E0 n) 2) p.1 p.2 = GradedLoc.mk (T := step1 (E0 n) 2) 0 0
  have hfc0 : ∀ idx : TriIndex (2 * n), frameCoeff stdFrame p.2 idx = 0 := by
    have hind : ∀ (c a b : ℕ) (h : a + b + c = 2 * n),
        frameCoeff stdFrame p.2 (mkTri (2 * n) a b (by omega)) = 0 := by
      intro c; induction c with
      | zero =>
        intro a b h
        have hb : b = 2 * n - a := by omega
        subst hb
        have h0 : dehomog2 (frameCoeff stdFrame p.2 (mkTri (2 * n) a (2 * n - a) (by omega))) = 0 :=
          congr_fun hx ⟨a, by omega⟩
        have hhom : (frameCoeff stdFrame p.2 (mkTri (2 * n) a (2 * n - a) (by omega))).IsHomogeneous
            (p.1 * 1 + 4 * n) := by
          have hm := frameCoeff_mem_homogSubmodule stdFrame p.2
            (mkTri (2 * n) a (2 * n - a) (by omega))
          exact mem_homogSubmodule_iff_isHomogeneous.mp (by exact_mod_cast hm)
        exact dehomog2_eq_zero_of_isHomogeneous hhom h0
      | succ c ih =>
        intro a b h
        have heul := frameCoeff_euler stdFrame p.2 a b c (by omega)
        rw [stdFrame_form 0, stdFrame_form 1, stdFrame_form 2, ih (a + 1) b (by omega),
          ih a (b + 1) (by omega), mul_zero, mul_zero, zero_add, zero_add] at heul
        exact (mul_eq_zero.mp heul).resolve_left (MvPolynomial.X_ne_zero 2)
    intro idx
    have := hind (triC idx) (triA idx) (triB idx) (triA_add_triB_add_triC idx)
    rwa [mkTri_triA_triB] at this
  have hp0 : p.2 = 0 := by
    apply Subtype.ext; funext idx; apply Subtype.ext
    have h0 := hfc0 idx
    rw [frameCoeff_def, show stdFrame.B = 1 from rfl, symSubst_one, symCoeff_toSymPoly] at h0
    exact h0
  rw [hp0, GradedLoc.mk_eq_iff]
  exact ⟨p.1, le_rfl, Nat.zero_le _, by simp⟩

/-- Linear isomorphism identifying `E0(n)_{X₂}` with `Fin (2 * n + 1) → Poly2`. -/
noncomputable def stdLocEquiv (n : ℕ) :
    GradedLoc (E0 n) 1 (step1 (E0 n) 2) ≃ₗ[ℂ] (Fin (2 * n + 1) → Poly2) :=
  LinearEquiv.ofBijective (frameLocMap stdFrame n)
    ⟨stdLocMap_injective n, frameLocMap_surjective stdFrame (stdFrame_form 2) n⟩

private lemma prod_linear_monic_span {α : Type*} (s : Finset α) (j : Fin 2) (γ : α → ℂ) :
    ∃ r ∈ Submodule.span ℂ
        (Set.image (fun k : Fin s.card ↦ (MvPolynomial.X j : Poly2) ^ k.val) Set.univ),
      (∏ x ∈ s, (MvPolynomial.X j - MvPolynomial.C (γ x))) = MvPolynomial.X j ^ s.card + r := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, heq⟩ := ih
    rw [Finset.prod_insert ha, heq, Finset.card_insert_of_notMem ha]
    have hmul : (MvPolynomial.X j - MvPolynomial.C (γ a)) * (MvPolynomial.X j ^ s.card + r) =
        MvPolynomial.X j ^ (s.card + 1) +
          (MvPolynomial.X j * r - MvPolynomial.C (γ a) * MvPolynomial.X j ^ s.card -
            MvPolynomial.C (γ a) * r) := by rw [pow_succ']; ring
    rw [hmul]
    refine ⟨_, ?_, rfl⟩
    let S' : Submodule ℂ Poly2 :=
      Submodule.span ℂ
        (Set.image (fun k : Fin (s.card + 1) ↦ (MvPolynomial.X j : Poly2) ^ k.val) Set.univ)
    have hle : Submodule.span ℂ
        (Set.image (fun k : Fin s.card ↦ (MvPolynomial.X j : Poly2) ^ k.val) Set.univ) ≤ S' := by
      rw [Submodule.span_le]; rintro _ ⟨k, _, rfl⟩
      exact Submodule.subset_span ⟨⟨k.val, by omega⟩, Set.mem_univ _, rfl⟩
    have hXr : MvPolynomial.X j * r ∈ S' := by
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact S'.add_mem hx hy)
        (fun c _ _ hx ↦ by rw [mul_smul_comm]; exact S'.smul_mem c hx) hr
      rintro _ ⟨k, _, rfl⟩
      rw [← pow_succ']
      exact Submodule.subset_span ⟨⟨k.val + 1, by omega⟩, Set.mem_univ _, rfl⟩
    have htop : MvPolynomial.C (γ a) * MvPolynomial.X j ^ s.card ∈ S' := by
      rw [MvPolynomial.C_mul']
      exact S'.smul_mem _ (Submodule.subset_span ⟨⟨s.card, by omega⟩, Set.mem_univ _, rfl⟩)
    have hCr : MvPolynomial.C (γ a) * r ∈ S' := by
      rw [MvPolynomial.C_mul']; exact S'.smul_mem _ (hle hr)
    exact S'.sub_mem (S'.sub_mem hXr htop) hCr

private lemma poly2_mod_monic_span {D0 D1 : ℕ} {p0 p1 : Poly2}
    (hp0 : ∃ r ∈ Submodule.span ℂ
        (Set.image (fun k : Fin D0 ↦ (MvPolynomial.X 0 : Poly2) ^ k.val) Set.univ),
      p0 = MvPolynomial.X 0 ^ D0 + r)
    (hp1 : ∃ r ∈ Submodule.span ℂ
        (Set.image (fun k : Fin D1 ↦ (MvPolynomial.X 1 : Poly2) ^ k.val) Set.univ),
      p1 = MvPolynomial.X 1 ^ D1 + r)
    (hD0 : 0 < D0) (hD1 : 0 < D1) (q : Poly2) :
    ∃ (q0 q1 : Poly2) (c : Fin D0 → Fin D1 → ℂ),
      q = q0 * p0 + q1 * p1 +
        ∑ i : Fin D0, ∑ k : Fin D1, c i k •
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ k.val) := by
  obtain ⟨r0, hr0, hp0_eq⟩ := hp0
  obtain ⟨r1, hr1, hp1_eq⟩ := hp1
  have h1d : ∀ (j : Fin 2) (D : ℕ) (hD : 0 < D) (p r : Poly2),
      r ∈ Submodule.span ℂ (Set.image (fun k : Fin D ↦
          (MvPolynomial.X j : Poly2) ^ k.val) Set.univ) →
      p = MvPolynomial.X j ^ D + r →
      ∀ m : ℕ, ∃ (u : Poly2) (b : Fin D → ℂ),
        MvPolynomial.X j ^ m = u * p + ∑ k : Fin D, b k • MvPolynomial.X j ^ k.val := by
    intro j D hD p r hr hp m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < D
      · refine ⟨0, fun k ↦ if k.val = m then 1 else 0, ?_⟩
        rw [zero_mul, zero_add]
        have hterm : ∀ k : Fin D,
            (if k.val = m then (1 : ℂ) else 0) • (MvPolynomial.X j : Poly2) ^ k.val =
              if k = ⟨m, hm⟩ then (MvPolynomial.X j : Poly2) ^ m else 0 := fun k ↦ by
          by_cases hk : k = ⟨m, hm⟩
          · subst hk; simp
          · have hne : k.val ≠ m := fun h ↦ hk (Fin.ext h)
            simp [hk, hne]
        rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_ite_eq']
        simp
      · have hle : D ≤ m := by omega
        have hr_red : ∃ (u1 : Poly2) (b1 : Fin D → ℂ),
            MvPolynomial.X j ^ (m - D) * r =
              u1 * p + ∑ k : Fin D, b1 k • MvPolynomial.X j ^ k.val := by
          refine Submodule.span_induction ?_
            ⟨0, 0, by simp⟩
            (fun x y _ _ ⟨ux, bx, hx⟩ ⟨uy, by_, hy⟩ ↦ ⟨ux + uy, bx + by_, by
              rw [mul_add, hx, hy, add_mul]
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
              abel⟩)
            (fun c x _ ⟨ux, bx, hx⟩ ↦ ⟨c • ux, c • bx, by
              rw [mul_smul_comm, hx, smul_add, smul_mul_assoc, Finset.smul_sum]
              congr 1; refine Finset.sum_congr rfl fun k _ ↦ by simp [smul_smul]⟩) hr
          rintro _ ⟨k, _, rfl⟩
          rw [← pow_add]
          exact ih (m - D + k.val) (by omega)
        obtain ⟨u1, b1, hu1⟩ := hr_red
        refine ⟨MvPolynomial.X j ^ (m - D) - u1, -b1, ?_⟩
        have hpow : (MvPolynomial.X j : Poly2) ^ m =
            MvPolynomial.X j ^ (m - D) * p - MvPolynomial.X j ^ (m - D) * r := by
          rw [hp, mul_add, ← pow_add, Nat.sub_add_cancel hle]; ring
        rw [hpow, hu1, sub_mul]
        simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
        abel
  have hmem : ∀ q' : Poly2, ∃ (q0 q1 : Poly2) (c : Fin D0 → Fin D1 → ℂ),
      q' = q0 * p0 + q1 * p1 +
        ∑ i : Fin D0, ∑ k : Fin D1, c i k •
            (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ k.val) := by
    intro q'
    induction q' using MvPolynomial.induction_on' with
    | monomial e a =>
      obtain ⟨u0, b0, h0⟩ := h1d 0 D0 hD0 p0 r0 hr0 hp0_eq (e 0)
      obtain ⟨u1, b1, h1⟩ := h1d 1 D1 hD1 p1 r1 hr1 hp1_eq (e 1)
      have hmon : MvPolynomial.monomial e a =
          a • ((MvPolynomial.X 0 : Poly2) ^ (e 0) * MvPolynomial.X 1 ^ (e 1)) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, MvPolynomial.C_mul']
      rw [hmon, h0, h1]
      refine ⟨a • (u0 * (u1 * p1 + ∑ k : Fin D1, b1 k • MvPolynomial.X 1 ^ k.val)),
        a • ((∑ i : Fin D0, b0 i • MvPolynomial.X 0 ^ i.val) * u1),
        fun i k ↦ a * (b0 i * b1 k), ?_⟩
      have hexp : (u0 * p0 + ∑ i : Fin D0, b0 i • MvPolynomial.X 0 ^ i.val) *
          (u1 * p1 + ∑ k : Fin D1, b1 k • MvPolynomial.X 1 ^ k.val) =
          u0 * (u1 * p1 + ∑ k : Fin D1, b1 k • MvPolynomial.X 1 ^ k.val) * p0 +
          (∑ i : Fin D0, b0 i • MvPolynomial.X 0 ^ i.val) * u1 * p1 +
          (∑ i : Fin D0, b0 i • MvPolynomial.X 0 ^ i.val) *
            (∑ k : Fin D1, b1 k • MvPolynomial.X 1 ^ k.val) := by ring
      rw [hexp, smul_add, smul_add, smul_mul_assoc, smul_mul_assoc]
      congr 1
      rw [Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, mul_assoc]
    | add p q hp hq =>
      obtain ⟨p0', p1', cp, hp_eq⟩ := hp
      obtain ⟨q0', q1', cq, hq_eq⟩ := hq
      refine ⟨p0' + q0', p1' + q1', fun i k ↦ cp i k + cq i k, ?_⟩
      rw [hp_eq, hq_eq, add_mul, add_mul]
      have hsum : (∑ i : Fin D0, ∑ k : Fin D1,
          (cp i k + cq i k) • ((MvPolynomial.X 0 : Poly2) ^ i.val * MvPolynomial.X 1 ^ k.val)) =
          (∑ i : Fin D0, ∑ k : Fin D1,
            cp i k • ((MvPolynomial.X 0 : Poly2) ^ i.val * MvPolynomial.X 1 ^ k.val)) +
          (∑ i : Fin D0, ∑ k : Fin D1,
            cq i k • ((MvPolynomial.X 0 : Poly2) ^ i.val * MvPolynomial.X 1 ^ k.val)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ add_smul _ _ _
      rw [hsum]; abel
  exact hmem q

private lemma act_actHomog_comm (M : GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (j : Fin 3) (k : ℤ) (x : M.piece k) :
    M.act j (k + D) (M.actHomog D P k x) =
      M.castPiece (by omega) (M.actHomog D P (k + 1) (M.act j k x)) := by
  have h1 := M.actHomog_mul (MvPolynomial.isHomogeneous_X ℂ j) hP k x
  have h2 := M.actHomog_mul hP (MvPolynomial.isHomogeneous_X ℂ j) k x
  rw [M.actHomog_X] at h1 h2
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (R : Poly3),
      M.actHomog a R k x = M.castPiece (by subst hab; rfl) (M.actHomog b R k x) := by
    intro a b hab; subst hab; intro _; rfl
  rw [hcongr (show 1 + D = D + 1 by omega), mul_comm (MvPolynomial.X j) P, h2,
    GradedP2Module.castPiece_trans] at h1
  have h3 := congrArg (M.castPiece (show k + ((1 + D : ℕ) : ℤ) = (k + D) + 1 by
    push_cast; omega)) h1
  simp only [GradedP2Module.castPiece_trans, GradedP2Module.castPiece_refl] at h3
  exact h3.symm

private lemma shiftTo_actHomog (M : GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) {r K : ℕ} (h : r ≤ K) (x : M.piece (r * 1 : ℕ)) :
    shiftTo M 1 (step1 M 2) (Nat.add_le_add_right h D)
        (M.castPiece (by push_cast; omega) (M.actHomog D P (r * 1 : ℕ) x)) =
      M.castPiece (by push_cast; omega)
        (M.actHomog D P (K * 1 : ℕ) (shiftTo M 1 (step1 M 2) h x)) := by
  have hact_cast : ∀ {u v : ℤ} (huv : u = v) (y : M.piece u),
      M.actHomog D P v (M.castPiece huv y) =
        M.castPiece (by subst huv; rfl) (M.actHomog D P u y) := by
    intro u v huv; subst huv; intro _; rfl
  have hiter : ∀ (m : ℕ) (k : ℤ) (y : M.piece k),
      iterStep M 1 (step1 M 2) m (k + D) (M.actHomog D P k y) =
        M.castPiece (by push_cast; omega)
          (M.actHomog D P (k + (m * 1 : ℕ)) (iterStep M 1 (step1 M 2) m k y)) := by
    intro m; induction m with
    | zero =>
      intro k y
      change M.castPiece _ (M.actHomog D P k y) =
        M.castPiece _ (M.actHomog D P (k + (0 * 1 : ℕ)) (M.castPiece _ y))
      rw [hact_cast, GradedP2Module.castPiece_trans]
    | succ m ih =>
      intro k y
      rw [iterStep_succ, iterStep_succ, ih, step1_apply, step1_apply, GradedP2Module.castPiece_act,
        act_actHomog_comm M hP 2, GradedP2Module.castPiece_trans, hact_cast]
      simp only [GradedP2Module.castPiece_trans]
      rfl
  rw [shiftTo_apply, shiftTo_apply]
  have hsub : K + D - (r + D) = K - r := by omega
  have hiter_congr : ∀ {a b : ℕ} (hab : a = b) (k : ℤ) (y : M.piece k),
      iterStep M 1 (step1 M 2) a k y =
        M.castPiece (by subst hab; rfl) (iterStep M 1 (step1 M 2) b k y) := by
    intro a b hab; subst hab; intro _ _; rfl
  have hiter_cast : ∀ (m : ℕ) {u v : ℤ} (huv : u = v) (y : M.piece u),
      iterStep M 1 (step1 M 2) m v (M.castPiece huv y) =
        M.castPiece (by subst huv; rfl) (iterStep M 1 (step1 M 2) m u y) := by
    intro m u v huv; subst huv; intro _; rfl
  rw [hiter_congr hsub, GradedP2Module.castPiece_trans, hiter_cast,
    GradedP2Module.castPiece_trans, hiter, GradedP2Module.castPiece_trans,
    hact_cast, GradedP2Module.castPiece_trans]

private noncomputable def locMulHomog (M : GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) :
    GradedLoc M 1 (step1 M 2) →ₗ[ℂ] GradedLoc M 1 (step1 M 2) where
  toFun := Quotient.lift
    (fun p ↦ GradedLoc.mk (T := step1 M 2) (p.1 + D)
      (M.castPiece (by push_cast; omega) (M.actHomog D P (p.1 * 1 : ℕ) p.2)))
    (fun p q ⟨K, hp, hq, h⟩ ↦ GradedLoc.mk_eq_iff.mpr ⟨K + D, Nat.add_le_add_right hp D,
      Nat.add_le_add_right hq D, by
        rw [shiftTo_actHomog M hP hp p.2, shiftTo_actHomog M hP hq q.2, h]⟩)
  map_add' x y := by
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    change GradedLoc.mk (T := step1 M 2) (max p.1 q.1 + D)
        (M.castPiece (by push_cast; omega)
          (M.actHomog D P (max p.1 q.1 * 1 : ℕ)
            (shiftTo M 1 (step1 M 2) (le_max_left p.1 q.1) p.2 +
              shiftTo M 1 (step1 M 2) (le_max_right p.1 q.1) q.2))) =
      GradedLoc.mk (T := step1 M 2) (p.1 + D) _ + GradedLoc.mk (T := step1 M 2) (q.1 + D) _
    rw [GradedLoc.add_mk, GradedLoc.mk_eq_iff]
    refine ⟨max p.1 q.1 + D, le_rfl, by omega, ?_⟩
    rw [shiftTo_refl, map_add, map_add, map_add, shiftTo_trans, shiftTo_trans,
      shiftTo_actHomog M hP (le_max_left p.1 q.1) p.2,
      shiftTo_actHomog M hP (le_max_right p.1 q.1) q.2]
  map_smul' c x := by
    induction x using Quotient.ind with | _ p =>
    change GradedLoc.mk (T := step1 M 2) (p.1 + D) _ =
      c • GradedLoc.mk (T := step1 M 2) (p.1 + D) _
    rw [GradedLoc.smul_mk, map_smul, map_smul]

private lemma locMulHomog_mk (M : GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    locMulHomog M hP (GradedLoc.mk (T := step1 M 2) r x) =
      GradedLoc.mk (T := step1 M 2) (r + D)
        (M.castPiece (by push_cast; omega) (M.actHomog D P (r * 1 : ℕ) x)) := rfl

private lemma locMulHomog_map {M N : GradedP2Module} (f : GradedP2Hom M N) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (x : GradedLoc M 1 (step1 M 2)) :
    GradedLoc.map f (step1_comm f 2) (locMulHomog M hP x) =
      locMulHomog N hP (GradedLoc.map f (step1_comm f 2) x) := by
  induction x using Quotient.ind with | _ p =>
  change GradedLoc.map f (step1_comm f 2) (locMulHomog M hP (GradedLoc.mk p.1 p.2)) =
    locMulHomog N hP (GradedLoc.map f (step1_comm f 2) (GradedLoc.mk p.1 p.2))
  rw [locMulHomog_mk, GradedLoc.map_mk, GradedLoc.map_mk, locMulHomog_mk,
    f.map_castPiece, map_actHomog f hP]

private lemma frameLocMap_locMulHomog {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ) {D : ℕ}
    {P : Poly3} (hP : P.IsHomogeneous D) (x : GradedLoc (E0 n) 1 (step1 (E0 n) 2))
    (u : Fin (2 * n + 1)) :
    frameLocMap F n (locMulHomog (E0 n) hP x) u = dehomog2 P * frameLocMap F n x u := by
  induction x using Quotient.ind with | _ p =>
  change frameLocMap F n (locMulHomog (E0 n) hP (GradedLoc.mk p.1 p.2)) u =
    dehomog2 P * frameLocMap F n (GradedLoc.mk p.1 p.2) u
  rw [locMulHomog_mk, frameLocMap_mk, frameLocMap_mk]
  have hcast : ∀ {v w : ℤ} (h : v = w) (y : (E0 n).piece v) (idx : TriIndex (2 * n)),
      frameCoeff F ((E0 n).castPiece h y) idx = frameCoeff F y idx := fun h _ _ ↦ by subst h; rfl
  rw [hcast, frameCoeff_actHomog F hP, map_mul]

/-- Degree-zero localization along the single variable `X_i` (`s = 1`). -/
def GradedLoc1 (M : GradedP2Module) (i : Fin 3) : Type :=
  GradedLoc M 1 (step1 M i)

noncomputable instance (M : GradedP2Module) (i : Fin 3) : AddCommGroup (GradedLoc1 M i) :=
  inferInstanceAs (AddCommGroup (GradedLoc M 1 (step1 M i)))

noncomputable instance (M : GradedP2Module) (i : Fin 3) : Module ℂ (GradedLoc1 M i) :=
  inferInstanceAs (Module ℂ (GradedLoc M 1 (step1 M i)))

/-- Linear equivalence between `GradedLoc1 M i` and `GradedLoc M 1 (step1 M i)`. -/
noncomputable def GradedLoc1.toGradedLoc (M : GradedP2Module) (i : Fin 3) :
    GradedLoc1 M i ≃ₗ[ℂ] GradedLoc M 1 (step1 M i) :=
  LinearEquiv.refl ℂ _

/-- Canonical constructor `x / X_i^r` in `GradedLoc1 M i`. -/
def GradedLoc1.mk {M : GradedP2Module} (i : Fin 3) (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    GradedLoc1 M i :=
  GradedLoc.mk (T := step1 M i) r x

@[simp] theorem GradedLoc1.toGradedLoc_mk {M : GradedP2Module} (i : Fin 3)
    (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    GradedLoc1.toGradedLoc M i (GradedLoc1.mk i r x) = GradedLoc.mk (T := step1 M i) r x := rfl

/-- Functoriality of `GradedLoc1 · i`. -/
noncomputable def GradedLoc1.map {M N : GradedP2Module} (f : GradedP2Hom M N) (i : Fin 3) :
    GradedLoc1 M i →ₗ[ℂ] GradedLoc1 N i :=
  ((GradedLoc1.toGradedLoc N i).symm.toLinearMap.comp
    (GradedLoc.map f (step1_comm f i))).comp (GradedLoc1.toGradedLoc M i).toLinearMap

@[simp] theorem GradedLoc1.map_mk {M N : GradedP2Module} (f : GradedP2Hom M N) (i : Fin 3)
    (r : ℕ) (x : M.piece (r * 1 : ℕ)) :
    GradedLoc1.map f i (GradedLoc1.mk i r x) = GradedLoc1.mk i r (f.map (r * 1 : ℕ) x) :=
  GradedLoc.map_mk f (step1_comm f i) r x

theorem GradedLoc1.mk_eq_iff {M : GradedP2Module} (i : Fin 3)
    {r₁ r₂ : ℕ} {x₁ : M.piece (r₁ * 1 : ℕ)} {x₂ : M.piece (r₂ * 1 : ℕ)} :
    GradedLoc1.mk i r₁ x₁ = GradedLoc1.mk i r₂ x₂ ↔
      ∃ N, ∃ h1 : r₁ ≤ N, ∃ h2 : r₂ ≤ N,
        shiftTo M 1 (step1 M i) h1 x₁ = shiftTo M 1 (step1 M i) h2 x₂ :=
  GradedLoc.mk_eq_iff

theorem GradedLoc1.add_mk {M : GradedP2Module} (i : Fin 3)
    (r₁ r₂ : ℕ) (x₁ : M.piece (r₁ * 1 : ℕ)) (x₂ : M.piece (r₂ * 1 : ℕ)) :
    GradedLoc1.mk i r₁ x₁ + GradedLoc1.mk i r₂ x₂ =
      GradedLoc1.mk i (max r₁ r₂)
        (shiftTo M 1 (step1 M i) (le_max_left r₁ r₂) x₁ +
          shiftTo M 1 (step1 M i) (le_max_right r₁ r₂) x₂) :=
  GradedLoc.add_mk r₁ r₂ x₁ x₂

theorem GradedLoc1.sum_mk {M : GradedP2Module} (i : Fin 3) {α : Type*} (s : Finset α)
    (r : ℕ) (v : α → M.piece (r * 1 : ℕ)) :
    ∑ a ∈ s, GradedLoc1.mk i r (v a) = GradedLoc1.mk i r (∑ a ∈ s, v a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change GradedLoc1.mk i 0 0 = GradedLoc1.mk i r 0
    rw [GradedLoc1.mk_eq_iff]; exact ⟨r, Nat.zero_le _, le_rfl, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, GradedLoc1.add_mk, GradedLoc1.mk_eq_iff]
    exact ⟨r, by simp, le_rfl, by simp only [map_add, shiftTo_trans, shiftTo_refl]⟩

theorem GradedLoc1.ind {M : GradedP2Module} (i : Fin 3)
    {P : GradedLoc1 M i → Prop}
    (h : ∀ (r : ℕ) (x : M.piece (r * 1 : ℕ)), P (GradedLoc1.mk i r x)) :
    ∀ z : GradedLoc1 M i, P z := fun z ↦ by
  let z' : GradedLoc M 1 (step1 M i) := GradedLoc1.toGradedLoc M i z
  change P ((GradedLoc1.toGradedLoc M i).symm z')
  induction z' using Quotient.ind with | _ p => exact h p.1 p.2

theorem GradedLoc1.map_exact {M₁ M₂ M₃ : GradedP2Module} (i : Fin 3)
    (f : GradedP2Hom M₁ M₂) (g : GradedP2Hom M₂ M₃)
    (hf_inj : ∀ k : ℤ, Function.Injective (f.map k))
    (hgf : ∀ (k : ℤ) (x : M₁.piece k), g.map k (f.map k x) = 0)
    (hex : ∀ (k : ℤ) (y : M₂.piece k), g.map k y = 0 → ∃ x, f.map k x = y)
    (hg_surj : ∀ (r : ℕ) (c : M₃.piece (r * 1 : ℕ)),
      ∃ N, ∃ h : r ≤ N, ∃ y : M₂.piece (N * 1 : ℕ),
        g.map (N * 1 : ℕ) y = shiftTo M₃ 1 (step1 M₃ i) h c) :
    Function.Injective (GradedLoc1.map f i) ∧
    Function.Surjective (GradedLoc1.map g i) ∧
    LinearMap.range (GradedLoc1.map f i) = LinearMap.ker (GradedLoc1.map g i) :=
  GradedLoc.map_exact f g (step1_comm f i) (step1_comm g i)
    (fun k ↦ hf_inj k) (fun k ↦ hgf k) (fun k ↦ hex k) hg_surj

private noncomputable def locMulHomog1 (M : GradedP2Module) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) : GradedLoc1 M 2 →ₗ[ℂ] GradedLoc1 M 2 :=
  ((GradedLoc1.toGradedLoc M 2).symm.toLinearMap.comp (locMulHomog M hP)).comp
    (GradedLoc1.toGradedLoc M 2).toLinearMap

private lemma locMulHomog1_map {M N : GradedP2Module} (f : GradedP2Hom M N) {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (x : GradedLoc1 M 2) :
    GradedLoc1.map f 2 (locMulHomog1 M hP x) = locMulHomog1 N hP (GradedLoc1.map f 2 x) :=
  locMulHomog_map f hP (GradedLoc1.toGradedLoc M 2 x)

private lemma locMulHomog1_eq_zero_of_kill {M : GradedP2Module} {D : ℕ} {P : Poly3}
    (hP : P.IsHomogeneous D) (hkill : ∀ (k : ℤ) (z : M.piece k), M.actHomog D P k z = 0)
    (z : GradedLoc1 M 2) : locMulHomog1 M hP z = 0 := by
  induction z using GradedLoc1.ind with | _ r x =>
  change GradedLoc1.mk 2 (r + D)
      (M.castPiece (by push_cast; omega) (M.actHomog D P (r * 1 : ℕ) x)) =
    GradedLoc1.mk 2 0 0
  rw [hkill, map_zero, GradedLoc1.mk_eq_iff]
  exact ⟨r + D, le_rfl, Nat.zero_le _, by simp⟩

/-- Canonical quotient map `E0 n → lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d`. -/
noncomputable def lineQuotMk {d : ℕ} (A : LineArrangementForms d) (n : ℕ) (i : Fin d) :
    GradedP2Hom (E0 n) (lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d) :=
  (lineFiltrationQuot_def (A.ne_zero i) (2 * n) 3 d).symm ▸
    gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d)

private lemma lineQuotMk_surjective {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    (i : Fin d) (k : ℤ) : Function.Surjective ((lineQuotMk A n i).map k) := by
  have h : ∀ (M : GradedP2Module)
      (heq : M = gradedQuot (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d)),
      Function.Surjective
        ((heq.symm ▸ gradedQuotMk (lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d)).map k) := by
    rintro _ rfl
    exact Submodule.Quotient.mk_surjective
      ((lineFiltrationSubmodule (A.ne_zero i) (2 * n) 3 d).sub k)
  exact h (lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d)
    (lineFiltrationQuot_def (A.ne_zero i) (2 * n) 3 d)

/-- Graded inclusion of the `i`-th line quotient into `prodLineQuot A n`. -/
noncomputable def singleQuotHom {d : ℕ} (A : LineArrangementForms d) (n : ℕ) (i : Fin d) :
    GradedP2Hom (E0 n) (prodLineQuot A n) where
  map k :=
    { toFun := fun x r ↦ if h : r = i then h ▸ ((lineQuotMk A n i).map k x) else 0,
      map_add' := fun x y ↦ funext fun r ↦ by
        change (if h : r = i then h ▸ ((lineQuotMk A n i).map k (x + y)) else 0) =
          (if h : r = i then h ▸ ((lineQuotMk A n i).map k x) else 0) +
          (if h : r = i then h ▸ ((lineQuotMk A n i).map k y) else 0)
        by_cases h : r = i
        · subst h; simp only [↓reduceDIte, map_add]
        · simp only [h, ↓reduceDIte, add_zero],
      map_smul' := fun c x ↦ funext fun r ↦ by
        change (if h : r = i then h ▸ ((lineQuotMk A n i).map k (c • x)) else 0) =
          c • (if h : r = i then h ▸ ((lineQuotMk A n i).map k x) else 0)
        by_cases h : r = i
        · subst h; simp only [↓reduceDIte, map_smul]
        · simp only [h, ↓reduceDIte, smul_zero] }
  map_act j k x := funext fun r ↦ by
    change (if h : r = i then h ▸ ((lineQuotMk A n i).map (k + 1) ((E0 n).act j k x)) else 0) =
      (lineFiltrationQuot (A.ne_zero r) (2 * n) 3 d).act j k
        (if h : r = i then h ▸ ((lineQuotMk A n i).map k x) else 0)
    by_cases h : r = i
    · subst h
      simp only [↓reduceDIte]
      exact (lineQuotMk A n r).map_act j k x
    · simp only [h, ↓reduceDIte, map_zero]

@[simp] theorem singleQuotHom_map_apply {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    (i : Fin d) (k : ℤ) (x : (E0 n).piece k) (r : Fin d) :
    (singleQuotHom A n i).map k x r =
      if h : r = i then h ▸ ((lineQuotMk A n i).map k x) else 0 := rfl

/-- Canonical quotient map `prodLineQuot A n → orbifoldCoker A n`. -/
noncomputable def cokerMkHom {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    GradedP2Hom (prodLineQuot A n) (orbifoldCoker A n) :=
  (orbifoldCoker_def A n).symm ▸ gradedQuotMk (diagImageSubmodule A n)

private lemma cokerMkHom_surjective {d : ℕ} (A : LineArrangementForms d) (n : ℕ) (k : ℤ) :
    Function.Surjective ((cokerMkHom A n).map k) := by
  have h : ∀ (M : GradedP2Module) (heq : M = gradedQuot (diagImageSubmodule A n)),
      Function.Surjective ((heq.symm ▸ gradedQuotMk (diagImageSubmodule A n)).map k) := by
    rintro _ rfl
    exact Submodule.Quotient.mk_surjective ((diagImageSubmodule A n).sub k)
  exact h (orbifoldCoker A n) (orbifoldCoker_def A n)

/-- Composite map from `E0 n` to `orbifoldCoker A n` through the `i`-th line quotient. -/
noncomputable def cokerSingleHom {d : ℕ} (A : LineArrangementForms d) (n : ℕ) (i : Fin d) :
    GradedP2Hom (E0 n) (orbifoldCoker A n) where
  map k := ((cokerMkHom A n).map k).comp ((singleQuotHom A n i).map k)
  map_act j k x := by
    simp only [LinearMap.comp_apply]
    rw [(singleQuotHom A n i).map_act, (cokerMkHom A n).map_act]

private noncomputable def stdLocEquiv1 (n : ℕ) :
    GradedLoc1 (E0 n) 2 ≃ₗ[ℂ] (Fin (2 * n + 1) → Poly2) :=
  (GradedLoc1.toGradedLoc (E0 n) 2).trans (stdLocEquiv n)

private noncomputable def cokerLocSurjMap {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    (Fin d → Fin (2 * n + 1) → Poly2) →ₗ[ℂ] GradedLoc1 (orbifoldCoker A n) 2 where
  toFun g := ∑ i : Fin d, GradedLoc1.map (cokerSingleHom A n i) 2 ((stdLocEquiv1 n).symm (g i))
  map_add' g1 g2 := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

private lemma cokerLocSurjMap_surjective {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    Function.Surjective (cokerLocSurjMap A n) := by
  intro z
  induction z using GradedLoc1.ind with | _ r x =>
  obtain ⟨y, hy⟩ := cokerMkHom_surjective A n (r * 1 : ℕ) x
  have h2 : ∀ i : Fin d, ∃ f : (E0 n).piece (r * 1 : ℕ),
      (lineQuotMk A n i).map (r * 1 : ℕ) f = y i :=
    fun i ↦ lineQuotMk_surjective A n i (r * 1 : ℕ) (y i)
  choose f hf using h2
  refine ⟨fun i ↦ stdLocEquiv1 n (GradedLoc1.mk 2 r (f i)), ?_⟩
  have hterm : ∀ i : Fin d,
      GradedLoc1.map (cokerSingleHom A n i) 2
        ((stdLocEquiv1 n).symm (stdLocEquiv1 n (GradedLoc1.mk 2 r (f i)))) =
      GradedLoc1.mk 2 r ((cokerSingleHom A n i).map (r * 1 : ℕ) (f i)) := fun i ↦ by
    rw [LinearEquiv.symm_apply_apply, GradedLoc1.map_mk]
  have hgoal : cokerLocSurjMap A n (fun i ↦ stdLocEquiv1 n (GradedLoc1.mk 2 r (f i))) =
      ∑ i : Fin d, GradedLoc1.mk 2 r ((cokerSingleHom A n i).map (r * 1 : ℕ) (f i)) := by
    change ∑ i : Fin d, GradedLoc1.map (cokerSingleHom A n i) 2
        ((stdLocEquiv1 n).symm (stdLocEquiv1 n (GradedLoc1.mk 2 r (f i)))) = _
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hgoal, GradedLoc1.sum_mk]
  congr 1
  have hy_eq : ∑ i : Fin d, (singleQuotHom A n i).map (r * 1 : ℕ) (f i) = y := by
    funext q
    have hsum_pi : (∑ i : Fin d, (singleQuotHom A n i).map (r * 1 : ℕ) (f i)) q =
        ∑ i : Fin d, ((singleQuotHom A n i).map (r * 1 : ℕ) (f i)) q := by
      have hgen : ∀ (M : GradedP2Module)
          (heq : M = gradedPi fun j : Fin d ↦ lineFiltrationQuot (A.ne_zero j) (2 * n) 3 d)
          (g : Fin d → M.piece (r * 1 : ℕ)),
          (heq ▸ (∑ i : Fin d, g i)) q = ∑ i : Fin d, (heq ▸ g i) q := by
        rintro _ rfl g
        exact Finset.sum_apply q Finset.univ g
      exact hgen (prodLineQuot A n) (prodLineQuot_def A n) _
    rw [hsum_pi]
    have hsingle : ∀ i : Fin d, ((singleQuotHom A n i).map (r * 1 : ℕ) (f i)) q =
        if i = q then y q else 0 := fun i ↦ by
      rw [singleQuotHom_map_apply]
      by_cases h : i = q
      · subst h; simp only [↓reduceDIte, ↓reduceIte]; exact hf i
      · have h' : q ≠ i := Ne.symm h
        simp only [h', ↓reduceDIte, h, ↓reduceIte]
    rw [Finset.sum_congr rfl fun i _ ↦ hsingle i, Finset.sum_ite_eq']
    simp
  have hsum_comp : ∑ i : Fin d, (cokerSingleHom A n i).map (r * 1 : ℕ) (f i) =
      (cokerMkHom A n).map (r * 1 : ℕ)
        (∑ i : Fin d, (singleQuotHom A n i).map (r * 1 : ℕ) (f i)) := by
    rw [map_sum]; rfl
  rw [hsum_comp, hy_eq, hy]

private lemma cokerLocSurjMap_mul_homog {d : ℕ} (A : LineArrangementForms d) (n : ℕ)
    {D : ℕ} {P : Poly3} (hP : P.IsHomogeneous D)
    (hkill : ∀ (k : ℤ) (z : (orbifoldCoker A n).piece k),
      (orbifoldCoker A n).actHomog D P k z = 0)
    (g : Fin d → Fin (2 * n + 1) → Poly2) :
    cokerLocSurjMap A n (fun i u ↦ dehomog2 P * g i u) = 0 := by
  have hmul : ∀ i : Fin d,
      (stdLocEquiv1 n).symm (fun u ↦ dehomog2 P * g i u) =
        locMulHomog1 (E0 n) hP ((stdLocEquiv1 n).symm (g i)) := fun i ↦ by
    apply (stdLocEquiv1 n).injective
    rw [LinearEquiv.apply_symm_apply]
    funext u
    change dehomog2 P * g i u =
      frameLocMap stdFrame n
        (locMulHomog (E0 n) hP (GradedLoc1.toGradedLoc (E0 n) 2 ((stdLocEquiv1 n).symm (g i)))) u
    rw [frameLocMap_locMulHomog]
    congr 1
    exact (congr_fun ((stdLocEquiv1 n).apply_symm_apply (g i)) u).symm
  change ∑ i : Fin d,
      GradedLoc1.map (cokerSingleHom A n i) 2
        ((stdLocEquiv1 n).symm (fun u ↦ dehomog2 P * g i u)) = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hmul i, locMulHomog1_map]
  exact locMulHomog1_eq_zero_of_kill hP hkill _

theorem isFiniteDimensional_orbifoldCoker_loc2 {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    FiniteDimensional ℂ (GradedLoc1 (orbifoldCoker A n) 2) := by
  classical
  let c0 : ℕ := orbifoldExp (2 * n) 3 d ⟨0, by omega⟩
  by_cases hc0 : c0 = 0
  · have h0 := exists_coker_annihilator_prod A n (by decide : (2 : Fin 3) ≠ 0)
    cases h0 with | intro γ0 h0 =>
    cases h0 with | intro hP0_hom hP0_kill =>
    have hP0_eq : (∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
        (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (γ0 r s) * MvPolynomial.X 2) ^
          (2 * orbifoldExp (2 * n) 3 d ⟨0, by omega⟩)) = 1 := by
      change (∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
        (MvPolynomial.X (0 : Fin 3) - MvPolynomial.C (γ0 r s) * MvPolynomial.X 2) ^ (2 * c0)) = 1
      rw [hc0]; simp
    have hzero : ∀ z : GradedLoc1 (orbifoldCoker A n) 2, z = 0 := by
      intro z
      obtain ⟨g, rfl⟩ := cokerLocSurjMap_surjective A n z
      have h := cokerLocSurjMap_mul_homog A n hP0_hom hP0_kill g
      simpa only [hP0_eq, map_one, one_mul] using h
    let f0 : (Fin 0 → ℂ) →ₗ[ℂ] GradedLoc1 (orbifoldCoker A n) 2 := 0
    exact Module.Finite.of_surjective f0 fun z ↦ ⟨0, by simp [f0, hzero z]⟩
  · have hD_pos : 0 < d * (d - 1) * (2 * c0) := by
      have hd := A.hd
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    let D : ℕ := d * (d - 1) * (2 * c0)
    have h0 := exists_coker_annihilator_prod A n (by decide : (2 : Fin 3) ≠ 0)
    cases h0 with | intro γ0 h0 =>
    cases h0 with | intro hP0_hom hP0_kill =>
    have h1 := exists_coker_annihilator_prod A n (by decide : (2 : Fin 3) ≠ 1)
    cases h1 with | intro γ1 h1 =>
    cases h1 with | intro hP1_hom hP1_kill =>
    let P0 : Poly3 := ∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
      (MvPolynomial.X 0 - MvPolynomial.C (γ0 r s) * MvPolynomial.X 2) ^ (2 * c0)
    let P1 : Poly3 := ∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
      (MvPolynomial.X 1 - MvPolynomial.C (γ1 r s) * MvPolynomial.X 2) ^ (2 * c0)
    have hdehom : ∀ (j : Fin 2) (γ : Fin d → Fin d → ℂ),
        dehomog2 (∏ r : Fin d, ∏ s ∈ Finset.univ.erase r,
            (MvPolynomial.X ⟨j.val, by omega⟩ - MvPolynomial.C (γ r s) * MvPolynomial.X 2) ^
              (2 * c0)) =
          ∏ x ∈ (Finset.univ : Finset (Fin d)).offDiag ×ˢ Finset.range (2 * c0),
            (MvPolynomial.X j - MvPolynomial.C (γ x.1.1 x.1.2)) := by
      intro j γ
      rw [map_prod, Finset.prod_product]
      have hoff : ∀ f : Fin d × Fin d → Poly2,
          ∏ x ∈ (Finset.univ : Finset (Fin d)).offDiag, f x =
            ∏ r : Fin d, ∏ s ∈ Finset.univ.erase r, f (r, s) := fun f ↦ by
        rw [Finset.prod_sigma']
        refine Finset.prod_bij (fun x _ ↦ (⟨x.1, x.2⟩ : Σ _ : Fin d, Fin d)) ?_ ?_ ?_ ?_
        · intro ⟨r, s⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
          exact (Finset.mem_offDiag.mp h).2.2.symm
        · intro ⟨r₁, s₁⟩ _ ⟨r₂, s₂⟩ _ h
          cases h; rfl
        · intro ⟨r, s⟩ h
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at h
          exact ⟨(r, s), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h.symm⟩, rfl⟩
        · intro _ _; rfl
      rw [hoff]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun s _ ↦ ?_
      dsimp only
      rw [Finset.prod_const, Finset.card_range, map_pow, map_sub, map_mul, dehomog2_X2, mul_one,
        dehomog2_C]
      fin_cases j
      · change (dehomog2 (MvPolynomial.X 0) - _) ^ _ = _; rw [dehomog2_X0]; rfl
      · change (dehomog2 (MvPolynomial.X 1) - _) ^ _ = _; rw [dehomog2_X1]; rfl
    have hcard : ((Finset.univ : Finset (Fin d)).offDiag ×ˢ Finset.range (2 * c0)).card = D := by
      rw [Finset.card_product, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
      dsimp only [D]
      cases d with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
    have hset_eq : ∀ j : Fin 2,
        Set.image (fun k : Fin ((Finset.univ : Finset (Fin d)).offDiag ×ˢ
            Finset.range (2 * c0)).card ↦ (MvPolynomial.X j : Poly2) ^ k.val) Set.univ =
        Set.image (fun k : Fin D ↦ (MvPolynomial.X j : Poly2) ^ k.val) Set.univ := fun j ↦ by
      ext p; simp only [Set.mem_image, Set.mem_univ, true_and]
      constructor
      · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, hcard ▸ hk⟩, rfl⟩
      · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨⟨k, hcard.symm ▸ hk⟩, rfl⟩
    have hp0_mon : ∃ r ∈ Submodule.span ℂ
        (Set.image (fun k : Fin D ↦ (MvPolynomial.X 0 : Poly2) ^ k.val) Set.univ),
        dehomog2 P0 = MvPolynomial.X 0 ^ D + r := by
      rw [show dehomog2 P0 = _ from hdehom 0 γ0]
      obtain ⟨r, hr_mem, hr_eq⟩ := prod_linear_monic_span
        ((Finset.univ : Finset (Fin d)).offDiag ×ˢ Finset.range (2 * c0)) 0
        (fun x ↦ γ0 x.1.1 x.1.2)
      refine ⟨r, ?_, by rw [← hcard]; exact hr_eq⟩
      rwa [← hset_eq 0]
    have hp1_mon : ∃ r ∈ Submodule.span ℂ
        (Set.image (fun k : Fin D ↦ (MvPolynomial.X 1 : Poly2) ^ k.val) Set.univ),
        dehomog2 P1 = MvPolynomial.X 1 ^ D + r := by
      rw [show dehomog2 P1 = _ from hdehom 1 γ1]
      obtain ⟨r, hr_mem, hr_eq⟩ := prod_linear_monic_span
        ((Finset.univ : Finset (Fin d)).offDiag ×ˢ Finset.range (2 * c0)) 1
        (fun x ↦ γ1 x.1.1 x.1.2)
      refine ⟨r, ?_, by rw [← hcard]; exact hr_eq⟩
      rwa [← hset_eq 1]
    let basisMap : (Fin d × Fin (2 * n + 1) × Fin D × Fin D → ℂ) →ₗ[ℂ]
        (Fin d → Fin (2 * n + 1) → Poly2) :=
      { toFun := fun c i u ↦
          ∑ a : Fin D, ∑ b : Fin D,
            c (i, u, a, b) • ((MvPolynomial.X 0 : Poly2) ^ a.val * MvPolynomial.X 1 ^ b.val),
        map_add' := fun c1 c2 ↦ funext fun i ↦ funext fun u ↦ by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib],
        map_smul' := fun s c ↦ funext fun i ↦ funext fun u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    have hsurj : Function.Surjective ((cokerLocSurjMap A n).comp basisMap) := by
      intro z
      obtain ⟨g, rfl⟩ := cokerLocSurjMap_surjective A n z
      have hdecomp : ∀ i u, ∃ (q0 q1 : Poly2) (c : Fin D → Fin D → ℂ),
          g i u = q0 * dehomog2 P0 + q1 * dehomog2 P1 +
            ∑ a : Fin D, ∑ b : Fin D,
              c a b • ((MvPolynomial.X 0 : Poly2) ^ a.val * MvPolynomial.X 1 ^ b.val) :=
        fun i u ↦ poly2_mod_monic_span hp0_mon hp1_mon hD_pos hD_pos (g i u)
      choose q0 q1 c hc using hdecomp
      refine ⟨fun x ↦ c x.1 x.2.1 x.2.2.1 x.2.2.2, ?_⟩
      have hg_eq : g = (fun i u ↦ dehomog2 P0 * q0 i u) + (fun i u ↦ dehomog2 P1 * q1 i u) +
          basisMap (fun x ↦ c x.1 x.2.1 x.2.2.1 x.2.2.2) := by
        funext i u
        change g i u = dehomog2 P0 * q0 i u + dehomog2 P1 * q1 i u +
          ∑ a : Fin D, ∑ b : Fin D,
            c i u a b • ((MvPolynomial.X 0 : Poly2) ^ a.val * MvPolynomial.X 1 ^ b.val)
        rw [hc i u, mul_comm (q0 i u), mul_comm (q1 i u)]
      rw [LinearMap.comp_apply]
      conv_rhs => rw [hg_eq]
      rw [map_add, map_add, cokerLocSurjMap_mul_homog A n hP0_hom hP0_kill q0,
        cokerLocSurjMap_mul_homog A n hP1_hom hP1_kill q1, zero_add, zero_add]
    exact Module.Finite.of_surjective ((cokerLocSurjMap A n).comp basisMap) hsurj

theorem isFiniteCohomology_orbifoldCoker {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    (cechComplex (orbifoldCoker A n)).IsFiniteCohomology := by
  have _ : FiniteDimensional ℂ (GradedLoc1 (orbifoldCoker A n) 2) :=
    isFiniteDimensional_orbifoldCoker_loc2 A n
  exact (cechComplex_supported_Dxyz (orbifoldCoker A n) (orbifoldCoker_hinv A n)
    (LinearEquiv.finiteDimensional (GradedLoc1.toGradedLoc (orbifoldCoker A n) 2))).1

theorem eulerChar_orbifoldCoker {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    (cechComplex (orbifoldCoker A n)).eulerChar =
      Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) := by
  have _ : FiniteDimensional ℂ (GradedLoc1 (orbifoldCoker A n) 2) :=
    isFiniteDimensional_orbifoldCoker_loc2 A n
  have h := (cechComplex_supported_Dxyz (orbifoldCoker A n) (orbifoldCoker_hinv A n)
    (LinearEquiv.finiteDimensional (GradedLoc1.toGradedLoc (orbifoldCoker A n) 2))).2
  rw [h, (GradedLoc1.toGradedLoc (orbifoldCoker A n) 2).finrank_eq]

theorem isFiniteCohomology_orbifoldSubmodule {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    (cechComplex (orbifoldSubmodule A n).toModule).IsFiniteCohomology := by
  have hP : (cechComplex (prodLineQuot A n)).IsFiniteCohomology := by
    rw [prodLineQuot_def]
    exact (cechComplex_pi_eulerChar
      (fun i : Fin d ↦ lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d)
      (fun i ↦ isFiniteCohomology_lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d
        (by have := A.hd; omega) A.hd)).1
  have hQ : (cechComplex (orbifoldQuot A n)).IsFiniteCohomology :=
    ThreeTermComplex.isFiniteCohomology_left (orbifold_coker_ses A n) hP
      (isFiniteCohomology_orbifoldCoker A n)
  exact ThreeTermComplex.isFiniteCohomology_left (orbifold_ses A n)
    (isFiniteCohomology_E0 n) hQ

theorem eulerChar_orbifoldSubmodule_eq {d : ℕ} (A : LineArrangementForms d) (n : ℕ) :
    (cechComplex (orbifoldSubmodule A n).toModule).eulerChar =
      (2 * (n : ℤ) + 1) ^ 3 -
        (d : ℤ) * ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
          ((2 * n + u.val : ℤ) - t + 1) +
        (Module.finrank ℂ (GradedLoc1 (orbifoldCoker A n) 2) : ℤ) := by
  have hP_pair : (cechComplex (prodLineQuot A n)).IsFiniteCohomology ∧
      (cechComplex (prodLineQuot A n)).eulerChar =
        ∑ i : Fin d, (cechComplex (lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d)).eulerChar := by
    rw [prodLineQuot_def]
    exact cechComplex_pi_eulerChar
      (fun i : Fin d ↦ lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d)
      (fun i ↦ isFiniteCohomology_lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d
        (by have := A.hd; omega) A.hd)
  have hQ : (cechComplex (orbifoldQuot A n)).IsFiniteCohomology :=
    ThreeTermComplex.isFiniteCohomology_left (orbifold_coker_ses A n) hP_pair.1
      (isFiniteCohomology_orbifoldCoker A n)
  have hses1 := ThreeTermComplex.eulerChar_ses (orbifold_ses A n)
    (isFiniteCohomology_orbifoldSubmodule A n) (isFiniteCohomology_E0 n) hQ
  have hses2 := ThreeTermComplex.eulerChar_ses (orbifold_coker_ses A n)
    hQ hP_pair.1 (isFiniteCohomology_orbifoldCoker A n)
  have hP_val : (cechComplex (prodLineQuot A n)).eulerChar =
      (d : ℤ) * ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
        ((2 * n + u.val : ℤ) - t + 1) := by
    rw [hP_pair.2]
    have hterm : ∀ i : Fin d,
        (cechComplex (lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d)).eulerChar =
          ∑ u : Fin (2 * n + 1), ∑ t ∈ Finset.range (orbifoldExp (2 * n) 3 d u),
            ((2 * n + u.val : ℤ) - t + 1) :=
      fun i ↦ eulerChar_lineFiltrationQuot (A.ne_zero i) (2 * n) 3 d
        (by have := A.hd; omega) A.hd
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hE0 := eulerChar_E0 n
  have hK := eulerChar_orbifoldCoker A n
  rw [← orbifoldQuot_def] at hses1
  rw [← orbifoldCoker_def] at hses2
  linarith

end Projectivization

end
