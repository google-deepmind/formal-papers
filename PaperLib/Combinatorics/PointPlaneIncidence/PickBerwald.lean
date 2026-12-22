module

public import PaperLib.Combinatorics.PointPlaneIncidence.GraphForms

import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Pick–Berwald / Salmon–Cayley Vanishing and Degree `≥ 3` Line Incidences

This module establishes the Pick–Berwald / Salmon–Cayley non-vanishing theorems on irreducible
surfaces `V(g) ⊂ ℙ³(K)` of degree `e` over an algebraically closed field `K` of characteristic `p`:

* `Projectivization.not_dvd_surfABC_of_irreducible`: for `2 ≤ e` and `p = 0 ∨ e < p`, `g` cannot
  simultaneously divide `surfA g`, `surfB g`, and `surfC g` (otherwise `X₂ ∣ g`).
* `Projectivization.not_dvd_surfMinors_of_irreducible`: for `3 ≤ e` and `p = 0 ∨ 10 * e < p`, if
  `¬ g ∣ surfDisc g`, then `g` cannot simultaneously divide all four cubic–quadratic minors
  `surfMinor0 g`–`surfMinor3 g` (otherwise `g` is a smooth quadric up to `GL₄(K)`).
-/

namespace Projectivization

/-! ### 1. Characteristic-`p` binomial non-vanishing and vanishing of `evalZ 0 g` -/

private lemma natCast_ne_zero_of_lt {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {a : ℕ} (ha : 1 ≤ a) (hchar : p = 0 ∨ a < p) : (a : K) ≠ 0 := by
  intro h0
  have hdvd : p ∣ a := (CharP.cast_eq_zero_iff K p a).mp h0
  rcases hchar with rfl | hlt
  · rw [zero_dvd_iff] at hdvd; omega
  · exact Nat.not_le_of_gt hlt (Nat.le_of_dvd (by omega) hdvd)

private lemma two_mul_choose_two (a : ℕ) : 2 * a.choose 2 = a * (a - 1) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      have : m + 1 - 1 = m := by omega
      rw [this]; ring

private lemma six_mul_choose_three (a : ℕ) : 6 * a.choose 3 = a * (a - 1) * (a - 2) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih, show 6 * n.choose 2 = 3 * (2 * n.choose 2) by ring,
      two_mul_choose_two, Nat.add_sub_cancel]
    rcases n with _ | _ | m
    · simp
    · simp
    · have h1 : m + 1 + 1 - 1 = m + 1 := by omega
      have h2 : m + 1 + 1 - 2 = m := by omega
      have h3 : m + 1 + 1 + 1 - 2 = m + 1 := by omega
      rw [h1, h2, h3]; ring

private lemma choose_two_ne_zero {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {a : ℕ} (ha : 2 ≤ a) (hchar : p = 0 ∨ a < p) : ((a.choose 2 : ℕ) : K) ≠ 0 := by
  intro h0
  have hmul : (2 : K) * ((a.choose 2 : ℕ) : K) = (a : K) * ((a - 1 : ℕ) : K) := by
    have h := congrArg (Nat.cast (R := K)) (two_mul_choose_two a)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  rw [h0, mul_zero] at hmul
  have ha0 : (a : K) ≠ 0 := natCast_ne_zero_of_lt (by omega) hchar
  have ha1 : ((a - 1 : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_lt (by omega) (hchar.imp id fun h ↦ by omega)
  exact mul_ne_zero ha0 ha1 hmul.symm

private lemma choose_three_ne_zero {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {a : ℕ} (ha : 3 ≤ a) (hchar : p = 0 ∨ a < p) : ((a.choose 3 : ℕ) : K) ≠ 0 := by
  intro h0
  have hmul : (6 : K) * ((a.choose 3 : ℕ) : K) =
      (a : K) * ((a - 1 : ℕ) : K) * ((a - 2 : ℕ) : K) := by
    have h := congrArg (Nat.cast (R := K)) (six_mul_choose_three a)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  rw [h0, mul_zero] at hmul
  have ha0 : (a : K) ≠ 0 := natCast_ne_zero_of_lt (by omega) hchar
  have ha1 : ((a - 1 : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_lt (by omega) (hchar.imp id fun h ↦ by omega)
  have ha2 : ((a - 2 : ℕ) : K) ≠ 0 :=
    natCast_ne_zero_of_lt (by omega) (hchar.imp id fun h ↦ by omega)
  exact mul_ne_zero (mul_ne_zero ha0 ha1) ha2 hmul.symm

private lemma deg_fin4_of_hom {K : Type*} [CommRing K] {e : ℕ} {g : MvPolynomial (Fin 4) K}
    (hg : g.IsHomogeneous e) {u : Fin 4 →₀ ℕ} (hu : u ∈ g.support) :
    u 0 + u 1 + u 2 + u 3 = e := by
  have h := hg (MvPolynomial.mem_support_iff.mp hu)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  omega

private lemma X2_dvd_of_evalZ_zero_eqMod {K : Type*} [CommRing K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e)
    (h0 : EqMod e (evalZ 0 g) 0) :
    MvPolynomial.X (2 : Fin 4) ∣ g := by
  have hu2 : ∀ u ∈ g.support, 1 ≤ u 2 := by
    intro u hu
    by_contra hlt
    have hu20 : u 2 = 0 := by omega
    have hdeg := deg_fin4_of_hom hg hu
    have hcoeff0 : (evalZ 0 g).coeff (m2 (u 0) (u 1)) = 0 := by
      have := h0 (m2 (u 0) (u 1)) (by simp [m2_def]; omega)
      simpa using this
    have hcalc : (evalZ 0 g).coeff (m2 (u 0) (u 1)) = g.coeff u := by
      conv_lhs => rw [g.as_sum]
      rw [map_sum, MvPolynomial.coeff_sum]
      have hterm : ∀ v ∈ g.support,
          (evalZ 0 (MvPolynomial.monomial v (g.coeff v))).coeff (m2 (u 0) (u 1)) =
            if v = u then g.coeff u else 0 := fun v hv ↦ by
        rw [evalZ_def, MvPolynomial.eval₂Hom_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_three, one_pow, mul_one]
        by_cases hv2 : v 2 = 0
        · rw [hv2, pow_zero, mul_one]
          have hmon : MvPolynomial.C (g.coeff v) *
              (MvPolynomial.X (0 : Fin 2) ^ v 0 * MvPolynomial.X 1 ^ v 1) =
              MvPolynomial.monomial (m2 (v 0) (v 1)) (g.coeff v) := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
            rfl
          rw [hmon, MvPolynomial.coeff_monomial]
          have hdegv := deg_fin4_of_hom hg hv
          have hiff : m2 (v 0) (v 1) = m2 (u 0) (u 1) ↔ v = u := by
            constructor
            · intro heq
              have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
              have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
              simp only [m2_def, add_apply, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
                add_zero, zero_add] at h0' h1'
              ext i
              match i with
              | 0 => exact h0'
              | 1 => exact h1'
              | 2 => exact hv2.trans hu20.symm
              | 3 => omega
            · intro h; rw [h]
          by_cases heq : v = u
          · subst heq; simp
          · simp [heq, show m2 (u 0) (u 1) ≠ m2 (v 0) (v 1) from fun h ↦ heq (hiff.mp h.symm)]
        · rw [zero_pow hv2, mul_zero, mul_zero]
          have hvne : v ≠ u := fun h ↦ hv2 (h ▸ hu20)
          simp [hvne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [hu]
    rw [hcalc] at hcoeff0
    exact MvPolynomial.mem_support_iff.mp hu hcoeff0
  refine ⟨∑ u ∈ g.support, MvPolynomial.monomial (u - Finsupp.single 2 1) (g.coeff u), ?_⟩
  rw [Finset.mul_sum]
  conv_lhs => rw [g.as_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  refine congrArg (fun m ↦ MvPolynomial.monomial m (g.coeff u)) ?_
  ext i
  have h1 := hu2 u hu
  match i with
  | 0 => simp
  | 1 => simp
  | 2 => simp; omega
  | 3 => simp

private lemma not_isUnit_X {n : ℕ} {K : Type*} [Field K] (i : Fin n) :
    ¬ IsUnit (MvPolynomial.X i : MvPolynomial (Fin n) K) := by
  rintro ⟨u, hu⟩
  have hmul : MvPolynomial.X i * (↑u⁻¹ : MvPolynomial (Fin n) K) = 1 := by
    rw [← hu]; exact u.mul_inv
  have h1 := congrArg (MvPolynomial.eval (0 : Fin n → K)) hmul
  simp at h1

private lemma surfA_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfA (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 3) * surfA g := by
  have h := congrArg (fun P ↦ P.coeff (m2 2 0)) (surfForms_C_mul c g).1
  simpa only [surfA_def, MvPolynomial.coeff_C_mul] using h

private lemma surfB_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfB (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 3) * surfB g := by
  have h := congrArg (fun P ↦ P.coeff (m2 1 1)) (surfForms_C_mul c g).1
  simpa only [surfB_def, MvPolynomial.coeff_C_mul] using h

private lemma surfC_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfC (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 3) * surfC g := by
  have h := congrArg (fun P ↦ P.coeff (m2 0 2)) (surfForms_C_mul c g).1
  simpa only [surfC_def, MvPolynomial.coeff_C_mul] using h

private lemma surfD0_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfD0 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 4) * surfD0 g := by
  have h := congrArg (fun P ↦ P.coeff (m2 3 0)) (surfForms_C_mul c g).2
  simpa only [surfD0_def, MvPolynomial.coeff_C_mul] using h

private lemma surfD1_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfD1 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 4) * surfD1 g := by
  have h := congrArg (fun P ↦ P.coeff (m2 2 1)) (surfForms_C_mul c g).2
  simpa only [surfD1_def, MvPolynomial.coeff_C_mul] using h

private lemma surfD2_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfD2 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 4) * surfD2 g := by
  have h := congrArg (fun P ↦ P.coeff (m2 1 2)) (surfForms_C_mul c g).2
  simpa only [surfD2_def, MvPolynomial.coeff_C_mul] using h

private lemma surfD3_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfD3 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 4) * surfD3 g := by
  have h := congrArg (fun P ↦ P.coeff (m2 0 3)) (surfForms_C_mul c g).2
  simpa only [surfD3_def, MvPolynomial.coeff_C_mul] using h

private lemma surfDisc_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfDisc (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 6) * surfDisc g := by
  simp only [surfDisc_def, quadDisc_def, surfA_C_mul, surfB_C_mul, surfC_C_mul, map_pow]
  ring

private lemma surfMinors_C_mul {K : Type*} [Field K] (c : K) (g : MvPolynomial (Fin 4) K) :
    surfMinor0 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 10) * surfMinor0 g ∧
    surfMinor1 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 10) * surfMinor1 g ∧
    surfMinor2 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 10) * surfMinor2 g ∧
    surfMinor3 (MvPolynomial.C c * g) = MvPolynomial.C (c ^ 10) * surfMinor3 g := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [surfMinor0_def, surfMinor1_def, surfMinor2_def, surfMinor3_def,
      minor0_def, minor1_def, minor2_def, minor3_def,
      surfA_C_mul, surfB_C_mul, surfC_C_mul, surfD0_C_mul, surfD1_C_mul, surfD2_C_mul,
      surfD3_C_mul, map_pow]
    ring

/-! ### 2. Case A: Non-vanishing of `(surfA, surfB, surfC)` on irreducible surfaces -/

/-- **Case A (Second fundamental form non-vanishing)**: on an irreducible homogeneous surface
`V(g)` of degree `e ≥ 2` (with `p = 0 ∨ e < p` and `∂₂ g ≠ 0`), `g` cannot divide all three
quadratic coefficients `surfA g`, `surfB g`, `surfC g`. -/
public theorem not_dvd_surfABC_of_irreducible {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 2 ≤ e) (hchar : p = 0 ∨ e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hp2 : MvPolynomial.pderiv 2 g ≠ 0)
    (hABC : g ∣ surfA g ∧ g ∣ surfB g ∧ g ∣ surfC g) : False := by
  have hprime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hndvd_X3 : ¬ g ∣ MvPolynomial.X 3 :=
    not_dvd_of_hom_lt hg_hom (MvPolynomial.isHomogeneous_X K (3 : Fin 4))
      (MvPolynomial.X_ne_zero 3) (by omega)
  have hndvd_p2 : ¬ g ∣ MvPolynomial.pderiv 2 g :=
    not_dvd_of_hom_lt hg_hom (isHomogeneous_pderiv_of_hom hg_hom 2) hp2 (by omega)
  have hndvd_prod : ¬ g ∣ MvPolynomial.X 3 * MvPolynomial.pderiv 2 g := fun hd ↦
    (hprime.dvd_or_dvd hd).elim hndvd_X3 hndvd_p2
  obtain ⟨p₀, hp₀_g, hp₀_ne⟩ := exists_zero_and_ne_zero (by omega) hg_hom hg_irr hndvd_prod
  rw [map_mul, MvPolynomial.eval_X] at hp₀_ne
  have hp₀3 : p₀ 3 ≠ 0 := left_ne_zero_of_mul hp₀_ne
  set lam : K := MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g)
  have hlam : lam ≠ 0 := right_ne_zero_of_mul hp₀_ne
  let T := normMat g p₀
  have hT : IsUnit T.det := by
    rw [isUnit_iff_ne_zero, det_normMat]
    exact mul_ne_zero (pow_ne_zero 2 hlam) hp₀3
  let g₁ := MvPolynomial.linearSubst T g
  let g₂ := MvPolynomial.C lam⁻¹ * g₁
  have hg₁_hom : g₁.IsHomogeneous e := hg_hom.linearSubst T
  have hg₂_hom : g₂.IsHomogeneous e := by
    simpa [g₂] using (MvPolynomial.isHomogeneous_C (Fin 4) lam⁻¹).mul hg₁_hom
  have hCu : IsUnit (MvPolynomial.C lam⁻¹ : MvPolynomial (Fin 4) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hlam)).map MvPolynomial.C
  have hg₂_irr : Irreducible g₂ := (associated_unit_mul_left g₁ _ hCu).symm.irreducible
    (linearSubst_irreducible hT hg_irr)
  obtain ⟨h1_0, h1_x, h1_y, h1_z, _⟩ := normMat_props hg_hom p₀ hp₀_g
  have hpderiv_C : ∀ j : Fin 4, MvPolynomial.pderiv j g₂ =
      MvPolynomial.C lam⁻¹ * MvPolynomial.pderiv j g₁ := fun j ↦ by
    simp [g₂, Derivation.leibniz]
  have hg₂_0 : MvPolynomial.eval ![0, 0, 0, 1] g₂ = 0 := by
    simp [g₂, g₁, T, h1_0]
  have hg₂_x : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g₂) = 0 := by
    simp [hpderiv_C, g₁, T, h1_x]
  have hg₂_y : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g₂) = 0 := by
    simp [hpderiv_C, g₁, T, h1_y]
  have hg₂_z : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g₂) = 1 := by
    simp only [hpderiv_C, map_mul, MvPolynomial.eval_C, g₁, T, h1_z]
    exact inv_mul_cancel₀ hlam
  have hABC1 := dvd_surfABC_linearSubst he hg_hom hg_irr hp2 hT hABC
  have hABC2 : g₂ ∣ surfA g₂ ∧ g₂ ∣ surfB g₂ ∧ g₂ ∣ surfC g₂ := by
    have hassoc : Associated g₂ g₁ := associated_unit_mul_left g₁ _ hCu
    refine ⟨?_, ?_, ?_⟩
    · rw [surfA_C_mul]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hABC1.1) _
    · rw [surfB_C_mul]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hABC1.2.1) _
    · rw [surfC_C_mul]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hABC1.2.2) _
  obtain ⟨f, hf1, hfg⟩ := exists_henselGraph hg₂_0 hg₂_x hg₂_y hg₂_z (e + 2) (by omega)
  have hf0 : f.coeff 0 = 0 := by simpa using hf1 0 (by simp)
  obtain ⟨hQ20, hQ11, hQ02⟩ :=
    graph_surfABC_imp_Q2_eqMod_zero (by omega) hg₂_hom hg₂_z hf0 hfg hABC2
  have hsub : e + 2 - 2 = e := by omega
  rw [hsub] at hQ20 hQ11 hQ02
  have hfe : EqMod e f 0 := by
    intro s hs
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
    by_cases h1 : s 0 + s 1 ≤ 1
    · simpa using hf1 s h1
    · have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
      by_cases ha : 2 ≤ s 0
      · have hq := hQ20 (m2 (s 0 - 2) (s 1)) (by simp [m2_def]; omega)
        rw [coeff_graphQ20, Nat.sub_add_cancel ha] at hq
        simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hq
        rw [hs_eq]
        exact (mul_eq_zero.mp hq).resolve_left
          (choose_two_ne_zero ha (hchar.imp id fun h ↦ by omega))
      · by_cases hb : 2 ≤ s 1
        · have hq := hQ02 (m2 (s 0) (s 1 - 2)) (by simp [m2_def]; omega)
          rw [coeff_graphQ02, Nat.sub_add_cancel hb] at hq
          simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hq
          rw [hs_eq]
          exact (mul_eq_zero.mp hq).resolve_left
            (choose_two_ne_zero hb (hchar.imp id fun h ↦ by omega))
        · have hs0 : s 0 = 1 := by omega
          have hs1 : s 1 = 1 := by omega
          have hq := hQ11 (m2 0 0) (by simp [m2_def])
          rw [coeff_graphQ11] at hq
          rw [hs_eq, hs0, hs1]; simpa using hq
  have hev0 : EqMod e (evalZ 0 g₂) 0 :=
    eqMod_trans (evalZ_congr (eqMod_symm hfe) g₂) (eqMod_mono (by omega) hfg)
  have hdvd_X2 : MvPolynomial.X (2 : Fin 4) ∣ g₂ := X2_dvd_of_evalZ_zero_eqMod hg₂_hom hev0
  obtain ⟨q, hq⟩ := hdvd_X2
  have hqu : IsUnit q := (hg₂_irr.isUnit_or_isUnit hq).resolve_left (not_isUnit_X 2)
  have hg₂_dvd_X2 : g₂ ∣ MvPolynomial.X 2 := by
    obtain ⟨u, rfl⟩ := hqu
    refine ⟨↑u⁻¹, ?_⟩
    rw [hq, mul_assoc, Units.mul_inv, mul_one]
  exact not_dvd_of_hom_lt hg₂_hom (MvPolynomial.isHomogeneous_X K (2 : Fin 4))
    (MvPolynomial.X_ne_zero 2) (by omega) hg₂_dvd_X2

/-! ### 3. Quadratic diagonalization, `xyMat`, and irreducibility of `X₂ X₃ - X₀ X₁` -/

private lemma exists_quad_diag {K : Type*} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) ≠ 0) {a b c : K} (hdisc : b ^ 2 - 4 * a * c ≠ 0) :
    ∃ p q r s : K, p * s - q * r ≠ 0 ∧
      a * p ^ 2 + b * p * r + c * r ^ 2 = 0 ∧
      2 * a * p * q + b * (p * s + q * r) + 2 * c * r * s = 1 ∧
      a * q ^ 2 + b * q * s + c * s ^ 2 = 0 := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by
      intro h; apply hdisc; simp [h]
    refine ⟨b⁻¹, -c * b⁻¹, 0, 1, ?_, ?_, ?_, ?_⟩
    · simp [hb]
    · ring
    · field_simp [hb]; ring
    · field_simp [hb]; ring
  · obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq (b ^ 2 - 4 * a * c) (by norm_num : 0 < 2)
    have hδ0 : δ ≠ 0 := fun h ↦ hdisc (by rw [← hδ, h]; ring)
    let r₁ : K := (-b + δ) / (2 * a)
    let r₂ : K := (-b - δ) / (2 * a)
    refine ⟨-(a / δ ^ 2) * r₁, r₂, -(a / δ ^ 2), 1, ?_, ?_, ?_, ?_⟩
    · dsimp only [r₁, r₂]
      have heq : -(a / δ ^ 2) * ((-b + δ) / (2 * a)) * 1 -
          (-b - δ) / (2 * a) * -(a / δ ^ 2) = -(1 / δ) := by
        field_simp [ha, h2, hδ0]; ring
      rw [heq]
      exact neg_ne_zero.mpr (one_div_ne_zero hδ0)
    · dsimp only [r₁]
      have hsub : δ ^ 2 = b ^ 2 - 4 * a * c := hδ
      field_simp [ha, h2, hδ0]
      linear_combination a * hsub
    · dsimp only [r₁, r₂]
      have hsub : δ ^ 2 = b ^ 2 - 4 * a * c := hδ
      field_simp [ha, h2, hδ0]
      linear_combination -hsub
    · dsimp only [r₂]
      have hsub : δ ^ 2 = b ^ 2 - 4 * a * c := hδ
      field_simp [ha, h2, hδ0]
      linear_combination hsub

private def xyMat {K : Type*} [CommRing K] (p q r s : K) : Matrix (Fin 4) (Fin 4) K :=
  ![![p, q, 0, 0],
    ![r, s, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

private lemma det_xyMat {K : Type*} [CommRing K] (p q r s : K) :
    (xyMat p q r s).det = p * s - q * r := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [xyMat, Fin.succAbove]
  ring

private lemma xyMat_preserves_norm {K : Type*} [Field K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hg0 : MvPolynomial.eval ![0, 0, 0, 1] g = 0)
    (hgx : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g) = 0)
    (hgy : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g) = 0)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    (p q r s : K) :
    let g' := MvPolynomial.linearSubst (xyMat p q r s) g
    MvPolynomial.eval ![0, 0, 0, 1] g' = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g') = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g') = 0 ∧
    MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g') = 1 := by
  let T := xyMat p q r s
  let g' := MvPolynomial.linearSubst T g
  have hTe3 : T.mulVec ![0, 0, 0, 1] = ![0, 0, 0, 1] := by
    funext i; fin_cases i <;> simp [T, xyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hgw : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 3 g) = 0 := by
    have heul := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) (sum_X_mul_pderiv_eq hg_hom)
    simp only [Fin.sum_univ_four, map_add, map_mul, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_three, zero_mul, one_mul, zero_add, hg0, mul_zero] at heul
    exact heul
  have hder : ∀ j : Fin 4, MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g') =
      ∑ i : Fin 4, MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv i g) *
        T.mulVec (Pi.single j 1) i := by
    intro j
    have h1 := coeff_one_lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g'
    have h2 : lineTaylor (RingHom.id K) ![0, 0, 0, 1] (Pi.single j 1) g' =
        lineTaylor (RingHom.id K) ![0, 0, 0, 1] (T.mulVec (Pi.single j 1)) g := by
      dsimp only [g']
      rw [lineTaylor_linearSubst]
      simp only [RingHom.id_apply]
      have hx : (fun i ↦ ∑ k : Fin 4, T i k * (![0, 0, 0, 1] : Fin 4 → K) k) =
          ![0, 0, 0, 1] := by funext i; exact congrFun hTe3 i
      rw [hx]; rfl
    rw [h2, coeff_one_lineTaylor] at h1
    have hlhs : (∑ i : Fin 4, MvPolynomial.eval₂ (RingHom.id K) ![0, 0, 0, 1]
          (MvPolynomial.pderiv i g') * (Pi.single j 1 : Fin 4 → K) i) =
        MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv j g') := by
      rw [Finset.sum_eq_single j]
      · simp [MvPolynomial.eval₂_id]
      · intro i _ hij; simp [Pi.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    simpa [MvPolynomial.eval₂_id] using hlhs.symm.trans h1.symm
  refine ⟨by rw [MvPolynomial.eval_linearSubst, hTe3, hg0], ?_, ?_, ?_⟩
  · rw [hder 0, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, xyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [hder 1, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, xyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [hder 2, Fin.sum_univ_four, hgx, hgy, hgz, hgw]
    simp [T, xyMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

private lemma eqMod_eval₂_of_coeff_zero {K : Type*} [CommRing K] {N : ℕ}
    {v : Fin 2 → MvPolynomial (Fin 2) K} (hv0 : (v 0).coeff 0 = 0) (hv1 : (v 1).coeff 0 = 0)
    {p q : MvPolynomial (Fin 2) K} (hpq : EqMod N p q) :
    EqMod N (MvPolynomial.eval₂ MvPolynomial.C v p) (MvPolynomial.eval₂ MvPolynomial.C v q) := by
  rw [← eqMod_sub_zero_iff] at hpq ⊢
  have hsub : MvPolynomial.eval₂ MvPolynomial.C v p - MvPolynomial.eval₂ MvPolynomial.C v q =
      MvPolynomial.eval₂ MvPolynomial.C v (p - q) :=
    (map_sub (MvPolynomial.eval₂Hom MvPolynomial.C v) p q).symm
  rw [hsub]
  set r := p - q
  have hterm : ∀ u ∈ r.support, EqMod N (MvPolynomial.eval₂ MvPolynomial.C v
      (MvPolynomial.monomial u (r.coeff u))) 0 := fun u hu ↦ by
    have hgt : N < u 0 + u 1 := by
      by_contra hle
      exact MvPolynomial.mem_support_iff.mp hu (by simpa using hpq u (by omega))
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_two]
    by_cases hu0 : u 0 = 0
    · rw [hu0, pow_zero, one_mul]
      have hu1_pos : 1 ≤ u 1 := by omega
      have h1 : EqMod (u 1 - 1) (v 1 ^ u 1) 0 := by
        simpa [Nat.sub_add_cancel hu1_pos] using eqMod_pow_of_coeff_zero hv1 (u 1 - 1)
      have h1' := eqMod_mono (show N ≤ u 1 - 1 by omega) h1
      simpa using eqMod_mul (eqMod_refl N (MvPolynomial.C (r.coeff u))) h1'
    · by_cases hu1 : u 1 = 0
      · rw [hu1, pow_zero, mul_one]
        have hu0_pos : 1 ≤ u 0 := by omega
        have h0 : EqMod (u 0 - 1) (v 0 ^ u 0) 0 := by
          simpa [Nat.sub_add_cancel hu0_pos] using eqMod_pow_of_coeff_zero hv0 (u 0 - 1)
        have h0' := eqMod_mono (show N ≤ u 0 - 1 by omega) h0
        simpa using eqMod_mul (eqMod_refl N (MvPolynomial.C (r.coeff u))) h0'
      · have hu0_pos : 1 ≤ u 0 := by omega
        have hu1_pos : 1 ≤ u 1 := by omega
        have h0 : EqMod (u 0 - 1) (v 0 ^ u 0) 0 := by
          simpa [Nat.sub_add_cancel hu0_pos] using eqMod_pow_of_coeff_zero hv0 (u 0 - 1)
        have h1 : EqMod (u 1 - 1) (v 1 ^ u 1) 0 := by
          simpa [Nat.sub_add_cancel hu1_pos] using eqMod_pow_of_coeff_zero hv1 (u 1 - 1)
        have hprod := eqMod_mul_of_low h0 h1
        have hle : N ≤ (u 0 - 1) + (u 1 - 1) + 1 := by omega
        have hprod' := eqMod_mono hle hprod
        simpa using eqMod_mul (eqMod_refl N (MvPolynomial.C (r.coeff u))) hprod'
  conv_lhs => rw [r.as_sum]
  rw [MvPolynomial.eval₂_sum]
  intro s hs
  rw [MvPolynomial.coeff_sum]
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  exact Finset.sum_eq_zero fun u hu ↦ by simpa using hterm u hu s hs

private lemma evalZ_xyMat {K : Type*} [CommRing K] (p q r s : K)
    (f : MvPolynomial (Fin 2) K) (g : MvPolynomial (Fin 4) K) :
    let v : Fin 2 → MvPolynomial (Fin 2) K :=
      ![MvPolynomial.C p * MvPolynomial.X 0 + MvPolynomial.C q * MvPolynomial.X 1,
        MvPolynomial.C r * MvPolynomial.X 0 + MvPolynomial.C s * MvPolynomial.X 1]
    evalZ (MvPolynomial.eval₂ MvPolynomial.C v f) (MvPolynomial.linearSubst (xyMat p q r s) g) =
      MvPolynomial.eval₂ MvPolynomial.C v (evalZ f g) := by
  intro v
  let φ : MvPolynomial (Fin 2) K →+* MvPolynomial (Fin 2) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C v
  have hlhs : (evalZ (φ f)).comp (MvPolynomial.linearSubst (xyMat p q r s)).toRingHom =
      φ.comp (evalZ f) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [evalZ_def, φ]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [MvPolynomial.linearSubst_X]
      fin_cases i <;>
        simp [xyMat, evalZ_def, φ, v, Fin.sum_univ_four, map_add, map_mul]
  exact RingHom.congr_fun hlhs g

private lemma irreducible_quadric_xy_zw {K : Type*} [Field K] :
    Irreducible (MvPolynomial.X 2 * MvPolynomial.X 3 -
      MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 4) K) := by
  let q : MvPolynomial (Fin 4) K :=
    MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1
  let e : MvPolynomial (Fin 4) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
    MvPolynomial.finSuccEquiv K 3
  have hq_e : e q = Polynomial.C (-MvPolynomial.X (0 : Fin 3)) * Polynomial.X +
      Polynomial.C (MvPolynomial.X 1 * MvPolynomial.X 2) := by
    have h0 : e (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
    have h1 : e (MvPolynomial.X 1) = Polynomial.C (MvPolynomial.X 0) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 0)
    have h2 : e (MvPolynomial.X 2) = Polynomial.C (MvPolynomial.X 1) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 1)
    have h3 : e (MvPolynomial.X 3) = Polynomial.C (MvPolynomial.X 2) :=
      MvPolynomial.finSuccEquiv_X_succ (j := 2)
    simp only [q, map_sub, map_mul, h0, h1, h2, h3, map_neg]
    ring
  have hdeg : (e q).natDegree = 1 := by
    rw [hq_e]
    have hX0 : (-MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) K) ≠ 0 :=
      neg_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
    rw [add_comm, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · rw [Polynomial.natDegree_C_mul_X _ hX0]
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hX0]; omega
  have hne : e q ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hconst_unit : ∀ r : MvPolynomial (Fin 3) K,
      Polynomial.C r ∣ e q → IsUnit r := by
    intro r ⟨Q, hQ⟩
    have hcoeff1 := congrArg (fun P ↦ P.coeff 1) hQ
    have hcoeff0 := congrArg (fun P ↦ P.coeff 0) hQ
    rw [hq_e] at hcoeff1 hcoeff0
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, Polynomial.coeff_C_succ, mul_one,
      mul_zero, add_zero, zero_add] at hcoeff1 hcoeff0
    have hX0_eq : MvPolynomial.X (0 : Fin 3) = r * (-Q.coeff 1) := by
      rw [mul_neg, ← hcoeff1, neg_neg]
    have hX12_eq : MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2 = r * Q.coeff 0 := hcoeff0
    let π : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
      MvPolynomial.eval₂Hom MvPolynomial.C ![0, MvPolynomial.X 1, MvPolynomial.X 2]
    have hπr_ne : π r ≠ 0 := by
      intro h0
      have h1 := congrArg π hX12_eq
      rw [map_mul, map_mul, h0, zero_mul] at h1
      have h2 := congrArg (MvPolynomial.eval ![0, 1, 1]) h1
      simp [π] at h2
    have hπs0 : π (-Q.coeff 1) = 0 := by
      have h1 := congrArg π hX0_eq
      rw [map_mul] at h1
      have hπ0 : π (MvPolynomial.X 0) = 0 := by simp [π]
      rw [hπ0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hπr_ne
    set s := -Q.coeff 1
    have hs_ge1 : ∀ u ∈ s.support, 1 ≤ u 0 := by
      intro u hu
      by_contra hlt
      have hu0 : u 0 = 0 := by omega
      have hcoeff := congrArg (fun P ↦ P.coeff u) hπs0
      rw [AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
      have hcalc : (π s).coeff u = s.coeff u := by
        conv_lhs => rw [s.as_sum]
        rw [map_sum, MvPolynomial.coeff_sum]
        have ht : ∀ v ∈ s.support,
            (π (MvPolynomial.monomial v (s.coeff v))).coeff u =
              if v = u then s.coeff u else 0 := fun v _ ↦ by
          dsimp only [π]
          rw [MvPolynomial.eval₂Hom_monomial,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
          by_cases hv0 : v 0 = 0
          · rw [hv0, pow_zero, one_mul]
            have hm : MvPolynomial.C (s.coeff v) *
                (MvPolynomial.X (1 : Fin 3) ^ v 1 * MvPolynomial.X 2 ^ v 2) =
                MvPolynomial.monomial v (s.coeff v) := by
              rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]
              refine congrArg (fun m ↦ MvPolynomial.monomial m (s.coeff v)) ?_
              ext i; match i with | 0 => simp [hv0] | 1 => simp | 2 => simp
            rw [hm, MvPolynomial.coeff_monomial]
            by_cases heq : v = u
            · subst heq; simp
            · simp [heq, Ne.symm heq]
          · rw [zero_pow hv0, zero_mul, zero_mul, mul_zero]
            have hne' : v ≠ u := fun h ↦ hv0 (h ▸ hu0)
            simp [hne']
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']
        simp [hu]
      rw [hcalc] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hu hcoeff
    have hX0_dvd_s : MvPolynomial.X (0 : Fin 3) ∣ s := by
      refine ⟨∑ u ∈ s.support, MvPolynomial.monomial (u - Finsupp.single 0 1) (s.coeff u), ?_⟩
      rw [Finset.mul_sum]
      conv_lhs => rw [s.as_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun m ↦ MvPolynomial.monomial m (s.coeff u)) ?_
      ext i; have := hs_ge1 u hu
      match i with
      | 0 => simp; omega
      | 1 => simp
      | 2 => simp
    obtain ⟨s', hs'⟩ := hX0_dvd_s
    have hmul : MvPolynomial.X (0 : Fin 3) * (r * s') = MvPolynomial.X 0 * 1 := by
      rw [mul_one]; calc MvPolynomial.X 0 * (r * s') = r * (MvPolynomial.X 0 * s') := by ring
        _ = MvPolynomial.X 0 := by rw [← hs', ← hX0_eq]
    have hrs1 : r * s' = 1 := mul_left_cancel₀ (MvPolynomial.X_ne_zero 0) hmul
    exact isUnit_iff_exists_inv.mpr ⟨s', hrs1⟩
  have hirr_e : Irreducible (e q) := by
    refine ⟨?_, ?_⟩
    · intro hu
      have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro P Q hPQ
      have hP0 : P ≠ 0 := fun h ↦ hne (by rw [hPQ, h, zero_mul])
      have hQ0 : Q ≠ 0 := fun h ↦ hne (by rw [hPQ, h, mul_zero])
      have hsum : P.natDegree + Q.natDegree = 1 := by
        rw [← Polynomial.natDegree_mul hP0 hQ0, ← hPQ, hdeg]
      have h01 : P.natDegree = 0 ∨ Q.natDegree = 0 := by omega
      rcases h01 with hP | hQ
      · left
        rw [Polynomial.eq_C_of_natDegree_eq_zero hP] at hPQ ⊢
        exact (hconst_unit (P.coeff 0) ⟨Q, hPQ⟩).map Polynomial.C
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hQ] at hPQ ⊢
        exact (hconst_unit (Q.coeff 0) ⟨P, by rw [hPQ, mul_comm]⟩).map Polynomial.C
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp hirr_e

/-! ### 4. Case B: Pick–Berwald / Salmon–Cayley non-vanishing of `surfMinor0`–`surfMinor3` -/

private lemma m2_ne {a b c d : ℕ} (h : a ≠ c ∨ b ≠ d) : m2 a b ≠ m2 c d := by
  intro heq
  rcases h with ha | hb
  · apply ha; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq; simpa [m2_def] using this
  · apply hb; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq; simpa [m2_def] using this

private lemma coeff_X0_mul_X1 {K : Type*} [CommRing K] (a b : ℕ) :
    ((MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K)).coeff (m2 a b) =
      if a = 1 ∧ b = 1 then 1 else 0 := by
  have hmon : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) =
      MvPolynomial.monomial (m2 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]; rfl
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : m2 1 1 = m2 a b ↔ a = 1 ∧ b = 1 := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp [m2_def] at h0 h1; exact ⟨h0.symm, h1.symm⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases hab : a = 1 ∧ b = 1
  · simp [hab, hiff.mpr hab]
  · simp [hab, show m2 a b ≠ m2 1 1 from fun h ↦ hab (hiff.mp h.symm)]

private lemma graphQ30_Q03_eqMod_zero_of_xy {K : Type*} [Field K] {e N M : ℕ}
    (hMN : M + 3 ≤ N)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {f : MvPolynomial (Fin 2) K}
    (hfg : EqMod N (evalZ f g) 0)
    (hM : g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧ g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g)
    (hxy : EqMod (M + 2) f (MvPolynomial.X 0 * MvPolynomial.X 1)) :
    EqMod M (graphQ30 f) 0 ∧ EqMod M (graphQ03 f) 0 := by
  have hf0 : f.coeff 0 = 0 := by
    have h := hxy 0 (by simp)
    have h00 : (0 : Fin 2 →₀ ℕ) = m2 0 0 := by ext i; fin_cases i <;> simp [m2_def]
    rw [h00]; rw [h00, coeff_X0_mul_X1] at h; simpa using h
  have hmin := graph_surfMinors_imp_eqMod_zero (by omega) hg_hom hgz hf0 hfg hM
  have hQ20 : EqMod M (graphQ20 f) 0 := by
    intro s hs
    have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
    rw [hs_eq, coeff_graphQ20, hxy (m2 (s 0 + 2) (s 1)) (by simp [m2_def]; omega), coeff_X0_mul_X1]
    simp
  have hQ02 : EqMod M (graphQ02 f) 0 := by
    intro s hs
    have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
    rw [hs_eq, coeff_graphQ02, hxy (m2 (s 0) (s 1 + 2)) (by simp [m2_def]; omega), coeff_X0_mul_X1]
    simp
  have hQ11 : EqMod M (graphQ11 f) 1 := by
    intro s hs
    have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
    rw [hs_eq, coeff_graphQ11, hxy (m2 (s 0 + 1) (s 1 + 1)) (by simp [m2_def]; omega),
      coeff_X0_mul_X1]
    by_cases hs0 : s 0 = 0 ∧ s 1 = 0
    · have h0 : m2 (s 0) (s 1) = 0 := by ext i; fin_cases i <;> simp [m2_def, hs0.1, hs0.2]
      rw [h0, MvPolynomial.coeff_one]
      simp [hs0.1, hs0.2]
    · have hne : m2 (s 0) (s 1) ≠ 0 := by
        intro h; apply hs0
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        exact ⟨by simpa [m2_def] using h0, by simpa [m2_def] using h1⟩
      have hnot11 : ¬ (s 0 + 1 = 1 ∧ s 1 + 1 = 1) := fun h ↦ hs0 ⟨by omega, by omega⟩
      simp only [hnot11, ↓reduceIte, mul_zero, MvPolynomial.coeff_one, hne]
  have hB2_AC : EqMod M (graphQ11 f ^ 2 - graphQ20 f * graphQ02 f) 1 := by
    have h1 := eqMod_pow hQ11 2
    have h2 := eqMod_mul hQ20 hQ02
    simpa using eqMod_sub h1 h2
  constructor
  · have hm3 := eqMod_mono (show M ≤ N - 3 by omega) hmin.2.2.2
    have h3 : EqMod M (minor3 (graphQ20 f) (graphQ11 f) (graphQ02 f)
        (graphQ30 f) (graphQ21 f) (graphQ12 f)) (graphQ30 f) := by
      rw [minor3_def]
      have t1 : EqMod M (graphQ20 f ^ 2 * graphQ12 f) 0 := by
        simpa using eqMod_mul (eqMod_pow hQ20 2) (eqMod_refl M (graphQ12 f))
      have t2 : EqMod M (graphQ20 f * graphQ11 f * graphQ21 f) 0 := by
        simpa using eqMod_mul (eqMod_mul hQ20 hQ11) (eqMod_refl M (graphQ21 f))
      have t3 : EqMod M ((graphQ11 f ^ 2 - graphQ20 f * graphQ02 f) * graphQ30 f) (graphQ30 f) := by
        simpa using eqMod_mul hB2_AC (eqMod_refl M (graphQ30 f))
      simpa using eqMod_add (eqMod_sub t1 t2) t3
    exact eqMod_trans (eqMod_symm h3) hm3
  · have hm0 := eqMod_mono (show M ≤ N - 3 by omega) hmin.1
    have h0 : EqMod M (minor0 (graphQ20 f) (graphQ11 f) (graphQ02 f)
        (graphQ21 f) (graphQ12 f) (graphQ03 f)) (graphQ03 f) := by
      rw [minor0_def]
      have t1 : EqMod M ((graphQ11 f ^ 2 - graphQ20 f * graphQ02 f) * graphQ03 f) (graphQ03 f) := by
        simpa using eqMod_mul hB2_AC (eqMod_refl M (graphQ03 f))
      have t2 : EqMod M (graphQ11 f * graphQ02 f * graphQ12 f) 0 := by
        simpa using eqMod_mul (eqMod_mul hQ11 hQ02) (eqMod_refl M (graphQ12 f))
      have t3 : EqMod M (graphQ02 f ^ 2 * graphQ21 f) 0 := by
        simpa using eqMod_mul (eqMod_pow hQ02 2) (eqMod_refl M (graphQ21 f))
      simpa using eqMod_add (eqMod_sub t1 t2) t3
    exact eqMod_trans (eqMod_symm h0) hm0

private lemma minors_of_linearSubst {K : Type*} [Field K] [IsAlgClosed K] {e : ℕ} (he : 2 ≤ e)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hgz : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g) = 1)
    {T : Matrix (Fin 4) (Fin 4) K} (hT : IsUnit T.det)
    (hM : g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧ g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g) :
    let g' := MvPolynomial.linearSubst T g
    g'.IsHomogeneous e ∧ Irreducible g' ∧
      (g' ∣ surfMinor0 g' ∧ g' ∣ surfMinor1 g' ∧ g' ∣ surfMinor2 g' ∧ g' ∣ surfMinor3 g') :=
  ⟨hg_hom.linearSubst T, linearSubst_irreducible hT hg_irr,
    dvd_surfMinors_linearSubst he hg_hom hg_irr
      (fun h ↦ one_ne_zero (by rw [← hgz, h, map_zero])) hT hM⟩

private lemma eqMod_X0_mul_X1_low {K : Type*} [CommRing K] :
    EqMod 1 (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 : MvPolynomial (Fin 2) K) 0 := by
  intro s hs
  have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
  rw [hs_eq, coeff_X0_mul_X1]
  simp [show ¬ (s 0 = 1 ∧ s 1 = 1) by omega]

private lemma eqMod_cubic_xy_low {K : Type*} [CommRing K] (c : K) (i j : ℕ) (hij : i + j = 3) :
    EqMod 2 (MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j) 0 := by
  have hmon : MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ i * MvPolynomial.X 1 ^ j =
      MvPolynomial.monomial (m2 i j) c := by
    rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
  rw [hmon]
  intro s hs
  rw [MvPolynomial.coeff_monomial]
  have hne : m2 i j ≠ s := by
    intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp [m2_def] at h0 h1; omega
  simp [hne.symm]

private lemma evalZ_xy_eq_zero_of_eqMod {K : Type*} [CommRing K] {e : ℕ}
    {g : MvPolynomial (Fin 4) K} (hg : g.IsHomogeneous e)
    (h0 : EqMod (2 * e) (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g) 0) :
    evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g = 0 := by
  apply MvPolynomial.ext
  intro s
  simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
  by_cases hs : s 0 + s 1 ≤ 2 * e
  · simpa using h0 s hs
  · conv_lhs => rw [g.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hdeg := deg_fin4_of_hom hg hu
    rw [evalZ_def, MvPolynomial.eval₂Hom_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_three, one_pow, mul_one]
    have hmon : MvPolynomial.C (g.coeff u) *
        (MvPolynomial.X (0 : Fin 2) ^ u 0 * MvPolynomial.X 1 ^ u 1 *
          (MvPolynomial.X 0 * MvPolynomial.X 1) ^ u 2) =
        MvPolynomial.monomial (m2 (u 0 + u 2) (u 1 + u 2)) (g.coeff u) := by
      have hpow : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K) ^ u 0 *
          MvPolynomial.X 1 ^ u 1 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ u 2 =
          MvPolynomial.X 0 ^ (u 0 + u 2) * MvPolynomial.X 1 ^ (u 1 + u 2) := by
        rw [mul_pow, pow_add, pow_add]; ring
      rw [hpow, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
    rw [hmon, MvPolynomial.coeff_monomial]
    have hne : m2 (u 0 + u 2) (u 1 + u 2) ≠ s := by
      intro h
      have h0' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
      simp [m2_def] at h0' h1'; omega
    simp [hne.symm]

/-- **Case B (Pick–Berwald / Salmon–Cayley non-vanishing)**: on an irreducible homogeneous surface
`V(g)` of degree `e ≥ 3` (with `p = 0 ∨ 10 * e < p`, `∂₂ g ≠ 0`, and `¬ g ∣ surfDisc g`), `g`
cannot simultaneously divide all four cubic–quadratic minors `surfMinor0 g`–`surfMinor3 g`. -/
public theorem not_dvd_surfMinors_of_irreducible {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 3 ≤ e) (hchar : p = 0 ∨ 10 * e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (hp2 : MvPolynomial.pderiv 2 g ≠ 0) (hndisc : ¬ g ∣ surfDisc g)
    (hM : g ∣ surfMinor0 g ∧ g ∣ surfMinor1 g ∧ g ∣ surfMinor2 g ∧ g ∣ surfMinor3 g) : False := by
  have he2 : 2 ≤ e := by omega
  have h2K : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (K := K) (a := 2) (by omega) (hchar.imp id fun h ↦ by omega)
  have hprime : Prime g := UniqueFactorizationMonoid.irreducible_iff_prime.mp hg_irr
  have hndvd_X3 : ¬ g ∣ MvPolynomial.X 3 :=
    not_dvd_of_hom_lt hg_hom (MvPolynomial.isHomogeneous_X K (3 : Fin 4))
      (MvPolynomial.X_ne_zero 3) (by omega)
  have hndvd_p2 : ¬ g ∣ MvPolynomial.pderiv 2 g :=
    not_dvd_of_hom_lt hg_hom (isHomogeneous_pderiv_of_hom hg_hom 2) hp2 (by omega)
  have hndvd_prod : ¬ g ∣ MvPolynomial.X 3 * MvPolynomial.pderiv 2 g * surfDisc g := fun hd ↦ by
    rcases hprime.dvd_or_dvd hd with hd1 | hd2
    · exact (hprime.dvd_or_dvd hd1).elim hndvd_X3 hndvd_p2
    · exact hndisc hd2
  obtain ⟨p₀, hp₀_g, hp₀_ne⟩ := exists_zero_and_ne_zero (by omega) hg_hom hg_irr hndvd_prod
  rw [map_mul, map_mul, MvPolynomial.eval_X] at hp₀_ne
  have hp₀3 : p₀ 3 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp₀_ne)
  set lam : K := MvPolynomial.eval p₀ (MvPolynomial.pderiv 2 g)
  have hlam : lam ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp₀_ne)
  have hdisc0 : MvPolynomial.eval p₀ (surfDisc g) ≠ 0 := right_ne_zero_of_mul hp₀_ne
  -- Step 1: Normalize at `p₀` and rescale so `∂₂ g₂(e₃) = 1`.
  let T₁ := normMat g p₀
  have hT₁ : IsUnit T₁.det := by
    rw [isUnit_iff_ne_zero, det_normMat]; exact mul_ne_zero (pow_ne_zero 2 hlam) hp₀3
  let g₁ := MvPolynomial.linearSubst T₁ g
  let g₂ := MvPolynomial.C lam⁻¹ * g₁
  have hg₁_hom : g₁.IsHomogeneous e := hg_hom.linearSubst T₁
  have hg₂_hom : g₂.IsHomogeneous e := by
    simpa [g₂] using (MvPolynomial.isHomogeneous_C (Fin 4) lam⁻¹).mul hg₁_hom
  have hCu : IsUnit (MvPolynomial.C lam⁻¹ : MvPolynomial (Fin 4) K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero hlam)).map MvPolynomial.C
  have hg₂_irr : Irreducible g₂ := (associated_unit_mul_left g₁ _ hCu).symm.irreducible
    (linearSubst_irreducible hT₁ hg_irr)
  obtain ⟨h1_0, h1_x, h1_y, h1_z, h1_disc⟩ := normMat_props hg_hom p₀ hp₀_g
  have hpderiv_C : ∀ j : Fin 4, MvPolynomial.pderiv j g₂ =
      MvPolynomial.C lam⁻¹ * MvPolynomial.pderiv j g₁ := fun j ↦ by
    simp [g₂, Derivation.leibniz]
  have hg₂_0 : MvPolynomial.eval ![0, 0, 0, 1] g₂ = 0 := by simp [g₂, g₁, T₁, h1_0]
  have hg₂_x : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 0 g₂) = 0 := by
    simp [hpderiv_C, g₁, T₁, h1_x]
  have hg₂_y : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 1 g₂) = 0 := by
    simp [hpderiv_C, g₁, T₁, h1_y]
  have hg₂_z : MvPolynomial.eval ![0, 0, 0, 1] (MvPolynomial.pderiv 2 g₂) = 1 := by
    simp only [hpderiv_C, map_mul, MvPolynomial.eval_C, g₁, T₁, h1_z]
    exact inv_mul_cancel₀ hlam
  have hdisc2 : MvPolynomial.eval ![0, 0, 0, 1] (surfDisc g₂) ≠ 0 := by
    rw [surfDisc_C_mul, map_mul, MvPolynomial.eval_C, h1_disc]
    exact mul_ne_zero (pow_ne_zero 6 (inv_ne_zero hlam)) (mul_ne_zero (pow_ne_zero 4 hlam) hdisc0)
  have hM1 := dvd_surfMinors_linearSubst he2 hg_hom hg_irr hp2 hT₁ hM
  have hM2 : g₂ ∣ surfMinor0 g₂ ∧ g₂ ∣ surfMinor1 g₂ ∧ g₂ ∣ surfMinor2 g₂ ∧ g₂ ∣ surfMinor3 g₂ := by
    have hassoc : Associated g₂ g₁ := associated_unit_mul_left g₁ _ hCu
    obtain ⟨hm0, hm1, hm2, hm3⟩ := surfMinors_C_mul lam⁻¹ g₁
    exact ⟨by rw [hm0]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hM1.1) _,
      by rw [hm1]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hM1.2.1) _,
      by rw [hm2]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hM1.2.2.1) _,
      by rw [hm3]; exact dvd_mul_of_dvd_right (hassoc.dvd_iff_dvd_left.mpr hM1.2.2.2) _⟩
  -- Step 2: Diagonalize the quadratic part of the formal graph of `g₂` to `X₀ * X₁`.
  let N := 2 * e + 4
  obtain ⟨f₂, hf₂1, hfg₂⟩ := exists_henselGraph hg₂_0 hg₂_x hg₂_y hg₂_z N (by omega)
  have hf₂0 : f₂.coeff 0 = 0 := by simpa using hf₂1 0 (by simp)
  set a := f₂.coeff (m2 2 0)
  set b := f₂.coeff (m2 1 1)
  set c := f₂.coeff (m2 0 2)
  have hdisc_abc : b ^ 2 - 4 * a * c ≠ 0 := by
    obtain ⟨hA, hB, hC⟩ := (graph_surfP2_surfP3_eqMod hg₂_hom hg₂_z hf₂0 hfg₂).1 (by omega)
    have hlam0 : (evalZ f₂ (MvPolynomial.pderiv 2 g₂)).coeff 0 = 1 := by
      rw [coeff_zero_evalZ hf₂0, hg₂_z]
    have hvalA : MvPolynomial.eval ![0, 0, 0, 1] (surfA g₂) = -a := by
      have h0 := hA 0 (by simp)
      rw [coeff_zero_evalZ hf₂0] at h0
      rw [h0, coeff_zero_eq_eval_zero, map_mul, map_neg, map_pow, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero, hlam0, one_pow, show (0 : Fin 2 →₀ ℕ) = m2 0 0 by
          ext i; fin_cases i <;> simp [m2_def], coeff_graphQ20]
      simp [a]
    have hvalB : MvPolynomial.eval ![0, 0, 0, 1] (surfB g₂) = -b := by
      have h0 := hB 0 (by simp)
      rw [coeff_zero_evalZ hf₂0] at h0
      rw [h0, coeff_zero_eq_eval_zero, map_mul, map_neg, map_pow, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero, hlam0, one_pow, show (0 : Fin 2 →₀ ℕ) = m2 0 0 by
          ext i; fin_cases i <;> simp [m2_def], coeff_graphQ11]
      simp [b]
    have hvalC : MvPolynomial.eval ![0, 0, 0, 1] (surfC g₂) = -c := by
      have h0 := hC 0 (by simp)
      rw [coeff_zero_evalZ hf₂0] at h0
      rw [h0, coeff_zero_eq_eval_zero, map_mul, map_neg, map_pow, ← coeff_zero_eq_eval_zero,
        ← coeff_zero_eq_eval_zero, hlam0, one_pow, show (0 : Fin 2 →₀ ℕ) = m2 0 0 by
          ext i; fin_cases i <;> simp [m2_def], coeff_graphQ02]
      simp [c]
    have heq : MvPolynomial.eval ![0, 0, 0, 1] (surfDisc g₂) = b ^ 2 - 4 * a * c := by
      simp only [surfDisc_def, quadDisc_def, map_sub, map_pow, map_mul, map_ofNat,
        hvalA, hvalB, hvalC]
      ring
    rwa [← heq]
  obtain ⟨p', q', r', s', hdet3, hq20, hq11, hq02⟩ := exists_quad_diag h2K hdisc_abc
  let T₃ := xyMat p' q' r' s'
  have hT₃ : IsUnit T₃.det := by rw [isUnit_iff_ne_zero, det_xyMat]; exact hdet3
  let g₃ := MvPolynomial.linearSubst T₃ g₂
  obtain ⟨hg₃_0, hg₃_x, hg₃_y, hg₃_z⟩ := xyMat_preserves_norm hg₂_hom hg₂_0 hg₂_x hg₂_y hg₂_z
    p' q' r' s'
  obtain ⟨hg₃_hom, hg₃_irr, hM3⟩ := minors_of_linearSubst he2 hg₂_hom hg₂_irr hg₂_z hT₃ hM2
  let v₃ : Fin 2 → MvPolynomial (Fin 2) K :=
    ![MvPolynomial.C p' * MvPolynomial.X 0 + MvPolynomial.C q' * MvPolynomial.X 1,
      MvPolynomial.C r' * MvPolynomial.X 0 + MvPolynomial.C s' * MvPolynomial.X 1]
  have hv₃0 : (v₃ 0).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [v₃]
  have hv₃1 : (v₃ 1).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero]; simp [v₃]
  let f₃ := MvPolynomial.eval₂ MvPolynomial.C v₃ f₂
  have hf₃_eq2 : EqMod 2 f₂ (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c * MvPolynomial.X 1 ^ 2) := by
    intro s hs
    by_cases h1 : s 0 + s 1 ≤ 1
    · rw [hf₂1 s h1]
      have h0 : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 +
          MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c * MvPolynomial.X 1 ^ 2).coeff s = 0 := by
        have hm20 : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 =
            MvPolynomial.monomial (m2 2 0) a := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
          refine congrArg (fun m ↦ MvPolynomial.monomial m a) ?_
          ext i; fin_cases i <;> simp [m2_def]
        have hm11 : MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 =
            MvPolynomial.monomial (m2 1 1) b := by
          rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
            mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
        have hm02 : MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 =
            MvPolynomial.monomial (m2 0 2) c := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
          refine congrArg (fun m ↦ MvPolynomial.monomial m c) ?_
          ext i; fin_cases i <;> simp [m2_def]
        rw [hm20, hm11, hm02, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          add_apply, add_apply, MvPolynomial.coeff_monomial,
          MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hn1 : m2 2 0 ≠ s := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp [m2_def] at this; omega
        have hn2 : m2 1 1 ≠ s := fun h ↦ by
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m2_def] at h0 h1'; omega
        have hn3 : m2 0 2 ≠ s := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m2_def] at this; omega
        simp [hn1.symm, hn2.symm, hn3.symm]
      rw [h0]; simp
    · have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
      have hm20 : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) ^ 2 =
          MvPolynomial.monomial (m2 2 0) a := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        refine congrArg (fun m ↦ MvPolynomial.monomial m a) ?_
        ext i; fin_cases i <;> simp [m2_def]
      have hm11 : MvPolynomial.C b * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 =
          MvPolynomial.monomial (m2 1 1) b := by
        rw [mul_assoc, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
      have hm02 : MvPolynomial.C c * MvPolynomial.X (1 : Fin 2) ^ 2 =
          MvPolynomial.monomial (m2 0 2) c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
        refine congrArg (fun m ↦ MvPolynomial.monomial m c) ?_
        ext i; fin_cases i <;> simp [m2_def]
      rw [hm20, hm11, hm02, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        add_apply, add_apply, MvPolynomial.coeff_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      have hcases : (s 0 = 2 ∧ s 1 = 0) ∨ (s 0 = 1 ∧ s 1 = 1) ∨ (s 0 = 0 ∧ s 1 = 2) := by omega
      rcases hcases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have hs' : s = m2 2 0 := by rw [hs_eq, h0, h1']
        rw [hs']
        simp [a, m2_ne (Or.inl (by omega) : 2 ≠ 1 ∨ 0 ≠ 1),
          m2_ne (Or.inl (by omega) : 2 ≠ 0 ∨ 0 ≠ 2)]
      · have hs' : s = m2 1 1 := by rw [hs_eq, h0, h1']
        rw [hs']
        simp [b, m2_ne (Or.inl (by omega) : 1 ≠ 2 ∨ 1 ≠ 0),
          m2_ne (Or.inl (by omega) : 1 ≠ 0 ∨ 1 ≠ 2)]
      · have hs' : s = m2 0 2 := by rw [hs_eq, h0, h1']
        rw [hs']
        simp [c, m2_ne (Or.inl (by omega) : 0 ≠ 2 ∨ 2 ≠ 0),
          m2_ne (Or.inl (by omega) : 0 ≠ 1 ∨ 2 ≠ 1)]
  have hf₃_xy2 : EqMod 2 f₃ (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    have hev := eqMod_eval₂_of_coeff_zero hv₃0 hv₃1 hf₃_eq2
    have hdiag : MvPolynomial.eval₂ MvPolynomial.C v₃
        (MvPolynomial.C a * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C b * MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c * MvPolynomial.X 1 ^ 2) =
        MvPolynomial.X 0 * MvPolynomial.X 1 := by
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, v₃, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hcalc : MvPolynomial.C a * (MvPolynomial.C p' * MvPolynomial.X (0 : Fin 2) +
              MvPolynomial.C q' * MvPolynomial.X 1) ^ 2 +
            MvPolynomial.C b * (MvPolynomial.C p' * MvPolynomial.X 0 +
              MvPolynomial.C q' * MvPolynomial.X 1) *
            (MvPolynomial.C r' * MvPolynomial.X 0 + MvPolynomial.C s' * MvPolynomial.X 1) +
            MvPolynomial.C c * (MvPolynomial.C r' * MvPolynomial.X 0 +
              MvPolynomial.C s' * MvPolynomial.X 1) ^ 2 =
          MvPolynomial.C (a * p' ^ 2 + b * p' * r' + c * r' ^ 2) * MvPolynomial.X 0 ^ 2 +
          MvPolynomial.C (2 * a * p' * q' + b * (p' * s' + q' * r') + 2 * c * r' * s') *
            MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C (a * q' ^ 2 + b * q' * s' + c * s' ^ 2) * MvPolynomial.X 1 ^ 2 := by
        simp only [map_add, map_mul, map_pow, map_ofNat]; ring
      rw [hcalc, hq20, hq11, hq02]; simp
    rwa [hdiag] at hev
  have hfg₃ : EqMod N (evalZ f₃ g₃) 0 := by
    rw [show evalZ f₃ g₃ = MvPolynomial.eval₂ MvPolynomial.C v₃ (evalZ f₂ g₂) from
      evalZ_xyMat p' q' r' s' f₂ g₂]
    simpa using eqMod_eval₂_of_coeff_zero hv₃0 hv₃1 hfg₂
  -- Step 3: Cubic terms `(3,0)` and `(0,3)` vanish; Shear 1 kills `(2,1)` and `(1,2)`.
  obtain ⟨hQ30_3, hQ03_3⟩ := graphQ30_Q03_eqMod_zero_of_xy (M := 0) (by omega)
    hg₃_hom hg₃_z hfg₃ hM3 hf₃_xy2
  have hf₃_30 : f₃.coeff (m2 3 0) = 0 := by
    have h := hQ30_3 (m2 0 0) (by simp [m2_def])
    rw [coeff_graphQ30] at h; simpa using h
  have hf₃_03 : f₃.coeff (m2 0 3) = 0 := by
    have h := hQ03_3 (m2 0 0) (by simp [m2_def])
    rw [coeff_graphQ03] at h; simpa using h
  set c21 := f₃.coeff (m2 2 1)
  set c12 := f₃.coeff (m2 1 2)
  have hf₃_eq3 : EqMod 3 f₃ (MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
    intro s hs
    have hm21 : MvPolynomial.C c21 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 =
        MvPolynomial.monomial (m2 2 1) c21 := by
      rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
    have hm12 : MvPolynomial.C c12 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.monomial (m2 1 2) c12 := by
      rw [mul_assoc, MvPolynomial.X, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
    rw [hm21, hm12, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      add_apply, add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h2 : s 0 + s 1 ≤ 2
    · have hn1 : m2 2 1 ≠ s := fun h ↦ by
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m2_def] at h0 h1'; omega
      have hn2 : m2 1 2 ≠ s := fun h ↦ by
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m2_def] at h0 h1'; omega
      simp [hn1.symm, hn2.symm, hf₃_xy2 s h2]
    · have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
      have hxy0 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) K).coeff s = 0 := by
        rw [hs_eq, coeff_X0_mul_X1]; simp [show ¬ (s 0 = 1 ∧ s 1 = 1) by omega]
      rw [hxy0, zero_add]
      have hcases : (s 0 = 3 ∧ s 1 = 0) ∨ (s 0 = 2 ∧ s 1 = 1) ∨
          (s 0 = 1 ∧ s 1 = 2) ∨ (s 0 = 0 ∧ s 1 = 3) := by omega
      rcases hcases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · have hs' : s = m2 3 0 := by rw [hs_eq, h0, h1']
        rw [hs', hf₃_30]
        simp [m2_ne (Or.inl (by omega) : 3 ≠ 2 ∨ 0 ≠ 1), m2_ne (Or.inl (by omega) : 3 ≠ 1 ∨ 0 ≠ 2)]
      · have hs' : s = m2 2 1 := by rw [hs_eq, h0, h1']
        rw [hs']; simp [c21, m2_ne (Or.inl (by omega) : 2 ≠ 1 ∨ 1 ≠ 2)]
      · have hs' : s = m2 1 2 := by rw [hs_eq, h0, h1']
        rw [hs']; simp [c12, m2_ne (Or.inl (by omega) : 1 ≠ 2 ∨ 2 ≠ 1)]
      · have hs' : s = m2 0 3 := by rw [hs_eq, h0, h1']
        rw [hs', hf₃_03]
        simp [m2_ne (Or.inl (by omega) : 0 ≠ 2 ∨ 3 ≠ 1), m2_ne (Or.inl (by omega) : 0 ≠ 1 ∨ 3 ≠ 2)]
  let T₄ := shearMat c21 c12 0
  have hT₄ : IsUnit T₄.det := by rw [det_shearMat]; exact isUnit_one
  let g₄ := MvPolynomial.linearSubst T₄ g₃
  obtain ⟨hg₄_0, hg₄_x, hg₄_y, hg₄_z⟩ := shearMat_preserves_norm hg₃_hom hg₃_0 hg₃_x hg₃_y hg₃_z
    c21 c12 0
  obtain ⟨hg₄_hom, hg₄_irr, hM4⟩ := minors_of_linearSubst he2 hg₃_hom hg₃_irr hg₃_z hT₄ hM3
  obtain ⟨f₄, hf₄1, hfg₄⟩ := exists_henselGraph hg₄_0 hg₄_x hg₄_y hg₄_z N (by omega)
  have hf₄0 : f₄.coeff 0 = 0 := by simpa using hf₄1 0 (by simp)
  have hxy_eval4 : EqMod 3 (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g₄) 0 := by
    apply shear_graph_eqMod hg₃_hom (eqMod_mono (by omega) hfg₃) c21 c12 0
      (by simpa using eqMod_X0_mul_X1_low (K := K) 0 (by simp))
    dsimp only
    set u := MvPolynomial.C c21 * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C c12 * MvPolynomial.X 1 +
      MvPolynomial.C (0 : K) * (MvPolynomial.X 0 * MvPolynomial.X 1)
    set wInv := ∑ j ∈ Finset.range 4, (-u) ^ j
    have hu_eq : u = MvPolynomial.C c21 * MvPolynomial.X 0 +
        MvPolynomial.C c12 * MvPolynomial.X 1 := by
      simp [u]
    have hu0 : u.coeff 0 = 0 := by rw [hu_eq, coeff_zero_eq_eval_zero]; simp
    have hw_mod1 : EqMod 1 wInv (1 - u) := by
      have hw_exp : wInv = 1 - u + (u ^ 2 - u ^ 3) := by
        simp only [wInv, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]; ring
      rw [hw_exp]
      have h2 := eqMod_pow_of_coeff_zero hu0 1
      have h3 := eqMod_mono (show 1 ≤ 2 by omega) (eqMod_pow_of_coeff_zero hu0 2)
      simpa using eqMod_add (eqMod_refl 1 (1 - u)) (eqMod_sub h2 h3)
    have hw_mod0 : EqMod 0 wInv 1 := by
      have h := eqMod_mono (show 0 ≤ 1 by omega) hw_mod1
      have hu_m0 : EqMod 0 u 0 := fun s hs ↦ by
        have hs0 : s = 0 := by
          ext i; match i with | 0 => simp; omega | 1 => simp; omega
        subst hs0; simpa using hu0
      simpa using eqMod_trans h (eqMod_sub (eqMod_refl 0 1) hu_m0)
    have hv0 : (MvPolynomial.X (0 : Fin 2) * wInv).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]; simp
    have hv1 : (MvPolynomial.X (1 : Fin 2) * wInv).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]; simp
    have hrhs := eqMod_eval₂_of_coeff_zero (v := ![MvPolynomial.X 0 * wInv,
      MvPolynomial.X 1 * wInv]) (by simpa using hv0) (by simpa using hv1) hf₃_eq3
    have hrhs_simp : MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv]
        (MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
          MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) =
        MvPolynomial.X 0 * MvPolynomial.X 1 * wInv ^ 2 +
          MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * wInv ^ 3 +
          MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * wInv ^ 3 := by
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hrhs_simp] at hrhs
    have hxy_low := eqMod_X0_mul_X1_low (K := K)
    have hL : EqMod 3 (MvPolynomial.X 0 * MvPolynomial.X 1 * wInv)
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - u)) := by
      rw [← eqMod_sub_zero_iff, ← mul_sub]
      exact eqMod_mul_of_low hxy_low (eqMod_sub_zero_iff.mpr hw_mod1)
    have hw2_mod1 : EqMod 1 (wInv ^ 2) (1 - 2 * u) := by
      have hsq := eqMod_pow hw_mod1 2
      have hu2 := eqMod_pow_of_coeff_zero hu0 1
      have heq : (1 - u) ^ 2 = (1 - 2 * u) + u ^ 2 := by ring
      rw [heq] at hsq
      simpa using eqMod_trans hsq (eqMod_add (eqMod_refl 1 (1 - 2 * u)) hu2)
    have hR1 : EqMod 3 (MvPolynomial.X 0 * MvPolynomial.X 1 * wInv ^ 2)
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - 2 * u)) := by
      rw [← eqMod_sub_zero_iff, ← mul_sub]
      exact eqMod_mul_of_low hxy_low (eqMod_sub_zero_iff.mpr hw2_mod1)
    have hR2 : EqMod 3 (MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * wInv ^ 3)
        (MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) := by
      rw [← eqMod_sub_zero_iff]
      have : MvPolynomial.C c21 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 * wInv ^ 3 -
          MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 =
          (MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) * (wInv ^ 3 - 1) := by ring
      rw [this]
      simpa only [pow_one] using eqMod_mul_of_low (eqMod_cubic_xy_low c21 2 1 rfl)
        (eqMod_sub_zero_iff.mpr (by simpa using eqMod_pow hw_mod0 3))
    have hR3 : EqMod 3 (MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 * wInv ^ 3)
        (MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
      rw [← eqMod_sub_zero_iff]
      have : MvPolynomial.C c12 * MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 * wInv ^ 3 -
          MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 =
          (MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) * (wInv ^ 3 - 1) := by ring
      rw [this]
      simpa only [pow_one] using eqMod_mul_of_low (eqMod_cubic_xy_low c12 1 2 rfl)
        (eqMod_sub_zero_iff.mpr (by simpa using eqMod_pow hw_mod0 3))
    have hRsum := eqMod_add (eqMod_add hR1 hR2) hR3
    have hident : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 * (1 - 2 * u) +
        MvPolynomial.C c21 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
        MvPolynomial.C c12 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - u) := by rw [hu_eq]; ring
    rw [hident] at hRsum
    exact eqMod_trans hL (eqMod_symm (eqMod_trans hrhs hRsum))
  have hf₄_xy3 : EqMod 3 f₄ (MvPolynomial.X 0 * MvPolynomial.X 1) :=
    eqMod_of_evalZ_eqMod_zero hg₄_z hf₄0
      (by simpa using eqMod_X0_mul_X1_low (K := K) 0 (by simp))
      (eqMod_mono (by omega) hfg₄) hxy_eval4
  -- Step 4: Quartic terms `(4,0),(3,1),(1,3),(0,4)` vanish; Shear 2 kills `(2,2)`.
  obtain ⟨hQ30_4, hQ03_4⟩ := graphQ30_Q03_eqMod_zero_of_xy (M := 1) (by omega)
    hg₄_hom hg₄_z hfg₄ hM4 hf₄_xy3
  have hf₄_40 : f₄.coeff (m2 4 0) = 0 := by
    have h := hQ30_4 (m2 1 0) (by simp [m2_def])
    rw [coeff_graphQ30] at h
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left
      (choose_three_ne_zero (a := 4) (by omega) (hchar.imp id fun h' ↦ by omega))
  have hf₄_31 : f₄.coeff (m2 3 1) = 0 := by
    have h := hQ30_4 (m2 0 1) (by simp [m2_def])
    rw [coeff_graphQ30] at h; simpa using h
  have hf₄_13 : f₄.coeff (m2 1 3) = 0 := by
    have h := hQ03_4 (m2 1 0) (by simp [m2_def])
    rw [coeff_graphQ03] at h; simpa using h
  have hf₄_04 : f₄.coeff (m2 0 4) = 0 := by
    have h := hQ03_4 (m2 0 1) (by simp [m2_def])
    rw [coeff_graphQ03] at h
    simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at h
    exact (mul_eq_zero.mp h).resolve_left
      (choose_three_ne_zero (a := 4) (by omega) (hchar.imp id fun h' ↦ by omega))
  set c22 := f₄.coeff (m2 2 2)
  have hf₄_eq4 : EqMod 4 f₄ (MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C c22 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) := by
    intro s hs
    have hm22 : MvPolynomial.C c22 * MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 ^ 2 =
        MvPolynomial.monomial (m2 2 2) c22 := by
      rw [mul_assoc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.C_mul_monomial, mul_one]; rfl
    rw [hm22, AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial]
    by_cases h3 : s 0 + s 1 ≤ 3
    · have hn : m2 2 2 ≠ s := fun h ↦ by
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp [m2_def] at h0 h1'; omega
      simp [hn.symm, hf₄_xy3 s h3]
    · have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
      have hxy0 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
          MvPolynomial (Fin 2) K).coeff s = 0 := by
        rw [hs_eq, coeff_X0_mul_X1]; simp [show ¬ (s 0 = 1 ∧ s 1 = 1) by omega]
      rw [hxy0, zero_add]
      have hcases : (s 0 = 4 ∧ s 1 = 0) ∨ (s 0 = 3 ∧ s 1 = 1) ∨ (s 0 = 2 ∧ s 1 = 2) ∨
          (s 0 = 1 ∧ s 1 = 3) ∨ (s 0 = 0 ∧ s 1 = 4) := by omega
      rcases hcases with ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩ | ⟨h0, h1'⟩
      · rw [hs_eq, h0, h1', hf₄_40]; simp [m2_ne (Or.inl (by omega) : 4 ≠ 2 ∨ 0 ≠ 2)]
      · rw [hs_eq, h0, h1', hf₄_31]; simp [m2_ne (Or.inl (by omega) : 3 ≠ 2 ∨ 1 ≠ 2)]
      · rw [hs_eq, h0, h1']; simp [c22]
      · rw [hs_eq, h0, h1', hf₄_13]; simp [m2_ne (Or.inl (by omega) : 1 ≠ 2 ∨ 3 ≠ 2)]
      · rw [hs_eq, h0, h1', hf₄_04]; simp [m2_ne (Or.inl (by omega) : 0 ≠ 2 ∨ 4 ≠ 2)]
  let T₅ := shearMat 0 0 c22
  have hT₅ : IsUnit T₅.det := by rw [det_shearMat]; exact isUnit_one
  let g₅ := MvPolynomial.linearSubst T₅ g₄
  obtain ⟨hg₅_0, hg₅_x, hg₅_y, hg₅_z⟩ := shearMat_preserves_norm hg₄_hom hg₄_0 hg₄_x hg₄_y hg₄_z
    0 0 c22
  obtain ⟨hg₅_hom, hg₅_irr, hM5⟩ := minors_of_linearSubst he2 hg₄_hom hg₄_irr hg₄_z hT₅ hM4
  obtain ⟨f₅, hf₅1, hfg₅⟩ := exists_henselGraph hg₅_0 hg₅_x hg₅_y hg₅_z N (by omega)
  have hf₅0 : f₅.coeff 0 = 0 := by simpa using hf₅1 0 (by simp)
  have hxy_eval5 : EqMod 4 (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g₅) 0 := by
    apply shear_graph_eqMod hg₄_hom (eqMod_mono (by omega) hfg₄) 0 0 c22
      (by simpa using eqMod_X0_mul_X1_low (K := K) 0 (by simp))
    dsimp only
    set u := MvPolynomial.C (0 : K) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (0 : K) * MvPolynomial.X 1 +
      MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1)
    set wInv := ∑ j ∈ Finset.range 5, (-u) ^ j
    have hu_eq : u = MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) := by simp [u]
    have hu_low : EqMod 1 u 0 := by
      rw [hu_eq]
      simpa using eqMod_mul (eqMod_refl 1 (MvPolynomial.C c22)) (eqMod_X0_mul_X1_low (K := K))
    have hu2_low : EqMod 3 (u ^ 2) 0 := by
      rw [sq]; exact eqMod_mul_of_low hu_low hu_low
    have hw_mod2 : EqMod 2 wInv (1 - u) := by
      have hw_exp : wInv = 1 - u + u ^ 2 * (1 - u + u ^ 2) := by
        simp only [wInv, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]; ring
      rw [hw_exp]
      have hrem : EqMod 2 (u ^ 2 * (1 - u + u ^ 2)) 0 := by
        simpa using eqMod_mul (eqMod_mono (show 2 ≤ 3 by omega) hu2_low)
          (eqMod_refl 2 (1 - u + u ^ 2))
      simpa using eqMod_add (eqMod_refl 2 (1 - u)) hrem
    have hw_mod0 : EqMod 0 wInv 1 := by
      have h := eqMod_mono (show 0 ≤ 2 by omega) hw_mod2
      have hu0 := eqMod_mono (show 0 ≤ 1 by omega) hu_low
      simpa using eqMod_trans h (eqMod_sub (eqMod_refl 0 1) hu0)
    have hv0 : (MvPolynomial.X (0 : Fin 2) * wInv).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]; simp
    have hv1 : (MvPolynomial.X (1 : Fin 2) * wInv).coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]; simp
    have hrhs := eqMod_eval₂_of_coeff_zero (v := ![MvPolynomial.X 0 * wInv,
      MvPolynomial.X 1 * wInv]) (by simpa using hv0) (by simpa using hv1) hf₄_eq4
    have hrhs_simp : MvPolynomial.eval₂ MvPolynomial.C
        ![MvPolynomial.X 0 * wInv, MvPolynomial.X 1 * wInv]
        (MvPolynomial.X 0 * MvPolynomial.X 1 +
          MvPolynomial.C c22 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) =
        MvPolynomial.X 0 * MvPolynomial.X 1 * wInv ^ 2 +
          MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 * wInv ^ 4 := by
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
        MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hrhs_simp] at hrhs
    have hxy_low := eqMod_X0_mul_X1_low (K := K)
    have hL : EqMod 4 (MvPolynomial.X 0 * MvPolynomial.X 1 * wInv)
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - u)) := by
      rw [← eqMod_sub_zero_iff, ← mul_sub]
      exact eqMod_mul_of_low hxy_low (eqMod_sub_zero_iff.mpr hw_mod2)
    have hw2_mod2 : EqMod 2 (wInv ^ 2) (1 - 2 * u) := by
      have hsq := eqMod_pow hw_mod2 2
      have heq : (1 - u) ^ 2 = (1 - 2 * u) + u ^ 2 := by ring
      rw [heq] at hsq
      simpa using eqMod_trans hsq
        (eqMod_add (eqMod_refl 2 (1 - 2 * u)) (eqMod_mono (show 2 ≤ 3 by omega) hu2_low))
    have hR1 : EqMod 4 (MvPolynomial.X 0 * MvPolynomial.X 1 * wInv ^ 2)
        (MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - 2 * u)) := by
      rw [← eqMod_sub_zero_iff, ← mul_sub]
      exact eqMod_mul_of_low hxy_low (eqMod_sub_zero_iff.mpr hw2_mod2)
    have hR2 : EqMod 4 (MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 * wInv ^ 4)
        (MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2) := by
      rw [← eqMod_sub_zero_iff]
      have : MvPolynomial.C c22 * (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1) ^ 2 * wInv ^ 4 -
          MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 =
          (MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2) * (wInv ^ 4 - 1) := by
        ring
      rw [this]
      have hxy2_low : EqMod 3 (MvPolynomial.C c22 * (MvPolynomial.X (0 : Fin 2) *
          MvPolynomial.X 1) ^ 2) 0 := by
        rw [sq]
        simpa using eqMod_mul (eqMod_refl 3 (MvPolynomial.C c22)) (eqMod_mul_of_low hxy_low hxy_low)
      exact eqMod_mul_of_low hxy2_low (eqMod_sub_zero_iff.mpr (by simpa using eqMod_pow hw_mod0 4))
    have hRsum := eqMod_add hR1 hR2
    have hident : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 * (1 - 2 * u) +
        MvPolynomial.C c22 * (MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 =
        MvPolynomial.X 0 * MvPolynomial.X 1 * (1 - u) := by rw [hu_eq]; ring
    rw [hident] at hRsum
    exact eqMod_trans hL (eqMod_symm (eqMod_trans hrhs hRsum))
  have hf₅_xy4 : EqMod 4 f₅ (MvPolynomial.X 0 * MvPolynomial.X 1) :=
    eqMod_of_evalZ_eqMod_zero hg₅_z hf₅0
      (by simpa using eqMod_X0_mul_X1_low (K := K) 0 (by simp))
      (eqMod_mono (by omega) hfg₅) hxy_eval5
  -- Step 5: Induction from `4` up to `2 * e + 1` forces `EqMod (2 * e) f₅ (X₀ * X₁)`.
  have hf₅_ind : ∀ k, k ≤ 2 * e + 1 → EqMod k f₅ (MvPolynomial.X 0 * MvPolynomial.X 1) := by
    intro k
    induction k with
    | zero => intro _; exact eqMod_mono (by omega) hf₅_xy4
    | succ k ih =>
      intro hk
      by_cases hk4 : k + 1 ≤ 4
      · exact eqMod_mono hk4 hf₅_xy4
      · have hprev := ih (by omega)
        obtain ⟨hQ30_k, hQ03_k⟩ := graphQ30_Q03_eqMod_zero_of_xy (M := k - 2) (by omega)
          hg₅_hom hg₅_z hfg₅ hM5 (by simpa [show k - 2 + 2 = k by omega] using hprev)
        intro s hs
        by_cases hs_le : s 0 + s 1 ≤ k
        · exact hprev s hs_le
        · have hs_eq : s = m2 (s 0) (s 1) := by ext i; fin_cases i <;> simp [m2_def]
          have hxy0 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 :
              MvPolynomial (Fin 2) K).coeff s = 0 := by
            rw [hs_eq, coeff_X0_mul_X1]; simp [show ¬ (s 0 = 1 ∧ s 1 = 1) by omega]
          rw [hxy0]
          have hsplit : 3 ≤ s 0 ∨ 3 ≤ s 1 := by omega
          rcases hsplit with ha | hb
          · have hq := hQ30_k (m2 (s 0 - 3) (s 1)) (by simp [m2_def]; omega)
            rw [coeff_graphQ30, Nat.sub_add_cancel ha] at hq
            simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hq
            rw [hs_eq]
            exact (mul_eq_zero.mp hq).resolve_left
              (choose_three_ne_zero ha (hchar.imp id fun h ↦ by omega))
          · have hq := hQ03_k (m2 (s 0) (s 1 - 3)) (by simp [m2_def]; omega)
            rw [coeff_graphQ03, Nat.sub_add_cancel hb] at hq
            simp only [AddMonoidAlgebra.coeff_zero, zero_apply] at hq
            rw [hs_eq]
            exact (mul_eq_zero.mp hq).resolve_left
              (choose_three_ne_zero hb (hchar.imp id fun h ↦ by omega))
  -- Step 6: Deduce `evalZ (X₀ * X₁) g₅ = 0`, so `X₂ X₃ - X₀ X₁ ∣ g₅`, contradicting `3 ≤ e`.
  have hev_mod : EqMod (2 * e) (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g₅) 0 :=
    eqMod_trans (evalZ_congr (eqMod_symm (hf₅_ind (2 * e) (by omega))) g₅)
      (eqMod_mono (by omega) hfg₅)
  have hev_zero : evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g₅ = 0 :=
    evalZ_xy_eq_zero_of_eqMod hg₅_hom hev_mod
  let q : MvPolynomial (Fin 4) K :=
    MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 1
  have hq_hom : q.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X K (2 : Fin 4)).mul (MvPolynomial.isHomogeneous_X K 3)).sub
      ((MvPolynomial.isHomogeneous_X K 0).mul (MvPolynomial.isHomogeneous_X K 1))
  have hq_irr : Irreducible q := irreducible_quadric_xy_zw
  have hq_van : ∀ v : Fin 4 → K, MvPolynomial.eval v q = 0 →
      MvPolynomial.eval v (MvPolynomial.X 3 * g₅) = 0 := by
    intro v hvq
    rw [map_mul, MvPolynomial.eval_X]
    by_cases hv3 : v 3 = 0
    · rw [hv3, zero_mul]
    · have hv2 : v 2 = v 0 * v 1 / v 3 := by
        simp only [q, map_sub, map_mul, MvPolynomial.eval_X] at hvq
        field_simp [hv3]; linear_combination hvq
      let w : Fin 4 → K := ![v 0 / v 3, v 1 / v 3, (v 0 / v 3) * (v 1 / v 3), 1]
      have hv_eq : v = v 3 • w := by
        funext i
        match i with
        | 0 => simp [w, mul_div_cancel₀ _ hv3]
        | 1 => simp [w, mul_div_cancel₀ _ hv3]
        | 2 =>
          simp only [w, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, hv2]
          field_simp [hv3]
        | 3 => simp [w]
      have hwg5 : MvPolynomial.eval w g₅ = 0 := by
        have hcomp : MvPolynomial.eval ![v 0 / v 3, v 1 / v 3]
            (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1) g₅) = MvPolynomial.eval w g₅ := by
          have hh : (MvPolynomial.eval ![v 0 / v 3, v 1 / v 3]).comp
              (evalZ (MvPolynomial.X 0 * MvPolynomial.X 1)) = MvPolynomial.eval w := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [evalZ_def]
            · intro i; fin_cases i <;> simp [evalZ_def, w]
          exact RingHom.congr_fun hh g₅
        rw [← hcomp, hev_zero, map_zero]
      rw [hv_eq, hg₅_hom.eval_smul, hwg5, mul_zero, mul_zero]
  have hq_dvd : q ∣ MvPolynomial.X 3 * g₅ :=
    vanishes_on_zeroSet_imp_dvd (by omega) hq_hom hq_irr hq_van
  have hq_prime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
  rcases hq_prime.dvd_or_dvd hq_dvd with hqX3 | hqg5
  · exact not_dvd_of_hom_lt hq_hom (MvPolynomial.isHomogeneous_X K (3 : Fin 4))
      (MvPolynomial.X_ne_zero 3) (by omega) hqX3
  · obtain ⟨u, hu⟩ := hqg5
    have hu_unit : IsUnit u := (hg₅_irr.isUnit_or_isUnit hu).resolve_left hq_irr.not_isUnit
    obtain ⟨u', rfl⟩ := hu_unit
    have hg5_dvd_q : g₅ ∣ q := ⟨↑u'⁻¹, by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩
    exact not_dvd_of_hom_lt hg₅_hom hq_hom hq_irr.ne_zero (by omega) hg5_dvd_q


end Projectivization
