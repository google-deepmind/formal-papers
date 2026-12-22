/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker

import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame
import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldPairing
import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSection
import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSylvester
import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldWeight
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Slope Stability Elimination and the Balanced Quadratic Multiplicity Bound

Combines `exists_irreducible_neg_twist` (`OrbifoldWeight`) with the binary Sylvester resultant
machinery (`OrbifoldSylvester`) to eliminate every possible fiber degree `k` (`k = 0`, `k = 1`,
and `k = n + 2 ≥ 2`) of an irreducible negative-twist section `P` satisfying `eulerDeriv X P = 0`,
thereby proving Langer's balanced quadratic multiplicity bound
`4 d² ≤ 3 ∑_{p ∈ A.pts} m(p)²` whenever `∀ p ∈ A.pts, 3 m(p) ≤ 2 d`.
-/

@[expose] public section

namespace Projectivization

/-! ### Part 1: Degree-1 and homogeneity helper lemmas -/

private lemma fin3_deg_eq_sum (e : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) e = e 0 + e 1 + e 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
  simp

private lemma fin2_deg_eq_sum (e : Fin 2 →₀ ℕ) :
    Finsupp.weight (1 : Fin 2 → ℕ) e = e 0 + e 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two]
  simp

private lemma isHomogeneous_unique' {R : Type*} [CommRing R] {P : MvPolynomial (Fin 3) R}
    {a b : ℕ} (hP : P ≠ 0) (ha : P.IsHomogeneous a) (hb : P.IsHomogeneous b) : a = b := by
  have hex : ∃ e : Fin 3 →₀ ℕ, P.coeff e ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP (by ext e; simpa using hall e)
  obtain ⟨e, he⟩ := hex
  exact (ha he).symm.trans (hb he)

private lemma single_fin3_ne {i j : Fin 3} (h : i ≠ j) :
    Finsupp.single i 1 ≠ Finsupp.single j 1 := by
  intro heq
  have h1 := congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) heq
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at h1
  exact Nat.one_ne_zero h1

private lemma eq_linear_of_isHomogeneous_one {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R} (hP : P.IsHomogeneous 1) :
    P = MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 +
      MvPolynomial.C (P.coeff (Finsupp.single 1 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (P.coeff (Finsupp.single 2 1)) * MvPolynomial.X 2 := by
  ext e
  simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X]
  by_cases h0 : e = Finsupp.single (0 : Fin 3) 1
  · subst h0
    simp [single_fin3_ne (by decide : (0 : Fin 3) ≠ 1),
      single_fin3_ne (by decide : (0 : Fin 3) ≠ 2)]
  · by_cases h1 : e = Finsupp.single (1 : Fin 3) 1
    · subst h1
      simp [h0, single_fin3_ne (by decide : (1 : Fin 3) ≠ 2)]
    · by_cases h2 : e = Finsupp.single (2 : Fin 3) 1
      · subst h2; simp [h0, h1]
      · simp only [h0, h1, h2, ↓reduceIte, mul_zero, add_zero]
        by_contra hne
        have hd := hP hne
        rw [fin3_deg_eq_sum] at hd
        by_cases he0 : e 0 = 1
        · apply h0; ext j
          fin_cases j
          · simp only [Fin.zero_eta, Finsupp.single_eq_same]; omega
          · simp only [Fin.mk_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0)]; omega
          · simp only [Fin.reduceFinMk, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
            omega
        · by_cases he1 : e 1 = 1
          · apply h1; ext j
            fin_cases j
            · simp only [Fin.zero_eta, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1)]
              omega
            · simp only [Fin.mk_one, Finsupp.single_eq_same]; omega
            · simp only [Fin.reduceFinMk, Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1)]
              omega
          · apply h2; ext j
            fin_cases j
            · simp only [Fin.zero_eta, Finsupp.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2)]
              omega
            · simp only [Fin.mk_one, Finsupp.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
              omega
            · simp only [Fin.reduceFinMk, Finsupp.single_eq_same]; omega

/-! ### Part 2: Elimination of `k = 0` -/

private lemma elim_k_zero {d D : ℕ} (A : LineArrangementForms d) {P : SymPoly}
    (hP0 : P ≠ 0) (hbi : IsBiHomog P D 0) (hT : orbifoldTwist A D 0 P < 0) : False := by
  have hPC : P = MvPolynomial.C (P.coeff 0) := eq_C_of_isHomogeneous_zero hbi.1
  let f : Poly3 := P.coeff 0
  have hf0 : f ≠ 0 := fun h0 ↦ hP0 (by rw [hPC]; exact MvPolynomial.C_eq_zero.mpr h0)
  have hf_hom : f.IsHomogeneous D := hbi.2 0
  have hsum : ∑ i : Fin d, frameVal (linearFrameWithX2 (A.not_Z i)) f ≤ D :=
    sum_frameVal_le_deg A.ne_zero A.pairwise_indep (fun i ↦ linearFrameWithX2 (A.not_Z i))
      hf0 hf_hom
  have hw : ∀ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d 0 P =
      (d : ℤ) * (frameVal (linearFrameWithX2 (A.not_Z i)) f : ℤ) := fun i ↦ by
    rw [hPC]; exact frameWeight_C_eq _ d hf0
  rw [orbifoldTwist_def] at hT
  have hsum_w : ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d 0 P =
      (d : ℤ) * ∑ i : Fin d, (frameVal (linearFrameWithX2 (A.not_Z i)) f : ℤ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hw i
  rw [hsum_w] at hT
  have hsum_z :
      ∑ i : Fin d, (frameVal (linearFrameWithX2 (A.not_Z i)) f : ℤ) ≤ (D : ℤ) := by
    exact_mod_cast hsum
  have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hnn : 0 ≤ (d : ℤ) * ((D : ℤ) -
      ∑ i : Fin d, (frameVal (linearFrameWithX2 (A.not_Z i)) f : ℤ)) :=
    mul_nonneg hd_nn (by linarith)
  push_cast at hT
  linarith

/-! ### Part 3: Elimination of `k = 1` -/

private lemma symSubst_coeff_single_one {a : Fin 3 → ℂ} (F : LinearFrame a)
    {P : SymPoly} (hP : P.IsHomogeneous 1) (s : Fin 3) :
    (symSubst F.B P).coeff (Finsupp.single s 1) =
      MvPolynomial.C (F.B 0 s) * P.coeff (Finsupp.single 0 1) +
      MvPolynomial.C (F.B 1 s) * P.coeff (Finsupp.single 1 1) +
      MvPolynomial.C (F.B 2 s) * P.coeff (Finsupp.single 2 1) := by
  have hX : ∀ r : Fin 3, symSubst F.B (MvPolynomial.X r) =
      MvPolynomial.C (MvPolynomial.C (F.B r 0)) * MvPolynomial.X 0 +
      MvPolynomial.C (MvPolynomial.C (F.B r 1)) * MvPolynomial.X 1 +
      MvPolynomial.C (MvPolynomial.C (F.B r 2)) * MvPolynomial.X 2 :=
    fun r ↦ MvPolynomial.aeval_X _ r
  have hC : ∀ p : Poly3, symSubst F.B (MvPolynomial.C p) = MvPolynomial.C p := fun p ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  conv_lhs => rw [eq_linear_of_isHomogeneous_one hP]
  rw [map_add, map_add, map_mul, map_mul, map_mul, hC, hC, hC, hX 0, hX 1, hX 2]
  have hc : ∀ (p : Poly3) (r : Fin 3),
      ((MvPolynomial.C p * (MvPolynomial.C (MvPolynomial.C (F.B r 0)) * MvPolynomial.X 0 +
        MvPolynomial.C (MvPolynomial.C (F.B r 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.C (F.B r 2)) * MvPolynomial.X 2) : SymPoly)).coeff
        (Finsupp.single s 1) = MvPolynomial.C (F.B r s) * p := fun p r ↦ by
    simp only [MvPolynomial.coeff_C_mul, AddMonoidAlgebra.coeff_add, add_apply,
      MvPolynomial.coeff_X]
    fin_cases s
    · simp [single_fin3_ne (by decide : (0 : Fin 3) ≠ 1),
        single_fin3_ne (by decide : (0 : Fin 3) ≠ 2), mul_comm]
    · simp [single_fin3_ne (by decide : (1 : Fin 3) ≠ 0),
        single_fin3_ne (by decide : (1 : Fin 3) ≠ 2), mul_comm]
    · simp [single_fin3_ne (by decide : (2 : Fin 3) ≠ 0),
        single_fin3_ne (by decide : (2 : Fin 3) ≠ 1), mul_comm]
  simp only [AddMonoidAlgebra.coeff_add, add_apply, hc]

private lemma elim_k_one {d D : ℕ} (A : LineArrangementForms d)
    (hbal : ∀ p ∈ A.pts, 3 * A.mult p ≤ 2 * d) {P : SymPoly}
    (hirr : Irreducible P) (hbi : IsBiHomog P D 1)
    (hE : eulerDeriv MvPolynomial.X P = 0) (hT : orbifoldTwist A D 1 P < 0) : False := by
  classical
  have hP0 : P ≠ 0 := hirr.ne_zero
  let c : Fin 3 → Poly3 := fun r ↦ P.coeff (Finsupp.single r 1)
  have hP_eq : P = MvPolynomial.C (c 0) * MvPolynomial.X 0 +
      MvPolynomial.C (c 1) * MvPolynomial.X 1 + MvPolynomial.C (c 2) * MvPolynomial.X 2 :=
    eq_linear_of_isHomogeneous_one hbi.1
  have hE0 : MvPolynomial.X 0 * c 0 + MvPolynomial.X 1 * c 1 + MvPolynomial.X 2 * c 2 = 0 := by
    have h0 := congrArg (fun R : SymPoly ↦ R.coeff 0) hE
    rw [eulerDeriv_apply, AddMonoidAlgebra.coeff_zero, zero_apply] at h0
    simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_pderiv] at h0
    simpa [c] using h0
  have hprim : ∀ i : Fin d,
      ∃ s : Fin 3, ¬ (linearFrameWithX2 (A.not_Z i)).form 0 ∣
        (symSubst (linearFrameWithX2 (A.not_Z i)).B P).coeff (Finsupp.single s 1) := by
    intro i
    let F := linearFrameWithX2 (A.not_Z i)
    by_contra hall; push Not at hall
    choose q hq using hall
    have hQ_hom : (symSubst F.B P).IsHomogeneous 1 := symSubst_isHomogeneous F.B hbi.1
    have hQ_eq : symSubst F.B P = MvPolynomial.C (F.form 0) *
        (MvPolynomial.C (q 0) * MvPolynomial.X 0 + MvPolynomial.C (q 1) * MvPolynomial.X 1 +
          MvPolynomial.C (q 2) * MvPolynomial.X 2) := by
      conv_lhs => rw [eq_linear_of_isHomogeneous_one hQ_hom]
      rw [hq 0, hq 1, hq 2, map_mul, map_mul, map_mul]; ring
    have hC_M : symSubst F.M (MvPolynomial.C (F.form 0)) = MvPolynomial.C (F.form 0) := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
    have hP_fac := congrArg (symSubst F.M) hQ_eq
    rw [symSubst_M_B, map_mul, hC_M] at hP_fac
    rcases hirr.isUnit_or_isUnit hP_fac with hu | hu
    · rcases isUnit_iff_exists_inv.mp hu with ⟨U, hU⟩
      have h0 := congrArg (fun R : SymPoly ↦ R.coeff 0) hU
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_one, F.form_zero] at h0
      simp only [↓reduceIte] at h0
      exact (prime_linearFormPoly (A.ne_zero i)).not_isUnit
        (isUnit_iff_exists_inv.mpr ⟨U.coeff 0, h0⟩)
    · rcases isUnit_iff_exists_inv.mp hu with ⟨U, hU⟩
      have hR0 : symSubst F.M (MvPolynomial.C (q 0) * MvPolynomial.X 0 +
          MvPolynomial.C (q 1) * MvPolynomial.X 1 +
          MvPolynomial.C (q 2) * MvPolynomial.X 2) ≠ 0 :=
        left_ne_zero_of_mul_eq_one hU
      have hU0 : U ≠ 0 := right_ne_zero_of_mul_eq_one hU
      obtain ⟨a, b, hab, ha, _⟩ := isHomogeneous_of_mul hR0 hU0
        (by rw [hU]; exact MvPolynomial.isHomogeneous_one _ _)
      have ha0 : a = 0 := by omega
      rw [ha0] at ha
      have hP_deg0 : P.IsHomogeneous 0 := by
        rw [hP_fac]
        simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (F.form 0)).mul ha
      have h01 := isHomogeneous_unique' hP0 hP_deg0 hbi.1
      omega
  have hw_le_zero : ∀ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d 1 P ≤ 0 := by
    intro i
    let F := linearFrameWithX2 (A.not_Z i)
    obtain ⟨s, hs⟩ := hprim i
    have hne : (symSubst F.B P).coeff (Finsupp.single s 1) ≠ 0 := fun h0 ↦
      hs (by rw [h0]; exact dvd_zero _)
    have hval0 : frameVal F ((symSubst F.B P).coeff (Finsupp.single s 1)) = 0 := by
      by_contra hpos
      have h1 : F.form 0 ^ 1 ∣ (symSubst F.B P).coeff (Finsupp.single s 1) :=
        (form0_pow_dvd_iff_le_frameVal F hne 1).mpr (by omega)
      rw [pow_one] at h1; exact hs h1
    have hle := frameWeight_le_of_coeff_ne_zero F d 1 hne
    rw [hval0] at hle
    dsimp only [F] at hle
    push_cast at hle
    have hs0 : (Finsupp.single s 1 : Fin 3 →₀ ℕ) 0 ≤ 1 := by
      fin_cases s <;> simp
    have hs0z : ((Finsupp.single s 1 : Fin 3 →₀ ℕ) 0 : ℤ) ≤ 1 := by exact_mod_cast hs0
    linarith
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦
    (linearFrameWithX2 (A.not_Z i)).form 0 ∣
      (symSubst (linearFrameWithX2 (A.not_Z i)).B P).coeff (Finsupp.single 2 1)
  have hw_le_neg3 : ∀ i : Fin d, i ∉ S →
      frameWeight (linearFrameWithX2 (A.not_Z i)) d 1 P ≤ -3 := by
    intro i hi
    let F := linearFrameWithX2 (A.not_Z i)
    have hndvd : ¬ F.form 0 ∣ (symSubst F.B P).coeff (Finsupp.single 2 1) := fun hdvd ↦
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdvd⟩)
    have hne : (symSubst F.B P).coeff (Finsupp.single 2 1) ≠ 0 := fun h0 ↦
      hndvd (by rw [h0]; exact dvd_zero _)
    have hval0 : frameVal F ((symSubst F.B P).coeff (Finsupp.single 2 1)) = 0 := by
      by_contra hpos
      have h1 : F.form 0 ^ 1 ∣ (symSubst F.B P).coeff (Finsupp.single 2 1) :=
        (form0_pow_dvd_iff_le_frameVal F hne 1).mpr (by omega)
      rw [pow_one] at h1; exact hndvd h1
    have hle := frameWeight_le_of_coeff_ne_zero F d 1 hne
    rw [hval0] at hle
    have h20 : (Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 0 = 0 := by simp
    rw [h20] at hle
    dsimp only [F] at hle
    push_cast at hle
    linarith
  have hsum_w : ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d 1 P ≤
      -3 * ((d : ℤ) - (S.card : ℤ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d ↦ i ∈ S)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∈ S),
        frameWeight (linearFrameWithX2 (A.not_Z i)) d 1 P ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hw_le_zero i
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ S),
        frameWeight (linearFrameWithX2 (A.not_Z i)) d 1 P ≤
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ i ∉ S), (-3 : ℤ) :=
      Finset.sum_le_sum fun i hi ↦ hw_le_neg3 i (Finset.mem_filter.mp hi).2
    have hcard_comp : (Finset.univ.filter (fun i : Fin d ↦ i ∉ S)).card + S.card = d := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin d ↦ i ∉ S)) S :=
        Finset.disjoint_left.mpr fun i hi hiS ↦ (Finset.mem_filter.mp hi).2 hiS
      have hunion : Finset.univ.filter (fun i : Fin d ↦ i ∉ S) ∪ S = Finset.univ := by
        ext i; by_cases hi : i ∈ S <;> simp [hi]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have hcz : ((Finset.univ.filter (fun i : Fin d ↦ i ∉ S)).card : ℤ) =
        (d : ℤ) - (S.card : ℤ) := by omega
    rw [hcz] at h2
    linarith
  rw [orbifoldTwist_def] at hT
  push_cast at hT
  have hd_pos : 3 ≤ d := A.hd
  have hS_le : S.card ≤ d := by
    simpa using Finset.card_le_univ S
  have hD_lt : (d : ℤ) * ((D : ℤ) + 1) < 3 * (S.card : ℤ) := by linarith
  have hD_le1 : D ≤ 1 := by nlinarith
  have hD_ne0 : D ≠ 0 := by
    intro hD0
    have hC_eq : ∀ r : Fin 3, c r = MvPolynomial.C ((c r).coeff 0) := fun r ↦
      eq_C_of_isHomogeneous_zero (hD0 ▸ hbi.2 (Finsupp.single r 1))
    have hc_zero : ∀ r : Fin 3, c r = 0 := fun r ↦ by
      have h1 := congrArg (fun p : Poly3 ↦ p.coeff (Finsupp.single r 1)) hE0
      rw [hC_eq 0, hC_eq 1, hC_eq 2, AddMonoidAlgebra.coeff_zero, zero_apply,
        mul_comm (MvPolynomial.X 0), mul_comm (MvPolynomial.X 1),
        mul_comm (MvPolynomial.X 2)] at h1
      simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X] at h1
      fin_cases r
      · simp only [Fin.zero_eta, ↓reduceIte, mul_one,
          single_fin3_ne (by decide : (0 : Fin 3) ≠ 1),
          single_fin3_ne (by decide : (0 : Fin 3) ≠ 2), mul_zero, add_zero] at h1
        change c 0 = 0
        rw [hC_eq 0, h1, map_zero]
      · simp only [Fin.mk_one, ↓reduceIte, mul_one,
          single_fin3_ne (by decide : (1 : Fin 3) ≠ 0),
          single_fin3_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_add, add_zero] at h1
        change c 1 = 0
        rw [hC_eq 1, h1, map_zero]
      · simp only [Fin.reduceFinMk, ↓reduceIte, mul_one,
          single_fin3_ne (by decide : (2 : Fin 3) ≠ 0),
          single_fin3_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, zero_add] at h1
        change c 2 = 0
        rw [hC_eq 2, h1, map_zero]
    apply hP0
    rw [hP_eq, hc_zero 0, hc_zero 1, hc_zero 2]; simp
  have hD1 : D = 1 := by omega
  have hS_gt : 2 * d < 3 * S.card := by
    rw [hD1] at hD_lt; omega
  let a : Fin 3 → Fin 3 → ℂ := fun r j ↦ (c r).coeff (Finsupp.single j 1)
  have hc_lin : ∀ r : Fin 3, c r = MvPolynomial.C (a r 0) * MvPolynomial.X 0 +
      MvPolynomial.C (a r 1) * MvPolynomial.X 1 + MvPolynomial.C (a r 2) * MvPolynomial.X 2 :=
    fun r ↦ eq_linear_of_isHomogeneous_one (hD1 ▸ hbi.2 (Finsupp.single r 1))
  have hquad_eval : ∀ x : Fin 3 → ℂ,
      x 0 * (a 0 0 * x 0 + a 0 1 * x 1 + a 0 2 * x 2) +
      x 1 * (a 1 0 * x 0 + a 1 1 * x 1 + a 1 2 * x 2) +
      x 2 * (a 2 0 * x 0 + a 2 1 * x 1 + a 2 2 * x 2) = 0 := fun x ↦ by
    have h := congrArg (MvPolynomial.eval x) hE0
    rw [hc_lin 0, hc_lin 1, hc_lin 2] at h
    simpa using h
  have ha00 : a 0 0 = 0 := by simpa using hquad_eval ![1, 0, 0]
  have ha11 : a 1 1 = 0 := by simpa using hquad_eval ![0, 1, 0]
  have ha22 : a 2 2 = 0 := by simpa using hquad_eval ![0, 0, 1]
  have ha01 : a 0 1 + a 1 0 = 0 := by
    have h := hquad_eval ![1, 1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha00, ha11] at h
    linear_combination h
  have ha02 : a 0 2 + a 2 0 = 0 := by
    have h := hquad_eval ![1, 0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha00, ha22] at h
    linear_combination h
  have ha12 : a 1 2 + a 2 1 = 0 := by
    have h := hquad_eval ![0, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ha11, ha22] at h
    linear_combination h
  let v : Fin 3 → ℂ := ![a 1 2, a 2 0, a 0 1]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h12 : a 1 2 = 0 := by simpa [v] using congr_fun hv0 0
    have h20 : a 2 0 = 0 := by simpa [v] using congr_fun hv0 1
    have h01 : a 0 1 = 0 := by simpa [v] using congr_fun hv0 2
    have h10 : a 1 0 = 0 := by linear_combination ha01 - h01
    have h02 : a 0 2 = 0 := by linear_combination ha02 - h20
    have h21 : a 2 1 = 0 := by linear_combination ha12 - h12
    have hc0 : c 0 = 0 := by rw [hc_lin 0, ha00, h01, h02]; simp
    have hc1 : c 1 = 0 := by rw [hc_lin 1, h10, ha11, h12]; simp
    have hc2 : c 2 = 0 := by rw [hc_lin 2, h20, h21, ha22]; simp
    apply hP0; rw [hP_eq, hc0, hc1, hc2]; simp
  have hv_dot : ∀ i ∈ S, v ⬝ᵥ A.forms i = 0 := by
    intro i hi
    let F := linearFrameWithX2 (A.not_Z i)
    have hdvd : F.form 0 ∣ (symSubst F.B P).coeff (Finsupp.single 2 1) :=
      (Finset.mem_filter.mp hi).2
    let u₁ : Fin 3 → ℂ := fun j ↦ F.B j 1
    have hF0_u1 : (F.form 0).eval u₁ = 0 := by
      change (linearFormPoly (F.M 0)).eval u₁ = 0
      rw [linearFormPoly_def]
      simp only [← MvPolynomial.C_mul', map_add, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, u₁]
      have hMB := congrFun (congrFun F.mul_MB 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using hMB
    have hc2_u1 : ((symSubst F.B P).coeff (Finsupp.single 2 1)).eval u₁ = 0 := by
      rcases hdvd with ⟨q, hq⟩
      rw [hq, map_mul, hF0_u1, zero_mul]
    rw [symSubst_coeff_single_one F hbi.1 2] at hc2_u1
    change (MvPolynomial.C (F.B 0 2) * c 0 + MvPolynomial.C (F.B 1 2) * c 1 +
      MvPolynomial.C (F.B 2 2) * c 2).eval u₁ = 0 at hc2_u1
    rw [hc_lin 0, hc_lin 1, hc_lin 2] at hc2_u1
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, u₁] at hc2_u1
    obtain ⟨c00, c01, c02, _, _, _, _, _, _⟩ := cofactor_eq_det_mul_inv F.mul_BM
    have hBdet_ne : F.B.det ≠ 0 := by
      have h1 : F.B.det * F.M.det = 1 := by rw [← Matrix.det_mul, F.mul_BM, Matrix.det_one]
      exact left_ne_zero_of_mul_eq_one h1
    have hfactor : F.B.det * (v ⬝ᵥ A.forms i) = 0 := by
      have hdot : v ⬝ᵥ A.forms i =
          a 1 2 * F.M 0 0 + a 2 0 * F.M 0 1 + a 0 1 * F.M 0 2 := by
        simp [dotProduct, Fin.sum_univ_three, v, F.row0]
      rw [hdot]
      linear_combination -hc2_u1 - a 1 2 * c00 - a 2 0 * c01 - a 0 1 * c02 +
        F.B 0 2 * F.B 0 1 * ha00 + F.B 1 2 * F.B 1 1 * ha11 + F.B 2 2 * F.B 2 1 * ha22 +
        F.B 1 2 * F.B 0 1 * ha01 + F.B 0 2 * F.B 2 1 * ha02 + F.B 2 2 * F.B 1 1 * ha12
    exact (mul_eq_zero.mp hfactor).resolve_left hBdet_ne
  let p : Projectivization ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ v hv_ne
  obtain ⟨u_unit, hu_eq⟩ := (Projectivization.mk_eq_mk_iff ℂ v p.rep hv_ne p.rep_ne_zero).mp
    p.mk_rep.symm
  have hS_sub : S ⊆ Finset.univ.filter fun i ↦ p.rep ⬝ᵥ A.forms i = 0 := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    have hmul : (u_unit : ℂ) * (p.rep ⬝ᵥ A.forms i) = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← Units.smul_def, hu_eq, hv_dot i hi]
    exact (mul_eq_zero.mp hmul).resolve_left u_unit.ne_zero
  have hle_mult : S.card ≤ A.mult p := by
    rw [LineArrangementForms.mult_def]; exact Finset.card_le_card hS_sub
  have hp_mem : p ∈ A.pts :=
    (A.mem_pts_iff p).mpr (by rw [← LineArrangementForms.mult_def]; omega)
  have hbal_p := hbal p hp_mem
  omega

/-! ### Part 4: Elimination of `k ≥ 2` and the balanced quadratic multiplicity bound -/

private lemma bin_euler_identity {R : Type*} [CommRing R] {m : ℕ} {Q : BinPoly R}
    (hQ : Q.IsHomogeneous m) :
    ((m : ℕ) : BinPoly R) * Q =
      MvPolynomial.X 0 * MvPolynomial.pderiv 0 Q +
      MvPolynomial.X 1 * MvPolynomial.pderiv 1 Q := by
  ext e
  rw [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X_mul',
    MvPolynomial.coeff_X_mul',
    show ((m : ℕ) : BinPoly R) = MvPolynomial.C ((m : ℕ) : R) by rw [map_natCast],
    MvPolynomial.coeff_C_mul]
  have h0 : (if (0 : Fin 2) ∈ e.support then
      (MvPolynomial.pderiv 0 Q).coeff (e - Finsupp.single (0 : Fin 2) 1) else 0) =
      (e 0 : R) * Q.coeff e := by
    by_cases hmem : (0 : Fin 2) ∈ e.support
    · simp only [hmem, ↓reduceIte]
      rw [MvPolynomial.coeff_pderiv]
      have hpos : 1 ≤ e 0 :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
      have hadd : e - Finsupp.single (0 : Fin 2) 1 + Finsupp.single (0 : Fin 2) 1 = e := by
        ext j; fin_cases j
        · simp only [Fin.zero_eta, add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_same]
          omega
        · simp
      have he0 : ((e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 : R) + 1 = (e 0 : R) := by
        have hnat : (e - Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 + 1 = e 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← hnat, Nat.cast_add, Nat.cast_one]
      rw [hadd, he0, mul_comm]
    · simp only [hmem, ↓reduceIte]
      have he0 : e 0 = 0 := by simpa using hmem
      simp [he0]
  have h1 : (if (1 : Fin 2) ∈ e.support then
      (MvPolynomial.pderiv 1 Q).coeff (e - Finsupp.single (1 : Fin 2) 1) else 0) =
      (e 1 : R) * Q.coeff e := by
    by_cases hmem : (1 : Fin 2) ∈ e.support
    · simp only [hmem, ↓reduceIte]
      rw [MvPolynomial.coeff_pderiv]
      have hpos : 1 ≤ e 1 :=
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem))
      have hadd : e - Finsupp.single (1 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 = e := by
        ext j; fin_cases j
        · simp
        · simp only [Fin.mk_one, add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_same]
          omega
      have he1 : ((e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 : R) + 1 = (e 1 : R) := by
        have hnat : (e - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 + 1 = e 1 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
        rw [← hnat, Nat.cast_add, Nat.cast_one]
      rw [hadd, he1, mul_comm]
    · simp only [hmem, ↓reduceIte]
      have he1 : e 1 = 0 := by simpa using hmem
      simp [he1]
  rw [h0, h1, ← add_mul]
  by_cases hc : Q.coeff e = 0
  · simp [hc]
  · have hdeg := hQ hc
    rw [fin2_deg_eq_sum] at hdeg
    have hcast : ((e 0 : R) + (e 1 : R)) = (m : R) := by rw [← hdeg, Nat.cast_add]
    rw [hcast]

private lemma pderiv_bin_isHomogeneous {R : Type*} [CommRing R] {m : ℕ} {Q : BinPoly R}
    (hQ : Q.IsHomogeneous (m + 1)) (j : Fin 2) :
    (MvPolynomial.pderiv j Q).IsHomogeneous m := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have hne : Q.coeff (e + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul he
  have hd := hQ hne
  rw [fin2_deg_eq_sum] at hd ⊢
  fin_cases j
  · simp only [Fin.zero_eta, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), add_zero] at hd
    omega
  · simp only [Fin.mk_one, add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hd
    omega

private lemma binLift_isHomogeneous (v : Fin 3 → Poly3) {r : ℕ} {B : BinPoly Poly3}
    (hB : B.IsHomogeneous r) : (binLift v B).IsHomogeneous r := by
  have hX0 : (binLift v (MvPolynomial.X 0)).IsHomogeneous 1 := by
    change (MvPolynomial.aeval ![alphaPoly v 1, -alphaPoly v 0] (MvPolynomial.X 0)).IsHomogeneous 1
    rw [MvPolynomial.aeval_X]
    change (alphaPoly v 1).IsHomogeneous 1
    rw [alphaPoly_one]
    have h1 : (MvPolynomial.C (v 2) * MvPolynomial.X (0 : Fin 3)).IsHomogeneous 1 := by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (v 2)).mul
        (MvPolynomial.isHomogeneous_X Poly3 (0 : Fin 3))
    have h2 : (MvPolynomial.C (v 0) * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 1 := by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (v 0)).mul
        (MvPolynomial.isHomogeneous_X Poly3 (2 : Fin 3))
    exact h1.sub h2
  have hX1 : (binLift v (MvPolynomial.X 1)).IsHomogeneous 1 := by
    change (MvPolynomial.aeval ![alphaPoly v 1, -alphaPoly v 0] (MvPolynomial.X 1)).IsHomogeneous 1
    rw [MvPolynomial.aeval_X]
    change (-alphaPoly v 0).IsHomogeneous 1
    rw [alphaPoly_zero]
    have h1 : (MvPolynomial.C (v 1) * MvPolynomial.X (2 : Fin 3)).IsHomogeneous 1 := by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (v 1)).mul
        (MvPolynomial.isHomogeneous_X Poly3 (2 : Fin 3))
    have h2 : (MvPolynomial.C (v 2) * MvPolynomial.X (1 : Fin 3)).IsHomogeneous 1 := by
      simpa only [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (v 2)).mul
        (MvPolynomial.isHomogeneous_X Poly3 (1 : Fin 3))
    exact (h1.sub h2).neg
  have hC : ∀ p : Poly3, binLift v (MvPolynomial.C p) = MvPolynomial.C p := fun p ↦ by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  rw [binPoly_as_binMonom_sum hB, map_sum]
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ ↦ ?_
  rw [map_mul, hC, map_mul, map_pow, map_pow]
  have hp0 := hX0.pow i.val
  have hp1 := hX1.pow (r - i.val)
  have hprod : (binLift v (MvPolynomial.X 0) ^ i.val *
      binLift v (MvPolynomial.X 1) ^ (r - i.val)).IsHomogeneous r := by
    have := hp0.mul hp1
    rwa [one_mul, one_mul, Nat.add_sub_of_le (by omega)] at this
  simpa using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul hprod

private lemma exists_vecMul_eq_zero_of_det_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι Poly3} (hdet : M.det = 0) :
    ∃ w : ι → Poly3, w ≠ 0 ∧ Matrix.vecMul w M = 0 := by
  classical
  let K := FractionRing Poly3
  let φ : Poly3 →+* K := algebraMap Poly3 K
  have hdetK : (M.map φ).det = 0 := by
    change (φ.mapMatrix M).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨wK, hwK0, hwK_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdetK
  have hfrac : ∀ x : ι, ∃ (num : Poly3) (den : nonZeroDivisors Poly3),
      φ num = wK x * φ (den : Poly3) := fun x ↦ by
    obtain ⟨⟨num, den⟩, hmk⟩ := IsLocalization.mk'_surjective (nonZeroDivisors Poly3) (wK x)
    refine ⟨num, den, ?_⟩
    dsimp only at hmk
    rw [← hmk, mul_comm]
    exact (IsLocalization.mk'_spec' K num den).symm
  choose num den hnd using hfrac
  let Dcom : Poly3 := ∏ y : ι, (den y : Poly3)
  have hDcom_ne : Dcom ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y _ ↦
    nonZeroDivisors.ne_zero (den y).property
  let w : ι → Poly3 := fun x ↦ num x * ∏ y ∈ Finset.univ.erase x, (den y : Poly3)
  have hφw : ∀ x : ι, φ (w x) = φ Dcom * wK x := fun x ↦ by
    have hsplit : Dcom = (den x : Poly3) * ∏ y ∈ Finset.univ.erase x, (den y : Poly3) :=
      (Finset.mul_prod_erase Finset.univ (fun y ↦ (den y : Poly3)) (Finset.mem_univ x)).symm
    dsimp only [w]
    rw [map_mul, hnd x, hsplit, map_mul]
    ring
  refine ⟨w, ?_, ?_⟩
  · intro hw0
    apply hwK0; ext x
    have h0 : φ (w x) = 0 := by rw [hw0]; simp
    rw [hφw x] at h0
    have hφD_ne : φ Dcom ≠ 0 := by
      intro h; exact hDcom_ne (IsFractionRing.injective Poly3 K (by rw [map_zero]; exact h))
    exact (mul_eq_zero.mp h0).resolve_left hφD_ne
  · funext col
    apply IsFractionRing.injective Poly3 K
    change φ (Matrix.vecMul w M col) = φ 0
    rw [Matrix.vecMul, dotProduct, map_sum, map_zero]
    have hsum : ∑ x : ι, φ (w x * M x col) = φ Dcom * Matrix.vecMul wK (M.map φ) col := by
      rw [Matrix.vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_mul, hφw x, Matrix.map_apply]; ring
    rw [hsum, hwK_mul, Pi.zero_apply, mul_zero]

private lemma det_sylvMat_binRestrict_ne_zero {n : ℕ} {P : SymPoly}
    (hirr : Irreducible P) (hP : P.IsHomogeneous (n + 2))
    (hE : eulerDeriv MvPolynomial.X P = 0) :
    (sylvMat n (binRestrict P)).det ≠ 0 := by
  let Q : BinPoly Poly3 := binRestrict P
  have hP0 : P ≠ 0 := hirr.ne_zero
  have hQ_hom : Q.IsHomogeneous (n + 2) := binRestrict_isHomogeneous hP
  have hQ0 : Q ≠ 0 := by
    intro h0
    have hlift := lift_eq_of_eulerDeriv (MvPolynomial.X_ne_zero 2) hP hE
    change MvPolynomial.C (MvPolynomial.X 2 ^ (n + 2)) * P = binLift MvPolynomial.X Q at hlift
    rw [h0, map_zero] at hlift
    exact (mul_ne_zero (MvPolynomial.C_ne_zero.mpr (pow_ne_zero _ (MvPolynomial.X_ne_zero 2)))
      hP0) hlift
  intro hdet0
  obtain ⟨w, hw0, hw_mul⟩ := exists_vecMul_eq_zero_of_det_eq_zero hdet0
  let U : BinPoly Poly3 := ∑ r : Fin (n + 1),
    MvPolynomial.C (w (Sum.inl r)) * (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val))
  let V : BinPoly Poly3 := ∑ r : Fin (n + 1),
    MvPolynomial.C (w (Sum.inr r)) * (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val))
  have hmon_hom : ∀ (c : Poly3) (r : Fin (n + 1)),
      (MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ r.val *
        MvPolynomial.X 1 ^ (n - r.val))).IsHomogeneous n := fun c r ↦ by
    have h0 := (MvPolynomial.isHomogeneous_X Poly3 (0 : Fin 2)).pow r.val
    have h1 := (MvPolynomial.isHomogeneous_X Poly3 (1 : Fin 2)).pow (n - r.val)
    have h01 : ((MvPolynomial.X (0 : Fin 2) ^ r.val *
        MvPolynomial.X 1 ^ (n - r.val) : BinPoly Poly3)).IsHomogeneous n := by
      have := h0.mul h1; rwa [one_mul, one_mul, Nat.add_sub_of_le (by omega)] at this
    simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul h01
  have hU_hom : U.IsHomogeneous n :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun r _ ↦ hmon_hom _ r
  have hV_hom : V.IsHomogeneous n :=
    MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun r _ ↦ hmon_hom _ r
  have hmon_coeff : ∀ (f : Fin (n + 1) → Poly3) (r₀ : Fin (n + 1)),
      (∑ r : Fin (n + 1), MvPolynomial.C (f r) *
        (MvPolynomial.X (0 : Fin 2) ^ r.val * MvPolynomial.X 1 ^ (n - r.val))).coeff
        (binMonom n r₀) = f r₀ := fun f r₀ ↦ by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single r₀]
    · have hmon : MvPolynomial.C (f r₀) *
          (MvPolynomial.X (0 : Fin 2) ^ r₀.val * MvPolynomial.X 1 ^ (n - r₀.val)) =
          MvPolynomial.monomial (binMonom n r₀) (f r₀) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, binMonom_zero, binMonom_one]
      rw [hmon, MvPolynomial.coeff_monomial]
      simp only [↓reduceIte]
    · intro r _ hne
      have hmon : MvPolynomial.C (f r) *
          (MvPolynomial.X (0 : Fin 2) ^ r.val * MvPolynomial.X 1 ^ (n - r.val)) =
          MvPolynomial.monomial (binMonom n r) (f r) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_two, binMonom_zero, binMonom_one]
      have hne_m : binMonom n r₀ ≠ binMonom n r := fun h ↦ hne (binMonom_injective n h.symm)
      rw [hmon, MvPolynomial.coeff_monomial]
      simp only [hne_m, ↓reduceIte]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hUV_ne : U ≠ 0 ∨ V ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hw0
    cases x with
    | inl r =>
      left; intro hU0
      have hc := congrArg (fun B : BinPoly Poly3 ↦ B.coeff (binMonom n r)) hU0
      rw [hmon_coeff (fun r ↦ w (Sum.inl r)) r, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      exact hx hc
    | inr r =>
      right; intro hV0
      have hc := congrArg (fun B : BinPoly Poly3 ↦ B.coeff (binMonom n r)) hV0
      rw [hmon_coeff (fun r ↦ w (Sum.inr r)) r, AddMonoidAlgebra.coeff_zero,
        zero_apply] at hc
      exact hx hc
  have hsyz_hom : (U * MvPolynomial.pderiv 0 Q +
      V * MvPolynomial.pderiv 1 Q).IsHomogeneous (2 * n + 1) := by
    have h1 := hU_hom.mul (pderiv_bin_isHomogeneous hQ_hom 0)
    have h2 := hV_hom.mul (pderiv_bin_isHomogeneous hQ_hom 1)
    rw [show n + (n + 1) = 2 * n + 1 by omega] at h1 h2
    exact h1.add h2
  have hsyz : U * MvPolynomial.pderiv 0 Q + V * MvPolynomial.pderiv 1 Q = 0 := by
    rw [binPoly_as_binMonom_sum hsyz_hom]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    let col : Fin (n + 1) ⊕ Fin (n + 1) := (sumEquiv n).symm c
    have hc_eq : sumEquiv n col = c := Equiv.apply_symm_apply _ c
    have hcoeff0 : (U * MvPolynomial.pderiv 0 Q + V * MvPolynomial.pderiv 1 Q).coeff
        (binMonom (2 * n + 1) c) = 0 := by
      rw [← hc_eq]
      have hU_mul : U * MvPolynomial.pderiv 0 Q = ∑ r : Fin (n + 1),
          MvPolynomial.C (w (Sum.inl r)) *
            (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
              MvPolynomial.pderiv 0 Q) := by
        dsimp only [U]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      have hV_mul : V * MvPolynomial.pderiv 1 Q = ∑ r : Fin (n + 1),
          MvPolynomial.C (w (Sum.inr r)) *
            (MvPolynomial.X 0 ^ r.val * MvPolynomial.X 1 ^ (n - r.val) *
              MvPolynomial.pderiv 1 Q) := by
        dsimp only [V]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [AddMonoidAlgebra.coeff_add, add_apply, hU_mul, hV_mul, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_sum]
      have hwm := congrFun hw_mul col
      rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Pi.zero_apply] at hwm
      rw [← hwm]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul]; rfl
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [MvPolynomial.coeff_C_mul]; rfl
    rw [hcoeff0, map_zero, zero_mul]
  have hkill_of_prod : ∀ {W A B : BinPoly Poly3}, W ≠ 0 →
      A.IsHomogeneous (n + 1) → B.IsHomogeneous (n + 1) →
      ((n + 2 : ℕ) : BinPoly Poly3) * W * Q = A * B → False := by
    intro W A B hW0 hA_hom hB_hom hrel
    have hn2_ne : ((n + 2 : ℕ) : BinPoly Poly3) ≠ 0 := by
      rw [show ((n + 2 : ℕ) : BinPoly Poly3) =
          MvPolynomial.C (MvPolynomial.C ((n + 2 : ℕ) : ℂ)) by rw [map_natCast, map_natCast]]
      exact MvPolynomial.C_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr
        (by omega)))
    have hAB_ne : A * B ≠ 0 := by
      rw [← hrel]; exact mul_ne_zero (mul_ne_zero hn2_ne hW0) hQ0
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB_ne
    have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB_ne
    have hlift_rel := congrArg (binLift MvPolynomial.X) hrel
    rw [map_mul, map_mul, map_mul] at hlift_rel
    have hliftQ := lift_eq_of_eulerDeriv (MvPolynomial.X_ne_zero 2) hP hE
    change MvPolynomial.C (MvPolynomial.X 2 ^ (n + 2)) * P = binLift MvPolynomial.X Q at hliftQ
    rw [← hliftQ] at hlift_rel
    have hPdvd : P ∣ binLift MvPolynomial.X A * binLift MvPolynomial.X B :=
      ⟨binLift MvPolynomial.X ((n + 2 : ℕ) : BinPoly Poly3) * binLift MvPolynomial.X W *
        MvPolynomial.C (MvPolynomial.X 2 ^ (n + 2)), by linear_combination -hlift_rel⟩
    have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    have hcontra_deg : ∀ {F : BinPoly Poly3}, F ≠ 0 → F.IsHomogeneous (n + 1) →
        P ∣ binLift MvPolynomial.X F → False := by
      intro F hF0 hF_hom ⟨R, hR⟩
      have hFL0 : binLift MvPolynomial.X F ≠ 0 := by
        intro h0
        have hbr := congrArg binRestrict h0
        rw [binRestrict_binLift MvPolynomial.X hF_hom, map_zero] at hbr
        exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr
          (pow_ne_zero _ (MvPolynomial.X_ne_zero 2))) hF0 hbr
      have hR0 : R ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hR; exact hFL0 hR
      obtain ⟨a, b, hab, ha, _⟩ := isHomogeneous_of_mul hP0 hR0
        (hR ▸ binLift_isHomogeneous MvPolynomial.X hF_hom)
      have ha_eq := isHomogeneous_unique' hP0 ha hP
      omega
    rcases hprime.dvd_or_dvd hPdvd with hA | hB
    · exact hcontra_deg hA0 hA_hom hA
    · exact hcontra_deg hB0 hB_hom hB
  have heuler := bin_euler_identity hQ_hom
  have hX1U_hom : (MvPolynomial.X 1 * U - MvPolynomial.X 0 * V).IsHomogeneous (n + 1) := by
    have h1 := (MvPolynomial.isHomogeneous_X Poly3 (1 : Fin 2)).mul hU_hom
    have h2 := (MvPolynomial.isHomogeneous_X Poly3 (0 : Fin 2)).mul hV_hom
    rw [show 1 + n = n + 1 by omega] at h1 h2
    exact h1.sub h2
  have hX0V_hom : (MvPolynomial.X 0 * V - MvPolynomial.X 1 * U).IsHomogeneous (n + 1) := by
    have h1 := (MvPolynomial.isHomogeneous_X Poly3 (0 : Fin 2)).mul hV_hom
    have h2 := (MvPolynomial.isHomogeneous_X Poly3 (1 : Fin 2)).mul hU_hom
    rw [show 1 + n = n + 1 by omega] at h1 h2
    exact h1.sub h2
  rcases hUV_ne with hU0 | hV0
  · exact hkill_of_prod hU0 hX1U_hom (pderiv_bin_isHomogeneous hQ_hom 1)
      (by linear_combination MvPolynomial.X 0 * hsyz + U * heuler)
  · exact hkill_of_prod hV0 hX0V_hom (pderiv_bin_isHomogeneous hQ_hom 0)
      (by linear_combination MvPolynomial.X 1 * hsyz + V * heuler)

private noncomputable def cycFrame : LinearFrame ![0, 1, 0] where
  M := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  B := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  mul_MB := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  mul_BM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  row0 := fun j ↦ by fin_cases j <;> rfl

private noncomputable def zFrame : LinearFrame ![0, 0, 1] where
  M := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  B := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]
  mul_MB := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  mul_BM := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  row0 := fun j ↦ by fin_cases j <;> rfl

private lemma elim_k_ge_two {d D n : ℕ} (A : LineArrangementForms d) {P : SymPoly}
    (hirr : Irreducible P) (hbi : IsBiHomog P D (n + 2))
    (hE : eulerDeriv MvPolynomial.X P = 0)
    (hT : orbifoldTwist A D (n + 2) P < 0) : False := by
  let Δ : Poly3 := (sylvMat n (binRestrict P)).det
  have hΔ_ne : Δ ≠ 0 := det_sylvMat_binRestrict_ne_zero hirr hbi.1 hE
  have hΔ_hom : Δ.IsHomogeneous ((2 * n + 2) * D) :=
    det_sylvMat_isHomogeneous fun e ↦ by rw [binRestrict_coeff]; exact hbi.2 _
  have hcyc_form2 : cycFrame.form 2 = MvPolynomial.X 0 := by
    change linearFormPoly (cycFrame.M 2) = MvPolynomial.X 0
    rw [linearFormPoly_def]; simp [cycFrame]
  have hcyc_det : cycFrame.M.det = 1 := by
    simp [cycFrame, Matrix.det_fin_three]
  have hz_form0 : zFrame.form 0 = MvPolynomial.X 2 := by
    rw [LinearFrame.form_zero, linearFormPoly_def]; simp
  have hX2_dvd_Δ : MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) ∣ Δ := by
    have htr := det_sylvMat_frame_transform cycFrame n hbi.1 hE
    rw [hcyc_form2, hcyc_det, one_pow, map_one, one_mul] at htr
    have hdvd_mul : MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) ∣
        MvPolynomial.X 0 ^ ((n + 2) * (n + 1)) * Δ := by
      rw [htr]; exact dvd_mul_right _ _
    have hcancel : ∀ r : ℕ, MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) ∣
        MvPolynomial.X 0 ^ r * Δ → MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) ∣ Δ := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        intro h
        apply ih
        rw [pow_succ', mul_assoc] at h
        exact X_pow_dvd_of_mul_X (by decide : (2 : Fin 3) ≠ 0) h
    exact hcancel ((n + 2) * (n + 1)) hdvd_mul
  have hz_val : (n + 2) * (n + 1) ≤ frameVal zFrame Δ := by
    rw [← form0_pow_dvd_iff_le_frameVal zFrame hΔ_ne, hz_form0]
    exact hX2_dvd_Δ
  have hi_bound : ∀ i : Fin d,
      ((n + 1 : ℕ) : ℤ) * (2 * frameWeight (linearFrameWithX2 (A.not_Z i)) d (n + 2) P +
        3 * ((n + 2 : ℕ) : ℤ)) ≤
      (d : ℤ) * (frameVal (linearFrameWithX2 (A.not_Z i)) Δ : ℤ) := by
    intro i
    let F := linearFrameWithX2 (A.not_Z i)
    have htr := det_sylvMat_frame_transform F n hbi.1 hE
    rw [linearFrameWithX2_form_two (A.not_Z i)] at htr
    have hX2_ne : (MvPolynomial.X 2 : Poly3) ^ ((n + 2) * (n + 1)) ≠ 0 :=
      pow_ne_zero _ (MvPolynomial.X_ne_zero 2)
    have hΔ_eq : Δ = MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
        (sylvMat n (binRestrict (symSubst F.B P))).det := by
      apply mul_left_cancel₀ hX2_ne
      calc MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) * Δ
          = MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
              MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) *
              (sylvMat n (binRestrict (symSubst F.B P))).det := htr
        _ = MvPolynomial.X 2 ^ ((n + 2) * (n + 1)) *
              (MvPolynomial.C (F.M.det ^ ((n + 2) * (n + 1))) *
                (sylvMat n (binRestrict (symSubst F.B P))).det) := by ring
    have hdetF_ne : (sylvMat n (binRestrict (symSubst F.B P))).det ≠ 0 := by
      intro h0; apply hΔ_ne; rw [hΔ_eq, h0, mul_zero]
    have hMdet_ne : F.M.det ^ ((n + 2) * (n + 1)) ≠ 0 := by
      have h1 : F.M.det * F.B.det = 1 := by rw [← Matrix.det_mul, F.mul_MB, Matrix.det_one]
      exact pow_ne_zero _ (left_ne_zero_of_mul_eq_one h1)
    have hval_eq : frameVal F Δ =
        frameVal F (sylvMat n (binRestrict (symSubst F.B P))).det := by
      rw [hΔ_eq, frameVal_mul F (MvPolynomial.C_ne_zero.mpr hMdet_ne) hdetF_ne,
        frameVal_C_ne_zero F hMdet_ne, zero_add]
    rw [hval_eq]
    exact frameWeight_le_frameVal_det_sylvMat F d n hdetF_ne
  let forms' : Fin (d + 1) → (Fin 3 → ℂ) := Fin.cons ![0, 0, 1] A.forms
  let frames' : ∀ j : Fin (d + 1), LinearFrame (forms' j) :=
    Fin.cases zFrame (fun i ↦ linearFrameWithX2 (A.not_Z i))
  have hne' : ∀ j : Fin (d + 1), forms' j ≠ 0 := by
    intro j; refine Fin.cases ?_ (fun i ↦ A.ne_zero i) j
    intro h0; simpa [forms'] using congr_fun h0 2
  have hind' : ∀ j₁ j₂ : Fin (d + 1), j₁ ≠ j₂ →
      ∀ c : ℂ, c • forms' j₁ ≠ forms' j₂ := by
    intro j₁ j₂ hij c hsmul
    cases j₁ using Fin.cases with
    | zero =>
      cases j₂ using Fin.cases with
      | zero => exact hij rfl
      | succ i₂ =>
        rcases A.not_Z i₂ with h0 | h1
        · have h := congr_fun hsmul 0
          simp only [Pi.smul_apply, smul_eq_mul, forms', Fin.cons_zero, Fin.cons_succ,
            Matrix.cons_val_zero, mul_zero] at h
          exact h0 h.symm
        · have h := congr_fun hsmul 1
          simp only [Pi.smul_apply, smul_eq_mul, forms', Fin.cons_zero, Fin.cons_succ,
            Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at h
          exact h1 h.symm
    | succ i₁ =>
      cases j₂ using Fin.cases with
      | zero =>
        have hc2 : c * A.forms i₁ 2 = 1 := by simpa [forms'] using congr_fun hsmul 2
        have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hc2
        rcases A.not_Z i₁ with h0 | h1
        · have h := congr_fun hsmul 0
          simp only [Pi.smul_apply, smul_eq_mul, forms', Fin.cons_zero, Fin.cons_succ,
            Matrix.cons_val_zero] at h
          exact h0 ((mul_eq_zero.mp h).resolve_left hc0)
        · have h := congr_fun hsmul 1
          simp only [Pi.smul_apply, smul_eq_mul, forms', Fin.cons_zero, Fin.cons_succ,
            Matrix.cons_val_one, Matrix.cons_val_zero] at h
          exact h1 ((mul_eq_zero.mp h).resolve_left hc0)
      | succ i₂ =>
        exact A.pairwise_indep i₁ i₂ (fun h ↦ hij (congrArg Fin.succ h)) c hsmul
  have hsum_val := sum_frameVal_le_deg hne' hind' frames' hΔ_ne hΔ_hom
  rw [Fin.sum_univ_succ] at hsum_val
  have hsum_val' : frameVal zFrame Δ +
      ∑ i : Fin d, frameVal (linearFrameWithX2 (A.not_Z i)) Δ ≤ (2 * n + 2) * D := hsum_val
  have hsum_val_z : (frameVal zFrame Δ : ℤ) +
      ∑ i : Fin d, (frameVal (linearFrameWithX2 (A.not_Z i)) Δ : ℤ) ≤
      ((2 * n + 2 : ℕ) : ℤ) * (D : ℤ) := by exact_mod_cast hsum_val'
  have hz_val_z : (((n + 2) * (n + 1) : ℕ) : ℤ) ≤ (frameVal zFrame Δ : ℤ) := by
    exact_mod_cast hz_val
  have hsum_w := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hi_bound i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum_w
  rw [orbifoldTwist_def] at hT
  have hd_nn : (0 : ℤ) ≤ (d : ℤ) := Int.natCast_nonneg d
  have hmul_sum : (d : ℤ) * ((frameVal zFrame Δ : ℤ) +
      ∑ i : Fin d, (frameVal (linearFrameWithX2 (A.not_Z i)) Δ : ℤ)) ≤
      (d : ℤ) * (((2 * n + 2 : ℕ) : ℤ) * (D : ℤ)) :=
    mul_le_mul_of_nonneg_left hsum_val_z hd_nn
  have hmul_z : (d : ℤ) * (((n + 2) * (n + 1) : ℕ) : ℤ) ≤
      (d : ℤ) * (frameVal zFrame Δ : ℤ) :=
    mul_le_mul_of_nonneg_left hz_val_z hd_nn
  have hcomb : 0 ≤ 2 * ((n + 1 : ℕ) : ℤ) *
      ((d : ℤ) * ((D : ℤ) - 2 * ((n + 2 : ℕ) : ℤ)) -
        ∑ i : Fin d, frameWeight (linearFrameWithX2 (A.not_Z i)) d (n + 2) P) := by
    push_cast at hmul_sum hmul_z hsum_w ⊢
    linarith
  have hpos : (0 : ℤ) < 2 * ((n + 1 : ℕ) : ℤ) := by positivity
  nlinarith

/-- **Langer's balanced quadratic multiplicity bound**: for any complex projective line arrangement
`A` of `d ≥ 3` lines in general position satisfying `3 m(p) ≤ 2 d` at every singular point `p`,
`4 d² ≤ 3 ∑_{p ∈ A.pts} m(p)²`. -/
theorem balanced_sum_sq_ge {d : ℕ} (A : LineArrangementForms d)
    (hbal : ∀ p ∈ A.pts, 3 * A.mult p ≤ 2 * d) :
    4 * (d : ℤ) ^ 2 ≤ 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨D, k, P, hirr, hbi, hE, hT⟩ := exists_irreducible_neg_twist A hlt
  match k with
  | 0 => exact elim_k_zero A hirr.ne_zero hbi hT
  | 1 => exact elim_k_one A hbal hirr hbi hE hT
  | n + 2 => exact elim_k_ge_two A hirr hbi hE hT

end Projectivization

end
