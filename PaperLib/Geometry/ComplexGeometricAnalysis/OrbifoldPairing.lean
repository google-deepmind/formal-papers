/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSection
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldBound
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldEuler
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCoker
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFiltration
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldSym
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldDual
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldTwisted
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldCech
public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldComplex

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-Dual Pairing, `H²` Upper Bound, and Existence of Sections in Degree `-1`

Constructs the injective `ℂ`-linear pairing
`dualHomToSubmodule : GradedP2Hom (H_n) (twistedPoly (-3)) →ₗ[ℂ] (H_n)_{d - 3}`
for `n = m d` (`H_n = orbifoldSubmodule A n`), proves `h²(H_n) ≤ dim_ℂ (H_n)_{d - 3}` via
Serre duality, and combines the Euler characteristic lower bound with the `H⁰` and `H²`
upper bounds to obtain a nonzero section in `(H_n)_{-1}` whenever `3 ∑ r_p² < 4 d²`.
-/

@[expose] public section

namespace Projectivization

open PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Parabolic weight pairing for Koszul frame monomials -/

private def HasForm0Weight (L : Poly3) (w : ℕ) (P : SymPoly) : Prop :=
  ∀ e : Fin 3 →₀ ℕ, L ^ (w - e 0) ∣ P.coeff e

private lemma hasForm0Weight_mul {L : Poly3} {w₁ w₂ : ℕ} {P Q : SymPoly}
    (hP : HasForm0Weight L w₁ P) (hQ : HasForm0Weight L w₂ Q) :
    HasForm0Weight L (w₁ + w₂) (P * Q) := by
  intro e
  rw [MvPolynomial.coeff_mul]
  refine Finset.dvd_sum fun x hx ↦ ?_
  have hsum : x.1 0 + x.2 0 = e 0 := by
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hx)
    simpa using this
  have hle : (w₁ + w₂) - e 0 ≤ (w₁ - x.1 0) + (w₂ - x.2 0) := by omega
  exact (pow_dvd_pow L hle).trans (by rw [pow_add]; exact mul_dvd_mul (hP x.1) (hQ x.2))

private lemma hasForm0Weight_pow {L : Poly3} {w : ℕ} {P : SymPoly}
    (hP : HasForm0Weight L w P) (k : ℕ) : HasForm0Weight L (k * w) (P ^ k) := by
  induction k with
  | zero =>
    intro e; simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasForm0Weight_mul ih hP

private lemma hasForm0Weight_alphaPoly {a : Fin 3 → ℂ} (F : LinearFrame a) :
    HasForm0Weight (F.form 0) 0 (alphaPoly F.form 0) ∧
    HasForm0Weight (F.form 0) 1 (alphaPoly F.form 1) ∧
    HasForm0Weight (F.form 0) 1 (alphaPoly F.form 2) := by
  refine ⟨fun e ↦ by simp, fun e ↦ ?_, fun e ↦ ?_⟩
  · by_cases h0 : e 0 = 0
    · rw [h0, Nat.sub_zero, pow_one, alphaPoly_one, AddMonoidAlgebra.coeff_sub,
        sub_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      have hne0 : e ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [h0] at this
      simp only [hne0, ↓reduceIte, mul_zero, zero_sub]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    · have : 1 - e 0 = 0 := by omega
      rw [this, pow_zero]; exact one_dvd _
  · by_cases h0 : e 0 = 0
    · rw [h0, Nat.sub_zero, pow_one, alphaPoly_two, AddMonoidAlgebra.coeff_sub,
        sub_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      have hne0 : e ≠ Finsupp.single (0 : Fin 3) 1 := by
        intro h; have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h; simp [h0] at this
      simp only [hne0, ↓reduceIte, mul_zero, sub_zero]
      exact dvd_mul_right _ _
    · have : 1 - e 0 = 0 := by omega
      rw [this, pow_zero]; exact one_dvd _

private lemma frameCoeff_frameAlphaMonom_dvd {a : Fin 3 → ℂ} (F : LinearFrame a) (n : ℕ)
    (jdx kdx : TriIndex (2 * n)) :
    F.form 0 ^ ((2 * n - triA jdx) - triA kdx) ∣
      frameCoeff F (frameAlphaMonom F n jdx) kdx := by
  obtain ⟨h0, h1, h2⟩ := hasForm0Weight_alphaPoly F
  have hw := hasForm0Weight_mul
    (hasForm0Weight_mul (hasForm0Weight_pow h0 (triA jdx)) (hasForm0Weight_pow h1 (triB jdx)))
    (hasForm0Weight_pow h2 (triC jdx))
  have heq : triA jdx * 0 + triB jdx * 1 + triC jdx * 1 = 2 * n - triA jdx := by
    have := triA_add_triB_add_triC jdx; omega
  rw [heq] at hw
  rw [frameCoeff_frameAlphaMonom, alphaMonomPoly_def, symCoeff_def, Algebra.smul_def]
  have hdvd := hw (triExp (2 * n) kdx)
  rw [triExp_zero] at hdvd
  exact dvd_mul_of_dvd_right hdvd _

private lemma orbifoldExp_le_six_mul {d m : ℕ} (hd : 3 ≤ d) (u : Fin (2 * (m * d) + 1)) :
    orbifoldExp (2 * (m * d)) 3 d u ≤ 6 * m := by
  rw [orbifoldExp_def]
  have hdiv := Nat.div_add_mod (3 * (2 * (m * d) - u.val) + d - 1) d
  have hsub : 2 * (m * d) - u.val ≤ 2 * (m * d) := Nat.sub_le _ _
  have hassoc : 3 * (2 * (m * d)) = 6 * m * d := by ring
  by_contra hgt; push Not at hgt
  have hmul1 : d * (6 * m + 1) ≤ d * ((3 * (2 * (m * d) - u.val) + d - 1) / d) :=
    Nat.mul_le_mul_left d hgt
  have hmul2 : d * (6 * m + 1) = 6 * m * d + d := by ring
  omega

private lemma orbifoldExp_pairing_ineq {d m : ℕ} (hd : 3 ≤ d)
    (u v : Fin (2 * (m * d) + 1)) :
    orbifoldExp (2 * (m * d)) 3 d v ≤
      (6 * m - (orbifoldExp (2 * (m * d)) 3 d u - 1)) + ((2 * (m * d) - u.val) - v.val) := by
  let a := orbifoldExp (2 * (m * d)) 3 d u
  let b := orbifoldExp (2 * (m * d)) 3 d v
  have ha_le : a ≤ 6 * m := orbifoldExp_le_six_mul hd u
  have hb_le : b ≤ 6 * m := orbifoldExp_le_six_mul hd v
  by_cases ha0 : a = 0
  · change b ≤ (6 * m - (a - 1)) + ((2 * (m * d) - u.val) - v.val)
    rw [ha0]; omega
  · have hda : d * (a - 1) + 1 ≤ 3 * (2 * (m * d) - u.val) := by
      have ha_def : a = (3 * (2 * (m * d) - u.val) + d - 1) / d := orbifoldExp_def _ _ _ _
      have hdiv := Nat.div_add_mod (3 * (2 * (m * d) - u.val) + d - 1) d
      rw [← ha_def] at hdiv
      have hmod : (3 * (2 * (m * d) - u.val) + d - 1) % d < d := Nat.mod_lt _ (by omega)
      have h1 : d * (a - 1) + d = d * a := by
        calc d * (a - 1) + d = d * ((a - 1) + 1) := by ring
          _ = d * a := by rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha0)]
      omega
    have hkey : 3 * (2 * (m * d) - v.val) ≤
        d * ((6 * m - (a - 1)) + ((2 * (m * d) - u.val) - v.val)) := by
      have h6md : d * (6 * m - (a - 1)) + d * (a - 1) = 6 * (m * d) := by
        calc d * (6 * m - (a - 1)) + d * (a - 1)
            = d * ((6 * m - (a - 1)) + (a - 1)) := by ring
          _ = d * (6 * m) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 6 * (m * d) := by ring
      by_cases hv : v.val ≤ 2 * (m * d) - u.val
      · have h3d : 3 * ((2 * (m * d) - u.val) - v.val) ≤ d * ((2 * (m * d) - u.val) - v.val) :=
          Nat.mul_le_mul_right _ hd
        rw [mul_add]; omega
      · rw [mul_add]; omega
    change b ≤ (6 * m - (a - 1)) + ((2 * (m * d) - u.val) - v.val)
    by_contra hgt; push Not at hgt
    have hb_def : b = (3 * (2 * (m * d) - v.val) + d - 1) / d := orbifoldExp_def _ _ _ _
    have hdiv := Nat.div_add_mod (3 * (2 * (m * d) - v.val) + d - 1) d
    rw [← hb_def] at hdiv
    have hmul : d * ((6 * m - (a - 1)) + ((2 * (m * d) - u.val) - v.val) + 1) ≤ d * b :=
      Nat.mul_le_mul_left d hgt
    rw [mul_add, mul_one] at hmul
    omega

/-! ### Part 2: Constructing the self-dual evaluation map `dualHomToSubmodule` -/

private lemma arrPoly_pow_actHomog_mem {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    (k : ℤ) (f : (E0 (m * d)).piece k) :
    (E0 (m * d)).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) k f ∈
      (orbifoldSubmodule A (m * d)).sub (k + (6 * m * d : ℕ)) := by
  rw [mem_orbifoldSubmodule_iff]
  intro i
  let F := linearFrameWithX2 (A.not_Z i)
  rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero i) F (2 * (m * d)) 3 d]
  intro idx
  have hhom : (arrPoly A ^ (6 * m)).IsHomogeneous (6 * m * d) := by
    simpa [mul_comm] using (arrPoly_isHomogeneous A).pow (6 * m)
  change F.form 0 ^ _ ∣ frameCoeff F _ idx
  rw [frameCoeff_actHomog F hhom]
  have hdvd1 : A.linePoly i ^ (6 * m) ∣ arrPoly A ^ (6 * m) := by
    rw [arrPoly_eq_mul_rest A i, mul_pow]; exact dvd_mul_right _ _
  have hle : orbifoldExp (2 * (m * d)) 3 d ⟨triA idx, Nat.lt_succ_of_le (by
      have := triA_add_triB_add_triC idx; omega)⟩ ≤ 6 * m :=
    orbifoldExp_le_six_mul A.hd _
  have hF0 : F.form 0 = A.linePoly i := LinearFrame.form_zero F
  rw [hF0]
  exact ((pow_dvd_pow (A.linePoly i) hle).trans hdvd1).trans (dvd_mul_right _ _)

private lemma arrPoly_pow_stdAlpha_mem {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    (idx : TriIndex (2 * (m * d))) :
    (E0 (m * d)).castPiece (by push_cast; ring : (-2 * ((m * d : ℕ) : ℤ)) + (6 * m * d : ℕ) =
        4 * ((m * d : ℕ) : ℤ))
      ((E0 (m * d)).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * ((m * d : ℕ) : ℤ))
        (stdAlphaMonom (m * d) idx)) ∈
      (orbifoldSubmodule A (m * d)).sub (4 * ((m * d : ℕ) : ℤ)) :=
  sub_castPiece_mem (orbifoldSubmodule A (m * d)) (by push_cast; ring)
    (arrPoly_pow_actHomog_mem A m (-2 * ((m * d : ℕ) : ℤ)) (stdAlphaMonom (m * d) idx))

private noncomputable def dualEvalGen {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    (idx : TriIndex (2 * (m * d))) :
    (orbifoldSubmodule A (m * d)).toModule.piece (4 * ((m * d : ℕ) : ℤ)) :=
  ⟨(E0 (m * d)).castPiece (by push_cast; ring)
      ((E0 (m * d)).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * ((m * d : ℕ) : ℤ))
        (stdAlphaMonom (m * d) idx)),
    arrPoly_pow_stdAlpha_mem A m idx⟩

private lemma dualEvalGen_syzygy {d : ℕ} (A : LineArrangementForms d) (m a b c : ℕ)
    (h : a + b + c + 1 = 2 * (m * d)) :
    (orbifoldSubmodule A (m * d)).toModule.act 0 (4 * ((m * d : ℕ) : ℤ))
        (dualEvalGen A m (mkTri (2 * (m * d)) (a + 1) b (by omega))) +
      (orbifoldSubmodule A (m * d)).toModule.act 1 (4 * ((m * d : ℕ) : ℤ))
        (dualEvalGen A m (mkTri (2 * (m * d)) a (b + 1) (by omega))) +
      (orbifoldSubmodule A (m * d)).toModule.act 2 (4 * ((m * d : ℕ) : ℤ))
        (dualEvalGen A m (mkTri (2 * (m * d)) a b (by omega))) = 0 := by
  let n := m * d
  apply Subtype.ext; apply Subtype.ext
  have hhom : (arrPoly A ^ (6 * m)).IsHomogeneous (6 * m * d) := by
    simpa [mul_comm] using (arrPoly_isHomogeneous A).pow (6 * m)
  have hval : ∀ (j : Fin 3) (idx : TriIndex (2 * n)),
      toSymPoly ((E0 n).act j (4 * (n : ℤ)) (dualEvalGen A m idx).val).val =
      MvPolynomial.C (arrPoly A ^ (6 * m)) *
        (MvPolynomial.C (MvPolynomial.X j) * alphaMonomPoly MvPolynomial.X n idx) := by
    intro j idx
    apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _)
      (by simpa using ((MvPolynomial.isHomogeneous_C (Fin 3) (arrPoly A ^ (6 * m))).mul
        ((MvPolynomial.isHomogeneous_C (Fin 3) (MvPolynomial.X j)).mul
          (alphaMonomPoly_isHomogeneous MvPolynomial.X n idx))))
    intro kdx
    rw [symCoeff_toSymPoly, E0_act_val]
    change MvPolynomial.X j * (((E0 n).castPiece _
      ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
        (stdAlphaMonom n idx))).val kdx).val = _
    rw [E0_castPiece_val, E0_actHomog_val n hhom,
      ← symCoeff_toSymPoly (stdAlphaMonom n idx).val, toSymPoly_stdAlphaMonom,
      symCoeff_def, symCoeff_def, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    ring
  have hsym : toSymPoly (((orbifoldSubmodule A n).toModule.act 0 (4 * (n : ℤ))
        (dualEvalGen A m (mkTri (2 * n) (a + 1) b (by omega))) +
      (orbifoldSubmodule A n).toModule.act 1 (4 * (n : ℤ))
        (dualEvalGen A m (mkTri (2 * n) a (b + 1) (by omega))) +
      (orbifoldSubmodule A n).toModule.act 2 (4 * (n : ℤ))
        (dualEvalGen A m (mkTri (2 * n) a b (by omega)))).val.val) = 0 := by
    change toSymPoly (((E0 n).act 0 (4 * (n : ℤ)) (dualEvalGen A m _).val).val +
      ((E0 n).act 1 (4 * (n : ℤ)) (dualEvalGen A m _).val).val +
      ((E0 n).act 2 (4 * (n : ℤ)) (dualEvalGen A m _).val).val) = 0
    rw [toSymPoly_add, toSymPoly_add, hval 0 _, hval 1 _, hval 2 _]
    have h012 : MvPolynomial.C (MvPolynomial.X 0) *
          alphaMonomPoly MvPolynomial.X n (mkTri (2 * n) (a + 1) b (by omega)) +
        MvPolynomial.C (MvPolynomial.X 1) *
          alphaMonomPoly MvPolynomial.X n (mkTri (2 * n) a (b + 1) (by omega)) +
        MvPolynomial.C (MvPolynomial.X 2) *
          alphaMonomPoly MvPolynomial.X n (mkTri (2 * n) a b (by omega)) =
        (MvPolynomial.C (MvPolynomial.X 0) * alphaPoly MvPolynomial.X 0 +
         MvPolynomial.C (MvPolynomial.X 1) * alphaPoly MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.X 2) * alphaPoly MvPolynomial.X 2) *
        (alphaPoly MvPolynomial.X 0 ^ a * alphaPoly MvPolynomial.X 1 ^ b *
          alphaPoly MvPolynomial.X 2 ^ c) := by
      simp only [alphaMonomPoly_def, triA_mkTri, triB_mkTri, triC_mkTri]
      have hc0 : 2 * n - (a + 1) - b = c := by omega
      have hc1 : 2 * n - a - (b + 1) = c := by omega
      have hc2 : 2 * n - a - b = c + 1 := by omega
      rw [hc0, hc1, hc2]; ring
    rw [← mul_add, ← mul_add, h012, alphaPoly_syzygy, zero_mul, mul_zero]
  funext idx; apply Subtype.ext
  have := congrArg (fun P ↦ symCoeff n P idx) hsym
  rw [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_zero, zero_apply,
    smul_zero] at this
  exact this

private noncomputable def dualEvalE0 {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    (φ : GradedP2Hom (orbifoldSubmodule A (m * d)).toModule (twistedPoly (-3))) :
    (E0 (m * d)).piece (-3) :=
  ⟨fun idx ↦
    ⟨(φ.map (4 * ((m * d : ℕ) : ℤ)) (dualEvalGen A m idx)).val, by
      have hm := (φ.map (4 * ((m * d : ℕ) : ℤ)) (dualEvalGen A m idx)).property
      have hdeg : (4 * ((m * d : ℕ) : ℤ)) + (-3 : ℤ) =
          (-3 : ℤ) + 2 * ((2 * (m * d) : ℕ) : ℤ) := by
        push_cast; omega
      exact Eq.mp (congrArg (fun S : Submodule ℂ Poly3 ↦ _ ∈ S)
        (congrArg homogSubmodule hdeg)) hm⟩,
    by
      intro a b c h
      have hsyz := dualEvalGen_syzygy A m a b c h
      have hmap := congrArg (fun z ↦ (φ.map (4 * ((m * d : ℕ) : ℤ) + 1) z).val) hsyz
      have h0_val :
          ((0 : (twistedPoly (-3)).piece (4 * ((m * d : ℕ) : ℤ) + 1)).val : Poly3) = 0 := rfl
      have hadd_val : ∀ x y : (twistedPoly (-3)).piece (4 * ((m * d : ℕ) : ℤ) + 1),
          ((x + y).val : Poly3) = x.val + y.val := fun _ _ ↦ rfl
      rw [map_add, map_add, map_zero, h0_val, hadd_val, hadd_val,
        φ.map_act, φ.map_act, φ.map_act, twistedPoly_act_val, twistedPoly_act_val,
        twistedPoly_act_val] at hmap
      exact hmap⟩

private lemma frameCoeff_eq_sum_transpose {n : ℕ} {v : Fin 3 → ℂ} (F : LinearFrame v)
    {k : ℤ} (g : (E0 n).piece k) (jdx : TriIndex (2 * n)) :
    frameCoeff F g jdx =
      ∑ idx : TriIndex (2 * n),
        ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
          (triExp (2 * n) idx)) • (g.val idx).val := by
  rw [frameCoeff_def, symCoeff_def]
  have hto : toSymPoly g.val =
      ∑ idx : TriIndex (2 * n),
        MvPolynomial.C ((triMultinom (2 * n) idx : ℂ) • (g.val idx).val) *
          MvPolynomial.monomial (triExp (2 * n) idx) 1 := by
    apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _)
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun idx _ ↦ ?_
      have h1 : (MvPolynomial.monomial (triExp (2 * n) idx) (1 : Poly3)).IsHomogeneous
          (2 * n) := by
        apply MvPolynomial.isHomogeneous_monomial
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
        simpa [smul_eq_mul, mul_one] using triExp_sum (2 * n) idx
      simpa using (MvPolynomial.isHomogeneous_C (Fin 3) _).mul h1
    · intro kdx
      rw [symCoeff_toSymPoly, symCoeff_def, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single kdx]
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        simp only [↓reduceIte, mul_one]
        rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'),
          one_smul]
      · intro idx _ hne
        have hne' : triExp (2 * n) kdx ≠ triExp (2 * n) idx :=
          fun h ↦ hne (triExp_injective (2 * n) h.symm)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        simp only [hne', ↓reduceIte, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hto, map_sum, MvPolynomial.coeff_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hC : symSubst F.B (MvPolynomial.C ((triMultinom (2 * n) idx : ℂ) • (g.val idx).val)) =
      MvPolynomial.C ((triMultinom (2 * n) idx : ℂ) • (g.val idx).val) := by
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq]
  have hlin : (symSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) (1 : Poly3))).coeff
      (triExp (2 * n) jdx) =
      MvPolynomial.C ((linearSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) 1)).coeff
        (triExp (2 * n) jdx)) := by
    let embT : Poly3 →+* SymPoly := MvPolynomial.map MvPolynomial.C
    have hX : ∀ r : Fin 3, symSubst F.B (MvPolynomial.X r) =
        embT (linearSubst F.B (MvPolynomial.X r)) := fun r ↦ by
      have h1 : symSubst F.B (MvPolynomial.X r) =
          MvPolynomial.C (MvPolynomial.C (F.B r 0)) * MvPolynomial.X 0 +
          MvPolynomial.C (MvPolynomial.C (F.B r 1)) * MvPolynomial.X 1 +
          MvPolynomial.C (MvPolynomial.C (F.B r 2)) * MvPolynomial.X 2 :=
        MvPolynomial.aeval_X _ r
      rw [h1, linearSubst_X, linearFormPoly_def]
      simp only [embT, map_add, MvPolynomial.map_X, Algebra.smul_def,
        MvPolynomial.algebraMap_eq, MvPolynomial.map_C, map_mul]
    have heq : symSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) (1 : Poly3)) =
        embT (linearSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) 1)) := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.C_1,
        MvPolynomial.C_1, one_mul, one_mul,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        Fin.prod_univ_three]
      simp only [map_mul, map_pow, hX]
    rw [heq, MvPolynomial.coeff_map]
  rw [map_mul, hC, MvPolynomial.coeff_C_mul, hlin,
    mul_comm ((triMultinom (2 * n) idx : ℂ) • (g.val idx).val),
    ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_smul, smul_smul]
  congr 1
  have hsymm := triMultinom_mul_coeff_linearSubst F.B (2 * n) jdx idx
  have hne : (triMultinom (2 * n) jdx : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (triMultinom_pos (2 * n) jdx).ne'
  calc (triMultinom (2 * n) jdx : ℂ)⁻¹ *
        ((linearSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) 1)).coeff
          (triExp (2 * n) jdx)) * (triMultinom (2 * n) idx : ℂ)
      = (triMultinom (2 * n) jdx : ℂ)⁻¹ *
        ((triMultinom (2 * n) idx : ℂ) *
          (linearSubst F.B (MvPolynomial.monomial (triExp (2 * n) idx) 1)).coeff
            (triExp (2 * n) jdx)) := by ring
    _ = (triMultinom (2 * n) jdx : ℂ)⁻¹ *
        ((triMultinom (2 * n) jdx : ℂ) *
          (linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
            (triExp (2 * n) idx)) := by rw [hsymm]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma dualEvalE0_act_arrPoly_mem {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    (φ : GradedP2Hom (orbifoldSubmodule A (m * d)).toModule (twistedPoly (-3))) :
    (E0 (m * d)).castPiece (by omega : (-3 : ℤ) + (d : ℤ) = (d : ℤ) - 3)
      ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m φ)) ∈
      (orbifoldSubmodule A (m * d)).sub ((d : ℤ) - 3) := by
  let n := m * d
  let H := orbifoldSubmodule A n
  apply sub_castPiece_mem H (by omega : (-3 : ℤ) + (d : ℤ) = (d : ℤ) - 3)
  rw [mem_orbifoldSubmodule_iff]
  intro i
  let F := linearFrameWithX2 (A.not_Z i)
  rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero i) F (2 * n) 3 d]
  intro jdx
  change F.form 0 ^ _ ∣ frameCoeff F _ jdx
  rw [frameCoeff_actHomog F (arrPoly_isHomogeneous A)]
  let u_j : Fin (2 * (m * d) + 1) := ⟨triA jdx, Nat.lt_succ_of_le (by
    have := triA_add_triB_add_triC jdx; dsimp only [n] at *; omega)⟩
  let a_exp := orbifoldExp (2 * (m * d)) 3 d u_j
  by_cases ha0 : a_exp = 0
  · change F.form 0 ^ a_exp ∣ _; rw [ha0, pow_zero]; exact one_dvd _
  · have hF0 : F.form 0 = A.linePoly i := LinearFrame.form_zero F
    have hcoeff_eq : (F.M.det ^ (2 * n)) • frameCoeff F (dualEvalE0 A m φ) jdx =
        (φ.map (4 * (n : ℤ))
          ⟨(E0 n).castPiece (by dsimp only [n]; push_cast; ring)
              ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
                (frameAlphaMonom F n jdx)),
            sub_castPiece_mem H (by dsimp only [n]; push_cast; ring)
              (arrPoly_pow_actHomog_mem A m (-2 * (n : ℤ)) (frameAlphaMonom F n jdx))⟩).val := by
      rw [frameCoeff_eq_sum_transpose F (dualEvalE0 A m φ) jdx]
      have harg : (⟨(E0 n).castPiece (by dsimp only [n]; push_cast; ring)
          ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
            (frameAlphaMonom F n jdx)),
          sub_castPiece_mem H (by dsimp only [n]; push_cast; ring)
            (arrPoly_pow_actHomog_mem A m (-2 * (n : ℤ))
              (frameAlphaMonom F n jdx))⟩ : H.toModule.piece (4 * (n : ℤ))) =
          (F.M.det ^ (2 * n)) • ∑ idx : TriIndex (2 * n),
            ((linearSubst F.B.transpose (MvPolynomial.monomial (triExp (2 * n) jdx) 1)).coeff
              (triExp (2 * n) idx)) • dualEvalGen A m idx := by
        have hH_smul : ∀ (c : ℂ) (x : H.toModule.piece (4 * (n : ℤ))), (c • x).val = c • x.val :=
          fun _ _ ↦ rfl
        have hH_sum : ∀ (s : Finset (TriIndex (2 * n)))
            (f : TriIndex (2 * n) → H.toModule.piece (4 * (n : ℤ))),
            (∑ idx ∈ s, f idx).val = ∑ idx ∈ s, (f idx).val := by
          intro s f
          induction s using Finset.cons_induction with
          | empty => simp only [Finset.sum_empty]; rfl
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change (f a).val + (∑ idx ∈ s, f idx).val = _
            rw [ih]
        apply Subtype.ext
        conv_lhs => rw [frameAlphaMonom_eq_sum_stdAlphaMonom F n jdx]
        simp only [map_smul, map_sum]
        rw [hH_smul, hH_sum]
        exact congrArg _ (Finset.sum_congr rfl fun idx _ ↦ by rw [hH_smul]; rfl)
      have hval_smul : ∀ (c : ℂ) (x : (twistedPoly (-3)).piece (4 * (n : ℤ))),
          ((c • x).val : Poly3) = c • x.val := fun _ _ ↦ rfl
      have hval_sum : ∀ (s : Finset (TriIndex (2 * n)))
          (f : TriIndex (2 * n) → (twistedPoly (-3)).piece (4 * (n : ℤ))),
          ((∑ idx ∈ s, f idx).val : Poly3) = ∑ idx ∈ s, (f idx).val := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; rfl
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          change (f a).val + (∑ idx ∈ s, f idx).val = _
          rw [ih]
      rw [harg, map_smul, map_sum, hval_smul, hval_sum]
      congr 1; refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, hval_smul]; rfl
    have hdet_ne : F.M.det ^ (2 * n) ≠ 0 := by
      have h1 : F.M.det * F.B.det = 1 := by rw [← Matrix.det_mul, F.mul_MB, Matrix.det_one]
      exact pow_ne_zero _ (left_ne_zero_of_mul_eq_one h1)
    let Prem : Poly3 := A.linePoly i ^ (6 * m - (a_exp - 1)) * arrPolyRest A i ^ (6 * m)
    have ha_le : a_exp - 1 ≤ 6 * m :=
      (Nat.sub_le a_exp 1).trans (orbifoldExp_le_six_mul A.hd u_j)
    have hPrem_deg : Prem.IsHomogeneous (6 * m * d - (a_exp - 1)) := by
      have h1 : (A.linePoly i ^ (6 * m - (a_exp - 1))).IsHomogeneous (6 * m - (a_exp - 1)) := by
        simpa using (linearFormPoly_isHomogeneous (A.forms i)).pow (6 * m - (a_exp - 1))
      have h2 := (arrPolyRest_isHomogeneous A i).pow (6 * m)
      have hsum : (6 * m - (a_exp - 1)) + (d - 1) * (6 * m) = 6 * m * d - (a_exp - 1) := by
        have hd1 : 1 ≤ d := by have := A.hd; omega
        have hmul : (d - 1) * (6 * m) + 6 * m = 6 * m * d := by
          calc (d - 1) * (6 * m) + 6 * m = ((d - 1) + 1) * (6 * m) := by ring
            _ = d * (6 * m) := by rw [Nat.sub_add_cancel hd1]
            _ = 6 * m * d := by ring
        omega
      rw [← hsum]
      exact h1.mul h2
    have hPrem_mem : (E0 n).actHomog (6 * m * d - (a_exp - 1)) Prem (-2 * (n : ℤ))
        (frameAlphaMonom F n jdx) ∈
        H.sub ((-2 * (n : ℤ)) + (6 * m * d - (a_exp - 1) : ℕ)) := by
      rw [mem_orbifoldSubmodule_iff]
      intro l
      by_cases hli : l = i
      · subst hli
        rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero l) F (2 * n) 3 d]
        intro kdx
        change F.form 0 ^ _ ∣ frameCoeff F _ kdx
        rw [frameCoeff_actHomog F hPrem_deg, hF0]
        have hdvd_f := frameCoeff_frameAlphaMonom_dvd F n jdx kdx
        rw [hF0] at hdvd_f
        have hdvd_p : A.linePoly l ^ (6 * m - (a_exp - 1)) ∣ Prem := dvd_mul_right _ _
        let u_k : Fin (2 * (m * d) + 1) := ⟨triA kdx, Nat.lt_succ_of_le (by
          have := triA_add_triB_add_triC kdx; dsimp only [n] at *; omega)⟩
        have hineq : orbifoldExp (2 * (m * d)) 3 d u_k ≤
            (6 * m - (a_exp - 1)) + ((2 * (m * d) - triA jdx) - triA kdx) :=
          orbifoldExp_pairing_ineq A.hd u_j u_k
        exact (pow_dvd_pow (A.linePoly l) hineq).trans
          (by rw [pow_add]; exact mul_dvd_mul hdvd_p hdvd_f)
      · let Fl := linearFrameWithX2 (A.not_Z l)
        rw [mem_lineFiltrationSubmodule_iff_frame (A.ne_zero l) Fl (2 * n) 3 d]
        intro kdx
        change Fl.form 0 ^ _ ∣ frameCoeff Fl _ kdx
        rw [frameCoeff_actHomog Fl hPrem_deg, LinearFrame.form_zero Fl]
        have hdvd_r : A.linePoly l ∣ arrPolyRest A i :=
          Finset.dvd_prod_of_mem (fun j ↦ A.linePoly j)
            (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)
        have hdvd_p : A.linePoly l ^ (6 * m) ∣ Prem :=
          dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdvd_r (6 * m)) _
        let u_k : Fin (2 * (m * d) + 1) := ⟨triA kdx, Nat.lt_succ_of_le (by
          have := triA_add_triB_add_triC kdx; dsimp only [n] at *; omega)⟩
        have hle := orbifoldExp_le_six_mul A.hd u_k
        exact ((pow_dvd_pow (A.linePoly l) hle).trans hdvd_p).trans (dvd_mul_right _ _)
    let premH : H.toModule.piece ((-2 * (n : ℤ)) + (6 * m * d - (a_exp - 1) : ℕ)) :=
      ⟨(E0 n).actHomog (6 * m * d - (a_exp - 1)) Prem (-2 * (n : ℤ))
        (frameAlphaMonom F n jdx), hPrem_mem⟩
    have hfac : A.linePoly i ^ (a_exp - 1) * Prem = arrPoly A ^ (6 * m) := by
      rw [arrPoly_eq_mul_rest A i, mul_pow]
      dsimp only [Prem]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha_le]
    have hdeg_add : (a_exp - 1) + (6 * m * d - (a_exp - 1)) = 6 * m * d := by
      have hd1 : 1 ≤ d := by have := A.hd; omega
      have : 6 * m ≤ 6 * m * d := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hdeg_z : ((-2 * (n : ℤ)) + ((6 * m * d - (a_exp - 1) : ℕ) : ℤ)) +
        ((a_exp - 1 : ℕ) : ℤ) = 4 * (n : ℤ) := by
      have hcast : ((a_exp - 1 : ℕ) : ℤ) + ((6 * m * d - (a_exp - 1) : ℕ) : ℤ) =
          ((6 * m * d : ℕ) : ℤ) := by exact_mod_cast hdeg_add
      have h6n : ((6 * m * d : ℕ) : ℤ) = 6 * (n : ℤ) := by dsimp only [n]; push_cast; ring
      linarith
    have hdeg_6md : (-2 * (n : ℤ)) + (6 * m * d : ℕ) = 4 * (n : ℤ) := by
      dsimp only [n]; push_cast; ring
    have hhomL : (A.linePoly i ^ (a_exp - 1)).IsHomogeneous (a_exp - 1) := by
      simpa using (linearFormPoly_isHomogeneous (A.forms i)).pow (a_exp - 1)
    have hact_eq : H.toModule.castPiece hdeg_z
        (H.toModule.actHomog (a_exp - 1) (A.linePoly i ^ (a_exp - 1)) _ premH) =
        ⟨(E0 n).castPiece hdeg_6md
          ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
            (frameAlphaMonom F n jdx)),
          sub_castPiece_mem H hdeg_6md
            (arrPoly_pow_actHomog_mem A m (-2 * (n : ℤ)) (frameAlphaMonom F n jdx))⟩ := by
      apply Subtype.ext
      rw [sub_castPiece_val, sub_actHomog_val A n hhomL]
      have hmul := (E0 n).actHomog_mul hhomL hPrem_deg (-2 * (n : ℤ)) (frameAlphaMonom F n jdx)
      have hcongr : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (Q : Poly3)
          (heq₁ : (-2 * (n : ℤ)) + (d₁ : ℕ) = 4 * (n : ℤ))
          (heq₂ : (-2 * (n : ℤ)) + (d₂ : ℕ) = 4 * (n : ℤ)),
          (E0 n).castPiece heq₁
              ((E0 n).actHomog d₁ Q (-2 * (n : ℤ)) (frameAlphaMonom F n jdx)) =
          (E0 n).castPiece heq₂
              ((E0 n).actHomog d₂ Q (-2 * (n : ℤ)) (frameAlphaMonom F n jdx)) := by
        intro d₁ d₂ hd; subst hd; intro _ _ _; rfl
      have hdeg_sum_eq :
          (-2 * (n : ℤ)) + (((a_exp - 1) + (6 * m * d - (a_exp - 1)) : ℕ) : ℤ) =
          4 * (n : ℤ) := by rw [hdeg_add]; exact hdeg_6md
      change _ = (E0 n).castPiece hdeg_6md
        ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
          (frameAlphaMonom F n jdx))
      rw [← hcongr hdeg_add (arrPoly A ^ (6 * m)) hdeg_sum_eq hdeg_6md, ← hfac, hmul,
        GradedP2Module.castPiece_trans]
    have hdvd_scaled : A.linePoly i ^ (a_exp - 1) ∣
        (F.M.det ^ (2 * n)) • frameCoeff F (dualEvalE0 A m φ) jdx := by
      rw [hcoeff_eq, ← hact_eq, φ.map_castPiece, twistedPoly_castPiece_val,
        map_actHomog φ hhomL, twistedPoly_actHomog_val (-3) hhomL]
      exact dvd_mul_right _ _
    have hdvd_g : A.linePoly i ^ (a_exp - 1) ∣ frameCoeff F (dualEvalE0 A m φ) jdx := by
      rcases hdvd_scaled with ⟨q, hq⟩
      refine ⟨(F.M.det ^ (2 * n))⁻¹ • q, ?_⟩
      have h1 := congrArg (fun p : Poly3 ↦ (F.M.det ^ (2 * n))⁻¹ • p) hq
      rwa [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul, ← mul_smul_comm] at h1
    have hdvd_arr : A.linePoly i ∣ arrPoly A := by
      rw [arrPoly_eq_mul_rest A i]; exact dvd_mul_right _ _
    change F.form 0 ^ a_exp ∣ arrPoly A * frameCoeff F (dualEvalE0 A m φ) jdx
    rw [hF0, ← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha0), pow_succ']
    exact mul_dvd_mul hdvd_arr hdvd_g

private noncomputable def dualHomToSubmodule {d : ℕ} (A : LineArrangementForms d) (m : ℕ) :
    GradedP2Hom (orbifoldSubmodule A (m * d)).toModule (twistedPoly (-3)) →ₗ[ℂ]
      (orbifoldSubmodule A (m * d)).sub ((d : ℤ) - 3) where
  toFun φ := ⟨(E0 (m * d)).castPiece (by omega : (-3 : ℤ) + (d : ℤ) = (d : ℤ) - 3)
      ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m φ)),
    dualEvalE0_act_arrPoly_mem A m φ⟩
  map_add' φ ψ := by
    apply Subtype.ext; apply Subtype.ext; funext idx; apply Subtype.ext
    change (((E0 (m * d)).castPiece _
        ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m (φ + ψ)))).val idx).val =
      (((E0 (m * d)).castPiece _
        ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m φ))).val idx).val +
      (((E0 (m * d)).castPiece _
        ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m ψ))).val idx).val
    rw [E0_castPiece_val, E0_castPiece_val, E0_castPiece_val,
      E0_actHomog_val _ (arrPoly_isHomogeneous A), E0_actHomog_val _ (arrPoly_isHomogeneous A),
      E0_actHomog_val _ (arrPoly_isHomogeneous A), ← mul_add]
    rfl
  map_smul' c φ := by
    apply Subtype.ext; apply Subtype.ext; funext idx; apply Subtype.ext
    change (((E0 (m * d)).castPiece _
        ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m (c • φ)))).val idx).val =
      c • (((E0 (m * d)).castPiece _
        ((E0 (m * d)).actHomog d (arrPoly A) (-3) (dualEvalE0 A m φ))).val idx).val
    rw [E0_castPiece_val, E0_castPiece_val, E0_actHomog_val _ (arrPoly_isHomogeneous A),
      E0_actHomog_val _ (arrPoly_isHomogeneous A), ← mul_smul_comm]
    rfl

/-! ### Part 3: Injectivity of `dualHomToSubmodule` and `H²` upper bound -/

/-- If `eulerDeriv v R = 0` with `v 2 ≠ 0` and all `T₂ = 0` coefficients of `R` vanish, then
`R = 0`. -/
theorem symPoly_eq_zero_of_eulerDeriv_and_e2_zero {v : Fin 3 → Poly3} (hv2 : v 2 ≠ 0)
    {R : SymPoly}
    (hE : eulerDeriv v R = 0)
    (h0 : ∀ e : Fin 3 →₀ ℕ, e 2 = 0 → R.coeff e = 0) : R = 0 := by
  have hind : ∀ (m : ℕ) (e : Fin 3 →₀ ℕ), e 2 = m → R.coeff e = 0 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      intro e he
      let e' : Fin 3 →₀ ℕ := e - Finsupp.single 2 1
      have he'2 : e' 2 = m := by
        simp only [e', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega
      have hadd2 : e' + Finsupp.single 2 1 = e := by
        ext j; fin_cases j
        · simp [e']
        · simp [e']
        · change ((e' + Finsupp.single (2 : Fin 3) 1 : Fin 3 →₀ ℕ) 2) = e 2
          simp only [e', add_apply, Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]
          omega
      have hc := congrArg (fun P : SymPoly ↦ P.coeff e') hE
      rw [eulerDeriv_apply, AddMonoidAlgebra.coeff_zero, zero_apply,
        AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
        add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_pderiv] at hc
      have h0' : R.coeff (e' + Finsupp.single 0 1) = 0 := ih _ (by simp [he'2])
      have h1' : R.coeff (e' + Finsupp.single 1 1) = 0 := ih _ (by simp [he'2])
      rw [h0', h1', hadd2, he'2, zero_mul, zero_mul, mul_zero, mul_zero, zero_add, zero_add] at hc
      have hne2 : ((m : Poly3) + 1) ≠ 0 := by
        rw [← Nat.cast_add_one, ← map_natCast MvPolynomial.C]
        exact (MvPolynomial.C_ne_zero).mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hv2)).resolve_right hne2
  apply MvPolynomial.ext
  intro e
  rw [AddMonoidAlgebra.coeff_zero, zero_apply]
  exact hind (e 2) e rfl

private lemma coeff_alpha_01_of_e2_zero (n : ℕ) (u : Fin (2 * n + 1)) (e : Fin 3 →₀ ℕ)
    (he2 : e 2 = 0) (hesum : e 0 + e 1 + e 2 = 2 * n) :
    (alphaPoly MvPolynomial.X 0 ^ (2 * n - u.val) * alphaPoly MvPolynomial.X 1 ^ u.val).coeff e =
      if e 0 = u.val then (-1 : Poly3) ^ (2 * n - u.val) * MvPolynomial.X 2 ^ (2 * n) else 0 := by
  classical
  let ev : SymPoly →ₐ[Poly3] SymPoly :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : SymPoly)]
  have hev_coeff : ∀ P : SymPoly, (ev P).coeff e = P.coeff e := by
    intro P
    conv_lhs => rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
    conv_rhs => rw [P.as_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    conv_lhs =>
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
        MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
      simp only [ev, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
    by_cases hd2 : d 2 = 0
    · rw [hd2, pow_zero, mul_one]
      have hmon : MvPolynomial.C (P.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) =
          MvPolynomial.monomial d (P.coeff d) := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, hd2, pow_zero, mul_one]
      rw [hmon]
    · have hde : e ≠ d := fun h ↦ hd2 (h ▸ he2)
      rw [zero_pow hd2, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero, zero_apply,
        MvPolynomial.coeff_monomial]
      simp only [hde, ↓reduceIte]
  rw [← hev_coeff]
  have ha0 : ev (alphaPoly MvPolynomial.X 0) =
      MvPolynomial.C (-MvPolynomial.X 2) * MvPolynomial.X 1 := by
    simp only [ev, alphaPoly_zero, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_sub, map_neg, neg_mul]
  have ha1 : ev (alphaPoly MvPolynomial.X 1) =
      MvPolynomial.C (MvPolynomial.X 2) * MvPolynomial.X 0 := by
    simp only [ev, alphaPoly_one, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val,
      mul_zero, sub_zero]
  rw [map_mul, map_pow, map_pow, ha0, ha1, mul_pow, mul_pow]
  have hmon : (MvPolynomial.C (-MvPolynomial.X 2) ^ (2 * n - u.val) *
        MvPolynomial.X 1 ^ (2 * n - u.val)) *
      (MvPolynomial.C (MvPolynomial.X 2) ^ u.val * MvPolynomial.X 0 ^ u.val) =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) u.val + Finsupp.single (1 : Fin 3) (2 * n - u.val))
        ((-1 : Poly3) ^ (2 * n - u.val) * MvPolynomial.X 2 ^ (2 * n)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    simp only [add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero,
      zero_add, pow_zero, mul_one, ← map_pow]
    have hexp : (-MvPolynomial.X 2 : Poly3) ^ (2 * n - u.val) * MvPolynomial.X 2 ^ u.val =
        (-1 : Poly3) ^ (2 * n - u.val) * MvPolynomial.X 2 ^ (2 * n) := by
      rw [neg_eq_neg_one_mul, mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [← hexp, map_mul]; ring
  rw [hmon, MvPolynomial.coeff_monomial]
  have hiff : Finsupp.single (0 : Fin 3) u.val + Finsupp.single 1 (2 * n - u.val) = e ↔
      e 0 = u.val := by
    constructor
    · intro h
      have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
      simpa using this.symm
    · intro h
      ext j; fin_cases j
      · simp [h]
      · simp; omega
      · simp [he2]
  by_cases he0 : e 0 = u.val
  · simp only [hiff.mpr he0, he0, ↓reduceIte]
  · have hne : e ≠ Finsupp.single (0 : Fin 3) u.val + Finsupp.single 1 (2 * n - u.val) :=
      fun h ↦ he0 (hiff.mp h.symm)
    simp only [hne, he0, ↓reduceIte]

private lemma map_sum_piece {M N : GradedP2Module} (φ : GradedP2Hom M N) {k : ℤ}
    {ι : Type*} (s : Finset ι) (f : ι → M.piece k) :
    φ.map k (∑ i ∈ s, f i) = ∑ i ∈ s, φ.map k (f i) :=
  map_sum (φ.map k) f s

private noncomputable def edgePolyCoeff {n : ℕ} {k : ℤ} (h : (E0 n).piece k)
    (u : Fin (2 * n + 1)) : Poly3 :=
  ((-1 : ℂ) ^ (2 * n - u.val) * (triMultinom (2 * n)
    (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) : ℂ)) •
    (h.val (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).val

private lemma edgePolyCoeff_isHomogeneous {n : ℕ} {k : ℤ} (h : (E0 n).piece k) {dq : ℕ}
    (hdq : (dq : ℤ) = k + 4 * (n : ℤ)) (u : Fin (2 * n + 1)) :
    (edgePolyCoeff h u).IsHomogeneous dq := by
  have hm := (h.val (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).property
  have hdq' : k + 2 * ((2 * n : ℕ) : ℤ) = (dq : ℤ) := by push_cast; omega
  have hm' : (h.val (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).val ∈
      homogSubmodule (dq : ℤ) :=
    Eq.mp (congrArg (fun S : Submodule ℂ Poly3 ↦ _ ∈ S)
      (congrArg homogSubmodule hdq')) hm
  have h1 := (MvPolynomial.isHomogeneous_C (Fin 3)
    ((-1 : ℂ) ^ (2 * n - u.val) * (triMultinom (2 * n)
      (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) : ℂ))).mul
    (mem_homogSubmodule_iff_isHomogeneous.mp hm')
  rw [zero_add, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def] at h1
  exact h1

private lemma toSymPoly_X2_pow_mul_eq_sum_alpha {n : ℕ} {k : ℤ} (h : (E0 n).piece k) :
    MvPolynomial.C (MvPolynomial.X 2 ^ (2 * n) : Poly3) * toSymPoly h.val =
      ∑ u : Fin (2 * n + 1), MvPolynomial.C (edgePolyCoeff h u) *
        alphaMonomPoly MvPolynomial.X n (mkTri (2 * n) (2 * n - u.val) u.val (by omega)) := by
  rw [← sub_eq_zero]
  apply symPoly_eq_zero_of_eulerDeriv_and_e2_zero (MvPolynomial.X_ne_zero 2)
  · rw [map_sub, eulerDeriv_mul, map_sum]
    have hX0 : eulerDeriv MvPolynomial.X (toSymPoly h.val) = 0 := by
      rw [eulerDeriv_eq_zero_iff n MvPolynomial.X (toSymPoly_isHomogeneous h.val)]
      intro a b c habc
      rw [symCoeff_toSymPoly, symCoeff_toSymPoly, symCoeff_toSymPoly]
      exact h.property a b c habc
    have hC0 : ∀ p : Poly3, eulerDeriv MvPolynomial.X (MvPolynomial.C p) = 0 := fun p ↦ by
      simp [eulerDeriv_apply]
    have hsum0 : ∑ u : Fin (2 * n + 1),
        eulerDeriv MvPolynomial.X (MvPolynomial.C (edgePolyCoeff h u) *
          alphaMonomPoly MvPolynomial.X n
            (mkTri (2 * n) (2 * n - u.val) u.val (by omega))) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        rw [eulerDeriv_mul, hC0, eulerDeriv_alphaMonomPoly]; ring
    rw [hX0, hC0, hsum0]; ring
  · intro e he2
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_sum]
    by_cases hsum : e 0 + e 1 + e 2 = 2 * n
    · let u₀ : Fin (2 * n + 1) := ⟨e 0, by omega⟩
      have heq_sum : ∑ u : Fin (2 * n + 1),
          (MvPolynomial.C (edgePolyCoeff h u) *
            alphaMonomPoly MvPolynomial.X n
              (mkTri (2 * n) (2 * n - u.val) u.val (by omega))).coeff e =
          edgePolyCoeff h u₀ * ((-1 : Poly3) ^ (2 * n - u₀.val) * MvPolynomial.X 2 ^ (2 * n)) := by
        rw [Finset.sum_eq_single u₀]
        · rw [MvPolynomial.coeff_C_mul]
          congr 1
          have hc : triC (mkTri (2 * n) (2 * n - u₀.val) u₀.val (by omega)) = 0 := by
            rw [triC_mkTri]; omega
          simp only [alphaMonomPoly_def, triA_mkTri, triB_mkTri, hc, pow_zero, mul_one]
          rw [coeff_alpha_01_of_e2_zero n u₀ e he2 hsum]
          simp only [u₀, ↓reduceIte]
        · intro u _ hne
          rw [MvPolynomial.coeff_C_mul]
          have hc : triC (mkTri (2 * n) (2 * n - u.val) u.val (by omega)) = 0 := by
            rw [triC_mkTri]; omega
          simp only [alphaMonomPoly_def, triA_mkTri, triB_mkTri, hc, pow_zero, mul_one]
          have hne' : e 0 ≠ u.val := fun h' ↦ hne (Fin.ext h'.symm)
          rw [coeff_alpha_01_of_e2_zero n u e he2 hsum]
          simp only [hne', ↓reduceIte, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [heq_sum]
      have hidx_eq : triExp (2 * n) (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) = e := by
        ext j; fin_cases j
        · change triExp (2 * n) _ 0 = e 0; rw [triExp_zero]
          change triA (mkTri (2 * n) u₀.val (2 * n - u₀.val) _) = e 0
          rw [triA_mkTri]
        · change triExp (2 * n) _ 1 = e 1; rw [triExp_one]
          change triB (mkTri (2 * n) u₀.val (2 * n - u₀.val) _) = e 1
          rw [triB_mkTri]; dsimp only [u₀]; omega
        · change triExp (2 * n) _ 2 = e 2; rw [triExp_two]
          change 2 * n - triA (mkTri (2 * n) u₀.val (2 * n - u₀.val) _) -
            triB (mkTri (2 * n) u₀.val (2 * n - u₀.val) _) = e 2
          rw [triA_mkTri, triB_mkTri]; omega
      have hcoeff_h : (toSymPoly h.val).coeff e =
          (triMultinom (2 * n) (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ) •
            (h.val (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega))).val := by
        have := symCoeff_toSymPoly h.val (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega))
        rw [symCoeff_def, hidx_eq] at this
        have hne : (triMultinom (2 * n)
            (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
        have h1 := congrArg (fun p : Poly3 ↦ (triMultinom (2 * n)
          (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ) • p) this
        rwa [smul_smul, mul_inv_cancel₀ hne, one_smul] at h1
      rw [hcoeff_h]
      dsimp only [edgePolyCoeff]
      have hsign : ((-1 : ℂ) ^ (2 * n - u₀.val)) •
          ((-1 : Poly3) ^ (2 * n - u₀.val)) = 1 := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one,
          ← mul_pow, neg_mul_neg, one_mul, one_pow]
      calc MvPolynomial.X 2 ^ (2 * n) *
            ((triMultinom (2 * n) (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ) •
              (h.val (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega))).val) -
          (((-1 : ℂ) ^ (2 * n - u₀.val) *
            (triMultinom (2 * n) (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ)) •
            (h.val (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega))).val) *
            ((-1 : Poly3) ^ (2 * n - u₀.val) * MvPolynomial.X 2 ^ (2 * n))
          = MvPolynomial.X 2 ^ (2 * n) *
            ((triMultinom (2 * n) (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega)) : ℂ) •
              (h.val (mkTri (2 * n) u₀.val (2 * n - u₀.val) (by omega))).val) *
            (1 - ((-1 : ℂ) ^ (2 * n - u₀.val)) • ((-1 : Poly3) ^ (2 * n - u₀.val))) := by
              simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul]; ring
        _ = 0 := by rw [hsign, sub_self, mul_zero]
    · have h1 : (toSymPoly h.val).coeff e = 0 := by
        by_contra hne
        have hd := toSymPoly_isHomogeneous h.val hne
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hd
        simp at hd; omega
      have h2 : ∀ u : Fin (2 * n + 1),
          (MvPolynomial.C (edgePolyCoeff h u) * alphaMonomPoly MvPolynomial.X n
            (mkTri (2 * n) (2 * n - u.val) u.val (by omega))).coeff e = 0 := fun u ↦ by
        rw [MvPolynomial.coeff_C_mul]
        by_contra hne
        have hne' : (alphaMonomPoly MvPolynomial.X n
            (mkTri (2 * n) (2 * n - u.val) u.val (by omega))).coeff e ≠ 0 :=
          right_ne_zero_of_mul hne
        have hd := alphaMonomPoly_isHomogeneous MvPolynomial.X n
          (mkTri (2 * n) (2 * n - u.val) u.val (by omega)) hne'
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hd
        simp at hd; omega
      rw [h1, mul_zero, Finset.sum_eq_zero (fun u _ ↦ h2 u), sub_zero]

private lemma actHomog_arrPoly_X2_eq_sum_gen {d : ℕ} (A : LineArrangementForms d) (m : ℕ)
    {k : ℤ} (h : (orbifoldSubmodule A (m * d)).toModule.piece k) {dq : ℕ}
    (hdq : (dq : ℤ) = k + 4 * ((m * d : ℕ) : ℤ))
    (hdeg_eq : k + (6 * m * d + 2 * (m * d) : ℕ) = 4 * ((m * d : ℕ) : ℤ) + (dq : ℤ)) :
    (orbifoldSubmodule A (m * d)).toModule.castPiece hdeg_eq
      ((orbifoldSubmodule A (m * d)).toModule.actHomog (6 * m * d + 2 * (m * d))
        (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * (m * d))) k h) =
    ∑ u : Fin (2 * (m * d) + 1),
      (orbifoldSubmodule A (m * d)).toModule.actHomog dq (edgePolyCoeff h.val u)
        (4 * ((m * d : ℕ) : ℤ))
        (dualEvalGen A m (mkTri (2 * (m * d)) (2 * (m * d) - u.val) u.val (by omega))) := by
  let n := m * d
  let H := orbifoldSubmodule A n
  let gen : Fin (2 * n + 1) → H.toModule.piece (4 * (n : ℤ)) := fun u ↦
    dualEvalGen A m (mkTri (2 * n) (2 * n - u.val) u.val (by omega))
  have hP_hom : (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)).IsHomogeneous
      (6 * m * d + 2 * n) := by
    have h1 : (arrPoly A ^ (6 * m)).IsHomogeneous (6 * m * d) := by
      simpa [mul_comm] using (arrPoly_isHomogeneous A).pow (6 * m)
    have h2 : (MvPolynomial.X 2 ^ (2 * n) : Poly3).IsHomogeneous (2 * n) := by
      simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (2 * n)
    exact h1.mul h2
  have hq_hom : ∀ u : Fin (2 * n + 1), (edgePolyCoeff h.val u).IsHomogeneous dq :=
    edgePolyCoeff_isHomogeneous h.val hdq
  apply Subtype.ext; apply Subtype.ext
  have hsym_eq : toSymPoly (H.toModule.castPiece hdeg_eq
      (H.toModule.actHomog (6 * m * d + 2 * n)
        (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)) k h)).val.val =
      toSymPoly (∑ u : Fin (2 * n + 1),
        H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ)) (gen u)).val.val := by
    have hcast_toSym : ∀ {a b : ℤ} (hab : a = b) (x : (E0 n).piece a),
        toSymPoly ((E0 n).castPiece hab x).val = toSymPoly x.val := by
      intro a b hab; subst hab; intro _; rfl
    have hL : toSymPoly (H.toModule.castPiece hdeg_eq
        (H.toModule.actHomog (6 * m * d + 2 * n)
          (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)) k h)).val.val =
        MvPolynomial.C (arrPoly A ^ (6 * m)) *
          (MvPolynomial.C (MvPolynomial.X 2 ^ (2 * n)) * toSymPoly h.val.val) := by
      have h1 : (H.toModule.castPiece hdeg_eq
          (H.toModule.actHomog (6 * m * d + 2 * n)
            (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)) k h)).val =
          (E0 n).castPiece hdeg_eq ((E0 n).actHomog (6 * m * d + 2 * n)
            (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)) k h.val) := by
        rw [sub_castPiece_val, sub_actHomog_val A n hP_hom]
      rw [h1, hcast_toSym, toSymPoly_actHomog hP_hom, map_mul, mul_assoc]
    have hsum_sym : ∀ s : Finset (Fin (2 * n + 1)),
        toSymPoly (∑ u ∈ s,
            H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ)) (gen u)).val.val =
          ∑ u ∈ s,
            toSymPoly ((E0 n).actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ))
                (gen u).val).val := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        apply symPoly_eq_of_symCoeff_eq (toSymPoly_isHomogeneous _)
          (MvPolynomial.isHomogeneous_zero _ _ _)
        intro idx
        rw [symCoeff_toSymPoly, symCoeff_def, AddMonoidAlgebra.coeff_zero,
          zero_apply, smul_zero]
        rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hadd : (H.toModule.actHomog dq (edgePolyCoeff h.val a) (4 * (n : ℤ)) (gen a) +
            ∑ u ∈ s, H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ)) (gen u)).val.val =
            ((E0 n).actHomog dq (edgePolyCoeff h.val a) (4 * (n : ℤ)) (gen a).val).val +
            (∑ u ∈ s, H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ))
                (gen u)).val.val := by
          rw [← sub_actHomog_val A n (hq_hom a)]; rfl
        rw [hadd, toSymPoly_add, ih]
    have hR' : toSymPoly (∑ u : Fin (2 * n + 1),
        H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ)) (gen u)).val.val =
        MvPolynomial.C (arrPoly A ^ (6 * m)) *
          ∑ u : Fin (2 * n + 1), MvPolynomial.C (edgePolyCoeff h.val u) *
            alphaMonomPoly MvPolynomial.X n
              (mkTri (2 * n) (2 * n - u.val) u.val (by omega)) := by
      rw [hsum_sym, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hhomA : (arrPoly A ^ (6 * m)).IsHomogeneous (6 * m * d) := by
        simpa [mul_comm] using (arrPoly_isHomogeneous A).pow (6 * m)
      rw [toSymPoly_actHomog (hq_hom u)]
      change MvPolynomial.C (edgePolyCoeff h.val u) *
          toSymPoly ((E0 n).castPiece _
            ((E0 n).actHomog (6 * m * d) (arrPoly A ^ (6 * m)) (-2 * (n : ℤ))
              (stdAlphaMonom n (mkTri (2 * n) (2 * n - u.val) u.val (by omega))))).val = _
      rw [hcast_toSym, toSymPoly_actHomog hhomA, toSymPoly_stdAlphaMonom]
      ring
    rw [hL, hR', toSymPoly_X2_pow_mul_eq_sum_alpha h.val]
  funext idx; apply Subtype.ext
  have := congrArg (fun P ↦ symCoeff n P idx) hsym_eq
  rwa [symCoeff_toSymPoly, symCoeff_toSymPoly] at this

private lemma dualHomToSubmodule_injective {d : ℕ} (A : LineArrangementForms d) (m : ℕ) :
    Function.Injective (dualHomToSubmodule A m) := by
  let n := m * d
  let H := orbifoldSubmodule A n
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hkill : ∀ idx : TriIndex (2 * n),
      φ.map (4 * (n : ℤ)) (dualEvalGen A m idx) = 0 := by
    intro idx
    apply Subtype.ext
    have hval := congrArg (fun z : H.sub ((d : ℤ) - 3) ↦ (z.val.val idx).val) hφ
    dsimp only [dualHomToSubmodule, LinearMap.coe_mk, AddHom.coe_mk] at hval
    rw [E0_castPiece_val, E0_actHomog_val n (arrPoly_isHomogeneous A)] at hval
    exact (mul_eq_zero.mp hval).resolve_left (arrPoly_ne_zero A)
  apply GradedP2Hom.ext
  intro k h
  by_cases hk : k + 4 * (n : ℤ) < 0
  · have hzero : h = 0 := by
      apply Subtype.ext; apply Subtype.ext; funext idx; apply Subtype.ext
      have hk' : k + 2 * ((2 * (m * d) : ℕ) : ℤ) < 0 := by push_cast; omega
      exact eq_zero_of_mem_homogSubmodule_neg hk' (h.val.val idx).property
    rw [hzero, map_zero, map_zero]
  · let dq : ℕ := (k + 4 * (n : ℤ)).toNat
    have hdq : (dq : ℤ) = k + 4 * (n : ℤ) := Int.toNat_of_nonneg (by omega)
    have hP_hom : (arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n)).IsHomogeneous
        (6 * m * d + 2 * n) := by
      have h1 : (arrPoly A ^ (6 * m)).IsHomogeneous (6 * m * d) := by
        simpa [mul_comm] using (arrPoly_isHomogeneous A).pow (6 * m)
      have h2 : (MvPolynomial.X 2 ^ (2 * n) : Poly3).IsHomogeneous (2 * n) := by
        simpa using (MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)).pow (2 * n)
      exact h1.mul h2
    have hdeg_eq : k + (6 * m * d + 2 * n : ℕ) = 4 * (n : ℤ) + (dq : ℤ) := by
      rw [hdq]; dsimp only [n]; push_cast; ring
    have hrel_H := actHomog_arrPoly_X2_eq_sum_gen A m h hdq hdeg_eq
    have hcoe_sum : ∀ (s : Finset (Fin (2 * n + 1)))
        (f : Fin (2 * n + 1) → (twistedPoly (-3)).piece (4 * (n : ℤ) + (dq : ℤ))),
        ((∑ u ∈ s, f u).val : Poly3) = ∑ u ∈ s, (f u).val := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp only [Finset.sum_empty]; rfl
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (f a).val + (∑ u ∈ s, f u).val = _
        rw [ih]
    have hmap := congrArg (fun z ↦ (φ.map (4 * (n : ℤ) + (dq : ℤ)) z).val) hrel_H
    rw [φ.map_castPiece, twistedPoly_castPiece_val, map_actHomog φ hP_hom,
      twistedPoly_actHomog_val (-3) hP_hom, map_sum_piece φ, hcoe_sum] at hmap
    have h0_val : ((0 : (twistedPoly (-3)).piece (4 * (n : ℤ))).val : Poly3) = 0 := rfl
    have hRHS0 : ∑ u : Fin (2 * n + 1),
        (φ.map (4 * (n : ℤ) + (dq : ℤ))
          (H.toModule.actHomog dq (edgePolyCoeff h.val u) (4 * (n : ℤ))
            (dualEvalGen A m (mkTri (2 * n) (2 * n - u.val) u.val (by omega))))).val = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by
        have hq := edgePolyCoeff_isHomogeneous h.val hdq u
        rw [map_actHomog φ hq, twistedPoly_actHomog_val (-3) hq, hkill, h0_val, mul_zero]
    rw [hRHS0] at hmap
    have hP_ne : arrPoly A ^ (6 * m) * MvPolynomial.X 2 ^ (2 * n) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (arrPoly_ne_zero A)) (pow_ne_zero _ (MvPolynomial.X_ne_zero 2))
    have h0_k : ((0 : (twistedPoly (-3)).piece k).val : Poly3) = 0 := rfl
    change φ.map k h = 0
    exact Subtype.ext (((mul_eq_zero.mp hmap).resolve_left hP_ne).trans h0_k.symm)

private lemma finrank_le_of_dual_comp_inj {V U W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f : Module.Dual ℂ V →ₗ[ℂ] U) (g : U →ₗ[ℂ] W)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Module.finrank ℂ V ≤ Module.finrank ℂ W := by
  have hcomp : Function.Injective (g.comp f) := by
    rw [LinearMap.coe_comp]
    exact hg.comp hf
  calc Module.finrank ℂ V
      = Module.finrank ℂ (Module.Dual ℂ V) := Subspace.dual_finrank_eq.symm
    _ ≤ Module.finrank ℂ W := LinearMap.finrank_le_finrank_of_injective hcomp

/-- `h²(H_n) ≤ dim_ℂ (H_n)_{d - 3}` for `n = m d` via Serre duality and
`dualHomToSubmodule`. -/
theorem finrank_H2_orbifoldSubmodule_le {d : ℕ} (A : LineArrangementForms d) (m : ℕ) :
    Module.finrank ℂ (cechComplex (orbifoldSubmodule A (m * d)).toModule).H2 ≤
      Module.finrank ℂ ((orbifoldSubmodule A (m * d)).sub ((d : ℤ) - 3)) :=
  @finrank_le_of_dual_comp_inj
    (cechComplex (orbifoldSubmodule A (m * d)).toModule).H2
    (GradedP2Hom (orbifoldSubmodule A (m * d)).toModule (twistedPoly (-3)))
    ((orbifoldSubmodule A (m * d)).sub ((d : ℤ) - 3))
    _ _ _ _ _ _ (orbifoldSubmodule_piece_finiteDimensional A (m * d) ((d : ℤ) - 3))
    (serreDualMap (orbifoldSubmodule A (m * d)).toModule) (dualHomToSubmodule A m)
    (serreDualMap_injective (orbifoldSubmodule A (m * d)).toModule)
    (dualHomToSubmodule_injective A m)

/-! ### Part 4: Existence of a nonzero section in `(H_n)_{-1}` when `3 ∑ r_p² < 4 d²` -/

/-- If `3 ∑_{p ∈ A.pts} r_p² < 4 d²`, there exists `m ≥ 1` and a nonzero section in
`(orbifoldSubmodule A (m * d)).sub (-1)`. -/
theorem exists_nonzero_orbifoldSubmodule_neg_one {d : ℕ} (A : LineArrangementForms d)
    (hlt : 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2 < 4 * (d : ℤ) ^ 2) :
    ∃ (m : ℕ) (_ : 1 ≤ m) (ω : (E0 (m * d)).piece (-1)),
      ω ∈ (orbifoldSubmodule A (m * d)).sub (-1) ∧ ω ≠ 0 := by
  obtain ⟨C, hC⟩ := eulerChar_orbifoldSubmodule_lower_bound A
  let m : ℕ := 30 * d ^ 3 + C.toNat + 1
  have hm : 1 ≤ m := by omega
  let n : ℕ := m * d
  refine ⟨m, hm, ?_⟩
  by_contra hnone
  have hbot : (orbifoldSubmodule A n).sub (-1) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ω hω
    by_contra hne
    exact hnone ⟨ω, hω, hne⟩
  have h0_le : Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H0 ≤
      (d - 2) * (2 * n + 1) * (4 * n + d) :=
    (finrank_H0_orbifoldSubmodule_le A n).trans
      (finrank_orbifoldSubmodule_d_sub_3_le_of_neg_one_eq_bot A n hbot)
  have h2_le : Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H2 ≤
      (d - 2) * (2 * n + 1) * (4 * n + d) :=
    (finrank_H2_orbifoldSubmodule_le A m).trans
      (finrank_orbifoldSubmodule_d_sub_3_le_of_neg_one_eq_bot A n hbot)
  have hchi_ub : (cechComplex (orbifoldSubmodule A n).toModule).eulerChar ≤
      2 * (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ) := by
    rw [ThreeTermComplex.eulerChar_def]
    have h0z : (Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H0 : ℤ) ≤
        (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ) := by exact_mod_cast h0_le
    have h2z : (Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H2 : ℤ) ≤
        (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ) := by exact_mod_cast h2_le
    have h1z : (0 : ℤ) ≤ Module.finrank ℂ (cechComplex (orbifoldSubmodule A n).toModule).H1 :=
      Int.natCast_nonneg _
    linarith
  have hd : 3 ≤ d := A.hd
  have hdn : d ≤ n := by
    have : 1 * d ≤ m * d := Nat.mul_le_mul_right d hm
    simpa [n] using this
  have hpoly_ub : 2 * ((d - 2) * (2 * n + 1) * (4 * n + d)) ≤ 30 * d * n ^ 2 := by
    have h1 : d - 2 ≤ d := Nat.sub_le d 2
    have h2 : 2 * n + 1 ≤ 3 * n := by omega
    have h3 : 4 * n + d ≤ 5 * n := by omega
    calc 2 * ((d - 2) * (2 * n + 1) * (4 * n + d))
        ≤ 2 * (d * (3 * n) * (5 * n)) := by gcongr
      _ = 30 * d * n ^ 2 := by ring
  have hpoly_ub_z : (d : ℤ) ^ 2 * (2 * (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ)) ≤
      30 * (d : ℤ) ^ 3 * (n : ℤ) ^ 2 := by
    have hz : (2 * (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ)) ≤
        30 * (d : ℤ) * (n : ℤ) ^ 2 := by exact_mod_cast hpoly_ub
    have hd2 : (0 : ℤ) ≤ (d : ℤ) ^ 2 := sq_nonneg _
    calc (d : ℤ) ^ 2 * (2 * (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ))
        ≤ (d : ℤ) ^ 2 * (30 * (d : ℤ) * (n : ℤ) ^ 2) := mul_le_mul_of_nonneg_left hz hd2
      _ = 30 * (d : ℤ) ^ 3 * (n : ℤ) ^ 2 := by ring
  have hchi_lb := hC m hm
  have hΔ : (1 : ℤ) ≤ 4 * (d : ℤ) ^ 2 - 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2 := by omega
  have hC_le : C ≤ (C.toNat : ℤ) := Int.self_le_toNat C
  have hn_ge : 30 * (d : ℤ) ^ 3 + (C.toNat : ℤ) + 1 ≤ (n : ℤ) := by
    have hmn : m ≤ n := Nat.le_mul_of_pos_right m (by omega)
    have hmz : (30 * d ^ 3 + C.toNat + 1 : ℕ) ≤ n := hmn
    exact_mod_cast hmz
  have hn_pos : (0 : ℤ) < (n : ℤ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hstrict : 30 * (d : ℤ) ^ 3 * (n : ℤ) ^ 2 <
      (4 * (d : ℤ) ^ 2 - 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 -
        C * (n : ℤ) ^ 2 := by
    have h1 : (n : ℤ) ^ 3 ≤
        (4 * (d : ℤ) ^ 2 - 3 * ∑ p ∈ A.pts, (A.mult p : ℤ) ^ 2) * (n : ℤ) ^ 3 := by
      have : (0 : ℤ) ≤ (n : ℤ) ^ 3 := by positivity
      nlinarith
    have h2 : C * (n : ℤ) ^ 2 ≤ (C.toNat : ℤ) * (n : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)
    have h3 : (30 * (d : ℤ) ^ 3 + 1) * (n : ℤ) ^ 2 ≤
        ((n : ℤ) - (C.toNat : ℤ)) * (n : ℤ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h4 : (0 : ℤ) < (n : ℤ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  have hd2_ub : (d : ℤ) ^ 2 * (cechComplex (orbifoldSubmodule A n).toModule).eulerChar ≤
      (d : ℤ) ^ 2 * (2 * (((d - 2) * (2 * n + 1) * (4 * n + d) : ℕ) : ℤ)) :=
    mul_le_mul_of_nonneg_left hchi_ub (sq_nonneg _)
  linarith

end Projectivization

end
