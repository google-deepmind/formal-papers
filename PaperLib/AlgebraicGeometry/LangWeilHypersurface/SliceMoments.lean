module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.HenselLift
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Perfect
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Schwartz--Zippel Bounds, Monic Shear, Multivariate Discriminants, and Slice Moments

This helper module provides the algebraic and combinatorial ingredients for the Cafure--Matera
effective Bertini plane-slicing proof:

1. **Schwartz--Zippel wrapper**: zero-locus cardinality bound for polynomials over a field
   extension evaluated on $F^n$.
2. **Multivariate discriminant**: weighted Sylvester resultant degree bound
   $\deg(\mathrm{discr}_{X_0}(f)) \le d(d - 1)$ and non-vanishing for monic irreducible polynomials
   with $\partial f / \partial X_0 \neq 0$, yielding separability of `fiberPoly f w`.
3. **Simultaneous monic and $\partial_0 \neq 0$ shear**: an invertible lower-triangular linear
   substitution and rescaling preserving absolute irreducibility, total degree, and
   `affineHypersurfaceCard`.
4. **Affine 2-plane slice moments**: exact first moment, second-moment upper bound, and
   fixed-basepoint lower bound for `affineHypersurfaceCard F (sliceMv f w u)`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace MvPolynomial

/-! ### 1. Schwartz--Zippel wrappers and multivariate discriminant -/

section SchwartzZippelAndDiscr

theorem card_eval_algebraMap_eq_zero_le {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] {n : ℕ} (hn : 1 ≤ n) {p : MvPolynomial (Fin n) K} (hp : p ≠ 0) :
    Nat.card {x : Fin n → F // eval (algebraMap F K ∘ x) p = 0} ≤
      p.totalDegree * Fintype.card F ^ (n - 1) := by
  classical
  set S : Finset K := Finset.univ.image (algebraMap F K)
  have hS_card : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ (algebraMap F K).injective, Finset.card_univ]
  have hS_pos : 0 < S.card := by rw [hS_card]; exact Fintype.card_pos
  set T : Finset (Fin n → K) := (Fintype.piFinset fun _ : Fin n ↦ S).filter fun y ↦ eval y p = 0
  have hinj : Function.Injective
      (fun x : {x : Fin n → F // eval (algebraMap F K ∘ x) p = 0} ↦
        (⟨algebraMap F K ∘ x.val, Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun i ↦
            Finset.mem_image_of_mem _ (Finset.mem_univ (x.val i)), x.property⟩⟩ : T)) := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact (algebraMap F K).injective (congrFun (congrArg Subtype.val hxy) i)
  have hle_T : Nat.card {x : Fin n → F // eval (algebraMap F K ∘ x) p = 0} ≤ T.card := by
    simpa only [Nat.card_coe_set_eq, Fintype.card_coe, Nat.card_eq_fintype_card] using
      Fintype.card_le_of_injective _ hinj
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hp S
  have hpow_ne : ((S.card : NNRat) ^ n) ≠ 0 := by positivity
  have hS_ne : (S.card : NNRat) ≠ 0 := by positivity
  have hmul : (T.card : NNRat) ≤ (p.totalDegree : NNRat) * (S.card : NNRat) ^ (n - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hsz (show (0 : NNRat) ≤ (S.card : NNRat) ^ n by
      positivity)
    rw [div_mul_cancel₀ _ hpow_ne] at h1
    have hsplit : (S.card : NNRat) ^ n = (S.card : NNRat) ^ (n - 1) * (S.card : NNRat) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have hrhs : (p.totalDegree : NNRat) / (S.card : NNRat) * (S.card : NNRat) ^ n =
        (p.totalDegree : NNRat) * (S.card : NNRat) ^ (n - 1) := by
      rw [hsplit]
      field_simp [hS_ne]
    rw [hrhs] at h1
    simpa only [T] using h1
  have hT_le : T.card ≤ p.totalDegree * Fintype.card F ^ (n - 1) := by
    rw [← hS_card]
    exact_mod_cast hmul
  exact hle_T.trans hT_le

private lemma sum_sylvester_weight_mv {m n dP dQ : ℕ} (σ : Equiv.Perm (Fin (m + n)))
    (h_left : ∀ j : Fin m, (σ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + dQ)
    (h_right : ∀ k : Fin n, (σ (Fin.natAdd m k) : ℕ) ≤ dP + (k : ℕ)) :
    (∑ j : Fin m, (dQ + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ))) +
      (∑ k : Fin n, (dP + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ))) =
      m * dQ + n * dP - m * n := by
  have hperm := Equiv.sum_comp σ (fun x : Fin (m + n) ↦ (x : ℕ))
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at hperm
  have hsum_left : ∑ j : Fin m,
      ((dQ + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ)) + (σ (Fin.castAdd n j) : ℕ)) =
      ∑ j : Fin m, (dQ + (j : ℕ)) :=
    Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (by have := h_left j; omega)
  have hsum_right : ∑ k : Fin n,
      ((dP + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ)) + (σ (Fin.natAdd m k) : ℕ)) =
      ∑ k : Fin n, (dP + (k : ℕ)) :=
    Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (by have := h_right k; omega)
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hperm hsum_left hsum_right
  have hm_mul : n * m = m * n := Nat.mul_comm n m
  omega

private lemma totalDegree_resultant_le_weighted {σ K : Type*} [CommRing K] {m n dP dQ : ℕ}
    (hm : m ≤ dP) (hn : n ≤ dQ) {P Q : Polynomial (MvPolynomial σ K)}
    (hP : ∀ r ≤ m, (P.coeff r).totalDegree ≤ dP - r)
    (hQ : ∀ s ≤ n, (Q.coeff s).totalDegree ≤ dQ - s) :
    (P.resultant Q m n).totalDegree ≤ m * dQ + n * dP - m * n := by
  classical
  rw [Polynomial.resultant, Matrix.det_apply]
  refine totalDegree_finsetSum_le fun τ _ ↦ ?_
  by_cases hprod : (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (τ j) j) = 0
  · simp [hprod]
  have hne (j : Fin (m + n)) : Polynomial.sylvester P Q m n (τ j) j ≠ 0 :=
    fun hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have h_left (j : Fin m) : (τ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + dQ ∧
      (Polynomial.sylvester P Q m n (τ (Fin.castAdd n j)) (Fin.castAdd n j)).totalDegree ≤
        dQ + (j : ℕ) - (τ (Fin.castAdd n j) : ℕ) := by
    have hj := hne (Fin.castAdd n j)
    rw [Polynomial.sylvester_apply_of_lt P Q _ _ (by simp)] at hj ⊢
    split_ifs at hj ⊢ with hcond
    · rw [Fin.val_castAdd] at hcond ⊢
      exact ⟨by omega, (hQ _ (by omega)).trans (by omega)⟩
    · exact (hj rfl).elim
  have h_right (k : Fin n) : (τ (Fin.natAdd m k) : ℕ) ≤ dP + (k : ℕ) ∧
      (Polynomial.sylvester P Q m n (τ (Fin.natAdd m k)) (Fin.natAdd m k)).totalDegree ≤
        dP + (k : ℕ) - (τ (Fin.natAdd m k) : ℕ) := by
    have hk := hne (Fin.natAdd m k)
    rw [Polynomial.sylvester_apply_of_le P Q _ _ (by simp)] at hk ⊢
    split_ifs at hk ⊢ with hcond
    · rw [Fin.val_natAdd] at hcond ⊢
      refine ⟨by omega, ?_⟩
      rw [show (τ (Fin.natAdd m k) : ℕ) + m - (m + (k : ℕ)) =
          (τ (Fin.natAdd m k) : ℕ) - (k : ℕ) by omega]
      exact (hP _ (by omega)).trans (by omega)
    · exact (hk rfl).elim
  have hsign : ((Equiv.Perm.sign τ : ℤ) •
      ∏ j : Fin (m + n), Polynomial.sylvester P Q m n (τ j) j).totalDegree ≤
      (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (τ j) j).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine hsign.trans ((totalDegree_finsetProd _ _).trans ?_)
  rw [Fin.sum_univ_add]
  exact (Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ (h_left j).2)
    (Finset.sum_le_sum fun k _ ↦ (h_right k).2)).trans_eq
    (sum_sylvester_weight_mv τ (fun j ↦ (h_left j).1) (fun k ↦ (h_right k).1))

private lemma finSuccEquiv_eq_fiberPoly {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) :
    finSuccEquiv F m f = fiberPoly f X := by
  rw [fiberPoly_eq_eval₂]
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C, ← algebraMap_eq, (finSuccEquiv F m).commutes a]
    rfl
  | add p q hp hq =>
    simp [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, eval₂_mul, hp, eval₂_X]
    cases i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]
    | succ j => simp [finSuccEquiv_X_succ]

private lemma finSuccEquiv_map_eval {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (w : Fin m → F) :
    (finSuccEquiv F m f).map (eval w) = fiberPoly f w := by
  rw [finSuccEquiv_eq_fiberPoly]
  have h := fiberPoly_map (aeval w) f X
  simpa [aeval_def, Function.comp_def] using h

private lemma derivative_finSuccEquiv {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) :
    (finSuccEquiv F m f).derivative = finSuccEquiv F m (pderiv 0 f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, ← algebraMap_eq, (finSuccEquiv F m).commutes a]
    change (Polynomial.C (C a)).derivative = 0
    simp
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    cases i using Fin.cases with
    | zero =>
      simp [finSuccEquiv_X_zero]
    | succ j =>
      rw [finSuccEquiv_X_succ, Polynomial.derivative_C, mul_zero, add_zero,
        pderiv_X_of_ne (Fin.succ_ne_zero j), map_zero, mul_zero, add_zero]

private lemma totalDegree_coeff_finSuccEquiv_le {F : Type*} [CommRing F] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) F} (hf_deg : f.totalDegree ≤ d) (r : ℕ) :
    ((finSuccEquiv F m f).coeff r).totalDegree ≤ d - r := by
  classical
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  have hs_sum : s 0 + ∑ j : Fin m, s j.succ ≤ d := by
    have h1 := (le_totalDegree hs).trans hf_deg
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at h1
  have hmon : finSuccEquiv F m (monomial s (f.coeff s)) =
      Polynomial.C (C (f.coeff s) * ∏ j : Fin m, X j ^ s j.succ) * Polynomial.X ^ s 0 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ,
      map_mul, map_mul, map_pow, map_prod, ← algebraMap_eq, (finSuccEquiv F m).commutes]
    change Polynomial.C (C (f.coeff s)) *
      ((finSuccEquiv F m (X 0)) ^ s 0 * ∏ j : Fin m, finSuccEquiv F m (X j.succ ^ s j.succ)) = _
    rw [finSuccEquiv_X_zero]
    simp_rw [map_pow, finSuccEquiv_X_succ, ← Polynomial.C_pow]
    rw [← map_prod Polynomial.C, Polynomial.C_mul]
    ring
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hrs
  · subst hrs
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j : Fin m, (X j ^ s j.succ : MvPolynomial (Fin m) F).totalDegree
        ≤ ∑ j : Fin m, s j.succ := Finset.sum_le_sum fun j _ ↦ by
          refine (totalDegree_pow _ _).trans ?_
          have hX : (X j : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
            rcases subsingleton_or_nontrivial F with _ | _
            · rw [Subsingleton.elim (X j : MvPolynomial (Fin m) F) 0, totalDegree_zero]
              exact Nat.zero_le 1
            · rw [totalDegree_X]
          nlinarith
      _ ≤ d - s 0 := by omega
  · simp

theorem discr_finSuccEquiv_props {F : Type*} [Field F] {m d : ℕ} (hd : 1 ≤ d)
    {f : MvPolynomial (Fin (m + 1)) F} (hf_irr : Irreducible f) (hf_deg : f.totalDegree ≤ d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) (hp0 : pderiv 0 f ≠ 0) :
    let P := finSuccEquiv F m f
    P.discr ≠ 0 ∧
    P.discr.totalDegree ≤ d * (d - 1) ∧
    ∀ w : Fin m → F, eval w P.discr ≠ 0 → (fiberPoly f w).Separable := by
  intro P
  have hP_monic : P.Monic := by
    rw [show P = fiberPoly f X from finSuccEquiv_eq_fiberPoly f]
    exact fiberPoly_monic hf_deg hf_lead X
  have hP_deg : P.natDegree = d := by
    rw [show P = fiberPoly f X from finSuccEquiv_eq_fiberPoly f]
    exact fiberPoly_natDegree hf_deg hf_lead X
  have hdiscr_ne : P.discr ≠ 0 := by
    set R := MvPolynomial (Fin m) F
    set L := FractionRing R
    rw [hP_monic.discr_ne_zero_iff_separable_map L]
    have hP_irr : Irreducible P := by
      refine ⟨fun hu ↦ hf_irr.not_isUnit ?_, fun a b hab ↦ ?_⟩
      · have h1 : IsUnit ((finSuccEquiv F m).symm P) :=
          hu.map (finSuccEquiv F m).symm.toRingHom
        simpa [P] using h1
      · have hmul : f = (finSuccEquiv F m).symm a * (finSuccEquiv F m).symm b := by
          have := congrArg (finSuccEquiv F m).symm hab
          simpa only [P, AlgEquiv.symm_apply_apply, map_mul] using this
        rcases hf_irr.isUnit_or_isUnit hmul with ha | hb
        · left; simpa using ha.map (finSuccEquiv F m).toRingHom
        · right; simpa using hb.map (finSuccEquiv F m).toRingHom
    have hPL_irr : Irreducible (P.map (algebraMap R L)) :=
      hP_monic.irreducible_iff_irreducible_map_fraction_map.mp hP_irr
    have hP_der_ne : P.derivative ≠ 0 := by
      rw [show P.derivative = finSuccEquiv F m (pderiv 0 f) from derivative_finSuccEquiv f]
      exact (map_ne_zero_iff _ (finSuccEquiv F m).injective).mpr hp0
    have hPL_der_ne : (P.map (algebraMap R L)).derivative ≠ 0 := by
      rw [Polynomial.derivative_map]
      exact (Polynomial.map_ne_zero_iff (IsFractionRing.injective R L)).mpr hP_der_ne
    have hPL_deg_ne : (P.map (algebraMap R L)).natDegree ≠ 0 := by
      intro h0
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C] at hPL_der_ne
      exact hPL_der_ne rfl
    have hndvd : ¬ (P.map (algebraMap R L)) ∣ (P.map (algebraMap R L)).derivative := by
      intro hdvd
      have hle := Polynomial.natDegree_le_of_dvd hdvd hPL_der_ne
      have hlt := Polynomial.natDegree_derivative_lt hPL_deg_ne
      omega
    exact (hPL_irr.isCoprime_or_dvd _).resolve_right hndvd
  have hdiscr_deg : P.discr.totalDegree ≤ d * (d - 1) := by
    have hres := Polynomial.resultant_deriv (f := P)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega))
    rw [hP_deg, hP_monic.leadingCoeff, mul_one] at hres
    have heq : P.discr = ((-1 : MvPolynomial (Fin m) F) ^ (d * (d - 1) / 2)) *
        P.resultant P.derivative d (d - 1) := by
      rw [hres, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hsign_le : P.discr.totalDegree ≤ (P.resultant P.derivative d (d - 1)).totalDegree := by
      rw [heq]
      refine (totalDegree_mul _ _).trans ?_
      have h1 : ((-1 : MvPolynomial (Fin m) F) ^ (d * (d - 1) / 2)).totalDegree = 0 := by
        rw [← C_1, ← map_neg, ← map_pow, totalDegree_C]
      rw [h1, zero_add]
    have hP_c : ∀ r ≤ d, (P.coeff r).totalDegree ≤ d - r := fun r _ ↦
      totalDegree_coeff_finSuccEquiv_le hf_deg r
    have hQ_c : ∀ s ≤ d - 1, (P.derivative.coeff s).totalDegree ≤ (d - 1) - s := fun s _ ↦ by
      rw [Polynomial.coeff_derivative, mul_comm,
        show ((s : MvPolynomial (Fin m) F) + 1) = C ((s + 1 : ℕ) : F) by simp]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_coeff_finSuccEquiv_le hf_deg (s + 1)).trans (by omega)
    have hres_le := totalDegree_resultant_le_weighted le_rfl le_rfl hP_c hQ_c
    refine hsign_le.trans (hres_le.trans ?_)
    have hmul_comm : (d - 1) * d = d * (d - 1) := Nat.mul_comm _ _
    omega
  refine ⟨hdiscr_ne, hdiscr_deg, fun w hw ↦ ?_⟩
  rw [← finSuccEquiv_map_eval f w]
  exact (P.separable_map_iff_map_discr_ne_zero (eval w) (by simp [hP_monic.leadingCoeff])).mpr hw

theorem fiberPoly_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (w : Fin m → F) :
    fiberPoly (f.map (algebraMap F K)) (algebraMap F K ∘ w) =
      (fiberPoly f w).map (algebraMap F K) := by
  change _ = (fiberPoly f w).map (Algebra.ofId F K).toRingHom
  rw [fiberPoly_map (Algebra.ofId F K) f w, fiberPoly_eq_eval₂, fiberPoly_eq_eval₂, eval₂_map]
  congr 1

theorem sliceMv_map_algebraMap {F K : Type*} [Field F] [Field K] [Algebra F K] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (w u : Fin m → F) :
    sliceMv (f.map (algebraMap F K)) (algebraMap F K ∘ w) (algebraMap F K ∘ u) =
      (sliceMv f w u).map (algebraMap F K) := by
  change _ = (sliceMv f w u).map (Algebra.ofId F K).toRingHom
  rw [sliceMv_map (Algebra.ofId F K) f w u]
  apply (mvToBivX K).injective
  rw [mvToBivX_sliceMv, mvToBivX_sliceMv, sliceXY_eq_eval₂, sliceXY_eq_eval₂, eval₂_map]
  congr 1

end SchwartzZippelAndDiscr

/-! ### 2. Simultaneous monic and `pderiv 0 ≠ 0` linear shear -/

section MonicShear

private def shearMatrix {F : Type*} [CommRing F] {m : ℕ} (c : Fin m → F) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
  fun i j ↦
    Fin.cases (if j = 0 then 1 else 0)
      (fun i' ↦ Fin.cases (c i') (fun j' ↦ if i' = j' then 1 else 0) j) i

private lemma shearMatrix_mul_neg {F : Type*} [CommRing F] {m : ℕ} (c : Fin m → F) :
    shearMatrix c * shearMatrix (-c) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => simp [shearMatrix]
    | succ j' => simp [shearMatrix, (Fin.succ_ne_zero j').symm]
  | succ i' =>
    cases j using Fin.cases with
    | zero =>
      simp only [shearMatrix, Fin.cases_succ, Fin.cases_zero, ↓reduceIte, mul_one,
        Fin.succ_ne_zero]
      rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp
    | succ j' =>
      simp only [shearMatrix, Fin.cases_succ, Fin.cases_zero, Fin.succ_ne_zero, ↓reduceIte,
        mul_zero, zero_add, Fin.succ_inj]
      rw [Finset.sum_eq_single i' (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
      simp

private lemma isUnit_shearMatrix_det {F : Type*} [CommRing F] {m : ℕ} (c : Fin m → F) :
    IsUnit (shearMatrix c).det := by
  have hmul : (shearMatrix c * shearMatrix (-c)).det = 1 := by
    rw [shearMatrix_mul_neg, Matrix.det_one]
  rw [Matrix.det_mul] at hmul
  exact IsUnit.of_mul_eq_one _ hmul

private lemma linearSubst_shearMatrix_totalDegree_le {F : Type*} [CommRing F] {m : ℕ}
    (c : Fin m → F) (f : MvPolynomial (Fin (m + 1)) F) :
    (linearSubst (shearMatrix c) f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  refine totalDegree_finsetSum_le fun k hk ↦ ?_
  have hhom : (linearSubst (shearMatrix c) (homogeneousComponent k f)).IsHomogeneous k :=
    (homogeneousComponent_isHomogeneous k f).linearSubst (shearMatrix c)
  exact hhom.totalDegree_le.trans (Finset.mem_range_succ_iff.mp hk)

private lemma coeff_single_zero_linearSubst_shear {F : Type*} [CommRing F] {m d : ℕ}
    (c : Fin m → F) (f : MvPolynomial (Fin (m + 1)) F) :
    (linearSubst (shearMatrix c) f).coeff (Finsupp.single 0 d) =
      eval (Fin.cases 1 c) (homogeneousComponent d f) := by
  have h_term : ∀ (s : Fin (m + 1) →₀ ℕ) (a : F),
      (aeval (Fin.cases (Polynomial.X : Polynomial F) (fun _ ↦ 0)) (monomial s a)).coeff d =
        if s = Finsupp.single 0 d then a else 0 := by
    intro s a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Polynomial.algebraMap_eq]
    by_cases hall : ∀ j : Fin m, s j.succ = 0
    · have hs_eq : s = Finsupp.single 0 (s 0) := by
        ext i
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp [hall j]
      have hprod1 : (∏ j : Fin m, (0 : Polynomial F) ^ s j.succ) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [hall j, pow_zero]
      rw [hprod1, mul_one, Polynomial.coeff_C_mul_X_pow]
      by_cases h0 : d = s 0
      · subst h0
        have hs' : (if s = Finsupp.single 0 (s 0) then a else 0) = a := by
          rw [← hs_eq]
          simp
        rw [hs']
        simp
      · have hne : s ≠ Finsupp.single 0 d := fun hEq ↦
          h0 (by simpa using congrArg (fun t ↦ t 0) hEq.symm)
        simp [h0, hne]
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hprod0 : (∏ k : Fin m, (0 : Polynomial F) ^ s k.succ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
      have hne : s ≠ Finsupp.single 0 d := fun hEq ↦
        hj (by simpa using congrArg (fun t ↦ t j.succ) hEq)
      rw [hprod0, mul_zero, mul_zero, Polynomial.coeff_zero]
      simp [hne]
  have h_lhs : ∀ q : MvPolynomial (Fin (m + 1)) F,
      (aeval (Fin.cases (Polynomial.X : Polynomial F) (fun _ ↦ 0)) q).coeff d =
        q.coeff (Finsupp.single 0 d) := by
    intro q
    conv_lhs => rw [q.as_sum, map_sum, Polynomial.finsetSum_coeff]
    simp_rw [h_term]
    by_cases hmem : Finsupp.single (0 : Fin (m + 1)) d ∈ q.support
    · rw [Finset.sum_ite_eq' _ _ _]
      simp [hmem]
    · rw [Finset.sum_ite_eq' _ _ _]
      simp [hmem, notMem_support_iff.mp hmem]
  rw [← h_lhs (linearSubst (shearMatrix c) f), aeval_linearSubst]
  have hvec : (shearMatrix c).map (algebraMap F (Polynomial F)) *ᵥ
      Fin.cases (Polynomial.X : Polynomial F) (fun _ ↦ 0) =
      fun i ↦ Polynomial.C (Fin.cases (1 : F) c i) * Polynomial.X := by
    funext i
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    cases i using Fin.cases with
    | zero => simp [shearMatrix]
    | succ i' => simp [shearMatrix]
  rw [hvec]
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [homogeneousComponent_apply, map_sum]
  rw [← Finset.sum_subset (Finset.filter_subset (fun s ↦ s.degree = d) f.support)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hdeg : (s.sum fun _ k ↦ k) = d := (Finset.mem_filter.mp hs).2
    rw [aeval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, ← map_prod Polynomial.C,
      Finset.prod_pow_eq_pow_sum]
    have hsum_eq : ∑ i : Fin (m + 1), s i = d := by
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg
    rw [hsum_eq, ← mul_assoc, Polynomial.algebraMap_eq, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow]
    simp
  · intro s hs hnot
    have hne : (s.sum fun _ k ↦ k) ≠ d := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hs, h⟩)
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow, ← map_prod Polynomial.C,
      Finset.prod_pow_eq_pow_sum]
    have hsum_ne : ∑ i : Fin (m + 1), s i ≠ d := by
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hne
    rw [← mul_assoc, Polynomial.algebraMap_eq, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hsum_ne]

theorem exists_monic_pderiv_ne_zero_shear {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : MvPolynomial (Fin (m + 1)) F} (hf : f.IsAbsolutelyIrreducible)
    (hq : f.totalDegree + 1 < Fintype.card F) :
    ∃ g : MvPolynomial (Fin (m + 1)) F,
      g.IsAbsolutelyIrreducible ∧
      g.totalDegree = f.totalDegree ∧
      g.coeff (Finsupp.single 0 f.totalDegree) = 1 ∧
      pderiv 0 g ≠ 0 ∧
      affineHypersurfaceCard F g = affineHypersurfaceCard F f := by
  classical
  -- Step 1: swap a coordinate with nonzero partial derivative into slot `0`.
  obtain ⟨i₀, hi₀⟩ := exists_pderiv_ne_zero_of_irreducible_finite hf.irreducible
  let sw : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  set f₁ : MvPolynomial (Fin (m + 1)) F := rename sw f
  have hf₁_irr : f₁.IsAbsolutelyIrreducible := isAbsolutelyIrreducible_rename_iff.mpr hf
  have hf₁_deg : f₁.totalDegree = f.totalDegree := by
    simpa only [renameEquiv_apply] using totalDegree_renameEquiv sw f
  have hf₁_card : affineHypersurfaceCard F f₁ = affineHypersurfaceCard F f :=
    affineHypersurfaceCard_rename_equiv F sw f
  have hf₁_p0 : pderiv 0 f₁ ≠ 0 := by
    have hcomm : pderiv (sw i₀) (rename sw f) = rename sw (pderiv i₀ f) := by
      ext s
      rw [coeff_pderiv]
      have hmap : Finsupp.mapDomain sw (Finsupp.mapDomain sw.symm s + Finsupp.single i₀ 1) =
          s + Finsupp.single (sw i₀) 1 := by
        rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, sw.self_comp_symm,
          Finsupp.mapDomain_id, Finsupp.mapDomain_single]
      have hpre := coeff_rename_mapDomain sw sw.injective (φ := f)
        (d := Finsupp.mapDomain sw.symm s + Finsupp.single i₀ 1)
      rw [hmap] at hpre
      have hpre2 := coeff_rename_mapDomain sw sw.injective (φ := pderiv i₀ f)
        (d := Finsupp.mapDomain sw.symm s)
      rw [← Finsupp.mapDomain_comp, sw.self_comp_symm, Finsupp.mapDomain_id] at hpre2
      rw [hpre, hpre2, coeff_pderiv]
      congr 2
      rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
    have hsw : sw i₀ = 0 := Equiv.swap_apply_right 0 i₀
    rw [hsw] at hcomm
    intro h0
    rw [h0] at hcomm
    exact hi₀ (rename_injective sw sw.injective (hcomm.symm.trans (map_zero _).symm))
  -- Step 2: construct `g_top` (leading coeff of shear) and `L` (linear form for `pderiv 0`).
  set d := f.totalDegree
  have hd_pos : 1 ≤ d := hf.totalDegree_pos
  set g_top : MvPolynomial (Fin m) F :=
    eval₂ C (Fin.cases (1 : MvPolynomial (Fin m) F) X) (homogeneousComponent d f₁)
  have hg_top_eval : ∀ c : Fin m → F,
      eval c g_top = eval (Fin.cases 1 c) (homogeneousComponent d f₁) := fun c ↦ by
    dsimp only [g_top]
    rw [hom_eval₂]
    congr 1
    · ext a; simp
    · ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j => simp
  have hg_top_ne : g_top ≠ 0 := by
    have hne : f₁ ≠ 0 := hf₁_irr.ne_zero
    have hsupp_ne : f₁.support.Nonempty := support_nonempty.mpr hne
    obtain ⟨s, hs_mem, hs_eq⟩ := Finset.exists_mem_eq_sup f₁.support hsupp_ne
      (fun s : Fin (m + 1) →₀ ℕ ↦ s.sum fun _ k ↦ k)
    have hs_deg : (s.sum fun _ k ↦ k) = d := by
      rw [← hf₁_deg]
      exact hs_eq.symm
    let tail : (Fin (m + 1) →₀ ℕ) → (Fin m →₀ ℕ) :=
      fun t ↦ Finsupp.equivFunOnFinite.symm fun j ↦ t j.succ
    have hmon_eval : ∀ t : Fin (m + 1) →₀ ℕ, ∀ a : F,
        eval₂ C (Fin.cases (1 : MvPolynomial (Fin m) F) X) (monomial t a) =
          monomial (tail t) a := fun t a ↦ by
      rw [eval₂_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
      simp [tail]
    have hcoeff : g_top.coeff (tail s) = f₁.coeff s := by
      dsimp only [g_top]
      rw [homogeneousComponent_apply, eval₂_sum, coeff_sum]
      rw [Finset.sum_eq_single s]
      · rw [hmon_eval, coeff_monomial]; simp
      · intro t ht hts
        rw [hmon_eval, coeff_monomial]
        have ht_deg : (t.sum fun _ k ↦ k) = d := (Finset.mem_filter.mp ht).2
        have htail_ne : tail t ≠ tail s := by
          intro hEq
          apply hts
          ext i
          cases i using Fin.cases with
          | zero =>
            have ht1 : t 0 + ∑ j : Fin m, t j.succ = d := by
              rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at ht_deg
            have hs1 : s 0 + ∑ j : Fin m, s j.succ = d := by
              rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at hs_deg
            have hsum_eq : ∑ j : Fin m, t j.succ = ∑ j : Fin m, s j.succ :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hj := DFunLike.congr_fun hEq j
                simpa [tail] using hj
            omega
          | succ j =>
            have hj := DFunLike.congr_fun hEq j
            simpa [tail] using hj
        exact ite_eq_right htail_ne.symm
      · intro habs
        exact absurd (Finset.mem_filter.mpr ⟨hs_mem, hs_deg⟩) habs
    intro h0
    rw [h0] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    exact (mem_support_iff.mp hs_mem) hcoeff.symm
  have hg_top_deg : g_top.totalDegree ≤ d := by
    dsimp only [g_top]
    rw [homogeneousComponent_apply, eval₂_sum]
    refine totalDegree_finsetSum_le fun t ht ↦ ?_
    have ht_deg : (t.sum fun _ k ↦ k) = d := (Finset.mem_filter.mp ht).2
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_succ]
    simp only [Fin.cases_zero, one_pow, Fin.cases_succ, one_mul]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ j : Fin m, (X j ^ t j.succ : MvPolynomial (Fin m) F).totalDegree
        ≤ ∑ j : Fin m, t j.succ := Finset.sum_le_sum fun j _ ↦ by
          refine (totalDegree_pow _ _).trans ?_
          rw [totalDegree_X, mul_one]
      _ ≤ d := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at ht_deg
          omega
  obtain ⟨s₀, hs₀⟩ := support_nonempty.mpr hf₁_p0
  set L : MvPolynomial (Fin m) F :=
    C ((pderiv 0 f₁).coeff s₀) + ∑ j : Fin m, C ((pderiv j.succ f₁).coeff s₀) * X j
  have hL_ne : L ≠ 0 := by
    intro h0
    have hc0 : (pderiv 0 f₁).coeff s₀ = 0 := by
      simpa [L] using congrArg (fun p : MvPolynomial (Fin m) F ↦ p.coeff 0) h0
    exact (mem_support_iff.mp hs₀) hc0
  have hL_deg : L.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X, zero_add]
  have hprod_ne : g_top * L ≠ 0 := mul_ne_zero hg_top_ne hL_ne
  have hprod_deg : (g_top * L).totalDegree < Fintype.card F :=
    (totalDegree_mul _ _).trans_lt (by omega)
  obtain ⟨c, hc⟩ := exists_eval_ne_zero_of_totalDegree_lt_card hprod_ne
    (by rw [Cardinal.mk_fintype]; exact_mod_cast hprod_deg)
  rw [map_mul, mul_ne_zero_iff] at hc
  obtain ⟨hc_top, hc_L⟩ := hc
  -- Step 3: apply `shearMatrix c` and rescale to be monic in `X 0`.
  set M := shearMatrix c
  have hM_det : IsUnit M.det := isUnit_shearMatrix_det c
  set f₂ := linearSubst M f₁
  have ha_ne : eval (Fin.cases 1 c) (homogeneousComponent d f₁) ≠ 0 := by
    rwa [← hg_top_eval c]
  set a : F := eval (Fin.cases 1 c) (homogeneousComponent d f₁)
  set g : MvPolynomial (Fin (m + 1)) F := C a⁻¹ * f₂
  have hg_irr : g.IsAbsolutelyIrreducible :=
    (isAbsolutelyIrreducible_C_mul_iff (inv_ne_zero ha_ne)).mpr
      ((isAbsolutelyIrreducible_linearSubst_iff hM_det).mpr hf₁_irr)
  have hg_lead : g.coeff (Finsupp.single 0 d) = 1 := by
    rw [show g = C a⁻¹ * f₂ from rfl, coeff_C_mul,
      coeff_single_zero_linearSubst_shear c f₁, inv_mul_cancel₀ ha_ne]
  have hg_deg : g.totalDegree = d := by
    apply le_antisymm
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add, ← hf₁_deg]
      exact linearSubst_shearMatrix_totalDegree_le c f₁
    · have hmem : Finsupp.single (0 : Fin (m + 1)) d ∈ g.support :=
        mem_support_iff.mpr (by rw [hg_lead]; exact one_ne_zero)
      simpa using le_totalDegree hmem
  have hg_card : affineHypersurfaceCard F g = affineHypersurfaceCard F f := by
    rw [show g = C a⁻¹ * f₂ from rfl, affineHypersurfaceCard_C_mul_of_ne_zero (inv_ne_zero ha_ne),
      affineHypersurfaceCard_linearSubst_of_isUnit_det hM_det, hf₁_card]
  have hg_p0 : pderiv 0 g ≠ 0 := by
    have hpd : pderiv 0 g = C a⁻¹ * pderiv 0 f₂ := by
      rw [show g = C a⁻¹ * f₂ from rfl, pderiv_C_mul]
    rw [hpd]
    refine mul_ne_zero (by simpa using inv_ne_zero ha_ne) ?_
    rw [show f₂ = linearSubst M f₁ from rfl, pderiv_linearSubst, Fin.sum_univ_succ]
    have hsum_eq : C (M 0 0) * linearSubst M (pderiv 0 f₁) +
        ∑ j : Fin m, C (M j.succ 0) * linearSubst M (pderiv j.succ f₁) =
        linearSubst M (pderiv 0 f₁ + ∑ j : Fin m, C (c j) * pderiv j.succ f₁) := by
      simp only [M, shearMatrix, Fin.cases_zero, Fin.cases_succ, ↓reduceIte, map_one, one_mul,
        map_add, map_sum, map_mul, algHom_C, algebraMap_eq]
    rw [hsum_eq]
    intro h0
    have hlin_inj : Function.Injective (linearSubst M) := by
      intro p q hpq
      have := congrArg (linearSubst (shearMatrix (-c))) hpq
      simpa [← linearSubst_mul_apply, M, shearMatrix_mul_neg] using this
    have harg0 : pderiv 0 f₁ + ∑ j : Fin m, C (c j) * pderiv j.succ f₁ = 0 :=
      hlin_inj (h0.trans (map_zero _).symm)
    have hc_s0 : (pderiv 0 f₁).coeff s₀ + ∑ j : Fin m, c j * (pderiv j.succ f₁).coeff s₀ = 0 := by
      simpa using congrArg (fun p : MvPolynomial (Fin (m + 1)) F ↦ p.coeff s₀) harg0
    have hevL : eval c L =
        (pderiv 0 f₁).coeff s₀ + ∑ j : Fin m, c j * (pderiv j.succ f₁).coeff s₀ := by
      simp only [L, map_add, eval_C, map_sum, map_mul, eval_X, mul_comm]
    exact hc_L (hevL.trans hc_s0)
  exact ⟨g, hg_irr, hg_deg, hg_lead, hg_p0, hg_card⟩

end MonicShear

/-! ### 3. Affine 2-plane slice moments and fixed-basepoint double counting -/

section SliceMoments

private lemma eval_sliceMv_fin {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (w u : Fin m → F) (x y : F) :
    eval ![x, y] (sliceMv f w u) =
      eval (Fin.cases x (fun j ↦ w j + u j * y)) f := by
  simpa [aeval_def] using eval_sliceMv f w u x y

private lemma eval_fiberPoly {F : Type*} [CommRing F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (z : Fin m → F) (x : F) :
    (fiberPoly f z).eval x = eval (Fin.cases x z) f := by
  rw [fiberPoly_eq_eval₂, ← Polynomial.coe_evalRingHom, hom_eval₂]
  congr 1
  · ext c; simp
  · ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp

private lemma affineHypersurfaceCard_eq_double_sum {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m : ℕ} (f : MvPolynomial (Fin (m + 1)) F) :
    affineHypersurfaceCard F f =
      ∑ z : Fin m → F, ∑ x : F, if eval (Fin.cases x z) f = 0 then 1 else 0 := by
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  have hfilt : affineHypersurfaceZeroFinset F f = Finset.univ.filter fun v ↦ eval v f = 0 := by
    ext v; simp [mem_affineHypersurfaceZeroFinset_iff]
  rw [hfilt, Finset.card_filter]
  let e : (Fin (m + 1) → F) ≃ (Fin m → F) × F :=
    { toFun := fun v ↦ (fun j ↦ v j.succ, v 0)
      invFun := fun p ↦ Fin.cases p.2 p.1
      left_inv := fun v ↦ by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ if eval (Fin.cases p.2 p.1) f = 0 then 1 else 0) (fun v ↦ by
    have hEq : Fin.cases (e v).2 (e v).1 = v := e.left_inv v
    rw [hEq])]
  rw [Fintype.sum_prod_type]

private lemma sliceMv_card_eq_double_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (f : MvPolynomial (Fin (m + 1)) F) (w u : Fin m → F) :
    affineHypersurfaceCard F (sliceMv f w u) =
      ∑ x : F, ∑ y : F,
        if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0 := by
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  have hfilt : affineHypersurfaceZeroFinset F (sliceMv f w u) =
      Finset.univ.filter fun v ↦ eval v (sliceMv f w u) = 0 := by
    ext v; simp [mem_affineHypersurfaceZeroFinset_iff]
  rw [hfilt, Finset.card_filter]
  let e : (Fin 2 → F) ≃ F × F :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun v ↦ by
        funext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦ if eval (Fin.cases p.1 (fun j ↦ w j + u j * p.2)) f = 0
    then 1 else 0) (fun v ↦ by
      have hv : ![v 0, v 1] = v := e.left_inv v
      simp only [e, Equiv.coe_fn_mk, ← eval_sliceMv_fin, hv])]
  rw [Fintype.sum_prod_type]

private lemma card_fiber_zeros_le {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) F} (hf_deg : f.totalDegree ≤ d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) (z : Fin m → F) :
    (∑ x : F, if eval (Fin.cases x z) f = 0 then 1 else 0) ≤ d := by
  have hmonic : (fiberPoly f z).Monic := fiberPoly_monic hf_deg hf_lead z
  have hdeg : (fiberPoly f z).natDegree = d := fiberPoly_natDegree hf_deg hf_lead z
  have hne : fiberPoly f z ≠ 0 := hmonic.ne_zero
  have hcard : (Finset.univ.filter fun x : F ↦ eval (Fin.cases x z) f = 0).card ≤
      (fiberPoly f z).roots.toFinset.card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def, eval_fiberPoly]
    exact hx.2
  rw [← Finset.card_filter]
  exact hcard.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (fiberPoly f z)).trans_eq hdeg))

theorem sum_sliceMv_card {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) :
    ∑ w : Fin m → F, ∑ u : Fin m → F, affineHypersurfaceCard F (sliceMv f w u) =
      Fintype.card F ^ (m + 1) * affineHypersurfaceCard F f := by
  classical
  simp_rw [sliceMv_card_eq_double_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin m → F,
      (∑ w : Fin m → F, ∑ x : F, ∑ y : F,
        if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0) =
      Fintype.card F * affineHypersurfaceCard F f := by
    intro u
    calc ∑ w : Fin m → F, ∑ x : F, ∑ y : F,
            (if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0)
        = ∑ x : F, ∑ w : Fin m → F, ∑ y : F,
            (if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ x : F, ∑ y : F, ∑ w : Fin m → F,
            (if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ y : F, ∑ x : F, ∑ w : Fin m → F,
            (if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ y : F, ∑ x : F, ∑ z : Fin m → F,
            (if eval (Fin.cases x z) f = 0 then 1 else 0) := by
          refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
          let e : (Fin m → F) ≃ (Fin m → F) :=
            { toFun := fun w j ↦ w j + u j * y
              invFun := fun z j ↦ z j - u j * y
              left_inv := fun w ↦ by funext j; ring
              right_inv := fun z ↦ by funext j; ring }
          exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      _ = ∑ _y : F, affineHypersurfaceCard F f := by
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_comm, ← affineHypersurfaceCard_eq_double_sum]
      _ = Fintype.card F * affineHypersurfaceCard F f := by
          simp
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
  rw [← mul_assoc, ← pow_succ]

theorem sum_sliceMv_card_sq_le {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) F} (hf_deg : f.totalDegree ≤ d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) :
    ∑ w : Fin m → F, ∑ u : Fin m → F, (affineHypersurfaceCard F (sliceMv f w u)) ^ 2 ≤
      Fintype.card F * (Fintype.card F - 1) * (affineHypersurfaceCard F f) ^ 2 +
        d * Fintype.card F ^ (m + 1) * affineHypersurfaceCard F f := by
  classical
  let ind (w u : Fin m → F) (x y : F) : ℕ :=
    if eval (Fin.cases x (fun j ↦ w j + u j * y)) f = 0 then 1 else 0
  have hsq : ∀ w u : Fin m → F,
      (affineHypersurfaceCard F (sliceMv f w u)) ^ 2 =
        ∑ y₁ : F, ∑ y₂ : F, (∑ x₁ : F, ind w u x₁ y₁) * (∑ x₂ : F, ind w u x₂ y₂) := by
    intro w u
    rw [sq, sliceMv_card_eq_double_sum]
    have hswap : (∑ x : F, ∑ y : F, ind w u x y) = ∑ y : F, ∑ x : F, ind w u x y :=
      Finset.sum_comm
    rw [hswap, Finset.sum_mul_sum]
  simp_rw [hsq]
  have hsplit : ∀ w u : Fin m → F,
      (∑ y₁ : F, ∑ y₂ : F, (∑ x₁ : F, ind w u x₁ y₁) * (∑ x₂ : F, ind w u x₂ y₂)) =
      (∑ y₁ : F, ∑ y₂ ∈ Finset.univ.erase y₁,
        (∑ x₁ : F, ind w u x₁ y₁) * (∑ x₂ : F, ind w u x₂ y₂)) +
      (∑ y : F, (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)) := by
    intro w u
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
    rw [add_comm]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ y₁)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  -- Off-diagonal (`y₁ ≠ y₂`): exact value `q * (q - 1) * N^2`.
  have hoff :
      (∑ w : Fin m → F, ∑ u : Fin m → F,
        ∑ y₁ : F, ∑ y₂ ∈ Finset.univ.erase y₁,
          (∑ x₁ : F, ind w u x₁ y₁) * (∑ x₂ : F, ind w u x₂ y₂)) =
      Fintype.card F * (Fintype.card F - 1) * (affineHypersurfaceCard F f) ^ 2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_comm]
    have hinner : ∀ y₁ : F,
        (∑ p : (Fin m → F) × (Fin m → F), ∑ y₂ ∈ Finset.univ.erase y₁,
          (∑ x₁ : F, ind p.1 p.2 x₁ y₁) * (∑ x₂ : F, ind p.1 p.2 x₂ y₂)) =
        (Fintype.card F - 1) * (affineHypersurfaceCard F f) ^ 2 := by
      intro y₁
      rw [Finset.sum_comm]
      have hpair : ∀ y₂ ∈ Finset.univ.erase y₁,
          (∑ p : (Fin m → F) × (Fin m → F),
            (∑ x₁ : F, ind p.1 p.2 x₁ y₁) * (∑ x₂ : F, ind p.1 p.2 x₂ y₂)) =
          (affineHypersurfaceCard F f) ^ 2 := by
        intro y₂ hy₂
        have hne : y₂ - y₁ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₂).1
        let e : ((Fin m → F) × (Fin m → F)) ≃ ((Fin m → F) × (Fin m → F)) :=
          { toFun := fun p ↦ (fun j ↦ p.1 j + p.2 j * y₁, fun j ↦ p.1 j + p.2 j * y₂)
            invFun := fun z ↦
              (fun j ↦ z.1 j - (z.2 j - z.1 j) * (y₂ - y₁)⁻¹ * y₁,
               fun j ↦ (z.2 j - z.1 j) * (y₂ - y₁)⁻¹)
            left_inv := fun p ↦ by
              ext j
              · dsimp only
                have h1 : (p.1 j + p.2 j * y₂ - (p.1 j + p.2 j * y₁)) * (y₂ - y₁)⁻¹ = p.2 j := by
                  rw [show p.1 j + p.2 j * y₂ - (p.1 j + p.2 j * y₁) = p.2 j * (y₂ - y₁) by ring,
                    mul_assoc, mul_inv_cancel₀ hne, mul_one]
                rw [h1]
                ring
              · dsimp only
                rw [show p.1 j + p.2 j * y₂ - (p.1 j + p.2 j * y₁) = p.2 j * (y₂ - y₁) by ring,
                  mul_assoc, mul_inv_cancel₀ hne, mul_one]
            right_inv := fun z ↦ by
              ext j
              · dsimp only; ring
              · dsimp only
                calc z.1 j - (z.2 j - z.1 j) * (y₂ - y₁)⁻¹ * y₁ +
                      (z.2 j - z.1 j) * (y₂ - y₁)⁻¹ * y₂
                    = z.1 j + (z.2 j - z.1 j) * ((y₂ - y₁) * (y₂ - y₁)⁻¹) := by ring
                  _ = z.2 j := by rw [mul_inv_cancel₀ hne]; ring }
        dsimp only [ind]
        refine (Fintype.sum_equiv e _ (fun z ↦
            (∑ x₁ : F, if eval (Fin.cases x₁ z.1) f = 0 then 1 else 0) *
            (∑ x₂ : F, if eval (Fin.cases x₂ z.2) f = 0 then 1 else 0)) (fun _ ↦ rfl)).trans ?_
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [sq, affineHypersurfaceCard_eq_double_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl hpair, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    rw [Finset.sum_congr rfl fun y₁ _ ↦ hinner y₁, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_assoc]
  -- Diagonal (`y₁ = y₂`): upper bound `d * q^(m + 1) * N`.
  have hdiag :
      (∑ w : Fin m → F, ∑ u : Fin m → F,
        ∑ y : F, (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)) ≤
      d * Fintype.card F ^ (m + 1) * affineHypersurfaceCard F f := by
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin m → F,
        (∑ w : Fin m → F, ∑ y : F,
          (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)) ≤
        d * Fintype.card F * affineHypersurfaceCard F f := by
      intro u
      rw [Finset.sum_comm]
      have hy_le : ∀ y : F,
          (∑ w : Fin m → F, (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)) ≤
          d * affineHypersurfaceCard F f := by
        intro y
        let e : (Fin m → F) ≃ (Fin m → F) :=
          { toFun := fun w j ↦ w j + u j * y
            invFun := fun z j ↦ z j - u j * y
            left_inv := fun w ↦ by funext j; ring
            right_inv := fun z ↦ by funext j; ring }
        dsimp only [ind]
        refine (Fintype.sum_equiv e _ (fun z ↦
            (∑ x₁ : F, if eval (Fin.cases x₁ z) f = 0 then 1 else 0) *
            (∑ x₂ : F, if eval (Fin.cases x₂ z) f = 0 then 1 else 0))
            (fun _ ↦ rfl)).trans_le ?_
        calc ∑ z : Fin m → F,
              (∑ x₁ : F, if eval (Fin.cases x₁ z) f = 0 then 1 else 0) *
              (∑ x₂ : F, if eval (Fin.cases x₂ z) f = 0 then 1 else 0)
            ≤ ∑ z : Fin m → F,
                (∑ x₁ : F, if eval (Fin.cases x₁ z) f = 0 then 1 else 0) * d :=
              Finset.sum_le_sum fun z _ ↦
                Nat.mul_le_mul_left _ (card_fiber_zeros_le hf_deg hf_lead z)
          _ = d * affineHypersurfaceCard F f := by
              rw [← Finset.sum_mul, ← affineHypersurfaceCard_eq_double_sum, mul_comm]
      calc ∑ y : F, ∑ w : Fin m → F,
              (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)
          ≤ ∑ _y : F, d * affineHypersurfaceCard F f := Finset.sum_le_sum fun y _ ↦ hy_le y
        _ = d * Fintype.card F * affineHypersurfaceCard F f := by
            simp [mul_assoc, mul_left_comm]
    calc ∑ u : Fin m → F, ∑ w : Fin m → F, ∑ y : F,
            (∑ x₁ : F, ind w u x₁ y) * (∑ x₂ : F, ind w u x₂ y)
        ≤ ∑ _u : Fin m → F, d * Fintype.card F * affineHypersurfaceCard F f :=
          Finset.sum_le_sum fun u _ ↦ hinner u
      _ = d * Fintype.card F ^ (m + 1) * affineHypersurfaceCard F f := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            smul_eq_mul, pow_succ]
          ring
  rw [hoff]
  exact Nat.add_le_add_left hdiag _

theorem card_sub_one_mul_le_sum_sliceMv_card {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : MvPolynomial (Fin (m + 1)) F) (w₀ : Fin m → F) :
    (Fintype.card F - 1) * affineHypersurfaceCard F f ≤
      ∑ u : Fin m → F, affineHypersurfaceCard F (sliceMv f w₀ u) := by
  classical
  simp_rw [sliceMv_card_eq_double_sum]
  have hge :
      (∑ u : Fin m → F, ∑ x : F, ∑ y ∈ Finset.univ.erase (0 : F),
        if eval (Fin.cases x (fun j ↦ w₀ j + u j * y)) f = 0 then 1 else 0) ≤
      ∑ u : Fin m → F, ∑ x : F, ∑ y : F,
        if eval (Fin.cases x (fun j ↦ w₀ j + u j * y)) f = 0 then 1 else 0 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
      Finset.sum_le_sum_of_subset (Finset.erase_subset 0 Finset.univ)
  refine le_trans (le_of_eq ?_) hge
  calc (Fintype.card F - 1) * affineHypersurfaceCard F f
      = ∑ _y ∈ Finset.univ.erase (0 : F), affineHypersurfaceCard F f := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            smul_eq_mul]
    _ = ∑ y ∈ Finset.univ.erase (0 : F), ∑ z : Fin m → F, ∑ x : F,
          if eval (Fin.cases x z) f = 0 then 1 else 0 := by
          simp_rw [affineHypersurfaceCard_eq_double_sum]
    _ = ∑ y ∈ Finset.univ.erase (0 : F), ∑ u : Fin m → F, ∑ x : F,
          if eval (Fin.cases x (fun j ↦ w₀ j + u j * y)) f = 0 then 1 else 0 := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
          let e : (Fin m → F) ≃ (Fin m → F) :=
            { toFun := fun u j ↦ w₀ j + u j * y
              invFun := fun z j ↦ (z j - w₀ j) * y⁻¹
              left_inv := fun u ↦ by
                funext j
                dsimp only
                rw [add_sub_cancel_left, mul_assoc, mul_inv_cancel₀ hy0, mul_one]
              right_inv := fun z ↦ by
                funext j
                dsimp only
                rw [mul_assoc, inv_mul_cancel₀ hy0, mul_one, add_sub_cancel] }
          exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    _ = ∑ u : Fin m → F, ∑ y ∈ Finset.univ.erase (0 : F), ∑ x : F,
          if eval (Fin.cases x (fun j ↦ w₀ j + u j * y)) f = 0 then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ u : Fin m → F, ∑ x : F, ∑ y ∈ Finset.univ.erase (0 : F),
          if eval (Fin.cases x (fun j ↦ w₀ j + u j * y)) f = 0 then 1 else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

end SliceMoments

end MvPolynomial
