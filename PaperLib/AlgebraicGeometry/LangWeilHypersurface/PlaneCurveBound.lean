module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineHypersurface
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.FunctionFieldWeil
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.FunctionField.Consequences.PlaneModel
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.PlaneCurve.Basic
import TauCeti.FieldTheory.FunctionField.PlaneCurve.ConstantField
import Mathlib.FieldTheory.Perfect
import TauCeti.RingTheory.Polynomial.Localization
import TauCeti.RingTheory.Polynomial.Radical
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Plane Curve Point-Count Bounds over Finite Fields

This module deduces explicit affine point-count bounds for plane curves $f \in F[X_0, X_1]$ over
arbitrary finite fields $F$ under standard Lean axioms from the function-field Hasse--Weil theorem
(`TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt`) and Stichtenoth's plane-model
genus bound (`TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two`):

1. **Weighted Sylvester resultant degree bound**: `natDegree_resultant_le_weighted` and
   `natDegree_leadingCoeff_mul_discr_le`.
2. **Irreducible plane curve bound**: for every absolutely irreducible $f \in F[X_0, X_1]$ of total
   degree $d \ge 2$,
   $$|N_F(f) - q| \le (d - 1)(d - 2)\sqrt{q} + d^3,$$
   proved via $K = \mathrm{Frac}(F[X_0, X_1]/(f))$, Hasse--Weil, $2g \le (d - 1)(d - 2)$, and
   Kummer's theorem (`TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue`) away from the
   roots of $lc(f) \cdot \mathrm{discr}_{X_1}(f)$.
3. **Dimension-two Cafure--Matera bound**: every absolutely irreducible $f \in F[X_0, X_1]$
   satisfies `MvPolynomial.SatisfiesCafureMateraBound` (since $d^3 \le 5 d^{13/3}$).
-/

public section

open scoped Polynomial Polynomial.Bivariate IntermediateField

namespace MvPolynomial

/-! ### 1. Generalized weighted Sylvester resultant degree bound -/

section WeightedSylvester

private lemma sum_sylvester_weight_general {m n dP dQ : ℕ} (σ : Equiv.Perm (Fin (m + n)))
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

/-- Weighted Sylvester resultant degree bound for general total-degree envelopes `dP ≥ m`,
`dQ ≥ n`. -/
theorem natDegree_resultant_le_weighted {K : Type*} [CommRing K] {m n dP dQ : ℕ}
    (hm : m ≤ dP) (hn : n ≤ dQ) {P Q : K[X][Y]}
    (hP : ∀ r ≤ m, (P.coeff r).natDegree ≤ dP - r)
    (hQ : ∀ s ≤ n, (Q.coeff s).natDegree ≤ dQ - s) :
    (P.resultant Q m n).natDegree ≤ m * dQ + n * dP - m * n := by
  classical
  refine Polynomial.natDegree_le_of_degree_le ?_
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
  by_cases hprod : (∏ j : Fin (m + n), Polynomial.sylvester P Q m n (σ j) j) = 0
  · simp [hprod]
  have hne (j : Fin (m + n)) : Polynomial.sylvester P Q m n (σ j) j ≠ 0 :=
    fun hj ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ j) hj)
  have h_left (j : Fin m) : (σ (Fin.castAdd n j) : ℕ) ≤ (j : ℕ) + dQ ∧
      (Polynomial.sylvester P Q m n (σ (Fin.castAdd n j)) (Fin.castAdd n j)).natDegree ≤
        dQ + (j : ℕ) - (σ (Fin.castAdd n j) : ℕ) := by
    have hj := hne (Fin.castAdd n j)
    rw [Polynomial.sylvester_apply_of_lt P Q _ _ (by simp)] at hj ⊢
    split_ifs at hj ⊢ with hcond
    · rw [Fin.val_castAdd] at hcond ⊢
      exact ⟨by omega, (hQ _ (by omega)).trans (by omega)⟩
    · exact (hj rfl).elim
  have h_right (k : Fin n) : (σ (Fin.natAdd m k) : ℕ) ≤ dP + (k : ℕ) ∧
      (Polynomial.sylvester P Q m n (σ (Fin.natAdd m k)) (Fin.natAdd m k)).natDegree ≤
        dP + (k : ℕ) - (σ (Fin.natAdd m k) : ℕ) := by
    have hk := hne (Fin.natAdd m k)
    rw [Polynomial.sylvester_apply_of_le P Q _ _ (by simp)] at hk ⊢
    split_ifs at hk ⊢ with hcond
    · rw [Fin.val_natAdd] at hcond ⊢
      refine ⟨by omega, ?_⟩
      rw [show (σ (Fin.natAdd m k) : ℕ) + m - (m + (k : ℕ)) =
          (σ (Fin.natAdd m k) : ℕ) - (k : ℕ) by omega]
      exact (hP _ (by omega)).trans (by omega)
    · exact (hk rfl).elim
  refine (Polynomial.degree_smul_le (Equiv.Perm.sign σ : ℤ) _).trans
    (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_))
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  rw [Fin.sum_univ_add]
  exact (Nat.add_le_add (Finset.sum_le_sum fun j _ ↦ (h_left j).2)
    (Finset.sum_le_sum fun k _ ↦ (h_right k).2)).trans_eq
    (sum_sylvester_weight_general σ (fun j ↦ (h_left j).1) (fun k ↦ (h_right k).1))

private lemma bivariate_coeff_natDegree_le_totalDegree {K : Type*} [CommSemiring K]
    (f : MvPolynomial (Fin 2) K) (r : ℕ) :
    (((Polynomial.Bivariate.equivMvPolynomial K).symm f).coeff r).natDegree ≤
      f.totalDegree - r := by
  classical
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_tot : s 0 + s 1 ≤ f.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hs
  have hmon : (Polynomial.Bivariate.equivMvPolynomial K).symm (monomial s (f.coeff s)) =
      Polynomial.C (Polynomial.C (f.coeff s) * Polynomial.X ^ s 0) * Polynomial.X ^ s 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, map_mul, map_mul,
      map_pow, map_pow, Polynomial.Bivariate.equivMvPolynomial_symm_C,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
      Polynomial.Bivariate.equivMvPolynomial_symm_X_1, ← mul_assoc, ← Polynomial.C_pow,
      ← Polynomial.C_mul]
  dsimp only [Function.comp_apply]
  rw [hmon, Polynomial.coeff_C_mul_X_pow]
  split_ifs with hrs
  · subst hrs
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow_le _).trans (by omega))
  · simp

private lemma natDegree_leadingCoeff_mul_discr_le {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K}
    (hdeg : 1 ≤ ((Polynomial.Bivariate.equivMvPolynomial K).symm f).natDegree) :
    let φ := (Polynomial.Bivariate.equivMvPolynomial K).symm f
    (φ.leadingCoeff * φ.discr).natDegree ≤ f.totalDegree * (f.totalDegree - 1) := by
  intro φ
  set m := φ.natDegree
  set d := f.totalDegree
  have hm_le_d : m ≤ d := Polynomial.Bivariate.natDegree_equivMvPolynomial_symm_le le_rfl
  have hd_pos : 1 ≤ d := hdeg.trans hm_le_d
  have hres := Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  have hsign_unit : IsUnit ((-1 : K[X]) ^ (m * (m - 1) / 2)) :=
    (isUnit_one.neg).pow _
  have hdeg_eq : (φ.leadingCoeff * φ.discr).natDegree =
      (φ.resultant φ.derivative m (m - 1)).natDegree := by
    rw [hres, mul_assoc]
    rcases eq_or_ne (φ.leadingCoeff * φ.discr) 0 with h0 | h0
    · simp [h0]
    · have hsign_ne : ((-1 : K[X]) ^ (m * (m - 1) / 2)) ≠ 0 := hsign_unit.ne_zero
      rw [Polynomial.natDegree_mul hsign_ne h0]
      have hsign_deg : ((-1 : K[X]) ^ (m * (m - 1) / 2)).natDegree = 0 := by
        rw [← Polynomial.C_1, ← map_neg, ← map_pow, Polynomial.natDegree_C]
      rw [hsign_deg, zero_add]
  rw [hdeg_eq]
  have hP : ∀ r ≤ m, (φ.coeff r).natDegree ≤ d - r := fun r _ ↦
    bivariate_coeff_natDegree_le_totalDegree f r
  have hQ : ∀ s ≤ m - 1, (φ.derivative.coeff s).natDegree ≤ (d - 1) - s := fun s _ ↦ by
    rw [Polynomial.coeff_derivative,
      show ((s : K[X]) + 1) = Polynomial.C ((s + 1 : ℕ) : K) by simp, mul_comm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((bivariate_coeff_natDegree_le_totalDegree f (s + 1)).trans (by omega))
  have hbound := natDegree_resultant_le_weighted hm_le_d (by omega : m - 1 ≤ d - 1) hP hQ
  refine hbound.trans ?_
  have hsq : m * (d - 1) + (m - 1) * d ≤ d * (d - 1) + m * (m - 1) := by
    zify [hdeg, hd_pos]
    nlinarith
  omega

end WeightedSylvester

/-! ### 2. Nonzero partial derivative of irreducible polynomials over finite fields -/

section NonzeroPartial

/-- Over a finite field `F`, every irreducible multivariate polynomial `f ∈ F[X_σ]` has at least
one nonzero partial derivative (otherwise `f` is a `p`-th power, contradicting irreducibility). -/
theorem exists_pderiv_ne_zero_of_irreducible_finite {F σ : Type*} [Field F] [Finite F]
    {f : MvPolynomial σ F} (hf : Irreducible f) :
    ∃ i : σ, pderiv i f ≠ 0 := by
  classical
  by_contra! hall
  set p := ringChar F
  have hp_ne0 : p ≠ 0 := by
    intro h0
    have _ : CharP F 0 := h0 ▸ ringChar.charP F
    have _ : CharZero F := CharP.charP_to_charZero F
    exact absurd (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective)
      (not_infinite_iff_finite.mpr ‹Finite F›)
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have _ : CharP F p := ringChar.charP F
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hdvd : ∀ s ∈ f.support, ∀ i : σ, p ∣ s i := fun s hs i ↦ by
    rcases Nat.eq_zero_or_pos (s i) with hi0 | hi_pos
    · rw [hi0]; exact dvd_zero p
    · have hcoeff : (pderiv i f).coeff (s - Finsupp.single i 1) = 0 := by
        rw [hall i]; simp
      rw [coeff_pderiv] at hcoeff
      have hsub_add : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      have hval : ((s - Finsupp.single i 1 : σ →₀ ℕ) i) + 1 = s i := by simp; omega
      rw [hsub_add] at hcoeff
      have hcast_eq : (((s - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : F) + 1 = ((s i : ℕ) : F) := by
        simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast : ℕ → F) hval
      rw [hcast_eq, mul_comm] at hcoeff
      have hf_ne : f.coeff s ≠ 0 := mem_support_iff.mp hs
      have hcast0 : ((s i : ℕ) : F) = 0 := (mul_eq_zero.mp hcoeff).resolve_right hf_ne
      exact (CharP.cast_eq_zero_iff F p (s i)).mp hcast0
  have hfrob_surj : Function.Surjective (frobenius F p) :=
    Finite.surjective_of_injective (frobenius_inj F p)
  choose c hc using fun s : σ →₀ ℕ ↦ hfrob_surj (f.coeff s)
  let g : MvPolynomial σ F :=
    ∑ s ∈ f.support, monomial (s.mapRange (· / p) (Nat.zero_div p)) (c s)
  have hgp : g ^ p = f := by
    change frobenius (MvPolynomial σ F) p g = f
    rw [map_sum]
    conv_rhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    change (monomial (s.mapRange (· / p) (Nat.zero_div p)) (c s)) ^ p = monomial s (f.coeff s)
    rw [monomial_pow]
    refine congrArg₂ (fun a b ↦ monomial a b) ?_ (hc s)
    ext i
    change p * (s i / p) = s i
    exact Nat.mul_div_cancel' (hdvd s hs i)
  have hgp_split : f = g * g ^ (p - 1) := by
    rw [← hgp, ← pow_succ', Nat.sub_add_cancel hp_prime.one_le]
  have hg_unit : IsUnit g := by
    rcases hf.isUnit_or_isUnit hgp_split with hu | hu
    · exact hu
    · exact (isUnit_pow_iff (by have := hp_prime.two_le; omega : p - 1 ≠ 0)).mp hu
  exact hf.not_isUnit (hgp ▸ hg_unit.pow p)

end NonzeroPartial

/-! ### 3. Irreducible plane curve point-count bound via Hasse--Weil and Kummer -/

section IrreduciblePlaneCurve

private lemma eval_map_evalRingHom_equivMvPolynomial_symm {F : Type*} [CommRing F]
    (f : MvPolynomial (Fin 2) F) (a b : F) :
    (((Polynomial.Bivariate.equivMvPolynomial F).symm f).map (Polynomial.evalRingHom a)).eval b =
      eval ![a, b] f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [Polynomial.Bivariate.equivMvPolynomial_symm_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp, Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
    · simp [hp, Polynomial.Bivariate.equivMvPolynomial_symm_X_1]

private lemma card_places_over_le_finrank {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K] (P : TauCeti.Place F (RatFunc F)) :
    Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P} ≤
      Module.finrank (RatFunc F) K := by
  classical
  have hfin : ({Q : TauCeti.Place F K | Q.restrict F (RatFunc F) = P}).Finite :=
    TauCeti.Place.finite_setOf_restrict_eq F (RatFunc F) P
  have hfin1 : ({Q : TauCeti.Place F K | Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P}).Finite :=
    hfin.subset fun Q hQ ↦ hQ.2
  change Nat.card ({Q : TauCeti.Place F K | Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P}) ≤ _
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin1]
  have hle := TauCeti.Place.sum_ramificationIdx_mul_relativeDegree_le_finrank F (RatFunc F) P
    hfin1.toFinset fun Q hQ ↦ (hfin1.mem_toFinset.mp hQ).2
  calc hfin1.toFinset.card
      = ∑ _Q ∈ hfin1.toFinset, 1 := by simp
    _ ≤ ∑ Q ∈ hfin1.toFinset,
          TauCeti.Place.ramificationIdx (RatFunc F) Q *
            TauCeti.Place.relativeDegree F (RatFunc F) Q :=
        Finset.sum_le_sum fun Q _ ↦
          let _ := TauCeti.Place.finiteDimensional_residueField_restrict F (RatFunc F) Q
          Nat.mul_le_mul
            (TauCeti.Place.ramificationIdx_pos (RatFunc F) Q)
            (TauCeti.Place.one_le_relativeDegree F (RatFunc F) Q)
    _ ≤ Module.finrank (RatFunc F) K := hle

private lemma card_fiber_eq_at_good_point {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Algebra (RatFunc F) K] [IsScalarTower F (RatFunc F) K]
    [FiniteDimensional (RatFunc F) K]
    {f : MvPolynomial (Fin 2) F} {y : K}
    (hy_gen : (RatFunc F)⟮y⟯ = ⊤)
    (hmin_eq : let φ := (Polynomial.Bivariate.equivMvPolynomial F).symm f
      minpoly (RatFunc F) y =
        Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
          φ.map (algebraMap F[X] (RatFunc F)))
    {a : F}
    (hlc_a : ((Polynomial.Bivariate.equivMvPolynomial F).symm f).leadingCoeff.eval a ≠ 0)
    (hD_a : ((Polynomial.Bivariate.equivMvPolynomial F).symm f).discr.eval a ≠ 0) :
    let P_a := TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)
    Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P_a} =
      Nat.card {b : F // eval ![a, b] f = 0} := by
  classical
  intro P_a
  set φ := (Polynomial.Bivariate.equivMvPolynomial F).symm f
  set lc := φ.leadingCoeff
  have hPa_deg : P_a.degree = 1 := TauCeti.Place.degree_adicOfIrreducible_X_sub_C a
  let e_a : F ≃ₐ[F] P_a.ResidueField := P_a.residueFieldEquivOfDegreeEqOne hPa_deg
  -- Embed `F[X]` into `P_a.integers`, reducing modulo `P_a` to evaluation at `a`.
  let ι_a : F[X] →+* P_a.integers :=
    { toFun := fun p ↦ ⟨algebraMap F[X] (RatFunc F) p, by
        by_contra h
        exact TauCeti.Place.adicOfIrreducible_ne_infty _
          (TauCeti.Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨p, h⟩)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have hι_coe : (algebraMap P_a.integers (RatFunc F)).comp ι_a = algebraMap F[X] (RatFunc F) :=
    RingHom.ext fun _ ↦ rfl
  have hres_ι : (IsLocalRing.residue P_a.integers).comp ι_a =
      e_a.toRingHom.comp (Polynomial.evalRingHom a) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      change IsLocalRing.residue P_a.integers (ι_a (Polynomial.C c)) = e_a c
      rw [TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
      have hC : ι_a (Polynomial.C c) = algebraMap F P_a.integers c := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) (Polynomial.C c) = algebraMap F (RatFunc F) c
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F)]
      rw [hC, IsScalarTower.algebraMap_apply F P_a.integers P_a.ResidueField]
      rfl
    · simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_X]
      change IsLocalRing.residue P_a.integers (ι_a Polynomial.X) = e_a a
      rw [TauCeti.Place.residueFieldEquivOfDegreeEqOne_apply]
      have hX : ι_a Polynomial.X =
          ⟨RatFunc.X, TauCeti.Place.X_mem_integers_adicOfIrreducible _⟩ := Subtype.ext <| by
        change algebraMap F[X] (RatFunc F) Polynomial.X = RatFunc.X
        exact RatFunc.algebraMap_X
      rw [hX]
      exact TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C a
  -- `ι_a lc` is a unit in `P_a.integers`.
  have hres_lc : IsLocalRing.residue P_a.integers (ι_a lc) = e_a (lc.eval a) :=
    RingHom.congr_fun hres_ι lc
  have hlc_unit : IsUnit (ι_a lc) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, hres_lc]
    exact (map_ne_zero_iff e_a e_a.injective).mpr hlc_a
  let u_lc : P_a.integersˣ := hlc_unit.unit
  let u_lc_inv : P_a.integers := (u_lc⁻¹ : P_a.integersˣ)
  have hu_lc_inv_mul : u_lc_inv * ι_a lc = 1 := u_lc.inv_mul
  have hu_lc_coe : (algebraMap P_a.integers (RatFunc F)) u_lc_inv =
      (algebraMap F[X] (RatFunc F) lc)⁻¹ := by
    have hmul : (algebraMap P_a.integers (RatFunc F)) u_lc_inv *
        algebraMap F[X] (RatFunc F) lc = 1 := by
      have h1 := congrArg (algebraMap P_a.integers (RatFunc F)) hu_lc_inv_mul
      rw [map_mul, map_one] at h1
      exact h1
    exact eq_inv_of_mul_eq_one_left hmul
  have hres_ulc_inv : IsLocalRing.residue P_a.integers u_lc_inv =
      e_a (lc.eval a)⁻¹ := by
    have hmul : IsLocalRing.residue P_a.integers u_lc_inv * e_a (lc.eval a) = 1 := by
      rw [← hres_lc, ← map_mul, hu_lc_inv_mul, map_one]
    rw [map_inv₀]
    exact eq_inv_of_mul_eq_one_left hmul
  -- Lift `minpoly (RatFunc F) y` to `φ_int ∈ Polynomial P_a.integers`.
  let φ_int : Polynomial P_a.integers := Polynomial.C u_lc_inv * φ.map ι_a
  have hφ_int_min : φ_int.map (algebraMap P_a.integers (RatFunc F)) = minpoly (RatFunc F) y := by
    rw [hmin_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hι_coe, hu_lc_coe]
  -- Reduce `φ_int` modulo `P_a`: it is the image of `ψ_a ∈ Polynomial F` under `e_a`.
  let φ_a : Polynomial F := φ.map (Polynomial.evalRingHom a)
  let ψ_a : Polynomial F := Polynomial.C (lc.eval a)⁻¹ * φ_a
  have hφ_int_res : φ_int.map (IsLocalRing.residue P_a.integers) = ψ_a.map e_a.toRingHom := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hres_ι, hres_ulc_inv,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
    rfl
  -- `ψ_a` is monic and separable, hence a product of pairwise distinct monic irreducibles.
  have hφ_a_lc : φ_a.leadingCoeff = lc.eval a :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (Polynomial.evalRingHom a) hlc_a
  have hφ_a_ne : φ_a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hφ_a_lc.symm ▸ hlc_a)
  have hψ_a_monic : ψ_a.Monic := by
    rw [show ψ_a = φ_a * Polynomial.C (φ_a.leadingCoeff)⁻¹ by rw [hφ_a_lc, mul_comm]]
    exact Polynomial.monic_mul_leadingCoeff_inv hφ_a_ne
  have hφ_a_sep : φ_a.Separable :=
    (Polynomial.separable_map_iff_map_discr_ne_zero φ (Polynomial.evalRingHom a) hlc_a).mpr hD_a
  have hψ_a_sep : ψ_a.Separable := by
    rw [Polynomial.Separable, Polynomial.derivative_C_mul]
    have hc_cop : ∀ p : Polynomial F, IsCoprime (Polynomial.C (lc.eval a)⁻¹) p := fun p ↦
      ⟨Polynomial.C (lc.eval a), 0, by
        rw [zero_mul, add_zero, ← Polynomial.C_mul, mul_inv_cancel₀ hlc_a, map_one]⟩
    exact ((hc_cop _).mul_left (hc_cop _).symm).mul_right ((hc_cop _).mul_left hφ_a_sep)
  have hψ_a_sqf : Squarefree ψ_a := hψ_a_sep.squarefree
  set fac := UniqueFactorizationMonoid.normalizedFactors ψ_a
  have hfac_nodup : fac.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro q
    by_contra hgt
    have h2 : 2 ≤ fac.count q := by omega
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q
        (Multiset.count_pos.mp (Nat.lt_of_lt_of_le (by decide) h2))
    have hle_m : ({q, q} : Multiset (Polynomial F)) ≤ fac := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r = q
      · subst hr; simp [h2]
      · simp [hr]
    have hdvd_prod : q * q ∣ fac.prod := by
      have := Multiset.prod_dvd_prod_of_le hle_m
      simpa using this
    have hdvd_ψ : q * q ∣ ψ_a :=
      hdvd_prod.trans (UniqueFactorizationMonoid.prod_normalizedFactors hψ_a_monic.ne_zero).dvd
    exact hq_irr.not_isUnit (hψ_a_sqf q hdvd_ψ)
  set S : Finset (Polynomial F) := fac.toFinset
  have hS_irr : ∀ q : S, Irreducible q.val := fun q ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor q.val
      (Multiset.mem_toFinset.mp q.property)
  have hS_monic : ∀ q : S, q.val.Monic := fun q ↦ by
    have hnorm : normalize q.val = q.val :=
      UniqueFactorizationMonoid.normalize_normalized_factor q.val
          (Multiset.mem_toFinset.mp q.property)
    have hq_ne : q.val ≠ 0 := (hS_irr q).ne_zero
    have hmon_norm : (normalize q.val).Monic := Polynomial.monic_normalize hq_ne
    rwa [hnorm] at hmon_norm
  have hS_prod : ∏ q : S, q.val = ψ_a := by
    have hprod_eq : ∏ q : S, q.val = fac.prod := by
      rw [show (∏ q : S, q.val) = ∏ q ∈ S, q from Finset.prod_coe_sort S id]
      change (S.val.map id).prod = fac.prod
      rw [Multiset.map_id, show S.val = fac from Multiset.toFinset_val fac ▸ hfac_nodup.dedup]
    rw [hprod_eq]
    refine Polynomial.eq_of_monic_of_associated ?_ hψ_a_monic
      (UniqueFactorizationMonoid.prod_normalizedFactors hψ_a_monic.ne_zero)
    rw [← hprod_eq]
    exact Polynomial.monic_prod_of_monic Finset.univ (fun q : S ↦ q.val) fun q _ ↦ hS_monic q
  -- Apply Kummer's theorem (`exists_equiv_restrict_eq_of_prod_eq_map_residue`).
  let γ : S → Polynomial P_a.ResidueField := fun q ↦ q.val.map e_a.toRingHom
  have hγ_monic : ∀ q : S, (γ q).Monic := fun q ↦ (hS_monic q).map e_a.toRingHom
  have hγ_irr : ∀ q : S, Irreducible (γ q) := fun q ↦
    (MulEquiv.irreducible_iff (Polynomial.mapEquiv e_a.toRingEquiv).toMulEquiv).mpr (hS_irr q)
  have hγ_inj : Function.Injective γ := fun q₁ q₂ h ↦
    Subtype.ext (Polynomial.map_injective e_a.toRingHom e_a.injective h)
  have hγ_prod : ∏ q : S, γ q = φ_int.map (IsLocalRing.residue P_a.integers) := by
    rw [hφ_int_res, ← hS_prod, Polynomial.map_prod]
  obtain ⟨eK, heK⟩ := TauCeti.Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
    (k := F) (k' := F) (F := RatFunc F) (F' := K) (TauCeti.IsFunctionField.ratFunc F)
    P_a hy_gen hφ_int_min hγ_monic hγ_irr hγ_inj hγ_prod
  -- Relate degree-one places over `P_a` to linear factors in `S`, and those to roots `b : F`.
  have hdeg_iff : ∀ Q : {Q : TauCeti.Place F K // Q.restrict F (RatFunc F) = P_a},
      Q.val.degree = 1 ↔ (eK.symm Q).val.natDegree = 1 := fun Q ↦ by
    have hdegQ := TauCeti.Place.degree_eq_degree_restrict_mul_relativeDegree F (RatFunc F) Q.val
    rw [Q.property, hPa_deg, one_mul] at hdegQ
    have hrel := heK (eK.symm Q)
    rw [Equiv.apply_symm_apply] at hrel
    rw [hdegQ, hrel]
    simp [γ]
  have hcard1 : Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧ Q.restrict F (RatFunc F) = P_a} =
      Nat.card {q : S // q.val.natDegree = 1} := by
    refine Nat.card_congr
      { toFun := fun Q ↦ ⟨eK.symm ⟨Q.val, Q.property.2⟩,
          (hdeg_iff ⟨Q.val, Q.property.2⟩).mp Q.property.1⟩
        invFun := fun q ↦ ⟨(eK q.val).val,
          (hdeg_iff (eK q.val)).mpr (by simpa using q.property), (eK q.val).property⟩
        left_inv := fun Q ↦ Subtype.ext (by simp)
        right_inv := fun q ↦ Subtype.ext (by simp) }
  rw [hcard1]
  have heval_iff : ∀ b : F, eval ![a, b] f = 0 ↔ ψ_a.eval b = 0 := fun b ↦ by
    have hφb : φ_a.eval b = eval ![a, b] f :=
      eval_map_evalRingHom_equivMvPolynomial_symm f a b
    simp only [ψ_a, Polynomial.eval_mul, Polynomial.eval_C, hφb, mul_eq_zero,
      inv_eq_zero, hlc_a, false_or]
  refine Nat.card_congr
    { toFun := fun q ↦ ⟨-(q.val.val.coeff 0), by
        rw [heval_iff]
        have hq_eq : q.val.val = Polynomial.X - Polynomial.C (-(q.val.val.coeff 0)) := by
          rw [map_neg, sub_neg_eq_add]
          exact (hS_monic q.val).eq_X_add_C q.property
        have hdvd : q.val.val ∣ ψ_a := by
          rw [← hS_prod]
          exact Finset.dvd_prod_of_mem (fun r : S ↦ r.val) (Finset.mem_univ q.val)
        rw [hq_eq] at hdvd
        exact Polynomial.dvd_iff_isRoot.mp hdvd⟩
      invFun := fun b ↦ ⟨⟨Polynomial.X - Polynomial.C b.val, by
        rw [Multiset.mem_toFinset]
        have hdvd : Polynomial.X - Polynomial.C b.val ∣ ψ_a :=
          Polynomial.dvd_iff_isRoot.mpr ((heval_iff b.val).mp b.property)
        have hirr_lin : Irreducible (Polynomial.X - Polynomial.C b.val) :=
          Polynomial.irreducible_X_sub_C b.val
        obtain ⟨r, hr_mem, hr_assoc⟩ :=
          UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hψ_a_monic.ne_zero
            hirr_lin hdvd
        have hr_eq : r = Polynomial.X - Polynomial.C b.val :=
          Polynomial.eq_of_monic_of_associated
            (hS_monic ⟨r, Multiset.mem_toFinset.mpr hr_mem⟩) (Polynomial.monic_X_sub_C b.val)
            hr_assoc.symm
        exact hr_eq ▸ hr_mem⟩, Polynomial.natDegree_X_sub_C b.val⟩
      left_inv := fun q ↦ Subtype.ext (Subtype.ext <| by
        simp only [map_neg, sub_neg_eq_add]
        exact ((hS_monic q.val).eq_X_add_C q.property).symm)
      right_inv := fun b ↦ Subtype.ext (by simp) }

private lemma abs_affineHypersurfaceCard_sub_card_le_of_pderiv_one {F : Type*} [Field F]
    [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible)
    (hd : 2 ≤ f.totalDegree) (hp1 : pderiv 1 f ≠ 0) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        (f.totalDegree : ℝ) ^ 3 := by
  classical
  set q := Fintype.card F
  set d := f.totalDegree
  set φ := (Polynomial.Bivariate.equivMvPolynomial F).symm f
  set m := φ.natDegree
  have hφ_irr : Irreducible φ :=
    (MulEquiv.irreducible_iff (Polynomial.Bivariate.equivMvPolynomial F).symm).mpr hf.irreducible
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have h0 : φ.natDegree = 0 := by omega
    obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h0
    apply hp1
    have hder : φ.derivative = 0 := by rw [← hc, Polynomial.derivative_C]
    simpa [φ, hder] using Polynomial.Bivariate.pderiv_one_equivMvPolynomial (R := F) φ
  have hm_le_d : m ≤ d := Polynomial.Bivariate.natDegree_equivMvPolynomial_symm_le le_rfl
  -- Build the function field `K = Frac(F[X_0, X_1] / (f))`.
  have hprime_f : (Ideal.span {f}).IsPrime :=
    (Ideal.span_singleton_prime hf.ne_zero).mpr hf.irreducible.prime
  have _ : IsDomain (MvPolynomial (Fin 2) F ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime_f
  let R := MvPolynomial (Fin 2) F ⧸ Ideal.span {f}
  let K := FractionRing R
  let π : MvPolynomial (Fin 2) F →ₐ[F] K :=
    (IsScalarTower.toAlgHom F R K).comp (Ideal.Quotient.mkₐ F (Ideal.span {f}))
  let x : K := π (X 0)
  let y : K := π (X 1)
  have haeval_eq_π : ∀ g : MvPolynomial (Fin 2) F, aeval ![x, y] g = π g := fun g ↦
    AlgHom.congr_fun (algHom_ext fun i ↦ by fin_cases i <;> simp [x, y]) g
  have hker_π : ∀ g : MvPolynomial (Fin 2) F, π g = 0 ↔ f ∣ g := fun g ↦ by
    change algebraMap R K (Ideal.Quotient.mk (Ideal.span {f}) g) = 0 ↔ f ∣ g
    rw [map_eq_zero_iff _ (IsFractionRing.injective R K), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  have hf_xy : aeval ![x, y] f = 0 := by rw [haeval_eq_π, hker_π]
  have hx_trans : Transcendental F x := by
    intro halg
    obtain ⟨p, hp0, hp_ev⟩ := halg
    let g : MvPolynomial (Fin 2) F := Polynomial.aeval (X 0) p
    have hg_eq : (Polynomial.Bivariate.equivMvPolynomial F).symm g = Polynomial.C p := by
      have hcomp : ((Polynomial.Bivariate.equivMvPolynomial F).symm.toAlgHom.comp
          (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F))) =
          (Polynomial.CAlgHom (R := F)).comp (AlgHom.id F F[X]) := by
        ext
        simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0]
      simpa [g] using AlgHom.congr_fun hcomp p
    have hg0 : π g = 0 := by
      rw [← haeval_eq_π]
      have hcomp : (aeval ![x, y]).comp (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) F)) =
          Polynomial.aeval x := by ext; simp
      simpa [g] using (AlgHom.congr_fun hcomp p).trans hp_ev
    have hdvd : f ∣ g := (hker_π g).mp hg0
    have hdvd_φ : φ ∣ Polynomial.C p := by
      rw [← hg_eq]
      exact map_dvd (Polynomial.Bivariate.equivMvPolynomial F).symm hdvd
    have hle := Polynomial.natDegree_le_of_dvd hdvd_φ (Polynomial.C_ne_zero.mpr hp0)
    rw [Polynomial.natDegree_C] at hle
    omega
  have hgen_xy : F⟮x, y⟯ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    obtain ⟨pa, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨pb, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : ∀ p : MvPolynomial (Fin 2) F, π p ∈ F⟮x, y⟯ := fun p ↦ by
      rw [← haeval_eq_π]
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [aeval_C]
        exact IntermediateField.algebraMap_mem _ c
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | mul_X p₁ i hp₁ =>
        rw [map_mul, aeval_X]
        refine mul_mem hp₁ ?_
        fin_cases i
        · exact IntermediateField.mem_adjoin_pair_left F x y
        · exact IntermediateField.mem_adjoin_pair_right F x y
    exact div_mem (hmem pa) (hmem pb)
  have hK_ff : TauCeti.IsFunctionField F K :=
    TauCeti.isFunctionField_of_aeval_eq_zero hf.ne_zero hx_trans hgen_xy hf_xy
  have hK_ex : IsIntegrallyClosedIn F K := by
    have _ := TauCeti.isDomain_tensorProduct_of_irreducible_map (AlgebraicClosure F)
      hf.irreducible_map_algebraicClosure hx_trans hgen_xy hf_xy
    exact TauCeti.algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp
      (TauCeti.algebraicClosure_eq_bot_of_isDomain_tensorProduct (AlgebraicClosure F))
  -- Equip `K` with its `RatFunc F`-algebra structure sending `RatFunc.X ↦ x`.
  let _ : Algebra (RatFunc F) K := TauCeti.ratFuncAlgebraOfTranscendental hx_trans
  have _ : IsScalarTower F (RatFunc F) K :=
    TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hx_trans
  have hx_X : algebraMap (RatFunc F) K RatFunc.X = x :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hx_trans
  have hy_gen : (RatFunc F)⟮y⟯ = ⊤ := by
    rw [eq_top_iff]
    have hle : F⟮x, y⟯ ≤ ((RatFunc F)⟮y⟯).restrictScalars F := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro z (rfl | rfl)
      · rw [← hx_X]; exact IntermediateField.algebraMap_mem _ RatFunc.X
      · exact IntermediateField.mem_adjoin_simple_self _ y
    intro z _
    exact hle (hgen_xy ▸ IntermediateField.mem_top)
  have hp1_ne : aeval ![algebraMap (RatFunc F) K RatFunc.X, y] (pderiv 1 f) ≠ 0 := by
    rw [hx_X, haeval_eq_π]
    intro h0
    have hdvd : f ∣ pderiv 1 f := (hker_π _).mp h0
    obtain ⟨u, hu⟩ := hdvd
    have hu0 : u ≠ 0 := fun h ↦ hp1 (by rw [hu, h, mul_zero])
    have hdeg_le : f.totalDegree ≤ (pderiv 1 f).totalDegree := by
      rw [hu, totalDegree_mul_of_isDomain hf.ne_zero hu0]; omega
    have hp1_deg : (pderiv 1 f).totalDegree ≤ f.totalDegree - 1 := totalDegree_pderiv_le 1 f
    omega
  have hfin_sep := TauCeti.finiteDimensional_and_isSeparable_of_aeval_pderiv_one_ne_zero
    hy_gen (by rwa [hx_X]) hp1_ne
  let _ : FiniteDimensional (RatFunc F) K := hfin_sep.1
  let _ : Algebra.IsSeparable (RatFunc F) K := hfin_sep.2
  -- Minimal polynomial of `y` over `RatFunc F` and `[K : RatFunc F] = m`.
  have hφ_prim : φ.IsPrimitive := hφ_irr.isPrimitive (by omega)
  have hφ_rat_irr : Irreducible (φ.map (algebraMap F[X] (RatFunc F))) :=
    (hφ_prim.irreducible_iff_irreducible_map_fraction_map (K := RatFunc F)).mp hφ_irr
  have hlc_ne : φ.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hφ_irr.ne_zero
  have hlc_rat_ne : algebraMap F[X] (RatFunc F) φ.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hlc_ne
  have hφ_rat_lc : (φ.map (algebraMap F[X] (RatFunc F))).leadingCoeff =
      algebraMap F[X] (RatFunc F) φ.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc_rat_ne
  have hφ_rat_monic :
      (Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
        φ.map (algebraMap F[X] (RatFunc F))).Monic := by
    rw [mul_comm, ← hφ_rat_lc]
    exact Polynomial.monic_mul_leadingCoeff_inv hφ_rat_irr.ne_zero
  have hφ_rat_ev : Polynomial.aeval y (φ.map (algebraMap F[X] (RatFunc F))) = 0 := by
    rw [Polynomial.Bivariate.aeval_map_eq_aeval_equivMvPolynomial, RatFunc.algebraMap_X,
      hx_X, AlgEquiv.apply_symm_apply, hf_xy]
  have hmin_eq : minpoly (RatFunc F) y =
      Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
        φ.map (algebraMap F[X] (RatFunc F)) := by
    have hscaled_irr : Irreducible (Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
        φ.map (algebraMap F[X] (RatFunc F))) :=
      Associated.irreducible
        ⟨(Polynomial.isUnit_C.mpr (inv_ne_zero hlc_rat_ne).isUnit).unit, mul_comm _ _⟩ hφ_rat_irr
    exact (minpoly.eq_of_irreducible_of_monic hscaled_irr (by simp [hφ_rat_ev]) hφ_rat_monic).symm
  have hfinrank_K : Module.finrank (RatFunc F) K = m := by
    rw [← IntermediateField.finrank_top', ← hy_gen,
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y), hmin_eq]
    have hdeg_mul : (Polynomial.C (algebraMap F[X] (RatFunc F) φ.leadingCoeff)⁻¹ *
        φ.map (algebraMap F[X] (RatFunc F))).natDegree =
        (φ.map (algebraMap F[X] (RatFunc F))).natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlc_rat_ne)
    rw [hdeg_mul, Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective F[X] _)]
  -- Discriminant and bad locus `B = lc * discr ≠ 0`, `B.natDegree ≤ d * (d - 1)`.
  have hφ_rat_sep : (φ.map (algebraMap F[X] (RatFunc F))).Separable := by
    have hmin_sep : (minpoly (RatFunc F) y).Separable :=
      Algebra.IsSeparable.isSeparable (RatFunc F) y
    rw [hmin_eq] at hmin_sep
    exact hmin_sep.of_mul_right
  have hD_ne : φ.discr ≠ 0 := by
    have h1 := (Polynomial.separable_map_iff_map_discr_ne_zero φ
      (algebraMap F[X] (RatFunc F)) hlc_rat_ne).mp hφ_rat_sep
    exact fun h0 ↦ h1 (by rw [h0, map_zero])
  set B : F[X] := φ.leadingCoeff * φ.discr
  have hB_ne : B ≠ 0 := mul_ne_zero hlc_ne hD_ne
  have hB_deg : B.natDegree ≤ d * (d - 1) := natDegree_leadingCoeff_mul_discr_le hm_pos
  -- Genus bound and Hasse--Weil bound.
  have hgenus_le : 2 * TauCeti.genus F K ≤ (d - 1) * (d - 2) := by
    have hg : TauCeti.genus F K ≤ (d - 1) * (d - 2) / 2 :=
      TauCeti.genus_le_totalDegree_sub_one_mul_totalDegree_sub_two_div_two
        hK_ff hK_ex hgen_xy hf.ne_zero hf_xy
    omega
  have hHW := TauCeti.abs_natCard_rationalPlaces_sub_le_two_mul_genus_mul_sqrt hK_ff hK_ex
  -- Decompose rational places of `K` by their restriction to `RatFunc F`.
  set N_pl := Nat.card {Q : TauCeti.Place F K | Q.degree = 1}
  set plAt : F → ℕ := fun a ↦
    Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧
      Q.restrict F (RatFunc F) = TauCeti.Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C a)}
  set plInf : ℕ :=
    Nat.card {Q : TauCeti.Place F K // Q.degree = 1 ∧
      Q.restrict F (RatFunc F) = TauCeti.Place.infty F}
  set ptAt : F → ℕ := fun a ↦ Nat.card {b : F // eval ![a, b] f = 0}
  have hN_pl_eq : N_pl = plInf + ∑ a : F, plAt a := by
    have hfin_pl : ({Q : TauCeti.Place F K | Q.degree = 1}).Finite :=
      (TauCeti.Place.finite_setOf_degree_le hK_ff 1).subset fun Q hQ ↦ le_of_eq hQ
    let _ : Fintype {Q : TauCeti.Place F K | Q.degree = 1} := hfin_pl.fintype
    have hres_deg : ∀ Q : TauCeti.Place F K, Q.degree = 1 →
        (Q.restrict F (RatFunc F)).degree = 1 := fun Q hQ ↦ by
      have h1 := TauCeti.Place.degree_restrict_le F (RatFunc F) Q
      have h2 := TauCeti.Place.one_le_degree_of_isFunctionField (Q.restrict F (RatFunc F))
        (TauCeti.IsFunctionField.ratFunc F)
      omega
    let proj : {Q : TauCeti.Place F K | Q.degree = 1} → Option F := fun Q ↦
      (TauCeti.Place.ratFuncDegreeOneEquiv F).symm ⟨Q.val.restrict F
          (RatFunc F), hres_deg Q.val Q.property⟩
    have hcard_fiber : ∀ o : Option F,
        (Finset.univ.filter fun Q : {Q : TauCeti.Place F K | Q.degree = 1} ↦ proj Q = o).card =
          o.elim plInf plAt := by
      intro o
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      cases o with
      | none =>
        refine Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.val.val, Q.val.property, by
              have h := congrArg (fun x ↦ (TauCeti.Place.ratFuncDegreeOneEquiv F x).val) Q.property
              simpa [proj] using h⟩
            invFun := fun Q ↦ ⟨⟨Q.val, Q.property.1⟩, by
              simp [proj, Q.property.2]⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
      | some a =>
        refine Nat.card_congr
          { toFun := fun Q ↦ ⟨Q.val.val, Q.val.property, by
              have h := congrArg (fun x ↦ (TauCeti.Place.ratFuncDegreeOneEquiv F x).val) Q.property
              simpa [proj] using h⟩
            invFun := fun Q ↦ ⟨⟨Q.val, Q.property.1⟩, by
              simp [proj, Q.property.2]⟩
            left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ ↦ Subtype.ext rfl }
    have hsum_opt : Fintype.card {Q : TauCeti.Place F K | Q.degree = 1} =
        ∑ o : Option F, o.elim plInf plAt := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := proj)
        (t := (Finset.univ : Finset (Option F))) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.sum_congr rfl fun o _ ↦ hcard_fiber o
    rw [show N_pl = Fintype.card {Q : TauCeti.Place F K | Q.degree = 1} from
      (Fintype.card_eq_nat_card).symm, hsum_opt, Fintype.sum_option]
    rfl
  have hN_pt_eq : affineHypersurfaceCard F f = ∑ a : F, ptAt a := by
    rw [affineHypersurfaceCard_eq_natCard]
    have hsum : Fintype.card {x : Fin 2 → F // eval x f = 0} =
        ∑ a : F, (Finset.univ.filter fun x : {x : Fin 2 →
            F // eval x f = 0} ↦ x.val 0 = a).card := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
        (f := fun x : {x : Fin 2 → F // eval x f = 0} ↦ x.val 0)
        (t := (Finset.univ : Finset F)) (fun _ _ ↦ Finset.mem_univ _)]
    rw [← Fintype.card_eq_nat_card, hsum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.val.val 1, by
          have hx_eq : ![a, x.val.val 1] = x.val.val := _root_.funext fun i ↦ by
            fin_cases i
            · exact x.property.symm
            · rfl
          rw [hx_eq]; exact x.val.property⟩
        invFun := fun b ↦ ⟨⟨![a, b.val], b.property⟩, rfl⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext (_root_.funext fun i ↦ by
          fin_cases i
          · exact x.property.symm
          · rfl))
        right_inv := fun _ ↦ Subtype.ext rfl }
  -- Bounds at every `a : F` and at `∞`.
  have hplInf_le : plInf ≤ d := (card_places_over_le_finrank _).trans (hfinrank_K.le.trans hm_le_d)
  have hplAt_le : ∀ a : F, plAt a ≤ d := fun a ↦
    (card_places_over_le_finrank _).trans (hfinrank_K.le.trans hm_le_d)
  have hptAt_le : ∀ a : F, ptAt a ≤ d := fun a ↦ by
    let φ_a : Polynomial F := φ.map (Polynomial.evalRingHom a)
    have hφ_a_ne : φ_a ≠ 0 := by
      intro h0
      have hdvd_X : Polynomial.C (Polynomial.X - Polynomial.C a) ∣ φ := by
        rw [Polynomial.C_dvd_iff_dvd_coeff]
        intro j
        have hj : (φ.coeff j).eval a = 0 := by
          have := congrArg (fun p : Polynomial F ↦ p.coeff j) h0
          simpa [φ_a] using this
        exact Polynomial.dvd_iff_isRoot.mpr hj
      have hdvd_f : (X 0 - C a : MvPolynomial (Fin 2) F) ∣ f := by
        have hlin_eq : Polynomial.Bivariate.equivMvPolynomial F
            (Polynomial.C (Polynomial.X - Polynomial.C a)) =
            (X 0 - C a : MvPolynomial (Fin 2) F) :=
          (Polynomial.Bivariate.equivMvPolynomial F).symm.injective <| by
            simp [Polynomial.Bivariate.equivMvPolynomial_symm_X_0,
              Polynomial.Bivariate.equivMvPolynomial_symm_C]
        have hmap := map_dvd (Polynomial.Bivariate.equivMvPolynomial F) hdvd_X
        simpa [φ, hlin_eq] using hmap
      obtain ⟨u, hu⟩ := hdvd_f
      rcases hf.irreducible.isUnit_or_isUnit hu with hlin_u | hu_u
      · have hdeg0 : (X 0 - C a : MvPolynomial (Fin 2) F).totalDegree = 0 :=
          (isUnit_iff_totalDegree_eq_zero (by
            intro h
            have := congrArg (eval ![a + 1, 0]) h
            simp at this)).mp hlin_u
        have hdeg1 : (X 0 - C a : MvPolynomial (Fin 2) F).totalDegree = 1 := by
          have hle1 : (X 0 - C a : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
            rw [sub_eq_add_neg]
            exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
          have hge1 : 1 ≤ (X 0 - C a : MvPolynomial (Fin 2) F).totalDegree := by
            have hmem : Finsupp.single (0 : Fin 2) 1 ∈
                (X 0 - C a : MvPolynomial (Fin 2) F).support := by
              rw [mem_support_iff, AddMonoidAlgebra.coeff_sub, FunLike.coe_sub, Pi.sub_apply,
                coeff_X, coeff_C]
              have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
                intro h
                have := congrFun (congrArg DFunLike.coe h) 0
                simp at this
              simp [hne.symm]
            simpa using le_totalDegree hmem
          omega
        omega
      · have hu_deg : u.totalDegree = 0 :=
          (isUnit_iff_totalDegree_eq_zero hu_u.ne_zero).mp hu_u
        have hlin_deg : (X 0 - C a : MvPolynomial (Fin 2) F).totalDegree ≤ 1 := by
          rw [sub_eq_add_neg]
          exact (totalDegree_add _ _).trans (max_le (by simp) (by simp))
        have hf_le : f.totalDegree ≤ 1 := by
          rw [hu]
          exact (totalDegree_mul _ _).trans (by omega)
        omega
    have hcard_le : ptAt a ≤ φ_a.roots.toFinset.card := by
      have hsub : (Finset.univ.filter fun b : F ↦ eval ![a, b] f = 0) ⊆ φ_a.roots.toFinset := by
        intro b hb
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hφ_a_ne, Polynomial.IsRoot.def]
        have hev : eval ![a, b] f = 0 := (Finset.mem_filter.mp hb).2
        rw [eval_map_evalRingHom_equivMvPolynomial_symm f a b, hev]
      have hpt : ptAt a = (Finset.univ.filter fun b : F ↦ eval ![a, b] f = 0).card := by
        rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      rw [hpt]
      exact Finset.card_le_card hsub
    exact hcard_le.trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' φ_a).trans
        (Polynomial.natDegree_map_le.trans hm_le_d)))
  have hgood_eq : ∀ a : F, B.eval a ≠ 0 → plAt a = ptAt a := fun a ha ↦ by
    have ha_mul : φ.leadingCoeff.eval a * φ.discr.eval a ≠ 0 := by
      simpa [B, Polynomial.eval_mul] using ha
    exact card_fiber_eq_at_good_point hy_gen hmin_eq (left_ne_zero_of_mul ha_mul)
      (right_ne_zero_of_mul ha_mul)
  -- Compare `affineHypersurfaceCard F f` with `N_pl`.
  set Bad : Finset F := Finset.univ.filter fun a : F ↦ B.eval a = 0
  have hBad_card : Bad.card ≤ d * (d - 1) := by
    have hsub : Bad ⊆ B.roots.toFinset := fun a ha ↦
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hB_ne).mpr (Finset.mem_filter.mp ha).2)
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' B).trans hB_deg))
  have hdiff_pt_pl : |((affineHypersurfaceCard F f : ℝ) - (N_pl : ℝ))| ≤
      (d : ℝ) * (Bad.card : ℝ) + (d : ℝ) := by
    rw [hN_pt_eq, hN_pl_eq]
    have hrew : (∑ a : F, (ptAt a : ℝ)) - ((plInf : ℝ) + ∑ a : F, (plAt a : ℝ)) =
        (∑ a ∈ Bad, ((ptAt a : ℝ) - (plAt a : ℝ))) - (plInf : ℝ) := by
      rw [sub_add_eq_sub_sub, sub_right_comm, ← Finset.sum_sub_distrib]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ Bad)]
      intro a _ ha_not
      have ha_ne : B.eval a ≠ 0 := by simpa [Bad] using ha_not
      rw [hgood_eq a ha_ne, sub_self]
    push_cast
    rw [hrew]
    refine (abs_sub _ _).trans ?_
    have hsum_abs : |∑ a ∈ Bad, ((ptAt a : ℝ) - (plAt a : ℝ))| ≤ (d : ℝ) * (Bad.card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ a ∈ Bad, |(ptAt a : ℝ) - (plAt a : ℝ)| ≤ (d : ℝ) := fun a _ ↦ by
        rw [abs_le]
        have h1 : (ptAt a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hptAt_le a
        have h2 : (plAt a : ℝ) ≤ (d : ℝ) := by exact_mod_cast hplAt_le a
        have h3 : (0 : ℝ) ≤ (ptAt a : ℝ) := Nat.cast_nonneg _
        have h4 : (0 : ℝ) ≤ (plAt a : ℝ) := Nat.cast_nonneg _
        constructor <;> linarith
      calc ∑ a ∈ Bad, |(ptAt a : ℝ) - (plAt a : ℝ)|
          ≤ ∑ _a ∈ Bad, (d : ℝ) := Finset.sum_le_sum hterm
        _ = (Bad.card : ℝ) * (d : ℝ) := by simp
        _ = (d : ℝ) * (Bad.card : ℝ) := mul_comm _ _
    have hinf_abs : |(plInf : ℝ)| ≤ (d : ℝ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast hplInf_le
    linarith
  -- Combine with Hasse--Weil and `d * (d * (d - 1)) + d + 1 ≤ d ^ 3` (for `d ≥ 2`).
  have hHW' : |(N_pl : ℝ) - ((q : ℝ) + 1)| ≤
      ((d : ℝ) - 1) * ((d : ℝ) - 2) * Real.sqrt (q : ℝ) := by
    have hq_eq : Nat.card F = q := Nat.card_eq_fintype_card
    rw [hq_eq] at hHW
    refine hHW.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hcast : (2 * TauCeti.genus F K : ℝ) ≤ (((d - 1) * (d - 2) : ℕ) : ℝ) := by
      exact_mod_cast hgenus_le
    have hd1 : (1 : ℕ) ≤ d := by omega
    have hsub : (((d - 1) * (d - 2) : ℕ) : ℝ) = ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_sub hd]; norm_num
    rw [hsub] at hcast
    exact_mod_cast hcast
  have htri : |(affineHypersurfaceCard F f : ℝ) - (q : ℝ)| ≤
      |(affineHypersurfaceCard F f : ℝ) - (N_pl : ℝ)| + |(N_pl : ℝ) - ((q : ℝ) + 1)| + 1 := by
    have heq : (affineHypersurfaceCard F f : ℝ) - (q : ℝ) =
        ((affineHypersurfaceCard F f : ℝ) - (N_pl : ℝ)) +
          (((N_pl : ℝ) - ((q : ℝ) + 1)) + 1) := by ring
    have h1 := abs_add_le ((affineHypersurfaceCard F f : ℝ) - (N_pl : ℝ))
      (((N_pl : ℝ) - ((q : ℝ) + 1)) + 1)
    have h2 := abs_add_le ((N_pl : ℝ) - ((q : ℝ) + 1)) (1 : ℝ)
    rw [abs_one] at h2
    rw [heq]
    linarith
  have hpoly_le : (d : ℝ) * (Bad.card : ℝ) + (d : ℝ) + 1 ≤ (d : ℝ) ^ 3 := by
    have hBadR : (Bad.card : ℝ) ≤ (d : ℝ) * ((d : ℝ) - 1) := by
      have h1 : (Bad.card : ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) := by exact_mod_cast hBad_card
      have hd1 : 1 ≤ d := by omega
      rwa [Nat.cast_mul, Nat.cast_sub hd1, Nat.cast_one] at h1
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  linarith

/-- **Plane curve point-count bound (under standard Lean axioms)**: for every finite field `F` and
every absolutely
irreducible polynomial `f ∈ F[X_0, X_1]` of total degree `d ≥ 1`,
`|N_F(f) - q| ≤ (d - 1)(d - 2)√q + d³`. -/
theorem abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible {F : Type*} [Field F]
    [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ)| ≤
      ((f.totalDegree : ℝ) - 1) * ((f.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        (f.totalDegree : ℝ) ^ 3 := by
  have hd_pos : 1 ≤ f.totalDegree := hf.totalDegree_pos
  rcases eq_or_lt_of_le hd_pos with hd1 | hd2
  · have hdeg1 : f.totalDegree = 1 := hd1.symm
    rw [affineHypersurfaceCard_of_totalDegree_eq_one hdeg1, hdeg1]
    simp
  · rcases exists_pderiv_ne_zero_of_irreducible_finite hf.irreducible with ⟨i, hi⟩
    fin_cases i
    · -- Swap the two variables so `pderiv 1 (rename swap f) ≠ 0`.
      let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
      let g : MvPolynomial (Fin 2) F := rename sw f
      have hg_irr : g.IsAbsolutelyIrreducible := isAbsolutelyIrreducible_rename_iff.mpr hf
      have hg_deg : g.totalDegree = f.totalDegree := totalDegree_renameEquiv sw f
      have hg_card : affineHypersurfaceCard F g = affineHypersurfaceCard F f :=
        affineHypersurfaceCard_rename_equiv F sw f
      have hg_p1 : pderiv 1 g ≠ 0 := by
        have hcomm : pderiv (sw 0) (rename sw f) = rename sw (pderiv 0 f) := by
          ext s
          rw [coeff_pderiv]
          have hmap : Finsupp.mapDomain sw (Finsupp.mapDomain sw.symm s + Finsupp.single 0 1) =
              s + Finsupp.single (sw 0) 1 := by
            rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, sw.self_comp_symm,
              Finsupp.mapDomain_id, Finsupp.mapDomain_single]
          have hpre := coeff_rename_mapDomain sw sw.injective (φ := f)
            (d := Finsupp.mapDomain sw.symm s + Finsupp.single 0 1)
          rw [hmap] at hpre
          have hpre2 := coeff_rename_mapDomain sw sw.injective (φ := pderiv 0 f)
            (d := Finsupp.mapDomain sw.symm s)
          rw [← Finsupp.mapDomain_comp, sw.self_comp_symm, Finsupp.mapDomain_id] at hpre2
          rw [hpre, hpre2, coeff_pderiv]
          congr 2
          rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_symm]
        have hsw0 : sw 0 = 1 := by decide
        rw [hsw0] at hcomm
        intro h0
        rw [h0] at hcomm
        exact hi (rename_injective sw sw.injective (hcomm.symm.trans (map_zero _).symm))
      have hres := abs_affineHypersurfaceCard_sub_card_le_of_pderiv_one hg_irr (by omega) hg_p1
      rwa [hg_card, hg_deg] at hres
    · exact abs_affineHypersurfaceCard_sub_card_le_of_pderiv_one hf hd2 hi

/-- **Cafure--Matera bound in dimension `2` (under standard Lean axioms)**: for every finite field
`F` and every
absolutely irreducible `f ∈ F[X_0, X_1]`,
`|N_F(f) - |F|| ≤ cafureMateraError |F| 2 f.totalDegree`. -/
theorem abs_affineHypersurfaceCard_sub_card_le_cafureMateraError_two {F : Type*} [Field F]
    [Fintype F] {f : MvPolynomial (Fin 2) F} (hf : f.IsAbsolutelyIrreducible) :
    |(affineHypersurfaceCard F f : ℝ) - (Fintype.card F : ℝ) ^ (2 - 1)| ≤
      cafureMateraError (Fintype.card F) 2 f.totalDegree := by
  have h1 := abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible hf
  have hd_pos : 1 ≤ f.totalDegree := hf.totalDegree_pos
  rw [cafureMateraError_of_two_le (by omega : 2 ≤ 2)]
  simp only [pow_zero, mul_one, show (2 : ℕ) - 1 = 1 by decide, pow_one,
    show (2 : ℕ) - 2 = 0 by decide]
  refine h1.trans ?_
  have hd1 : (1 : ℝ) ≤ (f.totalDegree : ℝ) := by exact_mod_cast hd_pos
  have hpow : (f.totalDegree : ℝ) ^ (3 : ℝ) ≤ (f.totalDegree : ℝ) ^ ((13 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hrpow3 : (f.totalDegree : ℝ) ^ (3 : ℝ) = (f.totalDegree : ℝ) ^ (3 : ℕ) :=
    Real.rpow_natCast _ 3
  rw [hrpow3] at hpow
  have hnonneg : (0 : ℝ) ≤ (f.totalDegree : ℝ) ^ ((13 : ℝ) / 3) :=
    Real.rpow_nonneg (by positivity) _
  linarith

end IrreduciblePlaneCurve

end MvPolynomial
