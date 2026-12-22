module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.HenselLift
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Effective Kaltofen–Ruppert–Cafure–Matera Bertini Criterion

This module proves the effective Bertini theorems for affine 2-plane slices of an irreducible
hypersurface `f ∈ K[X_0, …, X_m]` over an algebraically closed field `K`, assuming `f` is monic of
degree `d` in `X_0` and `w ∈ K^m` is a basepoint whose fiber `f(X_0, w)` is separable:

1. **Irreducibility criterion** (`exists_bertini_irreducible_poly`): for `d ≥ 2`, there exists a
   nonzero polynomial `Φ ∈ K[U_0, …, U_{m-1}]` of total degree at most
   `d * (d - 1) * d * (d + 1) / 2` such that `eval u Φ ≠ 0` implies `Irreducible (sliceMv f w u)`.
2. **Factor-count criterion** (`exists_bertini_factor_count_polys`): for every `1 ≤ e < d`, there
   exist nonzero polynomials `Φ : Fin d → K[U_0, …, U_{m-1}]` of total degree at most
   `d * e * (e + 1) * (e + 2) / 2` such that for every `u ∈ K^m`,
   `(UniqueFactorizationMonoid.factors (sliceMv f w u)).card ≤
     d / (e + 1) + #{r : Fin d | eval u (Φ r) = 0}`.

The proof follows Kaltofen (1995) / Cafure–Matera (2006) via power-series Hensel lifting
(`HenselLift.lean`) and weighted Sylvester resultants (`PlaneCurveBound.lean`).
-/

public section

open scoped Polynomial

namespace MvPolynomial

/-! ### 1. Bivariate exponent index set `BivIdx e` -/

section BivIdx

/-- Pairs `(i, j)` of natural numbers with `i + j ≤ e`, indexing bivariate polynomials of total
degree at most `e`. -/
private abbrev BivIdx (e : ℕ) : Type :=
  {p : Fin (e + 1) × Fin (e + 1) // p.1.val + p.2.val ≤ e}

private lemma two_mul_card_bivIdx (e : ℕ) :
    2 * Fintype.card (BivIdx e) = (e + 1) * (e + 2) := by
  induction e with
  | zero =>
    have h1 : Fintype.card (BivIdx 0) = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨(0, 0), by simp⟩, fun x ↦ ?_⟩
      ext <;> simp [Fin.eq_zero]
    rw [h1]
  | succ e ih =>
    let p : BivIdx (e + 1) → Prop := fun x ↦ x.val.1.val + x.val.2.val ≤ e
    have hsum := Fintype.card_congr (Equiv.sumCompl p)
    rw [Fintype.card_sum] at hsum
    have hleft : Fintype.card {x : BivIdx (e + 1) // p x} = Fintype.card (BivIdx e) := by
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(⟨x.val.val.1.val, by have := x.property; omega⟩,
            ⟨x.val.val.2.val, by have := x.property; omega⟩), x.property⟩
          invFun := fun y ↦ ⟨⟨(⟨y.val.1.val, by omega⟩, ⟨y.val.2.val, by omega⟩),
            by simpa using Nat.le_succ_of_le y.property⟩, y.property⟩
          left_inv := fun x ↦ by ext <;> rfl
          right_inv := fun y ↦ by ext <;> rfl }
    have hright : Fintype.card {x : BivIdx (e + 1) // ¬ p x} = e + 2 := by
      let eR : {x : BivIdx (e + 1) // ¬ p x} ≃ Fin (e + 2) :=
        { toFun := fun x ↦ x.val.val.1
          invFun := fun i ↦ ⟨⟨(i, ⟨e + 1 - i.val, by omega⟩),
            by have hi := i.isLt; dsimp only; omega⟩, by dsimp only [p]; omega⟩
          left_inv := fun x ↦ by
            have h1 := x.val.property
            have h2 : ¬ (x.val.val.1.val + x.val.val.2.val ≤ e) := x.property
            ext
            · rfl
            · dsimp only; omega
          right_inv := fun _ ↦ rfl }
      exact (Fintype.card_congr eR).trans (Fintype.card_fin (e + 2))
    rw [hleft, hright] at hsum
    have hcard : Fintype.card (BivIdx (e + 1)) = Fintype.card (BivIdx e) + (e + 2) := hsum.symm
    have hmul : 2 * Fintype.card (BivIdx (e + 1)) = 2 * Fintype.card (BivIdx e) + 2 * (e + 2) := by
      omega
    rw [hmul, ih]
    ring

private lemma card_bivIdx (e : ℕ) : Fintype.card (BivIdx e) = (e + 1) * (e + 2) / 2 := by
  have h := two_mul_card_bivIdx e
  omega

end BivIdx

/-! ### 2. Generic irreducibility of `sliceXY f (C ∘ w) X` -/

section GenericIrred

private lemma totalDegree_map_eq_of_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree = p.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective p hφ]

private noncomputable def mvPolyPolyEquiv (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) (Polynomial K) ≃ₐ[K]
      Polynomial (Polynomial (MvPolynomial (Fin m) K)) :=
  ((finSuccEquiv (Polynomial K) m).restrictScalars K).trans
    (Polynomial.mapAlgEquiv
      ((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))))

private lemma optionEquiv_symm_trans_C {K : Type*} [CommRing K] {m : ℕ} (p : Polynomial K) :
    ((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))) (C p) = p.map C := by
  induction p using Polynomial.induction_on with
  | C a =>
    change optionEquivLeft K (Fin m) ((optionEquivRight K (Fin m)).symm (C (Polynomial.C a))) = _
    have h1 : (optionEquivRight K (Fin m)).symm (C (Polynomial.C a)) = C a := by
      apply (optionEquivRight K (Fin m)).injective
      simp
    rw [h1, optionEquivLeft_C, Polynomial.map_C]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, Polynomial.map_add]
  | monomial n a _ =>
    have hX : ((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m)))
        (C Polynomial.X) = Polynomial.X := by
      change optionEquivLeft K (Fin m) ((optionEquivRight K (Fin m)).symm (C Polynomial.X)) = _
      have h1 : (optionEquivRight K (Fin m)).symm (C Polynomial.X) = X none := by
        apply (optionEquivRight K (Fin m)).injective
        simp
      rw [h1, optionEquivLeft_X_none]
    have hC : ((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m)))
        (C (Polynomial.C a)) = Polynomial.C (C a) := by
      change optionEquivLeft K (Fin m) ((optionEquivRight K (Fin m)).symm (C (Polynomial.C a))) = _
      have h1 : (optionEquivRight K (Fin m)).symm (C (Polynomial.C a)) = C a := by
        apply (optionEquivRight K (Fin m)).injective
        simp
      rw [h1, optionEquivLeft_C]
    simp only [map_mul, map_pow, hC, hX, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]

private lemma optionEquiv_symm_trans_X {K : Type*} [CommRing K] {m : ℕ} (j : Fin m) :
    ((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))) (X j) =
      Polynomial.C (X j) := by
  change optionEquivLeft K (Fin m) ((optionEquivRight K (Fin m)).symm (X j)) = _
  have h1 : (optionEquivRight K (Fin m)).symm (X j) = X (some j) := by
    apply (optionEquivRight K (Fin m)).injective
    simp
  rw [h1, optionEquivLeft_X_some]

private lemma mvPolyPolyEquiv_C {K : Type*} [CommRing K] {m : ℕ} (p : Polynomial K) :
    mvPolyPolyEquiv K m (C p) = Polynomial.C (p.map C) := by
  change Polynomial.map
      (((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))).toRingHom)
      (finSuccEquiv (Polynomial K) m (C p)) = _
  have hC : finSuccEquiv (Polynomial K) m (C p) = Polynomial.C (C p) :=
    (finSuccEquiv (Polynomial K) m).commutes p
  rw [hC, Polynomial.map_C]
  exact congrArg Polynomial.C (optionEquiv_symm_trans_C p)

private lemma mvPolyPolyEquiv_X_zero {K : Type*} [CommRing K] {m : ℕ} :
    mvPolyPolyEquiv K m (X 0) = Polynomial.X := by
  change Polynomial.map
      (((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))).toRingHom)
      (finSuccEquiv (Polynomial K) m (X 0)) = _
  rw [finSuccEquiv_X_zero, Polynomial.map_X]

private lemma mvPolyPolyEquiv_X_succ {K : Type*} [CommRing K] {m : ℕ} (j : Fin m) :
    mvPolyPolyEquiv K m (X j.succ) = Polynomial.C (Polynomial.C (X j)) := by
  change Polynomial.map
      (((optionEquivRight K (Fin m)).symm.trans (optionEquivLeft K (Fin m))).toRingHom)
      (finSuccEquiv (Polynomial K) m (X j.succ)) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  exact congrArg Polynomial.C (optionEquiv_symm_trans_X j)

private lemma irreducible_sliceXY_generic {K : Type*} [Field K] [IsAlgClosed K] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    (w : Fin m → K) :
    Irreducible (sliceXY f (C ∘ w) X : Polynomial (Polynomial (MvPolynomial (Fin m) K))) := by
  set KY := RatFunc K
  have hfKY_irr : Irreducible (f.map (algebraMap K KY)) :=
    irreducible_map_of_isAlgClosed (K := K) (E := KY) hf_irr
  have hRX_ne : (RatFunc.X : KY) ≠ 0 := by
    intro h0
    have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
    have h1 : algebraMap (Polynomial K) (RatFunc K) Polynomial.X =
        algebraMap (Polynomial K) (RatFunc K) 0 := by
      rw [RatFunc.algebraMap_X, map_zero]; exact h0
    exact Polynomial.X_ne_zero (hinj h1)
  -- Invertible `KY`-algebra automorphism `X_0 ↦ X_0`, `X_{j+1} ↦ w_j + t * X_{j+1}`.
  let τFwd : MvPolynomial (Fin (m + 1)) KY →ₐ[KY] MvPolynomial (Fin (m + 1)) KY :=
    aeval (Fin.cases (X 0) (fun j ↦ C (algebraMap K KY (w j)) + C RatFunc.X * X j.succ))
  let τInv : MvPolynomial (Fin (m + 1)) KY →ₐ[KY] MvPolynomial (Fin (m + 1)) KY :=
    aeval (Fin.cases (X 0)
      (fun j ↦ C (RatFunc.X : KY)⁻¹ * (X j.succ - C (algebraMap K KY (w j)))))
  have hτ_left : τInv.comp τFwd = AlgHom.id KY _ := by
    apply algHom_ext
    intro i
    cases i using Fin.cases with
    | zero => simp [τFwd, τInv]
    | succ j =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_succ,
        map_add, map_mul, aeval_C, algebraMap_eq]
      calc C (algebraMap K KY (w j)) +
            C RatFunc.X * (C (RatFunc.X : KY)⁻¹ * (X j.succ - C (algebraMap K KY (w j))))
          = C (algebraMap K KY (w j)) +
            (C (RatFunc.X * (RatFunc.X : KY)⁻¹)) * (X j.succ - C (algebraMap K KY (w j))) := by
            rw [← mul_assoc, ← map_mul]
        _ = X j.succ := by rw [mul_inv_cancel₀ hRX_ne, map_one, one_mul]; ring
  have hτ_right : τFwd.comp τInv = AlgHom.id KY _ := by
    apply algHom_ext
    intro i
    cases i using Fin.cases with
    | zero => simp [τFwd, τInv]
    | succ j =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, τFwd, τInv, aeval_X, Fin.cases_succ,
        map_sub, map_mul, aeval_C, algebraMap_eq]
      calc C (RatFunc.X : KY)⁻¹ *
            (C (algebraMap K KY (w j)) + C RatFunc.X * X j.succ - C (algebraMap K KY (w j)))
          = C ((RatFunc.X : KY)⁻¹ * RatFunc.X) * X j.succ := by
            rw [add_sub_cancel_left, ← mul_assoc, ← map_mul]
        _ = X j.succ := by rw [inv_mul_cancel₀ hRX_ne, map_one, one_mul]
  let τ : MvPolynomial (Fin (m + 1)) KY ≃ₐ[KY] MvPolynomial (Fin (m + 1)) KY :=
    AlgEquiv.ofAlgHom τFwd τInv hτ_right hτ_left
  have hτ_irr : Irreducible (τ (f.map (algebraMap K KY))) :=
    (MulEquiv.irreducible_iff τ.toMulEquiv).mpr hfKY_irr
  -- Polynomial model `G ∈ (K[Y])[X_0, …, X_m]` mapping to `τ (f.map _)` over `KY` and to
  -- `sliceXY f (C ∘ w) X` under `mvPolyPolyEquiv K m`.
  let G : MvPolynomial (Fin (m + 1)) (Polynomial K) :=
    eval₂ (C.comp (Polynomial.C : K →+* Polynomial K))
      (Fin.cases (X 0) (fun j ↦ C (Polynomial.C (w j)) + C Polynomial.X * X j.succ)) f
  have hG_map : G.map (algebraMap (Polynomial K) KY) = τ (f.map (algebraMap K KY)) := by
    change (map (algebraMap (Polynomial K) KY)) G = τFwd (f.map (algebraMap K KY))
    dsimp only [G, τFwd]
    rw [hom_eval₂, aeval_def, eval₂_map]
    congr 1
    · ext c : 1
      simp only [RingHom.comp_apply, map_C, algebraMap_eq]
      congr 1
    · ext i
      cases i using Fin.cases with
      | zero => simp
      | succ j =>
        simp only [Fin.cases_succ, map_add, map_mul, map_C, map_X]
        rw [show algebraMap (Polynomial K) KY (Polynomial.C (w j)) = algebraMap K KY (w j) from
          (IsScalarTower.algebraMap_apply K (Polynomial K) KY (w j)).symm, RatFunc.algebraMap_X]
  have hΦG : mvPolyPolyEquiv K m G = sliceXY f (C ∘ w) X := by
    change (mvPolyPolyEquiv K m).toRingHom G = sliceXY f (C ∘ w) X
    dsimp only [G]
    rw [sliceXY_eq_eval₂, hom_eval₂]
    congr 1
    · apply RingHom.ext
      intro c
      change mvPolyPolyEquiv K m (C (Polynomial.C c)) = _
      rw [mvPolyPolyEquiv_C, Polynomial.map_C]
      rfl
    · funext i
      cases i using Fin.cases with
      | zero =>
        change mvPolyPolyEquiv K m (X 0) = _
        rw [mvPolyPolyEquiv_X_zero]
        rfl
      | succ j =>
        change mvPolyPolyEquiv K m (C (Polynomial.C (w j)) + C Polynomial.X * X j.succ) = _
        rw [map_add, map_mul, mvPolyPolyEquiv_C, mvPolyPolyEquiv_C, mvPolyPolyEquiv_X_succ,
          Polynomial.map_C, Polynomial.map_X, ← Polynomial.C_mul, ← Polynomial.C_add,
          mul_comm Polynomial.X]
        rfl
  have hG_irr : Irreducible G := by
    have hinj : Function.Injective (algebraMap (Polynomial K) KY) :=
      IsFractionRing.injective (Polynomial K) KY
    have hG_map_irr : Irreducible (G.map (algebraMap (Polynomial K) KY)) := hG_map ▸ hτ_irr
    have hunit_of_map : ∀ A B : MvPolynomial (Fin (m + 1)) (Polynomial K),
        G = A * B → IsUnit (A.map (algebraMap (Polynomial K) KY)) → IsUnit A := by
      intro A B hAB hAu
      have hAm_ne : A.map (algebraMap (Polynomial K) KY) ≠ 0 := hAu.ne_zero
      have hdeg0 : A.totalDegree = 0 := by
        rw [← totalDegree_map_eq_of_injective hinj A]
        exact (isUnit_iff_totalDegree_eq_zero hAm_ne).mp hAu
      set p : Polynomial K := A.coeff 0
      have hp : C p = A := (totalDegree_eq_zero_iff_eq_C.mp hdeg0).symm
      have hΦ_eq : sliceXY f (C ∘ w) X =
          Polynomial.C (p.map C) * mvPolyPolyEquiv K m B := by
        rw [← hΦG, hAB, ← hp, map_mul, mvPolyPolyEquiv_C]
      have hmonic :
          (sliceXY f (C ∘ w) X :
            Polynomial (Polynomial (MvPolynomial (Fin m) K))).Monic :=
        sliceXY_monic hf_deg hf_lead (C ∘ w) X
      have hlc : (p.map C : Polynomial (MvPolynomial (Fin m) K)) *
          (mvPolyPolyEquiv K m B).leadingCoeff = 1 := by
        have h1 := hmonic.leadingCoeff
        rw [hΦ_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at h1
        exact h1
      have hpC_unit : IsUnit (p.map C : Polynomial (MvPolynomial (Fin m) K)) :=
        isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
      have hp_unit : IsUnit p := by
        have h2 : IsUnit ((p.map C).map (eval (0 : Fin m → K))) :=
          hpC_unit.map (Polynomial.mapRingHom (eval (0 : Fin m → K)))
        have heq : (p.map C).map (eval (0 : Fin m → K)) = p := by
          rw [Polynomial.map_map]
          have hcomp : (eval (0 : Fin m → K)).comp C = RingHom.id K := by
            ext c; simp
          rw [hcomp, Polynomial.map_id]
        rwa [heq] at h2
      rw [← hp]
      exact hp_unit.map C
    refine ⟨fun hGu ↦ hG_map_irr.not_isUnit (hGu.map (map (algebraMap (Polynomial K) KY))),
      fun A B hAB ↦ ?_⟩
    have hmapAB : G.map (algebraMap (Polynomial K) KY) =
        A.map (algebraMap (Polynomial K) KY) * B.map (algebraMap (Polynomial K) KY) := by
      rw [hAB, map_mul]
    rcases hG_map_irr.isUnit_or_isUnit hmapAB with hAu | hBu
    · exact Or.inl (hunit_of_map A B hAB hAu)
    · exact Or.inr (hunit_of_map B A (hAB.trans (mul_comm A B)) hBu)
  rw [← hΦG]
  exact (MulEquiv.irreducible_iff (mvPolyPolyEquiv K m).toMulEquiv).mpr hG_irr

private lemma exists_clear_denom_poly {R : Type*} [CommRing R] [IsDomain R]
    (p : Polynomial (FractionRing R)) :
    ∃ (c : R) (p₀ : Polynomial R), c ≠ 0 ∧
      Polynomial.C (algebraMap R (FractionRing R) c) * p =
        p₀.map (algebraMap R (FractionRing R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c₁, p₀, hc₁, hp₀⟩ := hp
    obtain ⟨c₂, q₀, hc₂, hq₀⟩ := hq
    refine ⟨c₁ * c₂, Polynomial.C c₂ * p₀ + Polynomial.C c₁ * q₀, mul_ne_zero hc₁ hc₂, ?_⟩
    rw [map_mul, Polynomial.C_mul, mul_add, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hp₀, ← hq₀]
    ring
  | monomial n a =>
    obtain ⟨num, den, hden, hEq⟩ := IsFractionRing.div_surjective (A := R) a
    have hden_ne : den ≠ 0 := nonZeroDivisors.ne_zero hden
    refine ⟨den, Polynomial.monomial n num, hden_ne, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, ← hEq, mul_div_cancel₀]
    exact (map_ne_zero_iff (algebraMap R (FractionRing R))
      (IsFractionRing.injective R (FractionRing R))).mpr hden_ne

private lemma fracPolyHom_inj (R : Type*) [CommRing R] [IsDomain R] :
    Function.Injective
      ((algebraMap (Polynomial (FractionRing R)) (RatFunc (FractionRing R))).comp
        (Polynomial.mapRingHom (algebraMap R (FractionRing R)))) :=
  (IsFractionRing.injective (Polynomial (FractionRing R)) (RatFunc (FractionRing R))).comp
    (Polynomial.map_injective _ (IsFractionRing.injective R (FractionRing R)))

private noncomputable def fracPolyHomRatFunc (R : Type*) [CommRing R] [IsDomain R] :
    FractionRing (Polynomial R) →+* RatFunc (FractionRing R) :=
  IsFractionRing.lift (fracPolyHom_inj R)

private noncomputable def fracPolyEquivRatFunc (R : Type*) [CommRing R] [IsDomain R] :
    FractionRing (Polynomial R) ≃+* RatFunc (FractionRing R) := by
  set L := FractionRing R
  let g : FractionRing (Polynomial R) →+* RatFunc L := fracPolyHomRatFunc R
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨p, q, hq_mem, hEq⟩ := IsFractionRing.div_surjective (A := Polynomial L) x
    have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq_mem
    obtain ⟨c₁, p₀, hc₁, hp₀⟩ := exists_clear_denom_poly (R := R) p
    obtain ⟨c₂, q₀, hc₂, hq₀⟩ := exists_clear_denom_poly (R := R) q
    set p₁ : Polynomial R := Polynomial.C c₂ * p₀
    set q₁ : Polynomial R := Polynomial.C c₁ * q₀
    have hc₁_L : algebraMap R L c₁ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hc₁
    have hc₂_L : algebraMap R L c₂ ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr hc₂
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hC_ne : (Polynomial.C (algebraMap R L c₂) : Polynomial L) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hc₂_L
      exact mul_ne_zero hC_ne hq_ne hq₀
    refine ⟨algebraMap (Polynomial R) (FractionRing (Polynomial R)) p₁ /
      algebraMap (Polynomial R) (FractionRing (Polynomial R)) q₁, ?_⟩
    rw [map_div₀]
    change IsFractionRing.lift (fracPolyHom_inj R) (algebraMap (Polynomial R) _ p₁) /
      IsFractionRing.lift (fracPolyHom_inj R) (algebraMap (Polynomial R) _ q₁) = x
    rw [IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    dsimp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, p₁, q₁]
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, ← hp₀, ← hq₀]
    rw [map_mul, map_mul, map_mul, map_mul]
    have hC₁ : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (algebraMap R L c₁)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).mpr
        (Polynomial.C_ne_zero.mpr hc₁_L)
    have hC₂ : algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (algebraMap R L c₂)) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).mpr
        (Polynomial.C_ne_zero.mpr hc₂_L)
    set a₁ : RatFunc L := algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (algebraMap R L c₁))
    set a₂ : RatFunc L := algebraMap (Polynomial L) (RatFunc L) (Polynomial.C (algebraMap R L c₂))
    have hq_rat_ne : algebraMap (Polynomial L) (RatFunc L) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) (RatFunc L))).mpr hq_ne
    rw [← hEq]
    change a₂ * (a₁ * algebraMap (Polynomial L) (RatFunc L) p) /
      (a₁ * (a₂ * algebraMap (Polynomial L) (RatFunc L) q)) = _
    field_simp [hC₁, hC₂, hq_rat_ne]
  exact RingEquiv.ofBijective g ⟨g.injective, hsurj⟩

private lemma fracPolyEquivRatFunc_algebraMap (R : Type*) [CommRing R] [IsDomain R]
    (p : Polynomial R) :
    fracPolyEquivRatFunc R (algebraMap (Polynomial R) (FractionRing (Polynomial R)) p) =
      algebraMap (Polynomial (FractionRing R)) (RatFunc (FractionRing R))
        (p.map (algebraMap R (FractionRing R))) := by
  exact IsFractionRing.lift_algebraMap (fracPolyHom_inj R) p

private noncomputable def polyMapEquivOfRingEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) : Polynomial A ≃+* Polynomial B where
  toFun := Polynomial.map e.toRingHom
  invFun := Polynomial.map e.symm.toRingHom
  left_inv p := by rw [Polynomial.map_map]; simp
  right_inv p := by rw [Polynomial.map_map]; simp
  map_mul' p q := Polynomial.map_mul e.toRingHom
  map_add' p q := Polynomial.map_add e.toRingHom

private lemma irreducible_sliceXY_ratFunc {K : Type*} [Field K] [IsAlgClosed K] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    (w : Fin m → K) :
    let R := MvPolynomial (Fin m) K
    let L := FractionRing R
    Irreducible (((sliceXY f (C ∘ w) X : Polynomial (Polynomial R)).map
      (Polynomial.mapRingHom (algebraMap R L))).map (algebraMap (Polynomial L) (RatFunc L))) := by
  intro R L
  have hgen_irr : Irreducible (sliceXY f (C ∘ w) X : Polynomial (Polynomial R)) :=
    irreducible_sliceXY_generic hf_irr hf_deg hf_lead w
  have hgen_monic : (sliceXY f (C ∘ w) X : Polynomial (Polynomial R)).Monic :=
    sliceXY_monic hf_deg hf_lead (C ∘ w) X
  have hfrac_irr : Irreducible
      ((sliceXY f (C ∘ w) X : Polynomial (Polynomial R)).map
        (algebraMap (Polynomial R) (FractionRing (Polynomial R)))) :=
    (hgen_monic.irreducible_iff_irreducible_map_fraction_map).mp hgen_irr
  have hmap_eq : ((sliceXY f (C ∘ w) X : Polynomial (Polynomial R)).map
      (Polynomial.mapRingHom (algebraMap R L))).map (algebraMap (Polynomial L) (RatFunc L)) =
      polyMapEquivOfRingEquiv (fracPolyEquivRatFunc R)
        ((sliceXY f (C ∘ w) X : Polynomial (Polynomial R)).map
          (algebraMap (Polynomial R) (FractionRing (Polynomial R)))) := by
    change _ = Polynomial.map (fracPolyEquivRatFunc R).toRingHom _
    rw [Polynomial.map_map, Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro p
    exact (fracPolyEquivRatFunc_algebraMap R p).symm
  rw [hmap_eq]
  exact (MulEquiv.irreducible_iff
    (polyMapEquivOfRingEquiv (fracPolyEquivRatFunc R)).toMulEquiv).mpr hfrac_irr

end GenericIrred

/-! ### 3. The Hensel matrix and its column injectivity over `Frac(K[U])` -/

section HenselMatrix

/-- Matrix of power-series coefficients `coeff_k (α^i · Y^j)` for `0 ≤ k ≤ d * e`, `i + j ≤ e`. -/
private noncomputable def henselMatrix {A : Type*} [CommRing A]
    (α : PowerSeries A) (d e : ℕ) : Matrix (Fin (d * e + 1)) (BivIdx e) A :=
  fun k p ↦ PowerSeries.coeff k.val (α ^ p.val.1.val * PowerSeries.X ^ p.val.2.val)

private lemma henselMatrix_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (α : PowerSeries A) (d e : ℕ) :
    (henselMatrix α d e).map φ = henselMatrix (PowerSeries.map φ α) d e := by
  ext k p
  simp only [Matrix.map_apply, henselMatrix, ← PowerSeries.coeff_map, map_mul, map_pow,
    PowerSeries.map_X]

private lemma coeff_mul_X_pow_eq {A : Type*} [CommRing A] (s : PowerSeries A) (j k : ℕ) :
    PowerSeries.coeff k (s * PowerSeries.X ^ j) =
      if j ≤ k then PowerSeries.coeff (k - j) s else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hjk : j ≤ k
  · simp only [hjk, ↓reduceIte]
    rw [Finset.sum_eq_single (k - j, j)]
    · rw [PowerSeries.coeff_X_pow]; simp
    · intro x hx hne
      have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
      have hx2 : x.2 ≠ j := fun h ↦ hne (Prod.ext (by omega) h)
      rw [PowerSeries.coeff_X_pow]; simp [hx2]
    · intro habs
      exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hjk)) habs
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := Finset.mem_antidiagonal.mp hx
    have hx2 : x.2 ≠ j := by omega
    rw [PowerSeries.coeff_X_pow]; simp [hx2]

private lemma henselMatrix_totalDegree_le {σ K : Type*} [CommRing K]
    {α : PowerSeries (MvPolynomial σ K)} (hα : IsSeriesDiagHomog α)
    (d e : ℕ) (k : Fin (d * e + 1)) (p : BivIdx e) :
    (henselMatrix α d e k p).totalDegree ≤ d * e := by
  rw [henselMatrix, coeff_mul_X_pow_eq]
  split_ifs with hjk
  · have hhom : (PowerSeries.coeff (k.val - p.val.2.val) (α ^ p.val.1.val)).IsHomogeneous
        (k.val - p.val.2.val) :=
      (isSeriesDiagHomog_pow hα p.val.1.val).coeff_isHomogeneous (k.val - p.val.2.val)
    exact hhom.totalDegree_le.trans (by omega)
  · simp

/-- Bivariate polynomial assembled from a coefficient vector `c : BivIdx e → A`. -/
private noncomputable def bivPolyOfVec {A : Type*} [CommRing A] {e : ℕ} (c : BivIdx e → A) :
    MvPolynomial (Fin 2) A :=
  ∑ p : BivIdx e,
    monomial (Finsupp.single (0 : Fin 2) p.val.1.val + Finsupp.single 1 p.val.2.val) (c p)

private lemma bivPolyOfVec_totalDegree_le {A : Type*} [CommRing A] {e : ℕ} (c : BivIdx e → A) :
    (bivPolyOfVec c).totalDegree ≤ e := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ ↦ ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  simpa using p.property

private lemma bivPolyOfVec_coeff {A : Type*} [CommRing A] {e : ℕ} (c : BivIdx e → A)
    (p : BivIdx e) :
    (bivPolyOfVec c).coeff (Finsupp.single (0 : Fin 2) p.val.1.val + Finsupp.single 1 p.val.2.val) =
      c p := by
  rw [bivPolyOfVec, coeff_sum, Finset.sum_eq_single p]
  · rw [coeff_monomial]; simp
  · intro q _ hqp
    rw [coeff_monomial]
    have hne : Finsupp.single (0 : Fin 2) q.val.1.val + Finsupp.single 1 q.val.2.val ≠
        Finsupp.single (0 : Fin 2) p.val.1.val + Finsupp.single 1 p.val.2.val := by
      intro hEq
      have h0 : q.val.1.val = p.val.1.val := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hEq
      have h1 : q.val.2.val = p.val.2.val := by
        simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) hEq
      exact hqp (Subtype.ext (Prod.ext (Fin.ext h0) (Fin.ext h1)))
    exact ite_eq_right hne.symm
  · intro habs; exact absurd (Finset.mem_univ p) habs

private lemma bivPolyOfVec_of_totalDegree_le {A : Type*} [CommRing A] {e : ℕ}
    {g : MvPolynomial (Fin 2) A} (hg : g.totalDegree ≤ e) :
    bivPolyOfVec (fun p : BivIdx e ↦
      g.coeff (Finsupp.single (0 : Fin 2) p.val.1.val + Finsupp.single 1 p.val.2.val)) = g := by
  ext s
  by_cases hs : s 0 + s 1 ≤ e
  · have hEq : s = Finsupp.single (0 : Fin 2) (s 0) + Finsupp.single 1 (s 1) := by
      ext k; fin_cases k <;> simp
    let p : BivIdx e := ⟨(⟨s 0, by omega⟩, ⟨s 1, by omega⟩), hs⟩
    have h1 := bivPolyOfVec_coeff (fun q : BivIdx e ↦
      g.coeff (Finsupp.single (0 : Fin 2) q.val.1.val + Finsupp.single 1 q.val.2.val)) p
    simpa [p, ← hEq] using h1
  · have hdeg : (s.sum fun _ n ↦ n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    have hg0 : g.coeff s = 0 := by
      by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans hg
      omega
    have hlhs0 : (bivPolyOfVec (fun p : BivIdx e ↦
        g.coeff (Finsupp.single (0 : Fin 2) p.val.1.val +
          Finsupp.single 1 p.val.2.val))).coeff s = 0 := by
      by_contra hne
      have := (le_totalDegree (mem_support_iff.mpr hne)).trans (bivPolyOfVec_totalDegree_le _)
      omega
    rw [hg0, hlhs0]

private lemma henselMatrix_mulVec_apply {A : Type*} [CommRing A]
    (α : PowerSeries A) (d e : ℕ) (c : BivIdx e → A) (k : Fin (d * e + 1)) :
    (henselMatrix α d e).mulVec c k =
      PowerSeries.coeff k.val
        ((mvToBivX A (bivPolyOfVec c)).eval₂ Polynomial.coeToPowerSeries.ringHom α) := by
  have heval : (mvToBivX A (bivPolyOfVec c)).eval₂ Polynomial.coeToPowerSeries.ringHom α =
      ∑ p : BivIdx e,
        PowerSeries.C (c p) * (α ^ p.val.1.val * PowerSeries.X ^ p.val.2.val) := by
    rw [bivPolyOfVec, map_sum, ← Polynomial.coe_eval₂RingHom, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mvToBivX_monomial, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    have h0 : (Finsupp.single (0 : Fin 2) p.val.1.val +
        Finsupp.single (1 : Fin 2) p.val.2.val : Fin 2 →₀ ℕ) 0 = p.val.1.val := by simp
    have h1 : (Finsupp.single (0 : Fin 2) p.val.1.val +
        Finsupp.single (1 : Fin 2) p.val.2.val : Fin 2 →₀ ℕ) 1 = p.val.2.val := by simp
    rw [h0, h1]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]
    ring
  rw [heval, map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [PowerSeries.coeff_C_mul, mul_comm, henselMatrix]

private lemma henselMatrix_mulVec_injective {K : Type*} [Field K] [IsAlgClosed K]
    {m d e : ℕ} (he_lt : e < d)
    {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    {w : Fin m → K} {α₀ lam₀ : K}
    (hroot : (fiberPoly f w).eval α₀ = 0)
    (hder : (fiberPoly f w).derivative.eval α₀ * lam₀ = 1) :
    let R := MvPolynomial (Fin m) K
    let L := FractionRing R
    let F_gen : Polynomial (Polynomial R) := sliceXY f (C ∘ w) X
    let α_L : PowerSeries L :=
      PowerSeries.map (algebraMap R L) (henselSeries F_gen (C α₀) (C lam₀))
    Function.Injective (henselMatrix α_L d e).mulVec := by
  intro R L F_gen α_L
  set F_L : Polynomial (Polynomial L) := F_gen.map (Polynomial.mapRingHom (algebraMap R L))
  set F_rat : Polynomial (RatFunc L) := F_L.map (algebraMap (Polynomial L) (RatFunc L))
  have hF_rat_irr : Irreducible F_rat :=
    irreducible_sliceXY_ratFunc hf_irr hf_deg hf_lead w
  have hgen_monic : F_gen.Monic := sliceXY_monic hf_deg hf_lead (C ∘ w) X
  have hFL_monic : F_L.Monic := hgen_monic.map _
  have hFL_deg : F_L.natDegree = d := by
    rw [hgen_monic.natDegree_map _, sliceXY_natDegree hf_deg hf_lead (C ∘ w) X]
  have hFrat_deg : F_rat.natDegree = d := by
    rw [hFL_monic.natDegree_map _, hFL_deg]
  have hαL_root : F_L.eval₂ Polynomial.coeToPowerSeries.ringHom α_L = 0 := by
    have hα_eq : α_L = henselSeries F_L (algebraMap R L (C α₀)) (algebraMap R L (C lam₀)) :=
      henselSeries_map (algebraMap R L) F_gen (C α₀) (C lam₀)
    rw [hα_eq]
    have hFL_ev0 : F_L.map (Polynomial.evalRingHom 0) =
        (fiberPoly f w).map (algebraMap K L) := by
      have h1 : F_L = sliceXY f (algebraMap R L ∘ (C ∘ w)) (algebraMap R L ∘ X) :=
        sliceXY_map (IsScalarTower.toAlgHom K R L) f (C ∘ w) X
      have hcomp : algebraMap R L ∘ (C ∘ w) = algebraMap K L ∘ w := rfl
      rw [h1, sliceXY_map_eval_zero, hcomp]
      exact (fiberPoly_map (Algebra.ofId K L) f w).symm
    have hrt : (F_L.map (Polynomial.evalRingHom 0)).eval (algebraMap R L (C α₀)) = 0 := by
      rw [hFL_ev0, show algebraMap R L (C α₀) = algebraMap K L α₀ from rfl,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, hroot, map_zero]
    have hdr : (F_L.map (Polynomial.evalRingHom 0)).derivative.eval (algebraMap R L (C α₀)) *
        algebraMap R L (C lam₀) = 1 := by
      rw [hFL_ev0, Polynomial.derivative_map,
        show algebraMap R L (C α₀) = algebraMap K L α₀ from rfl,
        show algebraMap R L (C lam₀) = algebraMap K L lam₀ from rfl,
        Polynomial.eval_map, Polynomial.eval₂_at_apply, ← map_mul, hder, map_one]
    exact eval₂_henselSeries_eq_zero hrt hdr
  -- Show injectivity of the linear map `mulVec` via trivial kernel.
  intro c₁ c₂ hEq
  rw [← sub_eq_zero]
  set c := c₁ - c₂
  have hker : (henselMatrix α_L d e).mulVec c = 0 := by
    rw [Matrix.mulVec_sub, hEq, sub_self]
  by_contra hc_ne
  set h : MvPolynomial (Fin 2) L := bivPolyOfVec c
  have hh_ne : h ≠ 0 := by
    have ⟨p, hp⟩ : ∃ p : BivIdx e, c p ≠ 0 := Function.ne_iff.mp hc_ne
    intro h0
    have h0' : bivPolyOfVec c = 0 := h0
    have := bivPolyOfVec_coeff c p
    simp [h0'] at this
    exact hp this.symm
  have hh_deg : h.totalDegree ≤ e := bivPolyOfVec_totalDegree_le c
  set hX : Polynomial (Polynomial L) := mvToBivX L h
  have hhX_ne : hX ≠ 0 := fun h0 ↦ hh_ne ((mvToBivX L).injective (by rw [map_zero]; exact h0))
  have hhX_deg_le : hX.natDegree ≤ e := (mvToBivX_natDegree_le h).trans hh_deg
  have hXdvd_h : PowerSeries.X ^ (d * e + 1) ∣
      hX.eval₂ Polynomial.coeToPowerSeries.ringHom α_L := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro k hk
    have h0 := congrFun hker ⟨k, hk⟩
    rw [henselMatrix_mulVec_apply] at h0
    simpa [h, hX] using h0
  obtain ⟨p, q, -, -, hres_eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
    F_L hX (le_of_eq hFL_deg) le_rfl (Or.inl (by omega : d ≠ 0))
  set res : Polynomial L := F_L.resultant hX d hX.natDegree
  have hXdvd_res : PowerSeries.X ^ (d * e + 1) ∣ (res : PowerSeries L) := by
    have hev := congrArg (Polynomial.eval₂RingHom Polynomial.coeToPowerSeries.ringHom α_L) hres_eq
    simp only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.coeToPowerSeries.ringHom_apply, hαL_root, zero_mul, zero_add] at hev
    rw [← hev]
    exact dvd_mul_of_dvd_left hXdvd_h _
  have hres_deg : res.natDegree ≤ d * e := by
    have hFL_c : ∀ r ≤ d, (F_L.coeff r).natDegree ≤ d - r := fun r _ ↦ by
      rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact Polynomial.natDegree_map_le.trans (sliceXY_coeff_natDegree_le hf_deg _ _ r)
    have hhX_c : ∀ s ≤ hX.natDegree, (hX.coeff s).natDegree ≤ e - s := fun s _ ↦
      (mvToBivX_coeff_natDegree_le h s).trans (Nat.sub_le_sub_right hh_deg s)
    have h1 := natDegree_resultant_le_weighted (le_refl d) hhX_deg_le hFL_c hhX_c
    have hmul : hX.natDegree * d = d * hX.natDegree := Nat.mul_comm _ _
    dsimp only [res]
    omega
  have hres_zero : res = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < d * e + 1
    · have h0 := (PowerSeries.X_pow_dvd_iff.mp hXdvd_res) k hk
      simpa [Polynomial.coeff_coe] using h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  set hrat : Polynomial (RatFunc L) := hX.map (algebraMap (Polynomial L) (RatFunc L))
  have hinj_rat : Function.Injective (algebraMap (Polynomial L) (RatFunc L)) :=
    IsFractionRing.injective (Polynomial L) (RatFunc L)
  have hhrat_ne : hrat ≠ 0 := by
    intro h0
    exact hhX_ne (Polynomial.map_injective _ hinj_rat (by simpa [hrat] using h0))
  have hhrat_deg : hrat.natDegree = hX.natDegree :=
    Polynomial.natDegree_map_eq_of_injective hinj_rat _
  have hres_rat_zero : F_rat.resultant hrat = 0 := by
    have hmap := Polynomial.resultant_map_map (algebraMap (Polynomial L) (RatFunc L))
      (f := F_L) (g := hX) (m := d) (n := hX.natDegree)
    change F_rat.resultant hrat F_rat.natDegree hrat.natDegree = 0
    rw [hFrat_deg, hhrat_deg]
    change (F_L.map _).resultant (hX.map _) d hX.natDegree = 0
    rw [hmap, show F_L.resultant hX d hX.natDegree = res from rfl, hres_zero, map_zero]
  have hnot_cop : ¬ IsCoprime F_rat hrat :=
    ((Polynomial.resultant_eq_zero_iff).mp hres_rat_zero).2
  have hdvd : F_rat ∣ hrat := by
    by_contra hndvd
    exact hnot_cop ((hF_rat_irr.coprime_iff_not_dvd).mpr hndvd)
  have hle : F_rat.natDegree ≤ hrat.natDegree := Polynomial.natDegree_le_of_dvd hdvd hhrat_ne
  omega

end HenselMatrix

/-! ### 4. Minor extraction and specialization -/

section MinorExtraction

private lemma exists_nonsingular_row_submatrix {L : Type*} [Field L]
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n L} (hinj : Function.Injective A.mulVec) :
    ∃ rowIdx : n → m, (A.submatrix rowIdx id).det ≠ 0 := by
  classical
  cases nonempty_fintype m
  have hrank : A.rank = Fintype.card n := by
    rw [← Matrix.finrank_range_mulVecLin]
    have hker : LinearMap.ker A.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi L] at h1
    exact h1
  have hspan_rank : Module.finrank L (Submodule.span L (Set.range A.row)) = Fintype.card n := by
    rw [Matrix.finrank_span_range_row, hrank]
  obtain ⟨κ, a, ha_inj, ha_span, ha_li⟩ := exists_linearIndependent' (K := L) A.row
  have hfin_κ : Finite κ := Finite.of_injective a ha_inj
  cases nonempty_fintype κ
  have hcard_κ : Nat.card κ = Fintype.card n := by
    have h1 := finrank_span_eq_card ha_li
    rw [ha_span, hspan_rank] at h1
    rw [← Fintype.card_eq_nat_card (α := κ)]
    exact h1.symm
  have heq_card : Nat.card n = Nat.card κ := by
    rw [hcard_κ, Fintype.card_eq_nat_card]
  obtain ⟨e_row⟩ := Finite.card_eq.mp heq_card
  refine ⟨a ∘ e_row, ?_⟩
  have hli_sub : LinearIndependent L (A.submatrix (a ∘ e_row) id).row := by
    have hrow : (A.submatrix (a ∘ e_row) id).row = (A.row ∘ a) ∘ e_row := rfl
    rw [hrow]
    exact ha_li.comp e_row e_row.injective
  have hunit : IsUnit (A.submatrix (a ∘ e_row) id) :=
    (Matrix.linearIndependent_row_iff_isUnit).mp hli_sub
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

private lemma det_henselMatrix_totalDegree_le {σ K : Type*} [CommRing K]
    {α : PowerSeries (MvPolynomial σ K)} (hα : IsSeriesDiagHomog α)
    (d e : ℕ) (rowIdx : BivIdx e → Fin (d * e + 1)) :
    (((henselMatrix α d e).submatrix rowIdx id).det).totalDegree ≤
      d * e * (e + 1) * (e + 2) / 2 := by
  classical
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  have hsmul : ∀ (s : ℤˣ) (p : MvPolynomial σ K), (s • p).totalDegree ≤ p.totalDegree := by
    intro s p
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · simp [totalDegree_neg]
  refine (hsmul _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ p : BivIdx e, ((henselMatrix α d e) (rowIdx (π p)) p).totalDegree
      ≤ ∑ _p : BivIdx e, (d * e) :=
        Finset.sum_le_sum fun p _ ↦ henselMatrix_totalDegree_le hα d e (rowIdx (π p)) p
    _ = Fintype.card (BivIdx e) * (d * e) := by simp
    _ = d * e * (e + 1) * (e + 2) / 2 := by
        have h2 := two_mul_card_bivIdx e
        have hprod : 2 * (Fintype.card (BivIdx e) * (d * e)) = d * e * (e + 1) * (e + 2) := by
          calc 2 * (Fintype.card (BivIdx e) * (d * e))
              = (2 * Fintype.card (BivIdx e)) * (d * e) := by ring
            _ = (e + 1) * (e + 2) * (d * e) := by rw [h2]
            _ = d * e * (e + 1) * (e + 2) := by ring
        omega

private lemma exists_bertini_minor_for_root {K : Type*} [Field K] [IsAlgClosed K]
    {m d e : ℕ} (he_lt : e < d)
    {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    {w : Fin m → K} {α₀ lam₀ : K}
    (hroot : (fiberPoly f w).eval α₀ = 0)
    (hder : (fiberPoly f w).derivative.eval α₀ * lam₀ = 1) :
    ∃ Φ : MvPolynomial (Fin m) K,
      Φ ≠ 0 ∧
      Φ.totalDegree ≤ d * e * (e + 1) * (e + 2) / 2 ∧
      ∀ (u : Fin m → K) (g : MvPolynomial (Fin 2) K),
        g ≠ 0 → g.totalDegree ≤ e →
        (mvToBivX K g).eval₂ Polynomial.coeToPowerSeries.ringHom
          (henselSeries (sliceXY f w u) α₀ lam₀) = 0 →
        eval u Φ = 0 := by
  set R := MvPolynomial (Fin m) K
  set L := FractionRing R
  set F_gen : Polynomial (Polynomial R) := sliceXY f (C ∘ w) X
  set α_gen : PowerSeries R := henselSeries F_gen (C α₀) (C lam₀)
  set α_L : PowerSeries L := PowerSeries.map (algebraMap R L) α_gen
  have hinj := henselMatrix_mulVec_injective he_lt hf_irr hf_deg hf_lead hroot hder
  obtain ⟨rowIdx, hdet_ne⟩ := exists_nonsingular_row_submatrix hinj
  set Φ : R := ((henselMatrix α_gen d e).submatrix rowIdx id).det
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have hmap : algebraMap R L Φ = ((henselMatrix α_L d e).submatrix rowIdx id).det := by
      dsimp only [Φ]
      rw [RingHom.map_det]
      congr 1
      ext p q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
      exact congrFun (congrFun (henselMatrix_map (algebraMap R L) α_gen d e) (rowIdx p)) q
    rw [h0, map_zero] at hmap
    exact hdet_ne hmap.symm
  have hΦ_deg : Φ.totalDegree ≤ d * e * (e + 1) * (e + 2) / 2 :=
    det_henselMatrix_totalDegree_le
      (isSeriesDiagHomog_henselSeries (isDiagHomog_sliceXY_coeff f w) α₀ lam₀) d e rowIdx
  refine ⟨Φ, hΦ_ne, hΦ_deg, fun u g hg_ne hg_deg hg_root ↦ ?_⟩
  set α_u : PowerSeries K := henselSeries (sliceXY f w u) α₀ lam₀
  have hαu_eq : PowerSeries.map (eval u) α_gen = α_u := by
    dsimp only [α_gen, α_u, F_gen]
    rw [henselSeries_map, eval_C, eval_C]
    have hslice : (sliceXY f (C ∘ w) X).map (Polynomial.mapRingHom (eval u)) = sliceXY f w u := by
      have h := sliceXY_map (aeval u) f (C ∘ w) X
      have h1 : (aeval u : R →ₐ[K] K).toRingHom = eval u := by
        ext <;> simp
      rw [h1] at h
      convert h using 2 <;> ext j <;> simp
    rw [hslice]
  have hΦ_eval : eval u Φ = ((henselMatrix α_u d e).submatrix rowIdx id).det := by
    dsimp only [Φ]
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    have hm := congrFun (congrFun (henselMatrix_map (eval u) α_gen d e) (rowIdx p)) q
    simpa only [Matrix.map_apply, hαu_eq] using hm
  rw [hΦ_eval]
  set c : BivIdx e → K := fun p ↦
    g.coeff (Finsupp.single (0 : Fin 2) p.val.1.val + Finsupp.single 1 p.val.2.val)
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hbg := bivPolyOfVec_of_totalDegree_le hg_deg
    have hzero : bivPolyOfVec c = 0 := by
      simp [bivPolyOfVec, hc0]
    exact hg_ne (hbg.symm.trans hzero)
  have hmul : ((henselMatrix α_u d e).submatrix rowIdx id).mulVec c = 0 := by
    ext p
    change (henselMatrix α_u d e).mulVec c (rowIdx p) = 0
    rw [henselMatrix_mulVec_apply, bivPolyOfVec_of_totalDegree_le hg_deg, hg_root, map_zero]
  by_contra hdet_u
  have hunit : IsUnit ((henselMatrix α_u d e).submatrix rowIdx id) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_u)
  have hinj_u : Function.Injective ((henselMatrix α_u d e).submatrix rowIdx id).mulVec :=
    (Matrix.mulVec_injective_iff_isUnit).mpr hunit
  exact hc_ne (hinj_u (hmul.trans (Matrix.mulVec_zero _).symm))

end MinorExtraction

/-! ### 5. Specialization consequences: irreducibility and factor-count bounds -/

section Specialization

private lemma exists_distinct_simple_roots_of_separable {K : Type*} [Field K] [IsAlgClosed K]
    {p : Polynomial K} (hp_monic : p.Monic) (hp_sep : p.Separable) :
    ∃ α₀ : Fin p.natDegree → K,
      Function.Injective α₀ ∧
      (∀ r, p.eval (α₀ r) = 0) ∧
      (∀ r, p.derivative.eval (α₀ r) ≠ 0) := by
  classical
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hnodup : p.roots.Nodup := Polynomial.nodup_roots hp_sep
  have hfin_card : p.roots.toFinset.card = p.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard]
  have e_rt : Fin p.natDegree ≃ {x : K // x ∈ p.roots.toFinset} :=
    Fintype.equivOfCardEq (by simp [hfin_card])
  refine ⟨fun r ↦ (e_rt r).val, Subtype.val_injective.comp e_rt.injective, fun r ↦ ?_, fun r ↦ ?_⟩
  · have hmem : (e_rt r).val ∈ p.roots := Multiset.mem_toFinset.mp (e_rt r).property
    exact (Polynomial.mem_roots hp_monic.ne_zero).mp hmem
  · have hrt : p.eval (e_rt r).val = 0 :=
      (Polynomial.mem_roots hp_monic.ne_zero).mp (Multiset.mem_toFinset.mp (e_rt r).property)
    obtain ⟨a, b, hab⟩ := hp_sep
    intro hder0
    have h1 := congrArg (Polynomial.eval (e_rt r).val) hab
    simp [hrt, hder0] at h1

private lemma natDegree_le_card_filter_dvd_prod {F ι : Type*} [Field F]
    (s : Finset ι) (β : ι → F) :
    ∀ q : Polynomial F, q ∣ ∏ r ∈ s, (Polynomial.X - Polynomial.C (β r)) →
      q.natDegree ≤
        Nat.card {r : ι // r ∈ s ∧ (Polynomial.X - Polynomial.C (β r)) ∣ q} := by
  classical
  have hcard_eq : ∀ (t : Finset ι) (q : Polynomial F),
      Nat.card {r : ι // r ∈ t ∧ (Polynomial.X - Polynomial.C (β r)) ∣ q} =
        (t.filter fun r ↦ (Polynomial.X - Polynomial.C (β r)) ∣ q).card := by
    intro t q
    have heq : {r : ι // r ∈ t ∧ (Polynomial.X - Polynomial.C (β r)) ∣ q} ≃
        (t.filter fun r ↦ (Polynomial.X - Polynomial.C (β r)) ∣ q) :=
      { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr x.property⟩
        invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mp x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]
  suffices h : ∀ (t : Finset ι) (q : Polynomial F),
      q ∣ ∏ r ∈ t, (Polynomial.X - Polynomial.C (β r)) →
        q.natDegree ≤ (t.filter fun r ↦ (Polynomial.X - Polynomial.C (β r)) ∣ q).card by
    intro q hq
    rw [hcard_eq s q]
    exact h s q hq
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q hq
    rw [Finset.prod_empty] at hq
    have hunit : IsUnit q := isUnit_of_dvd_one hq
    rw [Polynomial.natDegree_eq_zero_of_isUnit hunit]
    exact Nat.zero_le _
  | insert r s hr ih =>
    intro q hq
    rw [Finset.prod_insert hr] at hq
    set lin : Polynomial F := Polynomial.X - Polynomial.C (β r)
    have hlin_irr : Irreducible lin := Polynomial.irreducible_X_sub_C (β r)
    have hlin_deg : lin.natDegree = 1 := Polynomial.natDegree_X_sub_C (β r)
    by_cases hdiv : lin ∣ q
    · obtain ⟨q', rfl⟩ := hdiv
      have hq'_dvd : q' ∣ ∏ u ∈ s, (Polynomial.X - Polynomial.C (β u)) :=
        (mul_dvd_mul_iff_left hlin_irr.ne_zero).mp hq
      have hq'_ne : q' ≠ 0 := by
        intro h0
        rw [h0, zero_dvd_iff] at hq'_dvd
        have hprod_ne : (∏ u ∈ s, (Polynomial.X - Polynomial.C (β u))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun u _ ↦ Polynomial.X_sub_C_ne_zero (β u)
        exact hprod_ne hq'_dvd
      have hih := ih q' hq'_dvd
      have hsub : s.filter (fun u ↦ (Polynomial.X - Polynomial.C (β u)) ∣ q') ⊆
          s.filter (fun u ↦ (Polynomial.X - Polynomial.C (β u)) ∣ lin * q') := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, dvd_mul_of_dvd_right hu.2 lin⟩
      have hflt : ((insert r s).filter
          fun u ↦ (Polynomial.X - Polynomial.C (β u)) ∣ lin * q').card =
          (s.filter fun u ↦ (Polynomial.X - Polynomial.C (β u)) ∣ lin * q').card + 1 := by
        rw [Finset.filter_insert]
        have hd : (Polynomial.X - Polynomial.C (β r)) ∣ lin * q' := dvd_mul_right lin q'
        simp only [hd, ↓reduceIte,
          Finset.card_insert_of_notMem (fun hm ↦ hr (Finset.mem_filter.mp hm).1)]
      rw [Polynomial.natDegree_mul hlin_irr.ne_zero hq'_ne, hlin_deg, hflt]
      have hcard_le := Finset.card_le_card hsub
      omega
    · have hcop : IsCoprime lin q := (hlin_irr.coprime_iff_not_dvd).mpr hdiv
      have hq_dvd : q ∣ ∏ u ∈ s, (Polynomial.X - Polynomial.C (β u)) :=
        hcop.symm.dvd_of_dvd_mul_left hq
      have hih := ih q hq_dvd
      refine hih.trans (Finset.card_le_card ?_)
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_insert_of_mem hu.1, hu.2⟩

private lemma mvToBivX_natDegree_pos_of_dvd_sliceMv {K : Type*} [Field K] {m d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) K} (hf_deg : f.totalDegree ≤ d)
    (hf_lead : f.coeff (Finsupp.single 0 d) = 1) (w u : Fin m → K)
    {g : MvPolynomial (Fin 2) K} (hg_dvd : g ∣ sliceMv f w u) (hg_deg : 1 ≤ g.totalDegree) :
    1 ≤ (mvToBivX K g).natDegree := by
  obtain ⟨h, hh⟩ := hg_dvd
  have hXY : sliceXY f w u = mvToBivX K g * mvToBivX K h := by
    rw [← mvToBivX_sliceMv, hh, map_mul]
  have hmonic : (sliceXY f w u).Monic := sliceXY_monic hf_deg hf_lead w u
  have hlc : (mvToBivX K g).leadingCoeff * (mvToBivX K h).leadingCoeff = 1 := by
    have h1 := hmonic.leadingCoeff
    rw [hXY, Polynomial.leadingCoeff_mul] at h1
    exact h1
  have hunit_lc : IsUnit (mvToBivX K g).leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
  by_contra h0
  have hdeg0 : (mvToBivX K g).natDegree = 0 := by omega
  have hC : mvToBivX K g = Polynomial.C (mvToBivX K g).leadingCoeff := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    rw [Polynomial.leadingCoeff, hdeg0]
  have hunit_gX : IsUnit (mvToBivX K g) := hC ▸ hunit_lc.map Polynomial.C
  have hunit_g : IsUnit g := by
    simpa using hunit_gX.map (mvToBivX K).symm.toRingHom
  have hg_ne : g ≠ 0 := hunit_g.ne_zero
  have : g.totalDegree = 0 := (isUnit_iff_totalDegree_eq_zero hg_ne).mp hunit_g
  omega

/-- **Effective Bertini irreducibility criterion**: if `f ∈ K[X_0, …, X_m]` is irreducible over an
algebraically closed field `K`, monic of degree `d ≥ 2` in `X_0`, and `f(X_0, w)` is separable,
then there exists a nonzero polynomial `Φ ∈ K[U_0, …, U_{m-1}]` of total degree at most
`d * (d - 1) * d * (d + 1) / 2` such that `eval u Φ ≠ 0 → Irreducible (sliceMv f w u)`. -/
theorem exists_bertini_irreducible_poly {K : Type*} [Field K] [IsAlgClosed K] {m d : ℕ}
    (hd : 2 ≤ d) {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    {w : Fin m → K} (hsep : (fiberPoly f w).Separable) :
    ∃ Φ : MvPolynomial (Fin m) K,
      Φ ≠ 0 ∧
      Φ.totalDegree ≤ d * (d - 1) * d * (d + 1) / 2 ∧
      ∀ u : Fin m → K, eval u Φ ≠ 0 → Irreducible (sliceMv f w u) := by
  have hfib_monic : (fiberPoly f w).Monic := fiberPoly_monic hf_deg hf_lead w
  have hfib_deg : (fiberPoly f w).natDegree = d := fiberPoly_natDegree hf_deg hf_lead w
  obtain ⟨α₀, -, hroots, hders⟩ := exists_distinct_simple_roots_of_separable hfib_monic hsep
  let r₀ : Fin (fiberPoly f w).natDegree := ⟨0, by omega⟩
  have hder_inv : (fiberPoly f w).derivative.eval (α₀ r₀) *
      ((fiberPoly f w).derivative.eval (α₀ r₀))⁻¹ = 1 :=
    mul_inv_cancel₀ (hders r₀)
  obtain ⟨Φ, hΦ_ne, hΦ_deg, hΦ_spec⟩ := exists_bertini_minor_for_root
    (e := d - 1) (by omega) hf_irr hf_deg hf_lead (hroots r₀) hder_inv
  have hdeg_eq : d * (d - 1) * (d - 1 + 1) * (d - 1 + 2) / 2 =
      d * (d - 1) * d * (d + 1) / 2 := by
    have h1 : d - 1 + 1 = d := by omega
    have h2 : d - 1 + 2 = d + 1 := by omega
    rw [h1, h2]
  refine ⟨Φ, hΦ_ne, hdeg_eq ▸ hΦ_deg, fun u hΦu ↦ ?_⟩
  have hslice_deg : (sliceMv f w u).totalDegree = d := sliceMv_totalDegree_eq hf_deg hf_lead w u
  have hslice_ne : sliceMv f w u ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hslice_deg; omega
  refine ⟨fun hu ↦ by
    have := (isUnit_iff_totalDegree_eq_zero hslice_ne).mp hu
    omega, fun g₁ g₂ hprod ↦ ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨hg₁_nu, hg₂_nu⟩ := hboth
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hslice_ne (by rw [hprod, h0, zero_mul])
  have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ hslice_ne (by rw [hprod, h0, mul_zero])
  have hg₁_pos : 1 ≤ g₁.totalDegree := by
    by_contra h0
    exact hg₁_nu ((isUnit_iff_totalDegree_eq_zero hg₁_ne).mpr (by omega))
  have hg₂_pos : 1 ≤ g₂.totalDegree := by
    by_contra h0
    exact hg₂_nu ((isUnit_iff_totalDegree_eq_zero hg₂_ne).mpr (by omega))
  have hsum_deg : g₁.totalDegree + g₂.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hg₁_ne hg₂_ne, ← hprod, hslice_deg]
  set α_u : PowerSeries K :=
    henselSeries (sliceXY f w u) (α₀ r₀) ((fiberPoly f w).derivative.eval (α₀ r₀))⁻¹
  have hroot_slice : (sliceXY f w u).eval₂ Polynomial.coeToPowerSeries.ringHom α_u = 0 := by
    refine eval₂_henselSeries_eq_zero ?_ ?_
    · rw [sliceXY_map_eval_zero]; exact hroots r₀
    · rw [sliceXY_map_eval_zero]; exact hder_inv
  have hprod_XY : sliceXY f w u = mvToBivX K g₁ * mvToBivX K g₂ := by
    rw [← mvToBivX_sliceMv, hprod, map_mul]
  rw [hprod_XY, Polynomial.eval₂_mul, mul_eq_zero] at hroot_slice
  rcases hroot_slice with h1 | h2
  · exact hΦu (hΦ_spec u g₁ hg₁_ne (by omega) h1)
  · exact hΦu (hΦ_spec u g₂ hg₂_ne (by omega) h2)

/-- **Effective Bertini factor-count criterion**: if `f ∈ K[X_0, …, X_m]` is irreducible over an
algebraically closed field `K`, monic of degree `d` in `X_0`, `f(X_0, w)` is separable, and
`e < d`, then there exists a family `Φ : Fin d → K[U_0, …, U_{m-1}]` of nonzero polynomials of
total degree at most `d * e * (e + 1) * (e + 2) / 2` such that for every `u ∈ K^m`, the number of
irreducible factors of `sliceMv f w u` (with multiplicity) is at most
`d / (e + 1) + #{r : Fin d | eval u (Φ r) = 0}`. -/
theorem exists_bertini_factor_count_polys {K : Type*} [Field K] [IsAlgClosed K] {m d e : ℕ}
    (he_lt : e < d)
    {f : MvPolynomial (Fin (m + 1)) K} (hf_irr : Irreducible f)
    (hf_deg : f.totalDegree ≤ d) (hf_lead : f.coeff (Finsupp.single 0 d) = 1)
    {w : Fin m → K} (hsep : (fiberPoly f w).Separable) :
    ∃ Φ : Fin d → MvPolynomial (Fin m) K,
      (∀ r, Φ r ≠ 0) ∧
      (∀ r, (Φ r).totalDegree ≤ d * e * (e + 1) * (e + 2) / 2) ∧
      ∀ u : Fin m → K,
        (UniqueFactorizationMonoid.factors (sliceMv f w u)).card ≤
          d / (e + 1) + Nat.card {r : Fin d // eval u (Φ r) = 0} := by
  classical
  have hfib_monic : (fiberPoly f w).Monic := fiberPoly_monic hf_deg hf_lead w
  have hfib_deg : (fiberPoly f w).natDegree = d := fiberPoly_natDegree hf_deg hf_lead w
  obtain ⟨α₀', hα₀'_inj, hroots', hders'⟩ :=
    exists_distinct_simple_roots_of_separable hfib_monic hsep
  let α₀ : Fin d → K := fun r ↦ α₀' ⟨r.val, hfib_deg.symm ▸ r.isLt⟩
  have hα₀_inj : Function.Injective α₀ := fun r₁ r₂ hEq ↦ by
    have := hα₀'_inj hEq
    exact Fin.ext (by simpa using congrArg Fin.val this)
  have hroots : ∀ r : Fin d, (fiberPoly f w).eval (α₀ r) = 0 := fun r ↦ hroots' _
  have hders : ∀ r : Fin d, (fiberPoly f w).derivative.eval (α₀ r) ≠ 0 := fun r ↦ hders' _
  have hex : ∀ r : Fin d, ∃ Φ : MvPolynomial (Fin m) K,
      Φ ≠ 0 ∧
      Φ.totalDegree ≤ d * e * (e + 1) * (e + 2) / 2 ∧
      ∀ (u : Fin m → K) (g : MvPolynomial (Fin 2) K),
        g ≠ 0 → g.totalDegree ≤ e →
        (mvToBivX K g).eval₂ Polynomial.coeToPowerSeries.ringHom
          (henselSeries (sliceXY f w u) (α₀ r)
            ((fiberPoly f w).derivative.eval (α₀ r))⁻¹) = 0 →
        eval u Φ = 0 := fun r ↦
    exists_bertini_minor_for_root he_lt hf_irr hf_deg hf_lead (hroots r)
      (mul_inv_cancel₀ (hders r))
  choose Φ hΦ_ne hΦ_deg hΦ_spec using hex
  refine ⟨Φ, hΦ_ne, hΦ_deg, fun u ↦ ?_⟩
  set slice := sliceMv f w u
  have hslice_deg : slice.totalDegree = d := sliceMv_totalDegree_eq hf_deg hf_lead w u
  have hslice_ne : slice ≠ 0 := by
    intro h0; rw [h0, totalDegree_zero] at hslice_deg; omega
  set fac := UniqueFactorizationMonoid.factors slice
  have hfac_irr : ∀ g ∈ fac, Irreducible g := fun g hg ↦
    UniqueFactorizationMonoid.irreducible_of_factor g hg
  have hfac_deg_pos : ∀ g ∈ fac, 1 ≤ g.totalDegree := fun g hg ↦ by
    have hirr := hfac_irr g hg
    by_contra h0
    exact hirr.not_isUnit ((isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr (by omega))
  obtain ⟨u_fac, hu_fac⟩ := UniqueFactorizationMonoid.factors_prod hslice_ne
  -- Split `fac` into large-degree (`> e`) and small-degree (`≤ e`) factors.
  set big := fac.filter fun g ↦ e < g.totalDegree
  set small := fac.filter fun g ↦ g.totalDegree ≤ e
  have hfac_split : fac.card = big.card + small.card := by
    have h1 := Multiset.filter_add_not (fun g : MvPolynomial (Fin 2) K ↦ e < g.totalDegree) fac
    have hcard := congrArg Multiset.card h1
    rw [Multiset.card_add] at hcard
    have hnot : fac.filter (fun g ↦ ¬ e < g.totalDegree) = small :=
      Multiset.filter_congr fun g _ ↦ by omega
    rw [hnot] at hcard
    exact hcard.symm
  -- Total degree of `fac` equals `d`.
  have hsum_deg : (fac.map totalDegree).sum = d := by
    have hprod_deg : ∀ s : Multiset (MvPolynomial (Fin 2) K),
        (∀ g ∈ s, g ≠ 0) → s.prod.totalDegree = (s.map totalDegree).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
          hne 0 (Multiset.mem_cons_of_mem h0) rfl
        rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          totalDegree_mul_of_isDomain ha0 hs0, ih fun g hg ↦ hne g (Multiset.mem_cons_of_mem hg)]
    have hu_deg : (u_fac : MvPolynomial (Fin 2) K).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero u_fac.ne_zero).mp u_fac.isUnit
    rw [← hslice_deg, ← hu_fac, totalDegree_mul_of_isDomain
      (Multiset.prod_ne_zero fun h0 ↦ (hfac_irr 0 h0).ne_zero rfl) u_fac.ne_zero, hu_deg, add_zero,
      hprod_deg fac fun g hg ↦ (hfac_irr g hg).ne_zero]
  -- Bound `big.card ≤ d / (e + 1)`.
  have hbig_le : big.card ≤ d / (e + 1) := by
    have hbig_deg : big.card * (e + 1) ≤ (big.map totalDegree).sum := by
      have hle_sum : ∀ s : Multiset (MvPolynomial (Fin 2) K),
          (∀ g ∈ s, e + 1 ≤ g.totalDegree) → s.card * (e + 1) ≤ (s.map totalDegree).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h
          simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
          have ha := h a (Multiset.mem_cons_self a s)
          have hs := ih fun g hg ↦ h g (Multiset.mem_cons_of_mem hg)
          nlinarith
      exact hle_sum big fun g hg ↦ by
        have := (Multiset.mem_filter.mp hg).2
        omega
    have hsub_sum : (big.map totalDegree).sum ≤ (fac.map totalDegree).sum := by
      obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
        (Multiset.filter_le (fun g : MvPolynomial (Fin 2) K ↦ e < g.totalDegree) fac)
      conv_rhs => rw [hr, Multiset.map_add, Multiset.sum_add]
      exact Nat.le_add_right _ _
    exact (Nat.le_div_iff_mul_le (by omega)).mpr
      (hbig_deg.trans (hsub_sum.trans (le_of_eq hsum_deg)))
  -- Bound `small.card ≤ #{r : Fin d | eval u (Φ r) = 0}` using `FP[X]`.
  set PS := PowerSeries K
  set FP := FractionRing PS
  set ι : Polynomial K →+* FP := (algebraMap PS FP).comp Polynomial.coeToPowerSeries.ringHom
  have hι_inj : Function.Injective ι :=
    (IsFractionRing.injective PS FP).comp (fun a b h ↦ by
      ext k
      have := congrArg (PowerSeries.coeff k) h
      change PowerSeries.coeff k (a : PowerSeries K) = PowerSeries.coeff k (b : PowerSeries K)
        at this
      simpa only [Polynomial.coeff_coe] using this)
  let α_u : Fin d → PS := fun r ↦
    henselSeries (sliceXY f w u) (α₀ r) ((fiberPoly f w).derivative.eval (α₀ r))⁻¹
  let β : Fin d → FP := fun r ↦ algebraMap PS FP (α_u r)
  have hβ_inj : Function.Injective β := fun r₁ r₂ hEq ↦ by
    have hps : α_u r₁ = α_u r₂ := IsFractionRing.injective PS FP hEq
    have hc := congrArg PowerSeries.constantCoeff hps
    simp only [α_u, constantCoeff_henselSeries] at hc
    exact hα₀_inj hc
  have hslice_prod : (sliceXY f w u).map ι =
      ∏ r : Fin d, (Polynomial.X - Polynomial.C (β r)) := by
    have hmonic_FP : ((sliceXY f w u).map ι).Monic := (sliceXY_monic hf_deg hf_lead w u).map ι
    have hdeg_FP : ((sliceXY f w u).map ι).natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, sliceXY_natDegree hf_deg hf_lead w u]
    refine eq_prod_X_sub_C_of_monic_of_roots hmonic_FP hdeg_FP hβ_inj fun r ↦ ?_
    have hrt_ps : (sliceXY f w u).eval₂ Polynomial.coeToPowerSeries.ringHom (α_u r) = 0 := by
      refine eval₂_henselSeries_eq_zero ?_ ?_
      · rw [sliceXY_map_eval_zero]; exact hroots r
      · rw [sliceXY_map_eval_zero]; exact mul_inv_cancel₀ (hders r)
    rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom]
    have hhom : Polynomial.eval₂RingHom ι (β r) (sliceXY f w u) =
        algebraMap PS FP ((sliceXY f w u).eval₂ Polynomial.coeToPowerSeries.ringHom (α_u r)) := by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]
    rw [hhom, hrt_ps, map_zero]
  set G_small : Polynomial FP := (mvToBivX K small.prod).map ι
  have hsmall_dvd_slice : small.prod ∣ slice := by
    have hle_fac : small ≤ fac :=
      Multiset.filter_le (fun g : MvPolynomial (Fin 2) K ↦ g.totalDegree ≤ e) fac
    obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle_fac
    refine ⟨rest.prod * (u_fac : MvPolynomial (Fin 2) K), ?_⟩
    dsimp only [fac] at hrest
    rw [← hu_fac, hrest, Multiset.prod_add, mul_assoc]
  have hG_dvd : G_small ∣ ∏ r : Fin d, (Polynomial.X - Polynomial.C (β r)) := by
    rw [← hslice_prod, ← mvToBivX_sliceMv]
    obtain ⟨q, hq⟩ := hsmall_dvd_slice
    refine ⟨(mvToBivX K q).map ι, ?_⟩
    rw [← Polynomial.map_mul, ← map_mul, ← hq]
  have hsmall_le_deg : small.card ≤ G_small.natDegree := by
    have hprod_natDeg : ∀ s : Multiset (MvPolynomial (Fin 2) K),
        (∀ g ∈ s, g ∣ slice ∧ 1 ≤ g.totalDegree) →
        s.card ≤ ((mvToBivX K s.prod).map ι).natDegree := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hs
        have ha := hs a (Multiset.mem_cons_self a s)
        have ha_pos : 1 ≤ ((mvToBivX K a).map ι).natDegree := by
          rw [Polynomial.natDegree_map_eq_of_injective hι_inj]
          exact mvToBivX_natDegree_pos_of_dvd_sliceMv hf_deg hf_lead w u ha.1 ha.2
        have ha_ne : (mvToBivX K a).map ι ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at ha_pos; omega
        have hs_ne : (mvToBivX K s.prod).map ι ≠ 0 := by
          intro h0
          have h1 : s.prod = 0 :=
            (mvToBivX K).injective (Polynomial.map_injective _ hι_inj (by simpa using h0))
          rw [Multiset.prod_eq_zero_iff] at h1
          have h0_deg := (hs 0 (Multiset.mem_cons_of_mem h1)).2
          simp at h0_deg
        rw [Multiset.prod_cons, map_mul, Polynomial.map_mul, Polynomial.natDegree_mul ha_ne hs_ne,
          Multiset.card_cons]
        have hih := ih fun g hg ↦ hs g (Multiset.mem_cons_of_mem hg)
        omega
    refine hprod_natDeg small fun g hg ↦ ?_
    have hg_fac : g ∈ fac := (Multiset.mem_filter.mp hg).1
    exact ⟨UniqueFactorizationMonoid.dvd_of_mem_factors hg_fac, hfac_deg_pos g hg_fac⟩
  have hdeg_le_filter : G_small.natDegree ≤
      Nat.card {r : Fin d // r ∈ Finset.univ ∧ (Polynomial.X - Polynomial.C (β r)) ∣ G_small} :=
    natDegree_le_card_filter_dvd_prod Finset.univ β G_small hG_dvd
  have hprime_dvd_prod : ∀ {p : Polynomial FP} (hp : Prime p) (s : Multiset (Polynomial FP)),
      p ∣ s.prod → ∃ q ∈ s, p ∣ q := by
    intro p hp s
    induction s using Multiset.induction_on with
    | empty =>
      intro h1
      exact absurd (isUnit_of_dvd_one (by simpa using h1)) hp.not_isUnit
    | cons a s ih =>
      intro h
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_or_dvd h with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨q, hq_mem, hq_dvd⟩ := ih hs
        exact ⟨q, Multiset.mem_cons_of_mem hq_mem, hq_dvd⟩
  have hfilter_sub : ∀ r : Fin d,
      (Polynomial.X - Polynomial.C (β r)) ∣ G_small → eval u (Φ r) = 0 := by
    intro r hr
    have hprime : Prime (Polynomial.X - Polynomial.C (β r)) :=
      (Polynomial.irreducible_X_sub_C (β r)).prime
    have hprod_map : G_small = (small.map fun g ↦ (mvToBivX K g).map ι).prod := by
      dsimp only [G_small]
      have h1 : ∀ s : Multiset (MvPolynomial (Fin 2) K),
          (mvToBivX K s.prod).map ι = (s.map fun g ↦ (mvToBivX K g).map ι).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
            map_mul, Polynomial.map_mul, ih]
      exact h1 small
    rw [hprod_map] at hr
    obtain ⟨q, hq_mem, hq_dvd⟩ := hprime_dvd_prod hprime _ hr
    obtain ⟨g, hg_small, rfl⟩ := Multiset.mem_map.mp hq_mem
    have hg_fac : g ∈ fac := (Multiset.mem_filter.mp hg_small).1
    have hg_deg_le : g.totalDegree ≤ e := (Multiset.mem_filter.mp hg_small).2
    have hg_ne : g ≠ 0 := (hfac_irr g hg_fac).ne_zero
    have hroot_FP : ((mvToBivX K g).map ι).eval (β r) = 0 :=
      Polynomial.dvd_iff_isRoot.mp hq_dvd
    have hroot_PS : (mvToBivX K g).eval₂ Polynomial.coeToPowerSeries.ringHom (α_u r) = 0 := by
      apply IsFractionRing.injective PS FP
      rw [map_zero, ← hroot_FP, Polynomial.eval_map, Polynomial.hom_eval₂]
    exact hΦ_spec r u g hg_ne hg_deg_le hroot_PS
  have hcard_le_zero :
      Nat.card {r : Fin d // r ∈ Finset.univ ∧ (Polynomial.X - Polynomial.C (β r)) ∣ G_small} ≤
        Nat.card {r : Fin d // eval u (Φ r) = 0} :=
    Nat.card_le_card_of_injective (fun x ↦ ⟨x.val, hfilter_sub x.val x.property.2⟩)
      (fun x y hEq ↦ Subtype.ext (congrArg (Subtype.val : {r : Fin d // eval u (Φ r) = 0} → _) hEq))
  have hsmall_le : small.card ≤ Nat.card {r : Fin d // eval u (Φ r) = 0} :=
    hsmall_le_deg.trans (hdeg_le_filter.trans hcard_le_zero)
  omega

end Specialization

end MvPolynomial
