module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RingTheory.LaurentSeries.Rescale

import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Substitution.Basic
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Laurent Uniformization and Characteristic Polynomials at Infinity

This module provides the Laurent series uniformization of a positive-degree polynomial `f : F[X]`
(`exists_uniformizing_laurent_hom`), the monic characteristic polynomial `Φ(X, Y) ∈ F[X][Y]`
annihilating `(f, g)` (`exists_charPoly_rel`), bivariate polynomial representation for elements of
`Algebra.adjoin F {f, g}` (`exists_eval₂_eq_of_mem_adjoin`), and the splitting of `Φ` over `F⸨X⸩`
together with kernel divisibility and `Φ_Y(f, g) ∣ f'` (`charPoly_factorization_and_deriv_dvd`).
-/

open scoped LaurentSeries PowerSeries Polynomial
open Polynomial

namespace Polynomial.PlaneEpimorphism

/-! ### 1. Laurent series embedding at infinity and uniformization of `f` -/

section LaurentUniformizer

private noncomputable def evalInv (F : Type*) [Field F] : F[X] →ₐ[F] F⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : F))

private theorem coeff_evalInv {F : Type*} [Field F] (p : F[X]) (k : ℤ) :
    (evalInv F p).coeff k = if k ≤ 0 then p.coeff (-k).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, coeff_add, hp, hq]
    split_ifs <;> simp
  | monomial n a =>
    have hpow : (HahnSeries.single (-1 : ℤ) (1 : F)) ^ n =
        HahnSeries.single (-(n : ℤ)) (1 : F) := by
      induction n with
      | zero => simp [HahnSeries.single_zero_one]
      | succ n ih =>
        rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
        exact congrArg (fun t : ℤ ↦ HahnSeries.single t (1 : F)) (by omega)
    have hval : evalInv F (monomial n a) = HahnSeries.single (-(n : ℤ)) a := by
      rw [evalInv, Polynomial.aeval_monomial, hpow,
        TauCeti.laurentSeries_algebraMap_mul_eq_smul]
      ext m
      simp [HahnSeries.coeff_smul, HahnSeries.coeff_single]
    rw [hval, HahnSeries.coeff_single, coeff_monomial_apply]
    by_cases hk : k = -(n : ℤ)
    · subst hk
      have hle : -(n : ℤ) ≤ 0 := by omega
      simp [hle]
    · simp only [hk, ↓reduceIte]
      split_ifs with hle hEq
      · exfalso; apply hk; omega
      · rfl
      · rfl

private theorem evalInv_ne_zero {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    evalInv F p ≠ 0 := by
  intro h0
  have hc := congrArg (fun s : F⸨X⸩ ↦ s.coeff (-(p.natDegree : ℤ))) h0
  have hle : -(p.natDegree : ℤ) ≤ 0 := by omega
  have htoNat : (-(-(p.natDegree : ℤ))).toNat = p.natDegree := by omega
  rw [HahnSeries.coeff_zero, coeff_evalInv] at hc
  simp only [hle, ↓reduceIte, htoNat, coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr hp hc

private theorem order_evalInv {F : Type*} [Field F] {p : F[X]} (hp : p ≠ 0) :
    (evalInv F p).order = -(p.natDegree : ℤ) := by
  have hne : evalInv F p ≠ 0 := evalInv_ne_zero hp
  refine le_antisymm (le_of_not_gt fun hgt ↦ ?_) (le_of_not_gt fun hlt ↦ ?_)
  · have hc := HahnSeries.coeff_eq_zero_of_lt_order hgt
    have hle : -(p.natDegree : ℤ) ≤ 0 := by omega
    have htoNat : (-(-(p.natDegree : ℤ))).toNat = p.natDegree := by omega
    rw [coeff_evalInv] at hc
    simp only [hle, ↓reduceIte, htoNat, coeff_natDegree] at hc
    exact leadingCoeff_ne_zero.mpr hp hc
  · have hc : (evalInv F p).coeff (evalInv F p).order ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr hne
    have hle : (evalInv F p).order ≤ 0 := by omega
    rw [coeff_evalInv] at hc
    simp only [hle, ↓reduceIte] at hc
    exact hc (coeff_eq_zero_of_natDegree_lt (by omega))

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- Given `f : F[X]` of degree `m ≥ 1` over an algebraically closed characteristic-zero field `F`,
there exists an `F`-algebra embedding `ι : F[X] →ₐ[F] F⸨X⸩` such that `ι f = X⁻ᵐ` and
`(ι p).order = -deg p` for every nonzero `p : F[X]`. -/
public theorem exists_uniformizing_laurent_hom {f : F[X]} (hf : 0 < f.natDegree) :
    ∃ ι : F[X] →ₐ[F] F⸨X⸩,
      ι f = HahnSeries.single (-(f.natDegree : ℤ)) 1 ∧
      ∀ p : F[X], p ≠ 0 → ι p ≠ 0 ∧ (ι p).order = -(p.natDegree : ℤ) := by
  set m : ℕ := f.natDegree
  have hf0 : f ≠ 0 := fun h ↦ by simp [m, h] at hf
  have hfev : evalInv F f ≠ 0 := evalInv_ne_zero hf0
  have hford : (evalInv F f).order = -(m : ℤ) := order_evalInv hf0
  set u₀ : F⟦X⟧ := LaurentSeries.powerSeriesPart (evalInv F f)
  have hu₀_unit : IsUnit u₀ := TauCeti.LaurentSeries.isUnit_powerSeriesPart hfev
  have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hf)
  obtain ⟨v, hv_pow⟩ := PowerSeries.exists_pow_eq_of_isUnit hmF hu₀_unit
  have hv_unit : IsUnit v := by
    have hmul : v * v ^ (m - 1) = u₀ := by
      rw [← pow_succ', Nat.sub_add_cancel hf, hv_pow]
    exact isUnit_of_mul_isUnit_left (hmul.symm ▸ hu₀_unit)
  set vInv : F⟦X⟧ := ↑(hv_unit.unit⁻¹)
  have hv_mul : v * vInv = 1 := Units.mul_inv hv_unit.unit
  have hψ_const : PowerSeries.constantCoeff (PowerSeries.X * vInv) = 0 := by
    simp [map_mul, PowerSeries.constantCoeff_X]
  have hψ_coeff1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * vInv)) := by
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.isUnit_iff_constantCoeff.mp hv_unit.unit⁻¹.isUnit
  let ψ : TauCeti.FormalCoordinate F :=
    { toPowerSeries := PowerSeries.X * vInv
      constantCoeff_toPowerSeries := hψ_const
      isUnit_coeff_one := hψ_coeff1 }
  let e : F⸨X⸩ ≃ₐ[F] F⸨X⸩ := TauCeti.LaurentSeries.substAlgEquiv ψ
  let eSymmHom : F⸨X⸩ →ₐ[F] F⸨X⸩ :=
    { e.symm.toRingHom with
      commutes' := fun a ↦ by
        change e.symm (algebraMap F F⸨X⸩ a) = algebraMap F F⸨X⸩ a
        rw [show e.symm = TauCeti.LaurentSeries.substAlgEquiv ψ⁻¹ from
            TauCeti.LaurentSeries.substAlgEquiv_symm ψ,
          TauCeti.LaurentSeries.coe_substAlgEquiv, AlgHom.commutes] }
  refine ⟨eSymmHom.comp (evalInv F), ?_, ?_⟩
  · change e.symm (evalInv F f) = HahnSeries.single (-(m : ℤ)) 1
    rw [AlgEquiv.symm_apply_eq]
    have he_single : e (HahnSeries.single (-(m : ℤ)) 1) =
        ((ψ.toPowerSeries : F⸨X⸩)) ^ (-(m : ℤ)) := by
      simp [e, TauCeti.LaurentSeries.coe_substAlgEquiv,
        TauCeti.LaurentSeries.substAlgHom_single]
    rw [he_single]
    have hψ_coe : (ψ.toPowerSeries : F⸨X⸩) =
        HahnSeries.single (1 : ℤ) (1 : F) * (vInv : F⸨X⸩) := by
      change ((PowerSeries.X * vInv : F⟦X⟧) : F⸨X⸩) = _
      rw [map_mul, PowerSeries.coe_X]
    rw [hψ_coe, mul_zpow, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hsingle_pow : (HahnSeries.single (1 : ℤ) (1 : F) ^ m)⁻¹ =
        HahnSeries.single (-(m : ℤ)) (1 : F) := by
      rw [← zpow_natCast, ← zpow_neg, ← RatFunc.single_zpow]
    have hvInv_pow : ((vInv : F⸨X⸩) ^ m)⁻¹ = (u₀ : F⸨X⸩) := by
      have hprod : (v : F⸨X⸩) * (vInv : F⸨X⸩) = 1 := by
        rw [← map_mul, hv_mul, map_one]
      have hprod_pow : (u₀ : F⸨X⸩) * ((vInv : F⸨X⸩) ^ m) = 1 := by
        rw [← hv_pow, map_pow, ← mul_pow, hprod, one_pow]
      exact (eq_inv_of_mul_eq_one_left hprod_pow).symm
    rw [hsingle_pow, hvInv_pow]
    have hdecomp := LaurentSeries.single_order_mul_powerSeriesPart (evalInv F f)
    rw [hford] at hdecomp
    exact hdecomp.symm
  · intro p hp
    have hpe : evalInv F p ≠ 0 := evalInv_ne_zero hp
    refine ⟨(map_ne_zero_iff e.symm e.symm.injective).mpr hpe, ?_⟩
    change (e.symm (evalInv F p)).order = -(p.natDegree : ℤ)
    rw [show e.symm = TauCeti.LaurentSeries.substAlgEquiv ψ⁻¹ from
      TauCeti.LaurentSeries.substAlgEquiv_symm ψ,
      TauCeti.LaurentSeries.coe_substAlgEquiv,
      TauCeti.LaurentSeries.order_substAlgHom,
      TauCeti.FormalCoordinate.order_toPowerSeries, ENat.toNat_one, Nat.cast_one, one_mul,
      order_evalInv hp]

end LaurentUniformizer

/-! ### 2. Characteristic polynomial relation and derivative divisibility -/

section CharPolyRelation

private theorem aeval_eq_comp {F : Type*} [Field F] (f p : F[X]) :
    Polynomial.aeval f p = p.comp f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, add_comp, hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial, monomial_comp]

/-- Every polynomial `p : F[X]` is an `F[f]`-linear combination of `1, X, ..., X^{deg f - 1}`. -/
private theorem exists_poly_comp_basis {F : Type*} [Field F] (f : F[X]) (hf : 0 < f.natDegree) :
    ∀ p : F[X], ∃ c : Fin f.natDegree → F[X],
      p = ∑ j : Fin f.natDegree, (c j).comp f * X ^ (j : ℕ) := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  suffices h : ∀ N (p : F[X]), p.natDegree ≤ N →
      ∃ c : Fin f.natDegree → F[X],
        p = ∑ j : Fin f.natDegree, (c j).comp f * X ^ (j : ℕ) from
    fun p ↦ h p.natDegree p le_rfl
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro p hpN
    by_cases hlt : p.natDegree < f.natDegree
    · refine ⟨fun j ↦ C (p.coeff j), ?_⟩
      have hsum : ∑ j : Fin f.natDegree, C (p.coeff (j : ℕ)) * X ^ (j : ℕ) =
          ∑ j ∈ Finset.range f.natDegree, C (p.coeff j) * X ^ j :=
        Fin.sum_univ_eq_sum_range (fun j ↦ C (p.coeff j) * X ^ j) f.natDegree
      simp only [C_comp, hsum]
      exact as_sum_range_C_mul_X_pow' p hlt
    · set q : F[X] := p / f
      set r : F[X] := p % f
      have hdiv : f * q + r = p := EuclideanDomain.div_add_mod p f
      have hr_lt : r.degree < f.degree := Polynomial.degree_mod_lt p hf0
      have hr_nat : r.natDegree < f.natDegree := by
        by_cases hr0 : r = 0
        · simpa [hr0] using hf
        · rw [degree_eq_natDegree hr0, degree_eq_natDegree hf0, Nat.cast_lt] at hr_lt
          exact hr_lt
      have hq_lt : q.natDegree < N := by
        by_cases hq0 : q = 0
        · rw [hq0, natDegree_zero]; omega
        · have hfq_eq : f * q = p - r := by linear_combination hdiv
          have hfq_deg : (f * q).natDegree ≤ p.natDegree := by
            rw [hfq_eq]
            exact le_trans (natDegree_sub_le p r) (max_le le_rfl (by omega))
          rw [natDegree_mul hf0 hq0] at hfq_deg
          omega
      obtain ⟨cq, hq_eq⟩ := ih q.natDegree hq_lt q le_rfl
      refine ⟨fun j ↦ X * cq j + C (r.coeff j), ?_⟩
      have hr_sum : r = ∑ j : Fin f.natDegree, C (r.coeff (j : ℕ)) * X ^ (j : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (r.coeff j) * X ^ j) f.natDegree]
        exact as_sum_range_C_mul_X_pow' r hr_nat
      have hstep : ∑ j : Fin f.natDegree, (X * cq j + C (r.coeff j)).comp f * X ^ (j : ℕ) =
          f * (∑ j : Fin f.natDegree, (cq j).comp f * X ^ (j : ℕ)) +
            ∑ j : Fin f.natDegree, C (r.coeff (j : ℕ)) * X ^ (j : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [add_comp, mul_comp, X_comp, C_comp]
        ring
      rw [hstep, ← hq_eq, ← hr_sum, hdiv]

/-- Existence of a monic characteristic polynomial `Φ(X, Y) ∈ F[X][Y]` of degree `deg f` in `Y`
annihilating `(f, g)`. -/
public theorem exists_charPoly_rel {F : Type*} [Field F] (f g : F[X]) (hf : 0 < f.natDegree) :
    ∃ Φ : (F[X])[X], Φ.Monic ∧ Φ.natDegree = f.natDegree ∧
      Polynomial.eval₂ (Polynomial.aeval f).toRingHom g Φ = 0 := by
  set m : ℕ := f.natDegree
  have hbasis : ∀ i : Fin m, ∃ c : Fin m → F[X],
      g * X ^ (i : ℕ) = ∑ j : Fin m, (c j).comp f * X ^ (j : ℕ) :=
    fun i ↦ exists_poly_comp_basis f hf (g * X ^ (i : ℕ))
  choose c hc using hbasis
  let M : Matrix (Fin m) (Fin m) F[X] := Matrix.of fun j i ↦ c i j
  let Φ : (F[X])[X] := M.charpoly
  refine ⟨Φ, Matrix.charpoly_monic M, by simp [Φ], ?_⟩
  let evf : F[X] →+* F[X] := (Polynomial.aeval f).toRingHom
  let Mf : Matrix (Fin m) (Fin m) F[X] := M.map evf
  let Mft : Matrix (Fin m) (Fin m) F[X] := Mf.transpose
  let v : Fin m → F[X] := fun i ↦ X ^ (i : ℕ)
  have hmul : Mft.mulVec v = g • v := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Mft, Matrix.transpose_apply, Mf, Matrix.map_apply, M,
      Matrix.of_apply, evf, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_comp,
      Pi.smul_apply, smul_eq_mul, v]
    exact (hc i).symm
  have haeval_mulVec : ∀ P : (F[X])[X], (Polynomial.aeval Mft P).mulVec v = P.eval g • v := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      simp only [map_add, Matrix.add_mulVec, eval_add, add_smul, hP, hQ]
    | monomial k a =>
      have hpow : (Mft ^ k).mulVec v = g ^ k • v := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_smul, ih, smul_smul,
            mul_comm, pow_succ]
      rw [Polynomial.aeval_monomial, eval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec,
        hpow, smul_smul]
  have hch := haeval_mulVec Mft.charpoly
  rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec] at hch
  have h0 := congrFun hch ⟨0, hf⟩
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, v, pow_zero, mul_one] at h0
  have hmap : Mft.charpoly = Φ.map evf := by
    rw [show Mft = Mf.transpose from rfl, Matrix.charpoly_transpose, ← Matrix.charpoly_map M evf]
  rw [hmap, eval_map] at h0
  exact h0.symm

/-- Any polynomial `p : F[X]` in `Algebra.adjoin F {f, g}` is represented by a bivariate polynomial
`H : (F[X])[X]` evaluated at `(f, g)`. -/
public theorem exists_eval₂_eq_of_mem_adjoin {F : Type*} [Field F] {f g p : F[X]}
    (hp : p ∈ Algebra.adjoin F ({f, g} : Set F[X])) :
    ∃ H : (F[X])[X], Polynomial.eval₂ (Polynomial.aeval f).toRingHom g H = p := by
  let S : Subalgebra F F[X] :=
    { carrier := Set.range (fun H : (F[X])[X] ↦ Polynomial.eval₂ (Polynomial.aeval f).toRingHom g H)
      mul_mem' := by
        rintro _ _ ⟨H₁, rfl⟩ ⟨H₂, rfl⟩
        exact ⟨H₁ * H₂, by simp [eval₂_mul]⟩
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨H₁, rfl⟩ ⟨H₂, rfl⟩
        exact ⟨H₁ + H₂, by simp [eval₂_add]⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun a ↦ ⟨C (C a), by simp⟩ }
  have hle : Algebra.adjoin F ({f, g} : Set F[X]) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, by simp⟩
    · exact ⟨X, by simp⟩
  exact hle hp

/-- Core properties of the characteristic polynomial `Φ` attached to a generating pair `(f, g)`
and a uniformizing Laurent embedding `ι` with `ι f = X⁻ᵐ`, for any primitive `m`-th root `ζ`:
1. Factorization `Φ(X⁻ᵐ, Y) = ∏_{k < m} (Y - rescale (ζ^k) (ι g))` over `F⸨X⸩`;
2. Derivative divisibility `Φ_Y(f, g) ∣ f'` in `F[X]`;
3. Kernel divisibility: `Φ ∣ P` whenever `P(f, g) = 0`;
4. Evaluation transport for `P ∈ F[X][Y]` under `rescale (ζ^k)`;
5. Pairwise distinctness of the `m` conjugates `rescale (ζ^k) (ι g)`. -/
public theorem charPoly_factorization_and_deriv_dvd {F : Type*} [Field F]
    {f g : F[X]} (hf : 0 < f.natDegree) (hgen : Algebra.adjoin F ({f, g} : Set F[X]) = ⊤)
    {ι : F[X] →ₐ[F] F⸨X⸩}
    (hιf : ι f = HahnSeries.single (-(f.natDegree : ℤ)) 1)
    (hιord : ∀ p : F[X], p ≠ 0 → ι p ≠ 0 ∧ (ι p).order = -(p.natDegree : ℤ))
    {Φ : (F[X])[X]} (hΦm : Φ.Monic) (hΦd : Φ.natDegree = f.natDegree)
    (hΦ0 : Polynomial.eval₂ (Polynomial.aeval f).toRingHom g Φ = 0)
    {ζ : F} (hζ : IsPrimitiveRoot ζ f.natDegree) :
    let m := f.natDegree
    let ζu : Fˣ := (hζ.isUnit (Nat.pos_iff_ne_zero.mp hf)).unit
    let evX : F[X] →+* F⸨X⸩ :=
      (Polynomial.aeval (R := F) (A := F⸨X⸩) (HahnSeries.single (-(m : ℤ)) (1 : F))).toRingHom
    Φ.map evX = ∏ k : Fin m, (X - C (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g))) ∧
    (∃ Q : F[X],
      f.derivative = Q * Polynomial.eval₂ (Polynomial.aeval f).toRingHom g Φ.derivative) ∧
    (∀ P : (F[X])[X],
      Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P = 0 → Φ ∣ P) ∧
    (∀ (k : Fin m) (P : (F[X])[X]),
      (P.map evX).eval (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) =
        TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ))
          (ι (Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P))) ∧
    Function.Injective
      (fun k : Fin m ↦ TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) := by
  intro m ζu evX
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hf
  have hζu_val : (ζu : F) = ζ := (hζ.isUnit hm0).unit_spec
  have hζu_pow : ζu ^ m = 1 := by
    ext; rw [Units.val_pow_eq_pow_val, Units.val_one, hζu_val, hζ.pow_eq_one]
  -- Compatibility `evX p = ι (p.comp f)` and injectivity of `evX`.
  have hevX_comp : ∀ p : F[X], evX p = ι (Polynomial.aeval f p) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | monomial n a =>
      simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
        map_mul, map_pow, AlgHom.commutes, hιf, m]
  have hevX_inj : Function.Injective evX := by
    intro p q hpq
    rw [hevX_comp, hevX_comp] at hpq
    by_contra hne
    have hsub : Polynomial.aeval f (p - q) ≠ 0 := by
      rw [aeval_eq_comp]
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [natDegree_comp, natDegree_zero] at hdeg
      rcases mul_eq_zero.mp hdeg with h1 | h2
      · have hconst := eq_C_of_natDegree_eq_zero h1
        rw [hconst, C_comp] at h0
        have hC0 : (p - q).coeff 0 = 0 := by simpa using congrArg (fun r : F[X] ↦ r.coeff 0) h0
        exact sub_ne_zero.mpr hne (by rw [hconst, hC0, map_zero])
      · exact hm0 h2
    have hιne := (hιord _ hsub).1
    apply hιne
    rw [map_sub, map_sub, hpq, sub_self]
  -- Rescaling by `ζu ^ k` fixes `ι f` and hence `evX`.
  have hres_f : ∀ k : ℕ, TauCeti.LaurentSeries.rescale (ζu ^ k) (ι f) = ι f := by
    intro k
    rw [hιf, TauCeti.LaurentSeries.rescale_single]
    congr 1
    have hpow1 : (ζu ^ k) ^ (-(m : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, ← pow_mul, mul_comm k m, pow_mul, hζu_pow, one_pow, inv_one]
    rw [hpow1, Units.val_one, one_mul]
  have hres_evX : ∀ (k : ℕ) (p : F[X]),
      TauCeti.LaurentSeries.rescale (ζu ^ k) (evX p) = evX p := by
    intro k p
    set σ := TauCeti.LaurentSeries.rescale (ζu ^ k)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a =>
      have hmon : evX (monomial n a) = algebraMap F F⸨X⸩ a * (ι f) ^ n := by
        simp only [evX, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
          hιf, m]
      have hσa : σ (algebraMap F F⸨X⸩ a) = algebraMap F F⸨X⸩ a := by
        simp only [σ, TauCeti.LaurentSeries.rescale_toAlgHom, AlgHom.commutes]
      rw [hmon, map_mul, hσa, map_pow, hres_f]
  -- General evaluation transport under `rescale (ζu ^ k)`.
  have heval_transport : ∀ (k : Fin m) (P : (F[X])[X]),
      (P.map evX).eval (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) =
        TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ))
          (ι (Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P)) := by
    intro k P
    set σ := TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ))
    rw [eval_map]
    induction P using Polynomial.induction_on' with
    | add A B hA hB => rw [eval₂_add, eval₂_add, map_add, map_add, hA, hB]
    | monomial n a =>
      rw [eval₂_monomial, eval₂_monomial, map_mul, map_pow, map_mul, map_pow]
      change evX a * σ (ι g) ^ n = σ (ι (Polynomial.aeval f a)) * σ (ι g) ^ n
      rw [← hevX_comp, hres_evX]
  -- Each `rescale (ζu ^ k) (ι g)` is a root of `Φ.map evX`.
  have hroot : ∀ k : Fin m,
      (Φ.map evX).eval (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) = 0 := by
    intro k
    rw [heval_transport k Φ, hΦ0, map_zero, map_zero]
  -- The `m` conjugates `rescale (ζu ^ k) (ι g)` are pairwise distinct.
  have hinj_roots : Function.Injective
      (fun k : Fin m ↦ TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) := by
    intro k₁ k₂ heq
    dsimp only at heq
    set u : Fˣ := (ζu ^ (k₂ : ℕ))⁻¹ * ζu ^ (k₁ : ℕ)
    set σu := TauCeti.LaurentSeries.rescale u
    have hfix_g : σu (ι g) = ι g := by
      have h1 : TauCeti.LaurentSeries.rescale ((ζu ^ (k₂ : ℕ))⁻¹)
          (TauCeti.LaurentSeries.rescale (ζu ^ (k₁ : ℕ)) (ι g)) =
          TauCeti.LaurentSeries.rescale ((ζu ^ (k₂ : ℕ))⁻¹)
            (TauCeti.LaurentSeries.rescale (ζu ^ (k₂ : ℕ)) (ι g)) :=
        congrArg _ heq
      rw [← AlgEquiv.mul_apply, ← map_mul, ← AlgEquiv.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, AlgEquiv.one_apply] at h1
      exact h1
    have hfix_f : σu (ι f) = ι f := by
      have h1 : TauCeti.LaurentSeries.rescale ((ζu ^ (k₂ : ℕ))⁻¹)
          (TauCeti.LaurentSeries.rescale (ζu ^ (k₁ : ℕ)) (ι f)) =
          TauCeti.LaurentSeries.rescale ((ζu ^ (k₂ : ℕ))⁻¹)
            (TauCeti.LaurentSeries.rescale (ζu ^ (k₂ : ℕ)) (ι f)) := by
        rw [hres_f, hres_f]
      rw [← AlgEquiv.mul_apply, ← map_mul, ← AlgEquiv.mul_apply, ← map_mul,
        inv_mul_cancel, map_one, AlgEquiv.one_apply] at h1
      exact h1
    -- Therefore `rescale u` fixes `ι p` for all `p ∈ adjoin F {f, g} = ⊤`, in particular `X`.
    have hfix_all : ∀ p : F[X], σu (ι p) = ι p := by
      intro p
      have hp : p ∈ Algebra.adjoin F ({f, g} : Set F[X]) := by rw [hgen]; trivial
      let T : Subalgebra F F[X] :=
        { carrier := {p | σu (ι p) = ι p}
          mul_mem' := fun {a b} ha hb ↦ by
            change σu (ι (a * b)) = ι (a * b)
            rw [map_mul, map_mul, ha, hb]
          one_mem' := by change σu (ι 1) = ι 1; rw [map_one, map_one]
          add_mem' := fun {a b} ha hb ↦ by
            change σu (ι (a + b)) = ι (a + b)
            rw [map_add, map_add, ha, hb]
          zero_mem' := by change σu (ι 0) = ι 0; rw [map_zero, map_zero]
          algebraMap_mem' := fun a ↦ by
            change σu (ι (algebraMap F F[X] a)) = ι (algebraMap F F[X] a)
            rw [AlgHom.commutes]
            simp only [σu, TauCeti.LaurentSeries.rescale_toAlgHom, AlgHom.commutes] }
      have hle : Algebra.adjoin F ({f, g} : Set F[X]) ≤ T := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        · exact hfix_f
        · exact hfix_g
      exact hle hp
    have hfix_X := hfix_all X
    have hXord : (ι X).order = -1 := by
      have := (hιord X X_ne_zero).2
      simpa using this
    have hXcoeff : (ι X).coeff (-1) ≠ 0 := by
      rw [← hXord]
      exact HahnSeries.coeff_order_eq_zero.not.mpr (hιord X X_ne_zero).1
    have hcoeff_eq := congrArg (fun s : F⸨X⸩ ↦ s.coeff (-1)) hfix_X
    rw [TauCeti.LaurentSeries.coeff_rescale] at hcoeff_eq
    have hu_inv : ((u ^ (-1 : ℤ) : Fˣ) : F) = 1 :=
      mul_right_cancel₀ hXcoeff (by simpa using hcoeff_eq)
    have hu1 : u = 1 := by
      have : u⁻¹ = 1 := by ext; simpa using hu_inv
      exact inv_eq_one.mp this
    have hpow_eq : ζ ^ (k₁ : ℕ) = ζ ^ (k₂ : ℕ) := by
      have h1 : ζu ^ (k₁ : ℕ) = ζu ^ (k₂ : ℕ) := (inv_mul_eq_one.mp hu1).symm
      have h2 := congrArg (fun x : Fˣ ↦ (x : F)) h1
      simpa [hζu_val] using h2
    exact Fin.ext (hζ.injOn_pow (Finset.mem_range.mpr k₁.isLt)
      (Finset.mem_range.mpr k₂.isLt) hpow_eq)
  -- Hence `∏ (X - C (rescale (ζu ^ k) (ι g)))` divides `Φ.map evX`, and both are monic of deg `m`.
  let Pprod : (F⸨X⸩)[X] :=
    ∏ k : Fin m, (X - C (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)))
  have hPprod_monic : Pprod.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hPprod_deg : Pprod.natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp
  have hdvd : Pprod ∣ Φ.map evX := by
    refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ dvd_iff_isRoot.mpr (hroot k)
    intro k₁ _ k₂ _ hne
    exact isCoprime_X_sub_C_of_isUnit_sub
      (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h ↦ hne (hinj_roots h))))
  have hfac : Φ.map evX = Pprod := by
    obtain ⟨Q, hQ⟩ := hdvd
    have hΦmap_monic : (Φ.map evX).Monic := hΦm.map evX
    have hΦmap_deg : (Φ.map evX).natDegree = m := by rw [hΦm.natDegree_map, hΦd]
    have hQ0 : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ; exact hΦmap_monic.ne_zero hQ
    have hQdeg : Q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hQ
      rw [hΦmap_deg, Pprod.natDegree_mul' (by simp [hPprod_monic.leadingCoeff, hQ0]),
        hPprod_deg] at this
      omega
    have hQlc : Q.leadingCoeff = 1 := by
      have := congrArg Polynomial.leadingCoeff hQ
      rw [hΦmap_monic.leadingCoeff, leadingCoeff_mul, hPprod_monic.leadingCoeff, one_mul] at this
      exact this.symm
    have hQc0 : Q.coeff 0 = 1 := by
      rw [← hQdeg, ← leadingCoeff, hQlc]
    have hQ1 : Q = 1 := by
      rw [eq_C_of_natDegree_eq_zero hQdeg, hQc0, map_one]
    rw [hQ, hQ1, mul_one]
  refine ⟨hfac, ?_⟩
  -- Kernel divisibility: any `P ∈ F[X][Y]` vanishing at `(f, g)` is divisible by `Φ`.
  have hker : ∀ P : (F[X])[X],
      Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P = 0 → Φ ∣ P := by
    intro P hP0
    set R : (F[X])[X] := P %ₘ Φ
    have hR0 : Polynomial.eval₂ (Polynomial.aeval f).toRingHom g R = 0 := by
      have hdiv := Polynomial.modByMonic_add_div P Φ
      have hev := congrArg (Polynomial.eval₂ (Polynomial.aeval f).toRingHom g) hdiv
      rw [eval₂_add, eval₂_mul, hΦ0, zero_mul, add_zero, hP0] at hev
      exact hev
    have hRroot : ∀ k : Fin m,
        (R.map evX).eval (TauCeti.LaurentSeries.rescale (ζu ^ (k : ℕ)) (ι g)) = 0 := by
      intro k
      rw [heval_transport k R, hR0, map_zero, map_zero]
    have hRdvd : Pprod ∣ R.map evX := by
      refine Finset.prod_dvd_of_coprime ?_ fun k _ ↦ dvd_iff_isRoot.mpr (hRroot k)
      intro k₁ _ k₂ _ hne
      exact isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h ↦ hne (hinj_roots h))))
    have hRmap0 : R.map evX = 0 := by
      by_contra hne
      have hle1 : m ≤ (R.map evX).natDegree := by
        rw [← hPprod_deg]
        exact natDegree_le_of_dvd hRdvd hne
      have hle2 : (R.map evX).natDegree ≤ R.natDegree := natDegree_map_le
      have hRne : R ≠ 0 := fun h0 ↦ hne (by simp [h0])
      have hlt : R.natDegree < m := by
        have hdeg := Polynomial.degree_modByMonic_lt P hΦm
        rw [degree_eq_natDegree hRne, degree_eq_natDegree hΦm.ne_zero, hΦd, Nat.cast_lt] at hdeg
        exact hdeg
      omega
    have hR_eq0 : R = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n ↦
      hevX_inj (by rw [← coeff_map, hRmap0, coeff_zero, coeff_zero, map_zero])
    exact ⟨P /ₘ Φ, by
      have hdiv := Polynomial.modByMonic_add_div P Φ
      rw [show P %ₘ Φ = 0 from hR_eq0, zero_add] at hdiv
      exact hdiv.symm⟩
  -- Derivative divisibility `Φ_Y(f, g) ∣ f'`.
  have hXmem : (X : F[X]) ∈ Algebra.adjoin F ({f, g} : Set F[X]) := by rw [hgen]; trivial
  obtain ⟨H, hH⟩ := exists_eval₂_eq_of_mem_adjoin hXmem
  have hcomp_eval : ∀ (p : F[X]),
      Polynomial.eval₂ (Polynomial.aeval f).toRingHom g ((p.map C).comp H) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.map_add, add_comp, eval₂_add, ha, hb]
    | monomial n a =>
      rw [Polynomial.map_monomial, monomial_comp, eval₂_mul, eval₂_C, eval₂_pow, hH]
      simp [Polynomial.C_mul_X_pow_eq_monomial]
  have hcomp_deriv : ∀ (p : F[X]),
      ((p.map C).comp H).derivative = ((p.derivative.map C).comp H) * H.derivative := by
    intro p
    rw [derivative_comp, derivative_map, mul_comm]
  have hP1 : Polynomial.eval₂ (Polynomial.aeval f).toRingHom g ((f.map C).comp H - C X) = 0 := by
    rw [eval₂_sub, hcomp_eval, eval₂_C]; simp
  have hP2 : Polynomial.eval₂ (Polynomial.aeval f).toRingHom g ((g.map C).comp H - X) = 0 := by
    rw [eval₂_sub, hcomp_eval, eval₂_X, sub_self]
  obtain ⟨A, hA⟩ := hker _ hP1
  obtain ⟨B, hB⟩ := hker _ hP2
  have hd1 := congrArg (fun P : (F[X])[X] ↦
    Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P.derivative) hA
  have hd2 := congrArg (fun P : (F[X])[X] ↦
    Polynomial.eval₂ (Polynomial.aeval f).toRingHom g P.derivative) hB
  simp only [derivative_sub, hcomp_deriv, derivative_C, sub_zero, derivative_X, derivative_mul,
    eval₂_add, eval₂_mul, eval₂_sub, eval₂_one, hcomp_eval, hΦ0, zero_mul, add_zero] at hd1 hd2
  refine ⟨?_, hker, heval_transport, hinj_roots⟩
  refine ⟨Polynomial.eval₂ (Polynomial.aeval f).toRingHom g A * g.derivative -
      Polynomial.eval₂ (Polynomial.aeval f).toRingHom g B * f.derivative, ?_⟩
  linear_combination g.derivative * hd1 - f.derivative * hd2

end CharPolyRelation

end Polynomial.PlaneEpimorphism
