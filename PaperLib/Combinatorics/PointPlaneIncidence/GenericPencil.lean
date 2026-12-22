/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.PointPlaneIncidence.LineSurface
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Plane Restriction and Generic Pencil Irreducibility over `K(λ)`

This file provides the plane-restriction homomorphism `planeRestrict` (`X 3 ↦ 0`), generic linear
coordinate changes making a degree-`e` irreducible surface separable along the base axis, and the
irreducibility and non-divisibility of the generic pencil section `pencilRatFunc g` in
`K(λ)[X₀, X₁, X₂]`.

## Main declarations

* `Projectivization.planeRestrict`: restriction `X 3 ↦ 0` from `K[X₀, X₁, X₂, X₃]` to
  `K[X₀, X₁, X₂]`.
* `Projectivization.exists_generic_coord_change`: generic `M ∈ GL₄(K)` avoiding `V_bad` with
  separable base-line restriction.
* `Projectivization.pencilPoly`, `Projectivization.pencilRatFunc`, `Projectivization.shearMatrix`:
  the generic pencil `X 3 ↦ λ · X 2`.
* `Projectivization.irreducible_pencilRatFunc`, `Projectivization.not_dvd_pencilRatFunc`:
  irreducibility and non-divisibility over `RatFunc K`.
-/

public section

namespace Projectivization

/-! ### 1. Restriction to the coordinate plane `X 3 = 0` -/

section PlaneRestrict

variable {K : Type*} [CommSemiring K]

/-- Restriction of a 4-variable polynomial to the coordinate plane `X 3 = 0`. -/
noncomputable def planeRestrict :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, 0]

@[simp]
theorem eval_planeRestrict (a : Fin 3 → K) (f : MvPolynomial (Fin 4) K) :
    MvPolynomial.eval a (planeRestrict f) = MvPolynomial.eval ![a 0, a 1, a 2, 0] f := by
  have h : (MvPolynomial.aeval (R := K) a).comp (planeRestrict (K := K)) =
      MvPolynomial.aeval (R := K) ![a 0, a 1, a 2, 0] := by
    ext i; fin_cases i <;> simp [planeRestrict]
  simpa [MvPolynomial.aeval_def, MvPolynomial.eval_eq'] using AlgHom.congr_fun h f

@[simp]
theorem planeRestrict_X_zero :
    planeRestrict (K := K) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [planeRestrict]

@[simp]
theorem planeRestrict_X_one :
    planeRestrict (K := K) (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [planeRestrict]

@[simp]
theorem planeRestrict_X_two :
    planeRestrict (K := K) (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [planeRestrict]

@[simp]
theorem planeRestrict_X_three :
    planeRestrict (K := K) (MvPolynomial.X 3) = 0 := by
  simp [planeRestrict]

theorem planeRestrict_monomial (s : Fin 4 →₀ ℕ) (c : K) :
    planeRestrict (MvPolynomial.monomial s c) =
      if s 3 = 0 then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0, s 1, s 2]) c
      else 0 := by
  rw [MvPolynomial.monomial_eq, map_mul, planeRestrict, MvPolynomial.aeval_C, ← planeRestrict,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_pow, planeRestrict_X_zero, planeRestrict_X_one,
    planeRestrict_X_two, planeRestrict_X_three]
  split_ifs with hs3
  · rw [hs3, pow_zero, mul_one, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_three]
    simp [MvPolynomial.algebraMap_eq]
  · rw [zero_pow hs3, mul_zero, mul_zero]

theorem isHomogeneous_planeRestrict {d : ℕ} {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous d) : (planeRestrict f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  rw [planeRestrict_monomial]
  split_ifs with hs3
  · refine MvPolynomial.isHomogeneous_monomial (f.coeff s) ?_
    have hdeg : s.degree = d := by
      have hne : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      have := hf.coeff_eq_zero (d := s)
      by_contra hne'
      exact hne (this (by simpa [Finsupp.degree_eq_weight_one] using hne'))
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_four, hs3, add_zero] at hdeg
    simpa using hdeg
  · exact MvPolynomial.isHomogeneous_zero _ _ _

theorem planeRestrict_map {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial (Fin 4) R) :
    planeRestrict (MvPolynomial.map φ f) = MvPolynomial.map φ (planeRestrict f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [planeRestrict]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.map_X, hp]
    fin_cases i <;> simp [planeRestrict]

theorem planeRestrict_eq_zero_iff_X_dvd {R : Type*} [CommRing R] (f : MvPolynomial (Fin 4) R) :
    planeRestrict f = 0 ↔ MvPolynomial.X 3 ∣ f := by
  classical
  constructor
  · intro hzero
    have hcoeff : ∀ s : Fin 4 →₀ ℕ, s 3 = 0 → f.coeff s = 0 := by
      intro s hs3
      let t : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![s 0, s 1, s 2]
      have h0 : (planeRestrict f).coeff t = 0 := by rw [hzero]; simp
      rw [f.as_sum, map_sum, MvPolynomial.coeff_sum] at h0
      have hterm : ∀ u ∈ f.support, (planeRestrict (MvPolynomial.monomial u (f.coeff u))).coeff t =
          if u = s then f.coeff s else 0 := by
        intro u _
        rw [planeRestrict_monomial]
        by_cases hu3 : u 3 = 0
        · simp only [hu3, ↓reduceIte, MvPolynomial.coeff_monomial]
          by_cases hus : u = s
          · subst hus; simp [t]
          · simp only [hus, ↓reduceIte]
            split_ifs with htu
            · exfalso
              apply hus
              ext i
              fin_cases i
              · simpa [t] using DFunLike.congr_fun htu.symm 0
              · simpa [t] using DFunLike.congr_fun htu.symm 1
              · simpa [t] using DFunLike.congr_fun htu.symm 2
              · dsimp only; exact hu3.trans hs3.symm
            · rfl
        · have hus : u ≠ s := fun h ↦ hu3 (h ▸ hs3)
          simp [hu3, hus]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at h0
      split_ifs at h0 with hmem
      · exact h0
      · exact Classical.not_not.mp (mt MvPolynomial.mem_support_iff.mpr hmem)
    refine ⟨∑ s ∈ f.support,
      MvPolynomial.monomial (s - Finsupp.single 3 1) (f.coeff s), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [f.as_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs3 : s 3 ≠ 0 := fun h3 ↦ MvPolynomial.mem_support_iff.mp hs (hcoeff s h3)
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun m ↦ MvPolynomial.monomial m (f.coeff s)) ?_
    ext i
    by_cases hi : i = 3
    · subst hi; simp; omega
    · simp [hi]
  · rintro ⟨q, rfl⟩
    rw [map_mul, planeRestrict_X_three, zero_mul]

end PlaneRestrict

/-! ### 2. Generic coordinate change and irreducibility of the generic pencil -/

section GenericPencil

private lemma irreducible_C_mvPolynomial {A α : Type*} [CommRing A] [IsDomain A]
    {g : A} (hg : Irreducible g) : Irreducible (MvPolynomial.C g : MvPolynomial α A) := by
  refine ⟨fun hu ↦ hg.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨MvPolynomial.eval 0 q, ?_⟩
    have := congrArg (MvPolynomial.eval 0) hq
    simpa using this
  · have hab0 : a * b ≠ 0 := hab ▸ MvPolynomial.C_ne_zero.mpr hg.ne_zero
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
    rw [← hab, MvPolynomial.totalDegree_C] at hdeg
    have hda : a.totalDegree = 0 := by omega
    have hdb : b.totalDegree = 0 := by omega
    have haC : a = MvPolynomial.C (a.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hda
    have hbC : b = MvPolynomial.C (b.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdb
    have hgab : g = a.coeff 0 * b.coeff 0 := by
      have h0 : (MvPolynomial.C g : MvPolynomial α A) =
          MvPolynomial.C (a.coeff 0) * MvPolynomial.C (b.coeff 0) := by
        rwa [← haC, ← hbC]
      have := congrArg (MvPolynomial.eval 0) h0
      simpa using this
    rcases hg.isUnit_or_isUnit hgab with hua | hub
    · exact Or.inl (haC ▸ hua.map MvPolynomial.C)
    · exact Or.inr (hbC ▸ hub.map MvPolynomial.C)

private def optionSumEquiv : Option (Fin 4 ⊕ Fin 4) ≃ Option (Fin 4) ⊕ Fin 4 where
  toFun
    | none => Sum.inl none
    | some (Sum.inl i) => Sum.inl (some i)
    | some (Sum.inr i) => Sum.inr i
  invFun
    | Sum.inl none => none
    | Sum.inl (some i) => some (Sum.inl i)
    | Sum.inr i => some (Sum.inr i)
  left_inv x := by rcases x with _ | i | i <;> rfl
  right_inv x := by rcases x with (_ | i) | i <;> rfl

private lemma irreducible_rename_inr_some {K : Type*} [Field K]
    {g : MvPolynomial (Fin 4) K} (hg : Irreducible g) :
    Irreducible (MvPolynomial.rename (fun i : Fin 4 ↦ (some (Sum.inr i) : Option (Fin 4 ⊕ Fin 4)))
      g) := by
  let e : MvPolynomial (Option (Fin 4 ⊕ Fin 4)) K ≃ₐ[K]
      MvPolynomial (Option (Fin 4)) (MvPolynomial (Fin 4) K) :=
    (MvPolynomial.renameEquiv K optionSumEquiv).trans
      (MvPolynomial.sumAlgEquiv K (Option (Fin 4)) (Fin 4))
  have hcomp : e.toAlgHom.comp
      (MvPolynomial.rename (fun i : Fin 4 ↦ (some (Sum.inr i) : Option (Fin 4 ⊕ Fin 4)))) =
      IsScalarTower.toAlgHom K (MvPolynomial (Fin 4) K)
        (MvPolynomial (Option (Fin 4)) (MvPolynomial (Fin 4) K)) := by
    ext i
    simp [e, optionSumEquiv]
  have hmap : e (MvPolynomial.rename
      (fun i : Fin 4 ↦ (some (Sum.inr i) : Option (Fin 4 ⊕ Fin 4))) g) =
      MvPolynomial.C g := AlgHom.congr_fun hcomp g
  have hirr : Irreducible (MvPolynomial.C g :
      MvPolynomial (Option (Fin 4)) (MvPolynomial (Fin 4) K)) :=
    irreducible_C_mvPolynomial hg
  rw [← hmap] at hirr
  exact (MulEquiv.irreducible_iff (f := e.toMulEquiv)).mp hirr

private noncomputable def lineShearEquiv (K : Type*) [CommRing K] :
    MvPolynomial (Option (Fin 4 ⊕ Fin 4)) K ≃ₐ[K]
      MvPolynomial (Option (Fin 4 ⊕ Fin 4)) K :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun s ↦ match s with
      | none => MvPolynomial.X none
      | some (Sum.inl i) => MvPolynomial.X (some (Sum.inl i))
      | some (Sum.inr i) =>
          MvPolynomial.X (some (Sum.inr i)) +
            MvPolynomial.X none * MvPolynomial.X (some (Sum.inl i)))
    (MvPolynomial.aeval fun s ↦ match s with
      | none => MvPolynomial.X none
      | some (Sum.inl i) => MvPolynomial.X (some (Sum.inl i))
      | some (Sum.inr i) =>
          MvPolynomial.X (some (Sum.inr i)) -
            MvPolynomial.X none * MvPolynomial.X (some (Sum.inl i)))
    (by ext s; rcases s with _ | i | i <;> simp)
    (by ext s; rcases s with _ | i | i <;> simp)

/-- Existence of a generic invertible linear coordinate change `M ∈ GL₄(K)` avoiding `V_bad`
whose base axis line restriction is separable of degree `e`. -/
theorem exists_generic_coord_change {K : Type*} [Field K] [Infinite K]
    {p : ℕ} [CharP K p] {e : ℕ} (he : 1 ≤ e) (hp : p = 0 ∨ e < p)
    {g : MvPolynomial (Fin 4) K} (hg_hom : g.IsHomogeneous e) (hg_irr : Irreducible g)
    (V_bad : Finset (Fin 4 → K)) (hV_bad : ∀ v ∈ V_bad, v ≠ 0) :
    ∃ M : Matrix (Fin 4) (Fin 4) K, IsUnit M.det ∧
      MvPolynomial.eval ![1, 0, 0, 0] (MvPolynomial.linearSubst M g) ≠ 0 ∧
      MvPolynomial.eval ![0, 1, 0, 0] (MvPolynomial.linearSubst M g) ≠ 0 ∧
      (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] (MvPolynomial.linearSubst M g)).natDegree = e ∧
      IsCoprime
        (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] (MvPolynomial.linearSubst M g))
        (Polynomial.derivative
          (linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] (MvPolynomial.linearSubst M g))) ∧
      ∀ v ∈ V_bad, ¬ ((M⁻¹.mulVec v) 2 = 0 ∧ (M⁻¹.mulVec v) 3 = 0) := by
  classical
  let σ := Fin 4 ⊕ Fin 4
  let R := MvPolynomial σ K
  let P : Polynomial R :=
    MvPolynomial.optionEquivLeft K σ
      ((lineShearEquiv K)
        (MvPolynomial.rename (fun i : Fin 4 ↦ (some (Sum.inr i) : Option σ)) g))
  have hP_irr : Irreducible P :=
    (MulEquiv.irreducible_iff (f := (MvPolynomial.optionEquivLeft K σ).toMulEquiv)).mpr
      ((MulEquiv.irreducible_iff (f := (lineShearEquiv K).toMulEquiv)).mpr
        (irreducible_rename_inr_some hg_irr))
  have hP_eq : P = MvPolynomial.aeval (fun i : Fin 4 ↦
      Polynomial.C (MvPolynomial.X (Sum.inr i) : R) +
        Polynomial.C (MvPolynomial.X (Sum.inl i) : R) * Polynomial.X) g := by
    have hcomp : ((MvPolynomial.optionEquivLeft K σ).toAlgHom.comp
        ((lineShearEquiv K).toAlgHom.comp
          (MvPolynomial.rename (fun i : Fin 4 ↦ (some (Sum.inr i) : Option σ))))) =
        MvPolynomial.aeval (fun i : Fin 4 ↦
          Polynomial.C (MvPolynomial.X (Sum.inr i) : R) +
            Polynomial.C (MvPolynomial.X (Sum.inl i) : R) * Polynomial.X) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X]
      change MvPolynomial.optionEquivLeft K σ
        (lineShearEquiv K (MvPolynomial.X (some (Sum.inr i)))) = _
      rw [lineShearEquiv, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
      simp only [map_add, map_mul, MvPolynomial.optionEquivLeft_X_some,
        MvPolynomial.optionEquivLeft_X_none]
      ring
    exact AlgHom.congr_fun hcomp g
  have hP_deg_le : P.natDegree ≤ e := by
    rw [hP_eq]
    have h1 := MvPolynomial.natDegree_eval₂_C_add_C_mul_X_le g (MvPolynomial.C (σ := σ))
      (fun i : Fin 4 ↦ (MvPolynomial.X (Sum.inr i) : R))
      (fun i : Fin 4 ↦ (MvPolynomial.X (Sum.inl i) : R))
    exact h1.trans hg_hom.totalDegree_le
  let gU : R := MvPolynomial.rename Sum.inl g
  let gV : R := MvPolynomial.rename Sum.inr g
  have hP_coeff_e : P.coeff e = gU := by
    rw [hP_eq]
    have h1 := MvPolynomial.coeff_eval₂_C_add_C_mul_X_of_totalDegree_le g
      (MvPolynomial.C (σ := σ))
      (fun i : Fin 4 ↦ (MvPolynomial.X (Sum.inr i) : R))
      (fun i : Fin 4 ↦ (MvPolynomial.X (Sum.inl i) : R))
      hg_hom.totalDegree_le
    have hcomp : MvPolynomial.homogeneousComponent e g = g :=
      MvPolynomial.homogeneousComponent_eq_self hg_hom
    rw [hcomp] at h1
    have halg : (Polynomial.C.comp (MvPolynomial.C (σ := σ) (R := K))) =
        algebraMap K (Polynomial R) := by
      ext a; rfl
    rw [halg] at h1
    dsimp only [gU]
    rw [MvPolynomial.aeval_def, MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_def,
      MvPolynomial.algebraMap_eq]
    exact h1
  have hgU_ne : gU ≠ 0 := by
    intro h0
    apply hg_irr.ne_zero
    have := congrArg (MvPolynomial.aeval
      (Sum.elim (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) K) (fun _ ↦ 0))) h0
    simpa [gU, MvPolynomial.aeval_rename, MvPolynomial.aeval_X_left] using this
  have hgV_ne : gV ≠ 0 := by
    intro h0
    apply hg_irr.ne_zero
    have := congrArg (MvPolynomial.aeval
      (Sum.elim (fun _ ↦ 0) (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) K))) h0
    simpa [gV, MvPolynomial.aeval_rename, MvPolynomial.aeval_X_left] using this
  have hP_deg : P.natDegree = e :=
    le_antisymm hP_deg_le (Polynomial.le_natDegree_of_ne_zero (hP_coeff_e ▸ hgU_ne))
  have hP_prim : P.IsPrimitive := by
    intro r hr
    obtain ⟨Q, hQ⟩ := hr
    rcases hP_irr.isUnit_or_isUnit hQ with huC | huQ
    · exact Polynomial.isUnit_C.mp huC
    · exfalso
      obtain ⟨Q', hQQ'⟩ := isUnit_iff_exists_inv.mp huQ
      have hQ0 : Q ≠ 0 := huQ.ne_zero
      have hQ'0 : Q' ≠ 0 := right_ne_zero_of_mul (hQQ'.symm ▸ one_ne_zero)
      have hdegQ : Q.natDegree = 0 := by
        have hmul := Polynomial.natDegree_mul hQ0 hQ'0
        rw [hQQ', Polynomial.natDegree_one] at hmul
        omega
      have hdegP : P.natDegree = 0 := by
        rw [hQ]
        exact Nat.eq_zero_of_le_zero ((Polynomial.natDegree_C_mul_le r Q).trans_eq hdegQ)
      omega
  let F := FractionRing R
  let P_F : Polynomial F := P.map (algebraMap R F)
  have hPF_irr : Irreducible P_F :=
    (hP_prim.irreducible_iff_irreducible_map_fraction_map).mp hP_irr
  have hPF_deg : P_F.natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F), hP_deg]
  have heK_ne : (e : K) ≠ 0 := by
    rcases hp with rfl | hlt
    · intro h0
      have hdvd := (CharP.cast_eq_zero_iff K 0 e).mp h0
      exact absurd (zero_dvd_iff.mp hdvd) (by omega)
    · intro h0
      have hdvd : p ∣ e := (CharP.cast_eq_zero_iff K p e).mp h0
      exact absurd (Nat.le_of_dvd (by omega) hdvd) (not_le.mpr hlt)
  have heF_ne : (e : F) ≠ 0 := by
    intro h0
    have h1 : (algebraMap R F) (MvPolynomial.C (e : K)) = 0 := by
      simpa using h0
    have h2 : MvPolynomial.C (e : K) = (0 : R) :=
      IsFractionRing.injective R F (by simpa using h1)
    exact heK_ne (MvPolynomial.C_eq_zero.mp h2)
  have hdPF_coeff : (Polynomial.derivative P_F).coeff (e - 1) ≠ 0 := by
    have hcast : ((e - 1 : ℕ) : F) + 1 = (e : F) := by
      rw [← Nat.cast_succ]
      exact congrArg Nat.cast (Nat.sub_add_cancel he)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel he, hcast, Polynomial.coeff_map, hP_coeff_e]
    have halg_ne : algebraMap R F gU ≠ 0 := by
      intro h0; exact hgU_ne (IsFractionRing.injective R F (by simpa using h0))
    exact mul_ne_zero halg_ne heF_ne
  have hdPF_ne : Polynomial.derivative P_F ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.coeff_zero] at hdPF_coeff; exact hdPF_coeff rfl
  have hdPF_deg : (Polynomial.derivative P_F).natDegree = e - 1 := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hdPF_coeff)
    exact (Polynomial.natDegree_derivative_le P_F).trans (by rw [hPF_deg])
  have hPF_coprime : IsCoprime P_F (Polynomial.derivative P_F) := by
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    have hgcd_ne : EuclideanDomain.gcd P_F (Polynomial.derivative P_F) ≠ 0 := fun h0 ↦
      hPF_irr.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    rcases hPF_irr.isUnit_or_isUnit
        (EuclideanDomain.mul_div_cancel' hgcd_ne
          (EuclideanDomain.gcd_dvd_left P_F (Polynomial.derivative P_F))).symm with hu | huq
    · exact hu
    · exfalso
      have hdvd : P_F ∣ Polynomial.derivative P_F := by
        have hassoc : Associated (EuclideanDomain.gcd P_F (Polynomial.derivative P_F)) P_F :=
          ⟨huq.unit, by
            simpa using EuclideanDomain.mul_div_cancel' hgcd_ne
              (EuclideanDomain.gcd_dvd_left P_F (Polynomial.derivative P_F))⟩
        exact hassoc.symm.dvd.trans (EuclideanDomain.gcd_dvd_right P_F (Polynomial.derivative P_F))
      have hle := Polynomial.natDegree_le_of_dvd hdvd hdPF_ne
      omega
  let res : R := Polynomial.resultant P (Polynomial.derivative P) e (e - 1)
  have hres_ne : res ≠ 0 := by
    intro h0
    dsimp only [res] at h0
    have h1 : Polynomial.resultant P_F (Polynomial.derivative P_F) e (e - 1) = 0 := by
      have hm := Polynomial.resultant_map_map P (Polynomial.derivative P) e (e - 1) (algebraMap R F)
      rw [← Polynomial.derivative_map] at hm
      rw [hm, h0, map_zero]
    have hne := Polynomial.resultant_ne_zero P_F (Polynomial.derivative P_F) hPF_coprime
    rw [hPF_deg, hdPF_deg] at hne
    exact hne h1
  let detUV : R :=
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inr 1) -
      MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inr 0)
  have hdetUV_ne : detUV ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (Sum.elim (![1, 0, 0, 0] : Fin 4 → K) ![0, 1, 0, 0])) h0
    simp [detUV] at h1
  have hDw : ∀ w ∈ V_bad, ∃ D : R, D ≠ 0 ∧
      ∀ (u v : Fin 4 → K), MvPolynomial.eval (Sum.elim u v) D ≠ 0 →
        ∀ a b : K, a • u + b • v ≠ w := by
    intro w hw
    have hw0 : w ≠ 0 := hV_bad w hw
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 4, w j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hw0 (funext hall)
    obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin 4, j₁ ≠ j₀ := by
      fin_cases j₀
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    let c : Fin 4 → K := Pi.single j₁ 1
    let mat : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of ![fun j ↦ MvPolynomial.X (Sum.inl j), fun j ↦ MvPolynomial.X (Sum.inr j),
        fun j ↦ MvPolynomial.C (w j), fun j ↦ MvPolynomial.C (c j)]
    refine ⟨mat.det, ?_, ?_⟩
    · let S_rem : Finset (Fin 4) := Finset.univ.erase j₀ |>.erase j₁
      have hcard : S_rem.card = 2 := by
        have hmem : j₁ ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj₁, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      obtain ⟨j₂, j₃, hj₂₃, hS_eq⟩ := Finset.card_eq_two.mp hcard
      have hj₂_mem : j₂ ∈ S_rem := hS_eq ▸ Finset.mem_insert_self j₂ {j₃}
      have hj₃_mem : j₃ ∈ S_rem := hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₃)
      have hj₂_ne0 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂_mem).2).1
      have hj₂_ne1 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
      have hj₃_ne0 : j₃ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₃_mem).2).1
      have hj₃_ne1 : j₃ ≠ j₁ := (Finset.mem_erase.mp hj₃_mem).1
      let u₀ : Fin 4 → K := Pi.single j₂ 1
      let v₀ : Fin 4 → K := Pi.single j₃ 1
      intro hdet0
      have heval0 : ((MvPolynomial.eval (Sum.elim u₀ v₀)).mapMatrix mat).det = 0 := by
        rw [← RingHom.map_det, hdet0, map_zero]
      have hli : LinearIndependent K ![u₀, v₀, w, c] := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have h0 := congr_fun ha j₀
        have h1 := congr_fun ha j₁
        have h2 := congr_fun ha j₂
        have h3 := congr_fun ha j₃
        simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, u₀, v₀, c] at h0 h1 h2 h3
        rw [Pi.single_eq_of_ne hj₂_ne0.symm, Pi.single_eq_of_ne hj₃_ne0.symm,
          Pi.single_eq_of_ne hj₁.symm] at h0
        simp only [mul_zero, zero_add, add_zero] at h0
        have ha2 : a 2 = 0 := (mul_eq_zero.mp h0).resolve_right hj₀
        rw [ha2, zero_mul, Pi.single_eq_of_ne hj₂_ne1.symm, Pi.single_eq_of_ne hj₃_ne1.symm,
          Pi.single_eq_same] at h1
        simp only [mul_zero, zero_add, add_zero, mul_one] at h1
        rw [ha2, h1, Pi.single_eq_same, Pi.single_eq_of_ne hj₂₃] at h2
        simp only [mul_one, mul_zero, zero_mul, add_zero] at h2
        rw [ha2, h1, h2, Pi.single_eq_same] at h3
        simp only [mul_one, zero_mul, zero_add, add_zero] at h3
        intro i; fin_cases i <;> assumption
      have hmap_eq : (MvPolynomial.eval (Sum.elim u₀ v₀)).mapMatrix mat =
          Matrix.of ![u₀, v₀, w, c] := by
        ext i j; fin_cases i <;> simp [mat]
      rw [hmap_eq] at heval0
      obtain ⟨r, hr0, hrmul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr heval0
      apply hr0
      ext i
      have hcomb : ∑ k : Fin 4, r k • ![u₀, v₀, w, c] k = 0 := by
        ext j
        have hj := congr_fun hrmul j
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using hj
      exact Fintype.linearIndependent_iff.mp hli r hcomb i
    · intro u v hne a b hab
      apply hne
      rw [RingHom.map_det]
      have hmap_eq : (MvPolynomial.eval (Sum.elim u v)).mapMatrix mat =
          Matrix.of ![u, v, w, c] := by
        ext i j; fin_cases i <;> simp [mat]
      rw [hmap_eq]
      refine (Matrix.exists_vecMul_eq_zero_iff).mp ⟨![a, b, -1, 0], ?_, ?_⟩
      · intro h0
        have h2 := congr_fun h0 2
        simp at h2
      · ext j
        have hj := congr_fun hab j
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj
        linear_combination hj
  choose Dfn hD_ne hD_spec using fun (w : {w // w ∈ V_bad}) ↦ hDw w.val w.property
  let bigPoly : R := gU * gV * res * detUV * ∏ w : {w // w ∈ V_bad}, Dfn w
  have hbig_ne : bigPoly ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hgU_ne hgV_ne) hres_ne) hdetUV_ne) ?_
    exact Finset.prod_ne_zero_iff.mpr fun w _ ↦ hD_ne w
  have hex_pt : ∃ x : σ → K, MvPolynomial.eval x bigPoly ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hbig_ne (MvPolynomial.funext_iff.mpr fun x ↦ by simpa using hall x)
  obtain ⟨x, hx_ne⟩ := hex_pt
  let u : Fin 4 → K := x ∘ Sum.inl
  let v : Fin 4 → K := x ∘ Sum.inr
  have hx_eq : x = Sum.elim u v := by ext s; rcases s with i | i <;> rfl
  rw [hx_eq] at hx_ne
  simp only [bigPoly, map_mul, map_prod] at hx_ne
  have h1 : MvPolynomial.eval (Sum.elim u v) gU ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx_ne)))
  have h2 : MvPolynomial.eval (Sum.elim u v) gV ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx_ne)))
  have h3 : MvPolynomial.eval (Sum.elim u v) res ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx_ne))
  have h4 : MvPolynomial.eval (Sum.elim u v) detUV ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hx_ne)
  have h5 : ∀ w : {w // w ∈ V_bad}, MvPolynomial.eval (Sum.elim u v) (Dfn w) ≠ 0 := by
    have hp := right_ne_zero_of_mul hx_ne
    exact fun w ↦ (Finset.prod_ne_zero_iff.mp hp) w (Finset.mem_univ w)
  let M : Matrix (Fin 4) (Fin 4) K :=
    Matrix.of fun i j ↦ match j with
      | 0 => u i
      | 1 => v i
      | 2 => if i = 2 then 1 else 0
      | 3 => if i = 3 then 1 else 0
  have hM_det : M.det = u 0 * v 1 - u 1 * v 0 := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove, M]
    simp [Fin.lt_def]
    ring
  have hM_unit : IsUnit M.det := by
    rw [hM_det, isUnit_iff_ne_zero]
    simpa [detUV] using h4
  have hMe0 : M.mulVec ![1, 0, 0, 0] = u := by
    ext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hMe1 : M.mulVec ![0, 1, 0, 0] = v := by
    ext i; simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hg1_e0 : MvPolynomial.eval ![1, 0, 0, 0] (MvPolynomial.linearSubst M g) ≠ 0 := by
    rw [MvPolynomial.eval_linearSubst, hMe0]
    simpa [gU, MvPolynomial.eval_rename] using h1
  have hg1_e1 : MvPolynomial.eval ![0, 1, 0, 0] (MvPolynomial.linearSubst M g) ≠ 0 := by
    rw [MvPolynomial.eval_linearSubst, hMe1]
    simpa [gV, MvPolynomial.eval_rename] using h2
  let qK : Polynomial K :=
    linePoly ![0, 1, 0, 0] ![1, 0, 0, 0] (MvPolynomial.linearSubst M g)
  have hP_map_qK : P.map (MvPolynomial.eval (Sum.elim u v)) = qK := by
    rw [hP_eq]
    have hqK_eq : qK = MvPolynomial.aeval (fun i : Fin 4 ↦
        Polynomial.C (v i) + Polynomial.C (u i) * Polynomial.X) g := by
      apply Polynomial.funext
      intro t
      dsimp only [qK]
      rw [eval_linePoly, MvPolynomial.eval_linearSubst, MvPolynomial.eval_aeval_C_add_C_mul_X]
      congr 1
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hMe1, hMe0]
    rw [hqK_eq]
    have hring : (Polynomial.mapRingHom (MvPolynomial.eval (Sum.elim u v))).comp
        (MvPolynomial.aeval (R := K) (fun i : Fin 4 ↦
          Polynomial.C (MvPolynomial.X (Sum.inr i) : R) +
            Polynomial.C (MvPolynomial.X (Sum.inl i) : R) * Polynomial.X)).toRingHom =
        (MvPolynomial.aeval (R := K) (fun i : Fin 4 ↦
          Polynomial.C (v i) + Polynomial.C (u i) * Polynomial.X)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; simp
    exact RingHom.congr_fun hring g
  have hqK_deg_le : qK.natDegree ≤ e :=
    natDegree_linePoly_le (hg_hom.linearSubst M) ![0, 1, 0, 0] ![1, 0, 0, 0]
  have hqK_coeff_e : qK.coeff e ≠ 0 := by
    rw [coeff_linePoly_top (hg_hom.linearSubst M)]
    exact hg1_e0
  have hqK_deg : qK.natDegree = e :=
    le_antisymm hqK_deg_le (Polynomial.le_natDegree_of_ne_zero hqK_coeff_e)
  have hdqK_coeff : (Polynomial.derivative qK).coeff (e - 1) ≠ 0 := by
    have hcast : ((e - 1 : ℕ) : K) + 1 = (e : K) := by
      rw [← Nat.cast_succ]
      exact congrArg Nat.cast (Nat.sub_add_cancel he)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel he, hcast]
    exact mul_ne_zero hqK_coeff_e heK_ne
  have hdqK_deg : (Polynomial.derivative qK).natDegree = e - 1 :=
    le_antisymm ((Polynomial.natDegree_derivative_le qK).trans (by rw [hqK_deg]))
      (Polynomial.le_natDegree_of_ne_zero hdqK_coeff)
  have hqK_coprime : IsCoprime qK (Polynomial.derivative qK) := by
    have hres_qK : Polynomial.resultant qK (Polynomial.derivative qK) ≠ 0 := by
      rw [hqK_deg, hdqK_deg, ← hP_map_qK, Polynomial.derivative_map,
        Polynomial.resultant_map_map]
      exact h3
    by_contra hnc
    have hqK0 : qK ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.coeff_zero] at hqK_coeff_e; exact hqK_coeff_e rfl
    exact hres_qK ((Polynomial.resultant_eq_zero_iff).mpr ⟨Or.inl hqK0, hnc⟩)
  refine ⟨M, hM_unit, hg1_e0, hg1_e1, hqK_deg, hqK_coprime, ?_⟩
  intro w hw ⟨hy2, hy3⟩
  let y := M⁻¹.mulVec w
  have hy2' : y 2 = 0 := hy2
  have hy3' : y 3 = 0 := hy3
  have hw_eq : M.mulVec y = w := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM_unit, Matrix.one_mulVec]
  have hcomb : y 0 • u + y 1 • v = w := by
    rw [← hw_eq]
    ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hy2']; ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hy3']; ring
  exact hD_spec ⟨w, hw⟩ u v (h5 ⟨w, hw⟩) (y 0) (y 1) hcomb

end GenericPencil

/-! ### 3. Irreducibility and non-divisibility over `RatFunc K` -/

section RatFuncPencil

variable {K : Type*} [Field K]

/-- Pencil substitution `X 3 ↦ λ · X 2` sending `K[X₀, X₁, X₂, X₃]` to `K[λ][X₀, X₁, X₂]`. -/
noncomputable def pencilPoly :
    MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) (Polynomial K) :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    MvPolynomial.C Polynomial.X * MvPolynomial.X 2]

theorem pencilPoly_C (a : K) :
    pencilPoly (MvPolynomial.C a) = MvPolynomial.C (Polynomial.C a) := by
  simp [pencilPoly, IsScalarTower.algebraMap_apply K (Polynomial K)
    (MvPolynomial (Fin 3) (Polynomial K)), MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]

@[simp]
theorem pencilPoly_X_zero :
    pencilPoly (K := K) (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [pencilPoly]

@[simp]
theorem pencilPoly_X_one :
    pencilPoly (K := K) (MvPolynomial.X 1) = MvPolynomial.X 1 := by
  simp [pencilPoly]

@[simp]
theorem pencilPoly_X_two :
    pencilPoly (K := K) (MvPolynomial.X 2) = MvPolynomial.X 2 := by
  simp [pencilPoly]

@[simp]
theorem pencilPoly_X_three :
    pencilPoly (K := K) (MvPolynomial.X 3) = MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := by
  simp [pencilPoly]

/-- Pencil substitution into `K(λ)[X₀, X₁, X₂]`. -/
noncomputable def pencilRatFunc (f : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 3) (RatFunc K) :=
  MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) (pencilPoly f)

theorem pencilRatFunc_eq (f : MvPolynomial (Fin 4) K) :
    pencilRatFunc f = MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) (pencilPoly f) := by
  rfl

/-- Shear matrix sending `(y₀, y₁, y₂, y₃) ↦ (y₀, y₁, y₂, λ₀ y₂ + y₃)`. -/
def shearMatrix (lam : K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, lam, 1]]

@[simp]
theorem shearMatrix_mulVec (lam : K) (v : Fin 4 → K) :
    (shearMatrix lam).mulVec v = ![v 0, v 1, v 2, lam * v 2 + v 3] := by
  ext i; fin_cases i <;>
    simp [shearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem shearMatrix_det (lam : K) : (shearMatrix lam).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove, shearMatrix]
  simp [Fin.lt_def]

@[simp]
theorem shearMatrix_inv (lam : K) : (shearMatrix lam)⁻¹ = shearMatrix (-lam) := by
  have hmul : shearMatrix lam * shearMatrix (-lam) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_four]
  exact Matrix.inv_eq_right_inv hmul

theorem pencilPoly_map_eval (lam : K) (f : MvPolynomial (Fin 4) K) :
    MvPolynomial.map (Polynomial.evalRingHom lam) (pencilPoly f) =
      planeRestrict (MvPolynomial.linearSubst (shearMatrix lam) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [pencilPoly, planeRestrict]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;>
      simp [pencilPoly, planeRestrict, MvPolynomial.linearSubst_X, shearMatrix, Fin.sum_univ_four]

theorem isHomogeneous_pencilPoly {d : ℕ} {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous d) : (pencilPoly f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hdeg : s.degree = d := by
    have hne : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    by_contra hne'
    exact hne (hf.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne'))
  rw [MvPolynomial.monomial_eq, map_mul, pencilPoly, MvPolynomial.aeval_C, ← pencilPoly,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_pow]
  simp only [pencilPoly, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_pow, ← MvPolynomial.C_pow]
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) (Polynomial K)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) (Polynomial K)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) (Polynomial K)).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X _ _
  have hC1 : (MvPolynomial.C (Polynomial.C (f.coeff s)) :
      MvPolynomial (Fin 3) (Polynomial K)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hC2 : (MvPolynomial.C (Polynomial.X ^ s 3 : Polynomial K) :
      MvPolynomial (Fin 3) (Polynomial K)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  have hprod := ((((hC1.mul (hX0.pow (s 0))).mul (hX1.pow (s 1))).mul (hX2.pow (s 2))).mul
    (hC2.mul (hX2.pow (s 3))))
  have hsum : 0 + 1 * s 0 + 1 * s 1 + 1 * s 2 + (0 + 1 * s 3) = d := by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg; omega
  rw [hsum] at hprod
  simpa [MvPolynomial.algebraMap_eq, mul_assoc] using hprod

theorem isHomogeneous_pencilRatFunc {d : ℕ} {f : MvPolynomial (Fin 4) K}
    (hf : f.IsHomogeneous d) : (pencilRatFunc f).IsHomogeneous d :=
  (isHomogeneous_pencilPoly hf).map _

private noncomputable def homPoly (N : ℕ) (p : Polynomial K) : MvPolynomial (Fin 4) K :=
  ∑ i ∈ Finset.range (N + 1),
    MvPolynomial.C (p.coeff i) * MvPolynomial.X 3 ^ i * MvPolynomial.X 2 ^ (N - i)

private noncomputable def homLam (N : ℕ) (A : MvPolynomial (Fin 3) (Polynomial K)) :
    MvPolynomial (Fin 4) K :=
  ∑ s ∈ A.support,
    homPoly N (A.coeff s) * MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial s 1)

private lemma degreeOf_homPoly (N : ℕ) (p : Polynomial K) :
    MvPolynomial.degreeOf 0 (homPoly N p) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr ?_)
  intro m hm
  rw [MvPolynomial.mem_support_iff, homPoly, MvPolynomial.coeff_sum] at hm
  by_contra h0
  apply hm
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hmon : (MvPolynomial.C (p.coeff i) : MvPolynomial (Fin 4) K) *
      MvPolynomial.X 3 ^ i * MvPolynomial.X 2 ^ (N - i) =
      MvPolynomial.monomial (Finsupp.single 3 i + Finsupp.single 2 (N - i)) (p.coeff i) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]
  split_ifs with hmeq
  · exfalso
    have hm0 := DFunLike.congr_fun hmeq 0
    simp at hm0
    omega
  · rfl

private lemma degreeOf_homLam_le {N d : ℕ} {A : MvPolynomial (Fin 3) (Polynomial K)}
    (hA : A.IsHomogeneous d) :
    MvPolynomial.degreeOf 0 (homLam N A) ≤ d := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, homLam, MvPolynomial.coeff_sum] at hm
  by_contra hlt
  apply hm
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [homPoly, Finset.sum_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hren : MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial s (1 : K)) =
      MvPolynomial.monomial (Finsupp.mapDomain Fin.castSucc s) 1 :=
    MvPolynomial.rename_monomial _ _ _
  have hmon : (MvPolynomial.C ((A.coeff s).coeff i) : MvPolynomial (Fin 4) K) *
      MvPolynomial.X 3 ^ i * MvPolynomial.X 2 ^ (N - i) *
      MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial s 1) =
      MvPolynomial.monomial (Finsupp.single 3 i + Finsupp.single 2 (N - i) +
        Finsupp.mapDomain Fin.castSucc s) ((A.coeff s).coeff i) := by
    rw [hren, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]
  split_ifs with hmeq
  · exfalso
    have hm0 := DFunLike.congr_fun hmeq 0
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) + Finsupp.single 2 (s 2) := by
      ext j; fin_cases j <;> simp
    have hmap0 : (Finsupp.mapDomain Fin.castSucc s) (0 : Fin 4) = s 0 := by
      conv_lhs => rw [hs_eq]
      simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
      zero_add, hmap0] at hm0
    have hdeg : s.degree = d := by
      have hne : A.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      by_contra hne'
      exact hne (hA.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne'))
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    omega
  · rfl

private lemma degreeOf_eq_of_eval_e0 {e : ℕ} {g : MvPolynomial (Fin 4) K}
    (hg : g.IsHomogeneous e) (hg0 : MvPolynomial.eval ![1, 0, 0, 0] g ≠ 0) :
    MvPolynomial.degreeOf 0 g = e := by
  classical
  have hle : MvPolynomial.degreeOf 0 g ≤ e :=
    (MvPolynomial.degreeOf_le_totalDegree g 0).trans hg.totalDegree_le
  have hge : e ≤ MvPolynomial.degreeOf 0 g := by
    have hvec : (Pi.single (0 : Fin 4) (1 : K)) = ![1, 0, 0, 0] := by
      ext i; fin_cases i <;> simp
    have hmem : Finsupp.single (0 : Fin 4) e ∈ g.support := by
      rw [MvPolynomial.mem_support_iff, hg.coeff_single_eq_eval, hvec]
      exact hg0
    have h1 := MvPolynomial.le_degreeOf_of_mem_support (p := g) (i := 0) hmem
    simpa using h1
  exact le_antisymm hle hge

private noncomputable def fracX (i : Fin 4) : FractionRing (MvPolynomial (Fin 4) K) :=
  algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (MvPolynomial.X i)

private lemma fracX_ne_zero (i : Fin 4) : fracX (K := K) i ≠ 0 := by
  intro h0
  have hzero : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K))
      (MvPolynomial.X i) = algebraMap (MvPolynomial (Fin 4) K) _ 0 := by
    rw [map_zero]; exact h0
  exact MvPolynomial.X_ne_zero i
    (IsFractionRing.injective (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K))
      hzero)

private noncomputable def psiFrac :
    MvPolynomial (Fin 3) (Polynomial K) →+* FractionRing (MvPolynomial (Fin 4) K) :=
  MvPolynomial.eval₂Hom
    (Polynomial.aeval (fracX (K := K) 3 / fracX (K := K) 2)).toRingHom
    ![fracX 0, fracX 1, fracX 2]

private lemma psiFrac_C (q : Polynomial K) :
    psiFrac (MvPolynomial.C q) = Polynomial.aeval (fracX (K := K) 3 / fracX (K := K) 2) q := by
  simp [psiFrac]

private lemma homPoly_frac_eq {N : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ N) :
    algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (homPoly N p) =
      fracX 2 ^ N * Polynomial.aeval (fracX (K := K) 3 / fracX (K := K) 2) p := by
  have hx2 : fracX (K := K) 2 ≠ 0 := fracX_ne_zero 2
  have hpeq : p = ∑ i ∈ Finset.range (N + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
    Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)
  conv_rhs => rw [hpeq]
  simp only [homPoly, map_sum, map_mul, map_pow, Finset.mul_sum, Polynomial.aeval_C,
    Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : fracX (K := K) 2 ^ N * (fracX 3 / fracX 2) ^ i =
      fracX 3 ^ i * fracX 2 ^ (N - i) := by
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero i hx2)]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hiN, mul_comm]
  change algebraMap K _ (p.coeff i) * fracX 3 ^ i * fracX 2 ^ (N - i) =
    fracX 2 ^ N * (algebraMap K _ (p.coeff i) * (fracX 3 / fracX 2) ^ i)
  rw [mul_assoc, ← hpow]
  ring

private lemma homLam_frac_eq {N : ℕ} {A : MvPolynomial (Fin 3) (Polynomial K)}
    (hA : ∀ s ∈ A.support, (A.coeff s).natDegree ≤ N) :
    algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) (homLam N A) =
      fracX 2 ^ N * psiFrac A := by
  conv_rhs => rw [A.as_sum]
  simp only [homLam, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [map_mul, homPoly_frac_eq (hA s hs)]
  have hmon : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K))
      (MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial s 1)) =
      psiFrac (MvPolynomial.monomial s 1) := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      Fin.prod_univ_three, Fin.prod_univ_three]
    simp [psiFrac, fracX]
  have hψ : psiFrac (MvPolynomial.monomial s (A.coeff s)) =
      Polynomial.aeval (fracX 3 / fracX 2) (A.coeff s) * psiFrac (MvPolynomial.monomial s 1) := by
    simp [MvPolynomial.monomial_eq, psiFrac]
  rw [hmon, hψ, mul_assoc]

private lemma psi_frac_pencilPoly (f : MvPolynomial (Fin 4) K) :
    psiFrac (pencilPoly f) =
      algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) f := by
  have hx2 : fracX (K := K) 2 ≠ 0 := fracX_ne_zero 2
  have hring : (psiFrac (K := K)).comp (pencilPoly (K := K)).toRingHom =
      algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pencilPoly,
        MvPolynomial.aeval_C,
        IsScalarTower.algebraMap_apply K (Polynomial K) (MvPolynomial (Fin 3) (Polynomial K)),
        MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
      simp [psiFrac]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      fin_cases i
      · simp [pencilPoly, psiFrac, fracX]
      · simp [pencilPoly, psiFrac, fracX]
      · simp [pencilPoly, psiFrac, fracX]
      · have hx : pencilPoly (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) K) =
            MvPolynomial.C Polynomial.X * MvPolynomial.X 2 := by
          simp [pencilPoly]
        change psiFrac (pencilPoly (MvPolynomial.X (3 : Fin 4))) = fracX 3
        rw [hx]
        simp only [map_mul, psiFrac, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X, Matrix.cons_val]
        exact div_mul_cancel₀ (fracX 3) hx2
  exact RingHom.congr_fun hring f

private lemma clear_ratFunc_denom (P : MvPolynomial (Fin 3) (RatFunc K)) :
    ∃ (c : Polynomial K) (A : MvPolynomial (Fin 3) (Polynomial K)),
      c ≠ 0 ∧
      MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)) A =
        MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) c) * P ∧
      ∀ d : ℕ, P.IsHomogeneous d → A.IsHomogeneous d := by
  classical
  let c : Polynomial K := ∏ s ∈ P.support, (P.coeff s).denom
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ RatFunc.denom_ne_zero (P.coeff s)
  let A : MvPolynomial (Fin 3) (Polynomial K) :=
    ∑ s ∈ P.support, MvPolynomial.monomial s
      ((P.coeff s).num * ∏ t ∈ P.support.erase s, (P.coeff t).denom)
  refine ⟨c, A, hc0, ?_, ?_⟩
  · conv_rhs => rw [P.as_sum, Finset.mul_sum]
    simp only [A, map_sum, MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    congr 1
    have hc_split : c = (P.coeff s).denom * ∏ t ∈ P.support.erase s, (P.coeff t).denom :=
      (Finset.mul_prod_erase P.support (fun t ↦ (P.coeff t).denom) hs).symm
    have hdenom_ne : algebraMap (Polynomial K) (RatFunc K) (P.coeff s).denom ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr
        (RatFunc.denom_ne_zero (P.coeff s))
    have hnum_div : P.coeff s =
        algebraMap (Polynomial K) (RatFunc K) (P.coeff s).num /
          algebraMap (Polynomial K) (RatFunc K) (P.coeff s).denom :=
      (RatFunc.num_div_denom (P.coeff s)).symm
    rw [hc_split, map_mul, map_mul]
    conv_rhs => arg 2; rw [hnum_div]
    field_simp [hdenom_ne]
  · intro d hP
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
    refine MvPolynomial.isHomogeneous_monomial _ ?_
    have hne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    by_contra hne'
    exact hne (hP.coeff_eq_zero (by simpa [Finsupp.degree_eq_weight_one] using hne'))

private lemma homPoly_ne_zero {N : ℕ} {p : Polynomial K} (hp : p.natDegree ≤ N) (hp0 : p ≠ 0) :
    homPoly N p ≠ 0 := by
  classical
  intro h0
  obtain ⟨k, hk⟩ : ∃ k, p.coeff k ≠ 0 := by
    by_contra hall; push Not at hall; exact hp0 (by ext k; simpa using hall k)
  have hkN : k ≤ N := (Polynomial.le_natDegree_of_ne_zero hk).trans hp
  let s : Fin 4 →₀ ℕ := Finsupp.single 3 k + Finsupp.single 2 (N - k)
  have hcs : (homPoly N p).coeff s = p.coeff k := by
    rw [homPoly, MvPolynomial.coeff_sum]
    have hterm : ∀ i ∈ Finset.range (N + 1),
        ((MvPolynomial.C (p.coeff i) : MvPolynomial (Fin 4) K) * MvPolynomial.X 3 ^ i *
          MvPolynomial.X 2 ^ (N - i)).coeff s = if i = k then p.coeff k else 0 := by
      intro i _
      have hmon : (MvPolynomial.C (p.coeff i) : MvPolynomial (Fin 4) K) *
          MvPolynomial.X 3 ^ i * MvPolynomial.X 2 ^ (N - i) =
          MvPolynomial.monomial (Finsupp.single 3 i + Finsupp.single 2 (N - i)) (p.coeff i) := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial]
      split_ifs with hs_eq hik hik
      · subst hik; rfl
      · exfalso
        have h3 : i = k := by
          have := DFunLike.congr_fun hs_eq.symm 3
          simpa [s] using this
        exact hik h3
      · exfalso; subst hik; exact hs_eq rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [Nat.lt_succ_of_le hkN]
  rw [h0] at hcs
  exact hk (by simpa using hcs.symm)

private lemma homLam_ne_zero {N : ℕ} {A : MvPolynomial (Fin 3) (Polynomial K)}
    (hA : ∀ s ∈ A.support, (A.coeff s).natDegree ≤ N) (hA0 : A ≠ 0) :
    homLam N A ≠ 0 := by
  classical
  intro h0
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hA0
  have hp0 : A.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  obtain ⟨k, hk⟩ : ∃ k, (A.coeff s).coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hp0 (by ext k; simpa using hall k)
  have hkN : k ≤ N := (Polynomial.le_natDegree_of_ne_zero hk).trans (hA s hs)
  let u : Fin 4 →₀ ℕ :=
    Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) +
      Finsupp.single 2 (s 2 + (N - k)) + Finsupp.single 3 k
  have hcu : (homLam N A).coeff u = (A.coeff s).coeff k := by
    rw [homLam, MvPolynomial.coeff_sum]
    have hterm : ∀ t ∈ A.support,
        (homPoly N (A.coeff t) *
          MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial t 1)).coeff u =
          if t = s then (A.coeff s).coeff k else 0 := by
      intro t _
      rw [homPoly, Finset.sum_mul, MvPolynomial.coeff_sum]
      have hterm2 : ∀ i ∈ Finset.range (N + 1),
          ((MvPolynomial.C ((A.coeff t).coeff i) : MvPolynomial (Fin 4) K) * MvPolynomial.X 3 ^ i *
            MvPolynomial.X 2 ^ (N - i) *
            MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial t 1)).coeff u =
            if t = s ∧ i = k then (A.coeff s).coeff k else 0 := by
        intro i _
        have hren : MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial t (1 : K)) =
            MvPolynomial.monomial
              (Finsupp.single 0 (t 0) + Finsupp.single 1 (t 1) + Finsupp.single 2 (t 2)) 1 := by
          rw [MvPolynomial.rename_monomial]
          refine congrArg (fun m ↦ MvPolynomial.monomial m (1 : K)) ?_
          have ht : t =
              Finsupp.single 0 (t 0) + Finsupp.single 1 (t 1) + Finsupp.single 2 (t 2) := by
            ext j; fin_cases j <;> simp
          conv_lhs => rw [ht]
          simp [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        have hmon : (MvPolynomial.C ((A.coeff t).coeff i) : MvPolynomial (Fin 4) K) *
            MvPolynomial.X 3 ^ i * MvPolynomial.X 2 ^ (N - i) *
            MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial t 1) =
            MvPolynomial.monomial
              (Finsupp.single 0 (t 0) + Finsupp.single 1 (t 1) +
                Finsupp.single 2 (t 2 + (N - i)) + Finsupp.single 3 i) ((A.coeff t).coeff i) := by
          rw [hren, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial,
            MvPolynomial.monomial_mul_monomial, mul_one, mul_one, mul_one]
          refine congrArg (fun m ↦ MvPolynomial.monomial m ((A.coeff t).coeff i)) ?_
          ext j
          fin_cases j <;> simp [add_comm]
        rw [hmon, MvPolynomial.coeff_monomial]
        split_ifs with h1 h2 h2
        · rcases h2 with ⟨rfl, rfl⟩; rfl
        · exfalso
          have e0 : t 0 = s 0 := by simpa [u] using DFunLike.congr_fun h1.symm 0
          have e1 : t 1 = s 1 := by simpa [u] using DFunLike.congr_fun h1.symm 1
          have e2 : t 2 + (N - i) = s 2 + (N - k) := by
            simpa [u] using DFunLike.congr_fun h1.symm 2
          have e3 : i = k := by simpa [u] using DFunLike.congr_fun h1.symm 3
          apply h2
          refine ⟨?_, e3⟩
          ext j; fin_cases j
          · exact e0
          · exact e1
          · change t 2 = s 2; rw [e3] at e2; omega
        · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact h1 rfl
        · rfl
      rw [Finset.sum_congr rfl hterm2]
      split_ifs with hts
      · subst hts
        simp only [true_and, Finset.sum_ite_eq', Finset.mem_range.mpr (Nat.lt_succ_of_le hkN),
          ↓reduceIte]
      · simp [hts]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hs]
  rw [h0] at hcu
  exact hk (by simpa using hcu.symm)

/-- If `g₁ ∈ K[X₀, X₁, X₂, X₃]` is irreducible homogeneous of degree `e ≥ 1` not vanishing at
`(1, 0, 0, 0)`, then its generic pencil section `pencilRatFunc g₁ ∈ K(λ)[X₀, X₁, X₂]` is
irreducible. -/
theorem irreducible_pencilRatFunc {e : ℕ} (he : 1 ≤ e)
    {g₁ : MvPolynomial (Fin 4) K} (hg₁_hom : g₁.IsHomogeneous e) (hg₁_irr : Irreducible g₁)
    (hg₁_e0 : MvPolynomial.eval ![1, 0, 0, 0] g₁ ≠ 0) :
    Irreducible (pencilRatFunc g₁) := by
  classical
  have hg_lam_hom : (pencilRatFunc g₁).IsHomogeneous e := isHomogeneous_pencilRatFunc hg₁_hom
  have hg_lam_e0 : MvPolynomial.eval ![1, 0, 0] (pencilRatFunc g₁) ≠ 0 := by
    have hmap : (MvPolynomial.eval ![1, 0, 0]).comp
        ((MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K))).comp
          (pencilPoly (K := K)).toRingHom) =
        (algebraMap K (RatFunc K)).comp (MvPolynomial.eval ![1, 0, 0, 0]) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, pencilPoly, MvPolynomial.aeval_C,
          IsScalarTower.algebraMap_apply K (Polynomial K) (MvPolynomial (Fin 3) (Polynomial K)),
          MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq, MvPolynomial.map_C,
          MvPolynomial.eval_C, MvPolynomial.eval_C,
          IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
          Polynomial.algebraMap_eq]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        fin_cases i <;> simp [pencilPoly]
    have hev : MvPolynomial.eval ![1, 0, 0] (pencilRatFunc g₁) =
        algebraMap K (RatFunc K) (MvPolynomial.eval ![1, 0, 0, 0] g₁) :=
      DFunLike.congr_fun hmap g₁
    rw [hev]
    exact (map_ne_zero_iff _ (algebraMap K (RatFunc K)).injective).mpr hg₁_e0
  have hg_lam_ne : pencilRatFunc g₁ ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hg_lam_e0; exact hg_lam_e0 rfl
  refine ⟨fun hu ↦ ?_, fun P Q hPQ ↦ ?_⟩
  · have hdeg := (MvPolynomial.isUnit_iff_totalDegree_eq_zero hg_lam_ne).mp hu
    have hdeg_e := hg_lam_hom.totalDegree hg_lam_ne
    omega
  · have hPQ0 : P * Q ≠ 0 := hPQ ▸ hg_lam_ne
    have hP0 : P ≠ 0 := left_ne_zero_of_mul hPQ0
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hPQ0
    have hP_hom : P.IsHomogeneous P.totalDegree := (hPQ ▸ hg_lam_hom).of_mul_left hQ0
    have hQ_hom : Q.IsHomogeneous Q.totalDegree := (hPQ ▸ hg_lam_hom).of_mul_right hP0
    have hsum_deg : P.totalDegree + Q.totalDegree = e := by
      have htot := MvPolynomial.totalDegree_mul_of_isDomain hP0 hQ0
      rw [← hPQ, hg_lam_hom.totalDegree hg_lam_ne] at htot
      exact htot.symm
    by_contra hnot
    push Not at hnot
    have hd1 : 1 ≤ P.totalDegree := by
      by_contra hlt
      have h0 : P.totalDegree = 0 := by omega
      exact hnot.1 ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hP0).mpr h0)
    have hd2 : 1 ≤ Q.totalDegree := by
      by_contra hlt
      have h0 : Q.totalDegree = 0 := by omega
      exact hnot.2 ((MvPolynomial.isUnit_iff_totalDegree_eq_zero hQ0).mpr h0)
    obtain ⟨c₁, A, hc₁, hA_eq, hA_hom⟩ := clear_ratFunc_denom P
    obtain ⟨c₂, B, hc₂, hB_eq, hB_hom⟩ := clear_ratFunc_denom Q
    have hAB_poly : A * B = MvPolynomial.C (c₁ * c₂) * pencilPoly g₁ := by
      apply MvPolynomial.map_injective (algebraMap (Polynomial K) (RatFunc K))
        (IsFractionRing.injective (Polynomial K) (RatFunc K))
      rw [map_mul, hA_eq, hB_eq, map_mul, MvPolynomial.map_C, map_mul, MvPolynomial.C_mul]
      change MvPolynomial.C (algebraMap _ _ c₁) * P *
          (MvPolynomial.C (algebraMap _ _ c₂) * Q) =
        MvPolynomial.C (algebraMap _ _ c₁) * MvPolynomial.C (algebraMap _ _ c₂) *
          pencilRatFunc g₁
      rw [hPQ]; ring
    let N₁ := A.support.sup fun s ↦ (A.coeff s).natDegree
    let N₂ := B.support.sup fun s ↦ (B.coeff s).natDegree
    let Nc := (c₁ * c₂).natDegree
    have hA_deg : ∀ s ∈ A.support, (A.coeff s).natDegree ≤ N₁ :=
      fun s hs ↦ Finset.le_sup (f := fun s ↦ (A.coeff s).natDegree) hs
    have hB_deg : ∀ s ∈ B.support, (B.coeff s).natDegree ≤ N₂ :=
      fun s hs ↦ Finset.le_sup (f := fun s ↦ (B.coeff s).natDegree) hs
    have hhom_eq : MvPolynomial.X 2 ^ Nc * homLam N₁ A * homLam N₂ B =
        MvPolynomial.X 2 ^ (N₁ + N₂) * homPoly Nc (c₁ * c₂) * g₁ := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) K)
        (FractionRing (MvPolynomial (Fin 4) K))
      have hψAB := congrArg (psiFrac (K := K)) hAB_poly
      rw [map_mul, map_mul, psiFrac_C, psi_frac_pencilPoly] at hψAB
      simp only [map_mul, map_pow]
      rw [homLam_frac_eq hA_deg, homLam_frac_eq hB_deg, homPoly_frac_eq (le_refl Nc)]
      change fracX 2 ^ Nc * (fracX 2 ^ N₁ * psiFrac A) * (fracX 2 ^ N₂ * psiFrac B) =
        fracX 2 ^ (N₁ + N₂) * (fracX 2 ^ Nc * Polynomial.aeval (fracX 3 / fracX 2) (c₁ * c₂)) *
          algebraMap (MvPolynomial (Fin 4) K) _ g₁
      rw [pow_add]
      calc fracX 2 ^ Nc * (fracX 2 ^ N₁ * psiFrac A) * (fracX 2 ^ N₂ * psiFrac B)
          = fracX 2 ^ N₁ * fracX 2 ^ N₂ * fracX 2 ^ Nc * (psiFrac A * psiFrac B) := by ring
        _ = fracX 2 ^ N₁ * fracX 2 ^ N₂ * fracX 2 ^ Nc *
              (Polynomial.aeval (fracX 3 / fracX 2) (c₁ * c₂) *
                algebraMap (MvPolynomial (Fin 4) K) _ g₁) := by rw [hψAB]
        _ = fracX 2 ^ N₁ * fracX 2 ^ N₂ *
              (fracX 2 ^ Nc * Polynomial.aeval (fracX 3 / fracX 2) (c₁ * c₂)) *
              algebraMap (MvPolynomial (Fin 4) K) _ g₁ := by ring
    have hg1_prime : Prime g₁ := hg₁_irr.prime
    have hdeg_g := degreeOf_eq_of_eval_e0 hg₁_hom hg₁_e0
    have hg1_ndvd_X2 : ¬ g₁ ∣ MvPolynomial.X 2 := by
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ MvPolynomial.X_ne_zero (2 : Fin 4))
      have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hg₁_irr.ne_zero hr0
      rw [← hr, MvPolynomial.degreeOf_X, hdeg_g] at hmul
      simp at hmul
      omega
    have hdvd_prod : g₁ ∣ MvPolynomial.X 2 ^ Nc * homLam N₁ A * homLam N₂ B :=
      ⟨MvPolynomial.X 2 ^ (N₁ + N₂) * homPoly Nc (c₁ * c₂), by rw [hhom_eq]; ring⟩
    have hdvd_AB : g₁ ∣ homLam N₁ A ∨ g₁ ∣ homLam N₂ B := by
      rcases hg1_prime.dvd_or_dvd hdvd_prod with hleft | hright
      · rcases hg1_prime.dvd_or_dvd hleft with hpow | hA_dvd
        · exact absurd (hg1_prime.dvd_of_dvd_pow hpow) hg1_ndvd_X2
        · exact Or.inl hA_dvd
      · exact Or.inr hright
    have hA_ne : A ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hA_eq
      have hc1_ne : (MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) c₁) :
          MvPolynomial (Fin 3) (RatFunc K)) ≠ 0 :=
        MvPolynomial.C_ne_zero.mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hc₁)
      exact hP0 ((mul_eq_zero.mp hA_eq.symm).resolve_left hc1_ne)
    have hB_ne : B ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hB_eq
      have hc2_ne : (MvPolynomial.C (algebraMap (Polynomial K) (RatFunc K) c₂) :
          MvPolynomial (Fin 3) (RatFunc K)) ≠ 0 :=
        MvPolynomial.C_ne_zero.mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hc₂)
      exact hQ0 ((mul_eq_zero.mp hB_eq.symm).resolve_left hc2_ne)
    rcases hdvd_AB with ⟨R, hR⟩ | ⟨R, hR⟩
    · have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ homLam_ne_zero hA_deg hA_ne)
      have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hg₁_irr.ne_zero hR0
      rw [← hR, hdeg_g] at hmul
      have hle := degreeOf_homLam_le (N := N₁) (hA_hom P.totalDegree hP_hom)
      omega
    · have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ homLam_ne_zero hB_deg hB_ne)
      have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hg₁_irr.ne_zero hR0
      rw [← hR, hdeg_g] at hmul
      have hle := degreeOf_homLam_le (N := N₂) (hB_hom Q.totalDegree hQ_hom)
      omega

/-- Non-divisibility `¬ (g₁ ∣ h₁)` is preserved by the generic pencil substitution
`pencilRatFunc`. -/
theorem not_dvd_pencilRatFunc {e : ℕ} (he : 1 ≤ e)
    {g₁ h₁ : MvPolynomial (Fin 4) K} (hg₁_hom : g₁.IsHomogeneous e) (hg₁_irr : Irreducible g₁)
    (hg₁_e0 : MvPolynomial.eval ![1, 0, 0, 0] g₁ ≠ 0) (hndvd : ¬ g₁ ∣ h₁) :
    ¬ pencilRatFunc g₁ ∣ pencilRatFunc h₁ := by
  classical
  rintro ⟨Q, hQ⟩
  obtain ⟨c, B, hc, hB_eq, _⟩ := clear_ratFunc_denom Q
  have hpoly_eq : pencilPoly g₁ * B = MvPolynomial.C c * pencilPoly h₁ := by
    apply MvPolynomial.map_injective (algebraMap (Polynomial K) (RatFunc K))
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
    rw [map_mul, hB_eq, map_mul, MvPolynomial.map_C]
    change pencilRatFunc g₁ * (MvPolynomial.C (algebraMap _ _ c) * Q) =
      MvPolynomial.C (algebraMap _ _ c) * pencilRatFunc h₁
    rw [hQ]; ring
  let N_B := B.support.sup fun s ↦ (B.coeff s).natDegree
  let Nc := c.natDegree
  have hB_deg : ∀ s ∈ B.support, (B.coeff s).natDegree ≤ N_B :=
    fun s hs ↦ Finset.le_sup (f := fun s ↦ (B.coeff s).natDegree) hs
  have hhom_eq : MvPolynomial.X 2 ^ Nc * g₁ * homLam N_B B =
      MvPolynomial.X 2 ^ N_B * homPoly Nc c * h₁ := by
    apply IsFractionRing.injective (MvPolynomial (Fin 4) K)
      (FractionRing (MvPolynomial (Fin 4) K))
    have hψ := congrArg (psiFrac (K := K)) hpoly_eq
    rw [map_mul, map_mul, psiFrac_C, psi_frac_pencilPoly, psi_frac_pencilPoly] at hψ
    simp only [map_mul, map_pow]
    rw [homLam_frac_eq hB_deg, homPoly_frac_eq (le_refl Nc)]
    change fracX 2 ^ Nc * algebraMap (MvPolynomial (Fin 4) K) _ g₁ * (fracX 2 ^ N_B * psiFrac B) =
      fracX 2 ^ N_B * (fracX 2 ^ Nc * Polynomial.aeval (fracX 3 / fracX 2) c) *
        algebraMap (MvPolynomial (Fin 4) K) _ h₁
    calc fracX 2 ^ Nc * algebraMap (MvPolynomial (Fin 4) K) _ g₁ * (fracX 2 ^ N_B * psiFrac B)
        = fracX 2 ^ N_B * fracX 2 ^ Nc *
            (algebraMap (MvPolynomial (Fin 4) K) _ g₁ * psiFrac B) := by ring
      _ = fracX 2 ^ N_B * fracX 2 ^ Nc *
            (Polynomial.aeval (fracX 3 / fracX 2) c *
              algebraMap (MvPolynomial (Fin 4) K) _ h₁) := by rw [hψ]
      _ = fracX 2 ^ N_B * (fracX 2 ^ Nc * Polynomial.aeval (fracX 3 / fracX 2) c) *
            algebraMap (MvPolynomial (Fin 4) K) _ h₁ := by ring
  have hg1_prime : Prime g₁ := hg₁_irr.prime
  have hdeg_g := degreeOf_eq_of_eval_e0 hg₁_hom hg₁_e0
  have hg1_ndvd_X2 : ¬ g₁ ∣ MvPolynomial.X 2 := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ MvPolynomial.X_ne_zero (2 : Fin 4))
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hg₁_irr.ne_zero hr0
    rw [← hr, MvPolynomial.degreeOf_X, hdeg_g] at hmul
    simp at hmul
    omega
  have hg1_ndvd_hc : ¬ g₁ ∣ homPoly Nc c := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ homPoly_ne_zero (le_refl Nc) hc)
    have hmul := MvPolynomial.degreeOf_mul_eq (n := (0 : Fin 4)) hg₁_irr.ne_zero hr0
    rw [← hr, degreeOf_homPoly, hdeg_g] at hmul
    omega
  have hdvd : g₁ ∣ MvPolynomial.X 2 ^ N_B * homPoly Nc c * h₁ :=
    ⟨MvPolynomial.X 2 ^ Nc * homLam N_B B, by rw [← hhom_eq]; ring⟩
  rcases hg1_prime.dvd_or_dvd hdvd with hleft | hh1
  · rcases hg1_prime.dvd_or_dvd hleft with hpow | hhc
    · exact hg1_ndvd_X2 (hg1_prime.dvd_of_dvd_pow hpow)
    · exact hg1_ndvd_hc hhc
  · exact hndvd hh1

end RatFuncPencil

end Projectivization
