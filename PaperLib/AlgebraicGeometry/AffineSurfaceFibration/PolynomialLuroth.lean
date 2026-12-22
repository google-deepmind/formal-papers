module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Valuation.LocalSubring
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneEpimorphism

import Mathlib.Algebra.Polynomial.Bivariate

/-!
# Polynomial Lüroth Theorem, Valuation Subring Domination, and Matrix Triangularization

This file provides three algebraic building blocks for Sathaye's degree divisibility theorem
over a discrete valuation ring:

1. **Polynomial Lüroth theorem** (`exists_poly_generator_of_intermediateField_ratFunc` and
   `exists_poly_in_ratFuncAdjoin_not_in_adjoin`): every intermediate field `K₀` between `κ(f)` and
   `κ(X)` (for non-constant `f : κ[X]` over a characteristic-zero field `κ`) satisfies
   `κ[X] ∩ K₀ = κ[w]` for a non-constant `w : κ[X]`. Combined with
   `Polynomial.PlaneEpimorphism.exists_dvd_natDegree_of_adjoin_eq_top`, when `deg f ∤ deg g` and
   `deg g ∤ deg f`, the subalgebra `κ[f, g]` is strictly contained in `κ[X] ∩ κ(f, g)`.
2. **Valuation subring domination** (`exists_valuationSubring_dominating_dvrPoly`): for a DVR `V`
   with uniformizer `π` and fraction field `K`, any field `Ω` receiving an injective ring hom
   `K[X] →+* Ω` admits a valuation subring `A : ValuationSubring Ω` dominating the local ring
   `V[X]_{(π)}`, so `v(p) < 1 ↔ C π ∣ p` on `V[X]` and `K[X] ∩ A = V[X]`.
3. **Upper-triangularization over a valuation subring**
   (`exists_units_conj_isUpperTriangular_of_splits`): every matrix `M : Matrix (Fin m) (Fin m) A`
   whose characteristic polynomial splits over the fraction field `Ω` of a valuation subring `A`
   is conjugate by a unit `U : (Matrix (Fin m) (Fin m) A)ˣ` to an upper-triangular matrix over `A`.
-/

open scoped Polynomial

namespace Polynomial.PlaneFibration

/-! ### 1. Variable swap on `R[X][X]` and the Polynomial Lüroth Theorem -/

private theorem coeff_swap_coeff {R : Type*} [CommSemiring R] (P : R[X][X])
    (i j : ℕ) : ((Polynomial.Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' generalizing i j with
  | add a b ha hb =>
    rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_add, ha, hb]
  | monomial n p =>
    rw [Polynomial.Bivariate.swap_monomial, mul_comm, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, mul_comm (Polynomial.X ^ n), Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial_apply]
    by_cases hni : i = n <;> simp [hni]

private theorem coeff_natDegree_le_swap_natDegree {R : Type*} [CommSemiring R]
    (P : R[X][X]) (i : ℕ) : (P.coeff i).natDegree ≤ (Polynomial.Bivariate.swap P).natDegree := by
  by_cases h0 : P.coeff i = 0
  · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · set d := (P.coeff i).natDegree
    have hcd : (P.coeff i).coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
    have hsw : ((Polynomial.Bivariate.swap P).coeff d).coeff i ≠ 0 := by
      rwa [coeff_swap_coeff]
    have hcoeff_ne : (Polynomial.Bivariate.swap P).coeff d ≠ 0 := fun h ↦ hsw (by rw [h]; simp)
    exact Polynomial.le_natDegree_of_ne_zero hcoeff_ne

private theorem eq_map_C_of_swap_natDegree_eq_zero {R : Type*} [CommSemiring R]
    {P : R[X][X]} (h : (Polynomial.Bivariate.swap P).natDegree = 0) :
    ∃ r : R[X], P = r.map Polynomial.C := by
  have hC : Polynomial.Bivariate.swap P =
      Polynomial.C ((Polynomial.Bivariate.swap P).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero h
  refine ⟨(Polynomial.Bivariate.swap P).coeff 0, ?_⟩
  have h1 := congrArg Polynomial.Bivariate.swap hC
  rw [Polynomial.Bivariate.swap_swap_apply, Polynomial.Bivariate.swap_C] at h1
  exact h1

private theorem natDegree_sub_C_of_pos {R : Type*} [CommRing R] {p : R[X]}
    (hp : 0 < p.natDegree) (c : R) : (p - Polynomial.C c).natDegree = p.natDegree := by
  have hne : p ≠ 0 := fun h ↦ by simp [h] at hp
  have hlt : (Polynomial.C c).degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hne]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp)
  have hdeg : (p - Polynomial.C c).degree = p.degree := by
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.degree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_eq_natDegree hne]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hp))
  exact Polynomial.natDegree_eq_of_degree_eq hdeg

private theorem natDegree_swap_map_C_sub_C {κ : Type*} [Field κ] {w : κ[X]}
    (hw : 0 < w.natDegree) :
    (Polynomial.Bivariate.swap (w.map Polynomial.C - Polynomial.C w)).natDegree = w.natDegree := by
  rw [map_sub, Polynomial.Bivariate.swap_map_C, Polynomial.Bivariate.swap_C]
  have hdeg_map : (w.map (Polynomial.C : κ →+* κ[X])).natDegree = w.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective w
  have heq : (Polynomial.C w - w.map Polynomial.C : κ[X][X]) =
      -(w.map Polynomial.C - Polynomial.C w) := by ring
  rw [heq, Polynomial.natDegree_neg, natDegree_sub_C_of_pos (hdeg_map.symm ▸ hw), hdeg_map]

private theorem monic_of_map_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) {p : R[X]} (hp : (p.map f).Monic) : p.Monic := by
  rw [Polynomial.Monic] at hp ⊢
  rw [Polynomial.leadingCoeff_map_of_injective hf] at hp
  exact hf (hp.trans (map_one f).symm)

private theorem exists_eval_ne_of_natDegree_pos {κ : Type*} [Field κ] [CharZero κ]
    {w : κ[X]} (hw : 0 < w.natDegree) :
    ∃ c₁ c₂ : κ, w.eval c₁ ≠ w.eval c₂ := by
  let q : κ[X] := w - Polynomial.C (w.eval 0)
  have hq_deg : q.natDegree = w.natDegree := natDegree_sub_C_of_pos hw (w.eval 0)
  have hq0 : q ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hq_deg; omega
  have hfin : {n : ℕ | q.eval (n : κ) = 0}.Finite := by
    have hsub : {n : ℕ | q.eval (n : κ) = 0} ⊆ (Nat.cast : ℕ → κ) ⁻¹' {c : κ | c ∈ q.roots} :=
      fun n hn ↦ (Polynomial.mem_roots hq0).mpr hn
    exact ((Multiset.finite_toSet q.roots).preimage Nat.cast_injective.injOn).subset hsub
  obtain ⟨n, hn⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  refine ⟨0, (n : κ), fun heq ↦ hn.2 ?_⟩
  simp [q, heq]

private theorem comp_ne_zero_of_natDegree_pos {κ : Type*} [Field κ] {p w : κ[X]}
    (hp : p ≠ 0) (hw : 0 < w.natDegree) : p.comp w ≠ 0 := by
  intro h0
  have hcomp := Polynomial.natDegree_comp (p := p) (q := w)
  rw [h0, Polynomial.natDegree_zero] at hcomp
  have hpdeg0 : p.natDegree = 0 := by
    rcases mul_eq_zero.mp hcomp.symm with h1 | h2
    · exact h1
    · omega
  have hpC := Polynomial.eq_C_of_natDegree_eq_zero hpdeg0
  rw [hpC, Polynomial.C_comp] at h0
  exact hp (hpC.trans h0)

private theorem adjoin_singleton_eq_range_comp {κ : Type*} [Field κ] (w : κ[X]) :
    ∀ p : κ[X], p ∈ Algebra.adjoin κ ({w} : Set κ[X]) ↔ ∃ A : κ[X], A.comp w = p := by
  intro p
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact ⟨Polynomial.X, Polynomial.X_comp⟩
    | algebraMap r =>
      exact ⟨Polynomial.C r, Polynomial.C_comp⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, rfl⟩ := hx
      obtain ⟨B, rfl⟩ := hy
      exact ⟨A + B, Polynomial.add_comp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨A, rfl⟩ := hx
      obtain ⟨B, rfl⟩ := hy
      exact ⟨A * B, Polynomial.mul_comp A B w⟩
  · rintro ⟨A, rfl⟩
    induction A using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.add_comp]
      exact Subalgebra.add_mem _ ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) n)

private theorem aeval_ratFunc_X_map_algebraMap {κ : Type*} [Field κ]
    (K₀ : IntermediateField κ (RatFunc κ)) (p : κ[X]) :
    Polynomial.aeval (algebraMap κ[X] (RatFunc κ) Polynomial.X) (p.map (algebraMap κ K₀)) =
      algebraMap κ[X] (RatFunc κ) p := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [Polynomial.map_add, map_add, map_add, ha, hb]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow]
    rfl

private theorem exists_monic_lift_minpoly_ratFunc {κ : Type*} [Field κ]
    (K₀ : IntermediateField κ (RatFunc κ)) {f : κ[X]} (hf_deg : 0 < f.natDegree)
    (hf_mem : algebraMap κ[X] (RatFunc κ) f ∈ K₀) :
    let u : RatFunc κ := algebraMap κ[X] (RatFunc κ) Polynomial.X
    IsIntegral K₀ u ∧
    ∃ P₀ : κ[X][X], P₀.Monic ∧
      P₀.map (algebraMap κ[X] (RatFunc κ)) = (minpoly K₀ u).map K₀.val.toRingHom := by
  intro u
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf_deg
  set lc : κ := f.leadingCoeff
  have hlc0 : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf0
  let f₁ : κ[X] := Polynomial.C lc⁻¹ * f
  have hf₁_monic : f₁.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc0]
  have hf₁_deg : f₁.natDegree = f.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc0)]
  have hf₁_mem : algebraMap κ[X] (RatFunc κ) f₁ ∈ K₀ := by
    change algebraMap κ[X] (RatFunc κ) (Polynomial.C lc⁻¹ * f) ∈ K₀
    rw [map_mul]
    exact K₀.mul_mem (K₀.algebraMap_mem lc⁻¹) hf_mem
  let F_base : κ[X][X] := f₁.map Polynomial.C - Polynomial.C f₁
  have hF_base_monic : F_base.Monic := by
    have hlt : (Polynomial.C f₁ : κ[X][X]).degree < (f₁.map Polynomial.C).degree := by
      have hne : f₁.map (Polynomial.C : κ →+* κ[X]) ≠ 0 :=
        (hf₁_monic.map Polynomial.C).ne_zero
      rw [Polynomial.degree_eq_natDegree hne,
        Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hf₁_deg]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hf_deg)
    exact (hf₁_monic.map Polynomial.C).sub_of_left hlt
  let F_K0 : K₀[X] := f₁.map (algebraMap κ K₀) -
    Polynomial.C ⟨algebraMap κ[X] (RatFunc κ) f₁, hf₁_mem⟩
  have hF_K0_map : F_K0.map K₀.val.toRingHom = F_base.map (algebraMap κ[X] (RatFunc κ)) := by
    simp only [F_K0, F_base, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    congr 1
  have hF_K0_monic : F_K0.Monic := by
    have h1 : (F_K0.map K₀.val.toRingHom).Monic := by
      rw [hF_K0_map]
      exact hF_base_monic.map (algebraMap κ[X] (RatFunc κ))
    exact monic_of_map_injective K₀.val.injective h1
  have hF_K0_eval : Polynomial.aeval u F_K0 = 0 := by
    have h1 := aeval_ratFunc_X_map_algebraMap K₀ f₁
    simp only [F_K0, map_sub, Polynomial.aeval_C]
    change Polynomial.aeval u (f₁.map (algebraMap κ K₀)) - algebraMap κ[X] (RatFunc κ) f₁ = 0
    rw [h1, sub_self]
  have hint : IsIntegral K₀ u := ⟨F_K0, hF_K0_monic, hF_K0_eval⟩
  have hdvd_K0 : minpoly K₀ u ∣ F_K0 := minpoly.dvd K₀ u hF_K0_eval
  have hdvd_RF : (minpoly K₀ u).map K₀.val.toRingHom ∣
      F_base.map (algebraMap κ[X] (RatFunc κ)) := by
    rw [← hF_K0_map]
    exact Polynomial.map_dvd K₀.val.toRingHom hdvd_K0
  have hP_monic : ((minpoly K₀ u).map K₀.val.toRingHom).Monic :=
    (minpoly.monic hint).map K₀.val.toRingHom
  obtain ⟨P₀, hP₀⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc κ) hF_base_monic hdvd_RF
  rw [hP_monic.leadingCoeff, map_one, mul_one] at hP₀
  have hP₀_monic : P₀.Monic :=
    monic_of_map_injective (IsFractionRing.injective κ[X] (RatFunc κ)) (hP₀.symm ▸ hP_monic)
  exact ⟨hint, P₀, hP₀_monic, hP₀⟩

private theorem mem_adjoin_singleton_ratFunc_iff {κ : Type*} [Field κ] (w : κ[X])
    (z : RatFunc κ) :
    z ∈ IntermediateField.adjoin κ ({algebraMap κ[X] (RatFunc κ) w} : Set (RatFunc κ)) →
    ∃ A B : κ[X], B ≠ 0 ∧
      z = algebraMap κ[X] (RatFunc κ) (A.comp w) / algebraMap κ[X] (RatFunc κ) (B.comp w) := by
  let S : Subfield (RatFunc κ) :=
    { carrier := {x | ∃ A B : κ[X], B.comp w ≠ 0 ∧
        x = algebraMap κ[X] (RatFunc κ) (A.comp w) / algebraMap κ[X] (RatFunc κ) (B.comp w)}
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        refine ⟨A₁ * B₂ + A₂ * B₁, B₁ * B₂, ?_, ?_⟩
        · rw [Polynomial.mul_comp]; exact mul_ne_zero hB₁ hB₂
        · have h1 : algebraMap κ[X] (RatFunc κ) (B₁.comp w) ≠ 0 :=
            fun h ↦ hB₁ (IsFractionRing.injective κ[X] (RatFunc κ) (h.trans (map_zero _).symm))
          have h2 : algebraMap κ[X] (RatFunc κ) (B₂.comp w) ≠ 0 :=
            fun h ↦ hB₂ (IsFractionRing.injective κ[X] (RatFunc κ) (h.trans (map_zero _).symm))
          rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
            map_add, map_mul, map_mul, map_mul]
          field_simp [h1, h2]
      neg_mem' := by
        rintro x ⟨A, B, hB, rfl⟩
        refine ⟨-A, B, hB, ?_⟩
        rw [Polynomial.neg_comp, map_neg, neg_div]
      mul_mem' := by
        rintro x y ⟨A₁, B₁, hB₁, rfl⟩ ⟨A₂, B₂, hB₂, rfl⟩
        refine ⟨A₁ * A₂, B₁ * B₂, ?_, ?_⟩
        · rw [Polynomial.mul_comp]; exact mul_ne_zero hB₁ hB₂
        · rw [Polynomial.mul_comp, Polynomial.mul_comp, map_mul, map_mul, div_mul_div_comm]
      inv_mem' := by
        rintro x ⟨A, B, hB, rfl⟩
        by_cases hA : A.comp w = 0
        · refine ⟨0, 1, by simp, ?_⟩
          simp [hA]
        · refine ⟨B, A, hA, ?_⟩
          rw [inv_div] }
  let L : IntermediateField κ (RatFunc κ) :=
    { S with
      algebraMap_mem' := fun r ↦ ⟨Polynomial.C r, 1, by simp, by
        simp [Polynomial.C_comp, Polynomial.one_comp]; rfl⟩ }
  have hle : IntermediateField.adjoin κ
      ({algebraMap κ[X] (RatFunc κ) w} : Set (RatFunc κ)) ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, by simp, by simp [Polynomial.X_comp, Polynomial.one_comp]⟩
  intro hz
  obtain ⟨A, B, hB, rfl⟩ := hle hz
  refine ⟨A, B, fun hB0 ↦ hB (by rw [hB0, Polynomial.zero_comp]), rfl⟩

/-- **Polynomial Lüroth Theorem**: over a characteristic-zero field `κ`, if an intermediate field
`K₀` of `RatFunc κ / κ` contains a non-constant polynomial `f : κ[X]`, then there exists a
non-constant polynomial `w : κ[X]` such that `algebraMap w ∈ K₀` and
`κ[X] ∩ K₀ = κ[w]`. -/
public theorem exists_poly_generator_of_intermediateField_ratFunc {κ : Type*} [Field κ] [CharZero κ]
    (K₀ : IntermediateField κ (RatFunc κ)) {f : κ[X]} (hf_deg : 0 < f.natDegree)
    (hf_mem : algebraMap κ[X] (RatFunc κ) f ∈ K₀) :
    ∃ w : κ[X], 0 < w.natDegree ∧ algebraMap κ[X] (RatFunc κ) w ∈ K₀ ∧
      ∀ p : κ[X], algebraMap κ[X] (RatFunc κ) p ∈ K₀ ↔ p ∈ Algebra.adjoin κ ({w} : Set κ[X]) := by
  classical
  let u : RatFunc κ := algebraMap κ[X] (RatFunc κ) Polynomial.X
  obtain ⟨hint, P₀, hP₀_monic, hP₀_map⟩ := exists_monic_lift_minpoly_ratFunc K₀ hf_deg hf_mem
  let S : ℕ → Prop := fun d ↦ 0 < d ∧ ∃ a : κ[X], a.natDegree = d ∧
    algebraMap κ[X] (RatFunc κ) a ∈ K₀
  have hS_ne : ∃ d, S d := ⟨f.natDegree, hf_deg, f, rfl, hf_mem⟩
  let d_w : ℕ := Nat.find hS_ne
  obtain ⟨hdw_pos, w, hw_deg, hw_mem⟩ := Nat.find_spec hS_ne
  have hdw_min : ∀ a : κ[X], 0 < a.natDegree → algebraMap κ[X] (RatFunc κ) a ∈ K₀ →
      d_w ≤ a.natDegree := fun a ha_pos ha_mem ↦
    Nat.find_min' hS_ne ⟨ha_pos, a, rfl, ha_mem⟩
  have hP₀_coeff_mem : ∀ i : ℕ, algebraMap κ[X] (RatFunc κ) (P₀.coeff i) ∈ K₀ := by
    intro i
    have hci := congrArg (fun q : (RatFunc κ)[X] ↦ q.coeff i) hP₀_map
    simp only [Polynomial.coeff_map] at hci
    rw [hci]
    exact ((minpoly K₀ u).coeff i).property
  have hP₀_not_const : ∃ j : ℕ, 0 < (P₀.coeff j).natDegree := by
    by_contra h
    push Not at h
    let q : κ[X] := ∑ i ∈ Finset.range (P₀.natDegree + 1),
      Polynomial.monomial i ((P₀.coeff i).coeff 0)
    have hP₀_eq : P₀ = q.map Polynomial.C := by
      refine AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_
      change P₀.coeff i = (q.map Polynomial.C).coeff i
      rw [Polynomial.coeff_map]
      have hq_coeff : q.coeff i = ∑ k ∈ Finset.range (P₀.natDegree + 1),
          (Polynomial.monomial k ((P₀.coeff k).coeff 0)).coeff i := by
        simp [q]
      rw [hq_coeff]
      by_cases hi : i < P₀.natDegree + 1
      · simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, hi,
          ↓reduceIte]
        exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h i))
      · have hle : P₀.natDegree < i := by omega
        have h0 : P₀.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hle
        simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range, hi,
          ↓reduceIte, map_zero, h0]
    have hq_monic : q.Monic := by
      rw [hP₀_eq] at hP₀_monic
      exact monic_of_map_injective Polynomial.C_injective hP₀_monic
    have hq_zero : algebraMap κ[X] (RatFunc κ) q = 0 := by
      have hev : Polynomial.aeval u (minpoly K₀ u) = 0 := minpoly.aeval K₀ u
      have hev' : Polynomial.eval u ((minpoly K₀ u).map K₀.val.toRingHom) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hev
        exact hev
      rw [← hP₀_map, hP₀_eq, Polynomial.map_map] at hev'
      have hev'' : Polynomial.aeval u (q.map (algebraMap κ K₀)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
        have hhom : (algebraMap K₀ (RatFunc κ)).comp (algebraMap κ K₀) =
            (algebraMap κ[X] (RatFunc κ)).comp Polynomial.C := RingHom.ext fun _ ↦ rfl
        rw [hhom]
        exact hev'
      rwa [aeval_ratFunc_X_map_algebraMap] at hev''
    exact hq_monic.ne_zero
      (IsFractionRing.injective κ[X] (RatFunc κ) (hq_zero.trans (map_zero _).symm))
  obtain ⟨j₀, hj₀_pos⟩ := hP₀_not_const
  have hP₀_swap_ge : d_w ≤ (Polynomial.Bivariate.swap P₀).natDegree :=
    le_trans (hdw_min _ hj₀_pos (hP₀_coeff_mem j₀)) (coeff_natDegree_le_swap_natDegree P₀ j₀)
  let W_base : κ[X][X] := w.map Polynomial.C - Polynomial.C w
  let W_K0 : K₀[X] := w.map (algebraMap κ K₀) -
    Polynomial.C ⟨algebraMap κ[X] (RatFunc κ) w, hw_mem⟩
  have hW_K0_eval : Polynomial.aeval u W_K0 = 0 := by
    have h1 := aeval_ratFunc_X_map_algebraMap K₀ w
    simp only [W_K0, map_sub, Polynomial.aeval_C]
    change Polynomial.aeval u (w.map (algebraMap κ K₀)) - algebraMap κ[X] (RatFunc κ) w = 0
    rw [h1, sub_self]
  have hdvd_W_RF : P₀.map (algebraMap κ[X] (RatFunc κ)) ∣
      W_base.map (algebraMap κ[X] (RatFunc κ)) := by
    rw [hP₀_map]
    have hW_map : W_K0.map K₀.val.toRingHom = W_base.map (algebraMap κ[X] (RatFunc κ)) := by
      simp only [W_K0, W_base, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
      congr 1
    rw [← hW_map]
    exact Polynomial.map_dvd K₀.val.toRingHom (minpoly.dvd K₀ u hW_K0_eval)
  have hrem_zero : W_base %ₘ P₀ = 0 := by
    have hinj : Function.Injective (algebraMap κ[X] (RatFunc κ)) :=
      IsFractionRing.injective κ[X] (RatFunc κ)
    apply Polynomial.map_injective (algebraMap κ[X] (RatFunc κ)) hinj
    rw [Polynomial.map_modByMonic _ hP₀_monic, Polynomial.map_zero]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd (hP₀_monic.map _)).mpr hdvd_W_RF
  have hW_eq : W_base = P₀ * (W_base /ₘ P₀) := by
    have hdiv := Polynomial.modByMonic_add_div W_base P₀
    rw [hrem_zero, zero_add] at hdiv
    exact hdiv.symm
  set R₀ : κ[X][X] := W_base /ₘ P₀
  have hW_swap_deg : (Polynomial.Bivariate.swap W_base).natDegree = d_w := by
    rw [show d_w = w.natDegree from hw_deg.symm]
    exact natDegree_swap_map_C_sub_C (hw_deg.symm ▸ hdw_pos)
  have hW_ne : W_base ≠ 0 := by
    intro h0
    rw [h0, map_zero, Polynomial.natDegree_zero] at hW_swap_deg
    omega
  have hR₀_ne : R₀ ≠ 0 := fun h0 ↦ hW_ne (by rw [hW_eq, h0, mul_zero])
  have hP₀_swap_ne : Polynomial.Bivariate.swap P₀ ≠ 0 :=
    fun h0 ↦ hP₀_monic.ne_zero (Polynomial.Bivariate.swap.injective (h0.trans (map_zero _).symm))
  have hR₀_swap_ne : Polynomial.Bivariate.swap R₀ ≠ 0 :=
    fun h0 ↦ hR₀_ne (Polynomial.Bivariate.swap.injective (h0.trans (map_zero _).symm))
  have hdeg_add : d_w = (Polynomial.Bivariate.swap P₀).natDegree +
      (Polynomial.Bivariate.swap R₀).natDegree := by
    rw [← hW_swap_deg, hW_eq, map_mul, Polynomial.natDegree_mul hP₀_swap_ne hR₀_swap_ne]
  have hR₀_swap_zero : (Polynomial.Bivariate.swap R₀).natDegree = 0 := by omega
  obtain ⟨r, hr_eq⟩ := eq_map_C_of_swap_natDegree_eq_zero hR₀_swap_zero
  obtain ⟨c₁, c₂, hne_eval⟩ := exists_eval_ne_of_natDegree_pos (hw_deg.symm ▸ hdw_pos)
  have hdvd_eval : ∀ c : κ, r ∣ w - Polynomial.C (w.eval c) := by
    intro c
    have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom c)) hW_eq
    have hmap_W : W_base.map (Polynomial.evalRingHom c) = w - Polynomial.C (w.eval c) := by
      simp only [W_base, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
      congr 1
      have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id κ := by
        ext x; simp
      rw [hcomp, Polynomial.map_id]
    have hmap_R : R₀.map (Polynomial.evalRingHom c) = r := by
      rw [hr_eq, Polynomial.map_map]
      have hcomp : (Polynomial.evalRingHom c).comp Polynomial.C = RingHom.id κ := by
        ext x; simp
      rw [hcomp, Polynomial.map_id]
    rw [hmap_W, Polynomial.map_mul, hmap_R] at hmap
    exact ⟨P₀.map (Polynomial.evalRingHom c), by rw [hmap, mul_comm]⟩
  have hr_dvd_const : r ∣ Polynomial.C (w.eval c₂ - w.eval c₁) := by
    have hsub : (w - Polynomial.C (w.eval c₁)) - (w - Polynomial.C (w.eval c₂)) =
        Polynomial.C (w.eval c₂ - w.eval c₁) := by
      rw [map_sub]; ring
    rw [← hsub]
    exact dvd_sub (hdvd_eval c₁) (hdvd_eval c₂)
  have hr_deg0 : r.natDegree = 0 := by
    have hc_ne : Polynomial.C (w.eval c₂ - w.eval c₁) ≠ 0 := by
      rw [ne_eq, Polynomial.C_eq_zero]
      exact sub_ne_zero.mpr hne_eval.symm
    have hle := Polynomial.natDegree_le_of_dvd hr_dvd_const hc_ne
    rw [Polynomial.natDegree_C] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hP₀_deg_eq : P₀.natDegree = d_w := by
    have hR₀_deg0 : R₀.natDegree = 0 := by
      rw [hr_eq, Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hr_deg0]
    have hW_deg : W_base.natDegree = d_w := by
      have hdeg_map : (w.map (Polynomial.C : κ →+* κ[X])).natDegree = d_w := by
        rw [Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective, hw_deg]
      rw [natDegree_sub_C_of_pos (hdeg_map.symm ▸ hdw_pos), hdeg_map]
    have hmul_deg := Polynomial.natDegree_mul hP₀_monic.ne_zero hR₀_ne
    rw [← hW_eq, hW_deg, hR₀_deg0, add_zero] at hmul_deg
    exact hmul_deg.symm
  -- Deduce `K₀ = κ(w)` by reducing `z ∈ K₀ ⊆ Kw[X]` modulo a monic polynomial `W₁ ∈ Kw[X]`.
  let Kw : IntermediateField κ (RatFunc κ) :=
    IntermediateField.adjoin κ ({algebraMap κ[X] (RatFunc κ) w} : Set (RatFunc κ))
  have hKw_le : Kw ≤ K₀ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ rfl; exact hw_mem)
  have hmin_deg_K0 : (minpoly K₀ u).natDegree = d_w := by
    have := congrArg Polynomial.natDegree hP₀_map
    rw [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective κ[X] (RatFunc κ)),
      Polynomial.natDegree_map_eq_of_injective K₀.val.injective, hP₀_deg_eq] at this
    exact this.symm
  have hK0_eq_Kw : K₀ = Kw := by
    apply le_antisymm _ hKw_le
    have hw_mem_Kw : algebraMap κ[X] (RatFunc κ) w ∈ Kw :=
      IntermediateField.subset_adjoin κ _ rfl
    have hw0 : w ≠ 0 := fun h ↦ by rw [h, Polynomial.natDegree_zero] at hw_deg; omega
    set lc_w : κ := w.leadingCoeff
    have hlcw0 : lc_w ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hw0
    let w₁ : κ[X] := Polynomial.C lc_w⁻¹ * w
    have hw₁_monic : w₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlcw0]
    have hw₁_deg : w₁.natDegree = d_w := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero hlcw0), hw_deg]
    have hw₁_mem : algebraMap κ[X] (RatFunc κ) w₁ ∈ Kw := by
      change algebraMap κ[X] (RatFunc κ) (Polynomial.C lc_w⁻¹ * w) ∈ Kw
      rw [map_mul]
      exact Kw.mul_mem (Kw.algebraMap_mem lc_w⁻¹) hw_mem_Kw
    let W₁ : Kw[X] := w₁.map (algebraMap κ Kw) -
      Polynomial.C ⟨algebraMap κ[X] (RatFunc κ) w₁, hw₁_mem⟩
    have hmap_deg : (w₁.map (algebraMap κ Kw)).natDegree = d_w := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap κ Kw).injective, hw₁_deg]
    have hW₁_monic : W₁.Monic := by
      have hlt : (Polynomial.C (⟨algebraMap κ[X] (RatFunc κ) w₁, hw₁_mem⟩ : Kw)).degree <
          (w₁.map (algebraMap κ Kw)).degree := by
        rw [Polynomial.degree_eq_natDegree (hw₁_monic.map _).ne_zero, hmap_deg]
        exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hdw_pos)
      exact (hw₁_monic.map _).sub_of_left hlt
    have hW₁_deg : W₁.natDegree = d_w := by
      rw [natDegree_sub_C_of_pos (hmap_deg.symm ▸ hdw_pos), hmap_deg]
    have hW₁_eval : Polynomial.aeval u W₁ = 0 := by
      have h1 := aeval_ratFunc_X_map_algebraMap Kw w₁
      simp only [W₁, map_sub, Polynomial.aeval_C]
      change Polynomial.aeval u (w₁.map (algebraMap κ Kw)) - algebraMap κ[X] (RatFunc κ) w₁ = 0
      rw [h1, sub_self]
    have hint_Kw : IsIntegral Kw u := ⟨W₁, hW₁_monic, hW₁_eval⟩
    have htop_Kw : Algebra.adjoin Kw ({u} : Set (RatFunc κ)) = ⊤ := by
      have hfield := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        hint_Kw.isAlgebraic
      rw [eq_top_iff]
      intro z _
      rw [← hfield]
      obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := κ[X]) z
      have hpoly_mem : ∀ q : κ[X], algebraMap κ[X] (RatFunc κ) q ∈
          IntermediateField.adjoin Kw ({u} : Set (RatFunc κ)) := by
        intro q
        induction q using Polynomial.induction_on' with
        | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
        | monomial n c =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          exact mul_mem (IntermediateField.algebraMap_mem _ (algebraMap κ Kw c))
            (pow_mem (IntermediateField.subset_adjoin Kw _ rfl) n)
      change algebraMap κ[X] (RatFunc κ) a / algebraMap κ[X] (RatFunc κ) b ∈
        IntermediateField.adjoin Kw ({u} : Set (RatFunc κ))
      exact div_mem (hpoly_mem a) (hpoly_mem b)
    intro z hz
    have hz_adj : z ∈ Algebra.adjoin Kw ({u} : Set (RatFunc κ)) := by
      rw [htop_Kw]; trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_adj
    obtain ⟨q, hq⟩ := hz_adj
    set rem : Kw[X] := q %ₘ W₁
    have hrem_eval : Polynomial.aeval u rem = z := by
      have hdiv := Polynomial.modByMonic_add_div q W₁
      have hev := congrArg (Polynomial.aeval u) hdiv
      rw [map_add, map_mul, hW₁_eval, zero_mul, add_zero] at hev
      exact hev.trans hq
    have hrem_deg : rem.degree < (d_w : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt q hW₁_monic
      rwa [Polynomial.degree_eq_natDegree hW₁_monic.ne_zero, hW₁_deg] at hlt
    let incl : Kw →+* K₀ := (IntermediateField.inclusion hKw_le).toRingHom
    let Q : K₀[X] := rem.map incl - Polynomial.C ⟨z, hz⟩
    have hQ_eval : Polynomial.aeval u Q = 0 := by
      have hmap_eval : Polynomial.aeval u (rem.map incl) = Polynomial.aeval u rem := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
        rfl
      simp only [Q, map_sub, Polynomial.aeval_C, hmap_eval, hrem_eval]
      exact sub_self _
    have hQ_deg : Q.degree < (minpoly K₀ u).degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint), hmin_deg_K0]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt Polynomial.degree_map_le hrem_deg
      · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hdw_pos)
    have hQ_zero : Q = 0 := by
      by_contra hQ0
      have hdvd := minpoly.dvd K₀ u hQ_eval
      have hle := Polynomial.degree_le_of_dvd hdvd hQ0
      exact not_lt_of_ge hle hQ_deg
    have hc0 := congrArg (fun p : K₀[X] ↦ (p.coeff 0 : RatFunc κ)) hQ_zero
    simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero, ZeroMemClass.coe_zero, AddSubgroupClass.coe_sub] at hc0
    have hz_eq : z = (rem.coeff 0 : RatFunc κ) := (sub_eq_zero.mp hc0).symm
    rw [hz_eq]
    exact (rem.coeff 0).property
  -- Deduce `κ[X] ∩ K₀ = κ[w]` via coprimality preservation under `comp · w`.
  refine ⟨w, hw_deg.symm ▸ hdw_pos, hw_mem, fun p ↦ ?_⟩
  constructor
  · intro hp
    rw [hK0_eq_Kw] at hp
    obtain ⟨A, B, hB0, hdiv⟩ := mem_adjoin_singleton_ratFunc_iff w _ hp
    set g_gcd : κ[X] := EuclideanDomain.gcd A B
    have hg0 : g_gcd ≠ 0 := fun h ↦ hB0 (by
      have := EuclideanDomain.gcd_dvd_right A B
      rw [show EuclideanDomain.gcd A B = 0 from h, zero_dvd_iff] at this
      exact this)
    set A' : κ[X] := A / g_gcd
    set B' : κ[X] := B / g_gcd
    have hA_eq : A = g_gcd * A' := (EuclideanDomain.mul_div_cancel' hg0
      (EuclideanDomain.gcd_dvd_left A B)).symm
    have hB_eq : B = g_gcd * B' := (EuclideanDomain.mul_div_cancel' hg0
      (EuclideanDomain.gcd_dvd_right A B)).symm
    have hB'0 : B' ≠ 0 := fun h ↦ hB0 (by rw [hB_eq, h, mul_zero])
    have hcop : ∃ U V : κ[X], U * A' + V * B' = 1 := by
      refine ⟨EuclideanDomain.gcdA A B, EuclideanDomain.gcdB A B, ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab A B
      have hmul : g_gcd * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B') =
          g_gcd * 1 := by
        calc g_gcd * (EuclideanDomain.gcdA A B * A' + EuclideanDomain.gcdB A B * B')
            = (g_gcd * A') * EuclideanDomain.gcdA A B +
                (g_gcd * B') * EuclideanDomain.gcdB A B := by ring
          _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B := by
              rw [← hA_eq, ← hB_eq]
          _ = g_gcd := hbez.symm
          _ = g_gcd * 1 := (mul_one g_gcd).symm
      exact mul_left_cancel₀ hg0 hmul
    have hB'w_ne : B'.comp w ≠ 0 := comp_ne_zero_of_natDegree_pos hB'0 (hw_deg.symm ▸ hdw_pos)
    have hgw_ne : g_gcd.comp w ≠ 0 := comp_ne_zero_of_natDegree_pos hg0 (hw_deg.symm ▸ hdw_pos)
    have hmul_eq : p * B'.comp w = A'.comp w := by
      have hBw_ne : B.comp w ≠ 0 := by
        rw [hB_eq, Polynomial.mul_comp]
        exact mul_ne_zero hgw_ne hB'w_ne
      have hBw_RF : algebraMap κ[X] (RatFunc κ) (B.comp w) ≠ 0 :=
        fun h ↦ hBw_ne (IsFractionRing.injective κ[X] (RatFunc κ) (h.trans (map_zero _).symm))
      have h1 : algebraMap κ[X] (RatFunc κ) (p * B.comp w) =
          algebraMap κ[X] (RatFunc κ) (A.comp w) := by
        rw [map_mul, hdiv, div_mul_cancel₀ _ hBw_RF]
      have h2 : p * B.comp w = A.comp w := IsFractionRing.injective κ[X] (RatFunc κ) h1
      rw [hA_eq, hB_eq, Polynomial.mul_comp, Polynomial.mul_comp] at h2
      exact mul_left_cancel₀ hgw_ne (by linear_combination h2)
    obtain ⟨U, V, hUV⟩ := hcop
    have hUVw : U.comp w * A'.comp w + V.comp w * B'.comp w = 1 := by
      have := congrArg (fun q : κ[X] ↦ q.comp w) hUV
      simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.one_comp] using this
    have hB'w_unit : IsUnit (B'.comp w) := by
      refine isUnit_iff_exists_inv.mpr ⟨U.comp w * p + V.comp w, ?_⟩
      calc B'.comp w * (U.comp w * p + V.comp w)
          = U.comp w * (p * B'.comp w) + V.comp w * B'.comp w := by ring
        _ = U.comp w * A'.comp w + V.comp w * B'.comp w := by rw [hmul_eq]
        _ = 1 := hUVw
    have hB'deg0 : B'.natDegree = 0 := by
      have h0 : (B'.comp w).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hB'w_unit
      rw [Polynomial.natDegree_comp, hw_deg] at h0
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact h1
      · omega
    set b₀ : κ := B'.coeff 0
    have hB'C : B' = Polynomial.C b₀ := Polynomial.eq_C_of_natDegree_eq_zero hB'deg0
    have hb0 : b₀ ≠ 0 := fun h ↦ hB'0 (by rw [hB'C, h, map_zero])
    rw [adjoin_singleton_eq_range_comp]
    refine ⟨Polynomial.C b₀⁻¹ * A', ?_⟩
    rw [Polynomial.mul_comp, Polynomial.C_comp, ← hmul_eq, hB'C, Polynomial.C_comp]
    calc Polynomial.C b₀⁻¹ * (p * Polynomial.C b₀)
        = (Polynomial.C b₀⁻¹ * Polynomial.C b₀) * p := by ring
      _ = Polynomial.C (b₀⁻¹ * b₀) * p := by rw [← map_mul]
      _ = p := by rw [inv_mul_cancel₀ hb0, map_one, one_mul]
  · intro hp
    rw [adjoin_singleton_eq_range_comp] at hp
    obtain ⟨A, rfl⟩ := hp
    induction A using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.add_comp, map_add]; exact K₀.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, map_mul, map_pow]
      exact K₀.mul_mem (K₀.algebraMap_mem a) (K₀.pow_mem hw_mem n)

/-- **Lüroth + Abhyankar–Moh–Suzuki obstruction**: over a characteristic-zero field `κ`, if
non-constant polynomials `f, g : κ[X]` have incomparable degrees (`deg f ∤ deg g` and
`deg g ∤ deg f`), then there exists `w : κ[X]` lying in `κ(f, g) ⊆ RatFunc κ` that does not belong
to the subalgebra `κ[f, g]`. -/
public theorem exists_poly_in_ratFuncAdjoin_not_in_adjoin {κ : Type*} [Field κ] [CharZero κ]
    {f g : κ[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hnd1 : ¬ f.natDegree ∣ g.natDegree) (hnd2 : ¬ g.natDegree ∣ f.natDegree) :
    ∃ w : κ[X],
      algebraMap κ[X] (RatFunc κ) w ∈
        IntermediateField.adjoin κ
          ({algebraMap κ[X] (RatFunc κ) f, algebraMap κ[X] (RatFunc κ) g} : Set (RatFunc κ)) ∧
      w ∉ Algebra.adjoin κ ({f, g} : Set κ[X]) := by
  let K₀ : IntermediateField κ (RatFunc κ) :=
    IntermediateField.adjoin κ
      ({algebraMap κ[X] (RatFunc κ) f, algebraMap κ[X] (RatFunc κ) g} : Set (RatFunc κ))
  have hf_mem : algebraMap κ[X] (RatFunc κ) f ∈ K₀ :=
    IntermediateField.subset_adjoin κ _ (Set.mem_insert _ _)
  have hg_mem : algebraMap κ[X] (RatFunc κ) g ∈ K₀ :=
    IntermediateField.subset_adjoin κ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨w, hw_deg, hw_mem, hw_iff⟩ :=
    exists_poly_generator_of_intermediateField_ratFunc K₀ hf hf_mem
  refine ⟨w, hw_mem, fun hw_in ↦ ?_⟩
  obtain ⟨F, hF⟩ := (adjoin_singleton_eq_range_comp w f).mp ((hw_iff f).mp hf_mem)
  obtain ⟨G, hG⟩ := (adjoin_singleton_eq_range_comp w g).mp ((hw_iff g).mp hg_mem)
  have hF_deg : F.natDegree * w.natDegree = f.natDegree := by
    rw [← Polynomial.natDegree_comp, hF]
  have hG_deg : G.natDegree * w.natDegree = g.natDegree := by
    rw [← Polynomial.natDegree_comp, hG]
  have hF_pos : 0 < F.natDegree := by
    by_contra h0
    have hF0 : F.natDegree = 0 := by omega
    rw [hF0, zero_mul] at hF_deg
    omega
  have hG_pos : 0 < G.natDegree := by
    by_contra h0
    have hG0 : G.natDegree = 0 := by omega
    rw [hG0, zero_mul] at hG_deg
    omega
  have hcomp_inj : Function.Injective (fun p : κ[X] ↦ p.comp w) := by
    intro p₁ p₂ heq
    dsimp only at heq
    by_contra hne
    have hsub : (p₁ - p₂).comp w = 0 := by rw [Polynomial.sub_comp, heq, sub_self]
    exact comp_ne_zero_of_natDegree_pos (sub_ne_zero.mpr hne) hw_deg hsub
  have hmem_FG : ∀ q ∈ Algebra.adjoin κ ({f, g} : Set κ[X]),
      ∃ P ∈ Algebra.adjoin κ ({F, G} : Set κ[X]), P.comp w = q := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨F, Algebra.subset_adjoin (Set.mem_insert _ _), hF⟩
      · exact ⟨G, Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _)), hG⟩
    | algebraMap r =>
      exact ⟨Polynomial.C r, Subalgebra.algebraMap_mem _ r, Polynomial.C_comp⟩
    | add x y _ _ hx hy =>
      obtain ⟨P₁, hP₁, rfl⟩ := hx
      obtain ⟨P₂, hP₂, rfl⟩ := hy
      exact ⟨P₁ + P₂, Subalgebra.add_mem _ hP₁ hP₂, Polynomial.add_comp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨P₁, hP₁, rfl⟩ := hx
      obtain ⟨P₂, hP₂, rfl⟩ := hy
      exact ⟨P₁ * P₂, Subalgebra.mul_mem _ hP₁ hP₂, Polynomial.mul_comp P₁ P₂ w⟩
  obtain ⟨P, hP_mem, hP_comp⟩ := hmem_FG w hw_in
  have hX_eq : P = Polynomial.X := hcomp_inj (hP_comp.trans Polynomial.X_comp.symm)
  have hX_mem : Polynomial.X ∈ Algebra.adjoin κ ({F, G} : Set κ[X]) := hX_eq ▸ hP_mem
  have htop : Algebra.adjoin κ ({F, G} : Set κ[X]) = ⊤ := by
    rw [eq_top_iff]
    rintro p -
    induction p using Polynomial.induction_on' with
    | add a b ha hb => exact Subalgebra.add_mem _ ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) (Subalgebra.pow_mem _ hX_mem n)
  rcases Polynomial.PlaneEpimorphism.exists_dvd_natDegree_of_adjoin_eq_top hF_pos hG_pos htop with
    ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hnd1 ⟨k, by rw [← hG_deg, hk, ← hF_deg]; ring⟩
  · exact hnd2 ⟨k, by rw [← hF_deg, hk, ← hG_deg]; ring⟩

/-! ### 2. Valuation Subring Dominating `V[X]_{(π)}` -/

private theorem prime_span_C_of_irreducible {V : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] {π : V} (hπ : Irreducible π) :
    (Ideal.span ({Polynomial.C π} : Set V[X])).IsPrime := by
  have hπ_prime : Prime π := UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ
  have hC_prime : Prime (Polynomial.C π : V[X]) := Polynomial.prime_C_iff.mpr hπ_prime
  exact (Ideal.span_singleton_prime hC_prime.ne_zero).mpr hC_prime

private theorem dvd_C_pi_of_dvd_all_coeff {V : Type*} [CommRing V] (π : V) (p : V[X]) :
    Polynomial.C π ∣ p ↔ ∀ n : ℕ, π ∣ p.coeff n := by
  constructor
  · rintro ⟨q, rfl⟩ n
    rw [Polynomial.coeff_C_mul]
    exact dvd_mul_right π _
  · intro h
    refine ⟨∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (h n)), ?_⟩
    ext k
    rw [Polynomial.coeff_C_mul]
    have hsum : (∑ n ∈ p.support, Polynomial.monomial n (Classical.choose (h n))).coeff k =
        ∑ n ∈ p.support, (Polynomial.monomial n (Classical.choose (h n))).coeff k :=
      map_sum (Polynomial.lcoeff V k) _ _
    rw [hsum]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq]
    by_cases hk : k ∈ p.support
    · simp only [hk, ↓reduceIte]
      exact Classical.choose_spec (h k)
    · simp only [hk, ↓reduceIte, mul_zero]
      exact Polynomial.notMem_support_iff.mp hk

private theorem exists_pow_pi_mul_eq_of_dvr_poly {V K : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    {π : V} (hπ : Irreducible π) (p : K[X]) (hp0 : p ≠ 0) :
    ∃ (k : ℤ) (q : V[X]), ¬ Polynomial.C π ∣ q ∧
      p = Polynomial.C ((algebraMap V K π) ^ k) * q.map (algebraMap V K) := by
  have hπ0 : π ≠ 0 := hπ.ne_zero
  have hπK0 : algebraMap V K π ≠ 0 :=
    fun h ↦ hπ0 (IsFractionRing.injective V K (h.trans (map_zero _).symm))
  have hclear : ∀ c : K, ∃ (n : ℕ) (a : V), c * (algebraMap V K π) ^ n = algebraMap V K a := by
    intro c
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := V) c
    have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb0
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne hπ
    refine ⟨n, (u⁻¹ : Vˣ) * a, ?_⟩
    have hbK : algebraMap V K b = algebraMap V K (u : V) * (algebraMap V K π) ^ n := by
      rw [hu, map_mul, map_pow]
    have huK : algebraMap V K (u : V) ≠ 0 :=
      fun h ↦ u.ne_zero (IsFractionRing.injective V K (h.trans (map_zero _).symm))
    have hπnK : (algebraMap V K π) ^ n ≠ 0 := pow_ne_zero n hπK0
    have huinv : algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V) = 1 := by
      rw [← map_mul]; simp
    rw [hbK, map_mul]
    calc algebraMap V K a / (algebraMap V K (u : V) * (algebraMap V K π) ^ n) *
            (algebraMap V K π) ^ n
        = algebraMap V K a / algebraMap V K (u : V) := by
          rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hπnK]
      _ = algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K a := by
          rw [div_eq_iff huK]
          calc algebraMap V K a
              = 1 * algebraMap V K a := (one_mul _).symm
            _ = (algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K (u : V)) * algebraMap V K a := by
                rw [huinv]
            _ = algebraMap V K (u⁻¹ : Vˣ) * algebraMap V K a * algebraMap V K (u : V) := by ring
  let ns : Finset ℕ := p.support.image fun i ↦ Classical.choose (hclear (p.coeff i))
  let N : ℕ := ns.sup id
  have hcoeff_mem : ∀ i : ℕ, ∃ a : V, p.coeff i * (algebraMap V K π) ^ N = algebraMap V K a := by
    intro i
    by_cases hi : i ∈ p.support
    · set ni := Classical.choose (hclear (p.coeff i))
      have hni_le : ni ≤ N := Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hi)
      obtain ⟨ai, hai⟩ := Classical.choose_spec (hclear (p.coeff i))
      refine ⟨ai * π ^ (N - ni), ?_⟩
      rw [map_mul, map_pow, ← hai, mul_assoc, ← pow_add, Nat.add_sub_of_le hni_le]
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      exact ⟨0, by simp [hi]⟩
  let q₀ : V[X] := ∑ i ∈ p.support, Polynomial.monomial i (Classical.choose (hcoeff_mem i))
  have hq₀_map : q₀.map (algebraMap V K) = p * Polynomial.C ((algebraMap V K π) ^ N) := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_mul_C]
    have hsum : q₀.coeff i = ∑ k ∈ p.support,
        (Polynomial.monomial k (Classical.choose (hcoeff_mem k))).coeff i :=
      map_sum (Polynomial.lcoeff V i) _ _
    rw [hsum]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq]
    by_cases hi : i ∈ p.support
    · simp only [hi, ↓reduceIte]
      exact (Classical.choose_spec (hcoeff_mem i)).symm
    · simp only [hi, ↓reduceIte, map_zero]
      rw [Polynomial.notMem_support_iff.mp hi, zero_mul]
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq₀_map
    have hC0 : Polynomial.C ((algebraMap V K π) ^ N) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero N hπK0)
    exact hp0 ((mul_eq_zero.mp hq₀_map.symm).resolve_right hC0)
  have hfact : ∀ m : ℕ, ∀ r : V[X], r ≠ 0 →
      (∃ i, r.coeff i ≠ 0 ∧ ∀ t > m, ¬ π ^ t ∣ r.coeff i) →
      ∃ (s : ℕ) (q : V[X]), ¬ Polynomial.C π ∣ q ∧ r = Polynomial.C (π ^ s) * q := by
    intro m
    induction m with
    | zero =>
      intro r _ ⟨i, _, hi⟩
      refine ⟨0, r, ?_, by simp⟩
      intro hdvd
      have := (dvd_C_pi_of_dvd_all_coeff π r).mp hdvd i
      exact hi 1 (by omega) (by simpa using this)
    | succ m ih =>
      intro r hr0 ⟨i, hi0, hi⟩
      by_cases hdvd : Polynomial.C π ∣ r
      · obtain ⟨r', hr'⟩ := hdvd
        have hr'0 : r' ≠ 0 := fun h ↦ hr0 (by rw [hr', h, mul_zero])
        have hi'0 : r'.coeff i ≠ 0 := by
          intro h0
          apply hi0
          rw [hr', Polynomial.coeff_C_mul, h0, mul_zero]
        have hi' : ∀ t > m, ¬ π ^ t ∣ r'.coeff i := by
          intro t ht hdiv
          apply hi (t + 1) (by omega)
          rw [hr', Polynomial.coeff_C_mul, pow_succ']
          exact mul_dvd_mul_left π hdiv
        obtain ⟨s, q, hq, hreq⟩ := ih r' hr'0 ⟨i, hi'0, hi'⟩
        refine ⟨s + 1, q, hq, ?_⟩
        rw [hr', hreq, ← mul_assoc, ← map_mul, ← pow_succ']
      · exact ⟨0, r, hdvd, by simp⟩
  have hex_i : ∃ i, q₀.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hq₀_ne (AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ by change q₀.coeff i = 0; rw [h i])
  obtain ⟨i₀, hi₀⟩ := hex_i
  obtain ⟨m₀, u₀, hu₀⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hi₀ hπ
  have hm₀_bound : ∀ t > m₀, ¬ π ^ t ∣ q₀.coeff i₀ := by
    intro t ht ⟨c, hc⟩
    rw [hu₀] at hc
    have hsplit : π ^ t = π ^ m₀ * π ^ (t - m₀) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hsplit, mul_assoc] at hc
    have hcancel : (u₀ : V) = π ^ (t - m₀) * c := by
      apply mul_left_cancel₀ (pow_ne_zero m₀ hπ0)
      linear_combination hc
    have hπ_dvd_u : π ∣ (u₀ : V) := by
      have hpow : π ∣ π ^ (t - m₀) := dvd_pow_self π (by omega)
      exact dvd_trans hpow ⟨c, hcancel⟩
    exact hπ.not_isUnit (isUnit_of_dvd_unit hπ_dvd_u u₀.isUnit)
  obtain ⟨s, q, hq_ndvd, hq₀_eq⟩ := hfact m₀ q₀ hq₀_ne ⟨i₀, hi₀, hm₀_bound⟩
  refine ⟨(s : ℤ) - (N : ℤ), q, hq_ndvd, ?_⟩
  have h1 : p * Polynomial.C ((algebraMap V K π) ^ N) =
      Polynomial.C ((algebraMap V K π) ^ s) * q.map (algebraMap V K) := by
    rw [← hq₀_map, hq₀_eq, Polynomial.map_mul, Polynomial.map_C, map_pow]
  have hC_inv : Polynomial.C ((algebraMap V K π) ^ ((s : ℤ) - (N : ℤ))) *
      Polynomial.C ((algebraMap V K π) ^ N) = Polynomial.C ((algebraMap V K π) ^ s) := by
    rw [← map_mul, ← zpow_natCast (algebraMap V K π) N, ← zpow_add₀ hπK0, sub_add_cancel,
      zpow_natCast]
  have hC_ne : Polynomial.C ((algebraMap V K π) ^ N) ≠ 0 :=
    Polynomial.C_ne_zero.mpr (pow_ne_zero N hπK0)
  apply mul_right_cancel₀ hC_ne
  calc p * Polynomial.C ((algebraMap V K π) ^ N)
      = Polynomial.C ((algebraMap V K π) ^ s) * q.map (algebraMap V K) := h1
    _ = (Polynomial.C ((algebraMap V K π) ^ ((s : ℤ) - (N : ℤ))) *
          Polynomial.C ((algebraMap V K π) ^ N)) * q.map (algebraMap V K) := by rw [hC_inv]
    _ = Polynomial.C ((algebraMap V K π) ^ ((s : ℤ) - (N : ℤ))) * q.map (algebraMap V K) *
          Polynomial.C ((algebraMap V K π) ^ N) := by ring

/-- For a DVR `V` with uniformizer `π` and fraction field `K`, any field `Ω` receiving an
injective ring hom `ιK : K[X] →+* Ω` admits a valuation subring `A : ValuationSubring Ω`
dominating `V[X]_{(π)}`. -/
public theorem exists_valuationSubring_dominating_dvrPoly {V K Ω : Type*}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Algebra V K] [IsFractionRing V K]
    [Field Ω] {π : V} (hπ : Irreducible π)
    (ιK : K[X] →+* Ω) (hιK : Function.Injective ιK) :
    let ιV : V[X] →+* Ω := ιK.comp (Polynomial.mapRingHom (algebraMap V K))
    ∃ A : ValuationSubring Ω,
      (∀ p : V[X], ιV p ∈ A) ∧
      (∀ p : V[X], A.valuation (ιV p) < 1 ↔ Polynomial.C π ∣ p) ∧
      (∀ p : K[X], ιK p ∈ A ↔ ∃ q : V[X], q.map (algebraMap V K) = p) ∧
      A.valuation (ιV (Polynomial.C π)) ≠ 0 ∧
      A.valuation (ιV (Polynomial.C π)) < 1 := by
  intro ιV
  have hιV_inj : Function.Injective ιV :=
    hιK.comp (Polynomial.map_injective (algebraMap V K) (IsFractionRing.injective V K))
  let P : Ideal V[X] := Ideal.span {Polynomial.C π}
  have hP_prime : P.IsPrime := prime_span_C_of_irreducible hπ
  have hιV_unit : ∀ s : P.primeCompl, IsUnit (ιV s) := by
    intro s
    apply isUnit_iff_ne_zero.mpr
    intro h0
    have hs0 : (s : V[X]) = 0 := hιV_inj (h0.trans (map_zero ιV).symm)
    exact s.property (hs0 ▸ P.zero_mem)
  let R₀ := Localization.AtPrime P
  let f : R₀ →+* Ω := IsLocalization.lift hιV_unit
  obtain ⟨A, hfA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hιV_eq : ∀ p : V[X], ιV p = f (algebraMap V[X] R₀ p) :=
    fun p ↦ (IsLocalization.lift_eq hιV_unit p).symm
  have hmem_V : ∀ p : V[X], ιV p ∈ A := fun p ↦ hιV_eq p ▸ hfA (algebraMap V[X] R₀ p)
  have hlt_iff : ∀ p : V[X], A.valuation (ιV p) < 1 ↔ Polynomial.C π ∣ p := by
    intro p
    let pa : A := ⟨ιV p, hmem_V p⟩
    have h1 : A.valuation (ιV p) < 1 ↔ ¬ IsUnit pa := by
      rw [← A.valuation_lt_one_iff pa, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [h1]
    have hunit_iff : IsUnit pa ↔ IsUnit (algebraMap V[X] R₀ p) := by
      constructor
      · intro hu
        apply hloc.map_nonunit
        convert hu using 1
        ext
        exact (hιV_eq p).symm
      · intro hu
        have hu' := hu.map (f.codRestrict A.toSubring hfA)
        convert hu' using 1
        ext
        exact hιV_eq p
    rw [hunit_iff, IsLocalization.AtPrime.isUnit_to_map_iff R₀ P p]
    simp [P, Ideal.primeCompl, Ideal.mem_span_singleton]
  have hπ_val_lt : A.valuation (ιV (Polynomial.C π)) < 1 := (hlt_iff (Polynomial.C π)).mpr dvd_rfl
  have hπ_val_ne : A.valuation (ιV (Polynomial.C π)) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    intro h0
    have hC0 : (Polynomial.C π : V[X]) = 0 := hιV_inj (h0.trans (map_zero ιV).symm)
    exact hπ.ne_zero (Polynomial.C_eq_zero.mp hC0)
  have hK_iff : ∀ p : K[X], ιK p ∈ A ↔ ∃ q : V[X], q.map (algebraMap V K) = p := by
    intro p
    constructor
    · intro hpA
      by_cases hp0 : p = 0
      · exact ⟨0, by simp [hp0]⟩
      · obtain ⟨k, q, hq_ndvd, hp_eq⟩ := exists_pow_pi_mul_eq_of_dvr_poly hπ p hp0
        have hq_val : A.valuation (ιV q) = 1 := by
          rcases A.valuation_lt_one_or_eq_one ⟨ιV q, hmem_V q⟩ with hlt | heq
          · exact ((hlt_iff q).mp hlt |> hq_ndvd).elim
          · exact heq
        have hp_val : A.valuation (ιK p) = A.valuation (ιV (Polynomial.C π)) ^ k := by
          have hmap_eq : ιK (q.map (algebraMap V K)) = ιV q := rfl
          have hC_eq : ιK (Polynomial.C ((algebraMap V K π) ^ k)) =
              (ιV (Polynomial.C π)) ^ k := by
            change (ιK.comp Polynomial.C) ((algebraMap V K π) ^ k) = _
            rw [map_zpow₀]
            congr 1
            simp [ιV]
          rw [hp_eq, map_mul, hC_eq, hmap_eq, map_mul, map_zpow₀, hq_val, mul_one]
        have hk_nonneg : 0 ≤ k := by
          by_contra hk_neg
          push Not at hk_neg
          have hle : A.valuation (ιK p) ≤ 1 := (A.valuation_le_one_iff _).mpr hpA
          rw [hp_val] at hle
          have hgt : (1 : A.ValueGroup) < A.valuation (ιV (Polynomial.C π)) ^ k := by
            set m : ℕ := (-k).toNat
            have hkm : k = -(m : ℤ) := by omega
            rw [hkm, zpow_neg, zpow_natCast]
            have hpow_lt : A.valuation (ιV (Polynomial.C π)) ^ m < 1 :=
              pow_lt_one₀ zero_le hπ_val_lt (by omega)
            have hpow_pos : 0 < A.valuation (ιV (Polynomial.C π)) ^ m :=
              lt_of_le_of_ne zero_le (pow_ne_zero m hπ_val_ne).symm
            exact (one_lt_inv₀ hpow_pos).mpr hpow_lt
          exact not_lt_of_ge hle hgt
        lift k to ℕ using hk_nonneg
        refine ⟨Polynomial.C (π ^ k) * q, ?_⟩
        rw [Polynomial.map_mul, Polynomial.map_C, map_pow, ← zpow_natCast, hp_eq]
    · rintro ⟨q, rfl⟩
      exact hmem_V q
  exact ⟨A, hmem_V, hlt_iff, hK_iff, hπ_val_ne, hπ_val_lt⟩

/-! ### 3. Upper-Triangularization over a Valuation Subring -/

private theorem mem_valuationSubring_of_monic_eval_zero {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) {P : A[X]} (hP : P.Monic) {lam : Ω}
    (hroot : (P.map A.subtype).eval lam = 0) : lam ∈ A := by
  by_contra hnot
  have hval_gt : 1 < A.valuation lam :=
    lt_of_not_ge fun hle ↦ hnot ((A.valuation_le_one_iff _).mp hle)
  have hlam0 : lam ≠ 0 :=
    fun h ↦ by rw [h, map_zero] at hval_gt; exact not_lt_of_ge zero_le_one hval_gt
  have hinv_lt : A.valuation lam⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hval_gt
  set d := P.natDegree
  have hmap_deg : (P.map A.subtype).natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Subtype.val_injective P
  have heval_sum : (P.map A.subtype).eval lam =
      lam ^ d + ∑ i ∈ Finset.range d, ((P.coeff i : A) : Ω) * lam ^ i := by
    rw [Polynomial.eval_eq_sum_range' (n := d + 1) (by omega)]
    rw [Finset.sum_range_succ, add_comm]
    congr 1
    · rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hP.leadingCoeff, map_one, one_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coeff_map]
      rfl
  rw [hroot] at heval_sum
  have h1 : (1 : Ω) = -(∑ i ∈ Finset.range d, ((P.coeff i : A) : Ω) * (lam⁻¹) ^ (d - i)) := by
    have hdiv := congrArg (fun x : Ω ↦ x * (lam⁻¹) ^ d) heval_sum.symm
    simp only [zero_mul, add_mul, Finset.sum_mul] at hdiv
    have hpow1 : lam ^ d * (lam⁻¹) ^ d = 1 := by rw [← mul_pow, mul_inv_cancel₀ hlam0, one_pow]
    have hsum_eq : ∑ i ∈ Finset.range d, ((P.coeff i : A) : Ω) * lam ^ i * (lam⁻¹) ^ d =
        ∑ i ∈ Finset.range d, ((P.coeff i : A) : Ω) * (lam⁻¹) ^ (d - i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i < d := Finset.mem_range.mp hi
      rw [mul_assoc]
      congr 1
      have hd_eq : d = i + (d - i) := by omega
      conv_rhs => rw [← one_mul ((lam⁻¹) ^ (d - i))]
      conv_lhs => rw [hd_eq, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam0, one_pow]
    rw [hpow1, hsum_eq] at hdiv
    exact eq_neg_of_add_eq_zero_left hdiv
  have hval_lt : A.valuation (1 : Ω) < 1 := by
    rw [h1, Valuation.map_neg]
    have hle_sum : ∀ s : Finset ℕ, (∀ i ∈ s, A.valuation (((P.coeff i : A) : Ω) *
        (lam⁻¹) ^ (d - i)) < 1) →
        A.valuation (∑ i ∈ s, ((P.coeff i : A) : Ω) * (lam⁻¹) ^ (d - i)) < 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hlt
        rw [Finset.sum_insert ha]
        exact lt_of_le_of_lt (A.valuation.map_add _ _)
          (max_lt (hlt a (Finset.mem_insert_self a s))
            (ih fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi)))
    refine hle_sum (Finset.range d) fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [map_mul, map_pow]
    have hc_le : A.valuation ((P.coeff i : A) : Ω) ≤ 1 := A.valuation_le_one (P.coeff i)
    have hp_lt : A.valuation lam⁻¹ ^ (d - i) < 1 :=
      pow_lt_one₀ zero_le hinv_lt (by omega)
    calc A.valuation ((P.coeff i : A) : Ω) * A.valuation lam⁻¹ ^ (d - i)
        ≤ 1 * A.valuation lam⁻¹ ^ (d - i) := mul_le_mul_left hc_le _
      _ = A.valuation lam⁻¹ ^ (d - i) := one_mul _
      _ < 1 := hp_lt
  rw [map_one] at hval_lt
  exact lt_irrefl _ hval_lt

private def permSwapUnit {R : Type*} [CommRing R] {m : ℕ} (i₀ : Fin m) :
    (Matrix (Fin m) (Fin m) R)ˣ :=
  let σ : Equiv.Perm (Fin m) := Equiv.swap (⟨0, Fin.pos i₀⟩ : Fin m) i₀
  let P : Matrix (Fin m) (Fin m) R := Matrix.of fun i j ↦ if j = σ i then 1 else 0
  have hmul : P * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte, one_mul, σ, Equiv.swap_apply_self]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    · intro k _ hk; simp [hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  ⟨P, P, hmul, hmul⟩

private def colZeroUnit {R : Type*} [CommRing R] {n : ℕ} (v : Fin (n + 1) → R) (hv0 : v 0 = 1) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ :=
  let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ if j = 0 then v i else if i = j then 1 else 0
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦ if j = 0 then (if i = 0 then 1 else -v i) else if i = j then 1 else 0
  have hPQ : P * Q = 1 := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [hv0]
        · intro k _ hk; simp [hk, eq_comm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsum : ∑ k : Fin (n + 1),
            (if k = 0 then v i else if i = k then 1 else 0) * (if k = 0 then 1 else -v k) =
            v i * 1 + 1 * (-v i) := by
          rw [Fin.sum_univ_succ]
          simp only [↓reduceIte, Fin.succ_ne_zero]
          congr 1
          obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
          rw [Finset.sum_eq_single i']
          · simp
          · intro k _ hk
            have : i'.succ ≠ k.succ := fun h ↦ hk (Fin.succ_injective _ h).symm
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [hsum, hi, ↓reduceIte]
        ring
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        by_cases hk0 : k = 0
        · simp [hk0, hj, Ne.symm hj]
        · simp [hj, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hQP : Q * P = 1 := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte]
      by_cases hi : i = 0
      · subst hi
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [hv0]
        · intro k _ hk; simp [hk, eq_comm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · have hsum : ∑ k : Fin (n + 1),
            (if k = 0 then (if i = 0 then 1 else -v i) else if i = k then 1 else 0) * v k =
            (-v i) * v 0 + 1 * v i := by
          rw [Fin.sum_univ_succ]
          simp only [↓reduceIte, hi, Fin.succ_ne_zero]
          congr 1
          obtain ⟨i', rfl⟩ := Fin.eq_succ_of_ne_zero hi
          rw [Finset.sum_eq_single i']
          · simp
          · intro k _ hk
            have : i'.succ ≠ k.succ := fun h ↦ hk (Fin.succ_injective _ h).symm
            simp [this]
          · intro h; exact (h (Finset.mem_univ _)).elim
        simp only [hi, ↓reduceIte] at hsum ⊢
        rw [hsum, hv0]
        ring
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hk
        by_cases hk0 : k = 0
        · simp [hk0, hj, Ne.symm hj]
        · simp [hj, hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
  ⟨P, Q, hPQ, hQP⟩

private def blockDiagOneUnit {R : Type*} [CommRing R] {n : ℕ}
    (U : (Matrix (Fin n) (Fin n) R)ˣ) : (Matrix (Fin (n + 1)) (Fin (n + 1)) R)ˣ :=
  let embed (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j ↦
      Fin.cases (Fin.cases (1 : R) (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i
  have hembed_mul : ∀ A B : Matrix (Fin n) (Fin n) R, embed (A * B) = embed A * embed B := by
    intro A B
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]
    · simp [embed, Matrix.mul_apply, Fin.sum_univ_succ]
  have hembed_one : embed 1 = 1 := by
    ext i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [embed]
    · simp [embed, Matrix.one_apply, (Fin.succ_ne_zero j').symm]
    · simp [embed, Matrix.one_apply]
    · simp [embed, Matrix.one_apply]
  ⟨embed U.val, embed U.inv, by rw [← hembed_mul, U.val_inv, hembed_one],
    by rw [← hembed_mul, U.inv_val, hembed_one]⟩

private theorem charpoly_conj_unit {R : Type*} [CommRing R] {m : ℕ}
    (U : (Matrix (Fin m) (Fin m) R)ˣ) (M : Matrix (Fin m) (Fin m) R) :
    (U.inv * M * U.val).charpoly = M.charpoly := by
  have h1 : U.inv * M * U.val = U.inv * (M * U.val) := mul_assoc _ _ _
  rw [h1, Matrix.charpoly_mul_comm, mul_assoc, U.val_inv, mul_one]

private theorem charpoly_eq_mul_submatrix_of_col_zero {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (lam : R)
    (h00 : M 0 0 = lam) (hcol : ∀ i : Fin n, M i.succ 0 = 0) :
    M.charpoly = (Polynomial.X - Polynomial.C lam) * (M.submatrix Fin.succ Fin.succ).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, Matrix.det_succ_column_zero]
  rw [Fin.sum_univ_succ]
  have hrest : ∑ i : Fin n, (-1 : R[X]) ^ (i.succ : ℕ) * M.charmatrix i.succ 0 *
      (M.charmatrix.submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : M.charmatrix i.succ 0 = 0 := by
      simp [Matrix.charmatrix, hcol i]
    rw [h0, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have h00' : M.charmatrix 0 0 = Polynomial.X - Polynomial.C lam := by
    simp [Matrix.charmatrix, h00]
  have hsub : M.charmatrix.submatrix (Fin.succAbove 0) Fin.succ =
      (M.submatrix Fin.succ Fin.succ).charmatrix := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix, Matrix.sub_apply,
      Matrix.scalar_apply, Matrix.diagonal_apply, Fin.succ_inj]
    rfl
  rw [h00', hsub]
  simp

/-- **Upper-triangularization over a valuation subring**: every square matrix `M` over a valuation
subring `A : ValuationSubring Ω` whose characteristic polynomial splits over `Ω` is conjugate by a
matrix unit `U : (Matrix (Fin m) (Fin m) A)ˣ` to an upper-triangular matrix over `A`. -/
public theorem exists_units_conj_isUpperTriangular_of_splits {Ω : Type*} [Field Ω]
    (A : ValuationSubring Ω) :
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) A),
      (M.map A.subtype).charpoly.Splits →
      ∃ U : (Matrix (Fin m) (Fin m) A)ˣ, (U.inv * M * U.val).IsUpperTriangular := by
  intro m
  induction m with
  | zero =>
    intro M _
    exact ⟨1, fun i ↦ i.elim0⟩
  | succ n ih =>
    intro M hsplit
    have hchar_map : M.charpoly.map A.subtype = (M.map A.subtype).charpoly :=
      (Matrix.charpoly_map M A.subtype).symm
    have hdeg_pos : (M.map A.subtype).charpoly.natDegree ≠ 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim]
      simp
    have hroots_ne : (M.map A.subtype).charpoly.roots ≠ 0 :=
      hsplit.roots_ne_zero hdeg_pos
    obtain ⟨lam, hlam_mem⟩ := Multiset.exists_mem_of_ne_zero hroots_ne
    have hlam_root : (M.map A.subtype).charpoly.eval lam = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hlam_mem
    have hlamA : lam ∈ A := by
      rw [← hchar_map] at hlam_root
      exact mem_valuationSubring_of_monic_eval_zero A (Matrix.charpoly_monic M) hlam_root
    let lamA : A := ⟨lam, hlamA⟩
    have hdet0 : (lam • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) - M.map A.subtype).det = 0 := by
      have hev := Matrix.eval_charpoly (M.map A.subtype) lam
      rw [hlam_root, Matrix.scalar_apply] at hev
      rw [Matrix.smul_one_eq_diagonal]
      exact hev.symm
    obtain ⟨w, hw0, hw_vec⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hw_eig : (M.map A.subtype).mulVec w = lam • w := by
      have h1 : lam • w - (M.map A.subtype).mulVec w = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw_vec
      exact (sub_eq_zero.mp h1).symm
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin (n + 1) ↦ A.valuation (w i))
        Finset.univ_nonempty
    have hwi0 : w i₀ ≠ 0 := by
      intro h0
      apply hw0
      ext i
      have hle : A.valuation (w i) ≤ 0 := by
        have := hi₀_max i (Finset.mem_univ i)
        rwa [h0, map_zero] at this
      exact (Valuation.zero_iff A.valuation).mp (le_antisymm hle zero_le)
    have hv_mem : ∀ i : Fin (n + 1), w i / w i₀ ∈ A := by
      intro i
      rw [← A.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi₀_max i (Finset.mem_univ i)) zero_le
    let v : Fin (n + 1) → A := fun i ↦ ⟨w i / w i₀, hv_mem i⟩
    have hv_i0 : v i₀ = 1 := Subtype.ext (div_self hwi0)
    have hv_eig : M.mulVec v = lamA • v := by
      ext i
      have hi := congrFun hw_eig i
      have hcalc : ((M.mulVec v) i : Ω) = ((M.map A.subtype).mulVec w) i / w i₀ := by
        change (A.subtype (∑ j, M i j * v j) : Ω) = (∑ j, A.subtype (M i j) * w j) / w i₀
        rw [map_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]
        change (M i j : Ω) * (w j / w i₀) = (M i j : Ω) * w j * (w i₀)⁻¹
        ring
      rw [hcalc, hi]
      simp [v, lamA, mul_div_assoc]
    -- Step 1: swap coordinate `0` and `i₀`.
    let P₁ := permSwapUnit (R := A) i₀
    let v' : Fin (n + 1) → A := P₁.val.mulVec v
    have hv'0 : v' 0 = 1 := by
      simp only [v', P₁, permSwapUnit, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · simp [hv_i0]
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) A := P₁.val * M * P₁.inv
    have hv'_eig : M₀.mulVec v' = lamA • v' := by
      calc (P₁.val * M * P₁.inv).mulVec (P₁.val.mulVec v)
          = (P₁.val * M * P₁.inv * P₁.val).mulVec v := Matrix.mulVec_mulVec _ _ _
        _ = (P₁.val * M).mulVec v := by rw [mul_assoc, P₁.inv_val, mul_one]
        _ = P₁.val.mulVec (M.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = lamA • P₁.val.mulVec v := by rw [hv_eig, Matrix.mulVec_smul]
    -- Step 2: send `e₀` to `v'`, putting `(lamA, 0, ..., 0)` in column `0`.
    let P₂ := colZeroUnit v' hv'0
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) A := P₂.inv * M₀ * P₂.val
    have hP₂_e0 : P₂.val.mulVec (Pi.single 0 1) = v' := by
      ext i
      simp only [P₂, colZeroUnit, Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hM₁_e0 : M₁.mulVec (Pi.single 0 1) = lamA • Pi.single 0 1 := by
      calc M₁.mulVec (Pi.single 0 1)
          = P₂.inv.mulVec (M₀.mulVec (P₂.val.mulVec (Pi.single 0 1))) := by
            simp only [M₁, mul_assoc, ← Matrix.mulVec_mulVec]
        _ = P₂.inv.mulVec (lamA • v') := by rw [hP₂_e0, hv'_eig]
        _ = lamA • P₂.inv.mulVec (P₂.val.mulVec (Pi.single 0 1)) := by
            rw [Matrix.mulVec_smul, hP₂_e0]
        _ = lamA • Pi.single 0 1 := by
            rw [Matrix.mulVec_mulVec, P₂.inv_val, Matrix.one_mulVec]
    have hM₁_00 : M₁ 0 0 = lamA := by
      have h0 := congrFun hM₁_e0 0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        mul_one] at h0
      rw [Finset.sum_eq_single (0 : Fin (n + 1))] at h0
      · simpa using h0
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hM₁_col : ∀ i : Fin n, M₁ i.succ 0 = 0 := by
      intro i
      have hi := congrFun hM₁_e0 i.succ
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero] at hi
      rw [Finset.sum_eq_single (0 : Fin (n + 1))] at hi
      · simpa using hi
      · intro k _ hk; simp [hk]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Step 3: apply IH to the lower-right `n × n` block `M'`.
    let M' : Matrix (Fin n) (Fin n) A := M₁.submatrix Fin.succ Fin.succ
    let Q : (Matrix (Fin (n + 1)) (Fin (n + 1)) A)ˣ := P₁⁻¹ * P₂
    have hM₁_char : M₁.charpoly = M.charpoly := by
      have hQ : M₁ = Q.inv * M * Q.val := by
        change P₂.inv * (P₁.val * M * P₁.inv) * P₂.val =
          (P₂.inv * P₁.val) * M * (P₁.inv * P₂.val)
        simp [mul_assoc]
      rw [hQ]
      exact charpoly_conj_unit Q M
    have hM'_split : (M'.map A.subtype).charpoly.Splits := by
      have hdvdA : M'.charpoly ∣ M.charpoly := by
        rw [← hM₁_char, charpoly_eq_mul_submatrix_of_col_zero M₁ lamA hM₁_00 hM₁_col]
        exact dvd_mul_left _ _
      have hdvdΩ : (M'.map A.subtype).charpoly ∣ (M.map A.subtype).charpoly := by
        rw [Matrix.charpoly_map M' A.subtype, Matrix.charpoly_map M A.subtype]
        exact Polynomial.map_dvd A.subtype hdvdA
      exact hsplit.of_dvd (Matrix.charpoly_monic _).ne_zero hdvdΩ
    obtain ⟨U', hU'⟩ := ih M' hM'_split
    let Ublk := blockDiagOneUnit U'
    let U : (Matrix (Fin (n + 1)) (Fin (n + 1)) A)ˣ := Q * Ublk
    refine ⟨U, ?_⟩
    have hU_eq : U.inv * M * U.val = Ublk.inv * M₁ * Ublk.val := by
      have hQ : M₁ = Q.inv * M * Q.val := by
        change P₂.inv * (P₁.val * M * P₁.inv) * P₂.val =
          (P₂.inv * P₁.val) * M * (P₁.inv * P₂.val)
        simp [mul_assoc]
      rw [hQ]
      change (Ublk.inv * Q.inv) * M * (Q.val * Ublk.val) =
        Ublk.inv * (Q.inv * M * Q.val) * Ublk.val
      simp [mul_assoc]
    rw [hU_eq]
    intro i j hij
    dsimp only [id] at hij
    refine Fin.cases (motive := fun i ↦ j < i → (Ublk.inv * M₁ * Ublk.val) i j = 0)
      (fun h0 ↦ (Fin.not_lt_zero j h0).elim) (fun i' hi' ↦ ?_) i hij
    refine Fin.cases (motive := fun j ↦ j < i'.succ → (Ublk.inv * M₁ * Ublk.val) i'.succ j = 0)
      (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hi'
    · simp only [Ublk, blockDiagOneUnit, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, mul_zero, mul_one, zero_mul, zero_add]
      rw [Finset.sum_const_zero, add_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hM₁_col k, mul_zero]
    · have hij'' : j' < i' := Fin.succ_lt_succ_iff.mp hij'
      have hentry : (Ublk.inv * M₁ * Ublk.val) i'.succ j'.succ =
          (U'.inv * M' * U'.val) i' j' := by
        simp only [Ublk, blockDiagOneUnit, M', Matrix.mul_apply, Matrix.of_apply,
          Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ,
          zero_mul, mul_zero, zero_add]
      rw [hentry]
      exact hU' hij''

/-- If `T : Matrix (Fin m) (Fin m) R` is upper triangular, then for every polynomial `P : R[X]`,
`Polynomial.aeval T P` is upper triangular with diagonal entries `P.eval (T i i)`. -/
public theorem isUpperTriangular_aeval_and_diag {R : Type*} [CommRing R] {m : ℕ}
    {T : Matrix (Fin m) (Fin m) R} (hT : T.IsUpperTriangular) (P : R[X]) :
    (Polynomial.aeval T P).IsUpperTriangular ∧
      ∀ i : Fin m, (Polynomial.aeval T P) i i = P.eval (T i i) := by
  have hmul : ∀ {A B : Matrix (Fin m) (Fin m) R},
      A.IsUpperTriangular → B.IsUpperTriangular →
      (A * B).IsUpperTriangular ∧ ∀ i, (A * B) i i = A i i * B i i := by
    intro A B hA hB
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [id] at hij
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hki | hik
      · rw [hA hki, zero_mul]
      · rw [hB (lt_of_lt_of_le hij hik), mul_zero]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · rw [hA hlt, zero_mul]
        · rw [hB hgt, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hpow : ∀ n : ℕ, (T ^ n).IsUpperTriangular ∧ ∀ i, (T ^ n) i i = (T i i) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i j hij ↦ ?_, fun i ↦ by simp⟩
      dsimp only [id] at hij
      exact Matrix.one_apply_ne (ne_of_gt hij)
    | succ n ih =>
      rw [pow_succ]
      obtain ⟨h1, h2⟩ := hmul ih.1 hT
      exact ⟨h1, fun i ↦ by rw [h2 i, ih.2 i, pow_succ]⟩
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    refine ⟨fun i j hij ↦ by simp [hp.1 hij, hq.1 hij],
      fun i ↦ by simp [hp.2 i, hq.2 i]⟩
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    obtain ⟨h1, h2⟩ := hpow n
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp [h1 hij]
    · rw [Matrix.smul_apply, smul_eq_mul, h2 i, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]

end Polynomial.PlaneFibration
