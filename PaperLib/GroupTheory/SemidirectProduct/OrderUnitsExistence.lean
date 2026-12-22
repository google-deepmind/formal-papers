/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.GaussLemma
import PaperLib.LinearAlgebra.Charpoly.RootProduct
import PaperLib.LinearAlgebra.Matrix.CompanionAdjugate
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Factorization and Dirichlet Unit Existence in Companion Orders

This module establishes the non-constructive existence results needed to prove completeness of the
decidability certificate for rank-`2` free abelian mapping tori (Levitt–Metaftsis, 2012):

1. **Polynomial Evaluation Determinant Formula**: for any `A : Matrix (Fin n) (Fin n) ℂ` and
   `q : Polynomial ℂ`, `det (aeval A q) = ∏_{z ∈ (charpoly A).roots} q(z)`.
2. **Monic Irreducible Factorization over `ℤ[X]`**: via Gauss's lemma, every monic
   `f : Polynomial ℤ` of positive degree factors into distinct monic irreducibles `p_i` with
   exponents `e_i ≥ 1`, and its squarefree part `f_red = ∏ p_i` admits an integral Bézout witness
   `a * f_red + b * f_red' = C c` (`c ≥ 1`).
3. **Dirichlet Units Lifted to `ℤ[X]/(f)`**: applying Dirichlet's unit theorem (`NumberField.Units`)
   to each `K_i = ℚ[X]/(p_i)` and lifting via finite-ring exponentiation from `(𝓞 K_i)ˣ` to
   `(ℤ[X]/(p_i))ˣ`, then via coprime lifting to `(ℤ[X]/(f_red))ˣ`, and finally via nilpotent
   geometric series to `(ℤ[X]/(f))ˣ`, yields a family of `r = ∑_i (r₁(p_i) + r₂(p_i) - 1)` units
   in `(ℤ[X]/(f))ˣ` whose `r × r` logarithmic embedding matrix is invertible.

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
- J. Neukirch, *Algebraic Number Theory*, Grundlehren Math. Wiss. **322**, Springer, 1999,
  Chapter I, §7 (Dirichlet's Unit Theorem).
-/

public section

namespace PaperLib.FreeByCyclic

open scoped Polynomial

section DetAevalRoots

/-- For any complex square matrix `A : Matrix (Fin n) (Fin n) ℂ` and `q : Polynomial ℂ`,
`det (aeval A q)` equals the product of `q(z)` over the roots `z` of `A.charpoly` counted with
multiplicity. -/
theorem det_aeval_eq_prod_roots_charpoly {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℂ)
    (q : Polynomial ℂ) :
    (Polynomial.aeval A q).det = (A.charpoly.roots.map fun z ↦ Polynomial.eval z q).prod :=
  _root_.Matrix.det_aeval_eq_prod_roots_charpoly A q

/-- Integer matrix specialization of `det_aeval_eq_prod_roots_charpoly`. -/
theorem intCast_det_aeval_eq_prod_roots {n : ℕ} (A : _root_.Matrix (Fin n) (Fin n) ℤ)
    (q : Polynomial ℤ) :
    ((Polynomial.aeval A q).det : ℂ) =
      ((A.charpoly.map (Int.castRingHom ℂ)).roots.map fun z ↦
        Polynomial.eval z (q.map (Int.castRingHom ℂ))).prod :=
  PaperLib.Matrix.intCast_det_aeval_eq_prod_roots A q

/-- Companion matrix specialization of `intCast_det_aeval_eq_prod_roots`. -/
theorem intCast_det_aeval_companionMatrix {p : Polynomial ℤ} (hp : p.Monic) (q : Polynomial ℤ) :
    ((Polynomial.aeval (PaperLib.Matrix.companion p.natDegree p) q).det : ℂ) =
      ((p.map (Int.castRingHom ℂ)).roots.map fun z ↦
        Polynomial.eval z (q.map (Int.castRingHom ℂ))).prod := by
  rw [intCast_det_aeval_eq_prod_roots, PaperLib.Matrix.charpoly_companion_natDegree hp]

end DetAevalRoots

section MonicFactorization

private lemma clear_denominators_poly (g : Polynomial ℚ) :
    ∃ (c : ℕ) (q : Polynomial ℤ), 1 ≤ c ∧
      q.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * g := by
  let c : ℕ := ∏ i ∈ g.support, (g.coeff i).den
  have hc_pos : 0 < c := Finset.prod_pos fun i _ ↦ (g.coeff i).pos
  let q : Polynomial ℤ :=
    ∑ i ∈ g.support, Polynomial.C (((c : ℤ) / ((g.coeff i).den : ℤ)) * (g.coeff i).num) *
      Polynomial.X ^ i
  refine ⟨c, q, hc_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ∈ g.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one, Int.coe_castRingHom]
      have hdvd : (g.coeff k).den ∣ c := Finset.dvd_prod_of_mem _ hk
      have hdvdZ : ((g.coeff k).den : ℤ) ∣ (c : ℤ) := Int.ofNat_dvd.mpr hdvd
      have hden_ne : ((g.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (g.coeff k).den_nz
      have hmul : (((c : ℤ) / ((g.coeff k).den : ℤ) : ℤ) : ℚ) * ((g.coeff k).den : ℚ) =
          (c : ℚ) := by
        exact_mod_cast Int.ediv_mul_cancel hdvdZ
      rw [Int.cast_mul]
      calc (((c : ℤ) / ((g.coeff k).den : ℤ) : ℤ) : ℚ) * ((g.coeff k).num : ℚ)
          = (((c : ℤ) / ((g.coeff k).den : ℤ) : ℤ) : ℚ) * ((g.coeff k).den : ℚ) *
              (((g.coeff k).num : ℚ) / ((g.coeff k).den : ℚ)) := by
            field_simp [hden_ne]
        _ = (c : ℚ) * g.coeff k := by rw [hmul, Rat.num_div_den]
    · intro j _ hjk; simp [show k ≠ j from hjk.symm]
    · intro h; exact (h hk).elim
  · rw [Finset.sum_eq_zero]
    · simp [Polynomial.notMem_support_iff.mp hk]
    · intro j hj; have hne : k ≠ j := fun h ↦ hk (h ▸ hj); simp [hne]

private lemma monic_factor_of_rat_dvd {f : Polynomial ℤ} (hf : f.Monic) {g : Polynomial ℚ}
    (hg : g.Monic) (hdvd : g ∣ f.map (Int.castRingHom ℚ)) :
    ∃ p : Polynomial ℤ, p.Monic ∧ p.map (Int.castRingHom ℚ) = g ∧ p ∣ f := by
  obtain ⟨c, q₀, hc, hq₀⟩ := clear_denominators_poly g
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hq₀
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have : g = 0 := by
      rcases mul_eq_zero.mp hq₀.symm with hC | hg0
      · exact (hc0 (Polynomial.C_eq_zero.mp hC)).elim
      · exact hg0
    exact hg.ne_zero this
  let q := q₀.primPart
  have hq_prim : q.IsPrimitive := Polynomial.isPrimitive_primPart q₀
  have hq₀_eq : q₀ = Polynomial.C q₀.content * q := Polynomial.eq_C_content_mul_primPart q₀
  have hcont_ne : q₀.content ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at hq₀_eq; exact hq₀_ne hq₀_eq
  have hq_map_eq : q.map (Int.castRingHom ℚ) =
      Polynomial.C ((c : ℚ) / (q₀.content : ℚ)) * g := by
    have h1 := congrArg (Polynomial.map (Int.castRingHom ℚ)) hq₀_eq
    rw [hq₀, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] at h1
    have hcn : (q₀.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcont_ne
    have h2 : Polynomial.C ((q₀.content : ℚ)⁻¹) * (Polynomial.C (c : ℚ) * g) =
        Polynomial.C ((q₀.content : ℚ)⁻¹) *
          (Polynomial.C (q₀.content : ℚ) * q.map (Int.castRingHom ℚ)) := congrArg _ h1
    rw [← mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcn, map_one, one_mul,
      inv_mul_eq_div] at h2
    exact h2.symm
  have hq_dvd_rat : q.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [hq_map_eq]
    have hu : IsUnit (Polynomial.C ((c : ℚ) / (q₀.content : ℚ))) := by
      have hne : (c : ℚ) / (q₀.content : ℚ) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr hcont_ne)
      refine isUnit_iff_exists_inv.mpr ⟨Polynomial.C (((c : ℚ) / (q₀.content : ℚ))⁻¹), ?_⟩
      rw [← map_mul, mul_inv_cancel₀ hne, map_one]
    exact (associated_unit_mul_left g _ hu).dvd_iff_dvd_left.mpr hdvd
  have hq_dvd : q ∣ f :=
    hq_prim.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hq_dvd_rat
  rcases hq_dvd with ⟨r, hr⟩
  have hlead_mul : q.leadingCoeff * r.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul] at this
    exact this.symm
  have hlead_unit : q.leadingCoeff = 1 ∨ q.leadingCoeff = -1 :=
    Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨r.leadingCoeff, hlead_mul⟩)
  let p : Polynomial ℤ := Polynomial.C q.leadingCoeff * q
  have hp_sq : q.leadingCoeff * q.leadingCoeff = 1 := by
    rcases hlead_unit with h1 | h1 <;> simp [h1]
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic]
    have hdeg : p.natDegree = q.natDegree := by
      refine Polynomial.natDegree_C_mul ?_
      rcases hlead_unit with h1 | h1 <;> omega
    rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_C_mul]
    exact hp_sq
  have hp_dvd : p ∣ f := by
    refine ⟨Polynomial.C q.leadingCoeff * r, ?_⟩
    calc f = q * r := hr
      _ = Polynomial.C (q.leadingCoeff * q.leadingCoeff) * (q * r) := by
          rw [hp_sq, map_one, one_mul]
      _ = (Polynomial.C q.leadingCoeff * q) * (Polynomial.C q.leadingCoeff * r) := by
          rw [map_mul]; ring
  have hp_map : p.map (Int.castRingHom ℚ) = g := by
    have h1 : p.map (Int.castRingHom ℚ) =
        Polynomial.C ((q.leadingCoeff : ℚ) * ((c : ℚ) / (q₀.content : ℚ))) * g := by
      simp only [p, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, hq_map_eq,
        ← mul_assoc, ← map_mul]
    have hlc := congrArg Polynomial.leadingCoeff h1
    rw [(hp_monic.map (Int.castRingHom ℚ)).leadingCoeff, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, hg.leadingCoeff, mul_one] at hlc
    rw [h1, ← hlc, map_one, one_mul]
  exact ⟨p, hp_monic, hp_map, hp_dvd⟩

private lemma exists_monic_irreducible_list :
    ∀ n : ℕ, ∀ f : Polynomial ℤ, f.Monic → f.natDegree = n → 1 ≤ n →
      ∃ L : List (Polynomial ℤ),
        (∀ p ∈ L, p.Monic ∧ Irreducible (p.map (Int.castRingHom ℚ)) ∧ 1 ≤ p.natDegree) ∧
        f = L.prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hdeg hn
    let fℚ := f.map (Int.castRingHom ℚ)
    have hfℚ_monic : fℚ.Monic := hf.map (Int.castRingHom ℚ)
    have hfℚ_deg : fℚ.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
    by_cases hirr : Irreducible fℚ
    · exact ⟨[f], fun p hp ↦ by
        rcases List.mem_singleton.mp hp with rfl
        exact ⟨hf, hirr, by omega⟩, by simp⟩
    · have hnotunit : ¬ IsUnit fℚ := by
        intro hu
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        omega
      have hreducible : ∃ g₁ g₂ : Polynomial ℚ, fℚ = g₁ * g₂ ∧ ¬ IsUnit g₁ ∧ ¬ IsUnit g₂ := by
        by_contra hall
        push Not at hall
        exact hirr ⟨hnotunit, fun a b hab ↦ by
          by_contra hnb
          push Not at hnb
          exact hnb.2 (hall a b hab hnb.1)⟩
      obtain ⟨g₁, g₂, hg_eq, hg₁_nu, hg₂_nu⟩ := hreducible
      have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hfℚ_monic.ne_zero (by rw [hg_eq, h0, zero_mul])
      have hg₂_ne : g₂ ≠ 0 := fun h0 ↦ hfℚ_monic.ne_zero (by rw [hg_eq, h0, mul_zero])
      have hg₁_deg : 1 ≤ g₁.natDegree := by
        by_contra h0
        have hd0 : g₁.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg₁_nu hg₁_ne
        have hc0 : g₁.coeff 0 ≠ 0 := fun h ↦ hg₁_ne (by simp [h])
        exact hg₁_nu (isUnit_iff_exists_inv.mpr ⟨Polynomial.C (g₁.coeff 0)⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
      have hg₂_deg : 1 ≤ g₂.natDegree := by
        by_contra h0
        have hd0 : g₂.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hg₂_nu hg₂_ne
        have hc0 : g₂.coeff 0 ≠ 0 := fun h ↦ hg₂_ne (by simp [h])
        exact hg₂_nu (isUnit_iff_exists_inv.mpr ⟨Polynomial.C (g₂.coeff 0)⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
      let g₁' := Polynomial.C g₁.leadingCoeff⁻¹ * g₁
      have hg₁'_monic : g₁'.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₁_ne)]
      have hg₁'_dvd : g₁' ∣ fℚ := by
        refine ⟨Polynomial.C g₁.leadingCoeff * g₂, ?_⟩
        rw [hg_eq]
        calc g₁ * g₂ = (Polynomial.C (g₁.leadingCoeff⁻¹ * g₁.leadingCoeff)) * (g₁ * g₂) := by
              rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₁_ne), map_one, one_mul]
          _ = (Polynomial.C g₁.leadingCoeff⁻¹ * g₁) * (Polynomial.C g₁.leadingCoeff * g₂) := by
              rw [map_mul]; ring
      obtain ⟨p₁, hp₁_monic, hp₁_map, ⟨p₂, hp_eq⟩⟩ := monic_factor_of_rat_dvd hf hg₁'_monic hg₁'_dvd
      have hp₂_monic : p₂.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hp_eq
        rw [hf.leadingCoeff, Polynomial.leadingCoeff_mul, hp₁_monic.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hp₁_deg : p₁.natDegree = g₁.natDegree := by
        have h1 : p₁.natDegree = g₁'.natDegree := by
          rw [← hp₁_map, Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
        have hlc_ne : g₁.leadingCoeff⁻¹ ≠ 0 :=
          inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg₁_ne)
        rw [h1, Polynomial.natDegree_C_mul hlc_ne]
      have hdeg_sum : p₁.natDegree + p₂.natDegree = n := by
        have := congrArg Polynomial.natDegree hp_eq
        rw [hdeg, hp₁_monic.natDegree_mul hp₂_monic] at this
        exact this.symm
      have hdeg_g : g₁.natDegree + g₂.natDegree = n := by
        have := congrArg Polynomial.natDegree hg_eq
        rw [hfℚ_deg, Polynomial.natDegree_mul hg₁_ne hg₂_ne] at this
        exact this.symm
      have hp₂_deg : p₂.natDegree = g₂.natDegree := by omega
      obtain ⟨L₁, hL₁, hp₁_prod⟩ := ih p₁.natDegree (by omega) p₁ hp₁_monic rfl (by omega)
      obtain ⟨L₂, hL₂, hp₂_prod⟩ := ih p₂.natDegree (by omega) p₂ hp₂_monic rfl (by omega)
      refine ⟨L₁ ++ L₂, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact hL₁ p h1
        · exact hL₂ p h2
      · rw [List.prod_append, ← hp₁_prod, ← hp₂_prod, hp_eq]

/-- Every monic `f : Polynomial ℤ` of positive degree factors into distinct monic irreducibles
over `ℚ` with positive multiplicities. -/
theorem exists_monic_irreducible_factorization {f : Polynomial ℤ} (hf : f.Monic)
    (hd : 1 ≤ f.natDegree) :
    ∃ factors : List (Polynomial ℤ × ℕ),
      (∀ pe ∈ factors,
        pe.1.Monic ∧ Irreducible (pe.1.map (Int.castRingHom ℚ)) ∧
          1 ≤ pe.1.natDegree ∧ 1 ≤ pe.2) ∧
      (factors.map Prod.fst).Nodup ∧
      f = (factors.map fun pe ↦ pe.1 ^ pe.2).prod := by
  obtain ⟨L, hL, hfL⟩ := exists_monic_irreducible_list f.natDegree f hf rfl hd
  classical
  let dedupL := L.dedup
  let factors : List (Polynomial ℤ × ℕ) := dedupL.map fun p ↦ (p, L.count p)
  refine ⟨factors, ?_, ?_, ?_⟩
  · intro pe hpe
    rcases List.mem_map.mp hpe with ⟨p, hp, rfl⟩
    have hpL : p ∈ L := List.mem_dedup.mp hp
    obtain ⟨hm, hi, hdeg⟩ := hL p hpL
    exact ⟨hm, hi, hdeg, List.count_pos_iff.mpr hpL⟩
  · have hmap : factors.map Prod.fst = dedupL := by simp [factors, Function.comp_def]
    rw [hmap]
    exact List.nodup_dedup L
  · rw [hfL]
    have hprod : (factors.map fun pe ↦ pe.1 ^ pe.2).prod =
        (dedupL.map fun p ↦ p ^ L.count p).prod := by
      simp [factors, Function.comp_def]
    rw [hprod]
    have h1 : (L : Multiset (Polynomial ℤ)).prod =
        ∏ p ∈ (L : Multiset (Polynomial ℤ)).toFinset, p ^ Multiset.count p L :=
      Finset.prod_multiset_count _
    have h2 : (dedupL.map fun p ↦ p ^ L.count p).prod =
        ∏ p ∈ dedupL.toFinset, p ^ L.count p := by
      rw [Finset.prod_eq_multiset_prod]
      have hval : dedupL.toFinset.val = (dedupL : Multiset (Polynomial ℤ)) :=
        Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr (List.nodup_dedup L))
      rw [hval]
      simp
    have h3 : dedupL.toFinset = (L : Multiset (Polynomial ℤ)).toFinset := by
      ext p; simp [dedupL]
    rw [h2, h3]
    simpa only [Multiset.prod_coe, Multiset.coe_count] using h1

private lemma monic_list_prod_monic {ps : List (Polynomial ℤ)} (hps : ∀ p ∈ ps, p.Monic) :
    ps.prod.Monic := by
  induction ps with
  | nil => simp [Polynomial.monic_one]
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (hps p (by simp)).mul (ih fun q hq ↦ hps q (by simp [hq]))

private lemma isCoprime_of_distinct_monic_irreducibles {p : Polynomial ℤ} {ps : List (Polynomial ℤ)}
    (hp : p.Monic) (hpi : Irreducible (p.map (Int.castRingHom ℚ)))
    (hps : ∀ q ∈ ps, q.Monic ∧ Irreducible (q.map (Int.castRingHom ℚ)))
    (hnot : p ∉ ps) :
    IsCoprime (p.map (Int.castRingHom ℚ)) (ps.prod.map (Int.castRingHom ℚ)) := by
  induction ps with
  | nil => simp [isCoprime_one_right]
  | cons q ps ih =>
    rw [List.prod_cons, Polynomial.map_mul]
    have hq := hps q (by simp)
    have hpq_ne : p ≠ q := fun h ↦ hnot (by simp [h])
    have hcop_q : IsCoprime (p.map (Int.castRingHom ℚ)) (q.map (Int.castRingHom ℚ)) := by
      refine hpi.coprime_iff_not_dvd.mpr fun hdvd ↦ hpq_ne ?_
      rcases hq.2.dvd_iff.mp hdvd with hu | hassoc
      · exact (hpi.not_isUnit hu).elim
      · have heq := Polynomial.eq_of_monic_of_associated (hp.map (Int.castRingHom ℚ))
          (hq.1.map (Int.castRingHom ℚ)) hassoc.symm
        exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective heq
    exact hcop_q.mul_right (ih (fun r hr ↦ hps r (by simp [hr])) (fun h ↦ hnot (by simp [h])))

/-- Integral Bézout witness for coprime monic integer polynomials over `ℚ`. -/
theorem exists_bezout_coprime_monic {p g : Polynomial ℤ}
    (hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ))) :
    ∃ (s t : Polynomial ℤ) (c : ℕ), 1 ≤ c ∧ s * p + t * g = Polynomial.C (c : ℤ) := by
  rcases hcop with ⟨sℚ, tℚ, hst⟩
  obtain ⟨c₁, s₁, hc₁, hs₁⟩ := clear_denominators_poly sℚ
  obtain ⟨c₂, t₂, hc₂, ht₂⟩ := clear_denominators_poly tℚ
  refine ⟨Polynomial.C (c₂ : ℤ) * s₁, Polynomial.C (c₁ : ℤ) * t₂, c₁ * c₂,
    Nat.mul_pos hc₁ hc₂, ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
    hs₁, ht₂, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  calc Polynomial.C (c₂ : ℚ) * (Polynomial.C (c₁ : ℚ) * sℚ) * p.map (Int.castRingHom ℚ) +
        Polynomial.C (c₁ : ℚ) * (Polynomial.C (c₂ : ℚ) * tℚ) * g.map (Int.castRingHom ℚ)
      = Polynomial.C ((c₁ : ℚ) * (c₂ : ℚ)) *
          (sℚ * p.map (Int.castRingHom ℚ) + tℚ * g.map (Int.castRingHom ℚ)) := by
        rw [map_mul]; ring
    _ = Polynomial.C ((c₁ : ℚ) * (c₂ : ℚ)) := by rw [hst, mul_one]

/-- Integral Bézout witness for the product of distinct monic irreducibles over `ℚ`. -/
theorem exists_bezout_squarefree {ps : List (Polynomial ℤ)}
    (hps : ∀ p ∈ ps, p.Monic ∧ Irreducible (p.map (Int.castRingHom ℚ)))
    (hnodup : ps.Nodup) :
    ∃ (a b : Polynomial ℤ) (c : ℕ), 1 ≤ c ∧
      a * ps.prod + b * Polynomial.derivative ps.prod = Polynomial.C (c : ℤ) := by
  have hsep : (ps.prod.map (Int.castRingHom ℚ)).Separable := by
    induction ps with
    | nil => simp [Polynomial.separable_one]
    | cons p ps ih =>
      rw [List.nodup_cons] at hnodup
      rw [List.prod_cons, Polynomial.map_mul]
      have hp := hps p (by simp)
      have hps' : ∀ q ∈ ps, q.Monic ∧ Irreducible (q.map (Int.castRingHom ℚ)) :=
        fun q hq ↦ hps q (by simp [hq])
      exact hp.2.separable.mul (ih hps' hnodup.2)
        (isCoprime_of_distinct_monic_irreducibles hp.1 hp.2 hps' hnodup.1)
  have hcop : IsCoprime (ps.prod.map (Int.castRingHom ℚ))
      ((Polynomial.derivative ps.prod).map (Int.castRingHom ℚ)) := by
    rw [← Polynomial.derivative_map]
    exact hsep
  exact exists_bezout_coprime_monic hcop

end MonicFactorization

section DirichletOrderUnits

private lemma eval_conj_int_poly (q : Polynomial ℤ) (z : ℂ) :
    Polynomial.eval (star z) (q.map (Int.castRingHom ℂ)) =
      star (Polynomial.eval z (q.map (Int.castRingHom ℂ))) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add, star_add, ih₁, ih₂]
  | monomial k a =>
    simp [Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma norm_eval_conj_int_poly (q : Polynomial ℤ) (z : ℂ) :
    ‖Polynomial.eval (star z) (q.map (Int.castRingHom ℂ))‖ =
      ‖Polynomial.eval z (q.map (Int.castRingHom ℂ))‖ := by
  rw [eval_conj_int_poly, norm_star]

private lemma exists_order_units_single {p : Polynomial ℤ} (hp : p.Monic)
    [hp_irr : Fact (Irreducible (p.map (Int.castRingHom ℚ)))] :
    ∃ (reals : List ℝ) (cx : List ℂ),
      (∀ z ∈ cx, 0 < z.im) ∧
      (reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star).Nodup ∧
      reals.length + 2 * cx.length = p.natDegree ∧
      (∀ x ∈ reals, Polynomial.eval (x : ℂ) (p.map (Int.castRingHom ℂ)) = 0) ∧
      (∀ z ∈ cx, Polynomial.eval z (p.map (Int.castRingHom ℂ)) = 0) ∧
      1 ≤ reals.length + cx.length ∧
      let places := (reals.map ((↑) : ℝ → ℂ) ++ cx).tail
      ∃ units : Fin places.length → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ,
        (∀ i, (units i).1 * (units i).2.1 = 1 + (units i).2.2 * p) ∧
        (_root_.Matrix.of fun (i j : Fin places.length) ↦
          Real.log ‖Polynomial.eval (places[j])
            ((units i).1.map (Int.castRingHom ℂ))‖).det ≠ 0 := by
  classical
  let pℚ : Polynomial ℚ := p.map (Int.castRingHom ℚ)
  let pℂ : Polynomial ℂ := p.map (Int.castRingHom ℂ)
  let K := AdjoinRoot pℚ
  let α : K := AdjoinRoot.root pℚ
  have hα_int : IsIntegral ℤ α := by
    refine ⟨p, hp, ?_⟩
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ]
    change Polynomial.aeval (AdjoinRoot.root pℚ) pℚ = 0
    exact AdjoinRoot.aeval_eq pℚ ▸ AdjoinRoot.mk_self
  let αO : NumberField.RingOfIntegers K := ⟨α, hα_int⟩
  have hval_aeval : ∀ r : Polynomial ℤ,
      ((Polynomial.aeval αO r : NumberField.RingOfIntegers K) : K) =
        AdjoinRoot.mk pℚ (r.map (Int.castRingHom ℚ)) := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add r₁ r₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Int.coe_castRingHom,
        ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      change algebraMap (NumberField.RingOfIntegers K) K
          (algebraMap ℤ (NumberField.RingOfIntegers K) a * αO ^ k) = _
      rw [map_mul, map_pow]
      simp only [algebraMap_int_eq, eq_intCast, map_intCast, mul_eq_mul_left_iff, Int.cast_eq_zero]
      left; rfl
  -- Find m ≥ 1 such that m • 𝓞 K ⊆ ℤ[α]
  let b := NumberField.RingOfIntegers.basis K
  have hbasis_rep : ∀ i, ∃ g : Polynomial ℚ, AdjoinRoot.mk pℚ g = (b i : K) := fun i ↦
    AdjoinRoot.mk_surjective (b i : K)
  choose g_b hg_b using hbasis_rep
  have hclear_b : ∀ i, ∃ (c : ℕ) (q : Polynomial ℤ), 1 ≤ c ∧
      q.map (Int.castRingHom ℚ) = Polynomial.C (c : ℚ) * g_b i :=
    fun i ↦ clear_denominators_poly (g_b i)
  choose c_b q_b hc_b hq_b using hclear_b
  let m : ℕ := ∏ i, c_b i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ hc_b i
  have hm_mem : ∀ x : NumberField.RingOfIntegers K,
      ∃ q : Polynomial ℤ, Polynomial.aeval αO q = (m : NumberField.RingOfIntegers K) * x := by
    intro x
    let coeff := b.repr x
    let q : Polynomial ℤ :=
      ∑ i, Polynomial.C (coeff i * ((m / c_b i : ℕ) : ℤ)) * q_b i
    refine ⟨q, ?_⟩
    apply Subtype.ext
    change ((Polynomial.aeval αO q : NumberField.RingOfIntegers K) : K) =
      algebraMap (NumberField.RingOfIntegers K) K ((m : NumberField.RingOfIntegers K) * x)
    rw [hval_aeval]
    have hx_sum : (x : K) = ∑ i, (coeff i : K) * (b i : K) := by
      have h1 := b.sum_repr x
      have h2 := congrArg (fun y : NumberField.RingOfIntegers K ↦ (y : K)) h1
      simpa [coeff, zsmul_eq_mul] using h2.symm
    rw [map_mul, map_natCast]
    change _ = (m : K) * (x : K)
    rw [hx_sum, Finset.mul_sum]
    simp only [q, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom,
      map_sum, map_mul, hq_b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdvd : c_b i ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul_c : ((m / c_b i : ℕ) : K) * (c_b i : K) = (m : K) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C, hg_b i,
      map_intCast, map_intCast, Int.cast_natCast, map_natCast]
    calc (coeff i : K) * ((m / c_b i : ℕ) : K) * ((c_b i : K) * (b i : K))
        = (((m / c_b i : ℕ) : K) * (c_b i : K)) * ((coeff i : K) * (b i : K)) := by ring
      _ = (m : K) * ((coeff i : K) * (b i : K)) := by rw [hmul_c]
  -- Quotient 𝓞 K / (m) is finite
  let I : Ideal (NumberField.RingOfIntegers K) := Ideal.span {(m : NumberField.RingOfIntegers K)}
  have hI_ne : I ≠ ⊥ := by
    intro hbot
    have hm0 : (m : NumberField.RingOfIntegers K) = 0 := by
      have hmem : (m : NumberField.RingOfIntegers K) ∈ I := Ideal.subset_span rfl
      rwa [hbot, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr (by omega) : (m : NumberField.RingOfIntegers K) ≠ 0) hm0
  have hfinQ : Finite (NumberField.RingOfIntegers K ⧸ I) :=
    Ring.HasFiniteQuotients.finiteQuotient hI_ne
  let _ : Fintype (NumberField.RingOfIntegers K ⧸ I) := Fintype.ofFinite _
  let N : ℕ := Fintype.card ((NumberField.RingOfIntegers K ⧸ I)ˣ)
  have hN_pos : 0 < N := Fintype.card_pos
  have hunit_lift : ∀ u : (NumberField.RingOfIntegers K)ˣ,
      ∃ U V Q : Polynomial ℤ, U * V = 1 + Q * p ∧
        Polynomial.aeval αO U = (u : NumberField.RingOfIntegers K) ^ N := by
    intro u
    have hpow_one : ∀ w : (NumberField.RingOfIntegers K)ˣ,
        ∃ P : Polynomial ℤ, Polynomial.aeval αO P = (w : NumberField.RingOfIntegers K) ^ N := by
      intro w
      let wQ : (NumberField.RingOfIntegers K ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom w
      have hwQ : wQ ^ N = 1 := pow_card_eq_one
      have hmk : Ideal.Quotient.mk I ((w : NumberField.RingOfIntegers K) ^ N - 1) = 0 := by
        rw [map_sub, map_pow, map_one]
        have hval := congrArg Units.val hwQ
        simpa [wQ] using sub_eq_zero.mpr hval
      have hmem : (w : NumberField.RingOfIntegers K) ^ N - 1 ∈ I :=
        Ideal.Quotient.eq_zero_iff_mem.mp hmk
      rcases Ideal.mem_span_singleton.mp hmem with ⟨y, hy⟩
      obtain ⟨qy, hqy⟩ := hm_mem y
      refine ⟨1 + qy, ?_⟩
      rw [map_add, map_one, hqy, ← hy]
      ring
    obtain ⟨U, hU⟩ := hpow_one u
    obtain ⟨V, hV⟩ := hpow_one u⁻¹
    have hUV_zero : AdjoinRoot.mk pℚ ((U * V - 1).map (Int.castRingHom ℚ)) = 0 := by
      rw [← hval_aeval]
      have hsub : Polynomial.aeval αO (U * V - 1) = 0 := by
        rw [map_sub, map_mul, map_one, hU, hV, ← mul_pow]
        simp
      rw [hsub]
      rfl
    have hpℚ_dvd : pℚ ∣ (U * V - 1).map (Int.castRingHom ℚ) :=
      AdjoinRoot.mk_eq_zero.mp hUV_zero
    have hp_dvd : p ∣ U * V - 1 :=
      hp.isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hpℚ_dvd
    rcases hp_dvd with ⟨Q, hQ⟩
    exact ⟨U, V, Q, by rw [mul_comm Q p, ← hQ]; ring, hU⟩
  -- Bijection between InfinitePlace K and roots of pℂ with im ≥ 0
  let zOfPlace : NumberField.InfinitePlace K → ℂ := fun w ↦
    let z := w.embedding α
    if 0 ≤ z.im then z else star z
  have hev_emb : ∀ (w : NumberField.InfinitePlace K) (q : Polynomial ℤ),
      w.embedding (AdjoinRoot.mk pℚ (q.map (Int.castRingHom ℚ))) =
        Polynomial.eval (w.embedding α) (q.map (Int.castRingHom ℂ)) := fun w q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial k a =>
      have hmk : AdjoinRoot.mk pℚ (Polynomial.monomial k (a : ℚ)) =
          (a : K) * α ^ k := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X]
        simp [α]
      rw [Polynomial.map_monomial, Int.coe_castRingHom, hmk, map_mul, map_pow, map_intCast,
        Polynomial.map_monomial, Polynomial.eval_monomial]
      simp
  have hz_root : ∀ w : NumberField.InfinitePlace K, Polynomial.eval (zOfPlace w) pℂ = 0 := by
    intro w
    have h0 : Polynomial.eval (w.embedding α) pℂ = 0 := by
      have h1 := hev_emb w p
      change w.embedding (AdjoinRoot.mk pℚ pℚ) = Polynomial.eval (w.embedding α) pℂ at h1
      rw [AdjoinRoot.mk_self, map_zero] at h1
      exact h1.symm
    dsimp only [zOfPlace]
    split_ifs with him
    · exact h0
    · rw [eval_conj_int_poly, h0, star_zero]
  have hz_im_nonneg : ∀ w : NumberField.InfinitePlace K, 0 ≤ (zOfPlace w).im := by
    intro w
    dsimp only [zOfPlace]
    split_ifs with him
    · exact him
    · simp only [Complex.star_def, Complex.conj_im]; linarith
  have hz_isReal : ∀ w : NumberField.InfinitePlace K, w.IsReal ↔ (zOfPlace w).im = 0 := by
    intro w
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
    constructor
    · intro hconj
      have h1 : star (w.embedding α) = w.embedding α := by
        have := RingHom.congr_fun hconj α
        simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using this
      have him0 : (w.embedding α).im = 0 := by
        have := congrArg Complex.im h1
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith
      simp [zOfPlace, him0]
    · intro him0
      have h1 : (w.embedding α).im = 0 := by
        dsimp only [zOfPlace] at him0
        split_ifs at him0 with hle
        · exact him0
        · simp only [Complex.star_def, Complex.conj_im] at him0; linarith
      have hstar : star (w.embedding α) = w.embedding α := Complex.ext rfl (by simp [h1])
      apply AdjoinRoot.ringHom_ext
      · ext q
        change star (w.embedding (algebraMap ℚ K q)) = w.embedding (algebraMap ℚ K q)
        have hq : w.embedding (algebraMap ℚ K q) = (q : ℂ) :=
          map_ratCast (w.embedding.comp (algebraMap ℚ K)) q
        rw [hq]; simp
      · simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using hstar
  have hz_eval_norm : ∀ (w : NumberField.InfinitePlace K) (q : Polynomial ℤ),
      w (Polynomial.aeval αO q : K) =
        ‖Polynomial.eval (zOfPlace w) (q.map (Int.castRingHom ℂ))‖ := by
    intro w q
    rw [← NumberField.InfinitePlace.norm_embedding_eq, hval_aeval, hev_emb]
    dsimp only [zOfPlace]
    split_ifs with him
    · rfl
    · exact (norm_eval_conj_int_poly q _).symm
  have hz_inj : Function.Injective zOfPlace := by
    intro w₁ w₂ heq
    have hcase : w₁.embedding α = w₂.embedding α ∨ star (w₁.embedding α) = w₂.embedding α := by
      dsimp only [zOfPlace] at heq
      split_ifs at heq with h1 h2 h2
      · exact Or.inl heq
      · exact Or.inr (by rw [heq, star_star])
      · exact Or.inr heq
      · exact Or.inl (star_injective heq)
    have hmk : NumberField.InfinitePlace.mk w₁.embedding =
        NumberField.InfinitePlace.mk w₂.embedding := by
      rw [NumberField.InfinitePlace.mk_eq_iff]
      rcases hcase with h1 | h1
      · left
        apply AdjoinRoot.ringHom_ext
        · ext q
          have hq : algebraMap ℚ K q = (q : K) := rfl
          change w₁.embedding (algebraMap ℚ K q) = w₂.embedding (algebraMap ℚ K q)
          rw [hq, map_ratCast, map_ratCast]
        · exact h1
      · right
        apply AdjoinRoot.ringHom_ext
        · ext q
          have hq : algebraMap ℚ K q = (q : K) := rfl
          change star (w₁.embedding (algebraMap ℚ K q)) = w₂.embedding (algebraMap ℚ K q)
          rw [hq, map_ratCast, map_ratCast, star_ratCast]
        · simpa [NumberField.ComplexEmbedding.conjugate_coe_eq] using h1
    simpa only [NumberField.InfinitePlace.mk_embedding] using hmk
  -- Enumerate real and complex places
  let realPlaces : List (NumberField.InfinitePlace K) :=
    (Finset.univ.filter fun w : NumberField.InfinitePlace K ↦ w.IsReal).toList
  let cxPlaces : List (NumberField.InfinitePlace K) :=
    (Finset.univ.filter fun w : NumberField.InfinitePlace K ↦ ¬ w.IsReal).toList
  let allPlaces : List (NumberField.InfinitePlace K) := realPlaces ++ cxPlaces
  have hall_nodup : allPlaces.Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro w hw1 v hw2 heq
    rw [← heq] at hw2
    have h1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hw1)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_toList.mp hw2)).2
    exact h2 h1
  have hall_mem : ∀ w : NumberField.InfinitePlace K, w ∈ allPlaces := by
    intro w
    by_cases h : w.IsReal
    · exact List.mem_append_left _
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact List.mem_append_right _
        (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hall_len : allPlaces.length = Fintype.card (NumberField.InfinitePlace K) := by
    have hto : allPlaces.toFinset = Finset.univ := by
      ext w; simp [hall_mem]
    rw [← List.toFinset_card_of_nodup hall_nodup, hto, Finset.card_univ]
  have hcard_pos : 0 < allPlaces.length := by
    rw [hall_len]
    have : Nonempty (NumberField.InfinitePlace K) := inferInstance
    exact Fintype.card_pos
  let reals : List ℝ := realPlaces.map fun w ↦ (zOfPlace w).re
  let cx : List ℂ := cxPlaces.map zOfPlace
  have hreals_coe : reals.map ((↑) : ℝ → ℂ) = realPlaces.map zOfPlace := by
    rw [List.map_map]
    refine List.map_congr_left fun w hw ↦ ?_
    have hreal : w.IsReal := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
    have him0 : (zOfPlace w).im = 0 := (hz_isReal w).mp hreal
    exact Complex.ext rfl (by simp [him0])
  have hcx_pos : ∀ z ∈ cx, 0 < z.im := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
    have hnr : ¬ w.IsReal := (Finset.mem_filter.mp (Finset.mem_toList.mp hw)).2
    have hne0 : (zOfPlace w).im ≠ 0 := fun h ↦ hnr ((hz_isReal w).mpr h)
    exact lt_of_le_of_ne (hz_im_nonneg w) hne0.symm
  have hroots_nodup : (reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star).Nodup := by
    rw [hreals_coe]
    have h1 : (realPlaces.map zOfPlace ++ cx).Nodup := by
      rw [show realPlaces.map zOfPlace ++ cx = allPlaces.map zOfPlace by simp [allPlaces, cx]]
      exact hall_nodup.map hz_inj
    have h2 : (cx.map star).Nodup := by
      have hcx_nd : cx.Nodup := (Finset.nodup_toList _).map hz_inj
      exact hcx_nd.map star_injective
    refine List.nodup_append.mpr ⟨h1, h2, ?_⟩
    intro z hz1 z' hz2 heq
    rw [← heq] at hz2
    rcases List.mem_map.mp hz2 with ⟨w, hw, hwz⟩
    have him_neg : z.im < 0 := by
      have hpos := hcx_pos w hw
      rw [← hwz]
      simp only [Complex.star_def, Complex.conj_im]; linarith
    have him_nn : 0 ≤ z.im := by
      have hm : z ∈ allPlaces.map zOfPlace := by simpa [allPlaces, cx] using hz1
      rcases List.mem_map.mp hm with ⟨v, _, hv⟩
      rw [← hv]
      exact hz_im_nonneg v
    linarith
  have hdeg_eq : reals.length + 2 * cx.length = p.natDegree := by
    have hnr : reals.length = NumberField.InfinitePlace.nrRealPlaces K := by
      simp [reals, realPlaces, NumberField.InfinitePlace.nrRealPlaces, Fintype.card_subtype]
    have hnc : cx.length = NumberField.InfinitePlace.nrComplexPlaces K := by
      simp only [cx, cxPlaces, List.length_map, Finset.length_toList,
        NumberField.InfinitePlace.nrComplexPlaces, Fintype.card_subtype]
      congr 1
      ext w
      simp [NumberField.InfinitePlace.not_isReal_iff_isComplex]
    have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    have hfr : Module.finrank ℚ K = p.natDegree := by
      let hpb := AdjoinRoot.powerBasis hp_irr.out.ne_zero
      rw [hpb.finrank, AdjoinRoot.powerBasis_dim,
        Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
    linarith
  have hreals_root : ∀ x ∈ reals, Polynomial.eval (x : ℂ) pℂ = 0 := by
    intro x hx
    have hmem : (x : ℂ) ∈ reals.map ((↑) : ℝ → ℂ) := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hreals_coe] at hmem
    rcases List.mem_map.mp hmem with ⟨w, _, hw⟩
    rw [← hw]
    exact hz_root w
  have hcx_root : ∀ z ∈ cx, Polynomial.eval z pℂ = 0 := by
    intro z hz
    rcases List.mem_map.mp hz with ⟨w, _, rfl⟩
    exact hz_root w
  have hlen_pos : 1 ≤ reals.length + cx.length := by
    have : reals.length + cx.length = allPlaces.length := by simp [reals, cx, allPlaces]
    omega
  -- Build fundamental units lifted to ℤ[X]/(p)
  let places := (reals.map ((↑) : ℝ → ℂ) ++ cx).tail
  have hplaces_eq : places = (allPlaces.tail).map zOfPlace := by
    simp [places, hreals_coe, cx, allPlaces, List.map_tail]
  have hplaces_len : places.length = NumberField.Units.rank K := by
    rw [hplaces_eq, List.length_map, List.length_tail, hall_len, NumberField.Units.rank]
  cases hall_eq : allPlaces with
  | nil => simp [hall_eq] at hcard_pos
  | cons w₀ tailPlaces =>
    have htail_len : tailPlaces.length = NumberField.Units.rank K := by
      have h1 := congrArg List.length hall_eq
      rw [List.length_cons, hall_len] at h1
      simp only [NumberField.Units.rank]
      omega
    have htail_nodup : tailPlaces.Nodup := (hall_eq ▸ hall_nodup).of_cons
    have hw₀_not_mem : w₀ ∉ tailPlaces := (List.nodup_cons.mp (hall_eq ▸ hall_nodup)).1
    have htail_ne : ∀ w ∈ tailPlaces, w ≠ w₀ := fun w hw h ↦ hw₀_not_mem (h ▸ hw)
    let toTail : Fin (NumberField.Units.rank K) → {w : NumberField.InfinitePlace K // w ≠ w₀} :=
      fun j ↦ ⟨tailPlaces[j]'(by omega), htail_ne _ (List.getElem_mem _)⟩
    have htoTail_bij : Function.Bijective toTail := by
      refine (Fintype.bijective_iff_injective_and_card toTail).mpr ⟨?_, ?_⟩
      · intro i j hij
        have heq : tailPlaces[i]'(by omega) = tailPlaces[j]'(by omega) := congrArg Subtype.val hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff htail_nodup).mp heq)
      · rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq w₀,
          NumberField.Units.rank]
    let e : {w : NumberField.InfinitePlace K // w ≠ w₀} ≃ Fin (NumberField.Units.rank K) :=
      (Equiv.ofBijective toTail htoTail_bij).symm
    let fund := NumberField.Units.fundSystem K
    choose U_f V_f Q_f hUV_f hU_f using fun i : Fin (NumberField.Units.rank K) ↦
      hunit_lift (fund i)
    let units : Fin places.length → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ :=
      fun i ↦ (U_f (Fin.cast hplaces_len i), V_f (Fin.cast hplaces_len i),
        Q_f (Fin.cast hplaces_len i))
    refine ⟨reals, cx, hcx_pos, hroots_nodup, hdeg_eq, hreals_root, hcx_root, hlen_pos,
      units, fun i ↦ hUV_f (Fin.cast hplaces_len i), ?_⟩
    have hreg_ne : NumberField.Units.regulator K ≠ 0 := NumberField.Units.regulator_ne_zero K
    have hreg_eq := NumberField.Units.regulator_eq_det K w₀ e
    set M_reg : _root_.Matrix {w // w ≠ w₀} {w // w ≠ w₀} ℝ :=
      _root_.Matrix.of fun i w ↦
        (w.val.mult : ℝ) * Real.log (w.val (fund (e i) : K))
    have hdet_reg_ne : M_reg.det ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hreg_eq
      exact hreg_ne hreg_eq
    set M_log : _root_.Matrix (Fin places.length) (Fin places.length) ℝ :=
      _root_.Matrix.of fun i j ↦
        Real.log ‖Polynomial.eval (places[j]) ((units i).1.map (Int.castRingHom ℂ))‖
    let e_fin : {w // w ≠ w₀} ≃ Fin places.length :=
      e.trans (finCongr hplaces_len.symm)
    have hrel : ∀ i j : Fin places.length,
        (_root_.Matrix.reindex e_fin e_fin M_reg) i j =
          ((e_fin.symm j).val.mult : ℝ) / (N : ℝ) * M_log i j := by
      intro i j
      simp only [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply,
        _root_.Matrix.of_apply, M_reg, M_log]
      have he_i : e (e_fin.symm i) = Fin.cast hplaces_len i := by simp [e_fin]
      have he_j_val : (e_fin.symm j).val = tailPlaces[j]'(by omega) := by
        have h1 : e_fin.symm j = toTail (Fin.cast hplaces_len j) := by simp [e_fin, e]
        rw [h1]
        rfl
      have hplace_j : places[j] = zOfPlace ((e_fin.symm j).val) := by
        have hpl : places = tailPlaces.map zOfPlace := by rw [hplaces_eq, hall_eq]; rfl
        have hidx : (tailPlaces.map zOfPlace)[(j : ℕ)]'(by rw [← hpl]; exact j.isLt) =
            zOfPlace (tailPlaces[(j : ℕ)]'(by omega)) := List.getElem_map _
        rw [he_j_val]
        simpa only [Fin.getElem_fin, hpl] using hidx
      rw [he_i, hplace_j]
      change ((e_fin.symm j).val.mult : ℝ) *
          Real.log ((e_fin.symm j).val (fund (Fin.cast hplaces_len i) : K)) =
        ((e_fin.symm j).val.mult : ℝ) / (N : ℝ) *
          Real.log ‖Polynomial.eval (zOfPlace (e_fin.symm j).val)
            ((U_f (Fin.cast hplaces_len i)).map (Int.castRingHom ℂ))‖
      rw [← hz_eval_norm, hU_f]
      have hcoe : (((fund (Fin.cast hplaces_len i) : NumberField.RingOfIntegers K) ^ N :
          NumberField.RingOfIntegers K) : K) =
          ((fund (Fin.cast hplaces_len i) : K) ^ N) := by simp
      rw [hcoe, map_pow, Real.log_pow]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_ne]
    have hdet_rel : (_root_.Matrix.reindex e_fin e_fin M_reg).det =
        (∏ j : Fin places.length, ((e_fin.symm j).val.mult : ℝ) / (N : ℝ)) * M_log.det := by
      have hmul : _root_.Matrix.reindex e_fin e_fin M_reg =
          M_log * _root_.Matrix.diagonal
            (fun j : Fin places.length ↦ ((e_fin.symm j).val.mult : ℝ) / (N : ℝ)) := by
        ext i j
        rw [_root_.Matrix.mul_diagonal, hrel i j, mul_comm]
      rw [hmul, _root_.Matrix.det_mul, _root_.Matrix.det_diagonal, mul_comm]
    intro hM0
    rw [hM0, mul_zero, _root_.Matrix.det_reindex_self] at hdet_rel
    exact hdet_reg_ne hdet_rel

private lemma lift_unit_coprime_factor_aux {p g f : Polynomial ℤ} (hp : p.Monic) (hg : g.Monic)
    (hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    {e : ℕ} (hdvd_f : f ∣ (p * g) ^ e)
    {U V Q s t : Polynomial ℤ} {c : ℕ} [NeZero c]
    (hbez : s * p + t * g = Polynomial.C (c : ℤ))
    (hUV : U * V = 1 + Q * p) :
    ∃ (M : ℕ) (U' V' Q' : Polynomial ℤ), 1 ≤ M ∧
      U' * V' = 1 + Q' * f ∧ p ∣ U' - U ^ M ∧ g ∣ U' - 1 := by
  let pc : Polynomial (ZMod c) := p.map (Int.castRingHom (ZMod c))
  have hpc_monic : pc.Monic := hp.map (Int.castRingHom (ZMod c))
  let Ac := AdjoinRoot pc
  let pb := AdjoinRoot.powerBasis' hpc_monic
  have hfinAc : Finite Ac := Finite.of_equiv (Fin pb.dim → ZMod c) pb.basis.equivFun.symm.toEquiv
  classical
  let _ : Fintype Ac := Fintype.ofFinite Ac
  let M : ℕ := Fintype.card Acˣ
  have hM_pos : 1 ≤ M := Fintype.card_pos
  let toAc : Polynomial ℤ →+* Ac :=
    (AdjoinRoot.mk pc).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod c)))
  have htoAc_p : toAc p = 0 := by
    change AdjoinRoot.mk pc pc = 0
    exact AdjoinRoot.mk_self
  have htoAc_UV : toAc U * toAc V = 1 := by
    rw [← map_mul, hUV, map_add, map_one, map_mul, htoAc_p, mul_zero, add_zero]
  let uAc : Acˣ := ⟨toAc U, toAc V, htoAc_UV, by rw [mul_comm, htoAc_UV]⟩
  have hlift_mod : ∀ W : Polynomial ℤ, toAc W = 1 →
      ∃ A B : Polynomial ℤ, W - 1 = Polynomial.C (c : ℤ) * A + B * p := by
    intro W hW
    have h0 : AdjoinRoot.mk pc ((W - 1).map (Int.castRingHom (ZMod c))) = 0 := by
      change toAc (W - 1) = 0
      rw [map_sub, map_one, hW, sub_self]
    rcases AdjoinRoot.mk_eq_zero.mp h0 with ⟨Bc, hBc⟩
    let B : Polynomial ℤ :=
      ∑ k ∈ Bc.support, Polynomial.C ((Bc.coeff k).val : ℤ) * Polynomial.X ^ k
    have hB_map : B.map (Int.castRingHom (ZMod c)) = Bc := by
      ext k
      simp only [B, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases hk : k ∈ Bc.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [show k ≠ j from hjk.symm]
        · intro h; exact (h hk).elim
      · rw [Finset.sum_eq_zero]
        · exact (Polynomial.notMem_support_iff.mp hk).symm
        · intro j hj; have hne : k ≠ j := fun h ↦ hk (h ▸ hj); simp [hne]
    let R := W - 1 - B * p
    have hR_map : R.map (Int.castRingHom (ZMod c)) = 0 := by
      simp only [R, Polynomial.map_sub, Polynomial.map_mul, hB_map, hBc]
      ring
    let A : Polynomial ℤ :=
      ∑ k ∈ R.support, Polynomial.C (R.coeff k / (c : ℤ)) * Polynomial.X ^ k
    have hR_eq : R = Polynomial.C (c : ℤ) * A := by
      ext k
      rw [Polynomial.coeff_C_mul]
      simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k ∈ R.support
      · rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, mul_one]
          have hk0 : ((R.coeff k : ℤ) : ZMod c) = 0 := by
            have := congrArg (fun P : Polynomial (ZMod c) ↦ P.coeff k) hR_map
            simpa [Polynomial.coeff_map] using this
          have hdvd : (c : ℤ) ∣ R.coeff k := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hk0
          exact (Int.mul_ediv_cancel' hdvd).symm
        · intro j _ hjk; simp [show k ≠ j from hjk.symm]
        · intro h; exact (h hk).elim
      · rw [Finset.sum_eq_zero]
        · simp [Polynomial.notMem_support_iff.mp hk]
        · intro j hj; have hne : k ≠ j := fun h ↦ hk (h ▸ hj); simp [hne]
    refine ⟨A, B, ?_⟩
    have : W - 1 = R + B * p := by simp [R]
    rw [this, hR_eq]
  have hUM : toAc (U ^ M) = 1 := by
    rw [map_pow]
    have h1 : (uAc ^ M : Acˣ).val = (1 : Acˣ).val :=
      congrArg Units.val (pow_card_eq_one (x := uAc))
    simpa only [M, Units.val_pow_eq_pow_val, Units.val_one] using h1
  have hVM : toAc (V ^ M) = 1 := by
    rw [map_pow]
    have h1 : (uAc⁻¹ ^ M : Acˣ).val = (1 : Acˣ).val :=
      congrArg Units.val (pow_card_eq_one (x := uAc⁻¹))
    have hinv : ((uAc⁻¹ : Acˣ) : Ac) = toAc V := rfl
    simpa only [M, Units.val_pow_eq_pow_val, Units.val_one, hinv] using h1
  obtain ⟨A, B, hAB⟩ := hlift_mod (U ^ M) hUM
  obtain ⟨A', B', hAB'⟩ := hlift_mod (V ^ M) hVM
  let U₁ := 1 + t * g * A
  let V₁ := 1 + t * g * A'
  have hU₁_p : p ∣ U₁ - U ^ M := by
    refine ⟨-(s * A + B), ?_⟩
    have htg : t * g = Polynomial.C (c : ℤ) - s * p := by linear_combination hbez
    have hUM_eq : U ^ M = 1 + Polynomial.C (c : ℤ) * A + B * p := by linear_combination hAB
    simp only [U₁, htg, hUM_eq]
    ring
  have hV₁_p : p ∣ V₁ - V ^ M := by
    refine ⟨-(s * A' + B'), ?_⟩
    have htg : t * g = Polynomial.C (c : ℤ) - s * p := by linear_combination hbez
    have hVM_eq : V ^ M = 1 + Polynomial.C (c : ℤ) * A' + B' * p := by linear_combination hAB'
    simp only [V₁, htg, hVM_eq]
    ring
  have hU₁_g : g ∣ U₁ - 1 := ⟨t * A, by simp only [U₁]; ring⟩
  have hV₁_g : g ∣ V₁ - 1 := ⟨t * A', by simp only [V₁]; ring⟩
  have hUV₁_p : p ∣ U₁ * V₁ - 1 := by
    have h1 : U₁ * V₁ - 1 = (U₁ - U ^ M) * V₁ + U ^ M * (V₁ - V ^ M) + ((U * V) ^ M - 1) := by
      rw [mul_pow]; ring
    rw [h1]
    refine dvd_add (dvd_add (dvd_mul_of_dvd_left hU₁_p _) (dvd_mul_of_dvd_right hV₁_p _)) ?_
    have hpow_dvd : (U * V - 1) ∣ (U * V) ^ M - 1 := by
      simpa using sub_dvd_pow_sub_pow (U * V) 1 M
    exact dvd_trans ⟨Q, by linear_combination hUV⟩ hpow_dvd
  have hUV₁_g : g ∣ U₁ * V₁ - 1 := by
    have h1 : U₁ * V₁ - 1 = (U₁ - 1) * V₁ + (V₁ - 1) := by ring
    rw [h1]
    exact dvd_add (dvd_mul_of_dvd_left hU₁_g _) hV₁_g
  have hpg_dvd : p * g ∣ U₁ * V₁ - 1 := by
    have hrat_p : p.map (Int.castRingHom ℚ) ∣ (U₁ * V₁ - 1).map (Int.castRingHom ℚ) := by
      rcases hUV₁_p with ⟨r, hr⟩; exact ⟨r.map _, by rw [hr, Polynomial.map_mul]⟩
    have hrat_g : g.map (Int.castRingHom ℚ) ∣ (U₁ * V₁ - 1).map (Int.castRingHom ℚ) := by
      rcases hUV₁_g with ⟨r, hr⟩; exact ⟨r.map _, by rw [hr, Polynomial.map_mul]⟩
    have hrat_pg : (p * g).map (Int.castRingHom ℚ) ∣ (U₁ * V₁ - 1).map (Int.castRingHom ℚ) := by
      rw [Polynomial.map_mul]
      exact hcop.mul_dvd hrat_p hrat_g
    exact (hp.mul hg).isPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := ℚ) hrat_pg
  rcases hpg_dvd with ⟨H₁, hH₁⟩
  let V' := V₁ * ∑ j ∈ Finset.range e, (-(H₁ * (p * g))) ^ j
  have hprod_e : U₁ * V' = 1 - (-(H₁ * (p * g))) ^ e := by
    have hUV₁_eq : U₁ * V₁ = 1 - (-(H₁ * (p * g))) := by
      have : U₁ * V₁ - 1 = H₁ * (p * g) := by rw [hH₁, mul_comm]
      linear_combination this
    calc U₁ * V' = (U₁ * V₁) * ∑ j ∈ Finset.range e, (-(H₁ * (p * g))) ^ j := by
          simp only [V']; ring
      _ = (1 - (-(H₁ * (p * g)))) * ∑ j ∈ Finset.range e, (-(H₁ * (p * g))) ^ j := by
          rw [hUV₁_eq]
      _ = 1 - (-(H₁ * (p * g))) ^ e := by
          have := mul_geom_sum (-(H₁ * (p * g))) e
          linear_combination -this
  rcases hdvd_f with ⟨cf, hcf⟩
  refine ⟨M, U₁, V', -((-H₁) ^ e * cf), hM_pos, ?_, hU₁_p, hU₁_g⟩
  rw [hprod_e]
  have hpow : (-(H₁ * (p * g))) ^ e = (-H₁) ^ e * (p * g) ^ e := by
    rw [show -(H₁ * (p * g)) = (-H₁) * (p * g) by ring, mul_pow]
  rw [hpow, hcf]
  ring

private lemma lift_unit_coprime_factor {p g f : Polynomial ℤ} (hp : p.Monic) (hg : g.Monic)
    (hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)))
    {e : ℕ} (hdvd_f : f ∣ (p * g) ^ e)
    {U V Q : Polynomial ℤ} (hUV : U * V = 1 + Q * p) :
    ∃ (M : ℕ) (U' V' Q' : Polynomial ℤ), 1 ≤ M ∧
      U' * V' = 1 + Q' * f ∧ p ∣ U' - U ^ M ∧ g ∣ U' - 1 := by
  obtain ⟨s, t, c, hc, hbez⟩ := exists_bezout_coprime_monic hcop
  exact @lift_unit_coprime_factor_aux p g f hp hg hcop e hdvd_f U V Q s t c ⟨by omega⟩ hbez hUV

end DirichletOrderUnits

section GlobalUnitsExistence

private lemma list_prod_eraseIdx_dvd {ps : List (Polynomial ℤ)} {i : ℕ} (hi : i < ps.length) :
    ps.prod = ps[i] * (ps.eraseIdx i).prod := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [List.prod_cons, List.getElem_cons_succ, List.eraseIdx_cons_succ]
      rw [ih hi]
      ring

private lemma det_reindex_fromBlocks_zero₂₁ {r₁ r₂ : ℕ}
    (M : _root_.Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℝ)
    (A : _root_.Matrix (Fin r₁) (Fin r₁) ℝ)
    (B : _root_.Matrix (Fin r₂) (Fin r₂) ℝ)
    (hTL : ∀ i j : Fin r₁, M (Fin.castAdd r₂ i) (Fin.castAdd r₂ j) = A i j)
    (hTR : ∀ (i : Fin r₁) (j : Fin r₂), M (Fin.castAdd r₂ i) (Fin.natAdd r₁ j) = 0)
    (hBL : ∀ (i : Fin r₂) (j : Fin r₁), M (Fin.natAdd r₁ i) (Fin.castAdd r₂ j) = 0)
    (hBR : ∀ i j : Fin r₂, M (Fin.natAdd r₁ i) (Fin.natAdd r₁ j) = B i j) :
    M.det = A.det * B.det := by
  have heq : M = _root_.Matrix.reindex finSumFinEquiv finSumFinEquiv
      (_root_.Matrix.fromBlocks A 0 0 B) := by
    ext i j
    obtain ⟨si, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨sj, rfl⟩ := finSumFinEquiv.surjective j
    simp only [_root_.Matrix.reindex_apply, _root_.Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    cases si with
    | inl i₁ =>
      cases sj with
      | inl j₁ => simpa [finSumFinEquiv_apply_left] using hTL i₁ j₁
      | inr j₂ => simpa [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hTR i₁ j₂
    | inr i₂ =>
      cases sj with
      | inl j₁ => simpa [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] using hBL i₂ j₁
      | inr j₂ => simpa [finSumFinEquiv_apply_right] using hBR i₂ j₂
  rw [heq, _root_.Matrix.det_reindex_self, _root_.Matrix.det_fromBlocks_zero₂₁]

/-- **Global Factorization & Dirichlet Unit Existence Theorem**: for every monic `f : Polynomial ℤ`
of positive degree, there exist:
- a nodup list `factors` of monic irreducibles `(p_i, e_i)` (`e_i ≥ 1`) with `f = ∏ p_i^{e_i}`,
- an integral Bézout witness `a * f_red + b * f_red' = C c` (`c ≥ 1`) for `f_red = ∏ p_i`,
- for each `p_i`, exact real roots `reals_i` and upper-half-plane roots `cx_i` (`im > 0`) accounting
  for all `deg p_i` roots of `p_i` without repetition, and
- `r = ∑_i (|reals_i| + |cx_i| - 1)` units `(u_t, v_t, q_t)` in `(ℤ[X]/(f))ˣ` whose `r × r`
  logarithmic embedding matrix over the non-omitted places `⋃_i (reals_i ++ cx_i).tail` has
  nonzero determinant. -/
theorem exists_factorization_and_units {f : Polynomial ℤ} (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    ∃ (factors : List (Polynomial ℤ × ℕ)) (a b : Polynomial ℤ) (c : ℕ)
      (rootsData : Fin factors.length → List ℝ × List ℂ),
      let nonOmitted : List ℂ :=
        (List.finRange factors.length).flatMap fun i ↦
          ((rootsData i).1.map ((↑) : ℝ → ℂ) ++ (rootsData i).2).tail
      ∃ units : Fin nonOmitted.length → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ,
        (∀ pe ∈ factors,
          pe.1.Monic ∧ Irreducible (pe.1.map (Int.castRingHom ℚ)) ∧
            1 ≤ pe.1.natDegree ∧ 1 ≤ pe.2) ∧
        (factors.map Prod.fst).Nodup ∧
        f = (factors.map fun pe ↦ pe.1 ^ pe.2).prod ∧
        1 ≤ c ∧
        a * (factors.map Prod.fst).prod +
          b * Polynomial.derivative (factors.map Prod.fst).prod = Polynomial.C (c : ℤ) ∧
        (∀ i : Fin factors.length,
          let reals := (rootsData i).1
          let cx := (rootsData i).2
          (∀ z ∈ cx, 0 < z.im) ∧
          (reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star).Nodup ∧
          reals.length + 2 * cx.length = (factors[i]).1.natDegree ∧
          (∀ x ∈ reals, Polynomial.eval (x : ℂ) ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
          (∀ z ∈ cx, Polynomial.eval z ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
          1 ≤ reals.length + cx.length) ∧
        (∀ i, (units i).1 * (units i).2.1 = 1 + (units i).2.2 * f) ∧
        (_root_.Matrix.of fun (i j : Fin nonOmitted.length) ↦
          Real.log ‖Polynomial.eval (nonOmitted[j])
            ((units i).1.map (Int.castRingHom ℂ))‖).det ≠ 0 := by
  obtain ⟨factors, hfac, hnodup, hf_prod⟩ := exists_monic_irreducible_factorization hf hd
  let ps : List (Polynomial ℤ) := factors.map Prod.fst
  have hps : ∀ p ∈ ps, p.Monic ∧ Irreducible (p.map (Int.castRingHom ℚ)) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨pe, hpe, rfl⟩
    exact ⟨(hfac pe hpe).1, (hfac pe hpe).2.1⟩
  obtain ⟨a, b, c, hc, hbez⟩ := exists_bezout_squarefree hps hnodup
  let eMax : ℕ := factors.foldr (fun pe m ↦ max pe.2 m) 1
  have heMax_ge : ∀ pe ∈ factors, pe.2 ≤ eMax := by
    have haux : ∀ (L : List (Polynomial ℤ × ℕ)) (pe : Polynomial ℤ × ℕ),
        pe ∈ L → pe.2 ≤ L.foldr (fun x m ↦ max x.2 m) 1 := by
      intro L
      induction L with
      | nil => intro _ h; simp at h
      | cons x xs ih =>
        intro pe hpe
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hpe with rfl | hmem
        · exact le_max_left _ _
        · exact (ih pe hmem).trans (le_max_right _ _)
    exact haux factors
  have hf_dvd_pow : f ∣ ps.prod ^ eMax := by
    rw [hf_prod]
    have haux : ∀ (L : List (Polynomial ℤ × ℕ)),
        (∀ pe ∈ L, pe.2 ≤ eMax) →
        (L.map fun pe ↦ pe.1 ^ pe.2).prod ∣ (L.map Prod.fst).prod ^ eMax := by
      intro L hL
      induction L with
      | nil => simp
      | cons pe L ih =>
        simp only [List.map_cons, List.prod_cons, mul_pow]
        exact mul_dvd_mul (pow_dvd_pow pe.1 (hL pe (by simp)))
          (ih fun q hq ↦ hL q (by simp [hq]))
    exact haux factors heMax_ge
  have hsingle : ∀ i : Fin factors.length,
      ∃ (reals : List ℝ) (cx : List ℂ),
        (∀ z ∈ cx, 0 < z.im) ∧
        (reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star).Nodup ∧
        reals.length + 2 * cx.length = (factors[i]).1.natDegree ∧
        (∀ x ∈ reals, Polynomial.eval (x : ℂ) ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
        (∀ z ∈ cx, Polynomial.eval z ((factors[i]).1.map (Int.castRingHom ℂ)) = 0) ∧
        1 ≤ reals.length + cx.length ∧
        let places := (reals.map ((↑) : ℝ → ℂ) ++ cx).tail
        ∃ units_i : Fin places.length → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ,
          (∀ r, (units_i r).1 * (units_i r).2.1 = 1 + (units_i r).2.2 * (factors[i]).1) ∧
          (_root_.Matrix.of fun (r s : Fin places.length) ↦
            Real.log ‖Polynomial.eval (places[s])
              ((units_i r).1.map (Int.castRingHom ℂ))‖).det ≠ 0 := by
    intro i
    have hfi := hfac (factors[i]) (List.getElem_mem _)
    exact @exists_order_units_single (factors[i]).1 hfi.1 ⟨hfi.2.1⟩
  choose reals_f cx_f hcx_pos hroots_nd hdeg_f hreals_r hcx_r hlen_f units_f huv_f hdet_f
    using hsingle
  let places_f : Fin factors.length → List ℂ := fun i ↦
    ((reals_f i).map ((↑) : ℝ → ℂ) ++ cx_f i).tail
  have hlift_block : ∀ i : Fin factors.length,
      ∃ (units_i' : List (Polynomial ℤ × Polynomial ℤ × Polynomial ℤ))
        (hlen : units_i'.length = (places_f i).length),
        (∀ uvq ∈ units_i', uvq.1 * uvq.2.1 = 1 + uvq.2.2 * f) ∧
        (∀ uvq ∈ units_i', ∀ j : Fin factors.length, j ≠ i →
          (factors[j]).1 ∣ uvq.1 - 1) ∧
        (_root_.Matrix.of fun (r s : Fin (places_f i).length) ↦
          Real.log ‖Polynomial.eval ((places_f i)[s])
            ((units_i'[r]'(by rw [hlen]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖).det ≠ 0 := by
    intro i
    let p := (factors[i]).1
    let g := (ps.eraseIdx i).prod
    have hfi := hfac (factors[i]) (List.getElem_mem _)
    have hi_ps : (i : ℕ) < ps.length := by simp [ps]
    have hps_eq : ps.prod = p * g := by
      have h1 := list_prod_eraseIdx_dvd hi_ps
      simpa [p, g, ps] using h1
    have hp_not_mem : p ∉ ps.eraseIdx i := by
      intro hmem
      have hnd := List.nodup_iff_injective_getElem.mp hnodup
      rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hkeq⟩
      have hlen_er : (ps.eraseIdx i).length = ps.length - 1 := List.length_eraseIdx_of_lt hi_ps
      rw [List.getElem_eraseIdx] at hkeq
      split_ifs at hkeq with hki
      · have : (⟨k, by omega⟩ : Fin ps.length) = ⟨i, hi_ps⟩ := hnd (by simpa [p, ps] using hkeq)
        simp only [Fin.mk.injEq] at this
        omega
      · have : (⟨k + 1, by omega⟩ : Fin ps.length) = ⟨i, hi_ps⟩ :=
          hnd (by simpa [p, ps] using hkeq)
        simp only [Fin.mk.injEq] at this
        omega
    have hps_er : ∀ q ∈ ps.eraseIdx i, q.Monic ∧ Irreducible (q.map (Int.castRingHom ℚ)) :=
      fun q hq ↦ hps q (List.mem_of_mem_eraseIdx hq)
    have hg_monic : g.Monic := monic_list_prod_monic (fun q hq ↦ (hps_er q hq).1)
    have hcop : IsCoprime (p.map (Int.castRingHom ℚ)) (g.map (Int.castRingHom ℚ)) :=
      isCoprime_of_distinct_monic_irreducibles hfi.1 hfi.2.1 hps_er hp_not_mem
    have hf_dvd_pg : f ∣ (p * g) ^ eMax := by rwa [← hps_eq]
    have hlift_each : ∀ r : Fin (places_f i).length,
        ∃ (M : ℕ) (U' V' Q' : Polynomial ℤ), 1 ≤ M ∧
          U' * V' = 1 + Q' * f ∧ p ∣ U' - (units_f i r).1 ^ M ∧ g ∣ U' - 1 := fun r ↦
      lift_unit_coprime_factor hfi.1 hg_monic hcop hf_dvd_pg (huv_f i r)
    choose M_r U_r V_r Q_r hM_r hUV_r hUp_r hUg_r using hlift_each
    let units_i' : List (Polynomial ℤ × Polynomial ℤ × Polynomial ℤ) :=
      (List.finRange (places_f i).length).map fun r ↦ (U_r r, V_r r, Q_r r)
    have hlen_u : units_i'.length = (places_f i).length := by simp [units_i']
    refine ⟨units_i', hlen_u, ?_, ?_, ?_⟩
    · intro uvq huvq
      rcases List.mem_map.mp huvq with ⟨r, _, rfl⟩
      exact hUV_r r
    · intro uvq huvq j hji
      rcases List.mem_map.mp huvq with ⟨r, _, rfl⟩
      have hj_mem : (factors[j]).1 ∈ ps.eraseIdx i := by
        have hlen_er : (ps.eraseIdx i).length = ps.length - 1 := List.length_eraseIdx_of_lt hi_ps
        have hps_len : ps.length = factors.length := by simp [ps]
        by_cases hlt : (j : ℕ) < (i : ℕ)
        · refine List.mem_iff_getElem.mpr ⟨(j : ℕ), by omega, ?_⟩
          simp only [List.getElem_eraseIdx, hlt, ↓reduceDIte, ps, List.getElem_map]
          rfl
        · have hgt : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            (fun h ↦ hji (Fin.ext h.symm))
          have hnot : ¬ (j : ℕ) - 1 < (i : ℕ) := by omega
          refine List.mem_iff_getElem.mpr ⟨(j : ℕ) - 1, by omega, ?_⟩
          simp only [List.getElem_eraseIdx, hnot, ↓reduceDIte, ps, List.getElem_map,
            Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ))]
          rfl
      exact dvd_trans (List.dvd_prod hj_mem) (hUg_r r)
    · set A_old : _root_.Matrix (Fin (places_f i).length) (Fin (places_f i).length) ℝ :=
        _root_.Matrix.of fun r s ↦
          Real.log ‖Polynomial.eval ((places_f i)[s]) ((units_f i r).1.map (Int.castRingHom ℂ))‖
      set A_new : _root_.Matrix (Fin (places_f i).length) (Fin (places_f i).length) ℝ :=
        _root_.Matrix.of fun r s ↦
          Real.log ‖Polynomial.eval ((places_f i)[s])
            ((units_i'[r]'(by rw [hlen_u]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖
      have hA_eq : A_new = _root_.Matrix.diagonal (fun r ↦ (M_r r : ℝ)) * A_old := by
        ext r s
        rw [_root_.Matrix.diagonal_mul]
        simp only [A_new, A_old, _root_.Matrix.of_apply]
        have hu' : (units_i'[r]'(by rw [hlen_u]; exact r.isLt)).1 = U_r r := by simp [units_i']
        rw [hu']
        have hz_p : Polynomial.eval ((places_f i)[s]) (p.map (Int.castRingHom ℂ)) = 0 := by
          have hmem : (places_f i)[s] ∈ (reals_f i).map ((↑) : ℝ → ℂ) ++ cx_f i :=
            List.mem_of_mem_tail (List.getElem_mem _)
          rcases List.mem_append.mp hmem with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨x, hx, hx_eq⟩
            rw [← hx_eq]
            exact hreals_r i x hx
          · exact hcx_r i _ h2
        rcases hUp_r r with ⟨q_diff, hq_diff⟩
        have hev : Polynomial.eval ((places_f i)[s]) ((U_r r).map (Int.castRingHom ℂ)) =
            (Polynomial.eval ((places_f i)[s])
              ((units_f i r).1.map (Int.castRingHom ℂ))) ^ M_r r := by
          have h1 := congrArg (fun P : Polynomial ℤ ↦
            Polynomial.eval ((places_f i)[s]) (P.map (Int.castRingHom ℂ))) hq_diff
          simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul,
            Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hz_p, zero_mul] at h1
          exact sub_eq_zero.mp h1
        rw [hev, norm_pow, Real.log_pow]
      rw [hA_eq, _root_.Matrix.det_mul, _root_.Matrix.det_diagonal]
      refine mul_ne_zero ?_ (hdet_f i)
      refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (by have := hM_r r; omega)
  choose units_b hulen_b huv_b hcong_b hdet_b using hlift_block
  let rootsData : Fin factors.length → List ℝ × List ℂ := fun i ↦ (reals_f i, cx_f i)
  have hpl_mem_root : ∀ (j : Fin factors.length) (z : ℂ), z ∈ places_f j →
      Polynomial.eval z ((factors[j]).1.map (Int.castRingHom ℂ)) = 0 := fun j z hz ↦ by
    have hm := List.mem_of_mem_tail hz
    rcases List.mem_append.mp hm with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, hx, hx_eq⟩
      rw [← hx_eq]; exact hreals_r j x hx
    · exact hcx_r j z h2
  have hblock_det : ∀ (L : List (Fin factors.length)), L.Nodup →
      let pl := L.flatMap places_f
      let us := L.flatMap units_b
      ∃ hlu : us.length = pl.length,
        (_root_.Matrix.of fun (r s : Fin pl.length) ↦
          Real.log ‖Polynomial.eval (pl[s])
            ((us[r]'(by rw [hlu]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖).det ≠ 0 := by
    intro L
    induction L with
    | nil =>
      intro _
      refine ⟨rfl, ?_⟩
      simp [_root_.Matrix.det_isEmpty]
    | cons i₀ L ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      obtain ⟨hlen₂, ih'⟩ := ih hnd.2
      set pl₁ := places_f i₀
      set pl₂ := L.flatMap places_f
      set us₁ := units_b i₀
      set us₂ := L.flatMap units_b
      have hlen₁ : us₁.length = pl₁.length := hulen_b i₀
      have hlu : (us₁ ++ us₂).length = (pl₁ ++ pl₂).length := by
        simp only [List.length_append, hlen₁, hlen₂]
      refine ⟨hlu, ?_⟩
      have hpl_len : (pl₁ ++ pl₂).length = pl₁.length + pl₂.length := List.length_append
      let eIdx : Fin (pl₁ ++ pl₂).length ≃ Fin (pl₁.length + pl₂.length) := finCongr hpl_len
      set M_big : _root_.Matrix (Fin (pl₁ ++ pl₂).length) (Fin (pl₁ ++ pl₂).length) ℝ :=
        _root_.Matrix.of fun r s ↦
          Real.log ‖Polynomial.eval ((pl₁ ++ pl₂)[s])
            (((us₁ ++ us₂)[r]'(by rw [hlu]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖
      set M_re : _root_.Matrix (Fin (pl₁.length + pl₂.length))
          (Fin (pl₁.length + pl₂.length)) ℝ :=
        _root_.Matrix.reindex eIdx eIdx M_big
      set A : _root_.Matrix (Fin pl₁.length) (Fin pl₁.length) ℝ :=
        _root_.Matrix.of fun r s ↦
          Real.log ‖Polynomial.eval (pl₁[s])
            ((us₁[r]'(by rw [hlen₁]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖
      set B : _root_.Matrix (Fin pl₂.length) (Fin pl₂.length) ℝ :=
        _root_.Matrix.of fun r s ↦
          Real.log ‖Polynomial.eval (pl₂[s])
            ((us₂[r]'(by rw [hlen₂]; exact r.isLt)).1.map (Int.castRingHom ℂ))‖
      have hdet_eq : M_re.det = A.det * B.det := by
        refine det_reindex_fromBlocks_zero₂₁ M_re A B ?_ ?_ ?_ ?_
        · intro r s
          simp only [M_re, M_big, A, eIdx, _root_.Matrix.reindex_apply,
            _root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, finCongr_symm, finCongr_apply,
            Fin.getElem_fin, Fin.val_cast, Fin.val_castAdd,
            List.getElem_append_left (show (r : ℕ) < us₁.length by omega),
            List.getElem_append_left s.isLt]
        · intro r s
          simp only [M_re, M_big, eIdx, _root_.Matrix.reindex_apply,
            _root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, finCongr_symm, finCongr_apply,
            Fin.getElem_fin, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            List.getElem_append_left (show (r : ℕ) < us₁.length by omega),
            List.getElem_append_right (show pl₁.length ≤ pl₁.length + (s : ℕ) by omega),
            Nat.add_sub_cancel_left]
          have hzs : pl₂[s] ∈ pl₂ := List.getElem_mem _
          rcases List.mem_flatMap.mp hzs with ⟨j, hjL, hzj⟩
          have hji : j ≠ i₀ := fun h ↦ hnd.1 (h ▸ hjL)
          have hdvd := hcong_b i₀ (us₁[r]'(by omega)) (List.getElem_mem _) j hji
          rcases hdvd with ⟨q_d, hq_d⟩
          have hz0 := hpl_mem_root j _ hzj
          have hev1 : Polynomial.eval (pl₂[(s : ℕ)])
              ((us₁[(r : ℕ)]'(by omega)).1.map (Int.castRingHom ℂ)) = 1 := by
            have h1 := congrArg (fun P : Polynomial ℤ ↦
              Polynomial.eval (pl₂[s]) (P.map (Int.castRingHom ℂ))) hq_d
            simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
              Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, hz0, zero_mul] at h1
            exact sub_eq_zero.mp h1
          rw [hev1, norm_one, Real.log_one]
        · intro r s
          simp only [M_re, M_big, eIdx, _root_.Matrix.reindex_apply,
            _root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, finCongr_symm, finCongr_apply,
            Fin.getElem_fin, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            List.getElem_append_left s.isLt]
          have hus_idx : (us₁ ++ us₂)[pl₁.length + (r : ℕ)]'(by omega) =
              us₂[(r : ℕ)]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hus_idx]
          have hur : us₂[r]'(by omega) ∈ us₂ := List.getElem_mem _
          rcases List.mem_flatMap.mp hur with ⟨j, hjL, huj⟩
          have hij : i₀ ≠ j := fun h ↦ hnd.1 (h.symm ▸ hjL)
          have hdvd := hcong_b j _ huj i₀ hij
          rcases hdvd with ⟨q_d, hq_d⟩
          have hz0 := hpl_mem_root i₀ (pl₁[s]) (List.getElem_mem _)
          have hev1 : Polynomial.eval (pl₁[(s : ℕ)])
              ((us₂[(r : ℕ)]'(by omega)).1.map (Int.castRingHom ℂ)) = 1 := by
            have h1 := congrArg (fun P : Polynomial ℤ ↦
              Polynomial.eval (pl₁[s]) (P.map (Int.castRingHom ℂ))) hq_d
            simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
              Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, hz0, zero_mul] at h1
            exact sub_eq_zero.mp h1
          rw [hev1, norm_one, Real.log_one]
        · intro r s
          simp only [M_re, M_big, B, eIdx, _root_.Matrix.reindex_apply,
            _root_.Matrix.submatrix_apply, _root_.Matrix.of_apply, finCongr_symm, finCongr_apply,
            Fin.getElem_fin, Fin.val_cast, Fin.val_natAdd,
            List.getElem_append_right (show pl₁.length ≤ pl₁.length + (s : ℕ) by omega),
            Nat.add_sub_cancel_left]
          have hus_idx : (us₁ ++ us₂)[pl₁.length + (r : ℕ)]'(by omega) =
              us₂[(r : ℕ)]'(by omega) := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          rw [hus_idx]
      change M_big.det ≠ 0
      rw [← _root_.Matrix.det_reindex_self eIdx M_big]
      change M_re.det ≠ 0
      rw [hdet_eq]
      exact mul_ne_zero (hdet_b i₀) ih'
  obtain ⟨hlu_all, hdet_all⟩ := hblock_det (List.finRange factors.length) (List.nodup_finRange _)
  let nonOmitted : List ℂ := (List.finRange factors.length).flatMap places_f
  let usAll : List (Polynomial ℤ × Polynomial ℤ × Polynomial ℤ) :=
    (List.finRange factors.length).flatMap units_b
  let units : Fin nonOmitted.length → Polynomial ℤ × Polynomial ℤ × Polynomial ℤ :=
    fun i ↦ usAll[i]'(by rw [hlu_all]; exact i.isLt)
  refine ⟨factors, a, b, c, rootsData, units, hfac, hnodup, hf_prod, hc, hbez, ?_, ?_, hdet_all⟩
  · intro i
    exact ⟨hcx_pos i, hroots_nd i, hdeg_f i, hreals_r i, hcx_r i, hlen_f i⟩
  · intro i
    have hmem : units i ∈ usAll := List.getElem_mem _
    rcases List.mem_flatMap.mp hmem with ⟨k, _, hk⟩
    exact huv_b k (units i) hk

end GlobalUnitsExistence

end PaperLib.FreeByCyclic
