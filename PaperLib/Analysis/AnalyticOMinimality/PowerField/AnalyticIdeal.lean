/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Germ
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Noetherian
import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Weierstrass

/-!
# Denef–van den Dries Analytic Ideal Factorization (Lemma 4.5)

Proves the real-analytic ideal factorization lemma of Denef–van den Dries (1988, Lemma 4.5):
every real-analytic function `f (x, y)` near `(x₀, y₀) ∈ ℝ^n × ℝ^k` admits a finite
expansion `f (x, y) = ∑ j, a_j(x) * u_j(x, y)` where each `a_j` is real-analytic at `x₀`,
each `u_j` is real-analytic at `(x₀, y₀)`, and every nontrivial linear combination
`∑ c_j u_j(x₀, y)` does not vanish identically in a neighborhood of `y₀`.

The proof works in the Noetherian local rings of holomorphic germs `𝒪_{E × ℂ^k, p₀}` from
`TauCeti.holomorphicStructureSheaf`: Weierstrass division by `X^r` and induction on `k` give
membership modulo powers of the vertical coordinate ideal, Krull's intersection theorem upgrades
this to exact ideal membership, and taking real parts along real points yields the real-analytic
factorization.

## Main declarations

* `Real.exists_analytic_factorization_denef_vdd`: Denef–van den Dries Lemma 4.5.
-/

@[expose] public section

open Filter Topology CategoryTheory
open scoped ContDiff Manifold Polynomial PowerSeries

namespace Real

/-! ### 1. Iterated Complex Product Spaces and Holomorphic Stalks -/

private abbrev IterProd (E : Type) : ℕ → Type
  | 0 => E
  | k + 1 => IterProd E k × ℂ

private noncomputable instance instNormedAddCommGroupIterProd {E : Type} [NormedAddCommGroup E] :
    ∀ k : ℕ, NormedAddCommGroup (IterProd E k)
  | 0 => inferInstance
  | k + 1 =>
      @Prod.normedAddCommGroup (IterProd E k) ℂ (instNormedAddCommGroupIterProd k) inferInstance

private noncomputable instance instNormedSpaceIterProd {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] : ∀ k : ℕ, NormedSpace ℂ (IterProd E k)
  | 0 => inferInstance
  | k + 1 =>
      @Prod.normedSpace ℂ (IterProd E k) ℂ _ _ _ (instNormedSpaceIterProd k) inferInstance

private instance instFiniteDimensionalIterProd {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : ∀ k : ℕ, FiniteDimensional ℂ (IterProd E k)
  | 0 => inferInstance
  | k + 1 =>
      Module.Finite.prod (hM := instFiniteDimensionalIterProd k)

private abbrev HolStalk (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (p : V) : Type :=
  (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, V) V).presheaf.stalk p

private abbrev MultiIdx : ℕ → Type
  | 0 => Unit
  | k + 1 => MultiIdx k × ℕ

private instance instDecidableEqMultiIdx : ∀ k : ℕ, DecidableEq (MultiIdx k)
  | 0 => inferInstance
  | k + 1 => @instDecidableEqProd (MultiIdx k) ℕ (instDecidableEqMultiIdx k) inferInstance

private def totalDeg : ∀ {k : ℕ}, MultiIdx k → ℕ
  | 0, _ => 0
  | _ + 1, (α, j) => totalDeg α + j

private def finsetMultiIdxLt : ∀ (k : ℕ), ℕ → Finset (MultiIdx k)
  | 0, D => if 0 < D then {()} else ∅
  | k + 1, D =>
      (Finset.range D).biUnion fun j ↦
        (finsetMultiIdxLt k (D - j)).image fun α ↦ (α, j)

private lemma mem_finsetMultiIdxLt_iff :
    ∀ (k D : ℕ) (α : MultiIdx k), α ∈ finsetMultiIdxLt k D ↔ totalDeg α < D
  | 0, D, () => by
      simp only [finsetMultiIdxLt, totalDeg]
      split_ifs with h <;> simp [h]
  | k + 1, D, (α, j) => by
      simp only [finsetMultiIdxLt, totalDeg, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨j', hj', α', hα', rfl, rfl⟩
        have hlt := (mem_finsetMultiIdxLt_iff k (D - j') α').mp hα'
        omega
      · intro h
        refine ⟨j, by omega, α, (mem_finsetMultiIdxLt_iff k (D - j) α).mpr (by omega),
          rfl, rfl⟩

private def projBase {E : Type} : ∀ (k : ℕ), IterProd E k → E
  | 0, x => x
  | k + 1, (q, _) => projBase k q

private lemma contMDiff_projBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ k : ℕ, ContMDiff 𝓘(ℂ, IterProd E k) 𝓘(ℂ, E) ω (projBase (E := E) k)
  | 0 => contMDiff_id
  | k + 1 => (contMDiff_projBase k).comp (contMDiff_iff_contDiff.2 contDiff_fst)

private noncomputable def pullFst {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (q₀ : V) (w₀ : ℂ) : HolStalk V q₀ →+* HolStalk (V × ℂ) (q₀, w₀) :=
  TauCeti.holomorphicStructureSheaf.stalkPrecomp 𝓘(ℂ, V × ℂ) (V × ℂ) Prod.fst
    (contMDiff_iff_contDiff.2 contDiff_fst) (q₀, w₀)

private noncomputable def pullBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k),
      HolStalk E (projBase k p₀) →+* HolStalk (IterProd E k) p₀
  | 0, _ => RingHom.id _
  | k + 1, (q₀, w₀) => (pullFst q₀ w₀).comp (pullBase k q₀)

private lemma toFilterGerm_pullBase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (a : HolStalk E (projBase k p₀)) (A : E → ℂ),
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, E) E (projBase k p₀)
          (𝓝 (projBase k p₀)) le_rfl a = A →
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd E k) (IterProd E k) p₀
          (𝓝 p₀) le_rfl (pullBase k p₀ a) = (fun p ↦ A (projBase k p))
  | 0, _, _, _, hA => hA
  | k + 1, (q₀, w₀), a, A, hA => by
      change TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd E k × ℂ)
        (IterProd E k × ℂ) (q₀, w₀) (𝓝 (q₀, w₀)) le_rfl
        (pullFst q₀ w₀ (pullBase k q₀ a)) = _
      rw [pullFst, TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPrecomp,
        toFilterGerm_pullBase k q₀ a A hA, Germ.coe_compTendsto]
      rfl

private noncomputable def multiCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k),
      HolStalk (IterProd E k) p₀ → MultiIdx k → HolStalk E (projBase k p₀)
  | 0, _, g, () => g
  | k + 1, (q₀, w₀), g, (α, j) =>
      multiCoeff k q₀
        (PowerSeries.coeff j (TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀ g)) α

private lemma multiCoeff_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (α : MultiIdx k), multiCoeff k p₀ 0 α = 0
  | 0, _, () => rfl
  | k + 1, (q₀, w₀), (α, j) => by
      simp only [multiCoeff, map_zero, multiCoeff_zero k q₀ α]
      rfl

private lemma multiCoeff_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (g₁ g₂ : HolStalk (IterProd E k) p₀)
      (α : MultiIdx k),
      multiCoeff k p₀ (g₁ + g₂) α = multiCoeff k p₀ g₁ α + multiCoeff k p₀ g₂ α
  | 0, _, _, _, () => rfl
  | k + 1, (q₀, w₀), g₁, g₂, (α, j) => by
      simp only [multiCoeff, map_add, multiCoeff_add k q₀]
      rfl

private lemma multiCoeff_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (g₁ g₂ : HolStalk (IterProd E k) p₀)
      (α : MultiIdx k),
      multiCoeff k p₀ (g₁ - g₂) α = multiCoeff k p₀ g₁ α - multiCoeff k p₀ g₂ α
  | 0, _, _, _, () => rfl
  | k + 1, (q₀, w₀), g₁, g₂, (α, j) => by
      simp only [multiCoeff, map_sub, multiCoeff_sub k q₀]
      rfl

private lemma multiCoeff_sum {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (k : ℕ) (p₀ : IterProd E k) (s : Finset ι)
    (f : ι → HolStalk (IterProd E k) p₀) (α : MultiIdx k) :
    multiCoeff k p₀ (∑ i ∈ s, f i) α = ∑ i ∈ s, multiCoeff k p₀ (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiCoeff_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, multiCoeff_add, ih]

private noncomputable def monomialGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k), MultiIdx k → HolStalk (IterProd E k) p₀
  | 0, _, () => 1
  | k + 1, (q₀, w₀), (α, j) =>
      pullFst q₀ w₀ (monomialGerm k q₀ α) *
        (TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X) ^ j

private noncomputable def coordIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k), Ideal (HolStalk (IterProd E k) p₀)
  | 0, _ => ⊥
  | k + 1, (q₀, w₀) =>
      Ideal.map (pullFst q₀ w₀) (coordIdeal k q₀) ⊔
        Ideal.span {TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X}

private lemma coordIdeal_le_maximalIdeal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k),
      coordIdeal k p₀ ≤ IsLocalRing.maximalIdeal (HolStalk (IterProd E k) p₀)
  | 0, _ => bot_le
  | k + 1, (q₀, w₀) => by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        have hmem := coordIdeal_le_maximalIdeal k q₀ ha
        rw [Ideal.mem_comap, TauCeti.holomorphicStructureSheaf.maximalIdeal_stalk,
          RingHom.mem_ker]
        rw [TauCeti.holomorphicStructureSheaf.maximalIdeal_stalk, RingHom.mem_ker] at hmem
        simpa only [pullFst, TauCeti.holomorphicStructureSheaf.eval_stalkPrecomp] using hmem
      · rw [Ideal.span_singleton_le_iff_mem,
          TauCeti.holomorphicStructureSheaf.maximalIdeal_stalk, RingHom.mem_ker,
          TauCeti.holomorphicStructureSheaf.eval_evalVertical, Polynomial.coeff_X_zero, map_zero]

private lemma multiCoeff_pullBase_mul_monomial {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (a : HolStalk E (projBase k p₀)) (α β : MultiIdx k),
      multiCoeff k p₀ (pullBase k p₀ a * monomialGerm k p₀ β) α = if α = β then a else 0
  | 0, _, a, (), () => by
      simp only [multiCoeff, pullBase, monomialGerm, mul_one, ↓reduceIte]
      rfl
  | k + 1, (q₀, w₀), a, (α, j), (β, l) => by
      change multiCoeff k q₀
        (PowerSeries.coeff j (TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀
          (pullFst q₀ w₀ (pullBase k q₀ a) *
            (pullFst q₀ w₀ (monomialGerm k q₀ β) *
              (TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X) ^ l)))) α = _
      have hmul :
          pullFst q₀ w₀ (pullBase k q₀ a) *
            (pullFst q₀ w₀ (monomialGerm k q₀ β) *
              (TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X) ^ l) =
          pullFst q₀ w₀ (pullBase k q₀ a * monomialGerm k q₀ β) *
            (TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X) ^ l := by
        rw [map_mul, mul_assoc]
      rw [hmul, map_mul, map_pow, pullFst,
        TauCeti.holomorphicStructureSheaf.verticalPowerSeries_stalkPrecomp_fst,
        TauCeti.holomorphicStructureSheaf.verticalPowerSeries_evalVertical, Polynomial.coe_X,
        PowerSeries.coeff_C_mul_X_pow]
      by_cases hjl : j = l
      · subst hjl
        simp only [↓reduceIte, Prod.mk.injEq, and_true]
        exact multiCoeff_pullBase_mul_monomial k q₀ a α β
      · simp only [hjl, ↓reduceIte, Prod.mk.injEq, and_false, multiCoeff_zero]
        rfl

/-! ### 2. Ideal Membership via Weierstrass Division and Krull Intersection -/

private lemma mem_ideal_mul_coordIdeal_pow_sup_pow {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] :
    ∀ (k : ℕ) (p₀ : IterProd E k) (I₀ : Ideal (HolStalk E (projBase k p₀)))
      (g : HolStalk (IterProd E k) p₀) (D r : ℕ),
      (∀ α : MultiIdx k, multiCoeff k p₀ g α ∈ I₀) →
      (∀ α : MultiIdx k, totalDeg α < D → multiCoeff k p₀ g α = 0) →
      g ∈ Ideal.map (pullBase k p₀) I₀ * coordIdeal k p₀ ^ D ⊔ coordIdeal k p₀ ^ r
  | 0, x₀, I₀, g, D, r, hmem, hvan => by
      rcases D with _ | D
      · rw [pow_zero, mul_one]
        refine Submodule.mem_sup_left ?_
        change g ∈ Ideal.map (RingHom.id (HolStalk E (projBase 0 x₀))) I₀
        rw [Ideal.map_id]
        exact hmem ()
      · have hg0 : g = 0 := hvan () (Nat.zero_lt_succ D)
        rw [hg0]
        exact Ideal.zero_mem _
  | k + 1, (q₀, w₀), I₀, g, D, r, hmem, hvan => by
      let z := TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X
      have hz_mem : z ∈ coordIdeal (k + 1) (q₀, w₀) :=
        Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton z))
      have hP_dist : (Polynomial.X ^ r : (HolStalk (IterProd E k) q₀)[X]).IsDistinguishedAt
          (IsLocalRing.maximalIdeal (HolStalk (IterProd E k) q₀)) := by
        refine ⟨⟨fun {m} hm ↦ ?_⟩, Polynomial.monic_X_pow r⟩
        rw [Polynomial.natDegree_X_pow] at hm
        rw [Polynomial.coeff_X_pow]
        simp only [hm.ne, ↓reduceIte]
        exact Ideal.zero_mem _
      obtain ⟨⟨q, rem⟩, ⟨hrem_deg, hdiv⟩, _⟩ :=
        TauCeti.holomorphicStructureSheaf.existsUnique_weierstrassDivision_of_isDistinguishedAt
          hP_dist g
      rw [Polynomial.natDegree_X_pow] at hrem_deg
      rw [hdiv]
      refine Ideal.add_mem _ ?_ ?_
      · refine Submodule.mem_sup_right ?_
        rw [map_pow]
        exact Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hz_mem r)
      · have hrem_sum : rem = ∑ j ∈ Finset.range r, Polynomial.monomial j (rem.coeff j) := by
          ext m
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial]
          by_cases hm : m < r
          · rw [Finset.sum_eq_single m]
            · simp
            · intro j _ hjm; simp [hjm]
            · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
          · rw [Finset.sum_eq_zero]
            · refine Polynomial.coeff_eq_zero_of_degree_lt (hrem_deg.trans_le ?_)
              exact WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hm)
            · intro j hj
              have hjr : j < r := Finset.mem_range.mp hj
              have hne : j ≠ m := by omega
              simp [hne]
        have hrem_coeff : ∀ j < r,
            rem.coeff j =
              PowerSeries.coeff j
                (TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀ g) := by
          intro j hj
          have hv := congrArg (TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀) hdiv
          rw [map_add, map_mul,
            TauCeti.holomorphicStructureSheaf.verticalPowerSeries_evalVertical,
            TauCeti.holomorphicStructureSheaf.verticalPowerSeries_evalVertical] at hv
          have hcj := congrArg (PowerSeries.coeff j) hv
          rw [map_add, Polynomial.coe_pow, Polynomial.coe_X] at hcj
          have hzero :
              PowerSeries.coeff j
                ((PowerSeries.X : (HolStalk (IterProd E k) q₀)⟦X⟧) ^ r *
                  TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀ q) = 0 := by
            rw [PowerSeries.coeff_X_pow_mul']
            simp only [Nat.not_le.mpr hj, ↓reduceIte]
          rw [hzero, zero_add, Polynomial.coeff_coe] at hcj
          exact hcj.symm
        rw [hrem_sum, map_sum]
        refine Ideal.sum_mem _ fun j hj ↦ ?_
        have hjr : j < r := Finset.mem_range.mp hj
        rw [TauCeti.holomorphicStructureSheaf.evalVertical_monomial]
        have hc_mem :
            rem.coeff j ∈
              Ideal.map (pullBase k q₀) I₀ * coordIdeal k q₀ ^ (D - j) ⊔
                coordIdeal k q₀ ^ r := by
          refine mem_ideal_mul_coordIdeal_pow_sup_pow k q₀ I₀ (rem.coeff j) (D - j) r ?_ ?_
          · intro α
            rw [hrem_coeff j hjr]
            exact hmem (α, j)
          · intro α hα
            rw [hrem_coeff j hjr]
            exact hvan (α, j) (by simp only [totalDeg]; omega)
        rcases Submodule.mem_sup.mp hc_mem with ⟨u, hu, v, hv, huv⟩
        rw [← huv, map_add, add_mul]
        refine Ideal.add_mem _ ?_ ?_
        · refine Submodule.mem_sup_left ?_
          have hu' : pullFst q₀ w₀ u ∈
              Ideal.map (pullBase (k + 1) (q₀, w₀)) I₀ *
                coordIdeal (k + 1) (q₀, w₀) ^ (D - j) := by
            let I₀' : Ideal (HolStalk E (projBase k q₀)) := I₀
            have hu_eq : u ∈ Ideal.map (pullBase k q₀) I₀' * coordIdeal k q₀ ^ (D - j) := hu
            have hmap := Ideal.mem_map_of_mem (pullFst q₀ w₀) hu_eq
            rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_map] at hmap
            have hle : Ideal.map (pullFst q₀ w₀) (coordIdeal k q₀) ≤
                coordIdeal (k + 1) (q₀, w₀) := le_sup_left
            exact Ideal.mul_mono_right (Ideal.pow_right_mono hle (D - j)) hmap
          have hmul :
              pullFst q₀ w₀ u * z ^ j ∈
                (Ideal.map (pullBase (k + 1) (q₀, w₀)) I₀ *
                  coordIdeal (k + 1) (q₀, w₀) ^ (D - j)) *
                  coordIdeal (k + 1) (q₀, w₀) ^ j :=
            Ideal.mul_mem_mul hu' (Ideal.pow_mem_pow hz_mem j)
          rw [mul_assoc, ← pow_add] at hmul
          have hpow_le : coordIdeal (k + 1) (q₀, w₀) ^ (D - j + j) ≤
              coordIdeal (k + 1) (q₀, w₀) ^ D :=
            Ideal.pow_le_pow_right (by omega)
          have hgoal : pullFst q₀ w₀ u * z ^ j ∈
              Ideal.map (pullBase (k + 1) (q₀, w₀)) I₀ *
                coordIdeal (k + 1) (q₀, w₀) ^ D :=
            Ideal.mul_mono_right hpow_le hmul
          simpa only [pullFst, z, TauCeti.holomorphicStructureSheaf.evalVertical_X] using hgoal
        · refine Submodule.mem_sup_right ?_
          have hv' : pullFst q₀ w₀ v ∈ coordIdeal (k + 1) (q₀, w₀) ^ r := by
            have hmap := Ideal.mem_map_of_mem (pullFst q₀ w₀) hv
            rw [Ideal.map_pow] at hmap
            have hle : Ideal.map (pullFst q₀ w₀) (coordIdeal k q₀) ≤
                coordIdeal (k + 1) (q₀, w₀) := le_sup_left
            exact Ideal.pow_right_mono hle r hmap
          exact Ideal.mul_mem_right _ _ hv'

private lemma mem_of_forall_mem_sup_pow {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {K I : Ideal R} (hI : I ≠ ⊤) {g : R}
    (hg : ∀ r : ℕ, g ∈ K ⊔ I ^ r) : g ∈ K := by
  have _ : Module.Finite R (R ⧸ K) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R K).toLinearMap Ideal.Quotient.mk_surjective
  have hbot : (⨅ r : ℕ, I ^ r • (⊤ : Submodule R (R ⧸ K))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hI
  have hmem : Ideal.Quotient.mk K g ∈ ⨅ r : ℕ, I ^ r • (⊤ : Submodule R (R ⧸ K)) := by
    rw [Submodule.mem_iInf]
    intro r
    rcases Submodule.mem_sup.mp (hg r) with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add]
    have h1 : Ideal.Quotient.mk K b = b • (1 : R ⧸ K) := by
      rw [Algebra.smul_def, mul_one]; rfl
    rw [h1]
    exact Submodule.smul_mem_smul hb trivial
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

private lemma mem_ideal_mul_coordIdeal_pow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (k : ℕ) (p₀ : IterProd E k)
    (I₀ : Ideal (HolStalk E (projBase k p₀))) (g : HolStalk (IterProd E k) p₀) (D : ℕ)
    (hmem : ∀ α : MultiIdx k, multiCoeff k p₀ g α ∈ I₀)
    (hvan : ∀ α : MultiIdx k, totalDeg α < D → multiCoeff k p₀ g α = 0) :
    g ∈ Ideal.map (pullBase k p₀) I₀ * coordIdeal k p₀ ^ D := by
  have hne : coordIdeal k p₀ ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal (HolStalk (IterProd E k) p₀)).ne_top
      (top_le_iff.mp (htop.symm.trans_le (coordIdeal_le_maximalIdeal k p₀)))
  exact mem_of_forall_mem_sup_pow hne fun r ↦
    mem_ideal_mul_coordIdeal_pow_sup_pow k p₀ I₀ g D r hmem hvan

private lemma mem_span_finset_mul_iff {R ι : Type*} [CommRing R] (B : Finset ι)
    (a : ι → R) (J : Ideal R) (x : R) :
    x ∈ Ideal.span (a '' (B : Set ι)) * J ↔
      ∃ h : ι → R, (∀ i ∈ B, h i ∈ J) ∧ x = ∑ i ∈ B, a i * h i := by
  classical
  constructor
  · intro hx
    induction B using Finset.induction_on generalizing x with
    | empty =>
        rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.bot_mul,
          Ideal.mem_bot] at hx
        exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hx]⟩
    | @insert b B hb ih =>
        have hEq :
            Ideal.span (a '' ((insert b B : Finset ι) : Set ι)) * J =
              Ideal.span {a b} * J ⊔ Ideal.span (a '' (B : Set ι)) * J := by
          rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Ideal.sup_mul]
        rw [hEq] at hx
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
        obtain ⟨h₂, hh₂, rfl⟩ := ih x₂ hx₂
        have hx₁' : ∃ c ∈ J, x₁ = a b * c := by
          refine Submodule.mul_induction_on hx₁ (fun r hr s hs ↦ ?_) (fun u v hu hv ↦ ?_)
          · obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
            exact ⟨t * s, Ideal.mul_mem_left J t hs, by ring⟩
          · rcases hu with ⟨c₁, hc₁, rfl⟩
            rcases hv with ⟨c₂, hc₂, rfl⟩
            exact ⟨c₁ + c₂, Ideal.add_mem J hc₁ hc₂, by ring⟩
        obtain ⟨c, hcJ, rfl⟩ := hx₁'
        refine ⟨fun i ↦ if i = b then c else h₂ i, fun i hi ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hi with rfl | hiB
          · simp [hcJ]
          · have hne : i ≠ b := fun h ↦ hb (h ▸ hiB)
            simp [hne, hh₂ i hiB]
        · rw [Finset.sum_insert hb]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hne : i ≠ b := fun h ↦ hb (h ▸ hi)
          simp [hne]
  · rintro ⟨h, hh, rfl⟩
    refine Ideal.sum_mem _ fun i hi ↦ ?_
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, hi, rfl⟩) (hh i hi)

/-! ### 3. Real Embedding, Reality of Coefficients, and Order Bounds -/

private def realEmbed (n : ℕ) :
    ∀ (k : ℕ), (Fin n → ℝ) → (Fin k → ℝ) → IterProd (Fin n → ℂ) k
  | 0, x, _ => fun i ↦ (x i : ℂ)
  | k + 1, x, y => (realEmbed n k x (Fin.init y), (y (Fin.last k) : ℂ))

private lemma projBase_realEmbed (n : ℕ) :
    ∀ (k : ℕ) (x : Fin n → ℝ) (y : Fin k → ℝ),
      projBase k (realEmbed n k x y) = fun i ↦ (x i : ℂ)
  | 0, _, _ => rfl
  | k + 1, x, y => projBase_realEmbed n k x (Fin.init y)

private lemma analyticAt_realEmbed (n : ℕ) :
    ∀ (k : ℕ) (x₀ : Fin n → ℝ) (y₀ : Fin k → ℝ),
      AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ realEmbed n k p.1 p.2)
        (x₀, y₀)
  | 0, x₀, y₀ => by
      change AnalyticAt ℝ
        (fun p : (Fin n → ℝ) × (Fin 0 → ℝ) ↦ fun i : Fin n ↦ (p.1 i : ℂ))
        (x₀, y₀)
      exact analyticAt_pi_iff.2 fun i ↦
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin 0 → ℝ)))).analyticAt (x₀, y₀)
  | k + 1, x₀, y₀ => by
      have hinit : AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin (k + 1) → ℝ) ↦
          (p.1, Fin.init p.2)) (x₀, y₀) :=
        analyticAt_fst.prod
          (analyticAt_pi_iff.2 fun i : Fin k ↦
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
              (Fin.castSucc i)).comp
                (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (k + 1) → ℝ))).analyticAt
              (x₀, y₀))
      have hlast : AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin (k + 1) → ℝ) ↦
          (p.2 (Fin.last k) : ℂ)) (x₀, y₀) :=
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
            (Fin.last k)).comp
              (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (k + 1) → ℝ)))).analyticAt
          (x₀, y₀)
      exact ((analyticAt_realEmbed n k x₀ (Fin.init y₀)).comp_of_eq hinit rfl).prod hlast

private def monomEval : ∀ {k : ℕ}, MultiIdx k → (Fin k → ℝ) → ℝ
  | 0, (), _ => 1
  | _ + 1, (α, j), v => monomEval α (Fin.init v) * (v (Fin.last _)) ^ j

private lemma monomEval_smul :
    ∀ {k : ℕ} (α : MultiIdx k) (t : ℝ) (v : Fin k → ℝ),
      monomEval α (t • v) = t ^ totalDeg α * monomEval α v
  | 0, (), _, _ => by simp [monomEval, totalDeg]
  | k + 1, (α, j), t, v => by
      have hinit : Fin.init (t • v) = t • Fin.init v := by ext i; rfl
      simp only [monomEval, totalDeg, hinit, monomEval_smul α t (Fin.init v), Pi.smul_apply,
        smul_eq_mul, mul_pow, pow_add]
      ring

private lemma toFilterGerm_monomialGerm (n : ℕ) :
    ∀ (k : ℕ) (x₀ : Fin n → ℝ) (y₀ : Fin k → ℝ) (α : MultiIdx k),
      ∃ M : IterProd (Fin n → ℂ) k → ℂ,
        TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
            (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀)
            (𝓝 (realEmbed n k x₀ y₀)) le_rfl
            (monomialGerm k (realEmbed n k x₀ y₀) α) = M ∧
        ∀ (x : Fin n → ℝ) (y : Fin k → ℝ),
          M (realEmbed n k x y) = (monomEval α (y - y₀) : ℂ)
  | 0, x₀, y₀, () => by
      refine ⟨fun _ ↦ 1, ?_, fun _ _ ↦ by simp [monomEval]⟩
      rw [monomialGerm, map_one]; rfl
  | k + 1, x₀, y₀, (α, j) => by
      obtain ⟨M', hM'germ, hM'eq⟩ := toFilterGerm_monomialGerm n k x₀ (Fin.init y₀) α
      refine ⟨fun p ↦ M' p.1 * (p.2 - (y₀ (Fin.last k) : ℂ)) ^ j, ?_, fun x y ↦ ?_⟩
      · let q₀ := realEmbed n k x₀ (Fin.init y₀)
        let w₀ : ℂ := (y₀ (Fin.last k) : ℂ)
        change TauCeti.holomorphicStructureSheaf.toFilterGerm
          𝓘(ℂ, IterProd (Fin n → ℂ) k × ℂ)
          (IterProd (Fin n → ℂ) k × ℂ) (q₀, w₀) (𝓝 (q₀, w₀)) le_rfl
          (pullFst q₀ w₀ (monomialGerm k q₀ α) *
            (TauCeti.holomorphicStructureSheaf.evalVertical q₀ w₀ Polynomial.X) ^ j) = _
        rw [map_mul, map_pow, pullFst,
          TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPrecomp, hM'germ,
          TauCeti.holomorphicStructureSheaf.evalVertical_X,
          TauCeti.holomorphicStructureSheaf.toFilterGerm_germOfContMDiff,
          Germ.coe_compTendsto, ← Germ.coe_pow, ← Germ.coe_mul]
        rfl
      · simp only [realEmbed, hM'eq x (Fin.init y), monomEval, Pi.sub_apply,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub]
        have hinit : Fin.init (y - y₀) = Fin.init y - Fin.init y₀ := by ext i; rfl
        rw [hinit]

private lemma analyticAt_iteratedDeriv {h : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h z) :
    ∀ j : ℕ, AnalyticAt ℂ (iteratedDeriv j h) z
  | 0 => by simpa only [iteratedDeriv_zero] using hh
  | j + 1 => by
      rw [iteratedDeriv_succ]
      exact (analyticAt_iteratedDeriv hh j).deriv

private lemma eventually_im_iteratedDeriv_eq_zero {h : ℂ → ℂ} {t₀ : ℝ}
    (hh : AnalyticAt ℂ h (t₀ : ℂ))
    (hreal : ∀ᶠ t : ℝ in 𝓝 t₀, (h (t : ℂ)).im = 0) :
    ∀ j : ℕ, ∀ᶠ t : ℝ in 𝓝 t₀, (iteratedDeriv j h (t : ℂ)).im = 0
  | 0 => by simpa [iteratedDeriv_zero] using hreal
  | j + 1 => by
      have hprev := eventually_im_iteratedDeriv_eq_zero hh hreal j
      have han : ∀ᶠ z in 𝓝 (t₀ : ℂ), AnalyticAt ℂ (iteratedDeriv j h) z :=
        hh.eventually_analyticAt.mono fun _ hz ↦ analyticAt_iteratedDeriv hz j
      have han_real : ∀ᶠ t : ℝ in 𝓝 t₀, AnalyticAt ℂ (iteratedDeriv j h) (t : ℂ) :=
        (Complex.continuous_ofReal.continuousAt.tendsto).eventually han
      filter_upwards [han_real, hprev.eventually_nhds] with t ht hzero
      rw [iteratedDeriv_succ]
      have hderiv : HasDerivAt (fun s : ℝ ↦ iteratedDeriv j h (s : ℂ))
          (deriv (iteratedDeriv j h) (t : ℂ)) t :=
        ht.differentiableAt.hasDerivAt.comp_ofReal
      have him : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv j h (s : ℂ)).im)
          (deriv (iteratedDeriv j h) (t : ℂ)).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hderiv
      have him0 : HasDerivAt (fun s : ℝ ↦ (iteratedDeriv j h (s : ℂ)).im) 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero
      exact him.unique him0

private lemma eventually_im_multiCoeff_eq_zero (n : ℕ) :
    ∀ (k : ℕ) (x₀ : Fin n → ℝ) (y₀ : Fin k → ℝ)
      (g : HolStalk (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀))
      (G : IterProd (Fin n → ℂ) k → ℂ),
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
          (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀)
          (𝓝 (realEmbed n k x₀ y₀)) le_rfl g = G →
      (∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, y₀),
        (G (realEmbed n k p.1 p.2)).im = 0) →
      ∀ α : MultiIdx k,
        ∃ A : (Fin n → ℂ) → ℂ,
          AnalyticAt ℂ A (fun i ↦ (x₀ i : ℂ)) ∧
          TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, Fin n → ℂ) (Fin n → ℂ)
              (projBase k (realEmbed n k x₀ y₀))
              (𝓝 (projBase k (realEmbed n k x₀ y₀))) le_rfl
              (multiCoeff k (realEmbed n k x₀ y₀) g α) = A ∧
          ∀ᶠ x : Fin n → ℝ in 𝓝 x₀, (A (fun i ↦ (x i : ℂ))).im = 0
  | 0, x₀, y₀, g, G, hgG, hreal, () => by
      have hG_an : AnalyticAt ℂ G (fun i ↦ (x₀ i : ℂ)) :=
        TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_nhds_eq_iff_analyticAt.1 ⟨g, hgG⟩
      refine ⟨G, hG_an, hgG, ?_⟩
      have htend : Tendsto (fun x : Fin n → ℝ ↦ (x, y₀)) (𝓝 x₀) (𝓝 (x₀, y₀)) :=
        (continuous_id.prodMk continuous_const).tendsto x₀
      exact htend.eventually hreal
  | k + 1, x₀, y₀, g, G, hgG, hreal, (α, j) => by
      have hG_an : AnalyticAt ℂ G (realEmbed n (k + 1) x₀ y₀) :=
        TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_nhds_eq_iff_analyticAt.1 ⟨g, hgG⟩
      let q₀ := realEmbed n k x₀ (Fin.init y₀)
      let w₀ : ℂ := (y₀ (Fin.last k) : ℂ)
      let c := PowerSeries.coeff j
        (TauCeti.holomorphicStructureSheaf.verticalPowerSeries q₀ w₀ g)
      let C : IterProd (Fin n → ℂ) k → ℂ :=
        fun q ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j (fun w ↦ G (q, w)) w₀
      have hcC : TauCeti.holomorphicStructureSheaf.toFilterGerm
          𝓘(ℂ, IterProd (Fin n → ℂ) k) (IterProd (Fin n → ℂ) k)
          q₀ (𝓝 q₀) le_rfl c = C :=
        TauCeti.holomorphicStructureSheaf.toFilterGerm_coeff_verticalPowerSeries hgG j
      have hC_real : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, Fin.init y₀),
          (C (realEmbed n k p.1 p.2)).im = 0 := by
        let snocMap : ((Fin n → ℝ) × (Fin k → ℝ)) × ℝ →
            (Fin n → ℝ) × (Fin (k + 1) → ℝ) :=
          fun pq ↦ (pq.1.1, Fin.snoc (α := fun _ ↦ ℝ) pq.1.2 pq.2)
        have hsnoc_cont : Continuous snocMap := by
          refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i ↦ ?_)
          refine Fin.lastCases ?_ (fun r ↦ ?_) i
          · simpa only [Fin.snoc_last] using continuous_snd
          · simp only [Fin.snoc_castSucc]
            exact (continuous_apply r).comp (continuous_snd.comp continuous_fst)
        have hsnoc_eq : snocMap ((x₀, Fin.init y₀), y₀ (Fin.last k)) = (x₀, y₀) :=
          Prod.ext rfl (Fin.snoc_init_self y₀)
        have hsnoc_nhds : Tendsto snocMap
            (𝓝 ((x₀, Fin.init y₀), y₀ (Fin.last k))) (𝓝 (x₀, y₀)) := by
          rw [← hsnoc_eq]
          exact hsnoc_cont.tendsto _
        have hreal_prod := hsnoc_nhds.eventually hreal
        rw [nhds_prod_eq, Filter.eventually_prod_iff] at hreal_prod
        rcases hreal_prod with ⟨P₁, hP₁, P₂, hP₂, hP₁₂⟩
        have hG_ev : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, Fin.init y₀),
            AnalyticAt ℂ G (realEmbed n k p.1 p.2, w₀) := by
          have ht : Tendsto (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦
              (realEmbed n k p.1 p.2, w₀))
              (𝓝 (x₀, Fin.init y₀)) (𝓝 (q₀, w₀)) :=
            ((analyticAt_realEmbed n k x₀ (Fin.init y₀)).continuousAt.tendsto).prodMk_nhds
              tendsto_const_nhds
          exact ht.eventually hG_an.eventually_analyticAt
        filter_upwards [hP₁, hG_ev] with p hp hGp
        have hslice_an : AnalyticAt ℂ (fun w ↦ G (realEmbed n k p.1 p.2, w)) w₀ :=
          hGp.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
        have hslice_real : ∀ᶠ t : ℝ in 𝓝 (y₀ (Fin.last k)),
            (G (realEmbed n k p.1 p.2, (t : ℂ))).im = 0 := by
          filter_upwards [hP₂] with t ht
          have hst := hP₁₂ hp ht
          have hinit_s : Fin.init (Fin.snoc (α := fun _ ↦ ℝ) p.2 t) = p.2 :=
            Fin.init_snoc (α := fun _ ↦ ℝ) t p.2
          have hlast_s : Fin.snoc (α := fun _ ↦ ℝ) p.2 t (Fin.last k) = t :=
            Fin.snoc_last (α := fun _ ↦ ℝ) t p.2
          simpa only [snocMap, realEmbed, hinit_s, hlast_s] using hst
        have him_deriv := (eventually_im_iteratedDeriv_eq_zero hslice_an hslice_real j).self_of_nhds
        dsimp only [C]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, him_deriv,
          mul_zero]
      exact eventually_im_multiCoeff_eq_zero n k x₀ (Fin.init y₀) c C hcC hC_real α

private lemma tendsto_realEmbed_line (n k : ℕ) (x₀ : Fin n → ℝ) (y₀ v : Fin k → ℝ) :
    Tendsto (fun t : ℝ ↦ realEmbed n k x₀ (y₀ + t • v))
      (𝓝 (0 : ℝ)) (𝓝 (realEmbed n k x₀ y₀)) := by
  have h1 : Tendsto (fun t : ℝ ↦ (x₀, y₀ + t • v)) (𝓝 (0 : ℝ))
      (𝓝 (x₀, y₀)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (x₀, y₀ + t • v)) (0 : ℝ) :=
      continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
    simpa using hc.tendsto
  exact ((analyticAt_realEmbed n k x₀ y₀).continuousAt.tendsto).comp h1

private lemma isBigO_one_of_analyticAt_realEmbed {n k : ℕ} {x₀ : Fin n → ℝ}
    {y₀ v : Fin k → ℝ} {R : IterProd (Fin n → ℂ) k → ℂ}
    (hRan : AnalyticAt ℂ R (realEmbed n k x₀ y₀)) :
    (fun t : ℝ ↦ R (realEmbed n k x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
      fun _ : ℝ ↦ (1 : ℝ) := by
  have htend : Tendsto (fun t : ℝ ↦ R (realEmbed n k x₀ (y₀ + t • v)))
      (𝓝 (0 : ℝ)) (𝓝 (R (realEmbed n k x₀ y₀))) :=
    hRan.continuousAt.tendsto.comp (tendsto_realEmbed_line n k x₀ y₀ v)
  refine Asymptotics.IsBigO.of_bound (‖R (realEmbed n k x₀ y₀)‖ + 1) ?_
  filter_upwards [htend.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with t ht
  rw [dist_eq_norm] at ht
  have htri := norm_sub_norm_le (R (realEmbed n k x₀ (y₀ + t • v)))
    (R (realEmbed n k x₀ y₀))
  simp only [norm_one, mul_one]
  linarith

private lemma isBigO_of_mem_coordIdeal (n : ℕ) :
    ∀ (k : ℕ) (x₀ : Fin n → ℝ) (y₀ v : Fin k → ℝ)
      (a : HolStalk (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀))
      (A : IterProd (Fin n → ℂ) k → ℂ),
      a ∈ coordIdeal k (realEmbed n k x₀ y₀) →
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
          (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀)
          (𝓝 (realEmbed n k x₀ y₀)) le_rfl a = A →
      (fun t : ℝ ↦ A (realEmbed n k x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t
  | 0, x₀, y₀, v => by
      intro a A ha hA
      rw [coordIdeal, Ideal.mem_bot] at ha
      subst ha
      have hA0 : A =ᶠ[𝓝 (realEmbed n 0 x₀ y₀)] 0 :=
        (TauCeti.holomorphicStructureSheaf.eq_zero_iff_of_toFilterGerm_eq hA).1 rfl
      have ht : Tendsto (fun t : ℝ ↦ realEmbed n 0 x₀ (y₀ + t • v)) (𝓝 (0 : ℝ))
          (𝓝 (realEmbed n 0 x₀ y₀)) := tendsto_const_nhds
      refine Asymptotics.IsBigO.of_bound 0 ?_
      filter_upwards [ht.eventually hA0] with t h0
      rw [h0, Pi.zero_apply, norm_zero, zero_mul]
  | k + 1, x₀, y₀, v => by
      let q₀ := realEmbed n k x₀ (Fin.init y₀)
      let w₀ : ℂ := (y₀ (Fin.last k) : ℂ)
      change ∀ (a : HolStalk (IterProd (Fin n → ℂ) k × ℂ) (q₀, w₀))
          (A : IterProd (Fin n → ℂ) k × ℂ → ℂ),
        a ∈ coordIdeal (k + 1) (q₀, w₀) →
        TauCeti.holomorphicStructureSheaf.toFilterGerm
          𝓘(ℂ, IterProd (Fin n → ℂ) k × ℂ) (IterProd (Fin n → ℂ) k × ℂ)
          (q₀, w₀) (𝓝 (q₀, w₀)) le_rfl a = A →
        (fun t : ℝ ↦ A (realEmbed n (k + 1) x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
          fun t : ℝ ↦ t
      intro a A ha hA
      rcases Submodule.mem_sup.mp ha with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      obtain ⟨A₁, -, hA₁⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ a₁
      obtain ⟨A₂, -, hA₂⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ a₂
      have ht_line : Tendsto (fun t : ℝ ↦ realEmbed n (k + 1) x₀ (y₀ + t • v))
          (𝓝 (0 : ℝ)) (𝓝 (q₀, w₀)) :=
        tendsto_realEmbed_line n (k + 1) x₀ y₀ v
      have hAsum : A =ᶠ[𝓝 (q₀, w₀)] fun p ↦ A₁ p + A₂ p := by
        rw [← Germ.coe_eq, ← hA, map_add, hA₁ _ le_rfl, hA₂ _ le_rfl, ← Germ.coe_add]
        rfl
      have hO₁ :
          (fun t : ℝ ↦ A₁ (realEmbed n (k + 1) x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ t := by
        have hmem_map :
            a₁ ∈ Ideal.span (pullFst q₀ w₀ '' (coordIdeal k q₀ : Set _)) := ha₁
        refine Submodule.span_induction
          (p := fun b _ ↦ ∀ B : IterProd (Fin n → ℂ) k × ℂ → ℂ,
            TauCeti.holomorphicStructureSheaf.toFilterGerm
              𝓘(ℂ, IterProd (Fin n → ℂ) k × ℂ) (IterProd (Fin n → ℂ) k × ℂ)
              (q₀, w₀) (𝓝 (q₀, w₀)) le_rfl b = B →
            (fun t : ℝ ↦ B (realEmbed n (k + 1) x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
              fun t : ℝ ↦ t)
          ?_ ?_ ?_ ?_ hmem_map A₁ (hA₁ _ le_rfl)
        · rintro _ ⟨b, hb, rfl⟩ B hB
          obtain ⟨B₀, -, hB₀⟩ :=
            TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b
          have hBeq : B =ᶠ[𝓝 (q₀, w₀)] fun p ↦ B₀ p.1 := by
            rw [← Germ.coe_eq, ← hB, pullFst,
              TauCeti.holomorphicStructureSheaf.toFilterGerm_stalkPrecomp, hB₀ _ le_rfl,
              Germ.coe_compTendsto]
            rfl
          have hO0 := isBigO_of_mem_coordIdeal n k x₀ (Fin.init y₀) (Fin.init v) b B₀ hb
            (hB₀ _ le_rfl)
          refine hO0.congr' ?_ EventuallyEq.rfl
          filter_upwards [ht_line.eventually hBeq] with t ht
          have hinit : Fin.init (y₀ + t • v) = Fin.init y₀ + t • Fin.init v := by ext i; rfl
          simpa only [realEmbed, hinit] using ht.symm
        · intro B hB
          have hB0 : B =ᶠ[𝓝 (q₀, w₀)] 0 :=
            (TauCeti.holomorphicStructureSheaf.eq_zero_iff_of_toFilterGerm_eq hB).1 rfl
          refine (Asymptotics.isBigO_zero (fun t : ℝ ↦ t) (𝓝 (0 : ℝ))).congr' ?_
            EventuallyEq.rfl
          filter_upwards [ht_line.eventually hB0] with t ht
          exact ht.symm
        · intro b₁ b₂ _ _ ih₁ ih₂ B hB
          obtain ⟨B₁, -, hB₁⟩ :=
            TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b₁
          obtain ⟨B₂, -, hB₂⟩ :=
            TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b₂
          have hBeq : B =ᶠ[𝓝 (q₀, w₀)] fun p ↦ B₁ p + B₂ p := by
            rw [← Germ.coe_eq, ← hB, map_add, hB₁ _ le_rfl, hB₂ _ le_rfl,
              ← Germ.coe_add]
            rfl
          refine ((ih₁ B₁ (hB₁ _ le_rfl)).add (ih₂ B₂ (hB₂ _ le_rfl))).congr' ?_
            EventuallyEq.rfl
          filter_upwards [ht_line.eventually hBeq] with t ht
          exact ht.symm
        · intro r b _ ihb B hB
          obtain ⟨R, hRan, hR⟩ :=
            TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq _ r
          obtain ⟨B₀, -, hB₀⟩ :=
            TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b
          have hBeq : B =ᶠ[𝓝 (q₀, w₀)] fun p ↦ R p * B₀ p := by
            rw [← Germ.coe_eq, ← hB, smul_eq_mul, map_mul, hR _ le_rfl, hB₀ _ le_rfl,
              ← Germ.coe_mul]
            rfl
          have hR_O := isBigO_one_of_analyticAt_realEmbed (k := k + 1) (v := v) hRan
          have hmul := hR_O.mul (ihb B₀ (hB₀ _ le_rfl))
          refine hmul.congr' ?_ (Eventually.of_forall fun t ↦ one_mul t)
          filter_upwards [ht_line.eventually hBeq] with t ht
          exact ht.symm
      have hO₂ :
          (fun t : ℝ ↦ A₂ (realEmbed n (k + 1) x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ t := by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha₂
        obtain ⟨R, hRan, hR⟩ :=
          TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq _ r
        have hA₂eq : A₂ =ᶠ[𝓝 (q₀, w₀)] fun p ↦ (p.2 - w₀) * R p := by
          rw [← Germ.coe_eq, ← hA₂ _ le_rfl, hr, map_mul,
            TauCeti.holomorphicStructureSheaf.evalVertical_X,
            TauCeti.holomorphicStructureSheaf.toFilterGerm_germOfContMDiff, hR _ le_rfl,
            ← Germ.coe_mul]
          rfl
        have hR_O := isBigO_one_of_analyticAt_realEmbed (k := k + 1) (v := v) hRan
        have hZ_O :
            (fun t : ℝ ↦ ((y₀ + t • v) (Fin.last k) : ℂ) - w₀) =O[𝓝 (0 : ℝ)]
              fun t : ℝ ↦ t := by
          refine Asymptotics.IsBigO.of_bound ‖v (Fin.last k)‖
            (Eventually.of_forall fun t ↦ ?_)
          simp only [w₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
            Complex.ofReal_mul, add_sub_cancel_left, norm_mul, Complex.norm_real]
          rw [mul_comm]
        refine (hZ_O.mul hR_O).congr' ?_ (Eventually.of_forall fun t ↦ mul_one t)
        filter_upwards [ht_line.eventually hA₂eq] with t ht
        simpa only [realEmbed] using ht.symm
      refine (hO₁.add hO₂).congr' ?_ EventuallyEq.rfl
      filter_upwards [ht_line.eventually hAsum] with t ht
      exact ht.symm

private lemma isBigO_of_mem_coordIdeal_pow (n k : ℕ) (x₀ : Fin n → ℝ)
    (y₀ v : Fin k → ℝ) :
    ∀ (D : ℕ) (h : HolStalk (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀))
      (H : IterProd (Fin n → ℂ) k → ℂ),
      h ∈ coordIdeal k (realEmbed n k x₀ y₀) ^ D →
      TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
          (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀)
          (𝓝 (realEmbed n k x₀ y₀)) le_rfl h = H →
      (fun t : ℝ ↦ H (realEmbed n k x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
        fun t : ℝ ↦ t ^ D
  | 0, h, H, _, hH => by
      have hH_an : AnalyticAt ℂ H (realEmbed n k x₀ y₀) :=
        TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_nhds_eq_iff_analyticAt.1 ⟨h, hH⟩
      simpa only [pow_zero] using isBigO_one_of_analyticAt_realEmbed (v := v) hH_an
  | D + 1, h, H, hh, hH => by
      rw [pow_succ] at hh
      have ht_line := tendsto_realEmbed_line n k x₀ y₀ v
      refine Submodule.mul_induction_on
        (C := fun b ↦ ∀ B : IterProd (Fin n → ℂ) k → ℂ,
          TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
              (IterProd (Fin n → ℂ) k) (realEmbed n k x₀ y₀)
              (𝓝 (realEmbed n k x₀ y₀)) le_rfl b = B →
          (fun t : ℝ ↦ B (realEmbed n k x₀ (y₀ + t • v))) =O[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ t ^ (D + 1))
        hh (fun a ha b hb B hB ↦ ?_) (fun a b iha ihb B hB ↦ ?_) H hH
      · obtain ⟨A, -, hA⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ a
        obtain ⟨B₀, -, hB₀⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b
        have hBeq : B =ᶠ[𝓝 (realEmbed n k x₀ y₀)] fun p ↦ A p * B₀ p := by
          rw [← Germ.coe_eq, ← hB, map_mul, hA _ le_rfl, hB₀ _ le_rfl, ← Germ.coe_mul]
          rfl
        have hO₁ := isBigO_of_mem_coordIdeal_pow n k x₀ y₀ v D a A ha (hA _ le_rfl)
        have hO₂ := isBigO_of_mem_coordIdeal n k x₀ y₀ v b B₀ hb (hB₀ _ le_rfl)
        refine (hO₁.mul hO₂).congr' ?_ (Eventually.of_forall fun t ↦ (pow_succ t D).symm)
        filter_upwards [ht_line.eventually hBeq] with t ht
        exact ht.symm
      · obtain ⟨A, -, hA⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ a
        obtain ⟨B₀, -, hB₀⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq _ b
        have hBeq : B =ᶠ[𝓝 (realEmbed n k x₀ y₀)] fun p ↦ A p + B₀ p := by
          rw [← Germ.coe_eq, ← hB, map_add, hA _ le_rfl, hB₀ _ le_rfl, ← Germ.coe_add]
          rfl
        refine ((iha A (hA _ le_rfl)).add (ihb B₀ (hB₀ _ le_rfl))).congr' ?_ EventuallyEq.rfl
        filter_upwards [ht_line.eventually hBeq] with t ht
        exact ht.symm

/-! ### 4. Polynomial Non-Vanishing and Real Denef–van den Dries Factorization -/

private lemma exists_eval_monom_sum_ne_zero :
    ∀ {k : ℕ} (B : Finset (MultiIdx k)) (c : MultiIdx k → ℝ),
      (∃ α ∈ B, c α ≠ 0) →
      ∃ v : Fin k → ℝ, ∑ α ∈ B, c α * monomEval α v ≠ 0
  | 0, B, c, ⟨(), hmem, hc⟩ => by
      refine ⟨Fin.elim0, ?_⟩
      have hB : B = {()} := by
        ext ⟨⟩; simpa using hmem
      simpa [hB, monomEval] using hc
  | k + 1, B, c, ⟨(α₀, j₀), hmem, hc⟩ => by
      classical
      let J : Finset ℕ := B.image Prod.snd
      let coeffAt (j : ℕ) (w : Fin k → ℝ) : ℝ :=
        ∑ α ∈ (B.filter fun p ↦ p.2 = j).image Prod.fst, c (α, j) * monomEval α w
      have hα₀ : α₀ ∈ (B.filter fun p ↦ p.2 = j₀).image Prod.fst :=
        Finset.mem_image.mpr ⟨(α₀, j₀), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩
      obtain ⟨w, hw⟩ := exists_eval_monom_sum_ne_zero
        ((B.filter fun p ↦ p.2 = j₀).image Prod.fst) (fun α ↦ c (α, j₀))
        ⟨α₀, hα₀, hc⟩
      let P : Polynomial ℝ := ∑ j ∈ J, Polynomial.monomial j (coeffAt j w)
      have hP_ne : P ≠ 0 := by
        intro hP0
        have hcj : P.coeff j₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
        have hcoeff_eq : P.coeff j₀ = coeffAt j₀ w := by
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial]
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot
            exact absurd (Finset.mem_image.mpr ⟨(α₀, j₀), hmem, rfl⟩) hnot
        exact hw (hcoeff_eq.symm.trans hcj)
      have hroot_fin : (P.roots.toFinset : Set ℝ).Finite := Finset.finite_toSet P.roots.toFinset
      have hex_t : ∃ t : ℝ, P.eval t ≠ 0 := by
        by_contra! hall
        have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
        obtain ⟨t, -, ht⟩ := hinf.exists_notMem_finite hroot_fin
        exact ht (Finset.mem_coe.mpr
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr (hall t))))
      obtain ⟨t, ht⟩ := hex_t
      refine ⟨Fin.snoc (α := fun _ ↦ ℝ) w t, ?_⟩
      have hsum_eq :
          ∑ p ∈ B, c p * monomEval p (Fin.snoc (α := fun _ ↦ ℝ) w t) = P.eval t := by
        rw [Polynomial.eval_finsetSum]
        have hpart : B = J.biUnion fun j ↦ B.filter fun p ↦ p.2 = j := by
          ext p
          simp only [J, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
          exact ⟨fun hp ↦ ⟨p.2, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
        conv_lhs => rw [hpart]
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.eval_monomial, Finset.sum_mul]
          refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ Finset.mem_image_of_mem _ hp)
            (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext heq
              ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm))
            (fun α hα ↦ by
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hα
              exact ⟨p, hp, rfl⟩)
            (fun p hp ↦ ?_)
          have hp2 : p.2 = j := (Finset.mem_filter.mp hp).2
          rcases p with ⟨α, j'⟩
          dsimp only at hp2 ⊢
          subst hp2
          simp only [monomEval, Fin.init_snoc, Fin.snoc_last, mul_assoc]
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      rwa [hsum_eq]

private lemma not_eventuallyEq_zero_of_poly_add_isBigO {D : ℕ} {a : ℕ → ℝ} {R : ℝ → ℝ}
    (ha : ∃ d < D, a d ≠ 0) (hR : R =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ D) :
    ¬ (fun t : ℝ ↦ (∑ d ∈ Finset.range D, a d * t ^ d) + R t) =ᶠ[𝓝 (0 : ℝ)] 0 := by
  classical
  let d₀ : ℕ := Nat.find ha
  have hd₀_lt : d₀ < D := (Nat.find_spec ha).1
  have hd₀_ne : a d₀ ≠ 0 := (Nat.find_spec ha).2
  have hd₀_min : ∀ d < d₀, a d = 0 := fun d hd ↦ by
    by_contra hne
    exact Nat.find_min ha hd ⟨hd.trans hd₀_lt, hne⟩
  intro hzero
  obtain ⟨C, hC⟩ := hR.bound
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  let B : ℝ := ∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), |a d|
  have hsum_split : ∀ t : ℝ, ∑ d ∈ Finset.range D, a d * t ^ d =
      a d₀ * t ^ d₀ + ∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d := by
    intro t
    have hsub : Finset.range D = insert d₀ ((Finset.range D).filter (fun d ↦ d < d₀) ∪
        (Finset.range D).filter (fun d ↦ d₀ < d)) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      have := hd₀_lt
      omega
    have hdisj : Disjoint ((Finset.range D).filter (fun d ↦ d < d₀))
        ((Finset.range D).filter (fun d ↦ d₀ < d)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hnot : d₀ ∉ (Finset.range D).filter (fun d ↦ d < d₀) ∪
        (Finset.range D).filter (fun d ↦ d₀ < d) := by
      simp
    conv_lhs => rw [hsub]
    rw [Finset.sum_insert hnot, Finset.sum_union hdisj]
    have hlt0 : ∑ d ∈ (Finset.range D).filter (fun d ↦ d < d₀), a d * t ^ d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by rw [hd₀_min d (Finset.mem_filter.mp hd).2, zero_mul]
    rw [hlt0, zero_add]
  have hev_t : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      |t| < 1 ∧ (a d₀ * t ^ d₀ +
        (∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d) + R t = 0) ∧
      ‖R t‖ ≤ C * ‖t ^ D‖ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one, hzero, hC] with t ht h0 hbound
    refine ⟨by simpa [Metric.mem_ball, dist_eq_norm] using ht, ?_, hbound⟩
    simpa [hsum_split t] using h0
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev_t
  let t : ℝ := min (δ / 2) (|a d₀| / (2 * (B + max C 0 + 1)))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hden_pos : 0 < 2 * (B + max C 0 + 1) := by linarith
  have ht_pos : 0 < t := lt_min (half_pos hδ) (div_pos (abs_pos.mpr hd₀_ne) hden_pos)
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  obtain ⟨ht1, h0, hRbd⟩ := hball ht_ball
  rw [abs_of_pos ht_pos] at ht1
  have hpow_pos : 0 < t ^ d₀ := pow_pos ht_pos d₀
  have hR_le : |R t| ≤ max C 0 * t ^ D := by
    have h1 : |R t| ≤ C * t ^ D := by
      simpa only [Real.norm_eq_abs, abs_pow, abs_of_pos ht_pos] using hRbd
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht_pos.le D))
  have hD_le : t ^ D ≤ t * t ^ d₀ := by
    have h1 : D = (D - d₀ - 1) + 1 + d₀ := by omega
    rw [h1, pow_add, pow_add, pow_one]
    have hle1 : t ^ (D - d₀ - 1) ≤ 1 := pow_le_one₀ ht_pos.le ht1.le
    nlinarith [mul_nonneg ht_pos.le hpow_pos.le]
  have hsum_le : |∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d| ≤
      B * (t * t ^ d₀) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_gt : d₀ < d := (Finset.mem_filter.mp hd).2
    rw [abs_mul, abs_pow, abs_of_pos ht_pos]
    have hd_pow : t ^ d ≤ t * t ^ d₀ := by
      have h1 : d = (d - d₀ - 1) + 1 + d₀ := by omega
      rw [h1, pow_add, pow_add, pow_one]
      have hle1 : t ^ (d - d₀ - 1) ≤ 1 := pow_le_one₀ ht_pos.le ht1.le
      nlinarith [mul_nonneg ht_pos.le hpow_pos.le]
    exact mul_le_mul_of_nonneg_left hd_pow (abs_nonneg _)
  have ha_eq : a d₀ * t ^ d₀ =
      -(∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d) - R t := by linarith
  have habs : |a d₀| * t ^ d₀ ≤ (B + max C 0) * (t * t ^ d₀) := by
    have h1 : |a d₀| * t ^ d₀ = |a d₀ * t ^ d₀| := by
      rw [abs_mul, abs_of_pos hpow_pos]
    rw [h1, ha_eq]
    calc
      |-(∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d) - R t|
          ≤ |-(∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d)| + |R t| :=
            abs_sub _ _
      _ = |∑ d ∈ (Finset.range D).filter (fun d ↦ d₀ < d), a d * t ^ d| + |R t| := by
            rw [abs_neg]
      _ ≤ B * (t * t ^ d₀) + max C 0 * t ^ D := add_le_add hsum_le hR_le
      _ ≤ B * (t * t ^ d₀) + max C 0 * (t * t ^ d₀) := by
            linarith [mul_le_mul_of_nonneg_left hD_le hC0]
      _ = (B + max C 0) * (t * t ^ d₀) := by ring
  have habs' : |a d₀| ≤ (B + max C 0) * t := by
    have : |a d₀| * t ^ d₀ ≤ ((B + max C 0) * t) * t ^ d₀ := by linarith
    exact le_of_mul_le_mul_right this hpow_pos
  have ht_le : t ≤ |a d₀| / (2 * (B + max C 0 + 1)) := min_le_right _ _
  have hstrict : (B + max C 0) * t < |a d₀| := by
    have h1 : (B + max C 0) * t ≤ (B + max C 0) * (|a d₀| / (2 * (B + max C 0 + 1))) :=
      mul_le_mul_of_nonneg_left ht_le (by linarith)
    have h2 : (B + max C 0) * (|a d₀| / (2 * (B + max C 0 + 1))) < |a d₀| := by
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      nlinarith [abs_pos.mpr hd₀_ne]
    exact h1.trans_lt h2
  linarith

private noncomputable def toIterEquiv (n : ℕ) :
    ∀ k : ℕ, (Fin n ⊕ Fin k → ℂ) ≃L[ℂ] IterProd (Fin n → ℂ) k
  | 0 =>
      { toFun := fun z i ↦ z (Sum.inl i)
        invFun := fun x v ↦ match v with | Sum.inl i => x i | Sum.inr j => j.elim0
        left_inv := fun z ↦ by
          ext (i | j)
          · rfl
          · exact j.elim0
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_pi fun i ↦ continuous_apply (Sum.inl i)
        continuous_invFun := continuous_pi fun v ↦ match v with
          | Sum.inl i => continuous_apply i
          | Sum.inr j => j.elim0 }
  | k + 1 =>
      let split : (Fin n ⊕ Fin (k + 1) → ℂ) ≃L[ℂ] (Fin n ⊕ Fin k → ℂ) × ℂ :=
        { toFun := fun z ↦
            (fun v ↦ match v with
              | Sum.inl i => z (Sum.inl i)
              | Sum.inr j => z (Sum.inr j.castSucc),
             z (Sum.inr (Fin.last k)))
          invFun := fun p v ↦ match v with
            | Sum.inl i => p.1 (Sum.inl i)
            | Sum.inr j => Fin.snoc (α := fun _ ↦ ℂ) (fun r ↦ p.1 (Sum.inr r)) p.2 j
          left_inv := fun z ↦ by
            ext (i | j)
            · rfl
            · refine Fin.lastCases ?_ (fun r ↦ ?_) j
              · simp
              · simp
          right_inv := fun ⟨q, w⟩ ↦ by
            apply Prod.ext
            · ext (i | r) <;> simp
            · simp
          map_add' := fun _ _ ↦ by
            apply Prod.ext
            · ext (i | j) <;> rfl
            · rfl
          map_smul' := fun _ _ ↦ by
            apply Prod.ext
            · ext (i | j) <;> rfl
            · rfl
          continuous_toFun :=
            (continuous_pi fun v ↦ match v with
              | Sum.inl i => continuous_apply (Sum.inl i)
              | Sum.inr j => continuous_apply (Sum.inr j.castSucc)).prodMk
              (continuous_apply (Sum.inr (Fin.last k)))
          continuous_invFun := continuous_pi fun v ↦ match v with
            | Sum.inl i => (continuous_apply (Sum.inl i)).comp continuous_fst
            | Sum.inr j => by
                refine Fin.lastCases ?_ (fun r ↦ ?_) j
                · simpa only [Fin.snoc_last] using continuous_snd
                · simp only [Fin.snoc_castSucc]
                  exact (continuous_apply (Sum.inr r)).comp continuous_fst }
      split.trans ((toIterEquiv n k).prodCongr (ContinuousLinearEquiv.refl ℂ ℂ))

private lemma toIterEquiv_real (n : ℕ) :
    ∀ (k : ℕ) (x : Fin n → ℝ) (y : Fin k → ℝ),
      toIterEquiv n k (fun v : Fin n ⊕ Fin k ↦ ((Sum.elim x y v : ℝ) : ℂ)) =
        realEmbed n k x y
  | 0, x, y => by
      ext i
      rfl
  | k + 1, x, y => by
      simp only [toIterEquiv, ContinuousLinearEquiv.trans_apply,
        ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
        ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, realEmbed]
      refine Prod.ext ?_ rfl
      dsimp only
      rw [← toIterEquiv_real n k x (Fin.init y)]
      congr 1
      ext (i | j) <;> rfl

private lemma analyticAt_monomEval :
    ∀ {k' : ℕ} (α : MultiIdx k') (y₀' : Fin k' → ℝ),
      AnalyticAt ℝ (fun y : Fin k' → ℝ ↦ monomEval α (y - y₀')) y₀'
  | 0, (), _ => analyticAt_const
  | k'' + 1, (α', m), y₀' => by
      have hinit : AnalyticAt ℝ (fun y : Fin (k'' + 1) → ℝ ↦ Fin.init y) y₀' :=
        analyticAt_pi_iff.2 fun i : Fin k'' ↦
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k'' + 1) ↦ ℝ)
            (Fin.castSucc i)).analyticAt y₀'
      have h1 : AnalyticAt ℝ (fun y : Fin (k'' + 1) → ℝ ↦
          monomEval α' (Fin.init (y - y₀'))) y₀' := by
        have heq : (fun y : Fin (k'' + 1) → ℝ ↦ monomEval α' (Fin.init (y - y₀'))) =
            (fun z : Fin k'' → ℝ ↦ monomEval α' (z - Fin.init y₀')) ∘ Fin.init := by
          ext y; congr 1
        rw [heq]
        exact (analyticAt_monomEval α' (Fin.init y₀')).comp hinit
      have h2 : AnalyticAt ℝ (fun y : Fin (k'' + 1) → ℝ ↦
          (y (Fin.last k'') - y₀' (Fin.last k'')) ^ m) y₀' :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k'' + 1) ↦ ℝ)
          (Fin.last k'')).analyticAt y₀').sub analyticAt_const).pow m
      exact h1.mul h2

/-- **Denef–van den Dries Lemma 4.5 (real-analytic ideal factorization).**
Every real-analytic function `f (x, y)` at `(x₀, y₀) ∈ ℝ^n × ℝ^k` admits a finite
factorization `f (x, y) = ∑ j, a_j(x) * u_j(x, y)` near `(x₀, y₀)` with `a_j`
real-analytic at `x₀` and `u_j` real-analytic at `(x₀, y₀)` such that no nontrivial
`ℝ`-linear combination of the slices `y ↦ u_j(x₀, y)` vanishes identically near `y₀`. -/
theorem exists_analytic_factorization_denef_vdd {n k : ℕ}
    {f : (Fin n → ℝ) × (Fin k → ℝ) → ℝ} {x₀ : Fin n → ℝ} {y₀ : Fin k → ℝ}
    (hf : AnalyticAt ℝ f (x₀, y₀)) :
    ∃ (N : ℕ) (a : Fin N → (Fin n → ℝ) → ℝ)
      (u : Fin N → (Fin n → ℝ) × (Fin k → ℝ) → ℝ),
      (∀ j, AnalyticAt ℝ (a j) x₀) ∧
      (∀ j, AnalyticAt ℝ (u j) (x₀, y₀)) ∧
      (∀ᶠ p in 𝓝 (x₀, y₀), f p = ∑ j : Fin N, a j p.1 * u j p) ∧
      (∀ c : Fin N → ℝ, (∃ j, c j ≠ 0) →
        ¬ (fun y : Fin k → ℝ ↦ ∑ j : Fin N, c j * u j (x₀, y)) =ᶠ[𝓝 y₀] 0) := by
  classical
  let eR : (Fin n ⊕ Fin k → ℝ) ≃L[ℝ] (Fin n → ℝ) × (Fin k → ℝ) :=
    { toFun := fun z ↦ (fun i ↦ z (Sum.inl i), fun j ↦ z (Sum.inr j))
      invFun := fun p ↦ Sum.elim p.1 p.2
      left_inv := fun z ↦ by ext (i | j) <;> rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      continuous_toFun :=
        (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
          (continuous_pi fun j ↦ continuous_apply (Sum.inr j))
      continuous_invFun := continuous_pi fun v ↦ match v with
        | Sum.inl i => (continuous_apply i).comp continuous_fst
        | Sum.inr j => (continuous_apply j).comp continuous_snd }
  have hf_sum : AnalyticAt ℝ (f ∘ eR) (Sum.elim x₀ y₀) :=
    hf.comp_of_eq (eR.analyticAt _) rfl
  obtain ⟨r, hr, F₀, hF₀_an, hF₀_eq, _⟩ := hf_sum.exists_complexification
  let F : IterProd (Fin n → ℂ) k → ℂ := F₀ ∘ (toIterEquiv n k).symm
  let p₀ : IterProd (Fin n → ℂ) k := realEmbed n k x₀ y₀
  have hF_an : AnalyticAt ℂ F p₀ := by
    have hpt : (toIterEquiv n k).symm p₀ =
        fun v : Fin n ⊕ Fin k ↦ ((Sum.elim x₀ y₀ v : ℝ) : ℂ) := by
      dsimp only [p₀]
      rw [← toIterEquiv_real n k x₀ y₀, ContinuousLinearEquiv.symm_apply_apply]
    exact (hF₀_an _ (Metric.mem_ball_self hr)).comp_of_eq
      ((toIterEquiv n k).symm.analyticAt p₀) hpt
  have hF_real : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, y₀),
      F (realEmbed n k p.1 p.2) = (f p : ℂ) := by
    have ht : Tendsto (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦ Sum.elim p.1 p.2)
        (𝓝 (x₀, y₀)) (𝓝 (Sum.elim x₀ y₀)) := eR.symm.continuous.tendsto (x₀, y₀)
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with p hp
    dsimp only [F, Function.comp_apply]
    rw [← toIterEquiv_real n k p.1 p.2, ContinuousLinearEquiv.symm_apply_apply, hF₀_eq _ hp]
    rfl
  obtain ⟨g, hg⟩ := TauCeti.holomorphicStructureSheaf.exists_toFilterGerm_eq_of_analyticAt hF_an
  let I₀ : Ideal (HolStalk (Fin n → ℂ) (projBase k p₀)) :=
    Ideal.span (Set.range (multiCoeff k p₀ g))
  have hI₀_fg : I₀.FG := IsNoetherian.noetherian I₀
  obtain ⟨T, hT_sub, hT_span⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (Set.range (multiCoeff k p₀ g))).mp hI₀_fg
  have hT_pre : ∀ t ∈ T, ∃ α : MultiIdx k, multiCoeff k p₀ g α = t :=
    fun t ht ↦ hT_sub ht
  choose pre hpre using hT_pre
  let S : Finset (MultiIdx k) := T.attach.image fun t ↦ pre t.val t.property
  let D : ℕ := S.sup totalDeg + 1
  let B : Finset (MultiIdx k) := finsetMultiIdxLt k D
  have hSB : S ⊆ B := by
    intro α hα
    rw [mem_finsetMultiIdxLt_iff]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := totalDeg) hα)
  have hI₀_eq : I₀ = Ideal.span (multiCoeff k p₀ g '' (B : Set (MultiIdx k))) := by
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_subset_range _ _))
    have hT_span' : Ideal.span (Set.range (multiCoeff k p₀ g)) =
        Ideal.span (T : Set (HolStalk (Fin n → ℂ) (projBase k p₀))) := hT_span
    dsimp only [I₀]
    rw [hT_span']
    refine Ideal.span_le.mpr fun t ht ↦ Ideal.subset_span ?_
    refine ⟨pre t ht,
      hSB (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩), hpre t ht⟩
  let g' : HolStalk (IterProd (Fin n → ℂ) k) p₀ :=
    g - ∑ β ∈ B, pullBase k p₀ (multiCoeff k p₀ g β) * monomialGerm k p₀ β
  have hg'_mem : ∀ α : MultiIdx k, multiCoeff k p₀ g' α ∈ I₀ := by
    intro α
    rw [multiCoeff_sub, multiCoeff_sum]
    refine Ideal.sub_mem _ (Ideal.subset_span ⟨α, rfl⟩) (Ideal.sum_mem _ fun β _ ↦ ?_)
    rw [multiCoeff_pullBase_mul_monomial]
    split_ifs
    · exact Ideal.subset_span ⟨β, rfl⟩
    · exact Ideal.zero_mem _
  have hg'_van : ∀ α : MultiIdx k, totalDeg α < D → multiCoeff k p₀ g' α = 0 := by
    intro α hα
    rw [multiCoeff_sub, multiCoeff_sum]
    have hαB : α ∈ B := (mem_finsetMultiIdxLt_iff k D α).mpr hα
    have hsum : ∑ β ∈ B, multiCoeff k p₀
        (pullBase k p₀ (multiCoeff k p₀ g β) * monomialGerm k p₀ β) α =
        multiCoeff k p₀ g α := by
      rw [Finset.sum_eq_single α]
      · simp [multiCoeff_pullBase_mul_monomial]
      · intro β _ hβα
        rw [multiCoeff_pullBase_mul_monomial]
        simp [Ne.symm hβα]
      · intro hnot; exact absurd hαB hnot
    rw [hsum, sub_self]
  have hg'_ideal : g' ∈ Ideal.map (pullBase k p₀) I₀ * coordIdeal k p₀ ^ D :=
    mem_ideal_mul_coordIdeal_pow k p₀ I₀ g' D hg'_mem hg'_van
  rw [hI₀_eq, Ideal.map_span, ← Set.image_comp] at hg'_ideal
  obtain ⟨h, hh_mem, hg'_eq⟩ :=
    (mem_span_finset_mul_iff B (fun β ↦ pullBase k p₀ (multiCoeff k p₀ g β))
      (coordIdeal k p₀ ^ D) g').mp hg'_ideal
  have hg_fac : g = ∑ β ∈ B, pullBase k p₀ (multiCoeff k p₀ g β) *
      (monomialGerm k p₀ β + h β) := by
    have h1 : g = g' +
        ∑ β ∈ B, pullBase k p₀ (multiCoeff k p₀ g β) * monomialGerm k p₀ β := by
      dsimp only [g']; ring
    conv_lhs => rw [h1, hg'_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  have hF_im : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, y₀),
      (F (realEmbed n k p.1 p.2)).im = 0 :=
    hF_real.mono fun p hp ↦ by rw [hp, Complex.ofReal_im]
  choose A hA_an hA_germ hA_im using fun β : MultiIdx k ↦
    eventually_im_multiCoeff_eq_zero n k x₀ y₀ g F (hg _ le_rfl) hF_im β
  choose M hM_germ hM_eq using fun β : MultiIdx k ↦ toFilterGerm_monomialGerm n k x₀ y₀ β
  choose H hH_an hH_germ using fun β : MultiIdx k ↦
    TauCeti.holomorphicStructureSheaf.exists_analyticAt_toFilterGerm_eq p₀ (h β)
  have hF_eq_sum :
      F =ᶠ[𝓝 p₀] fun q ↦ ∑ β ∈ B, A β (projBase k q) * (M β q + H β q) := by
    rw [← Germ.coe_eq, ← hg _ le_rfl, hg_fac, map_sum]
    have hterm : ∀ β ∈ B,
        TauCeti.holomorphicStructureSheaf.toFilterGerm 𝓘(ℂ, IterProd (Fin n → ℂ) k)
            (IterProd (Fin n → ℂ) k) p₀ (𝓝 p₀) le_rfl
            (pullBase k p₀ (multiCoeff k p₀ g β) * (monomialGerm k p₀ β + h β)) =
          ((fun q ↦ A β (projBase k q) * (M β q + H β q)) : Germ (𝓝 p₀) ℂ) := by
      intro β _
      rw [map_mul, map_add, toFilterGerm_pullBase k p₀ _ _ (hA_germ β), hM_germ β,
        hH_germ β _ le_rfl, ← Germ.coe_add, ← Germ.coe_mul]
      rfl
    rw [Finset.sum_congr rfl hterm]
    change ∑ x ∈ B, (Germ.coeAddHom (M := ℂ) (𝓝 p₀))
        (fun q ↦ A x (projBase k q) * (M x q + H x q)) = _
    rw [← map_sum]
    exact congrArg (↑· : (IterProd (Fin n → ℂ) k → ℂ) → Germ (𝓝 p₀) ℂ)
      (funext fun q ↦ Finset.sum_apply q B _)
  let eB : B ≃ Fin B.card := B.equivFin
  let a : Fin B.card → (Fin n → ℝ) → ℝ :=
    fun j x ↦ (A (eB.symm j).val (fun i ↦ (x i : ℂ))).re
  let u : Fin B.card → (Fin n → ℝ) × (Fin k → ℝ) → ℝ :=
    fun j p ↦ monomEval (eB.symm j).val (p.2 - y₀) + (H (eB.symm j).val (realEmbed n k p.1 p.2)).re
  refine ⟨B.card, a, u, ?_, ?_, ?_, ?_⟩
  · intro j
    have hreal_pi : AnalyticAt ℝ (fun x : Fin n → ℝ ↦ fun i ↦ (x i : ℂ)) x₀ :=
      analyticAt_pi_iff.2 fun i ↦
        (Complex.ofRealCLM.analyticAt _).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).analyticAt x₀)
    exact (Complex.reCLM.analyticAt _).comp
      (((hA_an (eB.symm j).val).restrictScalars (𝕜 := ℝ)).comp hreal_pi)
  · intro j
    have hmon_an : AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦
        monomEval (eB.symm j).val (p.2 - y₀)) (x₀, y₀) :=
      (analyticAt_monomEval (eB.symm j).val y₀).comp_of_eq analyticAt_snd rfl
    have hH_re : AnalyticAt ℝ (fun p : (Fin n → ℝ) × (Fin k → ℝ) ↦
        (H (eB.symm j).val (realEmbed n k p.1 p.2)).re) (x₀, y₀) :=
      (Complex.reCLM.analyticAt _).comp_of_eq
        (((hH_an (eB.symm j).val).restrictScalars (𝕜 := ℝ)).comp_of_eq
          (analyticAt_realEmbed n k x₀ y₀) rfl) rfl
    exact hmon_an.add hH_re
  · have hA_im_all : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, y₀),
        ∀ β ∈ B, (A β (fun i ↦ (p.1 i : ℂ))).im = 0 := by
      have h1 : ∀ᶠ x : Fin n → ℝ in 𝓝 x₀,
          ∀ β ∈ B, (A β (fun i ↦ (x i : ℂ))).im = 0 :=
        Filter.eventually_all_finset B |>.mpr fun β _ ↦ hA_im β
      exact (continuous_fst.tendsto (x₀, y₀)).eventually h1
    have hF_emb : ∀ᶠ p : (Fin n → ℝ) × (Fin k → ℝ) in 𝓝 (x₀, y₀),
        F (realEmbed n k p.1 p.2) =
          ∑ β ∈ B, A β (fun i ↦ (p.1 i : ℂ)) *
            ((monomEval β (p.2 - y₀) : ℂ) + H β (realEmbed n k p.1 p.2)) := by
      have hten := (analyticAt_realEmbed n k x₀ y₀).continuousAt.tendsto
      filter_upwards [hten.eventually hF_eq_sum] with p hp
      simpa only [projBase_realEmbed, hM_eq] using hp
    filter_upwards [hF_real, hF_emb, hA_im_all] with p hpF hpSum hpIm
    have hre := congrArg Complex.re (hpF.symm.trans hpSum)
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hsum_B : ∑ β ∈ B, (A β (fun i ↦ (p.1 i : ℂ)) *
        ((monomEval β (p.2 - y₀) : ℂ) + H β (realEmbed n k p.1 p.2))).re =
        ∑ β : B, (A β.val (fun i ↦ (p.1 i : ℂ))).re *
          (monomEval β.val (p.2 - y₀) + (H β.val (realEmbed n k p.1 p.2)).re) := by
      rw [← Finset.sum_attach B]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Complex.mul_re, hpIm β.val β.property, zero_mul, sub_zero, Complex.add_re,
        Complex.ofReal_re]
    rw [hsum_B]
    exact (Equiv.sum_comp eB.symm fun β : B ↦ (A β.val (fun i ↦ (p.1 i : ℂ))).re *
      (monomEval β.val (p.2 - y₀) + (H β.val (realEmbed n k p.1 p.2)).re)).symm
  · intro c ⟨j₀, hj₀⟩ hvan
    let cB : MultiIdx k → ℝ := fun β ↦ if hβ : β ∈ B then c (eB ⟨β, hβ⟩) else 0
    have hex_cB : ∃ β ∈ B, cB β ≠ 0 := by
      refine ⟨(eB.symm j₀).val, (eB.symm j₀).property, ?_⟩
      simpa [cB, (eB.symm j₀).property] using hj₀
    obtain ⟨v, hv⟩ := exists_eval_monom_sum_ne_zero B cB hex_cB
    have hline_zero :
        (fun t : ℝ ↦ ∑ j : Fin B.card, c j * u j (x₀, y₀ + t • v)) =ᶠ[𝓝 (0 : ℝ)]
          0 := by
      have ht : Tendsto (fun t : ℝ ↦ y₀ + t • v) (𝓝 (0 : ℝ)) (𝓝 y₀) := by
        simpa only [zero_smul, add_zero, id_eq] using
          (tendsto_const_nhds (x := y₀) (f := 𝓝 (0 : ℝ))).add (tendsto_id.smul_const v)
      exact ht.eventually hvan
    let aDeg (d : ℕ) : ℝ :=
      ∑ β ∈ B.filter (fun β ↦ totalDeg β = d), cB β * monomEval β v
    let R (t : ℝ) : ℝ := ∑ β ∈ B, cB β * (H β (realEmbed n k x₀ (y₀ + t • v))).re
    have hex_d : ∃ d < D, aDeg d ≠ 0 := by
      by_contra! hall
      apply hv
      have hpart : B = (Finset.range D).biUnion fun d ↦ B.filter fun β ↦ totalDeg β = d := by
        ext β
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hβ ↦ ⟨totalDeg β, (mem_finsetMultiIdxLt_iff k D β).mp hβ, hβ, rfl⟩,
          fun ⟨_, _, hβ, _⟩ ↦ hβ⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · exact Finset.sum_eq_zero fun d hd ↦ hall d (Finset.mem_range.mp hd)
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro β h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hR_O : R =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ t ^ D := by
      have hsum : (∑ β ∈ B, fun t : ℝ ↦
          cB β * (H β (realEmbed n k x₀ (y₀ + t • v))).re) =O[𝓝 (0 : ℝ)]
            fun t : ℝ ↦ t ^ D := by
        refine Asymptotics.IsBigO.sum fun β hβ ↦ ?_
        have hO_C := isBigO_of_mem_coordIdeal_pow n k x₀ y₀ v D (h β) (H β) (hh_mem β hβ)
          (hH_germ β _ le_rfl)
        have hO_re :
            (fun t : ℝ ↦ (H β (realEmbed n k x₀ (y₀ + t • v))).re) =O[𝓝 (0 : ℝ)]
              fun t : ℝ ↦ t ^ D :=
          (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
            simpa only [one_mul, Real.norm_eq_abs] using
              Complex.abs_re_le_norm (H β (realEmbed n k x₀ (y₀ + t • v))))).trans hO_C
        exact hO_re.const_mul_left (cB β)
      exact hsum.congr' (Eventually.of_forall fun t ↦ Finset.sum_apply t B _) EventuallyEq.rfl
    have hrew : ∀ t : ℝ, ∑ j : Fin B.card, c j * u j (x₀, y₀ + t • v) =
        (∑ d ∈ Finset.range D, aDeg d * t ^ d) + R t := by
      intro t
      have hsum_j : ∑ j : Fin B.card, c j * u j (x₀, y₀ + t • v) =
          ∑ β ∈ B, cB β *
            (monomEval β (t • v) + (H β (realEmbed n k x₀ (y₀ + t • v))).re) := by
        have h1 := Equiv.sum_comp eB.symm (fun β : B ↦ c (eB β) *
          (monomEval β.val (y₀ + t • v - y₀) +
            (H β.val (realEmbed n k x₀ (y₀ + t • v))).re))
        simp only [Equiv.apply_symm_apply, add_sub_cancel_left] at h1
        rw [show (∑ j : Fin B.card, c j * u j (x₀, y₀ + t • v)) =
            ∑ β : B, c (eB β) * (monomEval β.val (t • v) +
              (H β.val (realEmbed n k x₀ (y₀ + t • v))).re) by
          simpa only [u, add_sub_cancel_left] using h1]
        rw [← Finset.sum_attach B]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp [cB, β.property]
      rw [hsum_j]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib]
      congr 1
      have hpart : B = (Finset.range D).biUnion fun d ↦ B.filter fun β ↦ totalDeg β = d := by
        ext β
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hβ ↦ ⟨totalDeg β, (mem_finsetMultiIdxLt_iff k D β).mp hβ, hβ, rfl⟩,
          fun ⟨_, _, hβ, _⟩ ↦ hβ⟩
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun β hβ ↦ ?_
        rw [monomEval_smul, (Finset.mem_filter.mp hβ).2]
        ring
      · intro d₁ _ d₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro β h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hzero' :
        (fun t : ℝ ↦ (∑ d ∈ Finset.range D, aDeg d * t ^ d) + R t) =ᶠ[𝓝 (0 : ℝ)] 0 :=
      hline_zero.mono fun t ht ↦ by simpa only [hrew t] using ht
    exact not_eventuallyEq_zero_of_poly_add_isBigO hex_d hR_O hzero'

end Real
