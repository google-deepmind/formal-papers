/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.NeronPBasis
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Characteristic `p` Field `p`-Basis Degree Formula

This module proves the field-theoretic degree identity `[K : K^p(Λ̄₀)] = p ^ (D + trdeg_k K)`
for finitely generated intermediate fields `K / k` inside `κ`, via inductive transcendental
extensions and Frobenius linear disjointness.

## Main declarations

* `Algebra.finiteDimensional_of_fg_of_isAlgebraic`: a finitely generated intermediate field
  `K : IntermediateField k κ` is finite-dimensional over any subfield over which it is algebraic.
* `Algebra.finrank_eq_of_semilinearEquiv`: a semilinear bijection between vector spaces over
  isomorphic fields preserves `finrank`.
* `Algebra.finrank_adjoin_over_pow_base`: degree formula
  `[K₀(Y) : K₀(Y)^p(E₀)] = [K₀ : E₀] * p ^ |Y|` under adjoining a finite algebraically
  independent set `Y`.
* `Algebra.inv_mem_of_finite_mul_closed`: a finite-dimensional subspace of a field containing `1`
  and closed under multiplication is closed under inverses.
* `Algebra.span_mul_closed`: an `F`-linear span of finitely many elements closed under pairwise
  products is closed under multiplication.
* `Algebra.finrank_adjoinPow_eq`: field `p`-basis degree formula
  `[K : K^p(Λ̄₀)] = p ^ (D + trdeg_k K)`.
-/

public section

universe u

open scoped Polynomial

namespace Algebra

section FieldPBasisCount

/-- Every finitely generated intermediate field `K : IntermediateField k κ` is finite-dimensional
over any intermediate field `M : IntermediateField k K` over which `K` is algebraic. -/
theorem finiteDimensional_of_fg_of_isAlgebraic {k κ : Type u} [Field k] [Field κ]
    [Algebra k κ] (K : IntermediateField k κ) (hK : K.FG)
    (M : IntermediateField k K) [Algebra.IsAlgebraic M K] :
    Module.Finite M K := by
  classical
  obtain ⟨S, hS⟩ := hK
  let S_K : Finset K := S.attach.image fun x ↦
    ⟨x.val, hS ▸ IntermediateField.subset_adjoin k (S : Set κ) x.property⟩
  have htop : IntermediateField.adjoin M (S_K : Set K) = ⊤ := by
    refine le_antisymm le_top fun x _ ↦ ?_
    have hx_in : (x : κ) ∈ IntermediateField.adjoin k (S : Set κ) := hS ▸ x.property
    let E_κ : IntermediateField k κ :=
      ((IntermediateField.adjoin M (S_K : Set K)).restrictScalars k).map K.val
    have hle : IntermediateField.adjoin k (S : Set κ) ≤ E_κ := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      have hsK : s ∈ K := hS ▸ IntermediateField.subset_adjoin k (S : Set κ) hs
      refine ⟨⟨s, hsK⟩, ?_, rfl⟩
      exact IntermediateField.subset_adjoin M (S_K : Set K)
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩))
    obtain ⟨y, hy, hyx⟩ := hle hx_in
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  have hfin : Module.Finite M (IntermediateField.adjoin M (S_K : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ ↦ Algebra.IsIntegral.isIntegral y
  have hfin_top : Module.Finite M (⊤ : IntermediateField M K) := htop ▸ hfin
  exact Module.Finite.equiv (IntermediateField.topEquiv (F := M) (E := K)).toLinearEquiv

/-- Every element of `F(z) = Subfield.closure (F ∪ {z})` has the form `P(z) / Q(z)` for
polynomials `P, Q ∈ F[X]` with `aeval z Q ≠ 0` (when `z` is transcendental over `F`, `Q ≠ 0`). -/
private lemma mem_closure_insert_iff_poly_quot {K : Type u} [Field K] (F : Subfield K) (z : K)
    (hz : Function.Injective (Polynomial.aeval (R := F) z)) (x : K)
    (hx : x ∈ Subfield.closure ((F : Set K) ∪ {z})) :
    ∃ P Q : F[X], Q ≠ 0 ∧ x * Polynomial.aeval z Q = Polynomial.aeval z P := by
  let E : Subfield K :=
    { carrier := {w | ∃ P Q : F[X], Q ≠ 0 ∧ w * Polynomial.aeval z Q = Polynomial.aeval z P}
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro w₁ w₂ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
        refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [map_add, map_mul]
        calc (w₁ + w₂) * (Polynomial.aeval z Q₁ * Polynomial.aeval z Q₂)
            = (w₁ * Polynomial.aeval z Q₁) * Polynomial.aeval z Q₂ +
              (w₂ * Polynomial.aeval z Q₂) * Polynomial.aeval z Q₁ := by ring
          _ = Polynomial.aeval z P₁ * Polynomial.aeval z Q₂ +
              Polynomial.aeval z P₂ * Polynomial.aeval z Q₁ := by rw [h₁, h₂]
      neg_mem' := by
        rintro w ⟨P, Q, hQ, h⟩
        exact ⟨-P, Q, hQ, by simp [← h]⟩
      mul_mem' := by
        rintro w₁ w₂ ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩
        refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
        simp only [map_mul]
        calc (w₁ * w₂) * (Polynomial.aeval z Q₁ * Polynomial.aeval z Q₂)
            = (w₁ * Polynomial.aeval z Q₁) * (w₂ * Polynomial.aeval z Q₂) := by ring
          _ = Polynomial.aeval z P₁ * Polynomial.aeval z P₂ := by rw [h₁, h₂]
      inv_mem' := by
        rintro w ⟨P, Q, hQ, h⟩
        have hQz : Polynomial.aeval z Q ≠ 0 := fun h0 ↦ hQ (hz (by simpa using h0))
        by_cases hP : P = 0
        · have hw0 : w = 0 := (mul_eq_zero.mp (by simpa [hP] using h)).resolve_right hQz
          exact ⟨0, 1, one_ne_zero, by simp [hw0]⟩
        · have hPz : Polynomial.aeval z P ≠ 0 := fun h0 ↦ hP (hz (by simpa using h0))
          have hw0 : w ≠ 0 := fun hw ↦ hPz (by simpa [hw] using h.symm)
          exact ⟨Q, P, hP, by rw [inv_mul_eq_iff_eq_mul₀ hw0, h]⟩ }
  have hle : Subfield.closure ((F : Set K) ∪ {z}) ≤ E :=
    Subfield.closure_le.mpr (Set.union_subset
      (fun c hc ↦ ⟨Polynomial.C ⟨c, hc⟩, 1, one_ne_zero, by simp; rfl⟩)
      (by rintro _ rfl; exact ⟨Polynomial.X, 1, one_ne_zero, by simp⟩))
  exact hle hx

private lemma finrank_subfield_congr {K : Type u} [Field K] {F₁ F₂ M₁ M₂ : Subfield K}
    (hF : F₁ = F₂) (hM : M₁ = M₂) (h₁ : F₁ ≤ M₁) (h₂ : F₂ ≤ M₂) :
    (let : Algebra F₁ M₁ := (Subfield.inclusion h₁).toAlgebra; Module.finrank F₁ M₁) =
    (let : Algebra F₂ M₂ := (Subfield.inclusion h₂).toAlgebra; Module.finrank F₂ M₂) := by
  subst hF; subst hM; rfl

/-- A semilinear bijection between vector spaces over isomorphic fields preserves `finrank` when
the domain is finite-dimensional. -/
theorem finrank_eq_of_semilinearEquiv {R S M N : Type u} [Field R] [Field S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] [FiniteDimensional R M]
    (σ : R ≃+* S) (f : M ≃ N)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) (x : M), f (r • x) = σ r • f x) :
    Module.finrank R M = Module.finrank S N := by
  have hzero : f 0 = 0 := by
    have h1 := hadd 0 0
    rw [add_zero] at h1
    exact left_eq_add.mp h1
  let n := Module.finrank R M
  have hsum : ∀ (s : Finset (Fin n)) (g : Fin n → M), f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  let b : Module.Basis (Fin n) R M := Module.finBasis R M
  let v : Fin n → N := fun i ↦ f (b i)
  have hli : LinearIndependent S v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hpre : f (∑ i : Fin n, σ.symm (c i) • b i) = 0 := by
      rw [hsum Finset.univ]
      have hterm : ∀ i : Fin n, f (σ.symm (c i) • b i) = c i • v i := fun i ↦ by
        rw [hsmul, σ.apply_symm_apply]
      simpa [hterm] using hc
    have h0 : ∑ i : Fin n, σ.symm (c i) • b i = 0 := f.injective (hpre.trans hzero.symm)
    intro i
    have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ h0 i
    exact σ.symm.injective (hi.trans (map_zero σ.symm).symm)
  have hspan : Submodule.span S (Set.range v) = ⊤ := by
    refine le_antisymm le_top fun y _ ↦ ?_
    have hy : y = ∑ i : Fin n, σ (b.repr (f.symm y) i) • v i := by
      have h1 : f (∑ i : Fin n, b.repr (f.symm y) i • b i) = y := by
        rw [b.sum_repr, f.apply_symm_apply]
      rw [hsum Finset.univ] at h1
      simpa [hsmul, v] using h1.symm
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bN : Module.Basis (Fin n) S N := Module.Basis.mk hli hspan.ge
  rw [Module.finrank_eq_card_basis bN, Fintype.card_fin]

/-- If `E ≤ M` are subfields of a characteristic-`p` field `K` with `∀ b ∈ M, b ^ p ∈ E` and
`[M : E]` finite, and `z : K` is transcendental over `M`, then `[M(z) : E(z)] = [M : E]`. -/
private lemma finrank_adjoin_transcendental_eq {K : Type u} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (E M : Subfield K) (hEM : E ≤ M) (hpow : ∀ x ∈ M, x ^ p ∈ E)
    (z : K) (hz : Function.Injective (Polynomial.aeval (R := M) z)) :
    let : Algebra E M := (Subfield.inclusion hEM).toAlgebra
    ∀ [FiniteDimensional E M],
    let Ez : Subfield K := Subfield.closure ((E : Set K) ∪ {z})
    let Mz : Subfield K := Subfield.closure ((M : Set K) ∪ {z})
    let hle : Ez ≤ Mz := Subfield.closure_mono (Set.union_subset_union_left _ hEM)
    let : Algebra Ez Mz := (Subfield.inclusion hle).toAlgebra
    Module.finrank Ez Mz = Module.finrank E M := by
  classical
  have hp : p.Prime := Fact.out
  intro _ _ Ez Mz hle _
  have : IsScalarTower E M K := IsScalarTower.of_algebraMap_eq' rfl
  have hCharE : CharP E p := (E.subtype.charP_iff_charP p).mpr inferInstance
  have hCharM : CharP M p := (M.subtype.charP_iff_charP p).mpr inferInstance
  let n := Module.finrank E M
  let b : Module.Basis (Fin n) E M := Module.finBasis E M
  let v : Fin n → Mz := fun i ↦ ⟨(b i : K), Subfield.subset_closure (Or.inl (b i).property)⟩
  have hEz_inj : Function.Injective (Polynomial.aeval (R := E) z) := by
    intro P Q hPQ
    have hM : Polynomial.aeval (R := M) z (P.map (Subfield.inclusion hEM)) =
        Polynomial.aeval (R := M) z (Q.map (Subfield.inclusion hEM)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_map]
      exact hPQ
    have hmap := hz hM
    ext m
    have hm := congrArg (fun f ↦ f.coeff m) hmap
    rw [Polynomial.coeff_map, Polynomial.coeff_map] at hm
    exact congrArg (Subtype.val : M → K) hm
  -- `v` is `Ez`-linearly independent in `Mz`.
  have hli : LinearIndependent Ez v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hfrac : ∀ i : Fin n, ∃ P Q : E[X], Q ≠ 0 ∧
        (c i : K) * Polynomial.aeval z Q = Polynomial.aeval z P :=
      fun i ↦ mem_closure_insert_iff_poly_quot E z hEz_inj (c i : K) (c i).property
    choose P Q hQ hPQ using hfrac
    let Qall : E[X] := ∏ j : Fin n, Q j
    have hQall_ne : Qall ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ j
    let R : Fin n → E[X] := fun i ↦ P i * ∏ j ∈ Finset.univ.erase i, Q j
    have hsum_poly : Polynomial.aeval (R := M) z
        (∑ i : Fin n, (R i).map (Subfield.inclusion hEM) * Polynomial.C (b i)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin n, Polynomial.aeval (R := M) z
          ((R i).map (Subfield.inclusion hEM) * Polynomial.C (b i)) =
          Polynomial.aeval (R := E) z Qall * ((c i : K) * (b i : K)) := fun i ↦ by
        rw [map_mul, Polynomial.aeval_C]
        have hmap_i : Polynomial.aeval (R := M) z ((R i).map (Subfield.inclusion hEM)) =
            Polynomial.aeval (R := E) z (R i) := by
          rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]; rfl
        rw [hmap_i]
        have hQsplit : Qall = Q i * ∏ j ∈ Finset.univ.erase i, Q j :=
          (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)).symm
        change Polynomial.aeval (R := E) z (P i * ∏ j ∈ Finset.univ.erase i, Q j) * (b i : K) = _
        rw [map_mul, hQsplit, map_mul, ← hPQ i]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hc0 : ∑ i : Fin n, (c i : K) * (b i : K) = 0 := by
        have h0 : Mz.subtype (∑ i : Fin n, c i • v i) = 0 := by rw [hc, map_zero]
        rw [map_sum] at h0
        exact h0
      rw [hc0, mul_zero]
    have hpoly0 : ∑ i : Fin n, (R i).map (Subfield.inclusion hEM) * Polynomial.C (b i) = 0 :=
      hz (by simpa using hsum_poly)
    intro i
    have hRi0 : R i = 0 := by
      ext m
      have hm : (Polynomial.lcoeff M m)
          (∑ j : Fin n, (R j).map (Subfield.inclusion hEM) * Polynomial.C (b j)) = 0 := by
        rw [hpoly0, map_zero]
      rw [map_sum] at hm
      have hcomb : ∑ j : Fin n, (R j).coeff m • b j = 0 := by
        convert hm using 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (Subfield.inclusion hEM) ((R j).coeff m) * b j =
          ((R j).map (Subfield.inclusion hEM) * Polynomial.C (b j)).coeff m
        rw [Polynomial.coeff_mul_C, Polynomial.coeff_map]
      have hi := Fintype.linearIndependent_iff.mp b.linearIndependent _ hcomb i
      rw [hi, Polynomial.coeff_zero]
    have hPi0 : P i = 0 := (mul_eq_zero.mp hRi0).resolve_right
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ j)
    have hQz : Polynomial.aeval (R := E) z (Q i) ≠ 0 :=
      fun h0 ↦ hQ i (hEz_inj (by simpa using h0))
    have hc_zero : (c i : K) = 0 :=
      (mul_eq_zero.mp (by simpa [hPi0] using hPQ i)).resolve_right hQz
    exact Subtype.ext hc_zero
  -- `v` spans `Mz` over `Ez`.
  have hspan : Submodule.span Ez (Set.range v) = ⊤ := by
    refine le_antisymm le_top fun x _ ↦ ?_
    obtain ⟨P, Q, hQ, hPQ⟩ := mem_closure_insert_iff_poly_quot M z hz (x : K) x.property
    -- `Q ^ p` has all coefficients in `E`, so `aeval z (Q ^ p) ∈ Ez` and is nonzero.
    have hQp_E : Polynomial.aeval (R := M) z (Q ^ p) ∈ Ez := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
      refine Ez.sum_mem fun m _ ↦ Ez.mul_mem ?_ (Ez.pow_mem (Subfield.subset_closure
        (Or.inr rfl)) m)
      have hcm : ((Q ^ p).coeff m : K) ∈ E := by
        have hQp_eq : Q ^ p = ∑ j ∈ Q.support, Polynomial.monomial (p * j) (Q.coeff j ^ p) := by
          conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
          rw [sum_pow_char]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, mul_comm j p,
            Polynomial.C_mul_X_pow_eq_monomial]
        have hcoeff : (Q ^ p).coeff m =
            ∑ j ∈ Q.support, (Polynomial.monomial (p * j) (Q.coeff j ^ p)).coeff m := by
          have h1 := congrArg (Polynomial.lcoeff M m) hQp_eq
          rwa [map_sum] at h1
        rw [hcoeff]
        change M.subtype (∑ j ∈ Q.support, _) ∈ E
        rw [map_sum]
        refine E.sum_mem fun j _ ↦ ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs
        · exact hpow (Q.coeff j : K) (Q.coeff j).property
        · exact E.zero_mem
      exact Subfield.subset_closure (Or.inl hcm)
    have hQp_ne : Polynomial.aeval (R := M) z (Q ^ p) ≠ 0 := by
      intro h0
      exact pow_ne_zero p hQ (hz (by simpa using h0))
    let invQp : Ez := ⟨(Polynomial.aeval (R := M) z (Q ^ p))⁻¹, Ez.inv_mem hQp_E⟩
    -- Every `aeval z H` (`H : M[X]`) lies in `span Ez (range v)`.
    have haeval_span : ∀ H : M[X],
        (⟨Polynomial.aeval (R := M) z H, by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          exact Mz.sum_mem fun m _ ↦ Mz.mul_mem (Subfield.subset_closure (Or.inl
              (H.coeff m).property))
            (Mz.pow_mem (Subfield.subset_closure (Or.inr rfl)) m)⟩ : Mz) ∈
          Submodule.span Ez (Set.range v) := by
      intro H
      have hH_eq : (⟨Polynomial.aeval (R := M) z H, by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          exact Mz.sum_mem fun m _ ↦ Mz.mul_mem (Subfield.subset_closure (Or.inl
              (H.coeff m).property))
            (Mz.pow_mem (Subfield.subset_closure (Or.inr rfl)) m)⟩ : Mz) =
          ∑ m ∈ H.support, ∑ i : Fin n,
            (⟨((b.repr (H.coeff m) i : E) : K) * z ^ m,
              Ez.mul_mem (Subfield.subset_closure (Or.inl (b.repr (H.coeff m) i).property))
                (Ez.pow_mem (Subfield.subset_closure (Or.inr rfl)) m)⟩ : Ez) • v i := by
        apply Subtype.ext
        change Polynomial.aeval (R := M) z H = Mz.subtype (∑ m ∈ H.support, ∑ i : Fin n, _ • v i)
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [map_sum]
        have hreprK : (H.coeff m : K) =
            ∑ i : Fin n, ((b.repr (H.coeff m) i : E) : K) * (b i : K) := by
          have h1 : M.subtype (∑ i : Fin n, b.repr (H.coeff m) i • b i) = (H.coeff m : K) := by
            rw [b.sum_repr]; rfl
          rw [map_sum] at h1
          exact h1.symm
        change (H.coeff m : K) * z ^ m =
          ∑ i : Fin n, (((b.repr (H.coeff m) i : E) : K) * z ^ m) * (b i : K)
        rw [hreprK, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hH_eq]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hx_eq : x = invQp • (⟨Polynomial.aeval (R := M) z (P * Q ^ (p - 1)), by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        exact Mz.sum_mem fun m _ ↦ Mz.mul_mem
          (Subfield.subset_closure (Or.inl ((P * Q ^ (p - 1)).coeff m).property))
          (Mz.pow_mem (Subfield.subset_closure (Or.inr rfl)) m)⟩ : Mz) := by
      apply Subtype.ext
      change (x : K) = (Polynomial.aeval (R := M) z (Q ^ p))⁻¹ *
        Polynomial.aeval (R := M) z (P * Q ^ (p - 1))
      rw [eq_inv_mul_iff_mul_eq₀ hQp_ne, map_mul, map_pow, map_pow]
      have h1 : Polynomial.aeval (R := M) z Q ^ p =
          Polynomial.aeval (R := M) z Q * Polynomial.aeval (R := M) z Q ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
      rw [h1]
      calc Polynomial.aeval (R := M) z Q * Polynomial.aeval (R := M) z Q ^ (p - 1) * (x : K)
          = ((x : K) * Polynomial.aeval (R := M) z Q) * Polynomial.aeval (R := M) z Q ^ (p - 1) :=
            by ring
        _ = Polynomial.aeval (R := M) z P * Polynomial.aeval (R := M) z Q ^ (p - 1) := by rw [hPQ]
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (haeval_span _)
  let bMz : Module.Basis (Fin n) Ez Mz := Module.Basis.mk hli hspan.ge
  rw [Module.finrank_eq_card_basis bMz, Fintype.card_fin]

/-- For a characteristic-`p` field `K`, subfields `E₀ ≤ K₀` with `∀ x ∈ K₀, x ^ p ∈ E₀` and
finite `[K₀ : E₀]`, and a finite `K₀`-algebraically independent set `Y : Finset K`, letting
`M = K₀(Y)` and `E_M = M^p(E₀) = E₀(Y^p)`, we have `[M : E_M] = [K₀ : E₀] * p ^ Y.card`. -/
theorem finrank_adjoin_over_pow_base {K : Type u} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (E₀ K₀ : Subfield K) (hEK : E₀ ≤ K₀) (hpow₀ : ∀ x ∈ K₀, x ^ p ∈ E₀)
    (Y : Finset K) (hY : AlgebraicIndependent K₀ ((↑) : Y → K)) :
    let : Algebra E₀ K₀ := (Subfield.inclusion hEK).toAlgebra
    ∀ [FiniteDimensional E₀ K₀],
    let M : Subfield K := Subfield.closure ((K₀ : Set K) ∪ (Y : Set K))
    let EM : Subfield K := Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ (E₀ : Set K))
    let hle : EM ≤ M := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact M.pow_mem x.property p)
      (fun x hx ↦ Subfield.subset_closure (Or.inl (hEK hx))))
    let : Algebra EM M := (Subfield.inclusion hle).toAlgebra
    Module.finrank EM M = Module.finrank E₀ K₀ * p ^ Y.card := by
  classical
  have hp : p.Prime := Fact.out
  intro _ _
  induction Y using Finset.induction with
  | empty =>
    intro M EM hle _
    have hM_eq : M = K₀ := le_antisymm
      (Subfield.closure_le.mpr (Set.union_subset le_rfl (by simp)))
      (fun x hx ↦ Subfield.subset_closure (Or.inl hx))
    have hEM_eq : EM = E₀ := by
      refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset ?_ le_rfl))
        (fun x hx ↦ Subfield.subset_closure (Or.inr hx))
      rintro _ ⟨x, -, rfl⟩
      exact hpow₀ x.val (hM_eq ▸ x.property)
    have hfin : Module.finrank EM M = Module.finrank E₀ K₀ :=
      finrank_subfield_congr hEM_eq hM_eq hle hEK
    simpa using hfin
  | @insert y Y' hy_not ih =>
    intro M EM hle _
    have hY' : AlgebraicIndependent K₀ ((↑) : Y' → K) :=
      hY.comp (fun x : Y' ↦ (⟨x.val, Finset.mem_insert_of_mem x.property⟩ : ↥(insert y Y')))
        (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert y Y') → K) h))
    let M' : Subfield K := Subfield.closure ((K₀ : Set K) ∪ (Y' : Set K))
    let EM' : Subfield K :=
      Subfield.closure ((fun x : M' ↦ (x : K) ^ p) '' Set.univ ∪ (E₀ : Set K))
    have hle' : EM' ≤ M' := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact M'.pow_mem x.property p)
      (fun x hx ↦ Subfield.subset_closure (Or.inl (hEK hx))))
    let : Algebra EM' M' := (Subfield.inclusion hle').toAlgebra
    have hih : Module.finrank EM' M' = Module.finrank E₀ K₀ * p ^ Y'.card := ih hY'
    have hpos_E₀ : 0 < Module.finrank E₀ K₀ := Module.finrank_pos
    have hfin_M' : FiniteDimensional EM' M' :=
      FiniteDimensional.of_finrank_pos (by rw [hih]; exact mul_pos hpos_E₀ (pow_pos hp.pos _))
    -- `y` is transcendental over `M'`.
    have hy_trans : Function.Injective (Polynomial.aeval (R := M') y) := by
      intro P Q hPQ
      -- Reduce to `P - Q = 0` via `AlgebraicIndependent` on `insert y Y'`.
      suffices hzero : ∀ R : M'[X], Polynomial.aeval (R := M') y R = 0 → R = 0 by
        exact sub_eq_zero.mp (hzero (P - Q) (by rw [map_sub, hPQ, sub_self]))
      intro R hR
      by_contra hRne
      -- Express each nonzero coefficient of `R` as a rational function in `K₀(Y')`.
      let eY' : MvPolynomial Y' K₀ →ₐ[K₀] K := MvPolynomial.aeval (fun u : Y' ↦ (u : K))
      have hM'_frac : ∀ w : M', ∃ f g : MvPolynomial Y' K₀, g ≠ 0 ∧ (w : K) * eY' g = eY' f := by
        let E_f : Subfield K :=
          { carrier := {w | ∃ f g : MvPolynomial Y' K₀, g ≠ 0 ∧ w * eY' g = eY' f}
            zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
            one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
            add_mem' := by
              rintro w₁ w₂ ⟨f₁, g₁, hg₁, h₁⟩ ⟨f₂, g₂, hg₂, h₂⟩
              refine ⟨f₁ * g₂ + f₂ * g₁, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
              simp only [map_add, map_mul]
              calc (w₁ + w₂) * (eY' g₁ * eY' g₂)
                  = (w₁ * eY' g₁) * eY' g₂ + (w₂ * eY' g₂) * eY' g₁ := by ring
                _ = eY' f₁ * eY' g₂ + eY' f₂ * eY' g₁ := by rw [h₁, h₂]
            neg_mem' := by
              rintro w ⟨f, g, hg, h⟩
              exact ⟨-f, g, hg, by simp [← h]⟩
            mul_mem' := by
              rintro w₁ w₂ ⟨f₁, g₁, hg₁, h₁⟩ ⟨f₂, g₂, hg₂, h₂⟩
              refine ⟨f₁ * f₂, g₁ * g₂, mul_ne_zero hg₁ hg₂, ?_⟩
              simp only [map_mul]
              calc (w₁ * w₂) * (eY' g₁ * eY' g₂)
                  = (w₁ * eY' g₁) * (w₂ * eY' g₂) := by ring
                _ = eY' f₁ * eY' f₂ := by rw [h₁, h₂]
            inv_mem' := by
              rintro w ⟨f, g, hg, h⟩
              have hge : eY' g ≠ 0 := fun h0 ↦ hg (hY' (by simpa [eY'] using h0))
              by_cases hf : f = 0
              · have hw0 : w = 0 := (mul_eq_zero.mp (by simpa [hf] using h)).resolve_right hge
                exact ⟨0, 1, one_ne_zero, by simp [hw0]⟩
              · have hfe : eY' f ≠ 0 := fun h0 ↦ hf (hY' (by simpa [eY'] using h0))
                have hw0 : w ≠ 0 := fun hw ↦ hfe (by simpa [hw] using h.symm)
                exact ⟨g, f, hf, by rw [inv_mul_eq_iff_eq_mul₀ hw0, h]⟩ }
        have hle_f : M' ≤ E_f := Subfield.closure_le.mpr (Set.union_subset
          (fun c hc ↦ ⟨MvPolynomial.C ⟨c, hc⟩, 1, one_ne_zero, by simp [eY']; rfl⟩)
          (fun u hu ↦ ⟨MvPolynomial.X ⟨u, hu⟩, 1, one_ne_zero, by simp [eY']⟩))
        intro w
        exact hle_f w.property
      choose f_c g_c hg_c hfg_c using fun m : R.support ↦ hM'_frac (R.coeff m.val)
      let eIns : Option Y' ≃ ↥(insert y Y') :=
        { toFun := fun o ↦ match o with
            | none => ⟨y, Finset.mem_insert_self y Y'⟩
            | some u => ⟨u.val, Finset.mem_insert_of_mem u.property⟩
          invFun := fun u ↦ if hu : u.val = y then none
            else some ⟨u.val, (Finset.mem_insert.mp u.property).resolve_left hu⟩
          left_inv := fun o ↦ by
            cases o with
            | none => simp
            | some u =>
              have hne : u.val ≠ y := fun h ↦ hy_not (h ▸ u.property)
              simp [hne]
          right_inv := fun u ↦ by
            by_cases hu : u.val = y
            · simp only [hu, ↓reduceDIte]; exact Subtype.ext hu.symm
            · simp only [hu, ↓reduceDIte] }
      let incl : MvPolynomial Y' K₀ →ₐ[K₀] MvPolynomial ↥(insert y Y') K₀ :=
        MvPolynomial.rename fun u : Y' ↦ ⟨u.val, Finset.mem_insert_of_mem u.property⟩
      let Y_X : MvPolynomial ↥(insert y Y') K₀ := MvPolynomial.X ⟨y, Finset.mem_insert_self y Y'⟩
      let Q_mv : MvPolynomial ↥(insert y Y') K₀ :=
        ∑ m : R.support,
          incl (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) * Y_X ^ m.val
      have hQ_eval : MvPolynomial.aeval (fun u : ↥(insert y Y') ↦ (u : K)) Q_mv = 0 := by
        rw [map_sum]
        have hterm : ∀ m : R.support, MvPolynomial.aeval (fun u : ↥(insert y Y') ↦ (u : K))
            (incl (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) * Y_X ^ m.val) =
            (∏ j : R.support, eY' (g_c j)) * ((R.coeff m.val : K) * y ^ m.val) := fun m ↦ by
          rw [map_mul, map_pow, MvPolynomial.aeval_X]
          have hcomp : MvPolynomial.aeval (fun u : ↥(insert y Y') ↦ (u : K))
              (incl (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j)) =
              eY' (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) := by
            rw [MvPolynomial.aeval_rename]
            rfl
          rw [hcomp, map_mul, map_prod, ← hfg_c m]
          have hprod : ∏ j : R.support, eY' (g_c j) =
              eY' (g_c m) * ∏ j ∈ Finset.univ.erase m, eY' (g_c j) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)).symm
          rw [hprod]
          ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hR0 : ∑ m : R.support, (R.coeff m.val : K) * y ^ m.val = 0 := by
          rw [Finset.sum_coe_sort R.support (fun m ↦ (R.coeff m : K) * y ^ m)]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hR
          exact hR
        rw [hR0, mul_zero]
      have hQ0 : Q_mv = 0 := hY (by simpa using hQ_eval)
      -- Pick a degree `m₀ ∈ R.support`; extract the `Y_X ^ m₀` coefficient via `optionEquivLeft`.
      obtain ⟨m₀, hm₀⟩ : R.support.Nonempty := Polynomial.support_nonempty.mpr hRne
      let φ : MvPolynomial ↥(insert y Y') K₀ ≃ₐ[K₀] (MvPolynomial Y' K₀)[X] :=
        (MvPolynomial.renameEquiv K₀ eIns.symm).trans (MvPolynomial.optionEquivLeft K₀ Y')
      have hφ0 : φ Q_mv = 0 := by rw [hQ0, map_zero]
      have hopt_some : ∀ g : MvPolynomial Y' K₀,
          MvPolynomial.optionEquivLeft K₀ Y' (MvPolynomial.rename Option.some g) =
            Polynomial.C g := fun g ↦ by
        induction g using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.optionEquivLeft_C]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p i hp =>
          rw [map_mul, MvPolynomial.rename_X, map_mul, hp,
            MvPolynomial.optionEquivLeft_X_some, ← map_mul]
      have hφ_term : ∀ m : R.support, φ (incl (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) *
          Y_X ^ m.val) = Polynomial.C (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) *
            Polynomial.X ^ m.val := fun m ↦ by
        rw [map_mul, map_pow]
        congr 1
        · dsimp only [φ, incl, AlgEquiv.trans_apply]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_rename]
          have heq : (eIns.symm ∘ fun u : Y' ↦ (⟨u.val, Finset.mem_insert_of_mem u.property⟩ :
              ↥(insert y Y'))) = Option.some := by
            funext u
            exact eIns.left_inv (some u)
          rw [heq]
          exact hopt_some _
        · congr 1
          dsimp only [φ, Y_X, AlgEquiv.trans_apply]
          rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
          have hnone : eIns.symm ⟨y, Finset.mem_insert_self y Y'⟩ = none := eIns.left_inv none
          rw [hnone]
          exact MvPolynomial.optionEquivLeft_X_none _ _
      rw [map_sum] at hφ0
      simp_rw [hφ_term] at hφ0
      have hcoeff0 := congrArg (Polynomial.lcoeff (MvPolynomial Y' K₀) m₀) hφ0
      rw [map_sum, map_zero] at hcoeff0
      have hsingle : ∑ m : R.support,
          (Polynomial.C (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) * Polynomial.X ^ m.val).coeff
              m₀ =
          f_c ⟨m₀, hm₀⟩ * ∏ j ∈ Finset.univ.erase ⟨m₀, hm₀⟩, g_c j := by
        rw [Finset.sum_eq_single ⟨m₀, hm₀⟩]
        · rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_same]
        · intro m _ hne
          rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_of_ne]
          exact fun h ↦ hne (Subtype.ext h.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h
      change ∑ m : R.support,
          (Polynomial.C (f_c m * ∏ j ∈ Finset.univ.erase m, g_c j) *
            Polynomial.X ^ m.val).coeff m₀ = 0 at hcoeff0
      rw [hsingle] at hcoeff0
      have hf0 : f_c ⟨m₀, hm₀⟩ = 0 := (mul_eq_zero.mp hcoeff0).resolve_right
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hg_c j)
      have hgm₀ : eY' (g_c ⟨m₀, hm₀⟩) ≠ 0 :=
        fun h0 ↦ hg_c ⟨m₀, hm₀⟩ (hY' (by simpa [eY'] using h0))
      have hRcoeff0 : (R.coeff m₀ : K) = 0 :=
        (mul_eq_zero.mp (by simpa [hf0] using hfg_c ⟨m₀, hm₀⟩)).resolve_right hgm₀
      exact Polynomial.mem_support_iff.mp hm₀ (Subtype.ext hRcoeff0)
    -- Now `y^p` is transcendental over `M'`, and `M = M'(y)`, `EM = EM'(y^p)`.
    have hyp_trans : Function.Injective (Polynomial.aeval (R := M') (y ^ p)) := by
      intro P Q hPQ
      have hcomp : Polynomial.aeval (R := M') y (P.comp (Polynomial.X ^ p)) =
          Polynomial.aeval (R := M') y (Q.comp (Polynomial.X ^ p)) := by
        simpa [Polynomial.aeval_comp] using hPQ
      have hpeq := hy_trans hcomp
      by_contra hne
      have hsub : (P - Q).comp (Polynomial.X ^ p) = 0 := by
        rw [Polynomial.sub_comp, hpeq, sub_self]
      have hdeg := congrArg Polynomial.natDegree hsub
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow, Polynomial.natDegree_zero] at hdeg
      have h0 : (P - Q).natDegree = 0 := (mul_eq_zero.mp hdeg).resolve_right hp.ne_zero
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hsub
      rw [Polynomial.C_comp] at hsub
      exact hne (sub_eq_zero.mp (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hsub]))
    -- Subfield identities `M = M'(y)` and `EM = EM'(y^p)`.
    let M'yp : Subfield K := Subfield.closure ((M' : Set K) ∪ {y ^ p})
    have hM_eq : M = Subfield.closure ((M' : Set K) ∪ {y}) := by
      refine le_antisymm (Subfield.closure_le.mpr (Set.union_subset
        (fun x hx ↦ Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inl hx))))
        (fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Subfield.subset_closure (Or.inr rfl)
          · exact Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr hx'))))))
        (Subfield.closure_le.mpr (Set.union_subset
          (Subfield.closure_mono (Set.union_subset_union_right _
            (Finset.coe_subset.mpr (Finset.subset_insert y Y'))))
          (fun x hx ↦ by
            rw [Set.mem_singleton_iff.mp hx]
            exact Subfield.subset_closure (Or.inr (Finset.mem_insert_self y Y')))))
    have hEM_eq : EM = Subfield.closure ((EM' : Set K) ∪ {y ^ p}) := by
      refine le_antisymm ?_ ?_
      · refine Subfield.closure_le.mpr (Set.union_subset ?_
          (fun x hx ↦ Subfield.subset_closure (Or.inl (Subfield.subset_closure (Or.inr hx)))))
        rintro _ ⟨x, -, rfl⟩
        -- `x ∈ M = M'(y)` implies `x ^ p ∈ EM'(y^p)`!
        let S_pow : Subfield K :=
          (Subfield.closure ((EM' : Set K) ∪ {y ^ p})).comap (frobenius K p)
        have hM_le : M ≤ S_pow := by
          rw [hM_eq]
          refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
          · intro w hw
            change w ^ p ∈ Subfield.closure ((EM' : Set K) ∪ {y ^ p})
            exact Subfield.subset_closure (Or.inl
              (Subfield.subset_closure (Or.inl ⟨⟨w, hw⟩, trivial, rfl⟩)))
          · intro w hw
            rw [Set.mem_singleton_iff.mp hw]
            change y ^ p ∈ Subfield.closure ((EM' : Set K) ∪ {y ^ p})
            exact Subfield.subset_closure (Or.inr rfl)
        exact hM_le x.property
      · refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
        · refine Subfield.closure_le.mpr (Set.union_subset ?_
            (fun x hx ↦ Subfield.subset_closure (Or.inr hx)))
          rintro _ ⟨x, -, rfl⟩
          have hxM : (x : K) ∈ M :=
            (Subfield.closure_mono (Set.union_subset_union_right _
              (Finset.coe_subset.mpr (Finset.subset_insert y Y')))) x.property
          exact Subfield.subset_closure (Or.inl ⟨⟨x.val, hxM⟩, trivial, rfl⟩)
        · intro w hw
          rw [Set.mem_singleton_iff.mp hw]
          exact Subfield.subset_closure (Or.inl
            ⟨⟨y, Subfield.subset_closure (Or.inr (Finset.mem_insert_self y Y'))⟩, trivial, rfl⟩)
    -- Step A: `[M'yp : EM] = [M' : EM'] = [K₀ : E₀] * p ^ Y'.card`.
    have hEM_le_M'yp : EM ≤ M'yp := by
      rw [hEM_eq]
      exact Subfield.closure_mono (Set.union_subset_union_left _ hle')
    have hM'yp_le_M : M'yp ≤ M := by
      rw [hM_eq]
      exact Subfield.closure_le.mpr (Set.union_subset
        (fun x hx ↦ Subfield.subset_closure (Or.inl hx))
        (fun w hw ↦ by
          rw [Set.mem_singleton_iff.mp hw]
          exact Subfield.pow_mem _ (Subfield.subset_closure (Or.inr rfl)) p))
    let : Algebra EM M'yp := (Subfield.inclusion hEM_le_M'yp).toAlgebra
    let : Algebra M'yp M := (Subfield.inclusion hM'yp_le_M).toAlgebra
    have : IsScalarTower EM M'yp M := IsScalarTower.of_algebraMap_eq' rfl
    have hstepA : Module.finrank EM M'yp = Module.finrank E₀ K₀ * p ^ Y'.card := by
      have h1 := finrank_adjoin_transcendental_eq p EM' M' hle'
        (fun x hx ↦ Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, trivial, rfl⟩)) (y ^ p) hyp_trans
      rw [hih] at h1
      have h2 := finrank_subfield_congr hEM_eq rfl hEM_le_M'yp
        (Subfield.closure_mono (Set.union_subset_union_left _ hle'))
      exact h2.trans h1
    -- Step B: `[M : M'yp] = p` since `y ^ p ∈ M'yp` and `y ∉ M'yp`.
    have hy_not_M'yp : y ∉ M'yp := by
      intro hy_in
      obtain ⟨P, Q, hQ, hPQ⟩ := mem_closure_insert_iff_poly_quot M' (y ^ p) hyp_trans y hy_in
      have hcomp : Polynomial.aeval (R := M') y (Polynomial.X * Q.comp (Polynomial.X ^ p)) =
          Polynomial.aeval (R := M') y (P.comp (Polynomial.X ^ p)) := by
        simpa [map_mul, Polynomial.aeval_comp] using hPQ
      have heq := hy_trans hcomp
      have hQcomp_ne : Q.comp (Polynomial.X ^ p) ≠ 0 := by
        intro h0
        have h1 : Polynomial.aeval (R := M') (y ^ p) Q = 0 := by
          have h2 := congrArg (Polynomial.aeval (R := M') y) h0
          simpa [Polynomial.aeval_comp] using h2
        exact hQ (hyp_trans (by simpa using h1))
      have hPne : P ≠ 0 := by
        rintro rfl
        rw [Polynomial.zero_comp] at heq
        exact (mul_ne_zero Polynomial.X_ne_zero hQcomp_ne) heq
      have hdeg := congrArg Polynomial.natDegree heq
      rw [Polynomial.natDegree_X_mul hQcomp_ne, Polynomial.natDegree_comp,
        Polynomial.natDegree_comp, Polynomial.natDegree_X_pow] at hdeg
      have hmod := congrArg (· % p) hdeg
      simp only [Nat.add_mod, Nat.mul_mod_left, zero_add,
        Nat.mod_eq_of_lt hp.one_lt] at hmod
      exact one_ne_zero hmod
    have hstepB : Module.finrank M'yp M = p := by
      -- `M = M'yp(y)` with `y ^ p ∈ M'yp` and `y ∉ M'yp`: use `minpoly_and_finrank_of_pow_mem`!
      let M'yp_sub : Subfield M := M'yp.comap M.subtype
      have hFM_le : (frobenius M p).fieldRange ≤ M'yp_sub := by
        rintro _ ⟨x, rfl⟩
        change (x : K) ^ p ∈ M'yp
        have hxp : (x : K) ^ p ∈ EM := Subfield.subset_closure (Or.inl ⟨x, trivial, rfl⟩)
        exact hEM_le_M'yp hxp
      let yM : M := ⟨y, Subfield.subset_closure (Or.inr (Finset.mem_insert_self y Y'))⟩
      have hyM_not : yM ∉ M'yp_sub := hy_not_M'yp
      have hCharM : CharP M p := (M.subtype.charP_iff_charP p).mpr inferInstance
      have h1 := (minpoly_and_finrank_of_pow_mem hFM_le hyM_not).2.2
      have htop_adjoin : IntermediateField.adjoin M'yp_sub ({yM} : Set M) = ⊤ := by
        refine le_antisymm le_top fun x _ ↦ ?_
        let S_adj : Subfield K :=
          Subfield.map M.subtype (IntermediateField.adjoin M'yp_sub ({yM} : Set M)).toSubfield
        have hM_le_adj : M ≤ S_adj := by
          rw [hM_eq]
          refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
          · intro w hw
            have hwM : w ∈ M := hM'yp_le_M (Subfield.subset_closure (Or.inl hw))
            refine ⟨⟨w, hwM⟩, ?_, rfl⟩
            exact IntermediateField.algebraMap_mem _
              (⟨⟨w, hwM⟩, Subfield.subset_closure (Or.inl hw)⟩ : M'yp_sub)
          · intro w hw
            rw [Set.mem_singleton_iff.mp hw]
            exact ⟨yM, IntermediateField.subset_adjoin M'yp_sub {yM} rfl, rfl⟩
        obtain ⟨z, hz_mem, hzx⟩ := hM_le_adj x.property
        have : z = x := Subtype.ext hzx
        exact this ▸ hz_mem
      -- Transfer finrank from `IntermediateField.adjoin M'yp_sub {yM}` to `M` over `M'yp`.
      let eSub : M'yp ≃+* M'yp_sub :=
        { toFun := fun a ↦ ⟨⟨a.val, hM'yp_le_M a.property⟩, a.property⟩
          invFun := fun a ↦ ⟨a.val.val, a.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      have hfin_adj : FiniteDimensional M'yp_sub
          (IntermediateField.adjoin M'yp_sub ({yM} : Set M)) :=
        FiniteDimensional.of_finrank_pos (by rw [h1]; exact hp.pos)
      let eTop : ↥(IntermediateField.adjoin M'yp_sub ({yM} : Set M)) ≃ M :=
        { toFun := fun a ↦ a.val
          invFun := fun a ↦ ⟨a, htop_adjoin.symm ▸ trivial⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfin_eq : Module.finrank M'yp M =
          Module.finrank M'yp_sub (IntermediateField.adjoin M'yp_sub ({yM} : Set M)) :=
        (finrank_eq_of_semilinearEquiv eSub.symm eTop (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).symm
      rw [hfin_eq, h1]
    have hfinA : FiniteDimensional EM M'yp :=
      FiniteDimensional.of_finrank_pos (by rw [hstepA]; exact mul_pos hpos_E₀ (pow_pos hp.pos _))
    have hfinB : FiniteDimensional M'yp M :=
      FiniteDimensional.of_finrank_pos (by rw [hstepB]; exact hp.pos)
    rw [← Module.finrank_mul_finrank EM M'yp M, hstepA, hstepB, Finset.card_insert_of_notMem hy_not,
      pow_succ, mul_assoc]

/-- Any finite-dimensional `F`-subspace of a field `K` containing `1` and closed under
multiplication is closed under inverses. -/
theorem inv_mem_of_finite_mul_closed {F K : Type u} [Field F] [Field K] [Algebra F K]
    (V : Submodule F K) [Module.Finite F V] (h1 : (1 : K) ∈ V)
    (hmul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V) {x : K} (hx : x ∈ V) : x⁻¹ ∈ V := by
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact V.zero_mem
  · let Lx : V →ₗ[F] V :=
      { toFun := fun v ↦ ⟨x * v.val, hmul x hx v.val v.property⟩
        map_add' := fun v₁ v₂ ↦ Subtype.ext (mul_add x v₁.val v₂.val)
        map_smul' := fun r v ↦ Subtype.ext (mul_smul_comm r x v.val) }
    have hLx_inj : Function.Injective Lx := fun v₁ v₂ h ↦ Subtype.ext
      (mul_left_cancel₀ hx0 (congrArg Subtype.val h))
    obtain ⟨v, hv⟩ := (LinearMap.surjective_of_injective hLx_inj) ⟨1, h1⟩
    have hv_eq : v.val = x⁻¹ := eq_inv_of_mul_eq_one_right (congrArg Subtype.val hv)
    exact hv_eq ▸ v.property

/-- If products of pairs of spanning vectors lie in their `F`-span, then the `F`-span is closed
under multiplication. -/
theorem span_mul_closed {F R : Type u} [CommSemiring F] [CommRing R] [Algebra F R]
    {n : ℕ} (v : Fin n → R)
    (hmul : ∀ i j, v i * v j ∈ Submodule.span F (Set.range v)) :
    ∀ x ∈ Submodule.span F (Set.range v), ∀ y ∈ Submodule.span F (Set.range v),
      x * y ∈ Submodule.span F (Set.range v) := by
  let V := Submodule.span F (Set.range v)
  intro x hx
  refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ V, x * y ∈ V) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩ y hy
    refine Submodule.span_induction (p := fun y _ ↦ v i * y ∈ V) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩; exact hmul i j
    · rw [mul_zero]; exact V.zero_mem
    · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact V.add_mem h₁ h₂
    · intro r y _ hy'; rw [mul_smul_comm]; exact Submodule.smul_mem V r hy'
  · intro y _; rw [zero_mul]; exact V.zero_mem
  · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact V.add_mem (h₁ y hy) (h₂ y hy)
  · intro r x _ hx' y hy; rw [smul_mul_assoc]; exact Submodule.smul_mem V r (hx' y hy)

private lemma finrank_adjoinPow_frobenius_li {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP κ p]
    {Λ₀ : Set k} (hΛ₀_pi_κ : PIndep p κ (algebraMap k κ '' Λ₀))
    (K : IntermediateField k κ) [CharP K p] (M : Subfield K)
    (hΛ₀_sub_M : algebraMap k K '' Λ₀ ⊆ M)
    {n : ℕ}
    (bPow : @Module.Basis (Fin n) (Subfield.map (frobenius K p) M) (frobenius K p).fieldRange _ _
      ((Subfield.inclusion (show Subfield.map (frobenius K p) M ≤ (frobenius K p).fieldRange by
        rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)).toAlgebra.toModule)) :
    let FM : Subfield K :=
      Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ algebraMap k K '' Λ₀)
    let FK : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀)
    let hFM_le_FK : FM ≤ FK := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact pow_mem_adjoinPow _ x.val)
      (fun x hx ↦ subset_adjoinPow _ hx))
    let : Algebra FM FK := (Subfield.inclusion hFM_le_FK).toAlgebra
    LinearIndependent FM (fun i : Fin n ↦ (⟨(bPow i : K), by
      obtain ⟨z, hz⟩ := (bPow i).property; rw [← hz]; exact pow_mem_adjoinPow _ z⟩ : FK)) := by
  classical
  have hp : p.Prime := Fact.out
  intro FM FK hFM_le_FK _
  let Mpow : Subfield K := Subfield.map (frobenius K p) M
  let Kpow : Subfield K := (frobenius K p).fieldRange
  have hMpow_le_Kpow : Mpow ≤ Kpow := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  let : Algebra Mpow Kpow := (Subfield.inclusion hMpow_le_Kpow).toAlgebra
  let eFK : Fin n → FK := fun i ↦ ⟨(bPow i : K), by
    obtain ⟨z, hz⟩ := (bPow i).property; rw [← hz]; exact pow_mem_adjoinPow _ z⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hFM_fin : ∀ z : FM, ∃ U : Finset K, (U : Set K) ⊆ algebraMap k K '' Λ₀ ∧
      (z : K) ∈ Subfield.closure ((Mpow : Set K) ∪ (U : Set K)) := by
    let S_fin : Subfield K :=
      { carrier := {w | ∃ U : Finset K, (U : Set K) ⊆ algebraMap k K '' Λ₀ ∧
          w ∈ Subfield.closure ((Mpow : Set K) ∪ (U : Set K))}
        zero_mem' := ⟨∅, by simp, zero_mem _⟩
        one_mem' := ⟨∅, by simp, one_mem _⟩
        add_mem' := by
          rintro w₁ w₂ ⟨U₁, h₁, hw₁⟩ ⟨U₂, h₂, hw₂⟩
          refine ⟨U₁ ∪ U₂, by simpa using Set.union_subset h₁ h₂, add_mem
            (Subfield.closure_mono (Set.union_subset_union_right _
              (Finset.coe_subset.mpr Finset.subset_union_left)) hw₁)
            (Subfield.closure_mono (Set.union_subset_union_right _
              (Finset.coe_subset.mpr Finset.subset_union_right)) hw₂)⟩
        neg_mem' := by rintro w ⟨U, hU, hw⟩; exact ⟨U, hU, neg_mem hw⟩
        mul_mem' := by
          rintro w₁ w₂ ⟨U₁, h₁, hw₁⟩ ⟨U₂, h₂, hw₂⟩
          refine ⟨U₁ ∪ U₂, by simpa using Set.union_subset h₁ h₂, mul_mem
            (Subfield.closure_mono (Set.union_subset_union_right _
              (Finset.coe_subset.mpr Finset.subset_union_left)) hw₁)
            (Subfield.closure_mono (Set.union_subset_union_right _
              (Finset.coe_subset.mpr Finset.subset_union_right)) hw₂)⟩
        inv_mem' := by rintro w ⟨U, hU, hw⟩; exact ⟨U, hU, inv_mem hw⟩ }
    have hle : FM ≤ S_fin := Subfield.closure_le.mpr (Set.union_subset
      (by
        rintro _ ⟨x, -, rfl⟩
        exact ⟨∅, by simp, Subfield.subset_closure (Or.inl ⟨x.val, x.property, rfl⟩)⟩)
      (by
        rintro y hy
        exact ⟨{y}, by simpa using Set.singleton_subset_iff.mpr hy,
          Subfield.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_singleton_self y)))⟩))
    intro z; exact hle z.property
  choose U_i hU_i_sub hU_i_mem using fun i ↦ hFM_fin (c i)
  let U : Finset K := Finset.univ.biUnion U_i
  have hU_sub : (U : Set K) ⊆ algebraMap k K '' Λ₀ := by
    intro x hx
    obtain ⟨i, -, hxi⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact hU_i_sub i hxi
  have hU_span : ∀ w ∈ Subfield.closure ((Mpow : Set K) ∪ (U : Set K)),
      ∃ d : (U → Fin p) → Mpow, w = ∑ α : U → Fin p, (d α : K) * ∏ u : U, (u : K) ^ (α u).val := by
    let V : Submodule Mpow K := Submodule.span Mpow
      (Set.range fun α : U → Fin p ↦ ∏ u : U, (u : K) ^ (α u).val)
    have hV_fin : Module.Finite Mpow V := Module.Finite.span_of_finite Mpow (Set.finite_range _)
    have hV_one : (1 : K) ∈ V := by
      have h0 : (1 : K) = ∏ u : U, (u : K) ^ ((fun _ : U ↦ (⟨0, hp.pos⟩ : Fin p)) u).val := by simp
      rw [h0]; exact Submodule.subset_span ⟨_, rfl⟩
    have hV_mul_mon : ∀ (α β : U → Fin p),
        (∏ u : U, (u : K) ^ (α u).val) * (∏ u : U, (u : K) ^ (β u).val) ∈ V := fun α β ↦ by
      rw [← Finset.prod_mul_distrib]
      have hsplit : ∀ u : U, (u : K) ^ (α u).val * (u : K) ^ (β u).val =
          ((u : K) ^ p) ^ (((α u).val + (β u).val) / p) *
            (u : K) ^ (((α u).val + (β u).val) % p) := fun u ↦ by
        rw [← pow_add, ← pow_mul, ← pow_add, Nat.div_add_mod]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hMp_mem : ∏ u : U, ((u : K) ^ p) ^ (((α u).val + (β u).val) / p) ∈ Mpow :=
        Mpow.prod_mem fun u _ ↦ Mpow.pow_mem ⟨u.val, hΛ₀_sub_M (hU_sub u.property), rfl⟩ _
      let γ : U → Fin p := fun u ↦ ⟨((α u).val + (β u).val) % p, Nat.mod_lt _ hp.pos⟩
      change (⟨_, hMp_mem⟩ : Mpow) • (∏ u : U, (u : K) ^ (γ u).val) ∈ V
      exact Submodule.smul_mem V _ (Submodule.subset_span ⟨γ, rfl⟩)
    have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ ↦ ∀ y ∈ V, x * y ∈ V) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨α, rfl⟩ y hy
        refine Submodule.span_induction (p := fun y _ ↦ (∏ u : U, (u : K) ^ (α u).val) * y ∈ V)
          ?_ ?_ ?_ ?_ hy
        · rintro _ ⟨β, rfl⟩; exact hV_mul_mon α β
        · rw [mul_zero]; exact V.zero_mem
        · intro y₁ y₂ _ _ h₁ h₂; rw [mul_add]; exact V.add_mem h₁ h₂
        · intro r y _ hy'
          change _ * ((r : K) * y) ∈ V
          rw [← mul_assoc, mul_comm _ (r : K), mul_assoc]
          exact Submodule.smul_mem V r hy'
      · intro y _; rw [zero_mul]; exact V.zero_mem
      · intro x₁ x₂ _ _ h₁ h₂ y hy; rw [add_mul]; exact V.add_mem (h₁ y hy) (h₂ y hy)
      · intro r x _ hx' y hy
        change ((r : K) * x) * y ∈ V
        rw [mul_assoc]; exact Submodule.smul_mem V r (hx' y hy)
    let SF : Subfield K :=
      { carrier := V
        zero_mem' := V.zero_mem
        one_mem' := hV_one
        add_mem' := V.add_mem
        neg_mem' := V.neg_mem
        mul_mem' := fun hx hy ↦ hV_mul _ hx _ hy
        inv_mem' := fun {x} hx ↦ inv_mem_of_finite_mul_closed V hV_one hV_mul hx }
    have hle_SF : Subfield.closure ((Mpow : Set K) ∪ (U : Set K)) ≤ SF :=
      Subfield.closure_le.mpr (Set.union_subset
        (fun a ha ↦ by
          have ha_eq : a = (⟨a, ha⟩ : Mpow) • (1 : K) := (mul_one a).symm
          rw [ha_eq]
          exact Submodule.smul_mem V ⟨a, ha⟩ hV_one)
        (fun u hu ↦ by
          let α : U → Fin p := fun v ↦ if v.val = u then ⟨1, hp.one_lt⟩ else ⟨0, hp.pos⟩
          have hu_eq : u = ∏ v : U, (v : K) ^ (α v).val := by
            rw [Finset.prod_eq_single ⟨u, hu⟩]
            · simp [α]
            · intro v _ hne
              have h1 : v.val ≠ u := fun h ↦ hne (Subtype.ext h)
              simp [α, h1]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hu_eq]; exact Submodule.subset_span ⟨α, rfl⟩))
    intro w hw
    have hwV : w ∈ V := hle_SF hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hwV
    obtain ⟨d, hd⟩ := hwV
    exact ⟨d, hd.symm⟩
  choose d_i hd_i using fun i : Fin n ↦ hU_span (c i : K)
    (Subfield.closure_mono (Set.union_subset_union_right _
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem U_i (Finset.mem_univ i))))
      (hU_i_mem i))
  let Uκ : Finset κ := U.image K.val
  have hUκ_pi : PIndep p κ (Uκ : Set κ) := hΛ₀_pi_κ.mono fun y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨a, ha, hau⟩ := hU_sub hu
    exact ⟨a, ha, by rw [← hau]; rfl⟩
  let eU : ↥U ≃ ↥Uκ :=
    { toFun := fun u ↦ ⟨(u.val : κ), Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
      invFun := fun y ↦ ⟨(Finset.mem_image.mp y.property).choose,
        (Finset.mem_image.mp y.property).choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext (K.val.injective
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩)).choose_spec.2)
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.property).choose_spec.2 }
  let eα : (U → Fin p) ≃ (Uκ → Fin p) := Equiv.arrowCongr eU (Equiv.refl _)
  have hsum_κ : ∑ α : Uκ → Fin p,
      ((∑ i : Fin n, (d_i i (eα.symm α) : K) * (bPow i : K) : K) : κ) *
        ∏ y : Uκ, (y : κ) ^ (α y).val = 0 := by
    have hcK : ∑ i : Fin n, (c i : K) * (bPow i : K) = 0 := by
      have h0 : FK.subtype (∑ i : Fin n, c i • eFK i) = 0 := by rw [hc, map_zero]
      rw [map_sum] at h0
      exact h0
    have hK0 : ∑ α : U → Fin p, (∑ i : Fin n, (d_i i α : K) * (bPow i : K)) *
        ∏ u : U, (u : K) ^ (α u).val = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm, ← hcK]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hd_i i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ ↦ by ring
    rw [← Equiv.sum_comp eα]
    have hκ0 := congrArg K.val hK0
    rw [map_zero, map_sum] at hκ0
    rw [← hκ0]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Equiv.symm_apply_apply, map_mul, map_prod]
    congr 1
    rw [← Equiv.prod_comp eU]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [map_pow]
    simp only [eα, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
      Equiv.symm_apply_apply]
    rfl
  have hmem_frob : ∀ α : Uκ → Fin p, ∃ z : κ,
      z ^ p = ((∑ i : Fin n, (d_i i (eα.symm α) : K) * (bPow i : K) : K) : κ) := fun α ↦ by
    have hKp : (∑ i : Fin n, (d_i i (eα.symm α) : K) * (bPow i : K)) ∈ Kpow :=
      Kpow.sum_mem fun i _ ↦ Kpow.mul_mem (hMpow_le_Kpow (d_i i _).property) (bPow i).property
    obtain ⟨z, hz⟩ := hKp
    exact ⟨(z : κ), by rw [← hz, frobenius_def]; exact (map_pow K.val z p).symm⟩
  choose z_of hz_of using hmem_frob
  have hsum_κ' : ∑ α : Uκ → Fin p, (z_of α) ^ p * ∏ y : Uκ, (y : κ) ^ (α y).val = 0 := by
    simpa [hz_of] using hsum_κ
  have hall0 := pMonomial_linearIndependent_over_frobenius (p := p) hUκ_pi hsum_κ'
  intro i
  apply Subtype.ext
  rw [hd_i i]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hα0 : ∑ j : Fin n, (d_i j α : Mpow) • bPow j = 0 := by
    apply Subtype.ext
    have h0 : ((∑ j : Fin n, (d_i j α : K) * (bPow j : K) : K) : κ) = 0 := by
      have hz := hz_of (eα α)
      rw [Equiv.symm_apply_apply, hall0 (eα α), zero_pow hp.ne_zero] at hz
      exact hz.symm
    have h1 : (∑ j : Fin n, (d_i j α : K) * (bPow j : K)) = 0 :=
      K.val.injective (by simpa using h0)
    change Kpow.subtype (∑ j : Fin n, (d_i j α : Mpow) • bPow j) = 0
    rw [map_sum]
    exact h1
  have hdi0 : d_i i α = 0 := Fintype.linearIndependent_iff.mp bPow.linearIndependent _ hα0 i
  rw [hdi0, ZeroMemClass.coe_zero, zero_mul]

private lemma finrank_adjoinPow_frobenius_span {K : Type u} [Field K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (S : Set K) (M : Subfield K) {n : ℕ}
    (bPow : @Module.Basis (Fin n) (Subfield.map (frobenius K p) M) (frobenius K p).fieldRange _ _
      ((Subfield.inclusion (show Subfield.map (frobenius K p) M ≤ (frobenius K p).fieldRange by
        rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)).toAlgebra.toModule)) :
    let FM : Subfield K :=
      Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ S)
    let FK : Subfield K := adjoinPow p K S
    let hFM_le_FK : FM ≤ FK := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact pow_mem_adjoinPow _ x.val)
      (fun x hx ↦ subset_adjoinPow _ hx))
    let : Algebra FM FK := (Subfield.inclusion hFM_le_FK).toAlgebra
    Submodule.span FM (Set.range (fun i : Fin n ↦ (⟨(bPow i : K), by
      obtain ⟨z, hz⟩ := (bPow i).property; rw [← hz]; exact pow_mem_adjoinPow _ z⟩ : FK))) = ⊤ := by
  classical
  intro FM FK hFM_le_FK _
  let : Algebra (Subfield.map (frobenius K p) M) (frobenius K p).fieldRange :=
    (Subfield.inclusion (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)).toAlgebra
  let eFK : Fin n → FK := fun i ↦ ⟨(bPow i : K), by
    obtain ⟨z, hz⟩ := (bPow i).property; rw [← hz]; exact pow_mem_adjoinPow _ z⟩
  let V : Submodule FM FK := Submodule.span FM (Set.range eFK)
  have hV_fin : Module.Finite FM V := Module.Finite.span_of_finite FM (Set.finite_range _)
  have hKpow_sub : ∀ z : (frobenius K p).fieldRange, (⟨(z : K), by
      obtain ⟨a, ha⟩ := z.property; rw [← ha]; exact pow_mem_adjoinPow _ a⟩ : FK) ∈ V := by
    intro z
    have hz_eq : (⟨(z : K), by
        obtain ⟨a, ha⟩ := z.property; rw [← ha]; exact pow_mem_adjoinPow _ a⟩ : FK) =
        ∑ i : Fin n, (⟨(bPow.repr z i : K), by
          obtain ⟨a, ha, ha_eq⟩ := (bPow.repr z i).property
          rw [← ha_eq]
          exact Subfield.subset_closure (Or.inl ⟨⟨a, ha⟩, trivial, rfl⟩)⟩ : FM) • eFK i := by
      apply Subtype.ext
      change (z : K) = FK.subtype (∑ i : Fin n, _ • eFK i)
      rw [map_sum]
      have h1 : (frobenius K p).fieldRange.subtype (∑ i : Fin n, bPow.repr z i • bPow i) =
          (z : K) := by
        rw [bPow.sum_repr]; rfl
      rw [map_sum] at h1
      exact h1.symm
    rw [hz_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hV_one : (1 : FK) ∈ V := by
    have h1_eq : (1 : FK) = ⟨((1 : (frobenius K p).fieldRange) : K), by
        obtain ⟨a, ha⟩ := (1 : (frobenius K p).fieldRange).property
        rw [← ha]; exact pow_mem_adjoinPow _ a⟩ := Subtype.ext rfl
    rw [h1_eq]; exact hKpow_sub 1
  have hV_mul : ∀ x ∈ V, ∀ y ∈ V, x * y ∈ V :=
    span_mul_closed eFK fun i j ↦ by
      have hm : eFK i * eFK j = ⟨((bPow i * bPow j : (frobenius K p).fieldRange) : K), by
          obtain ⟨a, ha⟩ := (bPow i * bPow j).property
          rw [← ha]; exact pow_mem_adjoinPow _ a⟩ := Subtype.ext rfl
      rw [hm]; exact hKpow_sub (bPow i * bPow j)
  let SF : Subfield K :=
    { carrier := {w | ∃ h : w ∈ FK, (⟨w, h⟩ : FK) ∈ V}
      zero_mem' := ⟨FK.zero_mem, V.zero_mem⟩
      one_mem' := ⟨FK.one_mem, hV_one⟩
      add_mem' := by rintro _ _ ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩; exact ⟨FK.add_mem h₁ h₂, V.add_mem hv₁ hv₂⟩
      neg_mem' := by rintro _ ⟨h, hv⟩; exact ⟨FK.neg_mem h, V.neg_mem hv⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hv₁⟩ ⟨h₂, hv₂⟩; exact ⟨FK.mul_mem h₁ h₂, hV_mul _ hv₁ _ hv₂⟩
      inv_mem' := by
        rintro _ ⟨h, hv⟩
        exact ⟨FK.inv_mem h, inv_mem_of_finite_mul_closed V hV_one hV_mul hv⟩ }
  have hFK_le : FK ≤ SF := adjoinPow_le_iff.mpr ⟨
    fun a ↦ ⟨pow_mem_adjoinPow _ a, hKpow_sub ⟨a ^ p, ⟨a, rfl⟩⟩⟩,
    fun y hy ↦ ⟨subset_adjoinPow _ hy, by
      have hyFM : y ∈ FM := Subfield.subset_closure (Or.inr hy)
      have : (⟨y, subset_adjoinPow _ hy⟩ : FK) = (⟨y, hyFM⟩ : FM) • (1 : FK) := by
        apply Subtype.ext; change y = y * 1; rw [mul_one]
      rw [this]
      exact Submodule.smul_mem V _ hV_one⟩⟩
  exact le_antisymm le_top fun x _ ↦ (hFK_le x.property).2

private lemma finrank_adjoinPow_frobenius {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
    {Λ₀ : Set k} (hΛ₀_pi_κ : PIndep p κ (algebraMap k κ '' Λ₀))
    (K : IntermediateField k κ) (M : Subfield K) [FiniteDimensional M K]
    (hΛ₀_sub_M : algebraMap k K '' Λ₀ ⊆ M) :
    let FM : Subfield K :=
      Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ algebraMap k K '' Λ₀)
    let FK : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀)
    let hFM_le_FK : FM ≤ FK := Subfield.closure_le.mpr (Set.union_subset
      (by rintro _ ⟨x, -, rfl⟩; exact pow_mem_adjoinPow _ x.val)
      (fun x hx ↦ subset_adjoinPow _ hx))
    let : Algebra FM FK := (Subfield.inclusion hFM_le_FK).toAlgebra
    Module.finrank FM FK = Module.finrank M K := by
  classical
  have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  intro FM FK hFM_le_FK _
  let Mpow : Subfield K := Subfield.map (frobenius K p) M
  let Kpow : Subfield K := (frobenius K p).fieldRange
  have hMpow_le_Kpow : Mpow ≤ Kpow := by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩
  let : Algebra Mpow Kpow := (Subfield.inclusion hMpow_le_Kpow).toAlgebra
  have hfin_pow : Module.finrank Mpow Kpow = Module.finrank M K := by
    let eMp : M ≃+* Mpow :=
      { toFun := fun x ↦ ⟨x.val ^ p, ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨y.property.choose, y.property.choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext ((frobenius_inj K p) (by
          change (Exists.choose _ : K) ^ p = x.val ^ p
          exact (Exists.choose_spec (⟨x.val, x.property, rfl⟩ : ∃ a ∈ M, frobenius K p a =
              x.val ^ p)).2))
        right_inv := fun y ↦ Subtype.ext y.property.choose_spec.2
        map_mul' := fun x y ↦ Subtype.ext (mul_pow x.val y.val p)
        map_add' := fun x y ↦ Subtype.ext (add_pow_char x.val y.val p) }
    let eKp : K ≃ Kpow :=
      { toFun := fun x ↦ ⟨x ^ p, ⟨x, rfl⟩⟩
        invFun := fun y ↦ y.property.choose
        left_inv := fun x ↦ (frobenius_inj K p) (by
          change (Exists.choose _ : K) ^ p = x ^ p
          exact Exists.choose_spec (⟨x, rfl⟩ : ∃ a : K, frobenius K p a = x ^ p))
        right_inv := fun y ↦ Subtype.ext y.property.choose_spec }
    exact (finrank_eq_of_semilinearEquiv eMp eKp
      (fun x y ↦ Subtype.ext (add_pow_char x y p))
      (fun r x ↦ Subtype.ext (mul_pow r.val x p))).symm
  have hfin_Kpow_inst : FiniteDimensional Mpow Kpow :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_pow]; exact Module.finrank_pos)
  let n := Module.finrank M K
  let bPow : Module.Basis (Fin n) Mpow Kpow :=
    (Module.finBasis Mpow Kpow).reindex (finCongr hfin_pow)
  have hli_FK := finrank_adjoinPow_frobenius_li p hΛ₀_pi_κ K M hΛ₀_sub_M bPow
  have hspan_FK := finrank_adjoinPow_frobenius_span p (algebraMap k K '' Λ₀) M bPow
  let bFK := Module.Basis.mk hli_FK hspan_FK.ge
  rw [Module.finrank_eq_card_basis bFK, Fintype.card_fin]

/-- **Field `p`-basis degree formula**: If `Λ₀ ∪ range t` is a `p`-basis of `k` (`t : Fin D → k`
injective, disjoint from `Λ₀`) and `algebraMap k κ '' Λ₀` is `p`-independent in `κ`, then for
every finitely generated intermediate field `K : IntermediateField k κ`,
`[K : K^p(Λ̄₀)] = p ^ (D + trdeg_k K)`. -/
theorem finrank_adjoinPow_eq {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
    {Λ₀ : Set k} {D : ℕ} {t : Fin D → k} (ht_inj : Function.Injective t)
    (hdisj : Disjoint Λ₀ (Set.range t))
    (hΛ_pi_k : PIndep p k (Λ₀ ∪ Set.range t))
    (hΛ_top_k : adjoinPow p k (Λ₀ ∪ Set.range t) = ⊤)
    (hΛ₀_pi_κ : PIndep p κ (algebraMap k κ '' Λ₀))
    (K : IntermediateField k κ) (hK_fg : K.FG) :
    Module.finrank (adjoinPow p K (algebraMap k K '' Λ₀)) K =
      p ^ (D + (Algebra.trdeg k K).toNat) := by
  classical
  have hp : p.Prime := Fact.out
  have hCharK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hFinTr : FinTrdeg k K :=
    ⟨⊤, (IntermediateField.fg_top_iff).mpr (by
      obtain ⟨S, hS⟩ := hK_fg
      have : Algebra.EssFiniteType k (IntermediateField.adjoin k (S : Set κ)) :=
        IntermediateField.essFiniteType_iff.mpr
          (IntermediateField.fg_adjoin_of_finite S.finite_toSet)
      have hK_eq : K = IntermediateField.adjoin k (S : Set κ) := hS.symm
      exact hK_eq ▸ this), inferInstance⟩
  obtain ⟨Y, hY⟩ := exists_finset_isTranscendenceBasis k K
  have hY_card : Y.card = (Algebra.trdeg k K).toNat := by
    have hc := hY.cardinalMk_eq_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_coe] at hc
    rw [← hc, Cardinal.toNat_natCast]
  -- Define `K₀ = range (algebraMap k K)`, `E₀ = adjoinPow p K₀ (Λ₀)`, `M = K₀(Y)`.
  let K₀ : Subfield K := (algebraMap k K).fieldRange
  let E₀ : Subfield K := Subfield.closure ((fun x : K₀ ↦ (x : K) ^ p) '' Set.univ ∪
    algebraMap k K '' Λ₀)
  have hEK : E₀ ≤ K₀ := Subfield.closure_le.mpr (Set.union_subset
    (by rintro _ ⟨x, -, rfl⟩; exact K₀.pow_mem x.property p)
    (by rintro _ ⟨a, -, rfl⟩; exact ⟨a, rfl⟩))
  let : Algebra E₀ K₀ := (Subfield.inclusion hEK).toAlgebra
  -- Show `[K₀ : E₀] = p ^ D` via the `p`-monomial basis in `t`.
  have hfin_K₀ : Module.finrank E₀ K₀ = p ^ D := by
    let v : (Fin D → Fin p) → K₀ := fun γ ↦
      ⟨∏ j : Fin D, algebraMap k K (t j) ^ (γ j).val,
        K₀.prod_mem fun j _ ↦ K₀.pow_mem ⟨t j, rfl⟩ _⟩
    have hli : LinearIndependent E₀ v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      -- Express each `c γ ∈ E₀` as `algebraMap k K (a γ)` with `a γ ∈ adjoinPow p k Λ₀`.
      have hE₀_img : ∀ z : E₀, ∃ a ∈ adjoinPow p k Λ₀, algebraMap k K a = (z : K) := by
        let S_img : Subfield K := Subfield.map (algebraMap k K) (adjoinPow p k Λ₀)
        have hle : E₀ ≤ S_img := Subfield.closure_le.mpr (Set.union_subset
          (by
            rintro _ ⟨⟨_, ⟨a, rfl⟩⟩, -, rfl⟩
            exact ⟨a ^ p, pow_mem_adjoinPow Λ₀ a, map_pow _ _ _⟩)
          (by
            rintro _ ⟨a, ha, rfl⟩
            exact ⟨a, subset_adjoinPow Λ₀ ha, rfl⟩))
        intro z
        exact hle z.property
      choose a ha_mem ha_eq using fun γ ↦ hE₀_img (c γ)
      choose U_of hU_sub hU_mem using fun γ ↦ mem_adjoinPow_iff_exists_finset.mp (ha_mem γ)
      let U : Finset k := Finset.univ.biUnion U_of
      have hU_sub' : (U : Set k) ⊆ Λ₀ := by
        intro x hx
        obtain ⟨γ, -, hxγ⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
        exact hU_sub γ hxγ
      choose d_of hd_eq using fun γ ↦ exists_pMonomial_repr_of_mem_adjoinPow U
        (adjoinPow_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem U_of
          (Finset.mem_univ γ))) (hU_mem γ))
      let T : Finset k := Finset.univ.image t
      have htT (j : Fin D) : t j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have hdisj_UT : Disjoint U T := Finset.disjoint_left.mpr fun x hxU hxT ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxT
        exact Set.disjoint_left.mp hdisj (hU_sub' hxU) ⟨j, rfl⟩
      let eUT : ↥(U ∪ T) ≃ ↥U ⊕ Fin D :=
        { toFun := fun w ↦ if hw : w.val ∈ U then Sum.inl ⟨w.val, hw⟩
            else Sum.inr (Finset.mem_image.mp
                ((Finset.mem_union.mp w.property).resolve_left hw)).choose
          invFun := fun s ↦ match s with
            | Sum.inl u => ⟨u.val, Finset.mem_union_left _ u.property⟩
            | Sum.inr j => ⟨t j, Finset.mem_union_right _ (htT j)⟩
          left_inv := fun w ↦ by
            by_cases hw : w.val ∈ U
            · simp [hw]
            · simp only [hw, ↓reduceDIte]
              exact Subtype.ext (Finset.mem_image.mp
                ((Finset.mem_union.mp w.property).resolve_left hw)).choose_spec.2
          right_inv := fun s ↦ by
            cases s with
            | inl u => simp [u.property]
            | inr j =>
              have hnot : t j ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj_UT h (htT j)
              simp only [hnot, ↓reduceDIte]
              exact congrArg Sum.inr (ht_inj (Finset.mem_image.mp ((Finset.mem_union.mp
                (Finset.mem_union_right U (htT j))).resolve_left hnot)).choose_spec.2) }
      let ePair : (↥(U ∪ T) → Fin p) ≃ (↥U → Fin p) × (Fin D → Fin p) :=
        (Equiv.arrowCongr eUT (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
      have hUT_pi : PIndep p k (↑(U ∪ T) : Set k) := hΛ_pi_k.mono fun x hx ↦ by
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h1 | h2
        · exact Or.inl (hU_sub' h1)
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h2; exact Or.inr ⟨j, rfl⟩
      have hsum_k : ∑ γ : Fin D → Fin p, a γ * ∏ j : Fin D, t j ^ (γ j).val = 0 := by
        apply (algebraMap k K).injective
        rw [map_zero, map_sum]
        have hcK : ∑ γ : Fin D → Fin p, (c γ : K) * (v γ : K) = 0 := by
          have h0 : K₀.subtype (∑ γ : Fin D → Fin p, c γ • v γ) = 0 := by rw [hc, map_zero]
          rw [map_sum] at h0
          exact h0
        rw [← hcK]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [map_mul, ha_eq γ, map_prod]
        simp [v]
      have hsum_UT : ∑ δ : ↥(U ∪ T) → Fin p,
          (d_of (ePair δ).2 (ePair δ).1) ^ p * ∏ w : ↥(U ∪ T), (w : k) ^ (δ w).val = 0 := by
        rw [← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type, Finset.sum_comm]
        rw [← hsum_k]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [hd_eq γ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp only [Equiv.apply_symm_apply]
        have hprod : ∏ w : ↥(U ∪ T), (w : k) ^ (ePair.symm (α, γ) w).val =
            (∏ u : U, (u : k) ^ (α u).val) * (∏ j : Fin D, t j ^ (γ j).val) := by
          rw [← Equiv.prod_comp eUT.symm, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun u _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inl u)) = α u := by simp [ePair]
            rw [h1]; rfl
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inr j)) = γ j := by simp [ePair]
            rw [h1]; rfl
        rw [hprod, mul_assoc]
      have hall0 := pMonomial_linearIndependent_over_frobenius (p := p) hUT_pi hsum_UT
      intro γ
      apply Subtype.ext
      rw [← ha_eq γ, hd_eq γ]
      have ha0 : ∑ α : U → Fin p, d_of γ α ^ p * ∏ u : U, (u : k) ^ (α u).val = 0 := by
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have h0 := hall0 (ePair.symm (α, γ))
        simp only [Equiv.apply_symm_apply] at h0
        rw [h0, zero_pow hp.ne_zero, zero_mul]
      rw [ha0, map_zero]; rfl
    have hspan : Submodule.span E₀ (Set.range v) = ⊤ := by
      refine le_antisymm le_top fun ⟨_, ⟨x, rfl⟩⟩ _ ↦ ?_
      have hx_mem : x ∈ adjoinPow p k (Λ₀ ∪ Set.range t) := hΛ_top_k.symm ▸ trivial
      obtain ⟨W, hW_sub, hxW⟩ := mem_adjoinPow_iff_exists_finset.mp hx_mem
      let U : Finset k := W.filter fun a ↦ a ∈ Λ₀
      have hU_sub : (U : Set k) ⊆ Λ₀ := fun a ha ↦ (Finset.mem_filter.mp ha).2
      let T : Finset k := Finset.univ.image t
      have htT (j : Fin D) : t j ∈ T := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      have hW_in : (W : Set k) ⊆ (↑(U ∪ T) : Set k) := fun a ha ↦ by
        rcases hW_sub ha with hΛ | ⟨j, rfl⟩
        · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, hΛ⟩))
        · exact Finset.mem_coe.mpr (Finset.mem_union_right _ (htT j))
      obtain ⟨c_coef, hc_eq⟩ := exists_pMonomial_repr_of_mem_adjoinPow (U ∪ T)
        (adjoinPow_mono hW_in hxW)
      have hdisj_UT : Disjoint U T := Finset.disjoint_left.mpr fun a haU haT ↦ by
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp haT
        exact Set.disjoint_left.mp hdisj (hU_sub haU) ⟨j, rfl⟩
      let eUT : ↥(U ∪ T) ≃ ↥U ⊕ Fin D :=
        { toFun := fun w ↦ if hw : w.val ∈ U then Sum.inl ⟨w.val, hw⟩
            else Sum.inr (Finset.mem_image.mp
                ((Finset.mem_union.mp w.property).resolve_left hw)).choose
          invFun := fun s ↦ match s with
            | Sum.inl u => ⟨u.val, Finset.mem_union_left _ u.property⟩
            | Sum.inr j => ⟨t j, Finset.mem_union_right _ (htT j)⟩
          left_inv := fun w ↦ by
            by_cases hw : w.val ∈ U
            · simp [hw]
            · simp only [hw, ↓reduceDIte]
              exact Subtype.ext (Finset.mem_image.mp
                ((Finset.mem_union.mp w.property).resolve_left hw)).choose_spec.2
          right_inv := fun s ↦ by
            cases s with
            | inl u => simp [u.property]
            | inr j =>
              have hnot : t j ∉ U := fun h ↦ Finset.disjoint_left.mp hdisj_UT h (htT j)
              simp only [hnot, ↓reduceDIte]
              exact congrArg Sum.inr (ht_inj (Finset.mem_image.mp ((Finset.mem_union.mp
                (Finset.mem_union_right U (htT j))).resolve_left hnot)).choose_spec.2) }
      let ePair : (↥(U ∪ T) → Fin p) ≃ (↥U → Fin p) × (Fin D → Fin p) :=
        (Equiv.arrowCongr eUT (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
      have hrepr : (⟨algebraMap k K x, ⟨x, rfl⟩⟩ : K₀) = ∑ γ : Fin D → Fin p,
          (⟨∑ α : U → Fin p, algebraMap k K (c_coef (ePair.symm (α, γ))) ^ p *
            ∏ u : U, algebraMap k K u.val ^ (α u).val,
            E₀.sum_mem fun α _ ↦ E₀.mul_mem
              (Subfield.subset_closure (Or.inl ⟨⟨_, ⟨_, rfl⟩⟩, trivial, rfl⟩))
              (E₀.prod_mem fun u _ ↦ E₀.pow_mem
                (Subfield.subset_closure
                    (Or.inr ⟨u.val, hU_sub u.property, rfl⟩)) _)⟩ : E₀) • v γ := by
        apply Subtype.ext
        change algebraMap k K x = K₀.subtype (∑ γ : Fin D → Fin p, _ • v γ)
        rw [hc_eq, map_sum, map_sum, ← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        change ∑ α : U → Fin p, algebraMap k K
            (c_coef (ePair.symm (α, γ)) ^ p * ∏ w : ↥(U ∪ T), (w : k) ^ (ePair.symm (α, γ) w).val) =
          (∑ α : U → Fin p, algebraMap k K (c_coef (ePair.symm (α, γ))) ^ p *
            ∏ u : U, algebraMap k K u.val ^ (α u).val) * ∏ j : Fin D, algebraMap k K (t j) ^
                (γ j).val
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        have hprod : ∏ w : ↥(U ∪ T), (w : k) ^ (ePair.symm (α, γ) w).val =
            (∏ u : U, (u : k) ^ (α u).val) * (∏ j : Fin D, t j ^ (γ j).val) := by
          rw [← Equiv.prod_comp eUT.symm, Fintype.prod_sum_type]
          congr 1
          · refine Finset.prod_congr rfl fun u _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inl u)) = α u := by simp [ePair]
            rw [h1]; rfl
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            have h1 : ePair.symm (α, γ) (eUT.symm (Sum.inr j)) = γ j := by simp [ePair]
            rw [h1]; rfl
        rw [hprod, map_mul, map_mul, map_pow, map_prod, map_prod]
        simp only [map_pow, mul_assoc]
      rw [hrepr]
      exact Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩)
    let bK₀ := Module.Basis.mk hli hspan.ge
    rw [Module.finrank_eq_card_basis bK₀, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hfin_K₀_inst : FiniteDimensional E₀ K₀ :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_K₀]; exact pow_pos hp.pos D)
  -- Define `M = K₀(Y)`, `FM = M^p(Λ̄₀)`, `FK = K^p(Λ̄₀)`.
  let M : Subfield K := Subfield.closure ((K₀ : Set K) ∪ (Y : Set K))
  let FM : Subfield K := Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪
    algebraMap k K '' Λ₀)
  let FK : Subfield K := adjoinPow p K (algebraMap k K '' Λ₀)
  have hY_K₀ : AlgebraicIndependent K₀ ((↑) : Y → K) := by
    let eK₀ : k ≃+* K₀ := RingEquiv.ofBijective
      ((algebraMap k K).codRestrict K₀ fun c ↦ ⟨c, rfl⟩)
      ⟨fun a b h ↦ (algebraMap k K).injective (congrArg Subtype.val h),
        fun ⟨_, ⟨a, rfl⟩⟩ ↦ ⟨a, rfl⟩⟩
    intro P Q hPQ
    have hcomp : (algebraMap k K).comp eK₀.symm.toRingHom = algebraMap K₀ K := by
      apply RingHom.ext
      intro a
      exact congrArg (Subtype.val : K₀ → K) (eK₀.apply_symm_apply a)
    have hmap : ∀ f : MvPolynomial Y K₀,
        MvPolynomial.aeval (fun u : Y ↦ (u : K)) (MvPolynomial.map eK₀.symm.toRingHom f) =
          MvPolynomial.aeval (fun u : Y ↦ (u : K)) f := fun f ↦ by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def]
    have h1 : MvPolynomial.aeval (fun u : Y ↦ (u : K)) (MvPolynomial.map eK₀.symm.toRingHom P) =
        MvPolynomial.aeval (fun u : Y ↦ (u : K)) (MvPolynomial.map eK₀.symm.toRingHom Q) := by
      rw [hmap, hmap, hPQ]
    have h2 := hY.1 h1
    have hinj : Function.Injective
        (MvPolynomial.map eK₀.symm.toRingHom : MvPolynomial Y K₀ →+* _) :=
      MvPolynomial.map_injective _ eK₀.symm.injective
    exact hinj h2
  -- Show `FM = M^p(E₀)` so `finrank_adjoin_over_pow_base` gives `[M : FM] = p ^ (D + Y.card)`.
  have hFM_eq : FM = Subfield.closure ((fun x : M ↦ (x : K) ^ p) '' Set.univ ∪ (E₀ : Set K)) := by
    refine le_antisymm (Subfield.closure_mono (Set.union_subset_union_right _
      (fun x hx ↦ Subfield.subset_closure (Or.inr hx))))
      (Subfield.closure_le.mpr (Set.union_subset
        (fun x hx ↦ Subfield.subset_closure (Or.inl hx))
        (Subfield.closure_le.mpr (Set.union_subset
          (by
            rintro _ ⟨x, -, rfl⟩
            exact Subfield.subset_closure (Or.inl
              ⟨⟨x.val, Subfield.subset_closure (Or.inl x.property)⟩, trivial, rfl⟩))
          (fun x hx ↦ Subfield.subset_closure (Or.inr hx))))))
  have hFM_le_M : FM ≤ M := Subfield.closure_le.mpr (Set.union_subset
    (by rintro _ ⟨x, -, rfl⟩; exact M.pow_mem x.property p)
    (by rintro _ ⟨a, -, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)))
  have hFM_le_FK : FM ≤ FK := Subfield.closure_le.mpr (Set.union_subset
    (by rintro _ ⟨x, -, rfl⟩; exact pow_mem_adjoinPow _ x.val)
    (fun x hx ↦ subset_adjoinPow _ hx))
  let : Algebra FM M := (Subfield.inclusion hFM_le_M).toAlgebra
  let : Algebra FM FK := (Subfield.inclusion hFM_le_FK).toAlgebra
  have : IsScalarTower FM M K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower FM FK K := IsScalarTower.of_algebraMap_eq' rfl
  have hfin_FM_M : Module.finrank FM M = p ^ (D + Y.card) := by
    have h1 := finrank_adjoin_over_pow_base p E₀ K₀ hEK
      (fun x hx ↦ Subfield.subset_closure (Or.inl ⟨⟨x, hx⟩, trivial, rfl⟩)) Y hY_K₀
    rw [hfin_K₀, ← pow_add] at h1
    have h2 := finrank_subfield_congr hFM_eq rfl hFM_le_M (hFM_eq ▸ hFM_le_M)
    exact h2.trans h1
  -- `K` is finite-dimensional over `M`.
  let M_if : IntermediateField k K := IntermediateField.adjoin k (Set.range ((↑) : Y → K))
  have hM_if_eq : M_if.toSubfield = M := by
    refine le_antisymm ?_ ?_
    · intro x hx
      let M_int : IntermediateField k K :=
        { M with algebraMap_mem' := fun r ↦ Subfield.subset_closure (Or.inl ⟨r, rfl⟩) }
      have hle : M_if ≤ M_int := IntermediateField.adjoin_le_iff.mpr (by
        rintro _ ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inr y.property))
      exact hle hx
    · refine Subfield.closure_le.mpr (Set.union_subset ?_ fun y hy ↦
        IntermediateField.subset_adjoin k _ ⟨⟨y, hy⟩, rfl⟩)
      rintro _ ⟨a, rfl⟩
      exact IntermediateField.algebraMap_mem M_if a
  have hAlg_M : Algebra.IsAlgebraic M_if K := hY.isAlgebraic_field
  have hFin_M_if : Module.Finite M_if K := finiteDimensional_of_fg_of_isAlgebraic K hK_fg M_if
  have hFin_M : FiniteDimensional M K := by
    let eM : M_if ≃+* M :=
      { toFun := fun a ↦ ⟨a.val, (SetLike.ext_iff.mp hM_if_eq a.val).mp a.property⟩
        invFun := fun a ↦ ⟨a.val, (SetLike.ext_iff.mp hM_if_eq a.val).mpr a.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let fM : K →ₛₗ[eM.toRingHom] K :=
      { toFun := fun x ↦ x
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.of_surjective fM Function.surjective_id
  -- Show `[FK : FM] = [K : M]` via Frobenius isomorphism `K ≃ K^p` and linear disjointness.
  have hfin_FM_FK : Module.finrank FM FK = Module.finrank M K :=
    finrank_adjoinPow_frobenius p hΛ₀_pi_κ K M (by
      rintro _ ⟨a, -, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩))
  have hfin_FM_M_inst : FiniteDimensional FM M :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_FM_M]; exact pow_pos hp.pos _)
  have hfin_FM_K_inst : FiniteDimensional FM K := Module.Finite.trans M K
  have hfin_FM_FK_inst : FiniteDimensional FM FK :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_FM_FK]; exact Module.finrank_pos)
  have hfin_FK_K_inst : FiniteDimensional FK K :=
    Module.Finite.of_restrictScalars_finite FM FK K
  have h1 : Module.finrank FM M * Module.finrank M K = Module.finrank FM K :=
    Module.finrank_mul_finrank FM M K
  have h2 : Module.finrank FM FK * Module.finrank FK K = Module.finrank FM K :=
    Module.finrank_mul_finrank FM FK K
  have hmul : Module.finrank M K * Module.finrank FK K =
      Module.finrank M K * p ^ (D + Y.card) := by
    calc Module.finrank M K * Module.finrank FK K
        = Module.finrank FM FK * Module.finrank FK K := by rw [hfin_FM_FK]
      _ = Module.finrank FM K := h2
      _ = Module.finrank FM M * Module.finrank M K := h1.symm
      _ = Module.finrank M K * p ^ (D + Y.card) := by rw [hfin_FM_M, mul_comm]
  rw [← hY_card]
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := M) (M := K)) hmul

end FieldPBasisCount

end Algebra
