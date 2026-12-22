module

public import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.RingTheory.MvPolynomial.ZeroLocus

/-!
# Zero-Dimensional Polynomial Ideals, Seidenberg's Lemma, and Hillar--Windfeldt Criterion

This module develops zero-dimensional multivariate polynomial ideals over fields and extensions:
the splitting-product Nullstellensatz by Lagrange interpolation, Seidenberg's lemma on radicality
from univariate separable polynomials in every variable, Dedekind's bound from linear independence
of evaluations, the Hillar--Windfeldt (2008) Lemma 2.1 radicality and dimension-cardinality
criterion together with its Gröbner / standard-monomial specialization, and concrete witnesses.

## Main declarations

* `Ideal.vanishingIdeal_zeroLocus_eq_self_of_forall_prod_X_sub_C_mem`,
  `Ideal.isRadical_of_forall_prod_X_sub_C_mem`
* `Ideal.isRadical_of_forall_exists_separable_mem`,
  `MvPolynomial.vanishingIdeal_zeroLocus_eq_self_of_forall_exists_separable_mem`
* `MvPolynomial.linearIndependent_eval_zeroLocus`,
  `MvPolynomial.natCard_zeroLocus_le_finrank_quotient`
* `MvPolynomial.isRadical_of_finrank_quotient_le_card`,
  `MvPolynomial.zeroLocus_eq_of_finrank_quotient_le_card`,
  `MvPolynomial.natCard_zeroLocus_eq_finrank_of_finrank_quotient_le_card`
* `MonomialOrder.IsGroebnerBasis.finite_quotient`,
  `MonomialOrder.IsGroebnerBasis.finrank_quotient_eq_natCard_standardMonomials`,
  `MvPolynomial.finite_quotient_of_finite_standardMonomials`,
  `MvPolynomial.finrank_quotient_eq_natCard_standardMonomials`,
  `MvPolynomial.isRadical_of_natCard_standardMonomials_le_card`,
  `MvPolynomial.zeroLocus_eq_of_natCard_standardMonomials_le_card`,
  `MvPolynomial.natCard_zeroLocus_eq_natCard_standardMonomials_of_le_card`

## References

* J. A. De Loera, C. Hillar, P. N. Malkin, M. Omar, *Recognizing Graph Theoretic Properties with
  Polynomial Ideals*, arXiv:1002.4435 (2010) (source licensed under CC BY 3.0).
-/

public section

/-! ### Splitting-Product Nullstellensatz and Seidenberg's Lemma -/

section SeidenbergHelpers

private lemma comap_map_algebraMap_eq_self {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) :
    (I.map (MvPolynomial.map (algebraMap k K))).comap (MvPolynomial.map (algebraMap k K)) = I := by
  classical
  refine le_antisymm ?_ Ideal.le_comap_map
  obtain ⟨φ, hφ1⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  let coeffProj (q : MvPolynomial σ K) : MvPolynomial σ k :=
    ∑ e ∈ q.support, MvPolynomial.monomial e (φ (q.coeff e))
  have hcoeff : ∀ q e, (coeffProj q).coeff e = φ (q.coeff e) := by
    intro q e
    simp only [coeffProj, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_ite_eq]
    split_ifs with he
    · rfl
    · simp [MvPolynomial.notMem_support_iff.mp he]
  have hadd : ∀ q₁ q₂, coeffProj (q₁ + q₂) = coeffProj q₁ + coeffProj q₂ := fun q₁ q₂ ↦ by
    ext e; simp [hcoeff]
  have hzero : coeffProj 0 = 0 := by ext e; simp [hcoeff]
  have hcmul : ∀ (c : K) (g : MvPolynomial σ k),
      coeffProj (MvPolynomial.C c * MvPolynomial.map (algebraMap k K) g) = φ c • g := fun c g ↦ by
    ext e
    rw [hcoeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm c,
      ← Algebra.smul_def, map_smul, smul_eq_mul, AddMonoidAlgebra.coeff_smul, smul_apply,
      smul_eq_mul, mul_comm]
  have hmap : ∀ g : MvPolynomial σ k, coeffProj (MvPolynomial.map (algebraMap k K) g) = g :=
    fun g ↦ by simpa [hφ1] using hcmul 1 g
  have hmem : ∀ x ∈ I.map (MvPolynomial.map (algebraMap k K)),
      ∀ a : MvPolynomial σ K, coeffProj (a * x) ∈ I := by
    intro x hx
    refine Submodule.span_induction (M := MvPolynomial σ K)
      (p := fun x _ ↦ ∀ a : MvPolynomial σ K, coeffProj (a * x) ∈ I) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, hg, rfl⟩ a
      have ha : a = ∑ e ∈ a.support,
          MvPolynomial.C (a.coeff e) * MvPolynomial.monomial e 1 := by
        conv_lhs => rw [a.as_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [MvPolynomial.C_mul_monomial, mul_one]
      have hprod : a * MvPolynomial.map (algebraMap k K) g =
          ∑ e ∈ a.support, MvPolynomial.C (a.coeff e) *
            MvPolynomial.map (algebraMap k K) (MvPolynomial.monomial e 1 * g) := by
        conv_lhs => rw [ha, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [mul_assoc, map_mul, MvPolynomial.map_monomial, (algebraMap k K).map_one]
      have hsum : coeffProj (a * MvPolynomial.map (algebraMap k K) g) =
          ∑ e ∈ a.support, φ (a.coeff e) • (MvPolynomial.monomial e 1 * g) := by
        rw [hprod]
        induction a.support using Finset.induction_on with
        | empty => simp [hzero]
        | @insert e s he ih =>
          rw [Finset.sum_insert he, hadd, Finset.sum_insert he, hcmul, ih]
      rw [hsum]
      refine I.sum_mem fun e _ ↦ ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      exact I.mul_mem_left _ (I.mul_mem_left _ hg)
    · intro a; rw [mul_zero, hzero]; exact I.zero_mem
    · intro x y _ _ ihx ihy a; rw [mul_add, hadd]; exact I.add_mem (ihx a) (ihy a)
    · intro b x _ ihx a; rw [smul_eq_mul, ← mul_assoc]; exact ihx (a * b)
  intro p hp
  have h1 := hmem _ hp 1
  rwa [one_mul, hmap] at h1

private lemma vanishingIdeal_zeroLocus_eq_of_algEquiv {K σ τ : Type*} [Field K]
    (Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial τ K) {I : Ideal (MvPolynomial σ K)}
    (h : MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (I.map Φ.toRingHom)) =
      I.map Φ.toRingHom) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I := by
  refine le_antisymm (fun f hf ↦ ?_) (MvPolynomial.le_vanishingIdeal_zeroLocus I)
  have hf' : Φ f ∈
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (I.map Φ.toRingHom)) := by
    intro x hx
    rw [MvPolynomial.mem_zeroLocus_map_algEquiv_iff] at hx
    rw [← MvPolynomial.aeval_affineCoordAlgEquiv Φ x f]
    exact hf _ hx
  rw [h] at hf'
  rw [← Ideal.comap_map_of_bijective (I := I) Φ.toRingHom Φ.bijective]
  exact hf'

private lemma vanishingIdeal_zeroLocus_eq_self_fin {K : Type*} [Field K] :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
      (∀ i : Fin n, ∃ S : Finset K, (∏ c ∈ S, (MvPolynomial.X i - MvPolynomial.C c)) ∈ I) →
      MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I
  | 0, I, _ => by
    by_cases htop : I = ⊤
    · rw [htop, MvPolynomial.zeroLocus_top, Set.bot_eq_empty, MvPolynomial.vanishingIdeal_empty]
    · have hbot : I = ⊥ := by
        rw [eq_bot_iff]
        intro p hp
        rw [Ideal.mem_bot]
        by_contra hp0
        have hpC := MvPolynomial.eq_C_of_isEmpty p
        have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp0 (by simpa [hc] using hpC)
        have h1 : (1 : MvPolynomial (Fin 0) K) ∈ I := by
          have hmul : MvPolynomial.C (p.coeff 0) * MvPolynomial.C (p.coeff 0)⁻¹ ∈ I := by
            rw [← hpC]; exact I.mul_mem_right _ hp
          rwa [← map_mul, mul_inv_cancel₀ hc0, map_one] at hmul
        exact htop ((Ideal.eq_top_iff_one I).mpr h1)
      rw [hbot, MvPolynomial.zeroLocus_bot]
      refine le_antisymm (fun f hf ↦ ?_) bot_le
      have h0 : MvPolynomial.aeval (Fin.elim0 : Fin 0 → K) f = 0 := hf _ trivial
      rw [MvPolynomial.eq_C_of_isEmpty f] at h0 ⊢
      simpa using h0
  | n + 1, I, hprod => by
    classical
    by_cases htop : I = ⊤
    · rw [htop, MvPolynomial.zeroLocus_top, Set.bot_eq_empty, MvPolynomial.vanishingIdeal_empty]
    obtain ⟨S₀, hg₀⟩ := hprod 0
    rcases S₀.eq_empty_or_nonempty with rfl | hS₀
    · simp only [Finset.prod_empty] at hg₀
      exact absurd ((Ideal.eq_top_iff_one I).mpr hg₀) htop
    let u : K → Polynomial K := fun c ↦
      Polynomial.C (1 / ∏ d ∈ S₀.erase c, (c - d)) *
        ∏ d ∈ S₀.erase c, (Polynomial.X - Polynomial.C d)
    have hsum_u : ∑ c ∈ S₀, u c = 1 := by
      have h1 := Lagrange.interpolate_one (v := id) (s := S₀) (fun _ _ _ _ h ↦ h) hS₀
      rw [Lagrange.interpolate_eq_sum] at h1
      simpa [u] using h1
    let L : K → MvPolynomial (Fin (n + 1)) K :=
      fun c ↦ Polynomial.aeval (MvPolynomial.X 0) (u c)
    have hsum_L : ∑ c ∈ S₀, L c = 1 := by
      simp only [L, ← map_sum, hsum_u, map_one]
    have hLc : ∀ c ∈ S₀, (MvPolynomial.X 0 - MvPolynomial.C c) * L c ∈ I := by
      intro c hc
      have hfac : (Polynomial.X - Polynomial.C c) * u c =
          Polynomial.C (1 / ∏ d ∈ S₀.erase c, (c - d)) *
            ∏ d ∈ S₀, (Polynomial.X - Polynomial.C d) := by
        simp only [u, mul_left_comm]
        congr 1
        exact Finset.mul_prod_erase S₀
          (fun d : K ↦ (Polynomial.X : Polynomial K) - Polynomial.C d) hc
      have hfac_mv := congrArg
        (Polynomial.aeval (R := K) (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K)) hfac
      simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
        MvPolynomial.algebraMap_eq, map_prod] at hfac_mv
      change (MvPolynomial.X 0 - MvPolynomial.C c) * L c = _ at hfac_mv
      rw [hfac_mv]
      exact I.mul_mem_left _ hg₀
    let subst₀ : K → MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
      fun c ↦ MvPolynomial.aeval (Fin.cons (MvPolynomial.C c) MvPolynomial.X)
    have hsubst_rename : ∀ c (q : MvPolynomial (Fin n) K),
        subst₀ c (MvPolynomial.rename Fin.succ q) = q := by
      intro c q
      induction q using MvPolynomial.induction_on with
      | C a => simp [subst₀]
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
      | mul_X p₁ j hp₁ => simp [subst₀, map_mul, hp₁]
    have hdvd : ∀ c (p : MvPolynomial (Fin (n + 1)) K),
        (MvPolynomial.X 0 - MvPolynomial.C c) ∣
          (p - MvPolynomial.rename Fin.succ (subst₀ c p)) := by
      intro c p
      let Φ := MvPolynomial.finSuccEquiv K n
      have hΦX0 : Φ (MvPolynomial.X 0 - MvPolynomial.C c) =
          Polynomial.X - Polynomial.C (MvPolynomial.C c) := by
        rw [map_sub, MvPolynomial.finSuccEquiv_X_zero, ← MvPolynomial.algebraMap_eq,
          AlgEquiv.commutes, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K),
          MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
      have hΦeval : ∀ q : MvPolynomial (Fin (n + 1)) K,
          Polynomial.eval (MvPolynomial.C c) (Φ q) = subst₀ c q := fun q ↦ by
        let evAlg : Polynomial (MvPolynomial (Fin n) K) →ₐ[K] MvPolynomial (Fin n) K :=
          (Polynomial.aeval (MvPolynomial.C c)).restrictScalars K
        have hcomp : evAlg.comp Φ.toAlgHom = subst₀ c := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [evAlg, Φ, subst₀, MvPolynomial.finSuccEquiv_X_zero]
          · intro j; simp [evAlg, Φ, subst₀, MvPolynomial.finSuccEquiv_X_succ]
        simpa [evAlg] using AlgHom.congr_fun hcomp q
      have hΦrename : ∀ q : MvPolynomial (Fin n) K,
          Φ (MvPolynomial.rename Fin.succ q) = Polynomial.C q := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C a =>
          rw [MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
            IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K),
            MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
        | add p₁ p₂ hp₁ hp₂ => simp [map_add, hp₁, hp₂]
        | mul_X p₁ j hp₁ =>
          rw [map_mul, MvPolynomial.rename_X, map_mul, hp₁, MvPolynomial.finSuccEquiv_X_succ,
            Polynomial.C_mul]
      have hdvd_poly : Φ (MvPolynomial.X 0 - MvPolynomial.C c) ∣
          Φ (p - MvPolynomial.rename Fin.succ (subst₀ c p)) := by
        rw [hΦX0, map_sub, hΦrename, ← hΦeval p]
        exact Polynomial.X_sub_C_dvd_sub_C_eval
      simpa using Φ.symm.toRingHom.map_dvd hdvd_poly
    have haeval_cons : ∀ c (y : Fin n → K) (q : MvPolynomial (Fin (n + 1)) K),
        MvPolynomial.aeval (Fin.cons c y) q = MvPolynomial.aeval y (subst₀ c q) := fun c y q ↦ by
      have hcomp : MvPolynomial.aeval (R := K) (Fin.cons c y) =
          (MvPolynomial.aeval y).comp (subst₀ c) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp [subst₀]
      exact AlgHom.congr_fun hcomp q
    refine le_antisymm (fun f hf ↦ ?_) (MvPolynomial.le_vanishingIdeal_zeroLocus I)
    have hL_mem : ∀ c ∈ S₀, L c * f ∈ I := by
      intro c hc
      let Ic : Ideal (MvPolynomial (Fin n) K) := I.map (subst₀ c).toRingHom
      have hIc_prod : ∀ j : Fin n,
          ∃ S : Finset K, (∏ d ∈ S, (MvPolynomial.X j - MvPolynomial.C d)) ∈ Ic := fun j ↦ by
        obtain ⟨S, hS⟩ := hprod j.succ
        have himg := Ideal.mem_map_of_mem (subst₀ c).toRingHom hS
        change _ ∈ Ic at himg
        exact ⟨S, by simpa [subst₀, map_prod] using himg⟩
      have hIc_eq := vanishingIdeal_zeroLocus_eq_self_fin n Ic hIc_prod
      have hf_Ic : subst₀ c f ∈ Ic := by
        rw [← hIc_eq]
        intro y hy
        rw [← haeval_cons c y f]
        refine hf (Fin.cons c y) fun g hg ↦ ?_
        rw [haeval_cons c y g]
        exact hy (subst₀ c g) (Ideal.mem_map_of_mem (subst₀ c).toRingHom hg)
      have hsurj : Function.Surjective (subst₀ c) :=
        fun q ↦ ⟨MvPolynomial.rename Fin.succ q, hsubst_rename c q⟩
      obtain ⟨h, hhI, hhf⟩ := (Ideal.mem_map_iff_of_surjective (subst₀ c).toRingHom hsurj).mp hf_Ic
      change subst₀ c h = subst₀ c f at hhf
      have hdvd_fh : (MvPolynomial.X 0 - MvPolynomial.C c) ∣ (f - h) := by
        have h1 := hdvd c f
        have h2 := hdvd c h
        rw [hhf] at h2
        have hsub : f - h =
            (f - MvPolynomial.rename Fin.succ (subst₀ c f)) -
              (h - MvPolynomial.rename Fin.succ (subst₀ c f)) := by ring
        rw [hsub]
        exact dvd_sub h1 h2
      obtain ⟨q, hq⟩ := hdvd_fh
      have hmul_fh : L c * (f - h) ∈ I := by
        have hL_eq : L c * (f - h) = q * ((MvPolynomial.X 0 - MvPolynomial.C c) * L c) := by
          rw [hq]; ring
        rw [hL_eq]
        exact I.mul_mem_left q (hLc c hc)
      have hLf : L c * f = L c * (f - h) + L c * h := by ring
      rw [hLf]
      exact I.add_mem hmul_fh (I.mul_mem_left _ hhI)
    have hf_sum : f = ∑ c ∈ S₀, L c * f := by rw [← Finset.sum_mul, hsum_L, one_mul]
    rw [hf_sum]
    exact I.sum_mem hL_mem

end SeidenbergHelpers

namespace Ideal

/-- **Splitting-product Nullstellensatz**: if an ideal `I` of `MvPolynomial σ K` (`Finite σ`)
contains a finite squarefree split univariate polynomial `∏ c ∈ S, (X i - C c)` in each variable
`i : σ`, then `vanishingIdeal K (zeroLocus K I) = I`. -/
theorem vanishingIdeal_zeroLocus_eq_self_of_forall_prod_X_sub_C_mem
    {K σ : Type*} [Field K] [Finite σ] (I : Ideal (MvPolynomial σ K))
    (h : ∀ i : σ, ∃ S : Finset K, (∏ c ∈ S, (MvPolynomial.X i - MvPolynomial.C c)) ∈ I) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = I := by
  classical
  let := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  let Φ : MvPolynomial σ K ≃ₐ[K] MvPolynomial (Fin (Fintype.card σ)) K :=
    MvPolynomial.renameEquiv K e
  refine vanishingIdeal_zeroLocus_eq_of_algEquiv Φ ?_
  refine vanishingIdeal_zeroLocus_eq_self_fin (Fintype.card σ) (I.map Φ.toRingHom) fun j ↦ ?_
  obtain ⟨S, hS⟩ := h (e.symm j)
  exact ⟨S, by simpa [Φ, map_prod] using Ideal.mem_map_of_mem Φ.toRingHom hS⟩

/-- Any ideal of `MvPolynomial σ K` (`Finite σ`) containing a squarefree split univariate
polynomial `∏ c ∈ S, (X i - C c)` in each variable `i : σ` is radical. -/
theorem isRadical_of_forall_prod_X_sub_C_mem
    {K σ : Type*} [Field K] [Finite σ] (I : Ideal (MvPolynomial σ K))
    (h : ∀ i : σ, ∃ S : Finset K, (∏ c ∈ S, (MvPolynomial.X i - MvPolynomial.C c)) ∈ I) :
    I.IsRadical := by
  rw [← vanishingIdeal_zeroLocus_eq_self_of_forall_prod_X_sub_C_mem I h]
  exact MvPolynomial.vanishingIdeal_isRadical _

/-- **Seidenberg's lemma**: over a field `k` and finite variable type `σ`, if an ideal `I` of
`MvPolynomial σ k` contains a separable univariate polynomial in each variable `X i`, then `I` is
radical. -/
theorem isRadical_of_forall_exists_separable_mem
    {k σ : Type*} [Field k] [Finite σ] (I : Ideal (MvPolynomial σ k))
    (h : ∀ i : σ, ∃ p : Polynomial k, p.Separable ∧ Polynomial.aeval (MvPolynomial.X i) p ∈ I) :
    I.IsRadical := by
  let L := AlgebraicClosure k
  let ι : MvPolynomial σ k →+* MvPolynomial σ L := MvPolynomial.map (algebraMap k L)
  let J : Ideal (MvPolynomial σ L) := I.map ι
  have hJ : ∀ i : σ, ∃ S : Finset L, (∏ c ∈ S, (MvPolynomial.X i - MvPolynomial.C c)) ∈ J := by
    intro i
    obtain ⟨p, hp_sep, hp_mem⟩ := h i
    have hp_splits : (p.map (algebraMap k L)).Splits := IsAlgClosed.splits _
    obtain ⟨S, hS⟩ := Polynomial.exists_finset_of_splits (algebraMap k L) hp_sep hp_splits
    refine ⟨S, ?_⟩
    have hlc : algebraMap k L p.leadingCoeff ≠ 0 :=
      (map_ne_zero _).mpr (Polynomial.leadingCoeff_ne_zero.mpr hp_sep.ne_zero)
    have hprod : ∏ c ∈ S, (Polynomial.X - Polynomial.C c) =
        Polynomial.C (algebraMap k L p.leadingCoeff)⁻¹ * p.map (algebraMap k L) := by
      rw [hS, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1, one_mul]
    have haeval : (∏ c ∈ S, (MvPolynomial.X i - MvPolynomial.C c)) =
        MvPolynomial.C (algebraMap k L p.leadingCoeff)⁻¹ *
          ι (Polynomial.aeval (MvPolynomial.X i) p) := by
      have hev := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ L)) hprod
      have hmap_eval : Polynomial.aeval (MvPolynomial.X i : MvPolynomial σ L)
          (p.map (algebraMap k L)) = ι (Polynomial.aeval (MvPolynomial.X i) p) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
          Polynomial.hom_eval₂ p (algebraMap k (MvPolynomial σ k)) ι (MvPolynomial.X i)]
        have hcomp : (algebraMap L (MvPolynomial σ L)).comp (algebraMap k L) =
            ι.comp (algebraMap k (MvPolynomial σ k)) := by
          ext x; simp [ι, MvPolynomial.algebraMap_eq]
        have hX : ι (MvPolynomial.X i) = MvPolynomial.X i := by simp [ι]
        rw [hcomp, hX]
      simpa [map_prod, MvPolynomial.algebraMap_eq, hmap_eval] using hev
    rw [haeval]
    exact J.mul_mem_left _ (Ideal.mem_map_of_mem ι hp_mem)
  have hJrad : J.IsRadical := isRadical_of_forall_prod_X_sub_C_mem J hJ
  rw [← comap_map_algebraMap_eq_self (K := L) I]
  exact hJrad.comap ι

end Ideal

namespace MvPolynomial

/-- **Seidenberg Nullstellensatz**: if `I : Ideal (MvPolynomial σ k)` (`Finite σ`) contains a
separable univariate polynomial in each variable `X i`, then `vanishingIdeal k (zeroLocus K I) = I`
for every algebraically closed extension `K / k`. -/
theorem vanishingIdeal_zeroLocus_eq_self_of_forall_exists_separable_mem
    {k K σ : Type*} [Field k] [Field K] [IsAlgClosed K] [Algebra k K] [Finite σ]
    (I : Ideal (MvPolynomial σ k))
    (h : ∀ i : σ, ∃ p : Polynomial k, p.Separable ∧ Polynomial.aeval (X i) p ∈ I) :
    vanishingIdeal k (zeroLocus K I) = I := by
  rw [vanishingIdeal_zeroLocus_eq_radical]
  exact (I.isRadical_of_forall_exists_separable_mem h).radical

/-! ### Dedekind Evaluation Bound and Hillar--Windfeldt Criterion -/

section HillarWindfeldt

/-- Over any field extension `K / k`, the `k`-linear evaluation functionals
`Ideal.Quotient.liftₐ I (aeval x.1) ...` indexed by `x : zeroLocus K I` are `K`-linearly
independent. -/
theorem linearIndependent_eval_zeroLocus {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) :
    LinearIndependent K
      (fun x : zeroLocus K I ↦
        (Ideal.Quotient.liftₐ I (aeval (x : σ → K)) fun p hp ↦ x.property p hp).toLinearMap) := by
  have heq : (fun x : zeroLocus K I ↦
      (Ideal.Quotient.liftₐ I (aeval (x : σ → K)) fun p hp ↦ x.property p hp).toLinearMap) =
      AlgHom.toLinearMap ∘ I.zeroLocusEquivAlgHom (K := K) := by
    ext x q
    rcases Ideal.Quotient.mk_surjective q with ⟨p, rfl⟩
    exact (I.zeroLocusEquivAlgHom_apply_mk x p).symm
  rw [heq]
  exact (linearIndependent_algHom_toLinearMap k (MvPolynomial σ k ⧸ I) K).comp
    (I.zeroLocusEquivAlgHom (K := K)) (I.zeroLocusEquivAlgHom (K := K)).injective

/-- **Dedekind's cardinality bound**: if `Module.Finite k (MvPolynomial σ k ⧸ I)`, then
`Nat.card (zeroLocus K I) ≤ Module.finrank k (MvPolynomial σ k ⧸ I)` for every extension `K / k`. -/
theorem natCard_zeroLocus_le_finrank_quotient {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    Nat.card (zeroLocus K I) ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := by
  rw [Nat.card_congr (I.zeroLocusEquivAlgHom (K := K))]
  exact card_algHom_le_finrank k (MvPolynomial σ k ⧸ I) K

/-- **Hillar--Windfeldt Lemma 2.1 (radicality)**: over any field `K`, if
`Module.Finite K (MvPolynomial σ K ⧸ I)` and a finite subset `S ⊆ zeroLocus K I` satisfies
`Module.finrank K (MvPolynomial σ K ⧸ I) ≤ S.card`, then `I` is radical. -/
theorem isRadical_of_finrank_quotient_le_card {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Module.finrank K (MvPolynomial σ K ⧸ I) ≤ S.card) :
    I.IsRadical := by
  let ev : S → Module.Dual K (MvPolynomial σ K ⧸ I) := fun x ↦
    (Ideal.Quotient.liftₐ I (aeval (x : σ → K)) fun p hp ↦ hS x.property p hp).toLinearMap
  have hev : LinearIndependent K ev := by
    refine (linearIndependent_eval_zeroLocus (k := K) (K := K) I).comp
      (fun x : S ↦ (⟨x.val, hS x.property⟩ : zeroLocus K I)) ?_
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : zeroLocus K I ↦ z.val) hxy)
  have hdual_fin : Module.finrank K (Module.Dual K (MvPolynomial σ K ⧸ I)) =
      Module.finrank K (MvPolynomial σ K ⧸ I) := Subspace.dual_finrank_eq
  have hcard_le : Fintype.card S ≤ Module.finrank K (Module.Dual K (MvPolynomial σ K ⧸ I)) :=
    hev.fintype_card_le_finrank
  have hcard_eq : Fintype.card S = Module.finrank K (Module.Dual K (MvPolynomial σ K ⧸ I)) := by
    rw [Fintype.card_coe] at hcard_le ⊢
    rw [hdual_fin]
    exact le_antisymm (by rwa [← hdual_fin]) hle
  have hspan : Submodule.span K (Set.range ev) = ⊤ :=
    hev.span_eq_top_of_card_eq_finrank' hcard_eq
  intro f ⟨n, hn⟩
  have hmk_ev : ∀ x : S, ev x (Ideal.Quotient.mk I f) = 0 := fun x ↦ by
    change aeval (x : σ → K) f = 0
    have hfn : aeval (x : σ → K) (f ^ n) = 0 := hS x.property _ hn
    rw [map_pow] at hfn
    exact eq_zero_of_pow_eq_zero hfn
  have hmk_dual : ∀ φ : Module.Dual K (MvPolynomial σ K ⧸ I),
      φ (Ideal.Quotient.mk I f) = 0 := fun φ ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
      (fun _ _ _ hψ ↦ by simp [hψ]) (hspan ▸ Submodule.mem_top : φ ∈ _)
    rintro _ ⟨x, rfl⟩
    exact hmk_ev x
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((Module.forall_dual_apply_eq_zero_iff K (Ideal.Quotient.mk I f)).mp hmk_dual)

/-- **Hillar--Windfeldt Lemma 2.1 (zero-locus equality)**: under the hypotheses of
`MvPolynomial.isRadical_of_finrank_quotient_le_card`, `zeroLocus K I = (S : Set (σ → K))`. -/
theorem zeroLocus_eq_of_finrank_quotient_le_card {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Module.finrank K (MvPolynomial σ K ⧸ I) ≤ S.card) :
    zeroLocus K I = (S : Set (σ → K)) := by
  have hfin := I.finite_zeroLocus K
  have hcard := (natCard_zeroLocus_le_finrank_quotient (K := K) I).trans hle
  let T : Finset (σ → K) := hfin.toFinset
  have hTcard : T.card ≤ S.card := by
    rw [← Set.ncard_coe_finset T]; dsimp only [T]; rwa [hfin.coe_toFinset, ← Nat.card_coe_set_eq]
  have hTeq : S = T := Finset.eq_of_subset_of_card_le (fun _ hx ↦ hfin.mem_toFinset.mpr (hS hx))
    hTcard
  ext x
  rw [← hfin.mem_toFinset]
  change x ∈ T ↔ x ∈ S
  rw [← hTeq]

/-- **Hillar--Windfeldt Lemma 2.1 (dimension-cardinality equality)**: under the hypotheses of
`MvPolynomial.isRadical_of_finrank_quotient_le_card`,
`Nat.card (zeroLocus K I) = Module.finrank K (MvPolynomial σ K ⧸ I)`. -/
theorem natCard_zeroLocus_eq_finrank_of_finrank_quotient_le_card {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) [Module.Finite K (MvPolynomial σ K ⧸ I)]
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Module.finrank K (MvPolynomial σ K ⧸ I) ≤ S.card) :
    Nat.card (zeroLocus K I) = Module.finrank K (MvPolynomial σ K ⧸ I) := by
  refine le_antisymm (natCard_zeroLocus_le_finrank_quotient (K := K) I) ?_
  rw [zeroLocus_eq_of_finrank_quotient_le_card I hS hle, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  exact hle

end HillarWindfeldt

end MvPolynomial

/-! ### Gröbner / Standard-Monomial Corollaries -/

namespace MonomialOrder

open MvPolynomial

/-- If `G` is a Gröbner basis of `I` whose nonzero elements have unit leading coefficients and
`m.standardMonomials I` is finite, then `MvPolynomial σ R ⧸ I` is a finite `R`-module. -/
theorem IsGroebnerBasis.finite_quotient {σ R : Type*} [CommRing R] {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hfin : (m.standardMonomials I).Finite) :
    Module.Finite R (MvPolynomial σ R ⧸ I) := by
  have : Finite (m.standardMonomials I) := hfin
  exact Module.Finite.of_basis (h.basisQuotient hG)

/-- If `G` is a Gröbner basis of `I` whose nonzero elements have unit leading coefficients over a
commutative ring satisfying `StrongRankCondition R`, then `Module.finrank R (MvPolynomial σ R ⧸ I)`
equals `Nat.card (m.standardMonomials I)`. -/
theorem IsGroebnerBasis.finrank_quotient_eq_natCard_standardMonomials
    {σ R : Type*} [CommRing R] [StrongRankCondition R] {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    Module.finrank R (MvPolynomial σ R ⧸ I) = Nat.card (m.standardMonomials I) :=
  Module.finrank_eq_nat_card_basis (h.basisQuotient hG)

end MonomialOrder

namespace MvPolynomial

section GroebnerCorollaries

/-- Over a field `K`, if `m.standardMonomials I` is finite for some monomial order `m`, then
`MvPolynomial σ K ⧸ I` is finite-dimensional over `K`. -/
theorem finite_quotient_of_finite_standardMonomials {K σ : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (hfin : (m.standardMonomials I).Finite) :
    Module.Finite K (MvPolynomial σ K ⧸ I) :=
  (m.isGroebnerBasis_self I).finite_quotient (fun _ _ ↦ m.isUnit_leadingCoeff.mpr) hfin

/-- Over a field `K`, `Module.finrank K (MvPolynomial σ K ⧸ I)` equals
`Nat.card (m.standardMonomials I)` for any monomial order `m`. -/
theorem finrank_quotient_eq_natCard_standardMonomials {K σ : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K)) :
    Module.finrank K (MvPolynomial σ K ⧸ I) = Nat.card (m.standardMonomials I) :=
  (m.isGroebnerBasis_self I).finrank_quotient_eq_natCard_standardMonomials
    (fun _ _ ↦ m.isUnit_leadingCoeff.mpr)

/-- **Gröbner / standard-monomial Hillar--Windfeldt radicality criterion**: over a field `K`, if
`(m.standardMonomials I).Finite` and a finite subset `S ⊆ zeroLocus K I` satisfies
`Nat.card (m.standardMonomials I) ≤ S.card`, then `I` is radical. -/
theorem isRadical_of_natCard_standardMonomials_le_card {K σ : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (hfin : (m.standardMonomials I).Finite)
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Nat.card (m.standardMonomials I) ≤ S.card) :
    I.IsRadical := by
  have := finite_quotient_of_finite_standardMonomials m I hfin
  rw [← finrank_quotient_eq_natCard_standardMonomials m I] at hle
  exact isRadical_of_finrank_quotient_le_card I hS hle

/-- Under the hypotheses of `MvPolynomial.isRadical_of_natCard_standardMonomials_le_card`,
`zeroLocus K I = (S : Set (σ → K))`. -/
theorem zeroLocus_eq_of_natCard_standardMonomials_le_card {K σ : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (hfin : (m.standardMonomials I).Finite)
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Nat.card (m.standardMonomials I) ≤ S.card) :
    zeroLocus K I = (S : Set (σ → K)) := by
  have := finite_quotient_of_finite_standardMonomials m I hfin
  rw [← finrank_quotient_eq_natCard_standardMonomials m I] at hle
  exact zeroLocus_eq_of_finrank_quotient_le_card I hS hle

/-- Under the hypotheses of `MvPolynomial.isRadical_of_natCard_standardMonomials_le_card`,
`Nat.card (zeroLocus K I) = Nat.card (m.standardMonomials I)`. -/
theorem natCard_zeroLocus_eq_natCard_standardMonomials_of_le_card {K σ : Type*} [Field K]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ K))
    (hfin : (m.standardMonomials I).Finite)
    {S : Finset (σ → K)} (hS : (S : Set (σ → K)) ⊆ zeroLocus K I)
    (hle : Nat.card (m.standardMonomials I) ≤ S.card) :
    Nat.card (zeroLocus K I) = Nat.card (m.standardMonomials I) := by
  have := finite_quotient_of_finite_standardMonomials m I hfin
  rw [← finrank_quotient_eq_natCard_standardMonomials m I] at hle ⊢
  exact natCard_zeroLocus_eq_finrank_of_finrank_quotient_le_card I hS hle

end GroebnerCorollaries

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive Seidenberg witness in `MvPolynomial (Fin 2) ℚ`: the ideal generated by `X 0 ^ 2 + 1`
and `X 1 ^ 2 - 2` contains separable univariate polynomials in each variable and is therefore
radical. -/
theorem isRadical_fin2_separable_witness :
    (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + 1, X 1 ^ 2 - C 2}).IsRadical := by
  refine Ideal.isRadical_of_forall_exists_separable_mem _ fun i ↦ ?_
  fin_cases i
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C (-1 : ℚ),
      Polynomial.separable_X_pow_sub_C (-1 : ℚ) (by norm_num) (by norm_num), ?_⟩
    simpa [sub_eq_add_neg] using Ideal.subset_span (Set.mem_insert _ _)
  · refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
      Polynomial.separable_X_pow_sub_C (2 : ℚ) (by norm_num) (by norm_num), ?_⟩
    simpa using Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Over `AlgebraicClosure ℚ`, the vanishing ideal of the zero locus of `⟨X 0 ^ 2 + 1, X 1 ^ 2 - 2⟩`
in `MvPolynomial (Fin 2) ℚ` recovers the ideal itself. -/
theorem vanishingIdeal_zeroLocus_fin2_separable_witness :
    vanishingIdeal ℚ (zeroLocus (AlgebraicClosure ℚ)
      (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + 1, X 1 ^ 2 - C 2})) =
      Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 + 1, X 1 ^ 2 - C 2} := by
  rw [vanishingIdeal_zeroLocus_eq_radical, isRadical_fin2_separable_witness.radical]

private lemma smul_quotient_mk_eq {σ : Type*} (I : Ideal (MvPolynomial σ ℚ)) (r : ℚ)
    (p : MvPolynomial σ ℚ) :
    r • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (C r * p) := by
  rw [← Ideal.Quotient.mkₐ_eq_mk ℚ I, ← map_smul, smul_eq_C_mul]

private lemma fin_finite_and_finrank_le_two {σ : Type*} (I : Ideal (MvPolynomial σ ℚ)) (i₀ : σ)
    (hsq : ∃ a b : ℚ, Ideal.Quotient.mk I (X i₀ ^ 2) =
      a • Ideal.Quotient.mk I 1 + b • Ideal.Quotient.mk I (X i₀))
    (hvar : ∀ i : σ, i = i₀ ∨
      ∃ a : ℚ, Ideal.Quotient.mk I (X i) = a • Ideal.Quotient.mk I 1) :
    Module.Finite ℚ (MvPolynomial σ ℚ ⧸ I) ∧
      Module.finrank ℚ (MvPolynomial σ ℚ ⧸ I) ≤ 2 := by
  classical
  let v : Fin 2 → MvPolynomial σ ℚ ⧸ I := ![Ideal.Quotient.mk I 1, Ideal.Quotient.mk I (X i₀)]
  have hmem0 : v 0 ∈ Submodule.span ℚ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
  have hmem1 : v 1 ∈ Submodule.span ℚ (Set.range v) := Submodule.subset_span ⟨1, rfl⟩
  have hmulX0 : ∀ y ∈ Submodule.span ℚ (Set.range v),
      Ideal.Quotient.mk I (X i₀) * y ∈ Submodule.span ℚ (Set.range v) := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      fin_cases j
      · simpa [v] using hmem1
      · obtain ⟨a, b, h⟩ := hsq
        have hsq' : Ideal.Quotient.mk I (X i₀) * v 1 = a • v 0 + b • v 1 := by
          change Ideal.Quotient.mk I (X i₀) * Ideal.Quotient.mk I (X i₀) = _
          rwa [← map_mul, ← sq]
        change Ideal.Quotient.mk I (X i₀) * v 1 ∈ Submodule.span ℚ (Set.range v)
        rw [hsq']
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [mul_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  have hspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [Submodule.eq_top_iff']
    rintro ⟨p⟩
    change Ideal.Quotient.mk I p ∈ Submodule.span ℚ (Set.range v)
    induction p using MvPolynomial.induction_on with
    | C a =>
      have hC : Ideal.Quotient.mk I (C a) = a • v 0 := by
        change Ideal.Quotient.mk I (C a) = a • Ideal.Quotient.mk I 1
        rw [smul_quotient_mk_eq, mul_one]
      rw [hC]
      exact Submodule.smul_mem _ _ hmem0
    | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul, mul_comm]
      rcases hvar i with rfl | ⟨a, ha⟩
      · exact hmulX0 _ hp
      · rw [ha, smul_mul_assoc, map_one, one_mul]
        exact Submodule.smul_mem _ _ hp
  have hfin : Module.Finite ℚ (MvPolynomial σ ℚ ⧸ I) :=
    Module.finite_def.mpr ⟨Finset.univ.image v, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hspan⟩
  refine ⟨hfin, ?_⟩
  simpa using finrank_le_of_span_eq_top (R := ℚ) (M := MvPolynomial σ ℚ ⧸ I) hspan

private lemma fin2_hillarWindfeldt_quotient_finite_and_finrank_le :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {X 0 ^ 2 - 1, X 1 - X 0 ^ 2}
    Module.Finite ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) ∧
      Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I) ≤
        ({![1, 1], ![(-1 : ℚ), 1]} : Finset (Fin 2 → ℚ)).card := by
  intro I
  have hX0sq : Ideal.Quotient.mk I (X 0 ^ 2) = Ideal.Quotient.mk I 1 := by
    rw [Ideal.Quotient.eq]; exact Ideal.subset_span (Set.mem_insert _ _)
  have hX1 : Ideal.Quotient.mk I (X 1) = Ideal.Quotient.mk I 1 := by
    have h1 : Ideal.Quotient.mk I (X 1) = Ideal.Quotient.mk I (X 0 ^ 2) := by
      rw [Ideal.Quotient.eq]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact h1.trans hX0sq
  obtain ⟨hfin, hle⟩ := fin_finite_and_finrank_le_two I 0 ⟨1, 0, by simp [hX0sq]⟩ fun i ↦ by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by simp [hX1]⟩
  have hcard : ({![1, 1], ![(-1 : ℚ), 1]} : Finset (Fin 2 → ℚ)).card = 2 := by
    rw [Finset.card_pair]; intro h; have h0 := congrFun h 0; norm_num at h0
  exact ⟨hfin, hle.trans_eq hcard.symm⟩

private lemma fin2_hillarWindfeldt_subset :
    (({![1, 1], ![(-1 : ℚ), 1]} : Finset (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) ⊆
      zeroLocus ℚ (Ideal.span
        {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 - 1, X 1 - X 0 ^ 2}) := by
  intro x hx
  rw [zeroLocus_span]
  intro p hp
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hp
  rcases hx with rfl | rfl <;> rcases hp with rfl | rfl <;> simp

/-- Positive Hillar--Windfeldt witness over `ℚ`: `I := Ideal.span {X 0 ^ 2 - 1, X 1 - X 0 ^ 2}`
in `MvPolynomial (Fin 2) ℚ` satisfies `finrank ℚ (ℚ[x]/I) ≤ 2` and vanishes on the 2-point set
`{![1, 1], ![-1, 1]}`, so `I` is radical. -/
theorem isRadical_fin2_hillarWindfeldt_witness :
    (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 - 1, X 1 - X 0 ^ 2}).IsRadical := by
  obtain ⟨_, hle⟩ := fin2_hillarWindfeldt_quotient_finite_and_finrank_le
  exact isRadical_of_finrank_quotient_le_card _ fin2_hillarWindfeldt_subset hle

/-- The `ℚ`-zero locus of `Ideal.span {X 0 ^ 2 - 1, X 1 - X 0 ^ 2}` in `MvPolynomial (Fin 2) ℚ`
equals `{![1, 1], ![-1, 1]}`. -/
theorem zeroLocus_fin2_hillarWindfeldt_witness :
    zeroLocus ℚ (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 - 1, X 1 - X 0 ^ 2}) =
      ({![1, 1], ![(-1 : ℚ), 1]} : Set (Fin 2 → ℚ)) := by
  obtain ⟨_, hle⟩ := fin2_hillarWindfeldt_quotient_finite_and_finrank_le
  simpa using zeroLocus_eq_of_finrank_quotient_le_card _ fin2_hillarWindfeldt_subset hle

/-- The cardinality of `zeroLocus ℚ (Ideal.span {X 0 ^ 2 - 1, X 1 - X 0 ^ 2})` equals
`Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸ I)`. -/
theorem natCard_zeroLocus_fin2_hillarWindfeldt_witness :
    Nat.card (zeroLocus ℚ
      (Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 - 1, X 1 - X 0 ^ 2})) =
      Module.finrank ℚ (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2 - 1, X 1 - X 0 ^ 2}) := by
  obtain ⟨_, hle⟩ := fin2_hillarWindfeldt_quotient_finite_and_finrank_le
  exact natCard_zeroLocus_eq_finrank_of_finrank_quotient_le_card _ fin2_hillarWindfeldt_subset hle

/-- Sharpness witness showing separability is necessary in Seidenberg's lemma: in
`MvPolynomial (Fin 1) ℚ`, `Ideal.span {X 0 ^ 2}` is not radical. -/
theorem not_isRadical_span_X_zero_sq_rat :
    ¬ (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}).IsRadical := by
  intro hrad
  exact X_zero_notMem_span_X_zero_sq_rat
    (hrad ⟨2, Ideal.mem_span_singleton_self _⟩)

/-- Sharpness witness showing strict inequality in Dedekind's bound for non-radical ideals:
for `I := Ideal.span {X 0 ^ 2}` in `MvPolynomial (Fin 1) ℚ`,
`Nat.card (zeroLocus ℚ I) < Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸ I)`. -/
theorem natCard_zeroLocus_lt_finrank_span_X_zero_sq_rat :
    Nat.card (zeroLocus ℚ (Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2})) <
      Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸
        Ideal.span {(X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ^ 2}) := by
  let I : Ideal (MvPolynomial (Fin 1) ℚ) := Ideal.span {X 0 ^ 2}
  have hZ : zeroLocus ℚ I = {(0 : Fin 1 → ℚ)} := by
    ext x
    rw [zeroLocus_span, Set.mem_ofPred_eq, Set.mem_singleton_iff, funext_iff]
    simp only [Fin.forall_fin_one, Set.mem_singleton_iff, forall_eq, map_pow, aeval_X,
      pow_eq_zero_iff (by norm_num : 2 ≠ 0), Pi.zero_apply]
  have hcard : Nat.card (zeroLocus ℚ I) = 1 := by rw [hZ, Nat.card_unique]
  let b : Fin 2 → MvPolynomial (Fin 1) ℚ ⧸ I :=
    ![Ideal.Quotient.mk I 1, Ideal.Quotient.mk I (X 0)]
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : Ideal.Quotient.mk I (C (c 0) + C (c 1) * X 0) = 0 := by
      rw [Fin.sum_univ_two] at hc
      change c 0 • Ideal.Quotient.mk I 1 + c 1 • Ideal.Quotient.mk I (X 0) = 0 at hc
      rw [smul_quotient_mk_eq, smul_quotient_mk_eq, mul_one, ← map_add] at hc
      exact hc
    rw [Ideal.Quotient.eq_zero_iff_mem] at hc'
    have hmem0 : c 0 = 0 := by
      have h0 : eval (0 : Fin 1 → ℚ) (C (c 0) + C (c 1) * X 0) = 0 := by
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hc'
        simpa using congrArg (eval (0 : Fin 1 → ℚ)) hq
      simpa using h0
    have hc1 : C (c 1) * X 0 ∈ I := by simpa [hmem0] using hc'
    have hmem1 : c 1 = 0 := by
      by_contra h1
      have hX0 : (X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈ I := by
        have hmul := I.mul_mem_left (C (c 1)⁻¹) hc1
        rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h1, map_one, one_mul] at hmul
      exact X_zero_notMem_span_X_zero_sq_rat hX0
    intro i; fin_cases i <;> assumption
  have hX0sq : Ideal.Quotient.mk I (X 0 ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have := (fin_finite_and_finrank_le_two I 0 ⟨0, 0, by simp [hX0sq]⟩
    fun i ↦ Or.inl (Fin.eq_zero i)).1
  have hle : 2 ≤ Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸ I) := by
    simpa using hli.fintype_card_le_finrank
  change Nat.card (zeroLocus ℚ I) < Module.finrank ℚ (MvPolynomial (Fin 1) ℚ ⧸ I)
  rw [hcard]; omega

end Witnesses

end MvPolynomial
