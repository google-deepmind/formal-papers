/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayCascade
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayBound.Compression
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Macaulay's Hilbert Function Bound for Homogeneous Ideals

On projective space $\mathbb{P}^n_K = \mathrm{Proj}\,K[X_0, \dots, X_n]$ over a field $K$, this
module establishes Macaulay's bound on the Hilbert function of a homogeneous ideal
$I \subseteq K[X_0, \dots, X_n]$ together with its lex-segment sharpness and strict-inequality
witnesses:

1. **Hilbert function and homogeneous quotient pieces**:
   `MvPolynomial.hilbertFun K n I m` as the $K$-dimension of the degree-$m$ homogeneous quotient
   $K[X_0, \dots, X_n]_m / I_m$, and the canonical $K$-linear equivalence
   `MvPolynomial.homogeneousQuotientLinearEquiv` onto the descended graded piece
   `TauCeti.GradedAlgebra.quotientPiece` inside $K[X_0, \dots, X_n] / I$.
2. **Initial-exponent reduction and Macaulay's theorem**:
   equality of `hilbertFun K n I m` with the cardinality of degree-$m$ exponents outside the
   lexicographic leading exponents of $I_m$, Macaulay's inequality
   $H(K[X_0, \dots, X_n] / I, d + 1) \le H(K[X_0, \dots, X_n] / I, d)^{\langle d \rangle}$
   (`MvPolynomial.hilbertFun_add_one_le_macaulayUpper`), sharpness on lex-segment monomial ideals
   (`MvPolynomial.exists_monomial_ideal_hilbertFun_eq_macaulayUpper`), and strict-inequality
   witnesses (`MvPolynomial.exists_homogeneous_ideal_hilbertFun_lt_macaulayUpper`).

## Main declarations

* `MvPolynomial.hilbertFun`, `MvPolynomial.hilbertFun_bot`, `MvPolynomial.hilbertFun_top`
* `MvPolynomial.homogeneousQuotientLinearEquiv`, `MvPolynomial.homogeneousQuotientLinearEquiv_mk`
* `MvPolynomial.hilbertFun_add_one_le_macaulayUpper`
* `MvPolynomial.exists_monomial_ideal_hilbertFun_eq_macaulayUpper`
* `MvPolynomial.exists_homogeneous_ideal_hilbertFun_lt_macaulayUpper`
-/

@[expose] public section

namespace MvPolynomial

open Finset
open scoped MonomialOrder

/-! ### Hilbert function and homogeneous quotient pieces -/

/-- The **Hilbert function** $H(K[X_0, \dots, X_n] / I, m)$ of an ideal `I` in degree `m`. -/
noncomputable def hilbertFun (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) : ℕ :=
  Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K m ⧸
    (I.restrictScalars K).comap (homogeneousSubmodule (Fin (n + 1)) K m).subtype)

/-- Canonical `K`-linear isomorphism between `K[X_0, ..., X_n]_m ⧸ I_m` and the descended degree-`m`
piece `TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m` inside
`K[X_0, ..., X_n] ⧸ I`. -/
noncomputable def homogeneousQuotientLinearEquiv (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) :
    (homogeneousSubmodule (Fin (n + 1)) K m ⧸
        (I.restrictScalars K).comap (homogeneousSubmodule (Fin (n + 1)) K m).subtype) ≃ₗ[K]
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m := by
  let f : homogeneousSubmodule (Fin (n + 1)) K m →ₗ[K] MvPolynomial (Fin (n + 1)) K ⧸ I :=
    (Ideal.Quotient.mkₐ K I).toLinearMap.comp (homogeneousSubmodule (Fin (n + 1)) K m).subtype
  have hker : LinearMap.ker f =
      (I.restrictScalars K).comap (homogeneousSubmodule (Fin (n + 1)) K m).subtype := by
    ext ⟨x, _⟩
    simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.mem_comap,
      Submodule.restrictScalars_mem]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hrange : LinearMap.range f =
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin (n + 1)) K) I m := by
    rw [TauCeti.GradedAlgebra.quotientPiece_def]; ext y; simp [f]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))

/-- Evaluation of `homogeneousQuotientLinearEquiv` on a quotient class. -/
@[simp, grind =]
theorem homogeneousQuotientLinearEquiv_mk (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ)
    (x : homogeneousSubmodule (Fin (n + 1)) K m) :
    (homogeneousQuotientLinearEquiv K n I m (Submodule.Quotient.mk x) :
        MvPolynomial (Fin (n + 1)) K ⧸ I) = Ideal.Quotient.mk I x.val := rfl

private lemma degree_eq_sum_univ {N : ℕ} (e : Fin N →₀ ℕ) :
    e.degree = ∑ i : Fin N, e i := by
  rw [Finsupp.degree_apply]
  exact sum_subset (subset_univ _) fun _ _ hi ↦ by simpa using hi

private lemma tsub_add_single_of_le {N : ℕ} {e : Fin N →₀ ℕ} {j : Fin N} (hj : 1 ≤ e j) :
    e - Finsupp.single j 1 + Finsupp.single j 1 = e := by
  ext i; simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  split_ifs with h <;> subst_vars <;> omega

private noncomputable def standardExpFinset (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) : Finset (Fin (n + 1) →₀ ℕ) := by
  classical
  exact {e ∈ monomialExpFinset n m |
    ¬ ∃ f ∈ I, f.IsHomogeneous m ∧ f ≠ 0 ∧ MonomialOrder.lex.degree f = e}

private lemma hilbertFun_eq_card_standardExpFinset (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (m : ℕ) :
    hilbertFun K n I m = #(standardExpFinset K n I m) := by
  classical
  let A := homogeneousSubmodule (Fin (n + 1)) K m
  let J := (I.restrictScalars K).comap A.subtype
  set U := standardExpFinset K n I m
  have hU_sub : U ⊆ monomialExpFinset n m := filter_subset _ _
  let v (e : U) : A ⧸ J :=
    J.mkQ ⟨monomial e.val 1, isHomogeneous_monomial 1 (mem_monomialExpFinset.mp
        (hU_sub e.property))⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra! hne
    obtain ⟨e₀, he₀⟩ := hne
    let g : MvPolynomial (Fin (n + 1)) K := ∑ e : U, monomial e.val (c e)
    have hg_hom : g.IsHomogeneous m :=
      IsHomogeneous.sum _ _ _ fun e _ ↦
        isHomogeneous_monomial _ (mem_monomialExpFinset.mp (hU_sub e.property))
    have hg_mem : g ∈ I := by
      have hsub : ∑ e : U, c e • v e = J.mkQ ⟨g, hg_hom⟩ := by
        simp only [v, ← LinearMap.map_smul, ← map_sum]; congr 1; ext1; simp [g, smul_monomial]
      rw [hc, Submodule.mkQ_apply] at hsub; exact (Submodule.Quotient.mk_eq_zero J).mp hsub.symm
    have hg_coeff : ∀ e : Fin (n + 1) →₀ ℕ,
        g.coeff e = if h : e ∈ U then c ⟨e, h⟩ else 0 := fun e ↦ by
      simp only [g, coeff_sum, coeff_monomial]
      split_ifs with heU
      · rw [sum_eq_single (⟨e, heU⟩ : U)]
        · simp
        · intro x _ hxe; simp [show e ≠ x.val from fun h ↦ hxe (Subtype.ext h.symm)]
        · intro h; exact (h (mem_univ _)).elim
      · exact sum_eq_zero fun x _ ↦ by
          simp [show e ≠ x.val from fun h ↦ heU (h.symm ▸ x.property)]
    have hg0 : g ≠ 0 := fun h0 ↦ he₀ (by
      have := congrArg (fun p : MvPolynomial (Fin (n + 1)) K ↦ p.coeff e₀.val) h0
      rw [hg_coeff e₀.val] at this; simpa [e₀.property] using this)
    have hd_supp := MonomialOrder.lex.degree_mem_support hg0
    rw [mem_support_iff, hg_coeff] at hd_supp
    by_cases hdU : MonomialOrder.lex.degree g ∈ U
    · exact (mem_filter.mp hdU).2 ⟨g, hg_mem, hg_hom, hg0, rfl⟩
    · simp [hdU] at hd_supp
  have hspan : ⊤ ≤ Submodule.span K (Set.range v) := by
    rintro z -
    obtain ⟨⟨g, hg_hom⟩, rfl⟩ := Submodule.Quotient.mk_surjective J z
    let rk (h : MvPolynomial (Fin (n + 1)) K) : ℕ :=
      if h = 0 then 0
      else #{e ∈ monomialExpFinset n m | e ≼[MonomialOrder.lex] MonomialOrder.lex.degree h}
    have hrk_step : ∀ {g' : MvPolynomial (Fin (n + 1)) K} {d : Fin (n + 1) →₀ ℕ} {N : ℕ},
        d ∈ monomialExpFinset n m →
        #{e ∈ monomialExpFinset n m | e ≼[MonomialOrder.lex] d} ≤ N + 1 →
        g'.coeff d = 0 → (∀ e ∈ g'.support, e ≼[MonomialOrder.lex] d) → rk g' ≤ N := by
      intro g' d N hd_mem hle hcg' hsupp
      by_cases hg'0 : g' = 0
      · simp [rk, hg'0]
      · have hd'_lt : MonomialOrder.lex.degree g' ≺[MonomialOrder.lex] d :=
          lt_of_le_of_ne (MonomialOrder.degree_le_iff.mpr hsupp) fun heq ↦
            MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hg'0
              (MonomialOrder.lex.toSyn.injective heq ▸ hcg')
        have hlt_card : #{e ∈ monomialExpFinset n m |
            e ≼[MonomialOrder.lex] MonomialOrder.lex.degree g'} <
            #{e ∈ monomialExpFinset n m | e ≼[MonomialOrder.lex] d} :=
          card_lt_card (ssubset_iff_of_subset
            (fun e he ↦ by rw [mem_filter] at he ⊢; exact ⟨he.1, he.2.trans hd'_lt.le⟩)
            |>.mpr ⟨d, mem_filter.mpr ⟨hd_mem, le_rfl⟩,
              fun h ↦ hd'_lt.not_ge (mem_filter.mp h).2⟩)
        have hrk'_eq : rk g' = #{e ∈ monomialExpFinset n m |
            e ≼[MonomialOrder.lex] MonomialOrder.lex.degree g'} := by simp [rk, hg'0]
        omega
    suffices ∀ N, ∀ g : MvPolynomial (Fin (n + 1)) K, (hg : g.IsHomogeneous m) → rk g ≤ N →
        (Submodule.Quotient.mk ⟨g, hg⟩ : A ⧸ J) ∈ Submodule.span K (Set.range v) from
      this (rk g) g hg_hom le_rfl
    intro N; induction N with
    | zero =>
      intro g hg hrk; by_cases hg0 : g = 0
      · subst hg0; change J.mkQ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
      · have hmem : MonomialOrder.lex.degree g ∈ monomialExpFinset n m := by
          rw [mem_monomialExpFinset, Finsupp.degree_eq_weight_one]
          exact hg (mem_support_iff.mp (MonomialOrder.lex.degree_mem_support hg0))
        have hpos : 0 < rk g := by
          simp only [rk, hg0, ↓reduceIte, card_pos]; exact ⟨_, mem_filter.mpr ⟨hmem, le_rfl⟩⟩
        omega
    | succ N ih =>
      intro g hg hrk
      by_cases hg0 : g = 0
      · subst hg0; change J.mkQ 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _
      set d := MonomialOrder.lex.degree g
      have hd_mem : d ∈ monomialExpFinset n m := by
        rw [mem_monomialExpFinset, Finsupp.degree_eq_weight_one]
        exact hg (mem_support_iff.mp (MonomialOrder.lex.degree_mem_support hg0))
      have hrk_eq : rk g = #{e ∈ monomialExpFinset n m | e ≼[MonomialOrder.lex] d} := by
        simp [rk, hg0, d]
      by_cases hI : ∃ f ∈ I, f.IsHomogeneous m ∧ f ≠ 0 ∧ MonomialOrder.lex.degree f = d
      · obtain ⟨f, hfI, hfm, hf0, hfd⟩ := hI
        let a := g.coeff d / f.coeff d
        let g' := g - C a * f
        have hg'm : g'.IsHomogeneous m := hg.sub (hfm.C_mul a)
        have hcf : f.coeff d ≠ 0 := hfd ▸ MonomialOrder.lex.coeff_degree_ne_zero_iff.mpr hf0
        have hcg' : g'.coeff d = 0 := by simp [g', a, coeff_C_mul, div_mul_cancel₀ _ hcf]
        have hrk' : rk g' ≤ N := hrk_step hd_mem (hrk_eq ▸ hrk) hcg' fun e he ↦ by
          rw [mem_support_iff] at he
          by_cases hfe : f.coeff e = 0
          · exact MonomialOrder.lex.le_degree
              (mem_support_iff.mpr (by simpa [g', coeff_C_mul, hfe] using he))
          · exact hfd ▸ MonomialOrder.lex.le_degree (mem_support_iff.mpr hfe)
        have hq_eq :
            (Submodule.Quotient.mk ⟨g, hg⟩ : A ⧸ J) = Submodule.Quotient.mk ⟨g', hg'm⟩ := by
          rw [Submodule.Quotient.eq]; change g - g' ∈ I
          have : g - g' = C a * f := by simp [g']
          rw [this]; exact I.mul_mem_left _ hfI
        rw [hq_eq]; exact ih g' hg'm hrk'
      · have hdU : d ∈ U := mem_filter.mpr ⟨hd_mem, hI⟩
        let g' := g - monomial d (g.coeff d)
        have hmon_m : (monomial d (g.coeff d)).IsHomogeneous m :=
          isHomogeneous_monomial _ (mem_monomialExpFinset.mp hd_mem)
        have hg'm : g'.IsHomogeneous m := hg.sub hmon_m
        have hcg' : g'.coeff d = 0 := by simp [g']
        have hrk' : rk g' ≤ N := hrk_step hd_mem (hrk_eq ▸ hrk) hcg' fun e he ↦ by
          rw [mem_support_iff] at he
          by_cases hed : e = d
          · exact False.elim (he (hed ▸ hcg'))
          · exact MonomialOrder.lex.le_degree
              (mem_support_iff.mpr (by simpa [g', coeff_monomial, hed] using he))
        have hsplit : (⟨g, hg⟩ : A) = ⟨g', hg'm⟩ +
            g.coeff d • ⟨monomial d 1,
              isHomogeneous_monomial 1 (mem_monomialExpFinset.mp hd_mem)⟩ := by
          ext1; simp [g', smul_monomial]
        rw [hsplit, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
        exact Submodule.add_mem _ (ih g' hg'm hrk')
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, hdU⟩, rfl⟩))
  let b := Module.Basis.mk hli hspan
  rw [hilbertFun, Module.finrank_eq_card_basis b, Fintype.card_coe]

/-- The Hilbert function of the zero ideal is `(n + m).choose m`. -/
@[simp, grind =]
theorem hilbertFun_bot (K : Type*) [Field K] (n m : ℕ) :
    hilbertFun K n ⊥ m = (n + m).choose m := by
  rw [hilbertFun_eq_card_standardExpFinset,
    show standardExpFinset K n ⊥ m = monomialExpFinset n m by ext; simp [standardExpFinset],
    card_monomialExpFinset]

/-- The Hilbert function of the unit ideal is `0`. -/
@[simp, grind =]
theorem hilbertFun_top (K : Type*) [Field K] (n m : ℕ) : hilbertFun K n ⊤ m = 0 := by
  classical
  rw [hilbertFun_eq_card_standardExpFinset]
  suffices standardExpFinset K n ⊤ m = ∅ by simp [this]
  ext e; simp only [standardExpFinset, mem_filter, notMem_empty, iff_false, not_and, not_not]
  intro heM
  refine ⟨monomial e 1, trivial, isHomogeneous_monomial 1 (mem_monomialExpFinset.mp heM),
    by simp, ?_⟩
  rw [MonomialOrder.degree_monomial]; simp

private lemma mem_span_monomial_support {K σ : Type*} [CommSemiring K] (G : Set (σ →₀ ℕ))
    {f : MvPolynomial σ K} (hf : f ∈ Ideal.span ((fun g ↦ monomial g (1 : K)) '' G)) :
    ∀ e ∈ f.support, ∃ g ∈ G, g ≤ e := by
  classical
  induction hf using Submodule.span_induction with
  | mem _ hx =>
    intro e he; obtain ⟨g, hgG, rfl⟩ := hx
    exact ⟨g, hgG, (by simpa using support_monomial_subset he : e = g).ge⟩
  | zero => simp
  | add _ _ _ _ ihx ihy =>
    exact fun e he ↦ (mem_union.mp (support_add he)).elim (ihx e) (ihy e)
  | smul a x _ ihx =>
    intro e he; rw [smul_eq_mul] at he
    obtain ⟨_, _, e₂, he₂, rfl⟩ := mem_add.mp (support_mul a x he)
    obtain ⟨g, hgG, hgle⟩ := ihx e₂ he₂
    exact ⟨g, hgG, fun i ↦ (hgle i).trans (Nat.le_add_left _ _)⟩

private lemma standardExpFinset_span_monomial (K : Type*) [Field K] (n : ℕ)
    (G : Finset (Fin (n + 1) →₀ ℕ)) (m : ℕ) :
    standardExpFinset K n (Ideal.span ((fun g ↦ monomial g (1 : K)) '' (G : Set _))) m =
      {e ∈ monomialExpFinset n m | ¬ ∃ g ∈ G, g ≤ e} := by
  classical
  ext e; simp only [standardExpFinset, mem_filter, and_congr_right_iff]; intro heM
  refine not_congr ⟨fun ⟨f, hfI, _, hf0, hfd⟩ ↦ ?_, fun ⟨g, hgG, hgle⟩ ↦ ?_⟩
  · exact mem_span_monomial_support _ hfI e (hfd ▸ MonomialOrder.lex.degree_mem_support hf0)
  · have hsum : (e - g) + g = e := by
      ext i; simp only [add_apply, Finsupp.tsub_apply]; have := hgle i; omega
    have hfI : monomial e (1 : K) ∈ Ideal.span ((fun g ↦ monomial g (1 : K)) '' (G : Set _)) := by
      have hm : monomial e (1 : K) = monomial (e - g) 1 * monomial g 1 := by
        rw [monomial_mul_monomial, one_mul, hsum]
      rw [hm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨g, hgG, rfl⟩)
    refine ⟨monomial e 1, hfI, isHomogeneous_monomial 1 (mem_monomialExpFinset.mp heM),
      by simp, ?_⟩
    rw [MonomialOrder.degree_monomial]; simp

section HomogeneousMacaulay

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma isHomogeneous_span_monomial (K : Type*) [Field K] (n : ℕ)
    (G : Finset (Fin (n + 1) →₀ ℕ)) :
    (Ideal.span ((fun g ↦ monomial g (1 : K)) '' (G : Set _))).IsHomogeneous
      (homogeneousSubmodule (Fin (n + 1)) K) := by
  exact Ideal.homogeneous_span _ _ fun _ ⟨g, _, h⟩ ↦ h ▸ ⟨g.degree, isHomogeneous_monomial 1 rfl⟩

/-- **Macaulay's Hilbert function bound**: for every field `K`, `n : ℕ`, homogeneous ideal
`I : Ideal (MvPolynomial (Fin (n + 1)) K)`, and `1 ≤ d`,
`hilbertFun K n I (d + 1) ≤ Nat.macaulayUpper d (hilbertFun K n I d)`. -/
theorem hilbertFun_add_one_le_macaulayUpper (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K)) {d : ℕ} (hd : 1 ≤ d) :
    hilbertFun K n I (d + 1) ≤ Nat.macaulayUpper d (hilbertFun K n I d) := by
  classical
  have hhom_char : ∀ m e, e ∈ standardExpFinset K n I m ↔ e ∈ monomialExpFinset n m ∧
      ¬ ∃ p ∈ I, homogeneousComponent m p ≠ 0 ∧
        MonomialOrder.lex.degree (homogeneousComponent m p) = e := by
    intro m e; simp only [standardExpFinset, mem_filter, and_congr_right_iff]; intro _
    refine not_congr ⟨fun ⟨f, hfI, hfm, hf0, hfd⟩ ↦ ?_, fun ⟨p, hpI, hp0, hpd⟩ ↦ ?_⟩
    · exact ⟨f, hfI, by rwa [homogeneousComponent_eq_self hfm],
        by rwa [homogeneousComponent_eq_self hfm]⟩
    · exact ⟨homogeneousComponent m p, homogeneousComponent_mem_of_mem hI hpI m,
        homogeneousComponent_isHomogeneous m p, hp0, hpd⟩
  rw [hilbertFun_eq_card_standardExpFinset, hilbertFun_eq_card_standardExpFinset]
  have hsub : standardExpFinset K n I (d + 1) ⊆ expDownExt n d (standardExpFinset K n I d) := by
    intro e he
    obtain ⟨heM, hnot⟩ := (hhom_char (d + 1) e).mp he
    refine mem_expDownExt.mpr ⟨heM, fun j hj ↦ (hhom_char d _).mpr ⟨?_, ?_⟩⟩
    · rw [mem_monomialExpFinset]
      have hd0 := congrArg Finsupp.degree (tsub_add_single_of_le hj)
      rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp heM] at hd0; omega
    · rintro ⟨p, hpI, hp0, hpd⟩
      let f := homogeneousComponent d p
      have hfI : f ∈ I := homogeneousComponent_mem_of_mem hI hpI d
      have hfm : f.IsHomogeneous d := homogeneousComponent_isHomogeneous d p
      have hXfm : (X j * f).IsHomogeneous (d + 1) := by
        simpa [add_comm] using (isHomogeneous_X K j).mul hfm
      refine hnot ⟨X j * f, I.mul_mem_left _ hfI, ?_, ?_⟩
      · rw [homogeneousComponent_eq_self hXfm]; exact mul_ne_zero (X_ne_zero j) hp0
      · rw [homogeneousComponent_eq_self hXfm, MonomialOrder.lex.degree_mul (X_ne_zero j) hp0,
          MonomialOrder.lex.degree_X, show MonomialOrder.lex.degree f = e - Finsupp.single j 1
            from hpd]
        exact (add_comm _ _).trans (tsub_add_single_of_le hj)
  exact (card_le_card hsub).trans (card_expDownExt_le_macaulayUpper n d hd _ (filter_subset _ _))

/-- **Lex-segment sharpness of Macaulay's bound**: for every field `K`, `n : ℕ`, `1 ≤ d`, and
`c ≤ (n + d).choose d`, there exists a homogeneous monomial ideal
`I : Ideal (MvPolynomial (Fin (n + 1)) K)` with `hilbertFun K n I d = c` and
`hilbertFun K n I (d + 1) = Nat.macaulayUpper d c`. -/
theorem exists_monomial_ideal_hilbertFun_eq_macaulayUpper (K : Type*) [Field K] (n : ℕ)
    {d c : ℕ} (hd : 1 ≤ d) (hc : c ≤ (n + d).choose d) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
      I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) ∧
        hilbertFun K n I d = c ∧ hilbertFun K n I (d + 1) = Nat.macaulayUpper d c := by
  let L := lexSeg n d c
  let G := monomialExpFinset n d \ L
  let I : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span ((fun g ↦ monomial g (1 : K)) '' (G : Set _))
  obtain ⟨hL_sub, hL_card, _⟩ := lexSeg_props n d c hc
  obtain ⟨hub, hexp_eq⟩ := expDownExt_lexSeg n d c hd hc
  obtain ⟨_, hc_up, _⟩ := lexSeg_props n (d + 1) _ hub
  refine ⟨I, isHomogeneous_span_monomial K n G, ?_, ?_⟩
  · rw [hilbertFun_eq_card_standardExpFinset, standardExpFinset_span_monomial]
    have heq : {e ∈ monomialExpFinset n d | ¬ ∃ g ∈ G, g ≤ e} = L := by
      ext e; simp only [mem_filter]
      refine ⟨fun ⟨heM, hnot⟩ ↦ ?_, fun heL ↦ ⟨hL_sub heL, fun ⟨g, hgG, hgle⟩ ↦ ?_⟩⟩
      · by_contra heL; exact hnot ⟨e, mem_sdiff.mpr ⟨heM, heL⟩, le_rfl⟩
      · obtain ⟨hgM, hg_notL⟩ := mem_sdiff.mp hgG
        have heq_eg : g = e := by
          have hd_g := mem_monomialExpFinset.mp hgM
          have hd_e := mem_monomialExpFinset.mp (hL_sub heL)
          ext i; by_contra hne
          have hsum_lt : g.degree < e.degree := by
            rw [degree_eq_sum_univ, degree_eq_sum_univ]
            exact sum_lt_sum (fun j _ ↦ hgle j) ⟨i, mem_univ i, lt_of_le_of_ne (hgle i) hne⟩
          omega
        exact hg_notL (heq_eg ▸ heL)
    rw [heq, hL_card]
  · rw [hilbertFun_eq_card_standardExpFinset, standardExpFinset_span_monomial]
    have heq : {e ∈ monomialExpFinset n (d + 1) | ¬ ∃ g ∈ G, g ≤ e} = expDownExt n d L := by
      ext e; simp only [mem_expDownExt, mem_filter, and_congr_right_iff]; intro heM
      refine ⟨fun hnot j hj ↦ ?_, fun hall ⟨g, hgG, hgle⟩ ↦ ?_⟩
      · by_contra hnotL
        have hgM : e - Finsupp.single j 1 ∈ monomialExpFinset n d := by
          rw [mem_monomialExpFinset]
          have hd0 := congrArg Finsupp.degree (tsub_add_single_of_le hj)
          rw [map_add, Finsupp.degree_single, mem_monomialExpFinset.mp heM] at hd0; omega
        exact hnot ⟨e - Finsupp.single j 1, mem_sdiff.mpr ⟨hgM, hnotL⟩, fun _ ↦ Nat.sub_le _ _⟩
      · obtain ⟨hgM, hg_notL⟩ := mem_sdiff.mp hgG
        have hsum_ge : (e - g) + g = e := by
          ext i; simp only [add_apply, Finsupp.tsub_apply]; have := hgle i; omega
        have hdeg_diff : (e - g).degree = 1 := by
          have hd0 := congrArg Finsupp.degree hsum_ge
          rw [map_add, mem_monomialExpFinset.mp hgM, mem_monomialExpFinset.mp heM] at hd0; omega
        have hne0 : e - g ≠ 0 := fun h0 ↦ by simp [h0] at hdeg_diff
        obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne0
        have hegj_pos : 1 ≤ (e - g) j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
        have hegj_le1 : (e - g) j ≤ 1 := by
          have hle := single_le_sum (f := fun i ↦ (e - g) i) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
          rwa [← degree_eq_sum_univ, hdeg_diff] at hle
        have heg_eq : e - g = Finsupp.single j 1 := by
          ext i; by_cases hij : i = j
          · subst hij; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hij]
            have hle := sum_le_sum_of_subset_of_nonneg (f := fun k ↦ (e - g) k)
              (subset_univ ({i, j} : Finset _)) (fun _ _ _ ↦ Nat.zero_le _)
            rw [← degree_eq_sum_univ, hdeg_diff, sum_pair hij] at hle; omega
        have hej : 1 ≤ e j := by
          have := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f j) hsum_ge.symm
          simp only [add_apply] at this; omega
        have hg_eq : e - Finsupp.single j 1 = g := by
          ext i; have h1 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) hsum_ge.symm
          have h2 := congrArg (fun f : Fin (n + 1) →₀ ℕ ↦ f i) heg_eq
          simp only [add_apply, Finsupp.tsub_apply] at h1 h2 ⊢; omega
        exact hg_notL (hg_eq ▸ hall j hej)
    rw [heq, hexp_eq, hc_up]

/-- **Strict-inequality witness for Macaulay's bound**: for every field `K`, `n : ℕ`, and `1 ≤ d`,
there exists a homogeneous ideal `I : Ideal (MvPolynomial (Fin (n + 1)) K)` such that
`hilbertFun K n I (d + 1) < Nat.macaulayUpper d (hilbertFun K n I d)`. -/
theorem exists_homogeneous_ideal_hilbertFun_lt_macaulayUpper (K : Type*) [Field K] (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ I : Ideal (MvPolynomial (Fin (n + 1)) K),
      I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) ∧
        hilbertFun K n I (d + 1) < Nat.macaulayUpper d (hilbertFun K n I d) := by
  let G := monomialExpFinset n (d + 1)
  let I : Ideal (MvPolynomial (Fin (n + 1)) K) :=
    Ideal.span ((fun g ↦ monomial g (1 : K)) '' (G : Set _))
  refine ⟨I, isHomogeneous_span_monomial K n G, ?_⟩
  rw [hilbertFun_eq_card_standardExpFinset, hilbertFun_eq_card_standardExpFinset,
    standardExpFinset_span_monomial, standardExpFinset_span_monomial]
  have hd_eq : {e ∈ monomialExpFinset n d | ¬ ∃ g ∈ G, g ≤ e} = monomialExpFinset n d := by
    ext e; simp only [mem_filter, and_iff_left_iff_imp]
    rintro heM ⟨g, hgG, hgle⟩
    have hdeg_le : g.degree ≤ e.degree := by
      rw [degree_eq_sum_univ, degree_eq_sum_univ]; exact sum_le_sum fun i _ ↦ hgle i
    rw [mem_monomialExpFinset.mp hgG, mem_monomialExpFinset.mp heM] at hdeg_le; omega
  have hd1_eq : {e ∈ monomialExpFinset n (d + 1) | ¬ ∃ g ∈ G, g ≤ e} = ∅ := by
    ext e; simp only [mem_filter, notMem_empty, iff_false, not_and, not_not]
    exact fun heM ↦ ⟨e, heM, le_rfl⟩
  rw [hd_eq, hd1_eq, card_empty, card_monomialExpFinset,
    Nat.macaulayUpper_choose hd (by omega)]
  exact Nat.choose_pos (by omega)

end HomogeneousMacaulay

end MvPolynomial
