/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Groebner.BuchbergerMoller.Preprocessed
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex

/-!
# Classical Buchberger--Möller Correctness and Preprocessed Traces

This module establishes termination, correctness, and `m`-monotonicity of the output Newton basis
for the classical cold-start Buchberger--Möller algorithm, together with a concrete bivariate trace
contrasting preprocessed and classical initializations. All results are proved under standard Lean
axioms.

## Main definitions

* `MonomialOrder.bmClassicalInit`: the classical cold-start state `(∅, ∅, [], [], {0})`.

## Main results

* `MonomialOrder.bmRun_classical_empty`: on the empty point set `Ξ = ∅`, `bmStep` halts in one
  step with reduced monic `m`-Gröbner basis `{1}` and empty escalier and Newton basis.
* `MonomialOrder.bmStep_classical_cons`: on a nonempty enumeration `ξ₁ :: rest`, the first step
  from `bmClassicalInit` transitions to `bmPreprocessedInit {0} [ξ₁] [1]`.
* `MonomialOrder.bmRun_classical_nonempty_correct`: on any nonempty finite point set `Ξ`, `bmRun`
  from `bmClassicalInit` halts with the unique reduced monic `m`-Gröbner basis of
  `vanishingIdeal K Ξ`, escalier `standardMonomialsFinset Ξ`, and an `m`-monotone degree-reducing
  interpolation Newton basis (`MvPolynomial.IsDegreeReducingNewtonBasis`).
* `MonomialOrder.bmRun_preprocessed_vs_classical_trace_witness`: worked bivariate trace in
  `ℚ[X 0, X 1]` under `MonomialOrder.degLex` contrasting non-monotone preprocessed Newton output
  with globally `degLex`-monotone classical output.

## References

* H. M. Möller and B. Buchberger, *The construction of multivariate polynomials with preassigned
  zeros*, in: Computer Algebra (EUROCAM '82), Lecture Notes in Computer Science 144, Springer,
  1982, doi:10.1007/3-540-11607-9_3.
* M. Kreuzer and L. Robbiano, *Computational Commutative Algebra 1*, Springer, 2000,
  doi:10.1007/978-3-540-70628-1.
* M. Kreuzer and L. Robbiano, *Computational Commutative Algebra 2*, Springer, 2005,
  doi:10.1007/3-540-28296-3.
* D. A. Cox, J. Little, and D. O'Shea, *Ideals, Varieties, and Algorithms*, 2nd ed., Springer,
  1997, doi:10.1007/978-1-4757-2693-0, ISBN 978-0-387-94680-1.
* Xiaoying Wang, Shugong Zhang, Tian Dong, *A Bivariate Preprocessing Paradigm for
  Buchberger-Möller Algorithm*, arXiv:1001.1186 (2010) (source licensed under CC BY 3.0).

## Tags

Buchberger-Möller, Gröbner basis, vanishing ideal, Newton basis, escalier
-/

public section

namespace MonomialOrder

open MvPolynomial

/-- **Classical Buchberger--Möller initial state** `(∅, ∅, [], [], {0})`. -/
@[expose]
def bmClassicalInit (σ K : Type*) [CommSemiring K] : BuchbergerMollerState σ K :=
  ⟨∅, ∅, [], [], {0}⟩

/-- Definitional formula for `MonomialOrder.bmClassicalInit`. -/
theorem bmClassicalInit_def (σ K : Type*) [CommSemiring K] :
    bmClassicalInit σ K = ⟨∅, ∅, [], [], {0}⟩ := rfl

/-! ### Classical Buchberger--Möller Correctness and `m`-Monotone Newton Output -/

section ClassicalCorrectness

/-- **Classical Buchberger--Möller Correctness on `Ξ = ∅`**
(`(1)`). On the empty point configuration `enumΞ = []`,
`bmStep` halts after a single step from `bmClassicalInit σ K` with `groebner = {1}` (the unique
reduced monic `m`-Gröbner basis of `vanishingIdeal K ∅ = ⊤`), `escalier = ∅`, `pivots = []`,
`newton = []`, and `border = ∅`; and `bmRun` returns the same halted state. -/
theorem bmRun_classical_empty {σ K : Type*} [Fintype σ] [Field K] (m : MonomialOrder σ) :
    (m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K)).groebner = {1} ∧
    (m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K)).escalier = ∅ ∧
    (m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K)).pivots = [] ∧
    (m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K)).newton = [] ∧
    (m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K)).border = ∅ ∧
    m.bmRun ([] : List (σ → K)) (bmClassicalInit σ K) =
      m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K) ∧
    m.IsReducedGroebnerBasis ({(1 : MvPolynomial σ K)} : Set (MvPolynomial σ K))
      (vanishingIdeal K (∅ : Set (σ → K))) ∧
    m.standardMonomialsFinset (∅ : Finset (σ → K)) = ∅ := by
  classical
  -- Step 1: Evaluate the single zero-residual step and `bmRun` from `bmClassicalInit`.
  have hL : ((bmClassicalInit σ K).border).Nonempty := by simp [bmClassicalInit_def]
  have hstep1 : m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K) = ⟨{1}, ∅, [], [], ∅⟩ := by
    have h0 := m.bmStep_of_border_nonempty_zero ([] : List (σ → K)) hL (by simp)
    dsimp only at h0
    rw [h0]
    ext <;> simp [bmClassicalInit_def]
  have hrun : m.bmRun ([] : List (σ → K)) (bmClassicalInit σ K) =
      m.bmStep ([] : List (σ → K)) (bmClassicalInit σ K) := by
    rw [m.bmRun_def, show bmStepBound σ (([] : List (σ → K)).toFinset) (bmClassicalInit σ K) = 1
      by simp [bmStepBound_def, bmClassicalInit_def], Function.iterate_one]
  -- Step 2: Verify `{1}` is the reduced Gröbner basis of `vanishingIdeal K ∅ = ⊤`.
  have hI_top : vanishingIdeal K (∅ : Set (σ → K)) = ⊤ := vanishingIdeal_empty
  have hGB : m.IsGroebnerBasis ({(1 : MvPolynomial σ K)} : Set (MvPolynomial σ K)) ⊤ :=
    (m.isGroebnerBasis_iff_forall_exists_degree_le_degree fun g hg _ ↦ by
      rw [Set.mem_singleton_iff.1 hg, m.monic_one.leadingCoeff_eq_one]
      exact isUnit_one).2
      ⟨by simp, fun _ _ _ ↦ ⟨1, Set.mem_singleton 1, one_ne_zero, by simp⟩⟩
  have hRGB : m.IsReducedGroebnerBasis ({(1 : MvPolynomial σ K)} : Set (MvPolynomial σ K))
      (vanishingIdeal K (∅ : Set (σ → K))) :=
    hI_top.symm ▸
      { isGroebnerBasis := hGB
        ne_zero := fun g hg ↦ Set.mem_singleton_iff.1 hg ▸ one_ne_zero
        monic := fun g hg ↦ Set.mem_singleton_iff.1 hg ▸ m.monic_one
        not_degree_le := fun g hg _ _ h hh hne _ ↦
          absurd ((Set.mem_singleton_iff.1 hh).trans (Set.mem_singleton_iff.1 hg).symm) hne }
  have hstd_empty : m.standardMonomialsFinset (∅ : Finset (σ → K)) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.2 fun α hα ↦
      (m.mem_standardMonomials_iff.1 (m.mem_standardMonomialsFinset.1 hα))
        1 (by simp [hI_top]) one_ne_zero (by simp)
  rw [hstep1] at hrun ⊢
  exact ⟨rfl, rfl, rfl, rfl, rfl, hrun, hRGB, hstd_empty⟩

/-- **First-Step Reduction from Classical to Singleton-Preprocessed Initialization**
(`(2)`). On a nonempty enumeration `ξ₁:: rest` of `Ξ`, the
first iteration of `bmStep` from `bmClassicalInit σ K` transitions directly to the
singleton-preprocessed state `bmPreprocessedInit {0} [ξ₁] [1]`. -/
theorem bmStep_classical_cons {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) (ξ₁ : σ → K) (rest : List (σ → K)) :
    m.bmStep (ξ₁ :: rest) (bmClassicalInit σ K) = bmPreprocessedInit {0} [ξ₁] [1] := by
  classical
  have hL : ((bmClassicalInit σ K).border).Nonempty := by simp [bmClassicalInit_def]
  have hstep := m.bmStep_of_find_eq_some (ξ₁ :: rest) hL (ξ_next := ξ₁)
    (by simp [bmClassicalInit_def])
  dsimp only at hstep
  rw [hstep, bmPreprocessedInit_def]
  refine BuchbergerMollerState.ext (by simp [bmClassicalInit_def])
    (by simp [bmClassicalInit_def]) (by simp [bmClassicalInit_def])
    (by simp [bmClassicalInit_def]) (Finset.ext fun x ↦ ?_)
  simp only [bmClassicalInit_def, Finset.image_singleton, Finset.min'_singleton,
    AddEquiv.symm_apply_apply, Finset.erase_singleton, Finset.empty_union, Finset.mem_filter,
    Finset.notMem_empty, false_implies, implies_true, and_true, mem_monomialBorder_iff,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, zero_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    exact ⟨fun h ↦ by simpa using congr_arg (fun f : σ →₀ ℕ ↦ f i) h,
      0, rfl, i, (zero_add _).symm⟩
  · rintro ⟨-, _, rfl, i, h⟩
    exact ⟨i, by simpa using h.symm⟩

private lemma bmRun_classical_eq_bmRun_preprocessed {σ K : Type*} [Fintype σ]
    [Field K] (m : MonomialOrder σ) {Ξ : Finset (σ → K)} {ξ₁ : σ → K} {rest : List (σ → K)}
    (henum : ∀ x, x ∈ ξ₁ :: rest ↔ x ∈ Ξ) :
    IsDegreeReducingSpace m ({ξ₁} : Finset (σ → K))
      (restrictSupport K (({0} : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ))) ∧
    m.bmRun (ξ₁ :: rest) (bmClassicalInit σ K) =
      m.bmRun (ξ₁ :: rest) (bmPreprocessedInit {0} [ξ₁] [1]) := by
  classical
  -- Step 1: Identify `escalierSubmodule m {ξ₁}` with the constant polynomials supported on `{0}`.
  have hξ₁ : ξ₁ ∈ Ξ := (henum ξ₁).1 List.mem_cons_self
  have hN₀ : IsDegreeReducingSpace m ({ξ₁} : Finset (σ → K))
      (restrictSupport K (({0} : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ))) := by
    have hesc1 : escalierSubmodule m ({ξ₁} : Finset (σ → K)) =
        restrictSupport K (({0} : Finset (σ →₀ ℕ)) : Set (σ →₀ ℕ)) := by
      have hstd1 :
          m.standardMonomials (vanishingIdeal K (({ξ₁} : Finset (σ → K)) : Set (σ → K))) =
            {(0 : σ →₀ ℕ)} := by
        have hcard1 : (m.standardMonomialsFinset ({ξ₁} : Finset (σ → K))).card = 1 := by simp
        have h0_mem : (0 : σ →₀ ℕ) ∈ m.standardMonomialsFinset ({ξ₁} : Finset (σ → K)) :=
          m.mem_standardMonomialsFinset.2
            (m.zero_mem_standardMonomials_vanishingIdeal_iff.2 ⟨ξ₁, by simp⟩)
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hcard1
        have ha0 : a = 0 := (Finset.mem_singleton.1 (ha ▸ h0_mem)).symm
        rw [← m.coe_standardMonomialsFinset, ha, ha0, Finset.coe_singleton]
      change restrictSupport K _ = _
      rw [hstd1, Finset.coe_singleton]
    exact hesc1 ▸ isDegreeReducingSpace_escalierSubmodule m _
  refine ⟨hN₀, ?_⟩
  -- Step 2: Compare step bounds and collapse extra iterations after the preprocessed run halts.
  have hstep1 := m.bmStep_classical_cons ξ₁ rest
  have heq_Ξ : (ξ₁ :: rest).toFinset = Ξ := by
    ext x
    rw [List.mem_toFinset]
    exact henum x
  have hB1 : bmStepBound σ Ξ (bmPreprocessedInit {0} [ξ₁] [1]) ≤
      bmStepBound σ Ξ (bmClassicalInit σ K) - 1 := by
    simp only [bmStepBound_def, bmClassicalInit_def, bmPreprocessedInit_def,
      Finset.card_empty, Nat.sub_zero, Finset.card_singleton]
    have hξ_pos : 1 ≤ Ξ.card := Finset.card_pos.2 ⟨ξ₁, hξ₁⟩
    have hborder_le : (monomialBorder ({0} : Finset (σ →₀ ℕ))).card ≤ Fintype.card σ := by
      refine (Finset.card_le_card (s := monomialBorder ({0} : Finset (σ →₀ ℕ)))
        (t := (Finset.univ : Finset σ).image (fun i ↦ Finsupp.single i 1)) fun β hβ ↦ ?_).trans
        (Finset.card_image_le.trans (by simp))
      obtain ⟨-, α, hα, i, rfl⟩ := mem_monomialBorder_iff.1 hβ
      rw [Finset.mem_singleton.1 hα, zero_add]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hsub1 : Ξ.card = (Ξ.card - 1) + 1 := by omega
    have hmul : (Fintype.card σ + 1) * Ξ.card =
        (Fintype.card σ + 1) * (Ξ.card - 1) + (Fintype.card σ + 1) := by
      conv_lhs => rw [hsub1]
      rw [Nat.mul_add, mul_one]
    omega
  have hemp_pre : (m.bmRun (ξ₁ :: rest) (bmPreprocessedInit {0} [ξ₁] [1])).border = ∅ :=
    (m.bmRun_preprocessed_correct (pivots₀ := [ξ₁]) (Q₀ := [(1 : MvPolynomial σ K)]) henum
      (Finset.singleton_subset_iff.2 hξ₁) (Finset.singleton_nonempty ξ₁) (by simp) hN₀ rfl
      (fun j ↦ by fin_cases j; simp [mem_restrictSupport_iff])
      (fun i j _ ↦ by fin_cases i; fin_cases j; simp)).1
  have hB_pos : 1 ≤ bmStepBound σ Ξ (bmClassicalInit σ K) := by
    simp only [bmStepBound_def, bmClassicalInit_def, Finset.card_singleton]
    omega
  rw [m.bmRun_def, heq_Ξ] at hemp_pre ⊢
  rw [m.bmRun_def, heq_Ξ]
  conv_lhs => rw [show bmStepBound σ Ξ (bmClassicalInit σ K) =
    (bmStepBound σ Ξ (bmClassicalInit σ K) - 1) + 1 by omega]
  rw [Function.iterate_succ_apply, hstep1]
  have hdiff : bmStepBound σ Ξ (bmClassicalInit σ K) - 1 =
      (bmStepBound σ Ξ (bmClassicalInit σ K) - 1 -
        bmStepBound σ Ξ (bmPreprocessedInit {0} [ξ₁] [1])) +
      bmStepBound σ Ξ (bmPreprocessedInit {0} [ξ₁] [1]) := by omega
  rw [hdiff, Function.iterate_add_apply,
    m.iterate_bmStep_of_border_eq_empty (ξ₁ :: rest) hemp_pre]

/-- **Classical Buchberger--Möller Correctness and `m`-Monotone Newton Output**
(`(2)`). On any nonempty finite point set `Ξ` enumerated by
`ξ₁:: rest`, running `m.bmRun (ξ₁:: rest) (bmClassicalInit σ K)` halts returning:
1. the unique reduced monic `m`-Gröbner basis of `vanishingIdeal K Ξ`;
2. `escalier = m.standardMonomialsFinset Ξ`;
3. duplicate-free pivots `S_out.pivots` enumerating `Ξ` with head `ξ₁`;
4. Newton basis `S_out.newton` with head `1` forming an `m`-monotone degree-reducing interpolation
   Newton basis (`MvPolynomial.IsDegreeReducingNewtonBasis`) of `escalierSubmodule m Ξ`. -/
theorem bmRun_classical_nonempty_correct {σ K : Type*} [Fintype σ] [Field K]
    (m : MonomialOrder σ) {Ξ : Finset (σ → K)} {ξ₁ : σ → K} {rest : List (σ → K)}
    (henum : ∀ x, x ∈ ξ₁ :: rest ↔ x ∈ Ξ) :
    let S_out := m.bmRun (ξ₁ :: rest) (bmClassicalInit σ K)
    S_out.border = ∅ ∧
    m.IsReducedGroebnerBasis (S_out.groebner : Set (MvPolynomial σ K))
      (vanishingIdeal K (Ξ : Set (σ → K))) ∧
    S_out.escalier = m.standardMonomialsFinset Ξ ∧
    [ξ₁] <+: S_out.pivots ∧
    [(1 : MvPolynomial σ K)] <+: S_out.newton ∧
    S_out.pivots.Nodup ∧
    (∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ) ∧
    S_out.pivots.length = Ξ.card ∧
    Submodule.span K {q | q ∈ S_out.newton} = escalierSubmodule m Ξ ∧
    ∃ (hlen : S_out.pivots.length = S_out.newton.length)
      (hnodup : S_out.pivots.Nodup) (hmem : ∀ x, x ∈ S_out.pivots ↔ x ∈ Ξ),
      IsDegreeReducingNewtonBasis m Ξ
        (fun j : Fin S_out.pivots.length ↦ S_out.newton[j.val]'(hlen ▸ j.isLt))
        (pivotsEquivOfNodup hnodup hmem) := by
  classical
  -- Step 1: Reduce the classical run to the singleton-preprocessed run and apply correctness.
  obtain ⟨hN₀, hbridge⟩ := bmRun_classical_eq_bmRun_preprocessed m henum
  have hpre := m.bmRun_preprocessed_correct (pivots₀ := [ξ₁]) (Q₀ := [(1 : MvPolynomial σ K)])
    henum (Finset.singleton_subset_iff.2 ((henum ξ₁).1 List.mem_cons_self))
    (Finset.singleton_nonempty ξ₁) (by simp) hN₀ rfl
    (fun j ↦ by fin_cases j; simp [mem_restrictSupport_iff])
    (fun i j _ ↦ by fin_cases i; fin_cases j; simp)
  dsimp only at hpre ⊢
  rw [hbridge]
  obtain ⟨hemp, hRGB, -, hesc, hpiv_pre, hnew_pre, hnodup, hmem_Ξ, hlen_Ξ, hspan_esc,
    ⟨hlen_new, _, _, _, _, hunitri, htail_mono, htail_mem, -, -⟩⟩ := hpre
  refine ⟨hemp, hRGB, hesc, hpiv_pre, hnew_pre, hnodup, hmem_Ξ, hlen_Ξ, hspan_esc,
    hlen_new, hnodup, hmem_Ξ, ?_⟩
  -- Step 2: Upgrade tail `m`-monotonicity to global `m`-monotonicity since `q₁ = 1` has degree `0`.
  set S_out := m.bmRun (ξ₁ :: rest) (bmPreprocessedInit {0} [ξ₁] [1])
  refine IsDegreeReducingNewtonBasis.of_escalierSubmodule
    (fun j ↦ hspan_esc ▸ Submodule.subset_span (List.getElem_mem _))
    (fun i j hij ↦ by simpa using hunitri i j hij) (fun i j hij ↦ ?_)
  obtain ⟨Q_tail, hQ_eq⟩ := hnew_pre
  have h0_lt : 0 < S_out.newton.length := lt_of_le_of_lt (Nat.zero_le j.val) (hlen_new ▸ j.isLt)
  have hhead : S_out.newton[0]'h0_lt = 1 := by
    have h0 : ([1] ++ Q_tail)[0] = (1 : MvPolynomial σ K) := rfl
    simpa [hQ_eq] using h0
  have hne_all : ∀ k : Fin S_out.pivots.length, S_out.newton[k.val]'(hlen_new ▸ k.isLt) ≠ 0 :=
    fun k hk0 ↦ by
      have h1 := hunitri k k le_rfl
      rw [hk0, map_zero, ite_eq_left rfl] at h1
      exact zero_ne_one h1
  dsimp only
  change m.toWithBotSyn (m.withBotDegree (S_out.newton[i.val]'(hlen_new ▸ i.isLt))) <
    m.toWithBotSyn (m.withBotDegree (S_out.newton[j.val]'(hlen_new ▸ j.isLt)))
  rw [(m.withBotDegree_eq_coe_degree_iff _).2 (hne_all i),
    (m.withBotDegree_eq_coe_degree_iff _).2 (hne_all j),
    m.toWithBotSyn_apply_coe, m.toWithBotSyn_apply_coe, WithBot.coe_lt_coe]
  have hj_pos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
  have hj_idx : 1 + (j.val - 1) = j.val := by omega
  have hj_bound : ([ξ₁].length) + (j.val - 1) < S_out.newton.length := by
    have hj_lt : j.val < S_out.newton.length := by rw [← hlen_new]; exact j.isLt
    simp only [List.length_singleton]
    omega
  by_cases hi0 : i.val = 0
  · rw [show m.degree (S_out.newton[i.val]'(hlen_new ▸ i.isLt)) = 0 by simp [hi0, hhead]]
    have hj_ne0 : m.degree (S_out.newton[j.val]'(hlen_new ▸ j.isLt)) ≠ 0 := by
      simpa [List.length_singleton, hj_idx] using (htail_mem (j.val - 1) hj_bound).1
    exact lt_of_le_of_ne (by simp) (m.toSyn.injective.ne hj_ne0.symm)
  · have hi_idx : 1 + (i.val - 1) = i.val := by omega
    simpa [List.length_singleton, hi_idx, hj_idx] using
      htail_mono (i.val - 1) (j.val - 1) (by omega) hj_bound

end ClassicalCorrectness

/-! ### Worked Preprocessed versus Classical Trace in `ℚ[X 0, X 1]` -/

section WorkedTrace

private lemma degLex_degree_X1_sub_one :
    MonomialOrder.degLex.degree (X 1 - 1 : MvPolynomial (Fin 2) ℚ) = Finsupp.single 1 1 := by
  set e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hc_top : (X 1 - 1 : MvPolynomial (Fin 2) ℚ).coeff e₁ = 1 := by
    change (monomial e₁ (1 : ℚ) - monomial 0 1).coeff e₁ = 1
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial, coeff_monomial,
      ite_eq_left rfl, ite_eq_right
        (fun h : e₁ = 0 ↦ by simpa [e₁] using congr_arg (· 1) h), sub_zero]
  refine MonomialOrder.degLex.toSyn.injective (le_antisymm
    (MonomialOrder.degLex.degree_le_iff.2 fun c hc ↦ ?_)
    (MonomialOrder.degLex.le_degree (mem_support_iff.2 (hc_top ▸ one_ne_zero))))
  change c ∈ (monomial e₁ (1 : ℚ) - monomial 0 1).support at hc
  rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc1 | hc0
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc0)]
    simp

private lemma degLex_degree_trace_q3 :
    MonomialOrder.degLex.degree (C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0) : MvPolynomial (Fin 2) ℚ) =
      2 • Finsupp.single 0 1 := by
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set q₃ : MvPolynomial (Fin 2) ℚ := C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0)
  have hsq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (2 • e₀) 1 := by
    simp [sq, X, monomial_mul_monomial, two_smul, e₀]
  have hX : (X 0 : MvPolynomial (Fin 2) ℚ) = monomial e₀ 1 := rfl
  have hne_exp : e₀ ≠ 2 • e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
  have hcoeff_top : q₃.coeff (2 • e₀) = 1 / 2 := by
    dsimp only [q₃]
    rw [coeff_C_mul, hsq, hX, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial,
      coeff_monomial, ite_eq_left rfl, ite_eq_right hne_exp.symm, sub_zero, mul_one]
  refine MonomialOrder.degLex.toSyn.injective (le_antisymm
    (MonomialOrder.degLex.degree_le_iff.2 fun c hc ↦ ?_)
    (MonomialOrder.degLex.le_degree (mem_support_iff.2 (by rw [hcoeff_top]; norm_num))))
  dsimp only [q₃] at hc
  rw [← smul_eq_C_mul] at hc
  have hc' := support_smul hc
  rw [hsq, hX] at hc'
  rcases Finset.mem_union.1 (support_sub _ _ _ hc') with hc2 | hc1
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc2)]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc1)]
    exact MonomialOrder.degLex.toSyn_monotone fun i ↦ by fin_cases i <;> simp [e₀]

private lemma standardMonomialsFinset_trace_sub :
    let ξ₁ : Fin 2 → ℚ := ![0, 1]
    let ξ₂ : Fin 2 → ℚ := ![1, 1]
    let ξ₃ : Fin 2 → ℚ := ![2, 1]
    let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
    ({0, e₀, 2 • e₀} : Finset (Fin 2 →₀ ℕ)) =
      MonomialOrder.degLex.standardMonomialsFinset ({ξ₁, ξ₂, ξ₃} : Finset (Fin 2 → ℚ)) := by
  classical
  set ξ₁ : Fin 2 → ℚ := ![0, 1]
  set ξ₂ : Fin 2 → ℚ := ![1, 1]
  set ξ₃ : Fin 2 → ℚ := ![2, 1]
  set Ξ' : Finset (Fin 2 → ℚ) := {ξ₁, ξ₂, ξ₃}
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set N₀ : Finset (Fin 2 →₀ ℕ) := {0, e₀, 2 • e₀}
  have hcard_N₀ : N₀.card = 3 := by
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ 2 • e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    have h12 : e₀ ≠ 2 • e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    simp [N₀, h01, h02, h12]
  have hcard_Ξ' : Ξ'.card = 3 := by
    have h12 : ξ₁ ≠ ξ₂ := fun h ↦ by simpa [ξ₁, ξ₂] using congr_arg (· 0) h
    have h13 : ξ₁ ≠ ξ₃ := fun h ↦ by simpa [ξ₁, ξ₃] using congr_arg (· 0) h
    have h23 : ξ₂ ≠ ξ₃ := fun h ↦ by simpa [ξ₂, ξ₃] using congr_arg (· 0) h
    simp [Ξ', h12, h13, h23]
  have he₁_not_std' : e₁ ∉ MonomialOrder.degLex.standardMonomialsFinset Ξ' := fun h ↦ by
    have hX1_sub :
        (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ∈ vanishingIdeal ℚ (Ξ' : Set (Fin 2 → ℚ)) :=
      mem_vanishingIdeal_iff.2 fun x hx ↦ by
        simp only [Ξ', Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [ξ₁, ξ₂, ξ₃]
    have hne_sub : (X 1 - 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := fun h0 ↦ by
      simpa using congr_arg (aeval (![0, 0] : Fin 2 → ℚ)) h0
    exact (MonomialOrder.degLex.mem_standardMonomials_iff.1
      (MonomialOrder.degLex.mem_standardMonomialsFinset.1 h))
      (X 1 - 1) hX1_sub hne_sub degLex_degree_X1_sub_one.le
  have hstd_sub_N₀ : MonomialOrder.degLex.standardMonomialsFinset Ξ' ⊆ N₀ := fun β hβ ↦ by
    have hlow := MonomialOrder.degLex.isLowerSet_standardMonomials
      (vanishingIdeal ℚ (Ξ' : Set (Fin 2 → ℚ)))
    have hβ_std := MonomialOrder.degLex.mem_standardMonomialsFinset.1 hβ
    have hβ1 : β 1 = 0 := by
      by_contra h1
      exact he₁_not_std' (MonomialOrder.degLex.mem_standardMonomialsFinset.2
        (hlow (fun i ↦ by fin_cases i <;> simp [e₁]; omega) hβ_std))
    by_cases hle2 : β 0 ≤ 2
    · rw [show β = β 0 • e₀ by ext i; fin_cases i <;> simp [e₀, hβ1]]
      interval_cases (β 0) <;> simp [N₀, one_smul]
    · exfalso
      have hsub4 : insert (3 • e₀) N₀ ⊆ MonomialOrder.degLex.standardMonomialsFinset Ξ' :=
        fun γ hγ ↦ MonomialOrder.degLex.mem_standardMonomialsFinset.2 (hlow
          (by simp only [N₀, Finset.mem_insert, Finset.mem_singleton] at hγ
              rcases hγ with rfl | rfl | rfl | rfl <;> intro i <;> fin_cases i <;>
                simp [e₀] <;> omega) hβ_std)
      have hnot3 : 3 • e₀ ∉ N₀ := by
        simp only [N₀, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h) <;> { have := congr_arg (· 0) h; simp [e₀] at this }
      have hle_card := Finset.card_le_card hsub4
      rw [Finset.card_insert_of_notMem hnot3, hcard_N₀,
        MonomialOrder.degLex.card_standardMonomialsFinset, hcard_Ξ'] at hle_card
      omega
  refine (Finset.eq_of_subset_of_card_le hstd_sub_N₀ ?_).symm
  rw [hcard_N₀, MonomialOrder.degLex.card_standardMonomialsFinset, hcard_Ξ']

private lemma trace_fourth_std_eq_e1 {d₄ : Fin 2 →₀ ℕ}
    (hd₄_std : d₄ ∈ MonomialOrder.degLex.standardMonomialsFinset
      ({![0, 1], ![1, 1], ![2, 1], ![1, 2]} : Finset (Fin 2 → ℚ)))
    (hstd_eq : MonomialOrder.degLex.standardMonomialsFinset
      ({![0, 1], ![1, 1], ![2, 1], ![1, 2]} : Finset (Fin 2 → ℚ)) =
        insert d₄ {0, Finsupp.single 0 1, 2 • Finsupp.single 0 1}) :
    d₄ = Finsupp.single 1 1 := by
  classical
  set ξ₁ : Fin 2 → ℚ := ![0, 1]
  set ξ₂ : Fin 2 → ℚ := ![1, 1]
  set ξ₃ : Fin 2 → ℚ := ![2, 1]
  set ξ₄ : Fin 2 → ℚ := ![1, 2]
  set Ξ : Finset (Fin 2 → ℚ) := {ξ₁, ξ₂, ξ₃, ξ₄}
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set N₀ : Finset (Fin 2 →₀ ℕ) := {0, e₀, 2 • e₀}
  have hd4_1_pos : d₄ 1 ≠ 0 := fun hd4_1 ↦ by
    have hall0 : ∀ γ ∈ MonomialOrder.degLex.standardMonomialsFinset Ξ, γ 1 = 0 := by
      rw [hstd_eq]
      intro γ hγ
      simp only [N₀, Finset.mem_insert, Finset.mem_singleton] at hγ
      rcases hγ with rfl | rfl | rfl | rfl <;> simp [e₀, hd4_1]
    obtain ⟨⟨p, hp⟩, hp_eval⟩ :=
      (isInterpolationSpace_escalierSubmodule MonomialOrder.degLex Ξ).2
        (fun x : Ξ ↦ if x.val = ξ₂ then (1 : ℚ) else 0)
    have hp2 := congr_fun hp_eval ⟨ξ₂, by simp [Ξ]⟩
    have hp4 := congr_fun hp_eval ⟨ξ₄, by simp [Ξ]⟩
    have hξ24 : ξ₂ ≠ ξ₄ := fun h ↦ by simpa [ξ₂, ξ₄] using congr_arg (· 1) h
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Submodule.subtype_apply,
      evalOnFinset_apply, ↓reduceIte, ite_eq_right hξ24.symm] at hp2 hp4
    have heq_p : aeval ξ₂ p = aeval ξ₄ p := by
      rw [p.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc1 : c 1 = 0 := hall0 c (MonomialOrder.degLex.mem_standardMonomialsFinset.2
        (((mem_restrictSupport_iff ℚ).1 hp) hc))
      rw [show c = c 0 • e₀ by ext i; fin_cases i <;> simp [e₀, hc1]]
      simp [aeval_monomial, Finsupp.prod_single_index, ξ₂, ξ₄, e₀]
    linarith
  have hlow := MonomialOrder.degLex.isLowerSet_standardMonomials
    (vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ)))
  have he1_mem : e₁ ∈ insert d₄ N₀ :=
    hstd_eq ▸ MonomialOrder.degLex.mem_standardMonomialsFinset.2
      (hlow (fun i ↦ by fin_cases i <;> simp [e₁]; omega)
        (MonomialOrder.degLex.mem_standardMonomialsFinset.1 hd₄_std))
  rcases Finset.mem_insert.1 he1_mem with heq | hN
  · exact heq.symm
  · exfalso
    simp only [N₀, Finset.mem_insert, Finset.mem_singleton] at hN
    rcases hN with h | h | h <;> { have := congr_arg (· 1) h; simp [e₀, e₁] at this }

/-- **Worked Preprocessed versus Classical Trace in `ℚ[X 0, X 1]`**
. For `Ξ = {![0, 1], ![1, 1], ![2, 1], ![1, 2]}` in `ℚ²`
under `MonomialOrder.degLex` (`X 1 ≺ X 0`) and horizontal subset `Ξ' = {![0, 1], ![1, 1], ![2, 1]}`
with `N₀ = {0, e₀, 2 • e₀}`, `pivots₀ = [![0, 1], ![1, 1], ![2, 1]]`, and
`Q₀ = [1, X 0, C (1 / 2) * (X 0 ^ 2 - X 0)]`:
1. `(N₀, pivots₀, Q₀)` satisfies all preprocessed Buchberger--Möller hypotheses on `Ξ' ⊆ Ξ`;
2. `bmRun` from `bmPreprocessedInit N₀ pivots₀ Q₀` halts returning the reduced `degLex`-Gröbner
   basis of `vanishingIdeal ℚ Ξ`, escalier `standardMonomialsFinset Ξ`, and a unitriangular Newton
   basis whose leading exponents are **not** globally `degLex`-monotone;
3. `bmRun` from `bmClassicalInit` outputs a globally `degLex`-monotone degree-reducing Newton basis.
-/
theorem bmRun_preprocessed_vs_classical_trace_witness :
    ∃ (Ξ Ξ' : Finset (Fin 2 → ℚ)) (enumΞ pivots₀ : List (Fin 2 → ℚ))
      (N₀ : Finset (Fin 2 →₀ ℕ)) (Q₀ : List (MvPolynomial (Fin 2) ℚ))
      (S_pre S_cls : BuchbergerMollerState (Fin 2) ℚ),
      Ξ = {![0, 1], ![1, 1], ![2, 1], ![1, 2]} ∧
      Ξ' = {![0, 1], ![1, 1], ![2, 1]} ∧
      enumΞ = [![0, 1], ![1, 1], ![2, 1], ![1, 2]] ∧
      N₀ = {0, Finsupp.single 0 1, 2 • Finsupp.single 0 1} ∧
      pivots₀ = [![0, 1], ![1, 1], ![2, 1]] ∧
      Q₀ = [1, X 0, C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0)] ∧
      S_pre = MonomialOrder.degLex.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀) ∧
      S_cls = MonomialOrder.degLex.bmRun enumΞ (bmClassicalInit (Fin 2) ℚ) ∧
      IsDegreeReducingSpace MonomialOrder.degLex Ξ' (restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ))) ∧
      MonomialOrder.degLex.IsReducedGroebnerBasis
        (S_pre.groebner : Set (MvPolynomial (Fin 2) ℚ)) (vanishingIdeal ℚ (Ξ : Set (Fin 2 → ℚ))) ∧
      S_pre.groebner = S_cls.groebner ∧
      S_pre.escalier = S_cls.escalier ∧
      S_pre.newton.length = 4 ∧
      ¬ StrictMono (fun i : Fin S_pre.newton.length ↦
          MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree S_pre.newton[i.val])) ∧
      StrictMono (fun i : Fin S_cls.newton.length ↦
          MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree S_cls.newton[i.val])) := by
  classical
  -- Step 1: Set up the bivariate configuration and verify the preprocessed seed hypotheses.
  set ξ₁ : Fin 2 → ℚ := ![0, 1]
  set ξ₂ : Fin 2 → ℚ := ![1, 1]
  set ξ₃ : Fin 2 → ℚ := ![2, 1]
  set ξ₄ : Fin 2 → ℚ := ![1, 2]
  set Ξ : Finset (Fin 2 → ℚ) := {ξ₁, ξ₂, ξ₃, ξ₄}
  set Ξ' : Finset (Fin 2 → ℚ) := {ξ₁, ξ₂, ξ₃}
  set enumΞ : List (Fin 2 → ℚ) := [ξ₁, ξ₂, ξ₃, ξ₄]
  set e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  set e₁ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  set N₀ : Finset (Fin 2 →₀ ℕ) := {0, e₀, 2 • e₀}
  set pivots₀ : List (Fin 2 → ℚ) := [ξ₁, ξ₂, ξ₃]
  set q₃ : MvPolynomial (Fin 2) ℚ := C (1 / 2 : ℚ) * (X 0 ^ 2 - X 0)
  set Q₀ : List (MvPolynomial (Fin 2) ℚ) := [1, X 0, q₃]
  obtain ⟨S_pre, hS_pre⟩ :
      ∃ S, MonomialOrder.degLex.bmRun enumΞ (bmPreprocessedInit N₀ pivots₀ Q₀) = S := ⟨_, rfl⟩
  obtain ⟨S_cls, hS_cls⟩ :
      ∃ S, MonomialOrder.degLex.bmRun enumΞ (bmClassicalInit (Fin 2) ℚ) = S := ⟨_, rfl⟩
  refine ⟨Ξ, Ξ', enumΞ, pivots₀, N₀, Q₀, S_pre, S_cls, rfl, rfl, rfl, rfl, rfl, rfl,
    hS_pre.symm, hS_cls.symm, ?_⟩
  have henum : ∀ x, x ∈ enumΞ ↔ x ∈ Ξ := by simp [enumΞ, Ξ]
  have hpiv_mem : ∀ x, x ∈ pivots₀ ↔ x ∈ Ξ' := by simp [pivots₀, Ξ']
  have hΞ'_sub : Ξ' ⊆ Ξ := fun x hx ↦ by
    simp only [Ξ', Ξ, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  have hQ₀_tri : ∀ i j : Fin pivots₀.length, i ≤ j →
      aeval pivots₀[i.val] (Q₀[j.val]'(by exact j.isLt)) = if i = j then 1 else 0 :=
    fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [pivots₀, Q₀, q₃, ξ₁, ξ₂, ξ₃]
    norm_num
  have hQ₀_supp : ∀ j : Fin Q₀.length, Q₀[j.val] ∈ restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ)) := by
    have hsq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) = monomial (2 • e₀) 1 := by
      simp [sq, X, monomial_mul_monomial, two_smul, e₀]
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ)) := by
      change monomial 0 1 ∈ _
      exact (monomial_mem_restrictSupport ℚ).2 (Or.inl (by simp [N₀]))
    have hX0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ)) := by
      change monomial e₀ 1 ∈ _
      exact (monomial_mem_restrictSupport ℚ).2 (Or.inl (by simp [N₀]))
    have hX0_sq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈ restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ)) :=
      hsq ▸ (monomial_mem_restrictSupport ℚ).2 (Or.inl (by simp [N₀]))
    intro j
    fin_cases j
    · exact h1
    · exact hX0
    · dsimp only [Q₀, List.getElem_cons_succ, List.getElem_cons_zero, q₃]
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hX0_sq hX0)
  have hcard_N₀ : N₀.card = 3 := by
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ 2 • e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    have h12 : e₀ ≠ 2 • e₀ := fun h ↦ by simpa [e₀] using congr_arg (· 0) h
    simp [N₀, h01, h02, h12]
  have hcard_Ξ : Ξ.card = 4 := by
    have hne : ξ₁ ≠ ξ₂ ∧ ξ₁ ≠ ξ₃ ∧ ξ₁ ≠ ξ₄ ∧ ξ₂ ≠ ξ₃ ∧ ξ₂ ≠ ξ₄ ∧ ξ₃ ≠ ξ₄ :=
      ⟨fun h ↦ by simpa [ξ₁, ξ₂] using congr_arg (· 0) h,
       fun h ↦ by simpa [ξ₁, ξ₃] using congr_arg (· 0) h,
       fun h ↦ by simpa [ξ₁, ξ₄] using congr_arg (· 1) h,
       fun h ↦ by simpa [ξ₂, ξ₃] using congr_arg (· 0) h,
       fun h ↦ by simpa [ξ₂, ξ₄] using congr_arg (· 1) h,
       fun h ↦ by simpa [ξ₃, ξ₄] using congr_arg (· 1) h⟩
    simp [Ξ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  -- Step 2: Verify `IsDegreeReducingSpace` on `Ξ'` and invoke preprocessed/classical correctness.
  have hN₀_eq_std : N₀ = MonomialOrder.degLex.standardMonomialsFinset Ξ' :=
    standardMonomialsFinset_trace_sub
  have hN₀_DR : IsDegreeReducingSpace MonomialOrder.degLex Ξ'
      (restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ))) := by
    have hesc' : escalierSubmodule MonomialOrder.degLex Ξ' =
        restrictSupport ℚ (N₀ : Set (Fin 2 →₀ ℕ)) := by
      rw [escalierSubmodule_def, ← MonomialOrder.degLex.coe_standardMonomialsFinset, ← hN₀_eq_std]
    exact hesc' ▸ isDegreeReducingSpace_escalierSubmodule MonomialOrder.degLex Ξ'
  have hpre := MonomialOrder.degLex.bmRun_preprocessed_correct henum hΞ'_sub ⟨ξ₁, by simp [Ξ']⟩
    hpiv_mem hN₀_DR rfl hQ₀_supp hQ₀_tri
  have hcls := MonomialOrder.degLex.bmRun_classical_nonempty_correct henum
  obtain ⟨-, hRGB_pre, -, hesc_pre, -, hQ₀_pref, -, -, hlen_pre_Ξ, -,
    ⟨hlen_pre, -, -, -, -, -, -, htail_pre, -, -⟩⟩ := hpre
  obtain ⟨-, hRGB_cls, hesc_cls, -, -, -, -, -, -, ⟨hlen_cls, _, _, hDRNB_cls⟩⟩ := hcls
  -- Step 3: Deduce shared Gröbner basis/escalier and global monotonicity of `S_cls.newton`.
  have hstrict_cls : StrictMono (fun i : Fin S_cls.newton.length ↦
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree S_cls.newton[i.val])) := by
    have hstrict0 : StrictMono
        (fun i : Fin (MonomialOrder.degLex.bmRun [ξ₁, ξ₂, ξ₃, ξ₄]
          (bmClassicalInit (Fin 2) ℚ)).newton.length ↦
          MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree
            (MonomialOrder.degLex.bmRun [ξ₁, ξ₂, ξ₃, ξ₄]
              (bmClassicalInit (Fin 2) ℚ)).newton[i.val])) := fun i j hij ↦
      hDRNB_cls.strictMono_degree (a := ⟨i.val, hlen_cls.symm ▸ i.isLt⟩)
        (b := ⟨j.val, hlen_cls.symm ▸ j.isLt⟩) (Fin.lt_def.2 (Fin.lt_def.1 hij))
    exact hS_cls ▸ hstrict0
  have hS_cls' : MonomialOrder.degLex.bmRun [ξ₁, ξ₂, ξ₃, ξ₄] (bmClassicalInit (Fin 2) ℚ) = S_cls :=
    hS_cls
  rw [hS_pre] at hRGB_pre hesc_pre hQ₀_pref hlen_pre_Ξ hlen_pre htail_pre
  rw [hS_cls'] at hRGB_cls hesc_cls
  have hlen4 : S_pre.newton.length = 4 := by rw [← hlen_pre, hlen_pre_Ξ, hcard_Ξ]
  refine ⟨hN₀_DR, hRGB_pre, Finset.coe_inj.1 (hRGB_pre.eq hRGB_cls), hesc_pre.trans hesc_cls.symm,
    hlen4, ?_, hstrict_cls⟩
  -- Step 4: Refute `degLex`-monotonicity of `S_pre.newton` via `deg q₃ = 2 • e₀ ≻ e₁ = deg q₄`.
  intro hmono
  obtain ⟨Q_tail, hQ_eq⟩ := hQ₀_pref
  have hq2_eq : S_pre.newton[2]'(by omega) = q₃ := by
    simpa [hQ_eq] using (show (Q₀ ++ Q_tail)[2]'(by simp [Q₀]) = q₃ by simp [Q₀])
  have hpiv0_len : pivots₀.length = 3 := rfl
  have h3_bound : pivots₀.length + 0 < S_pre.newton.length := by rw [hpiv0_len, hlen4]; omega
  have h3_mem := htail_pre 0 h3_bound
  set d₄ := MonomialOrder.degLex.degree (S_pre.newton[3]'(by omega))
  have hd₄_eq_tail :
      MonomialOrder.degLex.degree (S_pre.newton[pivots₀.length + 0]'h3_bound) = d₄ := rfl
  have hd₄_std : d₄ ∈ MonomialOrder.degLex.standardMonomialsFinset Ξ := hd₄_eq_tail ▸ h3_mem.2
  have hd₄_not_N₀ : d₄ ∉ N₀ := hd₄_eq_tail ▸ h3_mem.1
  have hstd_eq : MonomialOrder.degLex.standardMonomialsFinset Ξ = insert d₄ N₀ := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.2
      ⟨hd₄_std, hN₀_eq_std ▸ MonomialOrder.degLex.standardMonomialsFinset_mono hΞ'_sub⟩) ?_).symm
    rw [MonomialOrder.degLex.card_standardMonomialsFinset, hcard_Ξ,
      Finset.card_insert_of_notMem hd₄_not_N₀, hcard_N₀]
  have hd₄_eq_e1 : d₄ = e₁ := trace_fourth_std_eq_e1 hd₄_std hstd_eq
  have hlt_23 := hmono (a := ⟨2, by omega⟩) (b := ⟨3, by omega⟩) (by simp [Fin.lt_def])
  dsimp only at hlt_23
  rw [hq2_eq, degLex_degree_trace_q3,
    show MonomialOrder.degLex.degree (S_pre.newton[3]'(by omega)) = e₁ from hd₄_eq_e1] at hlt_23
  have he1_lt_2e0 : e₁ ≺[MonomialOrder.degLex] (2 • e₀) :=
    (MonomialOrder.degLex_single_lt_iff.2 Fin.zero_lt_one).trans_le
      (MonomialOrder.degLex.toSyn_monotone fun i ↦ by fin_cases i <;> simp [e₀])
  exact not_lt_of_gt he1_lt_2e0 hlt_23

end WorkedTrace

end MonomialOrder
