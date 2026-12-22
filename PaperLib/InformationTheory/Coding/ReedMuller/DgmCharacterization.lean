module

public import PaperLib.InformationTheory.Coding.ReedMuller.HyperplaneSlice

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Delsarte–Goethals–MacWilliams Characterization of Minimum-Weight Codewords

This module proves the converse half and full equivalence of the Delsarte–Goethals–MacWilliams
(1970) characterization of minimum-weight codewords for generalized $q$-ary Reed–Muller codes
`TauCeti.reedMullerCode F (ν : ℤ) m` over an arbitrary finite field $F$ of cardinality
$q = \lvert F\rvert$: every nonzero codeword of minimum Hamming weight
`ReedMuller.minDistFormula q m t s` (for $\nu = t(q - 1) + s \le m(q - 1)$, $0 \le s < q - 1$)
is the evaluation of a Delsarte–Goethals–MacWilliams polynomial `ReedMuller.IsDgmMinWeightPoly`.

## Main declarations

* `ReedMuller.exists_isDgmMinWeightPoly_of_hammingNorm_eq`: converse DGM theorem showing every
  nonzero codeword of `TauCeti.reedMullerCode F (ν : ℤ) m` achieving `ReedMuller.minDistFormula`
  comes from a `ReedMuller.IsDgmMinWeightPoly` polynomial.
* `ReedMuller.mem_reedMullerCode_and_hammingNorm_eq_iff`,
  `ReedMuller.hammingNorm_eq_hammingMinDist_reedMullerCode_iff`: full bidirectional DGM
  minimum-weight characterizations for `TauCeti.reedMullerCode`.
* `ReedMuller.exists_isDgmMinWeightPoly_witness_zmod_three`: concrete minimum-weight polynomial
  witness over `ZMod 3` in two variables at order `ν = 3`.

## References

* Sudhir R. Ghorpade, Rati Ludhani, *On the Minimum Distance, Minimum Weight Codewords, and the
  Dimension of Projective Reed-Muller Codes*, arXiv:2309.10196 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

namespace ReedMuller

open Finset MvPolynomial TauCeti
open scoped BigOperators

/-! ### 1. Degree, weight, and linear-independence helpers -/

private lemma totalDegree_X_le {F : Type*} [CommSemiring F] {m : ℕ} (j : Fin m) :
    (MvPolynomial.X j : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
  cases subsingleton_or_nontrivial F
  · rw [Subsingleton.elim (MvPolynomial.X j : MvPolynomial (Fin m) F) 0]; simp
  · simp

private lemma totalDegree_finset_sum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (g : ι → MvPolynomial σ R) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)))

private lemma reduced_eval_rep {F : Type*} [Field F] [Fintype F] {m ν : ℕ}
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) m) (hc_ne : c ≠ 0) :
    ∃ f : MvPolynomial (Fin m) F, f ∈ reducedMvPolySubmodule F m ∧ f.totalDegree ≤ ν ∧
      (∀ x, MvPolynomial.eval x f = c x) ∧ f ≠ 0 := by
  classical
  refine ⟨((reducedMvPolyEvalEquiv F m).symm c).val,
    ((reducedMvPolyEvalEquiv F m).symm c).property,
    mem_reedMullerCode_iff_totalDegree_le.mp hc, fun x ↦ ?_, fun h0 ↦ hc_ne (funext fun x ↦ ?_)⟩
  · rw [← evalFuncLinearMap_apply, evalFuncLinearMap_reducedMvPolyEvalEquiv_symm]
  · rw [← evalFuncLinearMap_reducedMvPolyEvalEquiv_symm F m c, evalFuncLinearMap_apply, h0,
      map_zero]; rfl

private lemma exists_reduced_prod_X_zero_sub_C_mul {F : Type*} [Field F] [Fintype F]
    {m' ν : ℕ} {c : (Fin (m' + 1) → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc_ne : c ≠ 0) (A₀ : Finset F)
    (hA₀ : ∀ α ∈ A₀, ∀ x' : Fin m' → F, c (Fin.cons α x') = 0) :
    ∃ h : MvPolynomial (Fin (m' + 1)) F,
      h ∈ reducedMvPolySubmodule F (m' + 1) ∧ h ≠ 0 ∧ h.totalDegree + #A₀ ≤ ν ∧
        (∀ x, (∏ α ∈ A₀, (x 0 - α)) * MvPolynomial.eval x h = c x) ∧
        (∀ β (x' : Fin m' → F),
          c (Fin.cons β x') = (∏ α ∈ A₀, (β - α)) * MvPolynomial.eval x' (slicePoly h β)) := by
  classical
  obtain ⟨f, hf_red, hf_deg, hf_eval, hf_ne⟩ := reduced_eval_rep hc hc_ne
  obtain ⟨h, hh_red, hh_ne, hh_deg, hf_eq⟩ := exists_eq_prod_X_zero_sub_C_mul hf_red hf_ne A₀
    fun α hα x' ↦ (hf_eval _).trans (hA₀ α hα x')
  have hfac : ∀ x, (∏ α ∈ A₀, (x 0 - α)) * MvPolynomial.eval x h = c x := fun x ↦ by
    have hev := hf_eval x; rw [hf_eq, map_mul, MvPolynomial.eval_prod] at hev; simpa using hev
  refine ⟨h, hh_red, hh_ne, hh_deg.trans hf_deg, hfac, fun β x' ↦ ?_⟩
  rw [eval_slicePoly]; simpa using (hfac (Fin.cons β x')).symm

private lemma hammingNorm_sub_le {F ι : Type*} [AddGroup F] [Fintype ι] [DecidableEq F]
    (u v : ι → F) : hammingNorm (u - v) ≤ hammingNorm u + hammingNorm v := by
  classical
  have hsub : (Finset.univ.filter fun x : ι ↦ (u - v) x ≠ 0) ⊆
      (Finset.univ.filter fun x : ι ↦ u x ≠ 0) ∪ (Finset.univ.filter fun x : ι ↦ v x ≠ 0) := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    by_contra hnot; push Not at hnot; exact hx (by simp [hnot.1, hnot.2])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma hammingNorm_cons_eq_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' : ℕ} (c : (Fin (m' + 1) → F) → F) :
    hammingNorm c = ∑ β : F, hammingNorm (fun x' : Fin m' → F ↦ c (Fin.cons β x')) := by
  let S (β : F) : Finset (Fin (m' + 1) → F) :=
    (Finset.univ.filter fun x' : Fin m' → F ↦ c (Fin.cons β x') ≠ 0).image (Fin.cons β)
  have hS_card : ∀ β : F, #(S β) = hammingNorm (fun x' ↦ c (Fin.cons β x')) := fun β ↦
    Finset.card_image_of_injective _ fun _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.succ
  have hpart : (Finset.univ.filter fun x : Fin (m' + 1) → F ↦ c x ≠ 0) = Finset.univ.biUnion S := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S,
      Finset.mem_image]
    exact ⟨fun hx ↦ ⟨x 0, Fin.tail x, by simpa [Fin.cons_self_tail] using hx,
      Fin.cons_self_tail x⟩, fun ⟨_, _, hx', heq⟩ ↦ heq ▸ hx'⟩
  have hdisj : ((Finset.univ : Finset F) : Set F).PairwiseDisjoint S := by
    intro β₁ _ β₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    rintro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨x₂, -, heq⟩
    exact hne (by simpa using (congrFun heq 0).symm)
  change #(Finset.univ.filter fun x : Fin (m' + 1) → F ↦ c x ≠ 0) = _
  rw [hpart, Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl fun β _ ↦ hS_card β

private lemma hammingNorm_cons_eq_sum_compl {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' : ℕ} (c : (Fin (m' + 1) → F) → F) (A₀ : Finset F)
    (hA₀ : ∀ β ∈ A₀, ∀ x' : Fin m' → F, c (Fin.cons β x') = 0) :
    hammingNorm c = ∑ β ∈ A₀ᶜ, hammingNorm (fun x' : Fin m' → F ↦ c (Fin.cons β x')) := by
  rw [hammingNorm_cons_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset F) (· ∈ A₀ᶜ)]
  have h0 : ∑ β ∈ Finset.univ.filter (· ∉ A₀ᶜ), hammingNorm (fun x' ↦ c (Fin.cons β x')) = 0 :=
    Finset.sum_eq_zero fun β hβ ↦ by
      have hβA : β ∈ A₀ := by simpa using (Finset.mem_filter.mp hβ).2
      simp [hammingNorm, hA₀ β hβA]
  rw [h0, add_zero]; congr 1; ext β; simp

private lemma hammingNorm_slicePoly_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' : ℕ} {c : (Fin (m' + 1) → F) → F} {h : MvPolynomial (Fin (m' + 1)) F}
    (A₀ : Finset F) {β : F} (hβ : β ∈ A₀ᶜ)
    (hfac : ∀ x' : Fin m' → F,
      c (Fin.cons β x') = (∏ α ∈ A₀, (β - α)) * MvPolynomial.eval x' (slicePoly h β)) :
    hammingNorm (evalFuncLinearMap F m' (slicePoly h β)) =
      hammingNorm (fun x' : Fin m' → F ↦ c (Fin.cons β x')) := by
  have hκ_ne : (∏ α ∈ A₀, (β - α)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα ↦
    sub_ne_zero.mpr fun heq ↦ (Finset.mem_compl.mp hβ) (heq ▸ hα)
  refine Finset.card_bij (fun x' _ ↦ x')
    (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only; rw [hfac]; exact mul_ne_zero hκ_ne (by simpa using (Finset.mem_filter.mp hx').2)⟩)
    (fun _ _ _ _ h ↦ h)
    (fun x' hx' ↦ ⟨x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hnz := (Finset.mem_filter.mp hx').2
      dsimp only at hnz; rw [hfac, mul_ne_zero_iff] at hnz; simpa using hnz.2⟩, rfl⟩)

private lemma klp_quad_not_le {q k s : ℕ} (hk_pos : 1 ≤ k) (hk_lt : k < s) (hs_le : s ≤ q) :
    ¬ (q - k) * (q - (s - k)) ≤ q * (q - s) := fun hmul ↦ by
  zify [hk_lt.le, hk_lt.le.trans hs_le, hs_le, show s - k ≤ q by omega] at hmul
  nlinarith [mul_pos (show (0 : ℤ) < k by omega) (show (0 : ℤ) < (s : ℤ) - k by omega)]

private lemma isDgmMinWeightPoly_X_zero_prod {F : Type*} [Field F] [Fintype F]
    {m' s : ℕ} (hs_pos : 1 ≤ s) (A₀ : Finset F) (hA₀ : #A₀ = s) {ω₀ : F} (hω₀ : ω₀ ≠ 0)
    {f : MvPolynomial (Fin (m' + 1)) F}
    (hf : f = (∏ α ∈ A₀, (MvPolynomial.X 0 - MvPolynomial.C α)) * MvPolynomial.C ω₀) :
    IsDgmMinWeightPoly F (m' + 1) 0 s f := by
  let eω : Fin s ≃ A₀ := (Fintype.equivFinOfCardEq (by simp [hA₀])).symm
  let ω : Fin s → F := fun j ↦ (eω j).val
  have hf_dgm : f = dgmPoly (Fintype.card F) ω₀ Fin.elim0 (MvPolynomial.X 0) ω := by
    conv_lhs => rw [hf, mul_comm]
    rw [dgmPoly_def, Fin.prod_univ_zero, mul_one]; congr 1
    exact (Finset.prod_coe_sort A₀ (fun α ↦ MvPolynomial.X 0 - MvPolynomial.C α)).symm.trans
      (Equiv.prod_comp eω (fun i : A₀ ↦ MvPolynomial.X 0 - MvPolynomial.C i.val)).symm
  have hlin : LinearIndependent F (Fin.snoc (fun i : Fin 0 ↦ linearPart (Fin.elim0 i))
      (linearPart (MvPolynomial.X 0 : MvPolynomial (Fin (m' + 1)) F))) := by
    rw [Fintype.linearIndependent_iff]; intro a ha k; rw [Fin.eq_zero k]
    have happ := LinearMap.congr_fun ha (Pi.single 0 (1 : F) : Fin (m' + 1) → F)
    rw [LinearMap.sum_apply, LinearMap.zero_apply, Fin.sum_univ_castSucc,
      Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.snoc_last] at happ
    simpa using happ
  exact (isDgmMinWeightPoly_pos_iff hs_pos).mpr ⟨ω₀, Fin.elim0, MvPolynomial.X 0, ω, hω₀,
    fun i ↦ Fin.elim0 i, totalDegree_X_le 0, Subtype.coe_injective.comp eω.injective, hlin, hf_dgm⟩

private lemma linearIndependent_cons_proj_zero {F : Type*} [Field F] {m' r : ℕ}
    {ψ' : Fin r → Module.Dual F (Fin m' → F)} (hψ' : LinearIndependent F ψ') :
    let tailMap : (Fin (m' + 1) → F) →ₗ[F] (Fin m' → F) := LinearMap.funLeft F F Fin.succ
    LinearIndependent F (Fin.cons (LinearMap.proj (R := F) (0 : Fin (m' + 1)))
      (fun j ↦ (ψ' j).comp tailMap)) := by
  intro tailMap; rw [Fintype.linearIndependent_iff]; intro g hg k
  have hg0 : g 0 = 0 := by
    have happ := LinearMap.congr_fun hg (Pi.single 0 1)
    rw [LinearMap.sum_apply, LinearMap.zero_apply, Fin.sum_univ_succ] at happ
    simp only [LinearMap.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ] at happ
    rw [Finset.sum_eq_zero (fun j _ ↦ by
      have htail : tailMap (Pi.single 0 (1 : F)) = 0 := funext fun _ ↦ by simp [tailMap]
      simp [htail]), add_zero] at happ
    simpa using happ
  refine Fin.cases hg0 (fun j ↦ ?_) k
  refine Fintype.linearIndependent_iff.mp hψ' (fun i ↦ g i.succ) (LinearMap.ext fun y' ↦ ?_) j
  have happ := LinearMap.congr_fun hg (Fin.cons 0 y')
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Fin.sum_univ_succ] at happ
  simpa [hg0, show tailMap (Fin.cons 0 y') = y' from funext fun _ ↦ rfl] using happ

private lemma prod_one_sub_pow_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {t : ℕ} (v : Fin t → F) :
    (∏ i : Fin t, (1 - v i ^ (Fintype.card F - 1))) =
      if ∀ i : Fin t, v i = 0 then (1 : F) else 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_cases hall : ∀ i : Fin t, v i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    exact Finset.prod_eq_one fun i _ ↦ by
      simp [hall i, zero_pow (by omega : Fintype.card F - 1 ≠ 0)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]; push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [FiniteField.pow_card_sub_one_eq_one _ hi₀, sub_self])

/-! ### 2. Single-hyperplane reduction and base/degree-0 cases -/

private lemma exists_dgm_of_supported_in_hyperplane {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m' ν t s : ℕ} (ht_pos : 1 ≤ t) (htm' : t ≤ m')
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin (m' + 1) → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc_wt : hammingNorm c = (Fintype.card F - s) * Fintype.card F ^ (m' - t))
    (ih : ∀ {ν' t' s' : ℕ}, ν' ≤ m' * (Fintype.card F - 1) →
      ν' = t' * (Fintype.card F - 1) + s' → s' < Fintype.card F - 1 →
      ∀ {c' : (Fin m' → F) → F}, c' ∈ reedMullerCode F (ν' : ℤ) m' → c' ≠ 0 →
        hammingNorm c' = minDistFormula (Fintype.card F) m' t' s' →
        ∃ g : MvPolynomial (Fin m') F, IsDgmMinWeightPoly F m' t' s' g ∧
          evalFuncLinearMap F m' g = c')
    {φ : Module.Dual F (Fin (m' + 1) → F)} (hφ : φ ≠ 0) (c₀ : F)
    (hsupp : ∀ x : Fin (m' + 1) → F, c x ≠ 0 → φ x = c₀) :
    ∃ f : MvPolynomial (Fin (m' + 1)) F,
      IsDgmMinWeightPoly F (m' + 1) t s f ∧ evalFuncLinearMap F (m' + 1) f = c := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq_proj_zero hφ
  let c₁ : (Fin (m' + 1) → F) → F := fun x ↦ c (A x + 0)
  obtain ⟨hc₁_mem, hc₁_wt_eq⟩ := comp_affine_mem_and_hammingNorm A 0 hc
  have hc₁_wt : hammingNorm c₁ = (Fintype.card F - s) * Fintype.card F ^ (m' - t) :=
    hc₁_wt_eq.trans hc_wt
  have hc₁_ne : c₁ ≠ 0 := hammingNorm_pos_iff.mp
    (hc₁_wt ▸ Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hc₁_supp : ∀ x : Fin (m' + 1) → F, c₁ x ≠ 0 → x 0 = c₀ := fun x hx ↦ by
    rw [← hA x]; exact hsupp (A x) (by simpa [c₁] using hx)
  let A₀ : Finset F := ({c₀} : Finset F)ᶜ
  have hA₀_card : #A₀ = Fintype.card F - 1 := by rw [Finset.card_compl, Finset.card_singleton]
  obtain ⟨h, hh_red, -, hh_deg, -, hslice⟩ := exists_reduced_prod_X_zero_sub_C_mul hc₁_mem hc₁_ne A₀
    fun α hα x' ↦ by
      by_contra hnz; exact (Finset.mem_compl.mp hα) (Finset.mem_singleton.mpr (hc₁_supp _ hnz))
  let ν' : ℕ := (t - 1) * (Fintype.card F - 1) + s
  have hh_deg_le : h.totalDegree ≤ ν' := by
    have hmul : t * (Fintype.card F - 1) =
        (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
    omega
  obtain ⟨_, hhc₀_deg, _⟩ := slicePoly_mem_and_eval hh_red c₀
  let κ : F := ∏ α ∈ A₀, (c₀ - α)
  let c' : (Fin m' → F) → F := fun x' ↦ c₁ (Fin.cons c₀ x')
  have hc'_eval : evalFuncLinearMap F m' (MvPolynomial.C κ * slicePoly h c₀) = c' := by
    ext x'; rw [evalFuncLinearMap_apply, map_mul, MvPolynomial.eval_C, (hslice c₀ x').symm]
  have hc'_mem : c' ∈ reedMullerCode F (ν' : ℤ) m' := by
    rw [← hc'_eval]
    refine eval_mem_reedMullerCode_of_totalDegree_le F ((MvPolynomial.totalDegree_mul _ _).trans ?_)
    rw [MvPolynomial.totalDegree_C, zero_add]; exact hhc₀_deg.trans hh_deg_le
  have hc'_wt : hammingNorm c' = (Fintype.card F - s) * Fintype.card F ^ (m' - t) := by
    rw [← hc₁_wt]
    exact Finset.card_bij (fun x' _ ↦ Fin.cons c₀ x')
      (fun x' hx' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2⟩)
      (fun _ _ _ _ h ↦ funext fun j ↦ by simpa using congrFun h j.succ)
      (fun x hx ↦ ⟨Fin.tail x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hx0 := hc₁_supp x (Finset.mem_filter.mp hx).2
        have hxt : Fin.cons c₀ (Fin.tail x) = x := by rw [← hx0, Fin.cons_self_tail]
        simpa [c', hxt] using (Finset.mem_filter.mp hx).2⟩, by
        have hx0 := hc₁_supp x (Finset.mem_filter.mp hx).2; rw [← hx0, Fin.cons_self_tail]⟩)
  have ht1_lt : t - 1 < m' := by omega
  have hν'_le : ν' ≤ m' * (Fintype.card F - 1) := by
    have := Nat.mul_le_mul_right (Fintype.card F - 1) htm'
    have : (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) = t * (Fintype.card F - 1) := by
      conv_rhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
    omega
  have hc'_ne : c' ≠ 0 := hammingNorm_pos_iff.mp
    (hc'_wt ▸ Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  have hc'_min : hammingNorm c' = minDistFormula (Fintype.card F) m' (t - 1) s := by
    rw [hc'_wt, minDistFormula_of_lt ht1_lt, show m' - (t - 1) - 1 = m' - t by omega]
  obtain ⟨g', hg'_dgm, hg'_eval⟩ := ih hν'_le rfl hs hc'_mem hc'_ne hc'_min
  rcases isDgmMinWeightPoly_iff.mp hg'_dgm with
    ⟨ω₀, ℓ', ℓ'_ex, ω, hω₀, hdeg', hinj, hlin', rfl⟩
  let tailMap : (Fin (m' + 1) → F) →ₗ[F] (Fin m' → F) := LinearMap.funLeft F F Fin.succ
  let eFin : Fin ((t - 1) + 1) ≃ Fin t := finCongr (by omega)
  let ℓ_lift : Fin t → MvPolynomial (Fin (m' + 1)) F := fun i ↦
    @Fin.cons _ (fun _ ↦ MvPolynomial (Fin (m' + 1)) F)
      (MvPolynomial.X 0 - MvPolynomial.C c₀)
      (fun j ↦ tailMap.toAffineMap.compMvPolynomial (ℓ' j)) (eFin.symm i)
  let ℓ_ex_lift : MvPolynomial (Fin (m' + 1)) F := tailMap.toAffineMap.compMvPolynomial ℓ'_ex
  let g₁ : MvPolynomial (Fin (m' + 1)) F := dgmPoly (Fintype.card F) ω₀ ℓ_lift ℓ_ex_lift ω
  have hdeg_X0 : (MvPolynomial.X 0 - MvPolynomial.C c₀ :
      MvPolynomial (Fin (m' + 1)) F).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (totalDegree_X_le 0) (by simp))
  have hlin_X0 : linearPart (MvPolynomial.X 0 - MvPolynomial.C c₀ :
      MvPolynomial (Fin (m' + 1)) F) = LinearMap.proj 0 := by simp
  have hdeg_lift : ∀ i : Fin t, (ℓ_lift i).totalDegree ≤ 1 := fun i ↦ by
    dsimp only [ℓ_lift]
    exact Fin.cases hdeg_X0
      (fun j ↦ (totalDegree_compMvPolynomial_le tailMap.toAffineMap (ℓ' j)).trans (hdeg' j))
      (eFin.symm i)
  have hg₁_dgm : IsDgmMinWeightPoly F (m' + 1) t s g₁ := by
    refine isDgmMinWeightPoly_iff.mpr ⟨ω₀, ℓ_lift, ℓ_ex_lift, ω, hω₀, hdeg_lift, hinj, ?_, rfl⟩
    by_cases hs0 : s = 0
    · subst hs0; simp only [↓reduceIte] at hlin' ⊢
      have hcomp_eq : (fun i : Fin t ↦ linearPart (ℓ_lift i)) =
          (Fin.cons (LinearMap.proj (R := F) (0 : Fin (m' + 1))) fun j ↦
            (linearPart (ℓ' j)).comp tailMap) ∘ eFin.symm := by
        funext i; dsimp only [Function.comp_apply, ℓ_lift]
        exact Fin.cases hlin_X0
          (fun j ↦ linearPart_compMvPolynomial tailMap.toAffineMap (hdeg' j)) (eFin.symm i)
      rw [hcomp_eq]
      exact (linearIndependent_equiv eFin.symm).mpr (linearIndependent_cons_proj_zero hlin')
    · simp only [hs0, ↓reduceIte] at hlin' ⊢
      refine ⟨(totalDegree_compMvPolynomial_le tailMap.toAffineMap ℓ'_ex).trans hlin'.1, ?_⟩
      let eFin1 : Fin ((t - 1) + 1 + 1) ≃ Fin (t + 1) := finCongr (by omega)
      have hcomp_eq : Fin.snoc (fun i ↦ linearPart (ℓ_lift i)) (linearPart ℓ_ex_lift) =
          (Fin.cons (LinearMap.proj (R := F) (0 : Fin (m' + 1)))
            (fun j : Fin ((t - 1) + 1) ↦ (@Fin.snoc _ (fun _ ↦ Module.Dual F (Fin m' → F))
              (fun i ↦ linearPart (ℓ' i)) (linearPart ℓ'_ex) j).comp tailMap)) ∘
            eFin1.symm := by
        funext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · rw [Function.comp_apply, show eFin1.symm (Fin.last t) = Fin.succ (Fin.last (t - 1)) from
            Fin.ext (by simp [eFin1])]
          simp [ℓ_ex_lift, linearPart_compMvPolynomial tailMap.toAffineMap hlin'.1]
        · by_cases hi0 : i.val = 0
          · rw [Function.comp_apply,
              show eFin1.symm i.castSucc = 0 from Fin.ext (by simp [eFin1, hi0]),
              Fin.snoc_castSucc, Fin.cons_zero]
            simp [ℓ_lift, show eFin.symm i = 0 from Fin.ext (by simp [eFin, hi0]), hlin_X0]
          · let j : Fin (t - 1) := ⟨i.val - 1, by omega⟩
            rw [Function.comp_apply, show eFin1.symm i.castSucc = j.castSucc.succ from
              Fin.ext (by simp [eFin1, j]; omega), Fin.snoc_castSucc, Fin.cons_succ]
            simp [ℓ_lift, show eFin.symm i = j.succ from Fin.ext (by simp [eFin, j]; omega),
              linearPart_compMvPolynomial tailMap.toAffineMap (hdeg' j)]
      rw [hcomp_eq]
      exact (linearIndependent_equiv eFin1.symm).mpr (linearIndependent_cons_proj_zero hlin'.2)
  have hg₁_eval : evalFuncLinearMap F (m' + 1) g₁ = c₁ := by
    ext x; rw [evalFuncLinearMap_apply]; dsimp only [g₁]; rw [eval_dgmPoly, ← Equiv.prod_comp eFin]
    have htail_eq : tailMap.toAffineMap x = Fin.tail x := rfl
    rw [Fin.prod_univ_succ, show MvPolynomial.eval x (ℓ_lift (eFin 0)) = x 0 - c₀ by simp [ℓ_lift],
      show (∏ j : Fin (t - 1),
          (1 - MvPolynomial.eval x (ℓ_lift (eFin j.succ)) ^ (Fintype.card F - 1))) =
          ∏ j : Fin (t - 1),
            (1 - MvPolynomial.eval (Fin.tail x) (ℓ' j) ^ (Fintype.card F - 1)) from
        Finset.prod_congr rfl fun j _ ↦ by
          simp [ℓ_lift, AffineMap.eval_compMvPolynomial, htail_eq],
      show MvPolynomial.eval x ℓ_ex_lift = MvPolynomial.eval (Fin.tail x) ℓ'_ex by
        simp [ℓ_ex_lift, AffineMap.eval_compMvPolynomial, htail_eq],
      show ω₀ * ((1 - (x 0 - c₀) ^ (Fintype.card F - 1)) *
        ∏ j : Fin (t - 1), (1 - MvPolynomial.eval (Fin.tail x) (ℓ' j) ^ (Fintype.card F - 1))) *
        (∏ j : Fin s, (MvPolynomial.eval (Fin.tail x) ℓ'_ex - ω j)) =
        (1 - (x 0 - c₀) ^ (Fintype.card F - 1)) *
          MvPolynomial.eval (Fin.tail x) (dgmPoly (Fintype.card F) ω₀ ℓ' ℓ'_ex ω) by
      rw [eval_dgmPoly]; ring,
      show MvPolynomial.eval (Fin.tail x) (dgmPoly (Fintype.card F) ω₀ ℓ' ℓ'_ex ω) =
        c₁ (Fin.cons c₀ (Fin.tail x)) by rw [← evalFuncLinearMap_apply, hg'_eval]]
    by_cases hx0 : x 0 = c₀
    · rw [hx0, sub_self, zero_pow (by omega), sub_zero, one_mul, ← hx0, Fin.cons_self_tail]
    · rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hx0), sub_self, zero_mul]
      by_contra hnz; exact hx0 (hc₁_supp x (Ne.symm hnz))
  exact exists_dgm_pullback_affine A 0 hg₁_dgm hg₁_eval

private lemma exists_dgm_of_t_eq_m {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} {c : (Fin m → F) → F} (hc_wt : hammingNorm c = 1) :
    ∃ f : MvPolynomial (Fin m) F,
      IsDgmMinWeightPoly F m m 0 f ∧ evalFuncLinearMap F m f = c := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hc_wt
  let c₁ : (Fin m → F) → F := fun x ↦ c (LinearEquiv.refl F _ x + x₀)
  have hc₁_zero : c₁ 0 ≠ 0 := by
    have hx₀_in : x₀ ∈ Finset.univ.filter (fun x : Fin m → F ↦ c x ≠ 0) := by
      rw [hx₀]; exact Finset.mem_singleton_self x₀
    simpa [c₁] using (Finset.mem_filter.mp hx₀_in).2
  have hc₁_eq_zero : ∀ x : Fin m → F, x ≠ 0 → c₁ x = 0 := fun x hx ↦ by
    by_contra hnz
    have hin : x + x₀ ∈ ({x₀} : Finset (Fin m → F)) :=
      hx₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
    exact hx (add_right_cancel ((Finset.mem_singleton.mp hin).trans (zero_add x₀).symm))
  let g₁ : MvPolynomial (Fin m) F :=
    MvPolynomial.C (c₁ 0) * ∏ i : Fin m, (1 - MvPolynomial.X i ^ (Fintype.card F - 1))
  have hlin : LinearIndependent F (fun i : Fin m ↦ linearPart (MvPolynomial.X i :
      MvPolynomial (Fin m) F)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha j
    simpa [LinearMap.sum_apply, Pi.single_apply] using LinearMap.congr_fun ha (Pi.single j 1)
  have hg₁_dgm : IsDgmMinWeightPoly F m m 0 g₁ :=
    isDgmMinWeightPoly_zero_iff.mpr ⟨c₁ 0, MvPolynomial.X, hc₁_zero, totalDegree_X_le, hlin, rfl⟩
  have hg₁_eval : evalFuncLinearMap F m g₁ = c₁ := by
    ext x; simp only [evalFuncLinearMap_apply, g₁, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_prod, map_sub, map_one, map_pow, MvPolynomial.eval_X,
      prod_one_sub_pow_eq_ite]
    split_ifs with hx
    · rw [show x = 0 from funext hx, mul_one]
    · rw [mul_zero, hc₁_eq_zero x fun h0 ↦ hx fun i ↦ congrFun h0 i]
  exact exists_dgm_pullback_affine (LinearEquiv.refl F _) x₀ hg₁_dgm hg₁_eval

private lemma exists_dgm_of_t_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m s : ℕ} (hs_le : s ≤ m * (Fintype.card F - 1)) (hs : s < Fintype.card F - 1)
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (s : ℤ) m) (hc_ne : c ≠ 0)
    (hc_wt : hammingNorm c = minDistFormula (Fintype.card F) m 0 s) :
    ∃ f : MvPolynomial (Fin m) F,
      IsDgmMinWeightPoly F m 0 s f ∧ evalFuncLinearMap F m f = c := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases eq_or_ne s 0 with rfl | hs_pos
  · obtain ⟨f₀, -, hf₀_deg, hf₀_eval, -⟩ := reduced_eval_rep hc hc_ne
    have hf₀_C : f₀ = MvPolynomial.C (f₀.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hf₀_deg)
    have hc_const : ∀ x : Fin m → F, c x = f₀.coeff 0 := fun x ↦ by
      conv_lhs => rw [← hf₀_eval x, hf₀_C, MvPolynomial.eval_C]
    have hcoeff_ne : f₀.coeff 0 ≠ 0 := fun h0 ↦ hc_ne (funext fun x ↦ (hc_const x).trans h0)
    refine ⟨MvPolynomial.C (f₀.coeff 0), isDgmMinWeightPoly_zero_iff.mpr
      ⟨f₀.coeff 0, Fin.elim0, hcoeff_ne, fun i ↦ Fin.elim0 i, linearIndependent_empty_type,
        by simp⟩, funext fun x ↦ by simp [evalFuncLinearMap_apply, hc_const x]⟩
  · cases m with
    | zero => exfalso; omega
    | succ m' =>
      have hwt_m : hammingNorm c = (Fintype.card F - s) * Fintype.card F ^ m' := by
        simpa [minDistFormula_of_lt (Nat.zero_lt_succ m')] using hc_wt
      rcases eq_or_ne m' 0 with rfl | hm'
      · let A₀ : Finset F := Finset.univ.filter fun α : F ↦ c (fun _ ↦ α) = 0
        have hcomp_card : #A₀ᶜ = Fintype.card F - s := by
          rw [Nat.pow_zero, mul_one] at hwt_m; rw [← hwt_m]
          exact Finset.card_bij (fun α _ _ ↦ α)
            (fun α hα ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦
              Finset.mem_compl.mp hα (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)⟩)
            (fun _ _ _ _ h ↦ congrFun h 0)
            (fun x hx ↦ ⟨x 0, Finset.mem_compl.mpr fun h0 ↦ (Finset.mem_filter.mp hx).2 <| by
              rw [show x = fun _ ↦ x 0 from funext fun j ↦ by rw [Fin.eq_zero j]]
              exact (Finset.mem_filter.mp h0).2, funext fun j ↦ by rw [Fin.eq_zero j]⟩)
        have hA₀_card : #A₀ = s := by rw [Finset.card_compl] at hcomp_card; omega
        obtain ⟨f, hf_red, hf_deg, hf_eval, hf_ne⟩ := reduced_eval_rep hc hc_ne
        obtain ⟨h, -, hh_ne, hh_deg, hf_eq⟩ := exists_eq_prod_X_zero_sub_C_mul hf_red hf_ne A₀
          fun α hα x' ↦ by
            rw [hf_eval, show Fin.cons α x' = fun _ ↦ α from
              funext fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j]
            exact (Finset.mem_filter.mp hα).2
        have hh_C : h = MvPolynomial.C (h.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
        have hω₀_ne : h.coeff 0 ≠ 0 := fun h0 ↦ hh_ne (by rw [hh_C, h0, map_zero])
        exact ⟨f, isDgmMinWeightPoly_X_zero_prod (Nat.pos_of_ne_zero hs_pos) A₀ hA₀_card hω₀_ne
          (hf_eq.trans (congrArg _ hh_C)), funext fun x ↦ by rw [evalFuncLinearMap_apply, hf_eval]⟩
      · have hm'_ge : 1 ≤ m' := Nat.pos_of_ne_zero hm'
        obtain ⟨φ, α₀, hφ_ne, hφ_disj⟩ := exists_empty_hyperplane_slice hm'_ge
          (Nat.pos_of_ne_zero hs_pos) (Nat.zero_le m') (by simp) hs hc hwt_m
        obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq_proj_zero hφ_ne
        let c₁ : (Fin (m' + 1) → F) → F := fun x ↦ c (A x + 0)
        obtain ⟨hc₁_mem, hc₁_wt_eq⟩ := comp_affine_mem_and_hammingNorm A 0 hc
        have hc₁_wt : hammingNorm c₁ = (Fintype.card F - s) * Fintype.card F ^ m' :=
          hc₁_wt_eq.trans hwt_m
        have hc₁_ne : c₁ ≠ 0 := hammingNorm_pos_iff.mp
          (hc₁_wt ▸ Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        obtain ⟨f₁, hf₁_red, hf₁_deg, hf₁_eval, hf₁_ne⟩ := reduced_eval_rep hc₁_mem hc₁_ne
        let A₀ : Finset F :=
          Finset.univ.filter fun β : F ↦ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0
        have hA₀_pos : 1 ≤ #A₀ := Finset.card_pos.mpr ⟨α₀, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun x' ↦ by
            by_contra hnz; exact hφ_disj (A (Fin.cons α₀ x')) (by simpa [c₁] using hnz)
              (by simpa using hA (Fin.cons α₀ x'))⟩⟩
        obtain ⟨h, hh_red, hh_ne, hh_deg, hf₁_eq⟩ :=
          exists_eq_prod_X_zero_sub_C_mul hf₁_red hf₁_ne A₀
            fun α hα x' ↦ (hf₁_eval _).trans ((Finset.mem_filter.mp hα).2 x')
        have hA₀_le_s : #A₀ ≤ s := by omega
        have hsum_lb : #A₀ᶜ * ((Fintype.card F - (s - #A₀)) * Fintype.card F ^ (m' - 1)) ≤
            hammingNorm c₁ := by
          rw [hammingNorm_cons_eq_sum_compl c₁ A₀ fun β hβ ↦ (Finset.mem_filter.mp hβ).2,
            ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun β hβ ↦ ?_
          have hβ_not : ¬ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0 := by simpa [A₀] using hβ
          obtain ⟨-, hhβ_deg, hhβ_eval⟩ := slicePoly_mem_and_eval hh_red β
          have hslice_eq : ∀ x' : Fin m' → F, c₁ (Fin.cons β x') =
              (∏ α ∈ A₀, (β - α)) * MvPolynomial.eval x' (slicePoly h β) := fun x' ↦ by
            dsimp only [c₁]; rw [← hf₁_eval, hf₁_eq, map_mul, MvPolynomial.eval_prod, hhβ_eval]
            congr 1; exact Finset.prod_congr rfl fun α _ ↦ by simp
          have hhβ_ne : slicePoly h β ≠ 0 := fun h0 ↦ hβ_not fun x' ↦ by simp [hslice_eq x', h0]
          have hlb := le_hammingNorm_evalFuncLinearMap_of_lt_card hm'_ge
            (show s - #A₀ < Fintype.card F by omega) hhβ_ne (by omega)
          rwa [hammingNorm_slicePoly_eq A₀ hβ hslice_eq] at hlb
        rw [hc₁_wt, show Fintype.card F ^ m' = Fintype.card F * Fintype.card F ^ (m' - 1) by
            conv_lhs => rw [show m' = (m' - 1) + 1 by omega, pow_succ'],
          Finset.card_compl, ← mul_assoc, ← mul_assoc,
          mul_comm (Fintype.card F - s) (Fintype.card F)] at hsum_lb
        have hA₀_eq : #A₀ = s := by
          by_contra hne
          exact klp_quad_not_le hA₀_pos (lt_of_le_of_ne hA₀_le_s hne) (by omega)
            (Nat.le_of_mul_le_mul_right hsum_lb (Nat.pow_pos (by omega)))
        have hh_C : h = MvPolynomial.C (h.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega)
        have hω₀_ne : h.coeff 0 ≠ 0 := fun h0 ↦ hh_ne (by rw [hh_C, h0, map_zero])
        exact exists_dgm_pullback_affine A 0 (isDgmMinWeightPoly_X_zero_prod
          (Nat.pos_of_ne_zero hs_pos) A₀ hA₀_eq hω₀_ne (hf₁_eq.trans (congrArg _ hh_C)))
          (funext fun x ↦ by rw [evalFuncLinearMap_apply, hf₁_eval])

/-! ### 3. Slice-polynomial invariance and coefficient extraction for `1 ≤ t ≤ m'` -/

private lemma slicePoly_sub_totalDegree_le {F : Type*} [CommRing F] {m' D : ℕ}
    {h : MvPolynomial (Fin (m' + 1)) F} (hh_deg : h.totalDegree ≤ D) (β β₀ : F) :
    (slicePoly h β - slicePoly h β₀).totalDegree ≤ D - 1 := by
  let P := MvPolynomial.finSuccEquiv F m' h
  have hrep : ∀ γ : F, slicePoly h γ =
      (∑ k ∈ Finset.range P.natDegree, γ ^ (k + 1) • P.coeff (k + 1)) + P.coeff 0 := fun γ ↦ by
    rw [slicePoly_def, Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← map_pow, mul_comm, ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
  rw [hrep β, hrep β₀, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine totalDegree_finset_sum_le (Finset.range P.natDegree) _ (D - 1) fun k _ ↦ ?_
  rw [← sub_smul]; refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  by_cases h0 : P.coeff (k + 1) = 0
  · simp [h0]
  · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h (k + 1) h0
    change (P.coeff (k + 1)).totalDegree + (k + 1) ≤ h.totalDegree at hle; omega

private lemma constVAdd_smul_eq_self_of_prefix_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m' t : ℕ} (hq3 : 3 ≤ Fintype.card F) (ht_pos : 1 ≤ t) (htm' : t ≤ m')
    {g g₀ : MvPolynomial (Fin m') F} (hg_red : g ∈ reducedMvPolySubmodule F m')
    (hg_deg : g.totalDegree ≤ t * (Fintype.card F - 1))
    (hg_wt : hammingNorm (evalFuncLinearMap F m' g) = Fintype.card F ^ (m' - t))
    (hdiff_deg : (g - g₀).totalDegree ≤ t * (Fintype.card F - 1) - 1)
    {w : Fin m' → F} (hw_zero : ∀ i : Fin t, w ⟨i.val, i.isLt.trans_le htm'⟩ = 0)
    (hg₀_inv : AffineEquiv.constVAdd F (Fin m' → F) w • g₀ = g₀) :
    AffineEquiv.constVAdd F (Fin m' → F) w • g = g := by
  rcases eq_or_lt_of_le htm' with rfl | ht_lt
  · have hw0 : w = 0 := funext hw_zero; rw [hw0]
    exact (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (constVAdd_smul_mem_reduced 0 hg_red)
      (by ext x; simp)).trans (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hg_red rfl).symm
  · let Δ := AffineEquiv.constVAdd F (Fin m' → F) w • g - g
    have hΔ_eq : Δ = AffineEquiv.constVAdd F (Fin m' → F) w • (g - g₀) - (g - g₀) := by
      rw [smul_sub, hg₀_inv]; ring
    have hΔ_deg : Δ.totalDegree ≤ t * (Fintype.card F - 1) - 2 := by
      rw [hΔ_eq]; refine totalDegree_constVAdd_smul_sub_le w ?_
      have : 1 * 2 ≤ t * (Fintype.card F - 1) := Nat.mul_le_mul ht_pos (by omega); omega
    have hΔ_red : Δ ∈ reducedMvPolySubmodule F m' :=
      Submodule.sub_mem _ (constVAdd_smul_mem_reduced w hg_red) hg_red
    have hΔ_wt_le : hammingNorm (evalFuncLinearMap F m' Δ) ≤ 2 * Fintype.card F ^ (m' - t) := by
      have heval_sub : evalFuncLinearMap F m' Δ =
          evalFuncLinearMap F m' (AffineEquiv.constVAdd F (Fin m' → F) w • g) -
            evalFuncLinearMap F m' g := by
        ext x; simp [Δ]
      have htr_wt : hammingNorm
            (evalFuncLinearMap F m' (AffineEquiv.constVAdd F (Fin m' → F) w • g)) =
          hammingNorm (evalFuncLinearMap F m' g) :=
        Finset.card_bij (fun x _ ↦ -w + x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [evalFuncLinearMap_apply] using (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ add_left_cancel h)
          (fun y hy ↦ ⟨w + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [evalFuncLinearMap_apply] using (Finset.mem_filter.mp hy).2⟩,
            neg_add_cancel_left w y⟩)
      rw [heval_sub]
      exact (hammingNorm_sub_le _ _).trans (by rw [htr_wt, hg_wt, two_mul])
    by_contra hΔ_ne
    have hsub_eq : t * (Fintype.card F - 1) - 2 =
        (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 3) := by
      have : t * (Fintype.card F - 1) =
          (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, Nat.succ_mul]
      omega
    have hν'_le : t * (Fintype.card F - 1) - 2 ≤ m' * (Fintype.card F - 1) :=
      (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ htm')
    have hlb := le_hammingNorm_evalFuncLinearMap hν'_le hsub_eq (by omega) hΔ_red
      (sub_ne_zero.mpr hΔ_ne) hΔ_deg
    rw [minDistFormula_of_lt (by omega), show Fintype.card F - (Fintype.card F - 3) = 3 by omega,
      show m' - (t - 1) - 1 = m' - t by omega] at hlb
    have hpow_pos : 0 < Fintype.card F ^ (m' - t) := Nat.pow_pos (by omega); nlinarith

private lemma slicePoly_eq_stdIndicatorPoly_of_translate_inv {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m' t : ℕ} (htm' : t ≤ m') {g : MvPolynomial (Fin m') F}
    (hg_red : g ∈ reducedMvPolySubmodule F m')
    (hg_wt : hammingNorm (evalFuncLinearMap F m' g) = Fintype.card F ^ (m' - t))
    (hinv : ∀ w : Fin m' → F, (∀ i : Fin t, w ⟨i.val, i.isLt.trans_le htm'⟩ = 0) →
      AffineEquiv.constVAdd F (Fin m' → F) w • g = g) :
    ∃ (c_val : F) (b : Fin t → F), c_val ≠ 0 ∧ g = stdIndicatorPoly c_val b := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let e : (Fin m' → F) → F := evalFuncLinearMap F m' g
  let π : (Fin m' → F) → (Fin t → F) := fun y i ↦ y ⟨i.val, i.isLt.trans_le htm'⟩
  let eHead : (Fin t → F) → F := fun u ↦ e (fun k ↦ if hk : k.val < t then u ⟨k.val, hk⟩ else 0)
  have he_eq : ∀ y : Fin m' → F, e y = eHead (π y) := fun y ↦ by
    let y₀ : Fin m' → F := fun k ↦ if hk : k.val < t then y k else 0
    have hw0 : ∀ i : Fin t, (y₀ - y) ⟨i.val, i.isLt.trans_le htm'⟩ = 0 := fun i ↦ by
      simp [y₀, i.isLt]
    have htr := congrArg (fun p ↦ MvPolynomial.eval y₀ p) (hinv (y₀ - y) hw0)
    rw [MvPolynomial.eval_constVAdd_smul, sub_sub_cancel] at htr
    simpa [e, eHead, π, y₀, evalFuncLinearMap_apply] using htr
  let F_u (u : Fin t → F) : Finset (Fin m' → F) := Finset.univ.filter fun y ↦ π y = u
  have hF_u_card : ∀ u : Fin t → F, #(F_u u) = Fintype.card F ^ (m' - t) := fun u ↦ by
    let eqv : (Fin (m' - t) → F) ≃ F_u u :=
      { toFun := fun z ↦
          ⟨fun k ↦ if hk : k.val < t then u ⟨k.val, hk⟩ else z ⟨k.val - t, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ by simp [π, i.isLt]⟩⟩
        invFun := fun y j ↦ y.val ⟨t + j.val, by omega⟩
        left_inv := fun z ↦ funext fun j ↦ by
          dsimp only; split_ifs with h
          · omega
          · exact congrArg z (Fin.ext (Nat.add_sub_cancel_left _ _))
        right_inv := fun y ↦ Subtype.ext (funext fun k ↦ by
          by_cases hk : k.val < t
          · simp [hk, ← congrFun (Finset.mem_filter.mp y.property).2 ⟨k.val, hk⟩, π]
          · simp [hk, show t + (k.val - t) = k.val by omega]) }
    rw [← Fintype.card_coe, Fintype.card_congr eqv.symm, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  let S_u : Finset (Fin t → F) := Finset.univ.filter fun u ↦ eHead u ≠ 0
  have hpart : (Finset.univ.filter fun y : Fin m' → F ↦ e y ≠ 0) = S_u.biUnion F_u := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_u, F_u,
      he_eq y]
    exact ⟨fun h ↦ ⟨π y, h, rfl⟩, fun ⟨u, hu, heq⟩ ↦ heq ▸ hu⟩
  have hdisj : (S_u : Set (Fin t → F)).PairwiseDisjoint F_u := by
    intro u₁ _ u₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    exact hne ((Finset.mem_filter.mp hy₁).2.symm.trans (Finset.mem_filter.mp hy₂).2)
  have hwt_prod : hammingNorm e = #S_u * Fintype.card F ^ (m' - t) := by
    change #(Finset.univ.filter fun y ↦ e y ≠ 0) = _
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun u _ ↦ hF_u_card u,
      Finset.sum_const, smul_eq_mul]
  have hS_u_one : #S_u = 1 := by
    have hpow_pos : 0 < Fintype.card F ^ (m' - t) := Nat.pow_pos (by omega)
    rw [hg_wt] at hwt_prod; have := hwt_prod.symm; nlinarith
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hS_u_one
  have hu₀_ne : eHead u₀ ≠ 0 :=
    (Finset.mem_filter.mp (by rw [hu₀]; exact Finset.mem_singleton_self u₀ : u₀ ∈ S_u)).2
  have heHead_eq : ∀ u : Fin t → F, eHead u = if u = u₀ then eHead u₀ else 0 := fun u ↦ by
    by_cases hu : u = u₀
    · simp [hu]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]; by_contra hnz
      have hin : u ∈ S_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      rw [hu₀, Finset.mem_singleton] at hin; exact hu hin
  have he_std : evalFuncLinearMap F m' (stdIndicatorPoly (eHead u₀) (-u₀)) = e := by
    ext y; rw [evalFuncLinearMap_apply, eval_stdIndicatorPoly htm', he_eq y, heHead_eq (π y)]
    by_cases hall : ∀ i : Fin t, y ⟨i.val, i.isLt.trans_le htm'⟩ + (-u₀) i = 0
    · have hpi : π y = u₀ := funext fun i ↦ add_neg_eq_zero.mp (hall i)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h, ite_eq_left_iff.mpr fun h ↦ absurd hpi h]
    · have hpi : π y ≠ u₀ := fun h ↦ hall fun i ↦ by have := congrFun h i; simp [π, this]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall, ite_eq_right_iff.mpr fun h ↦ absurd h hpi]
  exact ⟨eHead u₀, -u₀, hu₀_ne, (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hg_red rfl).trans
    (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (stdIndicatorPoly_mem_reduced _ _) he_std).symm⟩

private lemma coeff_dTop_slicePoly_eq {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (htm' : t ≤ m') {h : MvPolynomial (Fin (m' + 1)) F}
    (hh_deg : h.totalDegree ≤ t * (Fintype.card F - 1)) (β : F) :
    let dTop : Fin m' →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun k ↦ if k.val < t then Fintype.card F - 1 else 0
    (slicePoly h β).coeff dTop = ((MvPolynomial.finSuccEquiv F m' h).coeff 0).coeff dTop := by
  intro dTop; let P := MvPolynomial.finSuccEquiv F m' h
  have hdTop_sum : (dTop.sum fun _ r ↦ r) = t * (Fintype.card F - 1) :=
    (coeff_stdIndicatorPoly_top htm' (1 : F) (fun _ ↦ 0)).1
  rw [slicePoly_def, Polynomial.eval_eq_sum_range, Finset.sum_range_succ',
    AddMonoidAlgebra.coeff_add, add_apply, pow_zero, mul_one, MvPolynomial.coeff_sum,
    Finset.sum_eq_zero (fun k _ ↦ by
      rw [← map_pow, mul_comm, MvPolynomial.coeff_C_mul]
      by_cases h0 : (MvPolynomial.finSuccEquiv F m' h).coeff (k + 1) = 0
      · rw [h0]; simp
      · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h (k + 1) h0
        change ((MvPolynomial.finSuccEquiv F m' h).coeff (k + 1)).totalDegree + (k + 1) ≤
          h.totalDegree at hle
        exact mul_eq_zero_of_right _ (by
          by_contra hne
          have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)),
    zero_add]

private lemma coeff_dSub_slicePoly_eq {F : Type*} [Field F] [Fintype F] {m' t : ℕ}
    (hq3 : 3 ≤ Fintype.card F) (htm' : t ≤ m') (i₀ : Fin t) {h : MvPolynomial (Fin (m' + 1)) F}
    (hh_deg : h.totalDegree ≤ t * (Fintype.card F - 1)) (β : F) :
    let dSub : Fin m' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦
      if k.val = i₀.val then Fintype.card F - 2
      else if k.val < t then Fintype.card F - 1 else 0
    (slicePoly h β).coeff dSub =
      ((MvPolynomial.finSuccEquiv F m' h).coeff 0).coeff dSub +
        β * ((MvPolynomial.finSuccEquiv F m' h).coeff 1).coeff dSub := by
  intro dSub; let P := MvPolynomial.finSuccEquiv F m' h
  have hdSub_sum : (dSub.sum fun _ r ↦ r) = t * (Fintype.card F - 1) - 1 :=
    (coeff_stdIndicatorPoly_sub hq3 htm' i₀ (1 : F) (fun _ ↦ 0)).1
  have hsum_split : slicePoly h β = P.coeff 0 + MvPolynomial.C β * P.coeff 1 +
      ∑ k ∈ Finset.range P.natDegree, MvPolynomial.C (β ^ (k + 2)) * P.coeff (k + 2) := by
    rw [slicePoly_def, Polynomial.eval_eq_sum_range, Finset.sum_subset
      (Finset.range_mono (Nat.le_succ _)) (fun d _ hd ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hd),
          zero_mul])]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.zero_add, pow_zero, mul_one, pow_one, map_pow]
    rw [add_comm _ (P.coeff 0), add_comm _ (P.coeff 1 * _), ← add_assoc, mul_comm (P.coeff 1)]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]
  rw [hsum_split, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_add,
    add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_C_mul]
  rw [Finset.sum_eq_zero (fun k _ ↦ by
    by_cases h0 : P.coeff (k + 2) = 0
    · simp [h0]
    · have hle := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le h (k + 2) h0
      change (P.coeff (k + 2)).totalDegree + (k + 2) ≤ h.totalDegree at hle
      have := Nat.mul_le_mul (Fin.pos i₀) (show 2 ≤ Fintype.card F - 1 by omega)
      exact mul_eq_zero_of_right _ (by
        by_contra hne
        have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne); omega)),
    add_zero]

private lemma linearIndependent_triangular_snoc {F : Type*} [Field F] {m' t : ℕ} (htm' : t ≤ m')
    (u : Fin t → F) :
    LinearIndependent F (Fin.snoc (fun i : Fin t ↦
      (u i • LinearMap.proj (R := F) (0 : Fin (m' + 1)) +
        LinearMap.proj (R := F) ⟨i.val + 1, by omega⟩ : Module.Dual F (Fin (m' + 1) → F)))
      (LinearMap.proj (R := F) (0 : Fin (m' + 1)) : Module.Dual F (Fin (m' + 1) → F))) := by
  rw [Fintype.linearIndependent_iff]; intro a ha k
  have ha_i : ∀ i : Fin t, a i.castSucc = 0 := fun i ↦ by
    let idx : Fin (m' + 1) := ⟨i.val + 1, by omega⟩
    have hidx0 : (0 : Fin (m' + 1)) ≠ idx := by simp [idx, Fin.ext_iff]
    have happ := LinearMap.congr_fun ha (Pi.single idx (1 : F))
    rw [LinearMap.sum_apply, LinearMap.zero_apply, Fin.sum_univ_castSucc, Fin.snoc_last] at happ
    simp only [Fin.snoc_castSucc, LinearMap.smul_apply, smul_eq_mul, LinearMap.add_apply,
      LinearMap.proj_apply, Pi.single_eq_of_ne (M := fun _ ↦ F) hidx0 (1 : F), mul_zero,
      zero_add] at happ
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [Pi.single_eq_of_ne (M := fun _ ↦ F)
          (fun h ↦ hji (Fin.ext (by simpa [idx, Fin.ext_iff] using h))) (1 : F), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), add_zero] at happ
    rw [show (⟨i.val + 1, by omega⟩ : Fin (m' + 1)) = idx from rfl,
      Pi.single_eq_same (M := fun _ ↦ F), mul_one] at happ
    exact happ
  refine Fin.lastCases ?_ (fun i ↦ ha_i i) k
  have happ := LinearMap.congr_fun ha (Pi.single (0 : Fin (m' + 1)) (1 : F))
  rw [LinearMap.sum_apply, LinearMap.zero_apply, Fin.sum_univ_castSucc, Fin.snoc_last] at happ
  simp only [Fin.snoc_castSucc, LinearMap.smul_apply, smul_eq_mul] at happ
  rw [Finset.sum_eq_zero (fun i _ ↦ by rw [ha_i i, zero_mul]), zero_add, LinearMap.proj_apply,
    Pi.single_eq_same, mul_one] at happ
  exact happ

/-! ### 4. Main inductive step (`1 ≤ t ≤ m'`) and DGM characterization theorems -/

private lemma exists_dgm_slice_card_eq_s {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' ν t s : ℕ} (ht_pos : 1 ≤ t) (htm' : t ≤ m')
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c₁ : (Fin (m' + 1) → F) → F} (hc₁_mem : c₁ ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc₁_wt : hammingNorm c₁ = (Fintype.card F - s) * Fintype.card F ^ (m' - t))
    (hc₁_ne : c₁ ≠ 0) (A₀ : Finset F)
    (hA₀_mem : ∀ β : F, β ∈ A₀ ↔ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0)
    (hA₀_pos : 1 ≤ #A₀) (hA₀_le_q2 : #A₀ < Fintype.card F - 1) :
    #A₀ = s ∧
      ∀ β ∈ A₀ᶜ, hammingNorm (fun x' : Fin m' → F ↦ c₁ (Fin.cons β x')) =
        Fintype.card F ^ (m' - t) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨h, hh_red, -, hh_deg, -, hslice_fac⟩ := exists_reduced_prod_X_zero_sub_C_mul
    hc₁_mem hc₁_ne A₀ fun α hα ↦ (hA₀_mem α).mp hα
  have hslice_wt_deg : ∀ β ∈ A₀ᶜ, ∃ hβ : MvPolynomial (Fin m') F,
      hβ ∈ reducedMvPolySubmodule F m' ∧ hβ ≠ 0 ∧ hβ.totalDegree ≤ ν - #A₀ ∧
        hammingNorm (evalFuncLinearMap F m' hβ) =
          hammingNorm (fun x' : Fin m' → F ↦ c₁ (Fin.cons β x')) := fun β hβ ↦ by
    have hβ_not : ¬ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0 :=
      mt (hA₀_mem β).mpr (Finset.mem_compl.mp hβ)
    obtain ⟨hhβ_red, hhβ_deg, _⟩ := slicePoly_mem_and_eval hh_red β
    have hhβ_ne : slicePoly h β ≠ 0 := fun h0 ↦ hβ_not fun x' ↦ by simp [hslice_fac β x', h0]
    exact ⟨slicePoly h β, hhβ_red, hhβ_ne, hhβ_deg.trans (by omega),
      hammingNorm_slicePoly_eq A₀ hβ (hslice_fac β)⟩
  have hsum_c₁ : hammingNorm c₁ = ∑ β ∈ A₀ᶜ, hammingNorm (fun x' ↦ c₁ (Fin.cons β x')) :=
    hammingNorm_cons_eq_sum_compl c₁ A₀ fun β hβ ↦ (hA₀_mem β).mp hβ
  have hA₀_not_lt : ¬ #A₀ < s := by
    intro hk_lt
    have hslice_ge : ∀ β ∈ A₀ᶜ, minDistFormula (Fintype.card F) m' t (s - #A₀) ≤
        hammingNorm (fun x' ↦ c₁ (Fin.cons β x')) := fun β hβ ↦ by
      obtain ⟨hβp, hhβ_red, hhβ_ne, hhβ_deg, hwt_eq⟩ := hslice_wt_deg β hβ; rw [← hwt_eq]
      rcases eq_or_lt_of_le htm' with rfl | ht_lt
      · rw [minDistFormula_of_le (le_refl t)]
        exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun h0 ↦ hhβ_ne <|
          (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hhβ_red h0).trans <| by simp)
      · have := Nat.mul_le_mul_right (Fintype.card F - 1) (show t + 1 ≤ m' by omega)
        have : t * (Fintype.card F - 1) + (Fintype.card F - 1) =
            (t + 1) * (Fintype.card F - 1) := by ring
        exact le_hammingNorm_evalFuncLinearMap (by omega) (by omega) (by omega)
          hhβ_red hhβ_ne hhβ_deg
    have hlb : #A₀ᶜ * minDistFormula (Fintype.card F) m' t (s - #A₀) ≤ hammingNorm c₁ := by
      rw [hsum_c₁, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hslice_ge
    rw [hc₁_wt, Finset.card_compl] at hlb
    by_cases ht_eq : t = m'
    · subst ht_eq; rw [minDistFormula_of_le (le_refl t)] at hlb; simp at hlb; omega
    · rw [minDistFormula_of_lt (show t < m' by omega), show Fintype.card F ^ (m' - t) =
        Fintype.card F * Fintype.card F ^ (m' - t - 1) by
          conv_lhs => rw [show m' - t = (m' - t - 1) + 1 by omega, pow_succ'],
        ← mul_assoc, ← mul_assoc, mul_comm (Fintype.card F - s) (Fintype.card F)] at hlb
      exact klp_quad_not_le hA₀_pos hk_lt (by omega)
        (Nat.le_of_mul_le_mul_right hlb (Nat.pow_pos (by omega)))
  have hA₀_not_gt : ¬ s < #A₀ := by
    intro hk_gt
    have hslice_ge : ∀ β ∈ A₀ᶜ, minDistFormula (Fintype.card F) m' (t - 1)
        (Fintype.card F - 1 - (#A₀ - s)) ≤ hammingNorm (fun x' ↦ c₁ (Fin.cons β x')) := by
      intro β hβ; obtain ⟨_, hhβ_red, hhβ_ne, hhβ_deg, hwt_eq⟩ := hslice_wt_deg β hβ
      rw [← hwt_eq]
      have := Nat.mul_le_mul_right (Fintype.card F - 1) htm'
      have : t * (Fintype.card F - 1) = (t - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        ring
      exact le_hammingNorm_evalFuncLinearMap (by omega) (by omega) (by omega)
        hhβ_red hhβ_ne hhβ_deg
    have hlb : #A₀ᶜ * minDistFormula (Fintype.card F) m' (t - 1)
        (Fintype.card F - 1 - (#A₀ - s)) ≤ hammingNorm c₁ := by
      rw [hsum_c₁, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hslice_ge
    rw [hc₁_wt, Finset.card_compl, minDistFormula_of_lt (by omega),
      show m' - (t - 1) - 1 = m' - t by omega] at hlb
    have hmul_le : (Fintype.card F - #A₀) * (#A₀ - s + 1) ≤ Fintype.card F - s := by
      have h := Nat.le_of_mul_le_mul_right (by linarith :
        ((Fintype.card F - #A₀) * (Fintype.card F - (Fintype.card F - 1 - (#A₀ - s)))) *
          Fintype.card F ^ (m' - t) ≤ (Fintype.card F - s) * Fintype.card F ^ (m' - t))
        (Nat.pow_pos (by omega))
      rwa [show Fintype.card F - (Fintype.card F - 1 - (#A₀ - s)) = #A₀ - s + 1 by omega] at h
    zify [show #A₀ ≤ Fintype.card F by omega, show s ≤ Fintype.card F by omega, hk_gt.le] at hmul_le
    nlinarith [show (2 : ℤ) ≤ (Fintype.card F : ℤ) - #A₀ by omega,
      show (1 : ℤ) ≤ (#A₀ : ℤ) - s by omega]
  have hA₀_eq_s : #A₀ = s := by omega
  refine ⟨hA₀_eq_s, ?_⟩
  have hge_pow : ∀ β ∈ A₀ᶜ, Fintype.card F ^ (m' - t) ≤
      hammingNorm (fun x' : Fin m' → F ↦ c₁ (Fin.cons β x')) := fun β hβ ↦ by
    obtain ⟨_, hhβ_red, hhβ_ne, hhβ_deg, hwt_eq⟩ := hslice_wt_deg β hβ; rw [← hwt_eq]
    rcases eq_or_lt_of_le htm' with rfl | ht_lt
    · rw [Nat.sub_self, pow_zero]
      exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun h0 ↦ hhβ_ne <|
        (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq hhβ_red h0).trans <| by simp)
    · have := Nat.mul_le_mul_right (Fintype.card F - 1) htm'
      have hlb := le_hammingNorm_evalFuncLinearMap (by omega) (by omega : ν - #A₀ =
        t * (Fintype.card F - 1) + 0) (by omega) hhβ_red hhβ_ne hhβ_deg
      rwa [minDistFormula_of_lt ht_lt, Nat.sub_zero, ← pow_succ',
        show m' - t - 1 + 1 = m' - t by omega] at hlb
  have hsum_eq : ∑ β ∈ A₀ᶜ, hammingNorm (fun x' ↦ c₁ (Fin.cons β x')) =
      ∑ _β ∈ A₀ᶜ, Fintype.card F ^ (m' - t) := by
    rw [← hsum_c₁, hc₁_wt, Finset.sum_const, smul_eq_mul, Finset.card_compl, hA₀_eq_s]
  exact fun β hβ ↦ ((Finset.sum_eq_sum_iff_of_le hge_pow).mp hsum_eq.symm β hβ).symm

private lemma exists_dgm_reconstruct_from_slices {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' t s : ℕ} (hq3 : 3 ≤ Fintype.card F) (htm' : t ≤ m') (hs_pos : 1 ≤ s)
    {c₂ : (Fin (m' + 1) → F) → F} {h₂ : MvPolynomial (Fin (m' + 1)) F} (A₀ : Finset F)
    (hA₀_mem : ∀ β : F, β ∈ A₀ ↔ ∀ x' : Fin m' → F, c₂ (Fin.cons β x') = 0)
    (hA₀_eq_s : #A₀ = s) (c₀ : F) (hc₀_nz : c₀ ≠ 0) (b : Fin t → F)
    {β₀ : F} (hh₂_deg_le : h₂.totalDegree ≤ t * (Fintype.card F - 1))
    (hf₂_eval : ∀ x : Fin (m' + 1) → F, (∏ α ∈ A₀, (x 0 - α)) * MvPolynomial.eval x h₂ = c₂ x)
    (hslice_β₀ : slicePoly h₂ β₀ = stdIndicatorPoly c₀ b)
    (hslice_all_std : ∀ β ∈ A₀ᶜ, ∃ (c_β : F) (b'_β : Fin t → F),
      c_β ≠ 0 ∧ slicePoly h₂ β = stdIndicatorPoly c_β b'_β) :
    ∃ g₂ : MvPolynomial (Fin (m' + 1)) F,
      IsDgmMinWeightPoly F (m' + 1) t s g₂ ∧ evalFuncLinearMap F (m' + 1) g₂ = c₂ := by
  choose c_fn b'_fn _ hslice_eq_fn using
    fun β : {β : F // β ∈ A₀ᶜ} ↦ hslice_all_std β.val β.property
  let P₂ := MvPolynomial.finSuccEquiv F m' h₂
  have hc_fn_eq : ∀ β : {β : F // β ∈ A₀ᶜ}, c_fn β = c₀ := fun β ↦ by
    have htop_β := coeff_dTop_slicePoly_eq htm' hh₂_deg_le β.val
    have htop_β₀ := coeff_dTop_slicePoly_eq htm' hh₂_deg_le β₀; dsimp only at htop_β htop_β₀
    rw [hslice_eq_fn β, (coeff_stdIndicatorPoly_top htm' (c_fn β) (b'_fn β)).2] at htop_β
    rw [hslice_β₀, (coeff_stdIndicatorPoly_top htm' c₀ b).2] at htop_β₀
    exact mul_right_cancel₀ (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero))
      (htop_β.trans htop_β₀.symm)
  let denom : F := c₀ * (-1 : F) ^ (t - 1)
  have hdenom_ne : denom ≠ 0 := mul_ne_zero hc₀_nz (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  let dSub_of (i₀ : Fin t) : Fin m' →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k ↦
    if k.val = i₀.val then Fintype.card F - 2 else if k.val < t then Fintype.card F - 1 else 0
  let u : Fin t → F := fun i₀ ↦ denom⁻¹ * (P₂.coeff 1).coeff (dSub_of i₀)
  let v : Fin t → F := fun i₀ ↦ denom⁻¹ * (P₂.coeff 0).coeff (dSub_of i₀)
  have hb'_affine : ∀ (β : {β : F // β ∈ A₀ᶜ}) (i₀ : Fin t),
      b'_fn β i₀ = u i₀ * β.val + v i₀ := fun β i₀ ↦ by
    have hsub := coeff_dSub_slicePoly_eq hq3 htm' i₀ hh₂_deg_le β.val; dsimp only at hsub
    rw [hslice_eq_fn β, hc_fn_eq β, (coeff_stdIndicatorPoly_sub hq3 htm' i₀ c₀ (b'_fn β)).2] at hsub
    have hmul : denom * b'_fn β i₀ =
        (P₂.coeff 0).coeff (dSub_of i₀) + β.val * (P₂.coeff 1).coeff (dSub_of i₀) := by
      simpa [denom, mul_assoc] using hsub
    rw [← inv_mul_cancel_left₀ hdenom_ne (b'_fn β i₀), hmul]; dsimp only [u, v]; ring
  let eω : Fin s ≃ A₀ := (Fintype.equivFinOfCardEq (by simp [hA₀_eq_s])).symm
  let ω : Fin s → F := fun j ↦ (eω j).val
  let ℓ : Fin t → MvPolynomial (Fin (m' + 1)) F := fun i ↦
    MvPolynomial.C (u i) * MvPolynomial.X 0 + MvPolynomial.X ⟨i.val + 1, by omega⟩ +
      MvPolynomial.C (v i)
  let g₂ : MvPolynomial (Fin (m' + 1)) F := dgmPoly (Fintype.card F) c₀ ℓ (MvPolynomial.X 0) ω
  have hdeg_ℓ : ∀ i : Fin t, (ℓ i).totalDegree ≤ 1 := fun i ↦
    (MvPolynomial.totalDegree_add _ _).trans <| max_le ((MvPolynomial.totalDegree_add _ _).trans <|
      max_le ((MvPolynomial.totalDegree_mul _ _).trans <| by simp)
        (totalDegree_X_le ⟨i.val + 1, by omega⟩)) (by simp)
  have hlin_ℓ : LinearIndependent F (Fin.snoc (fun i : Fin t ↦ linearPart (ℓ i))
      (linearPart (MvPolynomial.X 0 : MvPolynomial (Fin (m' + 1)) F))) := by
    have hfn : Fin.snoc (fun i : Fin t ↦ linearPart (ℓ i))
        (linearPart (MvPolynomial.X 0 : MvPolynomial (Fin (m' + 1)) F)) =
        @Fin.snoc _ (fun _ ↦ Module.Dual F (Fin (m' + 1) → F))
          (fun i : Fin t ↦ u i • LinearMap.proj (R := F) (0 : Fin (m' + 1)) +
            LinearMap.proj (R := F) ⟨i.val + 1, by omega⟩)
          (LinearMap.proj (R := F) (0 : Fin (m' + 1))) := by
      ext k; refine Fin.lastCases (by simp) (fun i ↦ by simp [ℓ]) k
    rw [hfn]; exact linearIndependent_triangular_snoc htm' u
  refine ⟨g₂, (isDgmMinWeightPoly_pos_iff hs_pos).mpr ⟨c₀, ℓ, MvPolynomial.X 0, ω, hc₀_nz, hdeg_ℓ,
    totalDegree_X_le 0, Subtype.coe_injective.comp eω.injective, hlin_ℓ, rfl⟩, ?_⟩
  ext x; rw [evalFuncLinearMap_apply]; dsimp only [g₂]; rw [eval_dgmPoly]
  by_cases hx0 : x 0 ∈ A₀
  · have hzero : (∏ j : Fin s, (MvPolynomial.eval x (MvPolynomial.X 0) - ω j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (eω.symm ⟨x 0, hx0⟩)) (by simp [ω])
    rw [hzero, mul_zero, ← Fin.cons_self_tail x]; exact ((hA₀_mem (x 0)).mp hx0 (Fin.tail x)).symm
  · have hx0_c : x 0 ∈ A₀ᶜ := Finset.mem_compl.mpr hx0
    have hev_ℓ : ∀ i : Fin t, MvPolynomial.eval x (ℓ i) =
        (Fin.tail x) ⟨i.val, i.isLt.trans_le htm'⟩ + b'_fn ⟨x 0, hx0_c⟩ i := fun i ↦ by
      have hidx : (⟨i.val + 1, by omega⟩ : Fin (m' + 1)) =
          (⟨i.val, i.isLt.trans_le htm'⟩ : Fin m').succ := rfl
      simp only [ℓ, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, hidx, Fin.tail,
        hb'_affine ⟨x 0, hx0_c⟩ i]; ring
    have hprod1 : c₀ * (∏ i : Fin t, (1 - MvPolynomial.eval x (ℓ i) ^ (Fintype.card F - 1))) =
        MvPolynomial.eval (Fin.tail x) (stdIndicatorPoly c₀ (b'_fn ⟨x 0, hx0_c⟩)) := by
      rw [eval_stdIndicatorPoly htm', prod_one_sub_pow_eq_ite]; simp_rw [hev_ℓ]; split_ifs <;> ring
    rw [hprod1, ← hc_fn_eq ⟨x 0, hx0_c⟩, ← hslice_eq_fn ⟨x 0, hx0_c⟩, eval_slicePoly,
      show (∏ j : Fin s, (MvPolynomial.eval x (MvPolynomial.X 0) - ω j)) =
          ∏ i : A₀, (x 0 - i.val) from by
        simpa [ω] using Equiv.prod_comp eω (fun i : A₀ ↦ x 0 - i.val),
      Finset.prod_coe_sort A₀ (fun α ↦ x 0 - α), Fin.cons_self_tail, mul_comm, hf₂_eval x]

private lemma exists_dgm_prefix_normal_form {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' ν t s : ℕ} (hq3 : 3 ≤ Fintype.card F) (ht_pos : 1 ≤ t) (htm' : t ≤ m')
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c₁ : (Fin (m' + 1) → F) → F} (hc₁_mem : c₁ ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc₁_ne : c₁ ≠ 0) (A₀ : Finset F)
    (hA₀_mem : ∀ β : F, β ∈ A₀ ↔ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0)
    (hA₀_eq_s : #A₀ = s) (hs_pos : 1 ≤ s)
    (hslice_all_eq : ∀ β ∈ A₀ᶜ,
      hammingNorm (fun x' : Fin m' → F ↦ c₁ (Fin.cons β x')) = Fintype.card F ^ (m' - t))
    (ih : ∀ {ν' t' s' : ℕ}, ν' ≤ m' * (Fintype.card F - 1) →
      ν' = t' * (Fintype.card F - 1) + s' → s' < Fintype.card F - 1 →
      ∀ {c' : (Fin m' → F) → F}, c' ∈ reedMullerCode F (ν' : ℤ) m' → c' ≠ 0 →
        hammingNorm c' = minDistFormula (Fintype.card F) m' t' s' →
        ∃ g : MvPolynomial (Fin m') F, IsDgmMinWeightPoly F m' t' s' g ∧
          evalFuncLinearMap F m' g = c') :
    ∃ g₁ : MvPolynomial (Fin (m' + 1)) F,
      IsDgmMinWeightPoly F (m' + 1) t s g₁ ∧ evalFuncLinearMap F (m' + 1) g₁ = c₁ := by
  obtain ⟨h, hh_red, -, hh_deg, -, hslice₁_fac⟩ := exists_reduced_prod_X_zero_sub_C_mul
    hc₁_mem hc₁_ne A₀ fun α hα ↦ (hA₀_mem α).mp hα
  have hcomp_ne : A₀ᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, hA₀_eq_s]; omega)
  obtain ⟨β₀, hβ₀_mem⟩ := hcomp_ne
  obtain ⟨-, hhβ₀_deg, _⟩ := slicePoly_mem_and_eval hh_red β₀
  have hκ₀_ne : (∏ α ∈ A₀, (β₀ - α)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun α hα ↦
    sub_ne_zero.mpr fun heq ↦ (Finset.mem_compl.mp hβ₀_mem) (heq ▸ hα)
  let c₀_fn : (Fin m' → F) → F := evalFuncLinearMap F m' (slicePoly h β₀)
  have hc₀_mem : c₀_fn ∈ reedMullerCode F ((t * (Fintype.card F - 1) : ℕ) : ℤ) m' :=
    eval_mem_reedMullerCode_of_totalDegree_le F (hhβ₀_deg.trans (by omega))
  have hc₀_wt : hammingNorm c₀_fn = minDistFormula (Fintype.card F) m' t 0 := by
    rw [show hammingNorm c₀_fn = hammingNorm (fun x' ↦ c₁ (Fin.cons β₀ x')) from
      hammingNorm_slicePoly_eq A₀ hβ₀_mem (hslice₁_fac β₀), hslice_all_eq β₀ hβ₀_mem]
    rcases eq_or_lt_of_le htm' with rfl | htm'_lt
    · simp [minDistFormula_of_le]
    · rw [minDistFormula_of_lt htm'_lt, Nat.sub_zero, ← pow_succ',
        show m' - t - 1 + 1 = m' - t by omega]
  have hc₀_ne : c₀_fn ≠ 0 := hammingNorm_pos_iff.mp (hc₀_wt ▸ minDistFormula_pos (by omega))
  obtain ⟨g₀, hg₀_dgm, hg₀_eval⟩ := ih (Nat.mul_le_mul_right _ htm') rfl (by omega) hc₀_mem
    hc₀_ne hc₀_wt
  rcases isDgmMinWeightPoly_zero_iff.mp hg₀_dgm with ⟨c₀, ℓ₀, hc₀_nz, hdeg₀, hlin₀, rfl⟩
  obtain ⟨B, hB⟩ := exists_linearEquiv_comp_eq_proj_prefix htm' hlin₀
  let B_full : (Fin (m' + 1) → F) ≃ₗ[F] (Fin (m' + 1) → F) :=
    { toFun := fun x ↦ Fin.cons (x 0) (B (Fin.tail x))
      invFun := fun x ↦ Fin.cons (x 0) (B.symm (Fin.tail x))
      map_add' := fun x y ↦ by
        ext j; refine Fin.cases rfl (fun k ↦ by
          rw [Fin.cons_succ, Pi.add_apply, Fin.cons_succ, Fin.cons_succ,
            show Fin.tail (x + y) = Fin.tail x + Fin.tail y from rfl, map_add]; rfl) j
      map_smul' := fun r x ↦ by
        ext j; refine Fin.cases rfl (fun k ↦ by
          rw [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply, Fin.cons_succ,
            show Fin.tail (r • x) = r • Fin.tail x from rfl, map_smul]; rfl) j
      left_inv := fun x ↦ by
        ext j; exact Fin.cases rfl (fun k ↦ by
          dsimp only; rw [Fin.cons_succ, Fin.tail_cons, B.symm_apply_apply]; rfl) j
      right_inv := fun x ↦ by
        ext j; exact Fin.cases rfl (fun k ↦ by
          dsimp only; rw [Fin.cons_succ, Fin.tail_cons, B.apply_symm_apply]; rfl) j }
  let c₂ : (Fin (m' + 1) → F) → F := fun x ↦ c₁ (B_full x + 0)
  obtain ⟨hc₂_mem, -⟩ := comp_affine_mem_and_hammingNorm B_full 0 hc₁_mem
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hc₁_ne (funext fun x ↦ by
    simpa [c₂] using congrFun h0 (B_full.symm x))
  have hA₀_c₂ : ∀ β : F, β ∈ A₀ ↔ ∀ x' : Fin m' → F, c₂ (Fin.cons β x') = 0 := fun β ↦ by
    simp only [c₂, B_full, add_zero, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_zero, Fin.tail_cons, hA₀_mem β]
    exact ⟨fun h x' ↦ h (B x'), fun h x' ↦ by simpa using h (B.symm x')⟩
  obtain ⟨h₂, hh₂_red, -, hh₂_deg, hf₂_fac, hslice₂_fac⟩ := exists_reduced_prod_X_zero_sub_C_mul
    hc₂_mem hc₂_ne A₀ fun α hα ↦ (hA₀_c₂ α).mp hα
  have hh₂_deg_le : h₂.totalDegree ≤ t * (Fintype.card F - 1) := by omega
  let b : Fin t → F := fun i ↦ (ℓ₀ i).coeff 0
  have hslice_β₀ : slicePoly h₂ β₀ = stdIndicatorPoly c₀ b := by
    refine (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (slicePoly_mem_reduced hh₂_red β₀) ?_).trans
      (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (stdIndicatorPoly_mem_reduced c₀ b) rfl).symm
    ext y; rw [evalFuncLinearMap_apply, eval_slicePoly, evalFuncLinearMap_apply]
    refine mul_left_cancel₀ hκ₀_ne ?_
    have hlhs : (∏ α ∈ A₀, (β₀ - α)) * MvPolynomial.eval (Fin.cons β₀ y) h₂ =
        c₂ (Fin.cons β₀ y) := by simpa [c₂, add_zero] using hf₂_fac (Fin.cons β₀ y)
    have hrhs : c₂ (Fin.cons β₀ y) = (∏ α ∈ A₀, (β₀ - α)) * c₀_fn (B y) := by
      simpa [c₂, B_full, c₀_fn, evalFuncLinearMap_apply] using hslice₁_fac β₀ (B y)
    rw [hlhs, hrhs]; congr 1
    rw [← hg₀_eval, evalFuncLinearMap_apply, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_prod, eval_stdIndicatorPoly htm']
    have hby : ∀ i : Fin t,
        MvPolynomial.eval (B y) (ℓ₀ i) = y ⟨i.val, i.isLt.trans_le htm'⟩ + b i :=
      fun i ↦ by rw [eval_eq_linearPart_add_coeff_zero (hdeg₀ i), hB i y]
    simp only [map_sub, map_one, map_pow, prod_one_sub_pow_eq_ite, hby]; split_ifs <;> ring
  have hslice_all_std : ∀ β ∈ A₀ᶜ, ∃ (c_β : F) (b'_β : Fin t → F),
      c_β ≠ 0 ∧ slicePoly h₂ β = stdIndicatorPoly c_β b'_β := fun β hβ ↦ by
    have hwt_c₂ : hammingNorm (fun y : Fin m' → F ↦ c₂ (Fin.cons β y)) =
        hammingNorm (fun x' : Fin m' → F ↦ c₁ (Fin.cons β x')) :=
      Finset.card_bij (fun y _ ↦ B y)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [c₂, B_full] using (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h ↦ B.injective h)
        (fun x' hx' ↦ ⟨B.symm x', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [c₂, B_full] using (Finset.mem_filter.mp hx').2⟩, B.apply_symm_apply x'⟩)
    have hwt_eq : hammingNorm (evalFuncLinearMap F m' (slicePoly h₂ β)) =
        Fintype.card F ^ (m' - t) := by
      rw [hammingNorm_slicePoly_eq (c := c₂) A₀ hβ (hslice₂_fac β), hwt_c₂, hslice_all_eq β hβ]
    refine slicePoly_eq_stdIndicatorPoly_of_translate_inv htm' (slicePoly_mem_reduced hh₂_red β)
      hwt_eq fun w hw_zero ↦ ?_
    refine constVAdd_smul_eq_self_of_prefix_zero hq3 ht_pos htm' (slicePoly_mem_reduced hh₂_red β)
      ((totalDegree_slicePoly_le h₂ β).trans hh₂_deg_le) hwt_eq
      (slicePoly_sub_totalDegree_le hh₂_deg_le β β₀) hw_zero ?_
    rw [hslice_β₀]
    have htr_std : evalFuncLinearMap F m'
        (AffineEquiv.constVAdd F (Fin m' → F) w • stdIndicatorPoly c₀ b) =
        evalFuncLinearMap F m' (stdIndicatorPoly c₀ b) := by
      ext y; simp only [evalFuncLinearMap_apply, MvPolynomial.eval_constVAdd_smul,
        eval_stdIndicatorPoly htm', Pi.sub_apply, hw_zero, sub_zero]
    exact (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (constVAdd_smul_mem_reduced w
      (stdIndicatorPoly_mem_reduced c₀ b)) htr_std).trans
      (eq_reducedMvPolyEvalEquiv_symm_of_eval_eq (stdIndicatorPoly_mem_reduced c₀ b) rfl).symm
  obtain ⟨g₂, hg₂_dgm, hg₂_eval⟩ := exists_dgm_reconstruct_from_slices hq3 htm' hs_pos A₀ hA₀_c₂
    hA₀_eq_s c₀ hc₀_nz b hh₂_deg_le hf₂_fac hslice_β₀ hslice_all_std
  exact exists_dgm_pullback_affine B_full 0 hg₂_dgm hg₂_eval

private lemma exists_dgm_of_one_le_t_le_m' {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m' ν t s : ℕ} (hm' : 1 ≤ m') (ht_pos : 1 ≤ t) (htm' : t ≤ m')
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin (m' + 1) → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) (m' + 1))
    (hc_wt : hammingNorm c = (Fintype.card F - s) * Fintype.card F ^ (m' - t))
    (ih : ∀ {ν' t' s' : ℕ}, ν' ≤ m' * (Fintype.card F - 1) →
      ν' = t' * (Fintype.card F - 1) + s' → s' < Fintype.card F - 1 →
      ∀ {c' : (Fin m' → F) → F}, c' ∈ reedMullerCode F (ν' : ℤ) m' → c' ≠ 0 →
        hammingNorm c' = minDistFormula (Fintype.card F) m' t' s' →
        ∃ g : MvPolynomial (Fin m') F, IsDgmMinWeightPoly F m' t' s' g ∧
          evalFuncLinearMap F m' g = c') :
    ∃ f : MvPolynomial (Fin (m' + 1)) F,
      IsDgmMinWeightPoly F (m' + 1) t s f ∧ evalFuncLinearMap F (m' + 1) f = c := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hν_pos : 1 ≤ ν := by have := Nat.mul_pos ht_pos (by omega : 1 ≤ Fintype.card F - 1); omega
  obtain ⟨φ, α₀, hφ_ne, hφ_disj⟩ := exists_empty_hyperplane_slice hm' hν_pos htm' hν_eq hs hc hc_wt
  obtain ⟨A, hA⟩ := exists_linearEquiv_comp_eq_proj_zero hφ_ne
  let c₁ : (Fin (m' + 1) → F) → F := fun x ↦ c (A x + 0)
  obtain ⟨hc₁_mem, hc₁_wt_eq⟩ := comp_affine_mem_and_hammingNorm A 0 hc
  have hc₁_wt : hammingNorm c₁ = (Fintype.card F - s) * Fintype.card F ^ (m' - t) :=
    hc₁_wt_eq.trans hc_wt
  have hc₁_ne : c₁ ≠ 0 := hammingNorm_pos_iff.mp
    (hc₁_wt ▸ Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
  let A₀ : Finset F := Finset.univ.filter fun β : F ↦ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0
  have hA₀_mem : ∀ β : F, β ∈ A₀ ↔ ∀ x' : Fin m' → F, c₁ (Fin.cons β x') = 0 := fun β ↦ by simp [A₀]
  have hA₀_pos : 1 ≤ #A₀ := Finset.card_pos.mpr ⟨α₀, (hA₀_mem α₀).mpr fun x' ↦ by
    by_contra hnz; exact hφ_disj (A (Fin.cons α₀ x')) (by simpa [c₁] using hnz)
      (by simpa using hA (Fin.cons α₀ x'))⟩
  have hA₀_lt_q : #A₀ < Fintype.card F := by
    by_contra hge
    have huniv := Finset.eq_univ_of_card A₀ (Nat.le_antisymm (Finset.card_le_univ A₀) (by omega))
    exact hc₁_ne (funext fun x ↦ Fin.cons_self_tail x ▸
      (hA₀_mem (x 0)).mp (huniv ▸ Finset.mem_univ (x 0)) (Fin.tail x))
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hA₀_lt_q) with hA₀_top | hA₀_le_q2
  · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (by rw [Finset.card_compl, hA₀_top]; omega : #A₀ᶜ = 1)
    have hc₁_supp : ∀ x : Fin (m' + 1) → F, c₁ x ≠ 0 → x 0 = c₀ := fun x hnz ↦ by
      have hin : x 0 ∈ A₀ᶜ := Finset.mem_compl.mpr fun hA₀ ↦ hnz <| by
        rw [← Fin.cons_self_tail x]; exact (hA₀_mem (x 0)).mp hA₀ (Fin.tail x)
      rw [hc₀, Finset.mem_singleton] at hin; exact hin
    have hproj_ne : (LinearMap.proj (R := F) (0 : Fin (m' + 1)) :
        Module.Dual F (Fin (m' + 1) → F)) ≠ 0 := fun h ↦ one_ne_zero (by
      have h0 := LinearMap.congr_fun h (Pi.single (0 : Fin (m' + 1)) (1 : F))
      rwa [LinearMap.proj_apply, Pi.single_eq_same, LinearMap.zero_apply] at h0)
    obtain ⟨g₁, hg₁_dgm, hg₁_eval⟩ := exists_dgm_of_supported_in_hyperplane ht_pos htm' hν_eq hs
      hc₁_mem hc₁_wt ih hproj_ne c₀ hc₁_supp
    exact exists_dgm_pullback_affine A 0 hg₁_dgm hg₁_eval
  · have hq3 : 3 ≤ Fintype.card F := by omega
    obtain ⟨hA₀_eq_s, hslice_all_eq⟩ := exists_dgm_slice_card_eq_s ht_pos htm' hν_eq hs hc₁_mem
      hc₁_wt hc₁_ne A₀ hA₀_mem hA₀_pos hA₀_le_q2
    obtain ⟨g₁, hg₁_dgm, hg₁_eval⟩ := exists_dgm_prefix_normal_form hq3 ht_pos htm' hν_eq hs
      hc₁_mem hc₁_ne A₀ hA₀_mem hA₀_eq_s (by omega) hslice_all_eq ih
    exact exists_dgm_pullback_affine A 0 hg₁_dgm hg₁_eval

section MainTheorems

/-- **Converse Delsarte–Goethals–MacWilliams theorem (1970)**: for any finite field `F`
($q = \lvert F\rvert$) and parameters `ν ≤ m * (q - 1)` written as `ν = t * (q - 1) + s` with
`s < q - 1`, every nonzero codeword `c ∈ reedMullerCode F (ν : ℤ) m` whose Hamming weight equals
`minDistFormula q m t s` is the evaluation of a polynomial satisfying
`ReedMuller.IsDgmMinWeightPoly F m t s`. -/
theorem exists_isDgmMinWeightPoly_of_hammingNorm_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) m) (hc_ne : c ≠ 0)
    (hc_wt : hammingNorm c = minDistFormula (Fintype.card F) m t s) :
    ∃ f : MvPolynomial (Fin m) F, IsDgmMinWeightPoly F m t s f ∧ evalFuncLinearMap F m f = c := by
  induction m generalizing ν t s with
  | zero =>
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hν0 : ν = 0 := by omega
    have ht0 : t = 0 := by
      nlinarith [show t * (Fintype.card F - 1) + s = 0 from hν_eq.symm.trans hν0]
    have hs0 : s = 0 := by omega
    subst ht0 hs0; exact exists_dgm_of_t_eq_zero (by omega) hs (hν0 ▸ hc) hc_ne hc_wt
  | succ m' ih =>
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have htm_le : t ≤ m' + 1 := by
      by_contra hgt
      have := Nat.mul_le_mul_right (Fintype.card F - 1) (show m' + 2 ≤ t by omega)
      nlinarith
    rcases eq_or_lt_of_le htm_le with rfl | htm'
    · have hs0 : s = 0 := by omega
      subst hs0; rw [minDistFormula_of_le (le_refl (m' + 1))] at hc_wt
      exact exists_dgm_of_t_eq_m hc_wt
    · have htm' : t ≤ m' := Nat.lt_succ_iff.mp htm'
      rcases eq_or_ne t 0 with rfl | ht_pos
      · rw [zero_mul, zero_add] at hν_eq; subst hν_eq
        exact exists_dgm_of_t_eq_zero hν_le hs hc hc_ne hc_wt
      · have hwt_m : hammingNorm c = (Fintype.card F - s) * Fintype.card F ^ (m' - t) := by
          rw [hc_wt, minDistFormula_of_lt (Nat.lt_succ_of_le htm'),
            show m' + 1 - t - 1 = m' - t by omega]
        exact exists_dgm_of_one_le_t_le_m' (by omega) (Nat.pos_of_ne_zero ht_pos) htm' hν_eq hs
          hc hwt_m ih

/-- **Delsarte–Goethals–MacWilliams characterization theorem (1970)**: for `ν ≤ m * (q - 1)`
with `ν = t * (q - 1) + s` (`s < q - 1`), a word `c : (Fin m → F) → F` is a nonzero codeword of
`TauCeti.reedMullerCode F (ν : ℤ) m` of weight `minDistFormula q m t s` if and only if `c` is the
evaluation of some `f` satisfying `ReedMuller.IsDgmMinWeightPoly F m t s`. -/
theorem mem_reedMullerCode_and_hammingNorm_eq_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    (c : (Fin m → F) → F) :
    (c ∈ reedMullerCode F (ν : ℤ) m ∧ c ≠ 0 ∧
      hammingNorm c = minDistFormula (Fintype.card F) m t s) ↔
      ∃ f : MvPolynomial (Fin m) F,
        IsDgmMinWeightPoly F m t s f ∧ evalFuncLinearMap F m f = c := by
  exact ⟨fun ⟨hc, hc_ne, hc_wt⟩ ↦
      exists_isDgmMinWeightPoly_of_hammingNorm_eq hν_le hν_eq hs hc hc_ne hc_wt,
    fun ⟨f, hf_dgm, hf_eval⟩ ↦ hf_eval ▸
      ⟨eval_mem_reedMullerCode_of_isDgmMinWeightPoly hν_eq hf_dgm,
        evalFuncLinearMap_ne_zero_of_isDgmMinWeightPoly (by omega) hf_dgm,
        hammingNorm_evalFuncLinearMap_of_isDgmMinWeightPoly hf_dgm⟩⟩

/-- **Minimum-weight codeword characterization via `Set.hammingMinDist`**: for any codeword
`c ∈ reedMullerCode F (ν : ℤ) m` with `ν ≤ m * (q - 1)` and `ν = t * (q - 1) + s` (`s < q - 1`),
`c` is nonzero of minimum Hamming distance if and only if `c` evaluates a DGM polynomial
`ReedMuller.IsDgmMinWeightPoly F m t s`. -/
theorem hammingNorm_eq_hammingMinDist_reedMullerCode_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m ν t s : ℕ} (hν_le : ν ≤ m * (Fintype.card F - 1))
    (hν_eq : ν = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (ν : ℤ) m) :
    (c ≠ 0 ∧ hammingNorm c =
      (reedMullerCode F (ν : ℤ) m : Set ((Fin m → F) → F)).hammingMinDist) ↔
      ∃ f : MvPolynomial (Fin m) F,
        IsDgmMinWeightPoly F m t s f ∧ evalFuncLinearMap F m f = c := by
  rw [hammingMinDist_reedMullerCode F hν_le hν_eq hs]
  exact ⟨fun ⟨hc_ne, hc_wt⟩ ↦
      exists_isDgmMinWeightPoly_of_hammingNorm_eq hν_le hν_eq hs hc hc_ne hc_wt,
    fun ⟨f, hf_dgm, hf_eval⟩ ↦ hf_eval ▸
      ⟨evalFuncLinearMap_ne_zero_of_isDgmMinWeightPoly (by omega) hf_dgm,
        hammingNorm_evalFuncLinearMap_of_isDgmMinWeightPoly hf_dgm⟩⟩

/-- Non-trivial ternary witness over `ZMod 3` in `m = 2` variables at order `ν = 3` (`t = 1`,
`s = 1`, minimum weight `2`): a concrete codeword `c` satisfying all hypotheses of
`ReedMuller.hammingNorm_eq_hammingMinDist_reedMullerCode_iff` and its DGM polynomial witness. -/
theorem exists_isDgmMinWeightPoly_witness_zmod_three :
    let c : (Fin 2 → ZMod 3) → ZMod 3 := fun x ↦ (1 - (x 0 + x 1) ^ 2) * (x 0 - 1)
    c ∈ reedMullerCode (ZMod 3) 3 2 ∧ c ≠ 0 ∧
      hammingNorm c =
        (reedMullerCode (ZMod 3) 3 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)).hammingMinDist ∧
      ∃ f : MvPolynomial (Fin 2) (ZMod 3),
        IsDgmMinWeightPoly (ZMod 3) 2 1 1 f ∧ evalFuncLinearMap (ZMod 3) 2 f = c := by
  let c : (Fin 2 → ZMod 3) → ZMod 3 := fun x ↦ (1 - (x 0 + x 1) ^ 2) * (x 0 - 1)
  let p : MvPolynomial (Fin 2) (ZMod 3) :=
    (1 - (MvPolynomial.X 0 + MvPolynomial.X 1) ^ 2) * (MvPolynomial.X 0 - 1)
  have heval_p : evalFuncLinearMap (ZMod 3) 2 p = c := by
    ext x; simp [evalFuncLinearMap_apply, p, c]
  have hp_deg : p.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_
      ((MvPolynomial.totalDegree_sub _ _).trans
        (max_le (totalDegree_X_le (F := ZMod 3) (m := 2) 0) (by simp))))
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_pow _ _).trans ?_))
    have := (MvPolynomial.totalDegree_add _ _).trans
      (max_le (totalDegree_X_le (F := ZMod 3) (m := 2) 0)
        (totalDegree_X_le (F := ZMod 3) (m := 2) 1))
    omega
  have hc_mem : c ∈ reedMullerCode (ZMod 3) 3 2 :=
    heval_p ▸ eval_mem_reedMullerCode_of_totalDegree_le (ZMod 3) hp_deg
  have hc_ne : c ≠ 0 := by decide
  have hmin : hammingNorm c =
      (reedMullerCode (ZMod 3) 3 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)).hammingMinDist := by
    rw [show hammingNorm c = 2 by decide, hammingMinDist_reedMullerCode_zmod_three_three_two]
  have hdgm := (hammingNorm_eq_hammingMinDist_reedMullerCode_iff (F := ZMod 3) (m := 2) (ν := 3)
    (t := 1) (s := 1) (by decide) (by decide) (by decide) hc_mem).mp ⟨hc_ne, hmin⟩
  exact ⟨hc_mem, hc_ne, hmin, hdgm⟩

end MainTheorems

end ReedMuller
