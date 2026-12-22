module

public import PaperLib.RingTheory.GradedResolution.MonomialDepth

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.FieldBaseChange
import PaperLib.RingTheory.GradedResolution.SubquotientDepth
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import PaperLib.RingTheory.StanleyDepth.IntervalPartition
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Hilbert-Function Depth Bounds for Squarefree Monomial Subquotients

Hilbert-series and regular-linear-form depth bounds for squarefree monomial subquotients
$I / (I \cap J)$ over $S = K[X_v : v \in V]$ for an arbitrary field $K$ and finite variable
type $V$:

- **Hilbert-difference depth bounds** (`MvPolynomial.ncard_card_eq_le_succ_of_succ_le_depth`,
  `MvPolynomial.ncard_card_succ_le_add_of_add_two_le_depth`, Popescu): if every squarefree
  monomial in $I \setminus J$ has degree at least $d$, and if $r = |\mathcal{P}(I \setminus J)_d|$,
  $s = |\mathcal{P}(I \setminus J)_{d+1}|$, $q = |\mathcal{P}(I \setminus J)_{d+2}|$, then
  $\mathrm{depth}_{\mathfrak{m}}(I / (I \cap J)) \ge d + 1$ implies $r \le s$, and
  $\mathrm{depth}_{\mathfrak{m}}(I / (I \cap J)) \ge d + 2$ implies $s \le r + q$.
- **Concrete witness** (`MvPolynomial.witness_subquotient_hilbert_finThree_rat`): explicit positive
  and negative witnesses on $\mathbb{Q}[X_0, X_1, X_2]$.

## Main declarations

* `MvPolynomial.ncard_card_eq_le_succ_of_succ_le_depth`
* `MvPolynomial.ncard_card_succ_le_add_of_add_two_le_depth`
* `MvPolynomial.witness_subquotient_hilbert_finThree_rat`

## References

* Dorin Popescu, Andrei Zarojanu, *Depth of some special monomial ideals*, arXiv:1301.5171
  (2013) (source licensed under CC-PDDC).
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace MvPolynomial

/-! ### 1. Infinite-field subspace avoidance and rational-function transfer helpers -/

section Helpers

private lemma exists_notMem_finset_of_infinite {K E : Type*} [Field K] [Infinite K]
    [AddCommGroup E] [Module K E] (s : Finset (Submodule K E)) (hs : ∀ P ∈ s, P ≠ ⊤) :
    ∃ x : E, ∀ P ∈ s, x ∉ P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun P hP ↦ absurd hP (Finset.notMem_empty P)⟩
  | @insert P s _ ih =>
    obtain ⟨y, hy⟩ := ih fun Q hQ ↦ hs Q (Finset.mem_insert_of_mem hQ)
    by_cases hyP : y ∈ P
    · have hP_ne : P ≠ ⊤ := hs P (Finset.mem_insert_self P s)
      obtain ⟨z, hzP⟩ : ∃ z : E, z ∉ P := by
        by_contra! hall
        exact hP_ne (eq_top_iff.mpr fun w _ ↦ hall w)
      let pick : Submodule K E → K := fun Q ↦
        if h : ∃ c : K, y + c • z ∈ Q then h.choose else 0
      let bad : Finset K := insert 0 (s.image pick)
      obtain ⟨c, hc_bad⟩ := Finset.exists_notMem bad
      have hc0 : c ≠ 0 := fun h0 ↦ hc_bad (h0 ▸ Finset.mem_insert_self 0 _)
      refine ⟨y + c • z, fun Q hQ ↦ ?_⟩
      rcases Finset.mem_insert.mp hQ with rfl | hQs
      · intro hmem
        have hcz : c • z ∈ Q := by
          have hsub := Q.sub_mem hmem hyP
          simpa using hsub
        have hz : z ∈ Q := by
          have hsmul := Q.smul_mem c⁻¹ hcz
          rwa [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hsmul
        exact hzP hz
      · intro hmem
        have hex : ∃ c' : K, y + c' • z ∈ Q := ⟨c, hmem⟩
        have hpick : pick Q = hex.choose := by simp [pick, hex]
        have hmem₀ : y + pick Q • z ∈ Q := hpick ▸ hex.choose_spec
        have hcne : c ≠ pick Q := fun heq ↦
          hc_bad (Finset.mem_insert_of_mem (Finset.mem_image_of_mem pick hQs) |> (heq ▸ ·))
        have hdiff : (c - pick Q) • z ∈ Q := by
          have hsub := Q.sub_mem hmem hmem₀
          have heq : (y + c • z) - (y + pick Q • z) = (c - pick Q) • z := by
            rw [sub_smul]; abel
          rwa [heq] at hsub
        have hz : z ∈ Q := by
          have hsmul := Q.smul_mem (c - pick Q)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hcne), one_smul] at hsmul
        have hyQ : y ∈ Q := by
          have hsub := Q.sub_mem hmem (Q.smul_mem c hz)
          simpa using hsub
        exact hy Q hQs hyQ
    · exact ⟨y, fun Q hQ ↦ (Finset.mem_insert.mp hQ).elim (fun heq ↦ heq ▸ hyP) (hy Q)⟩

private lemma infinite_ratFunc (K : Type u) [Field K] : Infinite (RatFunc K) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ n)) fun m n hmn ↦ ?_
  have hp : (Polynomial.X : Polynomial K) ^ m = Polynomial.X ^ n :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) hmn
  by_contra hne
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff m) hp
  simp only [Polynomial.coeff_X_pow, ↓reduceIte, hne] at hc
  exact one_ne_zero hc

private lemma monomial_mem_map_ratFunc_iff {K V : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (α : V →₀ ℕ) :
    monomial α (1 : RatFunc K) ∈ I.map (MvPolynomial.map (algebraMap K (RatFunc K))) ↔
      monomial α (1 : K) ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ by
    simpa [map_monomial] using
      Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap K (RatFunc K))) hmem⟩
  have hmap_eq : I.map (MvPolynomial.map (algebraMap K (RatFunc K))) =
      Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : RatFunc K)) ''
        {β : V →₀ ℕ | monomial β (1 : K) ∈ I}) := by
    conv_lhs => rw [hI.eq_span_monomial]
    rw [Ideal.map_span]
    congr 1; ext p
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      exact ⟨β, hβ, by simp [map_monomial]⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨monomial β 1, ⟨β, hβ, rfl⟩, by simp [map_monomial]⟩
  rw [hmap_eq, mem_ideal_span_monomial_image] at hmem
  have hsupp : α ∈ (monomial α (1 : RatFunc K)).support := by
    classical rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  obtain ⟨β, hβ, hβα⟩ := hmem α hsupp
  exact monomial_one_mem_of_le hβα hβ

private lemma isSquarefreeMonomialIdeal_map_algebraMap {K L V : Type*} [Field K] [Field L]
    [Algebra K L] {I : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I) :
    IsSquarefreeMonomialIdeal (I.map (MvPolynomial.map (algebraMap K L))) := by
  rw [isSquarefreeMonomialIdeal_iff] at hI ⊢
  obtain ⟨s, rfl⟩ := hI
  refine ⟨s, ?_⟩
  rw [Ideal.map_span]
  congr 1; ext p
  simp only [Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    simp [squarefreeMonomial_eq_monomial_finsetExp, map_monomial]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨squarefreeMonomial K w, ⟨w, hw, rfl⟩, ?_⟩
    simp [squarefreeMonomial_eq_monomial_finsetExp, map_monomial]

end Helpers

/-! ### 2. Backward differences of multichoose basis polynomials -/

section MultichooseDifferences

private def basisPoly (k t : ℕ) : ℕ :=
  if t < k then 0 else k.multichoose (t - k)

private lemma basisPoly_of_lt {k t : ℕ} (h : t < k) : basisPoly k t = 0 := by
  simp [basisPoly, h]

private lemma basisPoly_zero_eq (t : ℕ) : basisPoly 0 t = if t = 0 then 1 else 0 := by
  cases t with
  | zero => simp [basisPoly, Nat.multichoose_zero_right]
  | succ t => simp [basisPoly, Nat.multichoose_zero_succ]

private lemma basisPoly_self (k : ℕ) : basisPoly k k = 1 := by
  simp [basisPoly, Nat.multichoose_zero_right]

private lemma basisPoly_one_one : basisPoly 1 1 = 1 := by
  simp [basisPoly, Nat.multichoose_zero_right]

private lemma basisPoly_one_two : basisPoly 1 2 = 1 := by
  simp [basisPoly]

private lemma basisPoly_two_two : basisPoly 2 2 = 1 := by
  simp [basisPoly, Nat.multichoose_zero_right]

private lemma basisPoly_mono (k t : ℕ) : basisPoly (k + 1) t ≤ basisPoly (k + 1) (t + 1) := by
  by_cases h1 : t < k + 1
  · simp [basisPoly, h1]
  · have hle : k + 1 ≤ t := Nat.not_lt.mp h1
    have hle' : k + 1 ≤ t + 1 := Nat.le_succ_of_le hle
    have hnot : ¬ t + 1 < k + 1 := Nat.not_lt.mpr hle'
    simp only [basisPoly, h1, ↓reduceIte, hnot]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hle
    rw [hm, show m + (k + 1) + 1 - (k + 1) = m + 1 by omega,
      show m + (k + 1) - (k + 1) = m by omega, Nat.multichoose_succ_succ]
    exact Nat.le_add_left _ _

private lemma basisPoly_sub_succ (k t : ℕ) :
    basisPoly (k + 1) (t + 1) - basisPoly (k + 1) t = basisPoly k t := by
  rcases lt_trichotomy t k with hlt | heq | hgt
  · have h1 : t + 1 < k + 1 := Nat.succ_lt_succ hlt
    have h2 : t < k + 1 := Nat.lt_succ_of_lt hlt
    simp [basisPoly, hlt, h1, h2]
  · subst heq
    simp [basisPoly, Nat.multichoose_zero_right]
  · have h1 : ¬ t + 1 < k + 1 := by omega
    have h2 : ¬ t < k + 1 := by omega
    have h3 : ¬ t < k := by omega
    simp only [basisPoly, h1, ↓reduceIte, h2, h3]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hgt)
    rw [hm, show m + (k + 1) + 1 - (k + 1) = m + 1 by omega,
      show m + (k + 1) - (k + 1) = m by omega,
      show m + (k + 1) - k = m + 1 by omega, Nat.multichoose_succ_succ]
    omega

end MultichooseDifferences

/-! ### 3. Regular linear-form step and Hilbert-function depth bounds -/

section HilbertDepthBounds

attribute [local instance] MvPolynomial.gradedAlgebra

private structure GradedSMod (V : Type v) (K : Type u) (M : Type (max u v)) [Field K]
    [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M] where
  deg : ℕ → Submodule K M
  [decomp : DirectSum.Decomposition deg]
  deg_finite : ∀ t : ℕ, Module.Finite K (deg t)
  graded_smul : ∀ {i j : ℕ} {r : MvPolynomial V K} {m : M},
    r ∈ homogeneousSubmodule V K i → m ∈ deg j → r • m ∈ deg (i + j)

attribute [local instance] GradedSMod.decomp

private lemma exists_isSMulRegular_degOne {V : Type v} {K : Type u} {M : Type (max u v)}
    [Field K] [Infinite K] [Finite V] [AddCommGroup M] [Module K M]
    [Module (MvPolynomial V K) M] [IsScalarTower K (MvPolynomial V K) M]
    [Module.Finite (MvPolynomial V K) M] (_G : GradedSMod V K M)
    (h1 : 1 ≤ (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M)) :
    ∃ ℓ ∈ homogeneousSubmodule V K 1, IsSMulRegular M ℓ := by
  classical
  let S := MvPolynomial V K
  let 𝔪 := idealOfVars V K
  let L₁ := homogeneousSubmodule V K 1
  have hfin : (associatedPrimes S M).Finite := associatedPrimes.finite S M
  let toSub : Ideal S → Submodule K L₁ := fun p ↦ (p.restrictScalars K).comap L₁.subtype
  let s : Finset (Submodule K L₁) := hfin.toFinset.image toSub
  have hs : ∀ P ∈ s, P ≠ ⊤ := by
    intro P hP htop
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hP
    have hp_ass : p ∈ associatedPrimes S M := hfin.mem_toFinset.mp hp
    have hm_le : 𝔪 ≤ p := by
      dsimp only [𝔪]
      rw [idealOfVars, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      have hv_mem : (X v : S) ∈ L₁ := (mem_homogeneousSubmodule 1 (X v)).mpr (isHomogeneous_X K v)
      have hv_in : (⟨X v, hv_mem⟩ : L₁) ∈ toSub p := htop ▸ Submodule.mem_top
      exact hv_in
    have hall : ∀ p ∈ associatedPrimes S M, ¬ 𝔪 ≤ p :=
      ((𝔪.one_le_depth_tfae (ModuleCat.of S M)).out 1 3).mp h1
    exact hall p hp_ass hm_le
  obtain ⟨ℓ, hℓ⟩ := exists_notMem_finset_of_infinite s hs
  refine ⟨ℓ.val, ℓ.property, ?_⟩
  by_contra hnot
  have hmemU : ℓ.val ∈ ⋃ p ∈ associatedPrimes S M, (p : Set S) := by
    rw [biUnion_associatedPrimes_eq_compl_regular S M]
    exact hnot
  rw [Set.mem_iUnion₂] at hmemU
  obtain ⟨p, hp_ass, hℓp⟩ := hmemU
  exact hℓ (toSub p) (Finset.mem_image_of_mem toSub (hfin.mem_toFinset.mpr hp_ass)) hℓp

private lemma decompose_smul_degOne_eq {V : Type v} {K : Type u} {M : Type (max u v)} [Field K]
    [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) {ℓ : MvPolynomial V K} (hℓ : ℓ ∈ homogeneousSubmodule V K 1)
    (y : M) :
    ((DirectSum.decompose G.deg (ℓ • y) 0 : M) = 0) ∧
      (∀ k : ℕ, (DirectSum.decompose G.deg (ℓ • y) (k + 1) : M) =
        ℓ • (DirectSum.decompose G.deg y k : M)) := by
  classical
  let dec := DirectSum.decompose G.deg y
  have hy_sum : y = ∑ j ∈ dec.support, (dec j : M) :=
    (DirectSum.sum_support_decompose G.deg y).symm
  have hmul_sum : ℓ • y = ∑ j ∈ dec.support, ℓ • (dec j : M) := by
    conv_lhs => rw [hy_sum]
    rw [Finset.smul_sum]
  have hdec_eq : DirectSum.decompose G.deg (ℓ • y) =
      ∑ j ∈ dec.support, DirectSum.decompose G.deg (ℓ • (dec j : M)) := by
    rw [hmul_sum]
    exact map_sum (DirectSum.decomposeAddEquiv G.deg) _ _
  have hterm : ∀ (j i : ℕ),
      (DirectSum.decompose G.deg (ℓ • (dec j : M)) i : M) =
        if 1 + j = i then ℓ • (dec j : M) else 0 := by
    intro j i
    have hmem : ℓ • (dec j : M) ∈ G.deg (1 + j) := G.graded_smul hℓ (dec j).property
    rw [DirectSum.decompose_of_mem G.deg hmem]
    by_cases hij : 1 + j = i
    · subst hij; simp
    · simp only [hij, ↓reduceIte]
      rw [@DirectSum.of_eq_of_ne ℕ (fun t ↦ ↥(G.deg t)) _ _ (1 + j) i
        ⟨ℓ • (dec j : M), hmem⟩ (Ne.symm hij), ZeroMemClass.coe_zero]
  have hcoe_sum : ∀ (f : ℕ → ⨁ (i : ℕ), G.deg i) (s : Finset ℕ) (i : ℕ),
      ((∑ j ∈ s, f j) i : M) = ∑ j ∈ s, (f j i : M) := by
    intro f s i
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, DirectSum.add_apply, Submodule.coe_add, ih]
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [hdec_eq, hcoe_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hterm j 0]
    simp
  · rw [hdec_eq, hcoe_sum]
    have hsum : (∑ j ∈ dec.support,
          ((DirectSum.decompose G.deg (ℓ • (dec j : M)) (k + 1) : G.deg (k + 1)) : M)) =
        ∑ j ∈ dec.support, if j = k then ℓ • (dec k : M) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hterm j (k + 1)]
      split_ifs with h1 h2 h2
      · have hj : j = k := by omega
        subst hj; rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    rw [hsum]
    by_cases hk : k ∈ dec.support
    · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
        (fun hk' ↦ absurd hk hk')]
      simp
      rfl
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        split_ifs with hjk
        · exact absurd (hjk ▸ hj) hk
        · rfl]
      have hk0 : (dec k : M) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hk, ZeroMemClass.coe_zero]
      rw [hk0, smul_zero]

private lemma quotStep_hom {V : Type v} {K : Type u} {M : Type (max u v)} [Field K] [Finite V]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) {ℓ : MvPolynomial V K} (hℓ : ℓ ∈ homogeneousSubmodule V K 1) :
    (ℓ • (⊤ : Submodule (MvPolynomial V K) M)).IsHomogeneous G.deg := by
  intro t x hx
  rw [Submodule.mem_smul_pointwise_iff_exists] at hx
  obtain ⟨y, _, rfl⟩ := hx
  rcases t with _ | k
  · rw [(decompose_smul_degOne_eq G hℓ y).1]
    exact Submodule.zero_mem _
  · rw [(decompose_smul_degOne_eq G hℓ y).2 k]
    rw [Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨_, trivial, rfl⟩

private lemma quotStep_iSupIndep {V : Type v} {K : Type u} {M : Type (max u v)} [Field K]
    [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) {ℓ : MvPolynomial V K} (hℓ : ℓ ∈ homogeneousSubmodule V K 1) :
    let U : Submodule (MvPolynomial V K) M := ℓ • (⊤ : Submodule (MvPolynomial V K) M)
    iSupIndep (fun t ↦ (G.deg t).map (U.mkQ.restrictScalars K)) := by
  classical
  intro U
  have hker : LinearMap.ker (U.mkQ.restrictScalars K) ⊓ (⨆ t, G.deg t) ≤
      ⨆ t, LinearMap.ker (U.mkQ.restrictScalars K) ⊓ G.deg t := by
    intro x ⟨hx_ker, _⟩
    have hxU : x ∈ U := by simpa using hx_ker
    rw [← DirectSum.sum_support_decompose G.deg x]
    refine Submodule.sum_mem _ fun t _ ↦ Submodule.mem_iSup_of_mem t ⟨?_, ?_⟩
    · simpa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using
        quotStep_hom G hℓ t hxU
    · exact (DirectSum.decompose G.deg x t).property
  exact iSupIndep.map_of_ker_inf_iSup_le
    (DirectSum.Decomposition.isInternal G.deg).submodule_iSupIndep
    (U.mkQ.restrictScalars K) hker

private lemma quotStep_iSup_top {V : Type v} {K : Type u} {M : Type (max u v)} [Field K]
    [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) (ℓ : MvPolynomial V K) :
    let U : Submodule (MvPolynomial V K) M := ℓ • (⊤ : Submodule (MvPolynomial V K) M)
    (⨆ t, (G.deg t).map (U.mkQ.restrictScalars K)) = ⊤ := by
  intro U
  rw [← Submodule.map_iSup, (DirectSum.Decomposition.isInternal G.deg).submodule_iSup_eq_top,
    Submodule.map_top, LinearMap.range_restrictScalars, Submodule.range_mkQ,
    Submodule.restrictScalars_top]

private noncomputable def quotStep {V : Type v} {K : Type u} {M : Type (max u v)} [Field K]
    [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) {ℓ : MvPolynomial V K} (hℓ : ℓ ∈ homogeneousSubmodule V K 1) :
    GradedSMod V K (QuotSMulTop ℓ M) :=
  let U : Submodule (MvPolynomial V K) M := ℓ • (⊤ : Submodule (MvPolynomial V K) M)
  let degQ : ℕ → Submodule K (QuotSMulTop ℓ M) := fun t ↦
    (G.deg t).map (U.mkQ.restrictScalars K)
  { deg := degQ
    decomp := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (quotStep_iSupIndep G hℓ) (quotStep_iSup_top G ℓ)).chooseDecomposition
    deg_finite := fun t ↦ by
      let _ := G.deg_finite t
      let φt : G.deg t →ₗ[K] degQ t :=
        LinearMap.codRestrict (degQ t) ((U.mkQ.restrictScalars K).comp (G.deg t).subtype)
          fun x ↦ Submodule.mem_map_of_mem x.property
      have hsurj : Function.Surjective φt := by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact Module.Finite.of_surjective φt hsurj
    graded_smul := fun {i j} r m hr hm ↦ by
      rcases hm with ⟨x, hx, rfl⟩
      exact ⟨r • x, G.graded_smul hr hx, rfl⟩ }

private lemma quotStep_finrank_add_and_mono {V : Type v} {K : Type u} {M : Type (max u v)}
    [Field K] [Finite V] [AddCommGroup M] [Module K M] [Module (MvPolynomial V K) M]
    [IsScalarTower K (MvPolynomial V K) M] [Module.Finite (MvPolynomial V K) M]
    (G : GradedSMod V K M) {ℓ : MvPolynomial V K} (hℓ : ℓ ∈ homogeneousSubmodule V K 1)
    (hreg : IsSMulRegular M ℓ) :
    (∀ t : ℕ, Module.finrank K (G.deg t) ≤ Module.finrank K (G.deg (t + 1))) ∧
    Module.finrank K ((quotStep G hℓ).deg 0) = Module.finrank K (G.deg 0) ∧
    (∀ t : ℕ, Module.finrank K ((quotStep G hℓ).deg (t + 1)) + Module.finrank K (G.deg t) =
      Module.finrank K (G.deg (t + 1))) ∧
    (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (QuotSMulTop ℓ M)) + 1 =
      (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M) := by
  classical
  let S := MvPolynomial V K
  let U : Submodule S M := ℓ • (⊤ : Submodule S M)
  have hℓ_m : ℓ ∈ idealOfVars V K := by
    rw [← irrelevant_homogeneousSubmodule_eq_idealOfVars]
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
      ((mem_homogeneousSubmodule 1 ℓ).mp hℓ)
  have hsmul_K : ∀ (t : ℕ) (x : M), x ∈ G.deg t → ℓ • x ∈ G.deg (t + 1) := fun t x hx ↦ by
    rw [add_comm t 1]
    exact G.graded_smul hℓ hx
  let mulMap : ∀ t : ℕ, G.deg t →ₗ[K] G.deg (t + 1) := fun t ↦
    { toFun := fun x ↦ ⟨ℓ • x.val, hsmul_K t x.val x.property⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add ℓ x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (by
        rw [RingHom.id_apply]
        change ℓ • (c • x.val) = c • (ℓ • x.val)
        rw [← algebraMap_smul S c x.val, ← algebraMap_smul S c (ℓ • x.val), smul_comm]) }
  have hmul_inj : ∀ t : ℕ, Function.Injective (mulMap t) := fun t x y hxy ↦
    Subtype.ext (hreg (congrArg Subtype.val hxy))
  have hmono : ∀ t : ℕ, Module.finrank K (G.deg t) ≤ Module.finrank K (G.deg (t + 1)) := by
    intro t
    let _ := G.deg_finite t
    let _ := G.deg_finite (t + 1)
    exact (mulMap t).finrank_le_finrank_of_injective (hmul_inj t)
  have hpi : ∀ t : ℕ, ∃ (π : G.deg t →ₗ[K] (quotStep G hℓ).deg t),
      Function.Surjective π ∧ (∀ x : G.deg t, π x = 0 ↔ x.val ∈ U) := by
    intro t
    let π : G.deg t →ₗ[K] (quotStep G hℓ).deg t :=
      LinearMap.codRestrict ((quotStep G hℓ).deg t)
        ((U.mkQ.restrictScalars K).comp (G.deg t).subtype)
        fun x ↦ Submodule.mem_map_of_mem x.property
    refine ⟨π, ?_, fun x ↦ ?_⟩
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
      change U.mkQ x.val = 0 ↔ x.val ∈ U
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  refine ⟨hmono, ?_, ?_, ?_⟩
  · obtain ⟨π₀, hsurj₀, hker₀⟩ := hpi 0
    have hinj₀ : Function.Injective π₀ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hxU : x.val ∈ U := (hker₀ x).mp (LinearMap.mem_ker.mp hx)
      rw [Submodule.mem_smul_pointwise_iff_exists] at hxU
      obtain ⟨y, _, hy⟩ := hxU
      exact Subtype.ext (by
        have hx' : x.val = (DirectSum.decompose G.deg x.val 0 : M) :=
          (DirectSum.decompose_of_mem_same G.deg x.property).symm
        change x.val = 0
        rw [hx', ← hy, (decompose_smul_degOne_eq G hℓ y).1])
    exact (LinearEquiv.ofBijective π₀ ⟨hinj₀, hsurj₀⟩).finrank_eq.symm
  · intro t
    obtain ⟨π, hsurj, hker⟩ := hpi (t + 1)
    let _ := G.deg_finite t
    let _ := G.deg_finite (t + 1)
    have hrank := LinearMap.finrank_range_add_finrank_ker π
    have hrange_eq : Module.finrank K (LinearMap.range π) =
        Module.finrank K ((quotStep G hℓ).deg (t + 1)) := by
      rw [LinearMap.range_eq_top.mpr hsurj]
      exact finrank_top _ _
    have hker_eq : Module.finrank K (LinearMap.ker π) = Module.finrank K (G.deg t) := by
      let ψ : G.deg t →ₗ[K] LinearMap.ker π :=
        LinearMap.codRestrict (LinearMap.ker π) (mulMap t) fun x ↦ by
          rw [LinearMap.mem_ker, hker, Submodule.mem_smul_pointwise_iff_exists]
          exact ⟨x.val, trivial, rfl⟩
      have hψ_inj : Function.Injective ψ := fun x y hxy ↦
        hmul_inj t (congrArg Subtype.val hxy)
      have hψ_surj : Function.Surjective ψ := by
        rintro ⟨x, hx⟩
        have hxU : x.val ∈ U := (hker x).mp (LinearMap.mem_ker.mp hx)
        rw [Submodule.mem_smul_pointwise_iff_exists] at hxU
        obtain ⟨y, _, hy⟩ := hxU
        have hx_dec : x.val = (DirectSum.decompose G.deg x.val (t + 1) : M) :=
          (DirectSum.decompose_of_mem_same G.deg x.property).symm
        have hy_eq : x.val = ℓ • (DirectSum.decompose G.deg y t : M) := by
          rw [hx_dec, ← hy, (decompose_smul_degOne_eq G hℓ y).2 t]
        refine ⟨DirectSum.decompose G.deg y t, Subtype.ext (Subtype.ext hy_eq.symm)⟩
      exact (LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩).finrank_eq.symm
    rw [← hrange_eq, ← hker_eq]
    exact hrank
  · exact (idealOfVars V K).depth_quotSMulTop_succ_eq_depth (ModuleCat.of S M) hℓ_m hreg

private noncomputable def subquotientDeg {V : Type v} {K : Type u} [Field K]
    (I J : Ideal (MvPolynomial V K)) (t : ℕ) :
    Submodule K
      ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
        Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
          (J : Submodule (MvPolynomial V K) (MvPolynomial V K))) :=
  let S := MvPolynomial V K
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  ((homogeneousSubmodule V K t).comap
    ((I : Submodule S S).subtype.restrictScalars K)).map (Jsub.mkQ.restrictScalars K)

private lemma mem_subquotientDeg_iff {V : Type v} {K : Type u} [Field K]
    {I J : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    (t : ℕ)
    (y : (I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
      Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
        (J : Submodule (MvPolynomial V K) (MvPolynomial V K))) :
    y ∈ subquotientDeg I J t ↔
      ∀ α ∈ (PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp hI hJ y).support,
        α.val.degree = t := by
  let S := MvPolynomial V K
  let eK := PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp hI hJ
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨f, hfI⟩, hf_deg, rfl⟩ α hα
    have hf_hom : f.IsHomogeneous t := (mem_homogeneousSubmodule t f).mp hf_deg
    have hcoeff : (eK (Submodule.Quotient.mk ⟨f, hfI⟩)) α = f.coeff α.val :=
      PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_apply hI hJ ⟨f, hfI⟩ α
    have hne : f.coeff α.val ≠ 0 := hcoeff ▸ Finsupp.mem_support_iff.mp hα
    rw [Finsupp.degree_eq_weight_one]
    exact hf_hom hne
  · intro hdeg
    have hy_eq : y = eK.symm (eK y) := (eK.symm_apply_apply y).symm
    rw [hy_eq, PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp_symm_apply]
    let p : S := (eK y).sum fun α c ↦ monomial α.val c
    have hpI : p ∈ I := I.sum_mem fun α _ ↦ by
      dsimp only
      rw [← mul_one ((eK y) α), ← C_mul_monomial]
      exact I.mul_mem_left _ α.property.1
    have hp_deg : p ∈ homogeneousSubmodule V K t := by
      dsimp only [p]
      rw [Finsupp.sum]
      exact (homogeneousSubmodule V K t).sum_mem fun α hα ↦ by
        rw [mem_homogeneousSubmodule]
        exact isHomogeneous_monomial _ (hdeg α hα)
    exact ⟨⟨p, hpI⟩, hp_deg, rfl⟩

private lemma gradedSubquotient_iSupIndep {V : Type v} {K : Type u} [Field K]
    {I J : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    iSupIndep (subquotientDeg I J) := by
  classical
  let S := MvPolynomial V K
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  let M := (I : Submodule S S) ⧸ Jsub
  let eK := PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp hI hJ
  rw [iSupIndep_def]
  intro t
  rw [disjoint_iff]
  refine le_antisymm ?_ bot_le
  intro y ⟨hyt, hy_other⟩
  rw [Submodule.mem_bot]
  have hdeg_eq : ∀ α ∈ (eK y).support, α.val.degree = t := (mem_subquotientDeg_iff hI hJ t y).mp hyt
  let S₀ : Submodule K M :=
    { carrier := {z | ∀ α ∈ (eK z).support, α.val.degree ≠ t}
      add_mem' := fun ha hb α hα ↦ by
        rw [map_add] at hα
        rcases Finset.mem_union.mp (Finsupp.support_add hα) with h | h
        · exact ha α h
        · exact hb α h
      zero_mem' := fun α hα ↦ by simp at hα
      smul_mem' := fun c a ha α hα ↦ by
        rw [map_smul] at hα
        exact ha α (Finsupp.support_smul hα) }
  have hle_supp : (⨆ j, ⨆ (_ : j ≠ t), subquotientDeg I J j) ≤ S₀ :=
    iSup₂_le fun j hj z hz α hα ↦ by
      rw [(mem_subquotientDeg_iff hI hJ j z).mp hz α hα]
      exact hj
  have hdeg_ne : ∀ α ∈ (eK y).support, α.val.degree ≠ t := hle_supp hy_other
  have he0 : eK y = 0 := by
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro α hα
    exact hdeg_ne α hα (hdeg_eq α hα)
  exact eK.injective (he0.trans (map_zero eK).symm)

private lemma gradedSubquotient_iSup_top {V : Type v} {K : Type u} [Field K]
    {I J : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) :
    iSup (subquotientDeg I J) = ⊤ := by
  classical
  let S := MvPolynomial V K
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  rw [eq_top_iff]
  intro y _
  induction y using Submodule.Quotient.induction_on with | H x =>
  let dec := DirectSum.decompose (homogeneousSubmodule V K) x.val
  have hx_sum : x.val = ∑ t ∈ dec.support, (dec t : S) :=
    (DirectSum.sum_support_decompose (homogeneousSubmodule V K) x.val).symm
  have hI_hom := hI.isHomogeneous
  have hcoe_sum : ∀ s : Finset ℕ,
      (∑ t ∈ s,
          (Submodule.Quotient.mk ⟨(dec t : S), hI_hom t x.property⟩ : (I : Submodule S S) ⧸ Jsub)) =
        Submodule.Quotient.mk
          ⟨∑ t ∈ s, (dec t : S), I.sum_mem fun t _ ↦ hI_hom t x.property⟩ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp; rfl
    | @insert a s has ih =>
      rw [Finset.sum_insert has, ih, ← Submodule.Quotient.mk_add]
      congr 1; apply Subtype.ext
      change (dec a : S) + ∑ t ∈ s, (dec t : S) = ∑ t ∈ insert a s, (dec t : S)
      rw [Finset.sum_insert has]
  have hy_sum : Submodule.Quotient.mk x =
      ∑ t ∈ dec.support,
        (Submodule.Quotient.mk ⟨(dec t : S), hI_hom t x.property⟩ :
            (I : Submodule S S) ⧸ Jsub) := by
    rw [hcoe_sum dec.support]
    congr 1; apply Subtype.ext
    exact hx_sum
  rw [hy_sum]
  refine Submodule.sum_mem _ fun t _ ↦ Submodule.mem_iSup_of_mem t ?_
  exact ⟨⟨_, hI_hom t x.property⟩, (dec t).property, rfl⟩

private noncomputable def gradedSubquotient {V : Type v} {K : Type u} [Field K] [Finite V]
    (I J : Ideal (MvPolynomial V K)) (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    GradedSMod V K
      ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
        Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
          (J : Submodule (MvPolynomial V K) (MvPolynomial V K))) :=
  let S := MvPolynomial V K
  let Jsub : Submodule S I := Submodule.comap (I : Submodule S S).subtype (J : Submodule S S)
  { deg := subquotientDeg I J
    decomp := (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (gradedSubquotient_iSupIndep hI hJ) (gradedSubquotient_iSup_top hI)).chooseDecomposition
    deg_finite := fun t ↦ by
      let _ := TauCeti.homogeneousSubmodule_moduleFinite (σ := V) (R := K) t
      let homSub := (homogeneousSubmodule V K t).comap
        ((I : Submodule S S).subtype.restrictScalars K)
      let ιI : homSub →ₗ[K] homogeneousSubmodule V K t :=
        LinearMap.codRestrict (homogeneousSubmodule V K t)
          (((I : Submodule S S).subtype.restrictScalars K).comp homSub.subtype) fun x ↦ x.property
      have hιI_inj : Function.Injective ιI := fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : homogeneousSubmodule V K t ↦ (z : S)) hab))
      have hfinI : Module.Finite K homSub := Module.Finite.of_injective ιI hιI_inj
      let πI : homSub →ₗ[K] subquotientDeg I J t :=
        LinearMap.codRestrict (subquotientDeg I J t)
          ((Jsub.mkQ.restrictScalars K).comp homSub.subtype)
          fun x ↦ Submodule.mem_map_of_mem x.property
      have hπI_surj : Function.Surjective πI := by
        rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
      exact Module.Finite.of_surjective πI hπI_surj
    graded_smul := fun {i j} r m hr hm ↦ by
      rcases hm with ⟨⟨f, hfI⟩, hf_deg, rfl⟩
      refine ⟨⟨r * f, I.mul_mem_left r hfI⟩, ?_, ?_⟩
      · change (r * f).IsHomogeneous (i + j)
        exact ((mem_homogeneousSubmodule i r).mp hr).mul ((mem_homogeneousSubmodule j f).mp hf_deg)
      · exact (Jsub.mkQ.map_smul r ⟨f, hfI⟩).symm }

private lemma degree_finsetExp {V : Type v} (w : Finset V) :
    (finsetExp w).degree = w.card := by
  classical
  rw [finsetExp_def, map_sum]
  simp

private lemma finrank_gradedSubquotient_deg {V : Type v} {K : Type u} [Field K] [Fintype V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) (d : ℕ)
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    (t : ℕ) :
    Module.finrank K ((gradedSubquotient I J hI.isMonomialIdeal hJ.isMonomialIdeal).deg t) =
      ∑ k ∈ Finset.Icc d (Fintype.card V),
        Set.ncard {w : Finset V |
            squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k} *
          basisPoly k t := by
  classical
  let A := {α : V →₀ ℕ | monomial α (1 : K) ∈ I ∧ monomial α (1 : K) ∉ J}
  let At := {α : V →₀ ℕ | α ∈ A ∧ α.degree = t}
  let eK := PaperLib.MvPolynomial.monomialSubquotientEquivFinsupp
    hI.isMonomialIdeal hJ.isMonomialIdeal
  let incl : ↥At → ↥A := fun α ↦ ⟨α.val, α.property.1⟩
  have hincl : Function.Injective incl := fun a b hab ↦
    Subtype.ext (congrArg (fun z : ↥A ↦ (z : V →₀ ℕ)) hab)
  let fwd : subquotientDeg I J t →ₗ[K] (↥At →₀ K) :=
    { toFun := fun y ↦ Finsupp.comapDomain incl (eK y.val) hincl.injOn
      map_add' := fun y₁ y₂ ↦ by
        ext α
        change (eK (y₁.val + y₂.val)) (incl α) = _
        rw [map_add]
        rfl
      map_smul' := fun c y ↦ by
        ext α
        change (eK (c • y.val)) (incl α) = c * (eK y.val) (incl α)
        rw [map_smul, smul_apply, smul_eq_mul] }
  have hfwd_inj : Function.Injective fwd := by
    intro y₁ y₂ hxy
    apply Subtype.ext; apply eK.injective; ext α
    by_cases hα : α.val.degree = t
    · have hα_mem : α.val ∈ At := ⟨α.property, hα⟩
      have heq := DFunLike.congr_fun hxy ⟨α.val, hα_mem⟩
      simpa [fwd, incl] using heq
    · have h1 : α ∉ (eK y₁.val).support := fun hmem ↦
        hα ((mem_subquotientDeg_iff hI.isMonomialIdeal hJ.isMonomialIdeal t y₁.val).mp y₁.property
            α hmem)
      have h2 : α ∉ (eK y₂.val).support := fun hmem ↦
        hα ((mem_subquotientDeg_iff hI.isMonomialIdeal hJ.isMonomialIdeal t y₂.val).mp y₂.property
            α hmem)
      rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
  have hfwd_surj : Function.Surjective fwd := by
    intro g
    let g' : ↥A →₀ K := g.mapDomain incl
    have hg' : ∀ α ∈ g'.support, α.val.degree = t := by
      intro α hα
      obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hα)
      exact β.property.2
    refine ⟨⟨eK.symm g', (mem_subquotientDeg_iff hI.isMonomialIdeal hJ.isMonomialIdeal t _).mpr
      fun α hα ↦ by
        rw [eK.apply_symm_apply] at hα
        exact hg' α hα⟩, ?_⟩
    ext α
    change (eK (eK.symm g')) (incl α) = g α
    rw [eK.apply_symm_apply]
    exact Finsupp.mapDomain_apply_of_injective hincl g α
  let eDeg : (gradedSubquotient I J hI.isMonomialIdeal hJ.isMonomialIdeal).deg t ≃ₗ[K] (↥At →₀ K) :=
    LinearEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩
  let toFunDeg : ↥At → (V → Fin (t + 1)) := fun α v ↦
    ⟨α.val v, Nat.lt_succ_of_le (by
      have hle : α.val v ≤ α.val.degree := Finsupp.le_degree v α.val
      have hdt : α.val.degree = t := α.property.2
      omega)⟩
  have htoFun_inj : Function.Injective toFunDeg := fun a b hab ↦ Subtype.ext (Finsupp.ext fun v ↦
    congrArg Fin.val (congrFun hab v))
  let _ : Finite ↥At := Finite.of_injective toFunDeg htoFun_inj
  let _ : Fintype ↥At := Fintype.ofFinite ↥At
  let eFin : (↥At →₀ K) ≃ₗ[K] (↥At → K) := Finsupp.linearEquivFunOnFinite K K ↥At
  have hrank :
      Module.finrank K ((gradedSubquotient I J hI.isMonomialIdeal hJ.isMonomialIdeal).deg t) =
      Fintype.card ↥At := by
    rw [eDeg.finrank_eq, eFin.finrank_eq, Module.finrank_fintype_fun_eq_card]
  rw [hrank]
  let P := {w : Finset V | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J}
  let _ : Fintype ↥P := inferInstance
  let suppMap : ↥At → ↥P := fun α ↦
    ⟨α.val.support,
      hI.monomial_one_mem_iff_squarefreeMonomial_mem.mp α.property.1.1,
      fun h ↦ α.property.1.2 (hJ.monomial_one_mem_iff_squarefreeMonomial_mem.mpr h)⟩
  have hfiber_card : ∀ w : ↥P,
      Fintype.card {α : ↥At // suppMap α = w} = basisPoly w.val.card t := by
    intro w
    let eFiber : {α : ↥At // suppMap α = w} ≃ {β : ↥w.val →₀ ℕ // w.val.card + β.degree = t} :=
      { toFun := fun α ↦
          ⟨(α.val.val - finsetExp w.val).comapDomain Subtype.val Subtype.val_injective.injOn, by
            have hsupp_w : α.val.val.support = w.val := congrArg Subtype.val α.property
            have hle : finsetExp w.val ≤ α.val.val :=
                finsetExp_le_iff.mpr (hsupp_w ▸ Set.Subset.rfl)
            have hsupp_sub : ↑(α.val.val - finsetExp w.val).support ⊆
                Set.range (Subtype.val : ↥w.val → V) := by
              intro v hv
              have hv_supp : v ∈ w.val := by
                rw [← hsupp_w, Finsupp.mem_support_iff]
                rw [Finset.mem_coe, Finsupp.mem_support_iff] at hv
                intro hv0; apply hv; simp [hv0]
              exact ⟨⟨v, hv_supp⟩, rfl⟩
            have hmap := Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective
              (α.val.val - finsetExp w.val) hsupp_sub
            have hdeg_eq : (finsetExp w.val +
                ((α.val.val - finsetExp w.val).comapDomain (Subtype.val : ↥w.val → V)
                  Subtype.val_injective.injOn).mapDomain (Subtype.val : ↥w.val →
                      V)).degree = t := by
              rw [hmap, add_tsub_cancel_of_le hle]
              exact α.val.property.2
            rwa [map_add, degree_finsetExp,
              Finsupp.degree_mapDomain (Subtype.val : ↥w.val → V)] at hdeg_eq⟩
        invFun := fun β ↦
          ⟨⟨finsetExp w.val + β.val.mapDomain Subtype.val, by
            have hsupp : (finsetExp w.val +
                β.val.mapDomain (Subtype.val : ↥w.val → V)).support = w.val := by
              ext v
              rw [Finsupp.mem_support_iff, add_apply]
              by_cases hv : v ∈ w.val
              · rw [finsetExp_apply]; simp [hv]
              · have h0 : β.val.mapDomain (Subtype.val : ↥w.val → V) v = 0 :=
                  Finsupp.mapDomain_of_notMem_range β.val v
                    (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hv hu)
                rw [finsetExp_apply]; simp [hv, h0]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem, hsupp]; exact w.property.1
            · rw [hJ.monomial_one_mem_iff_squarefreeMonomial_mem, hsupp]; exact w.property.2
            · rw [map_add, degree_finsetExp, Finsupp.degree_mapDomain]; exact β.property⟩,
            Subtype.ext (by
              ext v
              rw [Finsupp.mem_support_iff, add_apply]
              by_cases hv : v ∈ w.val
              · rw [finsetExp_apply]; simp [hv]
              · have h0 : β.val.mapDomain (Subtype.val : ↥w.val → V) v = 0 :=
                  Finsupp.mapDomain_of_notMem_range β.val v
                    (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hv hu)
                rw [finsetExp_apply]; simp [hv, h0])⟩
        left_inv := fun α ↦ Subtype.ext (Subtype.ext (by
          have hsupp_w : α.val.val.support = w.val := congrArg Subtype.val α.property
          have hle : finsetExp w.val ≤ α.val.val := finsetExp_le_iff.mpr (hsupp_w ▸ Set.Subset.rfl)
          have hsupp_sub : ↑(α.val.val - finsetExp w.val).support ⊆
              Set.range (Subtype.val : ↥w.val → V) := by
            intro v hv
            have hv_supp : v ∈ w.val := by
              rw [← hsupp_w, Finsupp.mem_support_iff]
              rw [Finset.mem_coe, Finsupp.mem_support_iff] at hv
              intro hv0; apply hv; simp [hv0]
            exact ⟨⟨v, hv_supp⟩, rfl⟩
          change finsetExp w.val + _ = α.val.val
          rw [Finsupp.mapDomain_comapDomain Subtype.val Subtype.val_injective _ hsupp_sub,
            add_tsub_cancel_of_le hle]))
        right_inv := fun β ↦ Subtype.ext (by
          change ((finsetExp w.val + β.val.mapDomain Subtype.val - finsetExp w.val).comapDomain
            Subtype.val Subtype.val_injective.injOn) = β.val
          rw [add_tsub_cancel_left]
          exact Finsupp.comapDomain_mapDomain Subtype.val Subtype.val_injective β.val) }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eFiber]
    by_cases ht : t < w.val.card
    · rw [basisPoly_of_lt ht]
      have : IsEmpty {β : ↥w.val →₀ ℕ // w.val.card + β.degree = t} := ⟨fun β ↦ by
        have h : w.val.card + β.val.degree = t := β.property; omega⟩
      simp
    · simp only [basisPoly, ht, ↓reduceIte]
      let eSub : {β : ↥w.val →₀ ℕ // w.val.card + β.degree = t} ≃
          ↥{β : ↥w.val →₀ ℕ | β.degree = t - w.val.card} :=
        { toFun := fun β ↦ ⟨β.val, Nat.eq_sub_of_add_eq' β.property⟩
          invFun := fun β ↦ ⟨β.val, by
            have h : β.val.degree = t - w.val.card := β.property
            rw [h, Nat.add_sub_of_le (Nat.not_lt.mp ht)]⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eSub,
        ← TauCeti.finrank_homogeneousSubmodule ↥w.val K (t - w.val.card),
        TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_coe]
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv suppMap).symm, Fintype.card_sigma]
  simp_rw [hfiber_card]
  have hmap : ∀ w ∈ (Finset.univ : Finset ↥P), w.val.card ∈ Finset.Icc d (Fintype.card V) := by
    intro w _
    exact Finset.mem_Icc.mpr ⟨hd w.val w.property.1 w.property.2, w.val.card_le_univ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun w : ↥P ↦ basisPoly w.val.card t)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsum_const : ∑ x ∈ (Finset.univ : Finset ↥P).filter (fun w ↦ w.val.card = k),
        basisPoly x.val.card t =
      ((Finset.univ : Finset ↥P).filter (fun w ↦ w.val.card = k)).card * basisPoly k t := by
    rw [Finset.sum_congr rfl (fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2]), Finset.sum_const, smul_eq_mul]
  rw [hsum_const]
  congr 1
  let Pk := {w : Finset V | squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k}
  let eCard : ↥((Finset.univ : Finset ↥P).filter (fun w ↦ w.val.card = k)) ≃ ↥Pk :=
    { toFun := fun w ↦ ⟨w.val.val, w.val.property.1, w.val.property.2,
        (Finset.mem_filter.mp w.property).2⟩
      invFun := fun w ↦ ⟨⟨w.val, w.property.1, w.property.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.property.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr eCard, ← Nat.card_eq_fintype_card,
    Set.ncard_def, Nat.card_eq_fintype_card]
  exact (Nat.card_eq_fintype_card).symm

private lemma sum_sub_sum_of_le {ι : Type*} (s : Finset ι) {f g : ι → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, g x) - ∑ x ∈ s, f x = ∑ x ∈ s, (g x - f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_le := h a (Finset.mem_insert_self a s)
    have hs_le : ∑ x ∈ s, f x ≤ ∑ x ∈ s, g x :=
      Finset.sum_le_sum fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    have ih' := ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)
    omega

private lemma exists_gradedStep_of_le_depth {V : Type v} {K : Type u} [Field K] [Infinite K]
    [Fintype V] {M₀ : Type (max u v)} [AddCommGroup M₀] [Module K M₀]
    [Module (MvPolynomial V K) M₀] [IsScalarTower K (MvPolynomial V K) M₀]
    [Module.Finite (MvPolynomial V K) M₀] (G₀ : GradedSMod V K M₀) (c : ℕ → ℕ) (d : ℕ)
    (hG₀ : ∀ t : ℕ, Module.finrank K (G₀.deg t) =
      ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly k t) :
    ∀ (i m : ℕ), i ≤ d →
      ((i + m : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M₀) →
      ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module K M)
        (_ : Module (MvPolynomial V K) M) (_ : IsScalarTower K (MvPolynomial V K) M)
        (_ : Module.Finite (MvPolynomial V K) M) (G : GradedSMod V K M),
        ((m : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M) ∧
        (∀ t < i, Module.finrank K (G.deg t) = 0) ∧
        (∀ t : ℕ, Module.finrank K (G.deg (t + i)) =
          ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - i) t) := by
  intro i
  induction i with
  | zero =>
    intro m _ hm
    refine ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, G₀,
      by simpa using hm, fun _ ht ↦ absurd ht (Nat.not_lt_zero _), fun t ↦ ?_⟩
    simpa using hG₀ t
  | succ i ih =>
    intro m hid hm
    have hm' : ((i + (m + 1) : ℕ) : ℕ∞) ≤
        (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M₀) := by
      rwa [show i + (m + 1) = i + 1 + m by omega]
    obtain ⟨M, _, _, _, _, _, G, hdepth, hlt, heq⟩ := ih (m + 1) (Nat.le_of_succ_le hid) hm'
    have h1 : 1 ≤ (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) M) :=
      le_trans (Nat.cast_le.mpr (Nat.le_add_left 1 m)) hdepth
    obtain ⟨ℓ, hℓ, hreg⟩ := exists_isSMulRegular_degOne G h1
    let G' := quotStep G hℓ
    obtain ⟨_, h0, hstep, hdepth_step⟩ := quotStep_finrank_add_and_mono G hℓ hreg
    refine ⟨QuotSMulTop ℓ M, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, G', ?_, ?_, ?_⟩
    · rw [← hdepth_step] at hdepth
      cases hd_q : (idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (QuotSMulTop ℓ M)) with
      | top => exact le_top
      | coe a =>
        rw [hd_q] at hdepth
        have hma : m + 1 ≤ a + 1 := by exact_mod_cast hdepth
        exact Nat.cast_le.mpr (by omega)
    · intro t ht
      cases t with
      | zero =>
        dsimp only [G']
        rw [h0]
        cases i with
        | zero =>
          have h00 := heq 0
          simp only [tsub_zero] at h00
          rw [h00]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkd := (Finset.mem_Icc.mp hk).1
          have hk_ge : 1 ≤ k := by omega
          rw [basisPoly_of_lt hk_ge, mul_zero]
        | succ i' =>
          exact hlt 0 (Nat.succ_pos i')
      | succ u =>
        have hstep_u := hstep u
        have hu_zero : Module.finrank K (G.deg (u + 1)) = 0 := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with hult | hueq
          · exact hlt (u + 1) hult
          · rw [hueq]
            have h00 := heq 0
            rw [zero_add] at h00
            rw [h00]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hkd := (Finset.mem_Icc.mp hk).1
            rw [basisPoly_of_lt (by omega), mul_zero]
        dsimp only [G']
        omega
    · intro t
      have hstep_t := hstep (t + i)
      rw [show (t + (i + 1)) = (t + i + 1) by omega]
      have h1_t : Module.finrank K (G.deg (t + i + 1)) =
          ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - i) (t + 1) := by
        rw [show t + i + 1 = (t + 1) + i by omega]
        exact heq (t + 1)
      have h2_t : Module.finrank K (G.deg (t + i)) =
          ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - i) t := heq t
      have hsub : Module.finrank K (G'.deg (t + i + 1)) =
          Module.finrank K (G.deg (t + i + 1)) - Module.finrank K (G.deg (t + i)) := by
        dsimp only [G']
        omega
      rw [hsub, h1_t, h2_t, sum_sub_sum_of_le]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkd := (Finset.mem_Icc.mp hk).1
        have hkm : k - i = (k - (i + 1)) + 1 := by omega
        rw [hkm, ← Nat.mul_sub, basisPoly_sub_succ]
      · intro k hk
        have hkd := (Finset.mem_Icc.mp hk).1
        have hkm : k - i = (k - (i + 1)) + 1 := by omega
        rw [hkm]
        exact Nat.mul_le_mul_left _ (basisPoly_mono (k - (i + 1)) t)

private lemma sum_Icc_basisPoly_zero {V : Type v} [Fintype V] (c : ℕ → ℕ) (d : ℕ)
    (hc : ∀ j : ℕ, Fintype.card V < j → c j = 0) :
    (∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) 0) = c d := by
  by_cases hdV : d ≤ Fintype.card V
  · rw [Finset.sum_eq_single d]
    · rw [tsub_self, basisPoly_self, mul_one]
    · intro k hk hkd
      have hk_gt : d < k := lt_of_le_of_ne (Finset.mem_Icc.mp hk).1 hkd.symm
      rw [basisPoly_of_lt (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hdV⟩) hnot
  · have hlt : Fintype.card V < d := Nat.not_le.mp hdV
    rw [Finset.Icc_eq_empty (Nat.not_le.mpr hlt), Finset.sum_empty, hc d hlt]

private lemma sum_Icc_basisPoly_one {V : Type v} [Fintype V] (c : ℕ → ℕ) (d : ℕ)
    (hc : ∀ j : ℕ, Fintype.card V < j → c j = 0) :
    (∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) 1) = c (d + 1) := by
  by_cases hdV : d + 1 ≤ Fintype.card V
  · rw [Finset.sum_eq_single (d + 1)]
    · rw [show d + 1 - d = 1 by omega, basisPoly_one_one, mul_one]
    · intro k hk hkd1
      have hkd := (Finset.mem_Icc.mp hk).1
      rcases eq_or_lt_of_le hkd with rfl | hk_gt
      · rw [tsub_self, basisPoly_zero_eq]; simp
      · have hk2 : d + 2 ≤ k := by omega
        rw [basisPoly_of_lt (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨Nat.le_succ d, hdV⟩) hnot
  · have hlt : Fintype.card V < d + 1 := Nat.not_le.mp hdV
    rw [hc (d + 1) hlt]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le := (Finset.mem_Icc.mp hk).2
    have hkd := (Finset.mem_Icc.mp hk).1
    have hkd_eq : k = d := by omega
    subst hkd_eq
    rw [tsub_self, basisPoly_zero_eq]; simp

private lemma sum_Icc_basisPoly_two {V : Type v} [Fintype V] (c : ℕ → ℕ) (d : ℕ)
    (hc : ∀ j : ℕ, Fintype.card V < j → c j = 0) :
    (∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) 2) = c (d + 1) + c (d + 2) := by
  by_cases hd2V : d + 2 ≤ Fintype.card V
  · have hd1_mem : d + 1 ∈ Finset.Icc d (Fintype.card V) :=
      Finset.mem_Icc.mpr ⟨Nat.le_succ d, by omega⟩
    have hd2_mem : d + 2 ∈ Finset.Icc d (Fintype.card V) :=
      Finset.mem_Icc.mpr ⟨by omega, hd2V⟩
    have hrest : ∀ k ∈ Finset.Icc d (Fintype.card V), k ≠ d + 1 → k ≠ d + 2 →
        c k * basisPoly (k - d) 2 = 0 := by
      intro k hk hne1 hne2
      have hkd := (Finset.mem_Icc.mp hk).1
      rcases eq_or_lt_of_le hkd with rfl | hk_gt
      · rw [tsub_self, basisPoly_zero_eq]; simp
      · have hk3 : d + 3 ≤ k := by omega
        rw [basisPoly_of_lt (by omega), mul_zero]
    rw [← Finset.add_sum_erase _ _ hd1_mem]
    have hd2_mem' : d + 2 ∈ (Finset.Icc d (Fintype.card V)).erase (d + 1) :=
      Finset.mem_erase.mpr ⟨by omega, hd2_mem⟩
    rw [← Finset.add_sum_erase _ _ hd2_mem']
    have hsum0 : ∑ k ∈ ((Finset.Icc d (Fintype.card V)).erase (d + 1)).erase (d + 2),
        c k * basisPoly (k - d) 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      exact hrest k hk.2.2 hk.2.1 hk.1
    rw [hsum0, add_zero, show d + 1 - d = 1 by omega, show d + 2 - d = 2 by omega,
      basisPoly_one_two, basisPoly_two_two, mul_one, mul_one]
  · have hlt2 : Fintype.card V < d + 2 := Nat.not_le.mp hd2V
    rw [hc (d + 2) hlt2, add_zero]
    by_cases hd1V : d + 1 ≤ Fintype.card V
    · rw [Finset.sum_eq_single (d + 1)]
      · rw [show d + 1 - d = 1 by omega, basisPoly_one_two, mul_one]
      · intro k hk hne
        have hk_mem := Finset.mem_Icc.mp hk
        have hkd : k = d := by omega
        subst hkd
        rw [tsub_self, basisPoly_zero_eq]; simp
      · intro hnot
        exact absurd (Finset.mem_Icc.mpr ⟨Nat.le_succ d, hd1V⟩) hnot
    · have hlt1 : Fintype.card V < d + 1 := Nat.not_le.mp hd1V
      rw [hc (d + 1) hlt1]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hkd : k = d := by omega
      subst hkd
      rw [tsub_self, basisPoly_zero_eq]; simp

private lemma exists_hilbertReduced_of_le_depth {K : Type u} {V : Type v} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {d m : ℕ}
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    (hdepth : ((d + m : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (J : Submodule (MvPolynomial V K) (MvPolynomial V K))))) :
    let L := RatFunc K
    let _ : Infinite L := infinite_ratFunc K
    let _ : Fintype V := Fintype.ofFinite V
    let c : ℕ → ℕ := fun k ↦ Set.ncard {w : Finset V |
      squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k}
    ∃ (M : Type (max u v)) (_ : AddCommGroup M) (_ : Module L M)
      (_ : Module (MvPolynomial V L) M) (_ : IsScalarTower L (MvPolynomial V L) M)
      (_ : Module.Finite (MvPolynomial V L) M) (G : GradedSMod V L M),
      ((m : ℕ) : ℕ∞) ≤ (idealOfVars V L).depth (ModuleCat.of (MvPolynomial V L) M) ∧
      (∀ t < d, Module.finrank L (G.deg t) = 0) ∧
      (∀ t : ℕ, Module.finrank L (G.deg (t + d)) =
        ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) t) := by
  classical
  intro L _ _ c
  let φ : MvPolynomial V K →+* MvPolynomial V L := MvPolynomial.map (algebraMap K L)
  let IL : Ideal (MvPolynomial V L) := I.map φ
  let JL : Ideal (MvPolynomial V L) := J.map φ
  have hIL : IsSquarefreeMonomialIdeal IL := isSquarefreeMonomialIdeal_map_algebraMap hI
  have hJL : IsSquarefreeMonomialIdeal JL := isSquarefreeMonomialIdeal_map_algebraMap hJ
  have hdL : ∀ w : Finset V, squarefreeMonomial L w ∈ IL → squarefreeMonomial L w ∉ JL →
      d ≤ w.card := by
    intro w hwI hwJ
    rw [squarefreeMonomial_eq_monomial_finsetExp,
      monomial_mem_map_ratFunc_iff hI.isMonomialIdeal] at hwI
    rw [squarefreeMonomial_eq_monomial_finsetExp,
      monomial_mem_map_ratFunc_iff hJ.isMonomialIdeal] at hwJ
    rw [← squarefreeMonomial_eq_monomial_finsetExp] at hwI hwJ
    exact hd w hwI hwJ
  have hdepthL : ((d + m : ℕ) : ℕ∞) ≤ (idealOfVars V L).depth
      (ModuleCat.of (MvPolynomial V L)
        ((IL : Submodule (MvPolynomial V L) (MvPolynomial V L)) ⧸
          Submodule.comap (IL : Submodule (MvPolynomial V L) (MvPolynomial V L)).subtype
            (JL : Submodule (MvPolynomial V L) (MvPolynomial V L)))) :=
    hdepth.trans
      (PaperLib.MvPolynomial.depth_idealOfVars_baseChange hI.isMonomialIdeal hJ.isMonomialIdeal)
  have hcL_eq : ∀ k : ℕ, Set.ncard {w : Finset V |
      squarefreeMonomial L w ∈ IL ∧ squarefreeMonomial L w ∉ JL ∧ w.card = k} = c k := fun k ↦ by
    dsimp only [c, IL, JL, φ, L]
    congr 1; ext w
    simp only [Set.mem_ofPred_eq, squarefreeMonomial_eq_monomial_finsetExp,
      monomial_mem_map_ratFunc_iff hI.isMonomialIdeal,
      monomial_mem_map_ratFunc_iff hJ.isMonomialIdeal]
  let G₀ := gradedSubquotient IL JL hIL.isMonomialIdeal hJL.isMonomialIdeal
  have hG₀ : ∀ t : ℕ, Module.finrank L (G₀.deg t) =
      ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly k t := fun t ↦ by
    rw [finrank_gradedSubquotient_deg hIL hJL d hdL t]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcL_eq k]
  exact exists_gradedStep_of_le_depth G₀ c d hG₀ d m le_rfl hdepthL

private lemma ncard_univ_gt_eq_zero {K : Type u} {V : Type v} [Field K] [Fintype V]
    (I J : Ideal (MvPolynomial V K)) {j : ℕ} (hj : Fintype.card V < j) :
    Set.ncard {w : Finset V |
      squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = j} = 0 := by
  have hempty : {w : Finset V |
      squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = j} = ∅ := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hwc⟩
    have := w.card_le_univ
    omega
  rw [hempty, Set.ncard_empty]

/-- **Hilbert-function lower-degree inequality** (`Popescu`): over a field `K` and finite
variable type `V`, if `I` and `J` are squarefree monomial ideals in `MvPolynomial V K` such that
every squarefree monomial in `I \ J` has degree at least `d`, and
`(d + 1 : ℕ∞) ≤ depth_𝔪(I / (I ⊓ J))`, then `|P(I \ J)_d| ≤ |P(I \ J)_{d + 1}|`. -/
theorem ncard_card_eq_le_succ_of_succ_le_depth {K : Type u} {V : Type v} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ}
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    (hdepth : ((d + 1 : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (J : Submodule (MvPolynomial V K) (MvPolynomial V K))))) :
    Set.ncard {w : Finset V |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d} ≤
      Set.ncard {w : Finset V |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 1} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let L := RatFunc K
  let _ : Infinite L := infinite_ratFunc K
  let c : ℕ → ℕ := fun k ↦ Set.ncard {w : Finset V |
    squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k}
  have hc_bound : ∀ j : ℕ, Fintype.card V < j → c j = 0 :=
    fun _ hj ↦ ncard_univ_gt_eq_zero I J hj
  obtain ⟨M, _, _, _, _, _, G, hG_depth, _, hG_eq⟩ :=
    exists_hilbertReduced_of_le_depth hI hJ hd hdepth
  obtain ⟨ℓ, hℓ, hreg⟩ := exists_isSMulRegular_degOne G hG_depth
  obtain ⟨hmono, -, -, -⟩ := quotStep_finrank_add_and_mono G hℓ hreg
  have hle := hmono d
  have h0 : Module.finrank L (G.deg d) =
      ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) 0 := by
    have ht := hG_eq 0
    rwa [zero_add] at ht
  have h1 : Module.finrank L (G.deg (d + 1)) =
      ∑ k ∈ Finset.Icc d (Fintype.card V), c k * basisPoly (k - d) 1 := by
    have ht := hG_eq 1
    rwa [add_comm 1 d] at ht
  rw [h0, h1, sum_Icc_basisPoly_zero c d hc_bound, sum_Icc_basisPoly_one c d hc_bound] at hle
  exact hle

/-- **Hilbert-function second-difference inequality** (`Popescu`): over a field `K` and finite
variable type `V`, if `I` and `J` are squarefree monomial ideals in `MvPolynomial V K` such that
every squarefree monomial in `I \ J` has degree at least `d`, and
`(d + 2 : ℕ∞) ≤ depth_𝔪(I / (I ⊓ J))`,
then `|P(I \ J)_{d + 1}| ≤ |P(I \ J)_d| + |P(I \ J)_{d + 2}|`. -/
theorem ncard_card_succ_le_add_of_add_two_le_depth {K : Type u} {V : Type v} [Field K] [Finite V]
    {I J : Ideal (MvPolynomial V K)} (hI : IsSquarefreeMonomialIdeal I)
    (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ}
    (hd : ∀ w : Finset V, squarefreeMonomial K w ∈ I → squarefreeMonomial K w ∉ J → d ≤ w.card)
    (hdepth : ((d + 2 : ℕ) : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K)
        ((I : Submodule (MvPolynomial V K) (MvPolynomial V K)) ⧸
          Submodule.comap (I : Submodule (MvPolynomial V K) (MvPolynomial V K)).subtype
            (J : Submodule (MvPolynomial V K) (MvPolynomial V K))))) :
    Set.ncard {w : Finset V |
        squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 1} ≤
      Set.ncard {w : Finset V |
          squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d} +
        Set.ncard {w : Finset V |
          squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = d + 2} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let L := RatFunc K
  let _ : Infinite L := infinite_ratFunc K
  let c : ℕ → ℕ := fun k ↦ Set.ncard {w : Finset V |
    squarefreeMonomial K w ∈ I ∧ squarefreeMonomial K w ∉ J ∧ w.card = k}
  have hc_bound : ∀ j : ℕ, Fintype.card V < j → c j = 0 :=
    fun _ hj ↦ ncard_univ_gt_eq_zero I J hj
  obtain ⟨M, _, _, _, _, _, G, hG_depth, _, hG_eq⟩ :=
    exists_hilbertReduced_of_le_depth hI hJ hd hdepth
  obtain ⟨ℓ₁, hℓ₁, hreg₁⟩ :=
    exists_isSMulRegular_degOne G (le_trans (Nat.cast_le.mpr (by omega)) hG_depth)
  let G' := quotStep G hℓ₁
  obtain ⟨_, -, hstep, hdepth_step⟩ := quotStep_finrank_add_and_mono G hℓ₁ hreg₁
  have hG'_depth :
      1 ≤ (idealOfVars V L).depth (ModuleCat.of (MvPolynomial V L) (QuotSMulTop ℓ₁ M)) := by
    rw [← hdepth_step] at hG_depth
    cases hd_q : (idealOfVars V L).depth (ModuleCat.of (MvPolynomial V L) (QuotSMulTop ℓ₁ M)) with
    | top => exact le_top
    | coe a =>
      rw [hd_q] at hG_depth
      have h2a : 2 ≤ a + 1 := by exact_mod_cast hG_depth
      exact Nat.cast_le.mpr (by omega)
  obtain ⟨ℓ₂, hℓ₂, hreg₂⟩ := exists_isSMulRegular_degOne G' hG'_depth
  obtain ⟨hmono', -, -, -⟩ := quotStep_finrank_add_and_mono G' hℓ₂ hreg₂
  have hle' := hmono' (d + 1)
  have hs1 := hstep d
  have hs2 := hstep (d + 1)
  rw [show d + 1 + 1 = d + 2 by omega] at hle' hs2
  have h0 : Module.finrank L (G.deg d) = c d := by
    have ht := hG_eq 0
    rw [zero_add] at ht
    rwa [sum_Icc_basisPoly_zero c d hc_bound] at ht
  have h1 : Module.finrank L (G.deg (d + 1)) = c (d + 1) := by
    have ht := hG_eq 1
    rw [add_comm 1 d] at ht
    rwa [sum_Icc_basisPoly_one c d hc_bound] at ht
  have h2 : Module.finrank L (G.deg (d + 2)) = c (d + 1) + c (d + 2) := by
    have ht := hG_eq 2
    rw [add_comm 2 d] at ht
    rwa [sum_Icc_basisPoly_two c d hc_bound] at ht
  have hfin_G'1 : Module.finrank L (G'.deg (d + 1)) + c d = c (d + 1) := by
    dsimp only [G']; rw [← h0, ← h1]; exact hs1
  have hfin_G'2 : Module.finrank L (G'.deg (d + 2)) + c (d + 1) = c (d + 1) + c (d + 2) := by
    dsimp only [G']; rw [← h2, ← h1]; exact hs2
  have hmono12 : Module.finrank L (G'.deg (d + 1)) ≤ Module.finrank L (G'.deg (d + 2)) := hle'
  change c (d + 1) ≤ c d + c (d + 2)
  omega

end HilbertDepthBounds

/-! ### 4. Concrete `[Nontrivial]` Hilbert-function depth witnesses on `ℚ[X₀, X₁, X₂]` -/

section Witnesses

private lemma mem_span_X0_X1_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) ↔
      (0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w := by
  have hI : Ideal.span ({X (0 : Fin 3), X (1 : Fin 3)} : Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {Finsupp.single 0 1, Finsupp.single 1 1}) := by
    congr 1; ext p; simp [X]
  rw [hI, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rcases hα with rfl | rfl
    · left
      have h0 := hle 0; rw [Finsupp.single_eq_same, finsetExp_apply] at h0
      by_contra hnot; simp [hnot] at h0
    · right
      have h1 := hle 1; rw [Finsupp.single_eq_same, finsetExp_apply] at h1
      by_contra hnot; simp [hnot] at h1
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h0 | h1
    · refine ⟨Finsupp.single 0 1, Set.mem_insert _ _, Finsupp.single_le_iff.mpr ?_⟩
      simp [finsetExp_apply, h0]
    · refine ⟨Finsupp.single 1 1, Set.mem_insert_of_mem _ rfl, Finsupp.single_le_iff.mpr ?_⟩
      simp [finsetExp_apply, h1]

private lemma mem_span_X01_X02_iff' (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
          squarefreeMonomial ℚ {0, 2}} ↔
      ({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({0, 2} : Finset (Fin 3)) ⊆ w := by
  have hJ : Ideal.span {squarefreeMonomial ℚ ({0, 1} : Finset (Fin 3)),
        squarefreeMonomial ℚ {0, 2}} =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1} : Finset (Fin 3)), finsetExp {0, 2}}) := by
    congr 1; ext p; simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hJ, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rcases hα with rfl | rfl
    · left; have hs := finsetExp_le_iff.mp hle; rwa [support_finsetExp, Finset.coe_subset] at hs
    · right; have hs := finsetExp_le_iff.mp hle; rwa [support_finsetExp, Finset.coe_subset] at hs
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    rcases h with h1 | h2
    · exact ⟨finsetExp ({0, 1} : Finset (Fin 3)), Set.mem_insert _ _,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩
    · exact ⟨finsetExp ({0, 2} : Finset (Fin 3)), Set.mem_insert_of_mem _ rfl,
        finsetExp_le_iff.mpr (by rwa [support_finsetExp, Finset.coe_subset])⟩

private lemma mem_span_X012_iff (w : Finset (Fin 3)) :
    squarefreeMonomial ℚ w ∈
        Ideal.span ({squarefreeMonomial ℚ ({0, 1, 2} : Finset (Fin 3))} :
          Set (MvPolynomial (Fin 3) ℚ)) ↔
      w = {0, 1, 2} := by
  have hJ : Ideal.span ({squarefreeMonomial ℚ ({0, 1, 2} : Finset (Fin 3))} :
        Set (MvPolynomial (Fin 3) ℚ)) =
      Ideal.span ((fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) ''
        {finsetExp ({0, 1, 2} : Finset (Fin 3))}) := by
    simp [squarefreeMonomial_eq_monomial_finsetExp]
  rw [hJ, squarefreeMonomial_eq_monomial_finsetExp, mem_ideal_span_monomial_image]
  have hsupp : finsetExp w ∈ (monomial (finsetExp w) (1 : ℚ)).support := by
    rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _
  refine ⟨fun h ↦ ?_, fun h m hm ↦ ?_⟩
  · obtain ⟨α, hα, hle⟩ := h (finsetExp w) hsupp
    rw [Set.mem_singleton_iff] at hα
    subst hα
    have hsub : ({0, 1, 2} : Finset (Fin 3)) ⊆ w := by
      have hs := finsetExp_le_iff.mp hle
      rwa [support_finsetExp, Finset.coe_subset] at hs
    exact Finset.eq_of_subset_of_card_le hsub (by
      have := w.card_le_univ
      have hc : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
      rw [hc]; simpa using this) |>.symm
  · subst h
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    exact ⟨finsetExp ({0, 1, 2} : Finset (Fin 3)), rfl, le_rfl⟩

private lemma ncard_filter_finThree (p : Finset (Fin 3) → Prop) [DecidablePred p] :
    Set.ncard {w : Finset (Fin 3) | p w} =
      ((Finset.univ : Finset (Finset (Fin 3))).filter p).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext w; simp

/-- Concrete `[Nontrivial]` Hilbert-function depth witnesses on `ℚ[X₀, X₁, X₂]`:
1. `I₁ / J₁` with `I₁ = (X₀, X₁)`, `J₁ = (X₀ X₁, X₀ X₂)` has `r = 2 > s = 1`, yielding
   `1 ≤ depth < 2`.
2. `I₁ / J₃` with `J₃ = (X₀ X₁ X₂)` satisfies `r = 2 ≤ s = 3` and `q = 0`, so `s > r + q`,
   yielding `1 ≤ depth < 3`.
3. `I₂ / ⊥` with `I₂ = (X₀)` has `r = 1, s = 2, q = 1` (`s = r + q`) and `depth = 3`. -/
theorem witness_subquotient_hilbert_finThree_rat :
    let S := MvPolynomial (Fin 3) ℚ
    let 𝔪 := idealOfVars (Fin 3) ℚ
    let I₁ : Ideal S := Ideal.span {X 0, X 1}
    let J₁ : Ideal S := Ideal.span {squarefreeMonomial ℚ {0, 1}, squarefreeMonomial ℚ {0, 2}}
    let J₃ : Ideal S := Ideal.span {squarefreeMonomial ℚ {0, 1, 2}}
    let I₂ : Ideal S := Ideal.span {X 0}
    (1 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
        Submodule.comap (I₁ : Submodule S S).subtype (J₁ : Submodule S S))) ∧
      𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
        Submodule.comap (I₁ : Submodule S S).subtype (J₁ : Submodule S S))) < 2 ∧
      (1 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
        Submodule.comap (I₁ : Submodule S S).subtype (J₃ : Submodule S S))) ∧
      𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
        Submodule.comap (I₁ : Submodule S S).subtype (J₃ : Submodule S S))) < 3 ∧
      𝔪.depth (ModuleCat.of S ((I₂ : Submodule S S) ⧸
        Submodule.comap (I₂ : Submodule S S).subtype (⊥ : Submodule S S))) = 3 := by
  classical
  intro S 𝔪 I₁ J₁ J₃ I₂
  have hI₁_sq : IsSquarefreeMonomialIdeal I₁ := by
    have h : I₁ = Ideal.span ((squarefreeMonomial ℚ) '' {({0} : Finset (Fin 3)), {1}}) := by
      rw [Set.image_pair]; simp [I₁, squarefreeMonomial_def]; rfl
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ₁_sq : IsSquarefreeMonomialIdeal J₁ := by
    have h : J₁ = Ideal.span ((squarefreeMonomial ℚ) ''
        {({0, 1} : Finset (Fin 3)), {0, 2}}) := by
      rw [Set.image_pair]
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ₃_sq : IsSquarefreeMonomialIdeal J₃ := by
    have h : J₃ = Ideal.span ((squarefreeMonomial ℚ) '' {({0, 1, 2} : Finset (Fin 3))}) := by
      rw [Set.image_singleton]
    exact h ▸ isSquarefreeMonomialIdeal_span_image _
  have hJ₁I₁ : J₁ ≤ I₁ := Ideal.span_le.mpr fun p hp ↦ by
    rcases hp with rfl | rfl
    · exact (mem_span_X0_X1_iff {0, 1}).mpr (Or.inl (by decide))
    · exact (mem_span_X0_X1_iff {0, 2}).mpr (Or.inl (by decide))
  have hJ₃I₁ : J₃ ≤ I₁ := Ideal.span_le.mpr fun p hp ↦ by
    rcases hp with rfl
    exact (mem_span_X0_X1_iff {0, 1, 2}).mpr (Or.inl (by decide))
  have hdeg₁ : ∀ (J : Ideal S) (w : Finset (Fin 3)),
      squarefreeMonomial ℚ w ∈ I₁ → squarefreeMonomial ℚ w ∉ J → 1 ≤ w.card := by
    intro J w hwI _
    rcases (mem_span_X0_X1_iff w).mp hwI with h0 | h1
    · exact Finset.card_pos.mpr ⟨0, h0⟩
    · exact Finset.card_pos.mpr ⟨1, h1⟩
  have hlow₁ : (1 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
      Submodule.comap (I₁ : Submodule S S).subtype (J₁ : Submodule S S))) :=
    depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge 1 hI₁_sq hJ₁_sq hJ₁I₁ (hdeg₁ J₁)
  have hhigh₁ : 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
      Submodule.comap (I₁ : Submodule S S).subtype (J₁ : Submodule S S))) < 2 := by
    by_contra! hge
    have hle := ncard_card_eq_le_succ_of_succ_le_depth hI₁_sq hJ₁_sq (hdeg₁ J₁) hge
    simp only [Nat.reduceAdd] at hle
    have hc1 : Set.ncard {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₁ ∧ w.card = 1} = 2 := by
      have heq : {w : Finset (Fin 3) |
          squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₁ ∧ w.card = 1} =
          {w : Finset (Fin 3) | ((0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w) ∧
            ¬ (({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({0, 2} : Finset (Fin 3)) ⊆ w) ∧
            w.card = 1} := by
        ext w; dsimp only [I₁, J₁]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_span_X0_X1_iff, mem_span_X01_X02_iff']
      rw [heq, ncard_filter_finThree]; decide
    have hc2 : Set.ncard {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₁ ∧ w.card = 2} = 1 := by
      have heq : {w : Finset (Fin 3) |
          squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₁ ∧ w.card = 2} =
          {w : Finset (Fin 3) | ((0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w) ∧
            ¬ (({0, 1} : Finset (Fin 3)) ⊆ w ∨ ({0, 2} : Finset (Fin 3)) ⊆ w) ∧
            w.card = 2} := by
        ext w; dsimp only [I₁, J₁]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_span_X0_X1_iff, mem_span_X01_X02_iff']
      rw [heq, ncard_filter_finThree]; decide
    omega
  have hlow₃ : (1 : ℕ∞) ≤ 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
      Submodule.comap (I₁ : Submodule S S).subtype (J₃ : Submodule S S))) :=
    depth_idealOfVars_subquotient_ge_of_squarefree_degree_ge 1 hI₁_sq hJ₃_sq hJ₃I₁ (hdeg₁ J₃)
  have hhigh₃ : 𝔪.depth (ModuleCat.of S ((I₁ : Submodule S S) ⧸
      Submodule.comap (I₁ : Submodule S S).subtype (J₃ : Submodule S S))) < 3 := by
    by_contra! hge
    have hle := ncard_card_succ_le_add_of_add_two_le_depth hI₁_sq hJ₃_sq (hdeg₁ J₃) hge
    simp only [Nat.reduceAdd] at hle
    have hc1 : Set.ncard {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 1} = 2 := by
      have heq : {w : Finset (Fin 3) |
          squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 1} =
          {w : Finset (Fin 3) | ((0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w) ∧
            w ≠ ({0, 1, 2} : Finset (Fin 3)) ∧ w.card = 1} := by
        ext w; dsimp only [I₁, J₃]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_span_X0_X1_iff, mem_span_X012_iff]
      rw [heq, ncard_filter_finThree]; decide
    have hc2 : Set.ncard {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 2} = 3 := by
      have heq : {w : Finset (Fin 3) |
          squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 2} =
          {w : Finset (Fin 3) | ((0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w) ∧
            w ≠ ({0, 1, 2} : Finset (Fin 3)) ∧ w.card = 2} := by
        ext w; dsimp only [I₁, J₃]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_span_X0_X1_iff, mem_span_X012_iff]
      rw [heq, ncard_filter_finThree]; decide
    have hc3 : Set.ncard {w : Finset (Fin 3) |
        squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 3} = 0 := by
      have heq : {w : Finset (Fin 3) |
          squarefreeMonomial ℚ w ∈ I₁ ∧ squarefreeMonomial ℚ w ∉ J₃ ∧ w.card = 3} =
          {w : Finset (Fin 3) | ((0 : Fin 3) ∈ w ∨ (1 : Fin 3) ∈ w) ∧
            w ≠ ({0, 1, 2} : Finset (Fin 3)) ∧ w.card = 3} := by
        ext w; dsimp only [I₁, J₃]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, mem_span_X0_X1_iff, mem_span_X012_iff]
      rw [heq, ncard_filter_finThree]; decide
    omega
  have hdepth₂ : 𝔪.depth (ModuleCat.of S ((I₂ : Submodule S S) ⧸
      Submodule.comap (I₂ : Submodule S S).subtype (⊥ : Submodule S S))) = 3 := by
    have hbot : Submodule.comap (I₂ : Submodule S S).subtype (⊥ : Submodule S S) = ⊥ := by
      ext ⟨x, _⟩
      simp
    let eBot : ((I₂ : Submodule S S) ⧸
        Submodule.comap (I₂ : Submodule S S).subtype (⊥ : Submodule S S)) ≃ₗ[S]
        (I₂ : Submodule S S) := Submodule.quotEquivOfEqBot _ hbot
    let mulX : S →ₗ[S] (I₂ : Submodule S S) :=
      { toFun := fun f ↦ ⟨f * X 0, Ideal.mul_mem_left _ f (Ideal.mem_span_singleton_self _)⟩
        map_add' := fun f g ↦ Subtype.ext (add_mul f g (X 0))
        map_smul' := fun r f ↦ Subtype.ext (by
          rw [RingHom.id_apply]; change (r * f) * X 0 = r * (f * X 0); ring) }
    let eX : S ≃ₗ[S] (I₂ : Submodule S S) := LinearEquiv.ofBijective mulX
      ⟨fun f g h ↦ mul_right_cancel₀ (X_ne_zero 0) (congrArg Subtype.val h),
       fun ⟨y, hy⟩ ↦ by
         obtain ⟨f, rfl⟩ := Ideal.mem_span_singleton'.mp hy
         exact ⟨f, rfl⟩⟩
    rw [Ideal.depth_eq_of_linearEquiv 𝔪 (eBot.trans eX.symm), depth_idealOfVars_self]
    simp
  exact ⟨hlow₁, hhigh₁, hlow₃, hhigh₃, hdepth₂⟩

end Witnesses

end MvPolynomial
