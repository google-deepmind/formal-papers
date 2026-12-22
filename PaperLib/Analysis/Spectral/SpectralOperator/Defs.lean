/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map

import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Dunford Bounded Borel Resolutions of the Identity, Wermer's Theorem, and Spectral Operators

Dunford bounded Borel resolutions of the identity, the Wermer--Mackey similarity theorem (1954),
the Dunford bounded Borel integral, scalar-type and Dunford spectral operators $U = S + Q_0$
($S Q_0 = Q_0 S$), closure under completed Hilbert tensor products, and two-dimensional witnesses.

## Main declarations

* `ContinuousLinearMap.ResolutionOfIdentity`, `ResolutionOfIdentity.ofProjValMeasure`, `conj`,
  `map`, `exists_equiv_projValMeasure`, `integral`, `eq_integral_of_continuous`
* `ContinuousLinearMap.boundedCoordBorel`, `ContinuousLinearMap.IsScalarTypeSpectral`,
  `ContinuousLinearMap.isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal`
* `ContinuousLinearMap.IsSpectralOperator`, `spectrum_add_eq_left_of_isQuasinilpotent`,
  `commute_spectralPVM_proj_of_isStarNormal`, `IsSpectralOperator.hilbertTensor_mapL`,
  `jordanOneOpFin2`

## References

* Zlatko Drmač, Igor Mezić, *A Data Driven Koopman–Schur Decomposition for Computational
  Analysis of Nonlinear Dynamics*, arXiv:2312.15837 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Function
open scoped InnerProductSpace ENNReal

namespace ContinuousLinearMap

open TauCeti

/-! ### 1. Dunford bounded Borel resolutions of the identity -/

/-- A **bounded Borel resolution of the identity** (Dunford spectral measure) on `(X, Σ)` acting
on a complex Hilbert space `H`. -/
structure ResolutionOfIdentity (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The bounded projection operator assigned to each measurable set. -/
  proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- The empty measurable set carries the zero operator. -/
  proj_empty : proj ∅ MeasurableSet.empty = 0
  /-- The whole space carries the identity operator. -/
  proj_univ : proj Set.univ MeasurableSet.univ = 1
  /-- Multiplicativity: intersection corresponds to operator composition. -/
  proj_inter : ∀ (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂),
    proj B₁ hB₁ * proj B₂ hB₂ = proj (B₁ ∩ B₂) (hB₁.inter hB₂)
  /-- Uniform operator-norm bound across all measurable sets. -/
  norm_bounded : ∃ M : ℝ, 0 ≤ M ∧ ∀ (B : Set X) (hB : MeasurableSet B), ‖proj B hB‖ ≤ M
  /-- Strong countable additivity on pairwise disjoint measurable sequences. -/
  hasSum_proj : ∀ (B : ℕ → Set X) (hB : ∀ n, MeasurableSet (B n)), Pairwise (Disjoint on B) →
    ∀ ξ : H, HasSum (fun n ↦ proj (B n) (hB n) ξ) (proj (⋃ n, B n) (MeasurableSet.iUnion hB) ξ)

attribute [simp] ResolutionOfIdentity.proj_empty ResolutionOfIdentity.proj_univ

namespace ResolutionOfIdentity

section Basic

variable {X Y Z H H' H'' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']

/-- Two resolutions of the identity agreeing on all measurable sets are equal. -/
@[ext] theorem ext {E₁ E₂ : ResolutionOfIdentity X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), E₁.proj B hB = E₂.proj B hB) : E₁ = E₂ := by
  cases E₁; cases E₂; congr; funext B hB; exact h B hB

/-- Proof irrelevance of the measurability witness in `E.proj`. -/
theorem proj_congr (E : ResolutionOfIdentity X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) : E.proj B₁ h₁ = E.proj B₂ h₂ := by
  subst h; rfl

@[simp] theorem proj_idem (E : ResolutionOfIdentity X H) (B : Set X) (hB : MeasurableSet B) :
    E.proj B hB * E.proj B hB = E.proj B hB := by
  rw [E.proj_inter B B hB hB]; exact E.proj_congr (Set.inter_self B) _ _

/-- Projections of a resolution of the identity commute pairwise. -/
theorem proj_mul_comm (E : ResolutionOfIdentity X H) (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁)
    (hB₂ : MeasurableSet B₂) : E.proj B₁ hB₁ * E.proj B₂ hB₂ = E.proj B₂ hB₂ * E.proj B₁ hB₁ := by
  rw [E.proj_inter, E.proj_inter]; exact E.proj_congr (Set.inter_comm B₁ B₂) _ _

@[simp] theorem proj_disjoint_mul_eq_zero (E : ResolutionOfIdentity X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.proj B₁ hB₁ * E.proj B₂ hB₂ = 0 := by
  rw [E.proj_inter, E.proj_congr hd.inter_eq _ MeasurableSet.empty, E.proj_empty]

/-- If `B₁ ⊆ B₂`, then `E(B₁) * E(B₂) = E(B₁)`. -/
theorem proj_mul_eq_left_of_subset (E : ResolutionOfIdentity X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    E.proj B₁ hB₁ * E.proj B₂ hB₂ = E.proj B₁ hB₁ := by
  rw [E.proj_inter]; exact E.proj_congr (Set.inter_eq_left.mpr hsub) _ _

/-- If `B₁ ⊆ B₂`, then `E(B₂) * E(B₁) = E(B₁)`. -/
theorem proj_mul_eq_right_of_subset (E : ResolutionOfIdentity X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    E.proj B₂ hB₂ * E.proj B₁ hB₁ = E.proj B₁ hB₁ := by
  rw [E.proj_mul_comm]; exact E.proj_mul_eq_left_of_subset hsub hB₁ hB₂

@[simp] theorem proj_union_disjoint (E : ResolutionOfIdentity X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    E.proj (B₁ ∪ B₂) (hB₁.union hB₂) = E.proj B₁ hB₁ + E.proj B₂ hB₂ := by
  let f : ℕ → Set X | 0 => B₁ | 1 => B₂ | _ + 2 => ∅
  have hf : ∀ n, MeasurableSet (f n) | 0 => hB₁ | 1 => hB₂ | _ + 2 => MeasurableSet.empty
  have hdisj : Pairwise (Disjoint on f) := fun i j hij ↦ by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
      first | exact (hij rfl).elim | exact hd | exact hd.symm | simp [f]
  have hunion : (⋃ n, f n) = B₁ ∪ B₂ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_union]
    refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)⟩
    rcases n with _ | _ | n; exacts [Or.inl hn, Or.inr hn, (Set.notMem_empty x hn).elim]
  ext ξ; have hhas := E.hasSum_proj f hf hdisj ξ
  rw [E.proj_congr hunion (MeasurableSet.iUnion hf) (hB₁.union hB₂)] at hhas
  have h0 : ∀ n ∉ ({0, 1} : Finset ℕ), E.proj (f n) (hf n) ξ = 0 := fun n hn ↦ by
    rcases n with _ | _ | n <;> simp_all [f]
  simpa using hhas.unique (by
    simpa [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), f] using hasSum_sum_of_ne_finset_zero h0)

@[simp] theorem proj_compl (E : ResolutionOfIdentity X H) (B : Set X) (hB : MeasurableSet B) :
    E.proj Bᶜ hB.compl = 1 - E.proj B hB := by
  have hsum := E.proj_union_disjoint hB hB.compl disjoint_compl_right
  rw [E.proj_congr (Set.union_compl_self B) _ MeasurableSet.univ, E.proj_univ] at hsum
  exact eq_sub_of_add_eq' hsum.symm

/-- Finite additivity over a `Finset` of pairwise disjoint measurable sets. -/
theorem proj_biUnion_finset (E : ResolutionOfIdentity X H) {ι : Type*} (s : Finset ι)
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A)) :
    E.proj (⋃ i ∈ s, A i) (s.measurableSet_biUnion fun i _ ↦ hA i) =
      ∑ i ∈ s, E.proj (A i) (hA i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs := s.measurableSet_biUnion fun i _ ↦ hA i
    have hdisj : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hd (fun h ↦ ha (h ▸ hi))
    have hset : (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
    rw [E.proj_congr hset _ ((hA a).union hs), E.proj_union_disjoint (hA a) hs hdisj,
      ih, Finset.sum_insert ha]

/-- For a finite measurable partition of `X`, the projections sum to `1`. -/
theorem sum_proj_eq_one (E : ResolutionOfIdentity X H) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : (⋃ i, A i) = Set.univ) : ∑ i, E.proj (A i) (hA i) = 1 := by
  have huniv : (⋃ i ∈ (Finset.univ : Finset ι), A i) = Set.univ := by simpa using hcov
  rw [← E.proj_biUnion_finset Finset.univ A hA hd, E.proj_congr huniv _ MeasurableSet.univ,
    E.proj_univ]

/-- Conjugation (similarity transport) of a resolution of the identity along `L : H ≃L[ℂ] H'`. -/
def conj (E : ResolutionOfIdentity X H) (L : H ≃L[ℂ] H') : ResolutionOfIdentity X H' where
  proj B hB := L.conjContinuousAlgEquiv (E.proj B hB)
  proj_empty := by simp
  proj_univ := by simp
  proj_inter B₁ B₂ hB₁ hB₂ := by rw [← map_mul, E.proj_inter]
  norm_bounded := by
    obtain ⟨M, _, hb⟩ := E.norm_bounded
    refine ⟨‖(L : H →L[ℂ] H')‖ * M * ‖(L.symm : H' →L[ℂ] H)‖, by positivity, fun B hB ↦ ?_⟩
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hb B hB)
        (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring)
  hasSum_proj B hB hd ξ' := (E.hasSum_proj B hB hd (L.symm ξ')).map L.toLinearMap L.continuous

@[simp] theorem conj_proj (E : ResolutionOfIdentity X H) (L : H ≃L[ℂ] H') (B : Set X)
    (hB : MeasurableSet B) : (E.conj L).proj B hB = L.conjContinuousAlgEquiv (E.proj B hB) := rfl

@[simp] theorem conj_refl (E : ResolutionOfIdentity X H) :
    E.conj (ContinuousLinearEquiv.refl ℂ H) = E := by ext B hB; simp

@[simp] theorem conj_trans (E : ResolutionOfIdentity X H) (L₁ : H ≃L[ℂ] H') (L₂ : H' ≃L[ℂ] H'') :
    (E.conj L₁).conj L₂ = E.conj (L₁.trans L₂) := by
  ext B hB; simp [ContinuousLinearEquiv.conjContinuousAlgEquiv_trans]

/-- Pushforward of a resolution of the identity along a measurable map. -/
def map (E : ResolutionOfIdentity X H) (f : X → Y) (hf : Measurable f) :
    ResolutionOfIdentity Y H where
  proj B hB := E.proj (f ⁻¹' B) (hf hB)
  proj_empty := by simpa only [Set.preimage_empty] using E.proj_empty
  proj_univ := by simpa only [Set.preimage_univ] using E.proj_univ
  proj_inter B₁ B₂ hB₁ hB₂ := by
    simpa only [Set.preimage_inter] using E.proj_inter (f ⁻¹' B₁) (f ⁻¹' B₂) (hf hB₁) (hf hB₂)
  norm_bounded := let ⟨M, hM, hb⟩ := E.norm_bounded; ⟨M, hM, fun B hB ↦ hb _ (hf hB)⟩
  hasSum_proj B hB hd ξ := by
    simpa only [Set.preimage_iUnion] using E.hasSum_proj (fun n ↦ f ⁻¹' B n)
      (fun n ↦ hf (hB n)) (fun i j hij ↦ (hd hij).preimage f) ξ

@[simp] theorem map_proj (E : ResolutionOfIdentity X H) (f : X → Y) (hf : Measurable f) (B : Set Y)
    (hB : MeasurableSet B) : (E.map f hf).proj B hB = E.proj (f ⁻¹' B) (hf hB) := rfl

@[simp] theorem map_id (E : ResolutionOfIdentity X H) : E.map id measurable_id = E := by
  ext B hB; simp

@[simp] theorem map_map (E : ResolutionOfIdentity X H) (f : X → Y) (g : Y → Z) (hf : Measurable f)
    (hg : Measurable g) : (E.map f hf).map g hg = E.map (g ∘ f) (hg.comp hf) := by
  ext B hB; simp [Set.preimage_comp]

/-- Canonical coercion of a projection-valued measure to a `ResolutionOfIdentity`. -/
def ofProjValMeasure (P : ProjValMeasure X H) : ResolutionOfIdentity X H where
  proj := P.proj; proj_empty := P.proj_empty
  proj_univ := by simp [ContinuousLinearMap.one_def]
  proj_inter := P.proj_inter
  norm_bounded := ⟨1, zero_le_one, fun B hB ↦ (P.isStarProjection_proj B hB).norm_le⟩
  hasSum_proj _ hB hd ξ := P.hasSum_proj_of_pairwise_disjoint hB hd ξ

@[simp] theorem ofProjValMeasure_proj (P : ProjValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) : (ofProjValMeasure P).proj B hB = P.proj B hB := rfl

end Basic

/-! ### 2. Wermer--Mackey similarity theorem and Dunford bounded Borel integral -/

section WermerMackey

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def partitionAtom (F : Finset {B : Set X // MeasurableSet B}) (σ : F → Bool) : Set X :=
  ⋂ b : F, if σ b then (b.val : Set X) else (b.val : Set X)ᶜ

private lemma measurableSet_partitionAtom (F : Finset {B : Set X // MeasurableSet B})
    (σ : F → Bool) : MeasurableSet (partitionAtom F σ) :=
  MeasurableSet.iInter fun b ↦ by cases σ b <;> simp [b.val.property]

private lemma pairwise_disjoint_partitionAtom (F : Finset {B : Set X // MeasurableSet B}) :
    Pairwise (Disjoint on partitionAtom F) := fun σ τ hne ↦ by
  have hne' : ∃ b : F, σ b ≠ τ b := by by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨b, _⟩ := hne'; refine Set.disjoint_left.mpr fun x hxσ hxτ ↦ ?_
  have h1 := (Set.mem_iInter.mp hxσ) b; have h2 := (Set.mem_iInter.mp hxτ) b
  cases hσ : σ b <;> cases hτ : τ b <;> simp_all

private lemma iUnion_partitionAtom (F : Finset {B : Set X // MeasurableSet B}) :
    (⋃ σ : F → Bool, partitionAtom F σ) = Set.univ := by
  classical
  ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun b ↦ decide (x ∈ (b.val : Set X)), Set.mem_iInter.mpr fun b ↦ by
    by_cases hx : x ∈ (b.val : Set X) <;> simp [hx]⟩

private def rSign {ι : Type*} (ω : ι → Bool) (i : ι) : ℂ := if ω i then 1 else -1

private def rOp (E : ResolutionOfIdentity X H) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (ω : ι → Bool) : H →L[ℂ] H :=
  ∑ i : ι, rSign ω i • E.proj (A i) (hA i)

private lemma norm_rOp_le (E : ResolutionOfIdentity X H) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    {M : ℝ} (hb : ∀ B hB, ‖E.proj B hB‖ ≤ M) (ω : ι → Bool) : ‖rOp E A hA ω‖ ≤ 2 * M := by
  classical
  let sP := Finset.univ.filter fun i : ι ↦ ω i = true
  let sN := Finset.univ.filter fun i : ι ↦ ω i = false
  have hf : sN = Finset.univ.filter fun i : ι ↦ ¬ω i = true := by ext i; simp [sN]
  have hsplit : rOp E A hA ω = E.proj (⋃ i ∈ sP, A i) (sP.measurableSet_biUnion fun i _ ↦ hA i) -
      E.proj (⋃ i ∈ sN, A i) (sN.measurableSet_biUnion fun i _ ↦ hA i) := by
    rw [E.proj_biUnion_finset sP A hA hd, E.proj_biUnion_finset sN A hA hd, rOp,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ ω i = true), ← hf,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi ↦ by simp [rSign, (Finset.mem_filter.mp hi).2])
      (Finset.sum_congr rfl fun i hi ↦ by simp [rSign, (Finset.mem_filter.mp hi).2])
  rw [hsplit]
  exact (norm_sub_le _ _).trans <| (add_le_add (hb _ _) (hb _ _)).trans_eq (two_mul M).symm

private lemma rOp_mul_self (E : ResolutionOfIdentity X H) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : (⋃ i, A i) = Set.univ) (ω : ι → Bool) : rOp E A hA ω * rOp E A hA ω = 1 := by
  classical
  rw [rOp, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm]
  have hdiag : ∀ i : ι, (∑ j : ι, (rSign ω i * rSign ω j) •
      (E.proj (A i) (hA i) * E.proj (A j) (hA j))) = E.proj (A i) (hA i) := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · by_cases hω : ω i <;> simp [rSign, hω]
    · intro j _ hij; rw [E.proj_disjoint_mul_eq_zero (hA i) (hA j) (hd hij.symm), smul_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [Finset.sum_congr rfl fun i _ ↦ hdiag i]; exact E.sum_proj_eq_one A hA hd hcov

private lemma rSign_ortho {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∑ ω : ι → Bool, rSign ω i * rSign ω j) =
      if i = j then (Fintype.card (ι → Bool) : ℂ) else 0 := by
  split_ifs with hij
  · subst hij; simp [show ∀ ω : ι → Bool, rSign ω i * rSign ω i = 1 from
      fun ω ↦ by by_cases hω : ω i <;> simp [rSign, hω]]
  · let flip : (ι → Bool) ≃ (ι → Bool) :=
      { toFun := fun ω k ↦ if k = i then !ω k else ω k
        invFun := fun ω k ↦ if k = i then !ω k else ω k
        left_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ω ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hneg : ∀ ω : ι → Bool, rSign (flip ω) i * rSign (flip ω) j = -(rSign ω i * rSign ω j) :=
      fun ω ↦ by cases hωi : ω i <;> cases hωj : ω j <;> simp [flip, rSign, hωi, hωj, Ne.symm hij]
    have hsum : (∑ ω : ι → Bool, rSign ω i * rSign ω j) =
        -(∑ ω : ι → Bool, rSign ω i * rSign ω j) :=
      (Equiv.sum_comp flip _).symm.trans ((Finset.sum_congr rfl fun ω _ ↦ hneg ω).trans
        (Finset.sum_neg_distrib (f := fun ω : ι → Bool ↦ rSign ω i * rSign ω j)))
    have h2 : (2 : ℂ) * ∑ ω : ι → Bool, rSign ω i * rSign ω j = 0 := by
      rw [two_mul]; nth_rw 2 [hsum]; exact add_neg_cancel _
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma partition_quad_bounds (E : ResolutionOfIdentity X H) {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise (Disjoint on A))
    (hcov : (⋃ i, A i) = Set.univ) {M : ℝ} (hM : 0 < M)
    (hb : ∀ B hB, ‖E.proj B hB‖ ≤ M) (ξ η : H) :
    ‖∑ i : ι, ⟪E.proj (A i) (hA i) ξ, E.proj (A i) (hA i) η⟫_ℂ‖ ≤ (2 * M) ^ 2 * ‖ξ‖ * ‖η‖ ∧
      (∑ i : ι, ⟪E.proj (A i) (hA i) ξ, E.proj (A i) (hA i) ξ⟫_ℂ).im = 0 ∧
      (2 * M)⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤
        (∑ i : ι, ⟪E.proj (A i) (hA i) ξ, E.proj (A i) (hA i) ξ⟫_ℂ).re := by
  classical
  let N : ℝ := Fintype.card (ι → Bool)
  have hNpos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hvec : ∀ (ω : ι → Bool) (v : H), ‖rOp E A hA ω v‖ ≤ 2 * M * ‖v‖ := fun ω v ↦
    (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (norm_rOp_le E A hA hd hb ω) (norm_nonneg v))
  have hlow : ∀ (ω : ι → Bool) (v : H), (2 * M)⁻¹ * ‖v‖ ≤ ‖rOp E A hA ω v‖ := fun ω v ↦ by
    have hinv : rOp E A hA ω (rOp E A hA ω v) = v := by
      rw [← mul_apply_eq_comp, rOp_mul_self E A hA hd hcov ω, one_apply_eq_self]
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    exact (hinv ▸ hvec ω _).trans_eq (mul_comm _ _)
  have hdiv : ∀ v w : H, (∑ i : ι, ⟪E.proj (A i) (hA i) v, E.proj (A i) (hA i) w⟫_ℂ) =
      (N⁻¹ : ℂ) * ∑ ω : ι → Bool, ⟪rOp E A hA ω v, rOp E A hA ω w⟫_ℂ := fun v w ↦ by
    have ht : ∀ ω : ι → Bool, ⟪rOp E A hA ω v, rOp E A hA ω w⟫_ℂ = ∑ i : ι, ∑ j : ι,
        (rSign ω i * rSign ω j) * ⟪E.proj (A i) (hA i) v, E.proj (A j) (hA j) w⟫_ℂ := fun ω ↦ by
      simp only [rOp, sum_apply, smul_apply]; rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : (starRingEnd ℂ) (rSign ω i) = rSign ω i := by by_cases hω : ω i <;> simp [rSign, hω]
      rw [hc, mul_assoc]
    have havg : (∑ ω : ι → Bool, ⟪rOp E A hA ω v, rOp E A hA ω w⟫_ℂ) =
        (N : ℂ) * ∑ i : ι, ⟪E.proj (A i) (hA i) v, E.proj (A i) (hA i) w⟫_ℂ := by
      simp_rw [ht]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, rSign_ortho]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [N]
    rw [havg, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hNpos.ne', Complex.ofReal_one, one_mul]
  have hdivSelf : (∑ i : ι, ⟪E.proj (A i) (hA i) ξ, E.proj (A i) (hA i) ξ⟫_ℂ) =
      ((N⁻¹ * ∑ ω : ι → Bool, ‖rOp E A hA ω ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hreal : (∑ ω : ι → Bool, ⟪rOp E A hA ω ξ, rOp E A hA ω ξ⟫_ℂ) =
        ((∑ ω : ι → Bool, ‖rOp E A hA ω ξ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact Finset.sum_congr rfl fun ω _ ↦ by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [hdiv ξ ξ, hreal]; push_cast; rfl
  refine ⟨?_, by rw [hdivSelf, Complex.ofReal_im], ?_⟩
  · rw [hdiv ξ η, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
    have hsum_le : ‖∑ ω : ι → Bool, ⟪rOp E A hA ω ξ, rOp E A hA ω η⟫_ℂ‖ ≤
        N * ((2 * M) ^ 2 * ‖ξ‖ * ‖η‖) :=
      (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ω _ ↦ (norm_inner_le_norm _ _).trans <|
        (mul_le_mul (hvec ω ξ) (hvec ω η) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)).trans_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
            (∑ _ω : ι → Bool, (2 * M) ^ 2 * ‖ξ‖ * ‖η‖) = N * ((2 * M) ^ 2 * ‖ξ‖ * ‖η‖))
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul])
  · rw [hdivSelf, Complex.ofReal_re]
    have hsum_ge : N * ((2 * M)⁻¹ ^ 2 * ‖ξ‖ ^ 2) ≤ ∑ ω : ι → Bool, ‖rOp E A hA ω ξ‖ ^ 2 :=
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        N * ((2 * M)⁻¹ ^ 2 * ‖ξ‖ ^ 2) = ∑ _ω : ι → Bool, (2 * M)⁻¹ ^ 2 * ‖ξ‖ ^ 2).symm ▸
        Finset.sum_le_sum fun ω _ ↦ (by ring : (2 * M)⁻¹ ^ 2 * ‖ξ‖ ^ 2 = ((2 * M)⁻¹ * ‖ξ‖) ^ 2) ▸
          pow_le_pow_left₀ (by positivity) (hlow ω ξ) 2
    exact (le_inv_mul_iff₀ hNpos).mpr <| by simpa [mul_assoc, mul_comm N _] using hsum_ge

private def wermerFilter : Ultrafilter (Finset {B : Set X // MeasurableSet B}) :=
  Ultrafilter.of Filter.atTop

private def wermerApprox (E : ResolutionOfIdentity X H)
    (F : Finset {B : Set X // MeasurableSet B}) (ξ η : H) : ℂ :=
  ∑ σ : F → Bool, ⟪E.proj (partitionAtom F σ) (measurableSet_partitionAtom F σ) ξ,
    E.proj (partitionAtom F σ) (measurableSet_partitionAtom F σ) η⟫_ℂ

private def wermerFormVal (E : ResolutionOfIdentity X H) (ξ η : H) : ℂ :=
  limUnder (wermerFilter (X := X) : Filter _) fun F ↦ wermerApprox E F ξ η

private lemma tendsto_wermerFormVal (E : ResolutionOfIdentity X H) (ξ η : H) :
    Tendsto (fun F ↦ wermerApprox E F ξ η) (wermerFilter (X := X) : Filter _)
      (𝓝 (wermerFormVal E ξ η)) := by
  classical
  obtain ⟨M, _, hb⟩ := E.norm_bounded; let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hb' : ∀ B hB, ‖E.proj B hB‖ ≤ M' := fun B hB ↦ (hb B hB).trans (le_max_left M 1)
  obtain ⟨z, _, hz⟩ :=
    (isCompact_closedBall (0 : ℂ) ((2 * M') ^ 2 * ‖ξ‖ * ‖η‖)).ultrafilter_le_nhds'
      ((wermerFilter (X := X)).map fun F ↦ wermerApprox E F ξ η) (by
        rw [Ultrafilter.mem_map]; refine Filter.mem_of_superset Filter.univ_mem fun F _ ↦ ?_
        rw [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
        exact (partition_quad_bounds E (partitionAtom F) (measurableSet_partitionAtom F)
          (pairwise_disjoint_partitionAtom F) (iUnion_partitionAtom F) hM' hb' ξ η).1)
  exact _root_.tendsto_nhds_limUnder ⟨z, hz⟩

private lemma wermerApprox_comm_proj (E : ResolutionOfIdentity X H)
    {F : Finset {B : Set X // MeasurableSet B}} {B : Set X} {hB : MeasurableSet B}
    (hmem : (⟨B, hB⟩ : {B : Set X // MeasurableSet B}) ∈ F) (ξ η : H) :
    wermerApprox E F (E.proj B hB ξ) η = wermerApprox E F ξ (E.proj B hB η) := by
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let b : F := ⟨⟨B, hB⟩, hmem⟩
  have hm : ∀ x ∈ partitionAtom F σ, x ∈ if σ b then B else Bᶜ := fun x hx ↦
    Set.mem_iInter.mp hx b
  cases hσ : σ b
  · have h0 := E.proj_disjoint_mul_eq_zero (measurableSet_partitionAtom F σ) hB
      (Set.disjoint_left.mpr fun x hx ↦ by simpa [hσ] using hm x hx)
    rw [← mul_apply_eq_comp, h0, zero_apply, ← mul_apply_eq_comp, h0, zero_apply,
      inner_zero_left, inner_zero_right]
  · have heq := E.proj_mul_eq_left_of_subset (fun x hx ↦ by simpa [hσ] using hm x hx)
      (measurableSet_partitionAtom F σ) hB
    rw [← mul_apply_eq_comp, heq, ← mul_apply_eq_comp, heq]

private lemma wermerFormVal_eq_of_eq (E : ResolutionOfIdentity X H) {ξ η : H}
    {g : Finset {B : Set X // MeasurableSet B} → ℂ} {z : ℂ}
    (h : (fun F ↦ wermerApprox E F ξ η) = g)
    (hg : Tendsto g (wermerFilter (X := X) : Filter _) (𝓝 z)) : wermerFormVal E ξ η = z :=
  tendsto_nhds_unique (tendsto_wermerFormVal E ξ η) (h ▸ hg)

private def wermerBilin (E : ResolutionOfIdentity X H) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  let M' : ℝ := max (Classical.choose E.norm_bounded) 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ 1)
  have hb' : ∀ B hB, ‖E.proj B hB‖ ≤ M' := fun B hB ↦
    ((Classical.choose_spec E.norm_bounded).2 B hB).trans (le_max_left _ 1)
  have ht := tendsto_wermerFormVal E
  (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (wermerFormVal E)
    (fun ξ₁ ξ₂ η ↦ wermerFormVal_eq_of_eq E (funext fun F ↦ by
      simp [wermerApprox, map_add, inner_add_left, Finset.sum_add_distrib])
      ((ht ξ₁ η).add (ht ξ₂ η)))
    (fun c ξ η ↦ wermerFormVal_eq_of_eq E (funext fun F ↦ by
      simp only [wermerApprox, map_smul, inner_smul_left]; rw [← Finset.mul_sum])
      (tendsto_const_nhds.mul (ht ξ η)))
    (fun ξ η₁ η₂ ↦ wermerFormVal_eq_of_eq E (funext fun F ↦ by
      simp [wermerApprox, map_add, inner_add_right, Finset.sum_add_distrib])
      ((ht ξ η₁).add (ht ξ η₂)))
    (fun c ξ η ↦ wermerFormVal_eq_of_eq E (funext fun F ↦ by
      simp only [wermerApprox, map_smul, inner_smul_right, RingHom.id_apply]
      rw [← Finset.mul_sum]) (tendsto_const_nhds.mul (ht ξ η)))).mkContinuous₂ ((2 * M') ^ 2)
    fun ξ η ↦ by
      classical
      exact le_of_tendsto (ht ξ η).norm <| Eventually.of_forall fun F ↦
        (partition_quad_bounds E (partitionAtom F) (measurableSet_partitionAtom F)
          (pairwise_disjoint_partitionAtom F) (iUnion_partitionAtom F) hM' hb' ξ η).1

/-- **Wermer--Mackey Similarity Theorem (1954)**: Every Dunford bounded Borel resolution of the
identity `E` on a complex Hilbert space `H` is similar to a self-adjoint projection-valued measure
`P` via a topological linear automorphism `L : H ≃L[ℂ] H`. -/
theorem exists_equiv_projValMeasure (E : ResolutionOfIdentity X H) :
    ∃ (L : H ≃L[ℂ] H) (P : ProjValMeasure X H), ∀ (B : Set X) (hB : MeasurableSet B),
      E.proj B hB = L.symm.toContinuousLinearMap * P.proj B hB * L.toContinuousLinearMap := by
  classical
  obtain ⟨M, _, hb⟩ := E.norm_bounded; let M' : ℝ := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hqb := fun F ξ η ↦ partition_quad_bounds E (partitionAtom F) (measurableSet_partitionAtom F)
    (pairwise_disjoint_partitionAtom F) (iUnion_partitionAtom F) hM'
    (fun B hB ↦ (hb B hB).trans (le_max_left M 1)) ξ η
  have him : ∀ ξ, (wermerFormVal E ξ ξ).im = 0 := fun ξ ↦ tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp (tendsto_wermerFormVal E ξ ξ))
    (tendsto_const_nhds.congr fun F ↦ (hqb F ξ ξ).2.1.symm)
  have hlow : ∀ ξ, (2 * M')⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤ (wermerFormVal E ξ ξ).re := fun ξ ↦
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_wermerFormVal E ξ ξ))
      (Eventually.of_forall fun F ↦ (hqb F ξ ξ).2.2)
  have hcomm : ∀ (B : Set X) (hB : MeasurableSet B) (ξ η : H),
      wermerFormVal E (E.proj B hB ξ) η = wermerFormVal E ξ (E.proj B hB η) := fun B hB ξ η ↦ by
    let 𝒰 : Filter (Finset {B : Set X // MeasurableSet B}) := (wermerFilter (X := X) : Filter _)
    have hev : ∀ᶠ F in 𝒰, (⟨B, hB⟩ : {B : Set X // MeasurableSet B}) ∈ F :=
      (Ultrafilter.of_le Filter.atTop) (Filter.mem_of_superset (Filter.mem_atTop {⟨B, hB⟩})
        fun _ hF ↦ hF (Finset.mem_singleton_self _))
    refine tendsto_nhds_unique (tendsto_wermerFormVal E (E.proj B hB ξ) η)
      ((tendsto_wermerFormVal E ξ (E.proj B hB η)).congr' ?_)
    filter_upwards [hev] with F hF; exact (wermerApprox_comm_proj E hF ξ η).symm
  let W : H →L[ℂ] H := InnerProductSpace.continuousLinearMapOfBilin (wermerBilin E)
  have hW_in : ∀ ξ η, ⟪W ξ, η⟫_ℂ = wermerFormVal E ξ η :=
    InnerProductSpace.continuousLinearMapOfBilin_apply (wermerBilin E)
  have hW_pos : W.IsPositive := (ContinuousLinearMap.isPositive_iff_complex W).mpr fun ξ ↦ by
    rw [hW_in]; exact ⟨Complex.ext rfl (him ξ).symm,
      (by positivity : 0 ≤ (2 * M')⁻¹ ^ 2 * ‖ξ‖ ^ 2).trans (hlow ξ)⟩
  let c : NNReal := ⟨(2 * M')⁻¹ ^ 2, by positivity⟩
  have hW_unit : IsUnit W := ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map W (c := c)
    (by change (0 : ℝ) < (2 * M')⁻¹ ^ 2; positivity) fun ξ ↦ by
      rw [mul_comm]; change (2 * M')⁻¹ ^ 2 * ‖ξ‖ ^ 2 ≤ ‖⟪W ξ, ξ⟫_ℂ‖
      exact (hlow ξ).trans ((by rw [hW_in] : (wermerFormVal E ξ ξ).re = (⟪W ξ, ξ⟫_ℂ).re) ▸
        Complex.re_le_norm _)
  let S : H →L[ℂ] H := CFC.sqrt W
  have hS_sq : S * S = W :=
    CFC.sqrt_mul_sqrt_self W (ContinuousLinearMap.nonneg_iff_isPositive.mpr hW_pos)
  have hS_unit : IsUnit S := ((Commute.refl S).isUnit_mul_iff.mp (hS_sq ▸ hW_unit)).1
  have hS_symm : S.IsSymmetric :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg W)).isSymmetric
  let L : H ≃L[ℂ] H := ContinuousLinearEquiv.ofUnit hS_unit.unit
  have hL_in : ∀ ξ η, ⟪L ξ, L η⟫_ℂ = wermerFormVal E ξ η := fun ξ η ↦
    calc ⟪L ξ, L η⟫_ℂ = ⟪S ξ, S η⟫_ℂ := by rw [← hS_unit.unit_spec]; rfl
      _ = ⟪S (S ξ), η⟫_ℂ := (hS_symm (S ξ) η).symm
      _ = ⟪W ξ, η⟫_ℂ := by rw [← mul_apply_eq_comp, hS_sq]
      _ = wermerFormVal E ξ η := hW_in ξ η
  let Pproj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H) :=
    fun B hB ↦ L.conjContinuousAlgEquiv (E.proj B hB)
  have hP_symm : ∀ B hB, (Pproj B hB).IsSymmetric := fun B hB ξ η ↦ by
    change ⟪L (E.proj B hB (L.symm ξ)), η⟫_ℂ = ⟪ξ, L (E.proj B hB (L.symm η))⟫_ℂ
    conv_lhs => rw [← L.apply_symm_apply η, hL_in, hcomm]
    conv_rhs => rw [← L.apply_symm_apply ξ, hL_in]
  have hP_re : ∀ B hB ξ, (((⟪ξ, Pproj B hB ξ⟫_ℂ).re : ℝ) : ℂ) = ⟪ξ, Pproj B hB ξ⟫_ℂ ∧
      0 ≤ (⟪ξ, Pproj B hB ξ⟫_ℂ).re := fun B hB ξ ↦ by
    have hidem : Pproj B hB * Pproj B hB = Pproj B hB := by
      dsimp [Pproj]; rw [← map_mul, E.proj_idem]
    have hpos : (Pproj B hB).IsPositive := ContinuousLinearMap.isPositive_def.mpr
      ⟨hP_symm B hB, fun v ↦ by
        change 0 ≤ (⟪Pproj B hB v, v⟫_ℂ).re
        rw [(by rw [← mul_apply_eq_comp, hidem] :
          ⟪Pproj B hB v, v⟫_ℂ = ⟪Pproj B hB (Pproj B hB v), v⟫_ℂ).trans (hP_symm B hB _ _)]
        exact inner_self_nonneg (𝕜 := ℂ)⟩
    have hdiag := hpos.inner_nonneg_right ξ; rw [Complex.nonneg_iff] at hdiag
    exact ⟨Complex.ext rfl hdiag.2, hdiag.1⟩
  let diagM : H → Measure X := fun ξ ↦
    Measure.ofMeasurable (fun B hB ↦ ENNReal.ofReal (⟪ξ, Pproj B hB ξ⟫_ℂ).re) (by simp [Pproj])
      fun f hf hd ↦ by
        have hsum_re : HasSum (fun n ↦ (⟪ξ, Pproj (f n) (hf n) ξ⟫_ℂ).re)
            (⟪ξ, Pproj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ).re :=
          (Complex.reCLM.comp ((innerSL ℂ ξ).restrictScalars ℝ)).hasSum
            ((E.conj L).hasSum_proj f hf hd ξ)
        rw [← hsum_re.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
          (fun n ↦ (hP_re (f n) (hf n) ξ).2) hsum_re.summable]
  let P : ProjValMeasure X H :=
    { proj := Pproj, diag := diagM
      diag_finite := fun ξ ↦ ⟨by
        rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
      inner_proj := fun B hB ξ ↦ by
        rw [Measure.ofMeasurable_apply B hB,
          ENNReal.toReal_ofReal (hP_re B hB ξ).2, (hP_re B hB ξ).1]
      proj_univ := by
        dsimp [Pproj]; rw [← ContinuousLinearMap.one_def, E.proj_univ, map_one,
          ContinuousLinearMap.one_def]
      proj_inter := fun B₁ B₂ hB₁ hB₂ ↦ by dsimp [Pproj]; rw [← map_mul, E.proj_inter] }
  refine ⟨L, P, fun B hB ↦ ?_⟩
  change E.proj B hB = L.symm.toContinuousLinearMap * Pproj B hB * L.toContinuousLinearMap
  dsimp [Pproj]; ext ξ; simp

/-- Equivalence form of Wermer--Mackey: `L * E(B) * L⁻¹ = P(B)`. -/
theorem exists_equiv_projValMeasure' (E : ResolutionOfIdentity X H) :
    ∃ (L : H ≃L[ℂ] H) (P : ProjValMeasure X H), ∀ (B : Set X) (hB : MeasurableSet B),
      L.toContinuousLinearMap * E.proj B hB * L.symm.toContinuousLinearMap = P.proj B hB :=
  let ⟨L, P, h⟩ := E.exists_equiv_projValMeasure; ⟨L, P, fun B hB ↦ by rw [h B hB]; ext ξ; simp⟩
end WermerMackey

/-! ### Dunford bounded Borel integral -/
section Integral
variable {X Y H H' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
/-- The **Dunford bounded Borel integral** of a bounded Borel symbol against `E`, uniquely
characterized independently of `(L, P)` (`eq_integral_of_continuous`). -/
def integral (E : ResolutionOfIdentity X H) : BoundedBorelFunction X →ₐ[ℂ] (H →L[ℂ] H) :=
  let L := E.exists_equiv_projValMeasure.choose
  let P := E.exists_equiv_projValMeasure.choose_spec.choose
  L.symm.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp P.integral.toAlgHom

@[simp] theorem integral_indicator (E : ResolutionOfIdentity X H) {B : Set X}
    (hB : MeasurableSet B) : E.integral (BoundedBorelFunction.indicator B hB 1) = E.proj B hB := by
  dsimp only [integral]; simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
    ProjValMeasure.integral_indicator]
  rw [E.exists_equiv_projValMeasure.choose_spec.choose_spec B hB]; rfl

/-- The Dunford bounded Borel integral is continuous in the supremum norm on symbols. -/
theorem continuous_integral (E : ResolutionOfIdentity X H) : Continuous E.integral := by
  dsimp only [integral]
  exact E.exists_equiv_projValMeasure.choose.symm.conjContinuousAlgEquiv.continuous.comp
    E.exists_equiv_projValMeasure.choose_spec.choose.continuous_integral

/-- The integral of a simple symbol against `E` is the finite combination of fibre projections. -/
theorem integral_ofSimpleFunc (E : ResolutionOfIdentity X H) (s : MeasureTheory.SimpleFunc X ℂ) :
    E.integral (BoundedBorelFunction.ofSimpleFunc s) =
      ∑ c ∈ s.range, c • E.proj (s ⁻¹' {c}) (s.measurableSet_fiber c) := by
  dsimp only [integral]; simp only [AlgHom.comp_apply, StarAlgHom.coe_toAlgHom,
    ProjValMeasure.integral_ofSimpleFunc, map_sum, map_smul]
  exact Finset.sum_congr rfl fun c _ ↦ by
    rw [E.exists_equiv_projValMeasure.choose_spec.choose_spec (s ⁻¹' {c}) (s.measurableSet_fiber c)]
    rfl

/-- Uniqueness of the Dunford bounded Borel integral: any continuous `ℂ`-algebra homomorphism from
`BoundedBorelFunction X` sending indicators to `E.proj` equals `E.integral`. -/
theorem eq_integral_of_continuous (E : ResolutionOfIdentity X H)
    {Φ : BoundedBorelFunction X →ₐ[ℂ] (H →L[ℂ] H)} (hΦ : Continuous Φ)
    (hind : ∀ (B : Set X) (hB : MeasurableSet B),
      Φ (BoundedBorelFunction.indicator B hB 1) = E.proj B hB) : Φ = E.integral := by
  ext1 f; refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f
    (isClosed_eq hΦ E.continuous_integral) fun s ↦ ?_
  induction s using MeasureTheory.SimpleFunc.induction with
  | @const c B hB =>
    change Φ (BoundedBorelFunction.ofSimpleFunc
      (MeasureTheory.SimpleFunc.piecewise B hB (MeasureTheory.SimpleFunc.const X c) 0)) =
      E.integral (BoundedBorelFunction.ofSimpleFunc
        (MeasureTheory.SimpleFunc.piecewise B hB (MeasureTheory.SimpleFunc.const X c) 0))
    rw [BoundedBorelFunction.ofSimpleFunc_piecewise_const_zero, map_smul, map_smul,
      hind B hB, E.integral_indicator hB]
  | add _ hs₁ hs₂ => rw [map_add, map_add, map_add, hs₁, hs₂]

/-- Uniform operator-norm bound for the Dunford bounded Borel integral. -/
theorem exists_norm_integral_le (E : ResolutionOfIdentity X H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : BoundedBorelFunction X, ‖E.integral f‖ ≤ C * ‖f‖ := by
  dsimp only [integral]; let L := E.exists_equiv_projValMeasure.choose
  let P := E.exists_equiv_projValMeasure.choose_spec.choose
  refine ⟨‖(L.symm : H →L[ℂ] H)‖ * ‖(L : H →L[ℂ] H)‖, by positivity, fun f ↦ ?_⟩
  change ‖L.symm.conjContinuousAlgEquiv (P.integral f)‖ ≤ _
  rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply, ContinuousLinearEquiv.symm_symm]
  have hf := P.norm_integral_le (norm_nonneg f) (f.norm_coe_le_norm)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans <| (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg _)))
    (norm_nonneg _)).trans_eq (by ring)

/-- An operator commutes with every Dunford Borel integral iff it commutes with every `E.proj`. -/
theorem forall_commute_integral_iff (E : ResolutionOfIdentity X H) (A : H →L[ℂ] H) :
    (∀ f, Commute A (E.integral f)) ↔
      ∀ (B : Set X) (hB : MeasurableSet B), Commute A (E.proj B hB) := by
  refine ⟨fun h B hB ↦ E.integral_indicator hB ▸ h _, fun h f ↦ ?_⟩
  refine BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on f (isClosed_eq
    (continuous_const.mul E.continuous_integral) (E.continuous_integral.mul continuous_const))
    fun s ↦ ?_
  rw [E.integral_ofSimpleFunc]; exact Commute.sum_right _ _ _ fun c _ ↦ (h _ _).smul_right c

@[simp] theorem conj_integral (E : ResolutionOfIdentity X H) (L : H ≃L[ℂ] H')
    (f : BoundedBorelFunction X) :
    (E.conj L).integral f = L.conjContinuousAlgEquiv (E.integral f) :=
  DFunLike.congr_fun ((E.conj L).eq_integral_of_continuous
    (Φ := L.conjContinuousAlgEquiv.toAlgEquiv.toAlgHom.comp E.integral)
    (L.conjContinuousAlgEquiv.continuous.comp E.continuous_integral) fun B hB ↦ by simp).symm f

/-- Change of variables for the Dunford bounded Borel integral under measurable pushforward. -/
theorem integral_map (E : ResolutionOfIdentity X H) (κ : X → Y) (hκ : Measurable κ)
    (f : BoundedBorelFunction Y) :
    (E.map κ hκ).integral f = E.integral (BoundedBorelFunction.compStarAlgHom' κ hκ f) := by
  have hcont : Continuous (BoundedBorelFunction.compStarAlgHom' κ hκ) :=
    AddMonoidHomClass.continuous_of_bound (BoundedBorelFunction.compStarAlgHom' κ hκ).toLinearMap
      1 fun g ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le (BoundedBorelFunction.compStarAlgHom' κ hκ) g
  exact DFunLike.congr_fun ((E.map κ hκ).eq_integral_of_continuous
    (Φ := E.integral.comp (BoundedBorelFunction.compStarAlgHom' κ hκ).toAlgHom)
    (E.continuous_integral.comp hcont)
    fun B hB ↦ by simp [BoundedBorelFunction.compStarAlgHom'_indicator]).symm f

/-- Symbols agreeing on the support of `E` have the same Dunford integral. -/
theorem integral_eq_of_eqOn (E : ResolutionOfIdentity X H) {B : Set X} (hB : MeasurableSet B)
    (hnull : E.proj Bᶜ hB.compl = 0) {f g : BoundedBorelFunction X}
    (heq : ∀ x ∈ B, f x = g x) : E.integral f = E.integral g := by
  have hmul : f - g = (f - g) * BoundedBorelFunction.indicator Bᶜ hB.compl 1 := by
    ext x; by_cases hx : x ∈ B <;> simp [hx, heq]
  rw [← sub_eq_zero, ← map_sub, hmul, map_mul, E.integral_indicator hB.compl, hnull, mul_zero]

@[simp] theorem ofProjValMeasure_integral (P : ProjValMeasure X H) :
    (ofProjValMeasure P).integral = P.integral.toAlgHom :=
  ((ofProjValMeasure P).eq_integral_of_continuous P.continuous_integral
    fun B hB ↦ by simp).symm

end Integral
end ResolutionOfIdentity

/-! ### 3. Dunford scalar-type operators and Wermer's similarity theorem -/

/-- Truncated coordinate function `z ↦ if ‖z‖ ≤ R then z else 0` as a bounded Borel symbol. -/
def boundedCoordBorel (R : ℝ) : BoundedBorelFunction ℂ :=
  BoundedBorelFunction.ofFunction (fun z : ℂ ↦ if ‖z‖ ≤ R then z else 0)
    (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_id measurable_const)
    ⟨max R 0, le_max_right R 0, fun z ↦ by
      split_ifs with hz; exacts [hz.trans (le_max_left R 0), by simp]⟩

theorem boundedCoordBorel_def (R : ℝ) :
    boundedCoordBorel R = BoundedBorelFunction.ofFunction (fun z : ℂ ↦ if ‖z‖ ≤ R then z else 0)
      (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
        measurable_id measurable_const) ⟨max R 0, le_max_right R 0, fun z ↦ by
          split_ifs with hz; exacts [hz.trans (le_max_left R 0), by simp]⟩ := rfl

@[simp, grind =] theorem boundedCoordBorel_apply (R : ℝ) (z : ℂ) :
    boundedCoordBorel R z = if ‖z‖ ≤ R then z else 0 :=
  BoundedBorelFunction.ofFunction_apply _ _ _ z

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- A bounded linear operator `S : H →L[ℂ] H` is **scalar-type spectral** (Dunford scalar-type)
if `S = ∫ z dE(z)` for a bounded Borel resolution of the identity `E` supported in `{‖z‖ ≤ R}`. -/
def IsScalarTypeSpectral (S : H →L[ℂ] H) : Prop :=
  ∃ (E : ResolutionOfIdentity ℂ H) (R : ℝ), 0 ≤ R ∧
    E.proj {z : ℂ | R < ‖z‖} (isOpen_lt continuous_const continuous_norm).measurableSet = 0 ∧
    S = E.integral (boundedCoordBorel R)

theorem isScalarTypeSpectral_def (S : H →L[ℂ] H) :
    S.IsScalarTypeSpectral ↔ ∃ (E : ResolutionOfIdentity ℂ H) (R : ℝ), 0 ≤ R ∧
      E.proj {z : ℂ | R < ‖z‖} (isOpen_lt continuous_const continuous_norm).measurableSet = 0 ∧
      S = E.integral (boundedCoordBorel R) := Iff.rfl

@[simp, grind =] theorem isScalarTypeSpectral_iff {S : H →L[ℂ] H} :
    S.IsScalarTypeSpectral ↔ ∃ (E : ResolutionOfIdentity ℂ H) (R : ℝ), 0 ≤ R ∧
      E.proj {z : ℂ | R < ‖z‖} (isOpen_lt continuous_const continuous_norm).measurableSet = 0 ∧
      S = E.integral (boundedCoordBorel R) := Iff.rfl

/-- **Wermer's Scalar-Type Characterization**: a bounded operator on a complex Hilbert space is
scalar-type spectral if and only if it is similar to a bounded normal operator. -/
theorem isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal (S : H →L[ℂ] H) :
    S.IsScalarTypeSpectral ↔ ∃ (L : H ≃L[ℂ] H) (N₀ : H →L[ℂ] H),
      IsStarNormal N₀ ∧ S = L.toContinuousLinearMap * N₀ * L.symm.toContinuousLinearMap := by
  constructor
  · rintro ⟨E, R, _, _, rfl⟩; obtain ⟨L, P, hP⟩ := E.exists_equiv_projValMeasure
    have hEeq : E = (ResolutionOfIdentity.ofProjValMeasure P).conj L.symm := by
      ext1 B hB; rw [ResolutionOfIdentity.conj_proj, hP B hB]; ext ξ; simp
    let N₀ : H →L[ℂ] H := P.integral (boundedCoordBorel R)
    refine ⟨L.symm, N₀, ⟨by dsimp [N₀]; rw [Commute, SemiconjBy, ← map_star, ← map_mul,
      ← map_mul, mul_comm]⟩, ?_⟩
    rw [hEeq, ResolutionOfIdentity.conj_integral, ResolutionOfIdentity.ofProjValMeasure_integral]
    exact ContinuousLinearMap.ext fun ξ ↦ by simp [N₀]
  · rintro ⟨L, N₀, _, rfl⟩
    let P : ProjValMeasure ℂ H := N₀.spectralPVM.map Subtype.val continuous_subtypeVal.measurable
    have hspec_le : ∀ z ∈ spectrum ℂ N₀, ‖z‖ ≤ ‖N₀‖ := fun _ hz ↦
      spectrum.norm_le_norm_of_mem hz
    refine ⟨(ResolutionOfIdentity.ofProjValMeasure P).conj L, ‖N₀‖, norm_nonneg N₀, ?_, ?_⟩
    · have hpre : Subtype.val ⁻¹' {z : ℂ | ‖N₀‖ < ‖z‖} = (∅ : Set (spectrum ℂ N₀)) := by
        ext ⟨z, hz⟩; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        exact not_lt_of_ge (hspec_le z hz)
      rw [ResolutionOfIdentity.conj_proj, ResolutionOfIdentity.ofProjValMeasure_proj,
        ProjValMeasure.map_proj, N₀.spectralPVM.proj_congr hpre _ MeasurableSet.empty,
        N₀.spectralPVM.proj_empty, map_zero]
    · rw [ResolutionOfIdentity.conj_integral, ResolutionOfIdentity.ofProjValMeasure_integral,
        StarAlgHom.coe_toAlgHom, ProjValMeasure.integral_map]
      have hcoord : BoundedBorelFunction.compStarAlgHom' Subtype.val
          continuous_subtypeVal.measurable (boundedCoordBorel ‖N₀‖) = N₀.spectrumId := by
        rw [N₀.spectrumId_eq_ofContinuousMap]
        exact BoundedBorelFunction.ext fun ⟨z, hz⟩ ↦ by simp [hspec_le z hz]
      rw [hcoord, N₀.integral_spectralPVM, N₀.borelCalculus_spectrumId]
      exact ContinuousLinearMap.ext fun ξ ↦ by simp

/-- Every bounded normal operator is scalar-type spectral. -/
theorem isScalarTypeSpectral_of_isStarNormal (N : H →L[ℂ] H) [hN : IsStarNormal N] :
    N.IsScalarTypeSpectral := (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal N).mpr
  ⟨ContinuousLinearEquiv.refl ℂ H, N, hN, by ext ξ; simp⟩

/-- Every unitary operator is scalar-type spectral. -/
theorem isScalarTypeSpectral_of_mem_unitary {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    U.IsScalarTypeSpectral :=
  have : IsStarNormal U := isStarNormal_of_mem_unitary hU
  isScalarTypeSpectral_of_isStarNormal U

/-- Similarity invariance of `IsScalarTypeSpectral` across a topological linear equivalence. -/
theorem IsScalarTypeSpectral.conjContinuousAlgEquiv {S : H →L[ℂ] H} (hS : S.IsScalarTypeSpectral)
    (L : H ≃L[ℂ] H') : (L.conjContinuousAlgEquiv S).IsScalarTypeSpectral := by
  obtain ⟨E, R, hR, hsupp, rfl⟩ := hS
  refine ⟨E.conj L, R, hR, ?_, by simp⟩; rw [ResolutionOfIdentity.conj_proj, hsupp, map_zero]

/-- Similarity invariance of `IsScalarTypeSpectral` on `H`. -/
theorem IsScalarTypeSpectral.conj_equiv {S : H →L[ℂ] H} (hS : S.IsScalarTypeSpectral)
    (L : H ≃L[ℂ] H) :
    (L.toContinuousLinearMap * S * L.symm.toContinuousLinearMap).IsScalarTypeSpectral :=
  (show L.toContinuousLinearMap * S * L.symm.toContinuousLinearMap =
      L.conjContinuousAlgEquiv S from ContinuousLinearMap.ext fun ξ ↦ by simp) ▸
    hS.conjContinuousAlgEquiv L

/-- The completed Hilbert tensor product of two normal operators is normal. -/
theorem isStarNormal_hilbertTensor_mapL {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : H₁ →L[ℂ] H₁) (B : H₂ →L[ℂ] H₂) [hA : IsStarNormal A] [hB : IsStarNormal B] :
    IsStarNormal (HilbertTensor.mapL A B) :=
  ⟨by rw [Commute, SemiconjBy, HilbertTensor.star_mapL, ← HilbertTensor.mapL_mul,
    ← HilbertTensor.mapL_mul, hA.star_comm_self.eq, hB.star_comm_self.eq]⟩

private noncomputable def hilbertTensorEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℂ H₂] (L₁ : H₁ ≃L[ℂ] H₁) (L₂ : H₂ ≃L[ℂ] H₂) :
    HilbertTensor ℂ H₁ H₂ ≃L[ℂ] HilbertTensor ℂ H₁ H₂ :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (HilbertTensor.mapL L₁.toContinuousLinearMap L₂.toContinuousLinearMap)
    (HilbertTensor.mapL L₁.symm.toContinuousLinearMap L₂.symm.toContinuousLinearMap)
    (by rw [← HilbertTensor.mapL_comp]; simp)
    (by rw [← HilbertTensor.mapL_comp]; simp)

/-- **Tensor product closure for scalar-type spectral operators**. -/
theorem IsScalarTypeSpectral.hilbertTensor_mapL {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {S₁ : H₁ →L[ℂ] H₁} {S₂ : H₂ →L[ℂ] H₂}
    (hS₁ : S₁.IsScalarTypeSpectral) (hS₂ : S₂.IsScalarTypeSpectral) :
    (HilbertTensor.mapL S₁ S₂).IsScalarTypeSpectral := by
  obtain ⟨L₁, N₁, _, rfl⟩ := (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal S₁).mp hS₁
  obtain ⟨L₂, N₂, _, rfl⟩ := (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal S₂).mp hS₂
  refine (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal _).mpr
    ⟨hilbertTensorEquiv L₁ L₂, _, isStarNormal_hilbertTensor_mapL N₁ N₂, ?_⟩
  rw [HilbertTensor.mapL_mul, HilbertTensor.mapL_mul]; rfl

/-! ### 4. Dunford spectral operators, Fuglede transfer, tensor closure, and witnesses -/

/-- A bounded linear operator `U : H →L[ℂ] H` is a **Dunford spectral operator** if
`U = S + Q₀` with `S` scalar-type spectral, `Q₀` quasinilpotent, and `Commute S Q₀`. -/
def IsSpectralOperator (U : H →L[ℂ] H) : Prop :=
  ∃ S Q₀ : H →L[ℂ] H, S.IsScalarTypeSpectral ∧ IsQuasinilpotent Q₀ ∧ Commute S Q₀ ∧ U = S + Q₀

theorem isSpectralOperator_def (U : H →L[ℂ] H) :
    U.IsSpectralOperator ↔ ∃ S Q₀ : H →L[ℂ] H,
      S.IsScalarTypeSpectral ∧ IsQuasinilpotent Q₀ ∧ Commute S Q₀ ∧ U = S + Q₀ := Iff.rfl

@[simp, grind =] theorem isSpectralOperator_iff {U : H →L[ℂ] H} :
    U.IsSpectralOperator ↔ ∃ S Q₀ : H →L[ℂ] H,
      S.IsScalarTypeSpectral ∧ IsQuasinilpotent Q₀ ∧ Commute S Q₀ ∧ U = S + Q₀ := Iff.rfl

/-- Every scalar-type spectral operator is a spectral operator. -/
theorem IsScalarTypeSpectral.isSpectralOperator {S : H →L[ℂ] H} (hS : S.IsScalarTypeSpectral) :
    S.IsSpectralOperator :=
  ⟨S, 0, hS, isQuasinilpotent_zero, Commute.zero_right S, (add_zero S).symm⟩

/-- Every quasinilpotent operator is a spectral operator. -/
theorem isSpectralOperator_of_isQuasinilpotent {Q₀ : H →L[ℂ] H} (hQ : IsQuasinilpotent Q₀) :
    Q₀.IsSpectralOperator :=
  ⟨0, Q₀, isScalarTypeSpectral_of_isStarNormal (0 : H →L[ℂ] H),
    hQ, Commute.zero_left Q₀, (zero_add Q₀).symm⟩

omit [CompleteSpace H] [CompleteSpace H'] in
private lemma isQuasinilpotent_conjContinuousAlgEquiv {Q₀ : H →L[ℂ] H} (hQ : IsQuasinilpotent Q₀)
    (L : H ≃L[ℂ] H') : IsQuasinilpotent (L.conjContinuousAlgEquiv Q₀) := by
  refine hQ.of_eventually_norm_pow_le
    (C := ‖(L : H →L[ℂ] H')‖ * ‖(L.symm : H' →L[ℂ] H)‖) (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [← map_pow, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
  exact (opNorm_comp_le _ _).trans <|
    (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)).trans_eq (by ring)

/-- Similarity invariance of `IsSpectralOperator` across a topological linear equivalence. -/
theorem IsSpectralOperator.conjContinuousAlgEquiv {U : H →L[ℂ] H} (hU : U.IsSpectralOperator)
    (L : H ≃L[ℂ] H') : (L.conjContinuousAlgEquiv U).IsSpectralOperator := by
  obtain ⟨S, Q₀, hS, hQ, hcomm, rfl⟩ := hU
  exact ⟨L.conjContinuousAlgEquiv S, L.conjContinuousAlgEquiv Q₀, hS.conjContinuousAlgEquiv L,
    isQuasinilpotent_conjContinuousAlgEquiv hQ L, hcomm.map L.conjContinuousAlgEquiv, map_add _ _ _⟩

/-- Similarity invariance of `IsSpectralOperator` on `H`. -/
theorem IsSpectralOperator.conj_equiv {U : H →L[ℂ] H} (hU : U.IsSpectralOperator)
    (L : H ≃L[ℂ] H) :
    (L.toContinuousLinearMap * U * L.symm.toContinuousLinearMap).IsSpectralOperator :=
  (show L.toContinuousLinearMap * U * L.symm.toContinuousLinearMap =
      L.conjContinuousAlgEquiv U from ContinuousLinearMap.ext fun ξ ↦ by simp) ▸
    hU.conjContinuousAlgEquiv L

private lemma isUnit_add_of_commute_of_isQuasinilpotent {A : Type*} [NormedRing A] [CompleteSpace A]
    {a b : A} (hcomm : Commute a b) (ha : IsUnit a) (hb : IsQuasinilpotent b) : IsUnit (a + b) := by
  obtain ⟨u, rfl⟩ := ha
  have h1 : IsUnit (1 + (↑u⁻¹ : A) * b) := by
    simpa [sub_neg_eq_add] using
      (hcomm.units_inv_left.isQuasinilpotent_mul_right hb).neg.isUnit_one_sub
  exact (by rw [mul_add, mul_one, ← mul_assoc, u.mul_inv, one_mul] :
    (u : A) * (1 + (↑u⁻¹ : A) * b) = (u : A) + b) ▸ u.isUnit.mul h1

/-- Adding a commuting quasinilpotent operator preserves the complex spectrum. -/
theorem spectrum_add_eq_left_of_isQuasinilpotent {S Q₀ : H →L[ℂ] H}
    (hcomm : Commute S Q₀) (hQ : IsQuasinilpotent Q₀) : spectrum ℂ (S + Q₀) = spectrum ℂ S := by
  ext z; simp only [spectrum.mem_iff, not_iff_not]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [show algebraMap ℂ (H →L[ℂ] H) z - S = (algebraMap ℂ (H →L[ℂ] H) z - (S + Q₀)) + Q₀ by abel]
    exact isUnit_add_of_commute_of_isQuasinilpotent
      ((Algebra.commute_algebraMap_left z Q₀).sub_left (hcomm.add_left (Commute.refl Q₀))) h hQ
  · rw [show algebraMap ℂ (H →L[ℂ] H) z - (S + Q₀) = (algebraMap ℂ (H →L[ℂ] H) z - S) + (-Q₀) by
      abel]
    exact isUnit_add_of_commute_of_isQuasinilpotent
      (((Algebra.commute_algebraMap_left z Q₀).sub_left hcomm).neg_right) h hQ.neg

/-- **Fuglede transfer**: an operator commuting with a normal operator `N₀` commutes with every
projection of `N₀.spectralPVM`. -/
theorem commute_spectralPVM_proj_of_isStarNormal {N₀ Q' : H →L[ℂ] H} [IsStarNormal N₀]
    (hcomm : Commute N₀ Q') (B : Set (spectrum ℂ N₀)) (hB : MeasurableSet B) :
    Commute (N₀.spectralPVM.proj B hB) Q' :=
  ((N₀.forall_commute_spectralPVM_proj_iff Q').2 hcomm.symm B hB).symm

/-- **Hilbert Tensor Product Closure (Right Spectral)**: if `A` is scalar-type spectral and `B`
is a Dunford spectral operator, then `HilbertTensor.mapL A B` is a Dunford spectral operator. -/
theorem IsSpectralOperator.hilbertTensor_mapL {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : A.IsScalarTypeSpectral) (hB : B.IsSpectralOperator) :
    (HilbertTensor.mapL A B).IsSpectralOperator := by
  obtain ⟨S, Q₀, hS, hQ, hcomm, rfl⟩ := hB
  refine ⟨HilbertTensor.mapL A S, HilbertTensor.mapL A Q₀, hA.hilbertTensor_mapL hS, ?_, ?_,
    HilbertTensor.mapL_add_right A S Q₀⟩
  · have hfac : HilbertTensor.mapL A Q₀ = HilbertTensor.mapL A 1 * HilbertTensor.mapL 1 Q₀ := by
      rw [← HilbertTensor.mapL_mul, mul_one, one_mul]
    have hc : Commute (HilbertTensor.mapL A 1) (HilbertTensor.mapL 1 Q₀) := by
      rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul,
        mul_one, one_mul, mul_one, one_mul]
    have hpow : ∀ n : ℕ, (HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) Q₀) ^ n =
        HilbertTensor.mapL (1 : H₁ →L[ℂ] H₁) (Q₀ ^ n) := fun n ↦ by
      induction n with
      | zero => simp [HilbertTensor.mapL_one_one]
      | succ n ih => rw [pow_succ, pow_succ, ih, ← HilbertTensor.mapL_mul, mul_one]
    exact hfac ▸ hc.isQuasinilpotent_mul_right (hQ.of_eventually_norm_pow_le (C := 1)
      (Filter.Eventually.of_forall fun n ↦ by
        rw [hpow, one_mul]; exact (HilbertTensor.norm_mapL_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le)))
  · rw [Commute, SemiconjBy, ← HilbertTensor.mapL_mul, ← HilbertTensor.mapL_mul, hcomm.eq]

/-- **Hilbert Tensor Product Closure (Unitary Left Factor)**: tensoring a unitary operator on `H₁`
with a Dunford spectral operator on `H₂` yields a Dunford spectral operator. -/
theorem IsSpectralOperator.hilbertTensor_mapL_of_mem_unitary {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : A ∈ unitary (H₁ →L[ℂ] H₁)) (hB : B.IsSpectralOperator) :
    (HilbertTensor.mapL A B).IsSpectralOperator :=
  hB.hilbertTensor_mapL (isScalarTypeSpectral_of_mem_unitary hA)

/-- **Hilbert Tensor Product Closure (Left Spectral)**: if `A` is a Dunford spectral operator and
`B` is scalar-type spectral, then `HilbertTensor.mapL A B` is a Dunford spectral operator. -/
theorem IsSpectralOperator.hilbertTensor_mapL_left {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : H₁ →L[ℂ] H₁} {B : H₂ →L[ℂ] H₂}
    (hA : A.IsSpectralOperator) (hB : B.IsScalarTypeSpectral) :
    (HilbertTensor.mapL A B).IsSpectralOperator := by
  let σ := (HilbertTensor.commIsometry ℂ H₂ H₁).toContinuousLinearEquiv
  have heq : HilbertTensor.mapL A B = σ.conjContinuousAlgEquiv (HilbertTensor.mapL B A) := by
    rw [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]
    exact ContinuousLinearMap.ext fun w ↦ by
      simpa [σ] using (congrArg (fun T ↦ T (σ.symm w))
        (HilbertTensor.commIsometry_comp_mapL B A)).symm
  rw [heq]; exact (IsSpectralOperator.hilbertTensor_mapL hB hA).conjContinuousAlgEquiv σ

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses
/-- Upper-triangular $2 \times 2$ Jordan block `(x₀, x₁) ↦ (x₀ + x₁, x₁)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def jordanOneOpFin2 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring }

theorem jordanOneOpFin2_def :
    jordanOneOpFin2 = LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then x 0 + x 1 else x 1
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp; ring } := rfl

@[simp] theorem jordanOneOpFin2_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    jordanOneOpFin2 x 0 = x 0 + x 1 := by rw [jordanOneOpFin2]; rfl

@[simp] theorem jordanOneOpFin2_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    jordanOneOpFin2 x 1 = x 1 := by rw [jordanOneOpFin2]; rfl

private lemma isQuasinilpotent_jordanOneOpFin2_sub_one :
    IsQuasinilpotent (jordanOneOpFin2 - (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] _)) :=
  IsNilpotent.isQuasinilpotent ⟨2, by
    ext x i; rw [pow_two, mul_apply_eq_comp]; fin_cases i <;> simp⟩

/-- Active positive witness on `EuclideanSpace ℂ (Fin 2)`: the identity is scalar-type spectral. -/
theorem isScalarTypeSpectral_one_fin2 :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).IsScalarTypeSpectral :=
  isScalarTypeSpectral_of_isStarNormal (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

/-- The $2 \times 2$ Jordan block `jordanOneOpFin2` is a Dunford spectral operator. -/
theorem isSpectralOperator_jordanOneOpFin2 : jordanOneOpFin2.IsSpectralOperator :=
  ⟨1, jordanOneOpFin2 - 1, isScalarTypeSpectral_one_fin2,
    isQuasinilpotent_jordanOneOpFin2_sub_one, Commute.one_left _, by simp⟩

/-- The $2 \times 2$ Jordan block `jordanOneOpFin2` is not scalar-type spectral. -/
theorem not_isScalarTypeSpectral_jordanOneOpFin2 : ¬ jordanOneOpFin2.IsScalarTypeSpectral := by
  intro hS
  obtain ⟨L, N₀, _, hconj⟩ :=
    (isScalarTypeSpectral_iff_exists_equiv_conj_isStarNormal jordanOneOpFin2).mp hS
  have hspec_jord : spectrum ℂ jordanOneOpFin2 =
      spectrum ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
    rw [show jordanOneOpFin2 = 1 + (jordanOneOpFin2 - 1) by simp]
    exact spectrum_add_eq_left_of_isQuasinilpotent (Commute.one_left _)
      isQuasinilpotent_jordanOneOpFin2_sub_one
  have hspec_one :
      spectrum ℂ (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ⊆ {1} := by
    intro z hz; by_contra hz1; apply hz; rw [resolventSet, Set.mem_ofPred_eq]
    have hsub : algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) z - 1 =
        algebraMap ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (z - 1) := by simp
    exact hsub ▸ (Units.mk0 (z - 1) (sub_ne_zero.mpr hz1)).isUnit.map (algebraMap ℂ _)
  have hconj' : jordanOneOpFin2 = L.conjContinuousAlgEquiv N₀ := by rw [hconj]; ext ξ; simp
  have hspec_N₀ : spectrum ℂ N₀ ⊆ {1} := by
    rw [← AlgEquiv.spectrum_eq L.conjContinuousAlgEquiv.toAlgEquiv N₀]
    change spectrum ℂ (L.conjContinuousAlgEquiv N₀) ⊆ {1}
    rw [← hconj', hspec_jord]; exact hspec_one
  have hN₀_eq : N₀ = 1 := by
    have hcoord : (ContinuousMap.id ℂ).restrict (spectrum ℂ N₀) = 1 := by
      ext ⟨z, hz⟩; exact hspec_N₀ hz
    rw [← N₀.borelCalculus_spectrumId, N₀.spectrumId_eq_ofContinuousMap, hcoord, map_one, map_one]
  rw [hN₀_eq, mul_one] at hconj
  have heq1 : jordanOneOpFin2 = 1 := by rw [hconj]; ext ξ; simp
  have hbad := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
    T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 0) heq1
  simp [EuclideanSpace.single] at hbad
end Witnesses
end ContinuousLinearMap
