module

public import PaperLib.MeasureTheory.Capacity.BeliefFunction

/-!
# Shafer Basic Probability Assignments and Möbius Inversion on Power Sets

This module establishes Shafer's basic probability assignment and Boolean Möbius inversion
correspondence for Dempster–Shafer belief functions on finite power sets and characterizes
minimal positive-belief sets, certainty cores, and additive belief functions via singleton
masses under standard Lean axioms.

## Main declarations

- `MeasureTheory.beliefOfMass`, `MeasureTheory.IsBasicProbAssignment`,
  `MeasureTheory.mobiusMass`, `IsBasicProbAssignment.isBeliefFunction_beliefOfMass`,
  `MeasureTheory.beliefOfMass_mobiusMass`, `MeasureTheory.mobiusMass_beliefOfMass`,
  `IsBeliefFunction.mobiusMass_nonneg`, `IsBeliefFunction.isBasicProbAssignment_mobiusMass`,
  `MeasureTheory.isBeliefFunction_iff_exists_isBasicProbAssignment`: Shafer basic probability
  assignments and Boolean Möbius inversion on finite power sets.
- `MeasureTheory.mobiusMass_eq_of_forall_ssubset_eq_zero`,
  `IsBeliefFunction.tsum_indicator_le_one_of_forall_ssubset_eq_zero`,
  `IsBeliefFunction.sum_le_one_of_forall_ssubset_eq_zero`, `IsBeliefFunction.sInter_eq_one`,
  `IsBeliefFunction.sInter_eq_one_eq_sUnion_mobiusMass_pos`,
  `IsBeliefFunction.isFinitelyAdditive_iff_tsum_singleton_eq_one`: minimal positive-belief
  elements, core of a belief function, and singleton characterization of additive belief functions.

## References

* Nino Guallart, *Modal Semantics for Reasoning with Probability and Uncertainty*,
  arXiv:2404.15461 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

/-! ### Finite Powerset Helpers -/

private lemma powerset_singleton_erase_empty {ι : Type*} [DecidableEq ι] (i : ι) :
    ({i} : Finset ι).powerset.erase ∅ = {{i}} := by
  ext J
  simp only [Finset.mem_erase, ne_eq, Finset.mem_powerset, Finset.subset_singleton_iff,
    Finset.mem_singleton]
  exact ⟨fun ⟨h0, h⟩ ↦ h.resolve_left h0,
    fun h ↦ ⟨h.symm ▸ (Finset.singleton_nonempty i).ne_empty, Or.inr h⟩⟩

private lemma indicator_nonneg_of_nonneg {α : Type*} {s : Set α} {g : α → ℝ}
    (hg : ∀ x : α, 0 ≤ g x) (x : α) : 0 ≤ s.indicator g x := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
    exact hg x
  · rw [Set.indicator_of_notMem hx]

private lemma sum_powerset_erase_empty_insert {ι : Type*} [DecidableEq ι] {i : ι} {t : Finset ι}
    (hi : i ∉ t) (g : Finset ι → ℝ) :
    ∑ J ∈ (insert i t).powerset.erase ∅, g J =
      g {i} + (∑ J ∈ t.powerset.erase ∅, g J) + ∑ J ∈ t.powerset.erase ∅, g (insert i J) := by
  have hdisj : Disjoint t.powerset (t.powerset.image (insert i)) := by
    rw [Finset.disjoint_left]
    intro J hJ hJi
    rcases Finset.mem_image.1 hJi with ⟨K, _, rfl⟩
    exact hi (Finset.mem_powerset.1 hJ (Finset.mem_insert_self i K))
  have herase : (insert i t).powerset.erase ∅ =
      (t.powerset.erase ∅) ∪ (t.powerset.image (insert i)) := by
    ext J
    simp only [Finset.mem_erase, ne_eq, Finset.powerset_insert, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hJ0, hJ | ⟨K, hK, rfl⟩⟩
      · exact Or.inl ⟨hJ0, hJ⟩
      · exact Or.inr ⟨K, hK, rfl⟩
    · rintro (⟨hJ0, hJ⟩ | ⟨K, hK, rfl⟩)
      · exact ⟨hJ0, Or.inl hJ⟩
      · exact ⟨(Finset.insert_nonempty i K).ne_empty, Or.inr ⟨K, hK, rfl⟩⟩
  have hdisj' : Disjoint (t.powerset.erase ∅) (t.powerset.image (insert i)) :=
    hdisj.mono_left (Finset.erase_subset ∅ t.powerset)
  have hinj : Set.InjOn (insert i) (t.powerset : Set (Finset ι)) := by
    intro K hK L hL hKL
    have hiK : i ∉ K := fun h ↦ hi (Finset.mem_powerset.1 hK h)
    have hiL : i ∉ L := fun h ↦ hi (Finset.mem_powerset.1 hL h)
    ext x
    by_cases hx : x = i
    · subst hx; simp [hiK, hiL]
    · simpa [hx] using Finset.ext_iff.1 hKL x
  have himg : ∑ J ∈ t.powerset.image (insert i), g J =
      g {i} + ∑ J ∈ t.powerset.erase ∅, g (insert i J) := by
    rw [Finset.sum_image hinj, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset t)]
    rfl
  rw [herase, Finset.sum_union hdisj', himg]
  ring

private lemma sum_powerset_erase_empty_neg_one_pow_succ {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) : ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) = 1 := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton i =>
    rw [powerset_singleton_erase_empty, Finset.sum_singleton]
    norm_num
  | cons i t hi ht ih =>
    rw [Finset.cons_eq_insert, sum_powerset_erase_empty_insert hi, ih]
    have hneg : ∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ ((insert i J).card + 1) = -1 := by
      calc ∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ ((insert i J).card + 1)
          = ∑ J ∈ t.powerset.erase ∅, -((-1 : ℝ) ^ (J.card + 1)) := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            have hiJ : i ∉ J := fun h ↦ hi (Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2 h)
            rw [Finset.card_insert_of_notMem hiJ, pow_succ]
            ring
        _ = -(∑ J ∈ t.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1)) := by rw [Finset.sum_neg_distrib]
        _ = -1 := by rw [ih]
    rw [hneg]
    norm_num

private lemma sum_powerset_neg_one_pow_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    ∑ J ∈ S.powerset, (-1 : ℝ) ^ J.card = if S = ∅ then 1 else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · rw [ite_eq_right hS.ne_empty, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S)]
    have hsum : ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ J.card = -1 := by
      calc ∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ J.card
          = -(∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ]; ring
        _ = -1 := by rw [sum_powerset_erase_empty_neg_one_pow_succ hS]
    rw [hsum]
    norm_num


/-! ### Shafer Basic Probability Assignments and Möbius Representation on Power Sets -/

/-- The belief function `X ↦ ∑_{B ⊆ X} m(B)` induced by a set-mass function `m : Set W → ℝ`. -/
noncomputable def beliefOfMass {W : Type*} (m : Set W → ℝ) (X : Set W) : ℝ :=
  ∑' B : Set W, Set.indicator {B : Set W | B ⊆ X} m B

/-- Definitional unfolding of `MeasureTheory.beliefOfMass`. -/
theorem beliefOfMass_def {W : Type*} (m : Set W → ℝ) (X : Set W) :
    beliefOfMass m X = ∑' B : Set W, Set.indicator {B : Set W | B ⊆ X} m B :=
  rfl

@[simp, grind =]
theorem beliefOfMass_empty {W : Type*} (m : Set W → ℝ) : beliefOfMass m ∅ = m ∅ := by
  rw [beliefOfMass_def, tsum_eq_single ∅]
  · simp
  · intro B hB
    exact Set.indicator_of_notMem (mt Set.subset_empty_iff.1 hB) m

@[simp, grind =]
theorem beliefOfMass_univ {W : Type*} (m : Set W → ℝ) :
    beliefOfMass m Set.univ = ∑' B : Set W, m B := by
  rw [beliefOfMass_def]
  congr 1
  ext B
  exact Set.indicator_of_mem (Set.subset_univ B) m

/-- A set function `m : Set W → ℝ` is a *Shafer basic probability assignment* if `m ∅ = 0`,
`m` is nonnegative, and `∑' A : Set W, m A = 1`. -/
def IsBasicProbAssignment {W : Type*} (m : Set W → ℝ) : Prop :=
  m ∅ = 0 ∧ (∀ A : Set W, 0 ≤ m A) ∧ ∑' A : Set W, m A = 1

/-- Definitional unfolding of `MeasureTheory.IsBasicProbAssignment`. -/
theorem isBasicProbAssignment_def {W : Type*} (m : Set W → ℝ) :
    IsBasicProbAssignment m ↔ m ∅ = 0 ∧ (∀ A : Set W, 0 ≤ m A) ∧ ∑' A : Set W, m A = 1 :=
  Iff.rfl

/-- Logical characterization of `MeasureTheory.IsBasicProbAssignment`. -/
@[simp, grind =]
theorem isBasicProbAssignment_iff {W : Type*} {m : Set W → ℝ} :
    IsBasicProbAssignment m ↔ m ∅ = 0 ∧ (∀ A : Set W, 0 ≤ m A) ∧ ∑' A : Set W, m A = 1 :=
  Iff.rfl

namespace IsBasicProbAssignment

section Basic

variable {W : Type*} {m : Set W → ℝ}

/-- A basic probability assignment vanishes on `∅`. -/
theorem map_empty (hm : IsBasicProbAssignment m) : m ∅ = 0 := hm.1

/-- Nonnegativity of a basic probability assignment. -/
theorem nonneg (hm : IsBasicProbAssignment m) (A : Set W) : 0 ≤ m A := hm.2.1 A

/-- Total mass normalization `∑' A : Set W, m A = 1`. -/
theorem tsum_eq_one (hm : IsBasicProbAssignment m) : ∑' A : Set W, m A = 1 := hm.2.2

end Basic

/-- **Shafer's forward representation**: on a finite frame `W`, every basic probability assignment
`m : Set W → ℝ` induces a Dempster–Shafer belief function `beliefOfMass m`. -/
theorem isBeliefFunction_beliefOfMass {W : Type*} [Finite W] {m : Set W → ℝ}
    (hm : IsBasicProbAssignment m) : IsBeliefFunction (beliefOfMass m) := by
  classical
  cases nonempty_fintype (Set W)
  refine ⟨?_, ?_, ?_, fun n hn A ↦ ?_⟩
  · change beliefOfMass m Set.univ = 1
    rw [beliefOfMass_univ, hm.tsum_eq_one]
  · change beliefOfMass m ∅ = 0
    rw [beliefOfMass_empty, hm.map_empty]
  · intro X
    rw [beliefOfMass_def, tsum_fintype]
    exact Finset.sum_nonneg fun B _ ↦ indicator_nonneg_of_nonneg hm.nonneg B
  · simp only [beliefOfMass_def, tsum_fintype]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ B ⊆ A i
    have hsub : ∀ J : Finset (Fin n), B ⊆ J.inf A ↔ J ⊆ S := by
      intro J
      rw [Finset.le_inf_iff]
      simp [S, Finset.subset_iff]
    have hinner : ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        (-1 : ℝ) ^ (J.card + 1) * Set.indicator {C : Set W | C ⊆ J.inf A} m B =
        (∑ J ∈ S.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1)) * m B := by
      rw [Finset.sum_mul]
      have hsub_pow : S.powerset.erase ∅ ⊆ (Finset.univ : Finset (Fin n)).powerset.erase ∅ :=
        Finset.erase_subset_erase ∅ (Finset.powerset_mono.2 (Finset.subset_univ S))
      rw [← Finset.sum_subset hsub_pow]
      · refine Finset.sum_congr rfl fun J hJ ↦ ?_
        have hBJ : B ⊆ J.inf A := (hsub J).2 (Finset.mem_powerset.1 (Finset.mem_erase.1 hJ).2)
        rw [Set.indicator_of_mem hBJ]
      · intro J hJu hJS
        have hne : J ≠ ∅ := (Finset.mem_erase.1 hJu).1
        have hnot : ¬ B ⊆ J.inf A := fun hBJ ↦
          hJS (Finset.mem_erase.2 ⟨hne, Finset.mem_powerset.2 ((hsub J).1 hBJ)⟩)
        rw [Set.indicator_of_notMem hnot, mul_zero]
    rw [hinner]
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · rw [hS0]
      simp only [Finset.powerset_empty, Finset.erase_singleton, Finset.sum_empty, zero_mul]
      exact indicator_nonneg_of_nonneg hm.nonneg B
    · rw [sum_powerset_erase_empty_neg_one_pow_succ hSne, one_mul]
      rcases hSne with ⟨i₀, hi₀⟩
      have hBi₀ : B ⊆ A i₀ := (Finset.mem_filter.1 hi₀).2
      have hBsup : B ⊆ Finset.univ.sup A :=
        hBi₀.trans (Finset.le_sup (f := A) (Finset.mem_univ i₀))
      rw [Set.indicator_of_mem hBsup]

end IsBasicProbAssignment

/-- The Boolean Möbius inverse (Shafer basic probability assignment) of a set function
`b : Set W → ℝ`, defined by `A ↦ ∑_{B ⊆ A} (-1) ^ #(A \ B) * b(B)`. -/
noncomputable def mobiusMass {W : Type*} (b : Set W → ℝ) (A : Set W) : ℝ :=
  ∑' B : Set W, Set.indicator {B : Set W | B ⊆ A} (fun B ↦ (-1 : ℝ) ^ Set.ncard (A \ B) * b B) B

/-- Definitional unfolding of `MeasureTheory.mobiusMass`. -/
theorem mobiusMass_def {W : Type*} (b : Set W → ℝ) (A : Set W) :
    mobiusMass b A = ∑' B : Set W,
      Set.indicator {B : Set W | B ⊆ A} (fun B ↦ (-1 : ℝ) ^ Set.ncard (A \ B) * b B) B :=
  rfl

/-- Conditional `if`-expression form of `MeasureTheory.mobiusMass`. -/
theorem mobiusMass_eq_tsum_ite {W : Type*} (b : Set W → ℝ) (A : Set W)
    [DecidablePred (· ⊆ A)] :
    mobiusMass b A = ∑' B : Set W, if B ⊆ A then (-1 : ℝ) ^ Set.ncard (A \ B) * b B else 0 := by
  rw [mobiusMass_def]
  congr 1
  ext B
  simp [Set.indicator_apply]

@[simp, grind =]
theorem mobiusMass_empty {W : Type*} (b : Set W → ℝ) : mobiusMass b ∅ = b ∅ := by
  rw [mobiusMass_def, tsum_eq_single ∅]
  · simp
  · intro B hB
    exact Set.indicator_of_notMem (mt Set.subset_empty_iff.1 hB) _

private lemma sum_interval_neg_one_pow_ncard_diff {W : Type*} [Finite W] [Fintype (Set W)]
    {B X : Set W} (hBX : B ⊆ X) [DecidablePred fun A : Set W ↦ B ⊆ A ∧ A ⊆ X] :
    ∑ A ∈ Finset.univ.filter (fun A : Set W ↦ B ⊆ A ∧ A ⊆ X), (-1 : ℝ) ^ Set.ncard (A \ B) =
      if B = X then 1 else 0 := by
  classical
  cases nonempty_fintype W
  let u : Finset (Set W) := Finset.univ.filter fun A : Set W ↦ B ⊆ A ∧ A ⊆ X
  let s : Finset W := (X \ B).toFinset
  have hbij : ∑ K ∈ s.powerset, (-1 : ℝ) ^ K.card = ∑ A ∈ u, (-1 : ℝ) ^ Set.ncard (A \ B) := by
    refine Finset.sum_bij (fun K _ ↦ B ∪ (K : Set W)) ?_ ?_ ?_ ?_
    · intro K hK
      have hKs : (K : Set W) ⊆ X \ B := fun x hx ↦
        Set.mem_toFinset.1 (Finset.mem_powerset.1 hK hx)
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.subset_union_left,
        Set.union_subset hBX (hKs.trans Set.sdiff_subset)⟩
    · intro K₁ hK₁ K₂ hK₂ h12
      have h1 : Disjoint B (K₁ : Set W) := Set.disjoint_left.2 fun x hxB hxK ↦
        (Set.mem_toFinset.1 (Finset.mem_powerset.1 hK₁ hxK)).2 hxB
      have h2 : Disjoint B (K₂ : Set W) := Set.disjoint_left.2 fun x hxB hxK ↦
        (Set.mem_toFinset.1 (Finset.mem_powerset.1 hK₂ hxK)).2 hxB
      have hcoe : (K₁ : Set W) = (K₂ : Set W) := by
        have hd := congrArg (fun S : Set W ↦ S \ B) h12
        rwa [Set.union_sdiff_cancel_left h1.inter_eq.subset,
          Set.union_sdiff_cancel_left h2.inter_eq.subset] at hd
      exact Finset.coe_injective hcoe
    · intro A hA
      rcases (Finset.mem_filter.1 hA).2 with ⟨hBA, hAX⟩
      refine ⟨(A \ B).toFinset, Finset.mem_powerset.2 fun x hx ↦ ?_, ?_⟩
      · exact Set.mem_toFinset.2 (Set.sdiff_subset_sdiff_left hAX (Set.mem_toFinset.1 hx))
      · simp [Set.union_sdiff_cancel hBA]
    · intro K hK
      have hdisj : Disjoint B (K : Set W) := Set.disjoint_left.2 fun x hxB hxK ↦
        (Set.mem_toFinset.1 (Finset.mem_powerset.1 hK hxK)).2 hxB
      rw [Set.union_sdiff_cancel_left hdisj.inter_eq.subset, Set.ncard_coe_finset]
  change ∑ A ∈ u, (-1 : ℝ) ^ Set.ncard (A \ B) = if B = X then 1 else 0
  rw [← hbij, sum_powerset_neg_one_pow_eq]
  have hs_empty : s = ∅ ↔ B = X := by
    simp only [s, Set.toFinset_eq_empty, Set.sdiff_eq_empty]
    exact ⟨fun hXB ↦ Set.Subset.antisymm hBX hXB, fun hEq ↦ hEq ▸ Set.Subset.rfl⟩
  by_cases hEq : B = X <;> simp [hs_empty, hEq]

/-- **Boolean Möbius inversion (right inverse)**: on a finite type `W`, reconstructing belief
values from `mobiusMass b` recovers `b` for every set function `b : Set W → ℝ`. -/
@[simp, grind =]
theorem beliefOfMass_mobiusMass {W : Type*} [Finite W] (b : Set W → ℝ) :
    beliefOfMass (mobiusMass b) = b := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype (Set W)
  ext X
  rw [beliefOfMass_def, tsum_fintype]
  have h1 : ∀ A : Set W, Set.indicator {A : Set W | A ⊆ X} (mobiusMass b) A =
      ∑ B : Set W, (if B ⊆ A ∧ A ⊆ X then (-1 : ℝ) ^ Set.ncard (A \ B) * b B else 0) := by
    intro A
    by_cases hAX : A ⊆ X
    · rw [Set.indicator_of_mem hAX, mobiusMass_def, tsum_fintype]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      by_cases hBA : B ⊆ A <;> simp [hBA, hAX]
    · rw [Set.indicator_of_notMem hAX]
      symm
      exact Finset.sum_eq_zero fun B _ ↦ by simp [hAX]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ B : Set W,
      (∑ A : Set W, if B ⊆ A ∧ A ⊆ X then (-1 : ℝ) ^ Set.ncard (A \ B) * b B else 0) =
      if B = X then b X else 0 := by
    intro B
    by_cases hBX : B ⊆ X
    · have hf : (∑ A : Set W,
          if B ⊆ A ∧ A ⊆ X then (-1 : ℝ) ^ Set.ncard (A \ B) * b B else 0) =
          (∑ A ∈ Finset.univ.filter (fun A : Set W ↦ B ⊆ A ∧ A ⊆ X),
            (-1 : ℝ) ^ Set.ncard (A \ B)) * b B := by
        rw [Finset.sum_mul, Finset.sum_filter]
      rw [hf, sum_interval_neg_one_pow_ncard_diff hBX]
      by_cases hEq : B = X
      · subst hEq; simp
      · simp [hEq]
    · have hne : B ≠ X := fun hEq ↦ hBX (hEq ▸ Set.Subset.rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨hBA, hAX⟩
      exact hBX (hBA.trans hAX)
  simp_rw [h2]
  simp

/-- **Boolean Möbius inversion (left inverse)**: on a finite type `W`, `mobiusMass` recovers the
underlying set-mass function `m` from `beliefOfMass m`. -/
@[simp, grind =]
theorem mobiusMass_beliefOfMass {W : Type*} [Finite W] (m : Set W → ℝ) :
    mobiusMass (beliefOfMass m) = m := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype (Set W)
  ext A
  rw [mobiusMass_def, tsum_fintype]
  have h1 : ∀ B : Set W, Set.indicator {B : Set W | B ⊆ A}
      (fun B ↦ (-1 : ℝ) ^ Set.ncard (A \ B) * beliefOfMass m B) B =
      ∑ C : Set W, (if C ⊆ B ∧ B ⊆ A then (-1 : ℝ) ^ Set.ncard (A \ B) * m C else 0) := by
    intro B
    by_cases hBA : B ⊆ A
    · rw [Set.indicator_of_mem hBA, beliefOfMass_def, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      by_cases hCB : C ⊆ B <;> simp [hCB, hBA]
    · rw [Set.indicator_of_notMem hBA]
      symm
      exact Finset.sum_eq_zero fun C _ ↦ by simp [hBA]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ C : Set W,
      (∑ B : Set W, if C ⊆ B ∧ B ⊆ A then (-1 : ℝ) ^ Set.ncard (A \ B) * m C else 0) =
      if C = A then m A else 0 := by
    intro C
    by_cases hCA : C ⊆ A
    · have hf : (∑ B : Set W,
          if C ⊆ B ∧ B ⊆ A then (-1 : ℝ) ^ Set.ncard (A \ B) * m C else 0) =
          (∑ B ∈ Finset.univ.filter (fun B : Set W ↦ C ⊆ B ∧ B ⊆ A),
            (-1 : ℝ) ^ Set.ncard (A \ B)) * m C := by
        rw [Finset.sum_mul, Finset.sum_filter]
      have hrev : ∑ B ∈ Finset.univ.filter (fun B : Set W ↦ C ⊆ B ∧ B ⊆ A),
          (-1 : ℝ) ^ Set.ncard (A \ B) =
          ∑ D ∈ Finset.univ.filter (fun D : Set W ↦ C ⊆ D ∧ D ⊆ A),
            (-1 : ℝ) ^ Set.ncard (D \ C) := by
        refine Finset.sum_bij (fun B _ ↦ C ∪ (A \ B)) ?_ ?_ ?_ ?_
        · intro B hB
          rcases (Finset.mem_filter.1 hB).2 with ⟨_, hBA⟩
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.subset_union_left,
            Set.union_subset hCA Set.sdiff_subset⟩
        · intro B₁ hB₁ B₂ hB₂ h12
          rcases (Finset.mem_filter.1 hB₁).2 with ⟨hCB₁, hB₁A⟩
          rcases (Finset.mem_filter.1 hB₂).2 with ⟨hCB₂, hB₂A⟩
          ext x
          by_cases hxC : x ∈ C
          · exact iff_of_true (hCB₁ hxC) (hCB₂ hxC)
          · by_cases hxA : x ∈ A
            · have hmem := Set.ext_iff.1 h12 x
              simp only [Set.mem_union, Set.mem_sdiff, hxC, hxA, false_or, true_and] at hmem
              exact not_iff_not.1 hmem
            · exact iff_of_false (fun h ↦ hxA (hB₁A h)) (fun h ↦ hxA (hB₂A h))
        · intro D hD
          rcases (Finset.mem_filter.1 hD).2 with ⟨hCD, hDA⟩
          refine ⟨C ∪ (A \ D), Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.subset_union_left,
            Set.union_subset hCA Set.sdiff_subset⟩, ?_⟩
          ext x
          by_cases hxC : x ∈ C
          · simp [hxC, hCD hxC]
          · by_cases hxA : x ∈ A
            · simp [hxC, hxA]
            · simp [hxC, hxA, show x ∉ D from fun h ↦ hxA (hDA h)]
        · intro B hB
          rcases (Finset.mem_filter.1 hB).2 with ⟨hCB, _⟩
          have hd : (C ∪ (A \ B)) \ C = A \ B := by
            ext x
            simp only [Set.mem_sdiff, Set.mem_union]
            exact ⟨by rintro ⟨hxC | hxAB, hnxC⟩; exacts [ absurd hxC hnxC, hxAB ],
              fun hxAB ↦ ⟨Or.inr hxAB, fun hxC ↦ hxAB.2 (hCB hxC)⟩⟩
          rw [hd]
      rw [hf, hrev, sum_interval_neg_one_pow_ncard_diff hCA]
      by_cases hEq : C = A
      · subst hEq; simp
      · simp [hEq]
    · have hne : C ≠ A := fun hEq ↦ hCA (hEq ▸ Set.Subset.rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun B _ ↦ ?_
      rw [ite_eq_right]
      rintro ⟨hCB, hBA⟩
      exact hCA (hCB.trans hBA)
  simp_rw [h2]
  simp

/-- If `b : Set W → ℝ` vanishes on all proper subsets of `E`, then `mobiusMass b E = b E`. -/
theorem mobiusMass_eq_of_forall_ssubset_eq_zero {W : Type*} {b : Set W → ℝ} {E : Set W}
    (hE : ∀ ⦃B : Set W⦄, B ⊂ E → b B = 0) : mobiusMass b E = b E := by
  rw [mobiusMass_def, tsum_eq_single E]
  · simp
  · intro B hBE
    by_cases hsub : B ⊆ E
    · rw [Set.indicator_of_mem hsub, hE (ssubset_of_subset_of_ne hsub hBE), mul_zero]
    · exact Set.indicator_of_notMem hsub _

namespace IsBeliefFunction

section FinitePowerSet

variable {W : Type*} [Finite W] {b : Set W → ℝ}

/-- For a belief function `b` on `Set W`, `mobiusMass b ∅ = 0`. -/
theorem mobiusMass_empty_eq_zero {W : Type*} {b : Set W → ℝ} (hb : IsBeliefFunction b) :
    mobiusMass b ∅ = 0 :=
  (mobiusMass_empty b).trans hb.map_bot

/-- **Shafer's nonnegativity theorem**: on a finite frame `W`, the Möbius inverse `mobiusMass b`
of any Dempster–Shafer belief function `b : Set W → ℝ` is pointwise nonnegative. -/
theorem mobiusMass_nonneg (hb : IsBeliefFunction b) (A : Set W) : 0 ≤ mobiusMass b A := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype (Set W)
  let s : Finset W := A.toFinset
  have hmob : mobiusMass b A =
      b A - ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * b (A \ (J : Set W)) := by
    rw [mobiusMass_def, tsum_fintype]
    have hpow : ∑ B : Set W, Set.indicator {B : Set W | B ⊆ A}
        (fun B ↦ (-1 : ℝ) ^ Set.ncard (A \ B) * b B) B =
        ∑ J ∈ s.powerset, (-1 : ℝ) ^ J.card * b (A \ (J : Set W)) := by
      rw [← Finset.sum_filter_of_ne fun B _ h ↦ h]
      have hflt : Finset.univ.filter (fun B : Set W ↦
          Set.indicator {B : Set W | B ⊆ A}
            (fun B ↦ (-1 : ℝ) ^ Set.ncard (A \ B) * b B) B ≠ 0) ⊆
          Finset.univ.filter (fun B : Set W ↦ B ⊆ A) := by
        intro B hB
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        exact (Finset.mem_filter.1 hB).2 (Set.indicator_of_notMem hnot _)
      rw [Finset.sum_subset hflt (fun B _ hB ↦ not_not.1 fun hne ↦
        hB (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))]
      refine Finset.sum_bij (fun B _ ↦ (A \ B).toFinset) ?_ ?_ ?_ ?_
      · intro B _
        exact Finset.mem_powerset.2 fun x hx ↦
          Set.mem_toFinset.2 (Set.mem_toFinset.1 hx).1
      · intro B₁ hB₁ B₂ hB₂ h12
        have h1 : B₁ ⊆ A := (Finset.mem_filter.1 hB₁).2
        have h2 : B₂ ⊆ A := (Finset.mem_filter.1 hB₂).2
        have hd : A \ B₁ = A \ B₂ := by simpa using congrArg (fun K : Finset W ↦ (K : Set W)) h12
        ext x
        by_cases hxA : x ∈ A
        · have hmem := Set.ext_iff.1 hd x
          simp only [Set.mem_sdiff, hxA, true_and] at hmem
          exact not_iff_not.1 hmem
        · exact iff_of_false (fun h ↦ hxA (h1 h)) (fun h ↦ hxA (h2 h))
      · intro J hJ
        have hJA : (J : Set W) ⊆ A := fun x hx ↦ Set.mem_toFinset.1 (Finset.mem_powerset.1 hJ hx)
        refine ⟨A \ (J : Set W), Finset.mem_filter.2 ⟨Finset.mem_univ _, Set.sdiff_subset⟩, ?_⟩
        ext x
        simp only [Set.mem_toFinset, Set.mem_sdiff, Finset.mem_coe]
        exact ⟨fun ⟨hxA, h⟩ ↦ not_not.1 fun hxJ ↦ h ⟨hxA, hxJ⟩,
          fun hxJ ↦ ⟨hJA hxJ, fun ⟨_, hnxJ⟩ ↦ hnxJ hxJ⟩⟩
      · intro B hB
        have hBA : B ⊆ A := (Finset.mem_filter.1 hB).2
        rw [Set.indicator_of_mem hBA]
        have hcard : Set.ncard (A \ B) = (A \ B).toFinset.card := by
          rw [← Set.ncard_coe_finset, Set.coe_toFinset]
        have hsdiff : A \ ((A \ B).toFinset : Set W) = B := by
          rw [Set.coe_toFinset]
          ext x
          by_cases hxA : x ∈ A
          · simp [hxA]
          · simp [hxA, show x ∉ B from fun h ↦ hxA (hBA h)]
        rw [hcard, hsdiff]
    rw [hpow, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s)]
    have hempty : (-1 : ℝ) ^ (∅ : Finset W).card * b (A \ ((∅ : Finset W) : Set W)) = b A := by
      simp
    have hrest : ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ J.card * b (A \ (J : Set W)) =
        -(∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * b (A \ (J : Set W))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun J _ ↦ by rw [pow_succ]; ring
    rw [hempty, hrest, sub_eq_add_neg]
  rw [hmob]
  rcases s.eq_empty_or_nonempty with hs0 | hsne
  · have hA0 : A = ∅ := by simpa [s] using hs0
    subst hA0
    have hb0 : b ∅ = 0 := hb.map_bot
    simp [s, hb0]
  · by_cases h1 : s.card ≤ 1
    · have hcard1 : s.card = 1 := le_antisymm h1 (Finset.card_pos.2 hsne)
      rcases Finset.card_eq_one.1 hcard1 with ⟨x₀, hx₀⟩
      have hAx₀ : A = {x₀} := by
        simpa [s] using congrArg (fun K : Finset W ↦ (K : Set W)) hx₀
      rw [hx₀, hAx₀, powerset_singleton_erase_empty, Finset.sum_singleton]
      have hb0 : b ∅ = 0 := hb.map_bot
      simp [hb0, hb.nonneg {x₀}]
    · have hlt : 1 < s.card := lt_of_not_ge h1
      let F : W → Set W := fun x ↦ A \ {x}
      have hsup : s.sup F = A := by
        refine Set.Subset.antisymm
          (Finset.sup_le fun x _ ↦ Set.sdiff_subset)
          (fun y hy ↦ ?_)
        have hys : y ∈ s := Set.mem_toFinset.2 hy
        have hpos : 0 < (s.erase y).card := by
          have hc := Finset.card_erase_of_mem hys
          omega
        rcases Finset.card_pos.1 hpos with ⟨x, hx⟩
        rcases Finset.mem_erase.1 hx with ⟨hxy, hxs⟩
        exact Finset.le_sup (f := F) hxs ⟨hy, by simpa using hxy.symm⟩
      have hinf : ∀ J ∈ s.powerset.erase ∅, J.inf F = A \ (J : Set W) := by
        intro J hJ
        have hJne : J.Nonempty := Finset.ne_empty_iff_nonempty.1 (Finset.mem_erase.1 hJ).1
        rcases hJne with ⟨x₀, hx₀⟩
        ext y
        have hmem_inf : y ∈ J.inf F ↔ ∀ x ∈ J, y ∈ F x := by
          rw [← Set.singleton_subset_iff, Finset.le_inf_iff]
          simp [F]
        rw [hmem_inf]
        simp only [F, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
        exact ⟨fun h ↦ ⟨(h x₀ hx₀).1, fun hyJ ↦ (h y hyJ).2 rfl⟩,
          fun ⟨hyA, hnyJ⟩ x hxJ ↦ ⟨hyA, fun hyx ↦ hnyJ (hyx ▸ hxJ)⟩⟩
      have hie := hb.inclusionExclusion_le hsne F
      rw [hsup] at hie
      have hcongr : ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * b (A \ (J : Set W)) =
          ∑ J ∈ s.powerset.erase ∅, (-1 : ℝ) ^ (J.card + 1) * b (J.inf F) :=
        Finset.sum_congr rfl fun J hJ ↦ by rw [hinf J hJ]
      linarith

/-- **Shafer's converse representation**: on a finite frame `W`, the Möbius inverse `mobiusMass b`
of any Dempster–Shafer belief function `b : Set W → ℝ` is a basic probability assignment. -/
theorem isBasicProbAssignment_mobiusMass (hb : IsBeliefFunction b) :
    IsBasicProbAssignment (mobiusMass b) := by
  refine ⟨hb.mobiusMass_empty_eq_zero, hb.mobiusMass_nonneg, ?_⟩
  rw [← beliefOfMass_univ (mobiusMass b), beliefOfMass_mobiusMass]
  exact hb.map_top

/-- For any collection `S` of subsets of a finite frame `W` each of whose proper subsets has zero
belief, the sum of `b` over `S` is at most `1`. In particular, the beliefs of all minimal
positive-belief subsets sum to at most `1`. -/
theorem tsum_indicator_le_one_of_forall_ssubset_eq_zero (hb : IsBeliefFunction b)
    {S : Set (Set W)} (hS : ∀ E ∈ S, ∀ ⦃B : Set W⦄, B ⊂ E → b B = 0) :
    ∑' E : Set W, Set.indicator S b E ≤ 1 := by
  cases nonempty_fintype (Set W)
  have h1 := hb.isBasicProbAssignment_mobiusMass.tsum_eq_one
  rw [tsum_fintype] at h1 ⊢
  rw [← h1]
  refine Finset.sum_le_sum fun E _ ↦ ?_
  by_cases hES : E ∈ S
  · rw [Set.indicator_of_mem hES, mobiusMass_eq_of_forall_ssubset_eq_zero (hS E hES)]
  · rw [Set.indicator_of_notMem hES]
    exact hb.mobiusMass_nonneg E

/-- Finite-set version of `tsum_indicator_le_one_of_forall_ssubset_eq_zero`: if every proper
subset of each `E ∈ s` has zero belief, then `∑ E ∈ s, b E ≤ 1`. -/
theorem sum_le_one_of_forall_ssubset_eq_zero (hb : IsBeliefFunction b) {s : Finset (Set W)}
    (hs : ∀ E ∈ s, ∀ ⦃B : Set W⦄, B ⊂ E → b B = 0) : ∑ E ∈ s, b E ≤ 1 := by
  classical
  cases nonempty_fintype (Set W)
  have h := hb.tsum_indicator_le_one_of_forall_ssubset_eq_zero (S := (s : Set (Set W)))
    fun E hE ↦ hs E (Finset.mem_coe.1 hE)
  rw [tsum_fintype] at h
  have hsum : ∑ E : Set W, Set.indicator (s : Set (Set W)) b E = ∑ E ∈ s, b E := by
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · exact Finset.sum_congr rfl fun E hE ↦ Set.indicator_of_mem (Finset.mem_coe.2 hE) b
    · intro E _ hEs
      exact Set.indicator_of_notMem (by simpa using hEs) b
  rwa [hsum] at h

/-- On a finite frame `W`, the intersection `⋂₀ S` of any collection `S` of belief-`1` subsets
also has belief `1`. -/
theorem sInter_eq_one (hb : IsBeliefFunction b) {S : Set (Set W)}
    (hS : ∀ X ∈ S, b X = 1) : b (⋂₀ S) = 1 := by
  classical
  cases nonempty_fintype (Set W)
  have h := hb.finsetInf_eq_one (s := S.toFinset) (A := id) fun X hX ↦
    hS X (Set.mem_toFinset.1 hX)
  have hinf : S.toFinset.inf id = ⋂₀ S := by
    ext x
    rw [← Set.singleton_subset_iff, Finset.le_inf_iff]
    simp
  rwa [hinf] at h

/-- **Core of a belief function**: on a finite frame `W`, the intersection `⋂₀ {X | b X = 1}` of
all belief-`1` subsets equals the union `⋃₀ {A | 0 < mobiusMass b A}` of all focal elements. -/
theorem sInter_eq_one_eq_sUnion_mobiusMass_pos (hb : IsBeliefFunction b) :
    ⋂₀ {X : Set W | b X = 1} = ⋃₀ {A : Set W | 0 < mobiusMass b A} := by
  classical
  cases nonempty_fintype (Set W)
  let C : Set W := ⋃₀ {A : Set W | 0 < mobiusMass b A}
  have hiff : ∀ X : Set W, b X = 1 ↔ C ⊆ X := by
    intro X
    have hm := hb.isBasicProbAssignment_mobiusMass
    have hbX : b X = ∑ B : Set W, Set.indicator {B : Set W | B ⊆ X} (mobiusMass b) B := by
      conv_lhs => rw [← beliefOfMass_mobiusMass b]
      rw [beliefOfMass_def, tsum_fintype]
    have h1 : (1 : ℝ) = ∑ B : Set W, mobiusMass b B := by
      have htot := hm.tsum_eq_one
      rw [tsum_fintype] at htot
      exact htot.symm
    have hle : ∀ B : Set W,
        Set.indicator {B : Set W | B ⊆ X} (mobiusMass b) B ≤ mobiusMass b B := by
      intro B
      by_cases hBX : B ⊆ X
      · rw [Set.indicator_of_mem hBX]
      · rw [Set.indicator_of_notMem hBX]; exact hm.nonneg B
    rw [hbX, h1, Finset.sum_eq_sum_iff_of_le fun B _ ↦ hle B]
    simp only [Finset.mem_univ, forall_true_left, C, Set.sUnion_subset_iff, Set.mem_ofPred_eq]
    refine ⟨fun hall B hpos ↦ ?_, fun hsub B ↦ ?_⟩
    · by_contra hnot
      have h0 := hall B
      rw [Set.indicator_of_notMem hnot] at h0
      linarith
    · by_cases hBX : B ⊆ X
      · exact Set.indicator_of_mem hBX _
      · rw [Set.indicator_of_notMem hBX]
        exact (le_antisymm (le_of_not_gt fun hpos ↦ hBX (hsub B hpos)) (hm.nonneg B)).symm
  have hbC : b C = 1 := (hiff C).2 Set.Subset.rfl
  exact Set.Subset.antisymm (Set.sInter_subset_of_mem hbC)
    (Set.subset_sInter fun X hX ↦ (hiff X).1 hX)

/-- **Singleton characterization of additive (Bayesian) belief functions**: on a finite frame `W`,
a belief function `b : Set W → ℝ` is finitely additive if and only if `∑' x : W, b {x} = 1`. -/
theorem isFinitelyAdditive_iff_tsum_singleton_eq_one (hb : IsBeliefFunction b) :
    IsFinitelyAdditive b ↔ (∑' x : W, b {x}) = 1 := by
  classical
  cases nonempty_fintype W
  cases nonempty_fintype (Set W)
  refine ⟨fun hadd ↦ ?_, fun hsum ↦ ?_⟩
  · rw [tsum_fintype]
    have hdisj : (((Finset.univ : Finset W) : Set W)).PairwiseDisjoint
        (fun x : W ↦ ({x} : Set W)) :=
      fun x _ y _ hxy ↦ Set.disjoint_singleton.2 hxy
    have hsup : (Finset.univ : Finset W).sup (fun x : W ↦ ({x} : Set W)) = Set.univ := by
      ext x
      rw [← Set.singleton_subset_iff]
      change ({x} : Set W) ≤ (Finset.univ : Finset W).sup (fun y : W ↦ ({y} : Set W)) ↔
        x ∈ Set.univ
      simp only [Set.mem_univ, iff_true]
      exact Finset.le_sup (f := fun y : W ↦ ({y} : Set W)) (Finset.mem_univ x)
    rw [← hadd.sup_eq_sum_of_pairwiseDisjoint hdisj, hsup]
    exact hb.map_top
  · have hm := hb.isBasicProbAssignment_mobiusMass
    have hsing : ∀ x : W, mobiusMass b {x} = b {x} := fun x ↦
      mobiusMass_eq_of_forall_ssubset_eq_zero fun B hBx ↦ by
        have hB0 : B = ∅ := Set.subset_singleton_iff_eq.1 hBx.subset |>.resolve_right hBx.ne
        subst hB0
        exact hb.map_bot
    let S : Set (Set W) := Set.range fun x : W ↦ ({x} : Set W)
    have hSsum : ∑ A : Set W, Set.indicator S (mobiusMass b) A = 1 := by
      have hinj : Function.Injective (fun x : W ↦ ({x} : Set W)) := fun _ _ h ↦
        Set.singleton_eq_singleton_iff.1 h
      have himg : Finset.univ.image (fun x : W ↦ ({x} : Set W)) =
          Finset.univ.filter (fun A : Set W ↦ A ∈ S) := by
        ext A; simp [S]
      rw [← Finset.sum_filter_of_ne fun A _ h ↦ h]
      have hsub : Finset.univ.filter (fun A : Set W ↦ Set.indicator S (mobiusMass b) A ≠ 0) ⊆
          Finset.univ.filter (fun A : Set W ↦ A ∈ S) := by
        intro A hA
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        exact (Finset.mem_filter.1 hA).2 (Set.indicator_of_notMem hnot _)
      rw [Finset.sum_subset hsub (fun A _ hA ↦ not_not.1 fun hne ↦
        hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)), ← himg,
        Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
      have hcongr : ∑ x : W, Set.indicator S (mobiusMass b) {x} = ∑ x : W, b {x} :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Set.indicator_of_mem (Set.mem_range_self x) (mobiusMass b), hsing x]
      rw [tsum_fintype] at hsum
      rw [hcongr, hsum]
    have h1 : ∑ A : Set W, mobiusMass b A = 1 := by
      have htot := hm.tsum_eq_one
      rwa [tsum_fintype] at htot
    have hle : ∀ A : Set W, Set.indicator S (mobiusMass b) A ≤ mobiusMass b A := fun A ↦ by
      by_cases hAS : A ∈ S
      · rw [Set.indicator_of_mem hAS]
      · rw [Set.indicator_of_notMem hAS]; exact hm.nonneg A
    have heq := (Finset.sum_eq_sum_iff_of_le fun A _ ↦ hle A).1 (hSsum.trans h1.symm)
    rw [hb.isFinitelyAdditive_iff_forall_add_compl_eq_one]
    intro X
    have heval : ∀ Y : Set W, b Y = ∑ A : Set W,
        Set.indicator {A : Set W | A ⊆ Y} (Set.indicator S (mobiusMass b)) A := by
      intro Y
      conv_lhs => rw [← beliefOfMass_mobiusMass b]
      rw [beliefOfMass_def, tsum_fintype]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      by_cases hAY : A ⊆ Y
      · rw [Set.indicator_of_mem hAY, Set.indicator_of_mem hAY, heq A (Finset.mem_univ A)]
      · rw [Set.indicator_of_notMem hAY, Set.indicator_of_notMem hAY]
    rw [heval X, heval Xᶜ, ← Finset.sum_add_distrib, ← hSsum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hAS : A ∈ S
    · rcases hAS with ⟨x, rfl⟩
      by_cases hxX : x ∈ X
      · have h1X : ({x} : Set W) ⊆ X := Set.singleton_subset_iff.2 hxX
        have h2X : ¬ ({x} : Set W) ⊆ Xᶜ := fun h ↦ h rfl hxX
        rw [Set.indicator_of_notMem (s := {A | A ⊆ Xᶜ}) h2X, Set.indicator_of_mem h1X, add_zero]
      · have h1X : ¬ ({x} : Set W) ⊆ X := fun h ↦ hxX (h rfl)
        have h2X : ({x} : Set W) ⊆ Xᶜ := Set.singleton_subset_iff.2 hxX
        rw [Set.indicator_of_notMem (s := {A | A ⊆ X}) h1X, Set.indicator_of_mem h2X, zero_add]
    · have hz : S.indicator (mobiusMass b) A = 0 := Set.indicator_of_notMem hAS _
      by_cases hAX : A ⊆ X <;> by_cases hAXc : A ⊆ Xᶜ <;>
        simp [Set.indicator_of_mem, Set.indicator_of_notMem, hAX, hAXc, hz]

end FinitePowerSet

end IsBeliefFunction

/-- **Shafer's representation theorem**: on a finite frame `W`, a set function `b : Set W → ℝ` is
a Dempster–Shafer belief function if and only if it is `beliefOfMass m` for some basic probability
assignment `m : Set W → ℝ`. -/
theorem isBeliefFunction_iff_exists_isBasicProbAssignment {W : Type*} [Finite W]
    {b : Set W → ℝ} :
    IsBeliefFunction b ↔ ∃ m : Set W → ℝ, IsBasicProbAssignment m ∧ beliefOfMass m = b :=
  ⟨fun hb ↦ ⟨mobiusMass b, hb.isBasicProbAssignment_mobiusMass, beliefOfMass_mobiusMass b⟩,
    by rintro ⟨m, hm, rfl⟩; exact hm.isBeliefFunction_beliefOfMass⟩


end MeasureTheory
