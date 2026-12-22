module

public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import PaperLib.Combinatorics.InfiniteMatroid.Wave

import Mathlib.Combinatorics.Colex
import Mathlib.Tactic.TautoSet

/-!
# The Cantor–Bernstein Common-Base Theorem for Infinite Matroids

This module establishes the Cantor–Bernstein common-base theorem of Erde, Gollin, Joó, Knappe, and
Pitz for pairs of finitary or cofinitary matroids on arbitrary (possibly uncountable) ground sets,
together with its Aharoni wave common-base consequences and sharpness witnesses:

1. **Countable Cantor–Bernstein common-base theorem**: when `M₀` and `M₁` are finitary matroids on
   a countable common ground set, an `M₁`-independent base `B₀` of `M₀` and an `M₀`-independent
   base `B₁'` of `M₁` determine an iterative fundamental-circuit base-exchange sequence `(I_n)`
   choosing the minimum-index unspanned element of `B₁'` in `M₁` and evicting the maximum-index
   element outside `B₁'` from its `M₀`-fundamental circuit. Well-foundedness of the colexicographic
   order on `Finset ℕ` and stabilization of `M₁`-fundamental circuits ensure that the limit set
   `(⋃ n, I_n ∩ B₁') ∪ (⋂ n, I_n \ B₁')` is a common base of `M₀` and `M₁`. Duality handles two
   cofinitary matroids, and a direct-sum against fiber-partition construction on `Bool × α`
   handles the mixed finitary–cofinitary cases.
2. **Transfinite reduction to arbitrary ground sets**: combining countable fundamental-circuit and
   fundamental-cocircuit closure with Zorn's lemma over compatible partial common bases extends the
   theorem to arbitrary ground sets in both base-inclusion form
   (`Matroid.exists_common_isBase_of_subset_isBase`) and independent-base form
   (`Matroid.exists_common_isBase_of_finitary_or_cofinitary` and the four typeclass
   specializations).
3. **Common bases on waves**: under Aharoni's wave condition `M.HasWaveCondition N`, whenever each
   of `M` and `N` is finitary or cofinitary and `W` is an `(M, N)`-wave (in particular for
   `W = M.maxWave N`), the minors `M ↾ W` and `N.contractTo W` share a common base.
4. **Non-vacuity and sharpness witnesses**: we construct distinct finitary matroids on `[Nontrivial
   α]` sharing a common base, a negative witness on `[Nontrivial α]` showing that one-sided base
   independence does not yield a common base, and an infinite transversal-matroid pair on `ℕ × ℕ`
   exhibiting strict inclusions `B₀ ⊂ B₁` and `B₁' ⊂ B₀'` with an explicit common base.

## Main declarations

- `Matroid.instCofinitaryContractTo`: contraction `M.contractTo X` preserves `Matroid.Cofinitary`.
- `Matroid.exists_common_isBase_of_subset_isBase`,
  `Matroid.exists_common_isBase_of_finitary_or_cofinitary`: the Cantor–Bernstein common-base
  theorem for pairs of finitary or cofinitary matroids on arbitrary ground sets.
- `Matroid.exists_common_isBase_of_finitary`, `Matroid.exists_common_isBase_of_cofinitary`,
  `Matroid.exists_common_isBase_of_finitary_cofinitary`,
  `Matroid.exists_common_isBase_of_cofinitary_finitary`: typeclass specializations for all four
  combinations of `Finitary` and `Cofinitary`.
- `Matroid.HasWaveCondition.exists_common_isBase_of_isWave`,
  `Matroid.HasWaveCondition.exists_common_isBase_of_isWave_of_finitary`,
  `Matroid.HasWaveCondition.exists_common_isBase_of_isWave_of_cofinitary`,
  `Matroid.HasWaveCondition.exists_common_isBase_maxWave`,
  `Matroid.HasWaveCondition.exists_common_isBase_maxWave_of_finitary`,
  `Matroid.HasWaveCondition.exists_common_isBase_maxWave_of_cofinitary`: common bases of `M ↾ W`
  and `N.contractTo W` under `M.HasWaveCondition N`.
- `Matroid.exists_common_isBase_ne_of_finitary`,
  `Matroid.exists_isBase_indep_not_exists_common_isBase`,
  `Matroid.exists_ssubset_isBase_common_isBase`: positive non-vacuity, one-sided failure, and
  strict-inclusion sharpness witnesses.

## References

* Attila Joó, *Proof of Nash-Williams' Intersection Conjecture for countable matroids*,
  arXiv:1912.13253 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function

namespace Matroid

/-- `M.contractTo X` is cofinitary whenever `M` is cofinitary. -/
instance instCofinitaryContractTo {α : Type*} {M : Matroid α} [M.Cofinitary] (X : Set α) :
    (M.contractTo X).Cofinitary := by
  rw [contractTo_def]
  infer_instance

/-! ### 1. Countable Two-Finitary Exchange Construction -/

section ExchangeSequence

private lemma exists_eventually_const_of_antitone {w : ℕ → ℕ} (hw : ∀ n, w (n + 1) ≤ w n) :
    ∃ N, ∀ n ≥ N, w (n + 1) = w n := by
  classical
  have hex : ∃ k, ∃ n, w n = k := ⟨w 0, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have hanti : Antitone w := antitone_nat_of_succ_le hw
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hw n
  have h2 : w n ≤ Nat.find hex := hN ▸ hanti hn
  have h3 : Nat.find hex ≤ w (n + 1) := Nat.find_min' hex ⟨n + 1, rfl⟩
  omega

private lemma geomSum_two_pow_lt_of_mem_sdiff_subset {F₁ F₂ G : Finset ℕ} {m : ℕ}
    (hm₁ : m ∈ F₁) (hm₂ : m ∉ F₂) (hsub : F₂ ⊆ F₁ ∪ G) (hG : ∀ g ∈ G, g < m) :
    ∑ i ∈ F₂, 2 ^ i < ∑ i ∈ F₁, 2 ^ i := by
  rw [Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex (by decide : 2 ≤ 2),
    Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
  exact ⟨m, hm₁, hm₂, fun b hb₂ hb₁ ↦ (Finset.mem_union.1 (hsub hb₂)).elim
    (fun h ↦ False.elim (hb₁ h)) (hG b)⟩

variable {α : Type*}

private def cbActive (M₁ : Matroid α) (B₁' I : Set α) : Prop :=
  (B₁' \ M₁.closure I).Nonempty

private lemma exists_min_phi_on_nonempty {S : Set α} (φ : α → ℕ) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ b ∈ S, φ x ≤ φ b := by
  classical
  have hex : ∃ k, ∃ x ∈ S, φ x = k := let ⟨x, hx⟩ := hne; ⟨φ x, x, hx, rfl⟩
  obtain ⟨x, hxS, hxeq⟩ := Nat.find_spec hex
  exact ⟨x, hxS, fun b hb ↦ hxeq ▸ Nat.find_min' hex ⟨b, hb, rfl⟩⟩

private noncomputable def cbIn (M₁ : Matroid α) (B₁' : Set α) (φ : α → ℕ) (I : Set α)
    (hact : cbActive M₁ B₁' I) : α :=
  Classical.choose (exists_min_phi_on_nonempty φ hact)

private lemma cbIn_mem {M₁ : Matroid α} {B₁' : Set α} (φ : α → ℕ) {I : Set α}
    (hact : cbActive M₁ B₁' I) : cbIn M₁ B₁' φ I hact ∈ B₁' \ M₁.closure I :=
  (Classical.choose_spec (exists_min_phi_on_nonempty φ hact)).1

private lemma cbIn_le {M₁ : Matroid α} {B₁' : Set α} (φ : α → ℕ) {I : Set α}
    (hact : cbActive M₁ B₁' I) {b : α} (hb : b ∈ B₁' \ M₁.closure I) :
    φ (cbIn M₁ B₁' φ I hact) ≤ φ b :=
  (Classical.choose_spec (exists_min_phi_on_nonempty φ hact)).2 b hb

private def cbCands (M₀ : Matroid α) (B₁' : Set α) (x₀ : α) (I : Set α) : Set α :=
  (M₀.fundCircuit x₀ I \ {x₀}) \ B₁'

private lemma cbCands_finite_nonempty {M₀ : Matroid α} [M₀.Finitary] {B₁' I : Set α} {x₀ : α}
    (hI₀ : M₀.IsBase I) (hB₁' : M₀.Indep B₁') (hx₀B : x₀ ∈ B₁') (hx₀I : x₀ ∉ I) :
    (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty := by
  have hC : M₀.IsCircuit (M₀.fundCircuit x₀ I) :=
    hI₀.fundCircuit_isCircuit (hB₁'.subset_ground hx₀B) hx₀I
  refine ⟨hC.finite.sdiff.sdiff, ne_empty_iff_nonempty.1 fun hemp ↦ hC.not_indep (hB₁'.subset ?_)⟩
  intro z hz
  by_cases hzx : z = x₀
  · exact hzx ▸ hx₀B
  · by_contra hzB
    have hzmem : z ∈ cbCands M₀ B₁' x₀ I := ⟨⟨hz, hzx⟩, hzB⟩
    rw [hemp] at hzmem; exact hzmem

private lemma exists_max_phi_on_finite {S : Set α} (φ : α → ℕ) (hfin : S.Finite)
    (hne : S.Nonempty) : ∃ x ∈ S, ∀ z ∈ S, φ z ≤ φ x := by
  classical
  let SF : Finset α := hfin.toFinset
  have hSF : (SF.image φ).Nonempty := (hfin.toFinset_nonempty.2 hne).image φ
  obtain ⟨x, hxSF, hxeq⟩ := Finset.mem_image.1 (Finset.max'_mem (SF.image φ) hSF)
  refine ⟨x, hfin.mem_toFinset.1 hxSF, fun z hz ↦ hxeq ▸ ?_⟩
  exact Finset.le_max' (SF.image φ) (φ z) (Finset.mem_image_of_mem φ (hfin.mem_toFinset.2 hz))

private noncomputable def cbOut (M₀ : Matroid α) (B₁' : Set α) (φ : α → ℕ) (x₀ : α) (I : Set α)
    (hA : (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty) : α :=
  Classical.choose (exists_max_phi_on_finite φ hA.1 hA.2)

private lemma cbOut_mem {M₀ : Matroid α} {B₁' : Set α} {φ : α → ℕ} {x₀ : α} {I : Set α}
    (hA : (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty) :
    cbOut M₀ B₁' φ x₀ I hA ∈ cbCands M₀ B₁' x₀ I :=
  (Classical.choose_spec (exists_max_phi_on_finite φ hA.1 hA.2)).1

private lemma cbOut_ge {M₀ : Matroid α} {B₁' : Set α} {φ : α → ℕ} {x₀ : α} {I : Set α}
    (hA : (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty)
    {z : α} (hz : z ∈ cbCands M₀ B₁' x₀ I) :
    φ z ≤ φ (cbOut M₀ B₁' φ x₀ I hA) :=
  (Classical.choose_spec (exists_max_phi_on_finite φ hA.1 hA.2)).2 z hz

private noncomputable def cbStep (M₀ M₁ : Matroid α) (B₁' : Set α) (φ : α → ℕ)
    (I : Set α) : Set α := by
  classical
  exact if hact : cbActive M₁ B₁' I then
    let x₀ := cbIn M₁ B₁' φ I hact
    if hA : (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty then
      insert x₀ I \ {cbOut M₀ B₁' φ x₀ I hA}
    else I
  else I

private lemma cbStep_of_not_active {M₀ M₁ : Matroid α} {B₁' : Set α} {φ : α → ℕ} {I : Set α}
    (h : ¬ cbActive M₁ B₁' I) : cbStep M₀ M₁ B₁' φ I = I := by
  simp [cbStep, h]

private lemma cbStep_active_spec {M₀ M₁ : Matroid α} [M₀.Finitary] {B₁' : Set α} {φ : α → ℕ}
    {I : Set α} (hE : M₀.E = M₁.E) (hI₀ : M₀.IsBase I) (hI₁ : M₁.Indep I) (hB₁' : M₀.Indep B₁')
    (hact : cbActive M₁ B₁' I) :
    let x₀ := cbIn M₁ B₁' φ I hact
    ∃ hA : (cbCands M₀ B₁' x₀ I).Finite ∧ (cbCands M₀ B₁' x₀ I).Nonempty,
      cbStep M₀ M₁ B₁' φ I = insert x₀ I \ {cbOut M₀ B₁' φ x₀ I hA} ∧
      x₀ ∉ I ∧ M₁.Indep (insert x₀ I) ∧
      M₀.IsBase (cbStep M₀ M₁ B₁' φ I) ∧ M₁.Indep (cbStep M₀ M₁ B₁' φ I) := by
  intro x₀
  have hx₀ : x₀ ∈ B₁' \ M₁.closure I := cbIn_mem φ hact
  have hx₀I : x₀ ∉ I := fun hm ↦ hx₀.2 (M₁.subset_closure I hI₁.subset_ground hm)
  have hA := cbCands_finite_nonempty hI₀ hB₁' hx₀.1 hx₀I
  have hstep : cbStep M₀ M₁ B₁' φ I = insert x₀ I \ {cbOut M₀ B₁' φ x₀ I hA} := by
    simp [cbStep, hact, x₀, hA]
  have hins₁ : M₁.Indep (insert x₀ I) :=
    hI₁.insert_indep_iff.2 (.inl ⟨hE ▸ hB₁'.subset_ground hx₀.1, hx₀.2⟩)
  set x₁ := cbOut M₀ B₁' φ x₀ I hA
  have hx₁ : x₁ ∈ cbCands M₀ B₁' x₀ I := cbOut_mem hA
  have hx₁I : x₁ ∈ I := (M₀.fundCircuit_subset_insert x₀ I hx₁.1.1).resolve_left hx₁.1.2
  have hind₀ : M₀.Indep (insert x₀ I \ {x₁}) :=
    (hI₀.indep.mem_fundCircuit_iff
      (by rw [hI₀.closure_eq]; exact hB₁'.subset_ground hx₀.1) hx₀I).1 hx₁.1.1
  refine ⟨hA, hstep, hx₀I, hins₁, ?_, ?_⟩
  · rw [hstep]; exact hI₀.exchange_isBase_of_indep' hx₁I hx₀I hind₀
  · rw [hstep]; exact hins₁.sdiff {x₁}

private noncomputable def cbSeq (M₀ M₁ : Matroid α) (B₀ B₁' : Set α) (φ : α → ℕ) :
    ℕ → Set α
  | 0 => B₀
  | n + 1 => cbStep M₀ M₁ B₁' φ (cbSeq M₀ M₁ B₀ B₁' φ n)

private lemma cbSeq_invariants {M₀ M₁ : Matroid α} [M₀.Finitary] {B₀ B₁' : Set α} {φ : α → ℕ}
    (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀) (hB₁'_ind : M₀.Indep B₁') :
    ∀ n, M₀.IsBase (cbSeq M₀ M₁ B₀ B₁' φ n) ∧ M₁.Indep (cbSeq M₀ M₁ B₀ B₁' φ n) := by
  intro n
  induction n with
  | zero => exact ⟨hB₀, hB₀_ind⟩
  | succ n ih =>
    by_cases hact : cbActive M₁ B₁' (cbSeq M₀ M₁ B₀ B₁' φ n)
    · obtain ⟨_, _, _, _, hb, hi⟩ := cbStep_active_spec hE ih.1 ih.2 hB₁'_ind hact
      exact ⟨hb, hi⟩
    · rw [cbSeq, cbStep_of_not_active hact]; exact ih

private lemma cbSeq_mono_inter {M₀ M₁ : Matroid α} [M₀.Finitary] {B₀ B₁' : Set α} {φ : α → ℕ}
    (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀) (hB₁'_ind : M₀.Indep B₁') :
    Monotone (fun n ↦ cbSeq M₀ M₁ B₀ B₁' φ n ∩ B₁') := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have ih := cbSeq_invariants (φ := φ) hE hB₀ hB₀_ind hB₁'_ind n
  by_cases hact : cbActive M₁ B₁' (cbSeq M₀ M₁ B₀ B₁' φ n)
  · obtain ⟨hA, hstep, _, _, _, _⟩ := cbStep_active_spec hE ih.1 ih.2 hB₁'_ind hact
    intro z hz; rw [cbSeq, hstep]
    exact ⟨⟨Or.inr hz.1, fun hzx ↦ (cbOut_mem hA).2 (hzx ▸ hz.2)⟩, hz.2⟩
  · rw [cbSeq, cbStep_of_not_active hact]

private lemma cbSeq_anti_sdiff {M₀ M₁ : Matroid α} [M₀.Finitary] {B₀ B₁' : Set α} {φ : α → ℕ}
    (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀) (hB₁'_ind : M₀.Indep B₁') :
    Antitone (fun n ↦ cbSeq M₀ M₁ B₀ B₁' φ n \ B₁') := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have ih := cbSeq_invariants (φ := φ) hE hB₀ hB₀_ind hB₁'_ind n
  by_cases hact : cbActive M₁ B₁' (cbSeq M₀ M₁ B₀ B₁' φ n)
  · obtain ⟨_, hstep, _, _, _, _⟩ := cbStep_active_spec hE ih.1 ih.2 hB₁'_ind hact
    intro z hz; rw [cbSeq, hstep] at hz
    exact ⟨hz.1.1.resolve_left fun hzx ↦ hz.2 (hzx ▸ (cbIn_mem φ hact).1), hz.2⟩
  · rw [cbSeq, cbStep_of_not_active hact]

private def cbLim (I : ℕ → Set α) (B₁' : Set α) : Set α :=
  (⋃ n, I n ∩ B₁') ∪ (⋂ n, I n \ B₁')

private lemma subset_cbLim_of_eventually_subset {I : ℕ → Set α} {B₁' S : Set α} {N : ℕ}
    (hanti : Antitone (fun n ↦ I n \ B₁')) (hS : ∀ n ≥ N, S ⊆ I n) :
    S ⊆ cbLim I B₁' := by
  intro x hx
  by_cases hxB : x ∈ B₁'
  · exact Or.inl (mem_iUnion.2 ⟨N, hS N le_rfl hx, hxB⟩)
  · refine Or.inr (mem_iInter.2 fun n ↦ ?_)
    rcases le_or_gt N n with hNn | hnN
    · exact ⟨hS n hNn hx, hxB⟩
    · exact hanti hnN.le ⟨hS N le_rfl hx, hxB⟩

private lemma exists_superset_of_finite_subset_cbLim {I : ℕ → Set α} {B₁' F : Set α}
    (hmono : Monotone (fun n ↦ I n ∩ B₁')) (hF : F ⊆ cbLim I B₁') (hfin : F.Finite) :
    ∃ N, F ⊆ I N := by
  have hF₁_cov : ∀ G ⊆ F ∩ B₁', G.Finite → ∃ N, G ⊆ I N ∩ B₁' := by
    intro G hG hGfin
    refine Finite.induction_on_subset G hGfin ⟨0, empty_subset _⟩
      fun {x H} hxG _ _ ⟨N₁, hN₁⟩ ↦ ?_
    have hxU : x ∈ ⋃ n, I n ∩ B₁' :=
      (hF (hG hxG).1).resolve_right fun hI ↦ (mem_iInter.1 hI 0).2 (hG hxG).2
    obtain ⟨N₂, hN₂⟩ := mem_iUnion.1 hxU
    exact ⟨max N₁ N₂, insert_subset (hmono (le_max_right N₁ N₂) hN₂)
      (hN₁.trans (hmono (le_max_left N₁ N₂)))⟩
  obtain ⟨N, hN⟩ := hF₁_cov (F ∩ B₁') Subset.rfl (hfin.inter_of_left B₁')
  refine ⟨N, fun x hx ↦ ?_⟩
  by_cases hxB : x ∈ B₁'
  · exact (hN ⟨hx, hxB⟩).1
  · exact (mem_iInter.1 ((hF hx).resolve_left fun hU ↦
      let ⟨_, _, hB⟩ := mem_iUnion.1 hU; hxB hB) N).1

private lemma cbLim_indep {M₀ M₁ : Matroid α} [M₀.Finitary] [M₁.Finitary] {B₀ B₁' : Set α}
    {φ : α → ℕ} (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀)
    (hB₁'_ind : M₀.Indep B₁') :
    M₀.Indep (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁') ∧
      M₁.Indep (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁') := by
  have hinv := cbSeq_invariants (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  have hmono := cbSeq_mono_inter (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  refine ⟨indep_of_forall_finite_subset_indep _ fun F hF hfin ↦ ?_,
    indep_of_forall_finite_subset_indep _ fun F hF hfin ↦ ?_⟩
  · obtain ⟨N, hFN⟩ := exists_superset_of_finite_subset_cbLim hmono hF hfin
    exact (hinv N).1.indep.subset hFN
  · obtain ⟨N, hFN⟩ := exists_superset_of_finite_subset_cbLim hmono hF hfin
    exact (hinv N).2.subset hFN

end ExchangeSequence

section LeftSpanning

variable {α : Type*}

private noncomputable def cbSpanSet (M₀ : Matroid α) (u : α) (I : Set α) : Set α := by
  classical
  exact if u ∈ I then {u} else M₀.fundCircuit u I \ {u}

private lemma cbSpanSet_step {M₀ : Matroid α} {B₁' I : Set α} {u x₀ x₁ : α}
    (huE : u ∈ M₀.E) (hI : M₀.IsBase I) (hI' : M₀.IsBase (insert x₀ I \ {x₁}))
    (hx₀E : x₀ ∈ M₀.E) (hx₀B : x₀ ∈ B₁') (hx₀I : x₀ ∉ I)
    (hx₁ : x₁ ∈ cbCands M₀ B₁' x₀ I) (hu_ne_x₀ : u ≠ x₀) :
    cbSpanSet M₀ u (insert x₀ I \ {x₁}) = cbSpanSet M₀ u I ∨
      (x₁ ∈ cbSpanSet M₀ u I \ B₁' ∧
        cbSpanSet M₀ u (insert x₀ I \ {x₁}) \ B₁' ⊆
          ((cbSpanSet M₀ u I \ B₁') \ {x₁}) ∪ (cbCands M₀ B₁' x₀ I \ {x₁})) := by
  set I' := insert x₀ I \ {x₁}
  by_cases hx₁S : x₁ ∈ cbSpanSet M₀ u I
  · refine Or.inr ⟨⟨hx₁S, hx₁.2⟩, ?_⟩
    have hC₀ : M₀.IsCircuit (M₀.fundCircuit x₀ I) := hI.fundCircuit_isCircuit hx₀E hx₀I
    by_cases huI : u ∈ I
    · have hSu : cbSpanSet M₀ u I = {u} := by simp [cbSpanSet, huI]
      have hux₁ : u = x₁ := (mem_singleton_iff.1 (hSu ▸ hx₁S)).symm
      have huI' : u ∉ I' := by simp [I', hux₁]
      have hC₀_sub : M₀.fundCircuit x₀ I ⊆ insert u I' := fun z hz ↦ by
        by_cases hzx : z = x₁
        · exact Or.inl (hux₁.trans hzx.symm).symm
        · exact Or.inr ⟨M₀.fundCircuit_subset_insert x₀ I hz, hzx⟩
      have hC₀_eq := hC₀.eq_fundCircuit_of_subset hI'.indep hC₀_sub
      have hSu' : cbSpanSet M₀ u I' = M₀.fundCircuit x₀ I \ {x₁} := by
        simp only [cbSpanSet, huI', ↓reduceIte, ← hC₀_eq]; rw [hux₁]
      intro z hz; rw [hSu'] at hz
      exact Or.inr ⟨⟨⟨hz.1.1, fun h ↦ hz.2 (h ▸ hx₀B)⟩, hz.2⟩, hz.1.2⟩
    · have huI' : u ∉ I' := fun h ↦ h.1.elim hu_ne_x₀ huI
      have hSu : cbSpanSet M₀ u I = M₀.fundCircuit u I \ {u} := by simp [cbSpanSet, huI]
      have hCu : M₀.IsCircuit (M₀.fundCircuit u I) := hI.fundCircuit_isCircuit huE huI
      have huC₀ : u ∉ M₀.fundCircuit x₀ I := fun h ↦
        (M₀.fundCircuit_subset_insert x₀ I h).elim hu_ne_x₀ huI
      obtain ⟨C', hC'sub, hC', _⟩ := hCu.strong_elimination hC₀ (hSu ▸ hx₁S).1 hx₁.1.1
        (M₀.mem_fundCircuit u I) huC₀
      have hC'_ins : C' ⊆ insert u I' := fun z hz ↦ by
        obtain ⟨hzCu | hzC₀, hzx₁⟩ := hC'sub hz
        · exact (M₀.fundCircuit_subset_insert u I hzCu).elim Or.inl
            fun hzI ↦ Or.inr ⟨Or.inr hzI, hzx₁⟩
        · exact Or.inr ⟨M₀.fundCircuit_subset_insert x₀ I hzC₀, hzx₁⟩
      have hSu' : cbSpanSet M₀ u I' = C' \ {u} := by
        simp [cbSpanSet, huI', ← hC'.eq_fundCircuit_of_subset hI'.indep hC'_ins]
      intro z ⟨hzS', hzB⟩; rw [hSu'] at hzS'
      obtain ⟨hzCu | hzC₀, hzx₁⟩ := hC'sub hzS'.1
      · exact Or.inl ⟨⟨hSu.symm ▸ ⟨hzCu, hzS'.2⟩, hzB⟩, hzx₁⟩
      · exact Or.inr ⟨⟨⟨hzC₀, fun h ↦ hzB (h ▸ hx₀B)⟩, hzB⟩, hzx₁⟩
  · refine Or.inl ?_
    by_cases huI : u ∈ I
    · have hSu : cbSpanSet M₀ u I = {u} := by simp [cbSpanSet, huI]
      have huI' : u ∈ I' := ⟨Or.inr huI, fun h ↦ hx₁S (hSu ▸ mem_singleton_iff.2 h.symm)⟩
      simp [cbSpanSet, huI', huI]
    · have huI' : u ∉ I' := fun h ↦ h.1.elim hu_ne_x₀ huI
      have hSu : cbSpanSet M₀ u I = M₀.fundCircuit u I \ {u} := by simp [cbSpanSet, huI]
      have hCu : M₀.IsCircuit (M₀.fundCircuit u I) := hI.fundCircuit_isCircuit huE huI
      have hCu_sub : M₀.fundCircuit u I ⊆ insert u I' := fun z hz ↦ by
        by_cases hzu : z = u
        · exact Or.inl hzu
        · have hzS : z ∈ cbSpanSet M₀ u I := hSu.symm ▸ ⟨hz, hzu⟩
          exact Or.inr ⟨Or.inr ((M₀.fundCircuit_subset_insert u I hz).resolve_left hzu),
            fun h ↦ hx₁S (h ▸ hzS)⟩
      simp [cbSpanSet, huI', huI, hCu.eq_fundCircuit_of_subset hI'.indep hCu_sub]

private lemma cbLim_spanning_left {M₀ M₁ : Matroid α} [M₀.Finitary] {B₀ B₁' : Set α} {φ : α → ℕ}
    (hφ : InjOn φ M₀.E) (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀)
    (hB₁'_ind : M₀.Indep B₁') (hL_ind : M₀.Indep (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁')) :
    M₀.Spanning (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁') := by
  classical
  set I := cbSeq M₀ M₁ B₀ B₁' φ
  set L := cbLim I B₁'
  have hinv := cbSeq_invariants (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  have hanti := cbSeq_anti_sdiff (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  rw [spanning_iff_ground_subset_closure hL_ind.subset_ground]
  intro u huE
  by_cases hu_in : ∃ k, u ∈ I k ∩ B₁'
  · obtain ⟨k, huk⟩ := hu_in
    exact M₀.mem_closure_of_mem' (Or.inl (mem_iUnion.2 ⟨k, huk⟩)) huE
  push Not at hu_in
  let S : ℕ → Set α := fun n ↦ cbSpanSet M₀ u (I n)
  have hS_sub : ∀ n, S n ⊆ I n := fun n ↦ by
    dsimp only [S, cbSpanSet]; split_ifs with huI
    · exact singleton_subset_iff.2 huI
    · exact fun z hz ↦ (M₀.fundCircuit_subset_insert u (I n) hz.1).resolve_left hz.2
  have hS_fin : ∀ n, (S n).Finite := fun n ↦ by
    dsimp only [S, cbSpanSet]; split_ifs with huI
    · exact finite_singleton u
    · exact ((hinv n).1.fundCircuit_isCircuit huE huI).finite.sdiff
  have hS_cl : ∀ n, u ∈ M₀.closure (S n) := fun n ↦ by
    dsimp only [S, cbSpanSet]; split_ifs with huI
    · exact M₀.mem_closure_of_mem' (mem_singleton u) huE
    · exact ((hinv n).1.fundCircuit_isCircuit huE huI).mem_closure_sdiff_singleton_of_mem
        (M₀.mem_fundCircuit u (I n))
  let T : ℕ → Set α := fun n ↦ S n \ B₁'
  have hT_fin : ∀ n, (T n).Finite := fun n ↦ (hS_fin n).sdiff
  have hT_E : ∀ n, T n ⊆ M₀.E := fun n ↦
    sdiff_subset.trans ((hS_sub n).trans (hinv n).1.subset_ground)
  let FT : ℕ → Finset ℕ := fun n ↦ (hT_fin n).toFinset.image φ
  let w : ℕ → ℕ := fun n ↦ ∑ i ∈ FT n, 2 ^ i
  have hstep_or : ∀ n, S (n + 1) = S n ∨ w (n + 1) < w n := by
    intro n
    by_cases hact : cbActive M₁ B₁' (I n)
    · obtain ⟨hA, hstep, hx₀I, _, hbase', _⟩ :=
        cbStep_active_spec hE (hinv n).1 (hinv n).2 hB₁'_ind hact
      set x₀ := cbIn M₁ B₁' φ (I n) hact
      set x₁ := cbOut M₀ B₁' φ x₀ (I n) hA
      have hx₀ : x₀ ∈ B₁' \ M₁.closure (I n) := cbIn_mem φ hact
      have hx₁ : x₁ ∈ cbCands M₀ B₁' x₀ (I n) := cbOut_mem hA
      have hIn1 : I (n + 1) = insert x₀ (I n) \ {x₁} := hstep
      have hu_ne_x₀ : u ≠ x₀ := fun h ↦ hu_in (n + 1)
        ⟨by rw [h, hIn1]; exact ⟨mem_insert _ _, fun heq ↦ hx₁.2 (heq ▸ hx₀.1)⟩, h ▸ hx₀.1⟩
      have hbase_ins : M₀.IsBase (insert x₀ (I n) \ {x₁}) := hIn1 ▸ hbase'
      rcases cbSpanSet_step huE (hinv n).1 hbase_ins (hB₁'_ind.subset_ground hx₀.1)
        hx₀.1 hx₀I hx₁ hu_ne_x₀ with heq | ⟨hx₁T, hT_sub⟩
      · exact Or.inl (by dsimp only [S]; rwa [hIn1])
      · refine Or.inr ?_
        have hT_sub' : T (n + 1) ⊆ (T n \ {x₁}) ∪ (cbCands M₀ B₁' x₀ (I n) \ {x₁}) := by
          dsimp only [T, S]; rwa [hIn1]
        let G : Finset ℕ := (hA.1.sdiff (t := {x₁})).toFinset.image φ
        have hx₁E : x₁ ∈ M₀.E := hT_E n hx₁T
        have hm₁ : φ x₁ ∈ FT n := Finset.mem_image_of_mem φ ((hT_fin n).mem_toFinset.2 hx₁T)
        have hm₂ : φ x₁ ∉ FT (n + 1) := fun hm ↦ by
          obtain ⟨z, hzF, hzeq⟩ := Finset.mem_image.1 hm
          have hzT : z ∈ T (n + 1) := (hT_fin (n + 1)).mem_toFinset.1 hzF
          have hzx : z = x₁ := hφ (hT_E (n + 1) hzT) hx₁E hzeq
          rcases hT_sub' (hzx ▸ hzT) with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne rfl
        have hsubG : FT (n + 1) ⊆ FT n ∪ G := fun k hk ↦ by
          obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.1 hk
          rcases hT_sub' ((hT_fin (n + 1)).mem_toFinset.1 hzF) with ⟨hzTn, _⟩ | hzG
          · exact Finset.mem_union_left _
              (Finset.mem_image_of_mem φ ((hT_fin n).mem_toFinset.2 hzTn))
          · exact Finset.mem_union_right _
              (Finset.mem_image_of_mem φ ((hA.1.sdiff (t := {x₁})).mem_toFinset.2 hzG))
        have hGlt : ∀ g ∈ G, g < φ x₁ := fun g hg ↦ by
          obtain ⟨z, hzF, rfl⟩ := Finset.mem_image.1 hg
          have hzC := (hA.1.sdiff (t := {x₁})).mem_toFinset.1 hzF
          have hzE : z ∈ M₀.E :=
            ((hinv n).1.fundCircuit_isCircuit (hB₁'_ind.subset_ground hx₀.1)
              hx₀I).subset_ground hzC.1.1.1
          exact lt_of_le_of_ne (cbOut_ge hA hzC.1) fun heq ↦ hzC.2 (hφ hzE hx₁E heq)
        exact geomSum_two_pow_lt_of_mem_sdiff_subset hm₁ hm₂ hsubG hGlt
    · have hIn1 : I (n + 1) = I n := cbStep_of_not_active hact
      exact Or.inl (by simp [S, hIn1])
  have hw_le : ∀ n, w (n + 1) ≤ w n := fun n ↦ (hstep_or n).elim
    (fun heq ↦ le_of_eq (by
      have hFTeq : FT (n + 1) = FT n := by
        ext k; simp only [FT, Finset.mem_image, Finite.mem_toFinset, T, heq]
      dsimp only [w]; rw [hFTeq])) Nat.le_of_lt
  obtain ⟨N, hN⟩ := exists_eventually_const_of_antitone hw_le
  have hS_const : ∀ n ≥ N, S n = S N := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (hstep_or m).elim (fun heq ↦ heq.trans ih)
        fun hlt ↦ False.elim ((lt_irrefl _) (hN m hm ▸ hlt))
  exact M₀.closure_mono
    (subset_cbLim_of_eventually_subset hanti fun n hn ↦ hS_const n hn ▸ hS_sub n) (hS_cl N)

end LeftSpanning

section RightSpanning

variable {α : Type*}

private lemma cbLim_spanning_right {M₀ M₁ : Matroid α} [M₀.Finitary] {B₀ B₁' : Set α} {φ : α → ℕ}
    (hφ : InjOn φ M₀.E) (hE : M₀.E = M₁.E) (hB₀ : M₀.IsBase B₀) (hB₀_ind : M₁.Indep B₀)
    (hB₁' : M₁.IsBase B₁') (hB₁'_ind : M₀.Indep B₁')
    (hL_ind : M₁.Indep (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁')) :
    M₁.Spanning (cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁') := by
  set I := cbSeq M₀ M₁ B₀ B₁' φ
  set L := cbLim I B₁'
  have hinv := cbSeq_invariants (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  have hmono := cbSeq_mono_inter (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  have hanti := cbSeq_anti_sdiff (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  have hB₁'_cl : B₁' ⊆ M₁.closure L := by
    intro b hbB
    have hbE₀ : b ∈ M₀.E := hB₁'_ind.subset_ground hbB
    have hbE₁ : b ∈ M₁.E := hE ▸ hbE₀
    let k : ℕ := φ b
    let S_lt : Set ℕ := {n : ℕ | ∃ hact : cbActive M₁ B₁' (I n), φ (cbIn M₁ B₁' φ (I n) hact) < k}
    have hS_lt_fin : S_lt.Finite := by
      let g : S_lt → Fin k := fun ⟨n, hn⟩ ↦ ⟨φ (cbIn M₁ B₁' φ (I n) hn.choose), hn.choose_spec⟩
      have hnot_lt : ∀ m₁ m₂ : ℕ, (h₁ : cbActive M₁ B₁' (I m₁)) →
          (h₂ : cbActive M₁ B₁' (I m₂)) →
          cbIn M₁ B₁' φ (I m₁) h₁ = cbIn M₁ B₁' φ (I m₂) h₂ → ¬ m₁ < m₂ := by
        intro m₁ m₂ h₁ h₂ heq hlt
        obtain ⟨hA₁, hstep₁, _, _, _, _⟩ :=
          cbStep_active_spec hE (hinv m₁).1 (hinv m₁).2 hB₁'_ind h₁
        have hm₁_mem := cbIn_mem φ h₁
        have hin_succ : cbIn M₁ B₁' φ (I m₁) h₁ ∈ I (m₁ + 1) ∩ B₁' := by
          rw [show I (m₁ + 1) = _ from hstep₁]
          exact ⟨⟨mem_insert _ _, fun h ↦ (cbOut_mem hA₁).2 (h ▸ hm₁_mem.1)⟩, hm₁_mem.1⟩
        have hin_m₂ : cbIn M₁ B₁' φ (I m₂) h₂ ∈ I m₂ :=
          heq ▸ (hmono (Nat.succ_le_of_lt hlt) hin_succ).1
        exact (cbIn_mem φ h₂).2 (M₁.subset_closure (I m₂) (hinv m₂).2.subset_ground hin_m₂)
      have hg_inj : Injective g := by
        rintro ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ hgeq
        have hxeq : cbIn M₁ B₁' φ (I n₁) hn₁.choose = cbIn M₁ B₁' φ (I n₂) hn₂.choose :=
          hφ (hB₁'_ind.subset_ground (cbIn_mem φ hn₁.choose).1)
            (hB₁'_ind.subset_ground (cbIn_mem φ hn₂.choose).1) (Fin.mk.inj hgeq)
        ext; rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · exact False.elim (hnot_lt n₁ n₂ hn₁.choose hn₂.choose hxeq hlt)
        · rfl
        · exact False.elim (hnot_lt n₂ n₁ hn₂.choose hn₁.choose hxeq.symm hgt)
      have : _root_.Finite S_lt := Finite.of_injective g hg_inj
      exact toFinite S_lt
    let N : ℕ := hS_lt_fin.toFinset.sup id + 1
    have hge_k : ∀ n ≥ N, ∀ hact : cbActive M₁ B₁' (I n), k ≤ φ (cbIn M₁ B₁' φ (I n) hact) := by
      intro n hn hact
      by_contra! hlt
      have hle : n ≤ hS_lt_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hS_lt_fin.mem_toFinset.2 (⟨hact, hlt⟩ : n ∈ S_lt))
      omega
    by_cases hex_out : ∃ n ≥ N, b ∉ M₁.closure (I n)
    · obtain ⟨n, hnN, hbncl⟩ := hex_out
      have hact : cbActive M₁ B₁' (I n) := ⟨b, hbB, hbncl⟩
      have hxeq : cbIn M₁ B₁' φ (I n) hact = b :=
        hφ (hB₁'_ind.subset_ground (cbIn_mem φ hact).1) hbE₀
          (le_antisymm (cbIn_le φ hact ⟨hbB, hbncl⟩) (hge_k n hnN hact))
      obtain ⟨hA, hstep, _, _, _, _⟩ :=
        cbStep_active_spec hE (hinv n).1 (hinv n).2 hB₁'_ind hact
      have hb_in : b ∈ I (n + 1) ∩ B₁' := by
        rw [show I (n + 1) = _ from hstep]
        exact ⟨⟨hxeq ▸ mem_insert _ _, fun h ↦ (cbOut_mem hA).2 (h ▸ hbB)⟩, hbB⟩
      exact M₁.mem_closure_of_mem' (Or.inl (mem_iUnion.2 ⟨n + 1, hb_in⟩)) hbE₁
    · push Not at hex_out
      by_cases hex_mem : ∃ n ≥ N, b ∈ I n
      · obtain ⟨n, _, hbIn⟩ := hex_mem
        exact M₁.mem_closure_of_mem' (Or.inl (mem_iUnion.2 ⟨n, hbIn, hbB⟩)) hbE₁
      · push Not at hex_mem
        let D : ℕ → Set α := fun n ↦ M₁.fundCircuit b (I n)
        have hD_circ : ∀ n ≥ N, M₁.IsCircuit (D n) := fun n hn ↦
          (hinv n).2.fundCircuit_isCircuit (hex_out n hn) (hex_mem n hn)
        have hD_step : ∀ n ≥ N, D (n + 1) = D n := by
          intro n hn
          by_cases hact : cbActive M₁ B₁' (I n)
          · obtain ⟨hA, hstep, _, hins₁, _, _⟩ :=
              cbStep_active_spec hE (hinv n).1 (hinv n).2 hB₁'_ind hact
            set x₀ := cbIn M₁ B₁' φ (I n) hact
            set x₁ := cbOut M₀ B₁' φ x₀ (I n) hA
            have hx₀ : x₀ ∈ B₁' \ M₁.closure (I n) := cbIn_mem φ hact
            have hDn_eq : D n = M₁.fundCircuit b (insert x₀ (I n)) :=
              (hD_circ n hn).eq_fundCircuit_of_subset hins₁
                ((M₁.fundCircuit_subset_insert b (I n)).trans
                  (insert_subset_insert (subset_insert x₀ (I n))))
            have hx₁_not_Dn : x₁ ∉ D n := fun hx₁D ↦ by
              rw [hDn_eq] at hx₁D
              have hb_not_ins : b ∉ insert x₀ (I n) := fun h ↦
                h.elim (fun heq ↦ hx₀.2 (heq ▸ hex_out n hn)) (hex_mem n hn)
              have hind_b : M₁.Indep (insert b (insert x₀ (I n)) \ {x₁}) :=
                (hins₁.mem_fundCircuit_iff
                  (M₁.closure_mono (subset_insert x₀ (I n)) (hex_out n hn)) hb_not_ins).1 hx₁D
              have hbx₁ : b ≠ x₁ := fun h ↦ hex_mem n hn (h ▸
                (M₀.fundCircuit_subset_insert x₀ (I n) (cbOut_mem hA).1.1).resolve_left
                  (cbOut_mem hA).1.2)
              have hind_In1 : M₁.Indep (insert b (I (n + 1))) := by
                rw [show I (n + 1) = _ from hstep, insert_sdiff_singleton_comm hbx₁]; exact hind_b
              exact ((insert_indep_iff.1 hind_In1).2 (hex_mem (n + 1) (by omega))).2
                (hex_out (n + 1) (by omega))
            have hDn_In1 : D n ⊆ insert b (I (n + 1)) := fun z hz ↦ by
              by_cases hzb : z = b
              · exact Or.inl hzb
              · rw [show I (n + 1) = _ from hstep]
                exact Or.inr ⟨Or.inr ((M₁.fundCircuit_subset_insert b (I n) hz).resolve_left hzb),
                  fun h ↦ hx₁_not_Dn (h ▸ hz)⟩
            exact ((hD_circ n hn).eq_fundCircuit_of_subset (hinv (n + 1)).2 hDn_In1).symm
          · have hIn1 : I (n + 1) = I n := cbStep_of_not_active hact
            dsimp only [D]; rw [hIn1]
        have hD_const : ∀ n ≥ N, D n = D N := fun n hn ↦ by
          induction n, hn using Nat.le_induction with
          | base => rfl
          | succ m hm ih => exact (hD_step m hm).trans ih
        have hDN_sub : D N \ {b} ⊆ L :=
          subset_cbLim_of_eventually_subset (N := N) hanti fun n hn ↦ by
            rw [← hD_const n hn]
            exact fun z hz ↦ (M₁.fundCircuit_subset_insert b (I n) hz.1).resolve_left hz.2
        exact M₁.closure_mono hDN_sub
          ((hD_circ N le_rfl).mem_closure_sdiff_singleton_of_mem (M₁.mem_fundCircuit b (I N)))
  rw [spanning_iff_ground_subset_closure hL_ind.subset_ground, ← hB₁'.closure_eq]
  exact closure_subset_closure_of_subset_closure hB₁'_cl

private lemma exists_common_isBase_countable_finitary {M₀ M₁ : Matroid α}
    [M₀.Finitary] [M₁.Finitary] (hE : M₀.E = M₁.E) (hcnt : M₀.E.Countable)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨φ, hφ⟩ := countable_iff_exists_injOn.1 hcnt
  obtain ⟨B₀, hB₀, hB₀_ind⟩ := h₀
  obtain ⟨B₁', hB₁', hB₁'_ind⟩ := h₁
  obtain ⟨hL₀, hL₁⟩ := cbLim_indep (φ := φ) hE hB₀ hB₀_ind hB₁'_ind
  exact ⟨cbLim (cbSeq M₀ M₁ B₀ B₁' φ) B₁',
    hL₀.isBase_of_spanning (cbLim_spanning_left hφ hE hB₀ hB₀_ind hB₁'_ind hL₀),
    hL₁.isBase_of_spanning (cbLim_spanning_right hφ hE hB₀ hB₀_ind hB₁' hB₁'_ind hL₁)⟩

end RightSpanning

/-! ### 2. Countable Cofinitary and Mixed Cases -/

section CountableAllCases

variable {α : Type*}

private lemma exists_common_isBase_countable_cofinitary {M₀ M₁ : Matroid α}
    [M₀.Cofinitary] [M₁.Cofinitary] (hE : M₀.E = M₁.E) (hcnt : M₀.E.Countable)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨B₀, hB₀, hB₀_ind⟩ := h₀
  obtain ⟨B₁, hB₁, h₀₁⟩ := hB₀_ind.exists_isBase_superset
  obtain ⟨B₁', hB₁', hB₁'_ind⟩ := h₁
  obtain ⟨B₀', hB₀', h₁₀'⟩ := hB₁'_ind.exists_isBase_superset
  have hd₀ : ∃ K₀, M₀✶.IsBase K₀ ∧ M₁✶.Indep K₀ :=
    ⟨M₀.E \ B₀', hB₀'.compl_isBase_dual,
      hB₁'.compl_isBase_dual.indep.subset (hE ▸ sdiff_subset_sdiff_right h₁₀')⟩
  have hd₁ : ∃ K₁', M₁✶.IsBase K₁' ∧ M₀✶.Indep K₁' :=
    ⟨M₁.E \ B₁, hB₁.compl_isBase_dual,
      hB₀.compl_isBase_dual.indep.subset (hE ▸ sdiff_subset_sdiff_right h₀₁)⟩
  obtain ⟨K, hK₀, hK₁⟩ :=
    exists_common_isBase_countable_finitary (by simpa using hE) (by simpa using hcnt) hd₀ hd₁
  exact ⟨M₀.E \ K, hK₀.compl_isBase_of_dual, hE ▸ hK₁.compl_isBase_of_dual⟩

private lemma injOn_snd_bool_prod_union {X Y : Set α} (hdj : Disjoint X Y) :
    InjOn Prod.snd (({true} ×ˢ X) ∪ ({false} ×ˢ Y) : Set (Bool × α)) := by
  rintro ⟨b₁, x₁⟩ hx₁ ⟨b₂, x₂⟩ hx₂ (rfl : x₁ = x₂)
  rcases hx₁ with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases hx₂ with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩
  · rfl
  · exact False.elim (hdj.notMem_of_mem_left h₁ h₂)
  · exact False.elim (hdj.notMem_of_mem_left h₂ h₁)
  · rfl

private lemma exists_common_isBase_countable_finitary_cofinitary {M₀ M₁ : Matroid α}
    [M₀.Finitary] [M₁.Cofinitary] (hE : M₀.E = M₁.E) (hcnt : M₀.E.Countable)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨B₀, hB₀, hB₀_ind⟩ := h₀
  obtain ⟨B₁, hB₁, h₀₁⟩ := hB₀_ind.exists_isBase_superset
  obtain ⟨B₁', hB₁', hB₁'_ind⟩ := h₁
  let F : Bool → Matroid α := fun b ↦ if b then M₀ else M₁✶
  let N₀ : Matroid (Bool × α) := Matroid.sum' F
  let N₁ : Matroid (Bool × α) := (freeOn M₀.E).comap Prod.snd
  have : N₀.Finitary := Finitary.sum' fun b ↦ by cases b <;> dsimp [F] <;> infer_instance
  have hN₀E : N₀.E = univ ×ˢ M₀.E := by
    ext ⟨b, x⟩
    simp only [N₀, F, sum'_ground_eq, mem_iUnion, mem_image, Prod.mk.injEq, mem_prod, mem_univ,
      true_and]
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨i, _, hy, ⟨rfl, rfl⟩⟩
      cases i <;> simpa [hE] using hy
    · cases b
      · exact ⟨false, x, by simpa [hE] using hx, ⟨rfl, rfl⟩⟩
      · exact ⟨true, x, hx, ⟨rfl, rfl⟩⟩
  have hN₁E : N₁.E = univ ×ˢ M₀.E := by ext ⟨b, x⟩; simp [N₁]
  have hNE : N₀.E = N₁.E := hN₀E.trans hN₁E.symm
  have hNcnt : N₀.E.Countable := hN₀E ▸ countable_univ.prod hcnt
  let A₀ : Set (Bool × α) := ({true} ×ˢ B₀) ∪ ({false} ×ˢ (M₀.E \ B₁))
  have hA₀_base : N₀.IsBase A₀ := by
    rw [sum'_isBase_iff, Bool.forall_bool]
    have hpre_f : Prod.mk false ⁻¹' A₀ = M₁.E \ B₁ := by ext x; simp [A₀, hE]
    have hpre_t : Prod.mk true ⁻¹' A₀ = B₀ := by ext x; simp [A₀]
    dsimp [F]; rw [hpre_f, hpre_t]; exact ⟨hB₁.compl_isBase_dual, hB₀⟩
  have hA₀_ind : N₁.Indep A₀ := by
    rw [comap_indep_iff, freeOn_indep_iff]
    refine ⟨?_, injOn_snd_bool_prod_union (disjoint_sdiff_right.mono_left h₀₁)⟩
    rintro _ ⟨⟨_, x⟩, ⟨_, hx⟩ | ⟨_, hx, _⟩, rfl⟩
    · exact hB₀.subset_ground hx
    · exact hx
  let A₁' : Set (Bool × α) := ({true} ×ˢ B₁') ∪ ({false} ×ˢ (M₀.E \ B₁'))
  have himgE : Prod.snd '' (Prod.snd ⁻¹' M₀.E : Set (Bool × α)) = M₀.E := by
    ext x; simp only [mem_image, mem_preimage, Prod.exists]
    exact ⟨fun ⟨_, _, hx, hy⟩ ↦ hy ▸ hx, fun hx ↦ ⟨true, x, hx, rfl⟩⟩
  have hA₁'_base : N₁.IsBase A₁' := by
    rw [comap_isBase_iff, freeOn_ground, freeOn_isBasis_iff]
    have himgA : Prod.snd '' A₁' = M₀.E := by
      ext x
      simp only [A₁', mem_image, mem_union, mem_prod, mem_singleton_iff, mem_sdiff, Prod.exists]
      refine ⟨fun ⟨_, _, hy, hyx⟩ ↦ hyx ▸ ?_, fun hx ↦ ?_⟩
      · exact hy.elim (fun h ↦ hB₁'_ind.subset_ground h.2) fun h ↦ h.2.1
      · by_cases hxB : x ∈ B₁'
        · exact ⟨true, x, Or.inl ⟨rfl, hxB⟩, rfl⟩
        · exact ⟨false, x, Or.inr ⟨rfl, hx, hxB⟩, rfl⟩
    refine ⟨⟨himgA.trans himgE.symm, himgE.subset⟩,
      injOn_snd_bool_prod_union disjoint_sdiff_right, ?_⟩
    rintro ⟨_, x⟩ (⟨_, hx⟩ | ⟨_, hx, _⟩)
    · exact hB₁'_ind.subset_ground hx
    · exact hx
  have hA₁'_ind : N₀.Indep A₁' := by
    rw [sum'_indep_iff, Bool.forall_bool]
    have hpre_f : Prod.mk false ⁻¹' A₁' = M₁.E \ B₁' := by ext x; simp [A₁', hE]
    have hpre_t : Prod.mk true ⁻¹' A₁' = B₁' := by ext x; simp [A₁']
    dsimp [F]; rw [hpre_f, hpre_t]; exact ⟨hB₁'.compl_isBase_dual.indep, hB₁'_ind⟩
  obtain ⟨J, hJ₀, hJ₁⟩ := exists_common_isBase_countable_finitary hNE hNcnt
    ⟨A₀, hA₀_base, hA₀_ind⟩ ⟨A₁', hA₁'_base, hA₁'_ind⟩
  rw [sum'_isBase_iff, Bool.forall_bool] at hJ₀; dsimp [F] at hJ₀
  rw [comap_isBase_iff, freeOn_ground, freeOn_isBasis_iff] at hJ₁
  set B : Set α := Prod.mk true ⁻¹' J
  have hcompl : Prod.mk false ⁻¹' J = M₁.E \ B := by
    rw [← hE]; ext x; simp only [B, mem_preimage, mem_sdiff]
    refine ⟨fun hfx ↦ ⟨hJ₁.2.2 hfx, fun htx ↦
        Bool.noConfusion (Prod.mk.inj (hJ₁.2.1 htx hfx rfl)).1⟩,
      fun ⟨hxE, hntx⟩ ↦ ?_⟩
    have hx_img : x ∈ Prod.snd '' J := hJ₁.1.1.symm ▸ ⟨(true, x), hxE, rfl⟩
    obtain ⟨⟨b, _⟩, hyJ, rfl⟩ := hx_img
    cases b
    · exact hyJ
    · exact False.elim (hntx hyJ)
  rw [hcompl] at hJ₀
  have hB₁_final : M₁.IsBase B := by
    simpa [sdiff_sdiff_cancel_left (hJ₀.2.subset_ground.trans_eq hE)] using
      hJ₀.1.compl_isBase_of_dual
  exact ⟨B, hJ₀.2, hB₁_final⟩

private lemma exists_common_isBase_countable_cofinitary_finitary {M₀ M₁ : Matroid α}
    [M₀.Cofinitary] [M₁.Finitary] (hE : M₀.E = M₁.E) (hcnt : M₀.E.Countable)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨B, hB₁, hB₀⟩ :=
    exists_common_isBase_countable_finitary_cofinitary hE.symm (hE ▸ hcnt) h₁ h₀
  exact ⟨B, hB₀, hB₁⟩

private lemma exists_common_isBase_countable {M₀ M₁ : Matroid α} (hE : M₀.E = M₁.E)
    (hcnt : M₀.E.Countable) (hM₀ : M₀.Finitary ∨ M₀.Cofinitary)
    (hM₁ : M₁.Finitary ∨ M₁.Cofinitary)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  rcases hM₀ with h0 | h0 <;> rcases hM₁ with h1 | h1
  · exact exists_common_isBase_countable_finitary hE hcnt h₀ h₁
  · exact exists_common_isBase_countable_finitary_cofinitary hE hcnt h₀ h₁
  · exact exists_common_isBase_countable_cofinitary_finitary hE hcnt h₀ h₁
  · exact exists_common_isBase_countable_cofinitary hE hcnt h₀ h₁

end CountableAllCases

/-! ### 3. Arbitrary Cardinality via Countable Closure and Zorn's Lemma -/

section MinorGluing

variable {α : Type*}

private lemma contract_sdiff_isBase_of_restrict_inter {M : Matroid α} {B S : Set α}
    (hB : M.IsBase B) (hS : S ⊆ M.E) (hBS : (M ↾ S).IsBase (B ∩ S)) :
    (M ／ S).IsBase (B \ S) := by
  have hbasis : M.IsBasis (B ∩ S) S := (isBase_restrict_iff hS).1 hBS
  have hind : (M ／ S).Indep (B \ S) :=
    hbasis.contract_indep_iff.2 ⟨by rw [sdiff_union_inter]; exact hB.indep, disjoint_sdiff_right⟩
  refine hind.isBase_of_maximal fun J hJ hsub ↦ ?_
  obtain ⟨hJU, hdj⟩ := hbasis.contract_indep_iff.1 hJ
  have hBU : B ⊆ J ∪ (B ∩ S) :=
    (sdiff_union_inter B S).symm.subset.trans (union_subset_union_left _ hsub)
  have hsdiff := congr_arg (· \ S) (hB.eq_of_subset_indep hJU hBU)
  simpa [union_sdiff_distrib, hdj.sdiff_eq_right] using hsdiff

private lemma isBase_restrict_inter_iff_contract_sdiff {M : Matroid α} {B S : Set α}
    (hB : M.IsBase B) (hS : S ⊆ M.E) :
    (M ↾ S).IsBase (B ∩ S) ↔ (M ／ S).IsBase (B \ S) := by
  refine ⟨contract_sdiff_isBase_of_restrict_inter hB hS, fun hcon ↦ ?_⟩
  have hcon_dual : (M✶ ↾ (M.E \ S)).IsBase ((M.E \ B) ∩ (M.E \ S)) := by
    have hd := hcon.compl_isBase_dual
    rw [dual_contract, delete_eq_restrict, contract_ground, dual_ground] at hd
    have heq : (M.E \ S) \ (B \ S) = (M.E \ B) ∩ (M.E \ S) := by tauto_set
    rwa [heq] at hd
  have hdual_con := contract_sdiff_isBase_of_restrict_inter hB.compl_isBase_dual
    (show M.E \ S ⊆ M✶.E from sdiff_subset) hcon_dual
  have hM_eq : M✶ ／ (M.E \ S) = (M ↾ S)✶ := by
    rw [← M.dual_ground, ← contractTo_def, dual_restrict_eq_contractTo_dual hS]
  have hs_eq : (M.E \ B) \ (M.E \ S) = (M ↾ S).E \ (B ∩ S) := by rw [restrict_ground_eq]; tauto_set
  rw [hM_eq, hs_eq] at hdual_con
  have hres := hdual_con.compl_isBase_of_dual
  rwa [restrict_ground_eq, sdiff_sdiff_cancel_left inter_subset_right] at hres

private lemma isBase_contractTo_inter_iff_delete_sdiff {M : Matroid α} {B S : Set α}
    (hB : M.IsBase B) (hS : S ⊆ M.E) :
    (M.contractTo S).IsBase (B ∩ S) ↔ (M ＼ S).IsBase (B \ S) := by
  have hBE : B ⊆ M.E := hB.subset_ground
  have h1 : B ∩ (M.E \ S) = B \ S := by tauto_set
  have h2 : B \ (M.E \ S) = B ∩ S := by tauto_set
  rw [contractTo_def, delete_eq_restrict, ← h1, ← h2,
    isBase_restrict_inter_iff_contract_sdiff hB sdiff_subset]

private def innerOp (b : Bool) (M : Matroid α) (S : Set α) : Matroid α :=
  if b then M ↾ S else M.contractTo S

private def outerOp (b : Bool) (M : Matroid α) (S : Set α) : Matroid α :=
  if b then M ／ S else M ＼ S

private def hasKind (b : Bool) (M : Matroid α) : Prop :=
  if b then M.Finitary else M.Cofinitary

private lemma innerOp_ground_of_subset (b : Bool) {M : Matroid α} {S : Set α} (hS : S ⊆ M.E) :
    (innerOp b M S).E = S := by
  cases b
  · exact contractTo_ground_of_subset hS
  · exact restrict_ground_eq

private lemma outerOp_ground (b : Bool) (M : Matroid α) (S : Set α) :
    (outerOp b M S).E = M.E \ S := by
  cases b <;> simp [outerOp]

private lemma innerOp_ground_self (b : Bool) (M : Matroid α) : innerOp b M M.E = M := by
  cases b <;> simp [innerOp]

private lemma hasKind_innerOp {b : Bool} {M : Matroid α} (h : hasKind b M) (S : Set α) :
    hasKind b (innerOp b M S) := by
  cases b
  · have : M.Cofinitary := h; exact instCofinitaryContractTo S
  · have : M.Finitary := h; exact inferInstanceAs (M ↾ S).Finitary

private lemma hasKind_outerOp {b : Bool} {M : Matroid α} (h : hasKind b M) (S : Set α) :
    hasKind b (outerOp b M S) := by
  cases b
  · have : M.Cofinitary := h; exact inferInstanceAs (M ＼ S).Cofinitary
  · have : M.Finitary := h; exact inferInstanceAs (M ／ S).Finitary

private lemma hasKind_or {b : Bool} {M : Matroid α} (h : hasKind b M) :
    M.Finitary ∨ M.Cofinitary := by
  cases b
  · exact Or.inr h
  · exact Or.inl h

private lemma innerOp_isBase_inter_iff {b : Bool} {M : Matroid α} {B S : Set α}
    (hB : M.IsBase B) (hS : S ⊆ M.E) :
    (innerOp b M S).IsBase (B ∩ S) ↔ (outerOp b M S).IsBase (B \ S) := by
  cases b
  · exact isBase_contractTo_inter_iff_delete_sdiff hB hS
  · exact isBase_restrict_inter_iff_contract_sdiff hB hS

private lemma restrict_union_isBase_of_contract_restrict {M : Matroid α} {S T J K : Set α}
    (hT : T ⊆ M.E \ S) (hJ : (M ↾ S).IsBase J) (hK : ((M ／ S) ↾ T).IsBase K) :
    (M ↾ (S ∪ T)).IsBase (J ∪ K) := by
  have hdj : Disjoint S T := (subset_sdiff.1 hT).2.symm
  have hres : ((M ↾ (S ∪ T)) ↾ S).IsBase J := by rwa [M.restrict_restrict_eq subset_union_left]
  have hcon : ((M ↾ (S ∪ T)) ／ S).IsBase K := by
    rwa [M.restrict_contract_eq_contract_restrict subset_union_left,
      union_sdiff_cancel_left hdj.inter_eq.subset]
  exact hres.union_of_restrict_isBase_contract hcon

private lemma innerOp_union_isBase (b : Bool) {M : Matroid α} {S T J K : Set α}
    (hS : S ⊆ M.E) (hT : T ⊆ M.E \ S) (hJS : J ⊆ S) (hKT : K ⊆ T)
    (hJ : (innerOp b M S).IsBase J) (hK : (innerOp b (outerOp b M S) T).IsBase K) :
    (innerOp b M (S ∪ T)).IsBase (J ∪ K) := by
  cases b
  · dsimp only [innerOp, outerOp] at hJ hK ⊢
    have hdj : Disjoint S T := (subset_sdiff.1 hT).2.symm
    have hST : S ∪ T ⊆ M.E := union_subset hS (hT.trans sdiff_subset)
    have hJ' : (M✶ ↾ S).IsBase (S \ J) :=
      (contractTo_isBase_iff_dual_restrict_isBase hS hJS).1 hJ
    have hK' : ((M✶ ／ S) ↾ T).IsBase (T \ K) := by
      rw [← dual_delete]
      exact (contractTo_isBase_iff_dual_restrict_isBase (by simpa using hT) hKT).1 hK
    have hU' := restrict_union_isBase_of_contract_restrict (by simpa using hT) hJ' hK'
    have hsdiff : (S \ J) ∪ (T \ K) = (S ∪ T) \ (J ∪ K) := by
      have := hdj.inter_eq; tauto_set
    rw [hsdiff] at hU'
    exact (contractTo_isBase_iff_dual_restrict_isBase hST (union_subset_union hJS hKT)).2 hU'
  · exact restrict_union_isBase_of_contract_restrict hT hJ hK

private lemma restrict_isBase_biUnion {ι : Type*} {M : Matroid α} [M.Finitary]
    {c : Set ι} {S K : ι → Set α} (hK_sub : ∀ p ∈ c, K p ⊆ S p)
    (hS_sub : ∀ p ∈ c, S p ⊆ M.E) (hchain : IsChain (fun p q ↦ S p ⊆ S q) c)
    (hcompat : ∀ p ∈ c, ∀ q ∈ c, S p ⊆ S q → K q ∩ S p = K p)
    (hbase : ∀ p ∈ c, (M ↾ S p).IsBase (K p)) :
    (M ↾ ⋃ p ∈ c, S p).IsBase (⋃ p ∈ c, K p) := by
  set SU := ⋃ p ∈ c, S p
  set KU := ⋃ p ∈ c, K p
  have hKU_SU : KU ⊆ SU :=
    iUnion₂_subset fun p hp ↦ (hK_sub p hp).trans (subset_biUnion_of_mem hp)
  have hSU_E : SU ⊆ M.E := iUnion₂_subset hS_sub
  have hKP_sub : ∀ p ∈ c, ∀ q ∈ c, S p ⊆ S q → K p ⊆ K q := fun p hp q hq hsub ↦ by
    rw [← hcompat p hp q hq hsub]; exact inter_subset_left
  have hindM : M.Indep KU := by
    refine indep_of_forall_finite_subset_indep KU fun F hF hfin ↦ ?_
    rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀F⟩
    · exact M.empty_indep
    obtain ⟨p₀, hp₀c, _⟩ := mem_iUnion₂.1 (hF hx₀F)
    have hcov : ∀ G ⊆ F, G.Finite → ∃ p ∈ c, G ⊆ K p := by
      intro G hG hGfin
      refine Finite.induction_on_subset G hGfin ⟨p₀, hp₀c, empty_subset _⟩
        fun {x H} hxG _ _ ⟨p₁, hp₁c, hHp₁⟩ ↦ ?_
      obtain ⟨p₂, hp₂c, hxp₂⟩ := mem_iUnion₂.1 (hF (hG hxG))
      by_cases hp12 : p₁ = p₂
      · exact ⟨p₁, hp₁c, insert_subset (hp12 ▸ hxp₂) hHp₁⟩
      rcases hchain hp₁c hp₂c hp12 with hsub | hsub
      · exact ⟨p₂, hp₂c, insert_subset hxp₂ (hHp₁.trans (hKP_sub p₁ hp₁c p₂ hp₂c hsub))⟩
      · exact ⟨p₁, hp₁c, insert_subset (hKP_sub p₂ hp₂c p₁ hp₁c hsub hxp₂) hHp₁⟩
    obtain ⟨p, hpc, hFp⟩ := hcov F Subset.rfl hfin
    exact (hbase p hpc).indep.of_restrict.subset hFp
  have hind : (M ↾ SU).Indep KU := restrict_indep_iff.2 ⟨hindM, hKU_SU⟩
  have hsp : (M ↾ SU).Spanning KU := by
    rw [M.restrict_spanning_iff hKU_SU hSU_E]
    refine iUnion₂_subset fun p hp ↦ ?_
    exact ((M.restrict_spanning_iff (hK_sub p hp) (hS_sub p hp)).1 (hbase p hp).spanning).trans
      (M.closure_mono (subset_biUnion_of_mem hp))
  exact hind.isBase_of_spanning hsp

private lemma innerOp_isBase_biUnion {ι : Type*} (b : Bool) {M : Matroid α}
    (hkind : hasKind b M) {c : Set ι} {S K : ι → Set α} (hK_sub : ∀ p ∈ c, K p ⊆ S p)
    (hS_sub : ∀ p ∈ c, S p ⊆ M.E) (hchain : IsChain (fun p q ↦ S p ⊆ S q) c)
    (hcompat : ∀ p ∈ c, ∀ q ∈ c, S p ⊆ S q → K q ∩ S p = K p)
    (hbase : ∀ p ∈ c, (innerOp b M (S p)).IsBase (K p)) :
    (innerOp b M (⋃ p ∈ c, S p)).IsBase (⋃ p ∈ c, K p) := by
  have hinter : ∀ p ∈ c, (⋃ q ∈ c, K q) ∩ S p = K p := fun p hp ↦ by
    refine Subset.antisymm (fun x ⟨hxU, hxSp⟩ ↦ ?_)
      (subset_inter (subset_biUnion_of_mem hp) (hK_sub p hp))
    obtain ⟨q, hqc, hxKq⟩ := mem_iUnion₂.1 hxU
    by_cases hpq : p = q
    · exact hpq ▸ hxKq
    rcases hchain hp hqc hpq with hsub | hsub
    · rw [← hcompat p hp q hqc hsub]; exact ⟨hxKq, hxSp⟩
    · rw [← hcompat q hqc p hp hsub] at hxKq; exact hxKq.1
  cases b
  · dsimp only [hasKind, innerOp] at hkind hbase ⊢
    have : M.Cofinitary := hkind
    set SU := ⋃ p ∈ c, S p
    set KU := ⋃ p ∈ c, K p
    have hKU_SU : KU ⊆ SU :=
      iUnion₂_subset fun p hp ↦ (hK_sub p hp).trans (subset_biUnion_of_mem hp)
    have hSU_E : SU ⊆ M.E := iUnion₂_subset hS_sub
    let K' : ι → Set α := fun p ↦ S p \ K p
    have hK'_compat : ∀ p ∈ c, ∀ q ∈ c, S p ⊆ S q → K' q ∩ S p = K' p := fun p hp q hq hsub ↦ by
      have h := hcompat p hp q hq hsub; dsimp only [K']; tauto_set
    have hK'_base : ∀ p ∈ c, (M✶ ↾ S p).IsBase (K' p) := fun p hp ↦
      (contractTo_isBase_iff_dual_restrict_isBase (hS_sub p hp) (hK_sub p hp)).1 (hbase p hp)
    have hU' := restrict_isBase_biUnion (M := M✶) (fun _ _ ↦ sdiff_subset)
      (fun p hp ↦ hS_sub p hp) hchain hK'_compat hK'_base
    have hU'_eq : (⋃ p ∈ c, K' p) = SU \ KU := by
      ext x; simp only [K', SU, mem_iUnion, mem_sdiff]
      exact ⟨fun ⟨p, hpc, hxSp, hxKp⟩ ↦ ⟨⟨p, hpc, hxSp⟩, fun hxKU ↦ hxKp
        (hinter p hpc ▸ ⟨hxKU, hxSp⟩)⟩,
        fun ⟨⟨p, hpc, hxSp⟩, hxKU⟩ ↦ ⟨p, hpc, hxSp, fun hxKp ↦ hxKU (mem_biUnion hpc hxKp)⟩⟩
    rw [hU'_eq] at hU'
    exact (contractTo_isBase_iff_dual_restrict_isBase hSU_E hKU_SU).2 hU'
  · dsimp only [hasKind, innerOp] at hkind hbase ⊢
    have : M.Finitary := hkind
    exact restrict_isBase_biUnion hK_sub hS_sub hchain hcompat hbase

end MinorGluing

section CountableClosure

variable {α : Type*}

private def finStep (P : Matroid α) (L X : Set α) : Set α :=
  X ∪ ⋃ x ∈ (X ∩ P.E) \ L, P.fundCircuit x L

private lemma finStep_subset_ground {P : Matroid α} {L X : Set α} (hL : P.IsBase L)
    (hX : X ⊆ P.E) : finStep P L X ⊆ P.E :=
  union_subset hX (iUnion₂_subset fun x hx ↦
    (P.fundCircuit_subset_insert x L).trans (insert_subset hx.1.2 hL.subset_ground))

private lemma finStep_countable {P : Matroid α} [P.Finitary] {L X : Set α} (hL : P.IsBase L)
    (hX : X.Countable) : (finStep P L X).Countable :=
  hX.union ((hX.mono (sdiff_subset.trans inter_subset_left)).biUnion fun _ hx ↦
    (hL.fundCircuit_isCircuit hx.1.2 hx.2).finite.countable)

private lemma finStep_iUnion_subset {P : Matroid α} {L : Set α} (T : ℕ → Set α) :
    finStep P L (⋃ k, T k) ⊆ ⋃ k, finStep P L (T k) := by
  rintro z (hzU | hzC)
  · obtain ⟨k, hzk⟩ := mem_iUnion.1 hzU; exact mem_iUnion.2 ⟨k, Or.inl hzk⟩
  · obtain ⟨x, hxmem, hzC⟩ := mem_iUnion₂.1 hzC
    obtain ⟨k, hxk⟩ := mem_iUnion.1 hxmem.1.1
    exact mem_iUnion.2 ⟨k, Or.inr (mem_biUnion ⟨⟨hxk, hxmem.1.2⟩, hxmem.2⟩ hzC)⟩

private lemma restrict_isBase_of_finStep_subset {P : Matroid α} {L T : Set α}
    (hL : P.IsBase L) (hT : T ⊆ P.E) (hcl : finStep P L T ⊆ T) :
    (P ↾ T).IsBase (L ∩ T) := by
  refine (restrict_indep_iff.2 ⟨hL.indep.inter_right T, inter_subset_right⟩).isBase_of_spanning ?_
  rw [P.restrict_spanning_iff inter_subset_right hT]
  intro x hxT
  by_cases hxL : x ∈ L
  · exact P.mem_closure_of_mem' ⟨hxL, hxT⟩ (hT hxT)
  · have hxmem : x ∈ (T ∩ P.E) \ L := ⟨⟨hxT, hT hxT⟩, hxL⟩
    have hC : P.IsCircuit (P.fundCircuit x L) := hL.fundCircuit_isCircuit (hT hxT) hxL
    have hCT : P.fundCircuit x L ⊆ T :=
      (subset_biUnion_of_mem hxmem).trans (subset_union_right.trans hcl)
    have hCL : P.fundCircuit x L \ {x} ⊆ L ∩ T := fun z hz ↦
      ⟨(P.fundCircuit_subset_insert x L hz.1).resolve_left hz.2, hCT hz.1⟩
    exact P.closure_mono hCL
      (hC.mem_closure_sdiff_singleton_of_mem (P.mem_fundCircuit x L))

private def kindStep (b : Bool) (M : Matroid α) (B X : Set α) : Set α :=
  if b then finStep M B X else finStep M✶ (M.E \ B) X

private lemma kindStep_subset_ground (b : Bool) {M : Matroid α} {B X : Set α}
    (hB : M.IsBase B) (hX : X ⊆ M.E) : kindStep b M B X ⊆ M.E := by
  cases b
  · exact finStep_subset_ground hB.compl_isBase_dual hX
  · exact finStep_subset_ground hB hX

private lemma kindStep_countable {b : Bool} {M : Matroid α} (hkind : hasKind b M) {B X : Set α}
    (hB : M.IsBase B) (hX : X.Countable) : (kindStep b M B X).Countable := by
  cases b
  · have : M.Cofinitary := hkind; exact finStep_countable hB.compl_isBase_dual hX
  · have : M.Finitary := hkind; exact finStep_countable hB hX

private lemma kindStep_iUnion_subset (b : Bool) (M : Matroid α) (B : Set α) (T : ℕ → Set α) :
    kindStep b M B (⋃ k, T k) ⊆ ⋃ k, kindStep b M B (T k) := by
  cases b <;> exact finStep_iUnion_subset T

private lemma innerOp_isBase_of_kindStep_subset (b : Bool) {M : Matroid α} {B T : Set α}
    (hB : M.IsBase B) (hT : T ⊆ M.E) (hcl : kindStep b M B T ⊆ T) :
    (innerOp b M T).IsBase (B ∩ T) := by
  cases b
  · have hdual := restrict_isBase_of_finStep_subset hB.compl_isBase_dual
      (show T ⊆ M✶.E from hT) hcl
    have heq : (M.E \ B) ∩ T = T \ (B ∩ T) := by tauto_set
    rw [heq] at hdual
    exact (contractTo_isBase_iff_dual_restrict_isBase hT inter_subset_right).2 hdual
  · exact restrict_isBase_of_finStep_subset hB hT hcl

private lemma exists_countable_innerOp_isBase {ι : Type*} [Countable ι]
    {bk : ι → Bool} {Mk : ι → Matroid α} {Kk : ι → Set α} {E₀ : Set α} {e : α}
    (hE : ∀ i, (Mk i).E = E₀) (hkind : ∀ i, hasKind (bk i) (Mk i))
    (hK : ∀ i, (Mk i).IsBase (Kk i)) (he : e ∈ E₀) :
    ∃ T ⊆ E₀, e ∈ T ∧ T.Countable ∧ ∀ i, (innerOp (bk i) (Mk i) T).IsBase (Kk i ∩ T) := by
  let comb : Set α → Set α := fun X ↦ X ∪ ⋃ i, kindStep (bk i) (Mk i) (Kk i) X
  let Tseq : ℕ → Set α := Nat.rec {e} fun _ X ↦ comb X
  have hTseq_E : ∀ n, Tseq n ⊆ E₀ := by
    intro n; induction n with
    | zero => exact singleton_subset_iff.2 he
    | succ n ih =>
      exact union_subset ih (iUnion_subset fun i ↦
        (hE i) ▸ kindStep_subset_ground (bk i) (hK i) ((hE i).symm ▸ ih))
  have hTseq_cnt : ∀ n, (Tseq n).Countable := by
    intro n; induction n with
    | zero => exact countable_singleton e
    | succ n ih =>
      exact ih.union (countable_iUnion fun i ↦ kindStep_countable (hkind i) (hK i) ih)
  let T := ⋃ n, Tseq n
  have hTE : T ⊆ E₀ := iUnion_subset hTseq_E
  refine ⟨T, hTE, mem_iUnion.2 ⟨0, mem_singleton e⟩, countable_iUnion hTseq_cnt, fun i ↦ ?_⟩
  have hcl : kindStep (bk i) (Mk i) (Kk i) T ⊆ T :=
    (kindStep_iUnion_subset (bk i) (Mk i) (Kk i) Tseq).trans
      (iUnion_subset fun n ↦ (subset_iUnion _ i).trans
        (subset_union_right.trans (subset_iUnion Tseq (n + 1))))
  exact innerOp_isBase_of_kindStep_subset (bk i) (hK i) ((hE i).symm ▸ hTE) hcl

end CountableClosure

section TransfiniteReduction

variable {α : Type*}

private structure PartialCB (b₀ b₁ : Bool) (M₀ M₁ : Matroid α)
    (bk : Bool × Bool → Bool) (Mk : Bool × Bool → Matroid α) (Bk : Bool × Bool → Set α) where
  S : Set α
  J : Set α
  hJS : J ⊆ S
  hSE : S ⊆ M₀.E
  hJ₀ : (innerOp b₀ M₀ S).IsBase J
  hJ₁ : (innerOp b₁ M₁ S).IsBase J
  hB : ∀ i : Bool × Bool, (innerOp (bk i) (Mk i) S).IsBase (Bk i ∩ S)

/-- **Cantor–Bernstein Common-Base Theorem (Base-Inclusion Form)**: let `M₀` and `M₁` be matroids
on a common ground set `M₀.E = M₁.E`, each of which is finitary or cofinitary. If `B₀, B₀'` are
bases of `M₀` and `B₁, B₁'` are bases of `M₁` such that `B₀ ⊆ B₁` and `B₁' ⊆ B₀'`, then `M₀` and
`M₁` share a common base `B`. -/
theorem exists_common_isBase_of_subset_isBase {M₀ M₁ : Matroid α} {B₀ B₁ B₁' B₀' : Set α}
    (hE : M₀.E = M₁.E) (hM₀ : M₀.Finitary ∨ M₀.Cofinitary) (hM₁ : M₁.Finitary ∨ M₁.Cofinitary)
    (h₀ : M₀.IsBase B₀) (h₁ : M₁.IsBase B₁) (h₀₁ : B₀ ⊆ B₁)
    (h₁' : M₁.IsBase B₁') (h₀' : M₀.IsBase B₀') (h₁₀' : B₁' ⊆ B₀') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨b₀, hk₀⟩ : ∃ b₀ : Bool, hasKind b₀ M₀ :=
    hM₀.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  obtain ⟨b₁, hk₁⟩ : ∃ b₁ : Bool, hasKind b₁ M₁ :=
    hM₁.elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  let bk : Bool × Bool → Bool := fun p ↦ if p.1 then b₀ else b₁
  let Mk : Bool × Bool → Matroid α := fun p ↦ if p.1 then M₀ else M₁
  let Bk : Bool × Bool → Set α := fun p ↦
    if p.1 then (if p.2 then B₀ else B₀') else (if p.2 then B₁ else B₁')
  have hMkE : ∀ i, (Mk i).E = M₀.E := by rintro ⟨_ | _, _⟩ <;> simp [Mk, hE]
  have hMk_kind : ∀ i, hasKind (bk i) (Mk i) := by
    rintro ⟨_ | _, _⟩ <;> dsimp [bk, Mk] <;> assumption
  have hBk_base : ∀ i, (Mk i).IsBase (Bk i) := by
    rintro ⟨_ | _, _ | _⟩ <;> dsimp [Mk, Bk] <;> assumption
  let P := PartialCB b₀ b₁ M₀ M₁ bk Mk Bk
  let rel : P → P → Prop := fun p q ↦ p.S ⊆ q.S ∧ q.J ∩ p.S = p.J
  have hrel_trans : ∀ {p q r : P}, rel p q → rel q r → rel p r := by
    rintro p q r ⟨hpqS, hpqJ⟩ ⟨hqrS, hqrJ⟩
    exact ⟨hpqS.trans hqrS, by
      rw [← hpqJ, ← hqrJ, inter_assoc, inter_eq_self_of_subset_right hpqS]⟩
  have hchains : ∀ c : Set P, IsChain rel c → ∃ ub : P, ∀ p ∈ c, rel p ub := by
    intro c hc
    have hcS : IsChain (fun p q : P ↦ p.S ⊆ q.S) c :=
      fun p hp q hq hpq ↦ (hc hp hq hpq).imp And.left And.left
    have hcompatJ : ∀ p ∈ c, ∀ q ∈ c, p.S ⊆ q.S → q.J ∩ p.S = p.J := by
      intro p hp q hq hsub
      by_cases hpq : p = q
      · subst hpq; exact inter_eq_self_of_subset_left p.hJS
      rcases hc hp hq hpq with h | h
      · exact h.2
      · have hEqS : p.S = q.S := hsub.antisymm h.1
        rw [hEqS, inter_eq_self_of_subset_left q.hJS, ← h.2, ← hEqS,
          inter_eq_self_of_subset_left p.hJS]
    let SU := ⋃ p ∈ c, p.S
    let JU := ⋃ p ∈ c, p.J
    have hinter_eq : ∀ X : Set α, (⋃ p ∈ c, X ∩ p.S) = X ∩ SU := fun X ↦ by ext x; simp [SU]
    have hhub_hB : ∀ i, (innerOp (bk i) (Mk i) SU).IsBase (Bk i ∩ SU) := fun i ↦ by
      rw [← hinter_eq (Bk i)]
      have hSE_i : ∀ p ∈ c, p.S ⊆ (Mk i).E := fun p _ ↦ by rw [hMkE i]; exact p.hSE
      exact innerOp_isBase_biUnion (bk i) (hMk_kind i) (fun _ _ ↦ inter_subset_right)
        hSE_i hcS (fun p _ q _ hsub ↦ by rw [inter_assoc, inter_eq_self_of_subset_right hsub])
        fun p _ ↦ p.hB i
    obtain ⟨hub, hhubS, hhubJ⟩ : ∃ hub : P, hub.S = SU ∧ hub.J = JU :=
      ⟨{
        S := SU
        J := JU
        hJS := iUnion₂_subset fun p hp ↦ p.hJS.trans (subset_biUnion_of_mem hp)
        hSE := iUnion₂_subset fun p _ ↦ p.hSE
        hJ₀ := innerOp_isBase_biUnion b₀ hk₀ (fun p _ ↦ p.hJS) (fun p _ ↦ p.hSE) hcS hcompatJ
          fun p _ ↦ p.hJ₀
        hJ₁ := innerOp_isBase_biUnion b₁ hk₁ (fun p _ ↦ p.hJS) (fun p _ ↦ hE ▸ p.hSE) hcS hcompatJ
          fun p _ ↦ p.hJ₁
        hB := hhub_hB
      }, rfl, rfl⟩
    refine ⟨hub, fun p hp ↦ ⟨hhubS ▸ subset_biUnion_of_mem hp, ?_⟩⟩
    rw [hhubJ]
    refine Subset.antisymm (fun x ⟨hxJU, hxSp⟩ ↦ ?_)
      (subset_inter (subset_biUnion_of_mem hp) p.hJS)
    obtain ⟨q, hqc, hxJq⟩ := mem_iUnion₂.1 hxJU
    by_cases hpq : p = q
    · exact hpq ▸ hxJq
    rcases hc hp hqc hpq with h | h
    · rw [← h.2]; exact ⟨hxJq, hxSp⟩
    · rw [← h.2] at hxJq; exact hxJq.1
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchains hrel_trans
  have hmE : m.S = M₀.E := by
    refine m.hSE.antisymm fun e heE ↦ by_contra fun heS ↦ ?_
    let Mk' : Bool × Bool → Matroid α := fun i ↦ outerOp (bk i) (Mk i) m.S
    let Kk : Bool × Bool → Set α := fun i ↦ Bk i \ m.S
    have hMk'E : ∀ i, (Mk' i).E = M₀.E \ m.S := fun i ↦ by
      rw [outerOp_ground, hMkE i]
    have hKk_base : ∀ i, (Mk' i).IsBase (Kk i) := fun i ↦ by
      have hmSE_i : m.S ⊆ (Mk i).E := by rw [hMkE i]; exact m.hSE
      exact (innerOp_isBase_inter_iff (hBk_base i) hmSE_i).1 (m.hB i)
    obtain ⟨T, hTS, heT, hTcnt, hTB⟩ :=
      exists_countable_innerOp_isBase hMk'E (fun i ↦ hasKind_outerOp (hMk_kind i) m.S)
        hKk_base ⟨heE, heS⟩
    have hTS₁ : T ⊆ M₁.E \ m.S := hE ▸ hTS
    set Q₀ := innerOp b₀ (outerOp b₀ M₀ m.S) T
    set Q₁ := innerOp b₁ (outerOp b₁ M₁ m.S) T
    have hTE₀ : T ⊆ (outerOp b₀ M₀ m.S).E := by rwa [outerOp_ground]
    have hTE₁ : T ⊆ (outerOp b₁ M₁ m.S).E := by rwa [outerOp_ground]
    have hQE : Q₀.E = Q₁.E := by
      rw [innerOp_ground_of_subset b₀ hTE₀, innerOp_ground_of_subset b₁ hTE₁]
    have hQcnt : Q₀.E.Countable := by rwa [innerOp_ground_of_subset b₀ hTE₀]
    have hQ₀_ex : ∃ L₀, Q₀.IsBase L₀ ∧ Q₁.Indep L₀ :=
      ⟨(B₀ \ m.S) ∩ T, hTB (true, true),
        (hTB (false, true)).indep.subset
          (inter_subset_inter_left T (sdiff_subset_sdiff_left h₀₁))⟩
    have hQ₁_ex : ∃ L₁', Q₁.IsBase L₁' ∧ Q₀.Indep L₁' :=
      ⟨(B₁' \ m.S) ∩ T, hTB (false, false),
        (hTB (true, false)).indep.subset
          (inter_subset_inter_left T (sdiff_subset_sdiff_left h₁₀'))⟩
    obtain ⟨K, hKQ₀, hKQ₁⟩ := exists_common_isBase_countable hQE hQcnt
      (hasKind_or (hasKind_innerOp (hasKind_outerOp hk₀ m.S) T))
      (hasKind_or (hasKind_innerOp (hasKind_outerOp hk₁ m.S) T)) hQ₀_ex hQ₁_ex
    have hKT : K ⊆ T := by simpa [Q₀, innerOp_ground_of_subset b₀ hTE₀] using hKQ₀.subset_ground
    have hdj : Disjoint m.S T := (subset_sdiff.1 hTS).2.symm
    have hB_union : ∀ X : Set α, (X ∩ m.S) ∪ ((X \ m.S) ∩ T) = X ∩ (m.S ∪ T) := fun X ↦ by
      ext x; simp only [mem_union, mem_inter_iff, mem_sdiff]
      by_cases hx : x ∈ m.S <;> tauto
    have hq_hB : ∀ i, (innerOp (bk i) (Mk i) (m.S ∪ T)).IsBase (Bk i ∩ (m.S ∪ T)) := fun i ↦ by
      rw [← hB_union (Bk i)]
      have hmSE_i : m.S ⊆ (Mk i).E := by rw [hMkE i]; exact m.hSE
      have hTS_i : T ⊆ (Mk i).E \ m.S := by rw [hMkE i]; exact hTS
      exact innerOp_union_isBase (bk i) hmSE_i hTS_i inter_subset_right
        inter_subset_right (m.hB i) (hTB i)
    obtain ⟨q, hqS, hqJ⟩ : ∃ q : P, q.S = m.S ∪ T ∧ q.J = m.J ∪ K :=
      ⟨{
        S := m.S ∪ T
        J := m.J ∪ K
        hJS := union_subset_union m.hJS hKT
        hSE := union_subset m.hSE (hTS.trans sdiff_subset)
        hJ₀ := innerOp_union_isBase b₀ m.hSE hTS m.hJS hKT m.hJ₀ hKQ₀
        hJ₁ := innerOp_union_isBase b₁ (hE ▸ m.hSE) hTS₁ m.hJS hKT m.hJ₁ hKQ₁
        hB := hq_hB
      }, rfl, rfl⟩
    have hmq : rel m q := by
      refine ⟨hqS ▸ subset_union_left, ?_⟩
      rw [hqJ]
      have hdjK : Disjoint m.S K := hdj.mono_right hKT
      ext x; simp only [mem_inter_iff, mem_union]
      refine ⟨?_, fun hxJ ↦ ⟨Or.inl hxJ, m.hJS hxJ⟩⟩
      rintro ⟨hxJ | hxK, hxS⟩
      · exact hxJ
      · exact False.elim (hdjK.notMem_of_mem_left hxS hxK)
    have hqS_sub : m.S ∪ T ⊆ m.S := hqS ▸ (hm q hmq).1
    exact heS (hqS_sub (Or.inr heT))
  have hJ₀_final : M₀.IsBase m.J := by
    have h := m.hJ₀; rwa [hmE, innerOp_ground_self] at h
  have hJ₁_final : M₁.IsBase m.J := by
    have h := m.hJ₁; rwa [hmE, hE, innerOp_ground_self] at h
  exact ⟨m.J, hJ₀_final, hJ₁_final⟩

/-- **Cantor–Bernstein Common-Base Theorem (Independent-Base Form)**: let `M₀` and `M₁` be
matroids on a common ground set `M₀.E = M₁.E`, each of which is finitary or cofinitary. If `M₀`
admits an `M₁`-independent base and `M₁` admits an `M₀`-independent base, then `M₀` and `M₁`
share a common base. -/
theorem exists_common_isBase_of_finitary_or_cofinitary {M₀ M₁ : Matroid α}
    (hE : M₀.E = M₁.E) (hM₀ : M₀.Finitary ∨ M₀.Cofinitary) (hM₁ : M₁.Finitary ∨ M₁.Cofinitary)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨B₀, hB₀, hB₀_ind⟩ := h₀
  obtain ⟨B₁, hB₁, h₀₁⟩ := hB₀_ind.exists_isBase_superset
  obtain ⟨B₁', hB₁', hB₁'_ind⟩ := h₁
  obtain ⟨B₀', hB₀', h₁₀'⟩ := hB₁'_ind.exists_isBase_superset
  exact exists_common_isBase_of_subset_isBase hE hM₀ hM₁ hB₀ hB₁ h₀₁ hB₁' hB₀' h₁₀'

/-- **Cantor–Bernstein Common-Base Theorem for Finitary Matroids**: if `M₀` and `M₁` are finitary
matroids on the same ground set such that `M₀` has an `M₁`-independent base and `M₁` has an
`M₀`-independent base, then `M₀` and `M₁` share a common base. -/
theorem exists_common_isBase_of_finitary {M₀ M₁ : Matroid α} [M₀.Finitary] [M₁.Finitary]
    (hE : M₀.E = M₁.E) (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀)
    (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B :=
  exists_common_isBase_of_finitary_or_cofinitary hE (.inl ‹_›) (.inl ‹_›) h₀ h₁

/-- **Cantor–Bernstein Common-Base Theorem for Cofinitary Matroids**: if `M₀` and `M₁` are
cofinitary matroids on the same ground set such that `M₀` has an `M₁`-independent base and `M₁`
has an `M₀`-independent base, then `M₀` and `M₁` share a common base. -/
theorem exists_common_isBase_of_cofinitary {M₀ M₁ : Matroid α} [M₀.Cofinitary] [M₁.Cofinitary]
    (hE : M₀.E = M₁.E) (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀)
    (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B :=
  exists_common_isBase_of_finitary_or_cofinitary hE (.inr ‹_›) (.inr ‹_›) h₀ h₁

/-- **Cantor–Bernstein Common-Base Theorem (Finitary–Cofinitary Case)**: if `M₀` is finitary and
`M₁` is cofinitary on the same ground set such that `M₀` has an `M₁`-independent base and `M₁`
has an `M₀`-independent base, then `M₀` and `M₁` share a common base. -/
theorem exists_common_isBase_of_finitary_cofinitary {M₀ M₁ : Matroid α}
    [M₀.Finitary] [M₁.Cofinitary] (hE : M₀.E = M₁.E)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B :=
  exists_common_isBase_of_finitary_or_cofinitary hE (.inl ‹_›) (.inr ‹_›) h₀ h₁

/-- **Cantor–Bernstein Common-Base Theorem (Cofinitary–Finitary Case)**: if `M₀` is cofinitary and
`M₁` is finitary on the same ground set such that `M₀` has an `M₁`-independent base and `M₁`
has an `M₀`-independent base, then `M₀` and `M₁` share a common base. -/
theorem exists_common_isBase_of_cofinitary_finitary {M₀ M₁ : Matroid α}
    [M₀.Cofinitary] [M₁.Finitary] (hE : M₀.E = M₁.E)
    (h₀ : ∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) (h₁ : ∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') :
    ∃ B, M₀.IsBase B ∧ M₁.IsBase B :=
  exists_common_isBase_of_finitary_or_cofinitary hE (.inr ‹_›) (.inl ‹_›) h₀ h₁

end TransfiniteReduction

/-! ### 4. Common Bases on Aharoni Waves -/

section WaveCommonBase

variable {α : Type*} {M N : Matroid α} {W : Set α}

/-- **Wave Common-Base Theorem**: if each of `M` and `N` is finitary or cofinitary and
`M.HasWaveCondition N` holds, then for every `(M, N)`-wave `W`, the restriction `M ↾ W` and the
contraction `N.contractTo W` share a common base. -/
theorem HasWaveCondition.exists_common_isBase_of_isWave (hM : M.Finitary ∨ M.Cofinitary)
    (hN : N.Finitary ∨ N.Cofinitary) (hcond : M.HasWaveCondition N) (hW : M.IsWave N W) :
    ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).IsBase B := by
  have hEW : (M ↾ W).E = (N.contractTo W).E := by
    rw [restrict_ground_eq, contractTo_ground_of_subset hW.subset_ground_right]
  have hMW : (M ↾ W).Finitary ∨ (M ↾ W).Cofinitary := by
    rcases hM with h | h
    · exact Or.inl inferInstance
    · exact Or.inr inferInstance
  have hNW : (N.contractTo W).Finitary ∨ (N.contractTo W).Cofinitary := by
    rcases hN with h | h
    · exact Or.inl inferInstance
    · exact Or.inr inferInstance
  exact exists_common_isBase_of_finitary_or_cofinitary hEW hMW hNW
    hW.exists_isBase_indep (hcond.exists_isBase_indep hW)

/-- Finitary specialization of `Matroid.HasWaveCondition.exists_common_isBase_of_isWave`. -/
theorem HasWaveCondition.exists_common_isBase_of_isWave_of_finitary [M.Finitary] [N.Finitary]
    (hcond : M.HasWaveCondition N) (hW : M.IsWave N W) :
    ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).IsBase B :=
  hcond.exists_common_isBase_of_isWave (.inl ‹_›) (.inl ‹_›) hW

/-- Cofinitary specialization of `Matroid.HasWaveCondition.exists_common_isBase_of_isWave`. -/
theorem HasWaveCondition.exists_common_isBase_of_isWave_of_cofinitary
    [M.Cofinitary] [N.Cofinitary] (hcond : M.HasWaveCondition N) (hW : M.IsWave N W) :
    ∃ B, (M ↾ W).IsBase B ∧ (N.contractTo W).IsBase B :=
  hcond.exists_common_isBase_of_isWave (.inr ‹_›) (.inr ‹_›) hW

/-- Under `M.HasWaveCondition N`, when each of `M` and `N` is finitary or cofinitary, the
restriction `M ↾ M.maxWave N` and contraction `N.contractTo (M.maxWave N)` share a common base. -/
theorem HasWaveCondition.exists_common_isBase_maxWave (hM : M.Finitary ∨ M.Cofinitary)
    (hN : N.Finitary ∨ N.Cofinitary) (hcond : M.HasWaveCondition N) :
    ∃ B, (M ↾ M.maxWave N).IsBase B ∧ (N.contractTo (M.maxWave N)).IsBase B :=
  hcond.exists_common_isBase_of_isWave hM hN (M.maxWave_isWave N)

/-- Finitary specialization of `Matroid.HasWaveCondition.exists_common_isBase_maxWave`: for
finitary matroids `M` and `N` satisfying `M.HasWaveCondition N`, `M ↾ M.maxWave N` and
`N.contractTo (M.maxWave N)` share a common base. -/
theorem HasWaveCondition.exists_common_isBase_maxWave_of_finitary [M.Finitary] [N.Finitary]
    (hcond : M.HasWaveCondition N) :
    ∃ B, (M ↾ M.maxWave N).IsBase B ∧ (N.contractTo (M.maxWave N)).IsBase B :=
  hcond.exists_common_isBase_maxWave (.inl ‹_›) (.inl ‹_›)

/-- Cofinitary specialization of `Matroid.HasWaveCondition.exists_common_isBase_maxWave`. -/
theorem HasWaveCondition.exists_common_isBase_maxWave_of_cofinitary [M.Cofinitary] [N.Cofinitary]
    (hcond : M.HasWaveCondition N) :
    ∃ B, (M ↾ M.maxWave N).IsBase B ∧ (N.contractTo (M.maxWave N)).IsBase B :=
  hcond.exists_common_isBase_maxWave (.inr ‹_›) (.inr ‹_›)

end WaveCommonBase

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on any `[Nontrivial α]`: there exist distinct finitary (and cofinitary)
matroids `M₀ ≠ M₁` on a common nonempty ground set satisfying both mutual independent-base
hypotheses and sharing a nonempty common base. -/
theorem exists_common_isBase_ne_of_finitary {α : Type*} [Nontrivial α] :
    ∃ M₀ M₁ : Matroid α, M₀.Finitary ∧ M₁.Finitary ∧ M₀.E.Nonempty ∧ M₀.E = M₁.E ∧ M₀ ≠ M₁ ∧
      (∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) ∧ (∃ B₁', M₁.IsBase B₁' ∧ M₀.Indep B₁') ∧
      (∃ B, B.Nonempty ∧ M₀.IsBase B ∧ M₁.IsBase B) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M₀ : Matroid α := unifOn E 1
  let M₁ : Matroid α := uniqueBaseOn {a} E
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.2 (mem_insert a {b})
  have hbE : ({b} : Set α) ⊆ E := singleton_subset_iff.2 (mem_insert_of_mem a (mem_singleton b))
  have h1le : (1 : ℕ∞) ≤ E.encard := by rw [encard_pair hab]; exact one_le_two
  have hBa₀ : M₀.IsBase {a} := (unifOn_isBase_iff_of_le h1le).2 ⟨haE, by simp⟩
  have hBa₁ : M₁.IsBase {a} := (uniqueBaseOn_isBase_iff haE).2 rfl
  have hne : M₀ ≠ M₁ := fun heq ↦ by
    have hb_ind₁ : M₁.Indep {b} := heq ▸ unifOn_indep_iff.2 ⟨hbE, by simp⟩
    rw [uniqueBaseOn_indep_iff haE, singleton_subset_iff, mem_singleton_iff] at hb_ind₁
    exact hab hb_ind₁.symm
  exact ⟨M₀, M₁, inferInstance, inferInstance, ⟨a, mem_insert a {b}⟩,
    rfl, hne,
    ⟨{a}, hBa₀, hBa₁.indep⟩, ⟨{a}, hBa₁, hBa₀.indep⟩,
    ⟨{a}, singleton_nonempty a, hBa₀, hBa₁⟩⟩

/-- Negative sharpness witness on any `[Nontrivial α]`: one-sided existence of an `M₁`-independent
base of `M₀` for finitary (and cofinitary) matroids on a common ground set does not suffice to
guarantee a common base without the reverse hypothesis. -/
theorem exists_isBase_indep_not_exists_common_isBase {α : Type*} [Nontrivial α] :
    ∃ M₀ M₁ : Matroid α, M₀.Finitary ∧ M₁.Finitary ∧ M₀.Cofinitary ∧ M₁.Cofinitary ∧
      M₀.E = M₁.E ∧ (∃ B₀, M₀.IsBase B₀ ∧ M₁.Indep B₀) ∧ ¬ ∃ B, M₀.IsBase B ∧ M₁.IsBase B := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let E : Set α := {a, b}
  let M₀ : Matroid α := unifOn E 1
  let M₁ : Matroid α := freeOn E
  have hEfin : E.Finite := (finite_singleton b).insert a
  have : M₀.Finite := ⟨hEfin⟩
  have : M₁.Finite := ⟨hEfin⟩
  have haE : ({a} : Set α) ⊆ E := singleton_subset_iff.2 (mem_insert a {b})
  have h1le : (1 : ℕ∞) ≤ E.encard := by rw [encard_pair hab]; exact one_le_two
  have hBa₀ : M₀.IsBase {a} := (unifOn_isBase_iff_of_le h1le).2 ⟨haE, by simp⟩
  refine ⟨M₀, M₁, inferInstance, inferInstance, inferInstance, inferInstance, rfl,
    ⟨{a}, hBa₀, freeOn_indep haE⟩, ?_⟩
  rintro ⟨B, hB₀, hB₁⟩
  rw [freeOn_isBase_iff] at hB₁; subst hB₁
  rw [unifOn_isBase_iff_of_le h1le, encard_pair hab] at hB₀
  exact (by decide : (2 : ℕ∞) ≠ 1) hB₀.2

/-- Infinite Cantor–Bernstein sharpness witness on `ℕ × ℕ`: there exist finitary matroids `M₀` and
`M₁` on `Set.univ` with bases `B₀, B₀'` of `M₀` and `B₁, B₁'` of `M₁` satisfying strict inclusions
`B₀ ⊂ B₁` and `B₁' ⊂ B₀'`, together with an explicit common base of `M₀` and `M₁`. -/
theorem exists_ssubset_isBase_common_isBase :
    ∃ (M₀ M₁ : Matroid (ℕ × ℕ)) (B₀ B₁ B₁' B₀' B : Set (ℕ × ℕ)),
      M₀.Finitary ∧ M₁.Finitary ∧ M₀.E = M₁.E ∧
      M₀.IsBase B₀ ∧ M₁.IsBase B₁ ∧ B₀ ⊂ B₁ ∧
      M₁.IsBase B₁' ∧ M₀.IsBase B₀' ∧ B₁' ⊂ B₀' ∧
      M₀.IsBase B ∧ M₁.IsBase B := by
  let M₀ : Matroid (ℕ × ℕ) := Matroid.sum' (fun _ : ℕ ↦ unifOn (univ : Set ℕ) 1)
  let M₁ : Matroid (ℕ × ℕ) := M₀.mapEquiv (Equiv.prodComm ℕ ℕ)
  have hfin₀ : M₀.Finitary := Finitary.sum' fun _ ↦ inferInstance
  have hfin₁ : M₁.Finitary := inferInstance
  have h1le : (1 : ℕ∞) ≤ (univ : Set ℕ).encard := by simp
  have hM₀E : M₀.E = univ := by ext ⟨i, j⟩; simp [M₀]
  have hM₁E : M₁.E = univ := by ext ⟨i, j⟩; simp [M₁, hM₀E]
  let B₀ : Set (ℕ × ℕ) := {p | p.2 = p.1 + 1}
  let B₁ : Set (ℕ × ℕ) := insert (0, 0) B₀
  let B₁' : Set (ℕ × ℕ) := {p | p.1 = p.2 + 1}
  let B₀' : Set (ℕ × ℕ) := insert (0, 0) B₁'
  let B : Set (ℕ × ℕ) := {p | p.1 = p.2}
  have hB₀ : M₀.IsBase B₀ := by
    rw [sum'_isBase_iff]; intro i
    have hpre : Prod.mk i ⁻¹' B₀ = {i + 1} := by ext j; simp [B₀]
    rw [hpre, unifOn_isBase_iff_of_le h1le]; exact ⟨subset_univ _, by simp⟩
  have hB₀' : M₀.IsBase B₀' := by
    rw [sum'_isBase_iff]; intro i
    cases i with
    | zero =>
      have hpre : Prod.mk 0 ⁻¹' B₀' = {0} := by ext j; simp [B₀', B₁']
      rw [hpre, unifOn_isBase_iff_of_le h1le]; exact ⟨subset_univ _, by simp⟩
    | succ k =>
      have hpre : Prod.mk (k + 1) ⁻¹' B₀' = {k} := by ext j; simp [B₀', B₁', eq_comm]
      rw [hpre, unifOn_isBase_iff_of_le h1le]; exact ⟨subset_univ _, by simp⟩
  have hB₁' : M₁.IsBase B₁' := by
    rw [mapEquiv_isBase_iff, Equiv.image_eq_preimage_symm, Equiv.symm_symm]
    have hpre : Equiv.prodComm ℕ ℕ ⁻¹' B₁' = B₀ := by ext ⟨i, j⟩; simp [B₀, B₁']
    rwa [hpre]
  have hB₁ : M₁.IsBase B₁ := by
    rw [mapEquiv_isBase_iff, Equiv.image_eq_preimage_symm, Equiv.symm_symm]
    have hpre : Equiv.prodComm ℕ ℕ ⁻¹' B₁ = B₀' := by ext ⟨i, j⟩; simp [B₁, B₀, B₀', B₁', and_comm]
    rwa [hpre]
  have hB_M₀ : M₀.IsBase B := by
    rw [sum'_isBase_iff]; intro i
    have hpre : Prod.mk i ⁻¹' B = {i} := by ext j; simp [B, eq_comm]
    rw [hpre, unifOn_isBase_iff_of_le h1le]; exact ⟨subset_univ _, by simp⟩
  have hB_M₁ : M₁.IsBase B := by
    rw [mapEquiv_isBase_iff, Equiv.image_eq_preimage_symm, Equiv.symm_symm]
    have hpre : Equiv.prodComm ℕ ℕ ⁻¹' B = B := by ext ⟨i, j⟩; simp [B, eq_comm]
    rwa [hpre]
  exact ⟨M₀, M₁, B₀, B₁, B₁', B₀', B, hfin₀, hfin₁, hM₀E.trans hM₁E.symm,
    hB₀, hB₁, ssubset_insert (by simp [B₀]),
    hB₁', hB₀', ssubset_insert (by simp [B₁']), hB_M₀, hB_M₁⟩

end Witnesses

end Matroid
