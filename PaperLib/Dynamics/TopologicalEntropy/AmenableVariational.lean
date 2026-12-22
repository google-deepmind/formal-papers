module

public import PaperLib.Dynamics.TopologicalEntropy.AmenableFoelner
public import PaperLib.Dynamics.TopologicalEntropy.GroupAction

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Variational Principle for Amenable Group Actions

Full Variational Principle (Goodwyn, Misiurewicz, Ollagnier–Pinchon, Kerr–Li) for continuous
actions of discrete groups along Følner sequences on compact nonempty Borel metric spaces,
including the infinite-entropy case `h_top(G ↷ X) = ⊤`.

## Main declarations

- `MeasureTheory.amenablePartitionEntropy_piFin`: product scaling of amenable dynamical partition
  entropy on `(Fin m → X, ν^{⊗ m})`.
- `Dynamics.amenableKSEntropy_le_actionCoverEntropy`: Goodwyn upper variational bound
  `h_ν(G ↷ X) ≤ h_top(G ↷ X)` along Følner sequences on compact metric spaces.
- `Dynamics.exists_smulInvariantMeasure_amenableKSEntropy_ge_of_lt_actionCoverEntropy`:
  Misiurewicz–Ollagnier–Pinchon lower variational bound producing a `G`-invariant Borel probability
  measure `ν` with `ENNReal.ofReal α ≤ h_ν(G ↷ X)` whenever `α < h_top(G ↷ X)`.
- `Dynamics.variationalPrinciple_actionCoverEntropy_metric`: Amenable Variational Principle
  `h_top(G ↷ X) = ⨆ ν, h_ν(G ↷ X)` along Følner sequences on compact nonempty Borel metric spaces.

## References

* Junhao Chen, Jie Zou, *The Borel Distinguishing Number of Schreier Graphs*, arXiv:2609.15003
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ENNReal EReal Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Pointwise symmDiff Topology Uniformity

private lemma sum_erase_empty_image_var {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

private lemma partitionEntropy_ofFibers_var {X κ : Type*} [MeasurableSpace X] [Fintype κ]
    (μ : Measure X) (g : X → κ) :
    partitionEntropy μ (Finpartition.ofFibers g) =
      ∑ w : κ, Real.negMulLog (μ.real (g ⁻¹' {w})) := by
  classical
  rw [partitionEntropy_def, show (Finpartition.ofFibers g).parts =
      (Finset.univ.image fun w : κ ↦ g ⁻¹' {w}).erase ∅ by
    ext B; simp only [Finpartition.mem_ofFibers_parts, mem_erase, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, h⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, h ▸ rfl⟩, g x, h⟩, ?_⟩
    rintro ⟨hB, w, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
    exact ⟨x, by simpa using hx ▸ rfl⟩]
  exact sum_erase_empty_image_var Finset.univ (fun w : κ ↦ g ⁻¹' {w})
    (fun _ _ _ _ hne ↦ (Set.disjoint_singleton.mpr hne).preimage g) _ (by simp [Measure.real])

private lemma sum_negMulLog_prod_fin_var {α : Type*} [Fintype α] {w : α → ℝ}
    (hw : ∑ a : α, w a = 1) (n : ℕ) :
    ∑ u : Fin n → α, Real.negMulLog (∏ i : Fin n, w (u i)) =
      (n : ℝ) * ∑ a : α, Real.negMulLog (w a) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ α), Fintype.sum_prod_type]
    have hstep (a : α) (u : Fin n → α) :
        Real.negMulLog (∏ i : Fin (n + 1), w (Fin.consEquiv (fun _ ↦ α) (a, u) i)) =
          (∏ i : Fin n, w (u i)) * Real.negMulLog (w a) +
            w a * Real.negMulLog (∏ i : Fin n, w (u i)) :=
      (congrArg Real.negMulLog <| by
        rw [← Fin.prod_cons]; exact prod_congr rfl fun i _ ↦ Fin.cases rfl (fun _ ↦ rfl) i).trans
        (Real.negMulLog_mul _ _)
    have hp1 : ∑ u : Fin n → α, ∏ i : Fin n, w (u i) = 1 := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ w a)]; simp [hw]
    simp_rw [hstep, sum_add_distrib, ← sum_mul, hp1, one_mul, ← mul_sum, ← sum_mul, hw, one_mul,
      ih, Nat.cast_add, Nat.cast_one]; ring

private lemma log_nat_eq_ereal_var {k : ℕ} (hk : 0 < k) :
    ENNReal.log (k : ℝ≥0∞) = (Real.log k : EReal) := by
  rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k),
    ENNReal.toReal_natCast]

private lemma count_finset_ne_var {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : Finset G} (hF : F.Nonempty) :
    ¬ ((Measure.count : Measure G) (F : Set G) = 0 ∨
      (Measure.count : Measure G) (F : Set G) = ⊤) := by
  rw [Measure.count_apply_finset]
  exact not_or.mpr ⟨Nat.cast_ne_zero.mpr hF.card_pos.ne', ENNReal.natCast_ne_top _⟩

namespace Dynamics

section AmenableVariationalUpper

private lemma eq_of_forall_subset_preimage_groupRef {G X : Type*} [Group G] [MulAction G X]
    {Q : Finpartition (Set.univ : Set X)} :
    ∀ (E : Finset G) {D₁ D₂ : Set X},
      D₁ ∈ (Q.groupRefinement E).parts → D₂ ∈ (Q.groupRefinement E).parts →
      (∀ g ∈ E, ∃ B ∈ Q.parts, D₁ ⊆ (g • ·) ⁻¹' B ∧ D₂ ⊆ (g • ·) ⁻¹' B) → D₁ = D₂ := by
  classical
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro D₁ D₂ hD₁ hD₂ _
    rw [Finpartition.groupRefinement_empty] at hD₁ hD₂
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD₁)).trans
      (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD₂)).symm
  | insert g E hg ih =>
    intro D₁ D₂ hD₁ hD₂ hall
    rw [Finpartition.groupRefinement_insert, Finpartition.parts_inf, Set.bot_eq_empty,
      Finset.mem_erase, Finset.mem_image] at hD₁ hD₂
    obtain ⟨h1ne, ⟨A₁, C₁⟩, hAC₁, rfl⟩ := hD₁
    obtain ⟨hA₁, hC₁⟩ := Finset.mem_product.mp hAC₁
    obtain ⟨h2ne, ⟨A₂, C₂⟩, hAC₂, rfl⟩ := hD₂
    obtain ⟨hA₂, hC₂⟩ := Finset.mem_product.mp hAC₂
    obtain ⟨x₁, hx₁A, hx₁C⟩ := Set.ne_empty_iff_nonempty.mp h1ne
    obtain ⟨x₂, hx₂A, hx₂C⟩ := Set.ne_empty_iff_nonempty.mp h2ne
    have hA_eq : A₁ = A₂ := by
      obtain ⟨B, hB, h1B, h2B⟩ := hall g (Finset.mem_insert_self g E)
      obtain ⟨_, B₁, hB₁, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA₁
      obtain ⟨_, B₂, hB₂, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA₂
      have heq₁ : B₁ = B := by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hB₁ hB h)
        hx₁A (h1B ⟨hx₁A, hx₁C⟩)
      have heq₂ : B₂ = B := by_contra fun h ↦ Set.disjoint_left.mp (Q.disjoint hB₂ hB h)
        hx₂A (h2B ⟨hx₂A, hx₂C⟩)
      rw [heq₁, heq₂]
    have hC_eq : C₁ = C₂ := ih hC₁ hC₂ fun h hh ↦ by
      obtain ⟨B, hB, h1B, h2B⟩ := hall h (Finset.mem_insert_of_mem hh)
      obtain ⟨B₁, hB₁, h1⟩ := Q.groupRefinement_le_preimage hh hC₁
      obtain ⟨_, B₁', hB₁', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB₁
      obtain ⟨B₂, hB₂, h2⟩ := Q.groupRefinement_le_preimage hh hC₂
      obtain ⟨_, B₂', hB₂', rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hB₂
      have heq₁ : B₁' = B := by_contra fun hne ↦ Set.disjoint_left.mp (Q.disjoint hB₁' hB hne)
        (h1 hx₁C) (h1B ⟨hx₁A, hx₁C⟩)
      have heq₂ : B₂' = B := by_contra fun hne ↦ Set.disjoint_left.mp (Q.disjoint hB₂' hB hne)
        (h2 hx₂C) (h2B ⟨hx₂A, hx₂C⟩)
      exact ⟨B, hB, heq₁ ▸ h1, heq₂ ▸ h2⟩
    rw [hA_eq, hC_eq]

private lemma card_groupRefinement_le_subcover_mul_two_pow {G X : Type*} [Group G] [MulAction G X]
    {S : Finset (Set X)} {K : Set X → Set X} {B₀ : Set X} (hB₀ : B₀ = (⋃ A ∈ S, K A)ᶜ)
    (hK_disj : ∀ A₁ ∈ S, ∀ A₂ ∈ S, A₁ ≠ A₂ → Disjoint (K A₁) (K A₂))
    {Q : Finpartition (Set.univ : Set X)} (hQ_sub : ∀ B ∈ Q.parts, B = B₀ ∨ ∃ A ∈ S, B = K A)
    {Gcov : Finset (Set X)} {E : Finset G} (hEne : E.Nonempty)
    (hG_sub : (Gcov : Set (Set X)) ⊆
      actionDynSetCover (E : Set G) ((fun A ↦ K A ∪ B₀) '' (S : Set (Set X))))
    (hG_cov : Set.univ ⊆ ⋃ M ∈ Gcov, M) :
    (Q.groupRefinement E).parts.card ≤ Gcov.card * 2 ^ E.card := by
  classical
  let Pparts := (Q.groupRefinement E).parts
  have hM_le : ∀ M ∈ Gcov, (Pparts.filter fun D ↦ (D ∩ M).Nonempty).card ≤ 2 ^ E.card := by
    intro M hMG
    obtain ⟨U, hU_mem, rfl⟩ :=
      (mem_actionDynSetCover_of_nonempty (show (E : Set G).Nonempty from hEne)).mp (hG_sub hMG)
    choose A hAP hUA using fun g : E ↦ hU_mem g
    let filt := Pparts.filter fun D ↦ (D ∩ ⋂ g : E, (fun x ↦ (g : G) • x) ⁻¹' U g).Nonempty
    let code : Set X → E → Bool := fun D g ↦ decide (D ⊆ (fun x ↦ (g : G) • x) ⁻¹' B₀)
    have hinj : Set.InjOn code (filt : Set (Set X)) := by
      intro D₁ hD₁ D₂ hD₂ hcode
      obtain ⟨hD₁p, x₁, hx₁D, hx₁M⟩ := Finset.mem_filter.mp hD₁
      obtain ⟨hD₂p, x₂, hx₂D, hx₂M⟩ := Finset.mem_filter.mp hD₂
      refine eq_of_forall_subset_preimage_groupRef E hD₁p hD₂p fun g hg ↦ ?_
      let gf : E := ⟨g, hg⟩
      have hstep : ∀ (D : Set X) (x : X), D ∈ Pparts → x ∈ D →
          x ∈ ⋂ j : E, (fun y ↦ (j : G) • y) ⁻¹' U j →
          (D ⊆ (g • ·) ⁻¹' B₀ ∧ B₀ ∈ Q.parts) ∨
            (¬ D ⊆ (g • ·) ⁻¹' B₀ ∧ D ⊆ (g • ·) ⁻¹' K (A gf) ∧ K (A gf) ∈ Q.parts) := by
        intro D x hDp hxD hxM
        obtain ⟨B, hBQ, hDB⟩ := Q.groupRefinement_le_preimage hg hDp
        obtain ⟨_, B', hB'Q, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hBQ
        have hxB : g • x ∈ B' := hDB hxD
        have hxU : g • x ∈ K (A gf) ∪ B₀ := by
          have := Set.mem_iInter.mp hxM gf
          rwa [Set.mem_preimage, ← hUA gf] at this
        rcases hQ_sub B' hB'Q with rfl | ⟨A', hA', rfl⟩
        · exact Or.inl ⟨hDB, hB'Q⟩
        · have hA'eq : A' = A gf := by
            rcases hxU with hxK | hxB₀
            · exact by_contra fun hne ↦ Set.disjoint_left.mp
                (hK_disj A' hA' (A gf) (hAP gf) hne) hxB hxK
            · rw [hB₀] at hxB₀; exact False.elim (hxB₀ (Set.mem_iUnion₂.mpr ⟨A', hA', hxB⟩))
          subst hA'eq
          refine Or.inr ⟨fun hsub ↦ ?_, hDB, hB'Q⟩
          have hxB₀ := hsub hxD; rw [hB₀] at hxB₀
          exact hxB₀ (Set.mem_iUnion₂.mpr ⟨A gf, hAP gf, hxB⟩)
      have hbit : decide (D₁ ⊆ (fun x ↦ (gf : G) • x) ⁻¹' B₀) =
          decide (D₂ ⊆ (fun x ↦ (gf : G) • x) ⁻¹' B₀) := congrFun hcode gf
      have hiff : D₁ ⊆ (g • ·) ⁻¹' B₀ ↔ D₂ ⊆ (g • ·) ⁻¹' B₀ := by simpa [gf] using hbit
      rcases hstep D₁ x₁ hD₁p hx₁D hx₁M with ⟨h1B, hB₀Q⟩ | ⟨h1n, h1K, hKQ⟩
      · exact ⟨B₀, hB₀Q, h1B, hiff.mp h1B⟩
      · rcases hstep D₂ x₂ hD₂p hx₂D hx₂M with ⟨h2B, _⟩ | ⟨_, h2K, _⟩
        · exact absurd (hiff.mpr h2B) h1n
        · exact ⟨K (A gf), hKQ, h1K, h2K⟩
    exact (Finset.card_le_card_of_injOn code (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      hinj).trans_eq (by simp)
  have hsub : Pparts ⊆ Gcov.biUnion fun M ↦ Pparts.filter fun D ↦ (D ∩ M).Nonempty := by
    intro D hD
    obtain ⟨x, hxD⟩ := Set.ne_empty_iff_nonempty.mp ((Q.groupRefinement E).ne_bot hD)
    obtain ⟨M, hMG, hxM⟩ := Set.mem_iUnion₂.mp (hG_cov (Set.mem_univ x))
    exact Finset.mem_biUnion.mpr ⟨M, hMG, Finset.mem_filter.mpr ⟨hD, ⟨x, hxD, hxM⟩⟩⟩
  calc Pparts.card ≤ ∑ M ∈ Gcov, (Pparts.filter fun D ↦ (D ∩ M).Nonempty).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _M ∈ Gcov, 2 ^ E.card := Finset.sum_le_sum hM_le
    _ = Gcov.card * 2 ^ E.card := by simp

private lemma sum_parts_inf_var {X M : Type*} [AddCommMonoid M]
    (P Q : Finpartition (Set.univ : Set X)) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ C ∈ (P ⊓ Q).parts, g C = ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  classical
  rw [Finpartition.parts_inf, Set.bot_eq_empty, sum_erase_empty_image_var (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ by
      rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
      · exact (P.disjoint (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1 h1).mono
          Set.inter_subset_left Set.inter_subset_left
      · exact (Q.disjoint (Finset.mem_product.mp h₁).2 (Finset.mem_product.mp h₂).2
          fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right)
    g hg, ← Finset.sum_product']

private lemma condPartitionEntropy_le_measureReal_mul_log_card_var {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]
    {P Q : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    {B₀ : Set X} (hcov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B ⊆ B₀) :
    MeasureTheory.condPartitionEntropy ν P Q ≤ ν.real B₀ * Real.log (P.parts.card : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < P.parts.card := Nat.cast_pos.mpr
    (P.parts_nonempty (Set.ne_empty_iff_nonempty.mpr
      ⟨(MeasureTheory.nonempty_of_isProbabilityMeasure ν).some, Set.mem_univ _⟩)).card_pos
  have hlog_nn : 0 ≤ Real.log (P.parts.card : ℝ) := Real.log_natCast_nonneg _
  rw [MeasureTheory.condPartitionEntropy_def, MeasureTheory.partitionEntropy_def,
    MeasureTheory.partitionEntropy_def, sum_parts_inf_var P Q _ (by simp), Finset.sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) :
      ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B)) - Real.negMulLog (ν.real B) ≤
        if B ⊆ B₀ then ν.real B * Real.log (P.parts.card : ℝ) else 0 := by
    have hsum_inter : ∑ A ∈ P.parts, ν.real (A ∩ B) = ν.real B := by
      have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
        simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
      have hu : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm
        (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)
        fun x hx ↦ let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
          Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hx⟩
      conv_rhs => rw [← hu]
      exact (measureReal_biUnion_finset (μ := ν) (f := fun A ↦ A ∩ B)
        (fun _ h₁ _ h₂ hne ↦
          (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
        (fun A hA ↦ (hP A hA).inter (hQ B hB))).symm
    by_cases hB0 : ν.real B = 0
    · have hAB0 (A : Set X) : ν.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := ν) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [Finset.sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero],
        hB0, Real.negMulLog_zero, sub_zero, zero_mul, ite_self]
    · have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (ν.real (A ∩ B)) =
          (ν.real (A ∩ B) / ν.real B) * Real.negMulLog (ν.real B) +
            ν.real B * Real.negMulLog (ν.real (A ∩ B) / ν.real B) := by
        conv_lhs => rw [show ν.real (A ∩ B) = ν.real B * (ν.real (A ∩ B) / ν.real B) from
          (mul_div_cancel₀ _ hB0).symm]
        exact Real.negMulLog_mul _ _
      have hdiff_eq : ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B)) - Real.negMulLog (ν.real B) =
          ν.real B * ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B) / ν.real B) := by
        rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          hsum_inter, div_self hB0, one_mul, ← Finset.mul_sum]; ring
      rw [hdiff_eq]
      split_ifs with hsub
      · have hw_mem : ∀ A ∈ P.parts, ν.real (A ∩ B) / ν.real B ∈ Set.Ici (0 : ℝ) := fun _ _ ↦
          _root_.div_nonneg measureReal_nonneg measureReal_nonneg
        have hj := Real.concaveOn_negMulLog.le_map_sum
          (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
          (by rw [Finset.sum_const, _root_.nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
          hw_mem
        simp only [smul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div] at hj
        rw [hsum_inter, div_self hB0, mul_one, Real.negMulLog, Real.log_inv, mul_neg, neg_mul,
          neg_neg] at hj
        have hsum_le : ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B) / ν.real B) ≤
            Real.log (P.parts.card : ℝ) :=
          (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hj
        exact mul_le_mul_of_nonneg_left hsum_le measureReal_nonneg
      · obtain ⟨A₀, hA₀, hBA⟩ := (hcov B hB).resolve_right hsub
        have hzero : ∀ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B) / ν.real B) = 0 := fun A hA ↦ by
          by_cases heq : A = A₀
          · subst heq
            rw [Set.inter_eq_self_of_subset_right hBA, div_self hB0, Real.negMulLog_one]
          · have hinter : A ∩ B = ∅ := Set.disjoint_iff_inter_eq_empty.mp
              ((P.disjoint hA hA₀ heq).mono_right hBA)
            rw [hinter, measureReal_empty, _root_.zero_div, Real.negMulLog_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero]
  calc ∑ B ∈ Q.parts, ∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B)) -
          ∑ B ∈ Q.parts, Real.negMulLog (ν.real B)
      = ∑ B ∈ Q.parts, (∑ A ∈ P.parts, Real.negMulLog (ν.real (A ∩ B)) -
          Real.negMulLog (ν.real B)) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ ∑ B ∈ Q.parts, if B ⊆ B₀ then ν.real B * Real.log (P.parts.card : ℝ) else 0 :=
        Finset.sum_le_sum hterm
    _ = (∑ B ∈ Q.parts.filter (· ⊆ B₀), ν.real B) * Real.log (P.parts.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_mul]
    _ ≤ ν.real B₀ * Real.log (P.parts.card : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        rw [← measureReal_biUnion_finset (μ := ν) (f := fun B ↦ B)
          (fun _ h₁ _ h₂ hne ↦ Q.disjoint (Finset.mem_filter.mp h₁).1
            (Finset.mem_filter.mp h₂).1 hne)
          (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1)]
        exact measureReal_mono (Set.iUnion₂_subset fun B hB ↦ (Finset.mem_filter.mp hB).2)
          (measure_ne_top ν _)

private lemma exists_compact_inner_partition_local
    {X : Type*} [TopologicalSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Set X → Set X) (Q : Finpartition (Set.univ : Set X)),
      (∀ A₁ ∈ P.parts, ∀ A₂ ∈ P.parts, A₁ ≠ A₂ → Disjoint (K A₁) (K A₂)) ∧
      (∀ B ∈ Q.parts, B = (⋃ A ∈ P.parts, K A)ᶜ ∨ ∃ A ∈ P.parts, B = K A) ∧
      (∀ B ∈ Q.parts, MeasurableSet B) ∧
      IsOpenCover (Set.univ : Set X)
        ((fun A ↦ K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ) '' (P.parts : Set (Set X))) ∧
      condPartitionEntropy ν P Q ≤ ε := by
  classical
  let p : ℕ := P.parts.card
  let δ : ℝ := ε / ((p : ℝ) * (Real.log p + 1) + 1)
  have hδ_pos : 0 < δ := by have := Real.log_natCast_nonneg p; positivity
  have hK_ex : ∀ A ∈ P.parts,
      ∃ K ⊆ A, IsCompact K ∧ ν (A \ K) < ENNReal.ofReal δ := fun A hA ↦
    (hP A hA).exists_isCompact_sdiff_lt (measure_ne_top ν A) (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  let K : Set X → Set X := fun A ↦ if hA : A ∈ P.parts then (hK_ex A hA).choose else ∅
  have hK_sub : ∀ A ∈ P.parts, K A ⊆ A := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.1
  have hK_closed : ∀ A ∈ P.parts, IsClosed (K A) := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.2.1.isClosed
  have hK_diff : ∀ A ∈ P.parts, ν (A \ K A) < ENNReal.ofReal δ := fun A hA ↦ by
    simp only [K, hA, ↓reduceDIte]; exact (hK_ex A hA).choose_spec.2.2
  have hK_disj : ∀ A₁ ∈ P.parts, ∀ A₂ ∈ P.parts, A₁ ≠ A₂ →
      Disjoint (K A₁) (K A₂) := fun A₁ h₁ A₂ h₂ hne ↦
    (P.disjoint h₁ h₂ hne).mono (hK_sub A₁ h₁) (hK_sub A₂ h₂)
  let B₀ : Set X := (⋃ A ∈ P.parts, K A)ᶜ
  have hB₀_open : IsOpen B₀ :=
    (isClosed_biUnion_finset fun A hA ↦ hK_closed A hA).isOpen_compl
  have hB₀_real : ν.real B₀ ≤ (p : ℝ) * δ := by
    have hsub : B₀ ⊆ ⋃ A ∈ P.parts, A \ K A := fun x hx ↦ by
      have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
        simpa [sup_id_set_eq_sUnion] using P.sup_parts
      obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
      exact Set.mem_iUnion₂.mpr ⟨A, hA, hxA, fun hxK ↦ hx (Set.mem_iUnion₂.mpr ⟨A, hA, hxK⟩)⟩
    calc ν.real B₀ ≤ ν.real (⋃ A ∈ P.parts, A \ K A) := measureReal_mono hsub (measure_ne_top ν _)
      _ ≤ ∑ A ∈ P.parts, ν.real (A \ K A) :=
          measureReal_biUnion_finset_le P.parts (fun A ↦ A \ K A)
      _ ≤ ∑ _A ∈ P.parts, δ := Finset.sum_le_sum fun A hA ↦ by
          rw [measureReal_def]
          simpa [ENNReal.toReal_ofReal hδ_pos.le] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK_diff A hA).le
      _ = (p : ℝ) * δ := by simp [p]
  let SQ : Finset (Set X) := insert B₀ (P.parts.image K)
  have hSQ_indep : SQ.SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      exact Set.disjoint_left.mpr fun _ hxB hxK ↦ hxB (Set.mem_iUnion₂.mpr ⟨A₂, hA₂, hxK⟩)
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      exact Set.disjoint_right.mpr fun _ hxB hxK ↦ hxB (Set.mem_iUnion₂.mpr ⟨A₁, hA₁, hxK⟩)
    · obtain ⟨A₁, hA₁, rfl⟩ := Finset.mem_image.mp h₁'
      obtain ⟨A₂, hA₂, rfl⟩ := Finset.mem_image.mp h₂'
      exact hK_disj A₁ hA₁ A₂ hA₂ fun h ↦ hne (congrArg K h)
  have hSQ_sup : SQ.sup id = Set.univ := by
    ext x; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, SQ,
      Finset.mem_insert, Finset.mem_image, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ A ∈ P.parts, K A
    · obtain ⟨A, hA, hxK⟩ := Set.mem_iUnion₂.mp hx; exact ⟨K A, Or.inr ⟨A, hA, rfl⟩, hxK⟩
    · exact ⟨B₀, Or.inl rfl, hx⟩
  let Q : Finpartition (Set.univ : Set X) := Finpartition.ofErase SQ hSQ_indep hSQ_sup
  have hQ_sub : ∀ B ∈ Q.parts, B = B₀ ∨ ∃ A ∈ P.parts, B = K A := fun B hB ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hB) with rfl | hB'
    · exact Or.inl rfl
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'; exact Or.inr ⟨A, hA, rfl⟩
  have hQ_meas : ∀ B ∈ Q.parts, MeasurableSet B := fun B hB ↦ by
    rcases hQ_sub B hB with rfl | ⟨A, hA, rfl⟩
    · exact hB₀_open.measurableSet
    · exact (hK_closed A hA).measurableSet
  refine ⟨K, Q, hK_disj, hQ_sub, hQ_meas, ⟨?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    have heq : K A ∪ B₀ = (⋃ A' ∈ P.parts.erase A, K A')ᶜ := by
      ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_erase, B₀]
      constructor
      · rintro (hxK | hxB) ⟨A', ⟨hne, hA'⟩, hxK'⟩
        · exact Set.disjoint_left.mp (hK_disj A hA A' hA' hne.symm) hxK hxK'
        · exact hxB ⟨A', hA', hxK'⟩
      · intro h; by_cases hxK : x ∈ K A
        · exact Or.inl hxK
        · exact Or.inr fun ⟨A', hA', hxK'⟩ ↦
            if hne : A' = A then hxK (hne ▸ hxK') else h ⟨A', ⟨hne, hA'⟩, hxK'⟩
    dsimp only; rw [show K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ = K A ∪ B₀ from rfl, heq]
    exact (isClosed_biUnion_finset fun A' hA' ↦
      hK_closed A' (Finset.mem_of_mem_erase hA')).isOpen_compl
  · by_cases hx : x ∈ ⋃ A ∈ P.parts, K A
    · obtain ⟨A, hA, hxK⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_sUnion.mpr ⟨K A ∪ B₀, ⟨A, hA, rfl⟩, Or.inl hxK⟩
    · obtain ⟨A₀, hA₀⟩ := P.parts_nonempty Set.univ_nonempty.ne_empty
      exact Set.mem_sUnion.mpr ⟨K A₀ ∪ B₀, ⟨A₀, hA₀, rfl⟩, Or.inr hx⟩
  · have hcov : ∀ B ∈ Q.parts, (∃ A ∈ P.parts, B ⊆ A) ∨ B ⊆ B₀ := fun B hB ↦ by
      rcases hQ_sub B hB with rfl | ⟨A, hA, rfl⟩
      · exact Or.inr Subset.rfl
      · exact Or.inl ⟨A, hA, hK_sub A hA⟩
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hden_pos : 0 < (p : ℝ) * (Real.log p + 1) + 1 := by positivity
    calc condPartitionEntropy ν P Q ≤ ν.real B₀ * Real.log p :=
          condPartitionEntropy_le_measureReal_mul_log_card_var hP hQ_meas hcov
      _ ≤ ((p : ℝ) * δ) * Real.log p := mul_le_mul_of_nonneg_right hB₀_real hlog_nn
      _ = ε * ((p : ℝ) * Real.log p / ((p : ℝ) * (Real.log p + 1) + 1)) := by dsimp [δ]; ring
      _ ≤ ε := mul_le_of_le_one_right hε.le ((div_le_one hden_pos).mpr (by nlinarith))

private lemma actionCoverEntropy_nonneg_var {G X : Type*} [MeasurableSpace G]
    [MeasurableSingletonClass G] {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    [TopologicalSpace X] [Nonempty X] [SMul G X] :
    0 ≤ actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      (Set.univ : Set X) := by
  have hU₀ : IsOpenCover (Set.univ : Set X) {Set.univ} :=
    ⟨fun _ hE ↦ (Set.mem_singleton_iff.mp hE) ▸ isOpen_univ,
     fun _ _ ↦ Set.mem_sUnion.mpr ⟨_, rfl, trivial⟩⟩
  refine le_trans ?_ (le_iSup₂ (f := fun (V : Set (Set X)) (_ : IsOpenCover Set.univ V) ↦
    actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ V)
    {Set.univ} hU₀)
  rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
  refine le_limsup_of_frequently_le (Eventually.of_forall fun n ↦ ?_).frequently
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_finset_ne_var (hFne n))]
  exact EReal.div_nonneg (ENNReal.zero_le_log_iff.mpr
    (by simpa using ENat.toENNReal_mono (one_le_subcoverMincard_iff.mpr Set.univ_nonempty)))
    (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)

private lemma amenablePartitionEntropy_le_log_two_add_actionCoverEntropy
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {ν : Measure X} [IsProbabilityMeasure ν] [ν.Regular] [SMulInvariantMeasure G X ν]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    (MeasureTheory.amenablePartitionEntropy G ν P : EReal) ≤
      (Real.log 2 : EReal) +
        actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
          (Set.univ : Set X) := by
  classical
  let htop := actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
    (Set.univ : Set X)
  rcases eq_or_lt_of_le (le_top : htop ≤ ⊤) with htop_eq | htop_lt
  · change (MeasureTheory.amenablePartitionEntropy G ν P : EReal) ≤ (Real.log 2 : EReal) + htop
    rw [htop_eq, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  have htop_coe : (htop.toReal : EReal) = htop :=
    EReal.coe_toReal htop_lt.ne (lt_of_lt_of_le EReal.bot_lt_zero
      (actionCoverEntropy_nonneg_var (X := X) hFne)).ne'
  suffices hreal : MeasureTheory.amenablePartitionEntropy G ν P ≤ Real.log 2 + htop.toReal by
    calc (MeasureTheory.amenablePartitionEntropy G ν P : EReal)
        ≤ ((Real.log 2 + htop.toReal : ℝ) : EReal) := EReal.coe_le_coe_iff.mpr hreal
      _ = (Real.log 2 : EReal) + (htop.toReal : EReal) := EReal.coe_add _ _
      _ = (Real.log 2 : EReal) + htop := by rw [htop_coe]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, Q, hK_disj, hQ_sub, hQ_meas, h𝒰_open, hcond_le⟩ :=
    exists_compact_inner_partition_local (ν := ν) hP hε
  let 𝒰 : Set (Set X) := (fun A ↦ K A ∪ (⋃ A' ∈ P.parts, K A')ᶜ) '' (P.parts : Set (Set X))
  have h𝒰_le : actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      Set.univ 𝒰 ≤ htop :=
    le_iSup₂ (f := fun (V : Set (Set X)) (_ : IsOpenCover Set.univ V) ↦
      actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ V)
      𝒰 h𝒰_open
  have hQ_le : MeasureTheory.amenablePartitionEntropy G ν Q ≤ Real.log 2 + htop.toReal := by
    have ht_Q := MeasureTheory.tendsto_partitionEntropy_div_of_isFoelner (X := X) (μ := ν)
      hFne hFoel hQ_meas
    have hpt (n : ℕ) :
        ((partitionEntropy ν (Q.groupRefinement (F n)) / ((F n).card : ℝ) : ℝ) : EReal) ≤
          (Real.log 2 : EReal) +
            (if (Measure.count : Measure G) (F n : Set G) = 0 ∨
                (Measure.count : Measure G) (F n : Set G) = ⊤
              then (⊥ : EReal)
              else ENNReal.log (subcoverMincard Set.univ
                (actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
                (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)) := by
      have hmin_fin : subcoverMincard (Set.univ : Set X)
          (actionDynSetCover (F n : Set G) 𝒰) < ⊤ :=
        subcoverMincard_lt_top_of_isCompact isCompact_univ
          (h𝒰_open.actionDynSetCover_univ (F n).finite_toSet Set.univ)
      obtain ⟨Gcov, hG_sub, hG_cov, hG_card⟩ := (subcoverMincard_finite_iff _ _).mp hmin_fin
      have hG_pos : (0 : ℝ) < Gcov.card := Nat.cast_pos.mpr <| by
        have h1G : (1 : ℕ∞) ≤ Gcov.card :=
          hG_card.symm ▸ one_le_subcoverMincard_iff.mpr Set.univ_nonempty
        exact_mod_cast h1G
      have hG_pos_nat : 0 < Gcov.card := by exact_mod_cast hG_pos
      have hQ_pos : 0 < ((Q.groupRefinement (F n)).parts.card : ℝ) :=
        Nat.cast_pos.mpr ((Q.groupRefinement (F n)).parts_nonempty
          Set.univ_nonempty.ne_empty).card_pos
      have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
      have hH_le : partitionEntropy ν (Q.groupRefinement (F n)) / ((F n).card : ℝ) ≤
          Real.log 2 + Real.log Gcov.card / ((F n).card : ℝ) := by
        have h1 : partitionEntropy ν (Q.groupRefinement (F n)) ≤
            ((F n).card : ℝ) * Real.log 2 + Real.log Gcov.card := by
          calc partitionEntropy ν (Q.groupRefinement (F n))
              ≤ Real.log ((Q.groupRefinement (F n)).parts.card : ℝ) :=
                  partitionEntropy_le_log_card
                    (fun _ ↦ Q.measurableSet_of_mem_groupRefinement hQ_meas (F n))
            _ ≤ Real.log ((Gcov.card * 2 ^ (F n).card : ℕ) : ℝ) :=
                  Real.log_le_log hQ_pos (by
                    exact_mod_cast card_groupRefinement_le_subcover_mul_two_pow rfl hK_disj
                      hQ_sub (hFne n) hG_sub hG_cov)
            _ = ((F n).card : ℝ) * Real.log 2 + Real.log Gcov.card := by
                  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
                    Real.log_mul hG_pos.ne' (by positivity), Real.log_pow, add_comm]
        exact (div_le_div_of_nonneg_right h1 hFn_pos.le).trans_eq
          (by rw [add_div, mul_div_cancel_left₀ _ hFn_pos.ne'])
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_finset_ne_var (hFne n)),
        Measure.count_apply_finset, ENNReal.toReal_natCast, ← hG_card, ENat.toENNReal_coe,
        log_nat_eq_ereal_var hG_pos_nat]
      exact (EReal.coe_le_coe_iff.mpr hH_le).trans_eq (by
        rw [EReal.coe_add, EReal.coe_div, EReal.coe_natCast])
    have hlim_le : (MeasureTheory.amenablePartitionEntropy G ν Q : EReal) ≤
        (Real.log 2 : EReal) +
          actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ 𝒰 := by
      have ht_ereal : Tendsto
          (fun n : ℕ ↦
            ((partitionEntropy ν (Q.groupRefinement (F n)) / ((F n).card : ℝ) : ℝ) : EReal))
          atTop (𝓝 (MeasureTheory.amenablePartitionEntropy G ν Q : EReal)) :=
        (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ht_Q
      rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
      let u : ℕ → EReal := fun n ↦
        if (Measure.count : Measure G) (F n : Set G) = 0 ∨
            (Measure.count : Measure G) (F n : Set G) = ⊤
          then (⊥ : EReal)
          else ENNReal.log (subcoverMincard Set.univ
            (actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
            (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)
      have hsup_le : limsup (fun n : ℕ ↦ (Real.log 2 : EReal) + u n) atTop ≤
          (Real.log 2 : EReal) + limsup u atTop :=
        (EReal.limsup_add_le (Or.inl (by simp)) (Or.inl (by simp))).trans (by simp)
      calc (MeasureTheory.amenablePartitionEntropy G ν Q : EReal)
          = limsup (fun n : ℕ ↦ ((partitionEntropy ν (Q.groupRefinement (F n)) /
              ((F n).card : ℝ) : ℝ) : EReal)) atTop := ht_ereal.limsup_eq.symm
        _ ≤ limsup (fun n : ℕ ↦ (Real.log 2 : EReal) + u n) atTop :=
            limsup_le_limsup (Eventually.of_forall hpt)
        _ ≤ (Real.log 2 : EReal) + limsup u atTop := hsup_le
    have hbound : (Real.log 2 : EReal) +
        actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ 𝒰 ≤
        ((Real.log 2 + htop.toReal : ℝ) : EReal) := by
      rw [EReal.coe_add, htop_coe]
      exact add_le_add le_rfl h𝒰_le
    exact EReal.coe_le_coe_iff.mp (hlim_le.trans hbound)
  linarith [MeasureTheory.amenablePartitionEntropy_le_add (G := G) (μ := ν) hQ_meas hP]

private lemma measurePreserving_smul_pi {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] (m : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν] (g : G) :
    MeasurePreserving (fun x : Fin m → X ↦ g • x)
      (Measure.pi fun _ : Fin m ↦ ν) (Measure.pi fun _ : Fin m ↦ ν) := by
  refine ⟨measurable_const_smul g, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (measurable_const_smul g) (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin m → X ↦ g • x) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : Fin m ↦ (g • ·) ⁻¹' s i := by
    ext x; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ measure_preimage_smul ν g (s i)

private lemma partitionEntropy_pi_piFin {X : Type*} [MeasurableSpace X] (m : ℕ)
    (ν : Measure X) [IsProbabilityMeasure ν] (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    partitionEntropy (Measure.pi fun _ : Fin m ↦ ν) (Finpartition.piFin m P) =
      (m : ℝ) * partitionEntropy ν P := by
  classical
  rw [Finpartition.piFin_def, partitionEntropy_ofFibers_var]
  have hterm (u : Fin m → P.parts) :
      (Measure.pi fun _ : Fin m ↦ ν).real
          ((fun (x : Fin m → X) (i : Fin m) ↦ P.indexedPartition.index (x i)) ⁻¹' {u}) =
        ∏ i : Fin m, ν.real (u i).val := by
    have hset : ((fun (x : Fin m → X) (i : Fin m) ↦ P.indexedPartition.index (x i)) ⁻¹' {u}) =
        Set.univ.pi fun i : Fin m ↦ (u i).val := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_pi, Set.mem_univ,
        true_implies]
      exact forall_congr' fun i ↦ (P.indexedPartition.mem_iff_index_eq).symm
    rw [hset, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  simp_rw [hterm]
  have hw1 : ∑ A : P.parts, ν.real A.val = 1 := by
    have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by
      simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
    rw [Finset.sum_coe_sort P.parts (fun A ↦ ν.real A),
      ← measureReal_biUnion_finset (μ := ν) (f := fun A ↦ A) P.disjoint hP, hsup, Measure.real,
      measure_univ, ENNReal.toReal_one]
  rw [sum_negMulLog_prod_fin_var hw1 m,
    Finset.sum_coe_sort P.parts (fun A ↦ Real.negMulLog (ν.real A)), ← partitionEntropy_def]

end AmenableVariationalUpper

end Dynamics

namespace MeasureTheory

/-- Product scaling of amenable dynamical partition entropy on `(Fin m → X, ν^{⊗ m})`. -/
theorem amenablePartitionEntropy_piFin {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] (m : ℕ) (hm : 0 < m)
    (ν : Measure X) [IsProbabilityMeasure ν] (P : Finpartition (Set.univ : Set X))
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    amenablePartitionEntropy G (Measure.pi fun _ : Fin m ↦ ν) (Finpartition.piFin m P) =
      (m : ℝ) * amenablePartitionEntropy G ν P := by
  classical
  have hterm (E : Finset G) :
      partitionEntropy (Measure.pi fun _ : Fin m ↦ ν)
          ((Finpartition.piFin m P).groupRefinement E) / (E.card : ℝ) =
        (m : ℝ) * (partitionEntropy ν (P.groupRefinement E) / (E.card : ℝ)) := by
    rw [Finpartition.piFin_groupRefinement,
      Dynamics.partitionEntropy_pi_piFin m ν (P.groupRefinement E)
        (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP E), mul_div_assoc]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hm_pos]
    refine le_amenablePartitionEntropy_iff.mpr fun E hE ↦ ?_
    rw [div_le_iff₀' hm_pos, ← hterm E]
    exact amenablePartitionEntropy_le_div (G := G) (μ := Measure.pi fun _ : Fin m ↦ ν)
      (Finpartition.piFin m P) hE
  · exact le_amenablePartitionEntropy_iff.mpr fun E hE ↦ by
      rw [hterm E]
      exact mul_le_mul_of_nonneg_left
        (amenablePartitionEntropy_le_div (G := G) (μ := ν) P hE) hm_nn

end MeasureTheory

namespace Dynamics

section AmenableVariationalUpper

private lemma actionCoverEntropy_pi_le {G X : Type*} [Group G] [MeasurableSpace G]
    (F : ℕ → Finset G) [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MulAction G X] (m : ℕ) :
    actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
        (Set.univ : Set (Fin m → X)) ≤
      (m : EReal) *
        actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
          (Set.univ : Set X) := by
  classical
  refine iSup₂_le fun 𝒱 h𝒱 ↦ ?_
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ h𝒱.1 h𝒱.2
  obtain ⟨t, _, ht_fin, hs_cov⟩ :=
    _root_.finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set X)) hδ_pos
  let s : Finset X := ht_fin.toFinset
  have hs_cov' : (Set.univ : Set X) ⊆ ⋃ z ∈ s, Metric.ball z δ := by
    simpa [s] using hs_cov
  let 𝒰 : Set (Set X) := (fun z : X ↦ Metric.ball z δ) '' (s : Set X)
  have h𝒰 : IsOpenCover (Set.univ : Set X) 𝒰 := by
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨z, _, rfl⟩; exact Metric.isOpen_ball
    · obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hs_cov' hx)
      exact Set.mem_sUnion.mpr ⟨Metric.ball z δ, ⟨z, hzs, rfl⟩, hxz⟩
  have hsub_pow (n : ℕ) :
      subcoverMincard (Set.univ : Set (Fin m → X)) (actionDynSetCover (F n : Set G) 𝒱) ≤
        subcoverMincard (Set.univ : Set X) (actionDynSetCover (F n : Set G) 𝒰) ^ m := by
    rcases eq_top_or_lt_top
        (subcoverMincard (Set.univ : Set X) (actionDynSetCover (F n : Set G) 𝒰)) with htop | hfin
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [pow_zero]
        have hmin0 : subcoverMincard (Set.univ : Set (Fin 0 → X))
            (actionDynSetCover (F n : Set G) 𝒱) ≤ 1 := by
          let c₀ : Fin 0 → X := Fin.elim0
          rcases (F n : Set G).eq_empty_or_nonempty with hFn_empty | hFn_ne
          · rw [hFn_empty, actionDynSetCover_empty,
              subcoverMincard_singleton_univ Set.univ_nonempty]
          · obtain ⟨V₀, hV₀, hc₀V⟩ := Set.mem_sUnion.mp (h𝒱.2 (Set.mem_univ c₀))
            let E₀ : Set (Fin 0 → X) := ⋂ g : (F n : Set G), (fun x ↦ (g : G) • x) ⁻¹' V₀
            have hE₀_mem : E₀ ∈ actionDynSetCover (F n : Set G) 𝒱 :=
              (mem_actionDynSetCover_of_nonempty hFn_ne).mpr ⟨fun _ ↦ V₀, fun _ ↦ hV₀, rfl⟩
            have hE₀_cov : Set.univ ⊆ ⋃ E ∈ ({E₀} : Finset (Set (Fin 0 → X))), E := fun x _ ↦ by
              rw [Subsingleton.elim x c₀]
              refine Set.mem_iUnion₂.mpr ⟨E₀, Finset.mem_singleton_self E₀,
                Set.mem_iInter.mpr fun g ↦ ?_⟩
              rwa [Set.mem_preimage, Subsingleton.elim ((g : G) • c₀) c₀]
            exact (subcoverMincard_le_card
              (by simpa [Finset.singleton_subset_iff] using hE₀_mem) hE₀_cov).trans_eq (by simp)
        exact hmin0
      · rw [htop, ENat.top_pow hm.ne']; exact le_top
    obtain ⟨Gcov, hG_sub, hG_cov, hG_card⟩ := (subcoverMincard_finite_iff _ _).mp hfin
    let prodB : (Fin m → Gcov) → Set (Fin m → X) :=
      fun B ↦ {x : Fin m → X | ∀ i : Fin m, x i ∈ (B i).val}
    have hprodB_cov : Set.univ ⊆ ⋃ E ∈ (Finset.univ.image prodB), E := fun x _ ↦ by
      choose B hBG hxB using fun i : Fin m ↦ Set.mem_iUnion₂.mp (hG_cov (Set.mem_univ (x i)))
      exact Set.mem_iUnion₂.mpr ⟨prodB fun i ↦ ⟨B i, hBG i⟩,
        Finset.mem_image_of_mem prodB (Finset.mem_univ _), hxB⟩
    have hprodB_ref : ∀ E ∈ (Finset.univ.image prodB),
        ∃ V ∈ actionDynSetCover (F n : Set G) 𝒱, E ⊆ V := by
      intro E hE
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hE
      rcases (F n : Set G).eq_empty_or_nonempty with hFn_empty | hFn_ne
      · rw [hFn_empty, actionDynSetCover_empty]
        exact ⟨Set.univ, Set.mem_singleton _, Set.subset_univ _⟩
      choose U hU_mem hB_eq using fun i : Fin m ↦
        (mem_actionDynSetCover_of_nonempty hFn_ne).mp (hG_sub (B i).property)
      choose z _ hUz using fun (i : Fin m) (g : (F n : Set G)) ↦ hU_mem i g
      choose V hV_mem hball_V using fun g : (F n : Set G) ↦
        hδ_leb (fun i : Fin m ↦ z i g) (Set.mem_univ _)
      refine ⟨⋂ g : (F n : Set G), (fun x : Fin m → X ↦ (g : G) • x) ⁻¹' V g,
        (mem_actionDynSetCover_of_nonempty hFn_ne).mpr ⟨V, hV_mem, rfl⟩, fun x hx ↦ ?_⟩
      refine Set.mem_iInter.mpr fun g ↦ Set.mem_preimage.mpr (hball_V g (Metric.mem_ball.mpr ?_))
      rw [dist_pi_lt_iff hδ_pos]
      intro i
      have hxi : x i ∈ (B i).val := hx i
      rw [hB_eq i, Set.mem_iInter] at hxi
      have hxg := hxi g
      rwa [Set.mem_preimage, ← hUz i g, Metric.mem_ball] at hxg
    have hle_img : subcoverMincard (Set.univ : Set (Fin m → X))
        (actionDynSetCover (F n : Set G) 𝒱) ≤ ((Finset.univ.image prodB).card : ℕ∞) := by
      choose φ hφ_mem hφ_sub using
        fun E : ↥(Finset.univ.image prodB) ↦ hprodB_ref E.val E.property
      refine (subcoverMincard_le_card (G := (Finset.univ.image prodB).attach.image φ)
        (fun V hV ↦ by
          obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV); exact hφ_mem E)
        fun x hx ↦ by
          obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp (hprodB_cov hx)
          exact Set.mem_iUnion₂.mpr ⟨φ ⟨E, hE⟩,
            Finset.mem_image_of_mem φ (Finset.mem_attach _ ⟨E, hE⟩),
            hφ_sub ⟨E, hE⟩ hxE⟩).trans (WithTop.coe_le_coe.mpr
          (Finset.card_image_le.trans (by simp)))
    calc subcoverMincard (Set.univ : Set (Fin m → X)) (actionDynSetCover (F n : Set G) 𝒱)
        ≤ ((Finset.univ.image prodB).card : ℕ∞) := hle_img
      _ ≤ ((Gcov.card ^ m : ℕ) : ℕ∞) := WithTop.coe_le_coe.mpr
          (Finset.card_image_le.trans_eq (by simp))
      _ = (Gcov.card : ℕ∞) ^ m := by push_cast; rfl
      _ = subcoverMincard (Set.univ : Set X) (actionDynSetCover (F n : Set G) 𝒰) ^ m := by
          rw [hG_card]
  have hlog_le : actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G))
      Set.univ 𝒱 ≤
      (m : EReal) *
        actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ 𝒰 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [Nat.cast_zero, zero_mul, actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
      refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
      split_ifs
      · exact bot_le
      · exact EReal.div_nonpos_of_nonpos_of_nonneg (ENNReal.log_le_zero_iff.mpr <| by
          have h0 := hsub_pow n; rw [pow_zero] at h0
          simpa using ENat.toENNReal_mono h0) (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)
    · have hm_pos_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      rw [actionCoverEntropyOf_def, foelnerExpGrowthSup_def,
        actionCoverEntropyOf_def, foelnerExpGrowthSup_def]
      let u : ℕ → EReal := fun n ↦
        if (Measure.count : Measure G) (F n : Set G) = 0 ∨
            (Measure.count : Measure G) (F n : Set G) = ⊤
          then (⊥ : EReal)
          else ENNReal.log (subcoverMincard Set.univ
            (actionDynSetCover (F n : Set G) 𝒱)).toENNReal /
            (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)
      let v : ℕ → EReal := fun n ↦
        if (Measure.count : Measure G) (F n : Set G) = 0 ∨
            (Measure.count : Measure G) (F n : Set G) = ⊤
          then (⊥ : EReal)
          else ENNReal.log (subcoverMincard Set.univ
            (actionDynSetCover (F n : Set G) 𝒰)).toENNReal /
            (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)
      change limsup u atTop ≤ (m : EReal) * limsup v atTop
      have hpt : ∀ n, u n ≤ ((m : ℝ) : EReal) * v n := fun n ↦ by
        dsimp only [u, v]
        split_ifs with h0
        · exact bot_le
        · have hlog_pow : ENNReal.log (subcoverMincard Set.univ
              (actionDynSetCover (F n : Set G) 𝒱)).toENNReal ≤
              ((m : ℝ) : EReal) * ENNReal.log (subcoverMincard Set.univ
                (actionDynSetCover (F n : Set G) 𝒰)).toENNReal := by
            have hle1 : ENNReal.log (subcoverMincard Set.univ
                (actionDynSetCover (F n : Set G) 𝒱)).toENNReal ≤
                ENNReal.log ((subcoverMincard Set.univ
                  (actionDynSetCover (F n : Set G) 𝒰)).toENNReal ^ m) :=
              ENNReal.log_monotone (by
                simpa [ENat.toENNReal_pow] using ENat.toENNReal_mono (hsub_pow n))
            rwa [ENNReal.log_pow, ← EReal.coe_natCast] at hle1
          exact ((EReal.monotone_div_right_of_nonneg
            (EReal.coe_nonneg.mpr ENNReal.toReal_nonneg)) hlog_pow).trans_eq (mul_div_assoc ..)
      calc limsup u atTop ≤ limsup (fun n ↦ ((m : ℝ) : EReal) * v n) atTop :=
            limsup_le_limsup (Eventually.of_forall hpt)
        _ = ((m : ℝ) : EReal) * limsup v atTop :=
            EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hm_pos_real.le)
              (EReal.coe_ne_top _)
        _ = (m : EReal) * limsup v atTop := by rw [EReal.coe_natCast]
  exact hlog_le.trans (mul_le_mul_of_nonneg_left
    (le_iSup₂ (f := fun (V : Set (Set X)) (_ : IsOpenCover Set.univ V) ↦
      actionCoverEntropyOf (Measure.count : Measure G) (fun n ↦ (F n : Set G)) Set.univ V)
      𝒰 h𝒰) (EReal.coe_nonneg.mpr (Nat.cast_nonneg m)))

/-- **Goodwyn Upper Variational Bound for Amenable Group Actions**:
for any continuous action of a group `G` on a compact nonempty Borel metric space `X`, any
Følner sequence `F : ℕ → Finset G`, and any `G`-invariant Borel probability measure `ν` on `X`,
`h_ν(G ↷ X) ≤ h_top(G ↷ X)`. -/
theorem amenableKSEntropy_le_actionCoverEntropy
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {ν : Measure X} [IsProbabilityMeasure ν] [SMulInvariantMeasure G X ν] :
    (MeasureTheory.amenableKSEntropy G ν : EReal) ≤
      actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
        (Set.univ : Set X) := by
  classical
  let htop := actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
    (Set.univ : Set X)
  rcases eq_or_lt_of_le (le_top : htop ≤ ⊤) with htop_eq | htop_lt
  · change (MeasureTheory.amenableKSEntropy G ν : EReal) ≤ htop
    rw [htop_eq]; exact le_top
  have htop_nn : 0 ≤ htop := actionCoverEntropy_nonneg_var (X := X) hFne
  have htop_coe : (htop.toReal : EReal) = htop :=
    EReal.coe_toReal htop_lt.ne (lt_of_lt_of_le EReal.bot_lt_zero htop_nn).ne'
  suffices hpart : ∀ P : Finpartition (Set.univ : Set X),
      (∀ A ∈ P.parts, MeasurableSet A) →
      MeasureTheory.amenablePartitionEntropy G ν P ≤ htop.toReal by
    have hle_ofReal : MeasureTheory.amenableKSEntropy G ν ≤ ENNReal.ofReal htop.toReal := by
      rw [MeasureTheory.amenableKSEntropy_def]
      exact iSup₂_le fun P hP ↦ ENNReal.ofReal_le_ofReal (hpart P hP)
    calc (MeasureTheory.amenableKSEntropy G ν : EReal)
        ≤ (ENNReal.ofReal htop.toReal : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_ofReal
      _ = (htop.toReal : EReal) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left (EReal.toReal_nonneg htop_nn)]
      _ = htop := htop_coe
  intro P hP
  have hstep : ∀ m : ℕ, 0 < m →
      (m : ℝ) * MeasureTheory.amenablePartitionEntropy G ν P ≤
        Real.log 2 + (m : ℝ) * htop.toReal := by
    intro m hm
    let μm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ ν
    have hinv_m : SMulInvariantMeasure G (Fin m → X) μm :=
      ⟨fun g _ hs ↦ (measurePreserving_smul_pi m ν g).measure_preimage hs.nullMeasurableSet⟩
    have hbm := amenablePartitionEntropy_le_log_two_add_actionCoverEntropy (G := G)
      (X := Fin m → X) hFne hFoel (ν := μm) (P := Finpartition.piFin m P)
      (fun _ ↦ Finpartition.measurableSet_of_mem_piFin m hP)
    have hpi_ent := MeasureTheory.amenablePartitionEntropy_piFin (G := G) m hm ν P hP
    have hcov_pi : actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
        (Set.univ : Set (Fin m → X)) ≤ ((m : ℝ) * htop.toReal : ℝ) := by
      rw [EReal.coe_mul, EReal.coe_natCast, htop_coe]
      exact actionCoverEntropy_pi_le F m
    have hsum_le : (((m : ℝ) * MeasureTheory.amenablePartitionEntropy G ν P : ℝ) : EReal) ≤
        ((Real.log 2 + (m : ℝ) * htop.toReal : ℝ) : EReal) := by
      rw [← hpi_ent]
      refine hbm.trans ?_
      rw [EReal.coe_add]
      exact add_le_add le_rfl hcov_pi
    exact EReal.coe_le_coe_iff.mp hsum_le
  refine ge_of_tendsto (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
    tendsto_natCast_atTop_atTop).add_const htop.toReal) ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv := div_le_div_of_nonneg_right (hstep m hm) hm_pos.le
  rwa [mul_div_cancel_left₀ _ hm_pos.ne', add_div, mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv

end AmenableVariationalUpper

section AmenableVariationalLower

private lemma exists_null_frontier_partition_metric_var {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Finpartition (Set.univ : Set X),
      (∀ B ∈ P.parts, MeasurableSet B) ∧ (∀ B ∈ P.parts, ν (frontier B) = 0) ∧
      (∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) := by
  classical
  have hex_r : ∀ x : X, ∃ r ∈ Set.Ioo (0 : ℝ) (δ / 2), ν (frontier (Metric.ball x r)) = 0 :=
    fun x ↦ let ⟨r, hr, hfr⟩ := exists_null_frontier_thickening ν {x} (half_pos hδ)
      ⟨r, hr, by simpa [Metric.thickening_singleton] using hfr⟩
  let rad : X → ℝ := fun x ↦ (hex_r x).choose
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x (rad x)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hex_r x).choose_spec.1.1⟩)
  let enum : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let V : Fin F.card → Set X := fun i ↦ Metric.ball (enum i).val (rad (enum i).val)
  let A : Fin F.card → Set X := fun i ↦ V i \ ⋃ j ∈ Finset.univ.filter (· < i), V j
  have hSA_indep : (Finset.univ.image A).SupIndep id := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro S₁ h₁ S₂ h₂ hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    rcases lt_or_gt_of_ne (fun h : i = j ↦ hne (congrArg A h)) with hlt | hgt
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxj.2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hxi.1⟩)
    · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
        hxi.2 (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hxj.1⟩)
  have hSA_sup : (Finset.univ.image A).sup id = Set.univ := by
    ext x; simp only [Finset.sup_id_set_eq_sUnion, Set.mem_sUnion, Finset.mem_coe, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_univ, iff_true]
    let s := Finset.univ.filter (fun i : Fin F.card ↦ x ∈ V i)
    have hs : s.Nonempty := by
      obtain ⟨c, hcF, hxc⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
      exact ⟨enum.symm ⟨c, hcF⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [V] using hxc⟩⟩
    refine ⟨A (s.min' hs), ⟨s.min' hs, rfl⟩, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2,
      fun hmem ↦ ?_⟩
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.min'_le s j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)).not_gt
      (Finset.mem_filter.mp hj).2
  refine ⟨Finpartition.ofErase _ hSA_indep hSA_sup, ?_, ?_, ?_⟩
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    exact Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  · intro B hB; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    have hV_fr : ∀ j, ν (frontier (V j)) = 0 := fun j ↦ (hex_r (enum j).val).choose_spec.2
    have hsub : frontier (A i) ⊆
        frontier (V i) ∪ ⋃ j ∈ Finset.univ.filter (· < i), frontier (V j) := by
      dsimp [A]; rw [Set.sdiff_eq]
      refine (frontier_inter_subset _ _).trans (Set.union_subset
        (Set.inter_subset_left.trans Set.subset_union_left) (Set.inter_subset_right.trans ?_))
      rw [frontier_compl]; exact (Finset.frontier_biUnion_subset _ V).trans Set.subset_union_right
    exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans <| by
      rw [hV_fr i, zero_add]; exact (measure_biUnion_finset_le _ _).trans_eq (by simp [hV_fr]))
      (by positivity)
  · intro B hB x hx y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hB)
    linarith [dist_triangle x (enum i).val y, Metric.mem_ball.mp hx.1,
      dist_comm y (enum i).val ▸ Metric.mem_ball.mp hy.1, (hex_r (enum i).val).choose_spec.1.2]

private lemma null_frontier_groupRefinement_var {G X : Type*} [Group G] [TopologicalSpace X]
    [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {ν : Measure X} [SMulInvariantMeasure G X ν] {P : Finpartition (Set.univ : Set X)}
    (hfr : ∀ B ∈ P.parts, ν (frontier B) = 0) :
    ∀ (K : Finset G) (D : Set X), D ∈ (P.groupRefinement K).parts → ν (frontier D) = 0 := by
  classical
  intro K; induction K using Finset.induction_on with
  | empty =>
    intro D hD; rw [Finpartition.groupRefinement_empty] at hD
    rw [Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hD), frontier_univ,
      measure_empty]
  | insert k K _ ih =>
    intro D hD
    rw [Finpartition.groupRefinement_insert, Finpartition.parts_inf, Set.bot_eq_empty,
      Finset.mem_erase, Finset.mem_image] at hD
    obtain ⟨_, ⟨A, C⟩, hAC, rfl⟩ := hD
    obtain ⟨hA, hC⟩ := Finset.mem_product.mp hAC
    obtain ⟨_, B, hB, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hA
    have hfr_pre : ν (frontier ((k • ·) ⁻¹' B)) = 0 := le_antisymm
      ((measure_mono ((continuous_const_smul k).frontier_preimage_subset B)).trans_eq <|
        (measure_preimage_smul ν k (frontier B)).trans (hfr B hB)) (by positivity)
    exact le_antisymm ((((measure_mono (frontier_inter_subset _ _)).trans
      (measure_union_le _ _)).trans (add_le_add (measure_mono Set.inter_subset_left)
        (measure_mono Set.inter_subset_right))).trans_eq
      (by rw [hfr_pre, ih C hC, zero_add])) (by positivity)

private lemma partitionEntropy_uniformSep_eq_log_var {G X : Type*} [Group G] [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    {δ : ℝ} {E : Finset X} {F : Finset G} (hE_pos : 0 < (E.card : ℝ))
    (hE_sep : IsActionSeparated (Set.univ : Set X) (F : Set G) δ (E : Set X))
    {P : Finpartition (Set.univ : Set X)} (hP_meas : ∀ B ∈ P.parts, MeasurableSet B)
    (hP_diam : ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, dist x y < δ) :
    partitionEntropy (ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x)
      (P.groupRefinement F) = Real.log (E.card : ℝ) := by
  classical
  let σ : Measure X := ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ x ∈ E, Measure.dirac x
  have hat_most_one : ∀ D ∈ (P.groupRefinement F).parts,
      ∀ x ∈ E, ∀ y ∈ E, x ∈ D → y ∈ D → x = y := by
    intro D hD x hx y hy hxD hyD; by_contra hne
    obtain ⟨g, hg, hge⟩ := hE_sep.2 hx hy hne
    obtain ⟨B, hBP, hDB⟩ := P.groupRefinement_le_preimage (Finset.mem_coe.mp hg) hD
    obtain ⟨_, B', hB'P, rfl⟩ := Finpartition.mem_parts_preimage_iff.mp hBP
    exact hge.not_gt (hP_diam B' hB'P (g • x) (hDB hxD) (g • y) (hDB hyD))
  have hσ_real : ∀ D ∈ (P.groupRefinement F).parts,
      σ.real D = (E.card : ℝ)⁻¹ * ∑ x ∈ E, if x ∈ D then (1 : ℝ) else 0 := fun D hD ↦ by
    have hDm : MeasurableSet D := P.measurableSet_of_mem_groupRefinement hP_meas F hD
    rw [Measure.real]
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply' _ hDm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hE_pos.le)]
    congr 1; rw [ENNReal.toReal_sum (fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx])]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ D <;> simp [hx]
  have hsup_F : (⋃ D ∈ (P.groupRefinement F).parts, D) = Set.univ := by
    simpa [sup_id_set_eq_sUnion] using (P.groupRefinement F).sup_parts
  have hex_atom : ∀ x : X, ∃ D ∈ (P.groupRefinement F).parts, x ∈ D := fun x ↦
    let ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.mp (hsup_F.symm ▸ Set.mem_univ x); ⟨D, hD, hxD⟩
  let atom : X → Set X := fun x ↦ (hex_atom x).choose
  have hatom_mem : ∀ x, atom x ∈ (P.groupRefinement F).parts := fun x ↦ (hex_atom x).choose_spec.1
  have hatom_in : ∀ x, x ∈ atom x := fun x ↦ (hex_atom x).choose_spec.2
  have hatom_inj : Set.InjOn atom (E : Set X) := fun x hx y hy hxy ↦
    hat_most_one (atom x) (hatom_mem x) x hx y hy (hatom_in x) (hxy ▸ hatom_in y)
  have hσ_atom : ∀ x ∈ E, σ.real (atom x) = (E.card : ℝ)⁻¹ := fun x hx ↦ by
    rw [hσ_real (atom x) (hatom_mem x), Finset.sum_eq_single x]
    · simp [hatom_in x]
    · exact fun y hy hne ↦ by simp [show y ∉ atom x from fun hyin ↦
        hne (hat_most_one (atom x) (hatom_mem x) y hy x hx hyin (hatom_in x))]
    · exact fun hnot ↦ False.elim (hnot hx)
  rw [partitionEntropy_def,
    ← Finset.sum_subset (Finset.image_subset_iff.mpr fun x _ ↦ hatom_mem x)]
  · rw [Finset.sum_image (fun x hx y hy hxy ↦ hatom_inj hx hy hxy),
      Finset.sum_congr rfl fun x hx ↦ congrArg Real.negMulLog (hσ_atom x hx),
      Finset.sum_const, _root_.nsmul_eq_mul, Real.negMulLog, Real.log_inv]
    field_simp [hE_pos.ne']
  · intro D hD hnot
    have hzero : σ.real D = 0 := by
      rw [hσ_real D hD, mul_eq_zero]; refine Or.inr (Finset.sum_eq_zero fun x hx ↦ ?_)
      simp [show x ∉ D from fun hxD ↦ hnot (Finset.mem_image.mpr ⟨x, hx, by_contra fun hne ↦
        Set.disjoint_left.mp ((P.groupRefinement F).disjoint (hatom_mem x) hD hne)
          (hatom_in x) hxD⟩)]
    rw [hzero, Real.negMulLog_zero]

private lemma groupRefinement_image_mul_right_var {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq G] (P : Finpartition (Set.univ : Set X)) (K : Finset G) (g : G) :
    P.groupRefinement (K.image (· * g)) = (P.groupRefinement K).preimage (g • ·) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K _ ih =>
    rw [Finset.image_insert, Finpartition.groupRefinement_insert,
      Finpartition.groupRefinement_insert, Finpartition.preimage_inf, ih,
      ← Finpartition.preimage_comp,
      show ((k • ·) ∘ (g • ·) : X → X) = ((k * g) • ·) from funext fun x ↦ (mul_smul k g x).symm]

private lemma partitionEntropy_groupRefinement_le_card_mul_log_var {G X : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ B ∈ P.parts, MeasurableSet B)
    (K : Finset G) (μ : Measure X) [IsProbabilityMeasure μ] :
    partitionEntropy μ (P.groupRefinement K) ≤ (K.card : ℝ) * Real.log (P.parts.card : ℝ) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K hk ih =>
    have _ : IsProbabilityMeasure (μ.map (k • ·)) :=
      ⟨by rw [Measure.map_apply (measurable_const_smul k) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hmp : MeasurePreserving (k • ·) μ (μ.map (k • ·)) := ⟨measurable_const_smul k, rfl⟩
    rw [Finpartition.groupRefinement_insert, Finset.card_insert_of_notMem hk, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]
    refine (partitionEntropy_inf_le_add
      (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul k))
      (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K)).trans (add_le_add ?_ ih)
    rw [hmp.partitionEntropy_preimage hP]; exact partitionEntropy_le_log_card hP

private lemma partitionEntropy_div_le_foelnerEmpAvg_var {G X : Type*} [Group G] [DecidableEq G]
    [MulAction G X] [MeasurableSpace X] [MeasurableConstSMul G X]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ B ∈ P.parts, MeasurableSet B)
    (σ : Measure X) [IsProbabilityMeasure σ] {K E : Finset G} (hKne : K.Nonempty)
    (hEne : E.Nonempty) :
    partitionEntropy σ (P.groupRefinement E) / (E.card : ℝ) ≤
      partitionEntropy (ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ f ∈ E, σ.map (f • ·))
          (P.groupRefinement K) / (K.card : ℝ) +
        (∑ k ∈ K, ((((k⁻¹ • E) ∆ E).card : ℝ) / (E.card : ℝ))) * Real.log (P.parts.card : ℝ) := by
  have isProb_map : ∀ s : G, IsProbabilityMeasure (σ.map (s • ·)) := fun s ↦
    ⟨by rw [Measure.map_apply (measurable_const_smul s) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr hKne.card_pos
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hEne.card_pos
  let eE : E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let Q : Fin E.card → Finpartition (Set.univ : Set X) :=
    fun i ↦ P.preimage (((eE.symm i : E) : G) • ·)
  have hQ_meas (i : Fin E.card) : ∀ A ∈ (Q i).parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul _)
  have hinf_eq : Finpartition.infFin E.card Q = P.groupRefinement E := by
    rw [Finpartition.infFin_def, Finpartition.groupRefinement_def]
    exact le_antisymm
      (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_univ (eE ⟨e, he⟩))).trans_eq
        (by simp [Q]))
      (Finset.le_inf fun i _ ↦ Finset.inf_le (eE.symm i).property)
  let S : Finset G := K.image Inv.inv * E
  let Fidx : G → Finset (Fin E.card) :=
    fun g ↦ ((K.image (· * g)) ∩ E).attach.image fun e ↦
      eE ⟨e.val, (Finset.mem_inter.mp e.property).2⟩
  have hk_cov : ∀ i : Fin E.card, K.card ≤ (S.filter fun g ↦ i ∈ Fidx g).card := fun i ↦ by
    let e : G := ((eE.symm i : E) : G)
    let φ : K → G := fun k ↦ (k : G)⁻¹ * e
    have hφ_mem : ∀ k : K, φ k ∈ S.filter fun g ↦ i ∈ Fidx g := fun k ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr
        ⟨(k : G)⁻¹, Finset.mem_image_of_mem Inv.inv k.property, e, (eE.symm i).property, rfl⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨⟨e, Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨k.val, k.property, by simp [φ]⟩, (eE.symm i).property⟩⟩,
        Finset.mem_attach _ _, by simp [e]⟩
    calc K.card = Fintype.card K := (Fintype.card_coe K).symm
      _ ≤ Fintype.card (S.filter fun g ↦ i ∈ Fidx g) :=
          Fintype.card_le_of_injective (fun k ↦ ⟨φ k, hφ_mem k⟩) fun k₁ k₂ h ↦ Subtype.ext <|
            inv_injective (mul_right_cancel (b := e) (congrArg Subtype.val h))
      _ = (S.filter fun g ↦ i ∈ Fidx g).card := Fintype.card_coe _
  have hterm_le (s : G) :
      partitionEntropy σ ((Fidx s).inf Q) ≤
        partitionEntropy (σ.map (s • ·)) (P.groupRefinement K) := by
    have hFs_eq : (Fidx s).inf Q = P.groupRefinement ((K.image (· * s)) ∩ E) := by
      rw [Finpartition.groupRefinement_def]
      exact le_antisymm
        (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_image.mpr
          ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)).trans_eq (by simp [Q]))
        (Finset.le_inf fun i hi ↦ let ⟨⟨e, he⟩, _, hi_eq⟩ := Finset.mem_image.mp hi
          hi_eq ▸ (Finset.inf_le he).trans_eq (by simp [Q]))
    have hmps : MeasurePreserving (s • ·) σ (σ.map (s • ·)) := ⟨measurable_const_smul s, rfl⟩
    rw [hFs_eq]
    exact (partitionEntropy_anti (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP _)
      (P.groupRefinement_anti_subset Finset.inter_subset_left)).trans_eq
      ((congrArg (partitionEntropy σ) (groupRefinement_image_mul_right_var P K s)).trans
        (hmps.partitionEntropy_preimage (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K)))
  have hdiff_card : ((S \ E).card : ℝ) ≤ ∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ) := by
    have hsub : S \ E ⊆ K.biUnion fun k ↦ (k⁻¹ • E) ∆ E := fun s hs ↦ by
      obtain ⟨hsS, hsE⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨_, hu, e, he, rfl⟩ := Finset.mem_mul.mp hsS
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_symmDiff.mpr
        (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hsE⟩)⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum_S : (K.card : ℝ) * partitionEntropy σ (P.groupRefinement E) ≤
      (∑ f ∈ E, partitionEntropy (σ.map (f • ·)) (P.groupRefinement K)) +
        (∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) *
          ((K.card : ℝ) * Real.log (P.parts.card : ℝ)) := by
    have hsh : (K.card : ℝ) * partitionEntropy σ (P.groupRefinement E) ≤
        ∑ s ∈ S, partitionEntropy (σ.map (s • ·)) (P.groupRefinement K) := by
      rw [← hinf_eq]
      exact (MeasureTheory.shearer_partitionEntropy_le E.card Q hQ_meas S Fidx K.card hk_cov).trans
        (Finset.sum_le_sum fun s _ ↦ hterm_le s)
    rw [← Finset.sdiff_union_inter S E, Finset.sum_union (Finset.disjoint_sdiff_inter S E)] at hsh
    have hint : ∑ s ∈ S ∩ E, partitionEntropy (σ.map (s • ·)) (P.groupRefinement K) ≤
        ∑ f ∈ E, partitionEntropy (σ.map (f • ·)) (P.groupRefinement K) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun f _ _ ↦
        @partitionEntropy_nonneg X _ _ (isProb_map f) _
    have hsdiff : ∑ s ∈ S \ E, partitionEntropy (σ.map (s • ·)) (P.groupRefinement K) ≤
        (∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) *
          ((K.card : ℝ) * Real.log (P.parts.card : ℝ)) :=
      ((Finset.sum_le_sum fun s _ ↦ @partitionEntropy_groupRefinement_le_card_mul_log_var G X _ _
        _ _ P hP K (σ.map (s • ·)) (isProb_map s)).trans_eq
        (by simp [_root_.nsmul_eq_mul])).trans <| mul_le_mul_of_nonneg_right hdiff_card
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    linarith
  let νE : Measure X := ENNReal.ofReal ((E.card : ℝ)⁻¹) • ∑ f ∈ E, σ.map (f • ·)
  have hconc : (E.card : ℝ)⁻¹ * ∑ f ∈ E, partitionEntropy (σ.map (f • ·)) (P.groupRefinement K) ≤
      partitionEntropy νE (P.groupRefinement K) := by
    simp_rw [partitionEntropy_def]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun D _ ↦ ?_
    have havg : (E.card : ℝ)⁻¹ * ∑ f ∈ E, (σ.map (f • ·)).real D = νE.real D := by
      rw [Measure.real]
      simp only [νE, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hE_pos.le)]
      congr 1; refine (ENNReal.toReal_sum fun f _ ↦ ?_).symm
      have _ := isProb_map f; exact measure_ne_top _ D
    have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := E)
      (w := fun _ ↦ (E.card : ℝ)⁻¹) (p := fun f ↦ (σ.map (f • ·)).real D)
      (fun _ _ ↦ inv_nonneg.mpr hE_pos.le)
      (by rw [Finset.sum_const, _root_.nsmul_eq_mul, mul_inv_cancel₀ hE_pos.ne'])
      (fun _ _ ↦ measureReal_nonneg)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen; rwa [havg] at hjensen
  have hmul1 : (K.card : ℝ) * (partitionEntropy σ (P.groupRefinement E) / (E.card : ℝ)) ≤
      partitionEntropy νE (P.groupRefinement K) +
        (K.card : ℝ) * ((∑ k ∈ K, ((((k⁻¹ • E) ∆ E).card : ℝ) / (E.card : ℝ))) *
          Real.log (P.parts.card : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hsum_S (inv_nonneg.mpr hE_pos.le)
    rw [mul_add, ← Finset.sum_div] at *
    linarith [show (E.card : ℝ)⁻¹ * ((K.card : ℝ) * partitionEntropy σ (P.groupRefinement E)) =
        (K.card : ℝ) * (partitionEntropy σ (P.groupRefinement E) / (E.card : ℝ)) by ring,
      show (E.card : ℝ)⁻¹ * ((∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) *
        ((K.card : ℝ) * Real.log (P.parts.card : ℝ))) = (K.card : ℝ) *
        (((∑ k ∈ K, (((k⁻¹ • E) ∆ E).card : ℝ)) / (E.card : ℝ)) * Real.log (P.parts.card : ℝ)) by
        ring]
  exact ((le_div_iff₀' hK_pos).mpr hmul1).trans_eq (by
    rw [add_div, mul_div_cancel_left₀ _ hK_pos.ne'])

private lemma abs_sum_sub_sum_le_card_symmDiff_mul_var {G : Type*} [DecidableEq G]
    (A B : Finset G) (ψ : G → ℝ) {C : ℝ} (hψ : ∀ u, |ψ u| ≤ C) :
    |(∑ u ∈ A, ψ u) - (∑ u ∈ B, ψ u)| ≤ C * ((A ∆ B).card : ℝ) := by
  have hA : ∑ u ∈ A, ψ u = (∑ u ∈ A \ B, ψ u) + ∑ u ∈ A ∩ B, ψ u := by
    conv_lhs => rw [← Finset.sdiff_union_inter A B]
    exact Finset.sum_union (Finset.disjoint_sdiff_inter A B)
  have hB : ∑ u ∈ B, ψ u = (∑ u ∈ B \ A, ψ u) + ∑ u ∈ A ∩ B, ψ u := by
    conv_lhs => rw [← Finset.sdiff_union_inter B A]
    rw [Finset.sum_union (Finset.disjoint_sdiff_inter B A), Finset.inter_comm]
  have hdisj : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_sdiff.mp hx).1
  rw [show (∑ u ∈ A, ψ u) - (∑ u ∈ B, ψ u) = (∑ u ∈ A \ B, ψ u) - ∑ u ∈ B \ A, ψ u by linarith]
  exact (((abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
    (Finset.abs_sum_le_sum_abs _ _))).trans_eq (Finset.sum_union hdisj).symm).trans
    ((Finset.sum_le_sum fun u _ ↦ hψ u).trans_eq (by rw [← Finset.symmDiff_def]; simp [mul_comm]))

private lemma smulInvariantMeasure_of_foelnerEmpAvg_mapClusterPt_var
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] {F : ℕ → Finset G}
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    {σ : ℕ → Measure X} (hσ : ∀ n, IsProbabilityMeasure (σ n))
    {ns : ℕ → ℕ} (hns_top : Tendsto ns atTop atTop) {νProb : ℕ → ProbabilityMeasure X}
    (hν_def : ∀ n, (νProb n : Measure X) =
      ENNReal.ofReal (((F n).card : ℝ)⁻¹) • ∑ f ∈ F n, (σ n).map (f • ·))
    {νP : ProbabilityMeasure X} (hcluster : MapClusterPt νP atTop (fun i ↦ νProb (ns i))) :
    SMulInvariantMeasure G X (νP : Measure X) := by
  classical
  let ν : Measure X := (νP : Measure X)
  have isProb_map : ∀ {μ : Measure X} [IsProbabilityMeasure μ] (g : G),
      IsProbabilityMeasure (μ.map (g • ·)) := fun {μ} _ g ↦
    ⟨by rw [Measure.map_apply (measurable_const_smul g) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hint_ν : ∀ (m : ℕ) (h : X → ℝ), Continuous h →
      ∫ y, h y ∂(νProb m : Measure X) =
        ((F m).card : ℝ)⁻¹ * ∑ f ∈ F m, ∫ x, h (f • x) ∂(σ m) := fun m h hh ↦ by
    rw [hν_def m, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)),
      smul_eq_mul, integral_finsetSum_measure fun f _ ↦ by
        have _ := @isProb_map (σ m) (hσ m) f
        exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)]
    congr 1; exact Finset.sum_congr rfl fun f _ ↦
      integral_map (measurable_const_smul f).aemeasurable hh.aestronglyMeasurable
  suffices hmp : ∀ g : G, MeasurePreserving (g • ·) ν ν from
    ⟨fun g _ hs ↦ (hmp g).measure_preimage hs.nullMeasurableSet⟩
  intro g
  have _ : IsProbabilityMeasure (ν.map (g • ·)) := isProb_map g
  refine ⟨measurable_const_smul g, Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_⟩
  rw [integral_map (measurable_const_smul g).aemeasurable (map_continuous φ).aestronglyMeasurable]
  let gb : BoundedContinuousFunction X ℝ := φ.toBoundedContinuousFunction
  change ∫ y, (gb ∘ (g • ·)) y ∂νP = ∫ y, gb y ∂νP
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt
    (continuous_const_smul g) hcluster (g := gb) ?_
  have hlim0 : Tendsto
      (fun i ↦ ‖gb‖ * ((((g • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((hFoel.tendsto_card_smul_symmDiff_div_card g).comp hns_top)
  refine squeeze_zero_norm (fun i ↦ ?_) hlim0
  rw [Real.norm_eq_abs]
  change |(∫ y, (gb ∘ (g • ·)) y ∂(νProb (ns i) : Measure X)) -
      ∫ y, gb y ∂(νProb (ns i) : Measure X)| ≤
    ‖gb‖ * ((((g • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ))
  let m := ns i
  rw [hint_ν m (gb ∘ (g • ·)) (gb.continuous.comp (continuous_const_smul g)),
    hint_ν m gb gb.continuous, ← mul_sub]
  let ψ : G → ℝ := fun u ↦ ∫ x, gb (u • x) ∂(σ m)
  have hsum_smul : ∑ f ∈ F m, ∫ x, (gb ∘ (g • ·)) (f • x) ∂(σ m) = ∑ u ∈ g • F m, ψ u := by
    rw [Finset.smul_finset_def, Finset.sum_image (fun _ _ _ _ h ↦ MulAction.injective g h)]
    exact Finset.sum_congr rfl fun f _ ↦ by
      dsimp only [ψ, Function.comp_apply]; congr 1; ext x; rw [smul_eq_mul, mul_smul]
  rw [hsum_smul, _root_.abs_mul, abs_inv, Nat.abs_cast]
  have hbd : ∀ u : G, |ψ u| ≤ ‖gb‖ := fun u ↦ by
    have _ := hσ m
    have hcont : Continuous (fun x ↦ gb (u • x)) := gb.continuous.comp (continuous_const_smul u)
    exact (abs_integral_le_integral_abs.trans (integral_mono
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).abs
      (integrable_const _) fun x ↦ (Real.norm_eq_abs _).symm ▸ gb.norm_coe_le_norm _)).trans_eq
      (by simp)
  exact (mul_le_mul_of_nonneg_left (abs_sum_sub_sum_le_card_symmDiff_mul_var _ _ ψ hbd)
    (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by ring)

/-- **Misiurewicz–Ollagnier–Pinchon Lower Variational Bound for Amenable Group Actions**:
for any continuous action of a group `G` on a compact nonempty Borel metric space `X`, any Følner
sequence `F : ℕ → Finset G`, and any real `α < h_top(G ↷ X)` (including when `h_top(G ↷ X) = ⊤`),
there exists a `G`-invariant Borel probability measure `ν` on `X` satisfying
`ENNReal.ofReal α ≤ MeasureTheory.amenableKSEntropy G ν`. -/
theorem exists_smulInvariantMeasure_amenableKSEntropy_ge_of_lt_actionCoverEntropy
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {α : ℝ}
    (hα : (α : EReal) < actionCoverEntropy (Measure.count : Measure G)
      (fun n ↦ (F n : Set G)) (Set.univ : Set X)) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧ SMulInvariantMeasure G X ν ∧
      ENNReal.ofReal α ≤ MeasureTheory.amenableKSEntropy G ν := by
  classical
  rw [actionCoverEntropy_eq_actionMetricEntropy (Measure.count : Measure G)
      (Eventually.of_forall fun n ↦ Finset.coe_nonempty.mpr (hFne n)),
    actionMetricEntropy_def] at hα
  obtain ⟨δ, hδ_lt⟩ := lt_iSup_iff.mp hα
  obtain ⟨hδ, hδ_lt'⟩ := lt_iSup_iff.mp hδ_lt
  have hsep_fin : ∀ n : ℕ, actionSepMaxcard (Set.univ : Set X) (F n : Set G) δ < ⊤ := fun n ↦ by
    have h𝒱 : IsOpenCover (Set.univ : Set X) (Set.range fun z : X ↦ Metric.ball z ((δ / 2) / 2)) :=
      ⟨by rintro _ ⟨z, rfl⟩; exact Metric.isOpen_ball,
       fun x _ ↦ Set.mem_sUnion.mpr ⟨Metric.ball x ((δ / 2) / 2), ⟨x, rfl⟩,
         Metric.mem_ball_self (by positivity)⟩⟩
    exact ((actionSepMaxcard_le_actionSpanMincard_half Set.univ (F n : Set G) δ).trans
      (actionSpanMincard_le_subcoverMincard_balls Set.univ
        (Finset.coe_nonempty.mpr (hFne n)) (δ / 2))).trans_lt
      (subcoverMincard_lt_top_of_isCompact isCompact_univ
        (h𝒱.actionDynSetCover_univ (F n).finite_toSet Set.univ))
  have hex_E : ∀ n : ℕ, ∃ E : Finset X,
      IsActionSeparated (Set.univ : Set X) (F n : Set G) δ (E : Set X) ∧
      (E.card : ℕ∞) = actionSepMaxcard (Set.univ : Set X) (F n : Set G) δ := fun n ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hsep_fin n).ne
    have h_bdda : BddAbove (Finset.card ''
        {s : Finset X | IsActionSeparated (Set.univ : Set X) (F n : Set G) δ s}) :=
      ⟨k, fun _ ⟨s, hs, hcard⟩ ↦ by
        rw [← hcard, ← ENat.natCast_le_natCast, hk]; exact hs.card_le_actionSepMaxcard⟩
    obtain ⟨s, hs, hs_max⟩ := Nat.sSup_mem
      (⟨0, ∅, by simp, Finset.card_empty⟩ :
        (Finset.card '' {s : Finset X |
          IsActionSeparated (Set.univ : Set X) (F n : Set G) δ s}).Nonempty) h_bdda
    exact ⟨s, hs, le_antisymm hs.card_le_actionSepMaxcard
      (iSup₂_le fun t ht ↦ WithTop.coe_le_coe.mpr (hs_max ▸ le_csSup h_bdda ⟨t, ht, rfl⟩))⟩
  let E : ℕ → Finset X := fun n ↦ (hex_E n).choose
  have hE_sep : ∀ n, IsActionSeparated Set.univ (F n : Set G) δ (E n : Set X) :=
    fun n ↦ (hex_E n).choose_spec.1
  have hE_card : ∀ n, ((E n).card : ℕ∞) = actionSepMaxcard Set.univ (F n : Set G) δ :=
    fun n ↦ (hex_E n).choose_spec.2
  have hE_pos_nat : ∀ n, 0 < (E n).card := fun n ↦ by
    let x₀ : X := Classical.arbitrary X
    have h1 : (1 : ℕ∞) ≤ ((E n).card : ℕ∞) := (hE_card n).symm ▸
      (IsActionSeparated.card_le_actionSepMaxcard (s := {x₀})
        ⟨Set.subset_univ _, by rw [Finset.coe_singleton]; exact Set.pairwise_singleton x₀ _⟩)
    exact_mod_cast h1
  have hE_pos : ∀ n, 0 < ((E n).card : ℝ) := fun n ↦ Nat.cast_pos.mpr (hE_pos_nat n)
  let L : EReal := foelnerExpGrowthSup (Measure.count : Measure G) (fun n ↦ (F n : Set G))
    (fun n ↦ ((E n).card : ℝ≥0∞))
  have hαL : (α : EReal) < L := hδ_lt'.trans_eq (by
    dsimp only [L]; congr 1; ext n; rw [← hE_card n]; simp)
  obtain ⟨α', hα_lt_α', hα'L⟩ : ∃ α' : ℝ, α < α' ∧ (α' : EReal) < L := by
    by_cases hLtop : L = ⊤
    · exact ⟨α + 1, by linarith, hLtop ▸ EReal.coe_lt_top _⟩
    · have hLcoe : (L.toReal : EReal) = L :=
        EReal.coe_toReal hLtop ((EReal.bot_lt_coe α).trans hαL).ne'
      have : α < L.toReal := EReal.coe_lt_coe_iff.mp (hαL.trans_eq hLcoe.symm)
      exact ⟨(α + L.toReal) / 2, by linarith,
        (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_eq hLcoe⟩
  have hfreq : ∃ᶠ n in atTop, α' ≤ Real.log ((E n).card : ℝ) / ((F n).card : ℝ) := by
    by_contra hnot; rw [Filter.not_frequently] at hnot
    let u : ℕ → EReal := fun n ↦
      if (Measure.count : Measure G) (F n : Set G) = 0 ∨
          (Measure.count : Measure G) (F n : Set G) = ⊤ then (⊥ : EReal)
        else ENNReal.log ((E n).card : ℝ≥0∞) /
          (((Measure.count : Measure G) (F n : Set G)).toReal : EReal)
    have hev : u ≤ᶠ[atTop] fun _ ↦ (α' : EReal) := hnot.mono fun n hn ↦ by
      dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (count_finset_ne_var (hFne n)),
        log_nat_eq_ereal_var (hE_pos_nat n), Measure.count_apply_finset, ENNReal.toReal_natCast,
        ← EReal.coe_div]
      exact EReal.coe_le_coe_iff.mpr (not_le.mp hn).le
    exact hα'L.not_ge ((limsup_le_limsup hev).trans_eq (limsup_const _))
  obtain ⟨ns, hns_mono, hns_lb⟩ := extraction_of_frequently_atTop hfreq
  have hns_top : Tendsto ns atTop atTop := hns_mono.tendsto_atTop
  let σ : ℕ → Measure X := fun n ↦
    ENNReal.ofReal (((E n).card : ℝ)⁻¹) • ∑ x ∈ E n, Measure.dirac x
  have hσ_prob : ∀ n, IsProbabilityMeasure (σ n) := fun n ↦ ⟨by
    simp only [σ, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, _root_.nsmul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hE_pos n).le),
      inv_mul_cancel₀ (hE_pos n).ne', ENNReal.ofReal_one]⟩
  let νSeq : ℕ → Measure X := fun n ↦
    ENNReal.ofReal (((F n).card : ℝ)⁻¹) • ∑ f ∈ F n, (σ n).map (f • ·)
  have hνSeq_prob : ∀ n, IsProbabilityMeasure (νSeq n) := fun n ↦ ⟨by
    simp only [νSeq, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    have hmap1 : ∀ f ∈ F n, ((σ n).map (f • ·)) Set.univ = 1 := fun f _ ↦ by
      have _ := hσ_prob n
      rw [Measure.map_apply (measurable_const_smul f) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]
    have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
    rw [Finset.sum_congr rfl hmap1, Finset.sum_const, _root_.nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hFn_pos.le),
      inv_mul_cancel₀ hFn_pos.ne', ENNReal.ofReal_one]⟩
  let νProb : ℕ → ProbabilityMeasure X := fun n ↦ ⟨νSeq n, hνSeq_prob n⟩
  obtain ⟨νP, _, hcluster⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun i ↦ νProb (ns i)) (f := atTop) (by simp)
  obtain ⟨𝒰, h𝒰_le, h𝒰_lim⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  let ν : Measure X := (νP : Measure X)
  have hν_inv : SMulInvariantMeasure G X ν :=
    smulInvariantMeasure_of_foelnerEmpAvg_mapClusterPt_var hFoel hσ_prob hns_top
      (fun _ ↦ rfl) hcluster
  obtain ⟨P, hP_meas, hP_fr, hP_diam⟩ := exists_null_frontier_partition_metric_var ν hδ
  have hK_bound : ∀ K : Finset G, K.Nonempty →
      α' ≤ partitionEntropy ν (P.groupRefinement K) / (K.card : ℝ) := fun K hKne ↦ by
    have hH_tendsto : Tendsto (fun i ↦ partitionEntropy (νSeq (ns i)) (P.groupRefinement K))
        𝒰 (𝓝 (partitionEntropy ν (P.groupRefinement K))) := by
      simp_rw [partitionEntropy_def]; refine tendsto_finsetSum _ fun D hD ↦ ?_
      have hfrD : νP (frontier D) = 0 := NNReal.eq <| by
        change ((ν (frontier D)).toNNReal : ℝ) = 0
        rw [null_frontier_groupRefinement_var hP_fr K D hD]; simp
      exact (Real.continuous_negMulLog.tendsto _).comp <| by
        exact (NNReal.continuous_coe.tendsto _).comp
          (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto h𝒰_lim hfrD)
    have herr_tendsto : Tendsto (fun i ↦
        (∑ k ∈ K, ((((k⁻¹ • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ))) *
          Real.log (P.parts.card : ℝ)) 𝒰 (𝓝 0) := by
      have hsum0 : Tendsto (fun i ↦
          ∑ k ∈ K, ((((k⁻¹ • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ)))
          atTop (𝓝 0) := by
        simpa using tendsto_finsetSum K fun k _ ↦
          (hFoel.tendsto_card_smul_symmDiff_div_card k⁻¹).comp hns_top
      have hmul0 : Tendsto (fun i ↦
          (∑ k ∈ K, ((((k⁻¹ • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ))) *
            Real.log (P.parts.card : ℝ)) atTop (𝓝 0) := by
        simpa using hsum0.mul_const (Real.log (P.parts.card : ℝ))
      exact hmul0.mono_left h𝒰_le
    have hrhs_tendsto : Tendsto (fun i ↦
        partitionEntropy (νSeq (ns i)) (P.groupRefinement K) / (K.card : ℝ) +
          (∑ k ∈ K, ((((k⁻¹ • F (ns i)) ∆ F (ns i)).card : ℝ) / ((F (ns i)).card : ℝ))) *
            Real.log (P.parts.card : ℝ))
        𝒰 (𝓝 (partitionEntropy ν (P.groupRefinement K) / (K.card : ℝ))) := by
      simpa using (hH_tendsto.div_const (K.card : ℝ)).add herr_tendsto
    refine ge_of_tendsto hrhs_tendsto (Eventually.of_forall fun i ↦ ?_)
    have hstep := @partitionEntropy_div_le_foelnerEmpAvg_var G X _ _ _ _ _ P hP_meas
      (σ (ns i)) (hσ_prob (ns i)) K (F (ns i)) hKne (hFne (ns i))
    rw [partitionEntropy_uniformSep_eq_log_var (hE_pos (ns i)) (hE_sep (ns i))
      hP_meas hP_diam] at hstep
    exact (hns_lb i).trans hstep
  exact ⟨ν, inferInstance, hν_inv,
    (ENNReal.ofReal_le_ofReal (hα_lt_α'.le.trans
      (MeasureTheory.le_amenablePartitionEntropy_iff.mpr hK_bound))).trans
      (MeasureTheory.ofReal_amenablePartitionEntropy_le_amenableKSEntropy hP_meas)⟩

private lemma ereal_le_of_forall_coe_lt_var {a b : EReal}
    (h : ∀ α : ℝ, (α : EReal) < a → (α : EReal) ≤ b) : a ≤ b := by
  cases a with
  | bot => exact bot_le
  | top =>
    cases b with
    | top => exact le_rfl
    | bot => exact absurd (h 0 (EReal.coe_lt_top 0)) (not_le_of_gt (EReal.bot_lt_coe 0))
    | coe s => linarith [EReal.coe_le_coe_iff.mp (h (s + 1) (EReal.coe_lt_top _))]
  | coe r =>
    cases b with
    | top => exact le_top
    | bot =>
      exact absurd (h (r - 1) (EReal.coe_lt_coe_iff.mpr (by linarith)))
        (not_le_of_gt (EReal.bot_lt_coe _))
    | coe s =>
      exact EReal.coe_le_coe_iff.mpr <| le_of_forall_pos_le_add fun ε hε ↦ by
        linarith [EReal.coe_le_coe_iff.mp (h (r - ε) (EReal.coe_lt_coe_iff.mpr (by linarith)))]

private lemma coe_le_coe_ennreal_ofReal_var (α : ℝ) :
    (α : EReal) ≤ ((ENNReal.ofReal α : ℝ≥0∞) : EReal) := by
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]; exact le_max_left α 0

/-- **Amenable Variational Principle on Compact Metric Spaces**:
for any continuous action of a group `G` on a compact nonempty Borel metric space `X` and any
Følner sequence `F : ℕ → Finset G`, the open-cover topological entropy equals the supremum of the
amenable Kolmogorov–Sinai entropy over all `G`-invariant Borel probability measures `ν` on `X`
(without assuming `h_top(G ↷ X) < ⊤`). -/
theorem variationalPrinciple_actionCoverEntropy_metric
    {G X : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    actionCoverEntropy (Measure.count : Measure G) (fun n ↦ (F n : Set G))
        (Set.univ : Set X) =
      ⨆ (ν : Measure X) (_ : IsProbabilityMeasure ν) (_ : SMulInvariantMeasure G X ν),
        (MeasureTheory.amenableKSEntropy G ν : EReal) := by
  refine le_antisymm ?_ (iSup_le fun ν ↦ iSup_le fun hprob ↦ iSup_le fun hinv ↦ by
    have _ := hprob; have _ := hinv
    exact amenableKSEntropy_le_actionCoverEntropy hFne hFoel)
  refine ereal_le_of_forall_coe_lt_var fun α hα ↦ ?_
  obtain ⟨ν, hprob, hinv, hent⟩ :=
    exists_smulInvariantMeasure_amenableKSEntropy_ge_of_lt_actionCoverEntropy hFne hFoel hα
  exact (coe_le_coe_ennreal_ofReal_var α).trans <|
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hent).trans <|
      le_iSup_of_le ν (le_iSup_of_le hprob (le_iSup_of_le hinv le_rfl))

end AmenableVariationalLower

end Dynamics
