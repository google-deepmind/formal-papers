/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberFactorMain
public import PaperLib.Analysis.OperatorAlgebraClassification.FiberTowerExist

import TauCeti.Analysis.InnerProductSpace.WeakOperatorTopology
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant

/-!
# Cantor Cylinder Approximation and Glued Fiber Operators

This module develops two general tools for Borel gluing of finite-dimensional matrix-unit towers:
1. `exists_cantorCyl_finset_symmDiff_lt` and `exists_cantorCyl_finset_cantorProj_approx`:
   any measurable set `S ⊆ CantorSpace` is approximated in `skMeasure sk` by a finite disjoint
   union of `CantorSpace` cylinders, so `cantorProj sk hS` is SOT-approximated by finite sums of
   `cylProj sk.z m b`.
2. `fiberGluedOp`: given any measurable `E ⊆ CantorSpace` and measurable matrix family
   `mat : CantorSpace → ℕ → ℕ → ℂ` satisfying the Condition (1) Cauchy-Schwarz bound
   on `E`, constructs a bounded operator `fiberGluedOp sk hE hmat h1 : H →L[ℂ] H` of norm
   `≤ 1` together with its inner-product, adjoint, congruence, and finite disjoint additivity
   identities.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section CantorCylApprox

private def cylSet : Set (Set CantorSpace) :=
  Set.range (fun p : Σ m : ℕ, (Fin m → Bool) ↦ cantorCyl p.1 p.2)

private lemma cantorCyl_inter_of_le' {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂)
    (b₁ : Fin m₁ → Bool) (b₂ : Fin m₂ → Bool)
    (hagree : ∀ i : Fin m₁, b₁ i = b₂ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩) :
    cantorCyl m₁ b₁ ∩ cantorCyl m₂ b₂ = cantorCyl m₂ b₂ := by
  ext x
  simp only [Set.mem_inter_iff, mem_cantorCyl, and_iff_right_iff_imp]
  intro hx i
  rw [hagree i]
  exact hx ⟨i.val, lt_of_lt_of_le i.isLt hle⟩

private lemma isPiSystem_cylSet : IsPiSystem cylSet := by
  rintro _ ⟨⟨m₁, b₁⟩, rfl⟩ _ ⟨⟨m₂, b₂⟩, rfl⟩ ⟨x, hx₁, hx₂⟩
  rcases le_total m₁ m₂ with hle | hle
  · refine ⟨⟨m₂, b₂⟩, ?_⟩
    exact (cantorCyl_inter_of_le' hle b₁ b₂ fun i ↦ (hx₁ i).symm.trans
      (hx₂ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)).symm
  · refine ⟨⟨m₁, b₁⟩, ?_⟩
    rw [Set.inter_comm]
    exact (cantorCyl_inter_of_le' hle b₂ b₁ fun i ↦ (hx₂ i).symm.trans
      (hx₁ ⟨i.val, lt_of_lt_of_le i.isLt hle⟩)).symm

private lemma cantor_measurableSpace_eq_cyl :
    (inferInstance : MeasurableSpace CantorSpace) = MeasurableSpace.generateFrom cylSet := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := CantorSpace)]
    change borel CantorSpace ≤ MeasurableSpace.generateFrom cylSet
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    change IsOpen U at hU
    have hU_eq : U = ⋃ p ∈ {p : Σ m : ℕ, (Fin m → Bool) | cantorCyl p.1 p.2 ⊆ U},
        cantorCyl p.1 p.2 := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · intro hxU
        rw [isOpen_pi_iff] at hU
        obtain ⟨I, t, ht, hI_sub⟩ := hU x hxU
        let m : ℕ := I.sup (· + 1)
        refine ⟨⟨m, fun i ↦ x i.val⟩, ?_, fun i ↦ rfl⟩
        intro y hy
        refine hI_sub fun i hi ↦ ?_
        have him : i < m :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
        have heq : y i = x i := hy ⟨i, him⟩
        rw [heq]
        exact (ht i hi).2
      · rintro ⟨_, hsub, hx⟩
        exact hsub hx
    rw [hU_eq]
    refine MeasurableSet.biUnion (Set.to_countable _) fun p _ ↦ ?_
    exact MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩
  · rintro _ ⟨⟨m, b⟩, rfl⟩
    exact (isClopen_cantorCyl m b).isOpen.measurableSet

lemma cantorCyl_pairwiseDisjoint (m : ℕ) :
    Pairwise (fun b₁ b₂ : Fin m → Bool ↦
      Disjoint (cantorCyl m b₁) (cantorCyl m b₂)) := by
  intro b₁ b₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext i
  exact (hx₁ i).symm.trans (hx₂ i)

lemma cantorCyl_iUnion_univ (m : ℕ) :
    (⋃ b : Fin m → Bool, cantorCyl m b) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ x i.val, fun _ ↦ rfl⟩

lemma cantorCyl_eq_biUnion_ge {m M : ℕ} (hm : m ≤ M) (b : Fin m → Bool) :
    cantorCyl m b =
      ⋃ b' ∈ Finset.univ.filter (fun c : Fin M → Bool ↦
          (fun j : Fin m ↦ c ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) = b),
        cantorCyl M b' := by
  ext x
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hx
    refine ⟨fun j ↦ x j.val, ?_, fun _ ↦ rfl⟩
    ext j
    exact hx j
  · rintro ⟨b', rfl, hx⟩ j
    exact hx ⟨j.val, lt_of_lt_of_le j.isLt hm⟩

private lemma symmDiff_biUnion_finset_subset {α ι : Type*} (s : Finset ι)
    (A B : ι → Set α) :
    symmDiff (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) ⊆ ⋃ i ∈ s, symmDiff (A i) (B i) := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_iUnion, exists_prop, not_exists, not_and] at hx ⊢
  rcases hx with ⟨⟨i, his, hA⟩, hB⟩ | ⟨⟨i, his, hB⟩, hA⟩
  · exact ⟨i, his, Or.inl ⟨hA, hB i his⟩⟩
  · exact ⟨i, his, Or.inr ⟨hB, hA i his⟩⟩

private lemma symmDiff_union_left_subset {α : Type*} (A B C : Set α) :
    symmDiff (A ∪ B) C ⊆ A ∪ symmDiff B C := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
  tauto

/-- Every measurable subset of `CantorSpace` can be approximated in any finite Borel measure `μ`
by a finite union of level-`m` cylinder sets. -/
lemma exists_cantorCyl_finset_symmDiff_lt (μ : Measure CantorSpace) [IsFiniteMeasure μ]
    {S : Set CantorSpace} (hS : MeasurableSet S) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (I : Finset (Fin m → Bool)),
      μ (symmDiff S (⋃ b ∈ I, cantorCyl m b)) < ENNReal.ofReal ε := by
  let P : Set CantorSpace → Prop := fun T ↦
    ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (I : Finset (Fin m → Bool)),
      μ (symmDiff T (⋃ b ∈ I, cantorCyl m b)) < ENNReal.ofReal ε
  suffices hP : P S from hP ε hε
  refine MeasurableSpace.induction_on_inter cantor_measurableSpace_eq_cyl isPiSystem_cylSet
    ?_ ?_ ?_ ?_ S hS
  · intro ε hε
    refine ⟨0, ∅, ?_⟩
    simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, symmDiff_self,
      Set.bot_eq_empty, measure_empty]
    exact ENNReal.ofReal_pos.mpr hε
  · rintro _ ⟨⟨m, b⟩, rfl⟩ ε hε
    refine ⟨m, {b}, ?_⟩
    have hu : (⋃ b' ∈ ({b} : Finset (Fin m → Bool)), cantorCyl m b') = cantorCyl m b := by
      simp
    rw [hu, symmDiff_self]
    simp [ENNReal.ofReal_pos.mpr hε]
  · intro T _ hT ε hε
    obtain ⟨m, I, hmI⟩ := hT ε hε
    refine ⟨m, Finset.univ \ I, ?_⟩
    have hc : (⋃ b ∈ Finset.univ \ I, cantorCyl m b) = (⋃ b ∈ I, cantorCyl m b)ᶜ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_sdiff, Finset.mem_univ,
        true_and, exists_prop, not_exists, not_and]
      constructor
      · rintro ⟨b, hbI, hx⟩ b' hb' hx'
        have hne : b ≠ b' := by rintro rfl; exact hbI hb'
        have hdisj := cantorCyl_pairwiseDisjoint m hne
        exact Set.disjoint_left.mp hdisj hx hx'
      · intro hx
        have hux : x ∈ ⋃ b : Fin m → Bool, cantorCyl m b := by
          rw [cantorCyl_iUnion_univ]; trivial
        obtain ⟨b, hxb⟩ := Set.mem_iUnion.mp hux
        exact ⟨b, fun hbI ↦ hx b hbI hxb, hxb⟩
    have hsd : symmDiff Tᶜ (⋃ b ∈ I, cantorCyl m b)ᶜ =
        symmDiff T (⋃ b ∈ I, cantorCyl m b) := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
    rw [hc, hsd]
    exact hmI
  · intro F _ hF_meas hF_ih ε hε
    have htend : Tendsto (fun K : ℕ ↦ μ (⋃ k ∈ Finset.range K, F k)) atTop
        (𝓝 (μ (⋃ k : ℕ, F k))) := by
      have hU : (⋃ K : ℕ, ⋃ k ∈ Finset.range K, F k) = ⋃ k : ℕ, F k := by
        ext x
        simp only [Set.mem_iUnion, Finset.mem_range]
        constructor
        · rintro ⟨_, k, _, hx⟩; exact ⟨k, hx⟩
        · rintro ⟨k, hx⟩; exact ⟨k + 1, k, Nat.lt_succ_self k, hx⟩
      have hmono : Monotone (fun K : ℕ ↦ ⋃ k ∈ Finset.range K, F k) :=
        fun K₁ K₂ hle ↦ Set.biUnion_subset_biUnion_left (Finset.range_mono hle)
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
      rw [hU] at ht
      exact ht
    have hlt_top : μ (⋃ k : ℕ, F k) ≠ ⊤ := measure_ne_top μ _
    have hdiff_tend : Tendsto (fun K : ℕ ↦
        μ ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k))) atTop (𝓝 0) := by
      have heq : ∀ K : ℕ,
          μ ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) =
            μ (⋃ k : ℕ, F k) - μ (⋃ k ∈ Finset.range K, F k) := fun K ↦ by
        have hsub : (⋃ k ∈ Finset.range K, F k) ⊆ ⋃ k : ℕ, F k :=
          Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion F k
        have hmU : MeasurableSet (⋃ k ∈ Finset.range K, F k) :=
          MeasurableSet.biUnion (Finset.range K).countable_toSet fun k _ ↦ hF_meas k
        exact measure_sdiff hsub hmU.nullMeasurableSet
          ((measure_mono hsub).trans_lt (measure_lt_top μ _)).ne
      simp_rw [heq]
      have hsub_t := ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl hlt_top)
      simpa [tsub_self] using hsub_t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hdiff_tend)
      (ENNReal.ofReal (ε / 3)) (ENNReal.ofReal_pos.mpr (by positivity)))
    have hK_tail : μ ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) ≤
        ENNReal.ofReal (ε / 3) := hK K le_rfl
    choose m_k I_k hmI using fun k : ℕ ↦ hF_ih k (ε / (2 * (K + 1 : ℝ))) (by positivity)
    let M : ℕ := (Finset.range K).sup m_k
    let J_k : ℕ → Finset (Fin M → Bool) := fun k ↦
      if hk : k < K then
        Finset.univ.filter fun c : Fin M → Bool ↦
          (fun j : Fin (m_k k) ↦
            c ⟨j.val, lt_of_lt_of_le j.isLt
              (Finset.le_sup (f := m_k) (Finset.mem_range.mpr hk))⟩) ∈ I_k k
      else ∅
    let J : Finset (Fin M → Bool) := (Finset.range K).biUnion J_k
    refine ⟨M, J, ?_⟩
    have hJU : (⋃ c ∈ J, cantorCyl M c) =
        ⋃ k ∈ Finset.range K, (⋃ b ∈ I_k k, cantorCyl (m_k k) b) := by
      have heq_k : ∀ k ∈ Finset.range K,
          (⋃ c ∈ J_k k, cantorCyl M c) = ⋃ b ∈ I_k k, cantorCyl (m_k k) b := by
        intro k hk
        have hk' : k < K := Finset.mem_range.mp hk
        have hmle : m_k k ≤ M := Finset.le_sup (f := m_k) hk
        ext x
        simp only [J_k, hk', ↓reduceDIte, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_univ, true_and, exists_prop]
        constructor
        · rintro ⟨c, hcI, hxc⟩
          refine ⟨fun j ↦ c ⟨j.val, lt_of_lt_of_le j.isLt hmle⟩, hcI, fun j ↦ ?_⟩
          exact hxc ⟨j.val, lt_of_lt_of_le j.isLt hmle⟩
        · rintro ⟨b, hbI, hxb⟩
          refine ⟨fun j ↦ x j.val, ?_, fun _ ↦ rfl⟩
          have hb_eq : (fun j : Fin (m_k k) ↦ x j.val) = b := funext fun j ↦ hxb j
          simpa only [hb_eq] using hbI
      calc (⋃ c ∈ J, cantorCyl M c)
          = ⋃ k ∈ Finset.range K, (⋃ c ∈ J_k k, cantorCyl M c) := by
              ext x; simp [J]
        _ = ⋃ k ∈ Finset.range K, (⋃ b ∈ I_k k, cantorCyl (m_k k) b) :=
              Set.iUnion₂_congr heq_k
    rw [hJU]
    have hsplit : (⋃ k : ℕ, F k) =
        ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) ∪
          (⋃ k ∈ Finset.range K, F k) := by
      ext x
      by_cases hx : x ∈ ⋃ k ∈ Finset.range K, F k
      · simp only [Set.mem_union, Set.mem_sdiff, hx, not_true_eq_false, and_false, false_or,
          iff_true]
        obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx
        exact Set.mem_iUnion.mpr ⟨k, hxk⟩
      · simp only [Set.mem_union, Set.mem_sdiff, hx, not_false_eq_true, and_true, or_false]
    have hsub_all : symmDiff (⋃ k : ℕ, F k)
          (⋃ k ∈ Finset.range K, (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) ⊆
        ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) ∪
          ⋃ k ∈ Finset.range K, symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b) := by
      conv_lhs => rw [hsplit]
      exact (symmDiff_union_left_subset _ _ _).trans
        (Set.union_subset_union_right _ (symmDiff_biUnion_finset_subset _ _ _))
    have hsum_lt :
        ∑ k ∈ Finset.range K, μ (symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) ≤
          ENNReal.ofReal (ε / 2) := by
      have hterm : ∀ k ∈ Finset.range K,
          μ (symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) ≤
            ENNReal.ofReal (ε / (2 * (K + 1 : ℝ))) := fun k _ ↦ (hmI k).le
      calc ∑ k ∈ Finset.range K, μ (symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b))
          ≤ ∑ _k ∈ Finset.range K, ENNReal.ofReal (ε / (2 * (K + 1 : ℝ))) :=
              Finset.sum_le_sum hterm
        _ = (K : ℝ≥0∞) * ENNReal.ofReal (ε / (2 * (K + 1 : ℝ))) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal ((K : ℝ) * (ε / (2 * (K + 1 : ℝ)))) := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        _ ≤ ENNReal.ofReal (ε / 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hle1 : (K : ℝ) / (K + 1 : ℝ) ≤ 1 :=
                div_le_one_of_le₀ (by linarith) (by positivity)
              calc (K : ℝ) * (ε / (2 * (K + 1 : ℝ)))
                  = ((K : ℝ) / (K + 1 : ℝ)) * (ε / 2) := by
                      have hK1 : (K : ℝ) + 1 ≠ 0 := by positivity
                      field_simp
                _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
                _ = ε / 2 := one_mul _
    calc μ (symmDiff (⋃ k : ℕ, F k)
          (⋃ k ∈ Finset.range K, (⋃ b ∈ I_k k, cantorCyl (m_k k) b)))
        ≤ μ (((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) ∪
            ⋃ k ∈ Finset.range K, symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) :=
          measure_mono hsub_all
      _ ≤ μ ((⋃ k : ℕ, F k) \ (⋃ k ∈ Finset.range K, F k)) +
            μ (⋃ k ∈ Finset.range K,
              symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (ε / 3) +
            ∑ k ∈ Finset.range K,
              μ (symmDiff (F k) (⋃ b ∈ I_k k, cantorCyl (m_k k) b)) :=
          add_le_add hK_tail (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 2) := add_le_add le_rfl hsum_lt
      _ = ENNReal.ofReal (ε / 3 + ε / 2) :=
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma cantorProj_empty (sk : CountableSkeleton H N) :
    cantorProj sk MeasurableSet.empty = 0 := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [inner_cantorProj_eq sk MeasurableSet.empty, setIntegral_empty, zero_apply, inner_zero_left]

lemma cantorProj_inner_eq_zero_of_disjoint (sk : CountableSkeleton H N)
    {A B : Set CantorSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) (u v : H) :
    ⟪cantorProj sk hA u, cantorProj sk hB v⟫_ℂ = 0 := by
  calc ⟪cantorProj sk hA u, cantorProj sk hB v⟫_ℂ
      = ⟪(star (cantorProj sk hB) * cantorProj sk hA) u, v⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        rfl
    _ = ⟪(cantorProj sk hB * cantorProj sk hA) u, v⟫_ℂ := by rw [cantorProj_star sk hB]
    _ = ⟪cantorProj sk (hB.inter hA) u, v⟫_ℂ := by rw [cantorProj_mul sk hB hA]
    _ = 0 := by
        have hempty : B ∩ A = ∅ := hdisj.symm.inter_eq
        rw [cantorProj_congr sk (hB.inter hA) MeasurableSet.empty hempty,
          cantorProj_empty sk, zero_apply, inner_zero_left]

lemma cantorProj_union_disjoint (sk : CountableSkeleton H N)
    {A B : Set CantorSpace} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hdisj : Disjoint A B) :
    cantorProj sk (hA.union hB) = cantorProj sk hA + cantorProj sk hB := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [add_apply, inner_add_left,
    inner_cantorProj_eq sk (hA.union hB), inner_cantorProj_eq sk hA,
    inner_cantorProj_eq sk hB]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hint := integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv
  exact setIntegral_union hdisj hB hint.integrableOn hint.integrableOn

lemma cantorProj_cantorCyl (sk : CountableSkeleton H N) (m : ℕ) (b : Fin m → Bool) :
    cantorProj sk (isClopen_cantorCyl m b).2.measurableSet = cylProj sk.z m b := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [inner_cantorProj_eq sk (isClopen_cantorCyl m b).2.measurableSet]
  have hae := fiberDensity_cylProj sk u v m b
  have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
    (cantorCyl_zero Fin.elim0).symm
  rw [skMeasure_def] at hae ⊢
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hcu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (cylProj sk.z m b u)
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have h1 : ⟪cylProj sk.z m b u, v⟫_ℂ =
      ∫ x, fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) (cylProj sk.z m b u) v x
        ∂domMeasure sk.z sk.hz_proj sk.hz_comm := by
    rw [← setIntegral_univ, huniv,
      setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm hcu hv 0 Fin.elim0,
      cylProj_zero]
    rfl
  have hind : (fun a ↦ (cantorCyl m b).indicator (fun _ ↦ (1 : ℂ)) a *
      fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) u v a) =
      (cantorCyl m b).indicator (fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) u v) := by
    ext x; by_cases hx : x ∈ cantorCyl m b <;> simp [hx]
  rw [h1, integral_congr_ae hae, hind,
    integral_indicator (isClopen_cantorCyl m b).2.measurableSet]

lemma cantorProj_biUnion_cantorCyl (sk : CountableSkeleton H N)
    (m : ℕ) (I : Finset (Fin m → Bool)) :
    cantorProj sk (MeasurableSet.biUnion I.countable_toSet
        fun b _ ↦ (isClopen_cantorCyl m b).2.measurableSet) =
      ∑ b ∈ I, cylProj sk.z m b := by
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  rw [inner_cantorProj_eq sk, sum_apply, sum_inner]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hint := integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hu hv
  change (∫ x in ⋃ b ∈ I, cantorCyl m b, fiberDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm) u v x
      ∂domMeasure sk.z sk.hz_proj sk.hz_comm) = _
  rw [integral_biUnion_finset I (fun b _ ↦ (isClopen_cantorCyl m b).2.measurableSet)
    (fun b₁ _ b₂ _ hne ↦ cantorCyl_pairwiseDisjoint m hne) (fun _ _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← cantorProj_cantorCyl sk m b,
    inner_cantorProj_eq sk (isClopen_cantorCyl m b).2.measurableSet]
  rw [skMeasure_def]

lemma norm_sq_cantorProj_diff (sk : CountableSkeleton H N)
    {A B : Set CantorSpace} (hA : MeasurableSet A) (hB : MeasurableSet B) (u : H) :
    ‖(cantorProj sk hA - cantorProj sk hB) u‖ ^ 2 =
      ∫ x in symmDiff A B,
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u x ∂skMeasure sk := by
  have hAB_eq : A = (A ∩ B) ∪ (A \ B) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hBA_eq : B = (A ∩ B) ∪ (B \ A) := by
    ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hd1 : Disjoint (A ∩ B) (A \ B) :=
    disjoint_sdiff_self_right.mono_left Set.inter_subset_right
  have hd2 : Disjoint (A ∩ B) (B \ A) := disjoint_sdiff_self_right.mono_left Set.inter_subset_left
  have hPA : cantorProj sk hA =
      cantorProj sk (hA.inter hB) + cantorProj sk (hA.diff hB) := by
    rw [cantorProj_congr sk hA ((hA.inter hB).union (hA.diff hB)) hAB_eq,
      cantorProj_union_disjoint sk (hA.inter hB) (hA.diff hB) hd1]
  have hPB : cantorProj sk hB =
      cantorProj sk (hA.inter hB) + cantorProj sk (hB.diff hA) := by
    rw [cantorProj_congr sk hB ((hA.inter hB).union (hB.diff hA)) hBA_eq,
      cantorProj_union_disjoint sk (hA.inter hB) (hB.diff hA) hd2]
  have hsub : cantorProj sk hA - cantorProj sk hB =
      cantorProj sk (hA.diff hB) - cantorProj sk (hB.diff hA) := by
    rw [hPA, hPB]; abel
  rw [hsub, sub_apply]
  have hd_diff : Disjoint (A \ B) (B \ A) := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1
  have horth : ⟪cantorProj sk (hA.diff hB) u, cantorProj sk (hB.diff hA) u⟫_ℂ = 0 :=
    cantorProj_inner_eq_zero_of_disjoint sk (hA.diff hB) (hB.diff hA) hd_diff u u
  have hnorm_sq : ‖cantorProj sk (hA.diff hB) u - cantorProj sk (hB.diff hA) u‖ ^ 2 =
      ‖cantorProj sk (hA.diff hB) u‖ ^ 2 + ‖cantorProj sk (hB.diff hA) u‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), horth, RCLike.re_eq_complex_re, Complex.zero_re,
      mul_zero, sub_zero]
  rw [hnorm_sq, norm_sq_cantorProj sk (hA.diff hB) u, norm_sq_cantorProj sk (hB.diff hA) u]
  rw [skMeasure_def]
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hint := integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm u hu
  rw [← setIntegral_union hd_diff (hB.diff hA) hint.integrableOn hint.integrableOn]
  rfl

private lemma exists_pos_setIntegral_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_int : Integrable g μ)
    (hg_nn : ∀ᵐ x ∂μ, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Set α, MeasurableSet D → μ D < ENNReal.ofReal δ →
      ∫ x in D, g x ∂μ < ε := by
  let g_trunc : ℕ → α → ℝ := fun n x ↦ min (g x) (n : ℝ)
  have h_meas : ∀ n : ℕ, AEStronglyMeasurable (g_trunc n) μ := fun n ↦
    (continuous_id.min continuous_const).comp_aestronglyMeasurable hg_int.aestronglyMeasurable
  have h_bound : ∀ n : ℕ, ∀ᵐ x ∂μ, ‖g_trunc n x‖ ≤ ‖g x‖ + 1 := fun n ↦ by
    filter_upwards [hg_nn] with x hx
    have hnn : 0 ≤ g_trunc n x := le_min hx (Nat.cast_nonneg n)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hx]
    exact (min_le_left _ _).trans (by linarith)
  have h_lim : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ g_trunc n x) atTop (𝓝 (g x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (g x)
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
    have hle : g x ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    exact min_eq_left hle
  have htend : Tendsto (fun n : ℕ ↦ ∫ x, g_trunc n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖ + 1) h_meas
      (hg_int.norm.add (integrable_const 1)) h_bound h_lim
  have hdiff_tend : Tendsto (fun n : ℕ ↦ ∫ x, (g x - g_trunc n x) ∂μ) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, ∫ x, (g x - g_trunc n x) ∂μ =
        (∫ x, g x ∂μ) - (∫ x, g_trunc n x ∂μ) := fun n ↦ by
      refine integral_sub hg_int ?_
      refine Integrable.mono' (hg_int.norm.add (integrable_const 1)) (h_meas n) (h_bound n)
    simp_rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ x, g x ∂μ)).sub htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend (ε / 2) (half_pos hε)
  have hN_lt : ∫ x, (g x - g_trunc N x) ∂μ < ε / 2 := by
    have h0 := hN N le_rfl
    have hnn : 0 ≤ ∫ x, (g x - g_trunc N x) ∂μ := integral_nonneg fun x ↦ sub_nonneg.mpr
      (min_le_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
  let δ := ε / (2 * (N + 1 : ℝ))
  refine ⟨δ, by positivity, fun D hD hD_lt ↦ ?_⟩
  have hD_toReal : (μ D).toReal < δ := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hD_lt
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have htrunc_int : Integrable (g_trunc N) μ :=
    Integrable.mono' (hg_int.norm.add (integrable_const 1)) (h_meas N) (h_bound N)
  have hsplit : ∫ x in D, g x ∂μ =
      (∫ x in D, g_trunc N x ∂μ) + (∫ x in D, (g x - g_trunc N x) ∂μ) := by
    have hsum := integral_add (htrunc_int.integrableOn (s := D))
      ((hg_int.sub htrunc_int).integrableOn (s := D))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hsum
    rw [← hsum]
    refine setIntegral_congr_fun hD fun x _ ↦ by simp
  have h1 : ∫ x in D, g_trunc N x ∂μ ≤ (N : ℝ) * (μ D).toReal := by
    calc ∫ x in D, g_trunc N x ∂μ
        ≤ ∫ _x in D, (N : ℝ) ∂μ :=
          setIntegral_mono_on htrunc_int.integrableOn (integrable_const (N : ℝ)).integrableOn
            hD fun x _ ↦ min_le_right _ _
      _ = (N : ℝ) * (μ D).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
  have h1_lt : (N : ℝ) * (μ D).toReal < ε / 2 := by
    calc (N : ℝ) * (μ D).toReal
        ≤ (N : ℝ) * δ := mul_le_mul_of_nonneg_left hD_toReal.le (Nat.cast_nonneg N)
      _ = ((N : ℝ) / (N + 1 : ℝ)) * (ε / 2) := by
          dsimp only [δ]
          have : (N : ℝ) + 1 ≠ 0 := by positivity
          field_simp
      _ < 1 * (ε / 2) :=
          mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr (by linarith)) (half_pos hε)
      _ = ε / 2 := one_mul _
  have h2 : ∫ x in D, (g x - g_trunc N x) ∂μ ≤ ∫ x, (g x - g_trunc N x) ∂μ :=
    setIntegral_le_integral (hg_int.sub htrunc_int)
      (Eventually.of_forall fun x ↦ sub_nonneg.mpr (min_le_left _ _))
  linarith

/-- For any measurable `S ⊆ CantorSpace`, finite tuple of vectors `u`, and `ε > 0`, there is a
finite disjoint union `U` of `CantorSpace` cylinders with
`‖(cantorProj S - cantorProj U) uᵢ‖ < ε`. -/
lemma exists_cantorCyl_finset_cantorProj_approx (sk : CountableSkeleton H N)
    {S : Set CantorSpace} (hS : MeasurableSet S) {k : ℕ} (u : Fin k → H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (I : Finset (Fin m → Bool)),
      ∀ i : Fin k,
        ‖(cantorProj sk hS - ∑ b ∈ I, cylProj sk.z m b) (u i)‖ < ε := by
  have hdel : ∀ i : Fin k, ∃ δ : ℝ, 0 < δ ∧
      ∀ D : Set CantorSpace, MeasurableSet D → skMeasure sk D < ENNReal.ofReal δ →
        ∫ x in D, cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (u i) x
          ∂skMeasure sk < ε ^ 2 := fun i ↦ by
    rw [skMeasure_def]
    have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
    have hui := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (u i)
    exact exists_pos_setIntegral_lt (domMeasure sk.z sk.hz_proj sk.hz_comm)
      (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (u i) hui)
      (ae_of_all _ (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) (u i)))
      (sq_pos_of_pos hε)
  choose δf hδ_pos hδ_bd using hdel
  let δ : ℝ := if hk : k = 0 then 1 else
    (Finset.univ : Finset (Fin k)).inf'
      ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ δf
  have hδ_pos' : 0 < δ := by
    dsimp only [δ]
    split_ifs with hk
    · exact zero_lt_one
    · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ_pos i
  have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
  obtain ⟨m, I, hmI⟩ := exists_cantorCyl_finset_symmDiff_lt (skMeasure sk) hS hδ_pos'
  refine ⟨m, I, fun i ↦ ?_⟩
  have hU_meas : MeasurableSet (⋃ b ∈ I, cantorCyl m b) :=
    MeasurableSet.biUnion I.countable_toSet fun b _ ↦ (isClopen_cantorCyl m b).2.measurableSet
  rw [← cantorProj_biUnion_cantorCyl sk m I]
  have hsq : ‖(cantorProj sk hS - cantorProj sk hU_meas) (u i)‖ ^ 2 < ε ^ 2 := by
    rw [norm_sq_cantorProj_diff sk hS hU_meas (u i)]
    refine hδ_bd i _ (hS.symmDiff hU_meas) (hmI.trans_le (ENNReal.ofReal_le_ofReal ?_))
    dsimp only [δ]
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    simp only [hk0, ↓reduceDIte]
    exact Finset.inf'_le _ (Finset.mem_univ i)
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq

end CantorCylApprox

section FiberGluedOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma gramForm_sub_left'' (G : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ - f₂) g = gramForm G f₁ g - gramForm G f₂ g := by
  simp_rw [gramForm_def]
  have e0 : ∑ i ∈ (f₁ - f₂).support, ∑ j ∈ g.support,
        star ((f₁ - f₂) i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support,
        star ((f₁ - f₂) i) * g j * G i j :=
    Finset.sum_subset Finsupp.support_sub fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e1 : ∑ i ∈ f₁.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e2 : ∑ i ∈ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [e0, e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ j ∈ g.support, star (h i) * g j * G i j) =
        star (h i) * ∑ j ∈ g.support, g j * G i j := fun h ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs (f₁ - f₂), hs f₁, hs f₂, sub_apply, star_sub, sub_mul]

lemma gramForm_add_left'' (G : ℕ → ℕ → ℂ) (f₁ f₂ g : ℕ →₀ ℂ) :
    gramForm G (f₁ + f₂) g = gramForm G f₁ g + gramForm G f₂ g := by
  simp_rw [gramForm_def]
  have e0 : ∑ i ∈ (f₁ + f₂).support, ∑ j ∈ g.support,
        star ((f₁ + f₂) i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support,
        star ((f₁ + f₂) i) * g j * G i j :=
    Finset.sum_subset Finsupp.support_add fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e1 : ∑ i ∈ f₁.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₁ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  have e2 : ∑ i ∈ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j =
      ∑ i ∈ f₁.support ∪ f₂.support, ∑ j ∈ g.support, star (f₂ i) * g j * G i j :=
    Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi]
  rw [e0, e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ j ∈ g.support, star (h i) * g j * G i j) =
        star (h i) * ∑ j ∈ g.support, g j * G i j := fun h ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hs (f₁ + f₂), hs f₁, hs f₂, add_apply, star_add, add_mul]

lemma gramForm_smul_left'' (G : ℕ → ℕ → ℂ) (c : ℂ) (f g : ℕ →₀ ℂ) :
    gramForm G (c • f) g = star c * gramForm G f g := by
  simp_rw [gramForm_def]
  have hsm : (c • f).support ⊆ f.support := Finsupp.support_smul
  rw [Finset.sum_subset hsm (fun i _ hi ↦ by
    simp [Finsupp.notMem_support_iff.mp hi]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma gramForm_sub_right'' (G : ℕ → ℕ → ℂ) (f g₁ g₂ : ℕ →₀ ℂ) :
    gramForm G f (g₁ - g₂) = gramForm G f g₁ - gramForm G f g₂ := by
  simp_rw [gramForm_def]
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ i ∈ f.support, ∑ j ∈ h.support, star (f i) * h j * G i j) =
        ∑ j ∈ h.support, h j * ∑ i ∈ f.support, star (f i) * G i j := fun h ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs (g₁ - g₂), hs g₁, hs g₂]
  have e0 : ∑ j ∈ (g₁ - g₂).support,
        (g₁ - g₂) j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support,
        (g₁ - g₂) j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finsupp.support_sub fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  have e1 : ∑ j ∈ g₁.support, g₁ j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support, g₁ j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  have e2 : ∑ j ∈ g₂.support, g₂ j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support, g₂ j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [e0, e1, e2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_apply, sub_mul]

lemma gramForm_add_right'' (G : ℕ → ℕ → ℂ) (f g₁ g₂ : ℕ →₀ ℂ) :
    gramForm G f (g₁ + g₂) = gramForm G f g₁ + gramForm G f g₂ := by
  simp_rw [gramForm_def]
  have hs : ∀ h : ℕ →₀ ℂ,
      (∑ i ∈ f.support, ∑ j ∈ h.support, star (f i) * h j * G i j) =
        ∑ j ∈ h.support, h j * ∑ i ∈ f.support, star (f i) * G i j := fun h ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hs (g₁ + g₂), hs g₁, hs g₂]
  have e0 : ∑ j ∈ (g₁ + g₂).support,
        (g₁ + g₂) j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support,
        (g₁ + g₂) j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finsupp.support_add fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  have e1 : ∑ j ∈ g₁.support, g₁ j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support, g₁ j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  have e2 : ∑ j ∈ g₂.support, g₂ j * ∑ i ∈ f.support, star (f i) * G i j =
      ∑ j ∈ g₁.support ∪ g₂.support, g₂ j * ∑ i ∈ f.support, star (f i) * G i j :=
    Finset.sum_subset Finset.subset_union_right fun j _ hj ↦ by
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [e0, e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_apply, add_mul]

lemma gramForm_smul_right'' (G : ℕ → ℕ → ℂ) (c : ℂ) (f g : ℕ →₀ ℂ) :
    gramForm G f (c • g) = c * gramForm G f g := by
  simp_rw [gramForm_def]
  have hsm : (c • g).support ⊆ g.support := Finsupp.support_smul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_subset hsm (fun j _ hj ↦ by
    simp [Finsupp.notMem_support_iff.mp hj]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

lemma integrableOn_gramForm_mat (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    IntegrableOn (fun x ↦ gramForm (mat x) f g) E (skMeasure sk) := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hf := integrable_gramForm_fiberKernel sk f f
  have hg := integrable_gramForm_fiberKernel sk g g
  have hdom : IntegrableOn (fun x ↦ (‖gramForm (fiberKernel sk x) f f‖ +
      ‖gramForm (fiberKernel sk x) g g‖) / 2) E (skMeasure sk) :=
    ((hf.norm.add hg.norm).div_const 2).integrableOn
  refine Integrable.mono' hdom (measurable_gramForm_sigma hmat f g).aestronglyMeasurable.restrict ?_
  rw [ae_restrict_iff' hE]
  filter_upwards [ae_goodFiber sk] with x hgood hxE
  have hcs := gramForm_cs_of_cond hgood (h1 x hxE hgood) f g
  have hf_n : ‖fiberSpanVec sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
    change ‖fiberSpanMap sk x f‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood f
  have hg_n : ‖fiberSpanVec sk x g‖ ^ 2 = (gramForm (fiberKernel sk x) g g).re := by
    change ‖fiberSpanMap sk x g‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood g
  have ham : ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ ≤
      (‖fiberSpanVec sk x f‖ ^ 2 + ‖fiberSpanVec sk x g‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖fiberSpanVec sk x f‖ - ‖fiberSpanVec sk x g‖)]
  have h1' : (gramForm (fiberKernel sk x) f f).re ≤ ‖gramForm (fiberKernel sk x) f f‖ :=
    Complex.re_le_norm _
  have h2' : (gramForm (fiberKernel sk x) g g).re ≤ ‖gramForm (fiberKernel sk x) g g‖ :=
    Complex.re_le_norm _
  linarith [hcs, ham, hf_n, hg_n, h1', h2']

lemma integral_norm_gramForm_mat_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ‖∫ x in E, gramForm (mat x) f g ∂skMeasure sk‖ ≤
      ‖skSpanVec sk f‖ * ‖skSpanVec sk g‖ := by
  have hint := integrableOn_gramForm_mat sk hE hmat h1 f g
  have hint_f := (integrable_gramForm_fiberKernel sk f f).re.integrableOn (s := E)
  have hint_g := (integrable_gramForm_fiberKernel sk g g).re.integrableOn (s := E)
  have hf_le : ∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk ≤
      ‖skSpanVec sk f‖ ^ 2 := by
    rw [← integral_gramForm_fiberKernel_eq sk f]
    refine setIntegral_le_integral (integrable_gramForm_fiberKernel sk f f).re ?_
    filter_upwards [ae_goodFiber sk] with x hgood; exact hgood.psd f
  have hg_le : ∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk ≤
      ‖skSpanVec sk g‖ ^ 2 := by
    rw [← integral_gramForm_fiberKernel_eq sk g]
    refine setIntegral_le_integral (integrable_gramForm_fiberKernel sk g g).re ?_
    filter_upwards [ae_goodFiber sk] with x hgood; exact hgood.psd g
  have hbd : ∀ t : ℝ, 0 < t →
      ∫ x in E, ‖gramForm (mat x) f g‖ ∂skMeasure sk ≤
        (2 * t)⁻¹ * ‖skSpanVec sk f‖ ^ 2 +
          (t / 2) * ‖skSpanVec sk g‖ ^ 2 := fun t ht ↦ by
    have hpt : ∀ᵐ x ∂(skMeasure sk).restrict E,
        ‖gramForm (mat x) f g‖ ≤
          (2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
            (t / 2) * (gramForm (fiberKernel sk x) g g).re := by
      rw [ae_restrict_iff' hE]
      filter_upwards [ae_goodFiber sk] with x hgood hxE
      have hcs := gramForm_cs_of_cond hgood (h1 x hxE hgood) f g
      have hsq : ‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖ ≤
          (2 * t)⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 +
            (t / 2) * ‖fiberSpanVec sk x g‖ ^ 2 := by
        have h4 : 0 ≤ t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 -
            2 * (‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖) +
            t * ‖fiberSpanVec sk x g‖ ^ 2 := by
          have hid : t * (t⁻¹ * ‖fiberSpanVec sk x f‖ - ‖fiberSpanVec sk x g‖) ^ 2 =
              t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 -
                2 * (‖fiberSpanVec sk x f‖ * ‖fiberSpanVec sk x g‖) +
                t * ‖fiberSpanVec sk x g‖ ^ 2 := by
            field_simp [ht.ne']; ring
          rw [← hid]; exact mul_nonneg ht.le (sq_nonneg _)
        have h1' : 2 * ((2 * t)⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 +
            (t / 2) * ‖fiberSpanVec sk x g‖ ^ 2) =
            t⁻¹ * ‖fiberSpanVec sk x f‖ ^ 2 + t * ‖fiberSpanVec sk x g‖ ^ 2 := by
          field_simp [ht.ne']
        linarith
      have hf_n : ‖fiberSpanVec sk x f‖ ^ 2 = (gramForm (fiberKernel sk x) f f).re := by
        change ‖fiberSpanMap sk x f‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood f
      have hg_n : ‖fiberSpanVec sk x g‖ ^ 2 = (gramForm (fiberKernel sk x) g g).re := by
        change ‖fiberSpanMap sk x g‖ ^ 2 = _; exact norm_sq_fiberSpanMap hgood g
      rw [← hf_n, ← hg_n]; exact hcs.trans hsq
    have hint_rhs := (hint_f.const_mul (2 * t)⁻¹).add (hint_g.const_mul (t / 2))
    have hsplit : ∫ x in E, ((2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
          (t / 2) * (gramForm (fiberKernel sk x) g g).re) ∂skMeasure sk =
        (2 * t)⁻¹ * (∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk) +
          (t / 2) * (∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk) := by
      have hadd := integral_add (hint_f.const_mul (2 * t)⁻¹) (hint_g.const_mul (t / 2))
      rw [integral_const_mul, integral_const_mul] at hadd
      exact hadd
    calc ∫ x in E, ‖gramForm (mat x) f g‖ ∂skMeasure sk
        ≤ ∫ x in E, ((2 * t)⁻¹ * (gramForm (fiberKernel sk x) f f).re +
            (t / 2) * (gramForm (fiberKernel sk x) g g).re) ∂skMeasure sk :=
          integral_mono_ae hint.norm hint_rhs hpt
      _ = (2 * t)⁻¹ * (∫ x in E, (gramForm (fiberKernel sk x) f f).re ∂skMeasure sk) +
            (t / 2) * (∫ x in E, (gramForm (fiberKernel sk x) g g).re ∂skMeasure sk) := hsplit
      _ ≤ (2 * t)⁻¹ * ‖skSpanVec sk f‖ ^ 2 +
            (t / 2) * ‖skSpanVec sk g‖ ^ 2 := by gcongr
  refine (norm_integral_le_integral_norm _).trans ?_
  by_cases hu0 : ‖skSpanVec sk f‖ = 0
  · rw [hu0, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    refine (hbd _ (by positivity : 0 < ε / (‖skSpanVec sk g‖ ^ 2 + 1))).trans ?_
    simp only [hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    calc (ε / (‖skSpanVec sk g‖ ^ 2 + 1) / 2) * ‖skSpanVec sk g‖ ^ 2
        ≤ (ε / (‖skSpanVec sk g‖ ^ 2 + 1)) * (‖skSpanVec sk g‖ ^ 2 + 1) := by
          have hden : 0 ≤ ‖skSpanVec sk g‖ ^ 2 + 1 := by positivity
          exact mul_le_mul (by linarith [div_nonneg hε.le hden]) (by linarith) (sq_nonneg _)
            (div_nonneg hε.le hden)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · by_cases hv0 : ‖skSpanVec sk g‖ = 0
    · rw [hv0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      refine (hbd _ (by positivity : 0 < ‖skSpanVec sk f‖ ^ 2 / ε)).trans ?_
      simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have heq : (2 * (‖skSpanVec sk f‖ ^ 2 / ε))⁻¹ *
          ‖skSpanVec sk f‖ ^ 2 = ε / 2 := by
        field_simp [hu0, hε.ne']
      linarith
    · have hu_pos : 0 < ‖skSpanVec sk f‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
      have hv_pos : 0 < ‖skSpanVec sk g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
      refine (hbd (‖skSpanVec sk f‖ / ‖skSpanVec sk g‖) (div_pos hu_pos hv_pos)).trans_eq ?_
      field_simp [hu0, hv0]; ring

/-- Dense-subspace linear functional induced by integrated measurable fiber matrix `mat`. -/
noncomputable def fiberGluedDualPre (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : Submodule.span ℂ (Set.range sk.v₀) →L[ℂ] ℂ :=
  let φ0 : Submodule.span ℂ (Set.range sk.v₀) →ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ ∫ x in E, gramForm (mat x) f (skSpanWitness sk v) ∂skMeasure sk
      map_add' := fun v₁ v₂ ↦ by
        have hsum : skSpanVec sk (skSpanWitness sk (v₁ + v₂) -
            (skSpanWitness sk v₁ + skSpanWitness sk v₂)) = 0 := by
          rw [map_sub, map_add, skSpanVec_witness, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_mat_le sk hE hmat h1 f
          (skSpanWitness sk (v₁ + v₂) - (skSpanWitness sk v₁ + skSpanWitness sk v₂))
        rw [hsum, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk (v₁ + v₂))
        have hi2 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk v₁)
        have hi3 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk v₂)
        have hae : (fun x ↦ gramForm (mat x) f
            (skSpanWitness sk (v₁ + v₂) - (skSpanWitness sk v₁ + skSpanWitness sk v₂))) =
            fun x ↦ gramForm (mat x) f (skSpanWitness sk (v₁ + v₂)) -
              (gramForm (mat x) f (skSpanWitness sk v₁) +
                gramForm (mat x) f (skSpanWitness sk v₂)) := by
          ext x; rw [gramForm_sub_right'', gramForm_add_right'']
        rw [hae] at hbd
        have hsub : ∫ x in E, gramForm (mat x) f (skSpanWitness sk (v₁ + v₂)) -
              (gramForm (mat x) f (skSpanWitness sk v₁) +
                gramForm (mat x) f (skSpanWitness sk v₂)) ∂skMeasure sk =
            (∫ x in E, gramForm (mat x) f (skSpanWitness sk (v₁ + v₂)) ∂skMeasure sk) -
              ((∫ x in E, gramForm (mat x) f (skSpanWitness sk v₁) ∂skMeasure sk) +
                (∫ x in E, gramForm (mat x) f (skSpanWitness sk v₂) ∂skMeasure sk)) := by
          have hs := integral_sub hi1 (hi2.add hi3)
          dsimp only [Pi.add_apply] at hs
          rw [integral_add hi2 hi3] at hs
          exact hs
        rw [hsub, sub_eq_zero] at hbd; exact hbd
      map_smul' := fun r v ↦ by
        have hsm : skSpanVec sk (skSpanWitness sk (r • v) - r • skSpanWitness sk v) = 0 := by
          rw [map_sub, map_smul, skSpanVec_witness, skSpanVec_witness]; simp [sub_self]
        have hbd := integral_norm_gramForm_mat_le sk hE hmat h1 f
          (skSpanWitness sk (r • v) - r • skSpanWitness sk v)
        rw [hsm, norm_zero, mul_zero, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk (r • v))
        have hi2 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk v)
        have hae : ∀ x,
            gramForm (mat x) f (skSpanWitness sk (r • v) - r • skSpanWitness sk v) =
            gramForm (mat x) f (skSpanWitness sk (r • v)) -
              r * gramForm (mat x) f (skSpanWitness sk v) := fun x ↦ by
          rw [gramForm_sub_right'', gramForm_smul_right'']
        simp_rw [hae] at hbd
        rw [integral_sub hi1 (hi2.const_mul r), integral_const_mul, sub_eq_zero] at hbd
        exact hbd }
  φ0.mkContinuous ‖skSpanVec sk f‖ fun v ↦ by
    simpa [φ0, skSpanVec_witness] using
      integral_norm_gramForm_mat_le sk hE hmat h1 f (skSpanWitness sk v)

/-- Bounded linear functional on `H` extending `fiberGluedDualPre`. -/
noncomputable def fiberGluedDual (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) : StrongDual ℂ H :=
  (fiberGluedDualPre sk hE hmat h1 f).extend
    (Submodule.span ℂ (Set.range sk.v₀)).subtypeL

lemma fiberGluedDual_apply_skSpanVec (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    fiberGluedDual sk hE hmat h1 f (skSpanVec sk g) =
      ∫ x in E, gramForm (mat x) f g ∂skMeasure sk := by
  have hg_mem : skSpanVec sk g ∈ Submodule.span ℂ (Set.range sk.v₀) := by
    simp only [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let u : Submodule.span ℂ (Set.range sk.v₀) := ⟨skSpanVec sk g, hg_mem⟩
  have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hsub : skSpanVec sk (skSpanWitness sk u - g) = 0 := by
    rw [map_sub, skSpanVec_witness]; exact sub_self _
  have hbd := integral_norm_gramForm_mat_le sk hE hmat h1 f (skSpanWitness sk u - g)
  rw [hsub, norm_zero, mul_zero, norm_le_zero_iff] at hbd
  have hi1 := integrableOn_gramForm_mat sk hE hmat h1 f (skSpanWitness sk u)
  have hi2 := integrableOn_gramForm_mat sk hE hmat h1 f g
  have hae : ∀ x, gramForm (mat x) f (skSpanWitness sk u - g) =
      gramForm (mat x) f (skSpanWitness sk u) - gramForm (mat x) f g := fun x ↦
    gramForm_sub_right'' _ _ _ _
  simp_rw [hae] at hbd
  rw [integral_sub hi1 hi2, sub_eq_zero] at hbd
  dsimp only [fiberGluedDual]
  change (fiberGluedDualPre sk hE hmat h1 f).extend
    (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
    ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
  rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]
  exact hbd

@[simp] theorem fiberGluedDual_zero_skSpanVec (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (g : ℕ →₀ ℂ) :
    fiberGluedDual sk hE hmat h1 0 (skSpanVec sk g) = 0 := by
  rw [fiberGluedDual_apply_skSpanVec]; simp [gramForm_def]

lemma norm_fiberGluedDual_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f : ℕ →₀ ℂ) :
    ‖fiberGluedDual sk hE hmat h1 f‖ ≤ ‖skSpanVec sk f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have hcont : Continuous fun v : H ↦
      ‖fiberGluedDual sk hE hmat h1 f v‖ - ‖skSpanVec sk f‖ * ‖v‖ :=
    ((fiberGluedDual sk hE hmat h1 f).continuous.norm).sub
      (continuous_const.mul continuous_norm)
  have hle0 : ∀ v : H,
      ‖fiberGluedDual sk hE hmat h1 f v‖ - ‖skSpanVec sk f‖ * ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    have hu_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL u =
        skSpanVec sk (skSpanWitness sk u) := (skSpanVec_witness sk u).symm
    rw [hu_eq, fiberGluedDual_apply_skSpanVec sk hE hmat h1 f (skSpanWitness sk u)]
    exact sub_nonpos.mpr (integral_norm_gramForm_mat_le sk hE hmat h1 f (skSpanWitness sk u))
  exact sub_nonpos.mp (hle0 w)

/-- Pre-operator on the dense skeleton span induced by `fiberGluedDual`. -/
noncomputable def fiberGluedOpPre (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    Submodule.span ℂ (Set.range sk.v₀) →L[ℂ] H :=
  let L : Submodule.span ℂ (Set.range sk.v₀) →ₗ[ℂ] H :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℂ H).symm
          (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u))
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext w
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add, add_apply]
        refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) w
          (isClosed_eq (fiberGluedDual sk hE hmat h1 _).continuous
            ((fiberGluedDual sk hE hmat h1 _).continuous.add
              (fiberGluedDual sk hE hmat h1 _).continuous)) fun v ↦ ?_
        have hv_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL v =
            skSpanVec sk (skSpanWitness sk v) := (skSpanVec_witness sk v).symm
        change (fiberGluedDual sk hE hmat h1 _) _ =
          (fiberGluedDual sk hE hmat h1 _) _ + (fiberGluedDual sk hE hmat h1 _) _
        rw [hv_eq, fiberGluedDual_apply_skSpanVec, fiberGluedDual_apply_skSpanVec,
          fiberGluedDual_apply_skSpanVec]
        have hsum : skSpanVec sk (skSpanWitness sk (u₁ + u₂) -
            (skSpanWitness sk u₁ + skSpanWitness sk u₂)) = 0 := by
          rw [map_sub, map_add, skSpanVec_witness, skSpanVec_witness, skSpanVec_witness]
          simp [sub_self]
        have hbd := integral_norm_gramForm_mat_le sk hE hmat h1
          (skSpanWitness sk (u₁ + u₂) - (skSpanWitness sk u₁ + skSpanWitness sk u₂))
          (skSpanWitness sk v)
        rw [hsum, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_mat sk hE hmat h1
          (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v)
        have hi2 := integrableOn_gramForm_mat sk hE hmat h1
          (skSpanWitness sk u₁) (skSpanWitness sk v)
        have hi3 := integrableOn_gramForm_mat sk hE hmat h1
          (skSpanWitness sk u₂) (skSpanWitness sk v)
        have hae : (fun x ↦ gramForm (mat x) (skSpanWitness sk (u₁ + u₂) -
              (skSpanWitness sk u₁ + skSpanWitness sk u₂)) (skSpanWitness sk v)) =
            fun x ↦ gramForm (mat x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v) -
              (gramForm (mat x) (skSpanWitness sk u₁) (skSpanWitness sk v) +
                gramForm (mat x) (skSpanWitness sk u₂) (skSpanWitness sk v)) := by
          ext x; rw [gramForm_sub_left'', gramForm_add_left'']
        rw [hae] at hbd
        have hsub :
            ∫ x in E, gramForm (mat x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v) -
              (gramForm (mat x) (skSpanWitness sk u₁) (skSpanWitness sk v) +
                gramForm (mat x) (skSpanWitness sk u₂) (skSpanWitness sk v)) ∂skMeasure sk =
            (∫ x in E, gramForm (mat x) (skSpanWitness sk (u₁ + u₂)) (skSpanWitness sk v)
              ∂skMeasure sk) -
              ((∫ x in E, gramForm (mat x) (skSpanWitness sk u₁) (skSpanWitness sk v)
                ∂skMeasure sk) +
                (∫ x in E, gramForm (mat x) (skSpanWitness sk u₂) (skSpanWitness sk v)
                  ∂skMeasure sk)) := by
          have hs := integral_sub hi1 (hi2.add hi3)
          dsimp only [Pi.add_apply] at hs
          rw [integral_add hi2 hi3] at hs
          exact hs
        rw [hsub, sub_eq_zero] at hbd; exact hbd
      map_smul' := fun r u ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext w
        have hsymm : (InnerProductSpace.toDual ℂ H)
            (r • (InnerProductSpace.toDual ℂ H).symm
              (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u))) w =
            star r * fiberGluedDual sk hE hmat h1 (skSpanWitness sk u) w := by
          change ⟪r • (InnerProductSpace.toDual ℂ H).symm
            (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u)), w⟫_ℂ = _
          rw [inner_smul_left, InnerProductSpace.toDual_symm_apply]; rfl
        simp only [LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply]
        rw [hsymm]
        refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) w
          (isClosed_eq (fiberGluedDual sk hE hmat h1 _).continuous
            (continuous_const.mul (fiberGluedDual sk hE hmat h1 _).continuous)) fun v ↦ ?_
        have hv_eq : (Submodule.span ℂ (Set.range sk.v₀)).subtypeL v =
            skSpanVec sk (skSpanWitness sk v) := (skSpanVec_witness sk v).symm
        change (fiberGluedDual sk hE hmat h1 _) _ =
          star r * (fiberGluedDual sk hE hmat h1 _) _
        rw [hv_eq, fiberGluedDual_apply_skSpanVec, fiberGluedDual_apply_skSpanVec]
        have hsm : skSpanVec sk (skSpanWitness sk (r • u) - r • skSpanWitness sk u) = 0 := by
          rw [map_sub, map_smul, skSpanVec_witness, skSpanVec_witness]; simp [sub_self]
        have hbd := integral_norm_gramForm_mat_le sk hE hmat h1
          (skSpanWitness sk (r • u) - r • skSpanWitness sk u) (skSpanWitness sk v)
        rw [hsm, norm_zero, zero_mul, norm_le_zero_iff] at hbd
        have hi1 := integrableOn_gramForm_mat sk hE hmat h1
          (skSpanWitness sk (r • u)) (skSpanWitness sk v)
        have hi2 := integrableOn_gramForm_mat sk hE hmat h1
          (skSpanWitness sk u) (skSpanWitness sk v)
        have hae : ∀ x,
            gramForm (mat x) (skSpanWitness sk (r • u) - r • skSpanWitness sk u)
              (skSpanWitness sk v) =
            gramForm (mat x) (skSpanWitness sk (r • u)) (skSpanWitness sk v) -
              star r * gramForm (mat x) (skSpanWitness sk u) (skSpanWitness sk v) := fun x ↦ by
          rw [gramForm_sub_left'', gramForm_smul_left'']
        simp_rw [hae] at hbd
        rw [integral_sub hi1 (hi2.const_mul (star r)), integral_const_mul, sub_eq_zero] at hbd
        exact hbd }
  L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    change ‖(InnerProductSpace.toDual ℂ H).symm
      (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u))‖ ≤ ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    exact (norm_fiberGluedDual_le sk hE hmat h1 _).trans_eq (by rw [skSpanVec_witness]; rfl)

/-- Bounded operator obtained by integrating a Borel family of fiber matrices `mat x` over a
measurable set `E ⊆ CantorSpace`. -/
noncomputable def fiberGluedOp (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) : H →L[ℂ] H :=
  (fiberGluedOpPre sk hE hmat h1).extend (Submodule.span ℂ (Set.range sk.v₀)).subtypeL

lemma inner_fiberGluedOp_skSpanVec (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (f g : ℕ →₀ ℂ) :
    ⟪fiberGluedOp sk hE hmat h1 (skSpanVec sk f), skSpanVec sk g⟫_ℂ =
      ∫ x in E, gramForm (mat x) f g ∂skMeasure sk := by
  have hf_mem : skSpanVec sk f ∈ Submodule.span ℂ (Set.range sk.v₀) := by
    simp only [skSpanVec_def, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let u : Submodule.span ℂ (Set.range sk.v₀) := ⟨skSpanVec sk f, hf_mem⟩
  have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  have hext : fiberGluedOp sk hE hmat h1 (skSpanVec sk f) =
      (InnerProductSpace.toDual ℂ H).symm
        (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u)) := by
    dsimp only [fiberGluedOp]
    change (fiberGluedOpPre sk hE hmat h1).extend
      (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
      ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
    rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]; rfl
  rw [hext, InnerProductSpace.toDual_symm_apply, fiberGluedDual_apply_skSpanVec]
  have hsub : skSpanVec sk (skSpanWitness sk u - f) = 0 := by
    rw [map_sub, skSpanVec_witness]; exact sub_self _
  have hbd := integral_norm_gramForm_mat_le sk hE hmat h1 (skSpanWitness sk u - f) g
  rw [hsub, norm_zero, zero_mul, norm_le_zero_iff] at hbd
  have hi1 := integrableOn_gramForm_mat sk hE hmat h1 (skSpanWitness sk u) g
  have hi2 := integrableOn_gramForm_mat sk hE hmat h1 f g
  have hae : ∀ x, gramForm (mat x) (skSpanWitness sk u - f) g =
      gramForm (mat x) (skSpanWitness sk u) g - gramForm (mat x) f g := fun x ↦
    gramForm_sub_left'' _ _ _ _
  simp_rw [hae] at hbd
  rw [integral_sub hi1 hi2, sub_eq_zero] at hbd
  exact hbd

lemma inner_fiberGluedOp_v0 (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (m n : ℕ) :
    ⟪fiberGluedOp sk hE hmat h1 (sk.v₀ m), sk.v₀ n⟫_ℂ =
      ∫ x in E, mat x m n ∂skMeasure sk := by
  have h := inner_fiberGluedOp_skSpanVec sk hE hmat h1 (Finsupp.single m 1) (Finsupp.single n 1)
  simpa [skSpanVec_single, gramForm_single] using h

lemma norm_fiberGluedOp_le (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    ‖fiberGluedOp sk hE hmat h1‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  rw [one_mul]
  have hcont : Continuous fun v : H ↦ ‖fiberGluedOp sk hE hmat h1 v‖ - ‖v‖ :=
    ((fiberGluedOp sk hE hmat h1).continuous.norm).sub continuous_norm
  have hle0 : ∀ v : H, ‖fiberGluedOp sk hE hmat h1 v‖ - ‖v‖ ≤ 0 := fun v ↦ by
    refine DenseRange.induction_on (denseRange_skSpanSubmodule sk) v
      (isClosed_le hcont continuous_const) fun u ↦ ?_
    have hui : IsUniformInducing (Submodule.span ℂ (Set.range sk.v₀)).subtypeL :=
      Isometry.isUniformInducing fun _ _ ↦ rfl
    have hext : fiberGluedOp sk hE hmat h1 ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) =
        (InnerProductSpace.toDual ℂ H).symm
          (fiberGluedDual sk hE hmat h1 (skSpanWitness sk u)) := by
      change (fiberGluedOpPre sk hE hmat h1).extend
        (Submodule.span ℂ (Set.range sk.v₀)).subtypeL
        ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u) = _
      rw [ContinuousLinearMap.extend_eq _ (denseRange_skSpanSubmodule sk) hui u]; rfl
    change ‖fiberGluedOp sk hE hmat h1 ((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u)‖ -
      ‖((Submodule.span ℂ (Set.range sk.v₀)).subtypeL u)‖ ≤ 0
    rw [hext, LinearIsometryEquiv.norm_map]
    refine sub_nonpos.mpr ((norm_fiberGluedDual_le sk hE hmat h1 _).trans_eq ?_)
    rw [skSpanVec_witness]; rfl
  exact sub_nonpos.mp (hle0 w)

lemma ext_of_forall_inner_v0 (sk : CountableSkeleton H N) {A B : H →L[ℂ] H}
    (hv : ∀ m n : ℕ, ⟪A (sk.v₀ m), sk.v₀ n⟫_ℂ = ⟪B (sk.v₀ m), sk.v₀ n⟫_ℂ) :
    A = B := by
  have hdense_v0 : DenseRange (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) := by
    have heq : (fun k : ℕ ↦ sk.v₀ (sk.denseIdx k)) = TopologicalSpace.denseSeq H := by
      ext k; exact sk.hdenseIdx k
    rw [heq]; exact TopologicalSpace.denseRange_denseSeq H
  ext u
  refine ext_inner_right ℂ fun v ↦ ?_
  have h1 : ∀ m : ℕ, ⟪A (sk.v₀ m), v⟫_ℂ = ⟪B (sk.v₀ m), v⟫_ℂ := fun m ↦ by
    have heq_f := hdense_v0.equalizer (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id) (funext fun k ↦ hv m (sk.denseIdx k))
    exact congrFun heq_f v
  have heq_u := hdense_v0.equalizer
    ((A.continuous).inner continuous_const)
    ((B.continuous).inner continuous_const) (funext fun k ↦ h1 (sk.denseIdx k))
  exact congrFun heq_u u

lemma fiberGluedOp_star (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E)
    {mat₁ mat₂ : CantorSpace → ℕ → ℕ → ℂ}
    (hmat₁ : Measurable mat₁) (hmat₂ : Measurable mat₂)
    (h1₁ : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat₁ x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (h1₂ : ∀ x ∈ E, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat₂ x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (hstar : ∀ x ∈ E, ∀ m l : ℕ, mat₁ x m l = star (mat₂ x l m)) :
    star (fiberGluedOp sk hE hmat₁ h1₁) = fiberGluedOp sk hE hmat₂ h1₂ := by
  refine ext_of_forall_inner_v0 sk fun m n ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ← inner_conj_symm]
  change star ⟪fiberGluedOp sk hE hmat₁ h1₁ (sk.v₀ n), sk.v₀ m⟫_ℂ =
    ⟪fiberGluedOp sk hE hmat₂ h1₂ (sk.v₀ m), sk.v₀ n⟫_ℂ
  rw [inner_fiberGluedOp_v0, inner_fiberGluedOp_v0]
  have hint : IntegrableOn (fun x ↦ mat₁ x n m) E (skMeasure sk) := by
    have h := integrableOn_gramForm_mat sk hE hmat₁ h1₁
      (Finsupp.single n 1) (Finsupp.single m 1)
    simpa [gramForm_single] using h
  have hcomp := ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hint
  have hcomp' : star (∫ x in E, mat₁ x n m ∂skMeasure sk) =
      ∫ x in E, star (mat₁ x n m) ∂skMeasure sk := by
    simpa using hcomp.symm
  rw [hcomp']
  refine setIntegral_congr_fun hE fun x hxE ↦ ?_
  rw [hstar x hxE n m, star_star]

lemma fiberGluedOp_congr (sk : CountableSkeleton H N)
    {E₁ E₂ : Set CantorSpace} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hE : E₁ = E₂)
    {mat₁ mat₂ : CantorSpace → ℕ → ℕ → ℂ}
    (hmat₁ : Measurable mat₁) (hmat₂ : Measurable mat₂)
    (h1₁ : ∀ x ∈ E₁, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat₁ x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (h1₂ : ∀ x ∈ E₂, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat₂ x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re)
    (hmat_eq : ∀ x ∈ E₁, ∀ m l : ℕ, mat₁ x m l = mat₂ x m l) :
    fiberGluedOp sk hE₁ hmat₁ h1₁ = fiberGluedOp sk hE₂ hmat₂ h1₂ := by
  refine ext_of_forall_inner_v0 sk fun m n ↦ ?_
  rw [inner_fiberGluedOp_v0, inner_fiberGluedOp_v0, ← hE]
  exact setIntegral_congr_fun hE₁ fun x hxE ↦ hmat_eq x hxE m n

lemma fiberGluedOp_empty (sk : CountableSkeleton H N)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ (∅ : Set CantorSpace), GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberGluedOp sk MeasurableSet.empty hmat h1 = 0 := by
  refine ext_of_forall_inner_v0 sk fun m n ↦ ?_
  rw [inner_fiberGluedOp_v0, setIntegral_empty, zero_apply, inner_zero_left]

lemma fiberGluedOp_union_disjoint (sk : CountableSkeleton H N)
    {E₁ E₂ : Set CantorSpace} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hdisj : Disjoint E₁ E₂)
    {mat : CantorSpace → ℕ → ℕ → ℂ} (hmat : Measurable mat)
    (h1 : ∀ x ∈ E₁ ∪ E₂, GoodFiber sk x → ∀ f g : ℕ →₀ ℚ × ℚ,
      ‖gramForm (mat x) (ratToComplexFinsupp f) (ratToComplexFinsupp g)‖ ^ 2 ≤
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp f)
          (ratToComplexFinsupp f)).re *
        (gramForm (fiberKernel sk x) (ratToComplexFinsupp g)
          (ratToComplexFinsupp g)).re) :
    fiberGluedOp sk (hE₁.union hE₂) hmat h1 =
      fiberGluedOp sk hE₁ hmat (fun x hx ↦ h1 x (Or.inl hx)) +
        fiberGluedOp sk hE₂ hmat (fun x hx ↦ h1 x (Or.inr hx)) := by
  refine ext_of_forall_inner_v0 sk fun m n ↦ ?_
  rw [add_apply, inner_add_left,
    inner_fiberGluedOp_v0, inner_fiberGluedOp_v0, inner_fiberGluedOp_v0]
  have hint₁ : IntegrableOn (fun x ↦ mat x m n) E₁ (skMeasure sk) := by
    have h := integrableOn_gramForm_mat sk hE₁ hmat (fun x hx ↦ h1 x (Or.inl hx))
      (Finsupp.single m 1) (Finsupp.single n 1)
    simpa [gramForm_single] using h
  have hint₂ : IntegrableOn (fun x ↦ mat x m n) E₂ (skMeasure sk) := by
    have h := integrableOn_gramForm_mat sk hE₂ hmat (fun x hx ↦ h1 x (Or.inr hx))
      (Finsupp.single m 1) (Finsupp.single n 1)
    simpa [gramForm_single] using h
  exact setIntegral_union hdisj hE₂ hint₁ hint₂

end FiberGluedOp

end VonNeumannAlgebra
