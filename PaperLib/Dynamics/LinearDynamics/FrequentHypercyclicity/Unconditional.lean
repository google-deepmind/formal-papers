module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unconditional Series Convergence and Permutation Equivalences

This module establishes the permutation characterization of unconditional series convergence on
complete seminormed additive commutative groups: a series `∑' n, u n` converges unconditionally if
and only if the rearranged partial sums `∑ k ∈ Finset.range N, u (σ k)` converge for every
permutation `σ : Equiv.Perm ℕ`, together with the three-way equivalence
`Dynamics.unconditional_summable_tfae` combining net summability, Cauchy finite-subset norm
vanishing, and permutation convergence.

## Main declarations

- `HasSum.tendsto_sum_perm_nat`: every unconditionally convergent series converges under every
  permutation of `ℕ`.
- `Dynamics.summable_of_forall_perm_tendsto_sum_nat`: Riemann--Orlicz converse on complete
  seminormed additive commutative groups.
- `Dynamics.summable_iff_forall_perm_tendsto_sum_nat`: biconditional between `Summable u` and
  convergence of all rearranged partial sums.
- `Dynamics.unconditional_summable_tfae`: three-way TFAE linking `Summable u`, Cauchy finite-subset
  vanishing, and permutation convergence.

## References

* Antoni López-Martínez, *Frequently hypercyclic composition operators on the little Lipschitz
  space of a rooted tree*, arXiv:2505.02397 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace HasSum

/-- If $u : \mathbb{N} \to X$ has unconditional sum $s$ in a topological additive commutative
monoid, then for every permutation $\sigma \in S_{\mathbb{N}}$ the rearranged partial sums
$\sum_{k=0}^{N-1} u(\sigma(k))$ converge to $s$ as $N \to \infty$. -/
theorem tendsto_sum_perm_nat {X : Type*} [AddCommMonoid X] [TopologicalSpace X]
    {u : ℕ → X} {s : X} (hu : HasSum u s) (σ : Equiv.Perm ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u (σ k)) Filter.atTop (nhds s) :=
  (σ.hasSum_iff.mpr hu).tendsto_sum_nat

end HasSum

namespace Dynamics

section UnconditionalSeries

private noncomputable def finsetBlockPerm {I J G : Finset ℕ}
    (hJ : J ⊆ I) (hG : G ⊆ I) (hcard : J.card = G.card) : I ≃ I := by
  classical
  let e₁ : J ≃ G := Finset.equivOfCardEq hcard
  have hcard_compl : (I \ J).card = (I \ G).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ, Finset.card_sdiff,
      Finset.inter_eq_left.mpr hG, hcard]
  let e₂ : (I \ J : Finset ℕ) ≃ (I \ G : Finset ℕ) := Finset.equivOfCardEq hcard_compl
  refine
    { toFun := fun k ↦ if hk : k.val ∈ J then ⟨(e₁ ⟨k.val, hk⟩).val, hG (e₁ ⟨k.val, hk⟩).property⟩
        else ⟨(e₂ ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).val,
          (Finset.mem_sdiff.mp (e₂ ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).property).1⟩
      invFun := fun k ↦ if hk : k.val ∈ G then ⟨(e₁.symm ⟨k.val, hk⟩).val, hJ (e₁.symm ⟨k.val,
        hk⟩).property⟩
        else ⟨(e₂.symm ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).val,
          (Finset.mem_sdiff.mp (e₂.symm ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).property).1⟩
      left_inv := fun k ↦ by
        by_cases hk : k.val ∈ J
        · have hmemG : (e₁ ⟨k.val, hk⟩).val ∈ G := (e₁ ⟨k.val, hk⟩).property
          ext; simp [hk, hmemG]
        · have hnotG : (e₂ ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).val ∉ G :=
            (Finset.mem_sdiff.mp (e₂ ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).property).2
          ext; simp [hk, hnotG]
      right_inv := fun k ↦ by
        by_cases hk : k.val ∈ G
        · have hmemJ : (e₁.symm ⟨k.val, hk⟩).val ∈ J := (e₁.symm ⟨k.val, hk⟩).property
          ext; simp [hk, hmemJ]
        · have hnotJ : (e₂.symm ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hk⟩⟩).val ∉ J :=
            (Finset.mem_sdiff.mp (e₂.symm ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property,
              hk⟩⟩).property).2
          ext; simp [hk, hnotJ] }

private lemma finsetBlockPerm_image_eq {I J G : Finset ℕ}
    (hJ : J ⊆ I) (hG : G ⊆ I) (hcard : J.card = G.card) :
    J.attach.image (fun k ↦ (finsetBlockPerm hJ hG hcard ⟨k.val, hJ k.property⟩).val) = G := by
  classical
  let e₁ : J ≃ G := Finset.equivOfCardEq hcard
  ext n
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨k, hk, rfl⟩
    simp [finsetBlockPerm, hk]
  · intro hn
    refine ⟨(e₁.symm ⟨n, hn⟩).val, (e₁.symm ⟨n, hn⟩).property, ?_⟩
    have hmem : (e₁.symm ⟨n, hn⟩).val ∈ J := (e₁.symm ⟨n, hn⟩).property
    simp [finsetBlockPerm, hmem, e₁]

private lemma exists_unique_block_of_strictMono {M : ℕ → ℕ} (hM0 : M 0 = 0) (hM : StrictMono M)
    (k : ℕ) : ∃ r : ℕ, k ∈ Finset.Ico (M r) (M (r + 1)) := by
  have hex : ∃ n : ℕ, k < M n := ⟨k + 1, lt_of_lt_of_le (Nat.lt_succ_self k) (hM.id_le (k + 1))⟩
  classical
  let n := Nat.find hex
  have hn_lt : k < M n := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, hM0] at hn_lt
    omega
  refine ⟨n - 1, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
  · have hnot : ¬ k < M (n - 1) := Nat.find_min hex (by omega)
    omega
  · rwa [Nat.sub_add_cancel hn_pos]

private lemma block_eq_of_mem_Ico {M : ℕ → ℕ} (hM : StrictMono M) {r₁ r₂ k : ℕ}
    (h₁ : k ∈ Finset.Ico (M r₁) (M (r₁ + 1))) (h₂ : k ∈ Finset.Ico (M r₂) (M (r₂ + 1))) :
    r₁ = r₂ := by
  rw [Finset.mem_Ico] at h₁ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hle : M (r₁ + 1) ≤ M r₂ := hM.monotone (by omega)
    omega
  · rfl
  · have hle : M (r₂ + 1) ≤ M r₁ := hM.monotone (by omega)
    omega

/-- In a complete seminormed additive commutative group, if the rearranged partial sums
$\sum_{k=0}^{N-1} u(\sigma(k))$ converge for every permutation $\sigma \in S_{\mathbb{N}}$, then
$u$ is unconditionally summable. -/
theorem summable_of_forall_perm_tendsto_sum_nat {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {u : ℕ → X}
    (hperm : ∀ σ : Equiv.Perm ℕ, ∃ s : X,
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u (σ k)) Filter.atTop (nhds s)) :
    Summable u := by
  classical
  by_contra hns
  rw [summable_iff_vanishing_norm] at hns
  push Not at hns
  obtain ⟨ε₀, hε₀, hbad⟩ := hns
  choose chooseG hchooseG using fun m : ℕ ↦ hbad (Finset.range m)
  let nextM : ℕ → ℕ := fun m ↦ max (m + 1) ((chooseG m).sup id + 1)
  let M : ℕ → ℕ := fun r ↦ nextM^[r] 0
  have hM0 : M 0 = 0 := rfl
  have hM_step : ∀ r : ℕ, M (r + 1) = nextM (M r) := fun r ↦
    Function.iterate_succ_apply' nextM r 0
  have hM_lt : ∀ r : ℕ, M r < M (r + 1) := fun r ↦ by
    rw [hM_step r]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (M r)) (le_max_left _ _)
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ hM_lt
  let G : ℕ → Finset ℕ := fun r ↦ chooseG (M r)
  let I : ℕ → Finset ℕ := fun r ↦ Finset.Ico (M r) (M (r + 1))
  have hG_sub : ∀ r : ℕ, G r ⊆ I r := fun r n hn ↦ by
    have hdisj := (hchooseG (M r)).1
    have hge : M r ≤ n := by
      by_contra hlt
      exact Finset.disjoint_left.mp hdisj hn (Finset.mem_range.mpr (by omega))
    have hlt : n < M (r + 1) := by
      rw [hM_step r]
      have hsup : n ≤ (chooseG (M r)).sup id := Finset.le_sup (f := id) hn
      exact lt_of_lt_of_le (Nat.lt_succ_of_le hsup) (le_max_right _ _)
    exact Finset.mem_Ico.mpr ⟨hge, hlt⟩
  let J : ℕ → Finset ℕ := fun r ↦ Finset.Ico (M r) (M r + (G r).card)
  have hJ_sub : ∀ r : ℕ, J r ⊆ I r := fun r ↦ by
    have hcard_le : (G r).card ≤ (I r).card := Finset.card_le_card (hG_sub r)
    rw [Nat.card_Ico] at hcard_le
    have hle := hM_lt r
    exact Finset.Ico_subset_Ico le_rfl (by omega)
  have hJG_card : ∀ r : ℕ, (J r).card = (G r).card := fun r ↦ by simp [J]
  let π : ∀ r : ℕ, I r ≃ I r := fun r ↦ finsetBlockPerm (hJ_sub r) (hG_sub r) (hJG_card r)
  let blk : ℕ → ℕ := fun k ↦ Classical.choose (exists_unique_block_of_strictMono hM0 hM_mono k)
  have hblk_mem : ∀ k : ℕ, k ∈ I (blk k) :=
    fun k ↦ Classical.choose_spec (exists_unique_block_of_strictMono hM0 hM_mono k)
  have hblk_eq : ∀ {r k : ℕ}, k ∈ I r → blk k = r :=
    fun hm ↦ block_eq_of_mem_Ico hM_mono (hblk_mem _) hm
  let σ : Equiv.Perm ℕ :=
    { toFun := fun k ↦ (π (blk k) ⟨k, hblk_mem k⟩).val
      invFun := fun k ↦ ((π (blk k)).symm ⟨k, hblk_mem k⟩).val
      left_inv := fun k ↦ by
        let y := π (blk k) ⟨k, hblk_mem k⟩
        have hb : blk y.val = blk k := hblk_eq y.property
        have hcast : ∀ (r : ℕ) (hy : y.val ∈ I r), r = blk k →
          ((π r).symm ⟨y.val, hy⟩).val = k := by
          rintro r hy rfl
          exact congrArg Subtype.val ((π (blk k)).symm_apply_apply ⟨k, hblk_mem k⟩)
        exact hcast (blk y.val) (hblk_mem y.val) hb
      right_inv := fun k ↦ by
        let y := (π (blk k)).symm ⟨k, hblk_mem k⟩
        have hb : blk y.val = blk k := hblk_eq y.property
        have hcast : ∀ (r : ℕ) (hy : y.val ∈ I r), r = blk k → (π r ⟨y.val, hy⟩).val = k := by
          rintro r hy rfl
          exact congrArg Subtype.val ((π (blk k)).apply_symm_apply ⟨k, hblk_mem k⟩)
        exact hcast (blk y.val) (hblk_mem y.val) hb }
  have hσ_eq : ∀ {r k : ℕ} (hk : k ∈ I r), σ k = (π r ⟨k, hk⟩).val := fun {r k} hk ↦ by
    have hb : blk k = r := hblk_eq hk
    change (π (blk k) ⟨k, hblk_mem k⟩).val = (π r ⟨k, hk⟩).val
    revert hk
    rw [← hb]
    intro _; rfl
  have hσ_sum : ∀ r : ℕ, ∑ k ∈ J r, u (σ k) = ∑ n ∈ G r, u n := fun r ↦ by
    have himg : (J r).image σ = G r := by
      rw [← finsetBlockPerm_image_eq (hJ_sub r) (hG_sub r) (hJG_card r)]
      ext n
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, (hσ_eq (hJ_sub r hk)).symm⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨k, hk, hσ_eq (hJ_sub r hk)⟩
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
  obtain ⟨s, hs⟩ := hperm σ
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hs.cauchySeq ε₀ hε₀
  have ha : N₀ ≤ M N₀ := hM_mono.id_le N₀
  have hb : N₀ ≤ M N₀ + (G N₀).card := ha.trans (Nat.le_add_right _ _)
  have hcauchy := hN₀ (M N₀ + (G N₀).card) hb (M N₀) ha
  rw [dist_eq_norm, ← Finset.sum_Ico_eq_sub _ (Nat.le_add_right (M N₀) (G N₀).card)] at hcauchy
  have heq : ∑ k ∈ Finset.Ico (M N₀) (M N₀ + (G N₀).card), u (σ k) = ∑ n ∈ G N₀, u n := hσ_sum N₀
  rw [heq] at hcauchy
  exact not_le_of_gt hcauchy (hchooseG (M N₀)).2

/-- In a complete seminormed additive commutative group, $u : \mathbb{N} \to X$ is unconditionally
summable if and only if the rearranged partial sums $\sum_{k=0}^{N-1} u(\sigma(k))$ converge in
$X$ for every permutation $\sigma \in S_{\mathbb{N}}$. -/
theorem summable_iff_forall_perm_tendsto_sum_nat {X : Type*} [SeminormedAddCommGroup X]
    [CompleteSpace X] {u : ℕ → X} :
    Summable u ↔ ∀ σ : Equiv.Perm ℕ, ∃ s : X,
      Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u (σ k)) Filter.atTop (nhds s) :=
  ⟨fun ⟨s, hs⟩ σ ↦ ⟨s, hs.tendsto_sum_perm_nat σ⟩, summable_of_forall_perm_tendsto_sum_nat⟩

/-- Three-way equivalence of unconditional series convergence on a complete seminormed additive
commutative group:
1. `Summable u` (net convergence over finite subsets of $\mathbb{N}$);
2. Cauchy finite-subset vanishing (`∀ ε > 0, ∃ F₀, ∀ F, Disjoint F F₀ → ‖∑ n ∈ F, u n‖ < ε`);
3. convergence of $\sum_{k=0}^{N-1} u(\sigma(k))$ along every $\sigma \in S_{\mathbb{N}}$. -/
theorem unconditional_summable_tfae {X : Type*} [SeminormedAddCommGroup X] [CompleteSpace X]
    (u : ℕ → X) :
    List.TFAE
      [Summable u,
       ∀ ε > (0 : ℝ), ∃ F₀ : Finset ℕ, ∀ F : Finset ℕ, Disjoint F F₀ → ‖∑ n ∈ F, u n‖ < ε,
       ∀ σ : Equiv.Perm ℕ, ∃ s : X,
         Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, u (σ k)) Filter.atTop (nhds s)] := by
  tfae_have 1 ↔ 2 := summable_iff_vanishing_norm
  tfae_have 1 ↔ 3 := summable_iff_forall_perm_tendsto_sum_nat
  tfae_finish

end UnconditionalSeries

end Dynamics
