module

public import PaperLib.Analysis.Infratype.RiemannSumLimit

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convexity of Riemann Sum Limit Sets

This module establishes two convexity theorems for the sequential Riemann sum limit set
`PaperLib.RiemannSum.limitSet f` of a bounded function `f : ℝ → E` on `[0, 1]`:

1. **Kadets' convexity theorem under nontrivial infratype**
   (`PaperLib.RiemannSum.convex_limitSet_of_hasNontrivialInfratype`): if `E` is a real normed space
   with nontrivial Pisier infratype and `f` is bounded on `[0, 1]`, then
   `PaperLib.RiemannSum.limitSet f` is convex.
2. **Convexity for functions with totally bounded range**
   (`PaperLib.RiemannSum.convex_limitSet_of_totallyBounded`): if `f '' Set.Icc (0 : ℝ) 1` is totally
   bounded in any real normed vector space `E`, then `PaperLib.RiemannSum.limitSet f` is convex,
   proved by approximating `f` uniformly by maps into finite-dimensional subspaces spanned by finite
   `ε`-nets.

## Main declarations

- `PaperLib.RiemannSum.convex_limitSet_of_hasNontrivialInfratype`
- `PaperLib.RiemannSum.convex_limitSet_of_totallyBounded`

## References

* Denys Slobodianiuk, *The set of limits of Riemann integral sums of a multifunction and Banach
  space geometry*, arXiv:2308.03178 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter
open scoped BigOperators Topology

namespace PaperLib.RiemannSum

open PaperLib Infratype

/-! ### Convexity under nontrivial infratype -/

section NontrivialInfratypeConvexity

private lemma exists_rpow_lt {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    ∃ δ > 0, δ ^ q < η := by
  let r : ℝ := (η / 2) ^ (1 / q)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (half_pos hη) _
  refine ⟨r, hr_pos, ?_⟩
  have hpow : r ^ q = η / 2 := by
    dsimp [r]
    rw [← Real.rpow_mul (half_pos hη).le, one_div_mul_cancel hq.ne', Real.rpow_one]
  linarith

/-- **Kadets' convexity theorem under nontrivial infratype.** If `E` is a real normed vector
space with nontrivial Pisier infratype and `f : ℝ → E` is bounded on `[0, 1]`, then `limitSet f`
is convex. -/
theorem convex_limitSet_of_hasNontrivialInfratype
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hinfra : HasNontrivialInfratype E)
    {f : ℝ → E} {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M) :
    Convex ℝ (limitSet f) := by
  classical
  obtain ⟨p, hp, hp_infra⟩ := hasNontrivialInfratype_iff.1 hinfra
  obtain ⟨C, hC⟩ := hasInfratype_iff.1 hp_infra
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq : 0 < 1 - 1 / p := sub_pos.2 ((div_lt_one hp0).2 hp)
  have hs_pos : 0 < (2 : ℝ) ^ (1 - 1 / p) - 1 :=
    sub_pos.2 (Real.one_lt_rpow one_lt_two hq)
  set K₁ : ℝ := C / ((2 : ℝ) ^ (1 - 1 / p) - 1)
  have hK₁_pos : 0 < K₁ := div_pos hC.pos hs_pos
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine mem_limitSet_iff_forall_pos.2 fun ε hε ↦ ?_
  have hε4 : 0 < ε / 4 := by positivity
  have hδ₁_ex : ∃ δ₁ > 0, 2 * K₁ * M * δ₁ ^ (1 - 1 / p) < ε / 4 := by
    rcases eq_or_lt_of_le hM0 with hMzero | hM_pos
    · exact ⟨ε / 2, half_pos hε, by rw [← hMzero]; simpa using hε4⟩
    · obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
        exists_rpow_lt hq (div_pos hε4 (by positivity : 0 < 2 * K₁ * M))
      refine ⟨min δ (ε / 2), lt_min hδ_pos (half_pos hε), ?_⟩
      have hmin : (min δ (ε / 2)) ^ (1 - 1 / p) ≤ δ ^ (1 - 1 / p) :=
        Real.rpow_le_rpow (le_min hδ_pos.le (half_pos hε).le) (min_le_left _ _) hq.le
      calc 2 * K₁ * M * (min δ (ε / 2)) ^ (1 - 1 / p)
          ≤ 2 * K₁ * M * δ ^ (1 - 1 / p) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ < 2 * K₁ * M * ((ε / 4) / (2 * K₁ * M)) :=
            mul_lt_mul_of_pos_left hδ_lt (by positivity)
        _ = ε / 4 := by field_simp
  obtain ⟨δ₁, hδ₁_pos, hδ₁_pow⟩ := hδ₁_ex
  obtain ⟨P₁, hP₁_mesh, hP₁_eval⟩ :=
    mem_limitSet_iff_forall_pos.1 hx₁ (min δ₁ (ε / 4)) (lt_min hδ₁_pos hε4)
  have hP₁_mesh_lt_δ₁ : P₁.mesh < δ₁ := hP₁_mesh.trans_le (min_le_left _ _)
  have hP₁_mesh_lt_ε : P₁.mesh < ε := by
    have : 2 * K₁ * M * δ₁ ^ (1 - 1 / p) < ε / 4 := hδ₁_pow
    exact hP₁_mesh.trans_le ((min_le_right _ _).trans (by linarith))
  have hP₁_eval' : ‖eval f P₁ - x₁‖ < ε / 4 := hP₁_eval.trans_le (min_le_right _ _)
  let δ₂ : ℝ := (ε / 4) / (2 * ((P₁.size : ℝ) + 1) * (M + 1))
  have hδ₂_pos : 0 < δ₂ := by positivity
  obtain ⟨P₂, hP₂_mesh, hP₂_eval⟩ :=
    mem_limitSet_iff_forall_pos.1 hx₂ (min δ₂ (ε / 4)) (lt_min hδ₂_pos hε4)
  have hP₂_mesh_lt : P₂.mesh < δ₂ := hP₂_mesh.trans_le (min_le_left _ _)
  have hP₂_eval' : ‖eval f P₂ - x₂‖ < ε / 4 := hP₂_eval.trans_le (min_le_right _ _)
  let tagFun₂ : ℝ → ℝ → ℝ := fun u v ↦
    if h : ∃ j : Fin P₂.size,
        P₂.pts j.castSucc ≤ u ∧ v ≤ P₂.pts j.succ ∧ P₂.tag j ∈ Set.Icc u v then
      P₂.tag h.choose
    else u
  have htag₂ : ∀ u v, u < v → tagFun₂ u v ∈ Set.Icc u v := by
    intro u v huv
    dsimp [tagFun₂]
    split_ifs with h
    · exact h.choose_spec.2.2
    · exact ⟨le_rfl, huv.le⟩
  let S_full : Finset ℝ := Finset.univ.image P₁.pts ∪ Finset.univ.image P₂.pts
  have hS_full_0 : (0 : ℝ) ∈ S_full :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, P₁.pts_zero⟩)
  have hS_full_1 : (1 : ℝ) ∈ S_full :=
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨Fin.last P₁.size, Finset.mem_univ _, P₁.pts_last⟩)
  have hS_full_Icc : ∀ s ∈ S_full, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs₁ | hs₂
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs₁
      exact P₁.pts_mem_Icc k
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs₂
      exact P₂.pts_mem_Icc k
  let P₂ref := TaggedPartition.ofFinset S_full hS_full_0 hS_full_1 hS_full_Icc tagFun₂ htag₂
  have href_P₁ : ∀ j : Fin (P₁.size + 1), ∃ k : Fin (P₂ref.size + 1), P₂ref.pts k = P₁.pts j :=
    fun j ↦ TaggedPartition.exists_pts_ofFinset_eq S_full hS_full_0 hS_full_1 hS_full_Icc
      tagFun₂ htag₂ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  have href_P₂ : ∀ j : Fin (P₂.size + 1), ∃ k : Fin (P₂ref.size + 1), P₂ref.pts k = P₂.pts j :=
    fun j ↦ TaggedPartition.exists_pts_ofFinset_eq S_full hS_full_0 hS_full_1 hS_full_Icc
      tagFun₂ htag₂ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  let u₁ : Fin P₁.size → E :=
    fun i ↦ (P₁.pts i.succ - P₁.pts i.castSucc) • f (P₁.tag i)
  let u₂ : Fin P₁.size → E := fun i ↦
    ∑ r ∈ P₂ref.subBlock P₁ i,
      (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)
  have hu₁_sum : ∑ i : Fin P₁.size, u₁ i = eval f P₁ := by
    rw [eval_def]
  have hu₂_sum : ∑ i : Fin P₁.size, u₂ i = eval f P₂ref := by
    rw [eval_def]
    exact (TaggedPartition.sum_subBlock_eq P₂ref P₁ href_P₁
      (fun r ↦ (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r))).symm
  have hP₂ref_close : ‖eval f P₂ref - eval f P₂‖ < ε / 4 := by
    have hsplit : eval f P₂ref - eval f P₂ = ∑ j : Fin P₂.size,
        ((∑ r ∈ P₂ref.subBlock P₂ j,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
          (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)) := by
      rw [eval_def, eval_def, TaggedPartition.sum_subBlock_eq P₂ref P₂ href_P₂,
        ← Finset.sum_sub_distrib]
    let IsSplit : Fin P₂.size → Prop :=
      fun j ↦ ∃ k : Fin (P₁.size + 1), P₁.pts k ∈ Set.Ioo (P₂.pts j.castSucc) (P₂.pts j.succ)
    have hterm_zero : ∀ j : Fin P₂.size, ¬ IsSplit j →
        (∑ r ∈ P₂ref.subBlock P₂ j,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
          (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j) = 0 := by
      intro j hns
      have hno : ∀ k : Fin (P₂ref.size + 1),
          P₂ref.pts k ∉ Set.Ioo (P₂.pts j.castSucc) (P₂.pts j.succ) := by
        intro k hk
        have hmem := TaggedPartition.pts_ofFinset_mem S_full hS_full_0 hS_full_1 hS_full_Icc
          tagFun₂ htag₂ k
        rcases Finset.mem_union.1 hmem with hk₁ | hk₂
        · obtain ⟨k₁, -, hkeq⟩ := Finset.mem_image.1 hk₁
          exact hns ⟨k₁, hkeq.symm ▸ hk⟩
        · obtain ⟨k₂, -, hkeq⟩ := Finset.mem_image.1 hk₂
          rw [← hkeq] at hk
          have h1' : j.castSucc < k₂ := P₂.strictMono.lt_iff_lt.1 hk.1
          have h2' : k₂ < j.succ := P₂.strictMono.lt_iff_lt.1 hk.2
          change j.val < k₂.val at h1'
          change k₂.val < j.val + 1 at h2'
          omega
      obtain ⟨r, hr_set, hr_lo, hr_hi⟩ :=
        TaggedPartition.subBlock_eq_singleton_of_not_split P₂ref P₂ href_P₂ j hno
      have htag_eq : P₂ref.tag r = P₂.tag j := by
        dsimp only [P₂ref]
        rw [TaggedPartition.tag_ofFinset]
        change tagFun₂ (P₂ref.pts r.castSucc) (P₂ref.pts r.succ) = P₂.tag j
        rw [hr_lo, hr_hi]
        have hex : ∃ j' : Fin P₂.size,
            P₂.pts j'.castSucc ≤ P₂.pts j.castSucc ∧
              P₂.pts j.succ ≤ P₂.pts j'.succ ∧
              P₂.tag j' ∈ Set.Icc (P₂.pts j.castSucc) (P₂.pts j.succ) :=
          ⟨j, le_rfl, le_rfl, P₂.tag_mem j⟩
        dsimp [tagFun₂]
        rw [dite_eq_left hex]
        obtain ⟨hlo', hhi', -⟩ := hex.choose_spec
        have hjeq : hex.choose = j := by
          have hlt1 : hex.choose.castSucc < j.succ :=
            P₂.strictMono.lt_iff_lt.1 (hlo'.trans_lt (P₂.strictMono j.castSucc_lt_succ))
          have hlt2 : j.castSucc < hex.choose.succ :=
            P₂.strictMono.lt_iff_lt.1 ((P₂.strictMono j.castSucc_lt_succ).trans_le hhi')
          ext
          change hex.choose.val < j.val + 1 at hlt1
          change j.val < hex.choose.val + 1 at hlt2
          omega
        rw [hjeq]
      rw [hr_set, Finset.sum_singleton, hr_lo, hr_hi, htag_eq, sub_self]
    have hterm_norm : ∀ j : Fin P₂.size,
        ‖(∑ r ∈ P₂ref.subBlock P₂ j,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
          (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ ≤
          2 * M * P₂.mesh := by
      intro j
      have hsum_bd : ‖∑ r ∈ P₂ref.subBlock P₂ j,
          (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖ ≤
          (P₂.pts j.succ - P₂.pts j.castSucc) * M := by
        calc ‖∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖
            ≤ ∑ r ∈ P₂ref.subBlock P₂ j,
                ‖(P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖ := norm_sum_le _ _
          _ = ∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc) * ‖f (P₂ref.tag r)‖ :=
              Finset.sum_congr rfl fun r _ ↦ by
                rw [norm_smul, Real.norm_of_nonneg (P₂ref.sub_pos r).le]
          _ ≤ ∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc) * M :=
              Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                (hM (P₂ref.tag r) (P₂ref.tag_mem_Icc r)) (P₂ref.sub_pos r).le
          _ = (∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc)) * M := (Finset.sum_mul _ _ _).symm
          _ = (P₂.pts j.succ - P₂.pts j.castSucc) * M := by
              rw [TaggedPartition.sum_subBlock_length P₂ref P₂ href_P₂]
      have hsingle_bd : ‖(P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ ≤
          (P₂.pts j.succ - P₂.pts j.castSucc) * M := by
        rw [norm_smul, Real.norm_of_nonneg (P₂.sub_pos j).le]
        exact mul_le_mul_of_nonneg_left (hM (P₂.tag j) (P₂.tag_mem_Icc j)) (P₂.sub_pos j).le
      calc ‖(∑ r ∈ P₂ref.subBlock P₂ j,
              (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
            (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖
          ≤ ‖∑ r ∈ P₂ref.subBlock P₂ j,
              (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖ +
            ‖(P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ := norm_sub_le _ _
        _ ≤ (P₂.pts j.succ - P₂.pts j.castSucc) * M +
              (P₂.pts j.succ - P₂.pts j.castSucc) * M := add_le_add hsum_bd hsingle_bd
        _ = 2 * (P₂.pts j.succ - P₂.pts j.castSucc) * M := by ring
        _ ≤ 2 * P₂.mesh * M := by
            gcongr
            exact P₂.sub_le_mesh j
        _ = 2 * M * P₂.mesh := by ring
    let splitSet := Finset.univ.filter IsSplit
    have hsplit_card : splitSet.card ≤ P₁.size + 1 := by
      let pickK : splitSet → Fin (P₁.size + 1) := fun j ↦
        (Finset.mem_filter.1 j.property).2.choose
      have hinj : Function.Injective pickK := by
        intro j₁ j₂ heq
        have hj₁ := (Finset.mem_filter.1 j₁.property).2.choose_spec
        have hj₂ := (Finset.mem_filter.1 j₂.property).2.choose_spec
        change P₁.pts (pickK j₁) ∈ Set.Ioo (P₂.pts j₁.val.castSucc) (P₂.pts j₁.val.succ) at hj₁
        change P₁.pts (pickK j₂) ∈ Set.Ioo (P₂.pts j₂.val.castSucc) (P₂.pts j₂.val.succ) at hj₂
        rw [heq] at hj₁
        ext
        by_contra hne
        have hne' : j₁.val ≠ j₂.val := fun h ↦ hne (congrArg Fin.val h)
        rcases lt_or_gt_of_ne hne' with hlt | hlt
        · have hle : P₂.pts j₁.val.succ ≤ P₂.pts j₂.val.castSucc :=
            P₂.strictMono.monotone (by change j₁.val.val + 1 ≤ j₂.val.val; exact hlt)
          linarith [hj₁.2, hj₂.1]
        · have hle : P₂.pts j₂.val.succ ≤ P₂.pts j₁.val.castSucc :=
            P₂.strictMono.monotone (by change j₂.val.val + 1 ≤ j₁.val.val; exact hlt)
          linarith [hj₂.2, hj₁.1]
      have hcard_le := Fintype.card_le_of_injective pickK hinj
      simpa using hcard_le
    calc ‖eval f P₂ref - eval f P₂‖
        ≤ ∑ j : Fin P₂.size,
            ‖(∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
              (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ := by
          rw [hsplit]; exact norm_sum_le _ _
      _ = ∑ j ∈ splitSet,
            ‖(∑ r ∈ P₂ref.subBlock P₂ j,
                (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
              (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ IsSplit]
          have hz : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ IsSplit j),
              ‖(∑ r ∈ P₂ref.subBlock P₂ j,
                  (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)) -
                (P₂.pts j.succ - P₂.pts j.castSucc) • f (P₂.tag j)‖ = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              rw [hterm_zero j (Finset.mem_filter.1 hj).2, norm_zero]
          rw [hz, add_zero]
      _ ≤ ∑ _j ∈ splitSet, (2 * M * P₂.mesh) :=
          Finset.sum_le_sum fun j _ ↦ hterm_norm j
      _ = (splitSet.card : ℝ) * (2 * M * P₂.mesh) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < ((P₁.size : ℝ) + 1) * (2 * (M + 1) * δ₂) := by
          have hsc : (splitSet.card : ℝ) ≤ (P₁.size : ℝ) + 1 := by exact_mod_cast hsplit_card
          have hsc_pos : (0 : ℝ) < (P₁.size : ℝ) + 1 := by positivity
          have hP₂m_nn : 0 ≤ P₂.mesh := P₂.mesh_pos.le
          have h2M : 2 * M * P₂.mesh < 2 * (M + 1) * δ₂ := by
            calc 2 * M * P₂.mesh ≤ 2 * (M + 1) * P₂.mesh :=
                  mul_le_mul_of_nonneg_right (by linarith) hP₂m_nn
              _ < 2 * (M + 1) * δ₂ := mul_lt_mul_of_pos_left hP₂_mesh_lt (by positivity)
          calc (splitSet.card : ℝ) * (2 * M * P₂.mesh)
              ≤ ((P₁.size : ℝ) + 1) * (2 * M * P₂.mesh) :=
                mul_le_mul_of_nonneg_right hsc (by positivity)
            _ < ((P₁.size : ℝ) + 1) * (2 * (M + 1) * δ₂) :=
                mul_lt_mul_of_pos_left h2M hsc_pos
      _ = ε / 4 := by dsimp [δ₂]; field_simp
  let A : Fin P₁.size → Set E := fun i ↦ {u₁ i, u₂ i}
  let b_vec : Fin P₁.size → E := fun i ↦ a • u₁ i + b • u₂ i
  have hA_bdd : ∀ i, Bornology.IsBounded (A i) := fun i ↦
    ((Set.finite_singleton (u₂ i)).insert (u₁ i)).isBounded
  have hb_conv : ∀ i, b_vec i ∈ convexHull ℝ (A i) := fun i ↦
    convex_convexHull ℝ (A i) (subset_convexHull ℝ (A i) (by simp [A]))
      (subset_convexHull ℝ (A i) (by simp [A])) ha hb hab
  have hu₁_norm (i : Fin P₁.size) : ‖u₁ i‖ ≤ (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
    dsimp [u₁]
    rw [norm_smul, Real.norm_of_nonneg (P₁.sub_pos i).le]
    exact mul_le_mul_of_nonneg_left (hM (P₁.tag i) (P₁.tag_mem_Icc i)) (P₁.sub_pos i).le
  have hu₂_norm (i : Fin P₁.size) : ‖u₂ i‖ ≤ (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
    dsimp [u₂]
    calc ‖∑ r ∈ P₂ref.subBlock P₁ i,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖
        ≤ ∑ r ∈ P₂ref.subBlock P₁ i,
            ‖(P₂ref.pts r.succ - P₂ref.pts r.castSucc) • f (P₂ref.tag r)‖ := norm_sum_le _ _
      _ = ∑ r ∈ P₂ref.subBlock P₁ i,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) * ‖f (P₂ref.tag r)‖ :=
          Finset.sum_congr rfl fun r _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (P₂ref.sub_pos r).le]
      _ ≤ ∑ r ∈ P₂ref.subBlock P₁ i,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc) * M :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
            (hM (P₂ref.tag r) (P₂ref.tag_mem_Icc r)) (P₂ref.sub_pos r).le
      _ = (∑ r ∈ P₂ref.subBlock P₁ i,
            (P₂ref.pts r.succ - P₂ref.pts r.castSucc)) * M := (Finset.sum_mul _ _ _).symm
      _ = (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
          rw [TaggedPartition.sum_subBlock_length P₂ref P₁ href_P₁]
  have hA_diam (i : Fin P₁.size) :
      Metric.diam (A i) ≤ 2 * (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
    have hsub_nn : 0 ≤ P₁.pts i.succ - P₁.pts i.castSucc := (P₁.sub_pos i).le
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hy₁_norm : ‖y₁‖ ≤ (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
      rcases hy₁ with rfl | rfl <;> [exact hu₁_norm i; exact hu₂_norm i]
    have hy₂_norm : ‖y₂‖ ≤ (P₁.pts i.succ - P₁.pts i.castSucc) * M := by
      rcases hy₂ with rfl | rfl <;> [exact hu₁_norm i; exact hu₂_norm i]
    rw [dist_eq_norm]
    calc ‖y₁ - y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le _ _
      _ ≤ (P₁.pts i.succ - P₁.pts i.castSucc) * M +
            (P₁.pts i.succ - P₁.pts i.castSucc) * M := add_le_add hy₁_norm hy₂_norm
      _ = 2 * (P₁.pts i.succ - P₁.pts i.castSucc) * M := by ring
  obtain ⟨sel, hsel_mem, hsel_bound⟩ := exists_mem_sum_sub_le_sharp hp hC A hA_bdd b_vec hb_conv
  have hsel_lt : ‖∑ i : Fin P₁.size, (sel i - b_vec i)‖ < ε / 4 := by
    have hsum_diam : (∑ i : Fin P₁.size, Metric.diam (A i) ^ p) ^ (1 / p) ≤
        2 * M * P₁.mesh ^ (1 - 1 / p) := by
      have hlen_p : ∀ i : Fin P₁.size, (P₁.pts i.succ - P₁.pts i.castSucc) ^ p ≤
          P₁.mesh ^ (p - 1) * (P₁.pts i.succ - P₁.pts i.castSucc) := by
        intro i
        have hpos : 0 < P₁.pts i.succ - P₁.pts i.castSucc := P₁.sub_pos i
        calc (P₁.pts i.succ - P₁.pts i.castSucc) ^ p
            = (P₁.pts i.succ - P₁.pts i.castSucc) ^ (p - 1) *
                (P₁.pts i.succ - P₁.pts i.castSucc) := by
              rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ P₁.mesh ^ (p - 1) * (P₁.pts i.succ - P₁.pts i.castSucc) := by
              gcongr; exact P₁.sub_le_mesh i
      have hsum_le : ∑ i : Fin P₁.size, Metric.diam (A i) ^ p ≤
          (2 * M) ^ p * P₁.mesh ^ (p - 1) := by
        calc ∑ i : Fin P₁.size, Metric.diam (A i) ^ p
            ≤ ∑ i : Fin P₁.size, ((2 * M) * (P₁.pts i.succ - P₁.pts i.castSucc)) ^ p :=
              Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow Metric.diam_nonneg
                ((hA_diam i).trans_eq (by ring)) hp0.le
          _ = (2 * M) ^ p * ∑ i : Fin P₁.size, (P₁.pts i.succ - P₁.pts i.castSucc) ^ p := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦
                Real.mul_rpow (by positivity) (P₁.sub_pos i).le
          _ ≤ (2 * M) ^ p * ∑ i : Fin P₁.size,
                (P₁.mesh ^ (p - 1) * (P₁.pts i.succ - P₁.pts i.castSucc)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlen_p i) (by positivity)
          _ = (2 * M) ^ p * (P₁.mesh ^ (p - 1) *
                ∑ i : Fin P₁.size, (P₁.pts i.succ - P₁.pts i.castSucc)) := by
              congr 1; rw [Finset.mul_sum]
          _ = (2 * M) ^ p * P₁.mesh ^ (p - 1) := by rw [P₁.sum_sub_eq_one, mul_one]
      have hP₁m_nn : 0 ≤ P₁.mesh := P₁.mesh_pos.le
      calc (∑ i : Fin P₁.size, Metric.diam (A i) ^ p) ^ (1 / p)
          ≤ ((2 * M) ^ p * P₁.mesh ^ (p - 1)) ^ (1 / p) :=
            Real.rpow_le_rpow
              (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg Metric.diam_nonneg _)
              hsum_le (one_div_nonneg.2 hp0.le)
        _ = ((2 * M) ^ p) ^ (1 / p) * (P₁.mesh ^ (p - 1)) ^ (1 / p) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = 2 * M * P₁.mesh ^ (1 - 1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul P₁.mesh_pos.le]
            congr 2; field_simp
    have hpow_le : P₁.mesh ^ (1 - 1 / p) ≤ δ₁ ^ (1 - 1 / p) :=
      Real.rpow_le_rpow P₁.mesh_pos.le hP₁_mesh_lt_δ₁.le hq.le
    calc ‖∑ i : Fin P₁.size, (sel i - b_vec i)‖
        ≤ K₁ * (∑ i : Fin P₁.size, Metric.diam (A i) ^ p) ^ (1 / p) := hsel_bound
      _ ≤ K₁ * (2 * M * P₁.mesh ^ (1 - 1 / p)) :=
          mul_le_mul_of_nonneg_left hsum_diam hK₁_pos.le
      _ = 2 * K₁ * M * P₁.mesh ^ (1 - 1 / p) := by ring
      _ ≤ 2 * K₁ * M * δ₁ ^ (1 - 1 / p) := by gcongr
      _ < ε / 4 := hδ₁_pow
  let chooseP1 : Fin P₁.size → Bool := fun i ↦ decide (sel i = u₁ i)
  let S : Finset ℝ := Finset.univ.image P₁.pts ∪
    (Finset.univ.filter fun i : Fin P₁.size ↦ !chooseP1 i).biUnion fun i ↦
      (Finset.univ.image P₂.pts).filter fun x ↦ x ∈ Set.Ioo (P₁.pts i.castSucc) (P₁.pts i.succ)
  have hS0 : (0 : ℝ) ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, Finset.mem_univ _, P₁.pts_zero⟩)
  have hS1 : (1 : ℝ) ∈ S :=
    Finset.mem_union_left _
      (Finset.mem_image.2 ⟨Fin.last P₁.size, Finset.mem_univ _, P₁.pts_last⟩)
  have hS_Icc : ∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1 := by
    intro s hs
    rcases Finset.mem_union.1 hs with hs₁ | hs₂
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hs₁
      exact P₁.pts_mem_Icc k
    · obtain ⟨i, -, hi₂⟩ := Finset.mem_biUnion.1 hs₂
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hi₂).1
      exact P₂.pts_mem_Icc k
  let tagFun₁₂ : ℝ → ℝ → ℝ := fun u v ↦
    if h : ∃ i : Fin P₁.size,
        u = P₁.pts i.castSucc ∧ v = P₁.pts i.succ ∧ chooseP1 i = true then
      P₁.tag h.choose
    else tagFun₂ u v
  have htag₁₂ : ∀ u v, u < v → tagFun₁₂ u v ∈ Set.Icc u v := by
    intro u v huv
    dsimp [tagFun₁₂]
    split_ifs with h
    · obtain ⟨hu, hv, -⟩ := h.choose_spec
      have htag := P₁.tag_mem h.choose
      rwa [← hu, ← hv] at htag
    · exact htag₂ u v huv
  let P := TaggedPartition.ofFinset S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂
  have hP_P₁ : ∀ j : Fin (P₁.size + 1), ∃ k : Fin (P.size + 1), P.pts k = P₁.pts j :=
    fun j ↦ TaggedPartition.exists_pts_ofFinset_eq S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂
      (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
  have hP_mesh : P.mesh < ε :=
    (TaggedPartition.mesh_le_of_sub P P₁ hP_P₁).trans_lt hP₁_mesh_lt_ε
  have hblock_eq : ∀ i : Fin P₁.size,
      ∑ r ∈ P.subBlock P₁ i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) = sel i := by
    intro i
    by_cases hch : chooseP1 i = true
    · have hsel_eq : sel i = u₁ i := of_decide_eq_true hch
      have hno : ∀ k : Fin (P.size + 1),
          P.pts k ∉ Set.Ioo (P₁.pts i.castSucc) (P₁.pts i.succ) := by
        intro k hk
        have hmem := TaggedPartition.pts_ofFinset_mem S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂ k
        rcases Finset.mem_union.1 hmem with hk₁ | hk₂
        · obtain ⟨k₁, -, hkeq⟩ := Finset.mem_image.1 hk₁
          rw [← hkeq] at hk
          have h1' : i.castSucc < k₁ := P₁.strictMono.lt_iff_lt.1 hk.1
          have h2' : k₁ < i.succ := P₁.strictMono.lt_iff_lt.1 hk.2
          change i.val < k₁.val at h1'
          change k₁.val < i.val + 1 at h2'
          omega
        · obtain ⟨i', hi'_mem, hi'₂⟩ := Finset.mem_biUnion.1 hk₂
          have hi'_false : chooseP1 i' = false := by
            have := (Finset.mem_filter.1 hi'_mem).2
            simpa using this
          have hne : i' ≠ i := by rintro rfl; simp [hch] at hi'_false
          have hx := (Finset.mem_filter.1 hi'₂).2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hle : P₁.pts i'.succ ≤ P₁.pts i.castSucc :=
              P₁.strictMono.monotone (by change i'.val + 1 ≤ i.val; exact hlt)
            linarith [hx.2, hk.1]
          · have hle : P₁.pts i.succ ≤ P₁.pts i'.castSucc :=
              P₁.strictMono.monotone (by change i.val + 1 ≤ i'.val; exact hlt)
            linarith [hk.2, hx.1]
      obtain ⟨r, hr_set, hr_lo, hr_hi⟩ :=
        TaggedPartition.subBlock_eq_singleton_of_not_split P P₁ hP_P₁ i hno
      have htag_eq : P.tag r = P₁.tag i := by
        dsimp only [P]
        rw [TaggedPartition.tag_ofFinset]
        change tagFun₁₂ (P.pts r.castSucc) (P.pts r.succ) = P₁.tag i
        rw [hr_lo, hr_hi]
        have hex : ∃ i' : Fin P₁.size, P₁.pts i.castSucc = P₁.pts i'.castSucc ∧
            P₁.pts i.succ = P₁.pts i'.succ ∧ chooseP1 i' = true := ⟨i, rfl, rfl, hch⟩
        dsimp [tagFun₁₂]
        rw [dite_eq_left hex]
        have hieq : hex.choose = i := by
          have := P₁.strictMono.injective hex.choose_spec.1.symm
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        rw [hieq]
      rw [hr_set, Finset.sum_singleton, hr_lo, hr_hi, htag_eq, hsel_eq]
    · have hch_false : chooseP1 i = false := Bool.eq_false_iff.2 hch
      have hsel_ne : sel i ≠ u₁ i := of_decide_eq_false hch_false
      have hsel_eq : sel i = u₂ i := by
        rcases hsel_mem i with h1 | h2
        · exact absurd h1 hsel_ne
        · exact h2
      have hS_sub_full : ∀ s ∈ S, s ∈ S_full := by
        intro s hs
        rcases Finset.mem_union.1 hs with hs₁ | hs₂
        · exact Finset.mem_union_left _ hs₁
        · obtain ⟨_, -, hi₂⟩ := Finset.mem_biUnion.1 hs₂
          exact Finset.mem_union_right _ (Finset.mem_filter.1 hi₂).1
      have hfull_in_Icc : ∀ s ∈ S_full,
          s ∈ Set.Icc (P₁.pts i.castSucc) (P₁.pts i.succ) → s ∈ S := by
        intro s hs hIcc
        rcases Finset.mem_union.1 hs with hs₁ | hs₂
        · exact Finset.mem_union_left _ hs₁
        · rcases eq_or_lt_of_le hIcc.1 with rfl | hlo
          · exact Finset.mem_union_left _
              (Finset.mem_image.2 ⟨i.castSucc, Finset.mem_univ _, rfl⟩)
          · rcases eq_or_lt_of_le hIcc.2 with rfl | hhi
            · exact Finset.mem_union_left _
                (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
            · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, ?_, ?_⟩)
              · simp [hch_false]
              · exact Finset.mem_filter.2 ⟨hs₂, ⟨hlo, hhi⟩⟩
      have hS_pts_bij : ∀ r ∈ P.subBlock P₁ i,
          ∃ r' ∈ P₂ref.subBlock P₁ i,
            P.pts r.castSucc = P₂ref.pts r'.castSucc ∧ P.pts r.succ = P₂ref.pts r'.succ := by
        intro r hr
        obtain ⟨hr_lo, hr_hi⟩ := (TaggedPartition.mem_subBlock_iff P P₁).1 hr
        have hmem_lo : P.pts r.castSucc ∈ S_full :=
          hS_sub_full _ (TaggedPartition.pts_ofFinset_mem S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂ _)
        obtain ⟨k₀, hk₀⟩ := TaggedPartition.exists_pts_ofFinset_eq S_full hS_full_0 hS_full_1
          hS_full_Icc tagFun₂ htag₂ hmem_lo
        have hk₀_lt_last : k₀.val < P₂ref.size := by
          have hlt : P₂ref.pts k₀ < P₂ref.pts (Fin.last P₂ref.size) := by
            rw [hk₀, P₂ref.pts_last]
            exact (P.strictMono r.castSucc_lt_succ).trans_le (P.pts_mem_Icc r.succ).2
          exact P₂ref.strictMono.lt_iff_lt.1 hlt
        let r' : Fin P₂ref.size := ⟨k₀.val, hk₀_lt_last⟩
        have hr'_cast : P₂ref.pts r'.castSucc = P.pts r.castSucc := hk₀
        have hr'_mem : r' ∈ P₂ref.subBlock P₁ i := by
          rw [TaggedPartition.mem_subBlock_iff]
          refine ⟨hr'_cast.symm ▸ hr_lo, ?_⟩
          by_contra hnot
          push Not at hnot
          have hIoo : P₁.pts i.succ ∈ Set.Ioo (P₂ref.pts r'.castSucc) (P₂ref.pts r'.succ) :=
            ⟨hr'_cast.symm ▸ (P.strictMono r.castSucc_lt_succ).trans_le hr_hi, hnot⟩
          have hmem_P₁ : P₁.pts i.succ ∈ S_full :=
            Finset.mem_union_left _ (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
          exact TaggedPartition.not_mem_Ioo_pts_ofFinset S_full hS_full_0 hS_full_1 hS_full_Icc
            tagFun₂ htag₂ r' hmem_P₁ hIoo
        have hr'_succ : P.pts r.succ = P₂ref.pts r'.succ := by
          refine le_antisymm ?_ ?_
          · by_contra hnot
            push Not at hnot
            have hIoo : P₂ref.pts r'.succ ∈ Set.Ioo (P.pts r.castSucc) (P.pts r.succ) :=
              ⟨hr'_cast ▸ P₂ref.strictMono r'.castSucc_lt_succ, hnot⟩
            have hmem_full := TaggedPartition.pts_ofFinset_mem S_full hS_full_0 hS_full_1
              hS_full_Icc tagFun₂ htag₂ r'.succ
            have hmem_Icc : P₂ref.pts r'.succ ∈ Set.Icc (P₁.pts i.castSucc) (P₁.pts i.succ) := by
              have hb := (TaggedPartition.mem_subBlock_iff P₂ref P₁).1 hr'_mem
              exact ⟨hb.1.trans (P₂ref.strictMono r'.castSucc_lt_succ).le, hb.2⟩
            exact TaggedPartition.not_mem_Ioo_pts_ofFinset S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂ r
              (hfull_in_Icc _ hmem_full hmem_Icc) hIoo
          · by_contra hnot
            push Not at hnot
            have hIoo : P.pts r.succ ∈ Set.Ioo (P₂ref.pts r'.castSucc) (P₂ref.pts r'.succ) :=
              ⟨hr'_cast.symm ▸ P.strictMono r.castSucc_lt_succ, hnot⟩
            have hmem_S := TaggedPartition.pts_ofFinset_mem S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂
              r.succ
            exact TaggedPartition.not_mem_Ioo_pts_ofFinset S_full hS_full_0 hS_full_1 hS_full_Icc
              tagFun₂ htag₂ r' (hS_sub_full _ hmem_S) hIoo
        exact ⟨r', hr'_mem, hr'_cast.symm, hr'_succ⟩
      have hfull_pts_bij : ∀ r' ∈ P₂ref.subBlock P₁ i,
          ∃ r ∈ P.subBlock P₁ i, P.pts r.castSucc = P₂ref.pts r'.castSucc := by
        intro r' hr'
        obtain ⟨hr'_lo, hr'_hi⟩ := (TaggedPartition.mem_subBlock_iff P₂ref P₁).1 hr'
        have hmem_lo : P₂ref.pts r'.castSucc ∈ S :=
          hfull_in_Icc _
            (TaggedPartition.pts_ofFinset_mem S_full hS_full_0 hS_full_1 hS_full_Icc
              tagFun₂ htag₂ _)
            ⟨hr'_lo, (P₂ref.strictMono r'.castSucc_lt_succ).le.trans hr'_hi⟩
        obtain ⟨k₀, hk₀⟩ := TaggedPartition.exists_pts_ofFinset_eq S hS0 hS1 hS_Icc
          tagFun₁₂ htag₁₂ hmem_lo
        have hk₀_lt_last : k₀.val < P.size := by
          have hlt : P.pts k₀ < P.pts (Fin.last P.size) := by
            rw [hk₀, P.pts_last]
            exact (P₂ref.strictMono r'.castSucc_lt_succ).trans_le (P₂ref.pts_mem_Icc r'.succ).2
          exact P.strictMono.lt_iff_lt.1 hlt
        let r : Fin P.size := ⟨k₀.val, hk₀_lt_last⟩
        refine ⟨r, ?_, hk₀⟩
        rw [TaggedPartition.mem_subBlock_iff]
        refine ⟨hk₀.symm ▸ hr'_lo, ?_⟩
        by_contra hnot
        push Not at hnot
        have hIoo : P₁.pts i.succ ∈ Set.Ioo (P.pts r.castSucc) (P.pts r.succ) :=
          ⟨hk₀.symm ▸ (P₂ref.strictMono r'.castSucc_lt_succ).trans_le hr'_hi, hnot⟩
        have hmem_P₁ : P₁.pts i.succ ∈ S :=
          Finset.mem_union_left _ (Finset.mem_image.2 ⟨i.succ, Finset.mem_univ _, rfl⟩)
        exact TaggedPartition.not_mem_Ioo_pts_ofFinset S hS0 hS1 hS_Icc tagFun₁₂ htag₁₂ r
          hmem_P₁ hIoo
      have hsum_match :
          ∑ r ∈ P.subBlock P₁ i, (P.pts r.succ - P.pts r.castSucc) • f (P.tag r) = u₂ i := by
        dsimp [u₂]
        refine Finset.sum_bij (fun r hr ↦ (hS_pts_bij r hr).choose)
          (fun r hr ↦ (hS_pts_bij r hr).choose_spec.1) ?_ ?_ ?_
        · intro r₁ hr₁ r₂ hr₂ heq
          have h1 := (hS_pts_bij r₁ hr₁).choose_spec.2.1
          have h2 := (hS_pts_bij r₂ hr₂).choose_spec.2.1
          rw [heq] at h1
          have hcast : P.pts r₁.castSucc = P.pts r₂.castSucc := h1.trans h2.symm
          have := P.strictMono.injective hcast
          exact Fin.ext (by simpa [Fin.ext_iff] using this)
        · intro r' hr'
          obtain ⟨r, hr, hreq⟩ := hfull_pts_bij r' hr'
          refine ⟨r, hr, ?_⟩
          have h1 := (hS_pts_bij r hr).choose_spec.2.1
          have hcast : P₂ref.pts r'.castSucc = P₂ref.pts ((hS_pts_bij r hr).choose.castSucc) :=
            hreq.symm.trans h1
          have := P₂ref.strictMono.injective hcast
          exact Fin.ext (by simpa [Fin.ext_iff] using this.symm)
        · intro r hr
          obtain ⟨-, hlo, hhi⟩ := (hS_pts_bij r hr).choose_spec
          have htag_eq : P.tag r = P₂ref.tag (hS_pts_bij r hr).choose := by
            dsimp only [P, P₂ref]
            rw [TaggedPartition.tag_ofFinset, TaggedPartition.tag_ofFinset]
            change tagFun₁₂ (P.pts r.castSucc) (P.pts r.succ) =
              tagFun₂ (P₂ref.pts (hS_pts_bij r hr).choose.castSucc)
                (P₂ref.pts (hS_pts_bij r hr).choose.succ)
            have hno_pos : ¬ ∃ i' : Fin P₁.size, P.pts r.castSucc = P₁.pts i'.castSucc ∧
                P.pts r.succ = P₁.pts i'.succ ∧ chooseP1 i' = true := by
              rintro ⟨i', hi'₀, hi'₁, hi't⟩
              obtain ⟨hr_lo, hr_hi⟩ := (TaggedPartition.mem_subBlock_iff P P₁).1 hr
              rw [hi'₀] at hr_lo
              rw [hi'₁] at hr_hi
              have hlt1 : i.castSucc < i'.succ :=
                P₁.strictMono.lt_iff_lt.1 (hr_lo.trans_lt (P₁.strictMono i'.castSucc_lt_succ))
              have hlt2 : i'.castSucc < i.succ :=
                P₁.strictMono.lt_iff_lt.1 ((P₁.strictMono i'.castSucc_lt_succ).trans_le hr_hi)
              have hi_eq : i' = i := by
                ext
                change i.val < i'.val + 1 at hlt1
                change i'.val < i.val + 1 at hlt2
                omega
              subst hi_eq
              simp [hch_false] at hi't
            dsimp [tagFun₁₂]
            rw [dite_eq_right hno_pos]
            exact congrArg₂ tagFun₂ hlo hhi
          have hlen : P.pts r.succ - P.pts r.castSucc =
              P₂ref.pts (hS_pts_bij r hr).choose.succ -
                P₂ref.pts (hS_pts_bij r hr).choose.castSucc :=
            congrArg₂ (· - ·) hhi hlo
          rw [hlen, htag_eq]
      exact hsum_match.trans hsel_eq.symm
  have hP_eval : eval f P = ∑ i : Fin P₁.size, sel i := by
    rw [eval_def, TaggedPartition.sum_subBlock_eq P P₁ hP_P₁]
    exact Finset.sum_congr rfl fun i _ ↦ hblock_eq i
  have hb_sum : ∑ i : Fin P₁.size, b_vec i = a • eval f P₁ + b • eval f P₂ref := by
    simp only [b_vec, Finset.sum_add_distrib, ← Finset.smul_sum, hu₁_sum, hu₂_sum]
  refine ⟨P, hP_mesh, ?_⟩
  calc ‖eval f P - (a • x₁ + b • x₂)‖
      = ‖(∑ i : Fin P₁.size, (sel i - b_vec i)) +
            a • (eval f P₁ - x₁) +
            b • ((eval f P₂ref - eval f P₂) + (eval f P₂ - x₂))‖ := by
          rw [hP_eval, Finset.sum_sub_distrib, hb_sum]
          congr 1; module
    _ ≤ ‖∑ i : Fin P₁.size, (sel i - b_vec i)‖ +
          ‖a • (eval f P₁ - x₁)‖ +
          ‖b • ((eval f P₂ref - eval f P₂) + (eval f P₂ - x₂))‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = ‖∑ i : Fin P₁.size, (sel i - b_vec i)‖ +
          a * ‖eval f P₁ - x₁‖ +
          b * ‖(eval f P₂ref - eval f P₂) + (eval f P₂ - x₂)‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ ‖∑ i : Fin P₁.size, (sel i - b_vec i)‖ +
          a * ‖eval f P₁ - x₁‖ +
          b * (‖eval f P₂ref - eval f P₂‖ + ‖eval f P₂ - x₂‖) := by
        gcongr; exact norm_add_le _ _
    _ < ε / 4 + a * (ε / 4) + b * (ε / 4 + ε / 4) := by
        have hsum_le : a * ‖eval f P₁ - x₁‖ ≤ a * (ε / 4) :=
          mul_le_mul_of_nonneg_left hP₁_eval'.le ha
        have hsum_le2 : b * (‖eval f P₂ref - eval f P₂‖ + ‖eval f P₂ - x₂‖) ≤
            b * (ε / 4 + ε / 4) :=
          mul_le_mul_of_nonneg_left (add_le_add hP₂ref_close.le hP₂_eval'.le) hb
        linarith
    _ ≤ ε / 4 + (a + b) * (ε / 2) := by nlinarith [ha, hε4]
    _ < ε := by rw [hab, one_mul]; linarith

end NontrivialInfratypeConvexity

/-! ### Convexity for functions with totally bounded range -/

section TotallyBoundedConvexity

/-- If `f : ℝ → E` has totally bounded image on `[0, 1]` in any real normed vector space `E`, then
its Riemann sum limit set `PaperLib.RiemannSum.limitSet f` is convex. -/
theorem convex_limitSet_of_totallyBounded
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (htb : TotallyBounded (f '' Set.Icc (0 : ℝ) 1)) :
    Convex ℝ (limitSet f) := by
  classical
  have hbdd : Bornology.IsBounded (f '' Set.Icc (0 : ℝ) 1) := htb.isBounded
  obtain ⟨M, -, hM_bd⟩ := hbdd.exists_pos_norm_le
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ ≤ M := fun t ht ↦ hM_bd (f t) ⟨t, ht, rfl⟩
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  obtain ⟨Pseq₁, hmesh₁, heval₁⟩ := mem_limitSet_iff.1 hx₁
  obtain ⟨Pseq₂, hmesh₂, heval₂⟩ := mem_limitSet_iff.1 hx₂
  refine mem_limitSet_iff_forall_pos.2 fun ε hε ↦ ?_
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨T, hT_fin, hT_cov⟩ := Metric.totallyBounded_iff.1 htb (ε / 5) hε5
  let V : Submodule ℝ E := Submodule.span ℝ T
  have hV_fin : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hT_fin
  have happrox : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ y : V, ‖(y : E) - f t‖ < ε / 5 := by
    intro t ht
    obtain ⟨y, hyT, hyball⟩ := Set.mem_iUnion₂.1 (hT_cov ⟨t, ht, rfl⟩)
    refine ⟨⟨y, Submodule.subset_span hyT⟩, ?_⟩
    simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_ball.1 hyball
  let fV : ℝ → V := fun t ↦ if ht : t ∈ Set.Icc (0 : ℝ) 1 then (happrox t ht).choose else 0
  have hfV_close : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(fV t : E) - f t‖ < ε / 5 := by
    intro t ht
    dsimp [fV]
    rw [dite_eq_left ht]
    exact (happrox t ht).choose_spec
  have hfV_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖fV t‖ ≤ M + ε / 5 := by
    intro t ht
    change ‖(fV t : E)‖ ≤ M + ε / 5
    calc ‖(fV t : E)‖ = ‖((fV t : E) - f t) + f t‖ := by rw [sub_add_cancel]
      _ ≤ ‖(fV t : E) - f t‖ + ‖f t‖ := norm_add_le _ _
      _ ≤ ε / 5 + M := add_le_add (hfV_close t ht).le (hM t ht)
      _ = M + ε / 5 := add_comm _ _
  have heval_close (P : TaggedPartition) : ‖(eval fV P).val - eval f P‖ ≤ ε / 5 := by
    have hcoe : (eval fV P).val =
        ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • (fV (P.tag i) : E) := by
      rw [eval_def]
      change V.subtype (∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) • fV (P.tag i)) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
    rw [hcoe, eval_def, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin P.size,
            ((P.pts i.succ - P.pts i.castSucc) • (fV (P.tag i) : E) -
              (P.pts i.succ - P.pts i.castSucc) • f (P.tag i))‖
        ≤ ∑ i : Fin P.size,
            ‖(P.pts i.succ - P.pts i.castSucc) • ((fV (P.tag i) : E) - f (P.tag i))‖ := by
          refine norm_sum_le_of_le _ fun i _ ↦ ?_
          rw [smul_sub]
      _ = ∑ i : Fin P.size,
            (P.pts i.succ - P.pts i.castSucc) * ‖(fV (P.tag i) : E) - f (P.tag i)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (P.sub_pos i).le]
      _ ≤ ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) * (ε / 5) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hfV_close (P.tag i) (P.tag_mem_Icc i)).le (P.sub_pos i).le
      _ = (∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc)) * (ε / 5) :=
          (Finset.sum_mul _ _ _).symm
      _ = ε / 5 := by rw [P.sum_sub_eq_one, one_mul]
  have hcomp : IsCompact (Metric.closedBall (0 : V) (M + ε / 5)) := isCompact_closedBall 0 _
  have hseq₁ : ∀ k, eval fV (Pseq₁ k) ∈ Metric.closedBall (0 : V) (M + ε / 5) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_eval_le hfV_bd (Pseq₁ k)
  have hseq₂ : ∀ k, eval fV (Pseq₂ k) ∈ Metric.closedBall (0 : V) (M + ε / 5) := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_eval_le hfV_bd (Pseq₂ k)
  obtain ⟨y₁, -, φ₁, hφ₁_mono, hφ₁_lim⟩ := hcomp.tendsto_subseq hseq₁
  obtain ⟨y₂, -, φ₂, hφ₂_mono, hφ₂_lim⟩ := hcomp.tendsto_subseq hseq₂
  have hy₁_mem : y₁ ∈ limitSet fV :=
    mem_limitSet_iff.2 ⟨Pseq₁ ∘ φ₁, hmesh₁.comp hφ₁_mono.tendsto_atTop, hφ₁_lim⟩
  have hy₂_mem : y₂ ∈ limitSet fV :=
    mem_limitSet_iff.2 ⟨Pseq₂ ∘ φ₂, hmesh₂.comp hφ₂_mono.tendsto_atTop, hφ₂_lim⟩
  have hy₁_close : ‖y₁.val - x₁‖ ≤ ε / 5 := by
    have htend : Tendsto (fun k ↦ ‖(eval fV (Pseq₁ (φ₁ k))).val - eval f (Pseq₁ (φ₁ k))‖)
        atTop (𝓝 ‖y₁.val - x₁‖) :=
      ((continuous_subtypeVal.tendsto y₁).comp hφ₁_lim |>.sub
        (heval₁.comp hφ₁_mono.tendsto_atTop)).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ heval_close (Pseq₁ (φ₁ k)))
  have hy₂_close : ‖y₂.val - x₂‖ ≤ ε / 5 := by
    have htend : Tendsto (fun k ↦ ‖(eval fV (Pseq₂ (φ₂ k))).val - eval f (Pseq₂ (φ₂ k))‖)
        atTop (𝓝 ‖y₂.val - x₂‖) :=
      ((continuous_subtypeVal.tendsto y₂).comp hφ₂_lim |>.sub
        (heval₂.comp hφ₂_mono.tendsto_atTop)).norm
    exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ heval_close (Pseq₂ (φ₂ k)))
  have hconvV : Convex ℝ (limitSet fV) :=
    convex_limitSet_of_hasNontrivialInfratype
      (hasNontrivialInfratype_of_finiteDimensional ℝ V) hfV_bd
  obtain ⟨P, hP_mesh, hP_eval⟩ :=
    mem_limitSet_iff_forall_pos.1 (hconvV hy₁_mem hy₂_mem ha hb hab) (ε / 5) hε5
  refine ⟨P, hP_mesh.trans (by linarith), ?_⟩
  have hP_eval_E : ‖(eval fV P).val - (a • y₁.val + b • y₂.val)‖ < ε / 5 := by
    change ‖((eval fV P - (a • y₁ + b • y₂) : V) : E)‖ < ε / 5
    exact hP_eval
  calc ‖eval f P - (a • x₁ + b • x₂)‖
      = ‖(eval f P - (eval fV P).val) + ((eval fV P).val - (a • y₁.val + b • y₂.val)) +
          (a • (y₁.val - x₁) + b • (y₂.val - x₂))‖ := by
          congr 1; module
    _ ≤ ‖eval f P - (eval fV P).val‖ + ‖(eval fV P).val - (a • y₁.val + b • y₂.val)‖ +
          ‖a • (y₁.val - x₁) + b • (y₂.val - x₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε / 5 + ‖(eval fV P).val - (a • y₁.val + b • y₂.val)‖ +
          (a * ‖y₁.val - x₁‖ + b * ‖y₂.val - x₂‖) := by
        gcongr
        · rw [norm_sub_rev]; exact heval_close P
        · refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < ε / 5 + ε / 5 + (a * (ε / 5) + b * (ε / 5)) := by
        have h1 : a * ‖y₁.val - x₁‖ ≤ a * (ε / 5) := mul_le_mul_of_nonneg_left hy₁_close ha
        have h2 : b * ‖y₂.val - x₂‖ ≤ b * (ε / 5) := mul_le_mul_of_nonneg_left hy₂_close hb
        linarith
    _ = 2 * (ε / 5) + (a + b) * (ε / 5) := by ring
    _ = 3 * (ε / 5) := by rw [hab, one_mul]; ring
    _ < ε := by linarith

end TotallyBoundedConvexity

end PaperLib.RiemannSum

end
