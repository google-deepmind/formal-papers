module

public import PaperLib.Topology.Path.MountainClimbing.PiecewiseMono

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Topology.Path.MountainClimbing.GridWalk

/-!
# Whittaker's Mountain Climbing Theorem (`PaperLib.Topology.Path.MountainClimbing.Basic`)

This module proves Whittaker's (1966) two-climber and single-peak mountain climbing theorems
for piecewise strictly monotone real functions and nonconstant real-analytic profiles on compact
intervals `[a, b]`.

## Main declarations

- `exists_mountain_climbing_two`, `exists_mountain_climbing_two_strict`: Whittaker's two-function
  mountain climbing theorem (general and strict-interior versions).
- `exists_mountain_climbing_peak`, `exists_mountain_climbing_peak_strict`,
  `exists_mountain_climbing_peak_of_analyticOnNhd`,
  `exists_mountain_climbing_peak_strict_of_analyticOnNhd`: single-peak and real-analytic mountain
  climbing theorems on `[a, b]`.

## References

* Julián López-Gómez, Eduardo Muñoz-Hernández, Fabio Zanolin, *Global multiplicity results in a
  Moore–Nehari type problem with a spectral parameter*, arXiv:2505.00431 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace MountainClimbing

private lemma exists_mountain_climbing_two_aux {f₁ f₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf₁ : IsPiecewiseStrictMonoOn f₁ a₁ b₁) (hf₂ : IsPiecewiseStrictMonoOn f₂ a₂ b₂)
    (hbase : f₁ a₁ = f₂ a₂) (htop : f₁ b₁ = f₂ b₂)
    (hpos₁ : ∀ x ∈ Ioc a₁ b₁, f₁ a₁ < f₁ x ∧ f₁ x ≤ f₁ b₁)
    (hpos₂ : ∀ y ∈ Ioc a₂ b₂, f₂ a₂ < f₂ y ∧ f₂ y ≤ f₂ b₂)
    (hlt₁ : ∀ x ∈ Ico a₁ b₁, f₁ x < f₁ b₁) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a₁ ∧ γ₂ 0 = a₂ ∧ γ₁ 1 = b₁ ∧ γ₂ 1 = b₂ ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc a₁ b₁ ∧ γ₂ s ∈ Ioo a₂ b₂ ∧
        (γ₁ s = b₁ → ∃ y ∈ Ico a₂ b₂, f₂ y = f₁ b₁)) ∧
      (∀ s ∈ Icc 0 1, f₁ (γ₁ s) = f₂ (γ₂ s)) := by
  classical
  have hf₁_copy := hf₁
  have hf₂_copy := hf₂
  rcases hf₁ with ⟨hab₁, hcont₁, n₁, hn₁, t₁, ht₁0, ht₁n, ht₁, hpiece₁⟩
  rcases hf₂ with ⟨hab₂, hcont₂, n₂, hn₂, t₂, ht₂0, ht₂n, ht₂, hpiece₂⟩
  have halt : f₁ a₁ < f₁ b₁ := (hpos₁ b₁ (right_mem_Ioc.mpr hab₁)).1
  let V : Finset ℝ := Finset.univ.image (f₁ ∘ t₁) ∪ Finset.univ.image (f₂ ∘ t₂)
  have hS₁_fin : {x ∈ Icc a₁ b₁ | f₁ x ∈ V}.Finite := finite_preimage_piecewise hf₁_copy V
  have hS₂_fin : {y ∈ Icc a₂ b₂ | f₂ y ∈ V}.Finite := finite_preimage_piecewise hf₂_copy V
  let S₁ : Finset ℝ := hS₁_fin.toFinset
  let S₂ : Finset ℝ := hS₂_fin.toFinset
  have ha₁V : f₁ a₁ ∈ V :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [ht₁0]⟩)
  have hb₁V : f₁ b₁ ∈ V :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨Fin.last n₁, Finset.mem_univ _, by simp [ht₁n]⟩)
  have ha₁S₁ : a₁ ∈ S₁ := (Set.Finite.mem_toFinset hS₁_fin).mpr ⟨left_mem_Icc.mpr hab₁.le, ha₁V⟩
  have hb₁S₁ : b₁ ∈ S₁ := (Set.Finite.mem_toFinset hS₁_fin).mpr ⟨right_mem_Icc.mpr hab₁.le, hb₁V⟩
  have ha₂S₂ : a₂ ∈ S₂ :=
    (Set.Finite.mem_toFinset hS₂_fin).mpr ⟨left_mem_Icc.mpr hab₂.le, hbase ▸ ha₁V⟩
  have hb₂S₂ : b₂ ∈ S₂ :=
    (Set.Finite.mem_toFinset hS₂_fin).mpr ⟨right_mem_Icc.mpr hab₂.le, htop ▸ hb₁V⟩
  let Z : Finset ℝ := V.filter (fun y ↦ f₁ a₁ ≤ y ∧ y ≤ f₁ b₁)
  have hz₀_mem : f₁ a₁ ∈ Z := Finset.mem_filter.mpr ⟨ha₁V, le_rfl, halt.le⟩
  have hztop_mem : f₁ b₁ ∈ Z := Finset.mem_filter.mpr ⟨hb₁V, halt.le, le_rfl⟩
  have hS₁_card : 2 ≤ S₁.card := by
    have hp : ({a₁, b₁} : Finset ℝ) ⊆ S₁ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ha₁S₁
      · exact Finset.mem_singleton.mp hx ▸ hb₁S₁
    exact (Finset.card_pair hab₁.ne).symm ▸ Finset.card_le_card hp
  have hS₂_card : 2 ≤ S₂.card := by
    have hp : ({a₂, b₂} : Finset ℝ) ⊆ S₂ := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ha₂S₂
      · exact Finset.mem_singleton.mp hy ▸ hb₂S₂
    exact (Finset.card_pair hab₂.ne).symm ▸ Finset.card_le_card hp
  have hZ_card : 2 ≤ Z.card := by
    have hp : ({f₁ a₁, f₁ b₁} : Finset ℝ) ⊆ Z := by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hz₀_mem
      · exact Finset.mem_singleton.mp hy ▸ hztop_mem
    exact (Finset.card_pair halt.ne).symm ▸ Finset.card_le_card hp
  set M := S₁.card - 1
  set N := S₂.card - 1
  set K := Z.card - 1
  have hM_pos : 0 < M := by omega
  have hN_pos : 0 < N := by omega
  have hK_pos : 0 < K := by omega
  have hS₁_eq : S₁.card = M + 1 := by omega
  have hS₂_eq : S₂.card = N + 1 := by omega
  have hZ_eq : Z.card = K + 1 := by omega
  let u := S₁.orderEmbOfFin hS₁_eq
  let v := S₂.orderEmbOfFin hS₂_eq
  let z := Z.orderEmbOfFin hZ_eq
  have hu0 : u 0 = a₁ := by
    refine (Finset.orderEmbOfFin_zero hS₁_eq (Nat.succ_pos M)).trans ?_
    refine le_antisymm (Finset.min'_le _ _ ha₁S₁) (Finset.le_min' _ ⟨a₁, ha₁S₁⟩ a₁ fun x hx ↦ ?_)
    exact ((Set.Finite.mem_toFinset hS₁_fin).mp hx).1.1
  have huM : u (Fin.last M) = b₁ := by
    have hl := Finset.orderEmbOfFin_last hS₁_eq (Nat.succ_pos M)
    have hidx : (⟨M + 1 - 1, Nat.sub_lt (Nat.succ_pos M) (Nat.succ_pos 0)⟩ : Fin (M + 1)) =
        Fin.last M := by ext; simp
    rw [hidx] at hl
    refine hl.trans (le_antisymm (Finset.max'_le _ ⟨a₁, ha₁S₁⟩ b₁ fun x hx ↦ ?_)
      (Finset.le_max' _ _ hb₁S₁))
    exact ((Set.Finite.mem_toFinset hS₁_fin).mp hx).1.2
  have hv0 : v 0 = a₂ := by
    refine (Finset.orderEmbOfFin_zero hS₂_eq (Nat.succ_pos N)).trans ?_
    refine le_antisymm (Finset.min'_le _ _ ha₂S₂) (Finset.le_min' _ ⟨a₂, ha₂S₂⟩ a₂ fun y hy ↦ ?_)
    exact ((Set.Finite.mem_toFinset hS₂_fin).mp hy).1.1
  have hvN : v (Fin.last N) = b₂ := by
    have hl := Finset.orderEmbOfFin_last hS₂_eq (Nat.succ_pos N)
    have hidx : (⟨N + 1 - 1, Nat.sub_lt (Nat.succ_pos N) (Nat.succ_pos 0)⟩ : Fin (N + 1)) =
        Fin.last N := by ext; simp
    rw [hidx] at hl
    refine hl.trans (le_antisymm (Finset.max'_le _ ⟨a₂, ha₂S₂⟩ b₂ fun y hy ↦ ?_)
      (Finset.le_max' _ _ hb₂S₂))
    exact ((Set.Finite.mem_toFinset hS₂_fin).mp hy).1.2
  have hz0 : z 0 = f₁ a₁ := by
    refine (Finset.orderEmbOfFin_zero hZ_eq (Nat.succ_pos K)).trans ?_
    refine le_antisymm (Finset.min'_le _ _ hz₀_mem)
      (Finset.le_min' _ ⟨f₁ a₁, hz₀_mem⟩ (f₁ a₁) fun y hy ↦ ?_)
    exact (Finset.mem_filter.mp hy).2.1
  have hzK : z (Fin.last K) = f₁ b₁ := by
    have hl := Finset.orderEmbOfFin_last hZ_eq (Nat.succ_pos K)
    have hidx : (⟨K + 1 - 1, Nat.sub_lt (Nat.succ_pos K) (Nat.succ_pos 0)⟩ : Fin (K + 1)) =
        Fin.last K := by ext; simp
    rw [hidx] at hl
    refine hl.trans (le_antisymm (Finset.max'_le _ ⟨f₁ a₁, hz₀_mem⟩ (f₁ b₁) fun y hy ↦ ?_)
      (Finset.le_max' _ _ hztop_mem))
    exact (Finset.mem_filter.mp hy).2.2
  have hu_mem : ∀ r, u r ∈ Icc a₁ b₁ := fun r ↦
    ((Set.Finite.mem_toFinset hS₁_fin).mp (Finset.orderEmbOfFin_mem S₁ hS₁_eq r)).1
  have hv_mem : ∀ s, v s ∈ Icc a₂ b₂ := fun s ↦
    ((Set.Finite.mem_toFinset hS₂_fin).mp (Finset.orderEmbOfFin_mem S₂ hS₂_eq s)).1
  have hu_val : ∀ r, ∃ k, f₁ (u r) = z k := fun r ↦ by
    have hmem := (Set.Finite.mem_toFinset hS₁_fin).mp (Finset.orderEmbOfFin_mem S₁ hS₁_eq r)
    have hbounds : f₁ a₁ ≤ f₁ (u r) ∧ f₁ (u r) ≤ f₁ b₁ := by
      rcases eq_or_lt_of_le hmem.1.1 with h0 | hgt
      · exact ⟨h0 ▸ le_rfl, h0 ▸ halt.le⟩
      · have hp := hpos₁ (u r) ⟨hgt, hmem.1.2⟩
        exact ⟨hp.1.le, hp.2⟩
    have hzmem : f₁ (u r) ∈ Z := Finset.mem_filter.mpr ⟨hmem.2, hbounds⟩
    have hrng : f₁ (u r) ∈ Set.range z := by rw [Finset.range_orderEmbOfFin Z hZ_eq]; exact hzmem
    exact hrng.imp fun _ h ↦ h.symm
  have hv_val : ∀ s, ∃ k, f₂ (v s) = z k := fun s ↦ by
    have hmem := (Set.Finite.mem_toFinset hS₂_fin).mp (Finset.orderEmbOfFin_mem S₂ hS₂_eq s)
    have hbounds : f₁ a₁ ≤ f₂ (v s) ∧ f₂ (v s) ≤ f₁ b₁ := by
      rcases eq_or_lt_of_le hmem.1.1 with h0 | hgt
      · exact ⟨h0 ▸ hbase ▸ le_rfl, h0 ▸ hbase ▸ halt.le⟩
      · have hp := hpos₂ (v s) ⟨hgt, hmem.1.2⟩
        exact ⟨hbase ▸ hp.1.le, htop ▸ hp.2⟩
    have hzmem : f₂ (v s) ∈ Z := Finset.mem_filter.mpr ⟨hmem.2, hbounds⟩
    have hrng : f₂ (v s) ∈ Set.range z := by rw [Finset.range_orderEmbOfFin Z hZ_eq]; exact hzmem
    exact hrng.imp fun _ h ↦ h.symm
  have hu_piece : ∀ r : Fin M,
      StrictMonoOn f₁ (Icc (u r.castSucc) (u r.succ)) ∨
        StrictAntiOn f₁ (Icc (u r.castSucc) (u r.succ)) := by
    intro r
    have hr1 := hu_mem r.castSucc
    have hr2 := hu_mem r.succ
    obtain ⟨i, hi⟩ := IsPiecewiseStrictMonoOn.Icc_subset_piece_of_no_interior
      hn₁ ht₁0 ht₁n ht₁ hr1.1 (u.strictMono (Fin.castSucc_lt_succ)) hr2.2 fun j hj ↦ by
      have htmem : t₁ j ∈ S₁ := by
        refine (Set.Finite.mem_toFinset hS₁_fin).mpr ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← ht₁0]; exact ht₁.monotone (Fin.zero_le _)
        · rw [← ht₁n]; exact ht₁.monotone (Fin.le_last _)
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have htr : t₁ j ∈ Set.range u := by rw [Finset.range_orderEmbOfFin S₁ hS₁_eq]; exact htmem
      rcases htr with ⟨q, hq⟩
      have hq1 : (r.castSucc : ℕ) < (q : ℕ) := u.strictMono.lt_iff_lt.mp (hq ▸ hj.1)
      have hq2 : (q : ℕ) < (r.succ : ℕ) := u.strictMono.lt_iff_lt.mp (hq ▸ hj.2)
      change (r : ℕ) < (q : ℕ) at hq1
      change (q : ℕ) < (r : ℕ) + 1 at hq2
      omega
    exact (hpiece₁ i).imp (fun hm ↦ hm.mono hi) (fun ha ↦ ha.mono hi)
  have hv_piece : ∀ s : Fin N,
      StrictMonoOn f₂ (Icc (v s.castSucc) (v s.succ)) ∨
        StrictAntiOn f₂ (Icc (v s.castSucc) (v s.succ)) := by
    intro s
    have hs1 := hv_mem s.castSucc
    have hs2 := hv_mem s.succ
    obtain ⟨i, hi⟩ := IsPiecewiseStrictMonoOn.Icc_subset_piece_of_no_interior
      hn₂ ht₂0 ht₂n ht₂ hs1.1 (v.strictMono (Fin.castSucc_lt_succ)) hs2.2 fun j hj ↦ by
      have htmem : t₂ j ∈ S₂ := by
        refine (Set.Finite.mem_toFinset hS₂_fin).mpr ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← ht₂0]; exact ht₂.monotone (Fin.zero_le _)
        · rw [← ht₂n]; exact ht₂.monotone (Fin.le_last _)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have htr : t₂ j ∈ Set.range v := by rw [Finset.range_orderEmbOfFin S₂ hS₂_eq]; exact htmem
      rcases htr with ⟨q, hq⟩
      have hq1 : (s.castSucc : ℕ) < (q : ℕ) := v.strictMono.lt_iff_lt.mp (hq ▸ hj.1)
      have hq2 : (q : ℕ) < (s.succ : ℕ) := v.strictMono.lt_iff_lt.mp (hq ▸ hj.2)
      change (s : ℕ) < (q : ℕ) at hq1
      change (q : ℕ) < (s : ℕ) + 1 at hq2
      omega
    exact (hpiece₂ i).imp (fun hm ↦ hm.mono hi) (fun ha ↦ ha.mono hi)
  have hu_no : ∀ r : Fin M, ∀ x ∈ Ioo (u r.castSucc) (u r.succ), ∀ k, f₁ x ≠ z k := by
    intro r x hx k hfx
    have hzmem : z k ∈ Z := Finset.orderEmbOfFin_mem Z hZ_eq k
    have hxS₁ : x ∈ S₁ := (Set.Finite.mem_toFinset hS₁_fin).mpr
      ⟨⟨(hu_mem r.castSucc).1.trans hx.1.le, hx.2.le.trans (hu_mem r.succ).2⟩,
        hfx ▸ (Finset.mem_filter.mp hzmem).1⟩
    have hxr : x ∈ Set.range u := by rw [Finset.range_orderEmbOfFin S₁ hS₁_eq]; exact hxS₁
    rcases hxr with ⟨q, rfl⟩
    have hq1 : (r.castSucc : ℕ) < (q : ℕ) := u.strictMono.lt_iff_lt.mp hx.1
    have hq2 : (q : ℕ) < (r.succ : ℕ) := u.strictMono.lt_iff_lt.mp hx.2
    change (r : ℕ) < (q : ℕ) at hq1
    change (q : ℕ) < (r : ℕ) + 1 at hq2
    omega
  have hv_no : ∀ s : Fin N, ∀ y ∈ Ioo (v s.castSucc) (v s.succ), ∀ k, f₂ y ≠ z k := by
    intro s y hy k hfy
    have hzmem : z k ∈ Z := Finset.orderEmbOfFin_mem Z hZ_eq k
    have hyS₂ : y ∈ S₂ := (Set.Finite.mem_toFinset hS₂_fin).mpr
      ⟨⟨(hv_mem s.castSucc).1.trans hy.1.le, hy.2.le.trans (hv_mem s.succ).2⟩,
        hfy ▸ (Finset.mem_filter.mp hzmem).1⟩
    have hyr : y ∈ Set.range v := by rw [Finset.range_orderEmbOfFin S₂ hS₂_eq]; exact hyS₂
    rcases hyr with ⟨q, rfl⟩
    have hq1 : (s.castSucc : ℕ) < (q : ℕ) := v.strictMono.lt_iff_lt.mp hy.1
    have hq2 : (q : ℕ) < (s.succ : ℕ) := v.strictMono.lt_iff_lt.mp hy.2
    change (s : ℕ) < (q : ℕ) at hq1
    change (q : ℕ) < (s : ℕ) + 1 at hq2
    omega
  have hu_cell : ∀ r : Fin M, ∃! k : Fin K,
      (f₁ (u r.castSucc) = z k.castSucc ∧ f₁ (u r.succ) = z k.succ) ∨
        (f₁ (u r.castSucc) = z k.succ ∧ f₁ (u r.succ) = z k.castSucc) := by
    intro r
    have hcont_r : ContinuousOn f₁ (Icc (u r.castSucc) (u r.succ)) :=
      hcont₁.mono (Icc_subset_Icc (hu_mem r.castSucc).1 (hu_mem r.succ).2)
    obtain ⟨k, hk⟩ := cell_image_eq_Icc (u.strictMono (Fin.castSucc_lt_succ)) hcont_r
      (hu_piece r) z.strictMono (hu_val r.castSucc) (hu_val r.succ) (hu_no r)
    refine ⟨k, hk, fun k' hk' ↦ ?_⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hinj : k.castSucc = k'.castSucc := z.strictMono.injective (h1.symm.trans h1')
      exact Fin.ext (congrArg Fin.val hinj).symm
    · have hlt_k : z k.castSucc < z k.succ := z.strictMono (Fin.castSucc_lt_succ)
      have hlt_k' : z k'.castSucc < z k'.succ := z.strictMono (Fin.castSucc_lt_succ)
      linarith
    · have hlt_k : z k.castSucc < z k.succ := z.strictMono (Fin.castSucc_lt_succ)
      have hlt_k' : z k'.castSucc < z k'.succ := z.strictMono (Fin.castSucc_lt_succ)
      linarith
    · have hinj : k.succ = k'.succ := z.strictMono.injective (h1.symm.trans h1')
      have hval : (k : ℕ) + 1 = (k' : ℕ) + 1 := congrArg Fin.val hinj
      exact Fin.ext (by omega)
  have hv_cell : ∀ s : Fin N, ∃! k : Fin K,
      (f₂ (v s.castSucc) = z k.castSucc ∧ f₂ (v s.succ) = z k.succ) ∨
        (f₂ (v s.castSucc) = z k.succ ∧ f₂ (v s.succ) = z k.castSucc) := by
    intro s
    have hcont_s : ContinuousOn f₂ (Icc (v s.castSucc) (v s.succ)) :=
      hcont₂.mono (Icc_subset_Icc (hv_mem s.castSucc).1 (hv_mem s.succ).2)
    obtain ⟨k, hk⟩ := cell_image_eq_Icc (v.strictMono (Fin.castSucc_lt_succ)) hcont_s
      (hv_piece s) z.strictMono (hv_val s.castSucc) (hv_val s.succ) (hv_no s)
    refine ⟨k, hk, fun k' hk' ↦ ?_⟩
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hk' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · have hinj : k.castSucc = k'.castSucc := z.strictMono.injective (h1.symm.trans h1')
      exact Fin.ext (congrArg Fin.val hinj).symm
    · have hlt_k : z k.castSucc < z k.succ := z.strictMono (Fin.castSucc_lt_succ)
      have hlt_k' : z k'.castSucc < z k'.succ := z.strictMono (Fin.castSucc_lt_succ)
      linarith
    · have hlt_k : z k.castSucc < z k.succ := z.strictMono (Fin.castSucc_lt_succ)
      have hlt_k' : z k'.castSucc < z k'.succ := z.strictMono (Fin.castSucc_lt_succ)
      linarith
    · have hinj : k.succ = k'.succ := z.strictMono.injective (h1.symm.trans h1')
      have hval : (k : ℕ) + 1 = (k' : ℕ) + 1 := congrArg Fin.val hinj
      exact Fin.ext (by omega)
  let k₁ : Fin M → Fin K := fun r ↦ Classical.choose (hu_cell r)
  let k₂ : Fin N → Fin K := fun s ↦ Classical.choose (hv_cell s)
  have hk₁_spec : ∀ r,
      (f₁ (u r.castSucc) = z (k₁ r).castSucc ∧ f₁ (u r.succ) = z (k₁ r).succ) ∨
        (f₁ (u r.castSucc) = z (k₁ r).succ ∧ f₁ (u r.succ) = z (k₁ r).castSucc) :=
    fun r ↦ (Classical.choose_spec (hu_cell r)).1
  have hk₂_spec : ∀ s,
      (f₂ (v s.castSucc) = z (k₂ s).castSucc ∧ f₂ (v s.succ) = z (k₂ s).succ) ∨
        (f₂ (v s.castSucc) = z (k₂ s).succ ∧ f₂ (v s.succ) = z (k₂ s).castSucc) :=
    fun s ↦ (Classical.choose_spec (hv_cell s)).1
  let G : SimpleGraph (Fin (M + 1) × Fin (N + 1)) :=
    SimpleGraph.fromRel (GridDirStep u v f₁ f₂ k₁ k₂)
  have hadj_iff : ∀ p q, G.Adj p q ↔ GridDirStep u v f₁ f₂ k₁ k₂ p q := fun p q ↦ by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · exact h1
      · exact gridDirStep_symm h2
    · intro h
      rcases h with ⟨r, s, hks, hp, hq, hpq, hp1, hq1, hp2, hq2⟩
      exact ⟨hpq, Or.inl ⟨r, s, hks, hp, hq, hpq, hp1, hq1, hp2, hq2⟩⟩
  have hdeg_bij : ∀ p : Fin (M + 1) × Fin (N + 1),
      (f₁ (u p.1) = f₂ (v p.2) →
        G.degree p = (Finset.univ.filter fun rs : Fin M × Fin N ↦ k₁ rs.1 = k₂ rs.2 ∧
          (p.1 = rs.1.castSucc ∨ p.1 = rs.1.succ) ∧
          (p.2 = rs.2.castSucc ∨ p.2 = rs.2.succ)).card) ∧
      (f₁ (u p.1) ≠ f₂ (v p.2) → G.degree p = 0) :=
    gridDegree_eq_card_filter_and_zero z.strictMono hk₁_spec hk₂_spec G rfl
  have hcell_count : ∀ p : Fin (M + 1) × Fin (N + 1), f₁ (u p.1) = f₂ (v p.2) →
      (p = (0, 0) → G.degree p = 1) ∧
      (p = (Fin.last M, Fin.last N) → G.degree p = 1) ∧
      (p ≠ (0, 0) → p ≠ (Fin.last M, Fin.last N) → Even (G.degree p)) := by
    intro ⟨r₀, s₀⟩ hp
    rw [(hdeg_bij (r₀, s₀)).1 hp]
    obtain ⟨k₀, hk₀⟩ := hu_val r₀
    have hk₀' : f₂ (v s₀) = z k₀ := hp.symm.trans hk₀
    have hsplit₁ : ∀ r : Fin M, (r₀ = r.castSucc ∨ r₀ = r.succ) →
        (k₁ r : ℕ) + 1 = (k₀ : ℕ) ∨ (k₁ r : ℕ) = (k₀ : ℕ) := by
      intro r hr
      have h1 := hk₁_spec r
      have heq_z : z k₀ = z (k₁ r).castSucc ∨ z k₀ = z (k₁ r).succ := by
        rcases hr with rfl | rfl <;> rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (hk₀.symm.trans ha)
        · exact Or.inr (hk₀.symm.trans ha)
        · exact Or.inr (hk₀.symm.trans hb)
        · exact Or.inl (hk₀.symm.trans hb)
      rcases heq_z with h | h
      · exact Or.inr (congrArg Fin.val (z.strictMono.injective h)).symm
      · exact Or.inl (congrArg Fin.val (z.strictMono.injective h)).symm
    have hsplit₂ : ∀ s : Fin N, (s₀ = s.castSucc ∨ s₀ = s.succ) →
        (k₂ s : ℕ) + 1 = (k₀ : ℕ) ∨ (k₂ s : ℕ) = (k₀ : ℕ) := by
      intro s hs
      have h2 := hk₂_spec s
      have heq_z : z k₀ = z (k₂ s).castSucc ∨ z k₀ = z (k₂ s).succ := by
        rcases hs with rfl | rfl <;> rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (hk₀'.symm.trans ha)
        · exact Or.inr (hk₀'.symm.trans ha)
        · exact Or.inr (hk₀'.symm.trans hb)
        · exact Or.inl (hk₀'.symm.trans hb)
      rcases heq_z with h | h
      · exact Or.inr (congrArg Fin.val (z.strictMono.injective h)).symm
      · exact Or.inl (congrArg Fin.val (z.strictMono.injective h)).symm
    let R : Finset (Fin M) := Finset.univ.filter fun r ↦ r₀ = r.castSucc ∨ r₀ = r.succ
    let S : Finset (Fin N) := Finset.univ.filter fun s ↦ s₀ = s.castSucc ∨ s₀ = s.succ
    let R_lo := R.filter fun r ↦ (k₁ r : ℕ) + 1 = (k₀ : ℕ)
    let R_hi := R.filter fun r ↦ (k₁ r : ℕ) = (k₀ : ℕ)
    let S_lo := S.filter fun s ↦ (k₂ s : ℕ) + 1 = (k₀ : ℕ)
    let S_hi := S.filter fun s ↦ (k₂ s : ℕ) = (k₀ : ℕ)
    have hR_sum : R_lo.card + R_hi.card = R.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, R_lo, R_hi]
        constructor
        · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
        · intro hr
          rcases hsplit₁ r (Finset.mem_filter.mp hr).2 with h | h
          · exact Or.inl ⟨hr, h⟩
          · exact Or.inr ⟨hr, h⟩
      · rw [Finset.disjoint_left]
        intro r h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    have hS_sum : S_lo.card + S_hi.card = S.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter, S_lo, S_hi]
        constructor
        · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
        · intro hs
          rcases hsplit₂ s (Finset.mem_filter.mp hs).2 with h | h
          · exact Or.inl ⟨hs, h⟩
          · exact Or.inr ⟨hs, h⟩
      · rw [Finset.disjoint_left]
        intro s h1 h2
        have := (Finset.mem_filter.mp h1).2
        have := (Finset.mem_filter.mp h2).2
        omega
    have hcard_prod : (Finset.univ.filter fun rs : Fin M × Fin N ↦ k₁ rs.1 = k₂ rs.2 ∧
        (r₀ = rs.1.castSucc ∨ r₀ = rs.1.succ) ∧
        (s₀ = rs.2.castSucc ∨ s₀ = rs.2.succ)).card =
        R_lo.card * S_lo.card + R_hi.card * S_hi.card := by
      have hset : Finset.univ.filter (fun rs : Fin M × Fin N ↦ k₁ rs.1 = k₂ rs.2 ∧
          (r₀ = rs.1.castSucc ∨ r₀ = rs.1.succ) ∧ (s₀ = rs.2.castSucc ∨ s₀ = rs.2.succ)) =
          (R_lo ×ˢ S_lo) ∪ (R_hi ×ˢ S_hi) := by
        ext ⟨r, s⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_product, R_lo, R_hi, S_lo, S_hi, R, S]
        constructor
        · rintro ⟨hks, hr, hs⟩
          rcases hsplit₁ r hr with hr_lo | hr_hi
          · refine Or.inl ⟨⟨hr, hr_lo⟩, ⟨hs, ?_⟩⟩
            have : (k₁ r : ℕ) = (k₂ s : ℕ) := congrArg Fin.val hks
            omega
          · refine Or.inr ⟨⟨hr, hr_hi⟩, ⟨hs, ?_⟩⟩
            have : (k₁ r : ℕ) = (k₂ s : ℕ) := congrArg Fin.val hks
            omega
        · rintro (⟨⟨hr, hr_lo⟩, ⟨hs, hs_lo⟩⟩ | ⟨⟨hr, hr_hi⟩, ⟨hs, hs_hi⟩⟩)
          · exact ⟨by ext; omega, hr, hs⟩
          · exact ⟨by ext; omega, hr, hs⟩
      rw [hset, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product]
      rw [Finset.disjoint_left]
      rintro ⟨r, s⟩ h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      omega
    rw [hcard_prod]
    have hR_0 : r₀ = 0 → R = {⟨0, hM_pos⟩} := by
      rintro rfl
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · ext; exact (congrArg Fin.val h).symm
        · exfalso; have := congrArg Fin.val h; simp at this
      · rintro rfl; exact Or.inl rfl
    have hR_M : r₀ = Fin.last M → R = {⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩} := by
      rintro rfl
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · ext
          have hval : M = (r : ℕ) + 1 := by simpa using congrArg Fin.val h
          dsimp; omega
      · rintro rfl; refine Or.inr ?_; ext; dsimp [Fin.succ]; omega
    have hR_int (h0 : r₀ ≠ 0) (hM : r₀ ≠ Fin.last M) :
        R = {⟨(r₀ : ℕ) - 1, by
          have := r₀.isLt
          have : (r₀ : ℕ) ≠ M := fun h ↦ hM (Fin.ext h)
          omega⟩, ⟨(r₀ : ℕ), by
          have := r₀.isLt
          have : (r₀ : ℕ) ≠ M := fun h ↦ hM (Fin.ext h)
          omega⟩} := by
      have hr0_pos : 0 < (r₀ : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hr0_lt : (r₀ : ℕ) < M := by
        have := r₀.isLt
        have : (r₀ : ℕ) ≠ M := fun h ↦ hM (Fin.ext h)
        omega
      ext r
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · right; ext; exact (congrArg Fin.val h).symm
        · left; ext
          have hval : (r₀ : ℕ) = (r : ℕ) + 1 := by simpa using congrArg Fin.val h
          dsimp; omega
      · rintro (rfl | rfl)
        · right; ext; dsimp [Fin.succ]; omega
        · left; ext; rfl
    have hS_0 : s₀ = 0 → S = {⟨0, hN_pos⟩} := by
      rintro rfl
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · ext; exact (congrArg Fin.val h).symm
        · exfalso; have := congrArg Fin.val h; simp at this
      · rintro rfl; exact Or.inl rfl
    have hS_N : s₀ = Fin.last N → S = {⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩} := by
      rintro rfl
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · exfalso; have := congrArg Fin.val h; simp at this; omega
        · ext
          have hval : N = (s : ℕ) + 1 := by simpa using congrArg Fin.val h
          dsimp; omega
      · rintro rfl; refine Or.inr ?_; ext; dsimp [Fin.succ]; omega
    have hS_int (h0 : s₀ ≠ 0) (hN : s₀ ≠ Fin.last N) :
        S = {⟨(s₀ : ℕ) - 1, by
          have := s₀.isLt
          have : (s₀ : ℕ) ≠ N := fun h ↦ hN (Fin.ext h)
          omega⟩, ⟨(s₀ : ℕ), by
          have := s₀.isLt
          have : (s₀ : ℕ) ≠ N := fun h ↦ hN (Fin.ext h)
          omega⟩} := by
      have hs0_pos : 0 < (s₀ : ℕ) := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
      have hs0_lt : (s₀ : ℕ) < N := by
        have := s₀.isLt
        have : (s₀ : ℕ) ≠ N := fun h ↦ hN (Fin.ext h)
        omega
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (h | h)
        · right; ext; exact (congrArg Fin.val h).symm
        · left; ext
          have hval : (s₀ : ℕ) = (s : ℕ) + 1 := by simpa using congrArg Fin.val h
          dsimp; omega
      · rintro (rfl | rfl)
        · right; ext; dsimp [Fin.succ]; omega
        · left; ext; rfl
    have hk₀_0_of_r0 : r₀ = 0 → (k₀ : ℕ) = 0 := fun h ↦ by
      have : z k₀ = z 0 := hk₀.symm.trans (by rw [h, hu0, hz0])
      exact congrArg Fin.val (z.strictMono.injective this)
    have hk₀_K_of_rM : r₀ = Fin.last M → (k₀ : ℕ) = K := fun h ↦ by
      have : z k₀ = z (Fin.last K) := hk₀.symm.trans (by rw [h, huM, hzK])
      simpa using congrArg Fin.val (z.strictMono.injective this)
    have hk₀_0_of_s0 : s₀ = 0 → (k₀ : ℕ) = 0 := fun h ↦ by
      have : z k₀ = z 0 := hk₀'.symm.trans (by rw [h, hv0, hz0, hbase])
      exact congrArg Fin.val (z.strictMono.injective this)
    have hk₀_K_of_sN : s₀ = Fin.last N → (k₀ : ℕ) = K := fun h ↦ by
      have : z k₀ = z (Fin.last K) := hk₀'.symm.trans (by rw [h, hvN, hzK, htop])
      simpa using congrArg Fin.val (z.strictMono.injective this)
    refine ⟨?_, ?_, ?_⟩
    · intro hp00
      have hr0 : r₀ = 0 := congrArg Prod.fst hp00
      have hs0 : s₀ = 0 := congrArg Prod.snd hp00
      have hk0 : (k₀ : ℕ) = 0 := hk₀_0_of_r0 hr0
      have hRcard : R.card = 1 := by rw [hR_0 hr0, Finset.card_singleton]
      have hScard : S.card = 1 := by rw [hS_0 hs0, Finset.card_singleton]
      have hRlo0 : R_lo.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr; have := (Finset.mem_filter.mp hr).2; omega
      have hSlo0 : S_lo.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs; have := (Finset.mem_filter.mp hs).2; omega
      have hRhi1 : R_hi.card = 1 := by omega
      have hShi1 : S_hi.card = 1 := by omega
      rw [hRlo0, hSlo0, hRhi1, hShi1]
    · intro hpMN
      have hrM : r₀ = Fin.last M := congrArg Prod.fst hpMN
      have hsN : s₀ = Fin.last N := congrArg Prod.snd hpMN
      have hkK : (k₀ : ℕ) = K := hk₀_K_of_rM hrM
      have hRcard : R.card = 1 := by rw [hR_M hrM, Finset.card_singleton]
      have hScard : S.card = 1 := by rw [hS_N hsN, Finset.card_singleton]
      have hRhi0 : R_hi.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro r hr; have := (Finset.mem_filter.mp hr).2; have := (k₁ r).isLt; omega
      have hShi0 : S_hi.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro s hs; have := (Finset.mem_filter.mp hs).2; have := (k₂ s).isLt; omega
      have hRlo1 : R_lo.card = 1 := by omega
      have hSlo1 : S_lo.card = 1 := by omega
      rw [hRlo1, hSlo1, hRhi0, hShi0]
    · intro hne00 hneMN
      by_cases hr0 : r₀ = 0
      · exfalso
        have hk0 := hk₀_0_of_r0 hr0
        have hs0_ne : s₀ ≠ 0 := fun hs0 ↦ hne00 (Prod.ext hr0 hs0)
        have hvs_mem := hv_mem s₀
        have hvs_gt : a₂ < v s₀ := lt_of_le_of_ne hvs_mem.1 fun h ↦
          hs0_ne (v.strictMono.injective (hv0.symm ▸ h.symm))
        have hlt := (hpos₂ (v s₀) ⟨hvs_gt, hvs_mem.2⟩).1
        have hk₀_eq : k₀ = 0 := Fin.ext hk0
        have heq : f₂ (v s₀) = f₂ a₂ := hk₀'.trans (by rw [hk₀_eq, hz0, hbase])
        linarith
      · by_cases hs0 : s₀ = 0
        · exfalso
          have hk0 := hk₀_0_of_s0 hs0
          have hur_mem := hu_mem r₀
          have hur_gt : a₁ < u r₀ := lt_of_le_of_ne hur_mem.1 fun h ↦
            hr0 (u.strictMono.injective (hu0.symm ▸ h.symm))
          have hlt := (hpos₁ (u r₀) ⟨hur_gt, hur_mem.2⟩).1
          have hk₀_eq : k₀ = 0 := Fin.ext hk0
          have heq : f₁ (u r₀) = f₁ a₁ := hk₀.trans (by rw [hk₀_eq, hz0])
          linarith
        · by_cases hsN : s₀ = Fin.last N
          · exfalso
            have hkK := hk₀_K_of_sN hsN
            have hrM_ne : r₀ ≠ Fin.last M := fun hrM ↦ hneMN (Prod.ext hrM hsN)
            have hur_mem := hu_mem r₀
            have hur_lt : u r₀ < b₁ := lt_of_le_of_ne hur_mem.2 fun h ↦
              hrM_ne (u.strictMono.injective (huM.symm ▸ h))
            have hlt := hlt₁ (u r₀) ⟨hur_mem.1, hur_lt⟩
            have hk₀_eq : k₀ = Fin.last K := Fin.ext hkK
            have heq : f₁ (u r₀) = f₁ b₁ := hk₀.trans (by rw [hk₀_eq, hzK])
            linarith
          · have hS_two : S.card = 2 := by
              rw [hS_int hs0 hsN, Finset.card_pair]
              intro h
              have hval : (s₀ : ℕ) - 1 = (s₀ : ℕ) := congrArg Fin.val h
              have hs0_pos : 0 < (s₀ : ℕ) := Nat.pos_of_ne_zero fun h' ↦ hs0 (Fin.ext h')
              omega
            by_cases hrM : r₀ = Fin.last M
            · have hkK := hk₀_K_of_rM hrM
              have hRcard : R.card = 1 := by rw [hR_M hrM, Finset.card_singleton]
              have hRhi0 : R_hi.card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro r hr; have := (Finset.mem_filter.mp hr).2; have := (k₁ r).isLt; omega
              have hShi0 : S_hi.card = 0 := by
                rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
                intro s hs; have := (Finset.mem_filter.mp hs).2; have := (k₂ s).isLt; omega
              have hSlo2 : S_lo.card = 2 := by omega
              rw [hRhi0, hSlo2]
              exact even_iff_two_dvd.mpr ⟨R_lo.card, by ring⟩
            · have hR_two : R.card = 2 := by
                rw [hR_int hr0 hrM, Finset.card_pair]
                intro h
                have hval : (r₀ : ℕ) - 1 = (r₀ : ℕ) := congrArg Fin.val h
                have hr0_pos : 0 < (r₀ : ℕ) := Nat.pos_of_ne_zero fun h' ↦ hr0 (Fin.ext h')
                omega
              have hSsum2 : S_lo.card + S_hi.card = 2 := hS_sum.trans hS_two
              have hRsum2 : R_lo.card + R_hi.card = 2 := hR_sum.trans hR_two
              have hRhi : R_hi.card = 2 - R_lo.card := by omega
              have hShi : S_hi.card = 2 - S_lo.card := by omega
              rw [hRhi, hShi]
              rcases Nat.le_iff_lt_or_eq.mp (by omega : R_lo.card ≤ 2) with hR2 | hR2
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hR2 with hR1 | hR1
                · have hR0 : R_lo.card = 0 := by omega
                  rw [hR0]; exact ⟨2 - S_lo.card, by ring⟩
                · rw [hR1]
                  exact ⟨1, by omega⟩
              · rw [hR2]; exact ⟨S_lo.card, by ring⟩
  have h00_match : f₁ (u 0) = f₂ (v 0) := by simp [hu0, hv0, hbase]
  have hMN_match : f₁ (u (Fin.last M)) = f₂ (v (Fin.last N)) := by simp [huM, hvN, htop]
  have hne_end : ((0 : Fin (M + 1)), (0 : Fin (N + 1))) ≠ (Fin.last M, Fin.last N) := by
    intro h
    have h1 := congrArg Prod.fst h
    have := congrArg Fin.val h1
    simp at this
    omega
  have hodd00 : Odd (G.degree (0, 0)) := by
    rw [(hcell_count (0, 0) h00_match).1 rfl]
    exact odd_one
  have heven_other : ∀ p, p ≠ (0, 0) → p ≠ (Fin.last M, Fin.last N) → Even (G.degree p) := by
    intro p hp0 hp1
    by_cases hmatch : f₁ (u p.1) = f₂ (v p.2)
    · exact (hcell_count p hmatch).2.2 hp0 hp1
    · rw [(hdeg_bij p).2 hmatch]
      exact Even.zero
  obtain ⟨w_raw⟩ := exists_walk_of_endpoints_odd_other_even G hodd00 heven_other
  let w := w_raw.toPath
  have hw_len : 0 < w.val.length := by
    by_contra hlen
    have hl0 : w.val.length = 0 := by omega
    exact hne_end (SimpleGraph.Walk.eq_of_length_eq_zero hl0)
  let m := w.val.length
  let p_vert : ℕ → Fin (M + 1) × Fin (N + 1) := w.val.getVert
  have hp_start : p_vert 0 = (0, 0) := w.val.getVert_zero
  have hp_end : p_vert m = (Fin.last M, Fin.last N) := w.val.getVert_length
  have hp_nodup : ∀ i j : ℕ, i ≤ m → j ≤ m → p_vert i = p_vert j → i = j := by
    intro i j hi hj hij
    have hnodup := w.property.support_nodup
    have hi' : i < w.val.support.length := by
        rw [w.val.length_support]; exact Nat.lt_add_one_of_le hi
    have hj' : j < w.val.support.length := by
        rw [w.val.length_support]; exact Nat.lt_add_one_of_le hj
    dsimp only [p_vert] at hij
    rw [w.val.getVert_eq_support_getElem hi, w.val.getVert_eq_support_getElem hj] at hij
    have hfin : (⟨i, hi'⟩ : Fin w.val.support.length) = ⟨j, hj'⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hij
    exact congrArg Fin.val hfin
  have hp_int_lt_N : ∀ j : ℕ, j < m → (p_vert j).2 ≠ Fin.last N := by
    intro j hj hsN
    have hadj := w.val.adj_getVert_succ hj
    obtain ⟨_, _, _, hp, _, _, _, _, _, _⟩ := (hadj_iff _ _).mp hadj
    have hj_ne0 : p_vert j ≠ (0, 0) := fun h ↦ by
      have := congrArg Fin.val (congrArg Prod.snd h)
      rw [hsN] at this
      simp at this
      omega
    have hj_neMN : p_vert j ≠ (Fin.last M, Fin.last N) := fun h ↦ by
      have := hp_nodup j m hj.le le_rfl (h.trans hp_end.symm)
      omega
    -- Same impossibility as in hcell_count: s₀ = Fin.last N implies r₀ = Fin.last M!
    obtain ⟨k₀, hk₀⟩ := hu_val (p_vert j).1
    have hk₀' : f₂ (v (p_vert j).2) = z k₀ := hp.symm.trans hk₀
    have hkK : (k₀ : ℕ) = K := by
      have : z k₀ = z (Fin.last K) := hk₀'.symm.trans (by rw [hsN, hvN, hzK, htop])
      simpa using congrArg Fin.val (z.strictMono.injective this)
    have hrM_ne : (p_vert j).1 ≠ Fin.last M := fun hrM ↦ hj_neMN (Prod.ext hrM hsN)
    have hur_mem := hu_mem (p_vert j).1
    have hur_lt : u (p_vert j).1 < b₁ := lt_of_le_of_ne hur_mem.2 fun h ↦
      hrM_ne (u.strictMono.injective (huM.symm ▸ h))
    have hlt := hlt₁ (u (p_vert j).1) ⟨hur_mem.1, hur_lt⟩
    have heq : f₁ (u (p_vert j).1) = f₁ b₁ := hk₀.trans (by
      have : k₀ = Fin.last K := Fin.ext hkK
      rw [this, hzK])
    linarith
  have hp_int_gt_0 : ∀ j : ℕ, 0 < j → j ≤ m →
      (p_vert j).1 ≠ 0 ∧ (p_vert j).2 ≠ 0 := by
    intro j hj0 hjm
    have hj_pred : j - 1 < m := by omega
    have hadj := w.val.adj_getVert_succ hj_pred
    obtain ⟨_, _, _, _, hq, _, _, _, _, _⟩ := (hadj_iff _ _).mp hadj
    have hq' : f₁ (u (p_vert j).1) = f₂ (v (p_vert j).2) := by
      have : j - 1 + 1 = j := Nat.sub_add_cancel hj0
      rwa [this] at hq
    have hj_ne0 : p_vert j ≠ (0, 0) := fun h ↦ by
      have := hp_nodup 0 j (Nat.zero_le m) hjm (hp_start.trans h.symm)
      omega
    constructor
    · intro hr0
      have hs0_ne : (p_vert j).2 ≠ 0 := fun hs0 ↦ hj_ne0 (Prod.ext hr0 hs0)
      have hvs_mem := hv_mem (p_vert j).2
      have hvs_gt : a₂ < v (p_vert j).2 := lt_of_le_of_ne hvs_mem.1 fun h ↦
        hs0_ne (v.strictMono.injective (hv0.symm ▸ h.symm))
      have hlt := (hpos₂ (v (p_vert j).2) ⟨hvs_gt, hvs_mem.2⟩).1
      have heq : f₂ (v (p_vert j).2) = f₂ a₂ :=
        hq'.symm.trans (by rw [hr0, hu0, hbase])
      linarith
    · intro hs0
      have hr0_ne : (p_vert j).1 ≠ 0 := fun hr0 ↦ hj_ne0 (Prod.ext hr0 hs0)
      have hur_mem := hu_mem (p_vert j).1
      have hur_gt : a₁ < u (p_vert j).1 := lt_of_le_of_ne hur_mem.1 fun h ↦
        hr0_ne (u.strictMono.injective (hu0.symm ▸ h.symm))
      have hlt := (hpos₁ (u (p_vert j).1) ⟨hur_gt, hur_mem.2⟩).1
      have heq : f₁ (u (p_vert j).1) = f₁ a₁ :=
        hq'.trans (by rw [hs0, hv0, hbase])
      linarith
  have hstep : ∀ i : Fin m, ∃ γ₁ γ₂ : ℝ → ℝ,
      ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = u (p_vert i).1 ∧ γ₁ 1 = u (p_vert (i + 1)).1 ∧
      γ₂ 0 = v (p_vert i).2 ∧ γ₂ 1 = v (p_vert (i + 1)).2 ∧
      (∀ t ∈ Icc 0 1, γ₁ t ∈ Icc a₁ b₁ ∧ γ₂ t ∈ Icc a₂ b₂) ∧
      (∀ t ∈ Ioo 0 1, γ₁ t ∈ Ioo a₁ b₁ ∧ γ₂ t ∈ Ioo a₂ b₂) ∧
      (∀ t ∈ Icc 0 1, f₁ (γ₁ t) = f₂ (γ₂ t)) := by
    intro i
    have hadj := w.val.adj_getVert_succ i.isLt
    obtain ⟨r, s, hks, hp_eq, hq_eq, _, hp1, hq1, hp2, hq2⟩ := (hadj_iff _ _).mp hadj
    have hcont_r : ContinuousOn f₁ (Icc (u r.castSucc) (u r.succ)) :=
      hcont₁.mono (Icc_subset_Icc (hu_mem r.castSucc).1 (hu_mem r.succ).2)
    have hcont_s : ContinuousOn f₂ (Icc (v s.castSucc) (v s.succ)) :=
      hcont₂.mono (Icc_subset_Icc (hv_mem s.castSucc).1 (hv_mem s.succ).2)
    have hf₁_end : (f₁ (u r.castSucc) = z (k₁ r).castSucc ∧ f₁ (u r.succ) = z (k₁ r).succ) ∨
        (f₁ (u r.castSucc) = z (k₁ r).succ ∧ f₁ (u r.succ) = z (k₁ r).castSucc) := hk₁_spec r
    have hf₂_end : (f₂ (v s.castSucc) = z (k₁ r).castSucc ∧ f₂ (v s.succ) = z (k₁ r).succ) ∨
        (f₂ (v s.castSucc) = z (k₁ r).succ ∧ f₂ (v s.succ) = z (k₁ r).castSucc) :=
      hks ▸ hk₂_spec s
    have hpair1 : ((p_vert i).1 = r.castSucc ∧ (p_vert (i + 1)).1 = r.succ) ∨
        ((p_vert i).1 = r.succ ∧ (p_vert (i + 1)).1 = r.castSucc) := by
      have hne1 : (p_vert i).1 ≠ (p_vert (i + 1)).1 := by
        intro heq
        have hne_p : p_vert i ≠ p_vert (i + 1) := hadj.ne
        have hne_f2 : f₂ (v (p_vert i).2) ≠ f₂ (v (p_vert (i + 1)).2) := by
          have h2 := hk₂_spec s
          have hne_z : z (k₂ s).castSucc ≠ z (k₂ s).succ :=
            (z.strictMono (Fin.castSucc_lt_succ (i := k₂ s))).ne
          have h2ne : (p_vert i).2 ≠ (p_vert (i + 1)).2 :=
            fun h2eq ↦ hne_p (Prod.ext heq h2eq)
          rcases hp2 with h2p | h2p <;> rcases hq2 with h2q | h2q
          · exact absurd (h2p.trans h2q.symm) h2ne
          · rw [h2p, h2q]; rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
              [exact hne_z; exact hne_z.symm]
          · rw [h2p, h2q]; rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
              [exact hne_z.symm; exact hne_z]
          · exact absurd (h2p.trans h2q.symm) h2ne
        exact hne_f2 (hp_eq.symm.trans (congrArg (fun x ↦ f₁ (u x)) heq ▸ hq_eq))
      rcases hp1 with hp1 | hp1 <;> rcases hq1 with hq1 | hq1
      · exact absurd (hp1.trans hq1.symm) hne1
      · exact Or.inl ⟨hp1, hq1⟩
      · exact Or.inr ⟨hp1, hq1⟩
      · exact absurd (hp1.trans hq1.symm) hne1
    have hx_end : (u (p_vert i).1 = u r.castSucc ∧ u (p_vert (i + 1)).1 = u r.succ) ∨
        (u (p_vert i).1 = u r.succ ∧ u (p_vert (i + 1)).1 = u r.castSucc) := by
      rcases hpair1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg u h1, congrArg u h2⟩
      · exact Or.inr ⟨congrArg u h1, congrArg u h2⟩
    have hpair2 : ((p_vert i).2 = s.castSucc ∧ (p_vert (i + 1)).2 = s.succ) ∨
        ((p_vert i).2 = s.succ ∧ (p_vert (i + 1)).2 = s.castSucc) := by
      have hne2 : (p_vert i).2 ≠ (p_vert (i + 1)).2 := by
        intro heq
        have hne_p : p_vert i ≠ p_vert (i + 1) := hadj.ne
        have hne_f1 : f₁ (u (p_vert i).1) ≠ f₁ (u (p_vert (i + 1)).1) := by
          have h1 := hk₁_spec r
          have hne_z : z (k₁ r).castSucc ≠ z (k₁ r).succ :=
            (z.strictMono (Fin.castSucc_lt_succ (i := k₁ r))).ne
          have h1ne : (p_vert i).1 ≠ (p_vert (i + 1)).1 :=
            fun h1eq ↦ hne_p (Prod.ext h1eq heq)
          rcases hp1 with h1p | h1p <;> rcases hq1 with h1q | h1q
          · exact absurd (h1p.trans h1q.symm) h1ne
          · rw [h1p, h1q]; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
              [exact hne_z; exact hne_z.symm]
          · rw [h1p, h1q]; rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb]] <;>
              [exact hne_z.symm; exact hne_z]
          · exact absurd (h1p.trans h1q.symm) h1ne
        exact hne_f1 (hp_eq.trans (congrArg (fun y ↦ f₂ (v y)) heq ▸ hq_eq.symm))
      rcases hp2 with hp2 | hp2 <;> rcases hq2 with hq2 | hq2
      · exact absurd (hp2.trans hq2.symm) hne2
      · exact Or.inl ⟨hp2, hq2⟩
      · exact Or.inr ⟨hp2, hq2⟩
      · exact absurd (hp2.trans hq2.symm) hne2
    have hy_end : (v (p_vert i).2 = v s.castSucc ∧ v (p_vert (i + 1)).2 = v s.succ) ∨
        (v (p_vert i).2 = v s.succ ∧ v (p_vert (i + 1)).2 = v s.castSucc) := by
      rcases hpair2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨congrArg v h1, congrArg v h2⟩
      · exact Or.inr ⟨congrArg v h1, congrArg v h2⟩
    obtain ⟨γ₁, γ₂, hc₁, hc₂, hγ₁0, hγ₁1, hγ₂0, hγ₂1, hγ_icc, hγ_ioo, hγ_eq⟩ :=
      exists_continuous_reparam_Icc (u.strictMono (Fin.castSucc_lt_succ))
        (v.strictMono (Fin.castSucc_lt_succ))
        (z.strictMono (Fin.castSucc_lt_succ (i := k₁ r)))
        hcont_r hcont_s (hu_piece r) (hv_piece s) hf₁_end hf₂_end hx_end hy_end hp_eq hq_eq
    refine ⟨γ₁, γ₂, hc₁, hc₂, hγ₁0, hγ₁1, hγ₂0, hγ₂1, ?_, ?_, hγ_eq⟩
    · intro t ht
      obtain ⟨ht1, ht2⟩ := hγ_icc t ht
      exact ⟨⟨(hu_mem r.castSucc).1.trans ht1.1, ht1.2.trans (hu_mem r.succ).2⟩,
        ⟨(hv_mem s.castSucc).1.trans ht2.1, ht2.2.trans (hv_mem s.succ).2⟩⟩
    · intro t ht
      obtain ⟨ht1, ht2⟩ := hγ_ioo t ht
      exact ⟨⟨lt_of_le_of_lt (hu_mem r.castSucc).1 ht1.1,
          lt_of_lt_of_le ht1.2 (hu_mem r.succ).2⟩,
        ⟨lt_of_le_of_lt (hv_mem s.castSucc).1 ht2.1,
          lt_of_lt_of_le ht2.2 (hv_mem s.succ).2⟩⟩
  let γ₁_seg : Fin m → ℝ → ℝ := fun i ↦ Classical.choose (hstep i)
  let γ₂_seg : Fin m → ℝ → ℝ := fun i ↦ Classical.choose (Classical.choose_spec (hstep i))
  have hseg_spec : ∀ i : Fin m,
      ContinuousOn (γ₁_seg i) (Icc 0 1) ∧ ContinuousOn (γ₂_seg i) (Icc 0 1) ∧
      γ₁_seg i 0 = u (p_vert i).1 ∧ γ₁_seg i 1 = u (p_vert (i + 1)).1 ∧
      γ₂_seg i 0 = v (p_vert i).2 ∧ γ₂_seg i 1 = v (p_vert (i + 1)).2 ∧
      (∀ t ∈ Icc 0 1, γ₁_seg i t ∈ Icc a₁ b₁ ∧ γ₂_seg i t ∈ Icc a₂ b₂) ∧
      (∀ t ∈ Ioo 0 1, γ₁_seg i t ∈ Ioo a₁ b₁ ∧ γ₂_seg i t ∈ Ioo a₂ b₂) ∧
      (∀ t ∈ Icc 0 1, f₁ (γ₁_seg i t) = f₂ (γ₂_seg i t)) :=
    fun i ↦ Classical.choose_spec (Classical.choose_spec (hstep i))
  obtain ⟨Γ₁, Γ₂, hΓ₁_cont, hΓ₂_cont, hΓ₁0, hΓ₂0, hΓ₁1, hΓ₂1, hΓ_mem, hΓ_eq⟩ :=
    concat_continuousOn_paths hw_len γ₁_seg γ₂_seg
      (fun i ↦ (hseg_spec i).1) (fun i ↦ (hseg_spec i).2.1)
      (fun i ↦ by
        have h1 := (hseg_spec ⟨i, by omega⟩).2.2.2.1
        have h2 := (hseg_spec ⟨i + 1, by omega⟩).2.2.1
        exact h1.trans h2.symm)
      (fun i ↦ by
        have h1 := (hseg_spec ⟨i, by omega⟩).2.2.2.2.2.1
        have h2 := (hseg_spec ⟨i + 1, by omega⟩).2.2.2.2.1
        exact h1.trans h2.symm)
      (fun i ↦ (hseg_spec i).2.2.2.2.2.2.2.2)
  refine ⟨Γ₁, Γ₂, hΓ₁_cont, hΓ₂_cont, ?_, ?_, ?_, ?_, ?_, hΓ_eq⟩
  · exact hΓ₁0.trans ((hseg_spec ⟨0, hw_len⟩).2.2.1.trans (by rw [hp_start]; exact hu0))
  · exact hΓ₂0.trans ((hseg_spec ⟨0, hw_len⟩).2.2.2.2.1.trans (by rw [hp_start]; exact hv0))
  · have hlast := (hseg_spec ⟨m - 1, Nat.sub_lt hw_len zero_lt_one⟩).2.2.2.1
    have hidx : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hw_len
    rw [hΓ₁1, hlast, hidx, hp_end]; exact huM
  · have hlast := (hseg_spec ⟨m - 1, Nat.sub_lt hw_len zero_lt_one⟩).2.2.2.2.2.1
    have hidx : (m - 1 : ℕ) + 1 = m := Nat.sub_add_cancel hw_len
    rw [hΓ₂1, hlast, hidx, hp_end]; exact hvN
  · intro s hs
    obtain ⟨i, t, ht, ⟨ht0, ht1⟩, h1, h2⟩ := hΓ_mem s hs
    rw [h1, h2]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt0
    · have hi_pos : 0 < (i : ℕ) := ht0 rfl
      have hgt0 := hp_int_gt_0 i hi_pos i.isLt.le
      have hi_lt : (i : ℕ) < m := i.isLt
      have hltN := hp_int_lt_N i hi_lt
      have hu_eq : γ₁_seg i 0 = u (p_vert i).1 := (hseg_spec i).2.2.1
      have hv_eq : γ₂_seg i 0 = v (p_vert i).2 := (hseg_spec i).2.2.2.2.1
      have hu_m := hu_mem (p_vert i).1
      have hv_m := hv_mem (p_vert i).2
      have ha₁_lt : a₁ < u (p_vert i).1 := lt_of_le_of_ne hu_m.1 fun h ↦
        hgt0.1 (u.strictMono.injective (hu0.symm ▸ h.symm))
      have ha₂_lt : a₂ < v (p_vert i).2 := lt_of_le_of_ne hv_m.1 fun h ↦
        hgt0.2 (v.strictMono.injective (hv0.symm ▸ h.symm))
      have hb₂_lt : v (p_vert i).2 < b₂ := lt_of_le_of_ne hv_m.2 fun h ↦
        hltN (v.strictMono.injective (hvN.symm ▸ h))
      refine ⟨⟨hu_eq ▸ ha₁_lt, hu_eq ▸ hu_m.2⟩, ⟨hv_eq ▸ ha₂_lt, hv_eq ▸ hb₂_lt⟩, fun htop1 ↦ ?_⟩
      have hadj := w.val.adj_getVert_succ hi_lt
      obtain ⟨_, _, _, hp_match, -⟩ := (hadj_iff _ _).mp hadj
      refine ⟨v (p_vert i).2, ⟨hv_m.1, hb₂_lt⟩, ?_⟩
      rw [← hp_match, ← hu_eq, htop1]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
      · have hi_lt1 : (i : ℕ) + 1 < m := ht1 rfl
        have hgt0 := hp_int_gt_0 ((i : ℕ) + 1) (Nat.succ_pos _) hi_lt1.le
        have hltN := hp_int_lt_N ((i : ℕ) + 1) hi_lt1
        have hu_eq : γ₁_seg i 1 = u (p_vert ((i : ℕ) + 1)).1 := (hseg_spec i).2.2.2.1
        have hv_eq : γ₂_seg i 1 = v (p_vert ((i : ℕ) + 1)).2 := (hseg_spec i).2.2.2.2.2.1
        have hu_m := hu_mem (p_vert ((i : ℕ) + 1)).1
        have hv_m := hv_mem (p_vert ((i : ℕ) + 1)).2
        have ha₁_lt : a₁ < u (p_vert ((i : ℕ) + 1)).1 := lt_of_le_of_ne hu_m.1 fun h ↦
          hgt0.1 (u.strictMono.injective (hu0.symm ▸ h.symm))
        have ha₂_lt : a₂ < v (p_vert ((i : ℕ) + 1)).2 := lt_of_le_of_ne hv_m.1 fun h ↦
          hgt0.2 (v.strictMono.injective (hv0.symm ▸ h.symm))
        have hb₂_lt : v (p_vert ((i : ℕ) + 1)).2 < b₂ := lt_of_le_of_ne hv_m.2 fun h ↦
          hltN (v.strictMono.injective (hvN.symm ▸ h))
        refine ⟨⟨hu_eq ▸ ha₁_lt, hu_eq ▸ hu_m.2⟩, ⟨hv_eq ▸ ha₂_lt, hv_eq ▸ hb₂_lt⟩, fun htop1 ↦ ?_⟩
        have hadj := w.val.adj_getVert_succ hi_lt1
        obtain ⟨_, _, _, hp_match, -⟩ := (hadj_iff _ _).mp hadj
        refine ⟨v (p_vert ((i : ℕ) + 1)).2, ⟨hv_m.1, hb₂_lt⟩, ?_⟩
        rw [← hp_match, ← hu_eq, htop1]
      · obtain ⟨h1_ioo, h2_ioo⟩ := (hseg_spec i).2.2.2.2.2.2.2.1 t ⟨ht_gt0, ht_lt1⟩
        exact ⟨⟨h1_ioo.1, h1_ioo.2.le⟩, h2_ioo, fun htop1 ↦ absurd htop1 h1_ioo.2.ne⟩

/-- **Whittaker's Two-Climber Mountain Climbing Theorem**: if `f₁` and `f₂` are piecewise strictly
monotone on `[a₁, b₁]` and `[a₂, b₂]`, share the same base and summit altitudes `f₁ a₁ = f₂ a₂` and
`f₁ b₁ = f₂ b₂`, remain strictly above the base altitude on `(a₁, b₁]` and `(a₂, b₂]` (and at most
the summit altitude), and `f₁` stays strictly below the summit altitude on `[a₁, b₁)`, then there
exist continuous paths `γ₁, γ₂ : [0, 1] → ℝ` climbing from `(a₁, a₂)` to `(b₁, b₂)` at equal
altitude `f₁ (γ₁ s) = f₂ (γ₂ s)` for all `s ∈ [0, 1]`, with `γ₁ s ∈ (a₁, b₁]` and `γ₂ s ∈ (a₂, b₂)`
for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_two {f₁ f₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf₁ : IsPiecewiseStrictMonoOn f₁ a₁ b₁) (hf₂ : IsPiecewiseStrictMonoOn f₂ a₂ b₂)
    (hbase : f₁ a₁ = f₂ a₂) (htop : f₁ b₁ = f₂ b₂)
    (hpos₁ : ∀ x ∈ Ioc a₁ b₁, f₁ a₁ < f₁ x ∧ f₁ x ≤ f₁ b₁)
    (hpos₂ : ∀ y ∈ Ioc a₂ b₂, f₂ a₂ < f₂ y ∧ f₂ y ≤ f₂ b₂)
    (hlt₁ : ∀ x ∈ Ico a₁ b₁, f₁ x < f₁ b₁) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a₁ ∧ γ₂ 0 = a₂ ∧ γ₁ 1 = b₁ ∧ γ₂ 1 = b₂ ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc a₁ b₁ ∧ γ₂ s ∈ Ioo a₂ b₂) ∧
      (∀ s ∈ Icc 0 1, f₁ (γ₁ s) = f₂ (γ₂ s)) := by
  obtain ⟨γ₁, γ₂, hc₁, hc₂, h0₁, h0₂, h1₁, h1₂, hmem, heq⟩ :=
    exists_mountain_climbing_two_aux hf₁ hf₂ hbase htop hpos₁ hpos₂ hlt₁
  exact ⟨γ₁, γ₂, hc₁, hc₂, h0₁, h0₂, h1₁, h1₂, fun s hs ↦ ⟨(hmem s hs).1, (hmem s hs).2.1⟩, heq⟩

/-- **Strict-Interior Two-Climber Mountain Climbing Theorem**: if, in addition to the hypotheses
of `exists_mountain_climbing_two`, `f₂` also stays strictly below the summit altitude on `[a₂, b₂)`,
then the climbing paths `γ₁, γ₂` stay strictly inside the open intervals `(a₁, b₁)` and `(a₂, b₂)`
for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_two_strict {f₁ f₂ : ℝ → ℝ} {a₁ b₁ a₂ b₂ : ℝ}
    (hf₁ : IsPiecewiseStrictMonoOn f₁ a₁ b₁) (hf₂ : IsPiecewiseStrictMonoOn f₂ a₂ b₂)
    (hbase : f₁ a₁ = f₂ a₂) (htop : f₁ b₁ = f₂ b₂)
    (hpos₁ : ∀ x ∈ Ioc a₁ b₁, f₁ a₁ < f₁ x ∧ f₁ x ≤ f₁ b₁)
    (hpos₂ : ∀ y ∈ Ioc a₂ b₂, f₂ a₂ < f₂ y ∧ f₂ y ≤ f₂ b₂)
    (hlt₁ : ∀ x ∈ Ico a₁ b₁, f₁ x < f₁ b₁) (hlt₂ : ∀ y ∈ Ico a₂ b₂, f₂ y < f₂ b₂) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a₁ ∧ γ₂ 0 = a₂ ∧ γ₁ 1 = b₁ ∧ γ₂ 1 = b₂ ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo a₁ b₁ ∧ γ₂ s ∈ Ioo a₂ b₂) ∧
      (∀ s ∈ Icc 0 1, f₁ (γ₁ s) = f₂ (γ₂ s)) := by
  obtain ⟨γ₁, γ₂, hc₁, hc₂, h0₁, h0₂, h1₁, h1₂, hmem, heq⟩ :=
    exists_mountain_climbing_two_aux hf₁ hf₂ hbase htop hpos₁ hpos₂ hlt₁
  refine ⟨γ₁, γ₂, hc₁, hc₂, h0₁, h0₂, h1₁, h1₂, fun s hs ↦ ?_, heq⟩
  obtain ⟨h1, h2, hreach⟩ := hmem s hs
  refine ⟨⟨h1.1, lt_of_le_of_ne h1.2 fun heqb ↦ ?_⟩, h2⟩
  obtain ⟨y, hy, hfy⟩ := hreach heqb
  have := hlt₂ y hy
  linarith

/-! ### 3. Single-Peak and Real-Analytic Mountain Climbing Theorems -/

/-- **Whittaker's Single-Peak Mountain Climbing Theorem**: if `f` is piecewise strictly monotone on
`[a, b]`, `x_M ∈ (a, b)` is a summit with `f a = f b`, `f a < f x ≤ f x_M` for all `x ∈ (a, b)`,
and `f x < f x_M` on `[a, x_M)`, then two climbers starting at `a` and `b` can simultaneously reach
`x_M` via continuous paths `γ₁, γ₂ : [0, 1] → ℝ` with `f (γ₁ s) = f (γ₂ s)` for all `s ∈ [0, 1]`,
satisfying `γ₁ s ∈ (a, x_M]` and `γ₂ s ∈ (x_M, b)` for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_peak {f : ℝ → ℝ} {a b xM : ℝ}
    (hf : IsPiecewiseStrictMonoOn f a b) (hxM : xM ∈ Ioo a b) (hab : f a = f b)
    (hpos : ∀ x ∈ Ioo a b, f a < f x ∧ f x ≤ f xM)
    (hleft : ∀ x ∈ Ico a xM, f x < f xM) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a ∧ γ₂ 0 = b ∧ γ₁ 1 = xM ∧ γ₂ 1 = xM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc a xM ∧ γ₂ s ∈ Ioo xM b) ∧
      (∀ s ∈ Icc 0 1, f (γ₁ s) = f (γ₂ s)) := by
  have hf₁ : IsPiecewiseStrictMonoOn f a xM := hf.mono_Icc le_rfl hxM.1 hxM.2.le
  have hf₂_raw : IsPiecewiseStrictMonoOn f xM b := hf.mono_Icc hxM.1.le hxM.2 le_rfl
  let g₂ : ℝ → ℝ := fun y ↦ f (xM + b - y)
  have hf₂ : IsPiecewiseStrictMonoOn g₂ xM b := hf₂_raw.comp_add_sub
  have hbase : f a = g₂ xM := by simp [g₂, hab]
  have htop : f xM = g₂ b := by simp [g₂]
  have hpos₁ : ∀ x ∈ Ioc a xM, f a < f x ∧ f x ≤ f xM := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with hxm | hlt
    · rw [hxm]; exact ⟨(hpos xM hxM).1, le_rfl⟩
    · exact hpos x ⟨hx.1, hlt.trans hxM.2⟩
  have hpos₂ : ∀ y ∈ Ioc xM b, g₂ xM < g₂ y ∧ g₂ y ≤ g₂ b := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simp only [g₂, add_sub_cancel_right]
      exact ⟨by linarith [(hpos xM hxM).1, hab], le_rfl⟩
    · have hmem : xM + b - y ∈ Ioo a b := ⟨by linarith [hxM.1, hlt], by linarith [hy.1]⟩
      simpa [g₂, hab] using hpos (xM + b - y) hmem
  obtain ⟨γ₁, η, hc₁, hcη, hγ0, hη0, hγ1, hη1, hmem, heq⟩ :=
    exists_mountain_climbing_two hf₁ hf₂ hbase htop hpos₁ hpos₂ hleft
  refine ⟨γ₁, fun s ↦ xM + b - η s, hc₁, (continuousOn_const.sub hcη), hγ0, ?_, hγ1, ?_, ?_, ?_⟩
  · simp [hη0]
  · simp [hη1]
  · intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    exact ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
  · intro s hs
    simpa [g₂] using heq s hs

/-- **Strict-Interior Single-Peak Mountain Climbing Theorem**: if in addition `f x < f x_M` for all
`x ∈ (x_M, b]`, then the climbing paths `γ₁, γ₂` satisfy `γ₁ s ∈ (a, x_M)` and `γ₂ s ∈ (x_M, b)`
for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_peak_strict {f : ℝ → ℝ} {a b xM : ℝ}
    (hf : IsPiecewiseStrictMonoOn f a b) (hxM : xM ∈ Ioo a b) (hab : f a = f b)
    (hpos : ∀ x ∈ Ioo a b, f a < f x ∧ f x ≤ f xM)
    (hleft : ∀ x ∈ Ico a xM, f x < f xM) (hright : ∀ x ∈ Ioc xM b, f x < f xM) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a ∧ γ₂ 0 = b ∧ γ₁ 1 = xM ∧ γ₂ 1 = xM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo a xM ∧ γ₂ s ∈ Ioo xM b) ∧
      (∀ s ∈ Icc 0 1, f (γ₁ s) = f (γ₂ s)) := by
  have hf₁ : IsPiecewiseStrictMonoOn f a xM := hf.mono_Icc le_rfl hxM.1 hxM.2.le
  have hf₂_raw : IsPiecewiseStrictMonoOn f xM b := hf.mono_Icc hxM.1.le hxM.2 le_rfl
  let g₂ : ℝ → ℝ := fun y ↦ f (xM + b - y)
  have hf₂ : IsPiecewiseStrictMonoOn g₂ xM b := hf₂_raw.comp_add_sub
  have hbase : f a = g₂ xM := by simp [g₂, hab]
  have htop : f xM = g₂ b := by simp [g₂]
  have hpos₁ : ∀ x ∈ Ioc a xM, f a < f x ∧ f x ≤ f xM := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with hxm | hlt
    · rw [hxm]; exact ⟨(hpos xM hxM).1, le_rfl⟩
    · exact hpos x ⟨hx.1, hlt.trans hxM.2⟩
  have hpos₂ : ∀ y ∈ Ioc xM b, g₂ xM < g₂ y ∧ g₂ y ≤ g₂ b := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simp only [g₂, add_sub_cancel_right]
      exact ⟨by linarith [(hpos xM hxM).1, hab], le_rfl⟩
    · have hmem : xM + b - y ∈ Ioo a b := ⟨by linarith [hxM.1, hlt], by linarith [hy.1]⟩
      simpa [g₂, hab] using hpos (xM + b - y) hmem
  have hlt₂ : ∀ y ∈ Ico xM b, g₂ y < g₂ b := by
    intro y hy
    have hmem : xM + b - y ∈ Ioc xM b := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa [g₂] using hright (xM + b - y) hmem
  obtain ⟨γ₁, η, hc₁, hcη, hγ0, hη0, hγ1, hη1, hmem, heq⟩ :=
    exists_mountain_climbing_two_strict hf₁ hf₂ hbase htop hpos₁ hpos₂ hleft hlt₂
  refine ⟨γ₁, fun s ↦ xM + b - η s, hc₁, (continuousOn_const.sub hcη), hγ0, ?_, hγ1, ?_, ?_, ?_⟩
  · simp [hη0]
  · simp [hη1]
  · intro s hs
    obtain ⟨h1, h2⟩ := hmem s hs
    exact ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩⟩
  · intro s hs
    simpa [g₂] using heq s hs

/-- **Real-Analytic Mountain Climbing Theorem**: any nonconstant real-analytic mountain profile `f`
on a preconnected neighborhood `U ⊇ [a, b]` with summit `x_M ∈ (a, b)` (`f a = f b`,
`f a < f x ≤ f x_M` on `(a, b)`, and `f x < f x_M` on `[a, x_M)`) admits continuous equal-altitude
climbing paths meeting at `x_M`. -/
theorem exists_mountain_climbing_peak_of_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ} {a b xM : ℝ}
    (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) (hsub : Icc a b ⊆ U)
    (hxM : xM ∈ Ioo a b) (hab : f a = f b)
    (hpos : ∀ x ∈ Ioo a b, f a < f x ∧ f x ≤ f xM)
    (hleft : ∀ x ∈ Ico a xM, f x < f xM) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a ∧ γ₂ 0 = b ∧ γ₁ 1 = xM ∧ γ₂ 1 = xM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioc a xM ∧ γ₂ s ∈ Ioo xM b) ∧
      (∀ s ∈ Icc 0 1, f (γ₁ s) = f (γ₂ s)) := by
  have hnc : ¬ ∃ c, EqOn f (fun _ : ℝ ↦ c) U := by
    rintro ⟨c, hc⟩
    have h1 := hc (hsub ⟨hxM.1.le, hxM.2.le⟩)
    have h2 := hc (hsub (left_mem_Icc.mpr (hxM.1.trans hxM.2).le))
    linarith [(hpos xM hxM).1]
  exact exists_mountain_climbing_peak
    (isPiecewiseStrictMonoOn_of_analyticOnNhd hf hU hsub (hxM.1.trans hxM.2) hnc)
    hxM hab hpos hleft

/-- **Strict-Interior Real-Analytic Mountain Climbing Theorem**: if in addition `f x < f x_M` for
all `x ∈ (x_M, b]`, the analytic mountain climbing paths stay strictly inside `(a, x_M)` and
`(x_M, b)` for all `s ∈ (0, 1)`. -/
theorem exists_mountain_climbing_peak_strict_of_analyticOnNhd {f : ℝ → ℝ} {U : Set ℝ}
    {a b xM : ℝ} (hf : AnalyticOnNhd ℝ f U) (hU : IsPreconnected U) (hsub : Icc a b ⊆ U)
    (hxM : xM ∈ Ioo a b) (hab : f a = f b)
    (hpos : ∀ x ∈ Ioo a b, f a < f x ∧ f x ≤ f xM)
    (hleft : ∀ x ∈ Ico a xM, f x < f xM) (hright : ∀ x ∈ Ioc xM b, f x < f xM) :
    ∃ γ₁ γ₂ : ℝ → ℝ, ContinuousOn γ₁ (Icc 0 1) ∧ ContinuousOn γ₂ (Icc 0 1) ∧
      γ₁ 0 = a ∧ γ₂ 0 = b ∧ γ₁ 1 = xM ∧ γ₂ 1 = xM ∧
      (∀ s ∈ Ioo 0 1, γ₁ s ∈ Ioo a xM ∧ γ₂ s ∈ Ioo xM b) ∧
      (∀ s ∈ Icc 0 1, f (γ₁ s) = f (γ₂ s)) := by
  have hnc : ¬ ∃ c, EqOn f (fun _ : ℝ ↦ c) U := by
    rintro ⟨c, hc⟩
    have h1 := hc (hsub ⟨hxM.1.le, hxM.2.le⟩)
    have h2 := hc (hsub (left_mem_Icc.mpr (hxM.1.trans hxM.2).le))
    linarith [(hpos xM hxM).1]
  exact exists_mountain_climbing_peak_strict
    (isPiecewiseStrictMonoOn_of_analyticOnNhd hf hU hsub (hxM.1.trans hxM.2) hnc)
    hxM hab hpos hleft hright

end MountainClimbing
