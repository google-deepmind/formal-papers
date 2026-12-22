module

public import PaperLib.Combinatorics.HypergraphRegularity.RestrictedBuffer

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Komlós–Sárközy–Szemerédi Blow-Up Lemma with Target Restrictions

This module completes the pure-proof under standard Lean axioms of the Komlós–Sárközy–Szemerédi
Blow-Up Lemma with target
restrictions (`κ`-balanced formulation):

1. **Buffer Hall matching and gluing (`BlowUpCfg.exists_restricted_copy_of_cfg`)**: given a halted
   state `σ` satisfying `EmbedInv`, `PostSInv`, `¬ badEvent x`, and `¬ bufDegFailEvent K`, verifies
   Hall's condition on `(B0 ∩ W_i \ σ.dom, freeCluster σ i)` across the small, medium, and large
   subset regimes, extracts an injective buffer assignment per cluster via Hall's Marriage Theorem,
   and glues it with `σ.val` into a restricted copy `φ : H.Copy G`.
2. **Asymptotic exact-fiber theorem (`blow_up_exact_asymptotic`)**: constructs explicit quantitative
   parameters `(ε₀, α₀, n₀)` for `1 ≤ r`, `1 ≤ Δ`, `0 < δ ≤ 1`, `0 < γ ≤ 1`, `1 ≤ κ`, builds a
   distance-4 separated buffer set via `exists_buffer_family`, invokes `expVal_badEvent_lt_half`,
   `expVal_bufDegFail_lt_half`, and `exists_good_halted_state`, and finishes via
   `exists_restricted_copy_of_cfg`.
3. **Full restricted Blow-Up Lemma (`blow_up_lemma_restricted_proved`)**: handles all edge cases
   (`r = 0`, `Δ = 0`, `1 < δ`, `1 < γ`), discharges small clusters via
   `IsSuperRegular.isCompleteBetween_of_card_le` and `exists_copy_restricted_of_complete_hall`,
   and reduces large clusters to exact fibers via `reduce_to_exact_fibers`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Buffer Hall Matching and Gluing -/

namespace BlowUpCfg

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {r : ℕ} {R : SimpleGraph (Fin r)} {G : SimpleGraph α} [DecidableRel G.Adj]
variable {H : SimpleGraph β} [DecidableRel H.Adj]
variable (cfg : BlowUpCfg R G H)

/-- Hall matching on the unembedded buffer vertices of a good halted state, glued with `σ.val` to
produce a full cluster-respecting copy `φ : H.Copy G` satisfying `∀ u ∈ S, φ u ∈ T u`. -/
theorem exists_restricted_copy_of_cfg {x K : ℕ} {θ₂ : ℝ} {σ : EmbedState α β}
    (hinv : cfg.EmbedInv σ) (hpost : cfg.PostSInv σ) (hhalt : cfg.isHalted σ)
    (hnotbad : ¬ cfg.badEvent x σ) (hnotbuf : ¬ cfg.bufDegFailEvent K σ)
    (hq_eq : cfg.q = r * (cfg.Δ + 1) ^ 2 * x)
    (hB0_ge : ∀ i : Fin r, (cfg.β₀ / 2) * (#(cfg.V i) : ℝ) ≤
      (#(cfg.B0.filter fun u ↦ cfg.c u = i) : ℝ))
    (hδ₂_le : cfg.δ₂ ≤ cfg.β₀ / 4)
    (hδ₁_lt : cfg.δ₁ < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.β₀ / 4))
    (hε₀_le_abort : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.β₀ / 4))
    (hx_le_δ₁ : ∀ i : Fin r, (x : ℝ) ≤ cfg.δ₁ * (#(cfg.V i) : ℝ))
    (hθ₂0 : 0 < θ₂)
    (hε₀_le_med : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (θ₂ * (cfg.β₀ / 2)))
    (hdeg_large : ∀ i : Fin r,
      θ₂ * (#(cfg.B0.filter fun u ↦ cfg.c u = i) : ℝ) ≤
        ((#(cfg.B0.filter fun u ↦ cfg.c u = i) / K : ℕ) : ℝ) - (cfg.q : ℝ)) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ cfg.V (cfg.c u)) ∧ ∀ u ∈ cfg.S, φ u ∈ cfg.T u := by
  have hQlt : #σ.enteredQ < cfg.q :=
    cfg.not_aborted_of_not_badEvent hinv hpost hnotbad hq_eq hB0_ge hδ₂_le hδ₁_lt hε₀_le_abort
  have hhalt_ok : (univ \ cfg.B0) ⊆ σ.dom ∧ σ.enteredQ ⊆ σ.dom := by
    rcases hhalt with habort | hok
    · omega
    · exact hok
  have hnotdom_B0 : ∀ {u : β}, u ∉ σ.dom → u ∈ cfg.B0 := by
    intro u hu
    by_contra huB
    exact hu (hhalt_ok.1 (mem_sdiff.2 ⟨mem_univ u, huB⟩))
  let B0i : Fin r → Finset β := fun i ↦ cfg.B0.filter fun u ↦ cfg.c u = i
  let Bi : Fin r → Finset β := fun i ↦ B0i i \ σ.dom
  have hUi_card : ∀ i : Fin r, #(cfg.freeCluster σ i) = #(Bi i) := by
    intro i
    rw [cfg.card_freeCluster_eq_card_unembedded hinv i]
    congr 1
    ext u
    simp only [Bi, B0i, mem_sdiff, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨hcu, hudom⟩ ↦ ⟨⟨hnotdom_B0 hudom, hcu⟩, hudom⟩,
      fun ⟨⟨_, hcu⟩, hudom⟩ ↦ ⟨hcu, hudom⟩⟩
  have hmatch : ∀ i : Fin r, ∃ g : {b : β // b ∈ Bi i} → α,
      Function.Injective g ∧ ∀ b : {b : β // b ∈ Bi i}, g b ∈ cfg.availCand σ b.val := by
    intro i
    refine (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun b : {b : β // b ∈ Bi i} ↦ cfg.availCand σ b.val)).1 ?_
    intro X
    let X0 : Finset β := X.image Subtype.val
    have hX0_card : #X0 = #X := card_image_of_injective _ Subtype.val_injective
    have hX0_sub : X0 ⊆ Bi i := by
      intro b hb
      rcases mem_image.1 hb with ⟨⟨b', hb'⟩, _, rfl⟩
      exact hb'
    have hbi_eq : X.biUnion (fun b ↦ cfg.availCand σ b.val) =
        X0.biUnion fun b ↦ cfg.availCand σ b := by
      ext a
      simp only [mem_biUnion, X0, mem_image]
      constructor
      · rintro ⟨⟨b, hb⟩, hmem, ha⟩
        exact ⟨b, ⟨⟨b, hb⟩, hmem, rfl⟩, ha⟩
      · rintro ⟨b, ⟨⟨b', hb'⟩, hmem, rfl⟩, ha⟩
        exact ⟨⟨b', hb'⟩, hmem, ha⟩
    rw [← hX0_card, hbi_eq]
    set NX := X0.biUnion fun b ↦ cfg.availCand σ b
    have hNX_sub : NX ⊆ cfg.freeCluster σ i := by
      intro a ha
      rcases mem_biUnion.1 ha with ⟨b, hbX0, haavail⟩
      have hcb : cfg.c b = i := (mem_filter.1 (mem_sdiff.1 (hX0_sub hbX0)).1).2
      exact hcb ▸ (cfg.mem_availCand_iff.1 haavail).2
    rcases X0.eq_empty_or_nonempty with hemp | ⟨b₀, hb₀⟩
    · simp [hemp]
    · by_cases hsmall : #X0 < x
      · have hb₀_notdom : b₀ ∉ σ.dom := (mem_sdiff.1 (hX0_sub hb₀)).2
        have hb₀_notQ : b₀ ∉ σ.enteredQ := fun hQ ↦ hb₀_notdom (hhalt_ok.2 hQ)
        have hcb₀ : cfg.c b₀ = i := (mem_filter.1 (mem_sdiff.1 (hX0_sub hb₀)).1).2
        have havail_ge : cfg.δ₁ * (#(cfg.V i) : ℝ) ≤ (#(cfg.availCand σ b₀) : ℝ) := by
          simpa only [hcb₀] using hinv.notQ_avail b₀ hb₀_notdom hb₀_notQ
        have hsub_NX : cfg.availCand σ b₀ ⊆ NX := subset_biUnion_of_mem _ hb₀
        have hX0_R : (#X0 : ℝ) ≤ (#NX : ℝ) := by
          have hltR : (#X0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hsmall.le
          have hcard_R : (#(cfg.availCand σ b₀) : ℝ) ≤ (#NX : ℝ) :=
            Nat.cast_le.2 (card_le_card hsub_NX)
          linarith [hx_le_δ₁ i]
        exact_mod_cast hX0_R
      · push Not at hsmall
        by_cases hmed : (#X0 : ℝ) ≤ (#(Bi i) : ℝ) - θ₂ * (#(B0i i) : ℝ)
        · by_contra hltNX
          push Not at hltNX
          have hsdiff_add : #NX + #(cfg.freeCluster σ i \ NX) = #(Bi i) := by
            rw [← hUi_card i, add_comm, card_sdiff_of_subset hNX_sub]
            exact Nat.sub_add_cancel (card_le_card hNX_sub)
          have hsdiff_R : (#NX : ℝ) + (#(cfg.freeCluster σ i \ NX) : ℝ) = (#(Bi i) : ℝ) := by
            exact_mod_cast hsdiff_add
          have hltNX_R : (#NX : ℝ) < (#X0 : ℝ) := by exact_mod_cast hltNX
          have hF_ge_B : θ₂ * (#(B0i i) : ℝ) ≤ (#(cfg.freeCluster σ i \ NX) : ℝ) := by linarith
          have hF_ge : (θ₂ * (cfg.β₀ / 2)) * (#(cfg.V i) : ℝ) ≤
              (#(cfg.freeCluster σ i \ NX) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left (hB0_ge i) hθ₂0.le
            linarith
          exact cfg.medium_hall_of_not_badEvent hinv hnotbad hX0_sub hsmall
            (mul_pos hθ₂0 (half_pos cfg.hβ₀0)) hF_ge hε₀_le_med
        · push Not at hmed
          have hNX_eq : NX = cfg.freeCluster σ i := by
            refine Subset.antisymm hNX_sub ?_
            intro a ha
            have haV : a ∈ cfg.V i := (cfg.mem_freeCluster_iff.1 ha).1
            set A := (B0i i).filter fun b ↦ a ∈ cfg.cand σ b
            have hA_ge : #(B0i i) / K ≤ #A :=
              cfg.card_bufDeg_ge_of_not_bufDegFailEvent hnotbuf haV
            have hinter_ne : (A ∩ X0).Nonempty := by
              by_contra hempA
              rw [not_nonempty_iff_eq_empty] at hempA
              have hAsub : A \ σ.dom ⊆ Bi i := by
                intro b hb
                exact mem_sdiff.2 ⟨(mem_filter.1 (mem_sdiff.1 hb).1).1, (mem_sdiff.1 hb).2⟩
              have hdisj_AX : Disjoint (A \ σ.dom) X0 := by
                rw [Finset.disjoint_left]
                intro b hbA hbX
                have hmem : b ∈ A ∩ X0 := mem_inter.2 ⟨(mem_sdiff.1 hbA).1, hbX⟩
                rw [hempA] at hmem
                exact notMem_empty _ hmem
              have hunion_le : #(A \ σ.dom) + #X0 ≤ #(Bi i) := by
                rw [← card_union_of_disjoint hdisj_AX]
                exact card_le_card (union_subset hAsub hX0_sub)
              have hAdom_sub : A ∩ σ.dom ⊆ σ.dom ∩ cfg.B0 := by
                intro b hb
                have hbA : b ∈ A := (mem_inter.1 hb).1
                have hbdom : b ∈ σ.dom := (mem_inter.1 hb).2
                exact mem_inter.2 ⟨hbdom, (mem_filter.1 (mem_filter.1 hbA).1).1⟩
              have hAdom_le : #(A ∩ σ.dom) ≤ cfg.q :=
                (card_le_card hAdom_sub).trans hpost.dom_B0_le
              have hAsplit : #(A \ σ.dom) + #(A ∩ σ.dom) = #A := card_sdiff_add_card_inter A σ.dom
              have hA_R : ((#(B0i i) / K : ℕ) : ℝ) ≤ (#(A \ σ.dom) : ℝ) + (cfg.q : ℝ) := by
                have hnat : #(B0i i) / K ≤ #(A \ σ.dom) + cfg.q := by omega
                exact_mod_cast hnat
              have hunion_R : (#(A \ σ.dom) : ℝ) + (#X0 : ℝ) ≤ (#(Bi i) : ℝ) := by
                exact_mod_cast hunion_le
              linarith [hdeg_large i]
            rcases hinter_ne with ⟨b, hb⟩
            rcases mem_inter.1 hb with ⟨hbA, hbX0⟩
            have hcb : cfg.c b = i := (mem_filter.1 (mem_filter.1 hbA).1).2
            have ha_avail : a ∈ cfg.availCand σ b :=
              cfg.mem_availCand_iff.2 ⟨(mem_filter.1 hbA).2, hcb.symm ▸ ha⟩
            exact mem_biUnion.2 ⟨b, hbX0, ha_avail⟩
          rw [hNX_eq, hUi_card i]
          exact card_le_card hX0_sub
  choose g hginj hgavail using hmatch
  have hmemBi : ∀ {u : β}, u ∉ σ.dom → u ∈ Bi (cfg.c u) := fun hu ↦
    mem_sdiff.2 ⟨mem_filter.2 ⟨hnotdom_B0 hu, rfl⟩, hu⟩
  let φFun : β → α := fun u ↦
    if hu : u ∈ σ.dom then σ.val u else g (cfg.c u) ⟨u, hmemBi hu⟩
  have hφV : ∀ u : β, φFun u ∈ cfg.V (cfg.c u) := by
    intro u
    by_cases hu : u ∈ σ.dom
    · simp only [φFun, hu, ↓reduceDIte]
      exact cfg.initCand_subset u (hinv.mem_initCand u hu)
    · simp only [φFun, hu, ↓reduceDIte]
      exact cfg.availCand_subset_V σ u (hgavail (cfg.c u) ⟨u, hmemBi hu⟩)
  have hφ_inj : Function.Injective φFun := by
    intro u v huv
    by_cases hu : u ∈ σ.dom <;> by_cases hv : v ∈ σ.dom
    · simp only [φFun, hu, hv, ↓reduceDIte] at huv
      exact hinv.injOn hu hv huv
    · simp only [φFun, hu, hv, ↓reduceDIte] at huv
      have hvfree : g (cfg.c v) ⟨v, hmemBi hv⟩ ∈ cfg.freeCluster σ (cfg.c v) :=
        (cfg.mem_availCand_iff.1 (hgavail (cfg.c v) ⟨v, hmemBi hv⟩)).2
      exact absurd (huv ▸ mem_image_of_mem σ.val hu) (cfg.mem_freeCluster_iff.1 hvfree).2
    · simp only [φFun, hu, hv, ↓reduceDIte] at huv
      have hufree : g (cfg.c u) ⟨u, hmemBi hu⟩ ∈ cfg.freeCluster σ (cfg.c u) :=
        (cfg.mem_availCand_iff.1 (hgavail (cfg.c u) ⟨u, hmemBi hu⟩)).2
      exact absurd (huv.symm ▸ mem_image_of_mem σ.val hv) (cfg.mem_freeCluster_iff.1 hufree).2
    · have hcu : cfg.c u = cfg.c v := by
        by_contra hne
        exact Finset.disjoint_left.1 (cfg.hdisj (cfg.c u) (cfg.c v) hne)
          (hφV u) (huv ▸ hφV v)
      generalize hi : cfg.c u = i
      have hj : cfg.c v = i := hcu.symm.trans hi
      have huBi : u ∈ Bi i := mem_sdiff.2 ⟨mem_filter.2 ⟨hnotdom_B0 hu, hi⟩, hu⟩
      have hvBi : v ∈ Bi i := mem_sdiff.2 ⟨mem_filter.2 ⟨hnotdom_B0 hv, hj⟩, hv⟩
      have hgu : φFun u = g i ⟨u, huBi⟩ := by
        simp only [φFun, hu, ↓reduceDIte]
        cases hi; rfl
      have hgv : φFun v = g i ⟨v, hvBi⟩ := by
        simp only [φFun, hv, ↓reduceDIte]
        cases hj; rfl
      rw [hgu, hgv] at huv
      exact congrArg Subtype.val (hginj i huv)
  have hφ_adj : ∀ {u v : β}, H.Adj u v → G.Adj (φFun u) (φFun v) := by
    intro u v huv
    by_cases hu : u ∈ σ.dom <;> by_cases hv : v ∈ σ.dom
    · simp only [φFun, hu, hv, ↓reduceDIte]
      exact hinv.map_adj u hu v hv huv
    · simp only [φFun, hu, hv, ↓reduceDIte]
      have hvcand : g (cfg.c v) ⟨v, hmemBi hv⟩ ∈ cfg.cand σ v :=
        cfg.availCand_subset_cand σ v (hgavail (cfg.c v) ⟨v, hmemBi hv⟩)
      exact (cfg.mem_cand_iff.1 hvcand).2 u
        (mem_inter.2 ⟨(mem_neighborFinset H v u).2 huv.symm, hu⟩)
    · simp only [φFun, hu, hv, ↓reduceDIte]
      have hucand : g (cfg.c u) ⟨u, hmemBi hu⟩ ∈ cfg.cand σ u :=
        cfg.availCand_subset_cand σ u (hgavail (cfg.c u) ⟨u, hmemBi hu⟩)
      exact ((cfg.mem_cand_iff.1 hucand).2 v
        (mem_inter.2 ⟨(mem_neighborFinset H u v).2 huv, hv⟩)).symm
    · exfalso
      have hne : u ≠ v := H.ne_of_adj huv
      have hv3 : v ∈ H.closedBall3 u :=
        mem_closedBall3_iff.2 (Or.inl (mem_closedBall2_iff.2 (Or.inr (Or.inl huv))))
      exact cfg.hB0_sepB u (hnotdom_B0 hu) v (hnotdom_B0 hv) hne hv3
  refine ⟨⟨⟨φFun, hφ_adj⟩, hφ_inj⟩, hφV, fun u huS ↦ ?_⟩
  have hudom : u ∈ σ.dom := hpost.S_sub huS
  change φFun u ∈ cfg.T u
  simp only [φFun, hudom, ↓reduceDIte]
  simpa only [cfg.initCand_of_mem huS] using hinv.mem_initCand u hudom

end BlowUpCfg

/-! ### Section 2: Asymptotic Exact-Fiber Restricted Blow-Up Lemma -/

private structure BlowUpParams (r Δ : ℕ) (δ γ κ : ℝ) where
  p₁ : ℝ
  K : ℕ
  θ₂ : ℝ
  β₀ : ℝ
  α₀ : ℝ
  δ₁ : ℝ
  δ₂ : ℝ
  δ₃ : ℝ
  c_x : ℝ
  M : ℕ
  L : ℕ
  ε₀ : ℝ
  n₀ : ℕ
  hp₁0 : 0 < p₁
  hp₁1 : p₁ ≤ 1
  hKpos : 0 < K
  hK_pstar : 4 ≤ (K : ℝ) * p₁ ^ Δ
  hθ₂0 : 0 < θ₂
  hθ₂_eq : θ₂ = 1 / (4 * (K : ℝ))
  hβ₀0 : 0 < β₀
  hα₀0 : 0 < α₀
  hα₀_le_γ : α₀ ≤ γ
  hδ₁0 : 0 < δ₁
  hδ₂0 : 0 < δ₂
  hδ₃0 : 0 < δ₃
  hc_x0 : 0 < c_x
  hc_x_eq : c_x = δ₂ / (4 * (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2)
  hc_x_le_δ₁ : c_x ≤ δ₁
  hM_ge : 4 * κ ≤ (M : ℝ) * c_x
  hL_pos : 0 < L
  hL_ge : 4 * (K : ℝ) ≤ (L : ℝ) * β₀
  hε₀0 : 0 < ε₀
  hε₀_half : ε₀ ≤ δ / 2
  hn₀_1 : 1 ≤ n₀
  hn₀_K : 8 * (K : ℝ) / β₀ ≤ (n₀ : ℝ)
  hn₀_cx : 2 * ((r + 2 : ℕ) : ℝ) / c_x ≤ (n₀ : ℝ)
  hn₀_2L : 2 * L ≤ n₀
  hn₀_256 : 256 * (r : ℝ) * κ * (L : ℝ) ^ 2 < (n₀ : ℝ)
  hcoeff : (r : ℝ) * κ * α₀ * ((Δ + 1 : ℕ) : ℝ) ^ 2 +
    (r : ℝ) * κ * β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3 ≤ 1
  hEarlyS : δ₁ ≤ (δ - ε₀) ^ Δ * γ - α₀
  hEarlyNB : δ₁ ≤ (δ - ε₀) ^ Δ - (α₀ + (Δ : ℝ) * (r : ℝ) * κ * β₀)
  hδ₃_le_Q : 2 * δ₃ ≤ (δ - ε₀) ^ Δ * δ₁ - δ₂
  hδ₃_le_δ₁ : 2 * δ₃ ≤ δ₁
  hε₀_le_avail : ε₀ ≤ 2 * δ₃
  hε₀_le_good : (Δ : ℝ) * ε₀ ≤ δ₃
  hunion : (2 : ℝ) ^ M * ((Δ : ℝ) * ε₀ / δ₃) ≤ 1 / 2
  hbuf_p₁ : p₁ ≤ (δ - ε₀) ^ Δ - (α₀ + (Δ : ℝ) * (r : ℝ) * κ * β₀ + 2 * δ₃)
  hε₀_le_pow : ε₀ ≤ (δ - ε₀) ^ Δ
  hδ₂_le_β₄ : δ₂ ≤ β₀ / 4
  hδ₂_le_θβ : δ₂ ≤ θ₂ * (β₀ / 2)
  hδ₁_lt_abort : δ₁ < (δ - ε₀) ^ Δ * (β₀ / 4)
  hε₀_le_abort : ε₀ ≤ (δ - ε₀) ^ Δ * (β₀ / 4)
  hε₀_le_med : ε₀ ≤ (δ - ε₀) ^ Δ * (θ₂ * (β₀ / 2))

private theorem exists_blowUpParams (r Δ : ℕ) (hr : 1 ≤ r) (hΔ_pos : 1 ≤ Δ)
    {δ γ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 1 ≤ κ) :
    Nonempty (BlowUpParams r Δ δ γ κ) := by
  let d0 : ℝ := δ / 2
  have hd0_pos : 0 < d0 := by positivity
  have hd0_half : d0 ≤ 1 / 2 := by dsimp [d0]; linarith
  let dΔ : ℝ := d0 ^ Δ
  have hdΔ_pos : 0 < dΔ := pow_pos hd0_pos Δ
  have hdΔ_half : dΔ ≤ 1 / 2 :=
    (pow_le_pow_of_le_one hd0_pos.le (by linarith) hΔ_pos).trans (by simpa using hd0_half)
  have hdΔ_one : dΔ ≤ 1 := by linarith
  let p₁ : ℝ := (1 / 2) * dΔ
  have hp₁0 : 0 < p₁ := by positivity
  have hp₁1 : p₁ ≤ 1 := by dsimp [p₁]; linarith
  let pstar : ℝ := p₁ ^ Δ
  have hpstar0 : 0 < pstar := pow_pos hp₁0 Δ
  have hpstar1 : pstar ≤ 1 := pow_le_one₀ hp₁0.le hp₁1
  let K : ℕ := Nat.ceil (4 / pstar) + 1
  have hK_ge_R : 4 / pstar ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (4 / pstar)))
  have hK_pstar : 4 ≤ (K : ℝ) * pstar := by
    have := (div_le_iff₀ hpstar0).1 hK_ge_R
    linarith
  have hK_ge5 : 5 ≤ K := by
    have h4le : (4 : ℝ) ≤ 4 / pstar := (le_div_iff₀ hpstar0).2 (by linarith)
    have hceil4 : 4 ≤ Nat.ceil (4 / pstar) := by exact_mod_cast (h4le.trans (Nat.le_ceil _))
    omega
  have hKpos : 0 < K := by omega
  let θ₂ : ℝ := 1 / (4 * (K : ℝ))
  have hθ₂0 : 0 < θ₂ := by positivity
  have hθ₂_le : θ₂ ≤ 1 / 20 := by
    have hKR : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge5
    dsimp [θ₂]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_pos
  have hΔ1R : (2 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by
    have : 2 ≤ Δ + 1 := by omega
    exact_mod_cast this
  have hΔ1_sq : (4 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 2 := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hΔ1R 2
  have hΔ1_cube : (8 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hΔ1R 3
  let denom : ℝ := 8 * ((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ
  have hdenom_pos : 0 < denom := by positivity
  let β₀ : ℝ := dΔ / denom
  have hβ₀0 : 0 < β₀ := div_pos hdΔ_pos hdenom_pos
  have hβ₀_le : β₀ ≤ dΔ / 64 := by
    have hdenom64 : (64 : ℝ) ≤ denom := by
      have h1 : (64 : ℝ) ≤ 8 * ((Δ + 1 : ℕ) : ℝ) ^ 3 := by linarith
      have h2 : (1 : ℝ) ≤ (r : ℝ) * κ := one_le_mul_of_one_le_of_one_le hrR hκ
      calc (64 : ℝ) = 64 * 1 := by ring
        _ ≤ (8 * ((Δ + 1 : ℕ) : ℝ) ^ 3) * ((r : ℝ) * κ) :=
          mul_le_mul h1 h2 zero_le_one (by positivity)
        _ = denom := by dsimp [denom]; ring
    exact div_le_div_of_nonneg_left hdΔ_pos.le (by norm_num) hdenom64
  have hβ₀_one : β₀ ≤ 1 := by linarith
  let α₀ : ℝ := γ * β₀
  have hα₀0 : 0 < α₀ := mul_pos hγ0 hβ₀0
  have hα₀_le_β₀ : α₀ ≤ β₀ := mul_le_of_le_one_left hβ₀0.le hγ1
  have hα₀_le_γ : α₀ ≤ γ := mul_le_of_le_one_right hγ0.le hβ₀_one
  have hsum_αβ : α₀ + (Δ : ℝ) * (r : ℝ) * κ * β₀ ≤ dΔ / 4 := by
    have hΔ_le_cube : (Δ : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : (Δ : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ((Δ + 1 : ℕ) : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 := by
        calc ((Δ + 1 : ℕ) : ℝ) = ((Δ + 1 : ℕ) : ℝ) * 1 := by ring
          _ ≤ ((Δ + 1 : ℕ) : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ((Δ + 1 : ℕ) : ℝ) ^ 3 := by ring
      linarith
    have h1 : γ + (Δ : ℝ) * (r : ℝ) * κ ≤ 2 * (((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ) := by
      have h1a : γ ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ := by
        have h2 : (1 : ℝ) ≤ (r : ℝ) * κ := one_le_mul_of_one_le_of_one_le hrR hκ
        have h3 : (1 : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) * κ) :=
          one_le_mul_of_one_le_of_one_le (by linarith) h2
        calc γ ≤ 1 := hγ1
          _ ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 * ((r : ℝ) * κ) := h3
          _ = ((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ := by ring
      have h1b : (Δ : ℝ) * (r : ℝ) * κ ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hΔ_le_cube (Nat.cast_nonneg r)) (by linarith)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1 hβ₀0.le
    have hident : 2 * (((Δ + 1 : ℕ) : ℝ) ^ 3 * (r : ℝ) * κ) * β₀ = dΔ / 4 := by
      dsimp [β₀, denom]; field_simp; ring
    have hαβ : α₀ + (Δ : ℝ) * (r : ℝ) * κ * β₀ = (γ + (Δ : ℝ) * (r : ℝ) * κ) * β₀ := by
      dsimp [α₀]; ring
    linarith
  have hcoeff : (r : ℝ) * κ * α₀ * ((Δ + 1 : ℕ) : ℝ) ^ 2 +
      (r : ℝ) * κ * β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3 ≤ 1 := by
    have hsq_le : ((Δ + 1 : ℕ) : ℝ) ^ 2 ≤ ((Δ + 1 : ℕ) : ℝ) ^ 3 := by
      rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    have h1 : (r : ℝ) * κ * α₀ * ((Δ + 1 : ℕ) : ℝ) ^ 2 ≤
        (r : ℝ) * κ * β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3 := by
      have ha : (r : ℝ) * κ * α₀ ≤ (r : ℝ) * κ * β₀ :=
        mul_le_mul_of_nonneg_left hα₀_le_β₀ (by positivity)
      exact mul_le_mul ha hsq_le (sq_nonneg _) (by positivity)
    have h2 : 2 * ((r : ℝ) * κ * β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3) = dΔ / 4 := by
      dsimp [β₀, denom]; field_simp; ring
    linarith
  let δ₁ : ℝ := (1 / 4) * γ * dΔ * θ₂ * β₀
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁_le_q : δ₁ ≤ (1 / 20) * (dΔ * (β₀ / 4)) := by
    have h1 : γ * θ₂ ≤ 1 / 20 := (mul_le_of_le_one_left hθ₂0.le hγ1).trans hθ₂_le
    have h2 : δ₁ = (γ * θ₂) * (dΔ * (β₀ / 4)) := by dsimp [δ₁]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := by
    have h1 : dΔ * (β₀ / 4) ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) hdΔ_one).trans (by linarith)
    linarith
  let δ₂ : ℝ := (1 / 2) * dΔ * δ₁
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂_le_β₄ : δ₂ ≤ β₀ / 4 := by
    have h1 : dΔ * (β₀ / 4) ≤ β₀ / 4 := mul_le_of_le_one_left (by positivity) hdΔ_one
    have h2 : δ₁ ≤ β₀ / 4 := by linarith
    dsimp [δ₂]
    exact (mul_le_of_le_one_left hδ₁0.le (by linarith)).trans h2
  have hδ₂_le_θβ : δ₂ ≤ θ₂ * (β₀ / 2) := by
    have h1 : (1 / 4) * γ * dΔ * dΔ ≤ 1 := by
      have ha : γ * dΔ ≤ 1 := (mul_le_of_le_one_left hdΔ_pos.le hγ1).trans hdΔ_one
      have hb : γ * dΔ * dΔ ≤ 1 := (mul_le_of_le_one_left hdΔ_pos.le ha).trans hdΔ_one
      linarith
    have h2 : δ₂ = ((1 / 4) * γ * dΔ * dΔ) * (θ₂ * (β₀ / 2)) := by dsimp [δ₂, δ₁]; ring
    rw [h2]
    exact mul_le_of_le_one_left (by positivity) h1
  let δ₃ : ℝ := (1 / 4) * dΔ * δ₁
  have hδ₃0 : 0 < δ₃ := by positivity
  let c_x : ℝ := δ₂ / (4 * (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2)
  have hc_x0 : 0 < c_x := by positivity
  have hc_x_le_δ₂ : c_x ≤ δ₂ := by
    have hden1 : (1 : ℝ) ≤ 4 * (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    exact div_le_self hδ₂0.le hden1
  have hc_x_le_δ₁ : c_x ≤ δ₁ :=
    hc_x_le_δ₂.trans (by dsimp [δ₂]; exact mul_le_of_le_one_left hδ₁0.le (by linarith))
  let M : ℕ := Nat.ceil (4 * κ / c_x) + 1
  have hM_ge : 4 * κ ≤ (M : ℝ) * c_x := by
    have h1 : 4 * κ / c_x ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ (Nat.ceil (4 * κ / c_x)))
    exact (div_le_iff₀ hc_x0).1 h1
  let L : ℕ := Nat.ceil (4 * (K : ℝ) / β₀) + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  have hL_ge : 4 * (K : ℝ) ≤ (L : ℝ) * β₀ := by
    have h1 : 4 * (K : ℝ) / β₀ ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
    exact (div_le_iff₀ hβ₀0).1 h1
  let ε₀ : ℝ :=
    min (min (δ / 2) ((1 / 2) * θ₂ * β₀ * dΔ)) (δ₃ / (2 * (2 : ℝ) ^ M * (Δ : ℝ)))
  have hε₀0 : 0 < ε₀ := by positivity
  have hε₀_half : ε₀ ≤ δ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀_med0 : ε₀ ≤ (1 / 2) * θ₂ * β₀ * dΔ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀_union0 : ε₀ ≤ δ₃ / (2 * (2 : ℝ) ^ M * (Δ : ℝ)) := min_le_right _ _
  have hdΔ_le_pow : dΔ ≤ (δ - ε₀) ^ Δ :=
    pow_le_pow_left₀ hd0_pos.le (by dsimp [d0]; linarith) Δ
  have hε₀_mul : 2 * ((2 : ℝ) ^ M * ((Δ : ℝ) * ε₀)) ≤ δ₃ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ M * (Δ : ℝ))).1 hε₀_union0
    have h2 : 2 * ((2 : ℝ) ^ M * ((Δ : ℝ) * ε₀)) = ε₀ * (2 * (2 : ℝ) ^ M * (Δ : ℝ)) := by ring
    linarith
  let n₀ : ℕ :=
    max (max 1 (Nat.ceil (8 * (K : ℝ) / β₀) + 1))
      (max (Nat.ceil (2 * ((r + 2 : ℕ) : ℝ) / c_x) + 1)
        (max (2 * L) (Nat.ceil (256 * (r : ℝ) * κ * (L : ℝ) ^ 2) + 1)))
  refine ⟨{
    p₁ := p₁, K := K, θ₂ := θ₂, β₀ := β₀, α₀ := α₀, δ₁ := δ₁, δ₂ := δ₂, δ₃ := δ₃
    c_x := c_x, M := M, L := L, ε₀ := ε₀, n₀ := n₀
    hp₁0 := hp₁0, hp₁1 := hp₁1, hKpos := hKpos, hK_pstar := hK_pstar
    hθ₂0 := hθ₂0, hθ₂_eq := rfl, hβ₀0 := hβ₀0, hα₀0 := hα₀0, hα₀_le_γ := hα₀_le_γ
    hδ₁0 := hδ₁0, hδ₂0 := hδ₂0, hδ₃0 := hδ₃0, hc_x0 := hc_x0, hc_x_eq := rfl
    hc_x_le_δ₁ := hc_x_le_δ₁, hM_ge := hM_ge, hL_pos := hL_pos, hL_ge := hL_ge
    hε₀0 := hε₀0, hε₀_half := hε₀_half
    hn₀_1 := (le_max_left 1 _).trans (le_max_left _ _)
    hn₀_K := by
      have h1 : Nat.ceil (8 * (K : ℝ) / β₀) ≤ n₀ :=
        (Nat.le_succ _).trans ((le_max_right 1 _).trans (le_max_left _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    hn₀_cx := by
      have h1 : Nat.ceil (2 * ((r + 2 : ℕ) : ℝ) / c_x) ≤ n₀ :=
        (Nat.le_succ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    hn₀_2L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    hn₀_256 := by
      have h1 : Nat.ceil (256 * (r : ℝ) * κ * (L : ℝ) ^ 2) + 1 ≤ n₀ :=
        (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have h2 : (Nat.ceil (256 * (r : ℝ) * κ * (L : ℝ) ^ 2) : ℝ) + 1 ≤ (n₀ : ℝ) := by
        exact_mod_cast h1
      linarith [Nat.le_ceil (256 * (r : ℝ) * κ * (L : ℝ) ^ 2)]
    hcoeff := hcoeff
    hEarlyS := by
      have h1 : δ₁ ≤ γ * dΔ / 4 := by
        have heq : δ₁ = (θ₂ * β₀) * (γ * dΔ / 4) := by dsimp [δ₁]; ring
        rw [heq]
        exact mul_le_of_le_one_left (by positivity)
          ((mul_le_of_le_one_left hβ₀0.le (by linarith)).trans hβ₀_one)
      have h2 : α₀ ≤ γ * dΔ / 8 := by
        have ha : γ * β₀ ≤ γ * (dΔ / 64) := mul_le_mul_of_nonneg_left hβ₀_le hγ0.le
        have : 0 ≤ γ * dΔ := by positivity
        dsimp [α₀]; linarith
      have hpow := mul_le_mul_of_nonneg_left hdΔ_le_pow hγ0.le
      linarith
    hEarlyNB := by
      have h1 : δ₁ ≤ dΔ / 4 :=
        hδ₁_le_q.trans (by
          have := mul_le_of_le_one_right hdΔ_pos.le (show β₀ / 4 ≤ 1 by linarith)
          linarith)
      linarith
    hδ₃_le_Q := by
      have h1 : 2 * δ₃ + δ₂ = dΔ * δ₁ := by dsimp [δ₃, δ₂]; ring
      have hpow := mul_le_mul_of_nonneg_right hdΔ_le_pow hδ₁0.le
      linarith
    hδ₃_le_δ₁ := by
      have h1 : 2 * δ₃ = ((1 / 2) * dΔ) * δ₁ := by dsimp [δ₃]; ring
      rw [h1]
      exact mul_le_of_le_one_left hδ₁0.le (by linarith)
    hε₀_le_avail := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M * (Δ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hΔR
      have h2 : ε₀ ≤ (2 : ℝ) ^ M * ((Δ : ℝ) * ε₀) := by
        have := le_mul_of_one_le_left hε₀0.le h1
        have hring : (2 : ℝ) ^ M * (Δ : ℝ) * ε₀ = (2 : ℝ) ^ M * ((Δ : ℝ) * ε₀) := by ring
        linarith
      linarith
    hε₀_le_good := by
      have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      have h1 : (Δ : ℝ) * ε₀ ≤ (2 : ℝ) ^ M * ((Δ : ℝ) * ε₀) :=
        le_mul_of_one_le_left (by positivity) h2M
      linarith
    hunion := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hδ₃0).2 (by linarith)
    hbuf_p₁ := by
      have h2δ₃ : 2 * δ₃ ≤ dΔ / 4 := by
        have h1 : (1 / 2) * dΔ * δ₁ ≤ (1 / 2) * dΔ * (1 / 2) :=
          mul_le_mul_of_nonneg_left hδ₁_le_half (by positivity)
        dsimp [δ₃]; linarith
      dsimp [p₁]; linarith
    hε₀_le_pow := by
      have h1 : (1 / 2) * θ₂ * β₀ ≤ 1 :=
        (mul_le_of_le_one_left hβ₀0.le (by linarith)).trans hβ₀_one
      have h2 : (1 / 2) * θ₂ * β₀ * dΔ ≤ dΔ := mul_le_of_le_one_left hdΔ_pos.le h1
      exact hε₀_med0.trans (h2.trans hdΔ_le_pow)
    hδ₂_le_β₄ := hδ₂_le_β₄
    hδ₂_le_θβ := hδ₂_le_θβ
    hδ₁_lt_abort := by
      have hpos : 0 < dΔ * (β₀ / 4) := by positivity
      have hlt : δ₁ < dΔ * (β₀ / 4) := by linarith
      exact hlt.trans_le (mul_le_mul_of_nonneg_right hdΔ_le_pow (by positivity))
    hε₀_le_abort := by
      have h1 : (1 / 2) * θ₂ * β₀ * dΔ ≤ dΔ * (β₀ / 4) := by
        have hmul := mul_le_mul_of_nonneg_right (show θ₂ ≤ 1 / 2 by linarith)
          (by positivity : (0 : ℝ) ≤ (1 / 2) * β₀ * dΔ)
        linarith
      exact hε₀_med0.trans (h1.trans (mul_le_mul_of_nonneg_right hdΔ_le_pow (by positivity)))
    hε₀_le_med := by
      have h1 : (1 / 2) * θ₂ * β₀ * dΔ = dΔ * (θ₂ * (β₀ / 2)) := by ring
      exact hε₀_med0.trans (h1 ▸ mul_le_mul_of_nonneg_right hdΔ_le_pow (by positivity)) }⟩

/-- Asymptotic exact-fiber core of the KSS Blow-Up Lemma with target restrictions: for `1 ≤ r`,
`1 ≤ Δ`, `0 < δ ≤ 1`, `0 < γ ≤ 1`, and `1 ≤ κ`, produces explicit `(ε₀, α₀, n₀)` such that every
exact-fiber `κ`-balanced `(ε₀, δ)`-super-regular instance with all clusters of size `≥ n₀` admits
a cluster-respecting restricted copy of `H`. -/
theorem blow_up_exact_asymptotic.{u, v} (r Δ : ℕ) (hr : 1 ≤ r) (hΔ_pos : 1 ≤ Δ)
    {δ γ κ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 1 ≤ κ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ δ / 2 ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ ≤ γ ∧
        ∃ n₀ : ℕ, 1 ≤ n₀ ∧
          ∀ {α : Type u} [Fintype α] [DecidableEq α]
            {β : Type v} [Fintype β] [DecidableEq β]
            (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj]
            (H : SimpleGraph β) [DecidableRel H.Adj]
            (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α),
            (∀ u : β, H.degree u ≤ Δ) →
            (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
            (∀ i j : Fin r, (#(V i) : ℝ) ≤ κ * (#(V j) : ℝ)) →
            (∀ i : Fin r, n₀ ≤ #(V i)) →
            (∀ i : Fin r, #{u : β | c u = i} = #(V i)) →
            (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε₀ δ (V i) (V j)) →
            (∀ i : Fin r, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) →
            (∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) →
            ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  obtain ⟨P⟩ := exists_blowUpParams r Δ hr hΔ_pos hδ0 hδ1 hγ0 hγ1 hκ
  refine ⟨P.ε₀, P.hε₀0, P.hε₀_half, P.α₀, P.hα₀0, P.hα₀_le_γ, P.n₀, P.hn₀_1, ?_⟩
  intro α _ _ β _ _ R G _ H _ V c S T hΔ hdisj hbal hlarge hcard hsr hS hT
  have hfin_ne : (univ : Finset (Fin r)).Nonempty := univ_nonempty_iff.2 ⟨⟨0, hr⟩⟩
  let n : ℕ := (univ : Finset (Fin r)).inf' hfin_ne fun i ↦ #(V i)
  have hn_ge_n₀ : P.n₀ ≤ n := Finset.le_inf' hfin_ne _ fun i _ ↦ hlarge i
  have hn_le_V : ∀ i : Fin r, n ≤ #(V i) := fun i ↦ Finset.inf'_le _ (mem_univ i)
  have hV_le_κn : ∀ i : Fin r, (#(V i) : ℝ) ≤ κ * (n : ℝ) := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' hfin_ne fun i ↦ #(V i)
    intro i
    have : n = #(V i₀) := hi₀
    rw [this]
    exact hbal i i₀
  have hn_pos : 1 ≤ n := P.hn₀_1.trans hn_ge_n₀
  have hVne : ∀ i : Fin r, (V i).Nonempty := fun i ↦
    card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one (hn_pos.trans (hn_le_V i)))
  have hn₀_le_nR : (P.n₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_n₀
  have hn_ge_K : 8 * (P.K : ℝ) / P.β₀ ≤ (n : ℝ) := P.hn₀_K.trans hn₀_le_nR
  have hn_ge_cx : 2 * ((r + 2 : ℕ) : ℝ) / P.c_x ≤ (n : ℝ) := P.hn₀_cx.trans hn₀_le_nR
  have hn_ge_2L : 2 * P.L ≤ n := P.hn₀_2L.trans hn_ge_n₀
  have hn_gt_256 : 256 * (r : ℝ) * κ * (P.L : ℝ) ^ 2 < (n : ℝ) := P.hn₀_256.trans_le hn₀_le_nR
  -- Choose `x`, `q`, `m`, and build the distance-4 separated buffer set `B0`
  let x : ℕ := Nat.floor (P.c_x * (n : ℝ))
  have hcxn_ge : 2 * ((r + 2 : ℕ) : ℝ) ≤ P.c_x * (n : ℝ) := by
    have := (div_le_iff₀ P.hc_x0).1 hn_ge_cx
    linarith
  have hx_le_R : (x : ℝ) ≤ P.c_x * (n : ℝ) :=
    Nat.floor_le (mul_nonneg P.hc_x0.le (Nat.cast_nonneg _))
  have hx_ge_half : (P.c_x / 2) * (n : ℝ) ≤ (x : ℝ) := by
    have hlt := Nat.lt_floor_add_one (P.c_x * (n : ℝ))
    have hr2 : (2 : ℝ) ≤ P.c_x * (n : ℝ) := by
      have : (1 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (r + 1)
      linarith
    linarith
  have hx_ge_r2 : r + 2 ≤ x := by
    have hlt := Nat.lt_floor_add_one (P.c_x * (n : ℝ))
    have h1 : ((r + 2 : ℕ) : ℝ) ≤ (x : ℝ) := by
      have : (2 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by
        have : 2 ≤ r + 2 := by omega
        exact_mod_cast this
      linarith
    exact_mod_cast h1
  let q : ℕ := r * (Δ + 1) ^ 2 * x
  have hq_pos : 1 ≤ q :=
    Nat.mul_pos (Nat.mul_pos hr (pow_pos (Nat.succ_pos Δ) 2)) (by omega)
  have hq_le : ∀ i : Fin r, (q : ℝ) ≤ P.δ₂ * (#(V i) : ℝ) := by
    intro i
    have hqR : (q : ℝ) = (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * (x : ℝ) := by
      dsimp [q]; push_cast; ring
    have hmul : (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * P.c_x = P.δ₂ / 4 := by
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
      have hΔ10 : ((Δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [P.hc_x_eq]
      field_simp [hr0, hΔ10]
    have hni : (n : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hn_le_V i
    have h1 : (q : ℝ) ≤ (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * (P.c_x * (n : ℝ)) := by
      rw [hqR]
      exact mul_le_mul_of_nonneg_left hx_le_R (by positivity)
    have h2 : (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * (P.c_x * (n : ℝ)) = (P.δ₂ / 4) * (n : ℝ) := by
      calc
        (r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * (P.c_x * (n : ℝ))
            = ((r : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 * P.c_x) * (n : ℝ) := by ring
        _ = (P.δ₂ / 4) * (n : ℝ) := by rw [hmul]
    have h3 : (P.δ₂ / 4) * (n : ℝ) ≤ P.δ₂ * (#(V i) : ℝ) :=
      mul_le_mul (by linarith [P.hδ₂0]) hni (Nat.cast_nonneg _) P.hδ₂0.le
    linarith
  let m : Fin r → ℕ := fun i ↦ Nat.floor (P.β₀ * (#(V i) : ℝ))
  have hm_le : ∀ i : Fin r, (m i : ℝ) ≤ P.β₀ * (#(V i) : ℝ) :=
    fun i ↦ Nat.floor_le (mul_nonneg P.hβ₀0.le (Nat.cast_nonneg _))
  have hm_ge : ∀ i : Fin r, (P.β₀ / 2) * (#(V i) : ℝ) ≤ (m i : ℝ) := by
    intro i
    have hni : (n : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hn_le_V i
    have h8K : 8 * (P.K : ℝ) ≤ P.β₀ * (#(V i) : ℝ) := by
      have h1 : 8 * (P.K : ℝ) ≤ (n : ℝ) * P.β₀ := (div_le_iff₀ P.hβ₀0).1 hn_ge_K
      have h2 := mul_le_mul_of_nonneg_left hni P.hβ₀0.le
      linarith
    have hKR : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.hKpos
    have hlt := Nat.lt_floor_add_one (P.β₀ * (#(V i) : ℝ))
    linarith
  have hm_ge_4K : ∀ i : Fin r, 4 * P.K ≤ m i := by
    intro i
    have hni : (n : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hn_le_V i
    have h8K : 8 * (P.K : ℝ) ≤ P.β₀ * (#(V i) : ℝ) := by
      have h1 : 8 * (P.K : ℝ) ≤ (n : ℝ) * P.β₀ := (div_le_iff₀ P.hβ₀0).1 hn_ge_K
      have h2 := mul_le_mul_of_nonneg_left hni P.hβ₀0.le
      linarith
    have hKR : (1 : ℝ) ≤ (P.K : ℝ) := by exact_mod_cast P.hKpos
    have hlt := Nat.lt_floor_add_one (P.β₀ * (#(V i) : ℝ))
    have hR : ((4 * P.K : ℕ) : ℝ) ≤ (m i : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  let W : Fin r → Finset β := fun i ↦ univ.filter fun u : β ↦ c u = i
  have hWdisj : ∀ i j : Fin r, i ≠ j → Disjoint (W i) (W j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hui huj
    exact hij ((mem_filter.1 hui).2.symm.trans (mem_filter.1 huj).2)
  have hcap : ∀ i : Fin r, #S * (Δ + 1) ^ 2 + (∑ j : Fin r, m j) * (Δ + 1) ^ 3 ≤ #(W i) := by
    intro i
    have hS_sum : (#S : ℝ) = ∑ j : Fin r, (#{u ∈ S | c u = j} : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ ↦ mem_univ _)
    have hS_le : (#S : ℝ) ≤ (r : ℝ) * κ * P.α₀ * (#(V i) : ℝ) := by
      rw [hS_sum]
      calc
        ∑ j : Fin r, (#{u ∈ S | c u = j} : ℝ)
            ≤ ∑ j : Fin r, P.α₀ * (#(V j) : ℝ) := sum_le_sum fun j _ ↦ hS j
        _ ≤ ∑ _j : Fin r, P.α₀ * (κ * (#(V i) : ℝ)) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbal j i) P.hα₀0.le
        _ = (r : ℝ) * κ * P.α₀ * (#(V i) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hm_sum_le : (∑ j : Fin r, (m j : ℝ)) ≤ (r : ℝ) * κ * P.β₀ * (#(V i) : ℝ) := by
      calc
        ∑ j : Fin r, (m j : ℝ) ≤ ∑ j : Fin r, P.β₀ * (#(V j) : ℝ) :=
          sum_le_sum fun j _ ↦ hm_le j
        _ ≤ ∑ _j : Fin r, P.β₀ * (κ * (#(V i) : ℝ)) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbal j i) P.hβ₀0.le
        _ = (r : ℝ) * κ * P.β₀ * (#(V i) : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hR : ((#S * (Δ + 1) ^ 2 + (∑ j : Fin r, m j) * (Δ + 1) ^ 3 : ℕ) : ℝ) ≤
        (#(W i) : ℝ) := by
      have hWi : #(W i) = #(V i) := hcard i
      rw [hWi]
      have h1 : (#S : ℝ) * ((Δ + 1 : ℕ) : ℝ) ^ 2 ≤
          (r : ℝ) * κ * P.α₀ * ((Δ + 1 : ℕ) : ℝ) ^ 2 * (#(V i) : ℝ) :=
        (mul_le_mul_of_nonneg_right hS_le (sq_nonneg _)).trans_eq (by ring)
      have h2 : (∑ j : Fin r, (m j : ℝ)) * ((Δ + 1 : ℕ) : ℝ) ^ 3 ≤
          (r : ℝ) * κ * P.β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3 * (#(V i) : ℝ) :=
        (mul_le_mul_of_nonneg_right hm_sum_le (by positivity)).trans_eq (by ring)
      have h3 : ((r : ℝ) * κ * P.α₀ * ((Δ + 1 : ℕ) : ℝ) ^ 2 +
          (r : ℝ) * κ * P.β₀ * ((Δ + 1 : ℕ) : ℝ) ^ 3) * (#(V i) : ℝ) ≤ (#(V i) : ℝ) :=
        mul_le_of_le_one_left (Nat.cast_nonneg _) P.hcoeff
      push_cast
      push_cast at h1 h2 h3
      linarith
    exact_mod_cast hR
  obtain ⟨B0, _, hB0_m, hB0_sepS, hB0_sepB⟩ := exists_buffer_family hΔ W hWdisj S m hcap
  have hB0_filt_eq : ∀ i : Fin r, B0.filter (fun u ↦ c u = i) = B0 ∩ W i := by
    intro i; ext u; simp [W]
  have hB0_card_eq : ∀ i : Fin r, #(B0.filter fun u ↦ c u = i) = m i := fun i ↦ by
    rw [hB0_filt_eq i, hB0_m i]
  -- Assemble the configuration `cfg : BlowUpCfg R G H`
  let bulkSet : Finset β := univ.filter fun u ↦
    u ∉ B0 ∧ u ∉ S ∧ u ∉ B0.biUnion fun b ↦ H.neighborFinset b
  let cfg : BlowUpCfg R G H :=
    { hr := hr
      Δ := Δ
      hΔ_pos := hΔ_pos
      δ := δ
      γ := γ
      κ := κ
      ε₀ := P.ε₀
      α₀ := P.α₀
      β₀ := P.β₀
      δ₁ := P.δ₁
      δ₂ := P.δ₂
      δ₃ := P.δ₃
      q := q
      V := V
      c := c
      S := S
      T := T
      B0 := B0
      sList := S.toList
      bList := B0.toList
      nbBlock := fun b ↦ (H.neighborFinset b).toList
      bulkList := bulkSet.toList
      orderAll := (univ : Finset β).toList
      hδ0 := hδ0
      hδ1 := hδ1
      hγ0 := hγ0
      hγ1 := hγ1
      hκ := hκ
      hε₀0 := P.hε₀0
      hε₀_half := P.hε₀_half
      hα₀0 := P.hα₀0
      hβ₀0 := P.hβ₀0
      hδ₁0 := P.hδ₁0
      hδ₂0 := P.hδ₂0
      hδ₃0 := P.hδ₃0
      hq_pos := hq_pos
      hΔ := hΔ
      hdisj := hdisj
      hbal := hbal
      hVne := hVne
      hcard := hcard
      hsr := hsr
      hS := hS
      hT := hT
      hB0_card := fun i ↦ by rw [hB0_card_eq i]; exact hm_le i
      hB0_sepS := hB0_sepS
      hB0_sepB := hB0_sepB
      hsList_nodup := S.nodup_toList
      hsList_mem := fun _ ↦ Finset.mem_toList
      hbList_nodup := B0.nodup_toList
      hbList_mem := fun _ ↦ Finset.mem_toList
      hnbBlock_nodup := fun b _ ↦ (H.neighborFinset b).nodup_toList
      hnbBlock_mem := fun _ _ _ ↦ Finset.mem_toList
      hbulkList_nodup := bulkSet.nodup_toList
      hbulkList_mem := fun u ↦ by simp [bulkSet, Finset.mem_toList]
      horderAll_mem := fun u ↦ Finset.mem_toList.2 (mem_univ u)
      hEarlyS := P.hEarlyS
      hEarlyNB := P.hEarlyNB
      hq_le := hq_le
      hδ₃_le_Q := P.hδ₃_le_Q
      hδ₃_le_δ₁ := P.hδ₃_le_δ₁
      hε₀_le_avail := P.hε₀_le_avail
      hε₀_le_good := P.hε₀_le_good }
  -- Step 1: `expVal initState (stateInd (badEvent x)) < 1 / 2`
  have hbad_lt : cfg.expVal cfg.initState (stateInd (cfg.badEvent x)) < 1 / 2 := by
    refine cfg.expVal_badEvent_lt_half (M := P.M) (x := x) ?_ P.hunion ?_
    · intro i
      have h1 : (2 : ℝ) * (#(V i) : ℝ) ≤ 2 * κ * (n : ℝ) := by linarith [hV_le_κn i]
      have h2 : 2 * κ * (n : ℝ) ≤ (P.M : ℝ) * (x : ℝ) := by
        have hMx := mul_le_mul_of_nonneg_left hx_ge_half (Nat.cast_nonneg (α := ℝ) P.M)
        have hMn := mul_le_mul_of_nonneg_right P.hM_ge (Nat.cast_nonneg (α := ℝ) n)
        have hring : (P.M : ℝ) * ((P.c_x / 2) * (n : ℝ)) =
            (1 / 2) * ((P.M : ℝ) * P.c_x * (n : ℝ)) := by ring
        linarith
      have hR : ((2 * #(V i) : ℕ) : ℝ) ≤ ((P.M * x : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    · have hnat : 2 * r < 2 ^ x := by
        have h1 : r + 1 < 2 ^ (r + 1) := Nat.lt_two_pow_self
        have h2 : 2 * r < 2 * 2 ^ (r + 1) := by omega
        have h3 : 2 * 2 ^ (r + 1) = 2 ^ (r + 2) := by ring
        have h4 : 2 ^ (r + 2) ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) hx_ge_r2
        omega
      exact_mod_cast hnat
  -- Step 2: `expVal initState (stateInd (bufDegFailEvent K)) < 1 / 2`
  let kmin : ℕ := n / P.L
  have hbuf_lt : cfg.expVal cfg.initState (stateInd (cfg.bufDegFailEvent P.K)) < 1 / 2 := by
    refine cfg.expVal_bufDegFail_lt_half (K := P.K) (kmin := kmin) (p₁ := P.p₁)
      P.hp₁0 P.hp₁1 P.hbuf_p₁ P.hε₀_le_pow P.hK_pstar ?_ ?_
    · intro i
      dsimp [cfg]
      rw [hB0_card_eq i, Nat.le_div_iff_mul_le P.hKpos]
      have hdivL : (kmin : ℝ) * (P.L : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self n P.L
      have hni : (n : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hn_le_V i
      have h4kK : 4 * ((kmin : ℝ) * (P.K : ℝ)) ≤ P.β₀ * (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left P.hL_ge (Nat.cast_nonneg (α := ℝ) kmin)
        have hmul2 := mul_le_mul_of_nonneg_left hdivL P.hβ₀0.le
        linarith
      have hR : ((kmin * P.K : ℕ) : ℝ) ≤ (m i : ℝ) := by
        push_cast
        linarith [hm_ge i, mul_le_mul_of_nonneg_left hni P.hβ₀0.le]
      exact_mod_cast hR
    · have hkmin_ge2 : 2 ≤ kmin := (Nat.le_div_iff_mul_le P.hL_pos).2 hn_ge_2L
      have hkmin_pos : (0 : ℝ) < (kmin : ℝ) := by
        have : 0 < kmin := by omega
        exact_mod_cast this
      have hn_le_2Lk : (n : ℝ) ≤ 2 * (P.L : ℝ) * (kmin : ℝ) := by
        have hdm : P.L * kmin + n % P.L = n := Nat.div_add_mod n P.L
        have hmod : n % P.L < P.L := Nat.mod_lt n P.hL_pos
        have hnat : n ≤ 2 * P.L * kmin := by
          have h1 : P.L ≤ P.L * kmin := Nat.le_mul_of_pos_right P.L (by omega)
          have h2 : 2 * P.L * kmin = P.L * kmin + P.L * kmin := by ring
          omega
        exact_mod_cast hnat
      have hkmin_gt : 128 * (r : ℝ) * κ * (P.L : ℝ) < (kmin : ℝ) := by
        have hL0 : (0 : ℝ) < (P.L : ℝ) := by exact_mod_cast P.hL_pos
        have h1 : (2 * (P.L : ℝ)) * (128 * (r : ℝ) * κ * (P.L : ℝ)) <
            (2 * (P.L : ℝ)) * (kmin : ℝ) := by linarith
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      have hsumV_le : (∑ i : Fin r, (#(V i) : ℝ)) ≤ (r : ℝ) * κ * (n : ℝ) := by
        calc
          ∑ i : Fin r, (#(V i) : ℝ) ≤ ∑ _i : Fin r, κ * (n : ℝ) :=
            sum_le_sum fun i _ ↦ hV_le_κn i
          _ = (r : ℝ) * κ * (n : ℝ) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hpow_le : (2 / 3 : ℝ) ^ kmin ≤ 32 / (kmin : ℝ) ^ 2 := by
        have hsq := sq_div_le_three_halves_pow kmin
        have hprod : (3 / 2 : ℝ) ^ kmin * (2 / 3 : ℝ) ^ kmin = 1 := by
          rw [← mul_pow]; norm_num
        have h1 : ((kmin : ℝ) ^ 2 / 32) * (2 / 3 : ℝ) ^ kmin ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ kmin)
          linarith
        rw [le_div_iff₀ (sq_pos_of_pos hkmin_pos)]
        linarith
      have hmul_le : (∑ i : Fin r, (#(V i) : ℝ)) * (2 / 3 : ℝ) ^ kmin ≤
          (64 * (r : ℝ) * κ * (P.L : ℝ)) / (kmin : ℝ) := by
        have h1 : (∑ i : Fin r, (#(V i) : ℝ)) ≤ 2 * (r : ℝ) * κ * (P.L : ℝ) * (kmin : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hn_le_2Lk
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (le_trans zero_le_one hκ))
          linarith
        have h2 : (∑ i : Fin r, (#(V i) : ℝ)) * (2 / 3 : ℝ) ^ kmin ≤
            (2 * (r : ℝ) * κ * (P.L : ℝ) * (kmin : ℝ)) * (32 / (kmin : ℝ) ^ 2) :=
          mul_le_mul h1 hpow_le (by positivity) (by positivity)
        have h3 : (2 * (r : ℝ) * κ * (P.L : ℝ) * (kmin : ℝ)) * (32 / (kmin : ℝ) ^ 2) =
            (64 * (r : ℝ) * κ * (P.L : ℝ)) / (kmin : ℝ) := by
          field_simp [hkmin_pos.ne']
          ring
        linarith
      have hlt_half : (64 * (r : ℝ) * κ * (P.L : ℝ)) / (kmin : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ hkmin_pos]
        linarith
      exact hmul_le.trans_lt hlt_half
  -- Step 3: Extract a good halted state and finish by Hall matching on buffer vertices
  obtain ⟨σ, hinv, hpost, hhalt, hnotbad, hnotbuf⟩ :=
    cfg.exists_good_halted_state hbad_lt hbuf_lt
  refine cfg.exists_restricted_copy_of_cfg (x := x) (K := P.K) (θ₂ := P.θ₂)
    hinv hpost hhalt hnotbad hnotbuf rfl
    (fun i ↦ by dsimp [cfg]; rw [hB0_card_eq i]; exact hm_ge i)
    P.hδ₂_le_β₄ P.hδ₁_lt_abort P.hε₀_le_abort ?_ P.hθ₂0 P.hε₀_le_med ?_
  · intro i
    have hni : (n : ℝ) ≤ (#(V i) : ℝ) := by exact_mod_cast hn_le_V i
    exact hx_le_R.trans (mul_le_mul P.hc_x_le_δ₁ hni (Nat.cast_nonneg _) P.hδ₁0.le)
  · intro i
    dsimp [cfg]
    rw [hB0_card_eq i]
    have hdm : P.K * (m i / P.K) + m i % P.K = m i := Nat.div_add_mod (m i) P.K
    have hmod : m i % P.K < P.K := Nat.mod_lt (m i) P.hKpos
    have hdmR : (m i : ℝ) - (P.K : ℝ) ≤ (P.K : ℝ) * ((m i / P.K : ℕ) : ℝ) := by
      have hnat : m i ≤ P.K * (m i / P.K) + P.K := by omega
      have hR : (m i : ℝ) ≤ (P.K : ℝ) * ((m i / P.K : ℕ) : ℝ) + (P.K : ℝ) := by exact_mod_cast hnat
      linarith
    have h4KR : 4 * (P.K : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hm_ge_4K i
    have h34 : (3 / 4) * (m i : ℝ) ≤ (P.K : ℝ) * ((m i / P.K : ℕ) : ℝ) := by linarith
    have hdiv_ge : 3 * P.θ₂ * (m i : ℝ) ≤ ((m i / P.K : ℕ) : ℝ) := by
      have hKRpos : (0 : ℝ) < (P.K : ℝ) := by exact_mod_cast P.hKpos
      have h1 : 3 * P.θ₂ * (m i : ℝ) = ((3 / 4) * (m i : ℝ)) / (P.K : ℝ) := by
        rw [P.hθ₂_eq]; ring
      rw [h1, div_le_iff₀ hKRpos]
      linarith
    have hq_le_θm : (q : ℝ) ≤ P.θ₂ * (m i : ℝ) := by
      have h1 : (q : ℝ) ≤ (P.θ₂ * (P.β₀ / 2)) * (#(V i) : ℝ) :=
        (hq_le i).trans (mul_le_mul_of_nonneg_right P.hδ₂_le_θβ (Nat.cast_nonneg _))
      have h2 : P.θ₂ * ((P.β₀ / 2) * (#(V i) : ℝ)) ≤ P.θ₂ * (m i : ℝ) :=
        mul_le_mul_of_nonneg_left (hm_ge i) P.hθ₂0.le
      linarith
    linarith

/-! ### Section 3: Full Restricted Blow-Up Lemma (All Edge Cases and Sizes) -/

/-- Pure-proof under standard Lean axioms of the **Komlós–Sárközy–Szemerédi Blow-Up Lemma with
Target Restrictions**
(`κ`-balanced formulation), covering all `r, Δ : ℕ`, `δ > 0`, `γ > 0`, and `κ ≥ 1`. -/
theorem blow_up_lemma_restricted_proved.{u, v} (r Δ : ℕ) {δ γ κ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hκ : 1 ≤ κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α] {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i j : Fin r, (#(V i) : ℝ) ≤ κ * (#(V j) : ℝ)) →
        (∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) →
        (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) →
        (∀ i : Fin r, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) →
        (∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) →
        ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, zero_lt_one, γ, hγ, fun R G _ H _ V c S T _ hdisj _ hcard _ _ _ ↦ ?_⟩
    exact exists_copy_restricted_of_complete_hall R G H V c S T hdisj hcard
      (fun i ↦ Fin.elim0 i) (fun u _ ↦ Fin.elim0 (c u))
  · have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
    by_cases hΔ0 : Δ = 0
    · subst hΔ0
      refine ⟨1, zero_lt_one, γ, hγ, fun R G _ H _ V c S T hΔ hdisj _ hcard _ hS hT ↦ ?_⟩
      let c' : H →g (⊥ : SimpleGraph (Fin r)) :=
        { toFun := c
          map_rel' := fun {u v} huv ↦ by
            have hpos : 0 < H.degree u :=
              card_pos.2 ⟨v, (mem_neighborFinset H u v).2 huv⟩
            have h0 := hΔ u
            omega }
      refine exists_copy_restricted_of_complete_hall ⊥ G H V c' S T hdisj hcard
        (fun _ _ h ↦ False.elim h) (fun u huS ↦ ⟨(hT u huS).1, ?_⟩)
      exact Nat.cast_le.1 ((hS (c u)).trans (hT u huS).2)
    · have hΔ_pos : 1 ≤ Δ := Nat.pos_of_ne_zero hΔ0
      by_cases hδ1 : δ ≤ 1
      · let γ' : ℝ := min γ 1
        have hγ'0 : 0 < γ' := lt_min hγ zero_lt_one
        have hγ'1 : γ' ≤ 1 := min_le_right γ 1
        have hγ'_le : γ' ≤ γ := min_le_left γ 1
        obtain ⟨ε₀, hε₀0, hε₀_half, α₀, hα₀0, hα₀_le_γ', n₀, hn₀_1, hasymp⟩ :=
          blow_up_exact_asymptotic.{u, v} r Δ hr hΔ_pos hδ hδ1 hγ'0 hγ'1 hκ
        have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast hn₀_1
        let ε : ℝ := min ε₀ (1 / (κ * (n₀ : ℝ)))
        have hε0 : 0 < ε := lt_min hε₀0 (by positivity)
        have hε_le_ε₀ : ε ≤ ε₀ := min_le_left _ _
        have hε_le_inv : ε ≤ 1 / (κ * (n₀ : ℝ)) := min_le_right _ _
        have hεδ : ε < δ := by linarith
        refine ⟨ε, hε0, α₀, hα₀0,
          fun {α} _ _ {β} _ R G _ H _ V c S T hΔ hdisj hbal hcard hsr hS hT ↦ ?_⟩
        by_cases hlarge : ∀ i : Fin r, n₀ ≤ #(V i)
        · have hsr₀ : ∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε₀ δ (V i) (V j) :=
            fun i j hij ↦ (hsr i j hij).mono hε_le_ε₀ le_rfl
          refine reduce_to_exact_fibers.{u, v} R G H V c S T hΔ hcard ?_
          intro β' _ H' _ c' S' T' hΔ' hcard' hS' hT'
          classical
          refine hasymp R G H' V c' S' T' hΔ' hdisj hbal hlarge hcard' hsr₀ ?_ ?_
          · intro i
            rw [hS' i]
            exact hS i
          · intro u hu
            rcases hT' u hu with ⟨u₀, hu₀, hcu, hTu⟩
            rw [hcu, hTu]
            refine ⟨(hT u₀ hu₀).1, ?_⟩
            exact (mul_le_mul_of_nonneg_right hγ'_le (Nat.cast_nonneg _)).trans (hT u₀ hu₀).2
        · push Not at hlarge
          rcases hlarge with ⟨i₀, hi₀⟩
          have hsmall : ∀ i : Fin r, (#(V i) : ℝ) * ε ≤ 1 := by
            intro i
            have hi₀_le : (#(V i₀) : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hi₀.le
            have hVi_le : (#(V i) : ℝ) ≤ κ * (n₀ : ℝ) :=
              (hbal i i₀).trans (mul_le_mul_of_nonneg_left hi₀_le (by linarith))
            calc
              (#(V i) : ℝ) * ε ≤ (κ * (n₀ : ℝ)) * (1 / (κ * (n₀ : ℝ))) :=
                mul_le_mul hVi_le hε_le_inv hε0.le (by positivity)
              _ = 1 := by field_simp [hn₀_pos.ne', (show κ ≠ 0 by linarith)]
          refine exists_copy_restricted_of_complete_hall R G H V c S T hdisj hcard
            (fun i j hij ↦ (hsr i j hij).isCompleteBetween_of_card_le hεδ (hsmall i) (hsmall j))
            (fun u huS ↦ ⟨(hT u huS).1, ?_⟩)
          have hα₀_le_γ : α₀ ≤ γ := hα₀_le_γ'.trans hγ'_le
          have hR : (#{w ∈ S | c w = c u} : ℝ) ≤ (#(T u) : ℝ) :=
            (hS (c u)).trans ((mul_le_mul_of_nonneg_right hα₀_le_γ (Nat.cast_nonneg _)).trans
              (hT u huS).2)
          exact_mod_cast hR
      · push Not at hδ1
        refine ⟨1, zero_lt_one, γ, hγ, fun R G _ H _ V c S T _ hdisj hbal hcard hsr hS hT ↦ ?_⟩
        refine exists_copy_restricted_of_complete_hall R G H V c S T hdisj hcard ?_
          (fun u huS ↦ ⟨(hT u huS).1, Nat.cast_le.1 ((hS (c u)).trans (hT u huS).2)⟩)
        intro i j hij a haV _
        exfalso
        have hVi_pos : (0 : ℝ) < (#(V i) : ℝ) := Nat.cast_pos.2 (card_pos.2 ⟨a, haV⟩)
        have hVj_pos : (0 : ℝ) < (#(V j) : ℝ) := by
          have hbal_ij := hbal i j
          nlinarith
        have hdeg := (hsr i j hij).deg_left haV
        have hle : (#(G.neighborFinset a ∩ V j) : ℝ) ≤ (#(V j) : ℝ) :=
          Nat.cast_le.2 (card_le_card inter_subset_right)
        nlinarith

end SimpleGraph
