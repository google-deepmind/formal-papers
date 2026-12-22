module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUpTree

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Master Bad-Event Probability Bound and Deterministic Consequences

This module formalizes the bad-witness event `BlowUpCfg.badEvent`, proves that its tree
expectation from `initState` is strictly less than `1 / 2`, and derives the two deterministic
consequences of `¬ badEvent` needed for the Komlós–Sárközy–Szemerédi Blow-Up Lemma:

1. **Timestamped bad witnesses**: `BlowUpCfg.priorNbrs`, `BlowUpCfg.priorSlice`,
   `BlowUpCfg.sliceAt`, and `BlowUpCfg.isBadWitness`, with exact persistence once `w ∈ σ.dom` and
   exact one-step characterization when `w = nextVertex σ`.
2. **Product-bound induction (`expVal_all_badWitness_le`)**: for any 3-independent witness family
   `X ⊆ W_i` and neighbor selector `w`, the expectation that every `u ∈ X` suffers `isBadWitness`
   is at most `(ε₀ / δ₃) ^ #{u ∈ X | w u ∉ σ.dom}`.
3. **Union bound (`expVal_badEvent_lt_half`)**: summing over `i : Fin r`, `F ⊆ V i`, 3-independent
   `X ⊆ W_i \ S` of size `x`, and `w ∈ ∏ u : X, N_H(u)` bounds
   `expVal initState (ind badEvent) < 1 / 2`.
4. **Consequences of `¬ badEvent`**: via the post-`S` invariant `BlowUpCfg.PostSInv` and the
   timestamp-ordered first-bad-step extractor `exists_badWitness_of_sliceAt_lt`, proves both
   non-abortion (`not_aborted_of_not_badEvent`) and the medium-set Hall condition on leftover
   buffer vertices (`medium_hall_of_not_badEvent`).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-- Indicator function of a state predicate `P`, returning `1` if `P σ` holds and `0` otherwise. -/
noncomputable def stateInd {α β : Type*} (P : EmbedState α β → Prop) (σ : EmbedState α β) : ℝ :=
  @ite ℝ (P σ) (Classical.propDecidable _) 1 0

@[simp]
theorem stateInd_of_pos {α β : Type*} {P : EmbedState α β → Prop} {σ : EmbedState α β} (h : P σ) :
    stateInd P σ = 1 := by
  simp only [stateInd, h, ↓reduceIte]

@[simp]
theorem stateInd_of_neg {α β : Type*} {P : EmbedState α β → Prop} {σ : EmbedState α β}
    (h : ¬ P σ) : stateInd P σ = 0 := by
  simp only [stateInd, h, ↓reduceIte]

theorem stateInd_nonneg {α β : Type*} (P : EmbedState α β → Prop) (σ : EmbedState α β) :
    0 ≤ stateInd P σ := by
  by_cases h : P σ <;> simp [h]

theorem stateInd_le_one {α β : Type*} (P : EmbedState α β → Prop) (σ : EmbedState α β) :
    stateInd P σ ≤ 1 := by
  by_cases h : P σ <;> simp [h]

theorem stateInd_mono {α β : Type*} {P Q : EmbedState α β → Prop}
    (hPQ : ∀ σ, P σ → Q σ) (σ : EmbedState α β) :
    stateInd P σ ≤ stateInd Q σ := by
  by_cases hP : P σ
  · simp [hP, hPQ σ hP]
  · simp [hP, stateInd_nonneg]

/-- Embedded `H`-neighbors of `u` placed strictly before `w` according to `σ.stepNum`. -/
def priorNbrs {α β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (σ : EmbedState α β) (u w : β) : Finset β :=
  (H.neighborFinset u ∩ σ.dom).filter fun z ↦ σ.stepNum z < σ.stepNum w

/-- Subset of `F` adjacent in `G` to all `H`-neighbors of `u` embedded strictly before `w`. -/
def priorSlice {α β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β) [DecidableRel H.Adj]
    (σ : EmbedState α β) (F : Finset α) (u w : β) : Finset α :=
  F.filter fun a ↦ ∀ z ∈ priorNbrs H σ u w, G.Adj (σ.val z) a

/-- Subset of `F` adjacent in `G` to all `H`-neighbors of `u` embedded in `σ.dom`. -/
def sliceAt {α β : Type*} [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β) [DecidableRel H.Adj]
    (σ : EmbedState α β) (F : Finset α) (u : β) : Finset α :=
  F.filter fun a ↦ ∀ z ∈ H.neighborFinset u ∩ σ.dom, G.Adj (σ.val z) a

namespace BlowUpCfg

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
variable {r : ℕ} {R : SimpleGraph (Fin r)} {G : SimpleGraph α} [DecidableRel G.Adj]
variable {H : SimpleGraph β} [DecidableRel H.Adj]
variable (cfg : BlowUpCfg R G H)

/-! ### Section 1: Timestamped Bad Witnesses and Step Invariance -/

/-- Bad-witness predicate on a state `σ`: `w` has been embedded, the pre-`w` slice of `F` for `u`
had size at least `#(V (c u)) * ε₀`, and `σ.val w` has fewer than `(δ - ε₀)`-fraction neighbors
inside that pre-`w` slice. -/
def isBadWitness (σ : EmbedState α β) (F : Finset α) (u w : β) : Prop :=
  w ∈ σ.dom ∧
    (#(cfg.V (cfg.c u)) : ℝ) * cfg.ε₀ ≤ (#(priorSlice G H σ F u w) : ℝ) ∧
    (#(G.neighborFinset (σ.val w) ∩ priorSlice G H σ F u w) : ℝ) <
      (cfg.δ - cfg.ε₀) * (#(priorSlice G H σ F u w) : ℝ)

theorem priorNbrs_step_of_mem {σ : EmbedState α β} {x : α} {u w : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) (hw : w ∈ σ.dom) :
    priorNbrs H (cfg.step σ x) u w = priorNbrs H σ u w := by
  set v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have hwne : w ≠ v := fun h ↦ hvnot (h ▸ hw)
  have hwlt : σ.stepNum w < #σ.dom := hinv.stepNum_lt w hw
  ext z
  simp only [priorNbrs, mem_filter, mem_inter]
  simp only [step_dom, step_stepNum, mem_insert]
  rw [Function.update_of_ne hwne]
  constructor
  · rintro ⟨⟨hzu, rfl | hzdom⟩, hlt⟩
    · rw [Function.update_self] at hlt
      omega
    · have hzne : z ≠ v := fun h ↦ hvnot (h ▸ hzdom)
      rw [Function.update_of_ne hzne] at hlt
      exact ⟨⟨hzu, hzdom⟩, hlt⟩
  · rintro ⟨⟨hzu, hzdom⟩, hlt⟩
    have hzne : z ≠ v := fun h ↦ hvnot (h ▸ hzdom)
    rw [Function.update_of_ne hzne]
    exact ⟨⟨hzu, Or.inr hzdom⟩, hlt⟩

theorem priorSlice_step_of_mem {σ : EmbedState α β} {x : α} {F : Finset α} {u w : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) (hw : w ∈ σ.dom) :
    priorSlice G H (cfg.step σ x) F u w = priorSlice G H σ F u w := by
  set v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  ext a
  simp only [priorSlice, mem_filter]
  simp only [cfg.priorNbrs_step_of_mem hinv hnot hw, step_val]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  have hzdom : z ∈ σ.dom := (mem_inter.1 (mem_filter.1 hz).1).2
  have hzne : z ≠ v := fun h ↦ hvnot (h ▸ hzdom)
  rw [Function.update_of_ne hzne]

theorem isBadWitness_step_of_mem {σ : EmbedState α β} {x : α} {F : Finset α} {u w : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) (hw : w ∈ σ.dom) :
    cfg.isBadWitness (cfg.step σ x) F u w ↔ cfg.isBadWitness σ F u w := by
  have hvnot : cfg.nextVertex σ ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have hwne : w ≠ cfg.nextVertex σ := fun h ↦ hvnot (h ▸ hw)
  have hval : (cfg.step σ x).val w = σ.val w := by rw [step_val, Function.update_of_ne hwne]
  have hnb : G.neighborFinset ((cfg.step σ x).val w) = G.neighborFinset (σ.val w) := by
    ext a; simp only [mem_neighborFinset, hval]
  simp only [isBadWitness, step_dom, mem_insert, hw, or_true, true_and,
    cfg.priorSlice_step_of_mem hinv hnot hw, hnb]

theorem priorNbrs_step_self {σ : EmbedState α β} {x : α} {u : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) :
    priorNbrs H (cfg.step σ x) u (cfg.nextVertex σ) = H.neighborFinset u ∩ σ.dom := by
  set v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  ext z
  simp only [priorNbrs, mem_filter, mem_inter]
  simp only [step_dom, step_stepNum, mem_insert]
  rw [Function.update_self]
  constructor
  · rintro ⟨⟨hzu, rfl | hzdom⟩, hlt⟩
    · rw [Function.update_self] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact ⟨hzu, hzdom⟩
  · rintro ⟨hzu, hzdom⟩
    have hzne : z ≠ v := fun h ↦ hvnot (h ▸ hzdom)
    refine ⟨⟨hzu, Or.inr hzdom⟩, ?_⟩
    rw [Function.update_of_ne hzne]
    exact hinv.stepNum_lt z hzdom

theorem priorSlice_step_self {σ : EmbedState α β} {x : α} {F : Finset α} {u : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) :
    priorSlice G H (cfg.step σ x) F u (cfg.nextVertex σ) = sliceAt G H σ F u := by
  have hvnot : cfg.nextVertex σ ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  ext a
  simp only [priorSlice, sliceAt, mem_filter]
  simp only [cfg.priorNbrs_step_self hinv hnot, step_val]
  refine and_congr_right fun _ ↦ forall₂_congr fun z hz ↦ ?_
  have hzdom : z ∈ σ.dom := (mem_inter.1 hz).2
  have hzne : z ≠ cfg.nextVertex σ := fun h ↦ hvnot (h ▸ hzdom)
  rw [Function.update_of_ne hzne]

theorem isBadWitness_step_self {σ : EmbedState α β} {x : α} {F : Finset α} {u : β}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ) :
    cfg.isBadWitness (cfg.step σ x) F u (cfg.nextVertex σ) ↔
      (#(cfg.V (cfg.c u)) : ℝ) * cfg.ε₀ ≤ (#(sliceAt G H σ F u) : ℝ) ∧
      (#(G.neighborFinset x ∩ sliceAt G H σ F u) : ℝ) <
        (cfg.δ - cfg.ε₀) * (#(sliceAt G H σ F u) : ℝ) := by
  have hval : (cfg.step σ x).val (cfg.nextVertex σ) = x := by rw [step_val, Function.update_self]
  have hnb : G.neighborFinset ((cfg.step σ x).val (cfg.nextVertex σ)) = G.neighborFinset x := by
    ext a; simp only [mem_neighborFinset, hval]
  simp only [isBadWitness, step_dom, mem_insert_self, true_and,
    cfg.priorSlice_step_self hinv hnot, hnb]

/-! ### Section 2: Product Expectation Bound and Union Bound for `badEvent` -/

theorem expVal_eq_zero_of_not_badWitness {σ : EmbedState α β} {F : Finset α} {u w : β}
    (hinv : cfg.EmbedInv σ) (hw : w ∈ σ.dom) (hnotbad : ¬ cfg.isBadWitness σ F u w)
    {f : EmbedState α β → ℝ} (hf : ∀ τ, ¬ cfg.isBadWitness τ F u w → f τ = 0) :
    cfg.expVal σ f = 0 := by
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hh : cfg.isHalted σ
    · rw [cfg.expVal_of_halted hh, hf σ hnotbad]
    · rw [cfg.expVal_of_not_halted hinv hh]
      have hsum : ∑ x ∈ cfg.goodChoices σ (cfg.nextVertex σ), cfg.expVal (cfg.step σ x) f = 0 := by
        refine sum_eq_zero fun x hx ↦ ?_
        have hnotbad' : ¬ cfg.isBadWitness (cfg.step σ x) F u w := by
          rwa [cfg.isBadWitness_step_of_mem hinv hh hw]
        exact ih _ (hn ▸ cfg.step_rem_lt hh x) (cfg.embedInv_step hinv hh hx)
          (mem_insert_of_mem hw) hnotbad' rfl
      rw [hsum, zero_div]

/-- Backward-induction product bound: for a 3-independent subset `X ⊆ W_i` and neighbor selector
`w`, the probability that every `u ∈ X` suffers `isBadWitness` relative to `F ⊆ V i` is at most
`(ε₀ / δ₃) ^ #{u ∈ X | w u ∉ σ.dom}`. -/
theorem expVal_all_badWitness_le {i : Fin r} {F : Finset α} (hF : F ⊆ cfg.V i)
    {X : Finset β} (hXcol : ∀ u ∈ X, cfg.c u = i)
    (hXsep : ∀ u₁ ∈ X, ∀ u₂ ∈ X, u₁ ≠ u₂ → u₂ ∉ H.closedBall2 u₁)
    {w : β → β} (hw : ∀ u ∈ X, w u ∈ H.neighborFinset u)
    {σ : EmbedState α β} (hinv : cfg.EmbedInv σ) :
    cfg.expVal σ (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u)) ≤
      (cfg.ε₀ / cfg.δ₃) ^ #(X.filter fun u ↦ w u ∉ σ.dom) := by
  have hrat_nonneg : 0 ≤ cfg.ε₀ / cfg.δ₃ := div_nonneg cfg.hε₀0.le cfg.hδ₃0.le
  have hwinj : ∀ u₁ ∈ X, ∀ u₂ ∈ X, w u₁ = w u₂ → u₁ = u₂ := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have hadj₁ : H.Adj u₁ (w u₁) := (mem_neighborFinset H u₁ _).1 (hw u₁ hu₁)
    have hadj₂ : H.Adj (w u₁) u₂ := by
      rw [heq]
      exact ((mem_neighborFinset H u₂ _).1 (hw u₂ hu₂)).symm
    exact hXsep u₁ hu₁ u₂ hu₂ hne (mem_closedBall2_iff.2 (Or.inr (Or.inr ⟨w u₁, hadj₁, hadj₂⟩)))
  induction hn : Fintype.card β - #σ.dom using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    set U := X.filter fun u ↦ w u ∉ σ.dom
    by_cases hh : cfg.isHalted σ
    · rw [cfg.expVal_of_halted hh]
      by_cases hU : U.Nonempty
      · rcases hU with ⟨u, huU⟩
        rcases mem_filter.1 huU with ⟨huX, hwunot⟩
        have hneg : ¬ ∀ z ∈ X, cfg.isBadWitness σ F z (w z) :=
          fun hall ↦ hwunot (hall u huX).1
        rw [stateInd_of_neg hneg]
        exact pow_nonneg hrat_nonneg _
      · rw [not_nonempty_iff_eq_empty.1 hU, card_empty, pow_zero]
        exact stateInd_le_one _ _
    · rw [cfg.expVal_of_not_halted hinv hh]
      set v := cfg.nextVertex σ
      set Gσ := cfg.goodChoices σ v
      have hGne : Gσ.Nonempty := cfg.goodChoices_nonempty hinv hh
      have hGpos : (0 : ℝ) < (#Gσ : ℝ) := Nat.cast_pos.2 hGne.card_pos
      by_cases hhit : ∃ u₀ ∈ U, w u₀ = v
      · rcases hhit with ⟨u₀, hu₀U, hwu₀⟩
        have hu₀X : u₀ ∈ X := (mem_filter.1 hu₀U).1
        have hUcard : #U = #(U.erase u₀) + 1 := (card_erase_add_one hu₀U).symm
        have hfilt_step : ∀ x : α,
            (X.filter fun u ↦ w u ∉ (cfg.step σ x).dom) = U.erase u₀ := by
          intro x
          ext u
          simp only [U, step_dom, mem_filter, mem_erase, mem_insert, not_or]
          constructor
          · rintro ⟨huX, hne_v, hnotdom⟩
            exact ⟨fun h ↦ hne_v (h ▸ hwu₀), huX, hnotdom⟩
          · rintro ⟨hne_u₀, huX, hnotdom⟩
            exact ⟨huX, fun h ↦ hne_u₀ (hwinj u huX u₀ hu₀X (h.trans hwu₀.symm)), hnotdom⟩
        set badX := @Finset.filter α
          (fun x ↦ cfg.isBadWitness (cfg.step σ x) F u₀ v) (Classical.decPred _) Gσ
        have hsum_le : ∑ x ∈ Gσ,
            cfg.expVal (cfg.step σ x) (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u)) ≤
            (#badX : ℝ) * (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀) := by
          calc
            ∑ x ∈ Gσ, cfg.expVal (cfg.step σ x)
                (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u))
                ≤ ∑ x ∈ Gσ, if x ∈ badX then (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀) else 0 := by
              refine sum_le_sum fun x hx ↦ ?_
              by_cases hxb : x ∈ badX
              · simp only [hxb, ↓reduceIte]
                have hih := ih _ (hn ▸ cfg.step_rem_lt hh x) (cfg.embedInv_step hinv hh hx) rfl
                rwa [hfilt_step x] at hih
              · simp only [hxb, ↓reduceIte]
                have hnotb : ¬ cfg.isBadWitness (cfg.step σ x) F u₀ v := fun hb ↦
                  hxb ((@mem_filter _ _ (Classical.decPred _) _ _).2 ⟨hx, hb⟩)
                have hzero := cfg.expVal_eq_zero_of_not_badWitness
                  (cfg.embedInv_step hinv hh hx) (by simp [v]) hnotb
                  (f := stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u))
                  (fun τ hτ ↦ stateInd_of_neg fun hall ↦ hτ (hwu₀ ▸ hall u₀ hu₀X))
                linarith
            _ = (#badX : ℝ) * (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀) := by
              rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
              have hinter : Gσ.filter (fun x ↦ x ∈ badX) = badX :=
                filter_mem_eq_inter.trans
                  (inter_eq_right.2 (@filter_subset _ _ (Classical.decPred _) _))
              rw [hinter]
        have hbad_le : (#badX : ℝ) ≤ (#(cfg.V (cfg.c v)) : ℝ) * cfg.ε₀ := by
          by_cases hsz : (#(cfg.V i) : ℝ) * cfg.ε₀ ≤ (#(sliceAt G H σ F u₀) : ℝ)
          · have hadj_uv : H.Adj u₀ v := by
              rw [← hwu₀]; exact (mem_neighborFinset H u₀ _).1 (hw u₀ hu₀X)
            have hRadj : R.Adj (cfg.c v) i := by
              rw [← hXcol u₀ hu₀X]; exact cfg.c.map_rel hadj_uv.symm
            have hsr := cfg.hsr (cfg.c v) i hRadj
            have hsubV : sliceAt G H σ F u₀ ⊆ cfg.V i := (filter_subset _ _).trans hF
            have hbad_sub : badX ⊆ (cfg.V (cfg.c v)).filter fun a ↦
                (#(G.neighborFinset a ∩ sliceAt G H σ F u₀) : ℝ) <
                  (cfg.δ - cfg.ε₀) * (#(sliceAt G H σ F u₀) : ℝ) := by
              intro x hx
              have hxG : x ∈ Gσ := (@mem_filter _ _ (Classical.decPred _) _ _).1 hx |>.1
              have hxb : cfg.isBadWitness (cfg.step σ x) F u₀ v :=
                (@mem_filter _ _ (Classical.decPred _) _ _).1 hx |>.2
              have hxV : x ∈ cfg.V (cfg.c v) :=
                cfg.availCand_subset_V σ v (cfg.goodChoices_subset_availCand σ v hxG)
              exact mem_filter.2 ⟨hxV, (cfg.isBadWitness_step_self hinv hh).1 hxb |>.2⟩
            exact (Nat.cast_le.2 (card_le_card hbad_sub)).trans
              (hsr.card_bad_neighbors_lt (cfg.hVne (cfg.c v)) (cfg.hVne i) hsubV hsz).le
          · have hemp : badX = ∅ := by
              rw [eq_empty_iff_forall_notMem]
              intro x hx
              have hxb := (@mem_filter _ _ (Classical.decPred _) _ _).1 hx |>.2
              have hge := (cfg.isBadWitness_step_self hinv hh).1 hxb |>.1
              rw [hXcol u₀ hu₀X] at hge
              exact hsz hge
            rw [hemp, card_empty, Nat.cast_zero]
            exact mul_nonneg (Nat.cast_nonneg _) cfg.hε₀0.le
        have hGge : cfg.δ₃ * (#(cfg.V (cfg.c v)) : ℝ) ≤ (#Gσ : ℝ) :=
          cfg.card_goodChoices_ge hinv hh
        have hratio : (#badX : ℝ) / (#Gσ : ℝ) ≤ cfg.ε₀ / cfg.δ₃ := by
          rw [div_le_div_iff₀ hGpos cfg.hδ₃0]
          nlinarith [cfg.hδ₃0, cfg.hε₀0]
        calc
          (∑ x ∈ Gσ, cfg.expVal (cfg.step σ x)
              (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u))) / (#Gσ : ℝ)
              ≤ ((#badX : ℝ) * (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀)) / (#Gσ : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hGpos.le
          _ = ((#badX : ℝ) / (#Gσ : ℝ)) * (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀) := by ring
          _ ≤ (cfg.ε₀ / cfg.δ₃) * (cfg.ε₀ / cfg.δ₃) ^ #(U.erase u₀) :=
            mul_le_mul_of_nonneg_right hratio (pow_nonneg hrat_nonneg _)
          _ = (cfg.ε₀ / cfg.δ₃) ^ #U := by rw [hUcard, pow_succ']
      · push Not at hhit
        have hfilt_eq : ∀ x : α, (X.filter fun u ↦ w u ∉ (cfg.step σ x).dom) = U := by
          intro x
          ext u
          simp only [U, step_dom, mem_filter, mem_insert, not_or]
          constructor
          · rintro ⟨huX, _, hnotdom⟩; exact ⟨huX, hnotdom⟩
          · rintro ⟨huX, hnotdom⟩
            exact ⟨huX, hhit u (mem_filter.2 ⟨huX, hnotdom⟩), hnotdom⟩
        have hsum_le : ∑ x ∈ Gσ,
            cfg.expVal (cfg.step σ x) (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u)) ≤
            ∑ _x ∈ Gσ, (cfg.ε₀ / cfg.δ₃) ^ #U := by
          refine sum_le_sum fun x hx ↦ ?_
          have hih := ih _ (hn ▸ cfg.step_rem_lt hh x) (cfg.embedInv_step hinv hh hx) rfl
          rwa [hfilt_eq x] at hih
        calc
          (∑ x ∈ Gσ, cfg.expVal (cfg.step σ x)
              (stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (w u))) / (#Gσ : ℝ)
              ≤ (∑ _x ∈ Gσ, (cfg.ε₀ / cfg.δ₃) ^ #U) / (#Gσ : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hGpos.le
          _ = (cfg.ε₀ / cfg.δ₃) ^ #U := by
            rw [sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hGpos.ne']

/-- Master bad event parametrized by witness set size `x`: some cluster `i`, subset `F ⊆ V i`,
3-independent set `X ⊆ W_i \ S` of size `x`, and neighbor selector `w : β → β` all suffer
`isBadWitness`. -/
def badEvent (x : ℕ) (σ : EmbedState α β) : Prop :=
  ∃ i : Fin r, ∃ F : Finset α, F ⊆ cfg.V i ∧
    ∃ X : Finset β, X ⊆ univ.filter (fun u ↦ cfg.c u = i) ∧
      Disjoint X cfg.S ∧ #X = x ∧
      (∀ u₁ ∈ X, ∀ u₂ ∈ X, u₁ ≠ u₂ → u₂ ∉ H.closedBall2 u₁) ∧
      ∃ w : β → β, (∀ u ∈ X, w u ∈ H.neighborFinset u) ∧
        ∀ u ∈ X, cfg.isBadWitness σ F u (w u)

/-- Union bound over all clusters `i`, subsets `F ⊆ V i`, 3-independent sets `X ⊆ W_i \ S` of
size `x`, and neighbor selectors `w ∈ ∏ u : X, N_H(u)`:
`expVal initState (ind (badEvent x)) < 1 / 2`. -/
theorem expVal_badEvent_lt_half {M x : ℕ}
    (hM : ∀ i : Fin r, 2 * #(cfg.V i) ≤ M * x)
    (hε_union : (2 : ℝ) ^ M * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ≤ 1 / 2)
    (hr_pow : 2 * (r : ℝ) < (2 : ℝ) ^ x) :
    cfg.expVal cfg.initState (stateInd (cfg.badEvent x)) < 1 / 2 := by
  classical
  let Wset : Fin r → Finset β := fun i ↦ univ.filter fun u ↦ cfg.c u = i
  let Xfam : Fin r → Finset (Finset β) := fun i ↦
    ((Wset i).powersetCard x).filter fun X ↦
      Disjoint X cfg.S ∧ ∀ u₁ ∈ X, ∀ u₂ ∈ X, u₁ ≠ u₂ → u₂ ∉ H.closedBall2 u₁
  let pairBad (F : Finset α) (X : Finset β) (τ : EmbedState α β) : Prop :=
    ∃ w : β → β, (∀ u ∈ X, w u ∈ H.neighborFinset u) ∧
      ∀ u ∈ X, cfg.isBadWitness τ F u (w u)
  let clusterBad (i : Fin r) (τ : EmbedState α β) : Prop :=
    ∃ F ∈ (cfg.V i).powerset, ∃ X ∈ Xfam i, pairBad F X τ
  have hpair : ∀ (i : Fin r), ∀ F ∈ (cfg.V i).powerset, ∀ X ∈ Xfam i,
      cfg.expVal cfg.initState (stateInd (pairBad F X)) ≤
        ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x := by
    intro i F hF X hX
    have hFsub : F ⊆ cfg.V i := mem_powerset.1 hF
    rcases mem_filter.1 hX with ⟨hXpc, _, hXsep⟩
    rcases mem_powersetCard.1 hXpc with ⟨hXW, hXcard⟩
    have hXcol : ∀ u ∈ X, cfg.c u = i := fun u hu ↦ (mem_filter.1 (hXW hu)).2
    let extW (g : ∀ u : X, β) : β → β := fun u ↦ if h : u ∈ X then g ⟨u, h⟩ else u
    let term (g : ∀ u : X, β) : EmbedState α β → ℝ :=
      stateInd fun τ ↦ ∀ u ∈ X, cfg.isBadWitness τ F u (extW g u)
    let piSet := Fintype.piFinset (fun u : X ↦ H.neighborFinset u.val)
    have hpt : ∀ τ, stateInd (pairBad F X) τ ≤ ∑ g ∈ piSet, term g τ := by
      intro τ
      by_cases hp : pairBad F X τ
      · rw [stateInd_of_pos hp]
        rcases hp with ⟨w, hw, hwbad⟩
        let g0 : ∀ u : X, β := fun u ↦ w u.val
        have hg0 : g0 ∈ piSet := Fintype.mem_piFinset.2 fun u ↦ hw u.val u.property
        have hterm1 : term g0 τ = 1 := by
          refine stateInd_of_pos fun u hu ↦ ?_
          have heq : extW g0 u = w u := by simp [extW, hu, g0]
          rw [heq]; exact hwbad u hu
        rw [← hterm1]
        exact single_le_sum (f := fun g ↦ term g τ) (fun g _ ↦ stateInd_nonneg _ _) hg0
      · rw [stateInd_of_neg hp]
        exact sum_nonneg fun _ _ ↦ stateInd_nonneg _ _
    have hterm_le : ∀ g ∈ piSet, cfg.expVal cfg.initState (term g) ≤ (cfg.ε₀ / cfg.δ₃) ^ x := by
      intro g hg
      have hw : ∀ u ∈ X, extW g u ∈ H.neighborFinset u := by
        intro u hu
        simp only [extW, hu, ↓reduceDIte]
        exact (Fintype.mem_piFinset.1 hg) ⟨u, hu⟩
      have hb := cfg.expVal_all_badWitness_le hFsub hXcol hXsep hw cfg.embedInv_init
      have hfilt : (X.filter fun u ↦ extW g u ∉ cfg.initState.dom) = X := by
        simp [initState_dom]
      rwa [hfilt, hXcard] at hb
    have hpi_card : (#piSet : ℝ) ≤ (cfg.Δ : ℝ) ^ x := by
      have h1 : #piSet ≤ cfg.Δ ^ x := by
        rw [Fintype.card_piFinset]
        calc
          ∏ u : X, #(H.neighborFinset u.val) ≤ ∏ _u : X, cfg.Δ :=
            prod_le_prod fun u _ ↦ cfg.hΔ u.val
          _ = cfg.Δ ^ Fintype.card X := by rw [prod_const, card_univ]
          _ = cfg.Δ ^ x := by rw [Fintype.card_coe, hXcard]
      exact_mod_cast h1
    calc
      cfg.expVal cfg.initState (stateInd (pairBad F X))
          ≤ cfg.expVal cfg.initState (fun τ ↦ ∑ g ∈ piSet, term g τ) := cfg.expVal_mono _ hpt
      _ = ∑ g ∈ piSet, cfg.expVal cfg.initState (term g) := cfg.expVal_sum _ _ _
      _ ≤ ∑ _g ∈ piSet, (cfg.ε₀ / cfg.δ₃) ^ x := sum_le_sum hterm_le
      _ = (#piSet : ℝ) * (cfg.ε₀ / cfg.δ₃) ^ x := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (cfg.Δ : ℝ) ^ x * (cfg.ε₀ / cfg.δ₃) ^ x :=
        mul_le_mul_of_nonneg_right hpi_card (pow_nonneg (div_nonneg cfg.hε₀0.le cfg.hδ₃0.le) _)
      _ = ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x := by rw [← mul_pow, mul_div_assoc]
  have hcluster : ∀ i : Fin r,
      cfg.expVal cfg.initState (stateInd (clusterBad i)) ≤ (1 / 2 : ℝ) ^ x := by
    intro i
    have hpt : ∀ τ, stateInd (clusterBad i) τ ≤
        ∑ F ∈ (cfg.V i).powerset, ∑ X ∈ Xfam i, stateInd (pairBad F X) τ := by
      intro τ
      by_cases hc : clusterBad i τ
      · rw [stateInd_of_pos hc]
        rcases hc with ⟨F, hF, X, hX, hp⟩
        calc
          (1 : ℝ) = stateInd (pairBad F X) τ := (stateInd_of_pos hp).symm
          _ ≤ ∑ X' ∈ Xfam i, stateInd (pairBad F X') τ :=
            single_le_sum (fun _ _ ↦ stateInd_nonneg _ _) hX
          _ ≤ ∑ F' ∈ (cfg.V i).powerset, ∑ X' ∈ Xfam i, stateInd (pairBad F' X') τ :=
            single_le_sum (fun _ _ ↦ sum_nonneg fun _ _ ↦ stateInd_nonneg _ _) hF
      · rw [stateInd_of_neg hc]
        exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ stateInd_nonneg _ _
    have hXfam_card : (#(Xfam i) : ℝ) ≤ (2 : ℝ) ^ #(cfg.V i) := by
      have h1 : #(Xfam i) ≤ 2 ^ #(cfg.V i) := by
        calc
          #(Xfam i) ≤ #((Wset i).powersetCard x) := card_le_card (filter_subset _ _)
          _ ≤ #((Wset i).powerset) :=
            card_le_card fun X hX ↦ mem_powerset.2 (mem_powersetCard.1 hX).1
          _ = 2 ^ #(Wset i) := card_powerset _
          _ = 2 ^ #(cfg.V i) := by rw [cfg.hcard i]
      exact_mod_cast h1
    have hpow_le : (2 : ℝ) ^ #(cfg.V i) * (2 : ℝ) ^ #(cfg.V i) ≤ ((2 : ℝ) ^ M) ^ x := by
      rw [← pow_add, ← two_mul, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (hM i)
    have hbase_nonneg : 0 ≤ (cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃ :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) cfg.hε₀0.le) cfg.hδ₃0.le
    calc
      cfg.expVal cfg.initState (stateInd (clusterBad i))
          ≤ cfg.expVal cfg.initState (fun τ ↦
              ∑ F ∈ (cfg.V i).powerset, ∑ X ∈ Xfam i, stateInd (pairBad F X) τ) :=
        cfg.expVal_mono _ hpt
      _ = ∑ F ∈ (cfg.V i).powerset, ∑ X ∈ Xfam i,
            cfg.expVal cfg.initState (stateInd (pairBad F X)) := by
        rw [cfg.expVal_sum]
        exact sum_congr rfl fun F _ ↦ cfg.expVal_sum _ _ _
      _ ≤ ∑ _F ∈ (cfg.V i).powerset, ∑ _X ∈ Xfam i, ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x :=
        sum_le_sum fun F hF ↦ sum_le_sum fun X hX ↦ hpair i F hF X hX
      _ = (#((cfg.V i).powerset) : ℝ) *
            ((#(Xfam i) : ℝ) * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x) := by
        simp [sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ #(cfg.V i) * ((#(Xfam i) : ℝ) * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x) := by
        rw [card_powerset]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ #(cfg.V i) * ((2 : ℝ) ^ #(cfg.V i) * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hXfam_card (pow_nonneg hbase_nonneg _)) (by positivity)
      _ = ((2 : ℝ) ^ #(cfg.V i) * (2 : ℝ) ^ #(cfg.V i)) * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x := by
        ring
      _ ≤ ((2 : ℝ) ^ M) ^ x * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃) ^ x :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hbase_nonneg _)
      _ = ((2 : ℝ) ^ M * ((cfg.Δ : ℝ) * cfg.ε₀ / cfg.δ₃)) ^ x := (mul_pow _ _ _).symm
      _ ≤ (1 / 2 : ℝ) ^ x :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) hbase_nonneg) hε_union x
  have hpt_top : ∀ τ, stateInd (cfg.badEvent x) τ ≤ ∑ i : Fin r, stateInd (clusterBad i) τ := by
    intro τ
    by_cases hbad : cfg.badEvent x τ
    · rw [stateInd_of_pos hbad]
      rcases hbad with ⟨i, F, hF, X, hXW, hXS, hXcard, hXsep, w, hw, hwbad⟩
      have hci : clusterBad i τ :=
        ⟨F, mem_powerset.2 hF, X, mem_filter.2 ⟨mem_powersetCard.2 ⟨hXW, hXcard⟩, hXS, hXsep⟩,
          w, hw, hwbad⟩
      rw [← stateInd_of_pos hci]
      exact single_le_sum (fun _ _ ↦ stateInd_nonneg _ _) (mem_univ i)
    · rw [stateInd_of_neg hbad]
      exact sum_nonneg fun _ _ ↦ stateInd_nonneg _ _
  have hlt_half : (r : ℝ) * (1 / 2 : ℝ) ^ x < 1 / 2 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
    have h1 : (r : ℝ) * (1 / 2 : ℝ) ^ x = (r : ℝ) / (2 : ℝ) ^ x := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [h1, div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  calc
    cfg.expVal cfg.initState (stateInd (cfg.badEvent x))
        ≤ cfg.expVal cfg.initState (fun τ ↦ ∑ i : Fin r, stateInd (clusterBad i) τ) :=
      cfg.expVal_mono _ hpt_top
    _ = ∑ i : Fin r, cfg.expVal cfg.initState (stateInd (clusterBad i)) := cfg.expVal_sum _ _ _
    _ ≤ ∑ _i : Fin r, (1 / 2 : ℝ) ^ x := sum_le_sum fun i _ ↦ hcluster i
    _ = (r : ℝ) * (1 / 2 : ℝ) ^ x := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < 1 / 2 := hlt_half

/-! ### Section 3: Deterministic Consequences of `¬ badEvent` -/

/-- If `sliceAt G H σ F u` shrinks below `(δ - ε₀)^Δ * #F` while
`(δ - ε₀)^Δ * #F ≥ #(V (c u)) * ε₀`, then some embedded neighbor `w ∈ N_H(u) ∩ σ.dom` witnesses
`isBadWitness σ F u w`. -/
theorem exists_badWitness_of_sliceAt_lt {σ : EmbedState α β} (hinv : cfg.EmbedInv σ)
    {u : β} {F : Finset α}
    (hFge : (#(cfg.V (cfg.c u)) : ℝ) * cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ))
    (hsmall : (#(sliceAt G H σ F u) : ℝ) < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ)) :
    ∃ w ∈ H.neighborFinset u ∩ σ.dom, cfg.isBadWitness σ F u w := by
  set N := H.neighborFinset u ∩ σ.dom
  have hinjN : Set.InjOn σ.stepNum (N : Set β) :=
    hinv.stepNum_inj.mono (by intro z hz; exact (mem_inter.1 hz).2)
  have hNle : #N ≤ cfg.Δ := (card_le_card inter_subset_left).trans (cfg.hΔ u)
  have hde_pos : 0 < cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hde1 : cfg.δ - cfg.ε₀ ≤ 1 := by linarith [cfg.hδ1, cfg.hε₀0]
  have hpow_le : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ (cfg.δ - cfg.ε₀) ^ #N :=
    pow_le_pow_of_le_one hde_pos.le hde1 hNle
  have hslice_eq : @Finset.filter α (fun a ↦ ∀ z ∈ N, G.Adj (σ.val z) a)
      (fun _ ↦ Finset.decidableDforallFinset) F = sliceAt G H σ F u := by
    ext a
    simp only [sliceAt, N, mem_filter]
  have hlt_step : (#(@Finset.filter α (fun a ↦ ∀ z ∈ N, G.Adj (σ.val z) a)
      (fun _ ↦ Finset.decidableDforallFinset) F) : ℝ) <
      (cfg.δ - cfg.ε₀) ^ #N * (#F : ℝ) := by
    rw [hslice_eq]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  obtain ⟨w, hwN, hpref_ge, hbad_w⟩ := exists_first_bad_step_finset F N σ.stepNum hinjN
    (fun z a ↦ G.Adj (σ.val z) a) hde_pos hlt_step
  let P := N.filter fun z ↦ σ.stepNum z < σ.stepNum w
  let Fprev := @Finset.filter α (fun a ↦ ∀ z ∈ P, G.Adj (σ.val z) a)
    (fun _ ↦ Finset.decidableDforallFinset) F
  have hP_eq : P = priorNbrs H σ u w := rfl
  have hFprev_eq : Fprev = priorSlice G H σ F u w := by
    ext a
    simp only [Fprev, P, priorSlice, priorNbrs, N, mem_filter]
  have hbad_eq : Fprev.filter (fun a ↦ G.Adj (σ.val w) a) =
      G.neighborFinset (σ.val w) ∩ priorSlice G H σ F u w := by
    rw [hFprev_eq]
    ext a
    simp only [mem_filter, mem_inter, mem_neighborFinset, and_comm]
  have hpref_ge' : (cfg.δ - cfg.ε₀) ^ #(priorNbrs H σ u w) * (#F : ℝ) ≤
      (#(priorSlice G H σ F u w) : ℝ) := by
    rwa [← hP_eq, ← hFprev_eq]
  have hbad_w' : (#(G.neighborFinset (σ.val w) ∩ priorSlice G H σ F u w) : ℝ) <
      (cfg.δ - cfg.ε₀) * (#(priorSlice G H σ F u w) : ℝ) := by
    rwa [← hbad_eq, ← hFprev_eq]
  have hPle : #(priorNbrs H σ u w) ≤ cfg.Δ := (card_le_card (filter_subset _ _)).trans hNle
  have hpow_P : (cfg.δ - cfg.ε₀) ^ cfg.Δ ≤ (cfg.δ - cfg.ε₀) ^ #(priorNbrs H σ u w) :=
    pow_le_pow_of_le_one hde_pos.le hde1 hPle
  refine ⟨w, hwN, (mem_inter.1 hwN).2, ?_, hbad_w'⟩
  exact hFge.trans ((mul_le_mul_of_nonneg_right hpow_P (Nat.cast_nonneg _)).trans hpref_ge')

/-- Post-`S` invariant preserved at every step once `S` has been embedded with empty queue. -/
structure PostSInv (σ : EmbedState α β) : Prop where
  S_sub : cfg.S ⊆ σ.dom
  Q_disj_S : Disjoint σ.enteredQ cfg.S
  dom_B0_le : #(σ.dom ∩ cfg.B0) ≤ cfg.q
  Q_slice_lt : ∀ u ∈ σ.enteredQ,
    (#(sliceAt G H σ (cfg.freeCluster σ (cfg.c u)) u) : ℝ) <
      cfg.δ₁ * (#(cfg.V (cfg.c u)) : ℝ)

theorem postSInv_of_prefix {σ : EmbedState α β} {k : ℕ}
    (hQ : σ.enteredQ = ∅) (hdom : σ.dom = (cfg.order.take k).toFinset)
    (hkS : cfg.sList.length ≤ k) : cfg.PostSInv σ := by
  have hSsub : cfg.S ⊆ σ.dom := by
    intro w hw
    rw [hdom, List.mem_toFinset]
    have htake : cfg.sList ⊆ cfg.order.take k := by
      intro z hz
      rw [cfg.order_def, List.append_assoc, List.take_append, List.take_of_length_le hkS]
      exact List.mem_append_left _ hz
    exact htake ((cfg.hsList_mem w).2 hw)
  have hdomB0 : σ.dom ∩ cfg.B0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro u hu
    rcases mem_inter.1 hu with ⟨hudom, huB⟩
    rw [hdom, List.mem_toFinset] at hudom
    exact cfg.mem_order_iff.1 (List.mem_of_mem_take hudom) huB
  refine ⟨hSsub, by simp [hQ], by simp [hdomB0], by simp [hQ]⟩

theorem postSInv_step {σ : EmbedState α β} {x : α}
    (hinv : cfg.EmbedInv σ) (hnot : ¬ cfg.isHalted σ)
    (hpost : cfg.PostSInv σ) :
    cfg.PostSInv (cfg.step σ x) := by
  set v := cfg.nextVertex σ
  have hvnot : v ∉ σ.dom := cfg.nextVertex_notMem_dom hnot
  have hQlt : #σ.enteredQ < cfg.q := Nat.lt_of_not_ge fun h ↦ hnot (Or.inl h)
  have hSsub' : cfg.S ⊆ (cfg.step σ x).dom := hpost.S_sub.trans (subset_insert _ _)
  have hQdisj' : Disjoint (cfg.step σ x).enteredQ cfg.S := by
    rw [Finset.disjoint_left]
    intro u huQ' huS
    rcases cfg.mem_step_enteredQ_iff.1 huQ' with huQ | ⟨hunotdom, _⟩
    · exact Finset.disjoint_left.1 hpost.Q_disj_S huQ huS
    · exact hunotdom (hSsub' huS)
  have hdomB0_sub : (cfg.step σ x).dom ∩ cfg.B0 ⊆ σ.enteredQ := by
    intro u hu
    rcases mem_inter.1 hu with ⟨hudom, huB⟩
    rcases mem_insert.1 hudom with rfl | hudom
    · by_cases hq : σ.activeQ.Nonempty
      · exact (mem_sdiff.1 (cfg.nextVertex_mem_activeQ hq)).1
      · exact absurd huB (mem_sdiff.1 (mem_sdiff.1 (cfg.nextVertex_mem_remOrder hnot hq)).1).2
    · exact hinv.buf_sub_Q (mem_inter.2 ⟨hudom, huB⟩)
  refine ⟨hSsub', hQdisj', (card_le_card hdomB0_sub).trans hQlt.le, ?_⟩
  intro u huQ'
  rcases cfg.mem_step_enteredQ_iff.1 huQ' with huQ | ⟨hunotdom, hlt⟩
  · have hsub : sliceAt G H (cfg.step σ x) (cfg.freeCluster (cfg.step σ x) (cfg.c u)) u ⊆
        sliceAt G H σ (cfg.freeCluster σ (cfg.c u)) u := by
      intro a ha
      rcases mem_filter.1 ha with ⟨hafree', hall'⟩
      have hafree : a ∈ cfg.freeCluster σ (cfg.c u) := by
        rw [cfg.freeCluster_step_eq hvnot] at hafree'
        exact mem_of_mem_erase hafree'
      refine mem_filter.2 ⟨hafree, fun z hz ↦ ?_⟩
      rcases mem_inter.1 hz with ⟨hzu, hzdom⟩
      have hzne : z ≠ v := fun h ↦ hvnot (h ▸ hzdom)
      have h1 := hall' z (mem_inter.2 ⟨hzu, mem_insert_of_mem hzdom⟩)
      rw [step_val, Function.update_of_ne hzne] at h1
      exact h1
    exact (Nat.cast_le.2 (card_le_card hsub)).trans_lt (hpost.Q_slice_lt u huQ)
  · have huNotS : u ∉ cfg.S := fun h ↦ hunotdom (hSsub' h)
    have hinit : cfg.initCand u = cfg.V (cfg.c u) := cfg.initCand_of_notMem huNotS
    have heq : sliceAt G H (cfg.step σ x) (cfg.freeCluster (cfg.step σ x) (cfg.c u)) u =
        cfg.availCand (cfg.step σ x) u := by
      ext a
      simp only [sliceAt, cfg.mem_availCand_iff, cfg.mem_cand_iff, cfg.mem_freeCluster_iff,
        hinit, mem_filter]
      tauto
    rw [heq]
    exact hlt

/-- Exact cardinality identity: unused vertices in cluster `i` equal unembedded vertices of `H`
colored `i`. -/
theorem card_freeCluster_eq_card_unembedded {σ : EmbedState α β} (hinv : cfg.EmbedInv σ)
    (i : Fin r) :
    #(cfg.freeCluster σ i) = #((univ.filter fun u : β ↦ cfg.c u = i) \ σ.dom) := by
  have himg_eq : cfg.V i ∩ σ.dom.image σ.val =
      (σ.dom.filter fun u ↦ cfg.c u = i).image σ.val := by
    ext a
    simp only [mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨haV, u, hudom, rfl⟩
      have huV : σ.val u ∈ cfg.V (cfg.c u) := cfg.initCand_subset u (hinv.mem_initCand u hudom)
      have hcu : cfg.c u = i := by
        by_contra hne
        exact Finset.disjoint_left.1 (cfg.hdisj _ _ hne) huV haV
      exact ⟨u, ⟨hudom, hcu⟩, rfl⟩
    · rintro ⟨u, ⟨hudom, rfl⟩, rfl⟩
      exact ⟨cfg.initCand_subset u (hinv.mem_initCand u hudom), u, hudom, rfl⟩
  have hcard_img : #(cfg.V i ∩ σ.dom.image σ.val) = #(σ.dom.filter fun u ↦ cfg.c u = i) := by
    rw [himg_eq, card_image_of_injOn (hinv.injOn.mono (by intro u hu; exact (mem_filter.1 hu).1))]
  have hfree_add : #(cfg.freeCluster σ i) + #(cfg.V i ∩ σ.dom.image σ.val) = #(cfg.V i) := by
    rw [cfg.freeCluster_def, card_sdiff_add_card_inter]
  have hunemb_add : #((univ.filter fun u : β ↦ cfg.c u = i) \ σ.dom) +
      #(σ.dom.filter fun u ↦ cfg.c u = i) = #(cfg.V i) := by
    have hinter : (univ.filter fun u : β ↦ cfg.c u = i) ∩ σ.dom =
        σ.dom.filter fun u ↦ cfg.c u = i := by
      ext u; simp [and_comm]
    rw [← hinter, card_sdiff_add_card_inter, cfg.hcard i]
  omega

/-- Deterministic consequence 1 of `¬ badEvent`: Phase 1 never aborts on queue overflow. -/
theorem not_aborted_of_not_badEvent {σ : EmbedState α β} {x : ℕ}
    (hinv : cfg.EmbedInv σ) (hpost : cfg.PostSInv σ) (hnotbad : ¬ cfg.badEvent x σ)
    (hq_eq : cfg.q = r * (cfg.Δ + 1) ^ 2 * x)
    (hB0_ge : ∀ i : Fin r, (cfg.β₀ / 2) * (#(cfg.V i) : ℝ) ≤
      (#(cfg.B0.filter fun u ↦ cfg.c u = i) : ℝ))
    (hδ₂_le : cfg.δ₂ ≤ cfg.β₀ / 4)
    (hδ₁_lt : cfg.δ₁ < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.β₀ / 4))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (cfg.β₀ / 4)) :
    #σ.enteredQ < cfg.q := by
  by_contra hge
  push Not at hge
  have hsum_Q : ∑ i : Fin r, #(σ.enteredQ.filter fun u ↦ cfg.c u = i) = #σ.enteredQ := by
    exact (card_eq_sum_card_fiberwise (f := cfg.c) (t := univ) (fun _ _ ↦ mem_univ _)).symm
  have hle_sum : r * ((cfg.Δ + 1) ^ 2 * x) ≤
      ∑ i : Fin r, #(σ.enteredQ.filter fun u ↦ cfg.c u = i) := by
    rw [← hsum_Q, hq_eq] at hge
    rw [← mul_assoc]
    exact hge
  have hex_i : ∃ i : Fin r, (cfg.Δ + 1) ^ 2 * x ≤ #(σ.enteredQ.filter fun u ↦ cfg.c u = i) := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin r, #(σ.enteredQ.filter fun u ↦ cfg.c u = i) <
        ∑ _i : Fin r, (cfg.Δ + 1) ^ 2 * x :=
      sum_lt_sum_of_nonempty (univ_nonempty_iff.2 ⟨⟨0, cfg.hr⟩⟩) (fun i _ ↦ hall i)
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  rcases hex_i with ⟨i, hi_card⟩
  obtain ⟨X, hXsub, hXcard, hXsep⟩ :=
    exists_dist3_subset cfg.hΔ (σ.enteredQ.filter fun u ↦ cfg.c u = i) x
      (by
        have h1 : x * (cfg.Δ + 1) ^ 2 = (cfg.Δ + 1) ^ 2 * x := mul_comm _ _
        linarith)
  have hXW : X ⊆ univ.filter fun u ↦ cfg.c u = i := by
    intro u hu
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (hXsub hu)).2⟩
  have hXS : Disjoint X cfg.S :=
    Finset.disjoint_of_subset_left (hXsub.trans (filter_subset _ _)) hpost.Q_disj_S
  set F := cfg.freeCluster σ i
  have hF_ge : (cfg.β₀ / 4) * (#(cfg.V i) : ℝ) ≤ (#F : ℝ) := by
    have hsub_rem : (cfg.B0.filter fun u ↦ cfg.c u = i) \ (σ.dom ∩ cfg.B0) ⊆
        (univ.filter fun u : β ↦ cfg.c u = i) \ σ.dom := by
      intro u hu
      rcases mem_sdiff.1 hu with ⟨huB, hunot⟩
      rcases mem_filter.1 huB with ⟨huB0, hcu⟩
      exact mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, hcu⟩,
        fun hudom ↦ hunot (mem_inter.2 ⟨hudom, huB0⟩)⟩
    have hcard_ge : #(cfg.B0.filter fun u ↦ cfg.c u = i) ≤
        #F + #(σ.dom ∩ cfg.B0) := by
      rw [cfg.card_freeCluster_eq_card_unembedded hinv i]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub_rem) _)
    have hcard_R : (#(cfg.B0.filter fun u ↦ cfg.c u = i) : ℝ) ≤
        (#F : ℝ) + (#(σ.dom ∩ cfg.B0) : ℝ) := by exact_mod_cast hcard_ge
    have hdomB0_R : (#(σ.dom ∩ cfg.B0) : ℝ) ≤ cfg.δ₂ * (#(cfg.V i) : ℝ) :=
      (Nat.cast_le.2 hpost.dom_B0_le).trans (cfg.hq_le i)
    nlinarith [hB0_ge i, Nat.cast_nonneg (α := ℝ) #(cfg.V i)]
  have hVpos : (0 : ℝ) < (#(cfg.V i) : ℝ) := Nat.cast_pos.2 (cfg.hVne i).card_pos
  have hde0 : 0 ≤ cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hw_ex : ∀ u ∈ X, ∃ w ∈ H.neighborFinset u, cfg.isBadWitness σ F u w := by
    intro u huX
    have huQ : u ∈ σ.enteredQ := (mem_filter.1 (hXsub huX)).1
    have hcu : cfg.c u = i := (mem_filter.1 (hXsub huX)).2
    have hslice_lt : (#(sliceAt G H σ F u) : ℝ) < cfg.δ₁ * (#(cfg.V i) : ℝ) := by
      simpa only [F, hcu] using hpost.Q_slice_lt u huQ
    have hFpow : (cfg.δ - cfg.ε₀) ^ cfg.Δ * ((cfg.β₀ / 4) * (#(cfg.V i) : ℝ)) ≤
        (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) :=
      mul_le_mul_of_nonneg_left hF_ge (pow_nonneg hde0 _)
    have h1 : (#(cfg.V (cfg.c u)) : ℝ) * cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) := by
      rw [hcu]
      nlinarith [hε₀_le, hVpos]
    have h2 : (#(sliceAt G H σ F u) : ℝ) < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) := by
      nlinarith [hδ₁_lt, hVpos]
    obtain ⟨w, hwN, hbw⟩ := cfg.exists_badWitness_of_sliceAt_lt hinv h1 h2
    exact ⟨w, (mem_inter.1 hwN).1, hbw⟩
  classical
  let wfn : β → β := fun u ↦ if h : u ∈ X then (hw_ex u h).choose else u
  have hbad : cfg.badEvent x σ := by
    refine ⟨i, F, sdiff_subset, X, hXW, hXS, hXcard, hXsep, wfn, ?_, ?_⟩
    · intro u hu; simp only [wfn, hu, ↓reduceDIte]; exact (hw_ex u hu).choose_spec.1
    · intro u hu; simp only [wfn, hu, ↓reduceDIte]; exact (hw_ex u hu).choose_spec.2
  exact hnotbad hbad

/-- Deterministic consequence 2 of `¬ badEvent`: if a leftover buffer subset `X ⊆ (B0 ∩ W_i) \ dom`
of size `≥ x` has at least `θ * #(V i)` non-neighbors in `freeCluster σ i`, then `badEvent x σ`
occurs (contradiction). -/
theorem medium_hall_of_not_badEvent {σ : EmbedState α β} {x : ℕ} {i : Fin r}
    (hinv : cfg.EmbedInv σ) (hnotbad : ¬ cfg.badEvent x σ)
    {X : Finset β} (hXsub : X ⊆ (cfg.B0.filter fun u ↦ cfg.c u = i) \ σ.dom)
    (hx_le : x ≤ #X) {θ : ℝ} (hθ : 0 < θ)
    (hF_ge : θ * (#(cfg.V i) : ℝ) ≤
      (#(cfg.freeCluster σ i \ X.biUnion fun b ↦ cfg.availCand σ b) : ℝ))
    (hε₀_le : cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * θ) :
    False := by
  obtain ⟨X', hX'sub, hX'card⟩ := exists_subset_card_eq hx_le
  set F := cfg.freeCluster σ i \ X.biUnion fun b ↦ cfg.availCand σ b
  have hFsub : F ⊆ cfg.V i := sdiff_subset.trans sdiff_subset
  have hX'B0 : X' ⊆ cfg.B0 := by
    intro b hb
    exact (mem_filter.1 (mem_sdiff.1 (hXsub (hX'sub hb))).1).1
  have hX'W : X' ⊆ univ.filter fun u ↦ cfg.c u = i := by
    intro b hb
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_sdiff.1 (hXsub (hX'sub hb))).1).2⟩
  have hX'S : Disjoint X' cfg.S :=
    Finset.disjoint_of_subset_left hX'B0 cfg.disjoint_S_B0.symm
  have hX'sep : ∀ u₁ ∈ X', ∀ u₂ ∈ X', u₁ ≠ u₂ → u₂ ∉ H.closedBall2 u₁ :=
    fun u₁ hu₁ u₂ hu₂ hne ↦
      (not_adj_neighbors_of_notMem_closedBall3
        (cfg.hB0_sepB u₁ (hX'B0 hu₁) u₂ (hX'B0 hu₂) hne)).1
  have hVpos : (0 : ℝ) < (#(cfg.V i) : ℝ) := Nat.cast_pos.2 (cfg.hVne i).card_pos
  have hde_pos : 0 < cfg.δ - cfg.ε₀ := by linarith [cfg.hε₀_half, cfg.hδ0]
  have hw_ex : ∀ b ∈ X', ∃ w ∈ H.neighborFinset b, cfg.isBadWitness σ F b w := by
    intro b hbX'
    have hbX : b ∈ X := hX'sub hbX'
    have hcb : cfg.c b = i := (mem_filter.1 (hX'W hbX')).2
    have hbNotS : b ∉ cfg.S := Finset.disjoint_left.1 hX'S hbX'
    have hslice_empty : sliceAt G H σ F b = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro a ha
      rcases mem_filter.1 ha with ⟨haF, hall⟩
      rcases mem_sdiff.1 haF with ⟨hafree, hanotbi⟩
      have haV : a ∈ cfg.V (cfg.c b) := hcb.symm ▸ (cfg.mem_freeCluster_iff.1 hafree).1
      have hacand : a ∈ cfg.cand σ b :=
        cfg.mem_cand_iff.2 ⟨by rw [cfg.initCand_of_notMem hbNotS]; exact haV, hall⟩
      have haavail : a ∈ cfg.availCand σ b :=
        cfg.mem_availCand_iff.2 ⟨hacand, hcb.symm ▸ hafree⟩
      exact hanotbi (mem_biUnion.2 ⟨b, hbX, haavail⟩)
    have hFpow : (cfg.δ - cfg.ε₀) ^ cfg.Δ * (θ * (#(cfg.V i) : ℝ)) ≤
        (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) :=
      mul_le_mul_of_nonneg_left hF_ge (pow_nonneg hde_pos.le _)
    have h1 : (#(cfg.V (cfg.c b)) : ℝ) * cfg.ε₀ ≤ (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) := by
      rw [hcb]
      nlinarith [hε₀_le, hVpos]
    have h2 : (#(sliceAt G H σ F b) : ℝ) < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (#F : ℝ) := by
      rw [hslice_empty, card_empty, Nat.cast_zero]
      have hpos : 0 < (cfg.δ - cfg.ε₀) ^ cfg.Δ * (θ * (#(cfg.V i) : ℝ)) := by positivity
      linarith
    obtain ⟨w, hwN, hbw⟩ := cfg.exists_badWitness_of_sliceAt_lt hinv h1 h2
    exact ⟨w, (mem_inter.1 hwN).1, hbw⟩
  classical
  let wfn : β → β := fun b ↦ if h : b ∈ X' then (hw_ex b h).choose else b
  refine hnotbad ⟨i, F, hFsub, X', hX'W, hX'S, hX'card, hX'sep, wfn, ?_, ?_⟩
  · intro b hb; simp only [wfn, hb, ↓reduceDIte]; exact (hw_ex b hb).choose_spec.1
  · intro b hb; simp only [wfn, hb, ↓reduceDIte]; exact (hw_ex b hb).choose_spec.2

end BlowUpCfg

end SimpleGraph
