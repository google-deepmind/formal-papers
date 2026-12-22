/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.ImpedanceNetwork
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Series, Parallel, and Edge-Substitution Composition of Impedance Networks

Composition operations for two-terminal directed electrical impedance networks over an arbitrary
field `K`: series connection (impedance addition), parallel connection (harmonic impedance
combination whenever `Z₁ + Z₂ ≠ 0`), and non-loop edge substitution (preserving two-terminal
linear impedance).

## Main declarations

- `ElectricalNetwork.ImpedanceNetwork.series`, `ImpedanceNetwork.series_source`,
  `ImpedanceNetwork.series_sink`, `ImpedanceNetwork.series_imp_inl`,
  `ImpedanceNetwork.series_imp_inr`, `ImpedanceNetwork.series_src_inl`,
  `ImpedanceNetwork.series_dst_inl`, `ImpedanceNetwork.series_src_inr`,
  `ImpedanceNetwork.series_dst_inr`, `ImpedanceNetwork.LinearImpedance.series`: series
  composition and additivity of linear impedance.
- `ElectricalNetwork.ImpedanceNetwork.embedTwo`, `ImpedanceNetwork.embedTwo_left`,
  `ImpedanceNetwork.embedTwo_right`, `ImpedanceNetwork.embedTwo_eq_inl_iff`,
  `ImpedanceNetwork.embedTwo_eq_inr_iff`, `ImpedanceNetwork.embedTwo_eq_inr_id_iff`,
  `ImpedanceNetwork.embedTwo_eq_inr_ne`, `ImpedanceNetwork.branchDiv_inl`,
  `ImpedanceNetwork.embedTwo_ohm`, `ImpedanceNetwork.embedTwo_isFlowState`: vertex-gluing maps
  and divergence/flow transfer lemmas for two-terminal subnetwork insertion.
- `ElectricalNetwork.ImpedanceNetwork.parallel`, `ImpedanceNetwork.parallel_source`,
  `ImpedanceNetwork.parallel_sink`, `ImpedanceNetwork.parallel_imp_inl`,
  `ImpedanceNetwork.parallel_imp_inr`, `ImpedanceNetwork.parallel_src_inl`,
  `ImpedanceNetwork.parallel_dst_inl`, `ImpedanceNetwork.parallel_src_inr`,
  `ImpedanceNetwork.parallel_dst_inr`, `ImpedanceNetwork.LinearImpedance.parallel`: parallel
  composition and harmonic impedance formula when `Z₁ + Z₂ ≠ 0`.
- `ElectricalNetwork.ImpedanceNetwork.substEdge`, `ImpedanceNetwork.substEdge_source`,
  `ImpedanceNetwork.substEdge_sink`, `ImpedanceNetwork.substEdge_imp_inl`,
  `ImpedanceNetwork.substEdge_imp_inr`, `ImpedanceNetwork.substEdge_src_inl`,
  `ImpedanceNetwork.substEdge_dst_inl`, `ImpedanceNetwork.LinearImpedance.substEdge`:
  non-loop edge substitution and preservation of two-terminal linear impedance.

## References

* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace ElectricalNetwork

namespace ImpedanceNetwork

universe u u' v v' w

section Helpers

private lemma sum_ite_and_right {K : Type w} [AddCommMonoid K] {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (Q : Prop) [Decidable Q] (f : α → K) :
    (∑ x : α, if P x ∧ Q then f x else 0) =
      if Q then ∑ x : α, if P x then f x else 0 else 0 := by by_cases hQ : Q <;> simp [hQ]

private lemma sum_ite_or_disj {K : Type w} [AddCommMonoid K] {α : Type*} [Fintype α]
    (P₁ P₂ : α → Prop) [DecidablePred P₁] [DecidablePred P₂]
    {Q₁ Q₂ : Prop} [Decidable Q₁] [Decidable Q₂] (hdisj : ¬ (Q₁ ∧ Q₂)) (f : α → K) :
    (∑ x : α, if (P₁ x ∧ Q₁) ∨ (P₂ x ∧ Q₂) then f x else 0) =
      (if Q₁ then ∑ x : α, if P₁ x then f x else 0 else 0) +
        (if Q₂ then ∑ x : α, if P₂ x then f x else 0 else 0) := by
  by_cases h1 : Q₁ <;> by_cases h2 : Q₂
  · exact absurd ⟨h1, h2⟩ hdisj
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

end Helpers

section SeriesComposition

variable {V₁ : Type u} {V₂ : Type u'} {E₁ : Type v} {E₂ : Type v'} {K : Type w}

private def seriesEmbed₂ [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (v : V₂) : V₁ ⊕ {w : V₂ // w ≠ N₂.source} :=
  if h : v = N₂.source then Sum.inl N₁.sink else Sum.inr ⟨v, h⟩

private lemma seriesEmbed₂_eq_inl_iff [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (v : V₂) (v₁ : V₁) :
    seriesEmbed₂ N₁ N₂ v = Sum.inl v₁ ↔ v = N₂.source ∧ v₁ = N₁.sink := by
  unfold seriesEmbed₂; split_ifs with h <;> simp [h, eq_comm]

private lemma seriesEmbed₂_eq_inr_iff [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (v : V₂) (w : {w : V₂ // w ≠ N₂.source}) :
    seriesEmbed₂ N₁ N₂ v = Sum.inr w ↔ v = w.val := by
  unfold seriesEmbed₂; split_ifs with h
  · exact iff_of_false (by simp) (fun hv ↦ w.property (hv ▸ h))
  · simp [Subtype.ext_iff]

/-- Series composition of `N₁` and `N₂`, identifying `N₁.sink` with `N₂.source`. -/
def series [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K) (N₂ : ImpedanceNetwork V₂ E₂ K) :
    ImpedanceNetwork (V₁ ⊕ {v : V₂ // v ≠ N₂.source}) (E₁ ⊕ E₂) K where
  src := Sum.elim (fun e₁ ↦ Sum.inl (N₁.src e₁)) (fun e₂ ↦ seriesEmbed₂ N₁ N₂ (N₂.src e₂))
  dst := Sum.elim (fun e₁ ↦ Sum.inl (N₁.dst e₁)) (fun e₂ ↦ seriesEmbed₂ N₁ N₂ (N₂.dst e₂))
  imp := Sum.elim N₁.imp N₂.imp
  source := Sum.inl N₁.source; sink := Sum.inr ⟨N₂.sink, N₂.source_ne_sink.symm⟩
  source_ne_sink := Sum.inl_ne_inr

@[simp, grind =] theorem series_source [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) : (N₁.series N₂).source = Sum.inl N₁.source := by rfl

@[simp, grind =] theorem series_sink [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) :
    (N₁.series N₂).sink = Sum.inr ⟨N₂.sink, N₂.source_ne_sink.symm⟩ := by rfl

@[simp, grind =] theorem series_imp_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.series N₂).imp (Sum.inl e₁) = N₁.imp e₁ := by rfl

@[simp, grind =] theorem series_imp_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.series N₂).imp (Sum.inr e₂) = N₂.imp e₂ := by rfl

@[simp, grind =] theorem series_src_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.series N₂).src (Sum.inl e₁) = Sum.inl (N₁.src e₁) := by rfl

@[simp, grind =] theorem series_dst_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.series N₂).dst (Sum.inl e₁) = Sum.inl (N₁.dst e₁) := by rfl

@[simp, grind =] theorem series_src_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.series N₂).src (Sum.inr e₂) =
      if h : N₂.src e₂ = N₂.source then Sum.inl N₁.sink else Sum.inr ⟨N₂.src e₂, h⟩ := by
  rfl

@[simp, grind =] theorem series_dst_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.series N₂).dst (Sum.inr e₂) =
      if h : N₂.dst e₂ = N₂.source then Sum.inl N₁.sink else Sum.inr ⟨N₂.dst e₂, h⟩ := by
  rfl

private lemma edgeDiv_series_inl [AddCommGroup K] [Fintype E₁] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (i : E₁ ⊕ E₂ → K) (v₁ : V₁) :
    (N₁.series N₂).edgeDiv i (Sum.inl v₁) =
      N₁.edgeDiv (i ∘ Sum.inl) v₁ +
        (if v₁ = N₁.sink then N₂.edgeDiv (i ∘ Sum.inr) N₂.source else 0) := by
  rw [edgeDiv_def, edgeDiv_def, edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [series, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, seriesEmbed₂_eq_inl_iff,
    Function.comp_apply, sum_ite_and_right]
  by_cases hv : v₁ = N₁.sink
  · simp [hv]; abel
  · simp [hv]

private lemma edgeDiv_series_inr [AddCommGroup K] [Fintype E₁] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (i : E₁ ⊕ E₂ → K) (w : {w : V₂ // w ≠ N₂.source}) :
    (N₁.series N₂).edgeDiv i (Sum.inr w) = N₂.edgeDiv (i ∘ Sum.inr) w.val := by
  rw [edgeDiv_def, edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [series, seriesEmbed₂_eq_inr_iff]

/-- Series composition adds two-terminal linear impedances. -/
theorem LinearImpedance.series [Field K] [Finite V₁] [Finite V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype E₁] [Fintype E₂]
    {N₁ : ImpedanceNetwork V₁ E₁ K} {N₂ : ImpedanceNetwork V₂ E₂ K} {Z₁ Z₂ : K}
    (h₁ : N₁.LinearImpedance Z₁) (h₂ : N₂.LinearImpedance Z₂) :
    (N₁.series N₂).LinearImpedance (Z₁ + Z₂) := by
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  rw [linearImpedance_iff] at h₁ h₂ ⊢; refine ⟨?_, fun α φ i hflow ↦ ?_⟩
  · obtain ⟨φ₁, i₁, hflow₁⟩ := h₁.1; obtain ⟨φ₂, i₂, hflow₂⟩ := h₂.1
    obtain ⟨hohm₁, hkcl₁⟩ := (isFlowState_iff _ _ _ _).mp hflow₁
    obtain ⟨hohm₂, hkcl₂⟩ := (isFlowState_iff _ _ _ _).mp hflow₂
    let c : K := φ₁ N₁.sink - φ₂ N₂.source
    let φ : V₁ ⊕ {v : V₂ // v ≠ N₂.source} → K := Sum.elim φ₁ (fun w ↦ φ₂ w.val + c)
    let i : E₁ ⊕ E₂ → K := Sum.elim i₁ i₂
    have hφ₂ : ∀ v₂ : V₂, φ (seriesEmbed₂ N₁ N₂ v₂) = φ₂ v₂ + c := fun v₂ ↦ by
      by_cases hv : v₂ = N₂.source <;> simp [seriesEmbed₂, hv, φ, c]
    refine ⟨φ, i, (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ ?_, fun v ↦ ?_⟩⟩
    · cases e with
      | inl e₁ => simpa [φ, i] using hohm₁ e₁
      | inr e₂ =>
        change i₂ e₂ * N₂.imp e₂ = φ (seriesEmbed₂ N₁ N₂ (N₂.src e₂)) -
          φ (seriesEmbed₂ N₁ N₂ (N₂.dst e₂))
        rw [hφ₂, hφ₂]; linear_combination hohm₂ e₂
    · cases v with
      | inl v₁ =>
        rw [edgeDiv_series_inl, show i ∘ Sum.inl = i₁ from rfl, show i ∘ Sum.inr = i₂ from rfl,
          hkcl₁ v₁, hkcl₂ N₂.source, one_mul, one_mul, unitDemand_apply_left N₂.source_ne_sink]
        simp only [series_source, series_sink, unitDemand_def, Sum.inl.injEq, Sum.inl_ne_inr,
          ↓reduceIte, sub_zero]
        by_cases hvs : v₁ = N₁.sink <;> by_cases hsrc : v₁ = N₁.source <;>
          simp [hvs, hsrc, N₁.source_ne_sink]
      | inr w =>
        rw [edgeDiv_series_inr, show i ∘ Sum.inr = i₂ from rfl, hkcl₂ w.val, one_mul, one_mul,
          series_source, series_sink]
        simp only [unitDemand_def, Sum.inr_ne_inl, Sum.inr.injEq, Subtype.ext_iff, w.property,
          ↓reduceIte, zero_sub]
  · obtain ⟨hohm, hkcl⟩ := (isFlowState_iff _ _ _ _).mp hflow
    let φ₁ : V₁ → K := fun v₁ ↦ φ (Sum.inl v₁); let i₁ : E₁ → K := i ∘ Sum.inl
    let φ₂ : V₂ → K := fun v₂ ↦ φ (seriesEmbed₂ N₁ N₂ v₂); let i₂ : E₂ → K := i ∘ Sum.inr
    have hs₁ : N₁.IsFlowState α φ₁ i₁ := (isFlowState_iff _ _ _ _).mpr
      ⟨fun e₁ ↦ by simpa [φ₁, i₁] using hohm (Sum.inl e₁),
        N₁.kcl_of_ne_eq N₁.sink fun v₁ hvn ↦ by
          have hk := hkcl (Sum.inl v₁)
          rw [edgeDiv_series_inl, ite_eq_right_iff.mpr (fun h ↦ absurd h hvn), add_zero] at hk
          simpa [series_source, series_sink, unitDemand_def, hvn] using hk⟩
    have hs₂ : N₂.IsFlowState α φ₂ i₂ := (isFlowState_iff _ _ _ _).mpr
      ⟨fun e₂ ↦ by dsimp [series] at hohm; exact hohm (Sum.inr e₂),
        N₂.kcl_of_ne_eq N₂.source fun v₂ hvs ↦ by
          have hk := hkcl (Sum.inr ⟨v₂, hvs⟩); rw [edgeDiv_series_inr] at hk
          simpa [series_source, series_sink, unitDemand_def, hvs] using hk⟩
    have hmid : φ₂ N₂.source = φ₁ N₁.sink := by simp [φ₁, φ₂, seriesEmbed₂]
    have hsnk : φ₂ N₂.sink = φ (N₁.series N₂).sink := by
      simp [φ₂, seriesEmbed₂, N₂.source_ne_sink.symm]
    simp only [series_source]; change φ₁ N₁.source - φ (N₁.series N₂).sink = α * (Z₁ + Z₂)
    rw [← hsnk]; linear_combination h₁.2 α φ₁ i₁ hs₁ + h₂.2 α φ₂ i₂ hs₂ - hmid

end SeriesComposition

section EmbedTwoAPI

private def embedBranch {V : Type u} {V_int : Type u'} {V_M : Type v} [DecidableEq V_M]
    (sM tM : V_M) (a b : V) (inj : {v : V_M // v ≠ sM ∧ v ≠ tM} → V_int) (v : V_M) : V ⊕ V_int :=
  if hs : v = sM then Sum.inl a else if ht : v = tM then Sum.inl b else Sum.inr (inj ⟨v, hs, ht⟩)

/-- Embed the vertices of a two-terminal subnetwork `M` into `V ⊕ V_int` by sending `M.source ↦ a`,
`M.sink ↦ b`, and interior vertices along `inj`. -/
def embedTwo {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'} {K : Type w}
    [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int) (v : V_M) : V ⊕ V_int :=
  embedBranch M.source M.sink a b inj v

/-- `embedTwo` maps `M.source` to `Sum.inl a`. -/
@[simp, grind =] theorem embedTwo_left {V : Type u} {V_int : Type u'} {V_M : Type v}
    {E_M : Type v'} {K : Type w} [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int) :
    embedTwo M a b inj M.source = Sum.inl a := by simp [embedTwo, embedBranch]

/-- `embedTwo` maps `M.sink` to `Sum.inl b`. -/
@[simp, grind =] theorem embedTwo_right {V : Type u} {V_int : Type u'} {V_M : Type v}
    {E_M : Type v'} {K : Type w} [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int) :
    embedTwo M a b inj M.sink = Sum.inl b := by simp [embedTwo, embedBranch, M.source_ne_sink.symm]

/-- Characterization of when `embedTwo` lands in the ambient vertex set `V`. -/
theorem embedTwo_eq_inl_iff {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'}
    {K : Type w} [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int) (v : V_M) (x : V) :
    embedTwo M a b inj v = Sum.inl x ↔ (v = M.source ∧ x = a) ∨ (v = M.sink ∧ x = b) := by
  unfold embedTwo embedBranch
  split_ifs with hs ht <;> simp [*, M.source_ne_sink, M.source_ne_sink.symm, eq_comm]

/-- Characterization of when `embedTwo` lands at `Sum.inr (inj w)` for an injective `inj`. -/
theorem embedTwo_eq_inr_iff {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'}
    {K : Type w} [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    {inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int} (hinj : Function.Injective inj)
    (v : V_M) (w : {v : V_M // v ≠ M.source ∧ v ≠ M.sink}) :
    embedTwo M a b inj v = Sum.inr (inj w) ↔ v = w.val := by
  unfold embedTwo embedBranch; split_ifs with hs ht
  · exact iff_of_false (by simp) (fun hv ↦ w.property.1 (hv ▸ hs))
  · exact iff_of_false (by simp) (fun hv ↦ w.property.2 (hv ▸ ht))
  · simp [hinj.eq_iff, Subtype.ext_iff]

/-- Specialization of `embedTwo_eq_inr_iff` when `inj = id`. -/
theorem embedTwo_eq_inr_id_iff {V : Type u} {V_M : Type v} {E_M : Type v'} {K : Type w}
    [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V) (v : V_M)
    (w : {v : V_M // v ≠ M.source ∧ v ≠ M.sink}) :
    embedTwo M a b id v = Sum.inr w ↔ v = w.val :=
  embedTwo_eq_inr_iff M a b Function.injective_id v w

/-- `embedTwo` never hits an interior vertex `x` outside the range of `inj`. -/
theorem embedTwo_eq_inr_ne {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'}
    {K : Type w} [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int) (x : V_int)
    (hx : ∀ w, inj w ≠ x) (v : V_M) : embedTwo M a b inj v = Sum.inr x ↔ False := by
  unfold embedTwo embedBranch; split_ifs <;> simp [hx]

/-- Net divergence contributed to an ambient vertex `x : V` by a branch `M` attached across `a ≠ b`.
-/
theorem branchDiv_inl {V : Type u} {V_M : Type v} {E_M : Type v'} {K : Type w}
    [AddCommGroup K] [DecidableEq V] [DecidableEq V_M] [Fintype E_M]
    (M : ImpedanceNetwork V_M E_M K) {a b : V} (hab : a ≠ b) (iM : E_M → K) (x : V) :
    (∑ e : E_M, if (M.src e = M.source ∧ x = a) ∨ (M.src e = M.sink ∧ x = b) then iM e else 0) -
      (∑ e : E_M, if (M.dst e = M.source ∧ x = a) ∨ (M.dst e = M.sink ∧ x = b) then iM e else 0) =
      (if x = a then M.edgeDiv iM M.source else 0) +
        (if x = b then M.edgeDiv iM M.sink else 0) := by
  have hdisj : ¬ (x = a ∧ x = b) := fun h ↦ hab (h.1.symm.trans h.2)
  rw [sum_ite_or_disj (fun e ↦ M.src e = M.source) (fun e ↦ M.src e = M.sink) hdisj,
    sum_ite_or_disj (fun e ↦ M.dst e = M.source) (fun e ↦ M.dst e = M.sink) hdisj,
    edgeDiv_def, edgeDiv_def]
  by_cases ha : x = a <;> by_cases hb : x = b
  · exact absurd ⟨ha, hb⟩ hdisj
  · subst ha; simp [hab]
  · subst hb; simp [hab.symm]
  · simp [ha, hb]

/-- Ohm's law on an embedded subnetwork `M` for a scaled flow `β * iM` and glued potential. -/
theorem embedTwo_ohm {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'}
    {K : Type w} [CommRing K] [DecidableEq V_M] (M : ImpedanceNetwork V_M E_M K) {a b : V}
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int)
    (φ₀ : V → K) (φ_int : V_int → K) (φM : V_M → K) (iM : E_M → K) (β : K)
    (hmatch : ∀ w, φ_int (inj w) = φ₀ b + β * (φM w.val - φM M.sink))
    (hdiff : φ₀ a - φ₀ b = β * (φM M.source - φM M.sink))
    (hohm : ∀ e : E_M, iM e * M.imp e = φM (M.src e) - φM (M.dst e)) (e : E_M) :
    (β * iM e) * M.imp e =
      Sum.elim φ₀ φ_int (embedTwo M a b inj (M.src e)) -
        Sum.elim φ₀ φ_int (embedTwo M a b inj (M.dst e)) := by
  have hφ : ∀ vM : V_M,
      Sum.elim φ₀ φ_int (embedTwo M a b inj vM) = φ₀ b + β * (φM vM - φM M.sink) := fun vM ↦ by
    by_cases hs : vM = M.source
    · subst hs; rw [embedTwo_left]; change φ₀ a = φ₀ b + β * (φM M.source - φM M.sink)
      linear_combination hdiff
    · by_cases ht : vM = M.sink
      · subst ht; rw [embedTwo_right]; change φ₀ b = φ₀ b + β * (φM M.sink - φM M.sink); ring
      · simp [embedTwo, embedBranch, hs, ht, hmatch ⟨vM, hs, ht⟩]
  rw [hφ, hφ]; linear_combination β * hohm e

/-- Extracting a flow state on an embedded subnetwork `M` from an ambient Ohm flow with vanishing
interior divergence. -/
theorem embedTwo_isFlowState {V : Type u} {V_int : Type u'} {V_M : Type v} {E_M : Type v'}
    {K : Type w} [Field K] [Finite V_M] [DecidableEq V_M] [Fintype E_M]
    (M : ImpedanceNetwork V_M E_M K) (a b : V)
    (inj : {v : V_M // v ≠ M.source ∧ v ≠ M.sink} → V_int)
    (φ : V ⊕ V_int → K) (iM : E_M → K)
    (hohm : ∀ e : E_M,
      iM e * M.imp e = φ (embedTwo M a b inj (M.src e)) - φ (embedTwo M a b inj (M.dst e)))
    (hkcl : ∀ w : {v : V_M // v ≠ M.source ∧ v ≠ M.sink}, M.edgeDiv iM w.val = 0) :
    M.IsFlowState (M.edgeDiv iM M.source) (fun vM ↦ φ (embedTwo M a b inj vM)) iM :=
  (isFlowState_iff _ _ _ _).mpr ⟨hohm, M.kcl_of_internal_zero fun vM hs ht ↦ hkcl ⟨vM, hs, ht⟩⟩

end EmbedTwoAPI

section ParallelComposition

variable {V₁ : Type u} {V₂ : Type u'} {E₁ : Type v} {E₂ : Type v'} {K : Type w}

/-- Parallel composition of `N₁` and `N₂`, identifying their `source` and `sink` terminals. -/
def parallel [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K) (N₂ : ImpedanceNetwork V₂ E₂ K) :
    ImpedanceNetwork (V₁ ⊕ {v : V₂ // v ≠ N₂.source ∧ v ≠ N₂.sink}) (E₁ ⊕ E₂) K where
  src := Sum.elim (fun e₁ ↦ Sum.inl (N₁.src e₁))
    (fun e₂ ↦ embedTwo N₂ N₁.source N₁.sink id (N₂.src e₂))
  dst := Sum.elim (fun e₁ ↦ Sum.inl (N₁.dst e₁))
    (fun e₂ ↦ embedTwo N₂ N₁.source N₁.sink id (N₂.dst e₂))
  imp := Sum.elim N₁.imp N₂.imp
  source := Sum.inl N₁.source; sink := Sum.inl N₁.sink
  source_ne_sink := Sum.inl_injective.ne N₁.source_ne_sink

@[simp, grind =] theorem parallel_source [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) : (N₁.parallel N₂).source = Sum.inl N₁.source := by rfl

@[simp, grind =] theorem parallel_sink [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) : (N₁.parallel N₂).sink = Sum.inl N₁.sink := by rfl

@[simp, grind =] theorem parallel_imp_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.parallel N₂).imp (Sum.inl e₁) = N₁.imp e₁ := by rfl

@[simp, grind =] theorem parallel_imp_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.parallel N₂).imp (Sum.inr e₂) = N₂.imp e₂ := by rfl

@[simp, grind =] theorem parallel_src_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.parallel N₂).src (Sum.inl e₁) = Sum.inl (N₁.src e₁) := by rfl

@[simp, grind =] theorem parallel_dst_inl [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₁ : E₁) :
    (N₁.parallel N₂).dst (Sum.inl e₁) = Sum.inl (N₁.dst e₁) := by rfl

@[simp, grind =] theorem parallel_src_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.parallel N₂).src (Sum.inr e₂) =
      if hs : N₂.src e₂ = N₂.source then Sum.inl N₁.source
      else if ht : N₂.src e₂ = N₂.sink then Sum.inl N₁.sink
      else Sum.inr ⟨N₂.src e₂, hs, ht⟩ := by rfl

@[simp, grind =] theorem parallel_dst_inr [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (e₂ : E₂) :
    (N₁.parallel N₂).dst (Sum.inr e₂) =
      if hs : N₂.dst e₂ = N₂.source then Sum.inl N₁.source
      else if ht : N₂.dst e₂ = N₂.sink then Sum.inl N₁.sink
      else Sum.inr ⟨N₂.dst e₂, hs, ht⟩ := by rfl

private lemma edgeDiv_parallel_inl [AddCommGroup K] [Fintype E₁] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (i : E₁ ⊕ E₂ → K) (v₁ : V₁) :
    (N₁.parallel N₂).edgeDiv i (Sum.inl v₁) =
      N₁.edgeDiv (i ∘ Sum.inl) v₁ +
        (if v₁ = N₁.source then N₂.edgeDiv (i ∘ Sum.inr) N₂.source else 0) +
        (if v₁ = N₁.sink then N₂.edgeDiv (i ∘ Sum.inr) N₂.sink else 0) := by
  rw [edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [parallel, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, embedTwo_eq_inl_iff,
    add_sub_add_comm]
  have h1 : (∑ x : E₁, if N₁.src x = v₁ then i (.inl x) else 0) -
      (∑ x : E₁, if N₁.dst x = v₁ then i (.inl x) else 0) = N₁.edgeDiv (i ∘ Sum.inl) v₁ :=
    (N₁.edgeDiv_def (i ∘ Sum.inl) v₁).symm
  have h2 := branchDiv_inl N₂ N₁.source_ne_sink (i ∘ Sum.inr) v₁
  change _ + ((∑ x : E₂, if (N₂.src x = N₂.source ∧ v₁ = N₁.source) ∨
      (N₂.src x = N₂.sink ∧ v₁ = N₁.sink) then (i ∘ Sum.inr) x else 0) -
    ∑ x : E₂, if (N₂.dst x = N₂.source ∧ v₁ = N₁.source) ∨
      (N₂.dst x = N₂.sink ∧ v₁ = N₁.sink) then (i ∘ Sum.inr) x else 0) = _
  rw [h1, h2]; abel

private lemma edgeDiv_parallel_inr [AddCommGroup K] [Fintype E₁] [Fintype E₂]
    [DecidableEq V₁] [DecidableEq V₂] (N₁ : ImpedanceNetwork V₁ E₁ K)
    (N₂ : ImpedanceNetwork V₂ E₂ K) (i : E₁ ⊕ E₂ → K)
    (w : {w : V₂ // w ≠ N₂.source ∧ w ≠ N₂.sink}) :
    (N₁.parallel N₂).edgeDiv i (Sum.inr w) = N₂.edgeDiv (i ∘ Sum.inr) w.val := by
  rw [edgeDiv_def, edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [parallel, embedTwo_eq_inr_id_iff]

/-- Parallel composition combines two-terminal linear impedances harmonically whenever
`Z₁ + Z₂ ≠ 0`. -/
theorem LinearImpedance.parallel [Field K] [Finite V₁] [Finite V₂]
    [DecidableEq V₁] [DecidableEq V₂] [Fintype E₁] [Fintype E₂]
    {N₁ : ImpedanceNetwork V₁ E₁ K} {N₂ : ImpedanceNetwork V₂ E₂ K} {Z₁ Z₂ : K}
    (h₁ : N₁.LinearImpedance Z₁) (h₂ : N₂.LinearImpedance Z₂) (hsum : Z₁ + Z₂ ≠ 0) :
    (N₁.parallel N₂).LinearImpedance ((Z₁ * Z₂) / (Z₁ + Z₂)) := by
  have := Fintype.ofFinite V₁; have := Fintype.ofFinite V₂
  rw [linearImpedance_iff] at h₁ h₂ ⊢; refine ⟨?_, fun α φ i hflow ↦ ?_⟩
  · obtain ⟨φ₁, i₁, hflow₁⟩ := h₁.1; obtain ⟨φ₂, i₂, hflow₂⟩ := h₂.1
    obtain ⟨hohm₁, hkcl₁⟩ := (isFlowState_iff _ _ _ _).mp hflow₁
    obtain ⟨hohm₂, hkcl₂⟩ := (isFlowState_iff _ _ _ _).mp hflow₂
    have hdiff₁ : φ₁ N₁.source - φ₁ N₁.sink = Z₁ := by simpa using h₁.2 1 φ₁ i₁ hflow₁
    have hdiff₂ : φ₂ N₂.source - φ₂ N₂.sink = Z₂ := by simpa using h₂.2 1 φ₂ i₂ hflow₂
    let β₁ : K := Z₂ / (Z₁ + Z₂); let β₂ : K := Z₁ / (Z₁ + Z₂)
    have hβ : β₁ + β₂ = 1 := by simp only [β₁, β₂]; field_simp [hsum]; ring
    have hβZ : β₁ * Z₁ = β₂ * Z₂ := by simp only [β₁, β₂]; field_simp [hsum]
    let φ₀ : V₁ → K := fun v₁ ↦ β₁ * φ₁ v₁
    let φ_int : {v : V₂ // v ≠ N₂.source ∧ v ≠ N₂.sink} → K :=
      fun w ↦ β₁ * φ₁ N₁.sink + β₂ * (φ₂ w.val - φ₂ N₂.sink)
    let i : E₁ ⊕ E₂ → K := Sum.elim (fun e₁ ↦ β₁ * i₁ e₁) (fun e₂ ↦ β₂ * i₂ e₂)
    refine ⟨Sum.elim φ₀ φ_int, i, (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ ?_, fun v ↦ ?_⟩⟩
    · cases e with
      | inl e₁ => simp only [parallel_imp_inl, parallel_src_inl, parallel_dst_inl, i,
          Sum.elim_inl, φ₀]; linear_combination β₁ * hohm₁ e₁
      | inr e₂ =>
        dsimp [parallel, i]; exact embedTwo_ohm N₂ id φ₀ φ_int φ₂ i₂ β₂ (fun _ ↦ rfl)
          (by change β₁ * φ₁ N₁.source - β₁ * φ₁ N₁.sink = _
              rw [hdiff₂]; linear_combination β₁ * hdiff₁ + hβZ) hohm₂ e₂
    · cases v with
      | inl v₁ =>
        rw [edgeDiv_parallel_inl, show i ∘ Sum.inl = fun e ↦ β₁ * i₁ e from rfl,
          show i ∘ Sum.inr = fun e ↦ β₂ * i₂ e from rfl, N₁.edgeDiv_const_mul,
          N₂.edgeDiv_const_mul, N₂.edgeDiv_const_mul, hkcl₁ v₁, hkcl₂ N₂.source,
          hkcl₂ N₂.sink, one_mul, one_mul, one_mul, unitDemand_apply_left N₂.source_ne_sink,
          unitDemand_apply_right N₂.source_ne_sink, parallel_source, parallel_sink]
        simp only [unitDemand_def, Sum.inl.injEq]
        by_cases hvs : v₁ = N₁.source
        · subst hvs; simp only [N₁.source_ne_sink, ↓reduceIte, sub_zero, add_zero]
          linear_combination hβ
        · by_cases hvt : v₁ = N₁.sink
          · subst hvt; simp only [N₁.source_ne_sink.symm, ↓reduceIte, zero_sub, add_zero]
            linear_combination -hβ
          · simp [hvs, hvt]
      | inr w =>
        rw [edgeDiv_parallel_inr, show i ∘ Sum.inr = fun e ↦ β₂ * i₂ e from rfl,
          N₂.edgeDiv_const_mul, hkcl₂ w.val, one_mul,
            unitDemand_apply_of_ne w.property.1 w.property.2,
          mul_zero, parallel_source, parallel_sink,
          unitDemand_apply_of_ne Sum.inr_ne_inl Sum.inr_ne_inl, one_mul]
  · obtain ⟨hohm, hkcl⟩ := (isFlowState_iff _ _ _ _).mp hflow
    let φ₁ : V₁ → K := fun v₁ ↦ φ (Sum.inl v₁)
    let i₁ : E₁ → K := i ∘ Sum.inl; let i₂ : E₂ → K := i ∘ Sum.inr
    have hs₁ : N₁.IsFlowState (N₁.edgeDiv i₁ N₁.source) φ₁ i₁ := (isFlowState_iff _ _ _ _).mpr
      ⟨fun e₁ ↦ by simpa [φ₁, i₁] using hohm (Sum.inl e₁),
        N₁.kcl_of_internal_zero fun v₁ hvs hvt ↦ by
          have hk := hkcl (Sum.inl v₁)
          rw [edgeDiv_parallel_inl, ite_eq_right_iff.mpr (fun h ↦ absurd h hvs),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hvt), add_zero, add_zero] at hk
          simpa [parallel_source, parallel_sink, hvs, hvt] using hk⟩
    have hs₂ := embedTwo_isFlowState N₂ N₁.source N₁.sink id φ i₂
      (fun e₂ ↦ by dsimp [parallel] at hohm; exact hohm (.inr e₂))
      (fun w ↦ by have hk := hkcl (.inr w); rw [edgeDiv_parallel_inr] at hk; simpa using hk)
    have hV₁ := h₁.2 _ φ₁ i₁ hs₁
    have hV₂ : φ (Sum.inl N₁.source) - φ (Sum.inl N₁.sink) = N₂.edgeDiv i₂ N₂.source * Z₂ := by
      simpa [embedTwo_left, embedTwo_right] using h₂.2 _ _ i₂ hs₂
    have hα : N₁.edgeDiv i₁ N₁.source + N₂.edgeDiv i₂ N₂.source = α := by
      have hk := hkcl (Sum.inl N₁.source)
      simpa [edgeDiv_parallel_inl, N₁.source_ne_sink, parallel_source, parallel_sink] using hk
    have hmul : (φ (Sum.inl N₁.source) - φ (Sum.inl N₁.sink)) * (Z₁ + Z₂) = α * (Z₁ * Z₂) := by
      change (φ₁ N₁.source - φ₁ N₁.sink) = _ at hV₁
      linear_combination Z₁ * hV₂ + Z₂ * hV₁ + (Z₁ * Z₂) * hα
    simp only [parallel_source, parallel_sink]
    exact (eq_div_of_mul_eq hsum hmul).trans (mul_div_assoc α (Z₁ * Z₂) (Z₁ + Z₂))

end ParallelComposition

section SubstEdge

variable {V : Type u} {E : Type v} {V_M : Type u'} {E_M : Type v'} {K : Type w}

/-- Replace a non-loop edge `e₀` of `N` with a two-terminal subnetwork `M`. -/
def substEdge [DecidableEq V_M] (N : ImpedanceNetwork V E K) (e₀ : E)
    (_hne : N.src e₀ ≠ N.dst e₀) (M : ImpedanceNetwork V_M E_M K) :
    ImpedanceNetwork (V ⊕ {v : V_M // v ≠ M.source ∧ v ≠ M.sink}) ({e : E // e ≠ e₀} ⊕ E_M) K
    where
  src := Sum.elim (fun e ↦ Sum.inl (N.src e.val))
    (fun eM ↦ embedTwo M (N.src e₀) (N.dst e₀) id (M.src eM))
  dst := Sum.elim (fun e ↦ Sum.inl (N.dst e.val))
    (fun eM ↦ embedTwo M (N.src e₀) (N.dst e₀) id (M.dst eM))
  imp := Sum.elim (fun e ↦ N.imp e.val) M.imp
  source := Sum.inl N.source; sink := Sum.inl N.sink
  source_ne_sink := Sum.inl_injective.ne N.source_ne_sink

@[simp, grind =] theorem substEdge_source [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) : (N.substEdge e₀ hne M).source = Sum.inl N.source := by rfl

@[simp, grind =] theorem substEdge_sink [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) : (N.substEdge e₀ hne M).sink = Sum.inl N.sink := by rfl

@[simp, grind =] theorem substEdge_imp_inl [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) (e : {e : E // e ≠ e₀}) :
    (N.substEdge e₀ hne M).imp (Sum.inl e) = N.imp e.val := by rfl

@[simp, grind =] theorem substEdge_imp_inr [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) (eM : E_M) :
    (N.substEdge e₀ hne M).imp (Sum.inr eM) = M.imp eM := by rfl

@[simp, grind =] theorem substEdge_src_inl [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) (e : {e : E // e ≠ e₀}) :
    (N.substEdge e₀ hne M).src (Sum.inl e) = Sum.inl (N.src e.val) := by rfl

@[simp, grind =] theorem substEdge_dst_inl [DecidableEq V_M]
    (N : ImpedanceNetwork V E K) (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀)
    (M : ImpedanceNetwork V_M E_M K) (e : {e : E // e ≠ e₀}) :
    (N.substEdge e₀ hne M).dst (Sum.inl e) = Sum.inl (N.dst e.val) := by rfl

private lemma edgeDiv_substEdge_inl [AddCommGroup K] [Fintype E] [Fintype E_M]
    [DecidableEq V] [DecidableEq E] [DecidableEq V_M] (N : ImpedanceNetwork V E K)
    (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀) (M : ImpedanceNetwork V_M E_M K)
    (i : {e : E // e ≠ e₀} ⊕ E_M → K) (β : K) (v : V) :
    (N.substEdge e₀ hne M).edgeDiv i (Sum.inl v) =
      N.edgeDiv (fun e ↦ if he : e = e₀ then β else i (Sum.inl ⟨e, he⟩)) v +
        (if v = N.src e₀ then M.edgeDiv (i ∘ Sum.inr) M.source - β else 0) +
        (if v = N.dst e₀ then M.edgeDiv (i ∘ Sum.inr) M.sink + β else 0) := by
  let iN : E → K := fun e ↦ if he : e = e₀ then β else i (Sum.inl ⟨e, he⟩)
  have hsub : ∀ p : E → V, (∑ e : {e : E // e ≠ e₀}, if p e.val = v then i (Sum.inl e) else 0) =
      (∑ e : E, if p e = v then iN e else 0) - (if p e₀ = v then β else 0) := fun p ↦ by
    have h1 : (∑ e : E, if p e = v then iN e else 0) = (if p e₀ = v then β else 0) +
        ∑ e ∈ Finset.univ.erase e₀, if p e = v then iN e else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]; simp [iN]
    have h2 : (∑ e : {e : E // e ≠ e₀}, if p e.val = v then i (Sum.inl e) else 0) =
        ∑ e ∈ Finset.univ.erase e₀, if p e = v then iN e else 0 :=
      Finset.sum_bij (fun e _ ↦ e.val) (fun e _ ↦ Finset.mem_erase.mpr ⟨e.property,
        Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ⟨⟨e, Finset.ne_of_mem_erase he⟩,
          Finset.mem_univ _, rfl⟩) (fun e _ ↦ by simp [iN, e.property])
    rw [h2, h1]; abel
  rw [edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [substEdge, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, embedTwo_eq_inl_iff,
    add_sub_add_comm]
  have hM := branchDiv_inl M hne (i ∘ Sum.inr) v
  have hN : (∑ x : {e : E // e ≠ e₀}, if N.src x.val = v then i (.inl x) else 0) -
      (∑ x : {e : E // e ≠ e₀}, if N.dst x.val = v then i (.inl x) else 0) =
      N.edgeDiv iN v - ((if N.src e₀ = v then β else 0) - (if N.dst e₀ = v then β else 0)) := by
    rw [hsub N.src, hsub N.dst, edgeDiv_def]; abel
  change _ + ((∑ x : E_M, if (M.src x = M.source ∧ v = N.src e₀) ∨
      (M.src x = M.sink ∧ v = N.dst e₀) then (i ∘ Sum.inr) x else 0) -
    ∑ x : E_M, if (M.dst x = M.source ∧ v = N.src e₀) ∨
      (M.dst x = M.sink ∧ v = N.dst e₀) then (i ∘ Sum.inr) x else 0) = _
  rw [hN, hM]; change N.edgeDiv iN v - _ + _ = N.edgeDiv iN v + _ + _
  by_cases hs : v = N.src e₀ <;> by_cases ht : v = N.dst e₀
  · exact absurd (hs.symm.trans ht) hne
  · subst hs; simp [hne, hne.symm]; abel
  · subst ht; simp [hne, hne.symm]; abel
  · simp [hs, ht, ne_comm.mp hs, ne_comm.mp ht]

private lemma edgeDiv_substEdge_inr [AddCommGroup K] [Fintype E] [Fintype E_M]
    [DecidableEq V] [DecidableEq E] [DecidableEq V_M] (N : ImpedanceNetwork V E K)
    (e₀ : E) (hne : N.src e₀ ≠ N.dst e₀) (M : ImpedanceNetwork V_M E_M K)
    (i : {e : E // e ≠ e₀} ⊕ E_M → K) (w : {w : V_M // w ≠ M.source ∧ w ≠ M.sink}) :
    (N.substEdge e₀ hne M).edgeDiv i (Sum.inr w) = M.edgeDiv (i ∘ Sum.inr) w.val := by
  rw [edgeDiv_def, edgeDiv_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [substEdge, embedTwo_eq_inr_id_iff]

/-- Substituting a subnetwork `M` of linear impedance `N.imp e₀` for a non-loop edge `e₀` of `N`
preserves the two-terminal linear impedance of `N`. -/
theorem LinearImpedance.substEdge [Field K] [Finite V] [Finite V_M]
    [DecidableEq V] [DecidableEq E] [DecidableEq V_M] [Fintype E] [Fintype E_M]
    {N : ImpedanceNetwork V E K} {e₀ : E} (hne : N.src e₀ ≠ N.dst e₀)
    {M : ImpedanceNetwork V_M E_M K} {Z_N : K}
    (hN : N.LinearImpedance Z_N) (hM : M.LinearImpedance (N.imp e₀)) :
    (N.substEdge e₀ hne M).LinearImpedance Z_N := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite V_M
  rw [linearImpedance_iff] at hN hM ⊢; refine ⟨?_, fun α φ i hflow ↦ ?_⟩
  · obtain ⟨φN, iN, hflowN⟩ := hN.1; obtain ⟨φM, iM, hflowM⟩ := hM.1
    obtain ⟨hohmN, hkclN⟩ := (isFlowState_iff _ _ _ _).mp hflowN
    obtain ⟨hohmM, hkclM⟩ := (isFlowState_iff _ _ _ _).mp hflowM
    let β : K := iN e₀
    let φ_int : {w : V_M // w ≠ M.source ∧ w ≠ M.sink} → K :=
      fun w ↦ φN (N.dst e₀) + β * (φM w.val - φM M.sink)
    let i : {e : E // e ≠ e₀} ⊕ E_M → K := Sum.elim (fun e ↦ iN e.val) (fun eM ↦ β * iM eM)
    refine ⟨Sum.elim φN φ_int, i, (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ ?_, fun v ↦ ?_⟩⟩
    · cases e with
      | inl e' => simpa [i] using hohmN e'.val
      | inr eM =>
        dsimp [substEdge, i]; exact embedTwo_ohm M id φN φ_int φM iM β (fun _ ↦ rfl)
          (by rw [show φM M.source - φM M.sink = N.imp e₀ by simpa using hM.2 1 _ _ hflowM]
              linear_combination -hohmN e₀) hohmM eM
    · cases v with
      | inl vN =>
        rw [edgeDiv_substEdge_inl N e₀ hne M i β vN]
        have hiN : (fun e ↦ if he : e = e₀ then β else i (Sum.inl ⟨e, he⟩)) = iN := by
          ext e; by_cases he : e = e₀ <;> simp [he, β, i]
        rw [hiN, show i ∘ Sum.inr = fun eM ↦ β * iM eM from rfl, hkclN vN, M.edgeDiv_const_mul,
          M.edgeDiv_const_mul, hkclM M.source, hkclM M.sink, one_mul, one_mul, one_mul,
          unitDemand_apply_left M.source_ne_sink, unitDemand_apply_right M.source_ne_sink]
        simp [substEdge_source, substEdge_sink, unitDemand_def]
      | inr w =>
        rw [edgeDiv_substEdge_inr, show i ∘ Sum.inr = fun eM ↦ β * iM eM from rfl,
          M.edgeDiv_const_mul, hkclM w.val, one_mul,
            unitDemand_apply_of_ne w.property.1 w.property.2,
          mul_zero, substEdge_source, substEdge_sink,
          unitDemand_apply_of_ne Sum.inr_ne_inl Sum.inr_ne_inl, mul_zero]
  · obtain ⟨hohm, hkcl⟩ := (isFlowState_iff _ _ _ _).mp hflow
    let iM : E_M → K := i ∘ Sum.inr
    have hsM := embedTwo_isFlowState M (N.src e₀) (N.dst e₀) id φ iM
      (fun eM ↦ by dsimp [substEdge] at hohm; exact hohm (.inr eM))
      (fun w ↦ by have hk := hkcl (.inr w); rw [edgeDiv_substEdge_inr] at hk; simpa using hk)
    have hVM : φ (Sum.inl (N.src e₀)) - φ (Sum.inl (N.dst e₀)) =
        M.edgeDiv iM M.source * N.imp e₀ := by
      simpa [embedTwo_left, embedTwo_right] using hM.2 _ _ iM hsM
    let φN : V → K := fun v ↦ φ (Sum.inl v)
    let iN : E → K := fun e ↦ if he : e = e₀ then M.edgeDiv iM M.source else i (Sum.inl ⟨e, he⟩)
    have hsN : N.IsFlowState α φN iN := (isFlowState_iff _ _ _ _).mpr ⟨fun e ↦ by
      by_cases he : e = e₀
      · subst he; simp [iN, φN, hVM.symm]
      · simpa [iN, he, φN] using hohm (Sum.inl ⟨e, he⟩), fun v ↦ by
      have hk := hkcl (Sum.inl v)
      rw [edgeDiv_substEdge_inl N e₀ hne M i (M.edgeDiv iM M.source) v] at hk
      have hMsink : M.edgeDiv iM M.sink = -M.edgeDiv iM M.source := by
        simpa [unitDemand_apply_right M.source_ne_sink] using
          ((isFlowState_iff _ _ _ _).mp hsM).2 M.sink
      have h1 : M.edgeDiv iM M.source - M.edgeDiv iM M.source = 0 := sub_self _
      have h2 : M.edgeDiv iM M.sink + M.edgeDiv iM M.source = 0 := by rw [hMsink]; ring
      change N.edgeDiv iN v +
        (if v = N.src e₀ then M.edgeDiv iM M.source - M.edgeDiv iM M.source else 0) +
        (if v = N.dst e₀ then M.edgeDiv iM M.sink + M.edgeDiv iM M.source else 0) = _ at hk
      rw [h1, h2, ite_self, ite_self, add_zero, add_zero] at hk
      simpa [substEdge_source, substEdge_sink, unitDemand_def] using hk⟩
    simpa [φN, substEdge_source, substEdge_sink] using hN.2 α φN iN hsN

end SubstEdge

end ImpedanceNetwork

end ElectricalNetwork
