module

public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Dynamics.Teichmuller.IntervalExchange.FirstReturn

/-!
# Measure Vectors, Subtype IET Bridges, Aperiodicity, and Golden-Mean Witnesses

Defines the top-subinterval measure vector `ietMeasureVec`, the restricted interval exchange
transformation `ietRestrictedMap` on the subtype `ietInterval ℓ` together with its pushforward
measure-preservation bridges, iterated induced-interval containment and Poincaré realization,
absence of periodic points when iterated total lengths tend to zero, and concrete `[Nontrivial]`
golden-mean witnesses on `Fin 2`.

## Main declarations

* `Dynamics.ietMeasureVec`, `Dynamics.ietMeasureVec_nonneg`, `Dynamics.sum_ietMeasureVec`:
  top-subinterval measure vector `v(μ) = (μ.real (I_α^t(π, λ)))_{α ∈ 𝒜}` and simplex sum.
* `Dynamics.ietRestrictedMap`, `Dynamics.measurable_ietRestrictedMap`,
  `Dynamics.measurableEmbedding_subtype_ietInterval`, `Dynamics.map_subtype_measurePreserving`,
  `Dynamics.map_subtype_compl_eq_zero`,
  `Dynamics.measure_preimage_ietInterval_of_measurePreserving`: subtype IET restriction and
  measure-preserving pushforward bridges.
* `Dynamics.ietInterval_rauzyVeechLenIter_subset`,
  `Dynamics.exists_pos_iterate_eq_ietMap_rauzyVeechIter`, `Dynamics.ietMap_zero_pos`,
  `Dynamics.ietMap_iterate_ne_self_of_tendsto_zero`,
  `Dynamics.periodicPts_ietMap_inter_ietInterval_eq_empty`: iterated interval nesting and absence
  of periodic points when `|λ^{(n)}| → 0`.
* `Dynamics.finTwoSwapPerm`, `Dynamics.isIrreduciblePermPair_finTwoSwapPerm`,
  `Dynamics.exists_fin_two_golden_pos_cocycle`,
  `Dynamics.exists_fin_two_isInfinitelyRauzyInducible_and_not`: canonical `Fin 2` swap permutation
  and `[Nontrivial]` golden-mean positive cocycle and inducibility witnesses.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Dynamics

section Aperiodicity
variable {𝒜 : Type*} [Fintype 𝒜]
/-- Top-subinterval measure vector `v(μ) = (μ.real (I_α^t(π, λ)))_{α ∈ 𝒜} ∈ ℝ^𝒜`. -/
noncomputable def ietMeasureVec (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (μ : Measure ℝ) : 𝒜 → ℝ :=
  fun α ↦ μ.real (ietTopSubinterval π ℓ α)

/-- Definitional formula for `Dynamics.ietMeasureVec`. -/
lemma ietMeasureVec_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (μ : Measure ℝ) :
    ietMeasureVec π ℓ μ = fun α ↦ μ.real (ietTopSubinterval π ℓ α) := rfl

/-- Coordinate evaluation of `ietMeasureVec π ℓ μ` at label `α`. -/
@[simp, grind =] lemma ietMeasureVec_apply (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (μ : Measure ℝ) (α : 𝒜) :
    ietMeasureVec π ℓ μ α = μ.real (ietTopSubinterval π ℓ α) := rfl

/-- Every coordinate of `ietMeasureVec π ℓ μ` is nonnegative. -/
lemma ietMeasureVec_nonneg (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (μ : Measure ℝ) (α : 𝒜) :
    0 ≤ ietMeasureVec π ℓ μ α := measureReal_nonneg

/-- For a probability measure `μ` supported on `ietInterval ℓ` (`μ (ietInterval ℓ)ᶜ = 0`) with
nonnegative lengths `ℓ`, the entries of `ietMeasureVec π ℓ μ` sum to `1`. -/
theorem sum_ietMeasureVec (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (ietInterval ℓ)ᶜ = 0) :
    (∑ α : 𝒜, ietMeasureVec π ℓ μ α) = 1 := by
  have hm := (prob_compl_eq_zero_iff (measurableSet_ietInterval ℓ)).mp hsupp
  have hJ : μ.real (ietInterval ℓ) = 1 := by simp [Measure.real, hm]
  rw [← hJ, ← iUnion_ietTopSubinterval π hℓ, measureReal_iUnion_fintype
    (pairwise_disjoint_ietTopSubinterval π hℓ) (measurableSet_ietTopSubinterval π ℓ)]; rfl

/-- Restricted interval exchange map `T_{(π, λ)} : J(λ) → J(λ)` on the subtype `ietInterval ℓ`
for nonnegative length vectors `ℓ`. -/
noncomputable def ietRestrictedMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    ietInterval ℓ → ietInterval ℓ :=
        fun x ↦ ⟨ietMap π ℓ x.val, (bijOn_ietMap π hℓ).mapsTo x.property⟩

/-- Definitional formula for `Dynamics.ietRestrictedMap`. -/
lemma ietRestrictedMap_def (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    ietRestrictedMap π hℓ = fun x ↦ ⟨ietMap π ℓ x.val, (bijOn_ietMap π hℓ).mapsTo x.property⟩ := rfl

/-- Underlying real value of `ietRestrictedMap π hℓ x`. -/
@[simp, grind =] lemma coe_ietRestrictedMap_apply (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ α, 0 ≤ ℓ α) (x : ietInterval ℓ) :
    (ietRestrictedMap π hℓ x : ℝ) = ietMap π ℓ x.val := rfl

/-- `ietRestrictedMap π hℓ` is Borel measurable on `ietInterval ℓ`. -/
lemma measurable_ietRestrictedMap (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α) :
    Measurable (ietRestrictedMap π hℓ) :=
  ((measurable_ietMap π hℓ).comp measurable_subtypeVal).subtype_mk

/-- The subtype inclusion `Subtype.val : ietInterval ℓ → ℝ` is a measurable embedding. -/
theorem measurableEmbedding_subtype_ietInterval (ℓ : 𝒜 → ℝ) :
    MeasurableEmbedding (Subtype.val : ietInterval ℓ → ℝ) :=
  MeasurableEmbedding.subtypeVal (measurableSet_ietInterval ℓ)

/-- Pushing a measure on `ietInterval ℓ` preserved by `ietRestrictedMap π hℓ` forward along
`Subtype.val` yields a measure on `ℝ` preserved by `ietMap π ℓ`. -/
theorem map_subtype_measurePreserving {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} (hℓ : ∀ α, 0 ≤ ℓ α)
    {ν : Measure (ietInterval ℓ)} (hmp : MeasurePreserving (ietRestrictedMap π hℓ) ν ν) :
    MeasurePreserving (ietMap π ℓ) (ν.map Subtype.val) (ν.map Subtype.val) :=
  (MeasurePreserving.mk measurable_subtypeVal rfl).of_semiconj hmp (fun _ ↦ rfl)
    (measurable_ietMap π hℓ)

/-- Any measure on `ietInterval ℓ` pushed forward along `Subtype.val` assigns measure zero to
`(ietInterval ℓ)ᶜ`. -/
theorem map_subtype_compl_eq_zero (ℓ : 𝒜 → ℝ) (ν : Measure (ietInterval ℓ)) :
    (ν.map Subtype.val) (ietInterval ℓ)ᶜ = 0 := by
  rw [Measure.map_apply measurable_subtypeVal (measurableSet_ietInterval ℓ).compl]
  have hemp : (Subtype.val : ietInterval ℓ → ℝ) ⁻¹' (ietInterval ℓ)ᶜ = ∅ := by
    ext x; exact ⟨fun h ↦ h x.property, False.elim⟩
  rw [hemp, measure_empty]

/-- Restricted preimages under `ietMap π ℓ` preserve invariant measures supported on `J(λ)`. -/
theorem measure_preimage_ietInterval_of_measurePreserving {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    {μ : Measure ℝ} (hsupp : μ (ietInterval ℓ)ᶜ = 0)
    (hmp : MeasurePreserving (ietMap π ℓ) μ μ) {E : Set ℝ} (hE_meas : MeasurableSet E) :
    μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E := by
  have hdiff : μ (ietMap π ℓ ⁻¹' E \ ietInterval ℓ) = 0 :=
    measure_mono_null (fun x hx ↦ hx.2) hsupp
  have heq : μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ (ietMap π ℓ ⁻¹' E) := by
    rw [Set.inter_comm, ← measure_inter_add_sdiff (ietMap π ℓ ⁻¹' E) (measurableSet_ietInterval ℓ),
      hdiff, add_zero]
  rw [heq, hmp.measure_preimage hE_meas.nullMeasurableSet]

section NonemptyAlphabet
variable [Nonempty 𝒜]
/-- Iterated interval containment `J(λ^{(n)}) ⊆ J(λ)` under `IsInfinitelyRauzyInducible`. -/
theorem ietInterval_rauzyVeechLenIter_subset {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    ietInterval (rauzyVeechLenIter n π ℓ) ⊆ ietInterval ℓ := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    exact (ietInterval_rauzyVeechStep_subset (hind.isPosLengthVec hπ hm k) (hind.2 k)).trans ih

/-- Every induced step `(ietMap π^{(n)} λ^{(n)}) x` on `x ∈ J(λ^{(n)})` is realized by a positive
iterate `(ietMap π ℓ)^[N] x` (`1 ≤ N`) of the original interval exchange map. -/
theorem exists_pos_iterate_eq_ietMap_rauzyVeechIter {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) {x : ℝ}
    (hx : x ∈ ietInterval (rauzyVeechLenIter n π ℓ)) :
    ∃ N : ℕ, 1 ≤ N ∧ (ietMap π ℓ)^[N] x =
      ietMap (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) x := by
  induction n generalizing x with
  | zero => exact ⟨1, le_rfl, rfl⟩
  | succ k ih =>
    have hπk := hind.isIrreduciblePermPair hπ hm k
    have hℓk := hind.isPosLengthVec hπ hm k
    have hnek := hind.2 k
    let Tk := ietMap (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)
    have hret := iterate_rauzyFirstReturnTime_eq_ietMap hπk hm hℓk hnek hx
    change Tk^[rauzyFirstReturnTime (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ) x] x =
      ietMap (rauzyVeechPermIter (k + 1) π ℓ) (rauzyVeechLenIter (k + 1) π ℓ) x at hret
    have hx_k : x ∈ ietInterval (rauzyVeechLenIter k π ℓ) :=
      ietInterval_rauzyVeechStep_subset hℓk hnek hx
    rcases rauzyFirstReturnTime_mem_pair (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ) x with
      hr1 | hr2
    · rw [hr1, Function.iterate_one] at hret
      obtain ⟨N₁, hN₁, heq₁⟩ := ih hx_k
      exact ⟨N₁, hN₁, heq₁.trans hret⟩
    · simp only [mem_singleton_iff] at hr2
      rw [hr2, Function.iterate_succ_apply', Function.iterate_one] at hret
      obtain ⟨N₁, hN₁, heq₁⟩ := ih hx_k
      obtain ⟨N₂, hN₂, heq₂⟩ := ih ((bijOn_ietMap _ hℓk.nonneg).mapsTo hx_k)
      refine ⟨N₂ + N₁, by omega, ?_⟩
      rw [Function.iterate_add_apply, heq₁, heq₂]; exact hret

/-- For an irreducible pair `π` (`2 ≤ |𝒜|`) and positive lengths `ℓ`, `ietMap π ℓ 0 > 0`. -/
theorem ietMap_zero_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) : 0 < ietMap π ℓ 0 := by
  let α₀ : 𝒜 := π.top.symm ⟨0, Fintype.card_pos⟩
  have htop₀ : (π.top α₀ : ℕ) = 0 := by simp [α₀]
  have hleft₀ : ietTopLeft π ℓ α₀ = 0 := by
    rw [ietTopLeft_def]; refine Finset.sum_eq_zero fun β hβ ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, htop₀] at hβ; omega
  have hmem₀ : (0 : ℝ) ∈ ietTopSubinterval π ℓ α₀ := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add, hleft₀, zero_add]
    exact ⟨le_rfl, hℓ α₀⟩
  have hbot_pos : 0 < (π.bot α₀ : ℕ) := hπ.bot_top_symm_zero_pos hm
  let β₀ : 𝒜 := π.bot.symm ⟨0, Fintype.card_pos⟩
  have hbot_β₀ : π.bot β₀ < π.bot α₀ := by rw [Fin.lt_def]; simpa [β₀] using hbot_pos
  have hTx_mem := ietMap_mem_ietBotSubinterval hℓ.nonneg hmem₀
  rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff] at hTx_mem
  have hβ₀_le : ℓ β₀ ≤ ietTopLeft π.swap ℓ α₀ := by
    rw [ietTopLeft_def]
    exact Finset.single_le_sum (fun γ _ ↦ hℓ.nonneg γ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ β₀, hbot_β₀⟩)
  linarith [hℓ β₀, hTx_mem.1]

/-- **Absence of Periodic Points**: if `(π, ℓ)` is infinitely Rauzy–Veech inducible and
`|λ^{(n)}| → 0`, then `ietMap π ℓ` has no periodic points in `ietInterval ℓ`. -/
theorem ietMap_iterate_ne_self_of_tendsto_zero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0))
    {x : ℝ} (hx : x ∈ ietInterval ℓ) {k : ℕ} (hk : 1 ≤ k) : (ietMap π ℓ)^[k] x ≠ x := by
  classical
  intro hper
  let T := ietMap π ℓ
  let O : Finset ℝ := (Finset.range k).image (fun j ↦ T^[j] x)
  have hxO : x ∈ O := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩
  have hiter_J : ∀ j : ℕ, T^[j] x ∈ ietInterval ℓ := fun j ↦ by
    induction j with
    | zero => exact hx
    | succ r ih => rw [Function.iterate_succ_apply']; exact (bijOn_ietMap π hind.1.nonneg).mapsTo ih
  have hO_sub : (O : Set ℝ) ⊆ ietInterval ℓ := by
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hiter_J j
  have hO_inv : ∀ y ∈ O, T y ∈ O := by
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩; rw [Finset.mem_range] at hj
    by_cases hjk : j + 1 < k
    · exact Finset.mem_image.mpr
        ⟨j + 1, Finset.mem_range.mpr hjk, Function.iterate_succ_apply' T j x⟩
    · rw [← Function.iterate_succ_apply' T j x, show j.succ = k by omega, hper]; exact hxO
  have hO_iter : ∀ y ∈ O, ∀ m : ℕ, T^[m] y ∈ O := fun y hy m ↦ by
    induction m with
    | zero => exact hy
    | succ m ih => rw [Function.iterate_succ_apply']; exact hO_inv _ ih
  have hO_inter : ∀ n : ℕ, ∃ y ∈ O, y ∈ ietInterval (rauzyVeechLenIter n π ℓ) := by
    intro n; induction n with
    | zero => exact ⟨x, hxO, hx⟩
    | succ r ih =>
      obtain ⟨y, hyO, hyJr⟩ := ih
      by_cases hyJr1 : y ∈ ietInterval (rauzyVeechLenIter (r + 1) π ℓ)
      · exact ⟨y, hyO, hyJr1⟩
      · obtain ⟨N, _, hTN⟩ := exists_pos_iterate_eq_ietMap_rauzyVeechIter hπ hm hind r hyJr
        exact ⟨ietMap (rauzyVeechPermIter r π ℓ) (rauzyVeechLenIter r π ℓ) y,
          hTN ▸ hO_iter y hyO N, image_ietMap_diff_subset (hind.isIrreduciblePermPair hπ hm r) hm
            (hind.isPosLengthVec hπ hm r) (hind.2 r) ⟨y, ⟨hyJr, hyJr1⟩, rfl⟩⟩
  let Opos : Finset ℝ := O.erase 0
  have hOpos_pos : ∀ z ∈ Opos, 0 < z := fun z hz ↦
    lt_of_le_of_ne (mem_ietInterval_iff.mp (hO_sub (Finset.mem_erase.mp hz).2)).1
      (Finset.mem_erase.mp hz).1.symm
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ z ∈ Opos, ietTotalLength (rauzyVeechLenIter n₀ π ℓ) < z := by
    by_cases hne_pos : Opos.Nonempty
    · let m := Opos.inf' hne_pos id
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne_pos).mpr hOpos_pos
      obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend m hm_pos
      refine ⟨n₀, fun z hz ↦ ?_⟩; have hdist := hn₀ n₀ le_rfl
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (hind.isPosLengthVec hπ hm n₀).ietTotalLength_pos.le] at hdist
      exact hdist.trans_le (Finset.inf'_le id hz)
    · exact ⟨0, fun z hz ↦ (hne_pos ⟨z, hz⟩).elim⟩
  have hO_Jn₀ : ∀ y ∈ O, y ∈ ietInterval (rauzyVeechLenIter n₀ π ℓ) → y = 0 := by
    intro y hyO hyJ; by_contra hy_ne
    exact lt_irrefl _ ((mem_ietInterval_iff.mp hyJ).2.trans
      (hn₀ y (Finset.mem_erase.mpr ⟨hy_ne, hyO⟩)))
  obtain ⟨y₀, hy₀O, hy₀J⟩ := hO_inter n₀
  have hzero_O : (0 : ℝ) ∈ O := hO_Jn₀ y₀ hy₀O hy₀J ▸ hy₀O
  have hzero_Jn₀ : (0 : ℝ) ∈ ietInterval (rauzyVeechLenIter n₀ π ℓ) :=
    mem_ietInterval_iff.mpr ⟨le_rfl, (hind.isPosLengthVec hπ hm n₀).ietTotalLength_pos⟩
  obtain ⟨N, _, hTN⟩ := exists_pos_iterate_eq_ietMap_rauzyVeechIter hπ hm hind n₀ hzero_Jn₀
  have hTn₀_O : ietMap (rauzyVeechPermIter n₀ π ℓ) (rauzyVeechLenIter n₀ π ℓ) 0 ∈ O :=
    hTN ▸ hO_iter 0 hzero_O N
  have hTn₀_zero := hO_Jn₀ _ hTn₀_O
    ((bijOn_ietMap _ (hind.isPosLengthVec hπ hm n₀).nonneg).mapsTo hzero_Jn₀)
  linarith [ietMap_zero_pos (hind.isIrreduciblePermPair hπ hm n₀) hm
    (hind.isPosLengthVec hπ hm n₀)]

/-- Set-theoretic formulation: `periodicPts (ietMap π ℓ) ∩ ietInterval ℓ = ∅` when `(π, ℓ)` is
infinitely Rauzy–Veech inducible and `|λ^{(n)}| → 0`. -/
theorem periodicPts_ietMap_inter_ietInterval_eq_empty {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0)) :
    periodicPts (ietMap π ℓ) ∩ ietInterval ℓ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨k, hk_pos, hper⟩, hxJ⟩
  exact ietMap_iterate_ne_self_of_tendsto_zero hπ hm hind htend hxJ hk_pos hper

end NonemptyAlphabet
end Aperiodicity

/-! ### 3. Nontrivial Golden-Mean Witnesses on `Fin 2` -/

section Witnesses

/-- Canonical `2`-letter irreducible permutation pair on `Fin 2`, with identity top ordering and
transposed bottom ordering. -/
def finTwoSwapPerm : PermPair (Fin 2) :=
  let e : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  ⟨e, (Equiv.swap 0 1).trans e⟩

/-- The top permutation of `finTwoSwapPerm` acts as the identity on `Fin 2`. -/
@[simp, grind =] lemma finTwoSwapPerm_top_val (i : Fin 2) :
    (finTwoSwapPerm.top i : ℕ) = i := rfl

/-- The bottom permutation of `finTwoSwapPerm` swaps `0` and `1` in `Fin 2`. -/
@[simp, grind =] lemma finTwoSwapPerm_bot_val (i : Fin 2) :
    (finTwoSwapPerm.bot i : ℕ) = (Equiv.swap (0 : Fin 2) 1 i : ℕ) := rfl

/-- The canonical `2`-letter swap permutation pair `finTwoSwapPerm` is irreducible. -/
theorem isIrreduciblePermPair_finTwoSwapPerm : IsIrreduciblePermPair finTwoSwapPerm := by
  rw [isIrreduciblePermPair_iff]; intro k hk1 hk2 heq
  obtain rfl : k = 1 := by change k < 2 at hk2; omega
  have hmem := Set.ext_iff.mp heq 0; simp at hmem

/-- The rightmost top label of `finTwoSwapPerm` is `1`. -/
@[simp] theorem topRightLabel_finTwoSwapPerm : topRightLabel finTwoSwapPerm = 1 :=
  finTwoSwapPerm.top.injective (Fin.ext (by rw [coe_top_topRightLabel]; decide))

/-- The rightmost bottom label of `finTwoSwapPerm` is `0`. -/
@[simp] theorem botRightLabel_finTwoSwapPerm : botRightLabel finTwoSwapPerm = 0 :=
  finTwoSwapPerm.bot.injective (Fin.ext (by rw [coe_bot_botRightLabel]; decide))

private lemma finTwoSwapPerm_labels :
    topRightLabel finTwoSwapPerm = 1 ∧ botRightLabel finTwoSwapPerm = 0 ∧
      rvZeroPerm finTwoSwapPerm = finTwoSwapPerm ∧
      rvZeroPerm finTwoSwapPerm.swap = finTwoSwapPerm.swap := by
  refine ⟨topRightLabel_finTwoSwapPerm, botRightLabel_finTwoSwapPerm, ?_, ?_⟩
  · refine PermPair.ext (by ext i; rfl) (Equiv.ext fun i ↦ Fin.ext ?_)
    fin_cases i
    · rw [rvZeroPerm_bot_apply, topRightLabel_finTwoSwapPerm]
      exact coe_rvCycle_last (by decide) (by decide)
    · rw [rvZeroPerm_bot_apply, topRightLabel_finTwoSwapPerm]
      exact coe_rvCycle_of_le le_rfl
  · have hts : topRightLabel finTwoSwapPerm.swap = 0 := by simp
    refine PermPair.ext (by ext i; rfl) (Equiv.ext fun i ↦ Fin.ext ?_)
    fin_cases i
    · rw [rvZeroPerm_bot_apply, hts]; exact coe_rvCycle_of_le le_rfl
    · rw [rvZeroPerm_bot_apply, hts]; exact coe_rvCycle_last (by decide) (by decide)

private noncomputable def goldenVal : ℝ := (Real.sqrt 5 - 1) / 2

private noncomputable def goldenBaseLen : Fin 2 → ℝ := fun i ↦ if i = 0 then goldenVal else 1

private def goldenCocycleMat : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 2 else 1

private lemma golden_arith :
    0 < goldenVal ∧ goldenVal < 1 ∧ 1 - goldenVal = goldenVal ^ 2 ∧
      goldenVal - goldenVal ^ 2 = goldenVal ^ 2 * goldenVal := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by dsimp [goldenVal]; linarith, by dsimp [goldenVal]; linarith, ?_, ?_⟩ <;>
    { dsimp [goldenVal]; nlinarith [hsq] }

private lemma golden_two_step {c : ℝ} (hc : 0 < c) :
    rauzyVeechIter 1 finTwoSwapPerm (c • goldenBaseLen) =
      (finTwoSwapPerm, fun i : Fin 2 ↦ if i = 0 then c * goldenVal else c * goldenVal ^ 2) ∧
    rauzyVeechIter 2 finTwoSwapPerm (c • goldenBaseLen) =
      (finTwoSwapPerm, (c * goldenVal ^ 2) • goldenBaseLen) ∧
    (c • goldenBaseLen) (topRightLabel finTwoSwapPerm) ≠
      (c • goldenBaseLen) (botRightLabel finTwoSwapPerm) ∧
    (rauzyVeechLenIter 1 finTwoSwapPerm (c • goldenBaseLen))
        (topRightLabel (rauzyVeechPermIter 1 finTwoSwapPerm (c • goldenBaseLen))) ≠
      (rauzyVeechLenIter 1 finTwoSwapPerm (c • goldenBaseLen))
        (botRightLabel (rauzyVeechPermIter 1 finTwoSwapPerm (c • goldenBaseLen))) ∧
    rauzyVeechCocycleMatrix 0 2 finTwoSwapPerm (c • goldenBaseLen) = goldenCocycleMat := by
  obtain ⟨hg_pos, hg_lt1, h1g, hgg2⟩ := golden_arith
  obtain ⟨ht, hb, hrv0, hrv1⟩ := finTwoSwapPerm_labels
  have h0_lt : (c • goldenBaseLen) (botRightLabel finTwoSwapPerm) <
      (c • goldenBaseLen) (topRightLabel finTwoSwapPerm) := by
    rw [ht, hb]; simp only [Pi.smul_apply, smul_eq_mul, goldenBaseLen]
    change c * goldenVal < c * 1; exact mul_lt_mul_of_pos_left hg_lt1 hc
  have hstep1 : rauzyVeechStep finTwoSwapPerm (c • goldenBaseLen) =
      (finTwoSwapPerm, fun i : Fin 2 ↦ if i = 0 then c * goldenVal else c * goldenVal ^ 2) := by
    rw [rauzyVeechStep_of_typeZero h0_lt, hrv0]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    fin_cases i
    · change rvZeroLen finTwoSwapPerm _ 0 = _; rw [rvZeroLen_of_ne _ _ (by rw [ht]; decide)]
      simp [goldenBaseLen]
    · change rvZeroLen finTwoSwapPerm _ 1 = _; rw [← ht, rvZeroLen_topRightLabel, ht, hb]
      simp only [Pi.smul_apply, smul_eq_mul, goldenBaseLen]
      change c * 1 - c * goldenVal = c * goldenVal ^ 2; linear_combination c * h1g
  let ℓ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then c * goldenVal else c * goldenVal ^ 2
  have h1_lt : ℓ₁ (topRightLabel finTwoSwapPerm) < ℓ₁ (botRightLabel finTwoSwapPerm) := by
    rw [ht, hb]; change c * goldenVal ^ 2 < c * goldenVal
    exact mul_lt_mul_of_pos_left (by nlinarith [hg_pos, hg_lt1]) hc
  have hstep2 : rauzyVeechStep finTwoSwapPerm ℓ₁ =
      (finTwoSwapPerm, (c * goldenVal ^ 2) • goldenBaseLen) := by
    rw [rauzyVeechStep_of_typeOne h1_lt, hrv1, PermPair.swap_swap]
    refine Prod.ext rfl (funext fun i ↦ ?_)
    have hts : topRightLabel finTwoSwapPerm.swap = 0 := by rw [topRightLabel_swap, hb]
    have hbs : botRightLabel finTwoSwapPerm.swap = 1 := by rw [botRightLabel_swap, ht]
    fin_cases i
    · change rvZeroLen finTwoSwapPerm.swap ℓ₁ 0 = (c * goldenVal ^ 2) * goldenVal
      rw [← hts, rvZeroLen_topRightLabel, hts, hbs]
      change c * goldenVal - c * goldenVal ^ 2 = _; linear_combination c * hgg2
    · change rvZeroLen finTwoSwapPerm.swap ℓ₁ 1 = (c * goldenVal ^ 2) * 1
      rw [rvZeroLen_of_ne _ _ (by rw [hts]; decide)]; simp [ℓ₁]
  have hit1 : rauzyVeechIter 1 finTwoSwapPerm (c • goldenBaseLen) = (finTwoSwapPerm, ℓ₁) :=
    hstep1
  have hit2 : rauzyVeechIter 2 finTwoSwapPerm (c • goldenBaseLen) =
      (finTwoSwapPerm, (c * goldenVal ^ 2) • goldenBaseLen) := by
    rw [rauzyVeechIter_succ, hit1]; exact hstep2
  have hmat1 : rauzyVeechStepMatrix 0 finTwoSwapPerm (c • goldenBaseLen) = elemAddMat 1 0 := by
    rw [rauzyVeechStepMatrix_zero, rauzyVeechMatrix_of_typeZero h0_lt, ht, hb]
  have hmat2 : rauzyVeechStepMatrix 1 finTwoSwapPerm (c • goldenBaseLen) = elemAddMat 0 1 := by
    rw [rauzyVeechStepMatrix_def, rauzyVeechPermIter_def, rauzyVeechLenIter_def, hit1,
      rauzyVeechMatrix_of_typeOne h1_lt, hb, ht]
  have hcoc : rauzyVeechCocycleMatrix 0 2 finTwoSwapPerm (c • goldenBaseLen) =
      goldenCocycleMat := by
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le 1), rauzyVeechCocycleMatrix_one_step,
      hmat1, hmat2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, elemAddMat_apply, goldenCocycleMat]
  refine ⟨hit1, hit2, ne_of_gt h0_lt, ?_, hcoc⟩
  rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, hit1]; exact ne_of_lt h1_lt

private lemma golden_even_iter (k : ℕ) : rauzyVeechIter (2 * k) finTwoSwapPerm goldenBaseLen =
      (finTwoSwapPerm, ((goldenVal ^ 2) ^ k) • goldenBaseLen) := by
  obtain ⟨hg_pos, _, _, _⟩ := golden_arith
  induction k with
  | zero =>
    change rauzyVeechIter 0 finTwoSwapPerm goldenBaseLen = (finTwoSwapPerm, (1 : ℝ) • goldenBaseLen)
    rw [rauzyVeechIter_zero, one_smul]
  | succ k ih =>
    have hc : 0 < (goldenVal ^ 2) ^ k := by positivity
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, rauzyVeechIter_add (2 * k) 2,
      rauzyVeechPermIter_def, rauzyVeechLenIter_def, ih, (golden_two_step hc).2.1, ← pow_succ]

private lemma golden_isInfinitelyRauzyInducible :
    IsInfinitelyRauzyInducible finTwoSwapPerm goldenBaseLen := by
  obtain ⟨hg_pos, _, _, _⟩ := golden_arith
  refine ⟨fun i ↦ by fin_cases i <;> simp [goldenBaseLen, hg_pos], fun n ↦ ?_⟩
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hc : 0 < (goldenVal ^ 2) ^ k := by positivity
    rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, golden_even_iter k]
    exact (golden_two_step hc).2.2.1
  · have hc : 0 < (goldenVal ^ 2) ^ k := by positivity
    have heq := rauzyVeechIter_add (2 * k) 1 finTwoSwapPerm goldenBaseLen
    rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, golden_even_iter k] at heq
    rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, heq]
    exact (golden_two_step hc).2.2.2.1

/-- The golden-mean `2`-interval exchange on `Fin 2` is irreducible, infinitely Rauzy–Veech
inducible, and has period-`2` strictly positive cocycle matrix `M` (`M_{i, j} ≥ 1`) on every block
`[2k, 2k + 2)`. -/
theorem exists_fin_two_golden_pos_cocycle :
    ∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℤ),
      IsIrreduciblePermPair π ∧ IsInfinitelyRauzyInducible π ℓ ∧
      (∀ i j, 1 ≤ M i j) ∧ ∀ k, rauzyVeechCocycleMatrix (2 * k) (2 * k + 2) π ℓ = M := by
  refine ⟨finTwoSwapPerm, goldenBaseLen, goldenCocycleMat, isIrreduciblePermPair_finTwoSwapPerm,
    golden_isInfinitelyRauzyInducible, fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    fun k ↦ ?_⟩
  obtain ⟨hg_pos, _, _, _⟩ := golden_arith
  have hc : 0 < (goldenVal ^ 2) ^ k := by positivity
  rw [rauzyVeechCocycleMatrix_add_shift (2 * k) 2, rauzyVeechPermIter_def,
    rauzyVeechLenIter_def, golden_even_iter k]
  exact (golden_two_step hc).2.2.2.2

/-- Nontrivial positive and negative witnesses for `IsInfinitelyRauzyInducible` on `Fin 2`,
both within the positive length cone `IsPosLengthVec`. -/
theorem exists_fin_two_isInfinitelyRauzyInducible_and_not :
    (∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ),
      IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧ IsInfinitelyRauzyInducible π ℓ) ∧
    (∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ),
      IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧ ¬ IsInfinitelyRauzyInducible π ℓ) := by
  refine ⟨⟨finTwoSwapPerm, goldenBaseLen, isIrreduciblePermPair_finTwoSwapPerm,
    golden_isInfinitelyRauzyInducible.1, golden_isInfinitelyRauzyInducible⟩,
    ⟨finTwoSwapPerm, fun _ ↦ 1, isIrreduciblePermPair_finTwoSwapPerm,
      fun _ ↦ zero_lt_one, ?_⟩⟩
  rw [isInfinitelyRauzyInducible_iff, not_and, not_forall]
  exact fun _ ↦ ⟨0, by simp⟩

end Witnesses

end Dynamics
