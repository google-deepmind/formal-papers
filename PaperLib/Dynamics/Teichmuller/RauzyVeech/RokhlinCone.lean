module

public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity

import PaperLib.Dynamics.Teichmuller.IntervalExchange.FirstReturn

/-!
# Rokhlin Measure Cone Cocycle and Measure-Vector Injectivity

Formalizes the iterated Rokhlin measure-vector cocycle `v^{(a)}(μ) = B_{a+1} ⋯ B_b v^{(b)}(μ)`,
the nested Rokhlin measure cone inclusion for invariant Borel probability measures supported on
`ietInterval ℓ`, and Rokhlin-tower injectivity of the top-subinterval measure vector map both on
`Measure ℝ` and on the subtype `Measure (ietInterval ℓ)` when iterated interval lengths tend to
zero.

## Main declarations

* `Dynamics.rauzyVeechCocycleMatrix_mulVec_ietMeasureVec`,
  `Dynamics.rauzyVeechCocycleMatrix_mulVec_ietMeasureVec_of_le`: iterated and block Rokhlin
  measure-vector cocycle transitions for invariant finite measures.
* `Dynamics.ietMeasureVec_mem_rokhlinCone`: nested Rokhlin measure cone inclusion
  `(⋂ n, (B_1 ⋯ B_n)(ℝ_{≥ 0}^𝒜)) ∩ {v ∈ ℝ_{≥ 0}^𝒜 | ∑ α, v α = 1}`.
* `Dynamics.eq_of_ietMeasureVec_eq`, `Dynamics.eq_of_ietMeasureVec_map_subtype_eq`: injectivity of
  the top-subinterval measure map on invariant probability measures when `|λ^{(n)}| → 0`.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix Topology

namespace Dynamics

section MatrixCastAux

private lemma map_intCast_one {𝒜 : Type*} [DecidableEq 𝒜] :
    (1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

section FintypeMatrixCast
variable {𝒜 : Type*} [Fintype 𝒜]

private lemma map_intCast_mul (A B : Matrix 𝒜 𝒜 ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma int_matrix_inv_mulVec [DecidableEq 𝒜] {B : Matrix 𝒜 𝒜 ℤ} (hdet : B.det = 1)
    (v : 𝒜 → ℝ) : (B⁻¹).map (Int.cast : ℤ → ℝ) *ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ v) = v := by
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (by rw [hdet]; exact isUnit_one)
  have hmap : (B⁻¹).map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, h1, map_intCast_one]
  rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]

end FintypeMatrixCast
end MatrixCastAux

section MeasureApproxAux

private lemma measure_eq_of_approx_zero_Ico {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] {L : ℝ}
    (hsupp₁ : μ₁ (Set.Ico 0 L)ᶜ = 0) (hsupp₂ : μ₂ (Set.Ico 0 L)ᶜ = 0)
    (hle : ∀ d : ℝ, 0 < d → d ≤ L → ∀ ε > 0, ε < d →
      μ₁ (Set.Ico 0 (d - ε)) ≤ μ₂ (Set.Ico 0 d))
    (hle' : ∀ d : ℝ, 0 < d → d ≤ L → ∀ ε > 0, ε < d →
      μ₂ (Set.Ico 0 (d - ε)) ≤ μ₁ (Set.Ico 0 d)) :
    μ₁ = μ₂ := by
  have h0_le : ∀ (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁],
      (∀ d : ℝ, 0 < d → d ≤ L → ∀ ε > 0, ε < d →
        ν₁ (Set.Ico 0 (d - ε)) ≤ ν₂ (Set.Ico 0 d)) →
      ∀ d : ℝ, 0 ≤ d → d ≤ L → ν₁ (Set.Ico 0 d) ≤ ν₂ (Set.Ico 0 d) := by
    intro ν₁ ν₂ _ hstep d hd0 hdL
    rcases eq_or_lt_of_le hd0 with rfl | hd_pos
    · simp
    · let s : ℕ → Set ℝ := fun k ↦ Set.Ico 0 (d - d / ((k : ℝ) + 2))
      have hmono : Monotone s := fun i j hij ↦ Set.Ico_subset_Ico_right <| sub_le_sub_left
        (div_le_div_of_nonneg_left hd_pos.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hij 2)) d
      have hunion : (⋃ k : ℕ, s k) = Set.Ico 0 d := by
        ext x; simp only [s, mem_iUnion, mem_Ico]
        refine ⟨fun ⟨k, h0x, hxd⟩ ↦ ⟨h0x, ?_⟩, fun ⟨h0x, hxd⟩ ↦ ?_⟩
        · have : 0 < d / ((k : ℝ) + 2) := div_pos hd_pos (by positivity)
          linarith
        · obtain ⟨k, hk⟩ := exists_nat_gt (d / (d - x))
          have hdx : 0 < d - x := by linarith
          have hk2 : d / (d - x) < (k : ℝ) + 2 := by linarith
          have hdiv : d / ((k : ℝ) + 2) < d - x := (div_lt_iff₀ (by positivity)).mpr <| by
            have := (div_lt_iff₀ hdx).mp hk2; linarith
          exact ⟨k, h0x, by linarith⟩
      have htend := hunion ▸ MeasureTheory.tendsto_measure_iUnion_atTop (μ := ν₁) hmono
      refine le_of_tendsto htend (Eventually.of_forall fun k ↦ hstep d hd_pos hdL _
        (div_pos hd_pos (by positivity)) ?_)
      have := div_lt_div_of_pos_left hd_pos zero_lt_one (show (1 : ℝ) < (k : ℝ) + 2 by linarith)
      linarith
  have h0_eq : ∀ d : ℝ, 0 ≤ d → d ≤ L → μ₁ (Set.Ico 0 d) = μ₂ (Set.Ico 0 d) :=
    fun d hd0 hdL ↦ le_antisymm (h0_le μ₁ μ₂ hle d hd0 hdL) (h0_le μ₂ μ₁ hle' d hd0 hdL)
  have hsub_eq : ∀ c d : ℝ, 0 ≤ c → c ≤ d → d ≤ L → μ₁ (Set.Ico c d) = μ₂ (Set.Ico c d) := by
    intro c d hc hcd hdL
    have hu : Set.Ico 0 c ∪ Set.Ico c d = Set.Ico 0 d := Set.Ico_union_Ico_eq_Ico hc hcd
    have hdisj : Disjoint (Set.Ico 0 c) (Set.Ico c d) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    have h1 : μ₁ (Set.Ico 0 c) + μ₁ (Set.Ico c d) = μ₁ (Set.Ico 0 d) :=
      (measure_union hdisj measurableSet_Ico).symm.trans (congrArg _ hu)
    have h2 : μ₂ (Set.Ico 0 c) + μ₂ (Set.Ico c d) = μ₂ (Set.Ico 0 d) :=
      (measure_union hdisj measurableSet_Ico).symm.trans (congrArg _ hu)
    rw [h0_eq c hc (hcd.trans hdL), h0_eq d (hc.trans hcd) hdL] at h1
    exact WithTop.add_left_cancel (measure_ne_top μ₂ _) (h1.trans h2.symm)
  have hcap : ∀ (ν : Measure ℝ) (a b : ℝ), ν (Set.Ico 0 L)ᶜ = 0 →
      ν (Set.Ico a b) = ν (Set.Ico (max a 0) (min b L)) := by
    intro ν a b hν
    have hdiff : ν (Set.Ico a b \ Set.Ico 0 L) = 0 := measure_mono_null (fun x hx ↦ hx.2) hν
    rw [← Set.Ico_inter_Ico,
      ← measure_inter_add_sdiff (Set.Ico a b) (measurableSet_Ico (a := (0 : ℝ)) (b := L)),
      hdiff, add_zero]
  refine Measure.ext_of_Ico_finite μ₁ μ₂ (by simp) fun a b _ ↦ ?_
  rw [hcap μ₁ a b hsupp₁, hcap μ₂ a b hsupp₂]
  by_cases hlt : max a 0 < min b L
  · exact hsub_eq (max a 0) (min b L) (le_max_right a 0) hlt.le (min_le_right b L)
  · rw [Set.Ico_eq_empty hlt, measure_empty, measure_empty]

end MeasureApproxAux

section RokhlinCone
variable {𝒜 : Type*} [Fintype 𝒜]
private lemma ietTopSubinterval_eq_Ico (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopSubinterval π ℓ α = Set.Ico (ietTopLeft π ℓ α) (ietTopLeft π ℓ α + ℓ α) := by
  rw [ietTopSubinterval_def, ← ietTopLeft_def, ← ietTopRight_def, ietTopRight_eq_add]

private lemma ietBotSubinterval_eq_Ico (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietBotSubinterval π ℓ α = Set.Ico (ietTopLeft π.swap ℓ α) (ietTopLeft π.swap ℓ α + ℓ α) := by
  rw [← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico]

private lemma measure_image_rigid_floor {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hℓ : ∀ γ, 0 ≤ ℓ γ) {μ : Measure ℝ}
    (hinv : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E)
    {S : Set ℝ} (hS_sub : S ⊆ ietInterval ℓ) (hS_meas : MeasurableSet S) (r : ℕ) :
    μ ((ietMap π ℓ)^[r] '' S) = μ S := by
  induction r generalizing S with
  | zero => simp
  | succ k ih =>
    have hbij := bijOn_ietMap π hℓ
    have hTS_sub : ietMap π ℓ '' S ⊆ ietInterval ℓ := by
      rintro y ⟨x, hxS, rfl⟩; exact hbij.mapsTo (hS_sub hxS)
    have hpre : ietInterval ℓ ∩ ietMap π ℓ ⁻¹' (ietMap π ℓ '' S) = S := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_image]
      refine ⟨fun ⟨hxJ, y, hyS, hyx⟩ ↦ ?_, fun hxS ↦ ⟨hS_sub hxS, x, hxS, rfl⟩⟩
      exact hbij.injOn (hS_sub hyS) hxJ hyx ▸ hyS
    have hTS_meas : MeasurableSet (ietMap π ℓ '' S) := by
      have heq : ietMap π ℓ '' S = ietInterval ℓ ∩ ietMap π.swap ℓ ⁻¹' S := by
        ext y; simp only [mem_image, mem_inter_iff, mem_preimage]
        refine ⟨fun ⟨x, hxS, hxy⟩ ↦ ⟨hxy ▸ hbij.mapsTo (hS_sub hxS), ?_⟩,
          fun ⟨_, hswap⟩ ↦ ⟨ietMap π.swap ℓ y, hswap, ietMap_ietMap_swap π hℓ y⟩⟩
        rw [← hxy, ietMap_swap_ietMap π hℓ]; exact hxS
      rw [heq]
      exact (measurableSet_ietInterval ℓ).inter (hS_meas.preimage (measurable_ietMap π.swap hℓ))
    have himg : (ietMap π ℓ)^[k + 1] '' S = (ietMap π ℓ)^[k] '' (ietMap π ℓ '' S) := by
      rw [Function.iterate_succ, Set.image_comp]
    rw [himg, ih hTS_sub hTS_meas, ← hinv _ hTS_sub hTS_meas, hpre]


section NonemptyAlphabet
variable [Nonempty 𝒜]
private lemma iter_measure_invariance_and_cocycle {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hinv : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ E)
    (n : ℕ) : (∀ E ⊆ ietInterval (rauzyVeechLenIter n π ℓ), MeasurableSet E →
      μ (ietInterval (rauzyVeechLenIter n π ℓ) ∩
          ietMap (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) ⁻¹' E) = μ E) ∧
      ietMeasureVec π ℓ μ = (rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ
        ietMeasureVec (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) μ := by
  classical
  induction n with
  | zero =>
    refine ⟨hinv, ?_⟩
    rw [rauzyVeechCocycleMatrix_self, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero]
    change ietMeasureVec π ℓ μ = ((1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ ietMeasureVec π ℓ μ
    rw [map_intCast_one, Matrix.one_mulVec]
  | succ k ih =>
    obtain ⟨hinv_k, hvec_k⟩ := ih
    have hπk := hind.isIrreduciblePermPair hπ hm k
    have hℓk := hind.isPosLengthVec hπ hm k
    have hnek := hind.2 k
    refine ⟨fun E hEs hEm ↦ ietMap_rauzyVeechStep_measure_preimage hπk hm hℓk hnek hinv_k hEs hEm,
      ?_⟩
    have hstep := rauzyVeechMatrix_mulVec_measureReal hπk hm hℓk hnek hinv_k
    rw [hvec_k, rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), map_intCast_mul,
      ← Matrix.mulVec_mulVec, rauzyVeechStepMatrix_def]
    congr 1

/-- Iterated Rokhlin measure-vector cocycle identity `v(μ) = B_1 ⋯ B_n v^{(n)}(μ)` for any
`ietMap π ℓ`-invariant finite measure `μ` supported on `ietInterval ℓ`. -/
theorem rauzyVeechCocycleMatrix_mulVec_ietMeasureVec {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (ietInterval ℓ)ᶜ = 0) (hmp : MeasurePreserving (ietMap π ℓ) μ μ) (n : ℕ) :
    ietMeasureVec π ℓ μ = (rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ
      ietMeasureVec (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) μ :=
  (iter_measure_invariance_and_cocycle hπ hm hind
    (fun _ _ hEm ↦ measure_preimage_ietInterval_of_measurePreserving hsupp hmp hEm) n).2

/-- Block Rokhlin measure-vector cocycle identity `v^{(a)}(μ) = B_{a+1} ⋯ B_b v^{(b)}(μ)` for
`a ≤ b` and any `ietMap π ℓ`-invariant finite measure `μ` supported on `ietInterval ℓ`. -/
theorem rauzyVeechCocycleMatrix_mulVec_ietMeasureVec_of_le {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (ietInterval ℓ)ᶜ = 0) (hmp : MeasurePreserving (ietMap π ℓ) μ μ)
    {a b : ℕ} (hab : a ≤ b) :
    ietMeasureVec (rauzyVeechPermIter a π ℓ) (rauzyVeechLenIter a π ℓ) μ =
      (rauzyVeechCocycleMatrix a b π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ
        ietMeasureVec (rauzyVeechPermIter b π ℓ) (rauzyVeechLenIter b π ℓ) μ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hinv_a := (iter_measure_invariance_and_cocycle hπ hm hind
    (fun _ _ hEm ↦ measure_preimage_ietInterval_of_measurePreserving hsupp hmp hEm) a).1
  have hstep_d := (iter_measure_invariance_and_cocycle (hind.isIrreduciblePermPair hπ hm a) hm
    (hind.iter hπ hm a) hinv_a d).2
  have hp : rauzyVeechPermIter d (rauzyVeechPermIter a π ℓ) (rauzyVeechLenIter a π ℓ) =
      rauzyVeechPermIter (a + d) π ℓ := congrArg Prod.fst (rauzyVeechIter_add a d π ℓ).symm
  have hl : rauzyVeechLenIter d (rauzyVeechPermIter a π ℓ) (rauzyVeechLenIter a π ℓ) =
      rauzyVeechLenIter (a + d) π ℓ := congrArg Prod.snd (rauzyVeechIter_add a d π ℓ).symm
  rw [rauzyVeechCocycleMatrix_add_shift, ← hp, ← hl]; exact hstep_d

/-- **Rokhlin Measure Cone Inclusion**: for any `ietMap π ℓ`-invariant probability measure `μ`
supported on `ietInterval ℓ`, `ietMeasureVec π ℓ μ` lies in the nested cone intersection
`(⋂ n, (B_1 ⋯ B_n)(ℝ_{≥ 0}^𝒜)) ∩ {v ∈ ℝ_{≥ 0}^𝒜 | ∑ α, v α = 1}`. -/
theorem ietMeasureVec_mem_rokhlinCone {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hsupp : μ (ietInterval ℓ)ᶜ = 0)
    (hmp : MeasurePreserving (ietMap π ℓ) μ μ) : ietMeasureVec π ℓ μ ∈
      (⋂ n : ℕ, ((rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ)).mulVec ''
        {w : 𝒜 → ℝ | ∀ α, 0 ≤ w α}) ∩
      {v : 𝒜 → ℝ | (∀ α, 0 ≤ v α) ∧ ∑ α, v α = 1} :=
  ⟨mem_iInter.mpr fun n ↦ ⟨ietMeasureVec (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) μ,
      fun α ↦ ietMeasureVec_nonneg _ _ μ α,
      (rauzyVeechCocycleMatrix_mulVec_ietMeasureVec hπ hm hind hsupp hmp n).symm⟩,
    ⟨fun α ↦ ietMeasureVec_nonneg π ℓ μ α, sum_ietMeasureVec π hind.1.nonneg hsupp⟩⟩

private lemma coe_rvZeroPerm_bot_apply [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : 𝒜) :
    ((rvZeroPerm π).bot γ : ℕ) =
      if γ = botRightLabel π then (π.bot (topRightLabel π) : ℕ) + 1
      else if (π.bot γ : ℕ) ≤ (π.bot (topRightLabel π) : ℕ) then (π.bot γ : ℕ)
      else (π.bot γ : ℕ) + 1 := by
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hkm : (π.bot (topRightLabel π) : ℕ) + 1 < Fintype.card 𝒜 := by
    have := bot_lt_card_sub_one_iff.mpr hab; omega
  rw [rvZeroPerm_bot_apply]
  split_ifs with hγb hle
  · subst hγb; exact coe_rvCycle_last hkm (coe_bot_botRightLabel π)
  · exact coe_rvCycle_of_le hle
  · have hltm : (π.bot γ : ℕ) + 1 < Fintype.card 𝒜 := by
      have := bot_lt_card_sub_one_iff.mpr hγb; omega
    exact coe_rvCycle_of_gt_of_lt (by omega) hltm

private lemma bot_subset_typeZero {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hgt : ℓ (botRightLabel π) < ℓ (topRightLabel π)) (β : 𝒜) :
    ∃ α : 𝒜, ietBotSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) β ⊆ ietBotSubinterval π ℓ α := by
  classical
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  let k : Fin (Fintype.card 𝒜) := π.bot (topRightLabel π)
  have hb_new : ((rvZeroPerm π).bot (botRightLabel π) : ℕ) = (k : ℕ) + 1 := by
    rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [k]
  by_cases hβb : β = botRightLabel π
  · subst hβb; refine ⟨topRightLabel π, ?_⟩
    have hleft : ietTopLeft (rvZeroPerm π).swap (rvZeroLen π ℓ) (botRightLabel π) =
        ietTopLeft π.swap ℓ (topRightLabel π) + (ℓ (topRightLabel π) - ℓ (botRightLabel π)) := by
      rw [ietTopLeft_def, ietTopLeft_def, PermPair.swap_top, PermPair.swap_top]
      have hflt : (Finset.univ.filter fun γ ↦ (rvZeroPerm π).bot γ <
          (rvZeroPerm π).bot (botRightLabel π)) =
          insert (topRightLabel π) (Finset.univ.filter fun γ ↦ π.bot γ < k) := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, hb_new, coe_rvZeroPerm_bot_apply hπ hm γ]
        split_ifs with hγb hle
        · subst hγb; rw [coe_bot_botRightLabel]
          exact ⟨by omega, fun h ↦ h.elim (fun e ↦ (hab.symm e).elim) (by omega)⟩
        · refine ⟨fun _ ↦ ?_, fun h ↦ h.elim (fun e ↦ ?_) (by omega)⟩
          · rcases eq_or_lt_of_le hle with heq | hlt
            · exact Or.inl (π.bot.injective (Fin.ext heq))
            · exact Or.inr hlt
          · subst e; change (k : ℕ) < (k : ℕ) + 1; omega
        · exact ⟨by omega, fun h ↦ h.elim (fun e ↦ by subst e; exact (hle le_rfl).elim)
            (by omega)⟩
      rw [hflt, Finset.sum_insert (by simp [k]), rvZeroLen_topRightLabel, add_comm]
      congr 1; refine Finset.sum_congr rfl fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      rintro rfl; exact lt_irrefl _ hγ
    rw [ietBotSubinterval_eq_Ico, ietBotSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hab.symm]
    exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hleft : ietTopLeft (rvZeroPerm π).swap (rvZeroLen π ℓ) β = ietTopLeft π.swap ℓ β := by
      rw [ietTopLeft_def, ietTopLeft_def, PermPair.swap_top, PermPair.swap_top]
      by_cases hβle : (π.bot β : ℕ) ≤ (k : ℕ)
      · have hβ_new : ((rvZeroPerm π).bot β : ℕ) = (π.bot β : ℕ) := by
          rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [hβb, hβle, k]
        refine Finset.sum_congr ?_ fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
        · ext γ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hβ_new,
            coe_rvZeroPerm_bot_apply hπ hm γ]
          split_ifs with hγb
          · subst hγb; rw [coe_bot_botRightLabel]; omega
          · rfl
          · omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ
          rintro rfl; change (k : ℕ) < (π.bot β : ℕ) at hγ; omega
      · have hβ_new : ((rvZeroPerm π).bot β : ℕ) = (π.bot β : ℕ) + 1 := by
          rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [hβb, hβle, k]
        have hflt1 : (Finset.univ.filter fun γ ↦ (rvZeroPerm π).bot γ < (rvZeroPerm π).bot β) =
            insert (topRightLabel π) (insert (botRightLabel π)
              ((Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase (topRightLabel π))) := by
          ext γ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, Fin.lt_def, hβ_new, coe_rvZeroPerm_bot_apply hπ hm γ]
          by_cases hγa : γ = topRightLabel π
          · subst hγa; simp only [hab, ↓reduceIte, le_rfl, true_or, iff_true]
            change (k : ℕ) < _; omega
          · split_ifs with hγb hle
            · subst hγb; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by omega⟩
            · simp only [hγa, hγb, false_or, ne_eq, not_false_eq_true, true_and]; omega
            · simp only [hγa, hγb, false_or, ne_eq, not_false_eq_true, true_and]; omega
        have ha_mem : topRightLabel π ∈ Finset.univ.filter fun γ ↦ π.bot γ < π.bot β := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          change (k : ℕ) < _; omega
        have hb_not : botRightLabel π ∉
            (Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase (topRightLabel π) := by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            coe_bot_botRightLabel]
          have := (π.bot β).isLt; omega
        rw [hflt1, Finset.sum_insert (by simp [hab]), Finset.sum_insert hb_not,
          rvZeroLen_topRightLabel, rvZeroLen_of_ne π ℓ hab.symm,
          ← Finset.add_sum_erase _ ℓ ha_mem]
        have hsum_eq : ∑ x ∈ (Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase
            (topRightLabel π), rvZeroLen π ℓ x =
            ∑ x ∈ (Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase (topRightLabel π), ℓ x :=
          Finset.sum_congr rfl fun x hx ↦ rvZeroLen_of_ne π ℓ (Finset.ne_of_mem_erase hx)
        rw [hsum_eq]; ring
    by_cases hβa : β = topRightLabel π
    · subst hβa; refine ⟨topRightLabel π, ?_⟩
      rw [ietBotSubinterval_eq_Ico, ietBotSubinterval_eq_Ico, hleft, rvZeroLen_topRightLabel]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, hℓ (botRightLabel π)]⟩
    · refine ⟨β, ?_⟩
      rw [ietBotSubinterval_eq_Ico, ietBotSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hβa]

private lemma top_subset_step {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) (β : 𝒜) :
    ∃ α : 𝒜, ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β ⊆
      ietTopSubinterval π ℓ α := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [rauzyVeechStep_of_typeOne hlt, ietTopSubinterval_swap]
    obtain ⟨α, hα⟩ := bot_subset_typeZero hπ.swap hm hℓ (by simpa using hlt) β
    exact ⟨α, by simpa using hα⟩
  · have hleft : ietTopLeft (rvZeroPerm π) (rvZeroLen π ℓ) β = ietTopLeft π ℓ β := by
      rw [ietTopLeft_def, ietTopLeft_def, rvZeroPerm_top]
      refine Finset.sum_congr rfl fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ
      rintro rfl; rw [coe_top_topRightLabel] at hγ; have := (π.top β).isLt; omega
    rw [rauzyVeechStep_of_typeZero hgt]; dsimp only
    by_cases hβa : β = topRightLabel π
    · subst hβa; refine ⟨topRightLabel π, ?_⟩
      rw [ietTopSubinterval_eq_Ico, ietTopSubinterval_eq_Ico, hleft, rvZeroLen_topRightLabel]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, hℓ (botRightLabel π)]⟩
    · refine ⟨β, ?_⟩
      rw [ietTopSubinterval_eq_Ico, ietTopSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hβa]

private lemma rokhlinFloor_rigid_step {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π))
    (β : 𝒜) {r : ℕ} (hr : r < rauzyTowerHeight π ℓ β) :
    ∃ (α : 𝒜) (δ : ℝ),
      (∀ x ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β,
        (ietMap π ℓ)^[r] x = x + δ) ∧
      (ietMap π ℓ)^[r] ''
        ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 β ⊆
          ietTopSubinterval π ℓ α := by
  have hr_le := rauzyTowerHeight_le_two π ℓ β
  obtain ⟨γ, hγ⟩ := top_subset_step hπ hm hℓ hne β
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · exact ⟨γ, 0, fun x _ ↦ by simp, by simpa using hγ⟩
  · refine ⟨topRightLabel π, ietTranslationVec π ℓ γ, fun x hx ↦ ?_, ?_⟩
    · rw [Function.iterate_one]; exact ietMap_of_mem_ietTopSubinterval hℓ.nonneg (hγ hx)
    · rw [Function.iterate_one]
      rintro z ⟨y, hy, rfl⟩
      have hh2 : rauzyTowerHeight π ℓ β = 2 := le_antisymm hr_le hr
      have hrt : rauzyFirstReturnTime π ℓ y = 2 :=
        (rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hy).trans hh2
      have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
      have hyJ' := ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg β hy
      have hTyJ : ietMap π ℓ y ∈ ietInterval ℓ :=
        (bijOn_ietMap π hℓ.nonneg).mapsTo (ietInterval_rauzyVeechStep_subset hℓ hne hyJ')
      have hTyNotJ' : ietMap π ℓ y ∉ ietInterval (rauzyVeechStep π ℓ).2 := fun hm' ↦ by
        have := rauzyFirstReturnTime_of_mem hm'; omega
      rw [mem_ietInterval_iff] at hTyJ hTyNotJ'
      have hge := not_lt.mp (not_and.mp hTyNotJ' hTyJ.1)
      rw [ietTotalLength_rauzyVeechStep hne] at hge
      rw [mem_ietTopSubinterval_iff, ietTopLeft_topRightLabel, ietTopRight_topRightLabel]
      exact ⟨by linarith [min_le_left (ℓ (topRightLabel π)) (ℓ (botRightLabel π))], hTyJ.2⟩

private lemma lift_measure_partition_step {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hℓ : IsPosLengthVec ℓ) (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π))
    {ℓ'' : 𝒜 → ℝ} {μ₁ μ₂ : Measure ℝ}
    (hinv₁ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₁ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₁ E)
    (hinv₂ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₂ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₂ E)
    {κ : Type} [Finite κ] (label : κ → 𝒜) (leftEnd : κ → ℝ) (baseCol : κ → 𝒜)
    (hsub_col : ∀ i : κ, Set.Ico (leftEnd i) (leftEnd i + ℓ'' (label i)) ⊆
      ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 (baseCol i))
    (hdisj : Pairwise (Disjoint on fun i : κ ↦ Set.Ico (leftEnd i) (leftEnd i + ℓ'' (label i))))
    (hunion : (⋃ i : κ, Set.Ico (leftEnd i) (leftEnd i + ℓ'' (label i))) =
      ietInterval (rauzyVeechStep π ℓ).2)
    (hmeq : ∀ i : κ, μ₁ (Set.Ico (leftEnd i) (leftEnd i + ℓ'' (label i))) =
      μ₂ (Set.Ico (leftEnd i) (leftEnd i + ℓ'' (label i)))) :
    ∃ (κ₂ : Type) (_ : Fintype κ₂) (label₂ : κ₂ → 𝒜) (leftEnd₂ : κ₂ → ℝ) (baseCol₂ : κ₂ → 𝒜),
      (∀ p : κ₂, Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p)) ⊆
        ietTopSubinterval π ℓ (baseCol₂ p)) ∧
      Pairwise (Disjoint on fun p : κ₂ ↦ Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p))) ∧
      (⋃ p : κ₂, Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p))) = ietInterval ℓ ∧
      (∀ p : κ₂, μ₁ (Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p))) =
        μ₂ (Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p)))) := by
  have : Fintype κ := Fintype.ofFinite κ
  let κ₂ : Type := Σ i : κ, Fin (rauzyTowerHeight π ℓ (baseCol i))
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  have hrig : ∀ p : κ₂, ∃ (α : 𝒜) (δ : ℝ),
      (∀ x ∈ ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 (baseCol p.1),
        (ietMap π ℓ)^[(p.2 : ℕ)] x = x + δ) ∧
      (ietMap π ℓ)^[(p.2 : ℕ)] ''
        ietTopSubinterval (rauzyVeechStep π ℓ).1 (rauzyVeechStep π ℓ).2 (baseCol p.1) ⊆
          ietTopSubinterval π ℓ α :=
    fun p ↦ rokhlinFloor_rigid_step hπ hm hℓ hne (baseCol p.1) p.2.isLt
  let baseCol₂ : κ₂ → 𝒜 := fun p ↦ (hrig p).choose
  let δ : κ₂ → ℝ := fun p ↦ (hrig p).choose_spec.choose
  let label₂ : κ₂ → 𝒜 := fun p ↦ label p.1; let leftEnd₂ : κ₂ → ℝ := fun p ↦ leftEnd p.1 + δ p
  have himg_eq : ∀ p : κ₂, (ietMap π ℓ)^[(p.2 : ℕ)] ''
      Set.Ico (leftEnd p.1) (leftEnd p.1 + ℓ'' (label p.1)) =
        Set.Ico (leftEnd₂ p) (leftEnd₂ p + ℓ'' (label₂ p)) := by
    intro p
    obtain ⟨htr, _⟩ := (hrig p).choose_spec.choose_spec
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro y ⟨x, hx, rfl⟩; rw [htr x (hsub_col p.1 hx)]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · have hx : y - δ p ∈ Set.Ico (leftEnd p.1) (leftEnd p.1 + ℓ'' (label p.1)) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact ⟨y - δ p, hx, by rw [htr (y - δ p) (hsub_col p.1 hx)]; ring⟩
  refine ⟨κ₂, inferInstance, label₂, leftEnd₂, baseCol₂, fun p ↦ ?_, ?_, ?_, fun p ↦ ?_⟩
  · rw [← himg_eq p]
    exact (Set.image_mono (hsub_col p.1)).trans (hrig p).choose_spec.choose_spec.2
  · intro p₁ p₂ hpne
    rw [Function.onFun, ← himg_eq p₁, ← himg_eq p₂, Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
    by_cases hc : baseCol p₁.1 = baseCol p₂.1 ∧ (p₁.2 : ℕ) = (p₂.2 : ℕ)
    · have hp1_ne : p₁.1 ≠ p₂.1 := fun he ↦ hpne (by
        rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
        dsimp only at he hc; subst he
        exact congrArg (Sigma.mk i₁) (Fin.ext hc.2))
      have hx_eq : x₁ = x₂ := by
        have hx₁J : x₁ ∈ ietInterval ℓ := ietInterval_rauzyVeechStep_subset hℓ hne
          (ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg _ (hsub_col p₁.1 hx₁))
        have hx₂J : x₂ ∈ ietInterval ℓ := ietInterval_rauzyVeechStep_subset hℓ hne
          (ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg _ (hsub_col p₂.1 hx₂))
        rw [hc.2] at hz
        have hbij_iter : Set.BijOn (ietMap π ℓ)^[(p₂.2 : ℕ)] (ietInterval ℓ) (ietInterval ℓ) := by
          clear hz; induction (p₂.2 : ℕ) with
          | zero => simpa using Set.bijOn_id (ietInterval ℓ)
          | succ m ihm => rw [Function.iterate_succ']; exact (bijOn_ietMap π hℓ.nonneg).comp ihm
        exact hbij_iter.injOn hx₁J hx₂J hz.symm
      exact Set.disjoint_left.mp (hdisj hp1_ne) hx₁ (hx_eq ▸ hx₂)
    · have hsig_ne : (⟨baseCol p₁.1, p₁.2⟩ : Σ β : 𝒜, Fin (rauzyTowerHeight π ℓ β)) ≠
          ⟨baseCol p₂.1, p₂.2⟩ := by
        rintro he; apply hc
        rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
        exact ⟨congrArg Sigma.fst he,
          congrArg (fun q : Σ β : 𝒜, Fin (rauzyTowerHeight π ℓ β) ↦ (q.2 : ℕ)) he⟩
      exact Set.disjoint_left.mp (pairwise_disjoint_rokhlinTowerLevel hπ hm hℓ hne hsig_ne)
        ⟨x₁, hsub_col p₁.1 hx₁, rfl⟩ (hz ▸ ⟨x₂, hsub_col p₂.1 hx₂, rfl⟩)
  · refine Subset.antisymm (iUnion_subset fun p ↦ ?_) fun z hz ↦ ?_
    · exact (himg_eq p).symm.trans_subset (((Set.image_mono (hsub_col p.1)).trans
        (hrig p).choose_spec.choose_spec.2).trans
        (ietTopSubinterval_subset_ietInterval π hℓ.nonneg _))
    · rw [← iUnion_rokhlinTowerLevel hπ hm hℓ hne, mem_iUnion] at hz
      rcases hz with ⟨β, hz⟩; rw [mem_iUnion] at hz; rcases hz with ⟨r, x, hxβ, rfl⟩
      have hxJ' : x ∈ ietInterval (rauzyVeechStep π ℓ).2 :=
        ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg β hxβ
      rw [← hunion, mem_iUnion] at hxJ'; rcases hxJ' with ⟨i, hxi⟩
      have hcol_eq : baseCol i = β := by
        by_contra hne_c
        exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval _ hℓ'.nonneg hne_c)
          (hsub_col i hxi) hxβ
      let r' : Fin (rauzyTowerHeight π ℓ (baseCol i)) := ⟨r.val, hcol_eq ▸ r.isLt⟩
      exact mem_iUnion.mpr ⟨⟨i, r'⟩, (himg_eq ⟨i, r'⟩) ▸ ⟨x, hxi, rfl⟩⟩
  · have hS_sub : Set.Ico (leftEnd p.1) (leftEnd p.1 + ℓ'' (label p.1)) ⊆ ietInterval ℓ :=
      (hsub_col p.1).trans ((ietTopSubinterval_subset_ietInterval _ hℓ'.nonneg _).trans
        (ietInterval_rauzyVeechStep_subset hℓ hne))
    rw [← himg_eq p, measure_image_rigid_floor hℓ.nonneg hinv₁ hS_sub measurableSet_Ico,
      measure_image_rigid_floor hℓ.nonneg hinv₂ hS_sub measurableSet_Ico, hmeq p.1]

private lemma exists_equal_measure_partition_iter {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {μ₁ μ₂ : Measure ℝ}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hinv₁ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₁ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₁ E)
    (hinv₂ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₂ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₂ E)
    (hveq : ietMeasureVec π ℓ μ₁ = ietMeasureVec π ℓ μ₂) (n : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (label : κ → 𝒜) (leftEnd : κ → ℝ) (baseCol : κ → 𝒜),
      (∀ p : κ, Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n π ℓ (label p)) ⊆
        ietTopSubinterval π ℓ (baseCol p)) ∧
      Pairwise (Disjoint on fun p : κ ↦
        Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n π ℓ (label p))) ∧
      (⋃ p : κ, Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n π ℓ (label p))) =
        ietInterval ℓ ∧
      (∀ p : κ, μ₁ (Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n π ℓ (label p))) =
        μ₂ (Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n π ℓ (label p)))) := by
  classical
  induction n generalizing π ℓ with
  | zero =>
    let ev : Fin (Fintype.card 𝒜) ≃ 𝒜 := π.top.symm
    refine ⟨Fin (Fintype.card 𝒜), inferInstance, ev, fun i ↦ ietTopLeft π ℓ (ev i), ev,
      fun i ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
    · rw [rauzyVeechLenIter_zero, ← ietTopSubinterval_eq_Ico]
    · intro i j hij
      simpa only [Function.onFun, rauzyVeechLenIter_zero, ← ietTopSubinterval_eq_Ico] using
        pairwise_disjoint_ietTopSubinterval π hind.1.nonneg (ev.injective.ne hij)
    · simp only [rauzyVeechLenIter_zero, ← ietTopSubinterval_eq_Ico]
      rw [ev.surjective.iUnion_comp (ietTopSubinterval π ℓ)]
      exact iUnion_ietTopSubinterval π hind.1.nonneg
    · have hr : μ₁.real (ietTopSubinterval π ℓ (ev i)) =
          μ₂.real (ietTopSubinterval π ℓ (ev i)) := congrFun hveq (ev i)
      simpa only [rauzyVeechLenIter_zero, ← ietTopSubinterval_eq_Ico] using
        (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hr
  | succ k ih =>
    have hne0 := hind.2 0
    let π₁ := (rauzyVeechStep π ℓ).1; let ℓ₁ := (rauzyVeechStep π ℓ).2
    have hdet : (rauzyVeechMatrix π ℓ).det = 1 := det_rauzyVeechMatrix_of_decidableEq hπ hm ℓ
    have hveq₁ : ietMeasureVec π₁ ℓ₁ μ₁ = ietMeasureVec π₁ ℓ₁ μ₂ := by
      have heqB : (rauzyVeechMatrix π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ ietMeasureVec π₁ ℓ₁ μ₁ =
          (rauzyVeechMatrix π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ ietMeasureVec π₁ ℓ₁ μ₂ :=
        (rauzyVeechMatrix_mulVec_measureReal hπ hm hind.1 hne0 hinv₁).symm.trans
          (hveq.trans (rauzyVeechMatrix_mulVec_measureReal hπ hm hind.1 hne0 hinv₂))
      rw [← int_matrix_inv_mulVec hdet (ietMeasureVec π₁ ℓ₁ μ₁), heqB, int_matrix_inv_mulVec hdet]
    have hπ₁ : IsIrreduciblePermPair π₁ := isIrreduciblePermPair_rauzyVeechStep hπ hm hne0
    have hind₁ : IsInfinitelyRauzyInducible π₁ ℓ₁ := hind.iter hπ hm 1
    obtain ⟨κ, _, label, leftEnd, baseCol, hsub_col, hdisj, hunion, hmeq⟩ :=
      ih hπ₁ hind₁
        (fun E ↦ ietMap_rauzyVeechStep_measure_preimage hπ hm hind.1 hne0 hinv₁ (E := E))
        (fun E ↦ ietMap_rauzyVeechStep_measure_preimage hπ hm hind.1 hne0 hinv₂ (E := E)) hveq₁
    have hlen_shift : rauzyVeechLenIter k π₁ ℓ₁ = rauzyVeechLenIter (k + 1) π ℓ := by
      have heq := congrArg Prod.snd (rauzyVeechIter_add 1 k π ℓ).symm
      rwa [Nat.add_comm 1 k] at heq
    rw [hlen_shift] at hsub_col hdisj hunion hmeq
    exact lift_measure_partition_step hπ hm hind.1 hne0 hinv₁ hinv₂ label leftEnd baseCol
      hsub_col hdisj hunion hmeq

private lemma measure_Ico_zero_sub_le_of_vec_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0))
    {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hinv₁ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₁ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₁ E)
    (hinv₂ : ∀ E ⊆ ietInterval ℓ, MeasurableSet E → μ₂ (ietInterval ℓ ∩ ietMap π ℓ ⁻¹' E) = μ₂ E)
    (hveq : ietMeasureVec π ℓ μ₁ = ietMeasureVec π ℓ μ₂)
    {d : ℝ} (hdL : d ≤ ietTotalLength ℓ) {ε : ℝ} (hε : 0 < ε) :
    μ₁ (Set.Ico 0 (d - ε)) ≤ μ₂ (Set.Ico 0 d) := by
  classical
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp htend ε hε
  have hlen_lt : ietTotalLength (rauzyVeechLenIter n₀ π ℓ) < ε := by
    have hdist := hn₀ n₀ le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (hind.isPosLengthVec hπ hm n₀).ietTotalLength_pos.le] at hdist
  obtain ⟨κ, hfinκ, label, leftEnd, _, _, hdisj, hunion, hmeq⟩ :=
    exists_equal_measure_partition_iter hπ hm hind hinv₁ hinv₂ hveq n₀
  let F : κ → Set ℝ := fun p ↦
    Set.Ico (leftEnd p) (leftEnd p + rauzyVeechLenIter n₀ π ℓ (label p))
  let S : Finset κ := Finset.univ.filter fun p ↦ (F p ∩ Set.Ico 0 (d - ε)).Nonempty
  have hcov : Set.Ico 0 (d - ε) ⊆ ⋃ p ∈ S, F p := by
    intro x hx
    have hxJ : x ∈ ⋃ p : κ, F p :=
      hunion.symm ▸ mem_ietInterval_iff.mpr ⟨hx.1, by linarith [hx.2]⟩
    rcases mem_iUnion.mp hxJ with ⟨p, hxp⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ⟨x, hxp, hx⟩⟩) hxp
  have hsub : (⋃ p ∈ S, F p) ⊆ Set.Ico 0 d := by
    refine iUnion₂_subset fun p hp ↦ ?_
    obtain ⟨y, hyF, hyI⟩ := (Finset.mem_filter.mp hp).2
    have hpos_n₀ := hind.isPosLengthVec hπ hm n₀
    have hw_le : rauzyVeechLenIter n₀ π ℓ (label p) ≤
        ietTotalLength (rauzyVeechLenIter n₀ π ℓ) := by
      rw [ietTotalLength_apply]
      exact Finset.single_le_sum (fun α _ ↦ hpos_n₀.nonneg α) (Finset.mem_univ _)
    have hl_mem : leftEnd p ∈ F p := ⟨le_rfl, by linarith [hpos_n₀ (label p)]⟩
    have hl_nn : 0 ≤ leftEnd p := (mem_ietInterval_iff.mp (hunion ▸ mem_iUnion.mpr ⟨p, hl_mem⟩)).1
    exact fun z hz ↦ ⟨hl_nn.trans hz.1, by linarith [hz.2, hyF.1, hyI.2]⟩
  have hdisjS : (S : Set κ).PairwiseDisjoint F := fun p₁ _ p₂ _ hne ↦ hdisj hne
  calc μ₁ (Set.Ico 0 (d - ε))
    _ ≤ μ₁ (⋃ p ∈ S, F p) := measure_mono hcov
    _ = ∑ p ∈ S, μ₁ (F p) := measure_biUnion_finset hdisjS fun _ _ ↦ measurableSet_Ico
    _ = ∑ p ∈ S, μ₂ (F p) := Finset.sum_congr rfl fun p _ ↦ hmeq p
    _ = μ₂ (⋃ p ∈ S, F p) := (measure_biUnion_finset hdisjS fun _ _ ↦ measurableSet_Ico).symm
    _ ≤ μ₂ (Set.Ico 0 d) := measure_mono hsub

/-- **Rokhlin Measure Cone Injectivity**: if `(π, ℓ)` is infinitely Rauzy–Veech inducible and
`|λ^{(n)}| → 0`, then any two `ietMap π ℓ`-invariant Borel probability measures `μ₁, μ₂` supported
on `ietInterval ℓ` with `ietMeasureVec π ℓ μ₁ = ietMeasureVec π ℓ μ₂` coincide. -/
theorem eq_of_ietMeasureVec_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0))
    {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hsupp₁ : μ₁ (ietInterval ℓ)ᶜ = 0) (hsupp₂ : μ₂ (ietInterval ℓ)ᶜ = 0)
    (hmp₁ : MeasurePreserving (ietMap π ℓ) μ₁ μ₁) (hmp₂ : MeasurePreserving (ietMap π ℓ) μ₂ μ₂)
    (hveq : ietMeasureVec π ℓ μ₁ = ietMeasureVec π ℓ μ₂) :
    μ₁ = μ₂ := by
  let hi₁ := fun (E : Set ℝ) (_ : E ⊆ ietInterval ℓ) ↦
    measure_preimage_ietInterval_of_measurePreserving hsupp₁ hmp₁ (E := E)
  let hi₂ := fun (E : Set ℝ) (_ : E ⊆ ietInterval ℓ) ↦
    measure_preimage_ietInterval_of_measurePreserving hsupp₂ hmp₂ (E := E)
  exact measure_eq_of_approx_zero_Ico (ietInterval_def ℓ ▸ hsupp₁) (ietInterval_def ℓ ▸ hsupp₂)
    (fun _ _ hdL _ hε _ ↦ measure_Ico_zero_sub_le_of_vec_eq hπ hm hind htend hi₁ hi₂ hveq hdL hε)
    (fun _ _ hdL _ hε _ ↦
      measure_Ico_zero_sub_le_of_vec_eq hπ hm hind htend hi₂ hi₁ hveq.symm hdL hε)

/-- Subtype formulation of Rokhlin measure cone injectivity on `Measure (ietInterval ℓ)` for the
restricted map `ietRestrictedMap`. -/
theorem eq_of_ietMeasureVec_map_subtype_eq {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ)
    (htend : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0))
    {ν₁ ν₂ : Measure (ietInterval ℓ)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmp₁ : MeasurePreserving (ietRestrictedMap π hind.1.nonneg) ν₁ ν₁)
    (hmp₂ : MeasurePreserving (ietRestrictedMap π hind.1.nonneg) ν₂ ν₂)
    (hveq : ietMeasureVec π ℓ (ν₁.map Subtype.val) = ietMeasureVec π ℓ (ν₂.map Subtype.val)) :
    ν₁ = ν₂ := by
  have : IsProbabilityMeasure (ν₁.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν₂.map Subtype.val) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr inferInstance
  exact (measurableEmbedding_subtype_ietInterval ℓ).map_injective <|
    eq_of_ietMeasureVec_eq hπ hm hind htend
      (map_subtype_compl_eq_zero ℓ ν₁) (map_subtype_compl_eq_zero ℓ ν₂)
      (map_subtype_measurePreserving hind.1.nonneg hmp₁)
      (map_subtype_measurePreserving hind.1.nonneg hmp₂) hveq

end NonemptyAlphabet
end RokhlinCone


end Dynamics
