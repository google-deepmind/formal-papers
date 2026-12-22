module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
public import PaperLib.Analysis.Normed.BanachLattice.Operators.PhillipsLemma

import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Property `(d)`, Dedekind $\sigma$-Completeness, and Weak*-Continuous Lattice Operations

This module completes the dual/primal disjointification suite (`prop:blo-pd-schur-grothendieck`,
`thm:blo-pd-sigma-complete`, `thm:blo-pd-order-intervals`) and the Property `(d)` /
order-continuous-norm / weak*-continuous lattice-operations equivalences on top of
`PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness`:

1. **Dual Schur/Grothendieck equivalences via Property `(d)` (`prop:blo-pd-schur-grothendieck`)**:
   - `BanachLattice.instHasDualPositiveSchurPropertyOfDualDisjoint`,
     `BanachLattice.hasDualDisjointSchurProperty_and_hasPropertyD_iff`,
     `BanachLattice.hasDisjointGrothendieckProperty_of_hasPositiveGrothendieckProperty`.
2. **Dedekind $\sigma$-completeness implies Property `(d)`** (`thm:blo-pd-sigma-complete`):
   - `BanachLattice.exists_subseq_disjoint_isComponent_of_countable_isLUB`,
     `BanachLattice.hasPropertyD_of_countable_isLUB`,
     `BanachLattice.instHasPropertyDOfHasOrderContinuousNorm`.
3. **Limited order intervals, Property `(d)`, and weak*-continuous lattice operations**
   (`thm:blo-pd-order-intervals`):
   - `BanachLattice.hasPropertyD_iff_isAlmostLimitedSet_Icc`,
     `BanachLattice.HasPropertyD.isAlmostLimitedSet_of_isAlmostOrderBoundedSet`,
     `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq`,
     `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals`,
     `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_forall_isAlmostOrderBoundedSet`.

## Main declarations

- `BanachLattice.instHasDualPositiveSchurPropertyOfDualDisjoint`,
  `BanachLattice.hasDualDisjointSchurProperty_and_hasPropertyD_iff`,
  `BanachLattice.hasDisjointGrothendieckProperty_of_hasPositiveGrothendieckProperty`
- `BanachLattice.exists_subseq_disjoint_isComponent_of_countable_isLUB`,
  `BanachLattice.hasPropertyD_of_countable_isLUB`,
  `BanachLattice.instHasPropertyDOfHasOrderContinuousNorm`
- `BanachLattice.hasPropertyD_iff_isAlmostLimitedSet_Icc`,
  `BanachLattice.HasPropertyD.isAlmostLimitedSet_of_isAlmostOrderBoundedSet`,
  `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq`,
  `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals`,
  `BanachLattice.hasWeakStarSeqContinuousLatticeOps_iff_forall_isAlmostOrderBoundedSet`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology

namespace BanachLattice

section PropertyDAndEquivalences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Every Banach lattice with the dual disjoint Schur property has the dual positive Schur
property (`HasDualPositiveSchurProperty E`). -/
instance instHasDualPositiveSchurPropertyOfDualDisjoint [CompleteSpace E]
    [hDDSP : HasDualDisjointSchurProperty E] : HasDualPositiveSchurProperty E where
  tendsto_zero_of_nonneg_isWeakStarNullSeq f hf0 hf_ws := by
    by_contra hnot
    obtain ⟨ε, _, g, hε, _, hg_disj, _, _, hg_ws, hg_gt⟩ :=
      PaperLib.BanachLattice.exists_subseq_isDisjointSeq_le_of_not_tendsto_zero hf0 hf_ws hnot
    have hg_norm0 : Tendsto (fun j ↦ ‖g j‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp
        (hDDSP.tendsto_zero_of_isDisjointSeq_isWeakStarNullSeq hg_disj hg_ws)
    have hle0 : ε ≤ 0 := ge_of_tendsto' hg_norm0 fun j ↦ (hg_gt j).le
    linarith

/-- **Dual Disjoint Schur + Property `(d)` ↔ Dual Positive Schur + Property `(d)`**
(`prop:blo-pd-schur-grothendieck`(ii)): `HasDualDisjointSchurProperty E ∧ HasPropertyD E`
iff `HasDualPositiveSchurProperty E ∧ HasPropertyD E`. -/
theorem hasDualDisjointSchurProperty_and_hasPropertyD_iff [CompleteSpace E] :
    HasDualDisjointSchurProperty E ∧ HasPropertyD E ↔
      HasDualPositiveSchurProperty E ∧ HasPropertyD E := by
  refine ⟨fun ⟨hDDSP, hD⟩ ↦
      ⟨@instHasDualPositiveSchurPropertyOfDualDisjoint E _ _ _ _ _ _ _ hDDSP, hD⟩,
    fun ⟨hDPSP, hD⟩ ↦ ⟨⟨fun f hf_disj hf_ws ↦ ?_⟩, hD⟩⟩
  have habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) :=
    hD.abs_isWeakStarNullSeq hf_disj hf_ws
  have habs_norm : Tendsto (fun n ↦ |f n|) atTop (𝓝 0) :=
    hDPSP.tendsto_zero_of_nonneg_isWeakStarNullSeq (fun _ ↦ abs_nonneg _) habs_ws
  rw [tendsto_zero_iff_norm_tendsto_zero] at habs_norm ⊢
  simpa only [norm_abs_eq_norm] using habs_norm

/-- **Positive Grothendieck + Property `(d)` ⇒ Disjoint Grothendieck**
(`prop:blo-pd-schur-grothendieck`(iii)): if `HasPositiveGrothendieckProperty E` and
`HasPropertyD E`, then `HasDisjointGrothendieckProperty E`. -/
theorem hasDisjointGrothendieckProperty_of_hasPositiveGrothendieckProperty
    [hPGP : HasPositiveGrothendieckProperty E] [hD : HasPropertyD E] :
    HasDisjointGrothendieckProperty E where
  isWeakNullSeq_of_isDisjointSeq_isWeakStarNullSeq f hf_disj hf_ws := by
    have habs_ws : OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) :=
      hD.abs_isWeakStarNullSeq hf_disj hf_ws
    have habs_weak : OrderedDual.IsWeakNullSeq (fun n ↦ |f n|) :=
      hPGP.isWeakNullSeq_of_nonneg_isWeakStarNullSeq (fun _ ↦ abs_nonneg _) habs_ws
    have h0 : (0 : WeakSpace ℝ (OrderedDual E)) = toWeakSpace ℝ (OrderedDual E) 0 := rfl
    rw [OrderedDual.isWeakNullSeq_def, h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      at habs_weak ⊢
    intro Φ
    simp only [map_zero]
    let Ψ : OrderedDual (OrderedDual E) := |OrderedDual.toOrderedDual Φ|
    have hΨ_lim := habs_weak (OrderedDual.ofOrderedDual Ψ)
    simp only [map_zero] at hΨ_lim
    refine squeeze_zero_norm (fun n ↦ ?_) hΨ_lim
    rw [Real.norm_eq_abs]
    exact OrderedDual.abs_ofOrderedDual_apply_le (OrderedDual.toOrderedDual Φ) (f n)

/-! #### Countable-supremum component extraction and Dedekind $\sigma$-completeness ⇒ Property `(d)`
-/

/-- Infinite distributivity in a lattice-ordered abelian group: if `T` has least upper bound `u`
and `ω ⊓ t ≤ z` for all `t ∈ T`, then `ω ⊓ u ≤ z`. -/
private lemma inf_le_of_isLUB {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    {T : Set L} {u ω z : L} (hu : IsLUB T u) (hωz : ∀ t ∈ T, ω ⊓ t ≤ z) :
    ω ⊓ u ≤ z := by
  have hle : u ≤ u - (ω ⊓ u - z) := hu.2 fun t ht ↦ by
    have htu : t ≤ u := hu.1 ht
    have h1 : ω ⊓ u ≤ (ω + (u - t)) ⊓ (t + (u - t)) :=
      le_inf (inf_le_left.trans (le_add_of_nonneg_right (sub_nonneg.mpr htu)))
        (inf_le_right.trans_eq (add_sub_cancel t u).symm)
    have h2 : (ω + (u - t)) ⊓ (t + (u - t)) = (ω ⊓ t) + (u - t) :=
      (inf_add ω t (u - t)).symm
    have h3 : ω ⊓ u ≤ z + (u - t) := (h1.trans_eq h2).trans (add_le_add_left (hωz t ht) _)
    rw [le_sub_iff_add_le]
    calc t + (ω ⊓ u - z) ≤ t + (z + (u - t) - z) := add_le_add_right (sub_le_sub_right h3 z) t
      _ = t + (u - t) := by abel
      _ = u := add_sub_cancel t u
  have h0 : 0 ≤ -(ω ⊓ u - z) := le_of_add_le_add_left (a := u) (by
    simpa [sub_eq_add_neg] using hle)
  exact sub_nonpos.mp (neg_nonneg.mp h0)

/-- Helper: in any normed Riesz space with countable order-bounded suprema, `ω ≥ 0` and
`y ∈ [0, ω]` admit a subcomponent `c_y` of `ω` with `c_y ≤ 2 • y` and `ω - c_y ≤ 2 • (ω - y)`. -/
private lemma exists_isComponent_le_two_smul
    (hσ : ∀ (S : Set E), S.Countable → S.Nonempty → BddAbove S → ∃ s : E, IsLUB S s)
    {ω y : E} (hω : 0 ≤ ω) (hy0 : 0 ≤ y) (hyω : y ≤ ω) :
    ∃ c : E, IsComponent ω c ∧ c ≤ (2 : ℝ) • y ∧ ω - c ≤ (2 : ℝ) • (ω - y) := by
  let a : E := y - (1 / 2 : ℝ) • ω
  let S : Set E := range fun m : ℕ ↦ ω ⊓ ((m : ℝ) • a⁺)
  have hS_cnt : S.Countable := Set.countable_range _
  have hS_ne : S.Nonempty := Set.range_nonempty _
  have hS_bdd : BddAbove S := ⟨ω, by rintro _ ⟨m, rfl⟩; exact inf_le_left⟩
  obtain ⟨c, hc_lub⟩ := hσ S hS_cnt hS_ne hS_bdd
  have hc0 : 0 ≤ c := by
    have h0 : ω ⊓ ((0 : ℕ) : ℝ) • a⁺ = 0 := by
      simp only [Nat.cast_zero, zero_smul, inf_eq_right.mpr hω]
    exact h0 ▸ hc_lub.1 ⟨0, rfl⟩
  have hcω : c ≤ ω := hc_lub.2 (by rintro _ ⟨m, rfl⟩; exact inf_le_left)
  have h2c : ω ⊓ ((2 : ℝ) • c) = c := by
    refine le_antisymm ?_ (le_inf hcω (by
      have h1 : (1 : ℝ) ≤ 2 := by norm_num
      simpa only [one_smul] using smul_le_smul_of_nonneg_right h1 hc0))
    have hc2_lub : IsLUB ((OrderIso.smulRight (β := E) (by norm_num : (0 : ℝ) < 2)) '' S)
        ((2 : ℝ) • c) := by
      let e := OrderIso.smulRight (β := E) (by norm_num : (0 : ℝ) < 2)
      have hec : e c = (2 : ℝ) • c := rfl
      have hsymm : e.symm ((2 : ℝ) • c) = c := by rw [← hec, e.symm_apply_apply]
      exact e.isLUB_image.mpr (by rw [hsymm]; exact hc_lub)
    refine inf_le_of_isLUB hc2_lub ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    rw [OrderIso.smulRight_apply]
    have h2m : (2 : ℝ) • (ω ⊓ ((m : ℝ) • a⁺)) = ((2 : ℝ) • ω) ⊓ (((2 * m : ℕ) : ℝ) • a⁺) := by
      have hmap := (OrderIso.smulRight (β := E) (by norm_num : (0 : ℝ) < 2)).map_inf
        ω ((m : ℝ) • a⁺)
      simpa only [OrderIso.smulRight_apply, smul_smul, Nat.cast_mul, Nat.cast_ofNat] using hmap
    have h12 : ω ≤ (2 : ℝ) • ω := by
      have h1 : (1 : ℝ) ≤ 2 := by norm_num
      simpa only [one_smul] using smul_le_smul_of_nonneg_right h1 hω
    rw [h2m, ← inf_assoc, inf_eq_left.mpr h12]
    exact hc_lub.1 ⟨2 * m, rfl⟩
  have hcomp : IsComponent ω c := by
    refine ⟨hc0, hcω, le_antisymm ?_ (le_inf hc0 (sub_nonneg.mpr hcω))⟩
    calc c ⊓ (ω - c) ≤ ((2 : ℝ) • c - c) ⊓ (ω - c) := by
          refine inf_le_inf_right _ ?_
          rw [show (2 : ℝ) • c = c + c by rw [two_smul], add_sub_cancel_right]
      _ = ((2 : ℝ) • c) ⊓ ω - c := by
          rw [sub_eq_add_neg, sub_eq_add_neg, ← inf_add ((2 : ℝ) • c) ω (-c), ← sub_eq_add_neg]
      _ = 0 := by rw [inf_comm, h2c, sub_self]
  have hc_disj_neg : c ⊓ a⁻ = 0 := by
    refine le_antisymm ?_ (le_inf hc0 (negPart_nonneg _))
    rw [inf_comm]
    refine inf_le_of_isLUB hc_lub ?_
    rintro _ ⟨m, rfl⟩
    have hma_disj : a⁻ ⊓ ((m : ℝ) • a⁺) = 0 := by
      have hle : a⁻ ⊓ ((m : ℝ) • a⁺) ≤ ((max m 1 : ℕ) : ℝ) • (a⁻ ⊓ a⁺) := by
        have hmap := (OrderIso.smulRight (β := E)
          (by positivity : (0 : ℝ) < (max m 1 : ℕ))).map_inf a⁻ a⁺
        rw [OrderIso.smulRight_apply, OrderIso.smulRight_apply, OrderIso.smulRight_apply] at hmap
        rw [hmap]
        refine inf_le_inf ?_ ?_
        · have h1 : (1 : ℝ) ≤ (max m 1 : ℕ) := by exact_mod_cast Nat.le_max_right m 1
          have hsm : (1 : ℝ) • a⁻ ≤ ((max m 1 : ℕ) : ℝ) • a⁻ :=
            smul_le_smul_of_nonneg_right h1 (negPart_nonneg a)
          simpa only [one_smul] using hsm
        · have hm : (m : ℝ) ≤ (max m 1 : ℕ) := by exact_mod_cast Nat.le_max_left m 1
          exact smul_le_smul_of_nonneg_right hm (posPart_nonneg a)
      rw [inf_comm a⁻ a⁺, posPart_inf_negPart_eq_zero, smul_zero] at hle
      exact le_antisymm hle (le_inf (negPart_nonneg _) (smul_nonneg (Nat.cast_nonneg m)
        (posPart_nonneg _)))
    exact (inf_le_inf_left a⁻ inf_le_right).trans_eq hma_disj
  have hrem_disj_pos : (ω - c) ⊓ a⁺ = 0 := by
    let v : E := (ω - c) ⊓ a⁺
    have hv0 : 0 ≤ v := le_inf (sub_nonneg.mpr hcω) (posPart_nonneg _)
    have hmv : ∀ m : ℕ, (m : ℝ) • v ≤ ω := fun m ↦ by
      induction m with
      | zero => simpa using hω
      | succ m ih =>
        have hmc : (m : ℝ) • v ≤ c := by
          have hm_a : (m : ℝ) • v ≤ (m : ℝ) • a⁺ :=
            smul_le_smul_of_nonneg_left inf_le_right (Nat.cast_nonneg m)
          exact (le_inf ih hm_a).trans (hc_lub.1 ⟨m, rfl⟩)
        have hv_rem : v ≤ ω - c := inf_le_left
        calc ((m + 1 : ℕ) : ℝ) • v = (m : ℝ) • v + v := by
              push_cast; rw [add_smul, one_smul]
          _ ≤ c + (ω - c) := add_le_add hmc hv_rem
          _ = ω := add_sub_cancel _ _
    have hv_norm0 : ‖v‖ = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      obtain ⟨m, hm⟩ := exists_nat_gt (‖ω‖ / ε)
      have hmpos : 0 < (m : ℝ) := (div_nonneg (norm_nonneg ω) hε.le).trans_lt hm
      have h1 : ‖(m : ℝ) • v‖ ≤ ‖ω‖ := HasSolidNorm.solid (by
        rw [abs_of_nonneg (smul_nonneg hmpos.le hv0), abs_of_nonneg hω]
        exact hmv m)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmpos] at h1
      have h2 : ‖ω‖ < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      nlinarith) (norm_nonneg v)
    exact norm_eq_zero.mp hv_norm0
  have hcy : c ≤ (2 : ℝ) • y := by
    have hpos : ((1 / 2 : ℝ) • c - y)⁺ = 0 := by
      refine le_antisymm ?_ (posPart_nonneg _)
      have h1 : (1 / 2 : ℝ) • c - y ≤ (1 / 2 : ℝ) • c := sub_le_self _ hy0
      have h2 : (1 / 2 : ℝ) • c - y ≤ a⁻ := by
        have hcy' : (1 / 2 : ℝ) • c - y ≤ (1 / 2 : ℝ) • ω - y :=
          sub_le_sub_right (smul_le_smul_of_nonneg_left hcω (by positivity)) y
        have heq : (1 / 2 : ℝ) • ω - y = -a := by dsimp [a]; abel
        exact hcy'.trans (heq ▸ neg_le_negPart a)
      have hdisj : ((1 / 2 : ℝ) • c) ⊓ a⁻ = 0 := by
        have h12 : ((1 / 2 : ℝ) • c) ≤ c := by
          have h : (1 / 2 : ℝ) ≤ 1 := by norm_num
          simpa only [one_smul] using smul_le_smul_of_nonneg_right h hc0
        exact le_antisymm ((inf_le_inf_right _ h12).trans_eq hc_disj_neg)
          (le_inf (smul_nonneg (by positivity) hc0) (negPart_nonneg _))
      exact (sup_le (le_inf h1 h2)
        (le_inf (smul_nonneg (by positivity) hc0) (negPart_nonneg _))).trans_eq hdisj
    have hle : (1 / 2 : ℝ) • c - y ≤ 0 := (le_posPart _).trans_eq hpos
    have hle2 : (1 / 2 : ℝ) • c ≤ y := sub_nonpos.mp hle
    have hmul := smul_le_smul_of_nonneg_left hle2 (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hmul
  have hremy : ω - c ≤ (2 : ℝ) • (ω - y) := by
    have hpos : ((1 / 2 : ℝ) • (ω - c) - (ω - y))⁺ = 0 := by
      refine le_antisymm ?_ (posPart_nonneg _)
      have h1 : (1 / 2 : ℝ) • (ω - c) - (ω - y) ≤ (1 / 2 : ℝ) • (ω - c) :=
        sub_le_self _ (sub_nonneg.mpr hyω)
      have h2 : (1 / 2 : ℝ) • (ω - c) - (ω - y) ≤ a⁺ := by
        have hc_ge0 : (0 : E) ≤ (1 / 2 : ℝ) • c := smul_nonneg (by positivity) hc0
        have heq : (1 / 2 : ℝ) • (ω - c) - (ω - y) = a - (1 / 2 : ℝ) • c := by
          dsimp [a]; rw [smul_sub]; module
        rw [heq]
        exact (sub_le_self a hc_ge0).trans (le_posPart a)
      have hdisj : ((1 / 2 : ℝ) • (ω - c)) ⊓ a⁺ = 0 := by
        have h12 : (1 / 2 : ℝ) • (ω - c) ≤ ω - c := by
          have h : (1 / 2 : ℝ) ≤ 1 := by norm_num
          simpa only [one_smul] using smul_le_smul_of_nonneg_right h (sub_nonneg.mpr hcω)
        exact le_antisymm ((inf_le_inf_right _ h12).trans_eq hrem_disj_pos)
          (le_inf (smul_nonneg (by positivity) (sub_nonneg.mpr hcω)) (posPart_nonneg _))
      exact (sup_le (le_inf h1 h2)
        (le_inf (smul_nonneg (by positivity) (sub_nonneg.mpr hcω))
          (posPart_nonneg _))).trans_eq hdisj
    have hle : (1 / 2 : ℝ) • (ω - c) - (ω - y) ≤ 0 := (le_posPart _).trans_eq hpos
    have hle2 : (1 / 2 : ℝ) • (ω - c) ≤ ω - y := sub_nonpos.mp hle
    have hmul := smul_le_smul_of_nonneg_left hle2 (by norm_num : (0 : ℝ) ≤ 2)
    simpa only [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] using hmul
  exact ⟨c, hcomp, hcy, hremy⟩

/-- Single-step disjoint component split inside `ω`: given infinitely many indices `I` with
`α < |f_n| ω`, finds `n_star ∈ I`, disjoint subcomponents `c_star, ω'` of `ω`, and an infinite
`I' ⊆ I` above `n_star` with `β < |f_{n_star}| c_star` and `β < |f_n| ω'` on `I'`. -/
private lemma exists_component_split_of_countable_isLUB
    (hσ : ∀ (S : Set E), S.Countable → S.Nonempty → BddAbove S → ∃ s : E, IsLUB S s)
    {f : ℕ → OrderedDual E} (hf_disj : IsDisjointSeq f) {ω : E} (hω : 0 ≤ ω)
    {I : Set ℕ} (hI : I.Infinite) {α β : ℝ} (hβα : β < α)
    (hω_gt : ∀ n ∈ I, α < OrderedDual.ofOrderedDual |f n| ω)
    (hf_bdd : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) :
    ∃ (n_star : ℕ) (c_star ω' : E) (I' : Set ℕ),
      n_star ∈ I ∧ IsComponent ω c_star ∧ IsComponent ω ω' ∧ c_star ⊓ ω' = 0 ∧
      I' ⊆ I ∧ (∀ n ∈ I', n_star < n) ∧ I'.Infinite ∧
      β < OrderedDual.ofOrderedDual |f n_star| c_star ∧
      ∀ n ∈ I', β < OrderedDual.ofOrderedDual |f n| ω' := by
  obtain ⟨M, hM⟩ := hf_bdd
  let ν : ℕ → OrderedDual E := fun n ↦ |f n|
  have hν0 (n : ℕ) : 0 ≤ ν n := abs_nonneg _
  have hν_bdd (n : ℕ) : ‖ν n‖ ≤ M := (norm_abs_eq_norm (f n)).trans_le (hM n)
  let M_ω : ℝ := M * ‖ω‖
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
  have hdiff_pos : 0 < α - β := sub_pos.mpr hβα
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M_ω / (α - β))
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMN_lt : M_ω / (N : ℝ) < (α - β) / 2 := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : 2 * M_ω < (N₀ : ℝ) * (α - β) := (div_lt_iff₀ hdiff_pos).mp hN₀
    have h2 : (N₀ : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_succ_self N₀
    nlinarith
  have : Infinite I := hI.to_subtype
  let embI : ℕ ↪ I := Infinite.natEmbedding I
  let idx : Fin N → ℕ := fun r ↦ (embI r).val
  have hidx_mem (r : Fin N) : idx r ∈ I := (embI r).property
  have hidx_inj : Function.Injective idx := fun r s h ↦
    Fin.ext (embI.injective (Subtype.ext h))
  let δ : ℝ := (α - β) / (8 * (N : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  have hpair (r s : Fin N) : ∃ c : E, IsComponent ω c ∧ (r = s → c = ω) ∧
      (r ≠ s → OrderedDual.ofOrderedDual (ν (idx r)) (ω - c) +
        OrderedDual.ofOrderedDual (ν (idx s)) c < 4 * δ) := by
    by_cases hrs : r = s
    · exact ⟨ω, isComponent_self hω, fun _ ↦ rfl, fun h ↦ (h hrs).elim⟩
    · have hinf0 : ν (idx r) ⊓ ν (idx s) = 0 := by
        have hd := hf_disj (hidx_inj.ne hrs)
        simpa [ν] using hd
      obtain ⟨y, ⟨hy0, hyω⟩, hy_lt⟩ := OrderedDual.exists_mem_Icc_add_lt_of_inf_eq_zero
        (hν0 (idx r)) (hν0 (idx s)) hinf0 hω hδ_pos
      obtain ⟨c, hc_comp, hcy, hremy⟩ := exists_isComponent_le_two_smul hσ hω hy0 hyω
      refine ⟨c, hc_comp, fun h ↦ (hrs h).elim, fun _ ↦ ?_⟩
      have h1 : OrderedDual.ofOrderedDual (ν (idx r)) (ω - c) ≤
          2 * OrderedDual.ofOrderedDual (ν (idx r)) (ω - y) := by
        have := OrderedDual.nonneg_iff.mp (hν0 (idx r)) _ (sub_nonneg.mpr hremy)
        rw [map_sub, map_smul, smul_eq_mul] at this; linarith
      have h2 : OrderedDual.ofOrderedDual (ν (idx s)) c ≤
          2 * OrderedDual.ofOrderedDual (ν (idx s)) y := by
        have := OrderedDual.nonneg_iff.mp (hν0 (idx s)) _ (sub_nonneg.mpr hcy)
        rw [map_sub, map_smul, smul_eq_mul] at this; linarith
      linarith
  choose S hS_comp hS_diag hS_lt using hpair
  let B : Fin N → E := fun r ↦ (Finset.univ : Finset (Fin N)).inf' Finset.univ_nonempty (S r)
  have hB_comp (r : Fin N) : IsComponent ω (B r) := by
    have hind : ∀ (t : Finset (Fin N)) (ht : t.Nonempty), IsComponent ω (t.inf' ht (S r)) := by
      intro t ht
      induction t using Finset.cons_induction with
      | empty => exact (Finset.not_nonempty_empty ht).elim
      | cons a u hau ih =>
        rcases u.eq_empty_or_nonempty with rfl | hne
        · simpa using hS_comp r a
        · rw [Finset.inf'_cons hne]
          exact (hS_comp r a).inf_comp (ih hne)
    exact hind Finset.univ Finset.univ_nonempty
  let prevSup : Fin N → E := fun r ↦
    Finset.sup' (Finset.univ.filter (· ≤ r)) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
      fun s ↦ if s < r then B s else 0
  have hprev_comp (r : Fin N) : IsComponent ω (prevSup r) := by
    have hind : ∀ (t : Finset (Fin N)) (ht : t.Nonempty),
        IsComponent ω (t.sup' ht fun s ↦ if s < r then B s else 0) := by
      intro t ht
      induction t using Finset.cons_induction with
      | empty => exact (Finset.not_nonempty_empty ht).elim
      | cons a u hau ih =>
        rcases u.eq_empty_or_nonempty with rfl | hne
        · dsimp only [Finset.cons_empty]
          rw [Finset.sup'_singleton]
          split_ifs
          · exact hB_comp a
          · exact isComponent_zero hω
        · rw [Finset.sup'_cons hne]
          refine IsComponent.sup_comp ?_ (ih hne)
          split_ifs
          · exact hB_comp a
          · exact isComponent_zero hω
    exact hind _ _
  have hle_prev (r s : Fin N) (hsr : s < r) : B s ≤ prevSup r := by
    have hmem : s ∈ Finset.univ.filter (· ≤ r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr.le⟩
    have hle := Finset.le_sup' (fun k : Fin N ↦ if k < r then B k else 0) hmem
    simpa only [hsr, ↓reduceIte] using hle
  have hprev_le_sum (r : Fin N) : prevSup r ≤ ∑ s ∈ Finset.univ.erase r, B s := by
    refine Finset.sup'_le _ _ fun s _ ↦ ?_
    split_ifs with hsr
    · exact Finset.single_le_sum (fun k _ ↦ (hB_comp k).1)
        (Finset.mem_erase.mpr ⟨hsr.ne, Finset.mem_univ _⟩)
    · exact Finset.sum_nonneg fun k _ ↦ (hB_comp k).1
  let A : Fin N → E := fun r ↦ B r ⊓ (ω - prevSup r)
  have hA_comp (r : Fin N) : IsComponent ω (A r) :=
    (hB_comp r).inf_comp ((hprev_comp r).sub_self_comp hω)
  have hA_disj : Pairwise fun r₁ r₂ ↦ A r₁ ⊓ A r₂ = 0 := fun r₁ r₂ hne ↦ by
    have hlt {a b : Fin N} (hab : a < b) : A a ⊓ A b = 0 := by
      refine le_antisymm ?_ (le_inf (hA_comp a).1 (hA_comp b).1)
      have h1 : A a ≤ prevSup b := inf_le_left.trans (hle_prev b a hab)
      have h2 : A b ≤ ω - prevSup b := inf_le_right
      calc A a ⊓ A b ≤ prevSup b ⊓ (ω - prevSup b) := inf_le_inf h1 h2
        _ = 0 := (hprev_comp b).2.2
    rcases lt_trichotomy r₁ r₂ with h | rfl | h
    · exact hlt h
    · exact (hne rfl).elim
    · change A r₁ ⊓ A r₂ = 0; rw [inf_comm]; exact hlt h
  have hA_est (r : Fin N) : β < OrderedDual.ofOrderedDual (ν (idx r)) (A r) := by
    have hω_sub_B : ω - B r ≤ ∑ s ∈ Finset.univ.erase r, (ω - S r s) := by
      have hle_sum : ∀ (t : Finset (Fin N)) (ht : t.Nonempty), (∀ s ∈ t, S r s ≤ ω) →
          ω - t.inf' ht (S r) ≤ ∑ s ∈ t, (ω - S r s) := by
        intro t ht hts
        induction t using Finset.cons_induction with
        | empty => exact (Finset.not_nonempty_empty ht).elim
        | cons a u hau ih =>
          rcases u.eq_empty_or_nonempty with rfl | hne
          · simp
          · rw [Finset.inf'_cons hne, Finset.sum_cons, sub_inf]
            have h1 : ω - S r a ≤ (ω - S r a) + ∑ s ∈ u, (ω - S r s) :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun s hs ↦
                sub_nonneg.mpr (hts s (Finset.mem_cons_of_mem hs)))
            have h2 : ω - u.inf' hne (S r) ≤ (ω - S r a) + ∑ s ∈ u, (ω - S r s) :=
              (ih hne fun s hs ↦ hts s (Finset.mem_cons_of_mem hs)).trans
                (le_add_of_nonneg_left (sub_nonneg.mpr (hts a (Finset.mem_cons_self a u))))
            exact sup_le h1 h2
      calc ω - B r ≤ ∑ s ∈ Finset.univ, (ω - S r s) :=
            hle_sum Finset.univ Finset.univ_nonempty fun s _ ↦ (hS_comp r s).2.1
        _ = ∑ s ∈ Finset.univ.erase r, (ω - S r s) + (ω - S r r) :=
            (Finset.add_sum_erase Finset.univ (fun s ↦ ω - S r s) (Finset.mem_univ r)).symm.trans
              (add_comm _ _)
        _ = ∑ s ∈ Finset.univ.erase r, (ω - S r s) := by
            rw [hS_diag r r rfl, sub_self, add_zero]
    have hB_sub_A : B r - A r ≤ prevSup r := by
      dsimp [A]
      rw [sub_inf, sub_self]
      refine sup_le (hprev_comp r).1 ?_
      have h1 : B r ≤ ω := (hB_comp r).2.1
      rw [sub_sub_eq_add_sub, add_comm]
      exact sub_le_iff_le_add.mpr (add_le_add_right h1 _)
    have hrem_le_vec : ω - A r ≤
        ∑ s ∈ Finset.univ.erase r, (ω - S r s) + ∑ s ∈ Finset.univ.erase r, S s r := by
      have hB_le_S : ∀ s ∈ Finset.univ.erase r, B s ≤ S s r := fun s _ ↦
        Finset.inf'_le (S s) (Finset.mem_univ r)
      calc ω - A r = (ω - B r) + (B r - A r) := by abel
        _ ≤ ∑ s ∈ Finset.univ.erase r, (ω - S r s) + prevSup r :=
            add_le_add hω_sub_B hB_sub_A
        _ ≤ ∑ s ∈ Finset.univ.erase r, (ω - S r s) + ∑ s ∈ Finset.univ.erase r, B s :=
            add_le_add_right (hprev_le_sum r) _
        _ ≤ ∑ s ∈ Finset.univ.erase r, (ω - S r s) + ∑ s ∈ Finset.univ.erase r, S s r := by
            gcongr with s hs
            exact hB_le_S s hs
    have hrem_le : OrderedDual.ofOrderedDual (ν (idx r)) (ω - A r) ≤ α - β := by
      have h1 : OrderedDual.ofOrderedDual (ν (idx r)) (ω - A r) ≤
          ∑ s ∈ Finset.univ.erase r,
            (OrderedDual.ofOrderedDual (ν (idx r)) (ω - S r s) +
              OrderedDual.ofOrderedDual (ν (idx r)) (S s r)) := by
        have hpos := OrderedDual.nonneg_iff.mp (hν0 (idx r)) _ (sub_nonneg.mpr hrem_le_vec)
        rw [map_sub, map_add, map_sum, map_sum, ← Finset.sum_add_distrib] at hpos
        linarith
      have h2 : ∑ s ∈ Finset.univ.erase r,
          (OrderedDual.ofOrderedDual (ν (idx r)) (ω - S r s) +
            OrderedDual.ofOrderedDual (ν (idx r)) (S s r)) ≤
          ((Finset.univ.erase r).card : ℝ) * (8 * δ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsr : s ≠ r := (Finset.mem_erase.mp hs).1
        have ha := hS_lt r s hsr.symm
        have hb := hS_lt s r hsr
        have ha0 : 0 ≤ OrderedDual.ofOrderedDual (ν (idx s)) (S r s) :=
          OrderedDual.nonneg_iff.mp (hν0 _) _ (hS_comp r s).1
        have hb0 : 0 ≤ OrderedDual.ofOrderedDual (ν (idx s)) (ω - S s r) :=
          OrderedDual.nonneg_iff.mp (hν0 _) _ (sub_nonneg.mpr (hS_comp s r).2.1)
        linarith
      have hcard : ((Finset.univ.erase r).card : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
      have h3 : ((Finset.univ.erase r).card : ℝ) * (8 * δ) ≤ α - β := by
        calc ((Finset.univ.erase r).card : ℝ) * (8 * δ)
            ≤ (N : ℝ) * (8 * ((α - β) / (8 * (N : ℝ) ^ 2))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (α - β) / (N : ℝ) := by field_simp [hN_pos.ne']
          _ ≤ (α - β) / 1 := div_le_div_of_nonneg_left hdiff_pos.le zero_lt_one
              (by exact_mod_cast Nat.succ_pos N₀)
          _ = α - β := div_one _
      exact h1.trans (h2.trans h3)
    have hsplit_ω : OrderedDual.ofOrderedDual (ν (idx r)) ω =
        OrderedDual.ofOrderedDual (ν (idx r)) (A r) +
          OrderedDual.ofOrderedDual (ν (idx r)) (ω - A r) := by
      rw [← map_add, add_sub_cancel]
    linarith [hω_gt (idx r) (hidx_mem r)]
  have hsum_A (n : ℕ) :
      (∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (A r)) ≤ M_ω := by
    rw [← map_sum]
    have hsum_le_ω : ∑ r : Fin N, A r ≤ ω := by
      have hle_sum : ∀ (t : Finset (Fin N)), (∑ r ∈ t, A r) ≤ ω := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simpa using hω
        | insert a u hau ih =>
          rw [Finset.sum_insert hau]
          have hdisj_u : A a ⊓ ∑ r ∈ u, A r = 0 :=
            inf_finset_sum_eq_zero_of_disj u (hA_comp a).1 (fun r _ ↦ (hA_comp r).1)
              fun r hr ↦ hA_disj (fun h ↦ hau (h ▸ hr))
          have hsup_eq : A a ⊔ ∑ r ∈ u, A r = A a + ∑ r ∈ u, A r := by
            have := inf_add_sup (A a) (∑ r ∈ u, A r)
            rwa [hdisj_u, zero_add] at this
          rw [← hsup_eq]
          exact sup_le (hA_comp a).2.1 ih
      exact hle_sum Finset.univ
    have hsum_norm : ‖∑ r : Fin N, A r‖ ≤ ‖ω‖ := HasSolidNorm.solid (by
      rw [abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ (hA_comp r).1), abs_of_nonneg hω]
      exact hsum_le_ω)
    exact (le_abs_self _).trans <| ((OrderedDual.ofOrderedDual (ν n)).le_opNorm _).trans <|
      mul_le_mul (by rw [OrderedDual.norm_ofOrderedDual]; exact hν_bdd n) hsum_norm
        (norm_nonneg _) hM0
  let Bmax : ℕ := Finset.univ.sup idx
  let I₀ : Set ℕ := I \ Set.Iic Bmax
  have hI₀_inf : I₀.Infinite := hI.sdiff (finite_Iic Bmax)
  have hI₀_cov : I₀ ⊆ ⋃ r : Fin N,
      {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (A r) ≤ M_ω / (N : ℝ)} := by
    intro n hn
    by_contra hnot
    have hgt_sum : M_ω < ∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (A r) := by
      have h1 : ∑ _r : Fin N, (M_ω / (N : ℝ)) <
          ∑ r : Fin N, OrderedDual.ofOrderedDual (ν n) (A r) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ ↦
          lt_of_not_ge fun hle ↦ hnot (mem_iUnion.mpr ⟨r, hn, hle⟩)
      simpa [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hN_pos.ne'] using h1
    linarith [hsum_A n]
  have hex_inf : ∃ r₀ : Fin N,
      {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (A r₀) ≤ M_ω / (N : ℝ)}.Infinite := by
    by_contra hnot_inf
    push Not at hnot_inf
    exact hI₀_inf ((finite_iUnion hnot_inf).subset hI₀_cov)
  obtain ⟨r₀, hr₀_inf⟩ := hex_inf
  let I' : Set ℕ := {n ∈ I₀ | OrderedDual.ofOrderedDual (ν n) (A r₀) ≤ M_ω / (N : ℝ)}
  refine ⟨idx r₀, A r₀, ω - A r₀, I', hidx_mem r₀, hA_comp r₀, (hA_comp r₀).sub_self_comp hω,
    (hA_comp r₀).2.2, fun _ hn ↦ hn.1.1, fun n hn ↦ ?_, hr₀_inf, hA_est r₀, fun n hn ↦ ?_⟩
  · have hle_sup : idx r₀ ≤ Bmax := Finset.le_sup (f := idx) (Finset.mem_univ r₀)
    exact hle_sup.trans_lt (not_le.mp hn.1.2)
  · have hsplit_ω : OrderedDual.ofOrderedDual (ν n) ω =
        OrderedDual.ofOrderedDual (ν n) (A r₀) +
          OrderedDual.ofOrderedDual (ν n) (ω - A r₀) := by
      rw [← map_add, add_sub_cancel]
    linarith [hω_gt n hn.1.1, hn.2, hMN_lt]

/-- **Countable-supremum disjoint component extraction (`thm:blo-pd-sigma-complete`)**:
if `E` has countable order-bounded suprema, `(f_n)` is a disjoint sequence in `OrderedDual E`,
`u ≥ 0`, and `ε < |f_n| u` for all `n`, then there exist a subsequence `(n_j)` and pairwise
disjoint components `c_j` of `u` such that `ε / 2 < |f_{n_j}| (c_j)` for all `j`. -/
theorem exists_subseq_disjoint_isComponent_of_countable_isLUB
    (hσ : ∀ (S : Set E), S.Countable → S.Nonempty → BddAbove S → ∃ s : E, IsLUB S s)
    {f : ℕ → OrderedDual E} (hf_disj : IsDisjointSeq f) {u : E} (hu : 0 ≤ u)
    {ε : ℝ} (hε : 0 < ε) (hgt : ∀ n, ε < OrderedDual.ofOrderedDual |f n| u)
    (hf_bdd : ∃ M : ℝ, ∀ n, ‖f n‖ ≤ M) :
    ∃ (n : ℕ → ℕ) (c : ℕ → E), StrictMono n ∧ (∀ j, IsComponent u (c j)) ∧ IsDisjointSeq c ∧
      ∀ j, ε / 2 < OrderedDual.ofOrderedDual |f (n j)| (c j) := by
  let αSeq : ℕ → ℝ := fun j ↦ ε * (1 / 2 + (1 / 2 : ℝ) ^ (j + 1))
  have hα_lt (j : ℕ) : αSeq (j + 1) < αSeq j := by
    dsimp [αSeq]
    have hpow : (1 / 2 : ℝ) ^ (j + 2) < (1 / 2 : ℝ) ^ (j + 1) :=
      pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
    nlinarith
  have hα_gt_half (j : ℕ) : ε / 2 < αSeq j := by
    dsimp [αSeq]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1) := by positivity
    nlinarith
  let State (j : ℕ) :=
    {p : E × Set ℕ // IsComponent u p.1 ∧ p.2.Infinite ∧
      ∀ n ∈ p.2, αSeq j < OrderedDual.ofOrderedDual |f n| p.1}
  let state0 : State 0 := ⟨(u, univ), isComponent_self hu, infinite_univ, fun n _ ↦ by
    have : αSeq 0 = ε := by dsimp [αSeq]; ring
    rw [this]; exact hgt n⟩
  have hnext (j : ℕ) (st : State j) :
      ∃ (n_star : ℕ) (c_star : E) (st' : State (j + 1)),
        n_star ∈ st.val.2 ∧ IsComponent st.val.1 c_star ∧ st'.val.1 ≤ st.val.1 ∧
        c_star ⊓ st'.val.1 = 0 ∧ st'.val.2 ⊆ st.val.2 ∧ (∀ n ∈ st'.val.2, n_star < n) ∧
        αSeq (j + 1) < OrderedDual.ofOrderedDual |f n_star| c_star := by
    obtain ⟨n_star, c_star, ω', I', hnI, hc_comp, hω'_comp, hdisj, hI'I, hlt_I', hI'inf,
        hc_gt, hω'_gt⟩ :=
      exists_component_split_of_countable_isLUB hσ hf_disj st.property.1.1 st.property.2.1
          (hα_lt j) st.property.2.2
        hf_bdd
    exact ⟨n_star, c_star, ⟨(ω', I'), st.property.1.trans hω'_comp, hI'inf, hω'_gt⟩,
      hnI, hc_comp, hω'_comp.2.1, hdisj, hI'I, hlt_I', hc_gt⟩
  choose nxtIdx nxtComp nxtState hnxt_mem hnxt_comp hnxt_le hnxt_disj _ hnxt_lt
    hnxt_gt using hnext
  let stSeq : ∀ j : ℕ, State j := Nat.rec state0 fun j st ↦ nxtState j st
  let nSeq : ℕ → ℕ := fun j ↦ nxtIdx j (stSeq j)
  let cSeq : ℕ → E := fun j ↦ nxtComp j (stSeq j)
  have hω_antitone : Antitone (fun j ↦ (stSeq j).val.1) :=
    antitone_nat_of_succ_le fun j ↦ hnxt_le j (stSeq j)
  have hn_strict : StrictMono nSeq := strictMono_nat_of_lt_succ fun j ↦
    hnxt_lt j (stSeq j) (nSeq (j + 1)) (hnxt_mem (j + 1) (stSeq (j + 1)))
  have hc_comp (j : ℕ) : IsComponent u (cSeq j) :=
    (stSeq j).property.1.trans (hnxt_comp j (stSeq j))
  have hc_disj : IsDisjointSeq cSeq := by
    suffices hlt : ∀ {i j : ℕ}, i < j → cSeq i ⊓ cSeq j = 0 by
      intro i j hij
      rw [abs_of_nonneg (hc_comp i).1, abs_of_nonneg (hc_comp j).1]
      rcases lt_trichotomy i j with h | rfl | h
      · exact hlt h
      · exact (hij rfl).elim
      · rw [inf_comm]; exact hlt h
    intro i j hij
    have hle_j : cSeq j ≤ (stSeq (i + 1)).val.1 :=
      (hnxt_comp j (stSeq j)).2.1.trans (hω_antitone (Nat.succ_le_of_lt hij))
    exact le_antisymm ((inf_le_inf_left _ hle_j).trans_eq (hnxt_disj i (stSeq i)))
      (le_inf (hc_comp i).1 (hc_comp j).1)
  have hc_gt (j : ℕ) : ε / 2 < OrderedDual.ofOrderedDual |f (nSeq j)| (cSeq j) :=
    (hα_gt_half (j + 1)).trans (hnxt_gt j (stSeq j))
  exact ⟨nSeq, cSeq, hn_strict, hc_comp, hc_disj, hc_gt⟩

/-- **Dedekind $\sigma$-completeness implies Property `(d)`**: if every countable order-bounded
subset of `E` has a least upper bound, then `E` has `HasPropertyD`. -/
theorem hasPropertyD_of_countable_isLUB [CompleteSpace E]
    (hσ : ∀ (S : Set E), S.Countable → S.Nonempty → BddAbove S → ∃ s : E, IsLUB S s) :
    HasPropertyD E := by
  refine ⟨fun f hf_disj hf_ws u ↦ ?_⟩
  suffices hpos :
      ∀ ⦃v : E⦄, 0 ≤ v → Tendsto (fun n ↦ OrderedDual.ofOrderedDual |f n| v) atTop (𝓝 0) by
    have hp := hpos (posPart_nonneg u)
    have hn := hpos (negPart_nonneg u)
    have hsub := hp.sub hn
    rw [sub_self] at hsub
    simpa only [← map_sub, posPart_sub_negPart u] using hsub
  intro v hv
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  have hfreq₀ : ∃ᶠ n in atTop, ε₀ < OrderedDual.ofOrderedDual |f n| v :=
    hfreq.mono fun n hn ↦ (half_lt_self hε).trans_le (not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) v hv)]
      exact hlt)
  obtain ⟨ψ, hψ_mono, hψ_gt⟩ := extraction_of_frequently_atTop hfreq₀
  let g : ℕ → OrderedDual E := fun k ↦ f (ψ k)
  have hg_disj : IsDisjointSeq g := hf_disj.subseq hψ_mono.injective
  have hg_ws : OrderedDual.IsWeakStarNullSeq g := fun x ↦ (hf_ws x).comp hψ_mono.tendsto_atTop
  obtain ⟨M, hM0, hM⟩ := hg_ws.exists_norm_le
  obtain ⟨n, c, hn_strict, hc_comp, hc_disj, hc_gt⟩ :=
    exists_subseq_disjoint_isComponent_of_countable_isLUB hσ hg_disj hv hε₀ hψ_gt ⟨M, hM⟩
  choose w hw_Icc hw_gt using fun j : ℕ ↦
    OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply (g (n j)) (hc_comp j).1 (hc_gt j)
  let d : DecidablePred (fun S : Set ℕ ↦ S.Nonempty) := Classical.decPred _
  let cSup (S : Set ℕ) : E :=
    @dite E S.Nonempty (d S)
      (fun hS ↦ Classical.choose (hσ ((fun s ↦ c s) '' S)
        ((Set.countable_univ.mono (subset_univ S)).image _)
        (hS.image _) ⟨v, by rintro _ ⟨s, _, rfl⟩; exact (hc_comp s).2.1⟩))
      (fun _ ↦ 0)
  have hcSup_lub {S : Set ℕ} (hS : S.Nonempty) : IsLUB ((fun s ↦ c s) '' S) (cSup S) := by
    dsimp only [cSup]
    rw [dite_eq_left_of_eq_true (eq_true hS)]
    exact Classical.choose_spec (hσ ((fun s ↦ c s) '' S)
      ((Set.countable_univ.mono (subset_univ S)).image _) (hS.image _)
      ⟨v, by rintro _ ⟨s, _, rfl⟩; exact (hc_comp s).2.1⟩)
  have hcSup_empty : cSup ∅ = 0 := by
    dsimp only [cSup]
    rw [dite_eq_right_of_eq_false (eq_false Set.not_nonempty_empty)]
  have hcSup_nonneg (S : Set ℕ) : 0 ≤ cSup S := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hcSup_empty]
    · obtain ⟨s, hs⟩ := hS
      exact (hc_comp s).1.trans ((hcSup_lub ⟨s, hs⟩).1 ⟨s, hs, rfl⟩)
  have hcSup_le (S : Set ℕ) : cSup S ≤ v := by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · rw [hcSup_empty]; exact hv
    · exact (hcSup_lub hS).2 (by rintro _ ⟨s, _, rfl⟩; exact (hc_comp s).2.1)
  have hcSup_union (A B : Set ℕ) (hAB : Disjoint A B) : cSup (A ∪ B) = cSup A + cSup B := by
    have hdisj : cSup A ⊓ cSup B = 0 := by
      rcases A.eq_empty_or_nonempty with rfl | hA
      · rw [hcSup_empty, inf_eq_left.mpr (hcSup_nonneg B)]
      rcases B.eq_empty_or_nonempty with rfl | hB
      · rw [hcSup_empty, inf_eq_right.mpr (hcSup_nonneg A)]
      refine le_antisymm ?_ (le_inf (hcSup_nonneg A) (hcSup_nonneg B))
      refine inf_le_of_isLUB (hcSup_lub hB) ?_
      rintro _ ⟨b, hbB, rfl⟩
      rw [inf_comm]
      refine inf_le_of_isLUB (hcSup_lub hA) ?_
      rintro _ ⟨a, haA, rfl⟩
      have hab : a ≠ b := by rintro rfl; exact disjoint_left.mp hAB haA hbB
      have hd := hc_disj hab
      change |c a| ⊓ |c b| = 0 at hd
      rw [abs_of_nonneg (hc_comp a).1, abs_of_nonneg (hc_comp b).1, inf_comm] at hd
      exact hd.le
    have hsup_eq : cSup A ⊔ cSup B = cSup A + cSup B := by
      have := inf_add_sup (cSup A) (cSup B)
      rwa [hdisj, zero_add] at this
    rw [← hsup_eq]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp only [empty_union, hcSup_empty, sup_eq_right.mpr (hcSup_nonneg B)]
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp only [union_empty, hcSup_empty, sup_eq_left.mpr (hcSup_nonneg A)]
    have hAB_ne : (A ∪ B).Nonempty := hA.inl
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · refine (hcSup_lub hAB_ne).2 ?_
      rintro _ ⟨s, hs, rfl⟩
      rcases hs with hsA | hsB
      · exact ((hcSup_lub hA).1 ⟨s, hsA, rfl⟩).trans le_sup_left
      · exact ((hcSup_lub hB).1 ⟨s, hsB, rfl⟩).trans le_sup_right
    · refine (hcSup_lub hA).2 ?_
      rintro _ ⟨s, hsA, rfl⟩
      exact (hcSup_lub hAB_ne).1 ⟨s, Or.inl hsA, rfl⟩
    · refine (hcSup_lub hB).2 ?_
      rintro _ ⟨s, hsB, rfl⟩
      exact (hcSup_lub hAB_ne).1 ⟨s, Or.inr hsB, rfl⟩
  let μ : ℕ → Set ℕ → ℝ := fun j S ↦ OrderedDual.ofOrderedDual |g (n j)| (cSup S)
  have hμ_add (j : ℕ) (A B : Set ℕ) (hAB : Disjoint A B) : μ j (A ∪ B) = μ j A + μ j B := by
    dsimp [μ]; rw [hcSup_union A B hAB, map_add]
  have hμ_nonneg (j : ℕ) (S : Set ℕ) : 0 ≤ μ j S :=
    OrderedDual.nonneg_iff.mp (abs_nonneg _) _ (hcSup_nonneg S)
  have hμ_bdd : ∃ C ≥ 0, ∀ j S, μ j S ≤ C :=
    ⟨M * ‖v‖, mul_nonneg hM0 (norm_nonneg v), fun j S ↦ by
      have hcS_norm : ‖cSup S‖ ≤ ‖v‖ := HasSolidNorm.solid (by
        rw [abs_of_nonneg (hcSup_nonneg S), abs_of_nonneg hv]; exact hcSup_le S)
      exact (le_abs_self _).trans <| ((OrderedDual.ofOrderedDual |g (n j)|).le_opNorm _).trans <|
        mul_le_mul (by rw [OrderedDual.norm_ofOrderedDual, norm_abs_eq_norm]; exact hM _)
          hcS_norm (norm_nonneg _) hM0⟩
  obtain ⟨Γ', _, hΓ'inf, hΓ'est⟩ := exists_infinite_subset_rosenthal hμ_add hμ_nonneg
    hμ_bdd (by positivity : 0 < ε₀ / 4) infinite_univ
  have hw_pos_le (s : ℕ) : (w s)⁺ ≤ c s := by
    have hw_abs : |w s| ≤ c s := sup_le (hw_Icc s).2 (neg_le.mp (hw_Icc s).1)
    exact (sup_le (le_abs_self _) (abs_nonneg _)).trans hw_abs
  have hw_neg_le (s : ℕ) : (w s)⁻ ≤ c s := by
    have hw_abs : |w s| ≤ c s := sup_le (hw_Icc s).2 (neg_le.mp (hw_Icc s).1)
    exact (sup_le (neg_le_abs _) (abs_nonneg _)).trans hw_abs
  obtain ⟨zp, hzp_lub⟩ := hσ ((fun s ↦ (w s)⁺) '' Γ')
    ((Set.countable_univ.mono (subset_univ Γ')).image _) (hΓ'inf.nonempty.image _)
    ⟨v, by rintro _ ⟨s, _, rfl⟩; exact (hw_pos_le s).trans (hc_comp s).2.1⟩
  obtain ⟨zn, hzn_lub⟩ := hσ ((fun s ↦ (w s)⁻) '' Γ')
    ((Set.countable_univ.mono (subset_univ Γ')).image _) (hΓ'inf.nonempty.image _)
    ⟨v, by rintro _ ⟨s, _, rfl⟩; exact (hw_neg_le s).trans (hc_comp s).2.1⟩
  let z : E := zp - zn
  have hdiff_le (j : ℕ) (hj : j ∈ Γ') : |z - w j| ≤ cSup (Γ' \ {j}) := by
    have hΓ'rest_ne : (Γ' \ {j}).Nonempty := (hΓ'inf.sdiff (finite_singleton j)).nonempty
    have hc_disj_other (k : ℕ) (hk : k ∈ Γ' \ {j}) : c k ≤ cSup (Γ' \ {j}) :=
      (hcSup_lub hΓ'rest_ne).1 ⟨k, hk, rfl⟩
    have hzp_le_rest : zp - (w j)⁺ ≤ cSup (Γ' \ {j}) := by
      have hzp_eq : zp ≤ (w j)⁺ + cSup (Γ' \ {j}) := by
        refine hzp_lub.2 ?_
        rintro _ ⟨s, hsΓ', rfl⟩
        by_cases hsj : s = j
        · subst hsj; exact le_add_of_nonneg_right (hcSup_nonneg _)
        · exact ((hw_pos_le s).trans (hc_disj_other s ⟨hsΓ', hsj⟩)).trans
            (le_add_of_nonneg_left (posPart_nonneg _))
      exact sub_le_iff_le_add'.mpr hzp_eq
    have hzp_ge_w : (w j)⁺ ≤ zp := hzp_lub.1 ⟨j, hj, rfl⟩
    have hzn_le_rest : zn - (w j)⁻ ≤ cSup (Γ' \ {j}) := by
      have hzn_eq : zn ≤ (w j)⁻ + cSup (Γ' \ {j}) := by
        refine hzn_lub.2 ?_
        rintro _ ⟨s, hsΓ', rfl⟩
        by_cases hsj : s = j
        · subst hsj; exact le_add_of_nonneg_right (hcSup_nonneg _)
        · exact ((hw_neg_le s).trans (hc_disj_other s ⟨hsΓ', hsj⟩)).trans
            (le_add_of_nonneg_left (negPart_nonneg _))
      exact sub_le_iff_le_add'.mpr hzn_eq
    have hzn_ge_w : (w j)⁻ ≤ zn := hzn_lub.1 ⟨j, hj, rfl⟩
    have hpos_diff_disj : (zp - (w j)⁺) ⊓ (zn - (w j)⁻) = 0 := by
      refine le_antisymm ?_ (le_inf (sub_nonneg.mpr hzp_ge_w) (sub_nonneg.mpr hzn_ge_w))
      have hzpzn : zp ⊓ zn = 0 := by
        refine le_antisymm ?_ (le_inf ((posPart_nonneg (w j)).trans hzp_ge_w)
          ((negPart_nonneg (w j)).trans hzn_ge_w))
        refine inf_le_of_isLUB hzn_lub ?_
        rintro _ ⟨b, _, rfl⟩
        rw [inf_comm]
        refine inf_le_of_isLUB hzp_lub ?_
        rintro _ ⟨a, _, rfl⟩
        by_cases hab : a = b
        · subst hab
          rw [inf_comm]
          exact (posPart_inf_negPart_eq_zero (w a)).le
        · have hd := hc_disj hab
          change |c a| ⊓ |c b| = 0 at hd
          rw [abs_of_nonneg (hc_comp a).1, abs_of_nonneg (hc_comp b).1, inf_comm] at hd
          exact (inf_le_inf (hw_neg_le b) (hw_pos_le a)).trans_eq hd
      exact (inf_le_inf (sub_le_self _ (posPart_nonneg _))
        (sub_le_self _ (negPart_nonneg _))).trans_eq hzpzn
    have hdiff_eq : z - w j = (zp - (w j)⁺) - (zn - (w j)⁻) := by
      dsimp [z]
      calc zp - zn - w j = zp - zn - ((w j)⁺ - (w j)⁻) := by rw [posPart_sub_negPart]
        _ = (zp - (w j)⁺) - (zn - (w j)⁻) := by abel
    rw [hdiff_eq]
    have hsub_abs : |(zp - (w j)⁺) - (zn - (w j)⁻)| = (zp - (w j)⁺) + (zn - (w j)⁻) := by
      have hd : |zp - (w j)⁺| ⊓ |-(zn - (w j)⁻)| = 0 := by
        rwa [abs_neg, abs_of_nonneg (sub_nonneg.mpr hzp_ge_w),
          abs_of_nonneg (sub_nonneg.mpr hzn_ge_w)]
      rw [sub_eq_add_neg, abs_add_eq_add_abs_of_disj hd, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hzp_ge_w), abs_of_nonneg (sub_nonneg.mpr hzn_ge_w)]
    rw [hsub_abs]
    have hsup_eq : (zp - (w j)⁺) ⊔ (zn - (w j)⁻) = (zp - (w j)⁺) + (zn - (w j)⁻) := by
      have := inf_add_sup (zp - (w j)⁺) (zn - (w j)⁻)
      rwa [hpos_diff_disj, zero_add] at this
    rw [← hsup_eq]
    exact sup_le hzp_le_rest hzn_le_rest
  have hz_big : ∀ j ∈ Γ', ε₀ / 4 < |OrderedDual.ofOrderedDual (g (n j)) z| := fun j hj ↦ by
    have hrem : |OrderedDual.ofOrderedDual (g (n j)) (z - w j)| < ε₀ / 4 := by
      have h1 := OrderedDual.abs_ofOrderedDual_apply_le (g (n j)) (z - w j)
      have h2 := OrderedDual.nonneg_iff.mp (abs_nonneg (g (n j))) _
        (sub_nonneg.mpr (hdiff_le j hj))
      rw [map_sub] at h2
      have h3 : OrderedDual.ofOrderedDual |g (n j)| (cSup (Γ' \ {j})) < ε₀ / 4 := hΓ'est j hj
      linarith
    have hsplit : OrderedDual.ofOrderedDual (g (n j)) z =
        OrderedDual.ofOrderedDual (g (n j)) (w j) +
          OrderedDual.ofOrderedDual (g (n j)) (z - w j) := by
      rw [← map_add, add_sub_cancel]
    have htri : OrderedDual.ofOrderedDual (g (n j)) (w j) ≤
        |OrderedDual.ofOrderedDual (g (n j)) z| +
          |OrderedDual.ofOrderedDual (g (n j)) (z - w j)| := by
      have hsub : OrderedDual.ofOrderedDual (g (n j)) (w j) =
          OrderedDual.ofOrderedDual (g (n j)) z -
            OrderedDual.ofOrderedDual (g (n j)) (z - w j) := by linarith
      rw [hsub, sub_eq_add_neg]
      exact (le_abs_self _).trans ((abs_add_le _ _).trans (by rw [abs_neg]))
    linarith [hw_gt j]
  have hlim_z : Tendsto (fun j ↦ |OrderedDual.ofOrderedDual (g (n j)) z|) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa only [Real.norm_eq_abs] using (hg_ws z).comp hn_strict.tendsto_atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim_z) (ε₀ / 4) (by positivity))
  obtain ⟨j, hjΓ', hjN⟩ := hΓ'inf.exists_gt N₁
  have hlt1 := hN₁ j hjN.le
  rw [Real.dist_eq, sub_zero, abs_abs] at hlt1
  exact not_lt_of_ge hlt1.le (hz_big j hjΓ')

/-- Every Banach lattice with order-continuous norm has Property `(d)`
(`thm:blo-gp-alim-lwc`(ii) / `thm:blo-pd-sigma-complete`). -/
instance instHasPropertyDOfHasOrderContinuousNorm [CompleteSpace E]
    [HasOrderContinuousNorm E] : HasPropertyD E := by
  refine hasPropertyD_of_countable_isLUB (E := E) fun S hS_cnt hS_ne ⟨b, hb⟩ ↦ ?_
  have : Nonempty S := hS_ne.to_subtype
  obtain ⟨seq, hseq_surj⟩ := hS_cnt.exists_surjective hS_ne
  have hne (n : ℕ) : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  let s : ℕ → E := fun n ↦ (Finset.range (n + 1)).sup' (hne n) (fun k ↦ (seq k : E))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    refine Finset.sup'_le (hne n) _ fun k hk ↦ ?_
    exact Finset.le_sup' (fun j ↦ (seq j : E))
      (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  have hs_bdd : BddAbove (range s) := ⟨b, by
    rintro _ ⟨n, rfl⟩
    exact Finset.sup'_le (hne n) _ fun k _ ↦ hb (seq k).property⟩
  obtain ⟨u, hu⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hs_mono hs_bdd
  refine ⟨u, ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · obtain ⟨k, hk⟩ := hseq_surj ⟨x, hx⟩
    have hkx : x ≤ s k := by
      have heq : (seq k : E) = x := congrArg Subtype.val hk
      rw [← heq]
      exact Finset.le_sup' (fun j ↦ (seq j : E)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hslub := isLUB_of_tendsto_atTop hs_mono hu
    exact hkx.trans (hslub.1 ⟨k, rfl⟩)
  · exact le_of_tendsto hu (Eventually.of_forall fun n ↦
      Finset.sup'_le (hne n) _ fun k _ ↦ hy (seq k).property)

/-! #### Limited order intervals, Property `(d)`, and weak*-continuous lattice operations -/

/-- **Property `(d)` via almost limited order intervals**: `E` has `HasPropertyD E` if and only if
every symmetric order interval `[-u, u]` (`0 ≤ u`) is almost limited in `E`. -/
theorem hasPropertyD_iff_isAlmostLimitedSet_Icc :
    HasPropertyD E ↔ ∀ ⦃u : E⦄, 0 ≤ u → IsAlmostLimitedSet (Set.Icc (-u) u) := by
  rw [hasPropertyD_iff]
  refine ⟨fun hD u hu ↦ ⟨?_, fun f hf_disj hf_ws ε hε ↦ ?_⟩,
    fun hIcc f hf_disj hf_ws u ↦ ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hx ↦ ?_⟩
    exact HasSolidNorm.solid ((sup_le hx.2 (neg_le.mp hx.1)).trans (le_abs_self u))
  · have hlim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual |f n| u) atTop (𝓝 0) :=
      hD hf_disj hf_ws u
    filter_upwards [(Metric.tendsto_nhds.mp hlim) ε hε] with n hn x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) u hu)]
      at hn
    have hx_abs : |x| ≤ u := sup_le hx.2 (neg_le.mp hx.1)
    calc |OrderedDual.ofOrderedDual (f n) x|
        ≤ OrderedDual.ofOrderedDual |f n| |x| := OrderedDual.abs_ofOrderedDual_apply_le (f n) x
      _ ≤ OrderedDual.ofOrderedDual |f n| u := by
          have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _ (sub_nonneg.mpr hx_abs)
          rw [map_sub] at hp; linarith
      _ ≤ ε := hn.le
  · have hpos_lim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual |f n| |u|) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hlim_Icc := (hIcc (abs_nonneg u)).2 f hf_disj hf_ws (ε / 2) (half_pos hε)
      filter_upwards [hlim_Icc] with n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) |u| (abs_nonneg u))]
      by_contra hnot
      push Not at hnot
      have hlt : 3 * ε / 4 < OrderedDual.ofOrderedDual |f n| |u| := by linarith
      obtain ⟨w, hw_Icc, hw_gt⟩ := OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply
        (f n) (abs_nonneg u) hlt
      have hw_le := hn w hw_Icc
      linarith [(le_abs_self (OrderedDual.ofOrderedDual (f n) w)).trans hw_le]
    refine squeeze_zero_norm (fun n ↦ ?_) hpos_lim
    rw [Real.norm_eq_abs]
    have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _
      (sub_nonneg.mpr (le_abs_self u))
    have hneg := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _
      (sub_nonneg.mpr (neg_le_abs u))
    rw [map_sub] at hp hneg
    rw [map_neg] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- If `E` has `HasPropertyD E`, then every almost order bounded subset of `E` is almost limited. -/
theorem HasPropertyD.isAlmostLimitedSet_of_isAlmostOrderBoundedSet
    [CompleteSpace E] [hD : HasPropertyD E] {A : Set E} (hA : IsAlmostOrderBoundedSet A) :
    IsAlmostLimitedSet A := by
  refine isAlmostLimitedSet_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, hu0, huA⟩ := hA ε hε
  exact ⟨Set.Icc (-u) u, (hasPropertyD_iff_isAlmostLimitedSet_Icc.mp hD) hu0, huA⟩

/-- **4-way equivalence for weak*-sequentially continuous dual lattice operations**
(`thm:blo-pd-order-intervals`(ii)): `(a) ↔ (b)`. -/
theorem hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq :
    HasWeakStarSeqContinuousLatticeOps E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) := by
  rw [hasWeakStarSeqContinuousLatticeOps_iff]
  refine ⟨fun hW f hf ↦ ?_, fun h f g hfg ↦ ?_⟩
  · have hlim := hW (OrderedDual.isWeakStarTendsto_zero_iff.mpr hf)
    rwa [abs_zero, OrderedDual.isWeakStarTendsto_zero_iff] at hlim
  · intro x
    have hdiff : OrderedDual.IsWeakStarNullSeq (fun n ↦ f n - g) := fun y ↦ by
      have hy := (hfg y).sub_const (OrderedDual.ofOrderedDual g y)
      simpa [sub_self] using hy
    have habs_lim := h hdiff |x|
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm (fun n ↦ ?_) habs_lim)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |f n| - |g| ≤ |f n - g| := by
      have htri : |f n| ≤ |f n - g| + |g| := by
        simpa only [sub_add_cancel] using abs_add_le (f n - g) g
      exact sub_le_iff_le_add.mpr htri
    have h2 : |g| - |f n| ≤ |f n - g| := by
      have htri : |g| ≤ |f n - g| + |f n| := by
        calc |g| = |-(f n - g) + f n| := by congr 1; abel
          _ ≤ |-(f n - g)| + |f n| := abs_add_le _ _
          _ = |f n - g| + |f n| := by rw [abs_neg]
      exact sub_le_iff_le_add.mpr htri
    have h3 : OrderedDual.ofOrderedDual |f n| x - OrderedDual.ofOrderedDual |g| x ≤
        OrderedDual.ofOrderedDual |f n - g| |x| := by
      have hp := OrderedDual.nonneg_iff.mp (sub_nonneg.mpr h1) _ (posPart_nonneg x)
      have hn := OrderedDual.nonneg_iff.mp (sub_nonneg.mpr h2) _ (negPart_nonneg x)
      conv_lhs => rw [← posPart_sub_negPart x]
      conv_rhs => rw [← posPart_add_negPart x]
      simp only [map_sub, map_add, sub_apply] at hp hn ⊢
      linarith
    have h4 : OrderedDual.ofOrderedDual |g| x - OrderedDual.ofOrderedDual |f n| x ≤
        OrderedDual.ofOrderedDual |f n - g| |x| := by
      have hp := OrderedDual.nonneg_iff.mp (sub_nonneg.mpr h2) _ (posPart_nonneg x)
      have hn := OrderedDual.nonneg_iff.mp (sub_nonneg.mpr h1) _ (negPart_nonneg x)
      conv_lhs => rw [← posPart_sub_negPart x]
      conv_rhs => rw [← posPart_add_negPart x]
      simp only [map_sub, map_add, sub_apply] at hp hn ⊢
      linarith
    rw [abs_abs]
    exact abs_le.mpr ⟨by linarith, h3⟩

/-- **4-way equivalence (`(a) ↔ (c)`)**: `HasWeakStarSeqContinuousLatticeOps E` iff
`HasLimitedOrderIntervals E`. -/
theorem hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals :
    HasWeakStarSeqContinuousLatticeOps E ↔ HasLimitedOrderIntervals E := by
  rw [hasWeakStarSeqContinuousLatticeOps_iff_abs_isWeakStarNullSeq,
    hasLimitedOrderIntervals_iff_symm]
  refine ⟨fun h u hu ↦ ⟨?_, fun f hf ε hε ↦ ?_⟩, fun h f hf u ↦ ?_⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hx ↦ ?_⟩
    exact HasSolidNorm.solid ((sup_le hx.2 (neg_le.mp hx.1)).trans (le_abs_self u))
  · have hf_lim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual
        |OrderedDual.toOrderedDual (f n)| u) atTop (𝓝 0) :=
      h (fun x ↦ hf x) u
    filter_upwards [(Metric.tendsto_nhds.mp hf_lim) ε hε] with n hn x hx
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (OrderedDual.nonneg_iff.mp
        (abs_nonneg (OrderedDual.toOrderedDual (f n))) u hu)] at hn
    have hx_abs : |x| ≤ u := sup_le hx.2 (neg_le.mp hx.1)
    calc |f n x|
        ≤ OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual (f n)| |x| :=
          OrderedDual.abs_ofOrderedDual_apply_le (OrderedDual.toOrderedDual (f n)) x
      _ ≤ OrderedDual.ofOrderedDual |OrderedDual.toOrderedDual (f n)| u := by
          have hp := OrderedDual.nonneg_iff.mp
            (abs_nonneg (OrderedDual.toOrderedDual (f n))) _ (sub_nonneg.mpr hx_abs)
          rw [map_sub] at hp; linarith
      _ ≤ ε := hn.le
  · have hpos_lim : Tendsto (fun n ↦ OrderedDual.ofOrderedDual |f n| |u|) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(h (abs_nonneg u)).2 (fun n ↦ OrderedDual.ofOrderedDual (f n)) hf
        (ε / 2) (half_pos hε)] with n hn
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) |u| (abs_nonneg u))]
      by_contra hnot
      push Not at hnot
      have hlt : 3 * ε / 4 < OrderedDual.ofOrderedDual |f n| |u| := by linarith
      obtain ⟨w, hw_Icc, hw_gt⟩ := OrderedDual.exists_mem_Icc_lt_of_lt_abs_apply
        (f n) (abs_nonneg u) hlt
      have hw_le := hn w hw_Icc
      linarith [(le_abs_self (OrderedDual.ofOrderedDual (f n) w)).trans hw_le]
    refine squeeze_zero_norm (fun n ↦ ?_) hpos_lim
    rw [Real.norm_eq_abs]
    have hp := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _ (sub_nonneg.mpr (le_abs_self u))
    have hneg := OrderedDual.nonneg_iff.mp (abs_nonneg (f n)) _ (sub_nonneg.mpr (neg_le_abs u))
    rw [map_sub] at hp hneg
    rw [map_neg] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **4-way equivalence (`(a) ↔ (d)`)**: `HasWeakStarSeqContinuousLatticeOps E` iff every almost
order bounded subset of `E` is limited in `E`. -/
theorem hasWeakStarSeqContinuousLatticeOps_iff_forall_isAlmostOrderBoundedSet [CompleteSpace E] :
    HasWeakStarSeqContinuousLatticeOps E ↔
      ∀ ⦃A : Set E⦄, IsAlmostOrderBoundedSet A → IsLimitedSet A := by
  rw [hasWeakStarSeqContinuousLatticeOps_iff_hasLimitedOrderIntervals]
  refine ⟨fun h A hA ↦ isLimitedSet_of_forall_weakStarNull fun f hf ε hε ↦ ?_,
    fun h ↦ ⟨fun a b ↦ h (isAlmostOrderBoundedSet_Icc a b)⟩⟩
  have hf' : OrderedDual.IsWeakStarNullSeq (fun n ↦ OrderedDual.toOrderedDual (f n)) := hf
  obtain ⟨M, hM0, hM⟩ := hf'.exists_norm_le
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨u, hu0, huA⟩ := hA δ hδ
  have hIcc : IsLimitedSet (Set.Icc (-u) u) := h.isLimitedSet_Icc (-u) u
  filter_upwards [hIcc.2 f hf (ε / 2) (half_pos hε)] with n hn x hxA
  obtain ⟨y, hyIcc, w, hwBall, rfl⟩ := huA hxA
  have hw_le : ‖w‖ ≤ δ := mem_closedBall_zero_iff.mp hwBall
  have hfy : |f n y| ≤ ε / 2 := hn y hyIcc
  have hfw : |f n w| ≤ ε / 2 := by
    calc |f n w| ≤ ‖f n‖ * ‖w‖ := (f n).le_opNorm w
      _ = ‖OrderedDual.toOrderedDual (f n)‖ * ‖w‖ := rfl
      _ ≤ M * δ := mul_le_mul (hM n) hw_le (norm_nonneg w) hM0
      _ ≤ ε / 2 := by
          dsimp [δ]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
  rw [map_add]
  exact (abs_add_le _ _).trans (by linarith)

end PropertyDAndEquivalences

end BanachLattice
