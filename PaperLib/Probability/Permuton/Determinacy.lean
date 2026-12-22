module

public import PaperLib.Probability.Permuton.Convergence
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Moments.Pi

/-!
# Sampled Pattern Continuity, Pattern-Density Convergence, and Pattern Determinacy of Permutons

This module proves weak continuity of the `k`-fold product measure map and sampled `k`-point
permutation probabilities `μ ↦ (μ.sampledPermLaw k hk).real {π}` (`[BBF+20, Thm 2.5]`), establishes
the quantitative `k² / n` comparison bound between sampled permutation probabilities under
`empiricalPermuton σ` and normalized pattern densities `patternDensity π (ofPerm _ σ)`, deduces
convergence in probability of all pattern densities from convergence in probability of random
empirical permutons, proves pattern-density determinacy of permutons (`[HKM+13, Lem 4.2]`) via
Chebyshev's weak law of large numbers for empirical rank coordinates, and evaluates the size-`2`
sampled permutation law of `Permuton.indep` to separate `Permuton.id ≠ Permuton.indep`.

## Main declarations

* `ProbabilityTheory.Permuton.continuous_toProbMeasure_pi`,
  `ProbabilityTheory.Permuton.continuous_sampledPermLaw_singleton`: weak continuity of `k`-fold
  product measures and sampled `k`-point pattern probabilities on `Permuton`.
* `PatternPerm.abs_sampledPermLaw_empiricalPermuton_sub_patternDensity_le`: uniform `k² / n`
  comparison bound between `((empiricalPermuton σ).sampledPermLaw k hk).real {π}` and
  `patternDensity π (ofPerm _ σ)`.
* `ProbabilityTheory.Permuton.tendstoInProb_patternDensity_of_tendstoInProb`: convergence in
  probability of random empirical permutons implies convergence in probability of all normalized
  pattern densities.
* `ProbabilityTheory.Permuton.ext_of_forall_sampledPermLaw_eq`: pattern-density determinacy of
  permutons (`∀ k > 0, μ₁.sampledPermLaw k hk = μ₂.sampledPermLaw k hk → μ₁ = μ₂`).
* `ProbabilityTheory.Permuton.sampledPermLaw_indep_two`,
  `ProbabilityTheory.Permuton.id_ne_indep_of_sampledPermLaw`: evaluation of `sampledPermLaw 2` on
  `Permuton.indep` and separation witness `Permuton.id ≠ Permuton.indep`.

## References

* Jacopo Borga, Sourav Chatterjee, Persi Diaconis, *Permuton and local limits for the Luce
  model*, arXiv:2509.07729 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace ProbabilityTheory.Permuton

/-! ### 1. Weak Continuity of Sampled Permutation Laws -/

/-- The `k`-fold product measure map `μ ↦ μ^{\otimes k}` from `Permuton` to
`ProbabilityMeasure (Fin k → ℝ × ℝ)` is weakly continuous for every `k : ℕ`. -/
theorem continuous_toProbMeasure_pi (k : ℕ) :
    Continuous (fun μ : Permuton ↦
      (Measure.pi fun _ : Fin k ↦ μ.toMeasure).toProbabilityMeasure) := by
  have hpi :
      (fun μ : Permuton ↦ (Measure.pi fun _ : Fin k ↦ μ.toMeasure).toProbabilityMeasure) =
      fun μ : Permuton ↦ ProbabilityMeasure.pi (fun _ : Fin k ↦ μ.toProbMeasure) :=
    funext fun μ ↦ Subtype.ext (by simp [ProbabilityMeasure.toMeasure_pi])
  rw [hpi]
  exact ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun _ ↦ isClosedEmbedding_toProbMeasure.continuous)

private lemma isOpen_isDistinctCoords_and_inducedPatternPerm_eq {k : ℕ} (hk : 0 < k)
    (π : PatternPerm) :
    IsOpen {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π} := by
  by_cases hsz : π.size = k
  · let U : Equiv.Perm (Fin k) → Set (Fin k → ℝ × ℝ) := fun τ ↦
      (⋂ i : Fin k, ⋂ j : Fin k, if i < j then
        {x : Fin k → ℝ × ℝ | (x (τ i)).1 < (x (τ j)).1} else Set.univ) ∩
      (⋂ i : Fin k, ⋂ j : Fin k,
        if π.perm (i.cast hsz.symm) < π.perm (j.cast hsz.symm) then
          {x : Fin k → ℝ × ℝ | (x (τ i)).2 < (x (τ j)).2} else Set.univ)
    have hU_open (τ : Equiv.Perm (Fin k)) : IsOpen (U τ) :=
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ by
        split_ifs <;> [exact isOpen_lt (continuous_fst.comp (continuous_apply (τ i)))
          (continuous_fst.comp (continuous_apply (τ j))); exact isOpen_univ]).inter
      (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ by
        split_ifs <;> [exact isOpen_lt (continuous_snd.comp (continuous_apply (τ i)))
          (continuous_snd.comp (continuous_apply (τ j))); exact isOpen_univ])
    have heq : {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π} =
        ⋃ τ : Equiv.Perm (Fin k), U τ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_iUnion, U, mem_inter_iff, mem_iInter]
      constructor
      · rintro ⟨hx, hπ_eq⟩
        obtain ⟨τ, hmono, hiso⟩ :=
          (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mp hπ_eq
        refine ⟨τ, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> split_ifs with h <;>
          [exact hmono h; trivial; exact (hiso i j).mp h; trivial]
      · rintro ⟨τ, h1, h2⟩
        have hx1 : Function.Injective (fun i ↦ (x i).1) :=
          have hsm : StrictMono (fun i ↦ (x (τ i)).1) := fun i j hij ↦ by
            have := h1 i j; simp only [hij, ↓reduceIte] at this; exact this
          fun a b hab ↦ τ.symm.injective (hsm.injective (by simpa using hab))
        have hx2 : Function.Injective (fun i ↦ (x i).2) := fun a b hab ↦ by
          by_contra hne
          have hne_p :
              π.perm ((τ.symm a).cast hsz.symm) ≠ π.perm ((τ.symm b).cast hsz.symm) := fun h ↦
            hne (τ.symm.injective (Fin.ext (by
              simpa using congrArg Fin.val (π.perm.injective h))))
          rcases lt_or_gt_of_ne hne_p with hp | hp
          · have hlt := h2 (τ.symm a) (τ.symm b); simp only [hp, ↓reduceIte] at hlt
            simp at hlt; linarith
          · have hlt := h2 (τ.symm b) (τ.symm a); simp only [hp, ↓reduceIte] at hlt
            simp at hlt; linarith
        have hx : IsDistinctCoords x := (isDistinctCoords_def x).mpr ⟨hx1, hx2⟩
        have hsm' : StrictMono (fun i ↦ (x (τ i)).1) := fun i j hij ↦ by
          have := h1 i j; simp only [hij, ↓reduceIte] at this; exact this
        have hiso' : IsOrderIsomorphic (fun i : Fin k ↦ π.perm (i.cast hsz.symm))
            (fun i ↦ (x (τ i)).2) := fun i j ↦ by
          refine ⟨fun hp ↦ by have := h2 i j; simp only [hp, ↓reduceIte] at this; exact this,
            fun hlt ↦ ?_⟩
          by_contra hnot
          rcases lt_or_eq_of_le (not_lt.mp hnot) with hp | heq_p
          · have hrev := h2 j i; simp only [hp, ↓reduceIte] at hrev; exact lt_asymm hlt hrev
          · have hij : i = j :=
              Fin.ext (by simpa using (congrArg Fin.val (π.perm.injective heq_p)).symm)
            subst hij; exact lt_irrefl _ hlt
        have hπ_eq : inducedPatternPerm hk x = π :=
          (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mpr ⟨τ, hsm', hiso'⟩
        exact And.intro hx hπ_eq
    rw [heq]; exact isOpen_iUnion hU_open
  · have hemp : {x : Fin k → ℝ × ℝ | IsDistinctCoords x ∧ inducedPatternPerm hk x = π} = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hsz (hx.2 ▸ size_inducedPatternPerm hk x)
    rw [hemp]; exact isOpen_empty

/-- **Weak continuity of sampled permutation laws** (`[BBF+20, Thm 2.5]`): for every `k > 0` and
every `π : PatternPerm`, the map `μ ↦ (μ.sampledPermLaw k hk).real {π}` is continuous on
`Permuton`. -/
theorem continuous_sampledPermLaw_singleton (k : ℕ) (hk : 0 < k) (π : PatternPerm) :
    Continuous (fun μ : Permuton ↦ (μ.sampledPermLaw k hk).real {π}) := by
  rw [continuous_iff_continuousAt]
  intro μ
  have hfront : frontier (inducedPatternPerm hk ⁻¹' {π}) ⊆
      {x : Fin k → ℝ × ℝ | ¬ IsDistinctCoords x} := fun x hx ↦ by
    by_contra hx_not
    have hx_dist : IsDistinctCoords x := by simpa using hx_not
    by_cases hπ : inducedPatternPerm hk x = π
    · refine hx.2 (interior_maximal ?_
        (isOpen_isDistinctCoords_and_inducedPatternPerm_eq hk π) ⟨hx_dist, hπ⟩)
      intro _ hy; exact hy.2
    · let π' := inducedPatternPerm hk x
      have hopen := isOpen_isDistinctCoords_and_inducedPatternPerm_eq hk π'
      have hsub_c : inducedPatternPerm hk ⁻¹' {π} ⊆
          {y : Fin k → ℝ × ℝ | IsDistinctCoords y ∧ inducedPatternPerm hk y = π'}ᶜ :=
        fun _ hy ⟨_, hy'⟩ ↦ hπ (hy'.symm.trans hy)
      exact (closure_minimal hsub_c hopen.isClosed_compl hx.1) ⟨hx_dist, rfl⟩
  have hnull : ((Measure.pi fun _ : Fin k ↦ μ.toMeasure).toProbabilityMeasure)
      (frontier (inducedPatternPerm hk ⁻¹' {π})) = 0 := by
    rw [ProbabilityMeasure.coeFn_def]
    simp [measure_mono_null hfront (ae_iff.mp (ae_isDistinctCoords μ k))]
  have htend := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto
    ((continuous_toProbMeasure_pi k).tendsto μ) hnull
  have h_eq : (fun ν : Permuton ↦ (ν.sampledPermLaw k hk).real {π}) = fun ν ↦
      (((Measure.pi fun _ : Fin k ↦ ν.toMeasure).toProbabilityMeasure
        (inducedPatternPerm hk ⁻¹' {π}) : ℝ≥0) : ℝ) := funext fun ν ↦ by
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm hk) (measurableSet_singleton π)]; rfl
  rw [h_eq]; exact (NNReal.continuous_coe.tendsto _).comp htend

end ProbabilityTheory.Permuton

/-! ### 2. Quantitative `k² / n` Sampling Bound and Pattern-Density Convergence -/

namespace PatternPerm

open ProbabilityTheory

private lemma empiricalCell_inter_eq_zero {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    (empiricalPermuton σ).toMeasure (empiricalCell n i (σ i) ∩ empiricalCell n j (σ j)) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let c : ℝ := (max i.val j.val : ℝ) / n
  have hsub : empiricalCell n i (σ i) ∩ empiricalCell n j (σ j) ⊆
      ({c} ×ˢ Set.univ : Set (ℝ × ℝ)) := fun p ⟨hp1, hp2⟩ ↦ by
    rw [empiricalCell_def, mem_prod, mem_Icc] at hp1 hp2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have hle : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
      exact ⟨by simp [c, le_antisymm (hp1.1.2.trans hle) hp2.1.1, hlt.le], trivial⟩
    · have hle : ((j : ℝ) + 1) / n ≤ (i : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
      exact ⟨by simp [c, le_antisymm (hp2.1.2.trans hle) hp1.1.1, hlt.le], trivial⟩
  refine measure_mono_null hsub ?_
  have hpre : Prod.fst ⁻¹' {c} = ({c} ×ˢ Set.univ : Set (ℝ × ℝ)) := by ext p; simp
  rw [← hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton _)]
  change (empiricalPermuton σ).toMeasure.fst {c} = 0
  rw [(empiricalPermuton σ).fst_toMeasure, measure_singleton]

private lemma ae_mem_iUnion_empiricalCell {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ∀ᵐ p ∂(empiricalPermuton σ).toMeasure, ∃ i : Fin n, p ∈ empiricalCell n i (σ i) := by
  rw [ae_iff, show {p : ℝ × ℝ | ¬ ∃ i : Fin n, p ∈ empiricalCell n i (σ i)} =
      (⋃ i : Fin n, empiricalCell n i (σ i))ᶜ by ext p; simp]
  have hterm (i : Fin n) :
      (empiricalPermuton σ).toMeasure (empiricalCell n i (σ i)) = ENNReal.ofReal (n : ℝ)⁻¹ := by
    rw [empiricalPermuton_cell_mass]; simp
  have hsum : ∑ i : Fin n, (empiricalPermuton σ).toMeasure (empiricalCell n i (σ i)) = 1 := by
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0), ENNReal.ofReal_one]
  have hu1 := measure_iUnion₀ (fun _ _ hij ↦ empiricalCell_inter_eq_zero σ hij)
    (fun i ↦ (measurableSet_empiricalCell n i (σ i)).nullMeasurableSet)
  rw [tsum_fintype, hsum] at hu1
  rw [measure_compl (MeasurableSet.iUnion fun i ↦ measurableSet_empiricalCell n i (σ i))
    (measure_ne_top _ _), measure_univ, ← hu1, tsub_self]

private def subpermFin {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) : PatternPerm :=
  (ofPerm hn σ).subperm S hS

private lemma size_subpermFin {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) : (subpermFin hn σ S hS).size = S.card :=
  size_subperm (ofPerm hn σ) S hS

private lemma isOrderIsomorphic_subpermFin {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    IsOrderIsomorphic (subpermFin hn σ S hS).perm
      (fun i : Fin (subpermFin hn σ S hS).size ↦
        σ (enumFinset S (i.cast (size_subpermFin hn σ S hS)))) :=
  isOrderIsomorphic_subperm (ofPerm hn σ) S hS

private lemma inducedPatternPerm_of_mem_cell_box {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) {a : Fin k → Fin n} (ha : Function.Injective a)
    {x : Fin k → ℝ × ℝ} (hx_dist : IsDistinctCoords x)
    (hx_cell : ∀ r : Fin k, x r ∈ empiricalCell n (a r) (σ (a r))) :
    inducedPatternPerm hk x = subpermFin hn σ (Finset.univ.image a)
      (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩) := by
  let S : Finset (Fin n) := Finset.univ.image a
  have hS_ne : S.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hS_card : S.card = k := by
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hbij : ∀ s ∈ S, ∃! r : Fin k, a r = s := fun s hs ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hs; exact ⟨r, hr, fun _ hr' ↦ ha (hr'.trans hr.symm)⟩
  let τFun : Fin S.card → Fin k := fun i ↦
    Classical.choose (hbij (enumFinset S i) (enumFinset_mem S i))
  have hτ_spec (i : Fin S.card) : a (τFun i) = enumFinset S i :=
    (Classical.choose_spec (hbij (enumFinset S i) (enumFinset_mem S i))).1
  let τ : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (fun i : Fin k ↦ τFun (i.cast hS_card.symm))
      (Finite.injective_iff_bijective.mp fun i j hij ↦ Fin.ext (by
        simpa using congrArg Fin.val ((enumFinset S).injective
          ((hτ_spec _).symm.trans ((congrArg a hij).trans (hτ_spec _))))))
  have ha_τ (i : Fin k) : a (τ i) = enumFinset S (i.cast hS_card.symm) :=
    hτ_spec (i.cast hS_card.symm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfst_lt (r s : Fin k) (hrs : a r < a s) : (x r).1 < (x s).1 := by
    have hpr := hx_cell r; have hps := hx_cell s
    rw [empiricalCell_def, mem_prod, mem_Icc] at hpr hps
    have hle : (((a r : ℕ) : ℝ) + 1) / n ≤ (a s : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hrs) hn_pos.le
    exact lt_of_le_of_ne (hpr.1.2.trans (hle.trans hps.1.1))
      fun heq ↦ lt_irrefl _ ((hx_dist.fst heq) ▸ hrs)
  have hsnd_lt (r s : Fin k) (hrs : σ (a r) < σ (a s)) : (x r).2 < (x s).2 := by
    have hpr := hx_cell r; have hps := hx_cell s
    rw [empiricalCell_def, mem_prod, mem_Icc] at hpr hps
    have hle : (((σ (a r) : ℕ) : ℝ) + 1) / n ≤ (σ (a s) : ℝ) / n :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hrs) hn_pos.le
    exact lt_of_le_of_ne (hpr.2.2.trans (hle.trans hps.2.1))
      fun heq ↦ lt_irrefl _ ((hx_dist.snd heq) ▸ hrs)
  have hsub_sz : (subpermFin hn σ S hS_ne).size = k := (size_subpermFin hn σ S hS_ne).trans hS_card
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx_dist hsub_sz).mpr ⟨τ,
    fun i j hij ↦ hfst_lt (τ i) (τ j) (by rw [ha_τ i, ha_τ j]; exact (enumFinset S).strictMono hij),
    fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact ⟨fun h ↦ absurd h (lt_irrefl _), fun h ↦ absurd h (lt_irrefl _)⟩
  · have hiso := isOrderIsomorphic_subpermFin hn σ S hS_ne
      (i.cast hsub_sz.symm) (j.cast hsub_sz.symm)
    have h_idx (r : Fin k) :
        enumFinset S ((r.cast hsub_sz.symm).cast (size_subpermFin hn σ S hS_ne)) = a (τ r) :=
      (congrArg (enumFinset S) (Fin.ext rfl)).trans (ha_τ r).symm
    change (subpermFin hn σ S hS_ne).perm (i.cast hsub_sz.symm) <
        (subpermFin hn σ S hS_ne).perm (j.cast hsub_sz.symm) ↔ (x (τ i)).2 < (x (τ j)).2
    rw [hiso]; dsimp only; rw [h_idx i, h_idx j]
    refine ⟨hsnd_lt (τ i) (τ j), fun hlt ↦ ?_⟩
    rcases lt_or_gt_of_ne (σ.injective.ne (ha.ne (τ.injective.ne hij))) with h | h
    · exact h
    · exact absurd (hsnd_lt (τ j) (τ i) h) (lt_asymm hlt)

private lemma card_fiber_injective_eq {k n : ℕ} (S : Finset (Fin n)) (hS_card : S.card = k) :
    ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
      (fun a ↦ Finset.univ.image a = S)).card = k.factorial := by
  let fiber := (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
    (fun a ↦ Finset.univ.image a = S)
  let iso := S.orderIsoOfFin hS_card
  let e : Equiv.Perm (Fin k) ≃ {a : Fin k → Fin n // a ∈ fiber} :=
    { toFun := fun τ ↦ ⟨fun i ↦ (iso (τ i) : Fin n),
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij ↦
          τ.injective (iso.injective (Subtype.ext hij))⟩, by
            ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (iso (τ i)).property,
              fun hs ↦ ⟨τ.symm (iso.symm ⟨s, hs⟩), by simp⟩⟩⟩⟩
      invFun := fun ⟨a, ha⟩ ↦
        have ha_inj : Function.Injective a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
        have ha_img : Finset.univ.image a = S := (Finset.mem_filter.mp ha).2
        Equiv.ofBijective
          (fun i ↦ iso.symm ⟨a i, ha_img ▸ Finset.mem_image_of_mem a (Finset.mem_univ i)⟩)
          (Finite.injective_iff_bijective.mp fun i j hij ↦
            ha_inj (congrArg Subtype.val (iso.symm.injective hij)))
      left_inv := fun τ ↦ Equiv.ext fun i ↦ by
        dsimp only [Equiv.ofBijective_apply]; exact iso.symm_apply_apply (τ i)
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| funext fun i ↦ by
        dsimp only [Equiv.ofBijective_apply]
        exact congrArg Subtype.val (iso.apply_symm_apply ⟨a i, _⟩) }
  rw [← Fintype.card_coe fiber, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

private def embOfSubpermFinEq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) {π : PatternPerm}
    {S : Finset (Fin n)} (hS : S.Nonempty) (h : subpermFin hn σ S hS = π) :
    PatternEmbedding π (ofPerm hn σ) :=
  h ▸ (ofPerm hn σ).subpermEmbedding S hS

private lemma img_embOfSubpermFinEq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) {π : PatternPerm}
    {S : Finset (Fin n)} (hS : S.Nonempty) (h : subpermFin hn σ S hS = π) :
    ((embOfSubpermFinEq hn σ hS h).img : Finset (Fin n)) = S := by
  subst h; exact PatternPerm.img_subpermEmbedding (ofPerm hn σ) S hS

private lemma subpermFin_img_eq {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) {π : PatternPerm}
    (f : PatternEmbedding π (ofPerm hn σ)) :
    subpermFin hn σ (f.img : Finset (Fin n)) f.img_nonempty = π :=
  subperm_img_eq f

private lemma card_goodInj_eq {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    {π : PatternPerm} (hπ : π.size = k) :
    ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter (fun a ↦
      subpermFin hn σ (Finset.univ.image a)
        (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩) = π)).card =
      embeddingCount π (ofPerm hn σ) * k.factorial := by
  let σP := ofPerm hn σ
  let injFin : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  let goodInj : Finset (Fin k → Fin n) := injFin.filter (fun a ↦ subpermFin hn σ
    (Finset.univ.image a) (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩) = π)
  let powSub := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let goodSub := powSub.filter (fun S : Finset (Fin n) ↦
    ∃ hS : S.Nonempty, subpermFin hn σ S hS = π)
  have hmaps : ∀ a ∈ goodInj, Finset.univ.image a ∈ goodSub := fun a ha ↦ by
    have ha_inj : Function.Injective a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin]⟩,
      ⟨_, (Finset.mem_filter.mp ha).2⟩⟩
  have hfib_card : ∀ S ∈ goodSub,
      (goodInj.filter (fun a ↦ Finset.univ.image a = S)).card = k.factorial := fun S hS ↦ by
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    obtain ⟨hS_ne, hS_eq⟩ := (Finset.mem_filter.mp hS).2
    have hsub_eq : goodInj.filter (fun a ↦ Finset.univ.image a = S) =
        injFin.filter (fun a ↦ Finset.univ.image a = S) := by
      ext a; simp only [Finset.mem_filter, goodInj]
      refine ⟨fun ⟨⟨ha1, _⟩, ha3⟩ ↦ ⟨ha1, ha3⟩, fun ⟨ha1, ha3⟩ ↦ ⟨⟨ha1, ?_⟩, ha3⟩⟩
      have hcongr : ∀ {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty),
          A = B → subpermFin hn σ A hA = subpermFin hn σ B hB := by rintro A _ hA hB rfl; rfl
      exact (hcongr _ hS_ne ha3).trans hS_eq
    rw [hsub_eq]; exact card_fiber_injective_eq S hS_card
  have hgood_sub_card : goodSub.card = embeddingCount π σP := by
    let e : {S : Finset (Fin n) // S ∈ goodSub} ≃ PatternEmbedding π σP :=
      { toFun := fun ⟨_, hS⟩ ↦
          embOfSubpermFinEq hn σ ((Finset.mem_filter.mp hS).2).choose
            ((Finset.mem_filter.mp hS).2).choose_spec
        invFun := fun f ↦ ⟨(f.img : Finset (Fin n)), Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            change f.img.card = k; rw [f.card_img, hπ]⟩,
           ⟨f.img_nonempty, subpermFin_img_eq hn σ f⟩⟩⟩
        left_inv := fun _ ↦ Subtype.ext (img_embOfSubpermFinEq hn σ _ _)
        right_inv := fun _ ↦ PatternEmbedding.eq_of_img_eq (img_embOfSubpermFinEq hn σ _ _) }
    rw [← Fintype.card_coe goodSub, Fintype.card_congr e, ← embeddingCount_eq_card]
  change goodInj.card = embeddingCount π σP * k.factorial
  rw [Finset.card_eq_sum_card_fiberwise (f := fun a ↦ Finset.univ.image a) hmaps,
    Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul, hgood_sub_card]

/-- **Quantitative sampling vs pattern density bound**: for `0 < k ≤ n`, `σ : Equiv.Perm (Fin n)`,
and `π : PatternPerm` with `π.size = k`, the sampled `k`-point permutation probability of `{π}`
under `empiricalPermuton σ` differs from `patternDensity π (ofPerm _ σ)` by at most `k² / n`. -/
theorem abs_sampledPermLaw_empiricalPermuton_sub_patternDensity_le
    {k n : ℕ} [NeZero n] (hk : 0 < k) (hkn : k ≤ n) (σ : Equiv.Perm (Fin n))
    {π : PatternPerm} (hπ : π.size = k) :
    |((empiricalPermuton σ).sampledPermLaw k hk).real {π} -
      patternDensity π (ofPerm (NeZero.pos n) σ)| ≤ (k : ℝ) ^ 2 / n := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let μ := empiricalPermuton σ
  let μpi := Measure.pi (fun _ : Fin k ↦ μ.toMeasure)
  let B : (Fin k → Fin n) → Set (Fin k → ℝ × ℝ) :=
    fun a ↦ Set.univ.pi (fun r ↦ empiricalCell n (a r) (σ (a r)))
  have hB_meas (a : Fin k → Fin n) : MeasurableSet (B a) :=
    MeasurableSet.univ_pi fun r ↦ measurableSet_empiricalCell n (a r) (σ (a r))
  have hB_mass (a : Fin k → Fin n) : μpi.real (B a) = ((n : ℝ) ^ k)⁻¹ := by
    rw [measureReal_def, Measure.pi_pi]
    have hfac (r : Fin k) :
        μ.toMeasure (empiricalCell n (a r) (σ (a r))) = ENNReal.ofReal (n : ℝ)⁻¹ := by
      rw [empiricalPermuton_cell_mass]; simp
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hn_pos.le),
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hn_pos.le) k), inv_pow]
  have hB_disj : Pairwise (fun a b : Fin k → Fin n ↦ μpi (B a ∩ B b) = 0) := fun a b hab ↦ by
    have hex : ∃ r : Fin k, a r ≠ b r := by by_contra h; push Not at h; exact hab (funext h)
    obtain ⟨r, hr⟩ := hex
    have hsub : B a ∩ B b ⊆ Function.eval r ⁻¹'
        (empiricalCell n (a r) (σ (a r)) ∩ empiricalCell n (b r) (σ (b r))) :=
      fun x hx ↦ ⟨hx.1 r (mem_univ r), hx.2 r (mem_univ r)⟩
    refine measure_mono_null hsub ?_
    change μpi (Function.eval r ⁻¹' _) = 0
    rw [← Measure.map_apply (measurable_pi_apply r) ((measurableSet_empiricalCell _ _ _).inter
        (measurableSet_empiricalCell _ _ _)),
      (measurePreserving_eval (fun _ : Fin k ↦ μ.toMeasure) r).map_eq]
    exact empiricalCell_inter_eq_zero σ hr
  let E := inducedPatternPerm hk ⁻¹' {π}
  have hE_sum : μpi.real E = ∑ a : Fin k → Fin n, μpi.real (E ∩ B a) := by
    have hae_union : ∀ᵐ x ∂μpi, x ∈ ⋃ a : Fin k → Fin n, B a := by
      have hall : ∀ᵐ x ∂μpi, ∀ r : Fin k, ∃ i : Fin n, x r ∈ empiricalCell n i (σ i) :=
        ae_all_iff.mpr fun r ↦
          (measurePreserving_eval (fun _ : Fin k ↦ μ.toMeasure) r).quasiMeasurePreserving.ae
            (ae_mem_iUnion_empiricalCell σ)
      filter_upwards [hall] with x hx
      choose a ha using hx; exact mem_iUnion.mpr ⟨a, fun r _ ↦ ha r⟩
    have hae_E : E =ᵐ[μpi] ⋃ a : Fin k → Fin n, (E ∩ B a) := by
      filter_upwards [hae_union] with x hx
      simp only [mem_iUnion, mem_inter_iff]
      exact ⟨fun hxE ↦ let ⟨a, ha⟩ := mem_iUnion.mp hx; ⟨a, hxE, ha⟩,
        fun ⟨_, hxE, _⟩ ↦ hxE⟩
    rw [measureReal_congr hae_E, measureReal_def,
      measure_iUnion₀ (fun a b hab ↦ measure_mono_null
        (inter_subset_inter inter_subset_right inter_subset_right) (hB_disj hab))
        (fun a ↦ ((measurable_inducedPatternPerm hk) (measurableSet_singleton π)
          |>.inter (hB_meas a)).nullMeasurableSet),
      tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  let injFin : Finset (Fin k → Fin n) := Finset.univ.filter Function.Injective
  let nonInjFin : Finset (Fin k → Fin n) := Finset.univ.filter (fun a ↦ ¬ Function.Injective a)
  let σP := ofPerm (NeZero.pos n) σ
  let goodInj : Finset (Fin k → Fin n) := injFin.filter (fun a ↦ subpermFin (NeZero.pos n) σ
    (Finset.univ.image a) (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩) = π)
  have hgood_inj : ∀ a ∈ injFin,
      μpi.real (E ∩ B a) = if a ∈ goodInj then ((n : ℝ) ^ k)⁻¹ else 0 := fun a ha ↦ by
    have ha_inj : Function.Injective a := (Finset.mem_filter.mp ha).2
    have hmem_iff : a ∈ goodInj ↔ subpermFin (NeZero.pos n) σ (Finset.univ.image a)
        (Finset.image_nonempty.mpr ⟨⟨0, hk⟩, Finset.mem_univ _⟩) = π :=
      ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨ha, h⟩⟩
    split_ifs with hg
    · have hae : (E ∩ B a : Set (Fin k → ℝ × ℝ)) =ᵐ[μpi] B a := by
        filter_upwards [ae_isDistinctCoords μ k] with x hx_dist
        refine ⟨fun ⟨_, hxB⟩ ↦ hxB, fun hxB ↦ ⟨?_, hxB⟩⟩
        change inducedPatternPerm hk x = π
        rw [inducedPatternPerm_of_mem_cell_box hk (NeZero.pos n) σ ha_inj hx_dist
          (fun r ↦ hxB r (mem_univ r)), hmem_iff.mp hg]
      rw [measureReal_congr hae, hB_mass a]
    · have hae : (E ∩ B a : Set (Fin k → ℝ × ℝ)) =ᵐ[μpi] ∅ := by
        filter_upwards [ae_isDistinctCoords μ k] with x hx_dist
        refine ⟨fun ⟨hxE, hxB⟩ ↦ ?_, False.elim⟩
        exact hg (hmem_iff.mpr ((inducedPatternPerm_of_mem_cell_box hk (NeZero.pos n) σ ha_inj
          hx_dist (fun r ↦ hxB r (mem_univ r))).symm.trans hxE))
      rw [measureReal_congr hae, measureReal_empty]
  have hinj_sum : (∑ a ∈ injFin, μpi.real (E ∩ B a)) =
      (embeddingCount π σP : ℝ) * (k.factorial : ℝ) / ((n : ℝ) ^ k) := by
    rw [Finset.sum_congr rfl hgood_inj, ← Finset.sum_filter]
    have hsub_eq : injFin.filter (· ∈ goodInj) = goodInj := by
      ext a; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun h ↦ (Finset.mem_filter.mp h).1
    rw [hsub_eq, Finset.sum_const, nsmul_eq_mul, card_goodInj_eq hk (NeZero.pos n) σ hπ,
      Nat.cast_mul, div_eq_mul_inv]
  have hinj_card : injFin.card = k.factorial * n.choose k := by
    let e : {a : Fin k → Fin n // a ∈ injFin} ≃ (Fin k ↪ Fin n) :=
      { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (Finset.mem_filter.mp ha).2⟩
        invFun := fun f ↦ ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.injective⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe injFin, Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  have htotal_card : (injFin.card : ℝ) + (nonInjFin.card : ℝ) = (n : ℝ) ^ k := by
    have hnat : injFin.card + nonInjFin.card = (Finset.univ : Finset (Fin k → Fin n)).card :=
      Finset.card_filter_add_card_filter_not _
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hnat
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hfac_pos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hI_pos : (0 : ℝ) < injFin.card := by rw [hinj_card]; push_cast; positivity
  have hI_le : (injFin.card : ℝ) ≤ (n : ℝ) ^ k := by
    linarith [(Nat.cast_nonneg nonInjFin.card : (0 : ℝ) ≤ nonInjFin.card)]
  have hdens : patternDensity π σP =
      (embeddingCount π σP : ℝ) * (k.factorial : ℝ) / (injFin.card : ℝ) := by
    rw [patternDensity_def, size_ofPerm, hπ]; simp only [hkn, ↓reduceIte]
    rw [hinj_card, Nat.cast_mul]; field_simp [hch_pos.ne', hfac_pos.ne']
  let pInj : ℝ := (embeddingCount π σP : ℝ) * (k.factorial : ℝ) / ((n : ℝ) ^ k)
  let pNonInj : ℝ := ∑ a ∈ nonInjFin, μpi.real (E ∩ B a)
  have hpNonInj_le : pNonInj ≤ (nonInjFin.card : ℝ) / ((n : ℝ) ^ k) :=
    (Finset.sum_le_sum fun a _ ↦ measureReal_mono inter_subset_right (measure_ne_top _ _)).trans_eq
      (by simp_rw [hB_mass, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv])
  have hdens_sub : patternDensity π σP - pInj ≤ (nonInjFin.card : ℝ) / ((n : ℝ) ^ k) := by
    rw [hdens]
    have hdiff : (embeddingCount π σP : ℝ) * (k.factorial : ℝ) / (injFin.card : ℝ) - pInj =
        ((embeddingCount π σP : ℝ) / (n.choose k : ℝ)) *
          ((nonInjFin.card : ℝ) / ((n : ℝ) ^ k)) := by
      dsimp only [pInj]; rw [← htotal_card, hinj_card, Nat.cast_mul]
      field_simp [hch_pos.ne', hfac_pos.ne', hn_pos.ne']; ring
    have hcnt_le : (embeddingCount π σP : ℝ) ≤ n.choose k := by
      have h := embeddingCount_le_choose π σP; rw [size_ofPerm, hπ] at h; exact_mod_cast h
    rw [hdiff]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hch_pos).mpr hcnt_le)
  have hnoninj_bound : nonInjFin.card ≤ k ^ 2 * n ^ (k - 1) := by
    let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun rs ↦ rs.1 ≠ rs.2)
    have hsub : nonInjFin ⊆ pairs.biUnion
        (fun rs ↦ Finset.univ.filter (fun a : Fin k → Fin n ↦ a rs.1 = a rs.2)) := fun a ha ↦ by
      have hnot := (Finset.mem_filter.mp ha).2; rw [Function.Injective] at hnot; push Not at hnot
      obtain ⟨r, s, hrs_eq, hrs_ne⟩ := hnot
      exact Finset.mem_biUnion.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs_ne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs_eq⟩⟩
    have hcard_pair : ∀ rs ∈ pairs,
        (Finset.univ.filter (fun a : Fin k → Fin n ↦ a rs.1 = a rs.2)).card ≤ n ^ (k - 1) := by
      intro ⟨r, s⟩ hrs
      have hrs_ne : r ≠ s := (Finset.mem_filter.mp hrs).2
      let injMap : {a : Fin k → Fin n // a ∈ Finset.univ.filter (fun a ↦ a r = a s)} →
          ({i : Fin k // i ≠ s} → Fin n) := fun ⟨a, _⟩ i ↦ a i.val
      have hinj : Function.Injective injMap :=
        fun ⟨a, ha⟩ ⟨b, hb⟩ hab ↦ Subtype.ext <| funext fun i ↦ by
          by_cases his : i = s
          · subst his; exact ((Finset.mem_filter.mp ha).2).symm.trans
              ((congrFun hab ⟨r, hrs_ne⟩).trans (Finset.mem_filter.mp hb).2)
          · exact congrFun hab ⟨i, his⟩
      rw [← Fintype.card_coe]
      simpa [Fintype.card_subtype_compl] using Fintype.card_le_of_injective injMap hinj
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ rs ∈ pairs, (Finset.univ.filter (fun a : Fin k → Fin n ↦ a rs.1 = a rs.2)).card
        ≤ ∑ _rs ∈ pairs, n ^ (k - 1) := Finset.sum_le_sum hcard_pair
      _ ≤ k ^ 2 * n ^ (k - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq (by simp [sq]))
  have hnoninj_div : (nonInjFin.card : ℝ) / ((n : ℝ) ^ k) ≤ (k : ℝ) ^ 2 / n := by
    have hnoninj_real : (nonInjFin.card : ℝ) ≤ (k : ℝ) ^ 2 * (n : ℝ) ^ (k - 1) := by
      exact_mod_cast hnoninj_bound
    have hk1 : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]
    rw [hk1]
    refine (div_le_div_of_nonneg_right hnoninj_real (by positivity)).trans_eq ?_
    have hpow_ne : (n : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hn_pos.ne'
    field_simp [hpow_ne, hn_pos.ne']
  have hlaw_eq : ((empiricalPermuton σ).sampledPermLaw k hk).real {π} = pInj + pNonInj := by
    rw [Permuton.sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm hk) (measurableSet_singleton π)]
    change μpi.real E = pInj + pNonInj
    rw [hE_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective, hinj_sum]
  rw [hlaw_eq]
  have habs : |pInj + pNonInj - patternDensity π σP| ≤ (nonInjFin.card : ℝ) / ((n : ℝ) ^ k) := by
    have hpInj_le : pInj ≤ patternDensity π σP := by
      rw [hdens]; exact div_le_div_of_nonneg_left (by positivity) hI_pos hI_le
    rw [abs_le]
    exact ⟨by linarith [(Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg : 0 ≤ pNonInj), hdens_sub],
      by linarith [hpInj_le, hpNonInj_le]⟩
  exact habs.trans hnoninj_div

end PatternPerm

namespace ProbabilityTheory.Permuton

/-- **Pattern density convergence in probability** (`[BBF+20, Thm 2.5]`): if random empirical
permutons `empiricalPermuton (σ n ω)` converge in probability to `μ₀`, then for every `k ≥ 1` and
every pattern `π` of size `k`, the normalized pattern density `patternDensity π (ofPerm _ (σ n ω))`
converges in probability to `(μ₀.sampledPermLaw k hk).real {π}`. -/
theorem tendstoInProb_patternDensity_of_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : ℕ → Measure Ω} [∀ n, IsFiniteMeasure (P n)]
    {N : ℕ → ℕ} [∀ n, NeZero (N n)] (hN : Tendsto N atTop atTop)
    {σ : ∀ n, Ω → Equiv.Perm (Fin (N n))} {μ₀ : Permuton}
    (hconv : TendstoInProb P (fun n ω ↦ empiricalPermuton (σ n ω)) μ₀)
    {k : ℕ} (hk : 0 < k) {π : PatternPerm} (hπ : π.size = k) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real
      {ω | ε ≤ |PatternPerm.patternDensity π (PatternPerm.ofPerm (NeZero.pos (N n)) (σ n ω)) -
        (μ₀.sampledPermLaw k hk).real {π}|})
      atTop (𝓝 0) := by
  let U : Set Permuton := {μ : Permuton |
    |(μ.sampledPermLaw k hk).real {π} - (μ₀.sampledPermLaw k hk).real {π}| < ε / 2}
  have hU_nhds : U ∈ 𝓝 μ₀ :=
    (((((continuous_sampledPermLaw_singleton k hk π).sub continuous_const).abs).isOpen_preimage _
      isOpen_Iio)).mem_nhds (by simpa [U] using half_pos hε)
  have hev_k : ∀ᶠ n in atTop, k ≤ N n ∧ (k : ℝ) ^ 2 / (N n : ℝ) < ε / 2 :=
    (hN.eventually (eventually_ge_atTop k)).and
      ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)).eventually
        (gt_mem_nhds (half_pos hε)))
  have hbound : ∀ᶠ n in atTop,
      (P n).real {ω | ε ≤ |PatternPerm.patternDensity π
          (PatternPerm.ofPerm (NeZero.pos (N n)) (σ n ω)) -
        (μ₀.sampledPermLaw k hk).real {π}|} ≤
        (P n).real {ω | empiricalPermuton (σ n ω) ∉ U} := by
    filter_upwards [hev_k] with n ⟨hkn, hkd⟩
    refine measureReal_mono (fun ω hω hmem ↦ ?_) (measure_ne_top _ _)
    change ε ≤ _ at hω
    have h1 := PatternPerm.abs_sampledPermLaw_empiricalPermuton_sub_patternDensity_le
      hk hkn (σ n ω) hπ
    have htri : |PatternPerm.patternDensity π (PatternPerm.ofPerm (NeZero.pos (N n)) (σ n ω)) -
        (μ₀.sampledPermLaw k hk).real {π}| ≤
        |((empiricalPermuton (σ n ω)).sampledPermLaw k hk).real {π} -
          PatternPerm.patternDensity π (PatternPerm.ofPerm (NeZero.pos (N n)) (σ n ω))| +
        |((empiricalPermuton (σ n ω)).sampledPermLaw k hk).real {π} -
          (μ₀.sampledPermLaw k hk).real {π}| := by
      rw [abs_sub_comm (((empiricalPermuton (σ n ω)).sampledPermLaw k hk).real {π})]
      exact abs_sub_le _ _ _
    have hmem' : |((empiricalPermuton (σ n ω)).sampledPermLaw k hk).real {π} -
        (μ₀.sampledPermLaw k hk).real {π}| < ε / 2 := hmem
    linarith [hω, htri, h1, hkd, hmem']
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound
    (tendstoInProb_iff.mp hconv U hU_nhds)

/-! ### 3. Pattern-Density Determinacy and Separation Witnesses (`[HKM+13, Lem 4.2]`) -/

private def coordRankFst {k : ℕ} (x : Fin k → ℝ × ℝ) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j : Fin k ↦ (x j).1 ≤ (x i).1)).card

private def coordRankSnd {k : ℕ} (x : Fin k → ℝ × ℝ) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j : Fin k ↦ (x j).2 ≤ (x i).2)).card

private lemma measurable_coordRankDiv {k : ℕ} (i : Fin k) :
    Measurable (fun x : Fin k → ℝ × ℝ ↦ (coordRankFst x i : ℝ) / k) ∧
      Measurable (fun x : Fin k → ℝ × ℝ ↦ (coordRankSnd x i : ℝ) / k) := by
  have h1 : (fun x : Fin k → ℝ × ℝ ↦ (coordRankFst x i : ℝ) / k) =
      fun x ↦ (∑ j : Fin k, if (x j).1 ≤ (x i).1 then (1 : ℝ) else 0) / k := by
    ext x; rw [coordRankFst, Finset.card_filter, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  have h2 : (fun x : Fin k → ℝ × ℝ ↦ (coordRankSnd x i : ℝ) / k) =
      fun x ↦ (∑ j : Fin k, if (x j).2 ≤ (x i).2 then (1 : ℝ) else 0) / k := by
    ext x; rw [coordRankSnd, Finset.card_filter, Nat.cast_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  exact ⟨h1 ▸ (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le (measurable_fst.comp (measurable_pi_apply j))
        (measurable_fst.comp (measurable_pi_apply i)))
      measurable_const measurable_const).div_const _,
    h2 ▸ (Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le (measurable_snd.comp (measurable_pi_apply j))
        (measurable_snd.comp (measurable_pi_apply i)))
      measurable_const measurable_const).div_const _⟩

private lemma sum_perm_rank_eq {k : ℕ} (hk : 0 < k) (f : ℝ × ℝ → ℝ)
    {x : Fin k → ℝ × ℝ} (hx : IsDistinctCoords x) {π : PatternPerm} (hsz : π.size = k)
    (hπ : inducedPatternPerm hk x = π) :
    ∑ r : Fin k, f (((r.val + 1 : ℝ) / k), ((π.perm (r.cast hsz.symm)).val + 1 : ℝ) / k) =
      ∑ i : Fin k, f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) := by
  obtain ⟨τ, hmono, hiso⟩ := (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx hsz).mp hπ
  have hrf (r : Fin k) : coordRankFst x (τ r) = r.val + 1 := by
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ (x j).1 ≤ (x (τ r)).1) =
        (Finset.Iic r).map τ.toEmbedding := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_Iic, Equiv.coe_toEmbedding]
      exact ⟨fun hj ↦ ⟨τ.symm j, hmono.le_iff_le.mp (by simpa using hj), τ.apply_symm_apply j⟩,
        fun ⟨s, hs, hjs⟩ ↦ hjs ▸ hmono.monotone hs⟩
    rw [coordRankFst, hfilt, Finset.card_map, Fin.card_Iic]
  have hrs (r : Fin k) : coordRankSnd x (τ r) = (π.perm (r.cast hsz.symm)).val + 1 := by
    let p : Fin k := (π.perm (r.cast hsz.symm)).cast hsz
    let ψ : Equiv.Perm (Fin k) :=
      { toFun := fun s ↦ (π.perm (s.cast hsz.symm)).cast hsz
        invFun := fun q ↦ (π.perm.symm (q.cast hsz.symm)).cast hsz
        left_inv := fun s ↦ by simp, right_inv := fun q ↦ by simp }
    have hfilt : Finset.univ.filter (fun j : Fin k ↦ (x j).2 ≤ (x (τ r)).2) =
        (Finset.Iic p).map (ψ.symm.trans τ).toEmbedding := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_Iic, Equiv.coe_toEmbedding, Equiv.trans_apply]
      constructor
      · intro hj
        refine ⟨ψ (τ.symm j), ?_, by simp⟩
        change (π.perm ((τ.symm j).cast hsz.symm)).val ≤ (π.perm (r.cast hsz.symm)).val
        by_cases heq : τ.symm j = r
        · rw [heq]
        · have hne : (x (τ (τ.symm j))).2 ≠ (x (τ r)).2 :=
            fun h ↦ heq (τ.injective (hx.snd (by simpa using h)))
          exact ((hiso (τ.symm j) r).mpr (lt_of_le_of_ne (by simpa using hj) hne)).le
      · rintro ⟨q, hq, rfl⟩
        have hq' : π.perm ((ψ.symm q).cast hsz.symm) ≤ π.perm (r.cast hsz.symm) := by
          change (ψ (ψ.symm q)).val ≤ p.val; simpa [ψ.apply_symm_apply] using hq
        rcases lt_or_eq_of_le hq' with hlt | heq
        · exact ((hiso (ψ.symm q) r).mp hlt).le
        · have hij : ψ.symm q = r :=
            Fin.ext (by simpa using congrArg Fin.val (π.perm.injective heq))
          rw [hij]
    rw [coordRankSnd, hfilt, Finset.card_map, Fin.card_Iic, Fin.val_cast]
  have hsum_τ := Equiv.sum_comp τ
    (fun i ↦ f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k))
  rw [← hsum_τ]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [hrf r, hrs r]; push_cast; rfl

private def patternSampleAvg (f : (ℝ × ℝ) →ᵇ ℝ) (k : ℕ) (π : PatternPerm) : ℝ :=
  if hsz : π.size = k then
    (k : ℝ)⁻¹ * ∑ r : Fin k, f (((r.val + 1 : ℝ) / k),
      (((π.perm (r.cast hsz.symm)).val + 1 : ℝ) / k))
  else 0

private lemma patternSampleAvg_of_size_eq {f : (ℝ × ℝ) →ᵇ ℝ} {k : ℕ} {π : PatternPerm}
    (hsz : π.size = k) :
    patternSampleAvg f k π =
      (k : ℝ)⁻¹ * ∑ r : Fin k, f (((r.val + 1 : ℝ) / k),
        (((π.perm (r.cast hsz.symm)).val + 1 : ℝ) / k)) := by
  dsimp only [patternSampleAvg]; split_ifs; rfl

private lemma integral_coordRank_zero_sub_le (μ : Permuton) (f : (ℝ × ℝ) →ᵇ ℝ) (m : ℕ) :
    |∫ π, patternSampleAvg f (m + 1) π ∂(μ.sampledPermLaw (m + 1) (Nat.succ_pos m)) -
      ∫ p, f p ∂μ.toMeasure| ≤
      ∫ x, |f ((coordRankFst x 0 : ℝ) / (m + 1 : ℕ), (coordRankSnd x 0 : ℝ) / (m + 1 : ℕ)) -
        f (x 0)| ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ.toMeasure) := by
  let k := m + 1
  have hk : 0 < k := Nat.succ_pos m
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let μpi := Measure.pi (fun _ : Fin k ↦ μ.toMeasure)
  have hmeas_rank (i : Fin k) : Measurable (fun x : Fin k → ℝ × ℝ ↦
      f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k)) :=
    f.continuous.measurable.comp
      ((measurable_coordRankDiv i).1.prodMk (measurable_coordRankDiv i).2)
  have hmap_eq : ∫ π, patternSampleAvg f k π ∂(μ.sampledPermLaw k hk) =
      ∫ x, patternSampleAvg f k (inducedPatternPerm hk x) ∂μpi := by
    rw [sampledPermLaw_def, integral_map (measurable_inducedPatternPerm hk).aemeasurable
      (Measurable.of_discrete (α := PatternPerm)).aestronglyMeasurable]
  have hae_rank : (fun x : Fin k → ℝ × ℝ ↦ patternSampleAvg f k (inducedPatternPerm hk x)) =ᵐ[μpi]
      fun x ↦ (k : ℝ)⁻¹ * ∑ i : Fin k,
        f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) :=
    (ae_isDistinctCoords μ k).mono fun x hx ↦ by
      dsimp only
      rw [patternSampleAvg_of_size_eq (size_inducedPatternPerm hk x),
        sum_perm_rank_eq hk f hx (size_inducedPatternPerm hk x) rfl]
  have hint_eval (i : Fin k) : Integrable (fun x : Fin k → ℝ × ℝ ↦ f (x i)) μpi :=
    Integrable.of_bound (f.continuous.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
  have hmean_orig : ∫ x, ((k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)) ∂μpi = ∫ p, f p ∂μ.toMeasure := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_eval i]
    have hterm (i : Fin k) : (∫ x, f (x i) ∂μpi) = ∫ p, f p ∂μ.toMeasure := by
      have hmp := measurePreserving_eval (fun _ : Fin k ↦ μ.toMeasure) i
      calc ∫ x, f (x i) ∂μpi
          = ∫ p, f p ∂(μpi.map (Function.eval i)) :=
              (integral_map (measurable_pi_apply i).aemeasurable
                f.continuous.aestronglyMeasurable).symm
        _ = ∫ p, f p ∂μ.toMeasure := by rw [hmp.map_eq]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    field_simp [hk_pos.ne']
  rw [hmap_eq, integral_congr_ae hae_rank, ← hmean_orig]
  have hint_rank : Integrable (fun x : Fin k → ℝ × ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k,
      f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k)) μpi :=
    Integrable.of_bound
      ((Finset.measurable_sum _ fun i _ ↦ hmeas_rank i).const_mul _).aestronglyMeasurable
      ‖f‖ (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
        refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ f.norm_coe_le_norm _))
          (inv_nonneg.mpr hk_pos.le)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne'])
  have hint_orig : Integrable (fun x : Fin k → ℝ × ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)) μpi :=
    Integrable.const_mul (integrable_finsetSum _ fun i _ ↦ hint_eval i) _
  rw [← integral_sub hint_rank hint_orig]
  have hnorm_le : |∫ x, ((k : ℝ)⁻¹ * ∑ i : Fin k,
        f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)) ∂μpi| ≤
      ∫ x, |(k : ℝ)⁻¹ * ∑ i : Fin k,
        f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)| ∂μpi := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ (k : ℝ)⁻¹ * ∑ i : Fin k,
        f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i))
  have hint_abs (i : Fin k) : Integrable (fun x : Fin k → ℝ × ℝ ↦
      |f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) - f (x i)|) μpi :=
    Integrable.of_bound ((continuous_abs.measurable.comp ((hmeas_rank i).sub
      (f.continuous.measurable.comp (measurable_pi_apply i))))).aestronglyMeasurable (2 * ‖f‖)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _)
          (f.norm_coe_le_norm _)).trans_eq (two_mul _).symm))
  have hsum_int : Integrable (fun x : Fin k → ℝ × ℝ ↦ (k : ℝ)⁻¹ * ∑ i : Fin k,
      |f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) - f (x i)|) μpi :=
    (integrable_finsetSum (Finset.univ : Finset (Fin k)) fun i _ ↦ hint_abs i).const_mul (k : ℝ)⁻¹
  have hpt : ∀ x : Fin k → ℝ × ℝ,
      |((k : ℝ)⁻¹ * ∑ i : Fin k, f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) -
          (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i))| ≤
        (k : ℝ)⁻¹ * ∑ i : Fin k,
          |f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) - f (x i)| := fun x ↦ by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hk_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hk_pos.le)
  have hint_norm : Integrable (fun x : Fin k → ℝ × ℝ ↦
      |(k : ℝ)⁻¹ * ∑ i : Fin k, f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) -
        (k : ℝ)⁻¹ * ∑ i : Fin k, f (x i)|) μpi := (hint_rank.sub hint_orig).norm
  have hsymm_i (i : Fin k) :
      ∫ x, |f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) - f (x i)| ∂μpi =
        ∫ x, |f ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) - f (x 0)| ∂μpi := by
    let z : Fin k := ⟨0, hk⟩
    let sw := Equiv.swap z i
    let esw := MeasurableEquiv.piCongrLeft (fun _ : Fin k ↦ ℝ × ℝ) sw
    have hpres := measurePreserving_piCongrLeft (fun _ : Fin k ↦ μ.toMeasure) sw
    have hcoord (x : Fin k → ℝ × ℝ) (j : Fin k) : (esw x) j = x (sw.symm j) := by
      change (sw.piCongrLeft (fun _ ↦ ℝ × ℝ) x) j = x (sw.symm j)
      simpa [Equiv.apply_symm_apply] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin k ↦ ℝ × ℝ) sw x (sw.symm j)
    have hi0 : sw.symm i = z := by simp [sw]
    have heq_f (x : Fin k → ℝ × ℝ) :
        |f ((coordRankFst (esw x) i : ℝ) / k, (coordRankSnd (esw x) i : ℝ) / k) - f ((esw x) i)| =
        |f ((coordRankFst x z : ℝ) / k, (coordRankSnd x z : ℝ) / k) - f (x z)| := by
      have hr1 : coordRankFst (esw x) i = coordRankFst x z := by
        simp only [coordRankFst, hcoord, hi0]
        exact Finset.card_bij (fun j _ ↦ sw.symm j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ sw.symm.injective h)
          (fun j hj ↦ ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
      have hr2 : coordRankSnd (esw x) i = coordRankSnd x z := by
        simp only [coordRankSnd, hcoord, hi0]
        exact Finset.card_bij (fun j _ ↦ sw.symm j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ sw.symm.injective h)
          (fun j hj ↦ ⟨sw j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
      rw [hr1, hr2, hcoord x i, hi0]
    change _ = ∫ x, |f ((coordRankFst x z : ℝ) / k, (coordRankSnd x z : ℝ) / k) - f (x z)| ∂μpi
    calc ∫ x, |f ((coordRankFst x i : ℝ) / k, (coordRankSnd x i : ℝ) / k) - f (x i)| ∂μpi
        = ∫ x, |f ((coordRankFst (esw x) i : ℝ) / k, (coordRankSnd (esw x) i : ℝ) / k) -
            f ((esw x) i)| ∂μpi := (hpres.integral_comp' _).symm
      _ = ∫ x, |f ((coordRankFst x z : ℝ) / k, (coordRankSnd x z : ℝ) / k) - f (x z)| ∂μpi :=
            integral_congr_ae (Eventually.of_forall heq_f)
  refine hnorm_le.trans ((integral_mono hint_norm hsum_int hpt).trans_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_abs i]
  simp_rw [hsymm_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc]
  field_simp [hk_pos.ne']; rfl

private lemma measureReal_pi_coord_rank_dev_le (μ : Permuton) {m : ℕ} (hm : 0 < m)
    {coord : ℝ × ℝ → ℝ} (hmc : Measurable coord)
    (hprob : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.toMeasure.real {q | coord q ≤ u} = u)
    {u δ : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ μ.toMeasure).real
        {x' | δ / 2 ≤ |(∑ j : Fin m, if coord (x' j) ≤ u then (1 : ℝ) else 0) / m - u|} ≤
      1 / (4 * (m : ℝ) * (δ / 2) ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let g : ℝ × ℝ → ℝ := fun q ↦ if coord q ≤ u then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hmc measurableSet_Iic) measurable_const measurable_const
  have hs : MeasurableSet {q : ℝ × ℝ | coord q ≤ u} := hmc measurableSet_Iic
  have hint : ∫ q, g q ∂μ.toMeasure = u := by
    have hind : g = {q | coord q ≤ u}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext q; simp [g, Set.indicator]
    rw [hind, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one, hprob u hu]
  have hdev := TauCeti.measureReal_pi_deviation_le (ν := μ.toMeasure) (ι := Fin m) (a := 0) (b := 1)
    hg_meas.aemeasurable (Eventually.of_forall fun q ↦ by dsimp [g]; split_ifs <;> norm_num)
    (half_pos hδ)
  rw [Fintype.card_fin, hint] at hdev
  exact hdev.trans_eq (by ring)

private lemma tendsto_integral_sampledPermLaw_avg (μ : Permuton) (f : (ℝ × ℝ) →ᵇ ℝ) :
    Tendsto (fun m : ℕ ↦
      ∫ π, patternSampleAvg f (m + 1) π ∂(μ.sampledPermLaw (m + 1) (Nat.succ_pos m)))
      atTop (𝓝 (∫ p, f p ∂μ.toMeasure)) := by
  have hunif : UniformContinuousOn f unitSquare :=
    isCompact_unitSquare.uniformContinuousOn_of_continuous f.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  let M₁ : ℕ := Nat.ceil (2 / δ) + 1
  let M₂ : ℕ := Nat.ceil (8 * (‖f‖ + 1) / (ε * δ ^ 2)) + 1
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hm₁ : M₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : M₂ ≤ m := (le_max_right _ _).trans hm
  have hm_nat_pos : 0 < m := (Nat.succ_pos _).trans_le hm₁
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_nat_pos
  let k := m + 1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hk_eq : (k : ℝ) = m + 1 := Nat.cast_succ m
  have hm_inv_lt : 1 / (k : ℝ) < δ / 2 := by
    have hm_gt : 2 / δ < (k : ℝ) := by
      have : (Nat.ceil (2 / δ) + 1 : ℝ) ≤ m := by exact_mod_cast hm₁
      linarith [Nat.le_ceil (2 / δ), hk_eq]
    exact (div_lt_iff₀ hk_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hm_gt])
  let μpi := Measure.pi (fun _ : Fin k ↦ μ.toMeasure)
  let μm := Measure.pi (fun _ : Fin m ↦ μ.toMeasure)
  let Bbad : Set (Fin k → ℝ × ℝ) := {x : Fin k → ℝ × ℝ |
    x 0 ∈ unitSquare ∧ δ ≤ dist ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) (x 0)}
  have hBbad_meas : MeasurableSet Bbad :=
    (isCompact_unitSquare.isClosed.measurableSet.preimage (measurable_pi_apply 0)).inter
      (measurableSet_le measurable_const (((measurable_coordRankDiv 0).1.prodMk
        (measurable_coordRankDiv 0).2).dist (measurable_pi_apply 0)))
  have hBbad_le : μpi.real Bbad ≤ 1 / (2 * (m : ℝ) * (δ / 2) ^ 2) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin k ↦ ℝ × ℝ) 0
    have he_pres := measurePreserving_piFinSuccAbove (fun _ : Fin k ↦ μ.toMeasure) 0
    have hprod_val : μpi Bbad = ∫⁻ p, μm (Prod.mk p ⁻¹' (e.symm ⁻¹' Bbad)) ∂μ.toMeasure := by
      rw [← he_pres.symm.measure_preimage hBbad_meas.nullMeasurableSet,
        Measure.prod_apply (hBbad_meas.preimage e.symm.measurable)]
    have hprob1 (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : μ.toMeasure.real {q | q.1 ≤ u} = u := by
      have hset : {q : ℝ × ℝ | q.1 ≤ u} = Set.Iic u ×ˢ Set.univ := by ext q; simp
      rw [hset, μ.isPermuton.measureReal_Iic_prod_univ, min_eq_left hu.2, max_eq_right hu.1]
    have hprob2 (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) : μ.toMeasure.real {q | q.2 ≤ v} = v := by
      have hset : {q : ℝ × ℝ | q.2 ≤ v} = Set.univ ×ˢ Set.Iic v := by ext q; simp
      rw [hset, μ.isPermuton.measureReal_univ_prod_Iic, min_eq_left hv.2, max_eq_right hv.1]
    have havg_bd (u s : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
        |(1 + (m : ℝ) * s) / (k : ℝ) - u| ≤ 1 / (k : ℝ) + |s - u| := by
      have hid : (1 + (m : ℝ) * s) / (k : ℝ) - u =
          (1 - u) / (k : ℝ) + ((m : ℝ) / (k : ℝ)) * (s - u) := by
        rw [hk_eq]; field_simp [hk_eq ▸ hk_pos.ne']; ring
      rw [hid]; refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_of_pos hk_pos, abs_mul, abs_of_nonneg (div_nonneg hm_pos.le hk_pos.le)]
      exact add_le_add (div_le_div_of_nonneg_right
          (abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩) hk_pos.le)
        (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hk_pos).mpr (by linarith [hk_eq])))
    have hfiber : ∀ p ∈ unitSquare,
        μm (Prod.mk p ⁻¹' (e.symm ⁻¹' Bbad)) ≤
          ENNReal.ofReal (1 / (2 * (m : ℝ) * (δ / 2) ^ 2)) := by
      intro p hp; rw [mem_unitSquare] at hp
      have hdev₁ := measureReal_pi_coord_rank_dev_le μ hm_nat_pos measurable_fst hprob1 hp.1 hδ
      have hdev₂ := measureReal_pi_coord_rank_dev_le μ hm_nat_pos measurable_snd hprob2 hp.2 hδ
      have hsub_fiber : Prod.mk p ⁻¹' (e.symm ⁻¹' Bbad) ⊆
          {x' : Fin m → ℝ × ℝ |
            δ / 2 ≤ |(∑ j : Fin m, if (x' j).1 ≤ p.1 then (1 : ℝ) else 0) / m - p.1|} ∪
          {x' : Fin m → ℝ × ℝ |
            δ / 2 ≤ |(∑ j : Fin m, if (x' j).2 ≤ p.2 then (1 : ℝ) else 0) / m - p.2|} := by
        intro x' hx'
        have hx'_dist : δ ≤ dist ((coordRankFst (e.symm (p, x')) 0 : ℝ) / k,
            (coordRankSnd (e.symm (p, x')) 0 : ℝ) / k) p := hx'.2
        have h0_eq : e.symm (p, x') 0 = p := rfl
        have hsucc_eq (j : Fin m) : e.symm (p, x') j.succ = x' j := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hr1_eq : (coordRankFst (e.symm (p, x')) 0 : ℝ) =
            1 + (m : ℝ) * ((∑ j : Fin m, if (x' j).1 ≤ p.1 then (1 : ℝ) else 0) / m) := by
          rw [coordRankFst, Finset.card_filter, Fin.sum_univ_succ]
          simp only [h0_eq, le_refl, ↓reduceIte, Nat.cast_add, Nat.cast_one, hsucc_eq]
          rw [mul_div_cancel₀ _ hm_pos.ne']; congr 1; push_cast; rfl
        have hr2_eq : (coordRankSnd (e.symm (p, x')) 0 : ℝ) =
            1 + (m : ℝ) * ((∑ j : Fin m, if (x' j).2 ≤ p.2 then (1 : ℝ) else 0) / m) := by
          rw [coordRankSnd, Finset.card_filter, Fin.sum_univ_succ]
          simp only [h0_eq, le_refl, ↓reduceIte, Nat.cast_add, Nat.cast_one, hsucc_eq]
          rw [mul_div_cancel₀ _ hm_pos.ne']; congr 1; push_cast; rfl
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, le_max_iff] at hx'_dist
        rcases hx'_dist with h1 | h2
        · left
          have h1' : δ ≤ |(coordRankFst (e.symm (p, x')) 0 : ℝ) / k - p.1| := h1
          have hbd1 := havg_bd p.1 ((∑ j : Fin m, if (x' j).1 ≤ p.1 then (1 : ℝ) else 0) / m) hp.1
          rw [← hr1_eq] at hbd1; change δ / 2 ≤ _; linarith
        · right
          have h2' : δ ≤ |(coordRankSnd (e.symm (p, x')) 0 : ℝ) / k - p.2| := h2
          have hbd2 := havg_bd p.2 ((∑ j : Fin m, if (x' j).2 ≤ p.2 then (1 : ℝ) else 0) / m) hp.2
          rw [← hr2_eq] at hbd2; change δ / 2 ≤ _; linarith
      refine (measure_mono hsub_fiber).trans ((measure_union_le _ _).trans ?_)
      rw [← ofReal_measureReal, ← ofReal_measureReal,
        ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
      refine ENNReal.ofReal_le_ofReal ((add_le_add hdev₁ hdev₂).trans_eq ?_)
      field_simp [hm_pos.ne', hδ.ne']; ring
    rw [measureReal_def, hprod_val]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((lintegral_mono_ae
      (μ.ae_mem_Icc.mono fun p hp ↦ hfiber p (mem_unitSquare.mpr hp))).trans (by simp))
  have hint_abs0 : Integrable (fun x : Fin k → ℝ × ℝ ↦
      |f ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) - f (x 0)|) μpi :=
    Integrable.of_bound ((continuous_abs.measurable.comp
      (((f.continuous.measurable.comp ((measurable_coordRankDiv 0).1.prodMk
        (measurable_coordRankDiv 0).2))).sub (f.continuous.measurable.comp
          (measurable_pi_apply 0))))).aestronglyMeasurable (2 * ‖f‖)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _)
          (f.norm_coe_le_norm _)).trans_eq (two_mul _).symm))
  let maj : (Fin k → ℝ × ℝ) → ℝ := fun x ↦ ε / 2 + Bbad.indicator (fun _ ↦ 2 * ‖f‖) x
  have hae_bound : ∀ᵐ x ∂μpi,
      |f ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) - f (x 0)| ≤ maj x := by
    filter_upwards
      [(measurePreserving_eval (fun _ : Fin k ↦ μ.toMeasure) 0).quasiMeasurePreserving.ae
        (μ.ae_mem_Icc.mono fun _ hp ↦ mem_unitSquare.mpr hp)] with x hx0
    have hrank_mem : ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) ∈ unitSquare := by
      rw [mem_unitSquare]
      have hle1 : coordRankFst x 0 ≤ k := (Finset.card_filter_le _ _).trans_eq (by simp)
      have hle2 : coordRankSnd x 0 ≤ k := (Finset.card_filter_le _ _).trans_eq (by simp)
      exact ⟨⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
          (div_le_one hk_pos).mpr (by exact_mod_cast hle1)⟩,
        ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
          (div_le_one hk_pos).mpr (by exact_mod_cast hle2)⟩⟩
    dsimp only [maj]
    by_cases hxB : x ∈ Bbad
    · rw [Set.indicator_of_mem hxB]
      have h2f : |f ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) - f (x 0)| ≤
          2 * ‖f‖ :=
        (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _)
          (f.norm_coe_le_norm _)).trans_eq (two_mul _).symm)
      linarith [hε]
    · rw [Set.indicator_of_notMem hxB, add_zero, ← Real.dist_eq]
      exact (hδ_unif _ hrank_mem _ hx0 (lt_of_not_ge fun hge ↦ hxB ⟨hx0, hge⟩)).le
  have hint_maj : Integrable maj μpi :=
    (integrable_const (ε / 2)).add ((integrable_const (2 * ‖f‖)).indicator hBbad_meas)
  have hint_le : ∫ x, |f ((coordRankFst x 0 : ℝ) / k, (coordRankSnd x 0 : ℝ) / k) - f (x 0)| ∂μpi ≤
      ε / 2 + (2 * ‖f‖) * (1 / (2 * (m : ℝ) * (δ / 2) ^ 2)) := by
    refine (integral_mono_ae hint_abs0 hint_maj hae_bound).trans ?_
    dsimp only [maj]
    rw [integral_add (f := fun _ : Fin k → ℝ × ℝ ↦ ε / 2)
        (g := Bbad.indicator (fun _ ↦ 2 * ‖f‖))
        (integrable_const _) ((integrable_const _).indicator hBbad_meas),
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_indicator_const _ hBbad_meas, smul_eq_mul, mul_comm (μpi.real Bbad)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hBbad_le (by positivity)) (ε / 2)
  have htail_lt : (2 * ‖f‖) * (1 / (2 * (m : ℝ) * (δ / 2) ^ 2)) < ε / 2 := by
    have hm_gt : 8 * (‖f‖ + 1) / (ε * δ ^ 2) < (m : ℝ) := by
      have : (Nat.ceil (8 * (‖f‖ + 1) / (ε * δ ^ 2)) + 1 : ℝ) ≤ m := by exact_mod_cast hm₂
      linarith [Nat.le_ceil (8 * (‖f‖ + 1) / (ε * δ ^ 2))]
    have hm_mul : 8 * (‖f‖ + 1) < (m : ℝ) * (ε * δ ^ 2) := (div_lt_iff₀ (by positivity)).mp hm_gt
    have hEq : (2 * ‖f‖) * (1 / (2 * (m : ℝ) * (δ / 2) ^ 2)) = (4 * ‖f‖) / ((m : ℝ) * δ ^ 2) := by
      field_simp [hm_pos.ne', hδ.ne']; ring
    rw [hEq, div_lt_iff₀ (by positivity)]
    linarith [hm_mul, (show 2 * ‖f‖ < 2 * (‖f‖ + 1) by linarith)]
  rw [Real.dist_eq]
  exact (integral_coordRank_zero_sub_le μ f m).trans_lt (hint_le.trans_lt (by linarith))

/-- **Pattern-density determinacy of permutons** (`[HKM+13, Lem 4.2]`): if two permutons `μ₁, μ₂`
have identical sampled `k`-point permutation laws `μ₁.sampledPermLaw k hk = μ₂.sampledPermLaw k hk`
for all `k ≥ 1`, then `μ₁ = μ₂`. -/
theorem ext_of_forall_sampledPermLaw_eq {μ₁ μ₂ : Permuton}
    (h : ∀ (k : ℕ) (hk : 0 < k), μ₁.sampledPermLaw k hk = μ₂.sampledPermLaw k hk) :
    μ₁ = μ₂ := by
  have hweak : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
    rw [tendsto_iff_forall_integral_tendsto]
    intro f
    have h1 := tendsto_integral_sampledPermLaw_avg μ₁ f
    have h2 := tendsto_integral_sampledPermLaw_avg μ₂ f
    have heq : (fun m : ℕ ↦
        ∫ π, patternSampleAvg f (m + 1) π ∂(μ₁.sampledPermLaw (m + 1) (Nat.succ_pos m))) =
        (fun m : ℕ ↦
        ∫ π, patternSampleAvg f (m + 1) π ∂(μ₂.sampledPermLaw (m + 1) (Nat.succ_pos m))) := by
      funext m; rw [h (m + 1) (Nat.succ_pos m)]
    rw [heq] at h1; rw [tendsto_nhds_unique h1 h2]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds hweak

/-- For the independence permuton `Permuton.indep`, the two size-`2` sampled pattern probabilities
both equal `1 / 2`. -/
theorem sampledPermLaw_indep_two :
    (Permuton.indep.sampledPermLaw 2 (by decide)).real {PatternPerm.perm12} = 1 / 2 ∧
      (Permuton.indep.sampledPermLaw 2 (by decide)).real {PatternPerm.perm21} = 1 / 2 := by
  have hk : 0 < 2 := by decide
  let μpi := Measure.pi (fun _ : Fin 2 ↦ Permuton.indep.toMeasure)
  let T : (Fin 2 → ℝ × ℝ) → (Fin 2 → ℝ × ℝ) := fun x i ↦ ((x i).1, 1 - (x i).2)
  have hT_meas : Measurable T := Measurable.of_eval fun i ↦
    (measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_const.sub (measurable_snd.comp (measurable_pi_apply i)))
  have hpres_one : MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2))
      Permuton.indep.toMeasure Permuton.indep.toMeasure :=
    ⟨by fun_prop, by rw [← toMeasure_reflectSnd, reflectSnd_indep]⟩
  have hpres_T : MeasurePreserving T μpi μpi := ⟨hT_meas, by
    change μpi.map (fun x i ↦ (fun p : ℝ × ℝ ↦ (p.1, 1 - p.2)) (x i)) = μpi
    rw [Measure.pi_map_pi (fun _ ↦ hpres_one.measurable.aemeasurable), hpres_one.map_eq]⟩
  have hT_iff (x : Fin 2 → ℝ × ℝ) (hx : IsDistinctCoords x) :
      inducedPatternPerm hk (T x) = PatternPerm.perm21 ↔
        inducedPatternPerm hk x = PatternPerm.perm12 := by
    have hxt : IsDistinctCoords (T x) := (isDistinctCoords_def (T x)).mpr
      ⟨hx.fst, fun i j hij ↦ hx.snd (by dsimp [T] at hij; linarith)⟩
    rw [inducedPatternPerm_eq_iff_of_isDistinctCoords hk hxt PatternPerm.size_perm21,
      inducedPatternPerm_eq_iff_of_isDistinctCoords hk hx PatternPerm.size_perm12]
    refine exists_congr fun τ ↦ and_congr_right fun _ ↦ ?_
    change (∀ i j : Fin 2, PatternPerm.perm21.perm i < PatternPerm.perm21.perm j ↔
        1 - (x (τ i)).2 < 1 - (x (τ j)).2) ↔
      (∀ i j : Fin 2, PatternPerm.perm12.perm i < PatternPerm.perm12.perm j ↔
        (x (τ i)).2 < (x (τ j)).2)
    have hrev (i j : Fin 2) :
        PatternPerm.perm21.perm i < PatternPerm.perm21.perm j ↔
          PatternPerm.perm12.perm j < PatternPerm.perm12.perm i := by
      fin_cases i <;> fin_cases j <;> decide
    simp_rw [hrev, sub_lt_sub_iff_left]
    exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩
  have heq_12_21 :
      (Permuton.indep.sampledPermLaw 2 hk).real {PatternPerm.perm12} =
        (Permuton.indep.sampledPermLaw 2 hk).real {PatternPerm.perm21} := by
    rw [sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm hk) (measurableSet_singleton _),
      map_measureReal_apply (measurable_inducedPatternPerm hk) (measurableSet_singleton _)]
    have hae_eq : (inducedPatternPerm hk ⁻¹' {PatternPerm.perm12} : Set (Fin 2 → ℝ × ℝ)) =ᵐ[μpi]
        T ⁻¹' (inducedPatternPerm hk ⁻¹' {PatternPerm.perm21}) := by
      filter_upwards [ae_isDistinctCoords Permuton.indep 2] with x hx
      simp only [mem_preimage, mem_singleton_iff]; exact (hT_iff x hx).symm
    rw [measureReal_congr hae_eq, measureReal_def,
      ← Measure.map_apply hT_meas ((measurable_inducedPatternPerm hk) (measurableSet_singleton _)),
      hpres_T.map_eq, ← measureReal_def]
  have hperms2 : (PatternPerm.permsOfSize 2 : Set PatternPerm) =
      {PatternPerm.perm12, PatternPerm.perm21} := by
    ext π
    simp only [Finset.mem_coe, PatternPerm.mem_permsOfSize, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun hsz ↦ ?_, by rintro (rfl | rfl) <;> rfl⟩
    have h2 : ∀ p : Equiv.Perm (Fin 2), p = 1 ∨ p = Fin.revPerm := by decide
    rcases h2 (PatternPerm.sizeEquiv 2 hk ⟨π, hsz⟩) with hp | hp
    · left; exact congrArg Subtype.val ((Equiv.eq_symm_apply (PatternPerm.sizeEquiv 2 hk)).mpr hp)
    · right; exact congrArg Subtype.val ((Equiv.eq_symm_apply (PatternPerm.sizeEquiv 2 hk)).mpr hp)
  have hsum_one :
      (Permuton.indep.sampledPermLaw 2 hk).real {PatternPerm.perm12} +
        (Permuton.indep.sampledPermLaw 2 hk).real {PatternPerm.perm21} = 1 := by
    have huniv : (Permuton.indep.sampledPermLaw 2 hk).real (PatternPerm.permsOfSize 2) = 1 := by
      rw [measureReal_congr
        (ae_eq_univ.mpr (Permuton.indep.sampledPermLaw_mem_permsOfSize 2 hk)), probReal_univ]
    rw [hperms2, Set.insert_eq, measureReal_union
      (Set.disjoint_singleton.mpr PatternPerm.perm12_ne_perm21) (measurableSet_singleton _)
      (measure_ne_top _ _) (measure_ne_top _ _)] at huniv
    exact huniv
  exact ⟨by linarith, by linarith⟩

/-- Separation witness `Permuton.id ≠ Permuton.indep` via `sampledPermLaw 2`. -/
theorem id_ne_indep_of_sampledPermLaw : Permuton.id ≠ Permuton.indep := fun h ↦ by
  have heval := congrArg
    (fun μ : Permuton ↦ (μ.sampledPermLaw 2 (by decide)).real {PatternPerm.perm12}) h
  have hid : (Permuton.id.sampledPermLaw 2 (by decide)).real {PatternPerm.perm12} = 1 := by
    rw [sampledPermLaw_id 2 (by decide)]
    have hperm : PatternPerm.increasingPerm 2 (by decide) = PatternPerm.perm12 := rfl
    rw [hperm, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  linarith [hid, sampledPermLaw_indep_two.1, heval]

end ProbabilityTheory.Permuton
