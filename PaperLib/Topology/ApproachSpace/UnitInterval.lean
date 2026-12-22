module

public import PaperLib.Topology.ApproachSpace.ConvergenceApproach
public import PaperLib.Topology.ApproachSpace.Quantale

/-!
# The Canonical Approach Structure on the Unit Interval

This module equips `unitInterval` with its canonical convergence approach structure
`Topology.ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval` defined by
`λ_V(F)(v) = v ⊘ unitLimsup F id`, proves the equivalent grill representation
`⨅ A ∈ F.grill, v ⊘ sInf A`, establishes `IsPreApproachSpace` and `IsApproachSpace`, computes
subset adherence `adhSet A v = v ⊘ sInf A` and enlargement levels `adhLevel A ε`, and characterizes
contractions `f : X → unitInterval` via `Filter.unitLimsup`.

## Main declarations

- `Topology.ConvergenceApproachSpace.instConvergenceApproachSpaceUnitInterval`,
  `Topology.ConvergenceApproachSpace.limit_unitInterval_def`,
  `Topology.ConvergenceApproachSpace.limit_unitInterval_eq_iInf_grill`: canonical convergence
  approach structure on `unitInterval` and its grill-infimum formula.
- `Topology.ConvergenceApproachSpace.isPreApproachSpace_unitInterval`,
  `Topology.ConvergenceApproachSpace.adhSet_unitInterval`,
  `Topology.ConvergenceApproachSpace.adhLevel_unitInterval_eq`,
  `Topology.ConvergenceApproachSpace.isApproachSpace_unitInterval`: pre-approach property,
  adherence and enlargement formulas on `unitInterval`, and proof of `IsApproachSpace`.
- `Topology.ConvergenceApproachSpace.isContraction_unitInterval_iff`: characterization of
  contractions into `unitInterval`.

## Formalization notes

None.

## References

* Frédéric Mynard, *On (pre)-approach spaces within convergence approach spaces*,
  arXiv:2506.10951 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter

namespace Topology.ConvergenceApproachSpace

section UnitIntervalApproach

open unitInterval

private lemma iInf_grill_sSup {α : Type*} (D : Set (Filter α)) (φ : Set α → unitInterval) :
    (⨅ A ∈ (sSup D).grill, φ A) = ⨅ F ∈ D, ⨅ A ∈ F.grill, φ A := by
  have hgrill : (sSup D).grill = ⋃ F ∈ D, F.grill := by
    ext A
    simp only [Filter.mem_grill_iff_compl_notMem, Filter.mem_sSup, Set.mem_iUnion, exists_prop]
    push Not
    rfl
  apply le_antisymm
  · refine le_iInf₂ fun F hF ↦ le_iInf₂ fun A hAF ↦ iInf₂_le A ?_
    rw [hgrill]
    exact Set.mem_iUnion₂.mpr ⟨F, hF, hAF⟩
  · refine le_iInf₂ fun A hA ↦ ?_
    rw [hgrill] at hA
    rcases Set.mem_iUnion₂.mp hA with ⟨F, hF, hAF⟩
    exact (iInf₂_le F hF).trans (iInf₂_le A hAF)

/-- Convergence approach structure on `unitInterval`:
`λ_V(F)(v) = v ⊘ (unitLimsup F id) = ⨅ A ∈ F.grill, v ⊘ sInf A`. -/
@[instance_reducible]
noncomputable def instConvergenceApproachSpaceUnitInterval :
    ConvergenceApproachSpace unitInterval where
  limit F v := res v (Filter.unitLimsup F id)
  pure_limit v := by
    rw [Filter.unitLimsup_pure, id_eq, res_self]
  antitone_limit F G hFG v :=
    res_anti_right v (Filter.unitLimsup_mono_filter hFG id)

attribute [local instance] instConvergenceApproachSpaceUnitInterval

/-- Definitional unfolding of `limit` on `unitInterval`. -/
lemma limit_unitInterval_def (F : Filter unitInterval) (v : unitInterval) :
    @limit unitInterval instConvergenceApproachSpaceUnitInterval F v =
      res v (Filter.unitLimsup F id) := rfl

/-- Grill-infimum representation of `limit` on `unitInterval`. -/
lemma limit_unitInterval_eq_iInf_grill (F : Filter unitInterval) (v : unitInterval) :
    @limit unitInterval instConvergenceApproachSpaceUnitInterval F v =
      ⨅ A ∈ F.grill, res v (sInf A) := by
  rw [limit_unitInterval_def, ← Filter.iSup_grill_iInf_eq_unitLimsup, res_iSup₂]
  refine iInf_congr fun A ↦ iInf_congr fun _ ↦ ?_
  have hsInf : (⨅ a ∈ A, (a : unitInterval)) = sInf A :=
    le_antisymm (le_sInf fun a ha ↦ iInf₂_le a ha) (le_iInf₂ fun a ha ↦ sInf_le ha)
  simp only [id_eq]
  rw [hsInf]

/-- `unitInterval` with `instConvergenceApproachSpaceUnitInterval` is a pre-approach space. -/
lemma isPreApproachSpace_unitInterval :
    @IsPreApproachSpace unitInterval instConvergenceApproachSpaceUnitInterval := by
  refine ⟨fun {D} _ v ↦ ?_⟩
  rw [limit_unitInterval_eq_iInf_grill, iInf_grill_sSup]
  simp_rw [limit_unitInterval_eq_iInf_grill]

/-- Subset adherence formula in `unitInterval`: for every nonempty subset `A : Set unitInterval` and
`v : unitInterval`, `adhSet A v = res v (sInf A)`. -/
theorem adhSet_unitInterval {A : Set unitInterval} (hA : A.Nonempty) (v : unitInterval) :
    @adhSet unitInterval instConvergenceApproachSpaceUnitInterval A v = res v (sInf A) := by
  apply le_antisymm
  · rw [adhSet_eq_iSup_grill]
    refine iSup₂_le fun F hFA ↦ ?_
    rw [limit_unitInterval_eq_iInf_grill]
    exact iInf₂_le A hFA
  · let G : Filter unitInterval := ⨅ r : Set.Ioi (sInf A), 𝓟 (Set.Iic r.val)
    have hdir : Directed (· ≥ ·) (fun r : Set.Ioi (sInf A) ↦ 𝓟 (Set.Iic r.val)) :=
      fun r₁ r₂ ↦ ⟨⟨min r₁.val r₂.val, lt_min r₁.property r₂.property⟩,
        Filter.principal_mono.mpr (Set.Iic_subset_Iic.mpr (min_le_left _ _)),
        Filter.principal_mono.mpr (Set.Iic_subset_Iic.mpr (min_le_right _ _))⟩
    have hne_GA : (G ⊓ 𝓟 A).NeBot := by
      rw [Filter.inf_principal_neBot_iff]
      intro s hs
      by_cases hIoi : (Set.Ioi (sInf A)).Nonempty
      · have : Nonempty (Set.Ioi (sInf A)) := hIoi.to_subtype
        obtain ⟨r, hr⟩ := (Filter.mem_iInf_of_directed hdir s).mp hs
        have hr_lt : sInf A < r.val := r.property
        obtain ⟨a, haA, har⟩ := sInf_lt_iff.mp hr_lt
        exact ⟨a, hr har.le, haA⟩
      · have hbot : G = ⊤ := by
          rw [Set.not_nonempty_iff_eq_empty] at hIoi
          have : IsEmpty (Set.Ioi (sInf A)) := Set.isEmpty_coe_sort.mpr hIoi
          exact iInf_of_empty _
        rw [hbot, Filter.mem_top] at hs
        rw [hs, Set.univ_inter]
        exact hA
    let U : Ultrafilter unitInterval := Ultrafilter.of (G ⊓ 𝓟 A)
    have hUA : A ∈ U := (Ultrafilter.of_le (G ⊓ 𝓟 A))
      (Filter.mem_inf_of_right (Filter.mem_principal_self A))
    have hUG : (U : Filter unitInterval) ≤ G := (Ultrafilter.of_le (G ⊓ 𝓟 A)).trans inf_le_left
    have hsup_le : Filter.unitLimsup (U : Filter unitInterval) id ≤ sInf A := by
      by_cases h1 : sInf A = 1
      · rw [h1]; exact le_top
      · have hlt1 : sInf A < 1 := lt_of_le_of_ne le_top h1
        rw [← not_lt]
        intro hgt
        obtain ⟨r, hr1, hr2⟩ := exists_between (Subtype.coe_lt_coe.mpr hgt)
        let rI : unitInterval := ⟨r, (unitInterval.nonneg _).trans hr1.le,
          hr2.le.trans (unitInterval.le_one _)⟩
        have hrI_mem : rI ∈ Set.Ioi (sInf A) := Subtype.coe_lt_coe.mp hr1
        have hIic_mem : Set.Iic rI ∈ (U : Filter unitInterval) :=
          hUG (Filter.mem_iInf_of_mem ⟨rI, hrI_mem⟩ (Filter.mem_principal_self _))
        have hle_rI : Filter.unitLimsup (U : Filter unitInterval) id ≤ rI := by
          rw [Filter.unitLimsup_def]
          refine (iInf₂_le (Set.Iic rI) hIic_mem).trans ?_
          exact iSup₂_le fun x hx ↦ hx
        exact not_lt_of_ge (Subtype.coe_le_coe.mpr hle_rI) hr2
    refine (res_anti_right v hsup_le).trans ?_
    rw [← limit_unitInterval_def, adhSet_eq_iSup_ultrafilter]
    exact le_iSup₂ (f := fun (W : Ultrafilter unitInterval) (_ : A ∈ W) ↦
      @limit unitInterval instConvergenceApproachSpaceUnitInterval (W : Filter unitInterval) v)
      U hUA

/-- Explicit characterization of `adhLevel A ε` in `unitInterval` for nonempty `A`. -/
lemma adhLevel_unitInterval_eq {A : Set unitInterval} (hA : A.Nonempty) (ε : unitInterval) :
    @adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε = Set.Ici (sInf A * ε) := by
  ext v
  rw [mem_adhLevel_iff, adhSet_unitInterval hA, ← mul_le_iff_le_res, Set.mem_Ici]

/-- `unitInterval` with `instConvergenceApproachSpaceUnitInterval` is an approach space. -/
theorem isApproachSpace_unitInterval :
    @IsApproachSpace unitInterval instConvergenceApproachSpaceUnitInterval := by
  refine { toIsPreApproachSpace := isPreApproachSpace_unitInterval, diagonal := ?_ }
  intro A v ε
  by_cases hA : A.Nonempty
  · rw [adhSet_unitInterval hA]
    have hBne : (@adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε).Nonempty := by
      refine ⟨sInf A * ε, ?_⟩
      change ε ≤ @adhSet unitInterval instConvergenceApproachSpaceUnitInterval A (sInf A * ε)
      rw [adhSet_unitInterval hA]
      exact mul_le_iff_le_res.mp le_rfl
    rw [adhSet_unitInterval hBne, mul_le_iff_le_res]
    have hsInfB : sInf A * ε ≤
        sInf (@adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε) := by
      refine le_sInf fun b hb ↦ ?_
      have hbe : ε ≤ @adhSet unitInterval instConvergenceApproachSpaceUnitInterval A b := hb
      rw [adhSet_unitInterval hA] at hbe
      exact mul_le_iff_le_res.mpr hbe
    have hres_ge : ε ≤
        res (sInf (@adhLevel unitInterval instConvergenceApproachSpaceUnitInterval A ε)) (sInf A) :=
      mul_le_iff_le_res.mp hsInfB
    exact hres_ge.trans (le_res_res_res v _ (sInf A))
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    subst hA
    rw [adhSet_empty, Pi.bot_apply]
    by_cases hε : (ε : ℝ) = 0
    · have hε0 : ε = 0 := Subtype.ext hε
      subst hε0
      rw [mul_zero]
      exact bot_le
    · have hεpos : 0 < ε := lt_of_le_of_ne bot_le (fun h ↦ hε (congrArg Subtype.val h.symm))
      have hBempty : @adhLevel unitInterval instConvergenceApproachSpaceUnitInterval ∅ ε = ∅ := by
        ext w
        simp only [mem_adhLevel_iff, adhSet_empty, Pi.bot_apply,
          Set.mem_empty_iff_false, iff_false, not_le]
        exact hεpos
      rw [hBempty, adhSet_empty, Pi.bot_apply]
      have h0 : (⊥ : unitInterval) = 0 := rfl
      rw [h0, zero_mul]

/-- Contraction characterization for maps `f : X → unitInterval`:
`IsContraction f ↔ ∀ F x, limit F x ≤ res (f x) (Filter.unitLimsup F f)`. -/
theorem isContraction_unitInterval_iff {X : Type*} [ConvergenceApproachSpace X]
    (f : X → unitInterval) :
    IsContraction f ↔ ∀ (F : Filter X) (x : X), limit F x ≤ res (f x) (Filter.unitLimsup F f) := by
  refine ⟨fun h F x ↦ ?_, fun h F x ↦ ?_⟩
  · have hx := h F x
    rwa [limit_unitInterval_def, Filter.unitLimsup_map, Function.id_comp] at hx
  · rw [limit_unitInterval_def, Filter.unitLimsup_map, Function.id_comp]
    exact h F x

end UnitIntervalApproach

end Topology.ConvergenceApproachSpace
