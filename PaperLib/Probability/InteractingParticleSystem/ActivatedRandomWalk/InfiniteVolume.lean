/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeShift
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Stabilization
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Probability.RandomWalk.DirectionHitCount
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Infinite-Volume Odometers, Activity Dichotomy, and Critical Density for ARW on `ℤ^d`

Infinite-volume flat and movement odometers on `ℤ^d` with translation equivariance and joint
measurability, neighbor propagation of activity, the 0-1 phase dichotomy under ergodic initial laws,
ergodic initial laws of every nonnegative density, and the ARW critical density
`arwCriticalDensity d lam`.

## Main declarations

- **Infinite-volume odometers & measurability**: `infiniteFlatOdometer`, `infiniteMoveOdometer`,
  `infiniteFlatOdometer_def`, `infiniteMoveOdometer_def`, `infiniteFlatOdometer_mono`,
  `infiniteMoveOdometer_mono`, `leastActionFlatOdometer_le_infiniteFlatOdometer`,
  `leastActionMoveOdometer_le_infiniteMoveOdometer`, `infiniteFlatOdometer_eq_iSup_finset`,
  `infiniteMoveOdometer_eq_iSup_finset`, `leastActionFlatOdometer_shift`,
  `infiniteFlatOdometer_shift`, `infiniteMoveOdometer_shift`,
  `infiniteMoveOdometer_le_infiniteFlatOdometer`,
  `infiniteMoveOdometer_eq_top_iff_infiniteFlatOdometer_eq_top`,
  `infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top`,
  `exists_leastActionFlatOdometer_eq_of_lt_top`, `infiniteMoveOdometer_toNat_eq_blockIndex`,
  `measurable_leastActionFlatOdometer_prod`, `measurable_leastActionMoveOdometer_prod`,
  `measurable_flatOdometer_prod`, `measurable_moveOdometer_prod`, `measurable_sleepField_prod`,
  `measurable_totalSleepingCount_prod`, `measurable_infiniteFlatOdometer`,
  `measurable_infiniteMoveOdometer`.
- **Activity, local fixation, and neighbor propagation**: `StaysActive`, `FixatesLocally`,
  `staysActive_iff`, `fixatesLocally_iff`, `staysActive_iff_infiniteFlatOdometer`,
  `fixatesLocally_iff_infiniteFlatOdometer`, `StaysActive.mono`, `FixatesLocally.anti`,
  `not_staysActive_and_fixatesLocally`, `fixatesLocally_zero`, `staysActive_shift_iff`,
  `fixatesLocally_shift_iff`, `measurableSet_staysActive`, `measurableSet_fixatesLocally`,
  `infiniteMoveOdometer_eq_top_of_tendsto_stepCount`, `staysActive_iff_exists_eq_top`,
  `staysActive_iff_origin_eq_top`, `staysActive_or_fixatesLocally`,
  `staysActive_iff_origin_visits_unbounded`, `ae_forall_tendsto_stepCount_latticeNeighbors`.
- **Product ergodicity, 0-1 dichotomy, ergodic initial laws, and critical density**:
  `arwProdShift`, `measurePreserving_arwProdShift`, `arwProd_ergodic_zero_one`,
  `staysActive_ae_or_fixatesLocally_ae`, `staysActive_ae_iff_not_fixatesLocally_ae`,
  `staysActive_ae_iff_origin_eq_top_ae`, `IsErgodicInitialLawOfDensity`,
  `isErgodicInitialLawOfDensity_iff`, `IsErgodicInitialLawOfDensity.density_nonneg`,
  `IsErgodicInitialLawOfDensity.integral_eval`, `IsErgodicInitialLawOfDensity.integral_sum_finset`,
  `isErgodicInitialLawOfDensity_dirac_const`, `exists_isErgodicInitialLawOfDensity_of_nonneg`,
  `fixatesLocally_ae_of_density_zero`, `arwCriticalDensity`, `arwCriticalDensity_def`,
  `arwCriticalDensity_nonneg`, `arwCriticalDensity_le_of_forall_staysActive`,
  `staysActive_ae_of_arwCriticalDensity_lt`, `exists_nontrivial_arw_infiniteVolume_witness`.

## References

* Yiping Hu, *Active Phase for Activated Random Walk on $\mathbb Z^2$*, arXiv:2203.14406 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-! ### 1. Infinite-volume odometers, shift equivariance, and joint measurability -/

section InfiniteOdometers

variable {d : ℕ}

/-- Infinite-volume flat odometer on `ℤ^d` as the supremum of finite-box least-action odometers. -/
noncomputable def infiniteFlatOdometer (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) : ℕ∞ :=
  ⨆ N : ℕ, leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x

/-- Definitional expansion of `infiniteFlatOdometer`. -/
theorem infiniteFlatOdometer_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) : infiniteFlatOdometer d η₀ ω x =
      ⨆ N : ℕ, leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x := rfl

/-- Infinite-volume movement odometer on `ℤ^d` as the supremum of finite-box move odometers. -/
noncomputable def infiniteMoveOdometer (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) : ℕ∞ :=
  ⨆ N : ℕ, leastActionMoveOdometer (latticeBox d N) (initConfig η₀) ω x

/-- Definitional expansion of `infiniteMoveOdometer`. -/
theorem infiniteMoveOdometer_def (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))
    (x : Fin d → ℤ) : infiniteMoveOdometer d η₀ ω x =
      ⨆ N : ℕ, leastActionMoveOdometer (latticeBox d N) (initConfig η₀) ω x := rfl

/-- `infiniteFlatOdometer` is monotone in the initial configuration `η₀`. -/
theorem infiniteFlatOdometer_mono {η₁ η₂ : (Fin d → ℤ) → ℕ} (h : η₁ ≤ η₂)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteFlatOdometer d η₁ ω x ≤ infiniteFlatOdometer d η₂ ω x :=
  iSup_mono fun _ ↦ leastActionFlatOdometer_mono Finset.Subset.rfl
    (restrictConfig_mono Finset.Subset.rfl (initConfig_mono h)) ω x

/-- `infiniteMoveOdometer` is monotone in the initial configuration `η₀`. -/
theorem infiniteMoveOdometer_mono {η₁ η₂ : (Fin d → ℤ) → ℕ} (h : η₁ ≤ η₂)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d η₁ ω x ≤ infiniteMoveOdometer d η₂ ω x :=
  iSup_mono fun _ ↦ leastActionMoveOdometer_mono Finset.Subset.rfl
    (restrictConfig_mono Finset.Subset.rfl (initConfig_mono h)) ω x

/-- Every finite volume `Λ` has `leastActionFlatOdometer Λ` bounded by `infiniteFlatOdometer`. -/
theorem leastActionFlatOdometer_le_infiniteFlatOdometer (Λ : Finset (Fin d → ℤ))
    (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    leastActionFlatOdometer Λ (initConfig η₀) ω x ≤ infiniteFlatOdometer d η₀ ω x := by
  have hsub : Λ ⊆ latticeBox d (Λ.sup siteInfNorm) := fun _ hz ↦
    mem_latticeBox_iff.mpr (Finset.le_sup (f := siteInfNorm) hz)
  exact (leastActionFlatOdometer_mono hsub (restrictConfig_mono hsub le_rfl) ω x).trans
    (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η₀) ω x) _)

/-- Every finite volume `Λ` has `leastActionMoveOdometer Λ` bounded by `infiniteMoveOdometer`. -/
theorem leastActionMoveOdometer_le_infiniteMoveOdometer (Λ : Finset (Fin d → ℤ))
    (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    leastActionMoveOdometer Λ (initConfig η₀) ω x ≤ infiniteMoveOdometer d η₀ ω x := by
  have hsub : Λ ⊆ latticeBox d (Λ.sup siteInfNorm) := fun _ hz ↦
    mem_latticeBox_iff.mpr (Finset.le_sup (f := siteInfNorm) hz)
  exact (leastActionMoveOdometer_mono hsub (restrictConfig_mono hsub le_rfl) ω x).trans
    (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω x) _)

/-- `infiniteFlatOdometer` equals the supremum over all finite subsets `Λ : Finset (Fin d → ℤ)`. -/
theorem infiniteFlatOdometer_eq_iSup_finset (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteFlatOdometer d η₀ ω x =
      ⨆ Λ : Finset (Fin d → ℤ), leastActionFlatOdometer Λ (initConfig η₀) ω x :=
  le_antisymm (iSup_le fun N ↦ le_iSup
      (fun Λ ↦ leastActionFlatOdometer Λ (initConfig η₀) ω x) (latticeBox d N))
    (iSup_le fun Λ ↦ leastActionFlatOdometer_le_infiniteFlatOdometer Λ η₀ ω x)

/-- `infiniteMoveOdometer` equals the supremum over all finite subsets `Λ : Finset (Fin d → ℤ)`. -/
theorem infiniteMoveOdometer_eq_iSup_finset (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d η₀ ω x =
      ⨆ Λ : Finset (Fin d → ℤ), leastActionMoveOdometer Λ (initConfig η₀) ω x :=
  le_antisymm (iSup_le fun N ↦ le_iSup
      (fun Λ ↦ leastActionMoveOdometer Λ (initConfig η₀) ω x) (latticeBox d N))
    (iSup_le fun Λ ↦ leastActionMoveOdometer_le_infiniteMoveOdometer Λ η₀ ω x)

private lemma wordOdom_map_add (h : Fin d → ℤ) (α : List (Fin d → ℤ)) (x : Fin d → ℤ) :
    wordOdom (α.map (· + h)) (x + h) = wordOdom α x := by
  induction α with
  | nil => simp [wordOdom_nil]
  | cons y β ih =>
    simp only [List.map_cons, wordOdom_cons, ih]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx, show y + h ≠ x + h from fun heq ↦ hyx (add_right_cancel heq)]

private lemma toppleOn_and_isLegalSeq_shift (h : Fin d → ℤ) (Λ : Finset (Fin d → ℤ))
    (η : (Fin d → ℤ) → ARWState) (ω : ARWStack (Fin d → ℤ)) (α : List (Fin d → ℤ)) :
    (∀ z, toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) α z =
      toppleOn (Λ.image (· + h)) ω η (α.map (· + h)) (z + h)) ∧
    (IsLegalSeq Λ (arwLatticeShift h ω) (latticeShift h η) α ↔
      IsLegalSeq (Λ.image (· + h)) ω η (α.map (· + h))) := by
  have hmem (z : Fin d → ℤ) : z + h ∈ Λ.image (· + h) ↔ z ∈ Λ :=
    ⟨fun hz ↦ by rcases Finset.mem_image.mp hz with ⟨u, hu, e⟩; exact (add_right_cancel e) ▸ hu,
     fun hz ↦ Finset.mem_image_of_mem _ hz⟩
  induction α with
  | nil =>
    refine ⟨fun z ↦ ?_, by simp⟩
    simp only [List.map_nil, toppleOn_nil, restrictConfig_apply, latticeShift_apply]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left hz, ite_eq_left ((hmem z).mpr hz)]
    · rw [ite_eq_right hz, ite_eq_right (mt (hmem z).mp hz)]
  | cons x β ih =>
    rcases ih with ⟨htop, hleg⟩
    have hs : (arwLatticeShift h ω).sleep x = ω.sleep (x + h) := funext fun _ ↦ rfl
    refine ⟨fun z ↦ ?_, by simp only [List.map_cons, isLegalSeq_cons, hleg, hmem, htop x]⟩
    simp only [List.map_cons, toppleOn_cons, restrictConfig_apply, wordOdom_map_add]
    by_cases hz : z ∈ Λ
    · rw [ite_eq_left hz, ite_eq_left ((hmem z).mpr hz)]
      cases h0 : flatInstr (ω.move (x + h)) (ω.sleep (x + h)) (wordOdom β x) with
      | sleep =>
        have hfs : flatInstr ((arwLatticeShift h ω).move x) ((arwLatticeShift h ω).sleep x)
            (wordOdom β x) = .sleep := by
          rw [flatInstr_eq_sleep_iff, hs]; exact (flatInstr_eq_sleep_iff _ _ _).mp h0
        rw [hfs, applyInstr_sleep, applyInstr_sleep, sleepTrans_apply, sleepTrans_apply]
        by_cases hzx : z = x
        · subst hzx; simp [htop z]
        · simp [hzx, show z + h ≠ x + h from fun e ↦ hzx (add_right_cancel e), htop z]
      | move y =>
        have hfm : flatInstr ((arwLatticeShift h ω).move x) ((arwLatticeShift h ω).sleep x)
            (wordOdom β x) = .move (y - h) := by
          rcases (flatInstr_eq_move_iff _ _ _ _).mp h0 with ⟨hge, hy⟩
          rw [flatInstr_eq_move_iff, hs]; exact ⟨hge, by simp [arwLatticeShift_move, hy]⟩
        rw [hfm, applyInstr_move, applyInstr_move, moveTrans_apply, moveTrans_apply]
        have hzx_iff : z = x ↔ z + h = x + h := ⟨fun e ↦ e ▸ rfl, add_right_cancel⟩
        have hzy_iff : z = y - h ↔ z + h = y := ⟨fun e ↦ by simp [e], eq_sub_of_add_eq⟩
        have h1 : (if z = x then (toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) β x).subActive
            else toppleOn Λ (arwLatticeShift h ω) (latticeShift h η) β z) =
            if z + h = x + h then
              (toppleOn (Λ.image (· + h)) ω η (β.map (· + h)) (x + h)).subActive
            else toppleOn (Λ.image (· + h)) ω η (β.map (· + h)) (z + h) := by
          by_cases e : z = x
          · rw [ite_eq_left e, ite_eq_left (hzx_iff.mp e), htop x]
          · rw [ite_eq_right e, ite_eq_right (mt hzx_iff.mpr e), htop z]
        by_cases e2 : z = y - h
        · rw [ite_eq_left e2, ite_eq_left (hzy_iff.mp e2)]; rw [e2, sub_add_cancel] at h1
          exact congrArg ARWState.addActive h1
        · rw [ite_eq_right e2, ite_eq_right (mt hzy_iff.mpr e2), h1]
    · rw [ite_eq_right hz, ite_eq_right (mt (hmem z).mp hz)]

private lemma iSup_wordOdom_shift (h : Fin d → ℤ) (Λ : Finset (Fin d → ℤ))
    (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) (F : ℕ → ℕ∞) :
    (⨆ (α : List (Fin d → ℤ))
        (_ : IsLegalSeq Λ (arwLatticeShift h ω) (initConfig (latticeShift h η₀)) α),
        F (wordOdom α x)) =
      ⨆ (β : List (Fin d → ℤ)) (_ : IsLegalSeq (Λ.image (· + h)) ω (initConfig η₀) β),
        F (wordOdom β (x + h)) := by
  have hinit : initConfig (latticeShift h η₀) = latticeShift h (initConfig η₀) := rfl
  rw [hinit]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_) (iSup₂_le fun β hβ ↦ ?_)
  · rw [← wordOdom_map_add h α x]
    exact le_iSup₂ (f := fun γ _ ↦ F (wordOdom γ (x + h))) (α.map (· + h))
      ((toppleOn_and_isLegalSeq_shift h Λ (initConfig η₀) ω α).2.mp hα)
  · let α := β.map (· - h)
    have hmap : α.map (· + h) = β := by simp [α, List.map_map, Function.comp_def]
    rw [show wordOdom β (x + h) = wordOdom α x by rw [← hmap, wordOdom_map_add]]
    exact le_iSup₂ (f := fun γ _ ↦ F (wordOdom γ x)) α
      ((toppleOn_and_isLegalSeq_shift h Λ (initConfig η₀) ω α).2.mpr (hmap ▸ hβ))

/-- Translation equivariance of finite-volume `leastActionFlatOdometer`. -/
theorem leastActionFlatOdometer_shift (h : Fin d → ℤ) (Λ : Finset (Fin d → ℤ))
    (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    leastActionFlatOdometer Λ (initConfig (latticeShift h η₀)) (arwLatticeShift h ω) x =
      leastActionFlatOdometer (Λ.image (· + h)) (initConfig η₀) ω (x + h) :=
  iSup_wordOdom_shift h Λ η₀ ω x (fun n ↦ (n : ℕ∞))

private lemma finset_image_sub_add (h : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) :
    (Λ.image (· - h)).image (· + h) = Λ := by
  ext z; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, e⟩ ↦ by rw [sub_add_cancel] at e; exact e ▸ hu,
    fun hz ↦ ⟨z - h, ⟨z, hz, rfl⟩, sub_add_cancel z h⟩⟩

/-- Translation equivariance of `infiniteFlatOdometer`. -/
theorem infiniteFlatOdometer_shift (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteFlatOdometer d (latticeShift h η₀) (arwLatticeShift h ω) x =
      infiniteFlatOdometer d η₀ ω (x + h) := by
  rw [infiniteFlatOdometer_eq_iSup_finset, infiniteFlatOdometer_eq_iSup_finset]
  refine le_antisymm (iSup_le fun Λ ↦ ?_) (iSup_le fun Λ ↦ ?_)
  · rw [leastActionFlatOdometer_shift]
    exact le_iSup (fun Γ ↦ leastActionFlatOdometer Γ (initConfig η₀) ω (x + h)) (Λ.image (· + h))
  · rw [← finset_image_sub_add h Λ, ← leastActionFlatOdometer_shift]
    exact le_iSup (fun Γ ↦ leastActionFlatOdometer Γ (initConfig (latticeShift h η₀))
      (arwLatticeShift h ω) x) (Λ.image (· - h))

/-- Translation equivariance of `infiniteMoveOdometer`. -/
theorem infiniteMoveOdometer_shift (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d (latticeShift h η₀) (arwLatticeShift h ω) x =
      infiniteMoveOdometer d η₀ ω (x + h) := by
  have hsh (Λ : Finset (Fin d → ℤ)) :
      leastActionMoveOdometer Λ (initConfig (latticeShift h η₀)) (arwLatticeShift h ω) x =
        leastActionMoveOdometer (Λ.image (· + h)) (initConfig η₀) ω (x + h) := by
    have hs : (arwLatticeShift h ω).sleep x = ω.sleep (x + h) := funext fun _ ↦ rfl
    rw [leastActionMoveOdometer_def, leastActionMoveOdometer_def, hs]
    exact iSup_wordOdom_shift h Λ η₀ ω x (fun n ↦ (blockIndex (ω.sleep (x + h)) n : ℕ∞))
  rw [infiniteMoveOdometer_eq_iSup_finset, infiniteMoveOdometer_eq_iSup_finset]
  refine le_antisymm (iSup_le fun Λ ↦ ?_) (iSup_le fun Λ ↦ ?_)
  · rw [hsh]
    exact le_iSup (fun Γ ↦ leastActionMoveOdometer Γ (initConfig η₀) ω (x + h)) (Λ.image (· + h))
  · rw [← finset_image_sub_add h Λ, ← hsh]
    exact le_iSup (fun Γ ↦ leastActionMoveOdometer Γ (initConfig (latticeShift h η₀))
      (arwLatticeShift h ω) x) (Λ.image (· - h))

/-- The infinite-volume movement odometer is bounded above by the flat odometer. -/
theorem infiniteMoveOdometer_le_infiniteFlatOdometer (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d η₀ ω x ≤ infiniteFlatOdometer d η₀ ω x :=
  iSup_mono fun _ ↦ iSup₂_le fun α hα ↦
    (ENat.natCast_le_natCast.mpr ((le_blockStart (ω.sleep x) _).trans
      (blockStart_blockIndex_le (ω.sleep x) (wordOdom α x)))).trans
      (le_iSup₂ (f := fun β _ ↦ (wordOdom β x : ℕ∞)) α hα)

/-- The infinite-volume movement odometer is `⊤` iff the flat odometer is `⊤`. -/
theorem infiniteMoveOdometer_eq_top_iff_infiniteFlatOdometer_eq_top (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d η₀ ω x = ⊤ ↔ infiniteFlatOdometer d η₀ ω x = ⊤ := by
  refine ⟨fun hm ↦ top_le_iff.mp (hm ▸ infiniteMoveOdometer_le_infiniteFlatOdometer η₀ ω x),
    fun hf ↦ by_contra fun hne ↦ ?_⟩
  let M := (infiniteMoveOdometer d η₀ ω x).toNat
  have hM : infiniteMoveOdometer d η₀ ω x = (M : ℕ∞) := (ENat.natCast_toNat hne).symm
  have hbd : infiniteFlatOdometer d η₀ ω x ≤ (blockStart (ω.sleep x) (M + 1) : ℕ∞) :=
    iSup_le fun N ↦ iSup₂_le fun α hα ↦ by
      have hbi_le : blockIndex (ω.sleep x) (wordOdom α x) ≤ M := ENat.natCast_le_natCast.mp <| by
        rw [← hM]
        exact (le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα).trans
          (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω x) N)
      exact ENat.natCast_le_natCast.mpr (le_trans
        (Nat.le_of_lt (lt_blockStart_blockIndex_succ (ω.sleep x) (wordOdom α x)))
        ((blockStart_strictMono (ω.sleep x)).monotone (Nat.succ_le_succ hbi_le)))
  rw [hf] at hbd; exact absurd (top_le_iff.mp hbd) (ENat.natCast_ne_top _)

/-- The infinite-volume movement odometer is finite iff the flat odometer is finite. -/
theorem infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) (x : Fin d → ℤ) :
    infiniteMoveOdometer d η₀ ω x < ⊤ ↔ infiniteFlatOdometer d η₀ ω x < ⊤ := by
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top]
  exact not_iff_not.mpr (infiniteMoveOdometer_eq_top_iff_infiniteFlatOdometer_eq_top η₀ ω x)

/-- When `infiniteFlatOdometer d η₀ ω x < ⊤`, the monotone box odometers attain it eventually. -/
theorem exists_leastActionFlatOdometer_eq_of_lt_top {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {x : Fin d → ℤ} (hfin : infiniteFlatOdometer d η₀ ω x < ⊤) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x =
        infiniteFlatOdometer d η₀ ω x := by
  generalize hUdef : (infiniteFlatOdometer d η₀ ω x).toNat = U
  have hU : infiniteFlatOdometer d η₀ ω x = (U : ℕ∞) := hUdef ▸ (ENat.natCast_toNat hfin.ne).symm
  cases U with
  | zero =>
    exact ⟨0, fun N _ ↦ le_antisymm
      (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η₀) ω x) N)
      (by rw [hU]; exact zero_le)⟩
  | succ u =>
    have hex : ∃ N₀ : ℕ, ((u + 1 : ℕ) : ℕ∞) ≤
        leastActionFlatOdometer (latticeBox d N₀) (initConfig η₀) ω x := by
      by_contra hno; push Not at hno
      have hle : infiniteFlatOdometer d η₀ ω x ≤ (u : ℕ∞) := iSup_le fun N ↦ by
        have hlt := hno N
        cases hv : leastActionFlatOdometer (latticeBox d N) (initConfig η₀) ω x with
        | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
        | coe m =>
          rw [hv, ENat.natCast_lt_natCast] at hlt
          exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hlt)
      rw [hU, ENat.natCast_le_natCast] at hle; omega
    rcases hex with ⟨N₀, hN₀⟩
    exact ⟨N₀, fun N hN ↦ le_antisymm
      (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η₀) ω x) N)
      (by rw [hU]; exact hN₀.trans (leastActionFlatOdometer_mono (latticeBox_mono hN)
        (restrictConfig_mono (latticeBox_mono hN) le_rfl) ω x))⟩

/-- When `infiniteFlatOdometer d η₀ ω x < ⊤`, the movement odometer equals `blockIndex` of the
flat odometer. -/
theorem infiniteMoveOdometer_toNat_eq_blockIndex {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {x : Fin d → ℤ} (hfin : infiniteFlatOdometer d η₀ ω x < ⊤) :
    (infiniteMoveOdometer d η₀ ω x).toNat =
      blockIndex (ω.sleep x) (infiniteFlatOdometer d η₀ ω x).toNat := by
  let U := (infiniteFlatOdometer d η₀ ω x).toNat
  have hU : infiniteFlatOdometer d η₀ ω x = (U : ℕ∞) := (ENat.natCast_toNat hfin.ne).symm
  have hM_eq : infiniteMoveOdometer d η₀ ω x = (blockIndex (ω.sleep x) U : ℕ∞) := by
    refine le_antisymm (iSup_le fun N ↦ iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr
      (blockIndex_mono (ω.sleep x) (ENat.natCast_le_natCast.mp <| by
        rw [← hU]
        exact (le_iSup₂ (f := fun β _ ↦ (wordOdom β x : ℕ∞)) α hα).trans
          (le_iSup (fun n ↦ leastActionFlatOdometer (latticeBox d n) (initConfig η₀) ω x) N)))) ?_
    cases hU0 : U with
    | zero => rw [blockIndex_zero]; exact zero_le
    | succ u =>
      rcases exists_leastActionFlatOdometer_eq_of_lt_top hfin with ⟨N₀, hN₀⟩
      have hEqN : leastActionFlatOdometer (latticeBox d N₀) (initConfig η₀) ω x =
          ((u + 1 : ℕ) : ℕ∞) := by rw [hN₀ N₀ le_rfl, hU, hU0]
      have hexα : ∃ α : List (Fin d → ℤ), IsLegalSeq (latticeBox d N₀) ω (initConfig η₀) α ∧
          u + 1 ≤ wordOdom α x := by
        by_contra hno; push Not at hno
        have hle : leastActionFlatOdometer (latticeBox d N₀) (initConfig η₀) ω x ≤ (u : ℕ∞) :=
          iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (hno α hα))
        rw [hEqN, ENat.natCast_le_natCast] at hle; omega
      rcases hexα with ⟨α, hα, hαu⟩
      exact (ENat.natCast_le_natCast.mpr (blockIndex_mono (ω.sleep x) hαu)).trans <|
        (le_iSup₂ (f := fun β _ ↦ (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞)) α hα).trans
          (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω x) N₀)
  rw [hM_eq]; rfl

section JointMeasurability

private def extendFinsetConfig (Λ : Finset (Fin d → ℤ)) (f : ↥Λ → ℕ) : (Fin d → ℤ) → ℕ :=
  fun z ↦ if hz : z ∈ Λ then f ⟨z, hz⟩ else 0

private lemma measurable_of_finset_config {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (Λ : Finset (Fin d → ℤ))
    (F : ((Fin d → ℤ) → ℕ) → ARWStack (Fin d → ℤ) → α)
    (hdep : ∀ η₁ η₂ ω, (∀ z ∈ Λ, η₁ z = η₂ z) → F η₁ ω = F η₂ ω)
    (hmeas : ∀ η, Measurable (fun ω ↦ F η ω)) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ F q.1 q.2) := fun s _ ↦ by
  rw [show (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ F q.1 q.2) ⁻¹' s =
      ⋃ f : ↥Λ → ℕ,
        ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ Λ.restrict q.1) ⁻¹' {f}) ∩
          ((fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
              F (extendFinsetConfig Λ f) q.2) ⁻¹' s) by
    ext ⟨η, ω⟩; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_singleton_iff]
    refine ⟨fun h ↦ ⟨Λ.restrict η, rfl, ?_⟩, fun ⟨f, hf, hs⟩ ↦ ?_⟩
    · rwa [hdep (extendFinsetConfig Λ (Λ.restrict η)) η ω fun z hz ↦ by
        simp [extendFinsetConfig, Finset.restrict, hz]]
    · rwa [← hdep (extendFinsetConfig Λ f) η ω fun z hz ↦ by
        simp [extendFinsetConfig, hz, ← hf, Finset.restrict]]]
  exact MeasurableSet.iUnion fun f ↦
    (((Finset.measurable_restrict Λ).comp measurable_fst) (measurableSet_singleton f)).inter
      (((hmeas (extendFinsetConfig Λ f)).comp measurable_snd) MeasurableSet.of_discrete)

private lemma isLegalSeq_congr_init {Λ : Finset (Fin d → ℤ)} {η₁ η₂ : (Fin d → ℤ) → ℕ}
    (h : ∀ z ∈ Λ, η₁ z = η₂ z) (ω : ARWStack (Fin d → ℤ)) (α : List (Fin d → ℤ)) :
    IsLegalSeq Λ ω (initConfig η₁) α ↔ IsLegalSeq Λ ω (initConfig η₂) α := by
  have hr : restrictConfig Λ (initConfig η₁) = restrictConfig Λ (initConfig η₂) := by
    ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, initConfig_apply, hz, h]
  rw [← isLegalSeq_restrictConfig Λ ω (initConfig η₁) α, hr, isLegalSeq_restrictConfig]

private lemma toppleOn_congr_init {Λ : Finset (Fin d → ℤ)} {η₁ η₂ : (Fin d → ℤ) → ℕ}
    (h : ∀ z ∈ Λ, η₁ z = η₂ z) (ω : ARWStack (Fin d → ℤ)) (α : List (Fin d → ℤ)) :
    toppleOn Λ ω (initConfig η₁) α = toppleOn Λ ω (initConfig η₂) α := by
  have hr : restrictConfig Λ (initConfig η₁) = restrictConfig Λ (initConfig η₂) := by
    ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, initConfig_apply, hz, h]
  rw [← toppleOn_restrictConfig Λ ω (initConfig η₁) α, hr, toppleOn_restrictConfig]

/-- Joint measurability of `leastActionFlatOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_leastActionFlatOdometer_prod (Λ : Finset (Fin d → ℤ))
    (x : Fin d → ℤ) : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      leastActionFlatOdometer Λ (initConfig q.1) q.2 x) :=
  measurable_of_finset_config Λ (fun η ω ↦ leastActionFlatOdometer Λ (initConfig η) ω x)
    (fun _ _ _ h ↦ by simp only [leastActionFlatOdometer_def, isLegalSeq_congr_init h])
    (fun η ↦ measurable_leastActionFlatOdometer Λ (initConfig η) x)

/-- Joint measurability of `leastActionMoveOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_leastActionMoveOdometer_prod (Λ : Finset (Fin d → ℤ))
    (x : Fin d → ℤ) : Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      leastActionMoveOdometer Λ (initConfig q.1) q.2 x) :=
  measurable_of_finset_config Λ (fun η ω ↦ leastActionMoveOdometer Λ (initConfig η) ω x)
    (fun _ _ _ h ↦ by simp only [leastActionMoveOdometer_def, isLegalSeq_congr_init h])
    (fun η ↦ measurable_leastActionMoveOdometer Λ (initConfig η) x)

/-- Joint measurability of `flatOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_flatOdometer_prod (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ flatOdometer Λ q.1 q.2 x) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_leastActionFlatOdometer_prod Λ x)

/-- Joint measurability of `moveOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_moveOdometer_prod (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ moveOdometer Λ q.1 q.2 x) :=
  (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_leastActionMoveOdometer_prod Λ x)

/-- Joint measurability of `sleepField` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_sleepField_prod (Λ : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ sleepField Λ q.1 q.2 x) :=
  measurable_of_finset_config Λ (fun η ω ↦ sleepField Λ η ω x) (fun η₁ η₂ ω h ↦ by
    have hstab_iff : StabilizesOn Λ ω (initConfig η₁) ↔ StabilizesOn Λ ω (initConfig η₂) := by
      simp only [stabilizesOn_iff, isStabilizingSeq_iff, isLegalSeq_congr_init h,
        toppleOn_congr_init h]
    by_cases hs : StabilizesOn Λ ω (initConfig η₁)
    · rcases hs with ⟨α, hα⟩
      have hα₂ : IsStabilizingSeq Λ ω (initConfig η₂) α := by
        rw [isStabilizingSeq_iff] at hα ⊢
        exact ⟨(isLegalSeq_congr_init h ω α).mp hα.1, by rw [← toppleOn_congr_init h]; exact hα.2⟩
      rw [sleepField_eq_of_isStabilizingSeq hα x, sleepField_eq_of_isStabilizingSeq hα₂ x,
        toppleOn_congr_init h]
    · rw [sleepField_of_not_stabilizesOn hs x,
        sleepField_of_not_stabilizesOn (mt hstab_iff.mpr hs) x])
    (fun η ↦ measurable_sleepField Λ η x)

/-- Joint measurability of `totalSleepingCount` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_totalSleepingCount_prod (Λ : Finset (Fin d → ℤ)) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      totalSleepingCount Λ q.1 q.2) := by
  have hfun : (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦ totalSleepingCount Λ q.1 q.2) =
      fun q ↦ ∑ x ∈ Λ, sleepField Λ q.1 q.2 x := funext fun q ↦ totalSleepingCount_def Λ q.1 q.2
  rw [hfun]; exact Finset.measurable_sum Λ fun x _ ↦ measurable_sleepField_prod Λ x

private lemma measurable_iSup_enat {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℕ∞}
    (hf : ∀ n, Measurable (f n)) : Measurable (fun ω ↦ ⨆ n, f n ω) := by
  intro s _
  have hle (k : ℕ) : MeasurableSet {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} := by
    have heq : {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} = ⋃ n : ℕ, {ω | (k : ℕ∞) ≤ f n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hk ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (le_iSup (fun m ↦ f m ω) n)⟩
      cases k with
      | zero => exact ⟨0, bot_le⟩
      | succ m =>
        by_contra hno; push Not at hno
        have hbd : (⨆ n, f n ω) ≤ (m : ℕ∞) := iSup_le fun n ↦ by
          have hlt := hno n
          cases hv : f n ω with
          | top => rw [hv] at hlt; exact absurd hlt (not_lt.mpr le_top)
          | coe r =>
            rw [hv, ENat.natCast_lt_natCast] at hlt
            exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hlt)
        exact absurd (ENat.natCast_le_natCast.mp (hk.trans hbd)) (by omega)
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦
      hf n (MeasurableSet.of_discrete : MeasurableSet {a | (k : ℕ∞) ≤ a})
  have hsing : ∀ a : ℕ∞, MeasurableSet {ω | (⨆ n, f n ω) = a} := fun a ↦ match a with
    | ⊤ => by
      have heq : {ω | (⨆ n, f n ω) = ⊤} = ⋂ k : ℕ, {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun ht k ↦ ht ▸ le_top, fun hall ↦ by
          cases hv : ⨆ n, f n ω with
          | top => rfl
          | coe r => have := hall (r + 1); rw [hv, ENat.natCast_le_natCast] at this; omega⟩
      rw [heq]; exact MeasurableSet.iInter hle
    | (k : ℕ) => by
      have heq : {ω | (⨆ n, f n ω) = (k : ℕ∞)} =
          {ω | (k : ℕ∞) ≤ ⨆ n, f n ω} \ {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ⨆ n, f n ω} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        cases hv : ⨆ n, f n ω with
        | top => simp
        | coe r => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
      rw [heq]; exact (hle k).diff (hle (k + 1))
  rw [show (fun ω ↦ ⨆ n, f n ω) ⁻¹' s = ⋃ a : {a // a ∈ s}, {ω | (⨆ n, f n ω) = a.val} by
    ext ω; simp]
  exact MeasurableSet.iUnion fun a ↦ hsing a.val

/-- Joint measurability of `infiniteFlatOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_infiniteFlatOdometer (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      infiniteFlatOdometer d q.1 q.2 x) :=
  measurable_iSup_enat fun N ↦ measurable_leastActionFlatOdometer_prod (latticeBox d N) x

/-- Joint measurability of `infiniteMoveOdometer` on `((Fin d → ℤ) → ℕ) × ARWStack`. -/
@[fun_prop] theorem measurable_infiniteMoveOdometer (x : Fin d → ℤ) :
    Measurable (fun q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) ↦
      infiniteMoveOdometer d q.1 q.2 x) :=
  measurable_iSup_enat fun N ↦ measurable_leastActionMoveOdometer_prod (latticeBox d N) x

end JointMeasurability

end InfiniteOdometers

/-! ### 3. Activity, local fixation, neighbor propagation, and origin visits -/

section ActivityAndPropagation

variable {d : ℕ}

/-- The pair `(η₀, ω)` stays active on `ℤ^d` if every site has infinite movement odometer. -/
def StaysActive (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x = ⊤

/-- Logical characterization of `StaysActive`. -/
theorem staysActive_iff (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    StaysActive d η₀ ω ↔ ∀ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x = ⊤ := Iff.rfl

/-- The pair `(η₀, ω)` fixates locally on `ℤ^d` if every site has finite movement odometer. -/
def FixatesLocally (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x < ⊤

/-- Logical characterization of `FixatesLocally`. -/
theorem fixatesLocally_iff (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocally d η₀ ω ↔ ∀ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x < ⊤ := Iff.rfl

/-- `StaysActive` expressed in terms of `infiniteFlatOdometer`. -/
theorem staysActive_iff_infiniteFlatOdometer (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    StaysActive d η₀ ω ↔ ∀ x : Fin d → ℤ, infiniteFlatOdometer d η₀ ω x = ⊤ :=
  forall_congr' fun x ↦ infiniteMoveOdometer_eq_top_iff_infiniteFlatOdometer_eq_top η₀ ω x

/-- `FixatesLocally` expressed in terms of `infiniteFlatOdometer`. -/
theorem fixatesLocally_iff_infiniteFlatOdometer (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocally d η₀ ω ↔ ∀ x : Fin d → ℤ, infiniteFlatOdometer d η₀ ω x < ⊤ :=
  forall_congr' fun x ↦ infiniteMoveOdometer_lt_top_iff_infiniteFlatOdometer_lt_top η₀ ω x

/-- `StaysActive` is monotone in the initial configuration `η₀`. -/
theorem StaysActive.mono {η₁ η₂ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hact : StaysActive d η₁ ω) (hle : η₁ ≤ η₂) : StaysActive d η₂ ω := fun x ↦
  top_le_iff.mp (hact x ▸ infiniteMoveOdometer_mono hle ω x)

/-- `FixatesLocally` is antitone in the initial configuration `η₀`. -/
theorem FixatesLocally.anti {η₁ η₂ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (hfix : FixatesLocally d η₂ ω) (hle : η₁ ≤ η₂) : FixatesLocally d η₁ ω := fun x ↦
  lt_of_le_of_lt (infiniteMoveOdometer_mono hle ω x) (hfix x)

/-- A configuration cannot both stay active and fixate locally. -/
theorem not_staysActive_and_fixatesLocally (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ)) :
    ¬ (StaysActive d η₀ ω ∧ FixatesLocally d η₀ ω) := fun ⟨hact, hfix⟩ ↦ (hfix 0).ne (hact 0)

/-- The empty initial configuration `0` fixates locally for every stack `ω`. -/
theorem fixatesLocally_zero (ω : ARWStack (Fin d → ℤ)) : FixatesLocally d 0 ω := fun x ↦ by
  have hzero : infiniteMoveOdometer d 0 ω x = 0 := le_antisymm (iSup_le fun N ↦ by
    have hstab : IsStabilizingSeq (latticeBox d N) ω (initConfig 0) [] :=
      ⟨trivial, fun z _ ↦ by simp [toppleOn_nil, restrictConfig_apply]⟩
    rw [leastActionMoveOdometer_eq_of_isStabilizingSeq hstab x, wordOdom_nil, blockIndex_zero]
    exact le_rfl) bot_le
  rw [hzero]; exact ENat.natCast_lt_top 0

/-- `StaysActive` is invariant under diagonal lattice shifts. -/
theorem staysActive_shift_iff (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    StaysActive d (latticeShift h η₀) (arwLatticeShift h ω) ↔ StaysActive d η₀ ω := by
  simp only [staysActive_iff, infiniteMoveOdometer_shift]
  exact ⟨fun H x ↦ by simpa [sub_add_cancel] using H (x - h), fun H x ↦ H (x + h)⟩

/-- `FixatesLocally` is invariant under diagonal lattice shifts. -/
theorem fixatesLocally_shift_iff (h : Fin d → ℤ) (η₀ : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    FixatesLocally d (latticeShift h η₀) (arwLatticeShift h ω) ↔ FixatesLocally d η₀ ω := by
  simp only [fixatesLocally_iff, infiniteMoveOdometer_shift]
  exact ⟨fun H x ↦ by simpa [sub_add_cancel] using H (x - h), fun H x ↦ H (x + h)⟩

/-- The activity event is jointly measurable on `((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)`. -/
theorem measurableSet_staysActive (d : ℕ) :
    MeasurableSet {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) | StaysActive d q.1 q.2} := by
  rw [show {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) | StaysActive d q.1 q.2} =
      ⋂ x : Fin d → ℤ, (fun q ↦ infiniteMoveOdometer d q.1 q.2 x) ⁻¹' {⊤} by
    ext q; simp [staysActive_iff]]
  exact MeasurableSet.iInter fun x ↦ measurable_infiniteMoveOdometer x (measurableSet_singleton ⊤)

/-- The local-fixation event is jointly measurable on `((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)`. -/
theorem measurableSet_fixatesLocally (d : ℕ) :
    MeasurableSet {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) | FixatesLocally d q.1 q.2} := by
  rw [show {q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) | FixatesLocally d q.1 q.2} =
      ⋂ x : Fin d → ℤ, (fun q ↦ infiniteMoveOdometer d q.1 q.2 x) ⁻¹' {a : ℕ∞ | a < ⊤} by
    ext q; simp [fixatesLocally_iff]]
  exact MeasurableSet.iInter fun x ↦ measurable_infiniteMoveOdometer x MeasurableSet.of_discrete

private lemma wordOdom_replicate_self {V : Type*} [DecidableEq V] (n : ℕ) (y : V) :
    wordOdom (List.replicate n y) y = n := by
  induction n with | zero => simp [wordOdom_nil] | succ n ih => rw [List.replicate_succ,
    wordOdom_cons_self, ih]

private lemma exists_legal_ge_of_particleCount_ge_two {V : Type*} [DecidableEq V]
    {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ℕ} {y : V} (hy : y ∈ Λ) :
    ∀ (k : ℕ) (α : List V), IsLegalSeq Λ ω (initConfig η₀) α →
      k + 1 ≤ (toppleOn Λ ω (initConfig η₀) α y).particleCount →
      ∃ β : List V, IsLegalSeq Λ ω (initConfig η₀) β ∧
        blockIndex (ω.sleep y) (wordOdom α y) + k ≤ blockIndex (ω.sleep y) (wordOdom β y) := by
  intro k; induction k with
  | zero => intro α hα _; exact ⟨α, hα, le_rfl⟩
  | succ k ih =>
    intro α hα hpc
    have hy_act : (toppleOn Λ ω (initConfig η₀) α y).IsActive := by
      cases hst : toppleOn Λ ω (initConfig η₀) α y with
      | zero | sleepy => rw [hst] at hpc; simp at hpc
      | active _ => rfl
    let m := blockIndex (ω.sleep y) (wordOdom α y)
    let r := blockStart (ω.sleep y) (m + 1) - wordOdom α y
    have hlt_bs : wordOdom α y < blockStart (ω.sleep y) (m + 1) :=
      lt_blockStart_blockIndex_succ (ω.sleep y) (wordOdom α y)
    have hbs := blockStart_succ (ω.sleep y) m
    have hrun : ∀ t : ℕ, t < r → IsLegalSeq Λ ω (initConfig η₀) (List.replicate t y ++ α) ∧
        toppleOn Λ ω (initConfig η₀) (List.replicate t y ++ α) y =
          toppleOn Λ ω (initConfig η₀) α y := by
      intro t; induction t with
      | zero => intro _; exact ⟨hα, rfl⟩
      | succ t iht =>
        intro ht; rcases iht (Nat.lt_of_succ_lt ht) with ⟨hlegt, heqt⟩
        have hwod : wordOdom (List.replicate t y ++ α) y = wordOdom α y + t := by
          rw [wordOdom_append, wordOdom_replicate_self, Nat.add_comm]
        have hbi_eq : blockIndex (ω.sleep y) (wordOdom (List.replicate t y ++ α) y) = m :=
          blockIndex_eq_iff.mpr ⟨(blockStart_blockIndex_le _ _).trans (by omega), by omega⟩
        have hsleep : flatInstr (ω.move y) (ω.sleep y) (wordOdom (List.replicate t y ++ α) y) =
            .sleep := (flatInstr_eq_sleep_iff _ _ _).mpr (by rw [hbi_eq]; omega)
        refine ⟨by rw [List.replicate_succ, List.cons_append, isLegalSeq_cons]
                   exact ⟨hlegt, hy, heqt ▸ hy_act⟩, ?_⟩
        rw [List.replicate_succ, List.cons_append, toppleOn_cons, hsleep, applyInstr_sleep,
          restrictConfig_apply, ite_eq_left hy, sleepTrans_of_two_le (by rw [heqt]; omega), heqt]
    rcases hrun (r - 1) (Nat.sub_lt (by omega) Nat.zero_lt_one) with ⟨hleg_prev, heq_prev⟩
    have hwod_prev : wordOdom (List.replicate (r - 1) y ++ α) y =
        blockStart (ω.sleep y) m + ω.sleep y m := by
      rw [wordOdom_append, wordOdom_replicate_self]; omega
    have hmove : flatInstr (ω.move y) (ω.sleep y) (wordOdom (List.replicate (r - 1) y ++ α) y) =
        .move (ω.move y m) := hwod_prev ▸ flatInstr_blockStart_add_eq_move (ω.move y) (ω.sleep y) m
    let α' := y :: (List.replicate (r - 1) y ++ α)
    have hbi' : blockIndex (ω.sleep y) (wordOdom α' y) = m + 1 := by
      rw [show wordOdom α' y = blockStart (ω.sleep y) (m + 1) by
        simp only [α', wordOdom_cons_self, hwod_prev]; omega, blockIndex_blockStart]
    have hpc' : k + 1 ≤ (toppleOn Λ ω (initConfig η₀) α' y).particleCount := by
      have hact_prev : (toppleOn Λ ω (initConfig η₀) (List.replicate (r - 1) y ++ α) y).IsActive :=
        heq_prev ▸ hy_act
      rw [show toppleOn Λ ω (initConfig η₀) α' y = moveTrans y (ω.move y m)
          (toppleOn Λ ω (initConfig η₀) (List.replicate (r - 1) y ++ α)) y by
        simp only [α', toppleOn_cons, hmove, applyInstr_move, restrictConfig_apply, ite_eq_left hy]]
      by_cases hself : ω.move y m = y
      · rw [hself, moveTrans_self_of_isActive hact_prev, heq_prev]; omega
      · rw [moveTrans_apply_self (Ne.symm hself), ARWState.particleCount_subActive hact_prev,
          heq_prev]; omega
    rcases ih α' ⟨hleg_prev, hy, heq_prev ▸ hy_act⟩ hpc' with ⟨β, hβ, hβ_le⟩
    exact ⟨β, hβ, by rw [hbi'] at hβ_le; omega⟩

/-- Propagation of infinite movement odometer: if `stepCount ω.move x y → ∞` and
`infiniteMoveOdometer d η₀ ω x = ⊤`, then `infiniteMoveOdometer d η₀ ω y = ⊤`. -/
theorem infiniteMoveOdometer_eq_top_of_tendsto_stepCount {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} {x y : Fin d → ℤ}
    (htend : Tendsto (stepCount ω.move x y) atTop atTop)
    (hx : infiniteMoveOdometer d η₀ ω x = ⊤) : infiniteMoveOdometer d η₀ ω y = ⊤ := by
  by_contra hy_ne
  let B := (infiniteMoveOdometer d η₀ ω y).toNat
  have hB : infiniteMoveOdometer d η₀ ω y = (B : ℕ∞) := (ENat.natCast_toNat hy_ne).symm
  obtain ⟨M, hM⟩ := (tendsto_stepCount_iff_forall_exists ω x y).mp htend (B + 1)
  have hex : ∃ (N : ℕ) (α : List (Fin d → ℤ)), IsLegalSeq (latticeBox d N) ω (initConfig η₀) α ∧
      x ∈ latticeBox d N ∧ y ∈ latticeBox d N ∧ M ≤ blockIndex (ω.sleep x) (wordOdom α x) := by
    by_contra hno; push Not at hno
    let R := max (siteInfNorm x) (siteInfNorm y)
    have hle : infiniteMoveOdometer d η₀ ω x ≤ (M : ℕ∞) := iSup_le fun N ↦ by
      have hsub := latticeBox_mono (d := d) (le_max_left N R)
      refine (leastActionMoveOdometer_mono hsub (restrictConfig_mono hsub le_rfl) ω x).trans <|
        iSup₂_le fun α hα ↦ ENat.natCast_le_natCast.mpr (le_of_lt (hno (max N R) α hα
          (mem_latticeBox_iff.mpr ((le_max_left _ _).trans (le_max_right N R)))
          (mem_latticeBox_iff.mpr ((le_max_right _ _).trans (le_max_right N R)))))
    rw [hx] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
  rcases hex with ⟨N, α, hα, hxN, hyN, hαM⟩
  have hbal := particleCount_toppleOn_mass_balance hα hyN
  have hstep_le : stepCount ω.move x y (blockIndex (ω.sleep x) (wordOdom α x)) ≤
      ∑ u ∈ latticeBox d N, stepCount ω.move u y (blockIndex (ω.sleep u) (wordOdom α u)) :=
    Finset.single_le_sum (f := fun u ↦ stepCount ω.move u y (blockIndex (ω.sleep u) (wordOdom α u)))
      (fun _ _ ↦ Nat.zero_le _) hxN
  have hstep_gt : B + 1 < stepCount ω.move x y (blockIndex (ω.sleep x) (wordOdom α x)) :=
    lt_of_lt_of_le hM (stepCount_mono ω.move x y hαM)
  have hbi_le (γ : List (Fin d → ℤ)) (hγ : IsLegalSeq (latticeBox d N) ω (initConfig η₀) γ) :
      blockIndex (ω.sleep y) (wordOdom γ y) ≤ B := ENat.natCast_le_natCast.mp <| by
    rw [← hB]
    exact (le_iSup₂ (f := fun δ _ ↦ (blockIndex (ω.sleep y) (wordOdom δ y) : ℕ∞)) γ hγ).trans
      (le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω y) N)
  have hbi_y := hbi_le α hα
  rcases exists_legal_ge_of_particleCount_ge_two hyN
      (B + 1 - blockIndex (ω.sleep y) (wordOdom α y)) α hα (by omega) with ⟨β, hβ, hβ_le⟩
  have hβ_B := hbi_le β hβ; omega

private lemma lattice_step_connected {P : (Fin d → ℤ) → Prop}
    (hstep : ∀ x y, y ∈ latticeNeighbors d x → P x → P y) {x : Fin d → ℤ} (hx : P x)
    (y : Fin d → ℤ) : P y := by
  have hcoord : ∀ (k : ℕ), k ≤ d → ∀ (z : Fin d → ℤ),
      (∀ i : Fin d, k ≤ i.val → z i = x i) → P z := by
    intro k; induction k with
    | zero => intro _ z hz; exact (funext fun i ↦ hz i (Nat.zero_le _) : z = x) ▸ hx
    | succ k ih =>
      intro hk z hz
      let i₀ : Fin d := ⟨k, hk⟩; let w : Fin d → ℤ := Function.update z i₀ (x i₀)
      have hw : P w := ih (Nat.le_of_succ_le hk) w fun i hi ↦ by
        by_cases hEq : i = i₀
        · subst hEq; simp [w]
        · have hne : i.val ≠ k := fun h ↦ hEq (Fin.ext h)
          simp only [w, Function.update_of_ne hEq]; exact hz i (by omega)
      have hshift (n : ℕ) (b : Bool) :
          P (w + n • PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, b)) := by
        induction n with
        | zero => simpa using hw
        | succ n ihn =>
          have heq : (w + n • PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, b)) +
              PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, b) =
              w + (n + 1) • PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, b) := by
            rw [add_nsmul, one_nsmul, add_assoc]
          exact heq ▸ hstep _ _ (add_latticeSignedBasis_mem_latticeNeighbors _ _) ihn
      by_cases hle : x i₀ ≤ z i₀
      · have hnn : ((z i₀ - x i₀).toNat : ℤ) = z i₀ - x i₀ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr hle)
        refine (show z = w + (z i₀ - x i₀).toNat •
            PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, true) by
          ext i; rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
            PaperLib.ProbabilityTheory.latticeSignedBasis_apply]
          by_cases hEq : i = i₀
          · subst hEq; simp only [w, Function.update_self, ↓reduceIte, mul_one, hnn, add_sub_cancel]
          · simp [w, hEq]) ▸ hshift (z i₀ - x i₀).toNat true
      · have hnn : ((x i₀ - z i₀).toNat : ℤ) = x i₀ - z i₀ :=
          Int.toNat_of_nonneg (sub_nonneg.mpr (not_le.mp hle).le)
        refine (show z = w + (x i₀ - z i₀).toNat •
            PaperLib.ProbabilityTheory.latticeSignedBasis d (i₀, false) by
          ext i; rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul,
            PaperLib.ProbabilityTheory.latticeSignedBasis_apply]
          by_cases hEq : i = i₀
          · subst hEq
            simp only [w, Function.update_self, ↓reduceIte, Bool.false_eq_true, hnn]; ring
          · simp [w, hEq]) ▸ hshift (x i₀ - z i₀).toNat false
  exact hcoord d le_rfl y fun i hi ↦ absurd i.isLt (not_lt.mpr hi)

/-- Under unbounded nearest-neighbor step counts, `StaysActive` holds iff at least one site has
infinite movement odometer. -/
theorem staysActive_iff_exists_eq_top {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (htend : ∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) :
    StaysActive d η₀ ω ↔ ∃ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x = ⊤ :=
  ⟨fun h ↦ ⟨0, h 0⟩, fun ⟨_, hx⟩ y ↦ lattice_step_connected
    (fun u v hv hu ↦ infiniteMoveOdometer_eq_top_of_tendsto_stepCount (htend u v hv) hu) hx y⟩

/-- Under unbounded nearest-neighbor step counts, `StaysActive` holds iff the origin has infinite
movement odometer. -/
theorem staysActive_iff_origin_eq_top {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (htend : ∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) :
    StaysActive d η₀ ω ↔ infiniteMoveOdometer d η₀ ω 0 = ⊤ :=
  ⟨fun h ↦ h 0, fun h0 ↦ (staysActive_iff_exists_eq_top htend).mpr ⟨0, h0⟩⟩

/-- Under unbounded nearest-neighbor step counts, every `(η₀, ω)` either stays active or fixates
locally. -/
theorem staysActive_or_fixatesLocally {η₀ : (Fin d → ℤ) → ℕ} {ω : ARWStack (Fin d → ℤ)}
    (htend : ∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) :
    StaysActive d η₀ ω ∨ FixatesLocally d η₀ ω := by
  by_cases h : ∃ x : Fin d → ℤ, infiniteMoveOdometer d η₀ ω x = ⊤
  · exact Or.inl ((staysActive_iff_exists_eq_top htend).mpr h)
  · right; intro x; push Not at h; exact lt_top_iff_ne_top.mpr (h x)

/-- Origin-visit characterization of `StaysActive`: under neighbor-restricted unbounded stacks on
`ℤ^d` (`d ≥ 1`), `(η₀, ω)` stays active iff the number of neighbor steps into `0` along finite-box
stabilizations is unbounded in `N`. -/
theorem staysActive_iff_origin_visits_unbounded [NeZero d] {η₀ : (Fin d → ℤ) → ℕ}
    {ω : ARWStack (Fin d → ℤ)} (hadj : ∀ x, ∀ k : ℕ, ω.move x k ∈ latticeNeighbors d x)
    (htend : ∀ x, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop) :
    StaysActive d η₀ ω ↔
      ∀ K : ℕ, ∃ N : ℕ, K ≤ ∑ y ∈ latticeNeighbors d 0,
        stepCount ω.move y 0 (moveOdometer (latticeBox d N) η₀ ω y) := by
  have hstabN (N : ℕ) : StabilizesOn (latticeBox d N) ω (initConfig η₀) :=
    stabilizesOn_of_tendsto_stepCount (hasEscapePaths_latticeBox d N) η₀
      (fun x _ k ↦ hadj x k) (fun x _ y hy ↦ htend x y hy)
  have hmo_eq (N : ℕ) (z : Fin d → ℤ) :
      leastActionMoveOdometer (latticeBox d N) (initConfig η₀) ω z =
        (moveOdometer (latticeBox d N) η₀ ω z : ℕ∞) := by
    rcases hstabN N with ⟨β, hβ⟩
    rw [leastActionMoveOdometer_eq_of_isStabilizingSeq hβ z,
      moveOdometer_eq_of_isStabilizingSeq hβ z]
  constructor
  · intro hact K
    rcases latticeNeighbors_nonempty d 0 with ⟨y, hy⟩
    obtain ⟨M, hM⟩ := (tendsto_stepCount_iff_forall_exists ω y 0).mp
      (htend y 0 (latticeNeighbors_symm.mp hy)) K
    have hexN : ∃ N : ℕ, M ≤ moveOdometer (latticeBox d N) η₀ ω y := by
      by_contra hno; push Not at hno
      have hle : infiniteMoveOdometer d η₀ ω y ≤ (M : ℕ∞) := iSup_le fun N ↦ by
        rw [hmo_eq N y]; exact ENat.natCast_le_natCast.mpr (le_of_lt (hno N))
      rw [hact y] at hle; exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top _)
    rcases hexN with ⟨N, hN⟩
    exact ⟨N, le_trans (le_of_lt hM) ((stepCount_mono ω.move y 0 hN).trans (Finset.single_le_sum
      (f := fun u ↦ stepCount ω.move u 0 (moveOdometer (latticeBox d N) η₀ ω u))
      (fun _ _ ↦ Nat.zero_le _) hy))⟩
  · intro hunb
    rw [staysActive_iff_origin_eq_top htend]; by_contra hne
    let B := (infiniteMoveOdometer d η₀ ω 0).toNat
    have hB : infiniteMoveOdometer d η₀ ω 0 = (B : ℕ∞) := (ENat.natCast_toNat hne).symm
    rcases hunb (B + 2) with ⟨N, hN⟩
    let N' := max N 1
    have hsub : latticeBox d N ⊆ latticeBox d N' := latticeBox_mono (le_max_left N 1)
    have hmb := mass_balance_interior (adj := latticeNeighbors d) (hstabN N')
      (fun y _ k ↦ hadj y k) (zero_mem_latticeBox d N')
    have hflt : (latticeBox d N').filter (fun y ↦ (0 : Fin d → ℤ) ∈ latticeNeighbors d y) =
        latticeNeighbors d 0 := by
      ext y; simp only [Finset.mem_filter, mem_latticeBox_iff, latticeNeighbors_symm]
      refine ⟨fun h ↦ h.2, fun hy ↦ ⟨?_, hy⟩⟩
      have hle := siteInfNorm_le_add_one_of_mem_latticeNeighbors (latticeNeighbors_symm.mp hy)
      rw [siteInfNorm_zero, zero_add] at hle; omega
    rw [hflt] at hmb
    have hmono_sum : ∑ y ∈ latticeNeighbors d 0,
        stepCount ω.move y 0 (moveOdometer (latticeBox d N) η₀ ω y) ≤
        ∑ y ∈ latticeNeighbors d 0,
          stepCount ω.move y 0 (moveOdometer (latticeBox d N') η₀ ω y) :=
      Finset.sum_le_sum fun y _ ↦ stepCount_mono ω.move y 0 <| ENat.natCast_le_natCast.mp <| by
        rw [← hmo_eq N y, ← hmo_eq N' y]
        exact leastActionMoveOdometer_mono hsub (restrictConfig_mono hsub le_rfl) ω y
    have hmo0 : moveOdometer (latticeBox d N') η₀ ω 0 ≤ B := ENat.natCast_le_natCast.mp <| by
      rw [← hmo_eq N' 0, ← hB]
      exact le_iSup (fun n ↦ leastActionMoveOdometer (latticeBox d n) (initConfig η₀) ω 0) N'
    have hsf := sleepField_le_one (latticeBox d N') η₀ ω 0; omega

/-- Under `arwStackMeasure (latticeNeighbors d) lam` (`d ≥ 1`), almost every stack takes every
nearest-neighbor edge `(x, y)` unboundedly often. -/
theorem ae_forall_tendsto_stepCount_latticeNeighbors (d : ℕ) [NeZero d] (lam : ℝ) :
    ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
      ∀ x : Fin d → ℤ, ∀ y ∈ latticeNeighbors d x, Tendsto (stepCount ω.move x y) atTop atTop := by
  have hadj := latticeNeighbors_nonempty d; have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have hocc_all : ∀ᵐ ω ∂arwStackMeasure (latticeNeighbors d) lam,
      ∀ x : Fin d → ℤ, ∀ y ∈ latticeNeighbors d x, ∀ j : ℕ, levelOccupation (ω.move x) y j ≠ ⊤ :=
    ae_all_iff.mpr fun x ↦
      (ae_ball_iff (latticeNeighbors d x).countable_toSet).mpr fun y hy ↦
        ae_all_iff.mpr fun j ↦ ae_levelOccupation_ne_top
          (fun k ↦ (measurable_pi_apply k).comp ((measurable_pi_apply x).comp measurable_move))
          (iIndepFun_move_site_step hadj lam x) (fun k ↦ measure_move_eq_inv_card hadj lam hy k)
          (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) j
  filter_upwards [hocc_all] with ω hocc_ω x y hy
  rw [tendsto_stepCount_iff_forall_exists]
  exact fun k ↦ by simpa only [prefixHitCount_eq_stepCount] using
    exists_gt_prefixHitCount_of_levelOccupation_ne_top (hocc_ω x y hy) k

end ActivityAndPropagation

/-! ### 4. Product shift ergodicity, 0-1 dichotomy, ergodic initial laws, and critical density -/

section ErgodicityAndCriticalDensity

variable {d : ℕ}

/-- Diagonal spatial lattice shift on `((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)`. -/
def arwProdShift (h : Fin d → ℤ) (q : ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) :
    ((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ) := (latticeShift h q.1, arwLatticeShift h q.2)

/-- Componentwise evaluation of `arwProdShift`. -/
@[simp] theorem arwProdShift_apply (h : Fin d → ℤ) (η : (Fin d → ℤ) → ℕ)
    (ω : ARWStack (Fin d → ℤ)) :
    arwProdShift h (η, ω) = (latticeShift h η, arwLatticeShift h ω) := rfl

/-- `arwProdShift h` preserves `ν.prod (arwStackMeasure (latticeNeighbors d) lam)` whenever `ν` is
lattice-shift-invariant and s-finite. -/
theorem measurePreserving_arwProdShift [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)} [SFinite ν]
    (hν : IsLatticeShiftInvariant d ν) (lam : ℝ) (h : Fin d → ℤ) :
    MeasurePreserving (arwProdShift h)
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam))
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) := by
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  exact (hν h).prod (measurePreserving_arwLatticeShift_latticeNeighbors d lam h)

/-- **ARW product ergodicity**: for any `d ≥ 1`, ergodic initial law `ν`, and `lam : ℝ`, every
measurable `arwProdShift`-invariant event has measure `0` or `1` under
`ν.prod (arwStackMeasure (latticeNeighbors d) lam)`. -/
theorem arwProd_ergodic_zero_one [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicLatticeShift d ν) (lam : ℝ)
    {E : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ))} (hE : MeasurableSet E)
    (hE_inv : ∀ h : Fin d → ℤ, arwProdShift h ⁻¹' E = E) :
    (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) E = 0 ∨
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) E = 1 := by
  have hadj := latticeNeighbors_nonempty d; have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure hadj lam
  have _ := isProbabilityMeasure_siteMoveStackMeasure (hadj 0)
  let ρ := (siteMoveStackMeasure (latticeNeighbors d) 0).prod (siteSleepStackMeasure lam)
  let e := (MeasurableEquiv.refl ((Fin d → ℤ) → ℕ)).prodCongr (arwStackIncrementEquiv (Fin d → ℤ))
  have hmp : MeasurePreserving e (ν.prod (arwStackMeasure (latticeNeighbors d) lam))
      (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) :=
    (MeasurePreserving.id ν).prod (measurePreserving_arwStackIncrementEquiv_latticeNeighbors d lam)
  let E' := e.symm ⁻¹' E; have hE'_m : MeasurableSet E' := e.symm.measurable hE
  have hE'_inv : ∀ h : Fin d → ℤ, prodLatticeShift h ⁻¹' E' = E' := fun h ↦ by
    ext ⟨η, f⟩
    have hconj : (arwStackIncrementEquiv (Fin d → ℤ)).symm (latticeShift h f) =
        arwLatticeShift h ((arwStackIncrementEquiv (Fin d → ℤ)).symm f) :=
      (arwStackIncrementEquiv (Fin d → ℤ)).injective (by
        rw [MeasurableEquiv.apply_symm_apply, arwStackIncrementEquiv_arwLatticeShift]
        funext x; rw [MeasurableEquiv.apply_symm_apply]; rfl)
    have hsymm (p : ((Fin d → ℤ) → ℕ) × _) :
        e.symm p = (p.1, (arwStackIncrementEquiv (Fin d → ℤ)).symm p.2) := rfl
    have hmem := congrArg (fun S ↦ (η, (arwStackIncrementEquiv (Fin d → ℤ)).symm f) ∈ S) (hE_inv h)
    simp only [E', Set.mem_preimage, prodLatticeShift_apply, hsymm, hconj]; exact hmem.to_iff
  have hEq : (ν.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E' =
      (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) E := by
    rw [← hmp.measure_preimage hE'_m.nullMeasurableSet]; congr 1; ext q; simp [E']
  rw [← hEq]; exact prod_infinitePi_ergodic_zero_one hν ρ hE'_m hE'_inv

/-- **0-1 phase dichotomy for ARW on `ℤ^d` (`d ≥ 1`)**: under any ergodic initial law `ν`, either
almost every `(η₀, ω)` stays active or almost every `(η₀, ω)` fixates locally. -/
theorem staysActive_ae_or_fixatesLocally_ae [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicLatticeShift d ν) (lam : ℝ) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ∨
      (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) := by
  have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  let P := ν.prod (arwStackMeasure (latticeNeighbors d) lam)
  let A : Set (((Fin d → ℤ) → ℕ) × ARWStack (Fin d → ℤ)) := {q | StaysActive d q.1 q.2}
  have hA_m : MeasurableSet A := measurableSet_staysActive d
  rcases arwProd_ergodic_zero_one hν lam hA_m
      (fun h ↦ by ext ⟨η, ω⟩; exact staysActive_shift_iff h η ω) with h0 | h1
  · right
    have htend_prod : ∀ᵐ q ∂P, ∀ x : Fin d → ℤ, ∀ y ∈ latticeNeighbors d x,
        Tendsto (stepCount q.2.move x y) atTop atTop :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
        (ae_forall_tendsto_stepCount_latticeNeighbors d lam)
    have hnotA : ∀ᵐ q ∂P, ¬ StaysActive d q.1 q.2 := by rw [ae_iff]; simpa [A] using h0
    filter_upwards [htend_prod, hnotA] with q htend hna
    exact (staysActive_or_fixatesLocally htend).resolve_left hna
  · left; rw [ae_iff]
    have hcompl := measure_compl hA_m (measure_ne_top P A)
    rw [measure_univ, h1, tsub_self] at hcompl; exact hcompl

/-- Under an ergodic initial law on `ℤ^d` (`d ≥ 1`), staying active a.s. is equivalent to NOT
fixating locally a.s. -/
theorem staysActive_ae_iff_not_fixatesLocally_ae [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicLatticeShift d ν) (lam : ℝ) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ↔
      ¬ (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2) := by
  have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  refine ⟨fun hact hfix ↦ ?_,
    fun hnf ↦ (staysActive_ae_or_fixatesLocally_ae hν lam).resolve_right hnf⟩
  have hbot : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), False := by
    filter_upwards [hact, hfix] with q ha hf
    exact not_staysActive_and_fixatesLocally q.1 q.2 ⟨ha, hf⟩
  have huniv : (ν.prod (arwStackMeasure (latticeNeighbors d) lam)) Set.univ = 0 := by
    simp [ae_iff] at hbot
  rw [measure_univ] at huniv; exact one_ne_zero huniv

/-- Under an ergodic initial law on `ℤ^d` (`d ≥ 1`), staying active a.s. is equivalent to the
origin having infinite movement odometer a.s. -/
theorem staysActive_ae_iff_origin_eq_top_ae [NeZero d] {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicLatticeShift d ν) (lam : ℝ) :
    (∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) ↔
      ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
        infiniteMoveOdometer d q.1 q.2 0 = ⊤ := by
  have _ := hν.isProbabilityMeasure
  have _ := isProbabilityMeasure_arwStackMeasure (latticeNeighbors_nonempty d) lam
  have htend_prod : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam),
      ∀ x : Fin d → ℤ, ∀ y ∈ latticeNeighbors d x,
        Tendsto (stepCount q.2.move x y) atTop atTop :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := ν))
      (ae_forall_tendsto_stepCount_latticeNeighbors d lam)
  exact ⟨fun h ↦ h.mono fun _ hq ↦ hq 0, fun h ↦ by
    filter_upwards [htend_prod, h] with q htend h0
    exact (staysActive_iff_origin_eq_top htend).mpr h0⟩

/-- An ergodic initial law `ν` on `(Fin d → ℤ) → ℕ` of density `ζ : ℝ`. -/
def IsErgodicInitialLawOfDensity (d : ℕ) (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ) : Prop :=
  IsErgodicLatticeShift d ν ∧ Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
    ∫ η, (η 0 : ℝ) ∂ν = ζ

/-- Logical characterization of `IsErgodicInitialLawOfDensity`. -/
theorem isErgodicInitialLawOfDensity_iff (d : ℕ) (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ) :
    IsErgodicInitialLawOfDensity d ν ζ ↔
      IsErgodicLatticeShift d ν ∧ Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ν ∧
        ∫ η, (η 0 : ℝ) ∂ν = ζ := Iff.rfl

/-- The density of any ergodic initial law is nonnegative. -/
theorem IsErgodicInitialLawOfDensity.density_nonneg {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) : 0 ≤ ζ :=
  hν.2.2 ▸ integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- By shift invariance, every site `x` has mean particle count `ζ`. -/
theorem IsErgodicInitialLawOfDensity.integral_eval {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (x : Fin d → ℤ) : ∫ η, (η x : ℝ) ∂ν = ζ := by
  have hmp := hν.1.isLatticeShiftInvariant x
  have h1 := integral_map_of_stronglyMeasurable (μ := ν) hmp.measurable
    ((Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_pi_apply (0 : Fin d → ℤ))).stronglyMeasurable
  rw [hmp.map_eq] at h1; simpa [latticeShift_apply, hν.2.2] using h1.symm

private lemma integrable_eval_of_ergodic {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (x : Fin d → ℤ) :
    Integrable (fun η : (Fin d → ℤ) → ℕ ↦ (η x : ℝ)) ν := by
  have hmp := hν.1.isLatticeShiftInvariant x
  have hm : AEStronglyMeasurable (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) (ν.map (latticeShift x)) :=
    by rw [hmp.map_eq]; exact hν.2.1.aestronglyMeasurable
  rw [show (fun η : (Fin d → ℤ) → ℕ ↦ (η x : ℝ)) =
      (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) ∘ latticeShift x by ext η; simp]
  exact (integrable_map_measure hm hmp.measurable.aemeasurable).mp
    (by rw [hmp.map_eq]; exact hν.2.1)

/-- On any finite `Λ : Finset (Fin d → ℤ)`, the expected total particle count is `ζ * Λ.card`. -/
theorem IsErgodicInitialLawOfDensity.integral_sum_finset {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (Λ : Finset (Fin d → ℤ)) :
    ∫ η, (∑ x ∈ Λ, (η x : ℝ)) ∂ν = ζ * Λ.card := by
  rw [integral_finsetSum Λ fun x _ ↦ integrable_eval_of_ergodic hν x]
  simp [hν.integral_eval, mul_comm]

/-- A constant Dirac law at `k : ℕ` is an ergodic initial law of density `(k : ℝ)`. -/
theorem isErgodicInitialLawOfDensity_dirac_const (d k : ℕ) :
    IsErgodicInitialLawOfDensity d (Measure.dirac (fun _ : Fin d → ℤ ↦ k)) (k : ℝ) :=
  ⟨isErgodicLatticeShift_dirac_const d k, integrable_dirac (by simp),
    integral_dirac' (fun η : (Fin d → ℤ) → ℕ ↦ (η 0 : ℝ)) (fun _ ↦ k)
      (Measurable.of_discrete.comp (measurable_pi_apply 0)).stronglyMeasurable⟩

private theorem isErgodicLatticeShift_infinitePi [NeZero d] {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] :
    IsErgodicLatticeShift d (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) := by
  refine ⟨inferInstance, measurePreserving_latticeShift_infinitePi ρ, fun s hs hinv ↦ ?_⟩
  let ν₀ : Measure ((Fin d → ℤ) → Unit) := Measure.dirac (fun _ ↦ ())
  let E : Set (((Fin d → ℤ) → Unit) × ((Fin d → ℤ) → α)) := Set.univ ×ˢ s
  have hEq : (ν₀.prod (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)) E =
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) s := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [← hEq]
  exact prod_infinitePi_ergodic_zero_one (isErgodicLatticeShift_dirac_const d ()) ρ
    (MeasurableSet.univ.prod hs) fun h ↦ by
      ext ⟨_, g⟩; simpa [E, prodLatticeShift_apply] using congrArg (fun S ↦ g ∈ S) (hinv h)

private lemma infinitePi_eval_integral {ρ : Measure ℕ} [IsProbabilityMeasure ρ] (f : ℕ → ℝ) :
    ∫ η, f (η 0) ∂(Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) = ∫ n, f n ∂ρ := by
  have h1 := integral_map_of_stronglyMeasurable (μ := Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ)
    (measurable_pi_apply (0 : Fin d → ℤ)) (Measurable.of_discrete (f := f)).stronglyMeasurable
  rw [Measure.infinitePi_map_eval (μ := fun _ : Fin d → ℤ ↦ ρ) 0] at h1; exact h1.symm

private lemma infinitePi_eval_integrable {ρ : Measure ℕ} [IsProbabilityMeasure ρ] {f : ℕ → ℝ}
    (hf : Integrable f ρ) :
    Integrable (fun η : (Fin d → ℤ) → ℕ ↦ f (η 0))
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) := by
  have hmap : Measure.map (fun η : (Fin d → ℤ) → ℕ ↦ η 0)
      (Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ) = ρ :=
    Measure.infinitePi_map_eval (μ := fun _ : Fin d → ℤ ↦ ρ) 0
  exact (integrable_map_measure (by rw [hmap]; exact hf.aestronglyMeasurable)
    (measurable_pi_apply 0).aemeasurable).mp (by rw [hmap]; exact hf)

/-- Every nonnegative real density `ζ ≥ 0` is realized by an i.i.d. ergodic initial law on `ℤ^d`
(`d ≥ 1`) supported on `{⌊ζ⌋₊, ⌊ζ⌋₊ + 1}`. -/
theorem exists_isErgodicInitialLawOfDensity_of_nonneg (d : ℕ) [NeZero d] {ζ : ℝ} (hζ : 0 ≤ ζ) :
    ∃ ν : Measure ((Fin d → ℤ) → ℕ), IsErgodicInitialLawOfDensity d ν ζ := by
  let k := Nat.floor ζ
  have hk_le : (k : ℝ) ≤ ζ := Nat.floor_le hζ
  have hlt_k : ζ < (k : ℝ) + 1 := Nat.lt_floor_add_one ζ
  let p : unitInterval := ⟨ζ - k, sub_nonneg.mpr hk_le, by linarith⟩
  let ρ : Measure ℕ := bernoulliMeasure (k + 1) k p
  refine ⟨Measure.infinitePi fun _ : Fin d → ℤ ↦ ρ, isErgodicLatticeShift_infinitePi ρ,
    infinitePi_eval_integrable (integrable_bernoulliMeasure (k + 1) k p (fun n : ℕ ↦ (n : ℝ))), ?_⟩
  rw [infinitePi_eval_integral (fun n : ℕ ↦ (n : ℝ)), integral_bernoulliMeasure]
  simp only [p, Nat.cast_add, Nat.cast_one, smul_eq_mul]; ring

/-- Any ergodic initial law of density `0` fixates locally almost surely. -/
theorem fixatesLocally_ae_of_density_zero {ν : Measure ((Fin d → ℤ) → ℕ)}
    (hν : IsErgodicInitialLawOfDensity d ν 0) (lam : ℝ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), FixatesLocally d q.1 q.2 := by
  have _ := hν.1.isProbabilityMeasure
  have hzero_x (x : Fin d → ℤ) : ∀ᵐ η ∂ν, η x = 0 :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ Nat.cast_nonneg _)
      (integrable_eval_of_ergodic hν x)).mp (hν.integral_eval x)).mono fun _ hη ↦
      Nat.cast_eq_zero.mp hη
  have hzero_prod : ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), q.1 = 0 :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      ((ae_all_iff.mpr hzero_x).mono fun _ hη ↦ funext hη)
  exact hzero_prod.mono fun q hq ↦ hq ▸ fixatesLocally_zero q.2

/-- The ARW critical density `ζ_c(d, lam)` on `ℤ^d`: the infimum of all `ρ ≥ 0` above which every
ergodic initial law stays active almost surely. -/
noncomputable def arwCriticalDensity (d : ℕ) (lam : ℝ) : ℝ :=
  sInf {ρ : ℝ | 0 ≤ ρ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
    IsErgodicInitialLawOfDensity d ν ζ → ρ < ζ →
      ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2}

/-- Definitional expansion of `arwCriticalDensity`. -/
theorem arwCriticalDensity_def (d : ℕ) (lam : ℝ) :
    arwCriticalDensity d lam =
      sInf {ρ : ℝ | 0 ≤ ρ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
        IsErgodicInitialLawOfDensity d ν ζ → ρ < ζ →
          ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2} := rfl

/-- The ARW critical density is always nonnegative. -/
theorem arwCriticalDensity_nonneg (d : ℕ) (lam : ℝ) : 0 ≤ arwCriticalDensity d lam :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Upper bound on `arwCriticalDensity` from a uniform supercritical activity threshold `ρ ≥ 0`. -/
theorem arwCriticalDensity_le_of_forall_staysActive (d : ℕ) (lam : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hact : ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ), IsErgodicInitialLawOfDensity d ν ζ →
      ρ < ζ → ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2) :
    arwCriticalDensity d lam ≤ ρ := csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hρ, hact⟩

/-- Supercritical activity above `arwCriticalDensity`: provided the supercritical set is nonempty,
every ergodic initial law of density `ζ > arwCriticalDensity d lam` stays active almost surely. -/
theorem staysActive_ae_of_arwCriticalDensity_lt (d : ℕ) (lam : ℝ)
    (hne : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
      IsErgodicInitialLawOfDensity d ν ζ → ρ₀ < ζ →
        ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2)
    {ν : Measure ((Fin d → ℤ) → ℕ)} {ζ : ℝ}
    (hν : IsErgodicInitialLawOfDensity d ν ζ) (hζ : arwCriticalDensity d lam < ζ) :
    ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2 := by
  obtain ⟨ρ, ⟨_, hρ_act⟩, hρ_lt⟩ := exists_lt_of_csInf_lt
    (show Set.Nonempty {ρ : ℝ | 0 ≤ ρ ∧ ∀ (ν : Measure ((Fin d → ℤ) → ℕ)) (ζ : ℝ),
      IsErgodicInitialLawOfDensity d ν ζ → ρ < ζ →
        ∀ᵐ q ∂ν.prod (arwStackMeasure (latticeNeighbors d) lam), StaysActive d q.1 q.2} from hne) hζ
  exact hρ_act ν ζ hν hρ_lt

end ErgodicityAndCriticalDensity

/-! ### 5. Non-vacuity witness in dimension `2` -/

section Witness

/-- Non-vacuity witness in dimension `2` at `lam = 1`: `Measure.dirac 0` is an ergodic initial law
of density `0` that fixates locally a.s., while density `1 / 2` is realized by an ergodic initial
law `ν` with nontrivial site variance `∫ (η 0 - 1 / 2)^2 ∂ν = 1 / 4 > 0`. -/
theorem exists_nontrivial_arw_infiniteVolume_witness :
    IsErgodicInitialLawOfDensity 2 (Measure.dirac (fun _ : Fin 2 → ℤ ↦ (0 : ℕ))) 0 ∧
      (∀ᵐ q ∂(Measure.dirac (fun _ : Fin 2 → ℤ ↦ (0 : ℕ))).prod
          (arwStackMeasure (latticeNeighbors 2) 1), FixatesLocally 2 q.1 q.2) ∧
      ∃ ν : Measure ((Fin 2 → ℤ) → ℕ), IsErgodicInitialLawOfDensity 2 ν (1 / 2) ∧
        0 < ∫ η, ((η 0 : ℝ) - 1 / 2) ^ 2 ∂ν := by
  have h0 : IsErgodicInitialLawOfDensity 2 (Measure.dirac (fun _ : Fin 2 → ℤ ↦ (0 : ℕ))) 0 := by
    simpa using isErgodicInitialLawOfDensity_dirac_const 2 0
  refine ⟨h0, fixatesLocally_ae_of_density_zero h0 1, ?_⟩
  let p : unitInterval := ⟨1 / 2, by norm_num⟩; let ρ : Measure ℕ := bernoulliMeasure 1 0 p
  refine ⟨Measure.infinitePi fun _ : Fin 2 → ℤ ↦ ρ,
    ⟨isErgodicLatticeShift_infinitePi ρ,
      infinitePi_eval_integrable (integrable_bernoulliMeasure 1 0 p (fun n : ℕ ↦ (n : ℝ))), ?_⟩, ?_⟩
  · rw [infinitePi_eval_integral (fun n : ℕ ↦ (n : ℝ)), integral_bernoulliMeasure]; simp [p]
  · rw [infinitePi_eval_integral (fun n : ℕ ↦ ((n : ℝ) - 1 / 2) ^ 2), integral_bernoulliMeasure]
    simp [p]; norm_num

end Witness

end ProbabilityTheory
