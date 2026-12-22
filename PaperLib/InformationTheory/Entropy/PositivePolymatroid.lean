/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.IMeasure

import Mathlib.Topology.Order.IntermediateValue

/-!
# Positive Polymatroids and Entropic Realizability

This module develops structural characterizations and Yeung's exact entropic realization theorem
for positive polymatroids `InformationTheory.IsPositivePolymatroid` on finite index types `I`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Atom-weight characterization and region monotonicity**: positive polymatroids coincide with
   nonnegative atom-weight sums `InformationTheory.polymatroidOfAtoms`, have closed-form
   conditional mutual information over `InformationTheory.iMeasureSet`, satisfy monotonicity under
   region inclusion, and are closed under restriction to subsets.
2. **Entropic realizability**: every positive polymatroid (and every nonnegative atom assignment on
   nonempty subsets) is realized exactly as the subset joint Shannon entropy `subsetEntropyReal P`
   of an explicit finite-alphabet discrete probability measure `P` constructed from independent
   Bernoulli bits.

## Main results

- `InformationTheory.isPositivePolymatroid_iff_exists_nonneg`: characterization of positive
  polymatroids as `polymatroidOfAtoms w` for nonnegative weights `w` on nonempty subsets.
- `InformationTheory.condMutualInfo_polymatroidOfAtoms`: closed-form formula
  `condMutualInfo (polymatroidOfAtoms w) A B C = ∑ S ∈ iMeasureSet A B C, w S`.
- `InformationTheory.IsPositivePolymatroid.condMutualInfo_nonneg`: nonnegativity of conditional
  mutual information for positive polymatroids.
- `InformationTheory.condMutualInfo_le_of_iMeasureSet_subset`: monotonicity of `condMutualInfo`
  under inclusion of `iMeasureSet` regions for positive polymatroids.
- `InformationTheory.IsPositivePolymatroid.restrictSubtype`: restriction of a positive polymatroid
  to subsets of `↥U` remains a positive polymatroid.
- `InformationTheory.exists_probMeasure_subsetEntropyReal_eq`: every positive polymatroid is
  realized exactly as `subsetEntropyReal P` for a finite-alphabet probability measure `P`.
- `InformationTheory.exists_probMeasure_iMeasureAtom_eq`: every nonnegative assignment to nonempty
  atoms is realized as the $I$-measure `iMeasureAtom (subsetEntropyReal P)`.
- `InformationTheory.exists_probMeasure_subsetEntropyReal_eq_smul`: positively scaled entropic
  realizability (`subsetEntropyReal P α = c * h α` with `0 < c`).

## References

- R. W. Yeung, *A new outlook on Shannon's information measures*, *IEEE Trans. Inform. Theory*
  **37** (1991), no. 3, 466–474, `doi:10.1109/18.79902`.
- R. W. Yeung, *Information Theory and Network Coding*, Springer, New York, 2008,
  ISBN `978-0-387-79233-0`, `Zbl 1154.94001`.
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics,
  vol. 58, Elsevier, Amsterdam, 2005, `doi:10.1016/s0167-5060(05)x8001-3`,
  ISBN `978-0-444-52086-9`.
* Batya Kenig, *Approximate Implication with d-Separation*, arXiv:2105.14463 (2021) (source
  licensed under CC BY 4.0).

## Tags

positive polymatroid, I-measure, entropic realizability, Shannon entropy, information theory
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace InformationTheory

section PositivePolymatroids

variable {I : Type*}

/-- A set function `h : Finset I → ℝ` is a positive polymatroid if and only if it is induced by
a weight function `w : Finset I → ℝ` that is nonnegative on all nonempty subsets `S : Finset I`. -/
theorem isPositivePolymatroid_iff_exists_nonneg [Fintype I] [DecidableEq I] {h : Finset I → ℝ} :
    IsPositivePolymatroid h ↔
      ∃ w : Finset I → ℝ,
        (∀ S : Finset I, S.Nonempty → 0 ≤ w S) ∧ h = polymatroidOfAtoms w := by
  refine ⟨fun hh ↦ ⟨iMeasureAtom h, fun S hS ↦ hh.atom_nonneg hS,
    funext fun A ↦ (sum_iMeasureAtom_entropyAtoms hh.map_empty A).symm⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  exact isPositivePolymatroid_polymatroidOfAtoms hw

/-- Conditional mutual information of `polymatroidOfAtoms w` equals the sum of weights `w S` over
`iMeasureSet A B C`. -/
theorem condMutualInfo_polymatroidOfAtoms [Fintype I] [DecidableEq I]
    (w : Finset I → ℝ) (A B C : Finset I) :
    condMutualInfo (polymatroidOfAtoms w) A B C = ∑ S ∈ iMeasureSet A B C, w S := by
  rw [← sum_iMeasureAtom_iMeasureSet (polymatroidOfAtoms_empty w) A B C]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨x, hx⟩ := (mem_iMeasureSet_iff.mp hS).1
  exact iMeasureAtom_polymatroidOfAtoms w ⟨x, (Finset.mem_inter.mp hx).1⟩

/-- Conditional mutual information of a positive polymatroid is nonnegative. -/
theorem IsPositivePolymatroid.condMutualInfo_nonneg [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) (A B C : Finset I) :
    0 ≤ condMutualInfo h A B C :=
  InformationTheory.condMutualInfo_nonneg hh.isPolymatroidRank A B C

/-- For any positive polymatroid `h`, conditional mutual information is monotone under inclusion of
`iMeasureSet` atom regions. -/
theorem condMutualInfo_le_of_iMeasureSet_subset [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) {A₁ B₁ C₁ A₂ B₂ C₂ : Finset I}
    (hsub : iMeasureSet A₁ B₁ C₁ ⊆ iMeasureSet A₂ B₂ C₂) :
    condMutualInfo h A₁ B₁ C₁ ≤ condMutualInfo h A₂ B₂ C₂ := by
  rw [← sum_iMeasureAtom_iMeasureSet hh.map_empty A₁ B₁ C₁,
    ← sum_iMeasureAtom_iMeasureSet hh.map_empty A₂ B₂ C₂]
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ ↦ ?_
  obtain ⟨x, hx⟩ := (mem_iMeasureSet_iff.mp hS).1
  exact hh.atom_nonneg ⟨x, (Finset.mem_inter.mp hx).1⟩

/-- Restricting a positive polymatroid `h : Finset I → ℝ` to subsets of `U : Finset I` yields a
positive polymatroid on `↥U`. -/
theorem IsPositivePolymatroid.restrictSubtype [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) (U : Finset I) :
    IsPositivePolymatroid (fun S : Finset ↥U ↦ h (S.image Subtype.val)) := by
  rw [isPositivePolymatroid_iff_exists_nonneg] at hh ⊢
  rcases hh with ⟨w, hw, rfl⟩
  let tFam : Finset ↥U → Finset (Finset I) := fun T ↦
    Finset.univ.filter fun S : Finset I ↦ S.Nonempty ∧ S ∩ U = T.image Subtype.val
  let wU : Finset ↥U → ℝ := fun T ↦ ∑ S ∈ tFam T, w S
  refine ⟨wU, fun T _ ↦ Finset.sum_nonneg fun S hS ↦
    hw S (Finset.mem_filter.mp hS).2.1, funext fun α ↦ ?_⟩
  rw [polymatroidOfAtoms_def, polymatroidOfAtoms_def]
  simp_rw [wU]
  rw [Finset.sum_sigma' (entropyAtoms α) tFam fun _ S ↦ w S]
  refine Eq.symm (Finset.sum_bij (s := (entropyAtoms α).sigma tFam)
    (t := entropyAtoms (α.image Subtype.val)) (f := fun x ↦ w x.2) (g := w)
    (fun x _ ↦ x.2)
    (fun x hx ↦ by
      have hx1 : x.1 ∈ entropyAtoms α := (Finset.mem_sigma.mp hx).1
      have hx2 : x.2 ∩ U = x.1.image Subtype.val :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2.2
      obtain ⟨⟨u, huU⟩, hu_inter⟩ := mem_entropyAtoms_iff.mp hx1
      obtain ⟨huT, huα⟩ := Finset.mem_inter.mp hu_inter
      have huImg : u ∈ x.2 ∩ U := hx2 ▸ Finset.mem_image_of_mem _ huT
      exact mem_entropyAtoms_iff.mpr
        ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp huImg).1, Finset.mem_image_of_mem _ huα⟩⟩)
    (fun ⟨t₁, s₁⟩ hx₁ ⟨t₂, s₂⟩ hx₂ heq ↦ by
      dsimp only at heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₁).2).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx₂).2).2.2
      dsimp only at h1 h2
      rw [heq] at h1
      have hT : t₁ = t₂ := Finset.image_injective Subtype.val_injective (h1.symm.trans h2)
      subst hT
      subst heq
      rfl)
    (fun S hS ↦ by
      obtain ⟨u, hu_inter⟩ := mem_entropyAtoms_iff.mp hS
      obtain ⟨huS, huImg⟩ := Finset.mem_inter.mp hu_inter
      rcases Finset.mem_image.mp huImg with ⟨⟨u', hu'U⟩, hu'α, rfl⟩
      let T : Finset ↥U := (S ∩ U).subtype (· ∈ U)
      have hTeq : S ∩ U = T.image Subtype.val := by
        ext x
        simp only [T, Finset.mem_inter, Finset.mem_image, Finset.mem_subtype, Subtype.exists]
        exact ⟨fun ⟨hxS, hxU⟩ ↦ ⟨x, hxU, ⟨hxS, hxU⟩, rfl⟩,
          fun ⟨x, hxU, ⟨hxS, _⟩, hxx⟩ ↦ hxx ▸ ⟨hxS, hxU⟩⟩
      have hTmem : T ∈ entropyAtoms α := mem_entropyAtoms_iff.mpr
        ⟨⟨u', hu'U⟩, Finset.mem_inter.mpr ⟨Finset.mem_subtype.mpr
          (Finset.mem_inter.mpr ⟨huS, hu'U⟩), hu'α⟩⟩
      refine ⟨⟨T, S⟩, Finset.mem_sigma.mpr ⟨hTmem, Finset.mem_filter.mpr
        ⟨Finset.mem_univ S, ⟨u', huS⟩, hTeq⟩⟩, rfl⟩)
    (fun _ _ ↦ rfl))

end PositivePolymatroids

section EntropicRealizability

private lemma shannonEntropyReal_bernoulli (p : unitInterval) :
    shannonEntropyReal (bernoulliMeasure (true : Bool) false p) = Real.binEntropy (p : ℝ) := by
  rw [shannonEntropyReal_def, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have ht : (bernoulliMeasure (true : Bool) false p).real {true} = (p : ℝ) := by
    rw [Measure.real, bernoulliMeasure_apply p (measurableSet_singleton true)]
    simp
  have hf : (bernoulliMeasure (true : Bool) false p).real {false} = 1 - (p : ℝ) := by
    rw [Measure.real, bernoulliMeasure_apply p (measurableSet_singleton false)]
    simp [unitInterval.coe_symm_eq]
  rw [ht, hf]

private lemma exists_binEntropy_eq {y : ℝ} (hy0 : 0 ≤ y) (hy_log : y ≤ Real.log 2) :
    ∃ p ∈ Set.Icc (0 : ℝ) (1 / 2), Real.binEntropy p = y := by
  have hlow : Real.binEntropy 0 ≤ y := Real.binEntropy_zero.symm ▸ hy0
  have hhigh : y ≤ Real.binEntropy (1 / 2) := by
    rw [one_div, Real.binEntropy_two_inv]
    exact hy_log
  exact intermediate_value_Icc (by norm_num) Real.binEntropy_continuous.continuousOn ⟨hlow, hhigh⟩

private lemma shannonEntropyReal_measurePi_fin {n : ℕ} (ν : Fin n → Measure Bool)
    [∀ k, IsProbabilityMeasure (ν k)] :
    shannonEntropyReal (Measure.pi ν) = ∑ k : Fin n, shannonEntropyReal (ν k) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, shannonEntropyReal_def, Finset.univ_unique,
      Finset.sum_singleton]
    have hsing : ({@default (Fin 0 → Bool) Unique.instInhabited} :
        Set (Fin 0 → Bool)) = Set.univ := by
      ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ Subsingleton.elim _ _⟩
    rw [hsing, probReal_univ, Real.negMulLog_one]
  | succ m ih =>
    let eSnoc : (Fin (m + 1) → Bool) ≃ᵐ Bool × (Fin m → Bool) :=
      ⟨(Fin.snocEquiv (fun _ ↦ Bool)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hmap : (Measure.pi ν).map eSnoc =
        (ν (Fin.last m)).prod (Measure.pi fun j : Fin m ↦ ν j.castSucc) := by
      refine Measure.ext_of_singleton fun z ↦ ?_
      rw [Measure.map_apply eSnoc.measurable (measurableSet_singleton z),
        show eSnoc ⁻¹' ({z} : Set (Bool × (Fin m → Bool))) = {eSnoc.symm z} by
          ext x; simp [← eSnoc.eq_symm_apply],
        Measure.pi_singleton, ← Set.singleton_prod_singleton, Measure.prod_prod,
        Measure.pi_singleton, Fin.prod_univ_castSucc]
      have hlast : eSnoc.symm z (Fin.last m) = z.1 := by
        simp [eSnoc, Fin.snocEquiv]
      have hcast : ∀ j : Fin m, eSnoc.symm z j.castSucc = z.2 j := fun j ↦ by
        simp [eSnoc, Fin.snocEquiv]
      simp_rw [hlast, hcast, mul_comm]
    rw [← shannonEntropyReal_map_equiv eSnoc (Measure.pi ν), hmap,
      shannonEntropyReal_eq_snd_add_condEntropyReal, condEntropyReal_prod,
      Measure.snd_prod, ih (fun j : Fin m ↦ ν j.castSucc), Fin.sum_univ_castSucc, add_comm]

private lemma shannonEntropyReal_measurePi {K : Type*} [Fintype K] [DecidableEq K]
    (ν : K → Measure Bool) [∀ k, IsProbabilityMeasure (ν k)] :
    shannonEntropyReal (Measure.pi ν) = ∑ k : K, shannonEntropyReal (ν k) := by
  classical
  let e₀ : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let ePi : (K → Bool) ≃ᵐ (Fin (Fintype.card K) → Bool) :=
    ⟨Equiv.piCongrLeft' (fun _ ↦ Bool) e₀, Measurable.of_discrete, Measurable.of_discrete⟩
  have hmap : (Measure.pi ν).map ePi =
      Measure.pi (fun j : Fin (Fintype.card K) ↦ ν (e₀.symm j)) := by
    refine Measure.ext_of_singleton fun z ↦ ?_
    rw [Measure.map_apply ePi.measurable (measurableSet_singleton z),
      show ePi ⁻¹' ({z} : Set (Fin (Fintype.card K) → Bool)) = {ePi.symm z} by
        ext x; simp [← ePi.eq_symm_apply],
      Measure.pi_singleton, Measure.pi_singleton, ← e₀.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [ePi]
  rw [← shannonEntropyReal_map_equiv ePi (Measure.pi ν), hmap, shannonEntropyReal_measurePi_fin,
    ← e₀.symm.sum_comp]

private lemma shannonEntropyReal_map_injective {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (μ : Measure A) [IsProbabilityMeasure μ]
    {f : A → B} (hf : Function.Injective f) :
    shannonEntropyReal (μ.map f) = shannonEntropyReal μ := by
  let p : PMF A := μ.toPMF
  have hp : p.toMeasure = μ := μ.toPMF_toMeasure
  rw [← hp, PMF.toMeasure_map _ p Measurable.of_discrete, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_map_of_injective p hf]

private lemma map_restrict_measurePi {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂]
    (s : Finset K₁) (ν : K₁ × K₂ → Measure Bool) [∀ j, IsProbabilityMeasure (ν j)] :
    (Measure.pi ν).map (fun (ω : K₁ × K₂ → Bool) (j : s × K₂) ↦ ω (j.1.val, j.2)) =
      Measure.pi (fun j : s × K₂ ↦ ν (j.1.val, j.2)) := by
  classical
  refine Measure.ext_of_singleton fun z ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z), Measure.pi_singleton]
  let t : K₁ × K₂ → Set Bool := fun j ↦
    if hS : j.1 ∈ s then {z (⟨j.1, hS⟩, j.2)} else Set.univ
  have hpre : (fun (ω : K₁ × K₂ → Bool) (j : s × K₂) ↦ ω (j.1.val, j.2)) ⁻¹'
      ({z} : Set (s × K₂ → Bool)) = Set.pi Set.univ t := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, t]
    constructor
    · intro hω j
      by_cases hS : j.1 ∈ s
      · rw [dite_eq_left hS]
        exact Set.mem_singleton_iff.mpr (by rw [← hω])
      · rw [dite_eq_right hS]
        trivial
    · intro hω
      ext ⟨⟨S, hS⟩, r⟩
      have hS' := hω (S, r)
      rw [dite_eq_left hS] at hS'
      exact Set.mem_singleton_iff.mp hS'
  rw [hpre, Measure.pi_pi]
  have hterm : ∀ j : K₁ × K₂, ν j (t j) =
      if hS : j.1 ∈ s then ν j {z (⟨j.1, hS⟩, j.2)} else 1 := fun j ↦ by
    by_cases hS : j.1 ∈ s
    · rw [dite_eq_left hS]; dsimp only [t]; rw [dite_eq_left hS]
    · rw [dite_eq_right hS]; dsimp only [t]; rw [dite_eq_right hS, measure_univ]
  simp_rw [hterm]
  rw [Finset.prod_dite (s := (Finset.univ : Finset (K₁ × K₂)))
    (p := fun j : K₁ × K₂ ↦ j.1 ∈ s)
    (fun j hS ↦ ν j {z (⟨j.1, hS⟩, j.2)}) (fun _ _ ↦ 1)]
  have hprod_one : (∏ _x : {x ∈ (Finset.univ : Finset (K₁ × K₂)) | ¬ x.1 ∈ s},
      (1 : ℝ≥0∞)) = 1 :=
    Finset.prod_const_one
  rw [hprod_one, mul_one]
  refine Finset.prod_bij
    (fun x _ ↦ ((⟨x.val.1, (Finset.mem_filter.mp x.property).2⟩, x.val.2) : s × K₂))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun x₁ _ x₂ _ h ↦ by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h₁) h₂))
    (fun y _ ↦ ⟨⟨(y.1.val, y.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.1.property⟩⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

universe u in
/-- **Entropic Realizability of Positive Polymatroids**: for every positive polymatroid
`h : Finset I → ℝ`, there exist finite alphabet types `X : I → Type*` and a probability measure `P`
on `∀ i, X i` whose subset joint Shannon entropy satisfies `subsetEntropyReal P α = h α` for all
`α : Finset I`. -/
theorem exists_probMeasure_subsetEntropyReal_eq {I : Type u} [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) :
    ∃ (X : I → Type u) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, MeasurableSpace (X i))
      (_ : ∀ i, MeasurableSingletonClass (X i)) (P : Measure (∀ i, X i))
      (_ : IsProbabilityMeasure P),
      ∀ α : Finset I, subsetEntropyReal P α = h α := by
  -- Step 1: Decompose `h` into nonnegative atom weights and choose `k` Bernoulli bits per atom.
  rw [isPositivePolymatroid_iff_exists_nonneg] at hh
  rcases hh with ⟨w, hw, rfl⟩
  let Atom : Type u := {S : Finset I // S.Nonempty}
  let μ : Atom → ℝ := fun S ↦ w S.val
  have hμ : ∀ S : Atom, 0 ≤ μ S := fun S ↦ hw S.val S.property
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let k : ℕ := ⌊(∑ S : Atom, μ S) / Real.log 2⌋₊ + 1
  have hk_pos : 0 < (k : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hsum_le : ∑ S : Atom, μ S ≤ (k : ℝ) * Real.log 2 := by
    have hlt : (∑ S : Atom, μ S) / Real.log 2 < (k : ℝ) := by
      dsimp only [k]
      push_cast
      exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ hlog2_pos).mp hlt).le
  have hp_exists : ∀ S : Atom,
      ∃ p ∈ Set.Icc (0 : ℝ) (1 / 2), Real.binEntropy p = μ S / (k : ℝ) := fun S ↦ by
    have hle_sum : μ S ≤ ∑ T : Atom, μ T :=
      Finset.single_le_sum (fun T _ ↦ hμ T) (Finset.mem_univ S)
    have hhigh : μ S / (k : ℝ) ≤ Real.log 2 := by
      rw [div_le_iff₀ hk_pos, mul_comm]
      exact hle_sum.trans hsum_le
    exact exists_binEntropy_eq (div_nonneg (hμ S) hk_pos.le) hhigh
  choose p hp_mem hp_eq using hp_exists
  -- Step 2: Build the independent product measure `P_base` and push forward via `Φ`.
  let Idx : Type u := Atom × ULift.{u} (Fin k)
  let q : Atom → unitInterval := fun S ↦
    ⟨p S, ⟨(hp_mem S).1, (hp_mem S).2.trans (by norm_num)⟩⟩
  let ν : Idx → Measure Bool := fun j ↦ bernoulliMeasure (true : Bool) false (q j.1)
  let P_base : Measure (Idx → Bool) := Measure.pi ν
  let X : I → Type u := fun _ ↦ (Idx → Bool)
  let Φ : (Idx → Bool) → (∀ i : I, X i) :=
    fun ω i j ↦ if i ∈ j.1.val then ω j else false
  let P : Measure (∀ i : I, X i) := P_base.map Φ
  have hP_prob : IsProbabilityMeasure P := by
    rw [isProbabilityMeasure_iff, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  refine ⟨X, inferInstance, inferInstance, inferInstance, P, hP_prob, fun α ↦ ?_⟩
  -- Step 3: Factor `α.restrict ∘ Φ = ψ ∘ π_α` with injective `ψ` onto `atomFinset` coordinates.
  rw [subsetEntropyReal_eq_shannonEntropyReal,
    Measure.map_map (Finset.measurable_restrict α) Measurable.of_discrete]
  let atomFinset : Finset Atom := (Finset.univ : Finset Atom).filter fun S ↦ S.val ∈ entropyAtoms α
  let SubIdx : Type u := atomFinset × ULift.{u} (Fin k)
  let π_α : (Idx → Bool) → (SubIdx → Bool) := fun ω j ↦ ω (j.1.val, j.2)
  let ψ : (SubIdx → Bool) → (∀ i : α, X i) := fun η i j ↦
    if hS : j.1 ∈ atomFinset then
      if i.val ∈ j.1.val then η (⟨j.1, hS⟩, j.2) else false
    else false
  have hcomp : (α.restrict ∘ Φ) = ψ ∘ π_α := by
    funext ω ⟨i, hi⟩ j
    dsimp only [Function.comp_apply, Finset.restrict, Φ, ψ, π_α]
    by_cases hiS : i ∈ j.1.val
    · have hS : j.1 ∈ atomFinset := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_entropyAtoms_iff.mpr ⟨i, Finset.mem_inter.mpr ⟨hiS, hi⟩⟩⟩
      simp [hS, hiS]
    · split_ifs <;> rfl
  have hψ_inj : Function.Injective ψ := by
    intro η₁ η₂ heq
    ext ⟨⟨S, hS⟩, r⟩
    have hSem : S.val ∈ entropyAtoms α := (Finset.mem_filter.mp hS).2
    obtain ⟨i, hi⟩ := mem_entropyAtoms_iff.mp hSem
    obtain ⟨hiS, hiα⟩ := Finset.mem_inter.mp hi
    have hpt := congrFun (congrFun heq ⟨i, hiα⟩) (S, r)
    dsimp only [ψ] at hpt
    rwa [dite_eq_left hS, dite_eq_left hS, ite_eq_left hiS, ite_eq_left hiS] at hpt
  -- Step 4: Evaluate the entropy of the marginal product measure and sum over `entropyAtoms α`.
  have hpi_map : P_base.map π_α = Measure.pi (fun j : SubIdx ↦ ν (j.1.val, j.2)) :=
    map_restrict_measurePi atomFinset ν
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hpi_map,
    shannonEntropyReal_map_injective _ hψ_inj, shannonEntropyReal_measurePi,
    Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_coe_sort atomFinset
    (fun S ↦ ∑ r : ULift.{u} (Fin k), shannonEntropyReal (ν (S, r))),
    polymatroidOfAtoms_def]
  have hsum_atoms : (∑ S ∈ atomFinset, ∑ r : ULift.{u} (Fin k), shannonEntropyReal (ν (S, r))) =
      ∑ S ∈ atomFinset, μ S := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hconst : ∀ r : ULift.{u} (Fin k),
        shannonEntropyReal (ν (S, r)) = μ S / (k : ℝ) := fun r ↦ by
      dsimp only [ν]
      rw [shannonEntropyReal_bernoulli]
      exact hp_eq S
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk_pos.ne']
  rw [hsum_atoms]
  refine Finset.sum_bij (s := atomFinset) (t := entropyAtoms α) (f := μ) (g := w)
    (fun S _ ↦ S.val)
    (fun S hS ↦ (Finset.mem_filter.mp hS).2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun S hS ↦ by
      obtain ⟨x, hx⟩ := mem_entropyAtoms_iff.mp hS
      have hSne : S.Nonempty := ⟨x, (Finset.mem_inter.mp hx).1⟩
      exact ⟨⟨S, hSne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩)
    (fun _ _ ↦ rfl)

universe u in
/-- **Yeung's Positive $I$-Measure Construction**: for any weight function `w : Finset I → ℝ` that
is nonnegative on all nonempty subsets of `I`, there exist finite alphabet types `X : I → Type*`
and a probability measure `P` on `∀ i, X i` whose induced $I$-measure `iMeasureAtom` agrees with
`w` on every nonempty subset `S : Finset I`. -/
theorem exists_probMeasure_iMeasureAtom_eq {I : Type u} [Fintype I] [DecidableEq I]
    {w : Finset I → ℝ} (hw : ∀ S : Finset I, S.Nonempty → 0 ≤ w S) :
    ∃ (X : I → Type u) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, MeasurableSpace (X i))
      (_ : ∀ i, MeasurableSingletonClass (X i)) (P : Measure (∀ i, X i))
      (_ : IsProbabilityMeasure P),
      ∀ S : Finset I, S.Nonempty → iMeasureAtom (subsetEntropyReal P) S = w S := by
  obtain ⟨X, hFin, hMeas, hSing, P, hProb, hEq⟩ :=
    exists_probMeasure_subsetEntropyReal_eq (isPositivePolymatroid_polymatroidOfAtoms hw)
  refine ⟨X, hFin, hMeas, hSing, P, hProb, fun S hS ↦ ?_⟩
  have hfun : subsetEntropyReal P = polymatroidOfAtoms w := funext hEq
  rw [hfun, iMeasureAtom_polymatroidOfAtoms w hS]

universe u in
/-- Scaled entropic realizability of positive polymatroids (specializing to `c = 1`). -/
theorem exists_probMeasure_subsetEntropyReal_eq_smul {I : Type u} [Fintype I] [DecidableEq I]
    {h : Finset I → ℝ} (hh : IsPositivePolymatroid h) :
    ∃ (c : ℝ) (X : I → Type u) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, MeasurableSpace (X i))
      (_ : ∀ i, MeasurableSingletonClass (X i)) (P : Measure (∀ i, X i))
      (_ : IsProbabilityMeasure P),
      0 < c ∧ ∀ α : Finset I, subsetEntropyReal P α = c * h α := by
  obtain ⟨X, hFin, hMeas, hSing, P, hProb, hEq⟩ := exists_probMeasure_subsetEntropyReal_eq hh
  exact ⟨1, X, hFin, hMeas, hSing, P, hProb, one_pos, fun α ↦ by rw [one_mul, hEq α]⟩

end EntropicRealizability

end InformationTheory

end
