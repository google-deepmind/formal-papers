module

public import PaperLib.NumberTheory.Divisor.NumericalSemigroup.DepthThreeCount

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Semigroup-Tree Effectivity Excess and Exponential Bad-Fiber Bounds

This module defines `PaperLib.AddSubmonoid.effectivityStepExcess S e`, the number of newly created
effective minimal generators `(eraseMinimalGenerator S e).numericalEffectivity -
{s ∈ S.effectiveGenerators | e < s}.ncard` along a semigroup-tree edge `(S, e)`, proves that for
every non-ordinary numerical semigroup `S ≠ S_g` the only candidate extra effective generator of
`S \ {e}` is `e + m(S)` (`effectivityStepExcess S e ≤ 1`), establishes a deterministic Kunz
zero-pair criterion forcing `effectivityStepExcess S e = 0`, and proves exponential fiber bounds
for both the small-remainder bad fibers lacking Kunz zero-pairs and the large-remainder depth-three
stratum.

## Main definitions

- `PaperLib.AddSubmonoid.effectivityStepExcess`: excess child effectivity
  `h(S \ {e}) - |{s ∈ eg(S) | e < s}|` along a semigroup-tree edge `(S, e)`.

## Main results

- `PaperLib.AddSubmonoid.effectivityStepExcess_top_one`,
  `PaperLib.AddSubmonoid.ncard_effectiveGenerators_gt_add_effectivityStepExcess`,
  `PaperLib.AddSubmonoid.effectivityStepExcess_le_one_of_ne_ordinary`: base evaluation at `(⊤, 1)`,
  additive decomposition of child effectivity, and the universal `≤ 1` bound away from
  `ordinaryNumericalSemigroup g`.
- `PaperLib.AddSubmonoid.effectiveGenerator_eq_apery_of_ne_ordinary`,
  `PaperLib.AddSubmonoid.effectivityStepExcess_eq_zero_of_zero_pair`: Apéry representation of
  effective generators and deterministic vanishing of `effectivityStepExcess S e` whenever
  `r = e % m(S)` admits a Kunz-zero pair `a + b = r` or an `r`-avoiding Kunz-zero pair
  `a + b = m(S) + r`.
- `PaperLib.AddSubmonoid.ncard_bad_smallM_fiber_le`,
  `PaperLib.AddSubmonoid.ncard_largeM_depthThree_le`: exponential bounds on small-remainder bad
  fibers and the large-remainder depth-three stratum.

## References

- E. O'Dorney, *Degree of saturation of numerical semigroups of a given genus*, Semigroup Forum
  **87** (2013), no. 3, 601–616.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section ExcessAndDeterministicCriterion

/-- The excess child effectivity `h(S \ {e}) - |{s ∈ eg(S) | e < s}|` created when removing an
effective generator `e` from `S`. -/
noncomputable def effectivityStepExcess (S : AddSubmonoid ℕ) (e : ℕ) : ℕ :=
  (eraseMinimalGenerator S e).numericalEffectivity -
    {s ∈ S.effectiveGenerators | e < s}.ncard

/-- Definitional unfolding of `PaperLib.AddSubmonoid.effectivityStepExcess`. -/
theorem effectivityStepExcess_def (S : AddSubmonoid ℕ) (e : ℕ) :
    effectivityStepExcess S e =
      (eraseMinimalGenerator S e).numericalEffectivity -
        {s ∈ S.effectiveGenerators | e < s}.ncard := by
  rw [effectivityStepExcess]

private theorem effectiveGenerators_gt_subset_child {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (he : e ∈ S.effectiveGenerators) :
    {s ∈ S.effectiveGenerators | e < s} ⊆ (eraseMinimalGenerator S e).effectiveGenerators := by
  intro s ⟨hs_eg, he_lt⟩
  have hF := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS he).2
  rw [mem_effectiveGenerators_iff, mem_minimalGenerators_iff, isMinimalGenerator_iff, hF]
  have hs_min := (isMinimalGenerator_iff S s).mp ((S.mem_minimalGenerators_iff).mp hs_eg.1)
  refine ⟨⟨mem_eraseMinimalGenerator_iff.mpr ⟨hs_min.1, fun _ ↦ by omega⟩, hs_min.2.1,
    fun a ha b hb ha0 hb0 hab ↦ ?_⟩, by omega⟩
  exact hs_min.2.2 a (mem_eraseMinimalGenerator_iff.mp ha).1
    b (mem_eraseMinimalGenerator_iff.mp hb).1 ha0 hb0 hab

/-- For `S ∈ numericalSemigroupsOfGenus g` and `e ∈ S.effectiveGenerators`,
`|{s ∈ eg(S) | e < s}| + effectivityStepExcess S e = h(S \ {e})`. -/
theorem ncard_effectiveGenerators_gt_add_effectivityStepExcess {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (he : e ∈ S.effectiveGenerators) :
    {s ∈ S.effectiveGenerators | e < s}.ncard + effectivityStepExcess S e =
      (eraseMinimalGenerator S e).numericalEffectivity := by
  rw [effectivityStepExcess_def, numericalEffectivity_def]
  have hle : {s ∈ S.effectiveGenerators | e < s}.ncard ≤
      (eraseMinimalGenerator S e).effectiveGenerators.ncard :=
    Set.ncard_le_ncard (effectiveGenerators_gt_subset_child hS he) (finite_effectiveGenerators _)
  omega

/-- At `(⊤, 1)`, removing `1` yields `ordinaryNumericalSemigroup 1` of effectivity `2`, so
`effectivityStepExcess ⊤ 1 = 2`. -/
theorem effectivityStepExcess_top_one : effectivityStepExcess ⊤ 1 = 2 := by
  rw [effectivityStepExcess_def]
  have hchild : eraseMinimalGenerator ⊤ 1 = ordinaryNumericalSemigroup 1 := by
    have h1 : (1 : ℕ) ∈ (⊤ : AddSubmonoid ℕ).effectiveGenerators := by
      rw [effectiveGenerators_top]
      rfl
    have h0mem : (⊤ : AddSubmonoid ℕ) ∈ numericalSemigroupsOfGenus 0 := by
      rw [numericalSemigroupsOfGenus_zero]
      rfl
    have hmem := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq h0mem h1).1
    rwa [numericalSemigroupsOfGenus_one, Set.mem_singleton_iff] at hmem
  have hempty : {s ∈ (⊤ : AddSubmonoid ℕ).effectiveGenerators | 1 < s} = ∅ := by
    ext s
    rw [effectiveGenerators_top]
    simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h⟩
    omega
  rw [hchild, numericalEffectivity_ordinaryNumericalSemigroup, hempty, Set.ncard_empty]

private theorem child_effectiveGenerators_subset_insert_add_multiplicity {g e : ℕ}
    {S : AddSubmonoid ℕ} (hS : S ∈ numericalSemigroupsOfGenus g)
    (hne : S ≠ ordinaryNumericalSemigroup g) (he : e ∈ S.effectiveGenerators) :
    (eraseMinimalGenerator S e).effectiveGenerators ⊆
      insert (e + S.numericalMultiplicity) {s ∈ S.effectiveGenerators | e < s} := by
  set m := S.numericalMultiplicity
  set T := eraseMinimalGenerator S e
  obtain ⟨_, hm_le_g, hg_lt_F⟩ := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary hS hne
  have hm_pos : 0 < m := numericalMultiplicity_pos hS.1
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS.1
  have hF_lt_e : S.numericalFrobenius < (e : ℤ) := he.2
  have hm_lt_e : m < e := by omega
  have hcond_le_e : S.numericalConductor ≤ e := by
    have hF1 := numericalFrobenius_add_one S
    omega
  have hm_mem_T : m ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hm_mem, fun _ ↦ by omega⟩
  have hT_F := (eraseMinimalGenerator_mem_and_numericalFrobenius_eq hS he).2
  intro y hy
  have he_lt_y : e < y := by
    have hyF := hy.2
    rw [hT_F] at hyF
    omega
  by_cases hy_minS : y ∈ S.minimalGenerators
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨⟨hy_minS, hF_lt_e.trans (by omega)⟩, he_lt_y⟩)
  · refine Set.mem_insert_iff.mpr (Or.inl ?_)
    have hy_minT := (isMinimalGenerator_iff T y).mp ((T.mem_minimalGenerators_iff).mp hy.1)
    have hy_memS : y ∈ S := (mem_eraseMinimalGenerator_iff.mp hy_minT.1).1
    have hnot_minS : ¬ S.IsMinimalGenerator y :=
      fun h ↦ hy_minS ((S.mem_minimalGenerators_iff).mpr h)
    rw [isMinimalGenerator_iff] at hnot_minS
    push Not at hnot_minS
    obtain ⟨a, haS, b, hbS, ha0, hb0, hab⟩ := hnot_minS hy_memS hy_minT.2.1
    have hae_or_be : a = e ∨ b = e := by
      by_contra hboth
      push Not at hboth
      have haT : a ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨haS, fun _ ↦ hboth.1⟩
      have hbT : b ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hbS, fun _ ↦ hboth.2⟩
      exact hy_minT.2.2 a haT b hbT ha0 hb0 hab
    obtain ⟨x, hxS, hx0, hy_eq⟩ : ∃ x ∈ S, 0 < x ∧ y = e + x := by
      rcases hae_or_be with rfl | rfl
      · exact ⟨b, hbS, hb0, hab⟩
      · exact ⟨a, haS, ha0, by omega⟩
    have hm_le_x : m ≤ x := numericalMultiplicity_le hxS hx0
    by_contra hne_em
    have hm_lt_x : m < x := by omega
    let z := e + (x - m)
    have he_lt_z : e < z := by omega
    have hzS : z ∈ S := mem_of_numericalConductor_le hS.1 (by omega)
    have hzT : z ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hzS, fun _ ↦ by omega⟩
    exact hy_minT.2.2 m hm_mem_T z hzT hm_pos (by omega) (by omega)

/-- For every non-ordinary numerical semigroup `S ∈ 𝒮_g` (`S ≠ S_g`) and every
`e ∈ S.effectiveGenerators`, `effectivityStepExcess S e ≤ 1`. -/
theorem effectivityStepExcess_le_one_of_ne_ordinary {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hne : S ≠ ordinaryNumericalSemigroup g)
    (he : e ∈ S.effectiveGenerators) :
    effectivityStepExcess S e ≤ 1 := by
  rw [effectivityStepExcess_def, numericalEffectivity_def]
  have hfin_gt : {s ∈ S.effectiveGenerators | e < s}.Finite :=
    (finite_effectiveGenerators S).subset (fun _ h ↦ h.1)
  have hle1 : (eraseMinimalGenerator S e).effectiveGenerators.ncard ≤
      (insert (e + S.numericalMultiplicity) {s ∈ S.effectiveGenerators | e < s}).ncard :=
    Set.ncard_le_ncard (child_effectiveGenerators_subset_insert_add_multiplicity hS hne he)
      (hfin_gt.insert _)
  have hle2 : (insert (e + S.numericalMultiplicity) {s ∈ S.effectiveGenerators | e < s}).ncard ≤
      {s ∈ S.effectiveGenerators | e < s}.ncard + 1 :=
    Set.ncard_insert_le _ _
  omega

/-- Every effective minimal generator `e ∈ eg(S)` of a non-ordinary numerical semigroup `S ∈ 𝒮_g`
(`S ≠ S_g`) has nonzero residue `r = e % m(S) ∈ [1, m(S))` and equals the Apéry element
`(kunzCoord S r + 1) * m(S) + r`. -/
theorem effectiveGenerator_eq_apery_of_ne_ordinary {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hne : S ≠ ordinaryNumericalSemigroup g)
    (he : e ∈ S.effectiveGenerators) :
    1 ≤ e % S.numericalMultiplicity ∧
      e % S.numericalMultiplicity < S.numericalMultiplicity ∧
      e = (kunzCoord S (e % S.numericalMultiplicity) + 1) * S.numericalMultiplicity +
        e % S.numericalMultiplicity := by
  set m := S.numericalMultiplicity
  set r := e % m
  obtain ⟨_, hm_le_g, hg_lt_F⟩ := ne_top_and_multiplicity_le_and_lt_frobenius_of_ne_ordinary hS hne
  have hm_pos : 0 < m := numericalMultiplicity_pos hS.1
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS.1
  have hF_lt_e : S.numericalFrobenius < (e : ℤ) := he.2
  have hm_lt_e : m < e := by omega
  have he_min := (isMinimalGenerator_iff S e).mp ((S.mem_minimalGenerators_iff).mp he.1)
  have hr_lt : r < m := Nat.mod_lt e hm_pos
  set q := e / m
  have hdiv : q * m + r = e := by
    dsimp only [q, r]
    rw [mul_comm (e / m) m, Nat.div_add_mod]
  have hr_ne : r ≠ 0 := by
    intro hr0
    have hq2 : 2 ≤ q := by
      have : m < q * m + 0 := by omega
      nlinarith
    have hqm1_mem : (q - 1) * m ∈ S := by
      simpa [smul_eq_mul] using S.nsmul_mem hm_mem (q - 1)
    have hqm1_pos : 0 < (q - 1) * m := Nat.mul_pos (by omega) hm_pos
    have hq_sum : e = m + (q - 1) * m := by
      have h1 : 1 + (q - 1) = q := by omega
      calc
        e = q * m + 0 := by rw [← hr0, hdiv]
        _ = (1 + (q - 1)) * m := by rw [h1, add_zero]
        _ = m + (q - 1) * m := by ring
    exact he_min.2.2 m hm_mem ((q - 1) * m) hqm1_mem hm_pos hqm1_pos hq_sum
  have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have hq_eq : q = 0 := Nat.eq_zero_of_not_pos hq0
    rw [hq_eq, zero_mul, zero_add] at hdiv
    omega
  set d := q - 1
  have hqd : d + 1 = q := by omega
  have he_d : (d + 1) * m + r = e := by rw [hqd, hdiv]
  have hk_le : kunzCoord S r ≤ d := kunzCoord_le_of_add_one_mul_add_mem (he_d.symm ▸ he_min.1)
  have hd_le : d ≤ kunzCoord S r := by
    rcases eq_or_ne d 0 with hd0 | hd_ne
    · omega
    · rw [← mul_add_notMem_iff_le_kunzCoord hS.1 hr_pos hr_lt d]
      intro hmem_d
      have hd_pos : 0 < d * m + r := by nlinarith
      have hd_sum : e = m + (d * m + r) := by
        rw [← he_d]
        ring
      exact he_min.2.2 m hm_mem (d * m + r) hmem_d hm_pos hd_pos hd_sum
  have hdk : kunzCoord S r = d := le_antisymm hk_le hd_le
  exact ⟨hr_pos, hr_lt, by rw [hdk, he_d]⟩

/-- **Deterministic zero-pair criterion**: for `S ∈ 𝒮_g` (`S ≠ S_g`) and `e ∈ eg(S)` with residue
`r = e % m(S)`, if either `r = a + b` for Kunz-zero residues `a, b ∈ [1, m)`, or `1 ≤ d_r(S)` and
`m(S) + r = a + b` for Kunz-zero residues `a, b ∈ [1, m)` distinct from `r`, then
`effectivityStepExcess S e = 0`. -/
theorem effectivityStepExcess_eq_zero_of_zero_pair {g e : ℕ} {S : AddSubmonoid ℕ}
    (hS : S ∈ numericalSemigroupsOfGenus g) (hne : S ≠ ordinaryNumericalSemigroup g)
    (he : e ∈ S.effectiveGenerators)
    (hpair :
      (∃ a ∈ Finset.Ico 1 S.numericalMultiplicity,
        ∃ b ∈ Finset.Ico 1 S.numericalMultiplicity,
          a + b = e % S.numericalMultiplicity ∧ kunzCoord S a = 0 ∧ kunzCoord S b = 0) ∨
      (1 ≤ kunzCoord S (e % S.numericalMultiplicity) ∧
        ∃ a ∈ Finset.Ico 1 S.numericalMultiplicity,
          ∃ b ∈ Finset.Ico 1 S.numericalMultiplicity,
            a ≠ e % S.numericalMultiplicity ∧ b ≠ e % S.numericalMultiplicity ∧
            a + b = S.numericalMultiplicity + e % S.numericalMultiplicity ∧
            kunzCoord S a = 0 ∧ kunzCoord S b = 0)) :
    effectivityStepExcess S e = 0 := by
  set m := S.numericalMultiplicity
  set r := e % m
  set T := eraseMinimalGenerator S e
  have hm_pos : 0 < m := numericalMultiplicity_pos hS.1
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS.1
  obtain ⟨hr_pos, hr_lt, he_eq⟩ := effectiveGenerator_eq_apery_of_ne_ordinary hS hne he
  change 1 ≤ r at hr_pos
  change r < m at hr_lt
  change e = (kunzCoord S r + 1) * m + r at he_eq
  have hnot_minT : e + m ∉ T.effectiveGenerators := by
    intro hem
    have hem_min := (isMinimalGenerator_iff T (e + m)).mp ((T.mem_minimalGenerators_iff).mp hem.1)
    rcases hpair with ⟨a, ha, b, hb, hab, hka, hkb⟩ | ⟨hd1, a, ha, b, hb, har, hbr, hab, hka, hkb⟩
    · change a + b = r at hab
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      have hma_mem : m + a ∈ S := by
        have h := add_one_kunzCoord_mul_add_mem hS.1 a
        rwa [hka, zero_add, one_mul] at h
      have hmb_mem : m + b ∈ S := by
        have h := add_one_kunzCoord_mul_add_mem hS.1 b
        rwa [hkb, zero_add, one_mul] at h
      let u := m + a
      let v := (kunzCoord S r + 1) * m + b
      have hv_mem : v ∈ S := by
        have hv_eq : v = kunzCoord S r * m + (m + b) := by ring
        rw [hv_eq]
        exact S.add_mem (by simpa [smul_eq_mul] using S.nsmul_mem hm_mem (kunzCoord S r)) hmb_mem
      have hu_lt : u < e := by
        dsimp only [u]
        have : m + r ≤ (kunzCoord S r + 1) * m + r := by nlinarith
        omega
      have hv_lt : v < e := by
        dsimp only [v]
        omega
      have huT : u ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hma_mem, fun _ ↦ by omega⟩
      have hvT : v ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hv_mem, fun _ ↦ by omega⟩
      have huv_sum : e + m = u + v := by
        dsimp only [u, v]
        linarith
      exact hem_min.2.2 u huT v hvT (by omega) (by omega) huv_sum
    · change 1 ≤ kunzCoord S r at hd1
      change a ≠ r at har
      change b ≠ r at hbr
      change a + b = m + r at hab
      have ha' := Finset.mem_Ico.mp ha
      have hb' := Finset.mem_Ico.mp hb
      have hma_mem : m + a ∈ S := by
        have h := add_one_kunzCoord_mul_add_mem hS.1 a
        rwa [hka, zero_add, one_mul] at h
      have hmb_mem : m + b ∈ S := by
        have h := add_one_kunzCoord_mul_add_mem hS.1 b
        rwa [hkb, zero_add, one_mul] at h
      let u := m + a
      let v := kunzCoord S r * m + b
      have hv_mem : v ∈ S := by
        have hv_eq : v = (kunzCoord S r - 1) * m + (m + b) := by
          dsimp only [v]
          have hsub : (kunzCoord S r - 1) + 1 = kunzCoord S r := by omega
          calc
            kunzCoord S r * m + b = ((kunzCoord S r - 1) + 1) * m + b := by rw [hsub]
            _ = (kunzCoord S r - 1) * m + (m + b) := by ring
        rw [hv_eq]
        exact S.add_mem
          (by simpa [smul_eq_mul] using S.nsmul_mem hm_mem (kunzCoord S r - 1)) hmb_mem
      have hu_lt : u < e := by
        dsimp only [u]
        have : 2 * m ≤ (kunzCoord S r + 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hv_lt : v < e := by
        dsimp only [v]
        have : kunzCoord S r * m + m = (kunzCoord S r + 1) * m := by ring
        omega
      have huT : u ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hma_mem, fun _ ↦ by omega⟩
      have hvT : v ∈ T := mem_eraseMinimalGenerator_iff.mpr ⟨hv_mem, fun _ ↦ by omega⟩
      have huv_sum : e + m = u + v := by
        dsimp only [u, v]
        linarith
      exact hem_min.2.2 u huT v hvT (by omega) (by omega) huv_sum
  have heq_set : T.effectiveGenerators = {s ∈ S.effectiveGenerators | e < s} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (effectiveGenerators_gt_subset_child hS he)
    rcases Set.mem_insert_iff.mp
      (child_effectiveGenerators_subset_insert_add_multiplicity hS hne he hy) with rfl | hmem
    · exact (hnot_minT hy).elim
    · exact hmem
  rw [effectivityStepExcess_def, numericalEffectivity_def, heq_set, Nat.sub_self]

end ExcessAndDeterministicCriterion

section ExponentialBadSetBounds

private def badPairSum : Fin 3 → ℕ
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 4

private theorem goldenRatio_inv_identities :
    Real.goldenRatio⁻¹ + (Real.goldenRatio⁻¹) ^ 2 = 1 ∧
    Real.goldenRatio⁻¹ + (Real.goldenRatio⁻¹) ^ 2 + (Real.goldenRatio⁻¹) ^ 3 ≤ 2 ∧
    (∑ p : Fin 3, (Real.goldenRatio⁻¹) ^ badPairSum p) = Real.goldenRatio⁻¹ := by
  set z := Real.goldenRatio⁻¹
  have hφ_ne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  have hz_pos : 0 < z := inv_pos.mpr Real.goldenRatio_pos
  have hz_lt1 : z < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have hz1 : z + z ^ 2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hφ_ne)
    calc
      (z + z ^ 2) * Real.goldenRatio ^ 2
          = z * Real.goldenRatio * Real.goldenRatio + (z * Real.goldenRatio) ^ 2 := by ring
      _ = Real.goldenRatio + 1 := by
        rw [inv_mul_cancel₀ hφ_ne]
        ring
      _ = Real.goldenRatio ^ 2 := Real.goldenRatio_sq.symm
      _ = 1 * Real.goldenRatio ^ 2 := (one_mul _).symm
  have hz2 : z + z ^ 2 + z ^ 3 ≤ 2 := by
    have hz3 : z ^ 3 ≤ 1 := pow_le_one₀ hz_pos.le hz_lt1.le
    linarith
  have hz3 : (∑ p : Fin 3, z ^ badPairSum p) = z := by
    rw [Fin.sum_univ_three]
    dsimp only [badPairSum]
    calc
      z ^ 3 + z ^ 3 + z ^ 4 = z ^ 2 * (z + (z + z ^ 2)) := by ring
      _ = z ^ 2 * (z + 1) := by rw [hz1]
      _ = z * (z + z ^ 2) := by ring
      _ = z := by rw [hz1, mul_one]
  exact ⟨hz1, hz2, hz3⟩

private def isBadSmallM (g M m r : ℕ) (S : AddSubmonoid ℕ) : Prop :=
  S ∈ depthThreeSemigroupsOfGenus g ∧
    S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 2 * m + M + 1 ∧
    (if m / 2 < r then
      ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a + b = r →
        ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0)
    else
      ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a ≠ r → b ≠ r → a + b = m + r →
        ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0))

/-- For `g ≥ 200`, `100 * M < g`, `m ≥ 2`, and `r ∈ [1, m)`, the depth-three fiber of semigroups
`S ∈ 𝒮_g^{≤ 3}` with `m(S) = m`, `c(S) ≤ 2m + M + 1`, and no Kunz zero-pair for `r` has normalized
cardinality bounded by `(φ⁻¹) ^ (g / 20)`. -/
theorem ncard_bad_smallM_fiber_le {g M m r : ℕ} (hg : 200 ≤ g) (hM : 100 * M < g)
    (hm2 : 2 ≤ m) (hr : r ∈ Finset.Ico 1 m) :
    ({S ∈ depthThreeSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor ≤ 2 * m + M + 1 ∧
      (if m / 2 < r then
        ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a + b = r →
          ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0)
      else
        ∀ a ∈ Finset.Ico 1 m, ∀ b ∈ Finset.Ico 1 m, a ≠ r → b ≠ r → a + b = m + r →
          ¬ (kunzCoord S a = 0 ∧ kunzCoord S b = 0))}.ncard : ℝ) /
      Real.goldenRatio ^ g ≤ (Real.goldenRatio⁻¹) ^ (g / 20) := by
  classical
  change ({S | isBadSmallM g M m r S}.ncard : ℝ) / Real.goldenRatio ^ g ≤ _
  set Bad := {S | isBadSmallM g M m r S}
  have hfin : Bad.Finite := (finite_numericalSemigroupsOfGenus g).subset
    (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
  by_cases hne : Bad.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have hr' := Finset.mem_Ico.mp hr
    have hk_bounds : ∀ S ∈ Bad,
        (∀ x ∈ Finset.Ico 1 m, kunzCoord S x ≤ 2) ∧
        (∀ x ∈ Finset.Ico (M + 1) m, kunzCoord S x ≤ 1) := by
      intro S hS
      have hS3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS.1
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hx' := Finset.mem_Ico.mp hx
        refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hS3.1.1 ?_)
        have hc3 := hS3.2
        rw [hS.2.1] at hc3 ⊢
        omega
      · have hx' := Finset.mem_Ico.mp hx
        refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hS3.1.1 ?_)
        have hcM := hS.2.2.1
        rw [hS.2.1]
        omega
    have hm_large : g ≤ 2 * m + M := by
      obtain ⟨hk2, hk1⟩ := hk_bounds S₀ hS₀
      have hS₀3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS₀.1
      have hg_eq := sum_Ico_kunzCoord_add_one_eq_numericalGenus hS₀3.1.1
      rw [hS₀.2.1, hS₀3.1.2] at hg_eq
      have hM_lt_m : M + 1 ≤ m := by
        by_contra hle
        have hsum_le : ∑ x ∈ Finset.Ico 1 m, (kunzCoord S₀ x + 1) ≤ 3 * (m - 1) := by
          calc
            ∑ x ∈ Finset.Ico 1 m, (kunzCoord S₀ x + 1)
                ≤ ∑ _x ∈ Finset.Ico 1 m, 3 :=
                  Finset.sum_le_sum fun x hx ↦ Nat.succ_le_succ (hk2 x hx)
            _ = 3 * (m - 1) := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
        omega
      rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) hM_lt_m] at hg_eq
      have hs1 : ∑ x ∈ Finset.Ico 1 (M + 1), (kunzCoord S₀ x + 1) ≤ 3 * M := by
        calc
          ∑ x ∈ Finset.Ico 1 (M + 1), (kunzCoord S₀ x + 1)
              ≤ ∑ _x ∈ Finset.Ico 1 (M + 1), 3 :=
                Finset.sum_le_sum fun x hx ↦
                  Nat.succ_le_succ (hk2 x (Finset.Ico_subset_Ico_right hM_lt_m hx))
          _ = 3 * M := by
                rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
                omega
      have hs2 : ∑ x ∈ Finset.Ico (M + 1) m, (kunzCoord S₀ x + 1) ≤ 2 * (m - 1 - M) := by
        calc
          ∑ x ∈ Finset.Ico (M + 1) m, (kunzCoord S₀ x + 1)
              ≤ ∑ _x ∈ Finset.Ico (M + 1) m, 2 :=
                Finset.sum_le_sum fun x hx ↦ Nat.succ_le_succ (hk1 x hx)
          _ = 2 * (m - 1 - M) := by
                rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
                omega
      omega
    set Q := g / 10
    set S_sum := if m / 2 < r then r else m + r
    set A₀ := if m / 2 < r then M + 1 else max r M + 1
    set B₀ := S_sum - A₀ - Q + 1
    have hgeom : 1 ≤ M + 1 ∧ M + 1 ≤ A₀ ∧ A₀ + Q ≤ B₀ ∧ B₀ + Q ≤ m ∧
        (∀ i : Fin Q, A₀ + i.val ≠ r ∧ S_sum - (A₀ + i.val) ≠ r) := by
      by_cases hgt : m / 2 < r
      · dsimp only [S_sum, A₀, B₀]
        rw [ite_eq_left hgt, ite_eq_left hgt]
        refine ⟨by omega, le_rfl, by omega, by omega, fun i ↦ ?_⟩
        have hi := i.isLt
        omega
      · dsimp only [S_sum, A₀, B₀]
        rw [ite_eq_right hgt, ite_eq_right hgt]
        by_cases hrM : r ≤ M
        · rw [max_eq_right hrM]
          refine ⟨by omega, le_rfl, by omega, by omega, fun i ↦ ?_⟩
          have hi := i.isLt
          omega
        · rw [max_eq_left (by omega)]
          refine ⟨by omega, by omega, by omega, by omega, fun i ↦ ?_⟩
          have hi := i.isLt
          omega
    set L₂ := A₀ - (M + 1)
    set L₃ := B₀ - (A₀ + Q)
    set L₄ := m - (B₀ + Q)
    set z := Real.goldenRatio⁻¹
    have hz_pos : 0 < z := inv_pos.mpr Real.goldenRatio_pos
    let encPair : ℕ → ℕ → Fin 3 := fun x y ↦
      if x = 0 then 0 else if y = 0 then 1 else 2
    let Φ : AddSubmonoid ℕ → ((Fin M → Fin 3) × (Fin Q → Fin 3)) ×
        ((Fin L₂ → Fin 2) × (Fin L₃ → Fin 2) × (Fin L₄ → Fin 2)) := fun S ↦
      (((fun i ↦ ⟨min (kunzCoord S (1 + i.val)) 2, by omega⟩),
        (fun i ↦ encPair (kunzCoord S (A₀ + i.val)) (kunzCoord S (S_sum - (A₀ + i.val))))),
       ((fun i ↦ ⟨min (kunzCoord S (M + 1 + i.val)) 1, by omega⟩),
        (fun i ↦ ⟨min (kunzCoord S (A₀ + Q + i.val)) 1, by omega⟩),
        (fun i ↦ ⟨min (kunzCoord S (B₀ + Q + i.val)) 1, by omega⟩)))
    have hpair_bad : ∀ S ∈ Bad, ∀ i : Fin Q,
        ¬ (kunzCoord S (A₀ + i.val) = 0 ∧ kunzCoord S (S_sum - (A₀ + i.val)) = 0) := by
      intro S hS i
      have hi := i.isLt
      have ha_ico : A₀ + i.val ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hb_ico : S_sum - (A₀ + i.val) ∈ Finset.Ico 1 m :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hab_eq : (A₀ + i.val) + (S_sum - (A₀ + i.val)) = S_sum := by omega
      have hcond_bad := hS.2.2.2
      by_cases hgt : m / 2 < r
      · rw [ite_eq_left hgt] at hcond_bad
        have hSsum_eq : S_sum = r := ite_eq_left hgt
        exact hcond_bad _ ha_ico _ hb_ico (hab_eq.trans hSsum_eq)
      · rw [ite_eq_right hgt] at hcond_bad
        have hSsum_eq : S_sum = m + r := ite_eq_right hgt
        exact hcond_bad _ ha_ico _ hb_ico (hgeom.2.2.2.2 i).1 (hgeom.2.2.2.2 i).2
          (hab_eq.trans hSsum_eq)
    have hpair_decode : ∀ {x y : ℕ}, x ≤ 1 → y ≤ 1 → ¬ (x = 0 ∧ y = 0) →
        ((encPair x y = 0 → x = 0 ∧ y = 1) ∧
         (encPair x y = 1 → x = 1 ∧ y = 0) ∧
         (encPair x y = 2 → x = 1 ∧ y = 1) ∧
         badPairSum (encPair x y) = (x + 1) + (y + 1)) := by
      intro x y hx hy hnot00
      dsimp only [encPair]
      rcases eq_or_ne x 0 with rfl | hx1
      · have hy1 : y = 1 := by omega
        subst hy1
        simp [badPairSum]
      · have hx_eq : x = 1 := by omega
        subst hx_eq
        rcases eq_or_ne y 0 with rfl | hy1
        · simp [badPairSum]
        · have hy_eq : y = 1 := by omega
          subst hy_eq
          simp [badPairSum]
    have hpair_eq_of_enc : ∀ {x₁ y₁ x₂ y₂ : ℕ},
        x₁ ≤ 1 → y₁ ≤ 1 → ¬ (x₁ = 0 ∧ y₁ = 0) →
        x₂ ≤ 1 → y₂ ≤ 1 → ¬ (x₂ = 0 ∧ y₂ = 0) →
        encPair x₁ y₁ = encPair x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ := by
      intro x₁ y₁ x₂ y₂ hx₁ hy₁ hn₁ hx₂ hy₂ hn₂ he
      have d₁ := hpair_decode hx₁ hy₁ hn₁
      have d₂ := hpair_decode hx₂ hy₂ hn₂
      rcases eq_or_ne (encPair x₁ y₁) 0 with h0 | hne0
      · obtain ⟨rx₁, ry₁⟩ := d₁.1 h0
        obtain ⟨rx₂, ry₂⟩ := d₂.1 (he.symm.trans h0)
        exact ⟨rx₁.trans rx₂.symm, ry₁.trans ry₂.symm⟩
      · rcases eq_or_ne (encPair x₁ y₁) 1 with h1 | hne1
        · obtain ⟨rx₁, ry₁⟩ := d₁.2.1 h1
          obtain ⟨rx₂, ry₂⟩ := d₂.2.1 (he.symm.trans h1)
          exact ⟨rx₁.trans rx₂.symm, ry₁.trans ry₂.symm⟩
        · have h2 : encPair x₁ y₁ = 2 := by
            have hlt := (encPair x₁ y₁).isLt
            exact Fin.ext (by omega)
          obtain ⟨rx₁, ry₁⟩ := d₁.2.2.1 h2
          obtain ⟨rx₂, ry₂⟩ := d₂.2.2.1 (he.symm.trans h2)
          exact ⟨rx₁.trans rx₂.symm, ry₁.trans ry₂.symm⟩
    have hzg_le : z ^ g * (Bad.ncard : ℝ) ≤ (2 : ℝ) ^ M * z ^ Q := by
      rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      let wDom : ((Fin M → Fin 3) × (Fin Q → Fin 3)) ×
          ((Fin L₂ → Fin 2) × (Fin L₃ → Fin 2) × (Fin L₄ → Fin 2)) → ℝ := fun t ↦
        (∏ i : Fin M, z ^ ((t.1.1 i).val + 1)) *
        (∏ i : Fin Q, z ^ badPairSum (t.1.2 i)) *
        (∏ i : Fin L₂, z ^ ((t.2.1 i).val + 1)) *
        (∏ i : Fin L₃, z ^ ((t.2.2.1 i).val + 1)) *
        (∏ i : Fin L₄, z ^ ((t.2.2.2 i).val + 1))
      have hsum_inj : ∑ _S ∈ hfin.toFinset, z ^ g ≤ ∑ t : _, wDom t := by
        refine Finset.sum_le_sum_of_injOn Φ ?_ (Finset.subset_univ _) (fun S hSm ↦ ?_)
          (fun _ _ _ ↦ by
            dsimp only [wDom]
            positivity)
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
          have hS₁3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS₁.1
          have hS₂3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS₂.1
          obtain ⟨hk2₁, hk1₁⟩ := hk_bounds S₁ hS₁
          obtain ⟨hk2₂, hk1₂⟩ := hk_bounds S₂ hS₂
          refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁3.1.1 hS₂3.1.1
            (hS₁.2.1.trans hS₂.2.1.symm) fun x hx ↦ ?_
          rw [hS₁.2.1] at hx
          have hx' := Finset.mem_Ico.mp hx
          by_cases h1 : x < M + 1
          · let i : Fin M := ⟨x - 1, by omega⟩
            have hv := congr_arg Fin.val (congr_fun (congr_arg (fun t ↦ t.1.1) heq) i)
            dsimp only [Φ] at hv
            have hidx : 1 + i.val = x := by
              dsimp only [i]
              omega
            rw [hidx, min_eq_left (hk2₁ x hx), min_eq_left (hk2₂ x hx)] at hv
            exact hv
          · have hxM : x ∈ Finset.Ico (M + 1) m := Finset.mem_Ico.mpr ⟨by omega, hx'.2⟩
            by_cases h2 : x < A₀
            · let i : Fin L₂ := ⟨x - (M + 1), by omega⟩
              have hv := congr_arg Fin.val (congr_fun (congr_arg (fun t ↦ t.2.1) heq) i)
              dsimp only [Φ] at hv
              have hidx : M + 1 + i.val = x := by
                dsimp only [i]
                omega
              rw [hidx, min_eq_left (hk1₁ x hxM), min_eq_left (hk1₂ x hxM)] at hv
              exact hv
            · by_cases h3 : x < A₀ + Q
              · let i : Fin Q := ⟨x - A₀, by omega⟩
                have hv := congr_fun (congr_arg (fun t ↦ t.1.2) heq) i
                dsimp only [Φ] at hv
                have hidx : A₀ + i.val = x := by
                  dsimp only [i]
                  omega
                have hy_ico : S_sum - (A₀ + i.val) ∈ Finset.Ico (M + 1) m :=
                  Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                have hpeq := hpair_eq_of_enc
                  (hk1₁ _ (hidx.symm ▸ hxM)) (hk1₁ _ hy_ico) (hpair_bad S₁ hS₁ i)
                  (hk1₂ _ (hidx.symm ▸ hxM)) (hk1₂ _ hy_ico) (hpair_bad S₂ hS₂ i) hv
                rw [← hidx]
                exact hpeq.1
              · by_cases h4 : x < B₀
                · let i : Fin L₃ := ⟨x - (A₀ + Q), by omega⟩
                  have hv := congr_arg Fin.val (congr_fun (congr_arg (fun t ↦ t.2.2.1) heq) i)
                  dsimp only [Φ] at hv
                  have hidx : A₀ + Q + i.val = x := by
                    dsimp only [i]
                    omega
                  rw [hidx, min_eq_left (hk1₁ x hxM), min_eq_left (hk1₂ x hxM)] at hv
                  exact hv
                · by_cases h5 : x < B₀ + Q
                  · let i : Fin Q := ⟨S_sum - x - A₀, by omega⟩
                    have hv := congr_fun (congr_arg (fun t ↦ t.1.2) heq) i
                    dsimp only [Φ] at hv
                    have hidx : S_sum - (A₀ + i.val) = x := by
                      dsimp only [i]
                      omega
                    have ha_ico : A₀ + i.val ∈ Finset.Ico (M + 1) m :=
                      Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                    have hpeq := hpair_eq_of_enc
                      (hk1₁ _ ha_ico) (hk1₁ _ (hidx.symm ▸ hxM)) (hpair_bad S₁ hS₁ i)
                      (hk1₂ _ ha_ico) (hk1₂ _ (hidx.symm ▸ hxM)) (hpair_bad S₂ hS₂ i) hv
                    rw [← hidx]
                    exact hpeq.2
                  · let i : Fin L₄ := ⟨x - (B₀ + Q), by omega⟩
                    have hv := congr_arg Fin.val (congr_fun (congr_arg (fun t ↦ t.2.2.2) heq) i)
                    dsimp only [Φ] at hv
                    have hidx : B₀ + Q + i.val = x := by
                      dsimp only [i]
                      omega
                    rw [hidx, min_eq_left (hk1₁ x hxM), min_eq_left (hk1₂ x hxM)] at hv
                    exact hv
        · rw [Set.Finite.mem_toFinset] at hSm
          have hSm3 := mem_depthThreeSemigroupsOfGenus_iff.mp hSm.1
          obtain ⟨hk2, hk1⟩ := hk_bounds S hSm
          dsimp only [wDom]
          simp_rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
          refine le_of_eq (congr_arg (z ^ ·) ?_)
          have hg_eq := sum_Ico_kunzCoord_add_one_eq_numericalGenus hSm3.1.1
          rw [hSm.2.1, hSm3.1.2] at hg_eq
          rw [← hg_eq]
          let w : ℕ → ℕ := fun x ↦ kunzCoord S x + 1
          change ∑ x ∈ Finset.Ico 1 m, w x = _
          rw [← Finset.sum_Ico_consecutive w hgeom.1 (by omega : M + 1 ≤ m),
            ← Finset.sum_Ico_consecutive w hgeom.2.1 (by omega : A₀ ≤ m),
            ← Finset.sum_Ico_consecutive w (by omega : A₀ ≤ A₀ + Q) (by omega : A₀ + Q ≤ m),
            ← Finset.sum_Ico_consecutive w hgeom.2.2.1 (by omega : B₀ ≤ m),
            ← Finset.sum_Ico_consecutive w (by omega : B₀ ≤ B₀ + Q) hgeom.2.2.2.1]
          have hblock : ∀ {a L : ℕ}, a + L ≤ m → (∀ x ∈ Finset.Ico a (a + L), kunzCoord S x ≤ 1) →
              ∑ x ∈ Finset.Ico a (a + L), w x =
                ∑ i : Fin L, (min (kunzCoord S (a + i.val)) 1 + 1) := by
            intro a L _ hkle
            rw [Finset.sum_Ico_eq_sum_range w a (a + L), Nat.add_sub_cancel_left,
              ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := i.isLt
            dsimp only [w]
            rw [min_eq_left (hkle _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]
          have hs_I1 : ∑ x ∈ Finset.Ico 1 (M + 1), w x =
              ∑ i : Fin M, (((Φ S).1.1 i).val + 1) := by
            have heq_len : 1 + M = M + 1 := add_comm 1 M
            rw [← heq_len, Finset.sum_Ico_eq_sum_range w 1 (1 + M), Nat.add_sub_cancel_left,
              ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := i.isLt
            dsimp only [Φ, w]
            rw [min_eq_left (hk2 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]
          have hs_I2 : ∑ x ∈ Finset.Ico (M + 1) A₀, w x =
              ∑ i : Fin L₂, (((Φ S).2.1 i).val + 1) := by
            have heq_len : (M + 1) + L₂ = A₀ := by omega
            rw [← heq_len]
            exact hblock (by omega) (fun x hx ↦
              hk1 x (Finset.Ico_subset_Ico_right (by omega) hx))
          have hs_I3 : ∑ x ∈ Finset.Ico (A₀ + Q) B₀, w x =
              ∑ i : Fin L₃, (((Φ S).2.2.1 i).val + 1) := by
            have heq_len : (A₀ + Q) + L₃ = B₀ := by omega
            rw [← heq_len]
            exact hblock (by omega) (fun x hx ↦
              hk1 x (Finset.Ico_subset_Ico (by omega) (by omega) hx))
          have hs_I4 : ∑ x ∈ Finset.Ico (B₀ + Q) m, w x =
              ∑ i : Fin L₄, (((Φ S).2.2.2 i).val + 1) := by
            have heq_len : (B₀ + Q) + L₄ = m := by omega
            rw [← heq_len]
            exact hblock (by omega) (fun x hx ↦
              hk1 x (Finset.Ico_subset_Ico (by omega) (by omega) hx))
          have hs_pair : (∑ x ∈ Finset.Ico A₀ (A₀ + Q), w x) +
              (∑ x ∈ Finset.Ico B₀ (B₀ + Q), w x) =
              ∑ i : Fin Q, badPairSum ((Φ S).1.2 i) := by
            rw [Finset.sum_Ico_eq_sum_range w A₀ (A₀ + Q), Nat.add_sub_cancel_left,
              Finset.sum_Ico_eq_sum_range w B₀ (B₀ + Q), Nat.add_sub_cancel_left,
              ← Finset.sum_range_reflect (fun k ↦ w (B₀ + k)) Q, ← Finset.sum_add_distrib,
              ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hi := i.isLt
            have hrefl : B₀ + (Q - 1 - i.val) = S_sum - (A₀ + i.val) := by omega
            rw [hrefl]
            have hd := hpair_decode
              (hk1 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
              (hk1 _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
              (hpair_bad S hSm i)
            dsimp only [Φ, w]
            exact hd.2.2.2.symm
          rw [hs_I1, hs_I2, hs_I3, hs_I4]
          linarith [hs_pair]
      refine hsum_inj.trans ?_
      have hfact : (∑ t : _, wDom t) =
          (∑ f : Fin M → Fin 3, ∏ i : Fin M, z ^ ((f i).val + 1)) *
          (∑ f : Fin Q → Fin 3, ∏ i : Fin Q, z ^ badPairSum (f i)) *
          (∑ f : Fin L₂ → Fin 2, ∏ i : Fin L₂, z ^ ((f i).val + 1)) *
          (∑ f : Fin L₃ → Fin 2, ∏ i : Fin L₃, z ^ ((f i).val + 1)) *
          (∑ f : Fin L₄ → Fin 2, ∏ i : Fin L₄, z ^ ((f i).val + 1)) := by
        dsimp only [wDom]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hfact]
      have hid := goldenRatio_inv_identities
      have hf2 : ∀ L : ℕ, (∑ f : Fin L → Fin 2, ∏ i : Fin L, z ^ ((f i).val + 1)) = 1 := by
        intro L
        have huniv : (Finset.univ : Finset (Fin L → Fin 2)) =
            Fintype.piFinset fun _ : Fin L ↦ (Finset.univ : Finset (Fin 2)) := by
          ext f
          simp
        rw [huniv, ← Finset.sum_pow' Finset.univ (fun d : Fin 2 ↦ z ^ (d.val + 1)) L,
          Fin.sum_univ_two]
        have h01 : ((0 : Fin 2) : ℕ) = 0 ∧ ((1 : Fin 2) : ℕ) = 1 := ⟨rfl, rfl⟩
        rw [h01.1, h01.2]
        simpa only [zero_add, pow_one, z, one_pow] using congr_arg (· ^ L) hid.1
      rw [hf2 L₂, hf2 L₃, hf2 L₄, mul_one, mul_one, mul_one]
      have hfQ : (∑ f : Fin Q → Fin 3, ∏ i : Fin Q, z ^ badPairSum (f i)) = z ^ Q := by
        have huniv : (Finset.univ : Finset (Fin Q → Fin 3)) =
            Fintype.piFinset fun _ : Fin Q ↦ (Finset.univ : Finset (Fin 3)) := by
          ext f
          simp
        rw [huniv, ← Finset.sum_pow' Finset.univ (fun p : Fin 3 ↦ z ^ badPairSum p) Q, hid.2.2]
      have hfM : (∑ f : Fin M → Fin 3, ∏ i : Fin M, z ^ ((f i).val + 1)) ≤ (2 : ℝ) ^ M := by
        have huniv : (Finset.univ : Finset (Fin M → Fin 3)) =
            Fintype.piFinset fun _ : Fin M ↦ (Finset.univ : Finset (Fin 3)) := by
          ext f
          simp
        rw [huniv, ← Finset.sum_pow' Finset.univ (fun d : Fin 3 ↦ z ^ (d.val + 1)) M,
          Fin.sum_univ_three]
        refine pow_le_pow_left₀ (by positivity) ?_ M
        have h012 : ((0 : Fin 3) : ℕ) = 0 ∧ ((1 : Fin 3) : ℕ) = 1 ∧ ((2 : Fin 3) : ℕ) = 2 :=
          ⟨rfl, rfl, rfl⟩
        rw [h012.1, h012.2.1, h012.2.2]
        simpa only [zero_add, pow_one, z] using hid.2.1
      rw [hfQ]
      exact mul_le_mul_of_nonneg_right hfM (pow_nonneg hz_pos.le Q)
    have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
    have hdiv_le : (Bad.ncard : ℝ) / Real.goldenRatio ^ g ≤ (2 : ℝ) ^ M * z ^ Q := by
      rw [div_le_iff₀ hφ_pos]
      have hmul := mul_le_mul_of_nonneg_right hzg_le hφ_pos.le
      have hzf : z ^ g * Real.goldenRatio ^ g = 1 := by
        dsimp only [z]
        rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
      calc
        (Bad.ncard : ℝ) = (z ^ g * (Bad.ncard : ℝ)) * Real.goldenRatio ^ g := by
          rw [mul_right_comm, hzf, one_mul]
        _ ≤ (2 : ℝ) ^ M * z ^ Q * Real.goldenRatio ^ g := hmul
    refine hdiv_le.trans ?_
    have h2_le_φ2 : (2 : ℝ) ≤ Real.goldenRatio ^ 2 := by
      rw [Real.goldenRatio_sq]
      linarith [Real.one_lt_goldenRatio]
    have h2M_le : (2 : ℝ) ^ M ≤ Real.goldenRatio ^ (2 * M) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h2_le_φ2 M
    have h2M_lt_Q : 2 * M + g / 20 ≤ Q := by
      dsimp only [Q]
      omega
    calc
      (2 : ℝ) ^ M * z ^ Q ≤ Real.goldenRatio ^ (2 * M) * z ^ Q :=
        mul_le_mul_of_nonneg_right h2M_le (pow_nonneg hz_pos.le Q)
      _ = z ^ (Q - 2 * M) := by
        have hQ_split : Q = 2 * M + (Q - 2 * M) := by omega
        nth_rw 1 [hQ_split]
        rw [pow_add, ← mul_assoc]
        have hzf2 : Real.goldenRatio ^ (2 * M) * z ^ (2 * M) = 1 := by
          dsimp only [z]
          rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
        rw [hzf2, one_mul]
      _ ≤ z ^ (g / 20) := pow_le_pow_of_le_one hz_pos.le
        (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio).le (by omega)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty, Nat.cast_zero, zero_div]
    positivity

private theorem ncard_zhao_fixed_m_p_le {g M m : ℕ} (_hM : 1 ≤ M) (hm : M + 1 ≤ m)
    {L U₀ : Finset ℕ} (hp : (L, U₀) ∈ zhaoConfigSet M) :
    let Fib := {S ∈ depthThreeSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor = 2 * m + M + 1 ∧
      (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L ∧
      (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀}
    (Fib.ncard : ℝ) / Real.goldenRatio ^ g ≤
      Real.goldenRatio ^ (-((M + L.card + U₀.card : ℕ) : ℤ)) := by
  classical
  intro Fib
  have hfin : Fib.Finite := (finite_numericalSemigroupsOfGenus g).subset
    (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
  rcases mem_zhaoConfigSet.mp hp with ⟨hL_I, hU₀_I, _, hLU, _⟩
  dsimp only at hL_I hU₀_I hLU
  set z := Real.goldenRatio⁻¹
  have hz_pos : 0 < z := inv_pos.mpr Real.goldenRatio_pos
  set L_tail := m - 1 - M
  let ψ : AddSubmonoid ℕ → Fin L_tail → Fin 2 :=
    fun S i ↦ ⟨min (kunzCoord S (M + 1 + i.val)) 1, by omega⟩
  have hkunz_fib : ∀ S ∈ Fib,
      (∀ r ∈ Finset.Icc 1 M,
        kunzCoord S r = (if r ∈ L then 1 else 0) + (if r ∈ U₀ then 1 else 0)) ∧
      (∀ r ∈ Finset.Ico (M + 1) m, kunzCoord S r ≤ 1) := by
    intro S hS
    have hS3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS.1
    refine ⟨fun r hrI ↦ ?_, fun r hr ↦ ?_⟩
    · have hle2 : kunzCoord S r ≤ 2 := kunzCoord_le_of_add_one_mul_add_mem
        (mem_of_numericalConductor_le hS3.1.1 (by
          have := (Finset.mem_Icc.mp hrI).2
          rw [hS.2.1, hS.2.2.1]
          omega))
      have hk2 : 2 ≤ kunzCoord S r ↔ r ∈ L := by
        rw [← hS.2.2.2.1, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hrI, h⟩, fun h ↦ h.2⟩
      have hk1 : 1 ≤ kunzCoord S r ↔ r ∈ U₀ := by
        rw [← hS.2.2.2.2, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hrI, h⟩, fun h ↦ h.2⟩
      by_cases hrL : r ∈ L
      · have hge2 := hk2.mpr hrL
        rw [ite_eq_left hrL, ite_eq_left (hLU hrL)]
        omega
      · have hlt2 := mt hk2.mp hrL
        rw [ite_eq_right hrL, zero_add]
        by_cases hrU : r ∈ U₀
        · have hge1 := hk1.mpr hrU
          rw [ite_eq_left hrU]
          omega
        · have hlt1 := mt hk1.mp hrU
          rw [ite_eq_right hrU]
          omega
    · have hr' := Finset.mem_Ico.mp hr
      refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hS3.1.1 ?_)
      rw [hS.2.1, hS.2.2.1]
      omega
  have hzg_le : z ^ g * (Fib.ncard : ℝ) ≤ z ^ (M + L.card + U₀.card) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
    have hinj_le : ∑ _S ∈ hfin.toFinset, z ^ g ≤
        ∑ f : Fin L_tail → Fin 2,
          z ^ (M + L.card + U₀.card) * ∏ i : Fin L_tail, z ^ ((f i).val + 1) := by
      refine Finset.sum_le_sum_of_injOn ψ ?_ (Finset.subset_univ _) (fun S hSm ↦ ?_)
        (fun _ _ _ ↦ by positivity)
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
        have hS₁3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS₁.1
        have hS₂3 := mem_depthThreeSemigroupsOfGenus_iff.mp hS₂.1
        obtain ⟨hkM₁, hkt₁⟩ := hkunz_fib S₁ hS₁
        obtain ⟨hkM₂, hkt₂⟩ := hkunz_fib S₂ hS₂
        refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁3.1.1 hS₂3.1.1
          (hS₁.2.1.trans hS₂.2.1.symm) fun r hr ↦ ?_
        rw [hS₁.2.1] at hr
        have hr' := Finset.mem_Ico.mp hr
        by_cases hrM : r ≤ M
        · have hrI : r ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨hr'.1, hrM⟩
          rw [hkM₁ r hrI, hkM₂ r hrI]
        · let i : Fin L_tail := ⟨r - (M + 1), by omega⟩
          have hv := congr_arg Fin.val (congr_fun heq i)
          dsimp only [ψ] at hv
          have hidx : M + 1 + i.val = r := by
            dsimp only [i]
            omega
          have hr_hi : r ∈ Finset.Ico (M + 1) m := Finset.mem_Ico.mpr ⟨by omega, hr'.2⟩
          rw [hidx, min_eq_left (hkt₁ r hr_hi), min_eq_left (hkt₂ r hr_hi)] at hv
          exact hv
      · rw [Set.Finite.mem_toFinset] at hSm
        have hSm3 := mem_depthThreeSemigroupsOfGenus_iff.mp hSm.1
        obtain ⟨hkM, hkt⟩ := hkunz_fib S hSm
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine le_of_eq (congr_arg (z ^ ·) ?_)
        have hg_eq := sum_Ico_kunzCoord_add_one_eq_numericalGenus hSm3.1.1
        rw [hSm.2.1, hSm3.1.2] at hg_eq
        rw [← hg_eq, ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ M + 1) hm]
        have hs1 : ∑ r ∈ Finset.Ico 1 (M + 1), (kunzCoord S r + 1) = M + L.card + U₀.card := by
          have hIco_eq : Finset.Ico 1 (M + 1) = Finset.Icc 1 M := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          rw [hIco_eq, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul,
            mul_one, Finset.sum_congr rfl (fun r hr ↦ hkM r hr), Finset.sum_add_distrib,
            Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
            Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hL_I, Finset.inter_eq_right.mpr hU₀_I]
          omega
        have hs2 : ∑ r ∈ Finset.Ico (M + 1) m, (kunzCoord S r + 1) =
            ∑ i : Fin L_tail, ((ψ S i).val + 1) := by
          have heq_len : (M + 1) + L_tail = m := by omega
          rw [← heq_len,
            Finset.sum_Ico_eq_sum_range (fun r ↦ kunzCoord S r + 1) (M + 1) (M + 1 + L_tail),
            Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi := i.isLt
          dsimp only [ψ]
          rw [min_eq_left (hkt _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))]
        rw [hs1, hs2]
    refine hinj_le.trans ?_
    rw [← Finset.mul_sum]
    have huniv : (Finset.univ : Finset (Fin L_tail → Fin 2)) =
        Fintype.piFinset fun _ : Fin L_tail ↦ (Finset.univ : Finset (Fin 2)) := by
      ext f
      simp
    rw [huniv, ← Finset.sum_pow' Finset.univ (fun d : Fin 2 ↦ z ^ (d.val + 1)) L_tail,
      Fin.sum_univ_two]
    have h01 : ((0 : Fin 2) : ℕ) = 0 ∧ ((1 : Fin 2) : ℕ) = 1 := ⟨rfl, rfl⟩
    rw [h01.1, h01.2]
    have hid := goldenRatio_inv_identities.1
    simpa only [zero_add, pow_one, z, one_pow, mul_one] using
      le_of_eq (congr_arg (z ^ (M + L.card + U₀.card) * · ^ L_tail) hid)
  have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
  rw [div_le_iff₀ hφ_pos]
  have hmul := mul_le_mul_of_nonneg_right hzg_le hφ_pos.le
  have hzf : z ^ g * Real.goldenRatio ^ g = 1 := by
    dsimp only [z]
    rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  have hz_eq : z ^ (M + L.card + U₀.card) =
      Real.goldenRatio ^ (-((M + L.card + U₀.card : ℕ) : ℤ)) := by
    dsimp only [z]
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [hz_eq] at hmul
  calc
    (Fib.ncard : ℝ) = (z ^ g * (Fib.ncard : ℝ)) * Real.goldenRatio ^ g := by
      rw [mul_right_comm, hzf, one_mul]
    _ ≤ Real.goldenRatio ^ (-((M + L.card + U₀.card : ℕ) : ℤ)) * Real.goldenRatio ^ g := hmul

/-- Exponential bound on the normalized cardinality of the large-remainder depth-three stratum
`{S ∈ 𝒮_g^{≤ 3} | 2 m(S) < c(S) ∧ g ≤ 100 (c(S) - 1 - 2 m(S))}`. -/
theorem ncard_largeM_depthThree_le (g : ℕ) :
    ({S ∈ depthThreeSemigroupsOfGenus g |
      2 * S.numericalMultiplicity < S.numericalConductor ∧
      g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity)}.ncard : ℝ) /
      Real.goldenRatio ^ g ≤
      2 * ((g : ℝ) + 1) ^ 3 * ((99 : ℝ) / 100) ^ (g / 100) := by
  classical
  set Large := {S ∈ depthThreeSemigroupsOfGenus g |
    2 * S.numericalMultiplicity < S.numericalConductor ∧
    g ≤ 100 * (S.numericalConductor - 1 - 2 * S.numericalMultiplicity)}
  have hfin : Large.Finite := (finite_numericalSemigroupsOfGenus g).subset
    (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
  let Mfn : AddSubmonoid ℕ → ℕ := fun S ↦ S.numericalConductor - 1 - 2 * S.numericalMultiplicity
  let pairs := ((Finset.range (g + 1)).filter (fun M ↦ 1 ≤ M ∧ g ≤ 100 * M)) ×ˢ
    Finset.Icc 2 (g + 1)
  have hmaps : ∀ S ∈ hfin.toFinset, (Mfn S, S.numericalMultiplicity) ∈ pairs := by
    intro S hSm
    rw [Set.Finite.mem_toFinset] at hSm
    rcases hSm with ⟨hS3, hgt, hge⟩
    obtain ⟨hSg, hc3⟩ := mem_depthThreeSemigroupsOfGenus_iff.mp hS3
    set m := S.numericalMultiplicity
    have hm_pos := numericalMultiplicity_pos hSg.1
    have hm_mem := numericalMultiplicity_mem hSg.1
    have hm_le := numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSg
    have hF_not : S.numericalConductor - 1 ∉ S :=
      numericalConductor_sub_one_notMem (by omega)
    have h2m_mem : 2 * m ∈ S := by simpa [two_mul] using S.add_mem hm_mem hm_mem
    have hF_ne2m : S.numericalConductor - 1 ≠ 2 * m := fun heq ↦ hF_not (heq ▸ h2m_mem)
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    dsimp only [Mfn]
    exact ⟨⟨by omega, by omega, hge⟩, ⟨by omega, hm_le⟩⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum,
    div_eq_mul_inv, Finset.sum_mul]
  have hterm : ∀ q ∈ pairs,
      (((hfin.toFinset.filter (fun S ↦ (Mfn S, S.numericalMultiplicity) = q)).card : ℕ) : ℝ) /
        Real.goldenRatio ^ g ≤
        2 * ((g : ℝ) + 1) * ((99 : ℝ) / 100) ^ (g / 100) := by
    rintro ⟨M, m⟩ hq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨_, hM1, hMg⟩, _⟩
    set FibMm := hfin.toFinset.filter (fun S ↦ (Mfn S, S.numericalMultiplicity) = (M, m))
    by_cases hmM : M + 1 ≤ m
    · let tagP : AddSubmonoid ℕ → Finset ℕ × Finset ℕ := fun S ↦
        ((Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r),
         (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r))
      have hmapsP : ∀ S ∈ FibMm, tagP S ∈ zhaoConfigSet M := by
        intro S hSm
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Prod.mk.injEq] at hSm
        rcases hSm with ⟨⟨hS3, hgt, _⟩, hMeq, hmeq⟩
        obtain ⟨hSg, _⟩ := mem_depthThreeSemigroupsOfGenus_iff.mp hS3
        have hF_not : S.numericalConductor - 1 ∉ S :=
          numericalConductor_sub_one_notMem (by omega)
        rw [mem_zhaoConfigSet]
        dsimp only [tagP]
        refine ⟨Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_Icc.mpr ⟨hM1, le_rfl⟩, ?_⟩
          rw [← mul_add_notMem_iff_le_kunzCoord hSg.1 hM1 (by omega) 2]
          have heqF : 2 * S.numericalMultiplicity + M = S.numericalConductor - 1 := by
            dsimp only [Mfn] at hMeq
            omega
          rwa [heqF]
        · intro r hr
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, by omega⟩
        · intro a ha b hb hab
          rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at ha hb
          rw [Finset.mem_filter] at hab
          have haI := Finset.mem_Icc.mp ha.1
          have hbI := Finset.mem_Icc.mp hb.1
          have habI := Finset.mem_Icc.mp hab.1
          have hma : S.numericalMultiplicity + a ∈ S := by
            have h := mt (mul_add_notMem_iff_le_kunzCoord hSg.1 haI.1 (by omega) 1).mp (ha.2 ha.1)
            rwa [one_mul, not_not] at h
          have hmb : S.numericalMultiplicity + b ∈ S := by
            have h := mt (mul_add_notMem_iff_le_kunzCoord hSg.1 hbI.1 (by omega) 1).mp (hb.2 hb.1)
            rwa [one_mul, not_not] at h
          have hnot2 := (mul_add_notMem_iff_le_kunzCoord hSg.1 habI.1 (by omega) 2).mpr hab.2
          exact hnot2 ((show 2 * S.numericalMultiplicity + (a + b) =
            (S.numericalMultiplicity + a) + (S.numericalMultiplicity + b) by ring) ▸
            S.add_mem hma hmb)
      have hle_zw : (FibMm.card : ℝ) / Real.goldenRatio ^ g ≤ zhaoWeight M := by
        rw [Finset.card_eq_sum_card_fiberwise hmapsP, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul,
          zhaoWeight_def]
        refine Finset.sum_le_sum ?_
        rintro ⟨L, U₀⟩ hp
        dsimp only
        rw [← div_eq_mul_inv]
        have hfin_fp : {S ∈ depthThreeSemigroupsOfGenus g |
            S.numericalMultiplicity = m ∧ S.numericalConductor = 2 * m + M + 1 ∧
            (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L ∧
            (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀}.Finite :=
          (finite_numericalSemigroupsOfGenus g).subset
            (fun _ h ↦ (mem_depthThreeSemigroupsOfGenus_iff.mp h.1).1)
        have hcard_sub : (FibMm.filter (fun S ↦ tagP S = (L, U₀))).card ≤
            {S ∈ depthThreeSemigroupsOfGenus g |
              S.numericalMultiplicity = m ∧ S.numericalConductor = 2 * m + M + 1 ∧
              (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L ∧
              (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀}.ncard := by
          rw [Set.ncard_eq_toFinset_card _ hfin_fp]
          refine Finset.card_le_card fun S hS ↦ ?_
          rw [Finset.mem_filter, Finset.mem_filter, Set.Finite.mem_toFinset, Prod.mk.injEq,
            Prod.ext_iff] at hS
          rw [Set.Finite.mem_toFinset]
          rcases hS with ⟨⟨⟨hS3, hgt, _⟩, hMeq, hmeq⟩, hp1, hp2⟩
          dsimp only [Mfn] at hMeq
          exact ⟨hS3, hmeq, by omega, hp1, hp2⟩
        have hdiv_mono : (((FibMm.filter (fun S ↦ tagP S = (L, U₀))).card : ℕ) : ℝ) /
            Real.goldenRatio ^ g ≤
            ({S ∈ depthThreeSemigroupsOfGenus g |
              S.numericalMultiplicity = m ∧ S.numericalConductor = 2 * m + M + 1 ∧
              (Finset.Icc 1 M).filter (fun r ↦ 2 ≤ kunzCoord S r) = L ∧
              (Finset.Icc 1 M).filter (fun r ↦ 1 ≤ kunzCoord S r) = U₀}.ncard : ℝ) /
              Real.goldenRatio ^ g :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_sub)
            (pow_nonneg Real.goldenRatio_pos.le g)
        exact hdiv_mono.trans (ncard_zhao_fixed_m_p_le hM1 hmM hp)
      refine hle_zw.trans ((zhaoWeight_le M).trans ?_)
      have hM_le : (M : ℝ) ≤ (g : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ g + 1)
      have hpow_le : ((99 : ℝ) / 100) ^ M ≤ ((99 : ℝ) / 100) ^ (g / 100) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact mul_le_mul (by linarith) hpow_le (by positivity) (by positivity)
    · have hempty : FibMm = ∅ := by
        ext S
        simp only [FibMm, Finset.mem_filter, Set.Finite.mem_toFinset, Large,
          mem_depthThreeSemigroupsOfGenus_iff, Prod.mk.injEq, Finset.notMem_empty, iff_false,
          not_and]
        rintro ⟨⟨_, hc3⟩, hgt, _⟩ hMeq hmeq
        dsimp only [Mfn] at hMeq
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  have hcard_pairs : (pairs.card : ℝ) ≤ ((g : ℝ) + 1) ^ 2 := by
    dsimp only [pairs]
    rw [Finset.card_product]
    have hc1 : ((Finset.range (g + 1)).filter (fun M ↦ 1 ≤ M ∧ g ≤ 100 * M)).card ≤ g + 1 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hc2 : (Finset.Icc 2 (g + 1)).card ≤ g + 1 := by
      rw [Nat.card_Icc]
      omega
    have hmul : ((Finset.range (g + 1)).filter (fun M ↦ 1 ≤ M ∧ g ≤ 100 * M)).card *
        (Finset.Icc 2 (g + 1)).card ≤ (g + 1) * (g + 1) := Nat.mul_le_mul hc1 hc2
    calc
      (((Finset.range (g + 1)).filter (fun M ↦ 1 ≤ M ∧ g ≤ 100 * M)).card *
          (Finset.Icc 2 (g + 1)).card : ℕ)
          ≤ (((g + 1) * (g + 1) : ℕ) : ℝ) := by exact_mod_cast hmul
      _ = ((g : ℝ) + 1) ^ 2 := by
        push_cast
        ring
  calc
    ∑ q ∈ pairs,
        (((hfin.toFinset.filter (fun S ↦ (Mfn S, S.numericalMultiplicity) = q)).card : ℕ) : ℝ) *
          (Real.goldenRatio ^ g)⁻¹
        ≤ ∑ _q ∈ pairs, 2 * ((g : ℝ) + 1) * ((99 : ℝ) / 100) ^ (g / 100) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [← div_eq_mul_inv]
          exact hterm q hq
    _ = (pairs.card : ℝ) * (2 * ((g : ℝ) + 1) * ((99 : ℝ) / 100) ^ (g / 100)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((g : ℝ) + 1) ^ 2 * (2 * ((g : ℝ) + 1) * ((99 : ℝ) / 100) ^ (g / 100)) :=
          mul_le_mul_of_nonneg_right hcard_pairs (by positivity)
    _ = 2 * ((g : ℝ) + 1) ^ 3 * ((99 : ℝ) / 100) ^ (g / 100) := by ring

end ExponentialBadSetBounds

end PaperLib.AddSubmonoid
