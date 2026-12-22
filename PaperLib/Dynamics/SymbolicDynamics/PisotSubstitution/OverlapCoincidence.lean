/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFast

import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.GeneralConjecture
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeHistoryRank
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralDiscrepancy

/-!
# Coincidences of overlapping Pisot supertiles

A nonzero slow cycle exists even for a one-sheeted history factor. Comparing it with
the fast cycle of two disjoint descendant families forces a common positioned letter.
Stable prefix bounds then reduce overlaps of two fixed inflated words to finitely many
integer displacements. Neither input word needs to be legal.

## Main results

* `exists_common_descendant_of_overlap` gives a common positioned descendant for every
  positive overlap, including the case of a single letter.
* `finite_prefix_offsets` gives finitely many offsets of absolute physical height at most
  `R` across all inflation depths of two fixed words, for any positive letter lengths.

## References

* M. Hollander and B. Solomyak, *Two-symbol Pisot substitutions have pure discrete spectrum*,
  Ergodic Theory Dynam. Systems 23(2) (2003), 533–540. DOI 10.1017/S0143385702001384.
* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72, Thm. 5.3.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
-/

public section

noncomputable section
namespace PaperLib.Pisot.Native

open Set Function MeasureTheory
open scoped BigOperators Matrix

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- On a one-letter alphabet a nonzero integral displacement moves a tile by at least
its own length, precluding positive overlap. -/
private theorem offset_eq_zero_of_subsingleton [Subsingleton Letter] (ℓ : Letter → ℝ)
    (i : Letter) (z : Population) (hi : 0 < ℓ i) (ho : PositiveParentOverlap ℓ i i z) :
    z = 0 := by
  obtain ⟨a, b, hab, ha, hb, hza, hbz⟩ := ho
  have hh : physicalHeight ℓ z = ℓ i * (z i : ℝ) := by
    rw [physicalHeight_eq_int_dot, dotProduct]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    exact (hj (Subsingleton.elim j i)).elim
  have hup : z i < 1 := by
    by_contra! h
    have h' : (1 : ℝ) ≤ z i := by exact_mod_cast h
    have hle : ℓ i ≤ physicalHeight ℓ z := by
      rw [hh]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h' hi.le
    exact hab.not_ge (hb.trans (hle.trans hza))
  have hlo : -1 < z i := by
    by_contra! h
    have h' : (z i : ℝ) ≤ -1 := by exact_mod_cast h
    have hle : physicalHeight ℓ z ≤ -ℓ i := by
      rw [hh]
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left h' hi.le
    have hn : physicalHeight ℓ z + ℓ i ≤ 0 := by
      simpa only [neg_add_cancel] using add_le_add hle (le_refl (ℓ i))
    exact hab.not_ge (hbz.trans (hn.trans ha))
  funext j
  rw [Subsingleton.elim j i, Pi.zero_apply]
  omega

/-- For a primitive irreducible Pisot substitution `σ` with eigenvalue `β` and Perron lengths
`ℓ`, two parents with `PositiveParentOverlap ℓ i j z` share a positioned descendant at a common
inflation depth `n`. On a one-letter alphabet the parents already coincide at depth zero. -/
theorem exists_common_descendant_of_overlap
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (i j : Letter) (z : Population) (ho : PositiveParentOverlap ℓ i j z) :
    ∃ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) ∧
      e ∈ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j]) := by
  by_cases htwo : 2 ≤ AlphabetSize.card
  · let : Nat.AtLeastTwo AlphabetSize.card := ⟨htwo⟩
    obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
    let : MeasurableSpace d.historyGroup := borel _
    let : BorelSpace d.historyGroup := ⟨rfl⟩
    obtain ⟨o⟩ := NativeHistory.nonempty hp hl (zero_lt_one.trans hP.right.left).ne'
    obtain ⟨⟨C, hne, hcl, hsmall⟩, _⟩ := d.exists_small_cycle_and_history_rank hP o
    exact exists_common_descendant_of_small_cycle σ β ℓ hP hl
      (native_cycleNormComparison σ β ℓ hP hl) C hne hcl hsmall i j z ho
  have : Subsingleton Letter := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have hz := offset_eq_zero_of_subsingleton ℓ i z (hl.left i) ho
  subst z
  refine ⟨0, (0, i), ?_⟩
  simp [iterWord_zero, occurrences_cons]

private theorem prefix_bound (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f)
    (hq : q ⬝ᵥ f = 0) (w : Word) :
    ∃ K : ℝ, ∀ (n : ℕ) (p : Word) (i : Letter) (r : Word), iterWord σ n w = p ++ i :: r →
      |physicalHeight q (population p)| ≤ K := by
  classical
  let D := properPrefixDigits σ ∪
    (Finset.range (w.length + 1)).image (fun i ↦ population (w.take i))
  obtain ⟨b, hb, hs, hd⟩ := stable_population_majorant σ β hP f q hf0 hf hq D
  refine ⟨∑' j, b j, ?_⟩
  have digits (n : ℕ) (p : Word) (i : Letter) (r : Word)
      (he : iterWord σ n w = p ++ i :: r) :
      ∃ v : Fin (n + 1) → Population, (∀ j, v j ∈ D) ∧
        population p = ∑ j, (pushPopulation σ)^[j.val] (v j) := by
    induction n generalizing p i r with
    | zero =>
      rw [iterWord_zero] at he
      refine ⟨fun _ ↦ population p, fun _ ↦ Finset.mem_union_right _ ?_, by simp⟩
      refine Finset.mem_image.mpr ⟨p.length, Finset.mem_range.mpr ?_, ?_⟩
      · rw [he, List.length_append]; omega
      · rw [he, List.take_left]
    | succ n ih =>
      obtain ⟨t, a, s, d, ht, hmem, heq⟩ := remove_last_prefix_digit σ (iterWord σ n w) p i r he
      obtain ⟨v, hv, hv'⟩ := ih t a s ht
      refine ⟨Fin.cons d v, fun j ↦ Fin.cases (Finset.mem_union_left _ hmem) hv j, ?_⟩
      rw [Fin.sum_univ_succ, heq, hv', map_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply, Function.iterate_succ_apply']
      exact add_comm _ _
  intro n p i r he
  obtain ⟨v, hv, heq⟩ := digits n p i r he
  rw [heq, map_sum]
  calc
    _ ≤ ∑ j : Fin (n + 1), |physicalHeight q ((pushPopulation σ)^[j.val] (v j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), b j.val := Finset.sum_le_sum (fun j _ ↦ hd _ _ (hv j))
    _ = ∑ j ∈ Finset.range (n + 1), b j := Fin.sum_univ_eq_sum_range b _
    _ ≤ ∑' j, b j := hs.sum_le_tsum _ (fun j _ ↦ hb j)

/-- For a primitive irreducible Pisot substitution `σ` with eigenvalue `β` and arbitrary
positive lengths `ℓ`, one finite set `D` contains every proper prefix difference
`population q - population p` of absolute physical height at most `R`, uniformly over all
inflation depths `n` of the two fixed words `v` and `w`. -/
theorem finite_prefix_offsets (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hℓ : ∀ i, 0 < ℓ i)
    (v w : Word) (R : ℝ) :
    ∃ D : Set Population, D.Finite ∧
      ∀ (n : ℕ) (p q : Word) (i j : Letter) (r s : Word),
        iterWord σ n v = p ++ i :: r → iterWord σ n w = q ++ j :: s →
        |physicalHeight ℓ (population q - population p)| ≤ R →
        population q - population p ∈ D := by
  classical
  obtain ⟨f, hf, _, he⟩ := exists_native_perron_frequency σ β hp hP
  have hf0 : f ≠ 0 := fun h ↦ (hf 0).ne' (congrFun h 0)
  have hm : 0 < ℓ ⬝ᵥ f := Finset.sum_pos (fun i _ ↦ mul_pos (hℓ i) (hf i))
    Finset.univ_nonempty
  let c (i : Letter) := f i / (ℓ ⬝ᵥ f)
  let row (i j : Letter) := (if i = j then (1 : ℝ) else 0) - c i * ℓ j
  have evalRow (i : Letter) (x : Letter → ℝ) :
      row i ⬝ᵥ x = x i - c i * (ℓ ⬝ᵥ x) := by
    simp [dotProduct, row, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hr (i : Letter) : row i ⬝ᵥ f = 0 := by
    rw [evalRow]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hm.ne', sub_self]
  choose A hA using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) v
  choose B hB using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) w
  choose N hN using fun i ↦ exists_nat_gt (B i + A i + |c i| * R)
  refine ⟨Set.univ.pi (fun i ↦ Icc (-(N i : ℤ)) (N i : ℤ)),
    Set.Finite.pi (fun i ↦ finite_Icc _ _), ?_⟩
  intro n p q i j r s hv hw hR a _
  let z := population q - population p
  have hz : (z a : ℝ) = physicalHeight (row a) z + c a * physicalHeight ℓ z := by
    rw [physicalHeight_eq_int_dot, physicalHeight_eq_int_dot, evalRow, sub_add_cancel]
  have ha : |(z a : ℝ)| ≤ N a := by
    rw [hz]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hN a).le)
    · dsimp only [z]
      rw [map_sub]
      exact (abs_sub _ _).trans (add_le_add (hB a n q j s hw) (hA a n p i r hv))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

end PaperLib.Pisot.Native
