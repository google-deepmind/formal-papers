module

public import PaperLib.NumberTheory.NumericalSemigroup.Ordinarization
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Kunz Coordinates and Exponential Tail Bounds Above Five Multiplicities

This module formalizes the Kunz coordinate function `PaperLib.AddSubmonoid.kunzCoord S r`
(`1 ≤ r < m(S)`) of a numerical semigroup `S : AddSubmonoid ℕ`, proves Selmer's genus identity and
Kunz's subadditivity inequalities directly in Kunz coordinates, establishes uniqueness of a
numerical semigroup from its multiplicity and Kunz coordinates, and proves that the number of
numerical semigroups of genus `g` satisfying `5 m(S) < c(S)` is at most `6 (g + 1)^2 (8 / 5)^g`,
hence `o(φ^g)` as `g → ∞`.

## Main definitions

- `PaperLib.AddSubmonoid.kunzCoord`: the Kunz coordinate `d_r(S)` at residue `r`, defined as the
  least `q : ℕ` such that `(q + 1) m(S) + r ∈ S`.

## Main results

- `PaperLib.AddSubmonoid.add_one_kunzCoord_mul_add_mem`,
  `PaperLib.AddSubmonoid.kunzCoord_le_of_add_one_mul_add_mem`,
  `PaperLib.AddSubmonoid.mul_add_notMem_iff_le_kunzCoord`,
  `PaperLib.AddSubmonoid.kunzCoord_ordinaryNumericalSemigroup`,
  `PaperLib.AddSubmonoid.kunzCoord_closure_two_odd`:
  residue-gap characterization and exact evaluations on ordinary and `⟨2, 2g + 1⟩` semigroups.
- `PaperLib.AddSubmonoid.sum_Ico_kunzCoord_add_one_eq_numericalGenus`,
  `PaperLib.AddSubmonoid.eq_of_numericalMultiplicity_eq_of_kunzCoord_eq`,
  `PaperLib.AddSubmonoid.kunzCoord_add_le`, `PaperLib.AddSubmonoid.kunzCoord_add_sub_le`,
  `PaperLib.AddSubmonoid.frobenius_kunzCoord_constraints`:
  Selmer's genus formula, injectivity of `(m(S), kunzCoord S)`, Kunz's subadditivity inequalities,
  and Frobenius-anchor pair bounds.
- `PaperLib.AddSubmonoid.sum_pi_frob_reflection_le`,
  `PaperLib.AddSubmonoid.ncard_conductor_gt_five_mul_multiplicity_le`,
  `PaperLib.AddSubmonoid.tendsto_ncard_conductor_gt_five_mul_div_goldenRatio_pow`:
  reflection block-factorization bound, exponential bound `6 (g + 1)^2 (8 / 5)^g` for
  `5 m(S) < c(S)`, and `o(φ^g)` decay.

## References

- E. Kunz, *Über die Klassifikation numerischer Halbgruppen*, Regensburger Mathematische Schriften
  **11**, Universität Regensburg, 1987.
- E. S. Selmer, *On the linear Diophantine problem of Frobenius*, J. Reine Angew. Math. **293/294**
  (1977), 1–17.
- A. Zhai, *Fibonacci-like growth of numerical semigroups of a given genus*, Semigroup Forum **86**
  (2013), no. 3, 634–662.
* Sogol Cyrusian, Nathan Kaplan, *Ordinarization numbers of numerical semigroups*,
  arXiv:2506.10222 (2025) (source licensed under CC BY 4.0).
-/

public section

open AddSubmonoid

namespace PaperLib.AddSubmonoid

section KunzCoordAPI

/-- The Kunz coordinate `d_r(S)` of an additive submonoid `S ≤ ℕ` at residue `r : ℕ`, defined as
the least `q : ℕ` such that `(q + 1) * S.numericalMultiplicity + r ∈ S`. For a numerical semigroup
`S` and `1 ≤ r < m(S)`, the gaps of `S` congruent to `r` modulo `m(S)` are precisely
`q * m(S) + r` for `0 ≤ q ≤ kunzCoord S r`. -/
noncomputable def kunzCoord (S : AddSubmonoid ℕ) (r : ℕ) : ℕ :=
  sInf {q : ℕ | (q + 1) * S.numericalMultiplicity + r ∈ S}

private theorem exists_add_one_mul_multiplicity_add_mem {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (r : ℕ) :
    ∃ q : ℕ, (q + 1) * S.numericalMultiplicity + r ∈ S := by
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  refine ⟨S.numericalConductor, mem_of_numericalConductor_le hS ?_⟩
  have hle : S.numericalConductor + 1 ≤ (S.numericalConductor + 1) * S.numericalMultiplicity :=
    Nat.le_mul_of_pos_right _ hm_pos
  omega

/-- For any numerical semigroup `S` and any `r : ℕ`,
`(kunzCoord S r + 1) * S.numericalMultiplicity + r ∈ S`. -/
theorem add_one_kunzCoord_mul_add_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (r : ℕ) :
    (kunzCoord S r + 1) * S.numericalMultiplicity + r ∈ S :=
  by
  have hex : {q : ℕ | (q + 1) * S.numericalMultiplicity + r ∈ S}.Nonempty :=
    exists_add_one_mul_multiplicity_add_mem hS r
  exact Nat.sInf_mem hex

/-- Upper bound criterion for `kunzCoord`: if `(q + 1) m(S) + r ∈ S`, then `kunzCoord S r ≤ q`. -/
theorem kunzCoord_le_of_add_one_mul_add_mem {S : AddSubmonoid ℕ} {q r : ℕ}
    (hmem : (q + 1) * S.numericalMultiplicity + r ∈ S) :
    kunzCoord S r ≤ q :=
  Nat.sInf_le hmem

/-- Residue-class gap characterization: for a numerical semigroup `S`, `1 ≤ r < m(S)`, and `q : ℕ`,
`q * m(S) + r ∉ S` holds if and only if `q ≤ kunzCoord S r`. -/
theorem mul_add_notMem_iff_le_kunzCoord {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {r : ℕ} (hr_pos : 1 ≤ r) (hr_lt : r < S.numericalMultiplicity) (q : ℕ) :
    q * S.numericalMultiplicity + r ∉ S ↔ q ≤ kunzCoord S r := by
  rcases q with _ | k
  · simp only [zero_mul, zero_add, Nat.zero_le, iff_true]
    intro hrS
    have hle := numericalMultiplicity_le hrS (by omega)
    omega
  · constructor
    · intro hnot
      by_contra hgt
      have hle : kunzCoord S r + 1 ≤ k + 1 := by omega
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
      have heq : (k + 1) * S.numericalMultiplicity + r =
          ((kunzCoord S r + 1) * S.numericalMultiplicity + r) +
            t * S.numericalMultiplicity := by
        rw [ht]
        ring
      rw [heq] at hnot
      exact hnot (S.add_mem (add_one_kunzCoord_mul_add_mem hS r)
        (by simpa [smul_eq_mul] using S.nsmul_mem (numericalMultiplicity_mem hS) t))
    · intro hle hmem
      have hk := kunzCoord_le_of_add_one_mul_add_mem hmem
      omega

/-- Every residue `1 ≤ r ≤ g` of `ordinaryNumericalSemigroup g` has Kunz coordinate `0`. -/
theorem kunzCoord_ordinaryNumericalSemigroup {g r : ℕ} (hr : 1 ≤ r) :
    kunzCoord (ordinaryNumericalSemigroup g) r = 0 := by
  refine Nat.eq_zero_of_le_zero (kunzCoord_le_of_add_one_mul_add_mem ?_)
  rw [numericalMultiplicity_ordinaryNumericalSemigroup, mem_ordinaryNumericalSemigroup_iff]
  right
  omega

/-- The unique nonzero residue `r = 1` of `⟨2, 2g + 1⟩` (`g ≥ 1`) has Kunz coordinate `g - 1`. -/
theorem kunzCoord_closure_two_odd {g : ℕ} (hg : 1 ≤ g) :
    kunzCoord (AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ)) 1 = g - 1 := by
  set S := AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_two_odd g
  have hm : S.numericalMultiplicity = 2 := by
    have h2 : 2 ∈ S := mem_closure_two_odd.mpr (Or.inl ⟨1, by ring⟩)
    refine le_antisymm (numericalMultiplicity_le h2 (by omega)) ?_
    have hm_mem : S.numericalMultiplicity ∈ AddSubmonoid.closure ({2, 2 * g + 1} : Set ℕ) :=
      numericalMultiplicity_mem hS
    have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
    rcases mem_closure_two_odd.mp hm_mem with ⟨k, hk⟩ | hge
    · omega
    · omega
  apply le_antisymm
  · refine kunzCoord_le_of_add_one_mul_add_mem ?_
    rw [hm, Nat.sub_add_cancel hg]
    exact mem_closure_two_odd.mpr (Or.inr (by omega))
  · rw [← mul_add_notMem_iff_le_kunzCoord hS le_rfl (by omega)]
    rw [hm, mem_closure_two_odd]
    rintro (⟨k, hk⟩ | hge)
    · omega
    · omega

/-- **Selmer's genus formula in Kunz coordinates**: for every numerical semigroup `S`,
`∑ r ∈ Finset.Ico 1 S.numericalMultiplicity, (kunzCoord S r + 1) = S.numericalGenus`. -/
theorem sum_Ico_kunzCoord_add_one_eq_numericalGenus {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∑ r ∈ Finset.Ico 1 S.numericalMultiplicity, (kunzCoord S r + 1) = S.numericalGenus := by
  classical
  set m := S.numericalMultiplicity
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  rw [numericalGenus_def, Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps]
  have hsum_card : ∑ r ∈ Finset.Ico 1 m, (kunzCoord S r + 1) =
      ((Finset.Ico 1 m).sigma (fun r ↦ Finset.range (kunzCoord S r + 1))).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.card_range]
  rw [hsum_card]
  refine Finset.card_bij (fun p _ ↦ p.2 * m + p.1) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
    rw [Set.Finite.mem_toFinset, mem_numericalGaps]
    exact (mul_add_notMem_iff_le_kunzCoord hS hp.1.1 hp.1.2 p.2).mpr (by omega)
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp₁ hp₂
    have hmod₁ : (p₁.2 * m + p₁.1) % m = p₁.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp₁.1.2]
    have hmod₂ : (p₂.2 * m + p₂.1) % m = p₂.1 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp₂.1.2]
    have hr_eq : p₁.1 = p₂.1 := by
      rw [← hmod₁, ← hmod₂, heq]
    have hdiv₁ : (p₁.2 * m + p₁.1) / m = p₁.2 := by
      rw [mul_comm p₁.2 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hp₁.1.2, add_zero]
    have hdiv₂ : (p₂.2 * m + p₂.1) / m = p₂.2 := by
      rw [mul_comm p₂.2 m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hp₂.1.2, add_zero]
    have hq_eq : p₁.2 = p₂.2 := by
      rw [← hdiv₁, ← hdiv₂, heq]
    exact Sigma.ext hr_eq (heq_of_eq hq_eq)
  · intro n hn
    rw [Set.Finite.mem_toFinset, mem_numericalGaps] at hn
    set r := n % m
    set q := n / m
    have hr_lt : r < m := Nat.mod_lt n hm_pos
    have hdiv : q * m + r = n := by
      dsimp only [q, r]
      rw [mul_comm (n / m) m, Nat.div_add_mod]
    have hr_ne : r ≠ 0 := by
      intro hr0
      apply hn
      rw [← hdiv, hr0, add_zero]
      simpa [smul_eq_mul] using S.nsmul_mem hm_mem q
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
    have hq_le : q ≤ kunzCoord S r :=
      (mul_add_notMem_iff_le_kunzCoord hS hr_pos hr_lt q).mp (hdiv.symm ▸ hn)
    refine ⟨⟨r, q⟩, ?_, hdiv⟩
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
    exact ⟨⟨hr_pos, hr_lt⟩, Nat.lt_succ_of_le hq_le⟩

/-- Two numerical semigroups with equal multiplicity and equal Kunz coordinates on `[1, m)` are
equal. -/
theorem eq_of_numericalMultiplicity_eq_of_kunzCoord_eq {S₁ S₂ : AddSubmonoid ℕ}
    (hS₁ : S₁.IsNumericalSemigroup) (hS₂ : S₂.IsNumericalSemigroup)
    (hm : S₁.numericalMultiplicity = S₂.numericalMultiplicity)
    (hk : ∀ r ∈ Finset.Ico 1 S₁.numericalMultiplicity, kunzCoord S₁ r = kunzCoord S₂ r) :
    S₁ = S₂ := by
  set m := S₁.numericalMultiplicity
  have hm_pos : 0 < m := numericalMultiplicity_pos hS₁
  ext n
  rw [← not_iff_not]
  set r := n % m
  set q := n / m
  have hr_lt : r < m := Nat.mod_lt n hm_pos
  have hdiv : q * m + r = n := by
    dsimp only [q, r]
    rw [mul_comm (n / m) m, Nat.div_add_mod]
  rcases eq_or_ne r 0 with hr0 | hr_ne
  · have hm₁ : q * m + r ∈ S₁ := by
      rw [hr0, add_zero]
      simpa [smul_eq_mul] using S₁.nsmul_mem (numericalMultiplicity_mem hS₁) q
    have hm₂ : q * m + r ∈ S₂ := by
      rw [hr0, add_zero, hm]
      simpa [smul_eq_mul] using S₂.nsmul_mem (numericalMultiplicity_mem hS₂) q
    rw [← hdiv]
    exact iff_of_false (not_not_intro hm₁) (not_not_intro hm₂)
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
    have h₁ := mul_add_notMem_iff_le_kunzCoord hS₁ hr_pos hr_lt q
    have h₂ := mul_add_notMem_iff_le_kunzCoord hS₂ hr_pos (hm ▸ hr_lt) q
    rw [← hm] at h₂
    rw [← hdiv, h₁, h₂, hk r (Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩)]

/-- Non-wrapping Kunz subadditivity: for `1 ≤ r₁, r₂` with `r₁ + r₂ < m(S)`,
`kunzCoord S (r₁ + r₂) ≤ kunzCoord S r₁ + kunzCoord S r₂ + 1`. -/
theorem kunzCoord_add_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {r₁ r₂ : ℕ}
    (hlt : r₁ + r₂ < S.numericalMultiplicity) :
    kunzCoord S (r₁ + r₂) ≤ kunzCoord S r₁ + kunzCoord S r₂ + 1 := by
  refine kunzCoord_le_of_add_one_mul_add_mem ?_
  have hmem := S.add_mem (add_one_kunzCoord_mul_add_mem hS r₁)
    (add_one_kunzCoord_mul_add_mem hS r₂)
  have heq : (kunzCoord S r₁ + kunzCoord S r₂ + 1 + 1) * S.numericalMultiplicity + (r₁ + r₂) =
      ((kunzCoord S r₁ + 1) * S.numericalMultiplicity + r₁) +
        ((kunzCoord S r₂ + 1) * S.numericalMultiplicity + r₂) := by
    ring
  have hlt' : r₁ + r₂ < S.numericalMultiplicity := hlt
  clear hlt'
  rwa [heq]

/-- Wrapping Kunz subadditivity: for `r₁, r₂ < m(S)` with `m(S) < r₁ + r₂`,
`kunzCoord S (r₁ + r₂ - m(S)) ≤ kunzCoord S r₁ + kunzCoord S r₂ + 2`. -/
theorem kunzCoord_add_sub_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {r₁ r₂ : ℕ}
    (hgt : S.numericalMultiplicity < r₁ + r₂) :
    kunzCoord S (r₁ + r₂ - S.numericalMultiplicity) ≤
      kunzCoord S r₁ + kunzCoord S r₂ + 2 := by
  refine kunzCoord_le_of_add_one_mul_add_mem ?_
  have hmem := S.add_mem (add_one_kunzCoord_mul_add_mem hS r₁)
    (add_one_kunzCoord_mul_add_mem hS r₂)
  have heq :
      (kunzCoord S r₁ + kunzCoord S r₂ + 2 + 1) * S.numericalMultiplicity +
          (r₁ + r₂ - S.numericalMultiplicity) =
        ((kunzCoord S r₁ + 1) * S.numericalMultiplicity + r₁) +
          ((kunzCoord S r₂ + 1) * S.numericalMultiplicity + r₂) := by
    have hsub : S.numericalMultiplicity + (r₁ + r₂ - S.numericalMultiplicity) = r₁ + r₂ :=
      Nat.add_sub_of_le hgt.le
    calc
      (kunzCoord S r₁ + kunzCoord S r₂ + 2 + 1) * S.numericalMultiplicity +
          (r₁ + r₂ - S.numericalMultiplicity)
          = (kunzCoord S r₁ + kunzCoord S r₂ + 2) * S.numericalMultiplicity +
              (S.numericalMultiplicity + (r₁ + r₂ - S.numericalMultiplicity)) := by
            ring
      _ = (kunzCoord S r₁ + kunzCoord S r₂ + 2) * S.numericalMultiplicity + (r₁ + r₂) := by
            rw [hsub]
      _ = ((kunzCoord S r₁ + 1) * S.numericalMultiplicity + r₁) +
            ((kunzCoord S r₂ + 1) * S.numericalMultiplicity + r₂) := by
            ring
  rwa [heq]

end KunzCoordAPI

section FiveMultiplicityTailBound

/-- Frobenius-anchor Kunz constraints for any proper numerical semigroup `S` with
`S.numericalConductor - 1 = D * m + r₀` (`1 ≤ D`). -/
theorem frobenius_kunzCoord_constraints {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    let m := S.numericalMultiplicity
    let F := S.numericalConductor - 1
    let D := F / m
    let r₀ := F % m
    1 ≤ r₀ ∧ r₀ < m ∧ kunzCoord S r₀ = D ∧
      (∀ r ∈ Finset.Ico 1 r₀,
        kunzCoord S r ≤ D ∧ D - 1 ≤ kunzCoord S r + kunzCoord S (r₀ - r)) ∧
      (∀ r ∈ Finset.Ico (r₀ + 1) m,
        kunzCoord S r ≤ D - 1 ∧ D - 2 ≤ kunzCoord S r + kunzCoord S (m + r₀ - r)) := by
  dsimp only
  set m := S.numericalMultiplicity
  set F := S.numericalConductor - 1
  set D := F / m
  set r₀ := F % m
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hc_pos : 0 < S.numericalConductor := numericalConductor_pos hS hne
  have hF_def : F + 1 = S.numericalConductor := Nat.sub_add_cancel hc_pos
  have hF_not : F ∉ S := numericalConductor_sub_one_notMem hc_pos.ne'
  have hF_div : D * m + r₀ = F := by
    dsimp only [D, r₀]
    rw [mul_comm (F / m) m, Nat.div_add_mod]
  have hr₀_lt : r₀ < m := Nat.mod_lt F hm_pos
  have hr₀_ne : r₀ ≠ 0 := by
    intro hr0
    apply hF_not
    rw [← hF_div, hr0, add_zero]
    simpa [smul_eq_mul] using S.nsmul_mem hm_mem D
  have hr₀_pos : 1 ≤ r₀ := Nat.pos_of_ne_zero hr₀_ne
  have hDm : (D + 1) * m = D * m + m := by ring
  have hD_eq : kunzCoord S r₀ = D := by
    apply le_antisymm
    · refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hS ?_)
      change S.numericalConductor ≤ (D + 1) * m + r₀
      omega
    · exact (mul_add_notMem_iff_le_kunzCoord hS hr₀_pos hr₀_lt D).mp (hF_div.symm ▸ hF_not)
  refine ⟨hr₀_pos, hr₀_lt, hD_eq, ?_, ?_⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    have hd_le : kunzCoord S r ≤ D := by
      refine kunzCoord_le_of_add_one_mul_add_mem (mem_of_numericalConductor_le hS ?_)
      change S.numericalConductor ≤ (D + 1) * m + r
      omega
    have hsum := kunzCoord_add_le hS (r₁ := r) (r₂ := r₀ - r) (by omega)
    rw [Nat.add_sub_of_le hr.2.le, hD_eq] at hsum
    exact ⟨hd_le, by omega⟩
  · intro r hr
    rw [Finset.mem_Ico] at hr
    have hD_pos : 1 ≤ D := by
      by_contra hD0
      have hD_zero : D = 0 := by omega
      rw [hD_zero, zero_mul, zero_add] at hF_div
      have hc_mem : S.numericalConductor ∈ S := mem_of_numericalConductor_le hS le_rfl
      have hm_le_c : m ≤ S.numericalConductor := numericalMultiplicity_le hc_mem (by omega)
      omega
    have hd_le : kunzCoord S r ≤ D - 1 := by
      refine kunzCoord_le_of_add_one_mul_add_mem ?_
      rw [Nat.sub_add_cancel hD_pos]
      refine mem_of_numericalConductor_le hS ?_
      change S.numericalConductor ≤ D * m + r
      omega
    have hsum := kunzCoord_add_sub_le hS (r₁ := r) (r₂ := m + r₀ - r) (by omega)
    have hsub : r + (m + r₀ - r) - m = r₀ := by omega
    rw [hsub, hD_eq] at hsum
    exact ⟨hd_le, by omega⟩

private theorem sum_range_geom_five_eighths_le (n : ℕ) :
    ∑ k ∈ Finset.range n, ((5 : ℝ) / 8) ^ (k + 1) ≤ 5 / 3 := by
  have hpos : 0 ≤ (5 : ℝ) / 8 := by norm_num
  have hlt : (5 : ℝ) / 8 < 1 := by norm_num
  have hsum : HasSum (fun k : ℕ ↦ ((5 : ℝ) / 8) ^ (k + 1)) (5 / 3) := by
    have hgeom := hasSum_geometric_of_lt_one hpos hlt
    have heq : (fun k : ℕ ↦ ((5 : ℝ) / 8) ^ (k + 1)) =
        fun k : ℕ ↦ ((5 : ℝ) / 8) * ((5 : ℝ) / 8) ^ k := by
      ext k
      rw [pow_succ']
    rw [heq, show (5 : ℝ) / 3 = ((5 : ℝ) / 8) * (1 - 5 / 8)⁻¹ by norm_num]
    exact hgeom.mul_left ((5 : ℝ) / 8)
  exact hsum.summable.sum_le_tsum (Finset.range n) (fun _ _ ↦ by positivity)
    |>.trans_eq hsum.tsum_eq

private theorem sum_pair_five_eighths_le_one_of_ge_five (N : ℕ) :
    ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ ↦ 5 ≤ p.1 + p.2),
      ((5 : ℝ) / 8) ^ (2 + p.1 + p.2) ≤ 1 := by
  set z : ℝ := 5 / 8
  have hz_nn : 0 ≤ z := by norm_num [z]
  have hgeom_full : ∀ M : ℕ, ∑ k ∈ Finset.range M, z ^ k ≤ 8 / 3 := by
    intro M
    have hs := hasSum_geometric_of_lt_one hz_nn (by norm_num [z] : z < 1)
    exact (hs.summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity)).trans_eq
      (by
        rw [hs.tsum_eq]
        norm_num [z])
  have hgeom_shift : ∀ (c M : ℕ), ∑ k ∈ (Finset.range M).filter (c ≤ ·), z ^ k ≤
      z ^ c * (8 / 3) := by
    intro c M
    have hsub : ((Finset.range M).filter (c ≤ ·)) ⊆
        (Finset.range M).image (fun j ↦ c + j) := by
      intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_image]
      exact ⟨k - c, Finset.mem_range.mpr (by omega), by omega⟩
    calc
      ∑ k ∈ (Finset.range M).filter (c ≤ ·), z ^ k
          ≤ ∑ k ∈ (Finset.range M).image (fun j ↦ c + j), z ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)
      _ = ∑ j ∈ Finset.range M, z ^ (c + j) := by
            rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
      _ = z ^ c * ∑ j ∈ Finset.range M, z ^ j := by
            simp_rw [pow_add]
            rw [← Finset.mul_sum]
      _ ≤ z ^ c * (8 / 3) :=
            mul_le_mul_of_nonneg_left (hgeom_full M) (by positivity)
  rw [Finset.sum_filter, Finset.sum_product]
  have hsplit : ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
      (if 5 ≤ a + b then z ^ (2 + a + b) else 0) ≤
      ∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ (2 + a) * (∑ b ∈ Finset.range N, z ^ b) +
        ∑ a ∈ Finset.range 3,
          z ^ (2 + a) * (∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b) := by
    have hle_term : ∀ a ∈ Finset.range N,
        ∑ b ∈ Finset.range N, (if 5 ≤ a + b then z ^ (2 + a + b) else 0) ≤
          (if 3 ≤ a then z ^ (2 + a) * ∑ b ∈ Finset.range N, z ^ b else 0) +
            (if a < 3 then z ^ (2 + a) * ∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b
              else 0) := by
      intro a _
      by_cases ha3 : 3 ≤ a
      · simp only [ha3, ↓reduceIte, show ¬ a < 3 by omega, add_zero, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        split_ifs
        · rw [pow_add]
        · positivity
      · simp only [ha3, ↓reduceIte, show a < 3 by omega, zero_add, Finset.sum_filter,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hiff : (5 ≤ a + b) ↔ (5 - a ≤ b) := by omega
        by_cases h5 : 5 ≤ a + b
        · rw [ite_eq_left h5, ite_eq_left (hiff.mp h5), pow_add]
        · rw [ite_eq_right h5, ite_eq_right (mt hiff.mpr h5), mul_zero]
    calc
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, (if 5 ≤ a + b then z ^ (2 + a + b) else 0)
          ≤ ∑ a ∈ Finset.range N,
              ((if 3 ≤ a then z ^ (2 + a) * ∑ b ∈ Finset.range N, z ^ b else 0) +
                (if a < 3 then z ^ (2 + a) * ∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b
                  else 0)) :=
            Finset.sum_le_sum hle_term
      _ = ∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ (2 + a) * (∑ b ∈ Finset.range N, z ^ b) +
            ∑ a ∈ (Finset.range N).filter (· < 3),
              z ^ (2 + a) * (∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b) := by
            rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ ≤ ∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ (2 + a) * (∑ b ∈ Finset.range N, z ^ b) +
            ∑ a ∈ Finset.range 3,
              z ^ (2 + a) * (∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b) := by
            refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ ↦ by positivity))
            intro a ha
            rw [Finset.mem_filter] at ha
            exact Finset.mem_range.mpr ha.2
  have hpart1 : ∑ a ∈ (Finset.range N).filter (3 ≤ ·),
      z ^ (2 + a) * (∑ b ∈ Finset.range N, z ^ b) ≤ z ^ 2 * (z ^ 3 * (8 / 3)) * (8 / 3) := by
    calc
      ∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ (2 + a) * (∑ b ∈ Finset.range N, z ^ b)
          ≤ ∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ (2 + a) * (8 / 3) := by
            refine Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (hgeom_full N) (by positivity)
      _ = z ^ 2 * (∑ a ∈ (Finset.range N).filter (3 ≤ ·), z ^ a) * (8 / 3) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [pow_add, mul_assoc]
      _ ≤ z ^ 2 * (z ^ 3 * (8 / 3)) * (8 / 3) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hgeom_shift 3 N) (by positivity)) (by norm_num)
  have hpart2 : ∑ a ∈ Finset.range 3,
      z ^ (2 + a) * (∑ b ∈ (Finset.range N).filter (5 - a ≤ ·), z ^ b) ≤
      3 * (z ^ 7 * (8 / 3)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := hgeom_shift 5 N
    have h1 := hgeom_shift 4 N
    have h2 := hgeom_shift 3 N
    have hz0 : z ^ (2 + 0) * (z ^ 5 * (8 / 3)) = z ^ 7 * (8 / 3) := by ring
    have hz1 : z ^ (2 + 1) * (z ^ 4 * (8 / 3)) = z ^ 7 * (8 / 3) := by ring
    have hz2 : z ^ (2 + 2) * (z ^ 3 * (8 / 3)) = z ^ 7 * (8 / 3) := by ring
    have hb0 : z ^ (2 + 0) * ∑ b ∈ (Finset.range N).filter (5 - 0 ≤ ·), z ^ b ≤
        z ^ 7 * (8 / 3) :=
      (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq hz0
    have hb1 : z ^ (2 + 1) * ∑ b ∈ (Finset.range N).filter (5 - 1 ≤ ·), z ^ b ≤
        z ^ 7 * (8 / 3) :=
      (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq hz1
    have hb2 : z ^ (2 + 2) * ∑ b ∈ (Finset.range N).filter (5 - 2 ≤ ·), z ^ b ≤
        z ^ 7 * (8 / 3) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq hz2
    linarith
  have hnum : z ^ 2 * (z ^ 3 * (8 / 3)) * (8 / 3) + 3 * (z ^ 7 * (8 / 3)) ≤ 1 := by
    norm_num [z]
  exact hsplit.trans ((add_le_add hpart1 hpart2).trans hnum)

private theorem sum_pair_five_eighths_D5_A :
    ∑ p ∈ (Finset.range 6 ×ˢ Finset.range 6).filter (fun p : ℕ × ℕ ↦ 4 ≤ p.1 + p.2),
      ((5 : ℝ) / 8) ^ (2 + p.1 + p.2) ≤ 1 := by
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private theorem sum_pair_five_eighths_D5_B :
    ∑ p ∈ (Finset.range 5 ×ˢ Finset.range 5).filter (fun p : ℕ × ℕ ↦ 3 ≤ p.1 + p.2),
      ((5 : ℝ) / 8) ^ (2 + p.1 + p.2) ≤ 1 := by
  rw [Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num

private theorem sum_pair_five_eighths_D6_B :
    ∑ p ∈ (Finset.range 6 ×ˢ Finset.range 6).filter (fun p : ℕ × ℕ ↦ 4 ≤ p.1 + p.2),
      ((5 : ℝ) / 8) ^ (2 + p.1 + p.2) ≤ 1 :=
  sum_pair_five_eighths_D5_A

private theorem sum_range_reflection_split :
    ∀ (N : ℕ) (h : ℕ → ℕ),
      ∑ j ∈ Finset.range N, h j =
        (if N % 2 = 1 then h (N / 2) else 0) +
          ∑ k ∈ Finset.range (N / 2), (h k + h (N - 1 - k))
  | 0, _ => by simp
  | 1, h => by simp
  | N + 2, h => by
    have hpeel : ∑ j ∈ Finset.range (N + 2), h j =
        h 0 + (∑ j ∈ Finset.range N, h (j + 1)) + h (N + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ' h N]
      ring
    rw [hpeel, sum_range_reflection_split N (fun j ↦ h (j + 1))]
    have hdiv : (N + 2) / 2 = N / 2 + 1 := Nat.add_div_right N (by omega)
    have hmod : (N + 2) % 2 = N % 2 := Nat.add_mod_right N 2
    rw [hdiv, hmod, Finset.sum_range_succ' (fun k ↦ h k + h (N + 2 - 1 - k)) (N / 2)]
    have hmid : (if N % 2 = 1 then h (N / 2 + 1) else 0) =
        if N % 2 = 1 then h (N / 2 + 1) else 0 := rfl
    have hsum_eq : ∑ k ∈ Finset.range (N / 2), (h (k + 1) + h (N - 1 - k + 1)) =
        ∑ k ∈ Finset.range (N / 2), (h (k + 1) + h (N + 2 - 1 - (k + 1))) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      congr 2
      omega
    have h0_eq : h 0 + h (N + 2 - 1 - 0) = h 0 + h (N + 1) := by simp
    rw [hsum_eq, h0_eq]
    ring

/-- Generic block-factorization bound on the `z`-weighted sum of functions on `Ico 1 m`
that satisfy pair constraints under reflection across `r₀` (`1 ≤ r₀ < m`). -/
theorem sum_pi_frob_reflection_le {m r₀ D : ℕ} (hr₀_pos : 1 ≤ r₀) (hr₀_lt : r₀ < m)
    (_hD_pos : 1 ≤ D) {z wA wB wMid : ℝ} (hz : 0 ≤ z) (_hwA_nn : 0 ≤ wA) (_hwB_nn : 0 ≤ wB)
    (_hwMid_nn : 0 ≤ wMid)
    (hpairA : ∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
        (fun p : ℕ × ℕ ↦ D - 1 ≤ p.1 + p.2), z ^ (2 + p.1 + p.2) ≤ wA)
    (hpairB : ∑ p ∈ (Finset.range D ×ˢ Finset.range D).filter
        (fun p : ℕ × ℕ ↦ D - 2 ≤ p.1 + p.2), z ^ (2 + p.1 + p.2) ≤ wB)
    (hmidA : ∑ a ∈ Finset.range (D + 1), z ^ (a + 1) ≤ wMid)
    (hmidB : ∑ a ∈ Finset.range D, z ^ (a + 1) ≤ wMid) :
    let Ω := (Fintype.piFinset fun i : Fin m ↦
      if i.val = 0 then ({0} : Finset ℕ)
      else if i.val < r₀ then Finset.range (D + 1)
      else if i.val = r₀ then {D}
      else Finset.range D).filter
      (fun d : Fin m → ℕ ↦
        (∀ r : Fin m, 1 ≤ r.val → r.val < r₀ → D - 1 ≤ d r + d ⟨r₀ - r.val, by omega⟩) ∧
        (∀ (r : Fin m) (hr : r₀ < r.val), D - 2 ≤ d r +
          d ⟨m + r₀ - r.val, Nat.sub_lt_left_of_lt_add (r.isLt.le.trans (Nat.le_add_right m r₀))
            ((Nat.add_comm m r₀).trans_lt (Nat.add_lt_add_right hr m))⟩))
    ∑ d ∈ Ω, z ^ (∑ i : Fin m, if i.val = 0 then 0 else d i + 1) ≤
      z ^ (D + 1) * max 1 wMid * max 1 wMid *
        wA ^ ((r₀ - 1) / 2) * wB ^ ((m - 1 - r₀) / 2) := by
  intro Ω
  classical
  set P₁ := (r₀ - 1) / 2
  set P₂ := (m - 1 - r₀) / 2
  let setA := (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
    (fun p : ℕ × ℕ ↦ D - 1 ≤ p.1 + p.2)
  let setB := (Finset.range D ×ˢ Finset.range D).filter
    (fun p : ℕ × ℕ ↦ D - 2 ≤ p.1 + p.2)
  let MA : Finset ℕ := if r₀ % 2 = 0 then Finset.range (D + 1) else {0}
  let MB : Finset ℕ := if (m + r₀) % 2 = 0 then Finset.range D else {0}
  let PA := Fintype.piFinset fun _ : Fin P₁ ↦ setA
  let PB := Fintype.piFinset fun _ : Fin P₂ ↦ setB
  let Target := (MA ×ˢ MB) ×ˢ (PA ×ˢ PB)
  let wMA : ℕ → ℝ := fun a ↦ if r₀ % 2 = 0 then z ^ (a + 1) else 1
  let wMB : ℕ → ℝ := fun b ↦ if (m + r₀) % 2 = 0 then z ^ (b + 1) else 1
  let wTarget : (ℕ × ℕ) × ((Fin P₁ → ℕ × ℕ) × (Fin P₂ → ℕ × ℕ)) → ℝ := fun t ↦
    z ^ (D + 1) * wMA t.1.1 * wMB t.1.2 *
      (∏ k : Fin P₁, z ^ (2 + (t.2.1 k).1 + (t.2.1 k).2)) *
      (∏ k : Fin P₂, z ^ (2 + (t.2.2 k).1 + (t.2.2 k).2))
  let Φ : (Fin m → ℕ) → (ℕ × ℕ) × ((Fin P₁ → ℕ × ℕ) × (Fin P₂ → ℕ × ℕ)) := fun d ↦
    ((if r₀ % 2 = 0 then d ⟨r₀ / 2, by omega⟩ else 0,
      if (m + r₀) % 2 = 0 then d ⟨(m + r₀) / 2, by omega⟩ else 0),
     (fun k ↦ (d ⟨k.val + 1, by
        have := k.isLt
        omega⟩, d ⟨r₀ - (k.val + 1), by
        have := k.isLt
        omega⟩),
      fun k ↦ (d ⟨r₀ + k.val + 1, by
        have := k.isLt
        omega⟩,
        d ⟨m - 1 - k.val, by
        have := k.isLt
        omega⟩)))
  have hle_target : ∑ d ∈ Ω, z ^ (∑ i : Fin m, if i.val = 0 then 0 else d i + 1) ≤
      ∑ t ∈ Target, wTarget t := by
    refine Finset.sum_le_sum_of_injOn Φ ?_ (Finset.image_subset_iff.mpr ?_) (fun d hd ↦ ?_)
      (fun t _ _ ↦ ?_)
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hd₁ hd₂
      have hmA : (Φ d₁).1.1 = (Φ d₂).1.1 := congr_arg (fun x ↦ x.1.1) heq
      have hmB : (Φ d₁).1.2 = (Φ d₂).1.2 := congr_arg (fun x ↦ x.1.2) heq
      have hpA : (Φ d₁).2.1 = (Φ d₂).2.1 := congr_arg (fun x ↦ x.2.1) heq
      have hpB : (Φ d₁).2.2 = (Φ d₂).2.2 := congr_arg (fun x ↦ x.2.2) heq
      funext i
      have hi_lt := i.isLt
      by_cases hi0 : i.val = 0
      · have h₁ := hd₁.1 i
        have h₂ := hd₂.1 i
        rw [ite_eq_left hi0, Finset.mem_singleton] at h₁ h₂
        exact h₁.trans h₂.symm
      · by_cases hir₀_lt : i.val < r₀
        · by_cases hmid₁ : 2 * i.val = r₀
          · have hmod : r₀ % 2 = 0 := by omega
            dsimp only [Φ] at hmA
            rw [ite_eq_left hmod, ite_eq_left hmod] at hmA
            have hi_eq : i = ⟨r₀ / 2, by omega⟩ := Fin.ext (by
                dsimp only
                omega)
            rwa [hi_eq]
          · by_cases hlo : i.val ≤ P₁
            · have hk_lt : i.val - 1 < P₁ := by omega
              have hval := congr_arg Prod.fst (congr_fun hpA ⟨i.val - 1, hk_lt⟩)
              dsimp only [Φ] at hval
              have hi_eq : (⟨i.val - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by
                dsimp only
                omega)
              rwa [hi_eq] at hval
            · have hk_lt : r₀ - i.val - 1 < P₁ := by
                dsimp only [P₁] at hlo ⊢
                omega
              have hval := congr_arg Prod.snd (congr_fun hpA ⟨r₀ - i.val - 1, hk_lt⟩)
              dsimp only [Φ] at hval
              have hi_eq : (⟨r₀ - (r₀ - i.val - 1 + 1), by omega⟩ : Fin m) = i :=
                Fin.ext (by
                dsimp only
                omega)
              rwa [hi_eq] at hval
        · by_cases hir₀_eq : i.val = r₀
          · have h₁ := hd₁.1 i
            have h₂ := hd₂.1 i
            rw [ite_eq_right hi0, ite_eq_right hir₀_lt, ite_eq_left hir₀_eq,
              Finset.mem_singleton] at h₁ h₂
            exact h₁.trans h₂.symm
          · have hir₀_gt : r₀ < i.val := by omega
            by_cases hmid₂ : 2 * i.val = m + r₀
            · have hmod : (m + r₀) % 2 = 0 := by omega
              dsimp only [Φ] at hmB
              rw [ite_eq_left hmod, ite_eq_left hmod] at hmB
              have hi_eq : i = ⟨(m + r₀) / 2, by omega⟩ := Fin.ext (by
                dsimp only
                omega)
              rwa [hi_eq]
            · by_cases hlo₂ : i.val ≤ r₀ + P₂
              · have hk_lt : i.val - r₀ - 1 < P₂ := by omega
                have hval := congr_arg Prod.fst (congr_fun hpB ⟨i.val - r₀ - 1, hk_lt⟩)
                dsimp only [Φ] at hval
                have hi_eq : (⟨r₀ + (i.val - r₀ - 1) + 1, by omega⟩ : Fin m) = i :=
                  Fin.ext (by
                dsimp only
                omega)
                rwa [hi_eq] at hval
              · have hk_lt : m - 1 - i.val < P₂ := by
                  dsimp only [P₂] at hlo₂ ⊢
                  omega
                have hval := congr_arg Prod.snd (congr_fun hpB ⟨m - 1 - i.val, hk_lt⟩)
                dsimp only [Φ] at hval
                have hi_eq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i :=
                  Fin.ext (by
                dsimp only
                omega)
                rwa [hi_eq] at hval
    · intro d hd
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hd
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
        Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨⟨?_, ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
      · dsimp only [MA, Φ]
        by_cases hmod : r₀ % 2 = 0
        · rw [ite_eq_left hmod, ite_eq_left hmod]
          have hmem := hd.1 ⟨r₀ / 2, by omega⟩
          dsimp only at hmem
          have hr₀_ge2 : 2 ≤ r₀ := by omega
          rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hmem
          exact hmem
        · rw [ite_eq_right hmod, ite_eq_right hmod]
          exact Finset.mem_singleton_self 0
      · dsimp only [MB, Φ]
        by_cases hmod : (m + r₀) % 2 = 0
        · rw [ite_eq_left hmod, ite_eq_left hmod]
          have hmem := hd.1 ⟨(m + r₀) / 2, by omega⟩
          dsimp only at hmem
          have hgt : r₀ < (m + r₀) / 2 := by omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at hmem
          exact hmem
        · rw [ite_eq_right hmod, ite_eq_right hmod]
          exact Finset.mem_singleton_self 0
      · have hk_lt := k.isLt
        dsimp only [setA, Φ]
        rw [Finset.mem_filter, Finset.mem_product]
        have hk_bound : 2 * k.val + 2 ≤ r₀ := by
          dsimp only [P₁] at hk_lt
          omega
        have h₁ := hd.1 ⟨k.val + 1, by omega⟩
        have h₂ := hd.1 ⟨r₀ - (k.val + 1), by omega⟩
        dsimp only at h₁ h₂
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at h₁ h₂
        have hc := hd.2.1 ⟨k.val + 1, by omega⟩ (by
          dsimp only
          omega) (by
          dsimp only
          omega)
        exact ⟨⟨h₁, h₂⟩, hc⟩
      · have hk_lt := k.isLt
        dsimp only [setB, Φ]
        rw [Finset.mem_filter, Finset.mem_product]
        have hs_gt : r₀ + k.val + 1 < m - 1 - k.val ∨ r₀ + k.val + 1 ≤ m - 1 - k.val := by
          dsimp only [P₂] at hk_lt
          omega
        have hs_gt' : r₀ < m - 1 - k.val := by
          dsimp only [P₂] at hk_lt
          omega
        have h₁ := hd.1 ⟨r₀ + k.val + 1, by omega⟩
        have h₂ := hd.1 ⟨m - 1 - k.val, by omega⟩
        dsimp only at h₁ h₂
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h₁ h₂
        have hc := hd.2.2 ⟨r₀ + k.val + 1, by omega⟩ (by
          dsimp only
          omega)
        have hfin_eq : (⟨m + r₀ - (r₀ + k.val + 1), Nat.sub_lt_left_of_lt_add
            ((by omega : r₀ + k.val + 1 ≤ m).trans (Nat.le_add_right m r₀))
            ((Nat.add_comm m r₀).trans_lt
              (Nat.add_lt_add_right (by omega : r₀ < r₀ + k.val + 1) m))⟩ :
            Fin m) = ⟨m - 1 - k.val, by omega⟩ := Fin.ext (by
                dsimp only
                omega)
        rw [hfin_eq] at hc
        exact ⟨⟨h₁, h₂⟩, hc⟩
    · rw [Finset.mem_filter, Fintype.mem_piFinset] at hd
      dsimp only [wTarget, Φ, wMA, wMB]
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum]
      have hdr₀ : d ⟨r₀, hr₀_lt⟩ = D := by
        have h := hd.1 ⟨r₀, hr₀_lt⟩
        dsimp only at h
        rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl r₀), ite_eq_left rfl] at h
        exact Finset.mem_singleton.mp h
      let g : ℕ → ℕ := fun r ↦ if hr : r < m then d ⟨r, hr⟩ + 1 else 0
      have htot : ∑ i : Fin m, (if i.val = 0 then 0 else d i + 1) =
          (∑ j ∈ Finset.range (r₀ - 1), g (j + 1)) + (D + 1) +
            ∑ j ∈ Finset.range (m - 1 - r₀), g (r₀ + 1 + j) := by
        have hfg : ∑ i : Fin m, (if i.val = 0 then 0 else d i + 1) =
            ∑ i : Fin m, (if i.val = 0 then 0 else g i.val) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [g]
          rw [dite_eq_left i.isLt]
        rw [hfg, Fin.sum_univ_eq_sum_range (fun r ↦ if r = 0 then 0 else g r) m]
        have hsplit1 : Finset.range m = insert 0 (Finset.Ico 1 m) := by
          ext r
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hsplit1, Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
        have hcongr_ico : ∑ x ∈ Finset.Ico 1 m, (if x = 0 then 0 else g x) =
            ∑ x ∈ Finset.Ico 1 m, g x := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Finset.mem_Ico] at hx
          rw [ite_eq_right (by omega)]
        rw [hcongr_ico, ← Finset.sum_Ico_consecutive g hr₀_pos hr₀_lt.le]
        have hsplit2 : Finset.Ico r₀ m = insert r₀ (Finset.Ico (r₀ + 1) m) := by
          ext r
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        rw [hsplit2, Finset.sum_insert (by simp)]
        have hgr₀ : g r₀ = D + 1 := by
          dsimp only [g]
          rw [dite_eq_left hr₀_lt, hdr₀]
        have hico1 : ∑ x ∈ Finset.Ico 1 r₀, g x = ∑ j ∈ Finset.range (r₀ - 1), g (j + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]
          refine Finset.sum_congr rfl fun j _ ↦ congr_arg g (by omega)
        have hico2 : ∑ x ∈ Finset.Ico (r₀ + 1) m, g x =
            ∑ j ∈ Finset.range (m - 1 - r₀), g (r₀ + 1 + j) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hlen : m - (r₀ + 1) = m - 1 - r₀ := by omega
          rw [hlen]
        rw [hgr₀, hico1, hico2]
        ring
      rw [htot, sum_range_reflection_split (r₀ - 1) (fun j ↦ g (j + 1)),
        sum_range_reflection_split (m - 1 - r₀) (fun j ↦ g (r₀ + 1 + j))]
      have hmid1_pow : (if r₀ % 2 = 0 then
          z ^ ((if r₀ % 2 = 0 then d ⟨r₀ / 2, by omega⟩ else 0) + 1) else 1) =
          z ^ (if (r₀ - 1) % 2 = 1 then g ((r₀ - 1) / 2 + 1) else 0) := by
        by_cases hmod : r₀ % 2 = 0
        · have hmod' : (r₀ - 1) % 2 = 1 := by omega
          have hdiv' : (r₀ - 1) / 2 + 1 = r₀ / 2 := by omega
          rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hmod', hdiv']
          dsimp only [g]
          rw [dite_eq_left (by omega)]
        · have hmod' : (r₀ - 1) % 2 ≠ 1 := by omega
          rw [ite_eq_right hmod, ite_eq_right hmod', pow_zero]
      have hmid2_pow : (if (m + r₀) % 2 = 0 then
          z ^ ((if (m + r₀) % 2 = 0 then d ⟨(m + r₀) / 2, by omega⟩ else 0) + 1) else 1) =
          z ^ (if (m - 1 - r₀) % 2 = 1 then g (r₀ + 1 + (m - 1 - r₀) / 2) else 0) := by
        by_cases hmod : (m + r₀) % 2 = 0
        · have hmod' : (m - 1 - r₀) % 2 = 1 := by omega
          have hdiv' : r₀ + 1 + (m - 1 - r₀) / 2 = (m + r₀) / 2 := by omega
          rw [ite_eq_left hmod, ite_eq_left hmod, ite_eq_left hmod', hdiv']
          dsimp only [g]
          rw [dite_eq_left (by omega)]
        · have hmod' : (m - 1 - r₀) % 2 ≠ 1 := by omega
          rw [ite_eq_right hmod, ite_eq_right hmod', pow_zero]
      have hp1_sum : (∑ x : Fin P₁, (2 + d ⟨x.val + 1, by
            have := x.isLt
            omega⟩ +
          d ⟨r₀ - (x.val + 1), by
            have := x.isLt
            omega⟩)) =
          ∑ k ∈ Finset.range ((r₀ - 1) / 2), (g (k + 1) + g (r₀ - 1 - 1 - k + 1)) := by
        have hfg₁ : (∑ x : Fin P₁, (2 + d ⟨x.val + 1, by
              have := x.isLt
              omega⟩ +
            d ⟨r₀ - (x.val + 1), by
              have := x.isLt
              omega⟩)) =
            ∑ x : Fin P₁, (g (x.val + 1) + g (r₀ - 1 - 1 - x.val + 1)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx := x.isLt
          dsimp only [P₁] at hx
          dsimp only [g]
          rw [dite_eq_left (by omega), dite_eq_left (by omega)]
          have heq_idx : (⟨r₀ - 1 - 1 - x.val + 1, by omega⟩ : Fin m) =
              ⟨r₀ - (x.val + 1), by omega⟩ :=
            Fin.ext (by
              dsimp only
              omega)
          rw [heq_idx]
          omega
        rw [hfg₁, Fin.sum_univ_eq_sum_range
          (fun k ↦ g (k + 1) + g (r₀ - 1 - 1 - k + 1)) P₁]
      have hp2_sum : (∑ x : Fin P₂, (2 + d ⟨r₀ + x.val + 1, by
            have := x.isLt
            omega⟩ +
          d ⟨m - 1 - x.val, by
            have := x.isLt
            omega⟩)) =
          ∑ k ∈ Finset.range ((m - 1 - r₀) / 2),
            (g (r₀ + 1 + k) + g (r₀ + 1 + (m - 1 - r₀ - 1 - k))) := by
        have hfg₂ : (∑ x : Fin P₂, (2 + d ⟨r₀ + x.val + 1, by
              have := x.isLt
              omega⟩ +
            d ⟨m - 1 - x.val, by
              have := x.isLt
              omega⟩)) =
            ∑ x : Fin P₂, (g (r₀ + 1 + x.val) + g (r₀ + 1 + (m - 1 - r₀ - 1 - x.val))) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hx := x.isLt
          dsimp only [P₂] at hx
          dsimp only [g]
          have hs_lt : r₀ + 1 + (m - 1 - r₀ - 1 - x.val) < m := by omega
          rw [dite_eq_left (by omega), dite_eq_left hs_lt]
          have heq_idx₁ : (⟨r₀ + 1 + x.val, by omega⟩ : Fin m) = ⟨r₀ + x.val + 1, by omega⟩ :=
            Fin.ext (by
              dsimp only
              omega)
          have heq_idx : (⟨r₀ + 1 + (m - 1 - r₀ - 1 - x.val), hs_lt⟩ : Fin m) =
              ⟨m - 1 - x.val, by omega⟩ := Fin.ext (by
            dsimp only
            omega)
          rw [heq_idx₁, heq_idx]
          omega
        rw [hfg₂, Fin.sum_univ_eq_sum_range
          (fun k ↦ g (r₀ + 1 + k) + g (r₀ + 1 + (m - 1 - r₀ - 1 - k))) P₂]
      rw [hmid1_pow, hmid2_pow, hp1_sum, hp2_sum]
      simp_rw [← pow_add]
      refine le_of_eq (congr_arg (z ^ ·) ?_)
      ring
    · dsimp only [wTarget, wMA, wMB]
      refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hz _) ?_) ?_)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz _))
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hz _)
      · split_ifs
        · exact pow_nonneg hz _
        · exact zero_le_one
      · split_ifs
        · exact pow_nonneg hz _
        · exact zero_le_one
  refine hle_target.trans ?_
  have hsum_target : ∑ t ∈ Target, wTarget t =
      z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) *
        (∑ p ∈ setA, z ^ (2 + p.1 + p.2)) ^ P₁ *
        (∑ p ∈ setB, z ^ (2 + p.1 + p.2)) ^ P₂ := by
    dsimp only [Target, wTarget]
    rw [Finset.sum_product, Finset.sum_product]
    have hPA : ∑ fA ∈ PA, ∏ k : Fin P₁, z ^ (2 + (fA k).1 + (fA k).2) =
        (∑ p ∈ setA, z ^ (2 + p.1 + p.2)) ^ P₁ :=
      (Finset.sum_pow' setA (fun p : ℕ × ℕ ↦ z ^ (2 + p.1 + p.2)) P₁).symm
    have hPB : ∑ fB ∈ PB, ∏ k : Fin P₂, z ^ (2 + (fB k).1 + (fB k).2) =
        (∑ p ∈ setB, z ^ (2 + p.1 + p.2)) ^ P₂ :=
      (Finset.sum_pow' setB (fun p : ℕ × ℕ ↦ z ^ (2 + p.1 + p.2)) P₂).symm
    simp_rw [Finset.sum_product, mul_assoc, ← Finset.mul_sum]
    rw [hPB]
    simp_rw [← Finset.sum_mul]
    rw [hPA]
  rw [hsum_target]
  have hmA_le : ∑ a ∈ MA, wMA a ≤ max 1 wMid := by
    dsimp only [MA, wMA]
    by_cases hmod : r₀ % 2 = 0
    · simp only [hmod, ↓reduceIte]
      exact hmidA.trans (le_max_right 1 wMid)
    · simp only [hmod, ↓reduceIte, Finset.sum_singleton, le_max_iff, le_refl, true_or]
  have hmB_le : ∑ b ∈ MB, wMB b ≤ max 1 wMid := by
    dsimp only [MB, wMB]
    by_cases hmod : (m + r₀) % 2 = 0
    · simp only [hmod, ↓reduceIte]
      exact hmidB.trans (le_max_right 1 wMid)
    · simp only [hmod, ↓reduceIte, Finset.sum_singleton, le_max_iff, le_refl, true_or]
  have hnnA : 0 ≤ ∑ a ∈ MA, wMA a := Finset.sum_nonneg fun a _ ↦ by
    dsimp only [wMA]
    split_ifs
    · exact pow_nonneg hz _
    · exact zero_le_one
  have hnnB : 0 ≤ ∑ b ∈ MB, wMB b := Finset.sum_nonneg fun b _ ↦ by
    dsimp only [wMB]
    split_ifs
    · exact pow_nonneg hz _
    · exact zero_le_one
  have hpA_pow : (∑ p ∈ setA, z ^ (2 + p.1 + p.2)) ^ P₁ ≤ wA ^ P₁ :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hz _) hpairA P₁
  have hpB_pow : (∑ p ∈ setB, z ^ (2 + p.1 + p.2)) ^ P₂ ≤ wB ^ P₂ :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hz _) hpairB P₂
  have h1 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) ≤ z ^ (D + 1) * max 1 wMid :=
    mul_le_mul_of_nonneg_left hmA_le (pow_nonneg hz _)
  have h2 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) ≤
      z ^ (D + 1) * max 1 wMid * max 1 wMid :=
    mul_le_mul h1 hmB_le hnnB (mul_nonneg (pow_nonneg hz _) (le_max_of_le_left zero_le_one))
  have h3 : z ^ (D + 1) * (∑ a ∈ MA, wMA a) * (∑ b ∈ MB, wMB b) *
      (∑ p ∈ setA, z ^ (2 + p.1 + p.2)) ^ P₁ ≤
      z ^ (D + 1) * max 1 wMid * max 1 wMid * wA ^ P₁ :=
    mul_le_mul h2 hpA_pow (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hz _) _)
      (mul_nonneg (mul_nonneg (pow_nonneg hz _) (le_max_of_le_left zero_le_one))
        (le_max_of_le_left zero_le_one))
  exact mul_le_mul h3 hpB_pow (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hz _) _)
    (mul_nonneg
      (mul_nonneg (mul_nonneg (pow_nonneg hz _) (le_max_of_le_left zero_le_one))
        (le_max_of_le_left zero_le_one))
      (pow_nonneg _hwA_nn _))

private theorem card_fiber_multiplicity_frob_ge_five_le (g m F : ℕ) (hm : 2 ≤ m)
    (hD : 5 ≤ F / m) :
    ({S ∈ numericalSemigroupsOfGenus g |
      S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1}.ncard : ℝ) ≤
      3 * ((8 : ℝ) / 5) ^ g := by
  classical
  set Sset := {S ∈ numericalSemigroupsOfGenus g |
    S.numericalMultiplicity = m ∧ S.numericalConductor = F + 1}
  have hfin : Sset.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  by_cases hne_set : Sset.Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne_set
    have hne_top : S₀ ≠ ⊤ := by
      intro htop
      have h2 := hS₀.2.2
      rw [htop, numericalConductor_top] at h2
      omega
    have hF_eq : S₀.numericalConductor - 1 = F := by
      have h2 := hS₀.2.2
      omega
    set D := F / m
    set r₀ := F % m
    have hcstr := frobenius_kunzCoord_constraints hS₀.1.1 hne_top
    dsimp only at hcstr
    rw [hS₀.2.1, hF_eq] at hcstr
    rcases hcstr with ⟨hr₀_pos, hr₀_lt, _, _, _⟩
    set z : ℝ := 5 / 8
    have hz_pos : 0 < z := by norm_num [z]
    let Ω := (Fintype.piFinset fun i : Fin m ↦
      if i.val = 0 then ({0} : Finset ℕ)
      else if i.val < r₀ then Finset.range (D + 1)
      else if i.val = r₀ then {D}
      else Finset.range D).filter
      (fun d : Fin m → ℕ ↦
        (∀ r : Fin m, 1 ≤ r.val → r.val < r₀ → D - 1 ≤ d r + d ⟨r₀ - r.val, by omega⟩) ∧
        (∀ (r : Fin m) (hr : r₀ < r.val), D - 2 ≤ d r +
          d ⟨m + r₀ - r.val, Nat.sub_lt_left_of_lt_add (r.isLt.le.trans (Nat.le_add_right m r₀))
            ((Nat.add_comm m r₀).trans_lt (Nat.add_lt_add_right hr m))⟩))
    have hpairA : ∑ p ∈ (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter
        (fun p : ℕ × ℕ ↦ D - 1 ≤ p.1 + p.2), z ^ (2 + p.1 + p.2) ≤ 1 := by
      rcases eq_or_lt_of_le hD with hD5 | hD6
      · rw [← hD5]
        exact sum_pair_five_eighths_D5_A
      · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)).trans
          (sum_pair_five_eighths_le_one_of_ge_five (D + 1))
        intro p hp
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, by omega⟩
    have hpairB : ∑ p ∈ (Finset.range D ×ˢ Finset.range D).filter
        (fun p : ℕ × ℕ ↦ D - 2 ≤ p.1 + p.2), z ^ (2 + p.1 + p.2) ≤ 1 := by
      rcases eq_or_lt_of_le hD with hD5 | hD6
      · rw [← hD5]
        exact sum_pair_five_eighths_D5_B
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hD6) with hD6_eq | hD7
        · rw [← hD6_eq]
          exact sum_pair_five_eighths_D6_B
        · refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)).trans
            (sum_pair_five_eighths_le_one_of_ge_five D)
          intro p hp
          rw [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1, by omega⟩
    have hblock := sum_pi_frob_reflection_le hr₀_pos hr₀_lt (by omega : 1 ≤ D) hz_pos.le
      zero_le_one zero_le_one (by norm_num : (0 : ℝ) ≤ 5 / 3) hpairA hpairB
      (sum_range_geom_five_eighths_le (D + 1)) (sum_range_geom_five_eighths_le D)
    dsimp only at hblock
    let φMap : AddSubmonoid ℕ → (Fin m → ℕ) := fun S i ↦
      if i.val = 0 then 0 else kunzCoord S i.val
    have hcard_le : z ^ g * (Sset.ncard : ℝ) ≤
        ∑ d ∈ Ω, z ^ (∑ i : Fin m, if i.val = 0 then 0 else d i + 1) := by
      rw [Set.ncard_eq_toFinset_card _ hfin, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum_of_injOn φMap ?_
        (Finset.image_subset_iff.mpr ?_) (fun S hS ↦ ?_)
        (fun _ _ _ ↦ pow_nonneg hz_pos.le _)
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hS₁ hS₂
        refine eq_of_numericalMultiplicity_eq_of_kunzCoord_eq hS₁.1.1 hS₂.1.1
          (hS₁.2.1.trans hS₂.2.1.symm) fun r hr ↦ ?_
        rw [hS₁.2.1, Finset.mem_Ico] at hr
        have hval := congr_fun heq ⟨r, hr.2⟩
        dsimp only [φMap] at hval
        rwa [ite_eq_right (by omega : r ≠ 0), ite_eq_right (by omega : r ≠ 0)] at hval
      · intro S hSm
        rw [Set.Finite.mem_toFinset] at hSm
        have hSne : S ≠ ⊤ := by
          intro htop
          have h2 := hSm.2.2
          rw [htop, numericalConductor_top] at h2
          omega
        have hSF : S.numericalConductor - 1 = F := by
          have h2 := hSm.2.2
          omega
        have hcS := frobenius_kunzCoord_constraints hSm.1.1 hSne
        dsimp only at hcS
        rw [hSm.2.1, hSF] at hcS
        rcases hcS with ⟨_, _, hSD, hSA, hSB⟩
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, ⟨fun r hr1 hr2 ↦ ?_, fun r hr ↦ ?_⟩⟩
        · dsimp only [φMap]
          split_ifs with hi0 hir₀ hir_eq
          · exact Finset.mem_singleton_self 0
          · have hle := (hSA i.val (Finset.mem_Ico.mpr ⟨by omega, hir₀⟩)).1
            exact Finset.mem_range.mpr (by omega)
          · rw [hir_eq, hSD]
            exact Finset.mem_singleton_self D
          · have hle := (hSB i.val (Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩)).1
            exact Finset.mem_range.mpr (by omega)
        · dsimp only [φMap]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact (hSA r.val (Finset.mem_Ico.mpr ⟨hr1, hr2⟩)).2
        · dsimp only [φMap]
          have hadd_gt : 0 < m + r₀ - r.val := by
            have hr_lt := r.isLt
            omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          exact (hSB r.val (Finset.mem_Ico.mpr ⟨by omega, r.isLt⟩)).2
      · rw [Set.Finite.mem_toFinset] at hS
        have hg_eq : ∑ i : Fin m, (if i.val = 0 then 0 else φMap S i + 1) = g := by
          have hfin_sum : ∑ i : Fin m, (if i.val = 0 then 0 else φMap S i + 1) =
              ∑ r ∈ Finset.Ico 1 m, (kunzCoord S r + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun r ↦ if r = 0 then 0 else
              (if r = 0 then 0 else kunzCoord S r) + 1) m]
            have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
              ext r
              simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
              omega
            rw [hsplit, Finset.sum_insert (by simp), ite_eq_left rfl, zero_add]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rw [Finset.mem_Ico] at hr
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hfin_sum, ← hS.2.1, sum_Ico_kunzCoord_add_one_eq_numericalGenus hS.1.1, hS.1.2]
        rw [hg_eq]
    have hnum_bound : z ^ (D + 1) * max 1 (5 / 3) * max 1 (5 / 3) *
        (1 : ℝ) ^ ((r₀ - 1) / 2) * (1 : ℝ) ^ ((m - 1 - r₀) / 2) ≤ 3 := by
      have hzD : z ^ (D + 1) ≤ z ^ 6 :=
        pow_le_pow_of_le_one hz_pos.le (by norm_num [z]) (by omega)
      simp only [one_pow, mul_one]
      have hmax : max (1 : ℝ) (5 / 3) = 5 / 3 := by norm_num
      rw [hmax]
      calc
        z ^ (D + 1) * (5 / 3) * (5 / 3) ≤ z ^ 6 * (5 / 3) * (5 / 3) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hzD (by norm_num)) (by norm_num)
        _ ≤ 3 := by norm_num [z]
    have hzg_le : z ^ g * (Sset.ncard : ℝ) ≤ 3 :=
      hcard_le.trans (hblock.trans hnum_bound)
    have hinv : z⁻¹ = (8 : ℝ) / 5 := by norm_num [z]
    calc
      (Sset.ncard : ℝ) = (z ^ g)⁻¹ * (z ^ g * (Sset.ncard : ℝ)) := by
        rw [inv_mul_cancel_left₀ (pow_ne_zero g hz_pos.ne')]
      _ ≤ (z ^ g)⁻¹ * 3 :=
        mul_le_mul_of_nonneg_left hzg_le (inv_nonneg.mpr (pow_nonneg hz_pos.le g))
      _ = 3 * ((8 : ℝ) / 5) ^ g := by
        rw [← inv_pow, hinv, mul_comm]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne_set, Set.ncard_empty, Nat.cast_zero]
    positivity

/-- For every genus `g : ℕ`, the number of numerical semigroups `S ∈ 𝒮_g` satisfying
`5 * S.numericalMultiplicity < S.numericalConductor` is at most `6 * (g + 1)^2 * (8 / 5)^g`. -/
theorem ncard_conductor_gt_five_mul_multiplicity_le (g : ℕ) :
    ({S ∈ numericalSemigroupsOfGenus g |
      5 * S.numericalMultiplicity < S.numericalConductor}.ncard : ℝ) ≤
      6 * ((g : ℝ) + 1) ^ 2 * ((8 : ℝ) / 5) ^ g := by
  classical
  set Target := {S ∈ numericalSemigroupsOfGenus g |
    5 * S.numericalMultiplicity < S.numericalConductor}
  have hfin : Target.Finite := (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
  let pairs := Finset.Icc 2 (g + 1) ×ˢ Finset.range (2 * g)
  have hmaps : ∀ S ∈ hfin.toFinset,
      (S.numericalMultiplicity, S.numericalConductor - 1) ∈ pairs := by
    intro S hSm
    rw [Set.Finite.mem_toFinset] at hSm
    rcases hSm with ⟨hSg, hgt5⟩
    have hm_le : S.numericalMultiplicity ≤ g + 1 :=
      numericalMultiplicity_le_of_mem_numericalSemigroupsOfGenus hSg
    have hm_ge2 : 2 ≤ S.numericalMultiplicity := by
      have hm_pos := numericalMultiplicity_pos hSg.1
      by_contra hlt2
      have hm1 : S.numericalMultiplicity = 1 := by omega
      have htop : S = ⊤ := top_unique fun n _ ↦ by
        have h1 : 1 ∈ S := hm1 ▸ numericalMultiplicity_mem hSg.1
        simpa using S.nsmul_mem h1 n
      rw [htop, numericalConductor_top] at hgt5
      omega
    have hc_le : S.numericalConductor ≤ 2 * g := by
      have h := numericalConductor_le_two_mul_numericalGenus S
      rw [hSg.2] at h
      exact h
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    exact ⟨⟨hm_ge2, hm_le⟩, by omega⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hterm_le : ∀ p ∈ pairs,
      (((hfin.toFinset.filter
        (fun S ↦ (S.numericalMultiplicity, S.numericalConductor - 1) = p)).card : ℕ) : ℝ) ≤
        3 * ((8 : ℝ) / 5) ^ g := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    by_cases hD5 : 5 ≤ p.2 / p.1
    · have hsub_card : (hfin.toFinset.filter
          (fun S ↦ (S.numericalMultiplicity, S.numericalConductor - 1) = p)).card ≤
          {S ∈ numericalSemigroupsOfGenus g |
            S.numericalMultiplicity = p.1 ∧ S.numericalConductor = p.2 + 1}.ncard := by
        have hfin_fib : {S ∈ numericalSemigroupsOfGenus g |
            S.numericalMultiplicity = p.1 ∧ S.numericalConductor = p.2 + 1}.Finite :=
          (finite_numericalSemigroupsOfGenus g).subset (fun _ h ↦ h.1)
        rw [Set.ncard_eq_toFinset_card _ hfin_fib]
        refine Finset.card_le_card fun S hS ↦ ?_
        rw [Finset.mem_filter, Set.Finite.mem_toFinset, Prod.ext_iff] at hS
        rw [Set.Finite.mem_toFinset]
        have hc_gt := hS.1.2
        have hF_eq := hS.2.2
        exact ⟨hS.1.1, hS.2.1, by omega⟩
      exact (Nat.cast_le.mpr hsub_card).trans
        (card_fiber_multiplicity_frob_ge_five_le g p.1 p.2 hp.1.1 hD5)
    · have hempty : hfin.toFinset.filter
          (fun S ↦ (S.numericalMultiplicity, S.numericalConductor - 1) = p) = ∅ := by
        ext S
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Prod.ext_iff,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hSg, hgt5⟩ hm_eq hF_eq
        have h5 : 5 * p.1 ≤ p.2 := by omega
        have hdiv : 5 ≤ p.2 / p.1 := (Nat.le_div_iff_mul_le (by omega : 0 < p.1)).mpr h5
        exact hD5 hdiv
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
  calc
    ∑ p ∈ pairs,
        (((hfin.toFinset.filter
          (fun S ↦ (S.numericalMultiplicity, S.numericalConductor - 1) = p)).card : ℕ) : ℝ)
        ≤ ∑ _p ∈ pairs, (3 * ((8 : ℝ) / 5) ^ g) := Finset.sum_le_sum hterm_le
    _ = (pairs.card : ℝ) * (3 * ((8 : ℝ) / 5) ^ g) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((g : ℝ) + 1) ^ 2) * (3 * ((8 : ℝ) / 5) ^ g) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard : pairs.card = g * (2 * g) := by
            have hicc : (Finset.Icc 2 (g + 1)).card = g := by
              rw [Nat.card_Icc]
              omega
            dsimp only [pairs]
            rw [Finset.card_product, hicc, Finset.card_range]
          rw [hcard]
          push_cast
          nlinarith
    _ = 6 * ((g : ℝ) + 1) ^ 2 * ((8 : ℝ) / 5) ^ g := by ring

/-- The count of numerical semigroups of genus `g` with `5 m(S) < c(S)` is `o(φ^g)` as `g → ∞`. -/
theorem tendsto_ncard_conductor_gt_five_mul_div_goldenRatio_pow :
    Filter.Tendsto
      (fun g : ℕ ↦
        ({S ∈ numericalSemigroupsOfGenus g |
          5 * S.numericalMultiplicity < S.numericalConductor}.ncard : ℝ) /
          Real.goldenRatio ^ g)
      Filter.atTop (nhds 0) := by
  set r : ℝ := ((8 : ℝ) / 5) / Real.goldenRatio
  have hr_nn : 0 ≤ r := div_nonneg (by norm_num) Real.goldenRatio_pos.le
  have hr_lt : r < 1 := by
    rw [div_lt_one Real.goldenRatio_pos, Real.goldenRatio]
    have h5 : (2.236 : ℝ) < √5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlim_poly : Filter.Tendsto
      (fun g : ℕ ↦ 6 * ((g : ℝ) + 1) ^ 2 * r ^ g) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) ^ 0 * r ^ g) Filter.atTop (nhds 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt
    have h1 : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) ^ 1 * r ^ g) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_nn hr_lt
    have h2 : Filter.Tendsto (fun g : ℕ ↦ (g : ℝ) ^ 2 * r ^ g) Filter.atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_lt_one 2 hr_nn hr_lt
    have hcomb := ((h2.add (h1.const_mul 2)).add h0).const_mul 6
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun g ↦ ?_
    ring
  refine squeeze_zero (fun _ ↦ div_nonneg (Nat.cast_nonneg _)
    (pow_nonneg Real.goldenRatio_pos.le _)) (fun g ↦ ?_) hlim_poly
  have hφ_pos : 0 < Real.goldenRatio ^ g := pow_pos Real.goldenRatio_pos g
  calc
    ({S ∈ numericalSemigroupsOfGenus g |
      5 * S.numericalMultiplicity < S.numericalConductor}.ncard : ℝ) / Real.goldenRatio ^ g
        ≤ (6 * ((g : ℝ) + 1) ^ 2 * ((8 : ℝ) / 5) ^ g) / Real.goldenRatio ^ g :=
          div_le_div_of_nonneg_right (ncard_conductor_gt_five_mul_multiplicity_le g) hφ_pos.le
    _ = 6 * ((g : ℝ) + 1) ^ 2 * r ^ g := by
          rw [mul_div_assoc, ← div_pow]

end FiveMultiplicityTailBound

end PaperLib.AddSubmonoid
