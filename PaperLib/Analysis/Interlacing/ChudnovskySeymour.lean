module

public import PaperLib.Analysis.Interlacing.Wagner

import PaperLib.Analysis.PolyaSchur.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chudnovsky–Seymour Compatibility Criterion

Characterization of finite compatible families of positive-leading real-rooted polynomials: a
finite family `(p i)_{i ∈ s}` has all nontrivial nonnegative linear combinations nonzero and
real-rooted if and only if the family admits a common positive-leading real-rooted interleaver
`h` (`p i ≪ h` for all `i ∈ s`).

## Main declarations

- `Polynomial.IsCompatiblePair`, `Polynomial.isCompatiblePair_iff_splits_of_pos_leadingCoeff`,
  `Polynomial.IsCompatibleFamily`, `Polynomial.IsCompatibleFamily.pair`,
  `Polynomial.isCompatiblePair_iff_isCompatibleFamily_finTwo`, `Polynomial.HasCommonInterleaver`:
  definitions of compatible pairs, compatible finite families, and common interleavers.
- `Polynomial.natDegree_le_succ_of_compatiblePair`: compatible positive-leading real-rooted
  polynomials satisfy `p.natDegree ≤ q.natDegree + 1`.
- `Polynomial.sortedRootsDesc_le_of_compatiblePair`: compatible positive-leading real-rooted
  polynomials satisfy `p.sortedRootsDesc[k] ≤ q.sortedRootsDesc[k - 1]`.
- `Polynomial.chudnovskySeymour_iff`, `Polynomial.chudnovskySeymour_iff_hasCommonInterleaver`,
  `Polynomial.isCompatiblePair_iff_exists_commonInterleaver`: main equivalence proved under
  standard Lean axioms.
- `Polynomial.isCompatiblePair_quad_witness`, `Polynomial.not_brandenInterlaces_quad_witness`,
  `Polynomial.not_isCompatiblePair_one_X_sq`, `Polynomial.not_isCompatiblePair_neg_opposite`:
  nontrivial compatibility and sharpness witnesses.

## References

* Jian Ding, Lingen Ding, *A common interleaver for two antichain polynomials on $[k]$$\times$
  $P_{n,s}$*, arXiv:2609.25717 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace Polynomial

/-! ### Definitions and basic properties of compatible polynomials -/

section CompatibilityDefs

/-- Two polynomials `p, q : ℝ[X]` form a compatible pair if both are nonzero and every nontrivial
nonnegative linear combination `α p + β q` (`α, β ≥ 0`, `α + β > 0`) is nonzero and splits over
`ℝ`. -/
def IsCompatiblePair (p q : ℝ[X]) : Prop :=
  p ≠ 0 ∧ q ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β →
    C α * p + C β * q ≠ 0 ∧ (C α * p + C β * q).Splits

lemma isCompatiblePair_def (p q : ℝ[X]) :
    IsCompatiblePair p q =
      (p ≠ 0 ∧ q ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β →
        C α * p + C β * q ≠ 0 ∧ (C α * p + C β * q).Splits) := rfl

@[simp, grind =] theorem isCompatiblePair_iff {p q : ℝ[X]} :
    IsCompatiblePair p q ↔
      p ≠ 0 ∧ q ≠ 0 ∧ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β →
        C α * p + C β * q ≠ 0 ∧ (C α * p + C β * q).Splits := Iff.rfl

/-- The left component of a compatible pair is nonzero. -/
lemma IsCompatiblePair.ne_zero_left {p q : ℝ[X]} (h : IsCompatiblePair p q) : p ≠ 0 := h.1

/-- The right component of a compatible pair is nonzero. -/
lemma IsCompatiblePair.ne_zero_right {p q : ℝ[X]} (h : IsCompatiblePair p q) : q ≠ 0 := h.2.1

/-- Compatibility of pairs is symmetric. -/
theorem IsCompatiblePair.symm {p q : ℝ[X]} (h : IsCompatiblePair p q) : IsCompatiblePair q p := by
  refine ⟨h.2.1, h.1, fun α β hα hβ hpos ↦ ?_⟩
  simpa only [add_comm (C α * q) (C β * p)] using h.2.2 β α hβ hα (by linarith)

private lemma leadingCoeff_linearCombination_pos_aux {p q : ℝ[X]}
    (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hpos : 0 < α + β) :
    0 < (C α * p + C β * q).leadingCoeff := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · simpa [leadingCoeff_mul, leadingCoeff_C] using mul_pos (show 0 < β by linarith) hq
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · simpa [leadingCoeff_mul, leadingCoeff_C] using mul_pos hα_pos hp
  have hda := natDegree_C_mul (p := p) hα_pos.ne'
  have hdb := natDegree_C_mul (p := q) hβ_pos.ne'
  rcases lt_trichotomy p.natDegree q.natDegree with hlt | heq | hgt
  · rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)), leadingCoeff_mul,
      leadingCoeff_C]
    exact mul_pos hβ_pos hq
  · have hle : (C α * p + C β * q).natDegree ≤ q.natDegree :=
      (natDegree_add_le _ _).trans (max_le (by omega) (by omega))
    have hcp : 0 < (C α * p + C β * q).coeff q.natDegree := by
      rw [coeff_add, coeff_C_mul, coeff_C_mul,
        show p.coeff q.natDegree = p.leadingCoeff by rw [leadingCoeff, heq],
        show q.coeff q.natDegree = q.leadingCoeff from rfl]
      exact add_pos (mul_pos hα_pos hp) (mul_pos hβ_pos hq)
    rwa [leadingCoeff, le_antisymm hle (le_natDegree_of_ne_zero hcp.ne')]
  · rw [add_comm, leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)), leadingCoeff_mul,
      leadingCoeff_C]
    exact mul_pos hα_pos hp

/-- When both polynomials have strictly positive leading coefficients, compatibility is equivalent
to all nonnegative linear combinations splitting over `ℝ`. -/
theorem isCompatiblePair_iff_splits_of_pos_leadingCoeff {p q : ℝ[X]}
    (hp : 0 < p.leadingCoeff) (hq : 0 < q.leadingCoeff) :
    IsCompatiblePair p q ↔ ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → (C α * p + C β * q).Splits := by
  refine ⟨fun h α β hα hβ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le (add_nonneg hα hβ) with h0 | hpos
    · rw [show α = 0 by linarith, show β = 0 by linarith, C_0, zero_mul, zero_mul, add_zero]
      exact Splits.zero
    · exact (h.2.2 α β hα hβ hpos).2
  · refine ⟨leadingCoeff_ne_zero.mp hp.ne', leadingCoeff_ne_zero.mp hq.ne',
      fun α β hα hβ hpos ↦ ⟨?_, h α β hα hβ⟩⟩
    exact leadingCoeff_ne_zero.mp
      (leadingCoeff_linearCombination_pos_aux hp hq hα hβ hpos).ne'

/-- A finite family `(p i)_{i ∈ s}` is compatible if every member is nonzero and every nontrivial
nonnegative linear combination `∑ i ∈ s, c i * p i` (`c i ≥ 0`, some `c i > 0`) is nonzero and
splits over `ℝ`. -/
def IsCompatibleFamily {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) : Prop :=
  (∀ i ∈ s, p i ≠ 0) ∧
    ∀ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) → (∃ i ∈ s, 0 < c i) →
      (∑ i ∈ s, C (c i) * p i) ≠ 0 ∧ (∑ i ∈ s, C (c i) * p i).Splits

lemma isCompatibleFamily_def {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) :
    IsCompatibleFamily s p =
      ((∀ i ∈ s, p i ≠ 0) ∧
        ∀ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) → (∃ i ∈ s, 0 < c i) →
          (∑ i ∈ s, C (c i) * p i) ≠ 0 ∧ (∑ i ∈ s, C (c i) * p i).Splits) := rfl

@[simp, grind =] theorem isCompatibleFamily_iff {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} :
    IsCompatibleFamily s p ↔
      (∀ i ∈ s, p i ≠ 0) ∧
        ∀ c : ι → ℝ, (∀ i ∈ s, 0 ≤ c i) → (∃ i ∈ s, 0 < c i) →
          (∑ i ∈ s, C (c i) * p i) ≠ 0 ∧ (∑ i ∈ s, C (c i) * p i).Splits := Iff.rfl

/-- Every pair of members of a compatible family is a compatible pair. -/
theorem IsCompatibleFamily.pair {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (h : IsCompatibleFamily s p) :
    IsCompatiblePair (p i) (p j) := by
  classical
  refine ⟨h.1 i hi, h.1 j hj, fun α β hα hβ hpos ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    let c : ι → ℝ := fun k ↦ if k = i then α + β else 0
    have hc_nn : ∀ k ∈ s, 0 ≤ c k := fun k _ ↦ by dsimp [c]; split_ifs <;> linarith
    have hc_pos : ∃ k ∈ s, 0 < c k := ⟨i, hi, by simp [c, hpos]⟩
    have hsum : (∑ k ∈ s, C (c k) * p k) = C α * p i + C β * p i := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [c, hki]) (fun hni ↦ (hni hi).elim)]
      simp [c, C_add, add_mul]
    simpa only [hsum] using h.2 c hc_nn hc_pos
  · let c : ι → ℝ := fun k ↦ if k = i then α else if k = j then β else 0
    have hc_nn : ∀ k ∈ s, 0 ≤ c k := fun k _ ↦ by dsimp [c]; split_ifs <;> linarith
    have hc_pos : ∃ k ∈ s, 0 < c k := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · exact ⟨j, hj, by simp [c, Ne.symm hij]; linarith⟩
      · exact ⟨i, hi, by simp [c, hα_pos]⟩
    have hsum : (∑ k ∈ s, C (c k) * p k) = C α * p i + C β * p j := by
      have hj_mem : j ∈ s.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
      rw [← Finset.add_sum_erase s _ hi, ← Finset.add_sum_erase (s.erase i) _ hj_mem]
      have hrest : (∑ k ∈ (s.erase i).erase j, C (c k) * p k) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
          have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [c, hk1, hk2]
      rw [hrest, add_zero]
      simp [c, Ne.symm hij]
    simpa only [hsum] using h.2 c hc_nn hc_pos

/-- A pair `(p, q)` is compatible if and only if the two-element family `![p, q]` on
`Finset.univ : Finset (Fin 2)` is compatible. -/
theorem isCompatiblePair_iff_isCompatibleFamily_finTwo (p q : ℝ[X]) :
    IsCompatiblePair p q ↔ IsCompatibleFamily (Finset.univ : Finset (Fin 2)) ![p, q] := by
  refine ⟨fun ⟨hp, hq, h⟩ ↦ ⟨fun i _ ↦ by fin_cases i <;> assumption, ?_⟩,
      fun ⟨hne, h⟩ ↦ ⟨hne 0 (Finset.mem_univ _), hne 1 (Finset.mem_univ _), ?_⟩⟩
  · intro c hc_nn ⟨i, _, hi⟩
    have hsum : (∑ k : Fin 2, C (c k) * ![p, q] k) = C (c 0) * p + C (c 1) * q := by
      rw [Fin.sum_univ_two]; rfl
    have hpos : 0 < c 0 + c 1 := by
      fin_cases i
      · exact add_pos_of_pos_of_nonneg hi (hc_nn 1 (Finset.mem_univ _))
      · exact add_pos_of_nonneg_of_pos (hc_nn 0 (Finset.mem_univ _)) hi
    rw [hsum]
    exact h (c 0) (c 1) (hc_nn 0 (Finset.mem_univ _)) (hc_nn 1 (Finset.mem_univ _)) hpos
  · intro α β hα hβ hpos
    have hc_pos : ∃ i ∈ (Finset.univ : Finset (Fin 2)), 0 < ![α, β] i := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · exact ⟨1, Finset.mem_univ _, by simpa using hpos⟩
      · exact ⟨0, Finset.mem_univ _, by simpa using hα_pos⟩
    have hsum : (∑ k : Fin 2, C (![α, β] k) * ![p, q] k) = C α * p + C β * q := by
      rw [Fin.sum_univ_two]; rfl
    simpa only [hsum] using h ![α, β] (fun i _ ↦ by fin_cases i <;> assumption) hc_pos

/-- A family `(p i)_{i ∈ s}` has a common interleaver if there exists a nonzero splitting
polynomial `h` such that every `p i` (`i ∈ s`) is nonzero, splits over `ℝ`, and has interlacing
roots with `h`. -/
def HasCommonInterleaver {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) : Prop :=
  ∃ h : ℝ[X], h ≠ 0 ∧ h.Splits ∧
    ∀ i ∈ s, p i ≠ 0 ∧ (p i).Splits ∧ (p i).HasInterlacingRoots h

lemma hasCommonInterleaver_def {ι : Type*} (s : Finset ι) (p : ι → ℝ[X]) :
    HasCommonInterleaver s p =
      (∃ h : ℝ[X], h ≠ 0 ∧ h.Splits ∧
        ∀ i ∈ s, p i ≠ 0 ∧ (p i).Splits ∧ (p i).HasInterlacingRoots h) := rfl

@[simp, grind =] theorem hasCommonInterleaver_iff {ι : Type*} {s : Finset ι} {p : ι → ℝ[X]} :
    HasCommonInterleaver s p ↔
      ∃ h : ℝ[X], h ≠ 0 ∧ h.Splits ∧
        ∀ i ∈ s, p i ≠ 0 ∧ (p i).Splits ∧ (p i).HasInterlacingRoots h := Iff.rfl

end CompatibilityDefs

/-! ### Vieta and iterated-derivative helpers -/

section VietaAndDerivatives

private lemma multiset_esymm_one (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

private lemma multiset_sum_sq_eq_sum_map_sq_add_two_mul_esymm (s : Multiset ℝ) :
    s.sum ^ 2 = (s.map (· ^ 2)).sum + 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty =>
    have h0 : Multiset.powersetCard 2 (0 : Multiset ℝ) = 0 := rfl
    simp [Multiset.esymm, h0]
  | cons a s ih =>
    have hesymm : (a ::ₘ s).esymm 2 = a * s.sum + s.esymm 2 := by
      have h1 : ((s.powersetCard 1).map Multiset.prod).sum = s.sum := multiset_esymm_one s
      simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add,
        Multiset.sum_add, Multiset.map_map, Function.comp_def, Multiset.prod_cons,
        Multiset.sum_map_mul_left, add_comm]
      rw [h1]
    simp only [Multiset.sum_cons, Multiset.map_cons, hesymm]
    linarith [ih]

private lemma vieta_sum_sq_eq_of_splits {p : ℝ[X]} (hp : p.Splits) (hdeg : 2 ≤ p.natDegree)
    (hlc : p.leadingCoeff ≠ 0) :
    (p.roots.map (· ^ 2)).sum =
      (p.coeff (p.natDegree - 1) / p.leadingCoeff) ^ 2 -
        2 * (p.coeff (p.natDegree - 2) / p.leadingCoeff) := by
  have hv1 := coeff_eq_esymm_roots_of_splits hp (k := p.natDegree - 1) (by omega)
  have hv2 := coeff_eq_esymm_roots_of_splits hp (k := p.natDegree - 2) (by omega)
  rw [show p.natDegree - (p.natDegree - 1) = 1 by omega, pow_one, multiset_esymm_one] at hv1
  rw [show p.natDegree - (p.natDegree - 2) = 2 by omega] at hv2
  have hsum : p.roots.sum = -p.coeff (p.natDegree - 1) / p.leadingCoeff := by
    rw [eq_div_iff hlc]; linarith
  have he2 : p.roots.esymm 2 = p.coeff (p.natDegree - 2) / p.leadingCoeff := by
    rw [eq_div_iff hlc]; linarith
  have hsq := multiset_sum_sq_eq_sum_map_sq_add_two_mul_esymm p.roots
  rw [hsum, he2] at hsq
  calc (p.roots.map (· ^ 2)).sum = (-p.coeff (p.natDegree - 1) / p.leadingCoeff) ^ 2 -
        2 * (p.coeff (p.natDegree - 2) / p.leadingCoeff) := by linarith
    _ = (p.coeff (p.natDegree - 1) / p.leadingCoeff) ^ 2 -
        2 * (p.coeff (p.natDegree - 2) / p.leadingCoeff) := by ring

private lemma vieta_e1_sq_sub_two_e2_nonneg {p : ℝ[X]} (hp : p.Splits) (hdeg : 2 ≤ p.natDegree)
    (hlc : p.leadingCoeff ≠ 0) :
    0 ≤ (p.coeff (p.natDegree - 1) / p.leadingCoeff) ^ 2 -
      2 * (p.coeff (p.natDegree - 2) / p.leadingCoeff) := by
  rw [← vieta_sum_sq_eq_of_splits hp hdeg hlc]
  exact Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg r

private lemma root_sq_le_of_splits {p : ℝ[X]} (hp : p.Splits) (hdeg : 2 ≤ p.natDegree)
    (hlc : p.leadingCoeff ≠ 0) {r : ℝ} (hr : r ∈ p.roots) :
    r ^ 2 ≤ (p.coeff (p.natDegree - 1) / p.leadingCoeff) ^ 2 -
      2 * (p.coeff (p.natDegree - 2) / p.leadingCoeff) := by
  rw [← vieta_sum_sq_eq_of_splits hp hdeg hlc]
  exact Multiset.single_le_sum
    (fun x hx ↦ by obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg y)
    (r ^ 2) (Multiset.mem_map_of_mem _ hr)

private lemma abs_le_abs_add_one_of_sq_le {r C₀ : ℝ} (hr : r ^ 2 ≤ C₀) : |r| ≤ |C₀| + 1 := by
  by_contra hgt; push Not at hgt
  have h1 : 1 ≤ |r| := by linarith [abs_nonneg C₀]
  have hsq : |r| ≤ r ^ 2 := by nlinarith [sq_abs r]
  linarith [le_abs_self C₀]

private lemma abs_multiset_sum_le_sum_abs (s : Multiset ℝ) : |s.sum| ≤ (s.map abs).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (abs_add_le a s.sum).trans (add_le_add le_rfl ih)

private lemma abs_prod_le_pow_of_forall_abs_le {s : Multiset ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ r ∈ s, |r| ≤ B) : |s.prod| ≤ B ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, abs_mul, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)) (abs_nonneg _) hB

private lemma abs_esymm_le_of_forall_abs_le {s : Multiset ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ r ∈ s, |r| ≤ B) (k : ℕ) : |s.esymm k| ≤ (s.card.choose k : ℝ) * B ^ k := by
  rw [Multiset.esymm]
  refine (abs_multiset_sum_le_sum_abs _).trans ?_
  have hmem : ∀ x ∈ ((s.powersetCard k).map Multiset.prod).map abs, x ≤ B ^ k := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hts, hcard⟩ := Multiset.mem_powersetCard.mp ht
    rw [← hcard]
    exact abs_prod_le_pow_of_forall_abs_le hB fun r hr ↦ hs r (Multiset.mem_of_le hts hr)
  have hsum := Multiset.sum_le_card_nsmul (((s.powersetCard k).map Multiset.prod).map abs)
    (B ^ k) hmem
  simpa [nsmul_eq_mul, Multiset.card_map, Multiset.card_powersetCard] using hsum

private lemma iter_deriv_add (f g : ℝ[X]) (k : ℕ) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]

private lemma splits_iterate_derivative {f : ℝ[X]} (hf : f.Splits) (k : ℕ) :
    (derivative^[k] f).Splits := by
  induction k with
  | zero => exact hf
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact isRealHyperbolic_iff_splits.mp ((isRealHyperbolic_iff_splits.mpr ih).derivative)

private lemma natDegree_iterate_derivative_eq {f : ℝ[X]} (hf : 0 < f.leadingCoeff)
    {k : ℕ} (hk : k ≤ f.natDegree) :
    (derivative^[k] f).natDegree = f.natDegree - k ∧ 0 < (derivative^[k] f).leadingCoeff := by
  have hle := natDegree_iterate_derivative f k
  have hpos : 0 < (derivative^[k] f).coeff (f.natDegree - k) := by
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, nsmul_eq_mul]
    exact mul_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hk)) hf
  have heq : (derivative^[k] f).natDegree = f.natDegree - k :=
    le_antisymm hle (le_natDegree_of_ne_zero hpos.ne')
  exact ⟨heq, by rwa [leadingCoeff, heq]⟩

private lemma iterate_derivative_natDegree_eq_C (f : ℝ[X]) :
    derivative^[f.natDegree] f = C ((Nat.factorial f.natDegree : ℝ) * f.leadingCoeff) := by
  have hle : (derivative^[f.natDegree] f).natDegree = 0 := by
    have := natDegree_iterate_derivative f f.natDegree; omega
  rw [eq_C_of_natDegree_eq_zero hle, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    nsmul_eq_mul, leadingCoeff]

end VietaAndDerivatives

/-! ### Degree gap bound for compatible pairs -/

section DegreeBound

/-- Compatible positive-leading real-rooted polynomials satisfy `p.natDegree ≤ q.natDegree + 1`
(and symmetrically `q.natDegree ≤ p.natDegree + 1`). -/
theorem natDegree_le_succ_of_compatiblePair {p q : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted)
    (hcomp : IsCompatiblePair p q) : p.natDegree ≤ q.natDegree + 1 := by
  by_contra hlt; push Not at hlt
  set d := q.natDegree
  set R := derivative^[d] p
  set cq : ℝ := (Nat.factorial d : ℝ) * q.leadingCoeff
  have hcq_pos : 0 < cq := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) hq.leadingCoeff_pos
  have hR_deg := natDegree_iterate_derivative_eq hp.leadingCoeff_pos (by omega : d ≤ p.natDegree)
  set m := R.natDegree
  have hm : 2 ≤ m := by omega
  have hR_split_add : ∀ M : ℝ, 0 < M → (R + C M).Splits := fun M hM ↦ by
    have ht : 0 < cq / M := div_pos hcq_pos hM
    have hsp := splits_iterate_derivative (hcomp.2.2 (cq / M) 1 ht.le zero_le_one (by linarith)).2 d
    have hid : derivative^[d] (C (cq / M) * p + C 1 * q) = C (cq / M) * (R + C M) := by
      rw [iter_deriv_add, iterate_derivative_C_mul, iterate_derivative_C_mul,
        iterate_derivative_natDegree_eq_C q, C_1, one_mul, mul_add, ← C_mul,
        div_mul_cancel₀ _ hM.ne']
    rw [hid] at hsp
    have hsp2 := hsp.C_mul (cq / M)⁻¹
    rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ ht.ne', C_1, one_mul] at hsp2
  have hRM_deg : ∀ M : ℝ, 0 < M →
      (R + C M).natDegree = m ∧ (R + C M).leadingCoeff = R.leadingCoeff := fun M _ ↦ by
    have hm_pos : 0 < R.natDegree := lt_of_lt_of_le (by norm_num) hm
    have hlt' : (C M).degree < R.degree := by
      rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hR_deg.2.ne')]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
    exact ⟨natDegree_add_eq_left_of_degree_lt hlt',
      by rw [add_comm]; exact leadingCoeff_add_of_degree_lt hlt'⟩
  rcases eq_or_lt_of_le hm with hm2 | hm3
  · set M : ℝ := R.leadingCoeff * (R.coeff 1 / R.leadingCoeff) ^ 2 + |R.coeff 0| + 1
    have hM_pos : 0 < M := by
      have hsq : 0 ≤ R.leadingCoeff * (R.coeff 1 / R.leadingCoeff) ^ 2 :=
        mul_nonneg hR_deg.2.le (sq_nonneg _)
      linarith [abs_nonneg (R.coeff 0)]
    have hv := vieta_e1_sq_sub_two_e2_nonneg (hR_split_add M hM_pos)
      (by rw [(hRM_deg M hM_pos).1]; omega)
      (by rw [(hRM_deg M hM_pos).2]; exact hR_deg.2.ne')
    rw [(hRM_deg M hM_pos).1, (hRM_deg M hM_pos).2, ← hm2] at hv
    simp only [Nat.add_one_sub_one, Nat.sub_self, coeff_add, coeff_C_zero,
      coeff_C_succ, add_zero] at hv
    have hmul := mul_nonneg hR_deg.2.le hv
    rw [mul_sub, show R.leadingCoeff * (2 * ((R.coeff 0 + M) / R.leadingCoeff)) =
      2 * (R.coeff 0 + M) by rw [mul_left_comm, mul_div_cancel₀ _ hR_deg.2.ne']] at hmul
    have hsq_nonneg : 0 ≤ R.leadingCoeff * (R.coeff 1 / R.leadingCoeff) ^ 2 :=
      mul_nonneg hR_deg.2.le (sq_nonneg _)
    linarith [neg_le_abs (R.coeff 0)]
  · set C₀ : ℝ := (R.coeff (m - 1) / R.leadingCoeff) ^ 2 -
        2 * (R.coeff (m - 2) / R.leadingCoeff)
    set B : ℝ := |C₀| + 1
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn
      R.continuous.continuousOn
    set M : ℝ := max K 0 + 1
    have hM_pos : 0 < M := by linarith [le_max_right K 0]
    have hRM_sp := hR_split_add M hM_pos
    obtain ⟨hRM_d, hRM_lc⟩ := hRM_deg M hM_pos
    have hcard : 0 < (R + C M).roots.card := by
      rw [← hRM_sp.natDegree_eq_card_roots, hRM_d]; omega
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
    have hsq := root_sq_le_of_splits hRM_sp (by omega) (by rw [hRM_lc]; exact hR_deg.2.ne') hr
    rw [hRM_d, hRM_lc] at hsq
    have hc1 : (R + C M).coeff (m - 1) = R.coeff (m - 1) := by
      rw [coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    have hc2 : (R + C M).coeff (m - 2) = R.coeff (m - 2) := by
      rw [coeff_add, coeff_C, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
    rw [hc1, hc2] at hsq
    have hr_mem : r ∈ Set.Icc (-B) B := abs_le.mp (abs_le_abs_add_one_of_sq_le hsq)
    have hRr_bound : |R.eval r| ≤ K := by simpa [Real.norm_eq_abs] using hK r hr_mem
    have hRM_ne : R + C M ≠ 0 := leadingCoeff_ne_zero.mp (by rw [hRM_lc]; exact hR_deg.2.ne')
    have heval : (R + C M).eval r = 0 := (mem_roots hRM_ne).mp hr
    simp only [eval_add, eval_C] at heval
    linarith [neg_le_abs (R.eval r), le_max_left K 0]

end DegreeBound

/-! ### Shift, reverse, and projective unit-sphere stability helpers -/

section ShiftReverseSphere

private lemma splits_multiset_prod_X_sub_C (s : Multiset ℝ) :
    (s.map fun r ↦ X - C r).prod.Splits := by
  induction s using Multiset.induction_on with
  | empty => simp [Splits.one]
  | cons a t ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact (Splits.X_sub_C a).mul ih

private lemma splits_comp_X_add_C {p : ℝ[X]} (hp : p.Splits) (a : ℝ) :
    (p.comp (X + C a)).Splits := by
  have heq : p.comp (X + C a) =
      C p.leadingCoeff * ((p.roots.map fun r ↦ r - a).map fun r ↦ X - C r).prod := by
    nth_rw 1 [hp.eq_prod_roots]
    rw [mul_comp, C_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [heq]
  exact (splits_multiset_prod_X_sub_C _).C_mul _

private lemma leadingCoeff_comp_X_add_C (p : ℝ[X]) (a : ℝ) :
    (p.comp (X + C a)).leadingCoeff = p.leadingCoeff := by
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero),
    (monic_X_add_C a).leadingCoeff, one_pow, mul_one]

private lemma derivative_comp_X_add_C (p : ℝ[X]) (a : ℝ) :
    (p.comp (X + C a)).derivative = p.derivative.comp (X + C a) := by
  simp [derivative_comp]

private lemma reverse_X_sub_C {r : ℝ} (hr : r ≠ 0) :
    (X - C r : ℝ[X]).reverse = C (-r) * (X - C r⁻¹) := by
  have hdeg : (X - C r : ℝ[X]).natDegree = 1 := natDegree_X_sub_C r
  ext n; rw [coeff_reverse, hdeg, coeff_C_mul]
  rcases n with _ | _ | m
  · simp [revAt_le, hr]
  · simp [revAt_le]
  · have hrev : revAt 1 (m + 2) = m + 2 := by
      change (if m + 2 ≤ 1 then 1 - (m + 2) else m + 2) = m + 2; simp
    rw [hrev]; simp [coeff_X]

private lemma reverse_prod_ne_zero_roots (s : Multiset ℝ) (hs : ∀ r ∈ s, r ≠ 0) :
    (s.map fun r ↦ X - C r).prod.reverse =
      C ((s.map fun r ↦ -r).prod) * (s.map fun r ↦ X - C r⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [show (1 : ℝ[X]).reverse = 1 by rw [← C_1, reverse_C]]
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a t)
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, reverse_X_sub_C ha,
      ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr), Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_cons, Multiset.prod_cons, map_mul]
    ring

private lemma reverse_splits_of_coeff_zero_ne_zero {p : ℝ[X]} (hp : p.Splits)
    (hc0 : p.coeff 0 ≠ 0) : p.reverse.Splits := by
  have hp0 : p ≠ 0 := fun h ↦ hc0 (by simp [h])
  have hroots_ne : ∀ r ∈ p.roots, r ≠ 0 := fun r hr heq ↦ by
    subst heq
    have hev : p.eval 0 = 0 := (mem_roots hp0).mp hr
    rw [← coeff_zero_eq_eval_zero] at hev
    exact hc0 hev
  rw [hp.eq_prod_roots, reverse_mul_of_domain, reverse_C,
    reverse_prod_ne_zero_roots p.roots hroots_ne]
  have hmap : (p.roots.map fun r ↦ X - C r⁻¹) = (p.roots.map Inv.inv).map fun r ↦ X - C r := by
    rw [Multiset.map_map]; rfl
  rw [hmap]
  exact (Splits.C _).mul ((Splits.C _).mul (splits_multiset_prod_X_sub_C _))

private lemma reverse_natDegree_of_coeff_zero_ne_zero {p : ℝ[X]} (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.natDegree = p.natDegree := by
  have htr : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0)
  rw [reverse_natDegree, htr, Nat.sub_zero]

private lemma reverse_leadingCoeff_of_coeff_zero_ne_zero {p : ℝ[X]} (hc0 : p.coeff 0 ≠ 0) :
    p.reverse.leadingCoeff = p.coeff 0 := by
  have htr : p.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc0)
  rw [reverse_leadingCoeff, trailingCoeff, htr]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h_eq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h_eq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_coeff_finset_prod {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ[X]) (hf : ∀ i ∈ s, ∀ k, Continuous fun x ↦ (f i x).coeff k) :
    ∀ k, Continuous fun x ↦ (∏ i ∈ s, f i x).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => intro k; simpa using continuous_const
  | insert a s ha ih =>
    intro k
    have h_eq : (fun x ↦ (∏ i ∈ insert a s, f i x).coeff k) =
        fun x ↦ ∑ p ∈ Finset.antidiagonal k,
          (f a x).coeff p.1 * (∏ i ∈ s, f i x).coeff p.2 := by
      ext x; rw [Finset.prod_insert ha, coeff_mul]
    rw [h_eq]
    exact continuous_sum_finset _ _ fun p _ ↦
      (hf a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma exists_unit_sphere_factorization {d : ℕ} {p : ℝ[X]} (hp : p.Splits)
    (hdeg : p.natDegree ≤ d) :
    ∃ (c : ℝ) (v : Fin d → Metric.sphere (0 : ℝ × ℝ) 1),
      p = C c * ∏ i : Fin d, (C (v i).val.1 * X - C (v i).val.2) := by
  set l : List ℝ := p.roots.toList
  have hlen : l.length ≤ d := by
    rw [Multiset.length_toList, ← hp.natDegree_eq_card_roots]; exact hdeg
  let nrm : Fin d → ℝ := fun i ↦ if h : i.val < l.length then ‖((1 : ℝ), l[i.val])‖ else 1
  have hnrm_pos : ∀ i : Fin d, 0 < nrm i := fun i ↦ by
    dsimp only [nrm]; split_ifs with h
    · exact norm_pos_iff.mpr (by simp)
    · exact zero_lt_one
  let v : Fin d → Metric.sphere (0 : ℝ × ℝ) 1 := fun i ↦
    if h : i.val < l.length then
      ⟨(nrm i)⁻¹ • ((1 : ℝ), l[i.val]), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hnrm_pos i))]
        have hdef : nrm i = ‖((1 : ℝ), l[i.val])‖ := by simp [nrm, h]
        rw [← hdef, inv_mul_cancel₀ (hnrm_pos i).ne']⟩
    else ⟨((0 : ℝ), (-1 : ℝ)), by rw [mem_sphere_zero_iff_norm, Prod.norm_def]; norm_num⟩
  refine ⟨p.leadingCoeff * ∏ i : Fin d, nrm i, v, ?_⟩
  rw [map_mul, mul_assoc, map_prod, ← Finset.prod_mul_distrib]
  have hfactor : ∀ i : Fin d, C (nrm i) * (C (v i).val.1 * X - C (v i).val.2) =
      if h : i.val < l.length then X - C l[i.val] else 1 := fun i ↦ by
    by_cases h : i.val < l.length
    · simp only [v, h, ↓reduceDIte, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
      rw [mul_sub, ← mul_assoc, ← C_mul, ← C_mul, mul_inv_cancel₀ (hnrm_pos i).ne',
        ← mul_assoc, mul_inv_cancel₀ (hnrm_pos i).ne', one_mul, C_1, one_mul]
    · simp [v, nrm, h]
  simp_rw [hfactor]
  have hprod_eq : (∏ i : Fin d, if h : i.val < l.length then (X - C l[i.val] : ℝ[X]) else 1) =
      (l.map (X - C ·)).prod := by
    rw [Finset.prod_dite, Finset.prod_const_one, mul_one]
    trans ∏ j : Fin l.length, (X - C l[j.val] : ℝ[X])
    · refine Finset.prod_bij (fun x _ ↦ ⟨x.val.val, (Finset.mem_filter.mp x.property).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)))
        (fun j _ ↦ ⟨⟨⟨j.val, lt_of_lt_of_le j.isLt hlen⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩, by simp, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [← List.prod_ofFn]; exact congrArg List.prod (List.ext_getElem (by simp) (by simp))
  rw [hprod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, ← hp.eq_prod_roots]

private lemma linear_ne_zero_of_mem_sphere {u : Metric.sphere (0 : ℝ × ℝ) 1} :
    (C u.val.1 * X - C u.val.2 : ℝ[X]) ≠ 0 := by
  intro h
  have h1 := congrArg (fun q : ℝ[X] ↦ q.coeff 1) h
  have h0 := congrArg (fun q : ℝ[X] ↦ q.coeff 0) h
  simp only [coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ, sub_zero,
    coeff_zero, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub, neg_eq_zero] at h1 h0
  have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hzero : u.val = (0 : ℝ × ℝ) := Prod.ext h1 h0
  rw [hzero, norm_zero] at hu; norm_num at hu

private lemma natDegree_linear_le_one (a b : ℝ) : (C a * X - C b : ℝ[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))

private lemma roots_C_mul_finset_prod {ι : Type*} (s : Finset ι) {c : ℝ} (hc : c ≠ 0)
    (L : ι → ℝ[X]) (hL : ∀ i ∈ s, L i ≠ 0) :
    (C c * ∏ i ∈ s, L i).roots = ∑ i ∈ s, (L i).roots := by
  classical
  rw [roots_C_mul _ hc]
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    have ha0 : L a ≠ 0 := hL a (Finset.mem_insert_self a t)
    have ht0 : ∏ i ∈ t, L i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, roots_mul (mul_ne_zero ha0 ht0), Finset.sum_insert ha,
      ih fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)]

private lemma card_filter_sum_multiset {ι : Type*} (s : Finset ι) (μ : ι → Multiset ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    ((∑ i ∈ s, μ i).filter P).card = ∑ i ∈ s, ((μ i).filter P).card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, Multiset.card_add, ih]

private lemma count_sum_multiset {ι : Type*} (s : Finset ι) (μ : ι → Multiset ℝ) (a : ℝ) :
    (∑ i ∈ s, μ i).count a = ∑ i ∈ s, (μ i).count a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.count_add, ih]

private lemma roots_linear_eq_zero (β : ℝ) : (C (0 : ℝ) * X - C β : ℝ[X]).roots = 0 := by
  simp only [C_0, zero_mul, zero_sub, roots_neg, roots_C]

private lemma roots_linear_eq_singleton {α β : ℝ} (hα : α ≠ 0) :
    (C α * X - C β : ℝ[X]).roots = {β / α} := by
  have heq : (C α * X - C β : ℝ[X]) = C α * (X - C (β / α)) := by
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα]
  rw [heq, roots_C_mul _ hα, roots_X_sub_C]

private lemma card_fin_filter_lt {L k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter fun j : Fin L ↦ j.val < k).card = k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, show (Finset.univ.filter
      fun j : Fin L ↦ j.val < k).image Fin.val = Finset.range k by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩, Finset.card_range]

private lemma card_filter_roots_eq_finset_card (f : ℝ[X]) (p : ℝ → Prop) [DecidablePred p] :
    (f.roots.filter p).card = (Finset.univ.filter fun j : Fin f.sortedRootsDesc.length ↦
      p f.sortedRootsDesc[j.val]).card := by
  set S : Finset (Fin f.sortedRootsDesc.length) :=
    Finset.univ.filter fun j ↦ p f.sortedRootsDesc[j.val]
  rw [show (f.roots.filter p).card = (f.sortedRootsDesc.filter fun x ↦ decide (p x)).length by
      rw [← coe_sortedRootsDesc f, Multiset.filter_coe, Multiset.coe_card]]
  have hmap : f.sortedRootsDesc = (List.finRange f.sortedRootsDesc.length).map
      fun j ↦ f.sortedRootsDesc[j.val] := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← Finset.length_toList S]
  exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (Finset.nodup_toList S)).mpr fun j ↦ by simp [S]).length_eq

private lemma locally_constant_Icc_eq {f : ℝ → ℕ} {u v : ℝ} (huv : u ≤ v)
    (hloc : ∀ t ∈ Set.Icc u v, ∃ δ > 0, ∀ s ∈ Set.Icc u v, |s - t| < δ → f s = f t) :
    f u = f v := by
  set S : Set ℝ := {x ∈ Set.Icc u v | f x = f u}
  have hu : u ∈ S := ⟨⟨le_rfl, huv⟩, rfl⟩
  have hbdd : BddAbove S := ⟨v, fun _ hx ↦ hx.1.2⟩
  set w : ℝ := sSup S
  have hw_ge : u ≤ w := le_csSup hbdd hu
  have hw_le : w ≤ v := csSup_le ⟨u, hu⟩ fun _ hx ↦ hx.1.2
  obtain ⟨δ, hδ, hnear⟩ := hloc w ⟨hw_ge, hw_le⟩
  have hfw : f w = f u := by
    obtain ⟨x, hx, hxw⟩ := exists_lt_of_lt_csSup ⟨u, hu⟩ (show w - δ < w by linarith)
    have hxw_le : x ≤ w := le_csSup hbdd hx
    exact (hnear x hx.1 (abs_lt.mpr ⟨by linarith, by linarith⟩)).symm.trans hx.2
  have hwv : w = v := by
    by_contra hne
    have hlt : w < v := lt_of_le_of_ne hw_le hne
    set y : ℝ := min v (w + δ / 2)
    have hy_mem : y ∈ Set.Icc u v := ⟨hw_ge.trans (le_min hlt.le (by linarith)), min_le_left _ _⟩
    have hwy : w < y := lt_min hlt (by linarith)
    have hdist : |y - w| < δ := abs_lt.mpr ⟨by linarith, by linarith [min_le_right v (w + δ / 2)]⟩
    linarith [le_csSup hbdd ⟨hy_mem, (hnear y hy_mem hdist).trans hfw⟩]
  rw [← hwv, hfw]

end ShiftReverseSphere

/-! ### Root-crossing bound for compatible pairs -/

section RootCrossingBound

private lemma exists_avoiding_point_Ioo {u v : ℝ} (huv : u < v) (S : Finset ℝ) :
    ∃ a : ℝ, u < a ∧ a < v ∧ a ∉ S := by
  obtain ⟨a, ⟨hua, hav⟩, haS⟩ := ((Set.Ioo_infinite huv).sdiff S.finite_toSet).nonempty
  exact ⟨a, hua, hav, haS⟩

private lemma eval_derivative_eq_zero_of_two_le_rootMultiplicity {p : ℝ[X]} {a : ℝ}
    (hm : 2 ≤ p.rootMultiplicity a) : p.derivative.eval a = 0 := by
  obtain ⟨s, rfl⟩ := (pow_dvd_pow (X - C a) hm).trans (pow_rootMultiplicity_dvd p a)
  simp [derivative_mul, derivative_pow, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

private lemma pencil_rootMultiplicity_le_one {p q : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted)
    (hcomp : IsCompatiblePair p q) {a : ℝ}
    (hap : p.eval a ≠ 0) (haq : q.eval a ≠ 0) (hapq : p.eval a ≠ q.eval a)
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hzero : (C (1 - t₀) * q + C t₀ * p).eval a = 0) :
    (C (1 - t₀) * q + C t₀ * p).rootMultiplicity a ≤ 1 := by
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
    subst h; simp only [sub_zero, C_1, one_mul, C_0, zero_mul, add_zero] at hzero; exact haq hzero
  have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by
    subst h; simp only [sub_self, C_0, zero_mul, C_1, one_mul, zero_add] at hzero; exact hap hzero
  by_contra hm_gt; push Not at hm_gt
  have hderiv0 : (C (1 - t₀) * q + C t₀ * p).derivative.eval a = 0 :=
    eval_derivative_eq_zero_of_two_le_rootMultiplicity hm_gt
  set p₁ : ℝ[X] := p.comp (X + C a)
  set q₁ : ℝ[X] := q.comp (X + C a)
  set Q : ℝ → ℝ[X] := fun t ↦ C (1 - t) * q₁ + C t * p₁
  have hp₁_lc : 0 < p₁.leadingCoeff := by
    rw [leadingCoeff_comp_X_add_C]; exact hp.leadingCoeff_pos
  have hq₁_lc : 0 < q₁.leadingCoeff := by
    rw [leadingCoeff_comp_X_add_C]; exact hq.leadingCoeff_pos
  have hQ_comp : ∀ t : ℝ, Q t = (C (1 - t) * q + C t * p).comp (X + C a) := fun t ↦ by
    simp only [Q, p₁, q₁, add_comp, mul_comp, C_comp]
  have hQ_splits : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Q t).Splits := fun t ht ↦ by
    rw [hQ_comp t]
    exact splits_comp_X_add_C
      (hcomp.symm.2.2 (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by linarith)).2 a
  set D : ℕ := max q₁.natDegree p₁.natDegree
  have hQ_deg : ∀ t : ℝ, 0 < t → t < 1 →
      (Q t).natDegree = D ∧ (Q t).leadingCoeff =
        (1 - t) * q₁.coeff D + t * p₁.coeff D ∧ 0 < (Q t).leadingCoeff := fun t ht0 ht1 ↦ by
    have hle : (Q t).natDegree ≤ D := (natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (le_max_left _ _))
        ((natDegree_C_mul_le _ _).trans (le_max_right _ _)))
    have hcoeff_pos : 0 < (Q t).coeff D := by
      simp only [Q, coeff_add, coeff_C_mul]
      rcases le_total q₁.natDegree p₁.natDegree with hqp | hpq
      · have hD : D = p₁.natDegree := max_eq_right hqp
        have hpD : 0 < p₁.coeff D := by rw [hD, ← leadingCoeff]; exact hp₁_lc
        have hqD : 0 ≤ q₁.coeff D := by
          rcases eq_or_lt_of_le hqp with heq | hlt
          · rw [hD, ← heq, ← leadingCoeff]; exact hq₁_lc.le
          · rw [coeff_eq_zero_of_natDegree_lt (hD ▸ hlt)]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hqD) (mul_pos ht0 hpD)
      · have hD : D = q₁.natDegree := max_eq_left hpq
        have hqD : 0 < q₁.coeff D := by rw [hD, ← leadingCoeff]; exact hq₁_lc
        have hpD : 0 ≤ p₁.coeff D := by
          rcases eq_or_lt_of_le hpq with heq | hlt
          · rw [hD, ← heq, ← leadingCoeff]; exact hp₁_lc.le
          · rw [coeff_eq_zero_of_natDegree_lt (hD ▸ hlt)]
        exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hqD) (mul_nonneg ht0.le hpD)
    have hdeq : (Q t).natDegree = D := le_antisymm hle (le_natDegree_of_ne_zero hcoeff_pos.ne')
    refine ⟨hdeq, ?_, by rwa [leadingCoeff, hdeq]⟩
    rw [leadingCoeff, hdeq, coeff_add, coeff_C_mul, coeff_C_mul]
  have hQ0_ne : Q t₀ ≠ 0 := leadingCoeff_ne_zero.mp (hQ_deg t₀ ht₀_pos ht₀_lt).2.2.ne'
  have h0a : (X + C a : ℝ[X]).eval 0 = a := by simp
  have hQ0_c0 : (Q t₀).coeff 0 = 0 := by
    rw [hQ_comp t₀, coeff_zero_eq_eval_zero, eval_comp, h0a]; exact hzero
  have hQ0_c1 : (Q t₀).coeff 1 = 0 := by
    have h1 : (Q t₀).coeff 1 = (Q t₀).derivative.eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative, zero_add]; norm_num
    rw [h1, hQ_comp t₀, derivative_comp_X_add_C, eval_comp, h0a]; exact hderiv0
  set m : ℕ := (Q t₀).natTrailingDegree
  have hm_ge2 : 2 ≤ m := by
    by_contra hm_lt; push Not at hm_lt
    have hcm : (Q t₀).coeff m ≠ 0 := trailingCoeff_ne_zero.mpr hQ0_ne
    rcases (by omega : m = 0 ∨ m = 1) with hm0 | hm1
    · rw [hm0] at hcm; exact hcm hQ0_c0
    · rw [hm1] at hcm; exact hcm hQ0_c1
  have hm_leD : m ≤ D := by
    rw [← (hQ_deg t₀ ht₀_pos ht₀_lt).1]; exact natTrailingDegree_le_natDegree (Q t₀)
  have hD_ge2 : 2 ≤ D := hm_ge2.trans hm_leD
  have hQ0_cm : (Q t₀).coeff m ≠ 0 := trailingCoeff_ne_zero.mpr hQ0_ne
  set α : ℕ → ℝ := fun j ↦ p₁.coeff j - q₁.coeff j
  have hα0_ne : α 0 ≠ 0 := by
    have hp0 : p₁.coeff 0 = p.eval a := by rw [coeff_zero_eq_eval_zero]; simp [p₁, eval_comp, h0a]
    have hq0 : q₁.coeff 0 = q.eval a := by rw [coeff_zero_eq_eval_zero]; simp [q₁, eval_comp, h0a]
    simpa [α, hp0, hq0, sub_ne_zero] using hapq
  have hQt_coeff : ∀ (t : ℝ) (j : ℕ), (Q t).coeff j = (Q t₀).coeff j + (t - t₀) * α j := by
    intro t j; simp only [Q, α, coeff_add, coeff_C_mul]; ring
  have hQt_lt_m : ∀ (t : ℝ) {j : ℕ}, j < m → (Q t).coeff j = (t - t₀) * α j := fun t j hj ↦ by
    rw [hQt_coeff t j, coeff_eq_zero_of_lt_natTrailingDegree hj, zero_add]
  have hrev_props : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < t → t < 1 → t ≠ t₀ →
      (Q t).reverse.Splits ∧ (Q t).reverse.natDegree = D ∧
        (Q t).reverse.leadingCoeff = (t - t₀) * α 0 ∧ (t - t₀) * α 0 ≠ 0 ∧
        (Q t).reverse.coeff (D - 1) = (t - t₀) * α 1 ∧
        (Q t).reverse.coeff (D - 2) = (Q t).coeff 2 ∧
        (Q t).reverse.coeff (D - m) = (Q t).coeff m := by
    intro t ht ht0 ht1 hne
    have hdeg_eq := (hQ_deg t ht0 ht1).1
    have hne0 : (t - t₀) * α 0 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) hα0_ne
    have hc0 : (Q t).coeff 0 ≠ 0 := by rwa [hQt_lt_m t (by omega)]
    refine ⟨reverse_splits_of_coeff_zero_ne_zero (hQ_splits t ht) hc0,
      by rw [reverse_natDegree_of_coeff_zero_ne_zero hc0, hdeg_eq],
      by rw [reverse_leadingCoeff_of_coeff_zero_ne_zero hc0, hQt_lt_m t (by omega)],
      hne0, ?_, ?_, ?_⟩
    · rw [coeff_reverse, hdeg_eq, revAt_le (by omega : D - 1 ≤ D),
        show D - (D - 1) = 1 by omega, hQt_lt_m t (by omega)]
    · rw [coeff_reverse, hdeg_eq, revAt_le (by omega : D - 2 ≤ D), show D - (D - 2) = 2 by omega]
    · rw [coeff_reverse, hdeg_eq, revAt_le (Nat.sub_le D m), Nat.sub_sub_self hm_leD]
  rcases eq_or_lt_of_le hm_ge2 with hm2_eq | hm3
  · have hQ0_c2 : (Q t₀).coeff 2 ≠ 0 := hm2_eq ▸ hQ0_cm
    set c : ℝ := (Q t₀).coeff 2 / α 0
    have hc_ne : c ≠ 0 := div_ne_zero hQ0_c2 hα0_ne
    set C₁ : ℝ := (α 1 / α 0) ^ 2 - 2 * (α 2 / α 0)
    set ε : ℝ := min (t₀ / 2) (min ((1 - t₀) / 2) (|c| / (|C₁| + 1)))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith)
      (div_pos (abs_pos.mpr hc_ne) (by linarith [abs_nonneg C₁])))
    set t : ℝ := if 0 < c then t₀ + ε else t₀ - ε
    have hε_a : ε ≤ t₀ / 2 := min_le_left _ _
    have hε_b : ε ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [t]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    have ht0 : 0 < t := by dsimp [t]; split_ifs <;> linarith
    have ht1 : t < 1 := by dsimp [t]; split_ifs <;> linarith
    have ht_ne : t ≠ t₀ := by dsimp [t]; split_ifs <;> linarith
    obtain ⟨hr_sp, hr_deg, hr_lc, hlc_ne, hr_c1, hr_c2, _⟩ := hrev_props t ht_mem ht0 ht1 ht_ne
    have hv := vieta_e1_sq_sub_two_e2_nonneg hr_sp (by omega) (by rw [hr_lc]; exact hlc_ne)
    rw [hr_deg, hr_lc, hr_c1, hr_c2, hQt_coeff t 2] at hv
    have he1_eq : (t - t₀) * α 1 / ((t - t₀) * α 0) = α 1 / α 0 :=
      mul_div_mul_left _ _ (sub_ne_zero.mpr ht_ne)
    have he2_eq : ((Q t₀).coeff 2 + (t - t₀) * α 2) / ((t - t₀) * α 0) =
        c / (t - t₀) + α 2 / α 0 := by
      simp only [c]; field_simp [sub_ne_zero.mpr ht_ne, hα0_ne]
    rw [he1_eq, he2_eq] at hv
    have hdiv_pos : c / (t - t₀) = |c| / ε := by
      dsimp [t]; split_ifs with hc_pos
      · rw [add_sub_cancel_left, abs_of_pos hc_pos]
      · have hc_neg : c < 0 := lt_of_le_of_ne (le_of_not_gt hc_pos) hc_ne
        rw [sub_sub_cancel_left, abs_of_neg hc_neg, div_neg, neg_div]
    have hbig : |C₁| + 1 ≤ |c| / ε := by
      have hε_le : ε ≤ |c| / (|C₁| + 1) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by linarith [abs_nonneg C₁] : (0 : ℝ) < |C₁| + 1)] at hε_le
      rw [le_div_iff₀ hε_pos]; linarith
    rw [hdiv_pos] at hv
    have hv_C1 : 0 ≤ C₁ - 2 * (|c| / ε) := by
      change 0 ≤ ((α 1 / α 0) ^ 2 - 2 * (α 2 / α 0)) - 2 * (|c| / ε); linarith
    linarith [le_abs_self C₁, abs_nonneg C₁]
  · have hQ0_c2 : (Q t₀).coeff 2 = 0 := coeff_eq_zero_of_lt_natTrailingDegree hm3
    set C₀ : ℝ := (α 1 / α 0) ^ 2 - 2 * (α 2 / α 0)
    set B_rev : ℝ := |C₀| + 1
    have hB_rev_pos : 0 ≤ B_rev := by linarith [abs_nonneg C₀]
    set denom : ℝ := 2 * (|α m| + |α 0| * (D.choose m : ℝ) * B_rev ^ m + 1)
    have hdenom_pos : 0 < denom := by positivity
    set ε : ℝ := min (t₀ / 2) (min ((1 - t₀) / 2) (|(Q t₀).coeff m| / denom))
    have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith)
      (div_pos (abs_pos.mpr hQ0_cm) hdenom_pos))
    set t : ℝ := t₀ + ε
    have hε_half : ε ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have ht_ne : t ≠ t₀ := by linarith
    obtain ⟨hr_sp, hr_deg, hr_lc, hlc_ne, hr_c1, hr_c2, hr_cm⟩ :=
      hrev_props t ht_mem ht0 ht1 ht_ne
    have hroots_card : (Q t).reverse.roots.card = D := by
      rw [← hr_sp.natDegree_eq_card_roots, hr_deg]
    have hroots_bound : ∀ r ∈ (Q t).reverse.roots, |r| ≤ B_rev := fun r hr ↦ by
      have hsq := root_sq_le_of_splits hr_sp (by omega) (by rw [hr_lc]; exact hlc_ne) hr
      rw [hr_deg, hr_lc, hr_c1, hr_c2, hQt_lt_m t hm3] at hsq
      have he1_eq : (t - t₀) * α 1 / ((t - t₀) * α 0) = α 1 / α 0 :=
        mul_div_mul_left _ _ (sub_ne_zero.mpr ht_ne)
      have he2_eq : (t - t₀) * α 2 / ((t - t₀) * α 0) = α 2 / α 0 :=
        mul_div_mul_left _ _ (sub_ne_zero.mpr ht_ne)
      rw [he1_eq, he2_eq] at hsq
      exact abs_le_abs_add_one_of_sq_le hsq
    have hv_m := coeff_eq_esymm_roots_of_splits hr_sp (k := D - m) (by omega)
    rw [hr_deg, hr_lc, hr_cm, Nat.sub_sub_self hm_leD] at hv_m
    have hbound1 : |(Q t).coeff m| ≤ ε * (|α 0| * (D.choose m : ℝ) * B_rev ^ m) := by
      rw [hv_m, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one, abs_mul,
        show t - t₀ = ε by ring, abs_of_pos hε_pos]
      have hes := abs_esymm_le_of_forall_abs_le hB_rev_pos hroots_bound m
      rw [hroots_card] at hes
      calc ε * |α 0| * |(Q t).reverse.roots.esymm m|
          ≤ ε * |α 0| * ((D.choose m : ℝ) * B_rev ^ m) :=
            mul_le_mul_of_nonneg_left hes (mul_nonneg hε_pos.le (abs_nonneg (α 0)))
        _ = ε * (|α 0| * (D.choose m : ℝ) * B_rev ^ m) := by ring
    have hbound2 : |(Q t₀).coeff m| - ε * |α m| ≤ |(Q t).coeff m| := by
      have h1 : (Q t₀).coeff m = (Q t).coeff m - ε * α m := by
        rw [hQt_coeff t m, show t - t₀ = ε by ring]; ring
      have h4 : |(Q t).coeff m - ε * α m| ≤ |(Q t).coeff m| + |ε * α m| := by
        simpa [sub_eq_add_neg] using abs_add_le ((Q t).coeff m) (-(ε * α m))
      rw [← h1, abs_mul, abs_of_pos hε_pos] at h4; linarith
    have hε_le : ε ≤ |(Q t₀).coeff m| / denom := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : ε * (|α m| + |α 0| * (D.choose m : ℝ) * B_rev ^ m + 1) ≤
        |(Q t₀).coeff m| / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hε_le
        (by positivity : 0 ≤ |α m| + |α 0| * (D.choose m : ℝ) * B_rev ^ m + 1)
      have heq : |(Q t₀).coeff m| / denom *
          (|α m| + |α 0| * (D.choose m : ℝ) * B_rev ^ m + 1) = |(Q t₀).coeff m| / 2 := by
        simp only [denom]; field_simp
      linarith
    linarith [abs_pos.mpr hQ0_cm]

private lemma pencil_root_count_local_bounds {p q : ℝ[X]} (a B : ℝ) (D : ℕ)
    (hP_sp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * q + C t * p).Splits)
    (hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, C (1 - t) * q + C t * p ≠ 0)
    (hP_deg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (C (1 - t) * q + C t * p).natDegree ≤ D)
    (hP_lt_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (C (1 - t) * q + C t * p).roots, r < B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ →
      ((C (1 - t₀) * q + C t₀ * p).roots.filter fun r ↦ a < r).card ≤
        ((C (1 - t) * q + C t * p).roots.filter fun r ↦ a < r).card ∧
      ((C (1 - t) * q + C t * p).roots.filter fun r ↦ a < r).card ≤
        ((C (1 - t₀) * q + C t₀ * p).roots.filter fun r ↦ a < r).card +
          (C (1 - t₀) * q + C t₀ * p).rootMultiplicity a := by
  classical
  let P : ℝ → ℝ[X] := fun t ↦ C (1 - t) * q + C t * p
  let N : ℝ → ℕ := fun t ↦ ((P t).roots.filter fun r ↦ a < r).card
  set m₀ : ℕ := (P t₀).rootMultiplicity a
  by_contra hnot; push Not at hnot
  have hstep : ∀ n : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      |t - t₀| < ((n + 1 : ℕ) : ℝ)⁻¹ ∧ ¬ (N t₀ ≤ N t ∧ N t ≤ N t₀ + m₀) := fun n ↦ by
    obtain ⟨t, ht1, ht2, ht3⟩ := hnot ((n + 1 : ℕ) : ℝ)⁻¹
      (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    refine ⟨t, ht1, ht2, fun ⟨h1, h2⟩ ↦ ?_⟩
    dsimp [N] at h1 h2; exact (lt_self_iff_false _).mp (lt_of_le_of_lt h2 (ht3 h1))
  choose t_ ht_mem ht_dist ht_not using hstep
  have ht_tend : Tendsto t_ atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun n hn ↦ (ht_dist n).trans ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hle : (K : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : K + 1 ≤ n + 1)
    have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((K : ℝ) + 1)⁻¹ := by
      push_cast; exact inv_anti₀ hK_pos hle
    exact hinv.trans_lt (by simpa [one_div] using hK)
  choose c v hv using fun n ↦
    exists_unit_sphere_factorization (hP_sp (t_ n) (ht_mem n)) (hP_deg (t_ n) (ht_mem n))
  obtain ⟨w, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_univ (X := Fin D → Metric.sphere (0 : ℝ × ℝ) 1)).isSeqCompact
      (fun n ↦ Set.mem_univ (v n))
  let Q : (Fin D → Metric.sphere (0 : ℝ × ℝ) 1) → ℝ[X] :=
    fun u ↦ ∏ i : Fin D, (C (u i).val.1 * X - C (u i).val.2)
  have hQ_cont : ∀ k, Continuous fun u ↦ (Q u).coeff k := by
    refine continuous_coeff_finset_prod Finset.univ
      (fun i (u : Fin D → Metric.sphere (0 : ℝ × ℝ) 1) ↦ C (u i).val.1 * X - C (u i).val.2)
      fun i _ k ↦ ?_
    have hfst : Continuous fun u : Fin D → Metric.sphere (0 : ℝ × ℝ) 1 ↦ (u i).val.1 :=
      continuous_fst.comp (continuous_subtypeVal.comp (continuous_apply i))
    have hsnd : Continuous fun u : Fin D → Metric.sphere (0 : ℝ × ℝ) 1 ↦ (u i).val.2 :=
      continuous_snd.comp (continuous_subtypeVal.comp (continuous_apply i))
    rcases k with _ | _ | k
    · simpa [coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C_zero] using hsnd.neg
    · simpa [coeff_sub, coeff_C_mul, coeff_X_one, coeff_C_succ] using hfst
    · have hzero : (fun u : Fin D → Metric.sphere (0 : ℝ × ℝ) 1 ↦
          (C (u i).val.1 * X - C (u i).val.2 : ℝ[X]).coeff (k + 2)) = fun _ ↦ 0 := by
        ext u; simp [coeff_C_succ]
      rw [hzero]; exact continuous_const
  have hQ_lim : ∀ k, Tendsto (fun n ↦ (Q (v (φ n))).coeff k) atTop (𝓝 ((Q w).coeff k)) :=
    fun k ↦ (hQ_cont k).continuousAt.tendsto.comp hφ_tendsto
  have hQ0_ne : Q w ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ linear_ne_zero_of_mem_sphere
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, (Q w).coeff k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hQ0_ne (by ext k; simpa using hall k)
  have hP_sub : ∀ k, Tendsto (fun n ↦ (P (t_ (φ n))).coeff k) atTop (𝓝 ((P t₀).coeff k)) := by
    intro k
    have hc : Continuous fun t : ℝ ↦ (P t).coeff k := by
      simp only [P, coeff_add, coeff_C_mul]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    exact hc.continuousAt.tendsto.comp (ht_tend.comp hφ_mono.tendsto_atTop)
  have hc_lim : Tendsto (fun n ↦ c (φ n)) atTop (𝓝 ((P t₀).coeff k₀ / (Q w).coeff k₀)) := by
    refine ((hP_sub k₀).div (hQ_lim k₀) hk₀).congr' ?_
    filter_upwards [(hQ_lim k₀).eventually_ne hk₀] with n hn
    dsimp only [Pi.div_apply]
    have hvn : P (t_ (φ n)) = C (c (φ n)) * Q (v (φ n)) := hv (φ n)
    rw [hvn, coeff_C_mul]; exact mul_div_cancel_right₀ (c (φ n)) hn
  set c₀ : ℝ := (P t₀).coeff k₀ / (Q w).coeff k₀
  have hPt₀_eq : P t₀ = C c₀ * Q w := by
    ext k
    by_cases hk : k ≤ D
    · have hmul : Tendsto (fun n ↦ (P (t_ (φ n))).coeff k) atTop (𝓝 (c₀ * (Q w).coeff k)) := by
        refine (hc_lim.mul (hQ_lim k)).congr fun n ↦ ?_
        have hvn : P (t_ (φ n)) = C (c (φ n)) * Q (v (φ n)) := hv (φ n)
        simp [hvn, coeff_C_mul]
      simpa only [coeff_C_mul] using tendsto_nhds_unique (hP_sub k) hmul
    · have hlt : D < k := not_le.mp hk
      have hdegQ : (C c₀ * Q w).natDegree ≤ D :=
        (natDegree_C_mul_le c₀ (Q w)).trans <| (natDegree_prod_le Finset.univ _).trans <| by
          calc ∑ i : Fin D, (C (w i).val.1 * X - C (w i).val.2 : ℝ[X]).natDegree
              ≤ ∑ _i : Fin D, 1 := Finset.sum_le_sum fun i _ ↦ natDegree_linear_le_one _ _
            _ = D := by simp
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg t₀ ht₀) hlt),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegQ hlt)]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hP_ne t₀ ht₀ (by
    have h : P t₀ = C c₀ * Q w := hPt₀_eq
    dsimp only [P] at h; rw [h, h0, C_0, zero_mul])
  have hc_ne : ∀ n, c (φ n) ≠ 0 := fun n h0 ↦ hP_ne (t_ (φ n)) (ht_mem (φ n)) (by
    have h := hv (φ n); rw [h, h0, C_0, zero_mul])
  let L₀ : Fin D → ℝ[X] := fun i ↦ C (w i).val.1 * X - C (w i).val.2
  let Lₙ : ℕ → Fin D → ℝ[X] := fun n i ↦ C (v (φ n) i).val.1 * X - C (v (φ n) i).val.2
  have hroots_t₀ : (P t₀).roots = ∑ i : Fin D, (L₀ i).roots := by
    rw [hPt₀_eq]
    exact roots_C_mul_finset_prod Finset.univ hc₀_ne L₀ fun i _ ↦ linear_ne_zero_of_mem_sphere
  have hroots_n : ∀ n, (P (t_ (φ n))).roots = ∑ i : Fin D, (Lₙ n i).roots := fun n ↦ by
    have hvn : P (t_ (φ n)) = C (c (φ n)) * Q (v (φ n)) := hv (φ n)
    rw [hvn]
    exact roots_C_mul_finset_prod Finset.univ (hc_ne n) (Lₙ n)
      fun i _ ↦ linear_ne_zero_of_mem_sphere
  have hN_t₀ : N t₀ = ∑ i : Fin D, ((L₀ i).roots.filter fun r ↦ a < r).card := by
    dsimp [N]; rw [hroots_t₀, card_filter_sum_multiset]
  have hm₀_eq : m₀ = ∑ i : Fin D, (L₀ i).roots.count a := by
    rw [show m₀ = (P t₀).roots.count a from (count_roots (P t₀)).symm, hroots_t₀,
      count_sum_multiset]
  have hN_n : ∀ n, N (t_ (φ n)) = ∑ i : Fin D, ((Lₙ n i).roots.filter fun r ↦ a < r).card :=
    fun n ↦ by dsimp [N]; rw [hroots_n n, card_filter_sum_multiset]
  have hfilt0 : ∀ x : ℝ, ¬ a < x → (({x} : Multiset ℝ).filter fun r ↦ a < r).card = 0 :=
    fun x hx ↦ by rw [Multiset.filter_singleton]; split_ifs; simp_all
  have hfilt1 : ∀ x : ℝ, a < x → (({x} : Multiset ℝ).filter fun r ↦ a < r).card = 1 :=
    fun x hx ↦ by rw [Multiset.filter_singleton]; split_ifs; simp_all
  have hev_i : ∀ i : Fin D, ∀ᶠ n in atTop,
      ((L₀ i).roots.filter fun r ↦ a < r).card ≤ ((Lₙ n i).roots.filter fun r ↦ a < r).card ∧
      ((Lₙ n i).roots.filter fun r ↦ a < r).card ≤
        ((L₀ i).roots.filter fun r ↦ a < r).card + (L₀ i).roots.count a := by
    intro i
    have hvi : Tendsto (fun n ↦ v (φ n) i) atTop (𝓝 (w i)) :=
      (tendsto_pi_nhds.mp hφ_tendsto) i
    have hα_lim : Tendsto (fun n ↦ (v (φ n) i).val.1) atTop (𝓝 (w i).val.1) :=
      (continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hvi
    have hβ_lim : Tendsto (fun n ↦ (v (φ n) i).val.2) atTop (𝓝 (w i).val.2) :=
      (continuous_snd.comp continuous_subtypeVal).continuousAt.tendsto.comp hvi
    by_cases hα0 : (w i).val.1 = 0
    · have hw_norm : ‖(w i).val‖ = 1 := mem_sphere_zero_iff_norm.mp (w i).property
      have hβ0_abs : |(w i).val.2| = 1 := by
        rw [Prod.norm_def, hα0, norm_zero, max_eq_right (norm_nonneg _),
          Real.norm_eq_abs] at hw_norm
        exact hw_norm
      have hL0_roots : (L₀ i).roots = 0 := by simp [L₀, hα0]
      set M : ℝ := |a| + |B| + 1
      have hM_pos : 0 < M := by positivity
      have hβ_big : ∀ᶠ n in atTop, 1 / 2 < |(v (φ n) i).val.2| :=
        (continuous_abs.continuousAt.tendsto.comp hβ_lim).eventually
          (Ioi_mem_nhds (by linarith [hβ0_abs]))
      have hα_small : ∀ᶠ n in atTop, |(v (φ n) i).val.1| < 1 / (2 * M) := by
        have hlim := continuous_abs.continuousAt.tendsto.comp hα_lim
        rw [hα0, abs_zero] at hlim; exact hlim.eventually (Iio_mem_nhds (by positivity))
      filter_upwards [hβ_big, hα_small] with n hβn hαn
      have hcnt_n : ((Lₙ n i).roots.filter fun r ↦ a < r).card = 0 := by
        by_cases hαn0 : (v (φ n) i).val.1 = 0
        · simp [Lₙ, hαn0]
        · set r : ℝ := (v (φ n) i).val.2 / (v (φ n) i).val.1
          have hr_eq : (Lₙ n i).roots = {r} := roots_linear_eq_singleton hαn0
          have hr_mem : r ∈ (P (t_ (φ n))).roots := by
            rw [hroots_n n]
            refine Multiset.mem_of_le (Finset.single_le_sum
              (f := fun j ↦ (Lₙ n j).roots) (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ i)) ?_
            rw [hr_eq]; exact Multiset.mem_singleton_self r
          have hr_lt_B : r < B := hP_lt_B (t_ (φ n)) (ht_mem (φ n)) r hr_mem
          have hr_abs : M < |r| := by
            rw [show |r| = |(v (φ n) i).val.2| / |(v (φ n) i).val.1| from abs_div _ _,
              lt_div_iff₀ (abs_pos.mpr hαn0)]
            have h1 : M * |(v (φ n) i).val.1| < M * (1 / (2 * M)) :=
              mul_lt_mul_of_pos_left hαn hM_pos
            have h2 : M * (1 / (2 * M)) = 1 / 2 := by field_simp [hM_pos.ne']
            linarith
          have hr_le_a : ¬ a < r := fun har ↦ by
            have hr_lt_B' : r < |B| := lt_of_lt_of_le hr_lt_B (le_abs_self B)
            rcases le_or_gt 0 r with hr0 | hr0
            · rw [abs_of_nonneg hr0] at hr_abs; linarith [abs_nonneg a]
            · rw [abs_of_neg hr0] at hr_abs; linarith [neg_le_abs a, abs_nonneg B]
          rw [hr_eq]; exact hfilt0 r hr_le_a
      simp [hL0_roots, hcnt_n]
    · set r₀ : ℝ := (w i).val.2 / (w i).val.1
      have hL0_roots : (L₀ i).roots = {r₀} := roots_linear_eq_singleton hα0
      have hα_ne : ∀ᶠ n in atTop, (v (φ n) i).val.1 ≠ 0 := hα_lim.eventually_ne hα0
      have hr_lim : Tendsto (fun n ↦ (v (φ n) i).val.2 / (v (φ n) i).val.1) atTop (𝓝 r₀) :=
        hβ_lim.div hα_lim hα0
      rcases lt_trichotomy r₀ a with hlt | rfl | hgt
      · filter_upwards [hα_ne, hr_lim.eventually (Iio_mem_nhds hlt)] with n hαn hrn
        rw [hL0_roots, roots_linear_eq_singleton hαn, hfilt0 r₀ (not_lt.mpr hlt.le),
          hfilt0 _ (not_lt.mpr hrn.le)]; simp
      · filter_upwards [hα_ne] with n hαn
        rw [hL0_roots, roots_linear_eq_singleton hαn, hfilt0 r₀ (lt_irrefl r₀),
          Multiset.count_singleton_self, zero_add]
        refine ⟨Nat.zero_le _, ?_⟩; rw [Multiset.filter_singleton]; split_ifs <;> simp
      · filter_upwards [hα_ne, hr_lim.eventually (Ioi_mem_nhds hgt)] with n hαn hrn
        rw [hL0_roots, roots_linear_eq_singleton hαn, hfilt1 r₀ hgt, hfilt1 _ hrn]
        exact ⟨le_rfl, Nat.le_add_right _ _⟩
  obtain ⟨n, hn⟩ := (Filter.eventually_all.mpr hev_i).exists
  have hlo : N t₀ ≤ N (t_ (φ n)) := by
    rw [hN_t₀, hN_n n]; exact Finset.sum_le_sum fun i _ ↦ (hn i).1
  have hhi : N (t_ (φ n)) ≤ N t₀ + m₀ := by
    rw [hN_n n, hN_t₀, hm₀_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hn i).2
  exact ht_not (φ n) ⟨hlo, hhi⟩

/-- Root-crossing bound for compatible positive-leading real-rooted polynomials:
`p.sortedRootsDesc[k] ≤ q.sortedRootsDesc[k - 1]` for all `1 ≤ k` in bounds. -/
theorem sortedRootsDesc_le_of_compatiblePair {p q : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted)
    (hcomp : IsCompatiblePair p q) {k : ℕ} (hk1 : 1 ≤ k)
    (hkp : k < p.sortedRootsDesc.length) (hkq : k - 1 < q.sortedRootsDesc.length) :
    p.sortedRootsDesc[k] ≤ q.sortedRootsDesc[k - 1] := by
  classical
  by_contra hnot; push Not at hnot
  have hpq_ne : p - q ≠ 0 := fun h0 ↦ by
    have heq : p = q := sub_eq_zero.mp h0
    subst heq
    linarith [sortedRootsDesc_antitone (by omega : k - 1 < p.sortedRootsDesc.length) hkp (by omega)]
  set S : Finset ℝ := p.roots.toFinset ∪ q.roots.toFinset ∪ (p - q).roots.toFinset
  obtain ⟨a, _, ha_lt, ha_notS⟩ := exists_avoiding_point_Ioo hnot S
  have hap : p.eval a ≠ 0 := fun h0 ↦ ha_notS (Finset.mem_union_left _
    (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((mem_roots hp.ne_zero).mpr h0))))
  have haq : q.eval a ≠ 0 := fun h0 ↦ ha_notS (Finset.mem_union_left _
    (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr h0))))
  have hapq : p.eval a ≠ q.eval a := fun h0 ↦ ha_notS (Finset.mem_union_right _
    (Multiset.mem_toFinset.mpr ((mem_roots hpq_ne).mpr
      (by simpa [eval_sub, sub_eq_zero] using h0))))
  set Rset : Finset ℝ := insert a (p.roots.toFinset ∪ q.roots.toFinset)
  set B : ℝ := Rset.sup' (Finset.insert_nonempty _ _) id + 1
  have hp_lt_B : ∀ r ∈ p.roots, r < B := fun r hr ↦ lt_of_le_of_lt (Finset.le_sup' id
    (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr hr)))) (by linarith)
  have hq_lt_B : ∀ r ∈ q.roots, r < B := fun r hr ↦ lt_of_le_of_lt (Finset.le_sup' id
    (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr hr)))) (by linarith)
  have hP_pos_ge_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, B ≤ x →
      0 < (C (1 - t) * q + C t * p).eval x := fun t ht x hx ↦ by
    have hp_x : 0 < p.eval x := by
      rw [hp.splits.eval_eq_prod_roots x]
      refine mul_pos hp.leadingCoeff_pos (Multiset.prod_pos fun y hy ↦ ?_)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; linarith [hp_lt_B r hr]
    have hq_x : 0 < q.eval x := by
      rw [hq.splits.eval_eq_prod_roots x]
      refine mul_pos hq.leadingCoeff_pos (Multiset.prod_pos fun y hy ↦ ?_)
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy; linarith [hq_lt_B r hr]
    simp only [eval_add, eval_mul, eval_C]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hq_x.le) (mul_pos ht0 hp_x)
  let P : ℝ → ℝ[X] := fun t ↦ C (1 - t) * q + C t * p
  let N : ℝ → ℕ := fun t ↦ ((P t).roots.filter fun r ↦ a < r).card
  set D : ℕ := max p.natDegree q.natDegree
  have hP_sp : ∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).Splits := fun t ht ↦
    (hcomp.symm.2.2 (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by linarith)).2
  have hP_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, P t ≠ 0 := fun t ht ↦
    (hcomp.symm.2.2 (1 - t) t (sub_nonneg.mpr ht.2) ht.1 (by linarith)).1
  have hP_deg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (P t).natDegree ≤ D := fun t _ ↦
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
      ((natDegree_C_mul_le _ _).trans (le_max_left _ _)))
  have hP_lt_B : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ (P t).roots, r < B := fun t ht r hr ↦ by
    by_contra hge; push Not at hge
    have hev : (P t).eval r = 0 := (mem_roots (hP_ne t ht)).mp hr
    linarith [hP_pos_ge_B t ht r hge]
  have hN0_le : N 0 ≤ k - 1 := by
    have hP0 : P 0 = q := by simp [P]
    rw [show N 0 = (q.roots.filter fun r ↦ a < r).card by dsimp [N]; rw [hP0],
      card_filter_roots_eq_finset_card]
    have hsub : (Finset.univ.filter fun j : Fin q.sortedRootsDesc.length ↦
        a < q.sortedRootsDesc[j.val]) ⊆
        Finset.univ.filter fun j : Fin q.sortedRootsDesc.length ↦ j.val < k - 1 := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hge; push Not at hge; linarith [sortedRootsDesc_antitone hkq j.isLt hge]
    exact (Finset.card_le_card hsub).trans (card_fin_filter_lt (by omega)).le
  have hN1_ge : k + 1 ≤ N 1 := by
    have hP1 : P 1 = p := by simp [P]
    rw [show N 1 = (p.roots.filter fun r ↦ a < r).card by dsimp [N]; rw [hP1],
      card_filter_roots_eq_finset_card]
    have hsub : (Finset.univ.filter fun j : Fin p.sortedRootsDesc.length ↦ j.val < k + 1) ⊆
        Finset.univ.filter fun j : Fin p.sortedRootsDesc.length ↦
          a < p.sortedRootsDesc[j.val] := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact lt_of_lt_of_le ha_lt (sortedRootsDesc_antitone j.isLt hkp (by omega))
    exact (card_fin_filter_lt (by omega)).ge.trans (Finset.card_le_card hsub)
  have hloc_of_ne : ∀ {u v : ℝ}, u ≤ v →
      (∀ t ∈ Set.Icc u v, t ∈ Set.Icc (0 : ℝ) 1 ∧ (P t).eval a ≠ 0) → N u = N v :=
    fun {u v} huv hcond ↦ locally_constant_Icc_eq huv fun t ht ↦ by
      obtain ⟨ht01, hne⟩ := hcond t ht
      obtain ⟨δ, hδ, hbd⟩ := pencil_root_count_local_bounds a B D hP_sp hP_ne hP_deg hP_lt_B ht01
      have hm0 : (P t).rootMultiplicity a = 0 := rootMultiplicity_eq_zero hne
      refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hbd s (hcond s hs).1 hst
      dsimp only [P] at hm0; dsimp only [N, P]; omega
  by_cases hcross : ∃ t₀ ∈ Set.Icc (0 : ℝ) 1, (P t₀).eval a = 0
  · obtain ⟨t₀, ht₀_mem, hzero⟩ := hcross
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1 fun h ↦ by
      subst h; simp only [P, sub_zero, C_1, one_mul, C_0, zero_mul, add_zero] at hzero
      exact haq hzero
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.2 fun h ↦ by
      subst h; simp only [P, sub_self, C_0, zero_mul, C_1, one_mul, zero_add] at hzero
      exact hap hzero
    have huniq : ∀ t : ℝ, t ≠ t₀ → (P t).eval a ≠ 0 := fun t hne hev ↦ by
      have hdiff : (P t).eval a - (P t₀).eval a = (t - t₀) * (p.eval a - q.eval a) := by
        simp only [P, eval_add, eval_mul, eval_C]; ring
      rw [hev, hzero, sub_self] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with h1 | h2
      · exact hne (sub_eq_zero.mp h1)
      · exact hapq (sub_eq_zero.mp h2)
    have hm_le : (P t₀).rootMultiplicity a ≤ 1 :=
      pencil_rootMultiplicity_le_one hp hq hcomp hap haq hapq ht₀_mem hzero
    obtain ⟨δ₀, hδ₀, hbd⟩ := pencil_root_count_local_bounds a B D hP_sp hP_ne hP_deg hP_lt_B ht₀_mem
    set δ₁ : ℝ := min δ₀ (min t₀ (1 - t₀))
    have hδ₁ : 0 < δ₁ := lt_min hδ₀ (lt_min ht₀_pos (by linarith))
    set t₁ : ℝ := t₀ - δ₁ / 2
    set t₂ : ℝ := t₀ + δ₁ / 2
    have hδ₁_le0 : δ₁ ≤ δ₀ := min_le_left _ _
    have hδ₁_le1 : δ₁ ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
    have hδ₁_le2 : δ₁ ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [t₁]; exact ⟨by linarith, by linarith⟩
    have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := by dsimp only [t₂]; exact ⟨by linarith, by linarith⟩
    have ht₁_dist : |t₁ - t₀| < δ₀ := by
      dsimp only [t₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ₁)]; linarith
    have ht₂_dist : |t₂ - t₀| < δ₀ := by
      dsimp only [t₂]; rw [add_sub_cancel_left, abs_of_pos (half_pos hδ₁)]; linarith
    obtain ⟨ht₁_lo, ht₁_hi⟩ := hbd t₁ ht₁_mem ht₁_dist
    obtain ⟨ht₂_lo, ht₂_hi⟩ := hbd t₂ ht₂_mem ht₂_dist
    have hN0_eq : N 0 = N t₁ := hloc_of_ne ht₁_mem.1 fun t ht ↦
      ⟨⟨ht.1, ht.2.trans ht₁_mem.2⟩, huniq t (by dsimp only [t₁] at ht; linarith [ht.2])⟩
    have hN1_eq : N t₂ = N 1 := hloc_of_ne ht₂_mem.2 fun t ht ↦
      ⟨⟨ht₂_mem.1.trans ht.1, ht.2⟩, huniq t (by dsimp only [t₂] at ht; linarith [ht.1])⟩
    dsimp only [P] at hm_le; dsimp only [N, P] at hN0_le hN1_ge hN0_eq hN1_eq; omega
  · push Not at hcross
    have hN01 : N 0 = N 1 := hloc_of_ne zero_le_one fun t ht ↦ ⟨ht, hcross t ht⟩
    dsimp only [N] at hN0_le hN1_ge hN01; omega

end RootCrossingBound

/-! ### Chudnovsky–Seymour compatibility criterion and witnesses -/

section MainTheorem

private lemma isPosLeadRealRooted_sum_of_brandenInterlaces {ι : Type*}
    (t : Finset ι) (p : ι → ℝ[X]) (h : ℝ[X]) (hh : h.IsPosLeadRealRooted)
    (hp : ∀ i ∈ t, (p i).IsPosLeadRealRooted)
    (hint : ∀ i ∈ t, (p i).BrandenInterlaces h)
    (c : ι → ℝ) (hc_nn : ∀ i ∈ t, 0 ≤ c i) (hc_pos : ∃ i ∈ t, 0 < c i) :
    (∑ i ∈ t, C (c i) * p i).IsPosLeadRealRooted ∧
      (∑ i ∈ t, C (c i) * p i).BrandenInterlaces h := by
  classical
  induction t using Finset.induction with
  | empty => simp at hc_pos
  | insert a s ha ih =>
    have hpa : (p a).IsPosLeadRealRooted := hp a (Finset.mem_insert_self a s)
    have hinta : (p a).BrandenInterlaces h := hint a (Finset.mem_insert_self a s)
    have hca : 0 ≤ c a := hc_nn a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    by_cases hs_pos : ∃ i ∈ s, 0 < c i
    · obtain ⟨hS_pos, hS_int⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hint i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hc_nn i (Finset.mem_insert_of_mem hi)) hs_pos
      set S : ℝ[X] := ∑ i ∈ s, C (c i) * p i
      have hlin_pos := isPosLeadRealRooted_linearCombination_of_brandenInterlaces_right
        hpa hS_pos hh hinta hS_int hca zero_le_one (by linarith)
      have hlin_int := BrandenInterlaces.linearCombination_left
        hpa hS_pos hh hinta hS_int hca zero_le_one
      rw [C_1, one_mul] at hlin_pos hlin_int; exact ⟨hlin_pos, hlin_int⟩
    · push Not at hs_pos
      have hs_zero : ∀ i ∈ s, c i = 0 := fun i hi ↦
        le_antisymm (hs_pos i hi) (hc_nn i (Finset.mem_insert_of_mem hi))
      have hsum_zero : (∑ i ∈ s, C (c i) * p i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hs_zero i hi]
      have hca_pos : 0 < c a := by
        obtain ⟨i, hi, hic⟩ := hc_pos
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hic
        · linarith [hs_pos i his]
      rw [hsum_zero, add_zero]
      exact ⟨isPosLeadRealRooted_C_mul hca_pos hpa, hinta.mul_C_left hca_pos⟩

private noncomputable def rootAt (f : ℝ[X]) (k : ℕ) : ℝ :=
  if _ : k < f.sortedRootsDesc.length then f.sortedRootsDesc[k] else 0

private lemma rootAt_eq {f : ℝ[X]} {k : ℕ} (hk : k < f.sortedRootsDesc.length) :
    rootAt f k = f.sortedRootsDesc[k] := by
  rw [rootAt]; split_ifs; rfl

/-- **Chudnovsky–Seymour compatibility criterion**: a finite family `(p i)_{i ∈ s}` of
positive-leading real-rooted polynomials is compatible if and only if there exists a
positive-leading real-rooted polynomial `h` that interlaces every `p i` (`i ∈ s`). -/
theorem chudnovskySeymour_iff {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, (p i).IsPosLeadRealRooted) :
    IsCompatibleFamily s p ↔
      ∃ h : ℝ[X], h.IsPosLeadRealRooted ∧ ∀ i ∈ s, (p i).HasInterlacingRoots h := by
  classical
  constructor
  · intro hfam
    set n : ℕ := s.sup fun i ↦ (p i).natDegree
    by_cases hn0 : n = 0
    · refine ⟨1, isPosLeadRealRooted_one, fun i hi ↦ ?_⟩
      have hpi := hp i hi
      have hdeg_le : (p i).natDegree ≤ 0 := hn0 ▸ Finset.le_sup (f := fun i ↦ (p i).natDegree) hi
      have hlen_p : (p i).sortedRootsDesc.length = 0 := by
        rw [length_sortedRootsDesc_of_splits hpi.splits]; omega
      have hlen_1 : (1 : ℝ[X]).sortedRootsDesc.length = 0 := by
        rw [← C_1, sortedRootsDesc_C, List.length_nil]
      exact ⟨Or.inl (by rw [hlen_p, hlen_1]), fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hs_ne : s.Nonempty := by
        by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
        subst hmt; simp [n] at hn0
      obtain ⟨i₀, hi₀, hi₀_deg⟩ := Finset.exists_mem_eq_sup s hs_ne fun i ↦ (p i).natDegree
      have hdeg_bound : ∀ j ∈ s, n ≤ (p j).natDegree + 1 := fun j hj ↦ by
        change s.sup (fun i ↦ (p i).natDegree) ≤ (p j).natDegree + 1
        rw [hi₀_deg]
        exact natDegree_le_succ_of_compatiblePair (hp i₀ hi₀) (hp j hj) (hfam.pair hi₀ hj)
      set s_pos : Finset ι := s.filter fun i ↦ 0 < (p i).natDegree
      have hs_pos : s_pos.Nonempty :=
        ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, by rw [← hi₀_deg]; exact hn_pos⟩⟩
      let r_h : Fin n → ℝ := fun k ↦
        if k.val = 0 then s_pos.sup' hs_pos fun i ↦ rootAt (p i) 0
        else s.inf' hs_ne fun j ↦ rootAt (p j) (k.val - 1)
      have hr_anti : ∀ (k₁ k₂ : ℕ) (hk₁ : k₁ < n) (hk₂ : k₂ < n), k₁ ≤ k₂ →
          r_h ⟨k₂, hk₂⟩ ≤ r_h ⟨k₁, hk₁⟩ := by
        have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
            r_h ⟨k + 1, hk⟩ ≤ r_h ⟨k, by omega⟩ := fun k hk ↦ by
          dsimp only [r_h]
          cases k with
          | zero =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            have hi₀_pos : i₀ ∈ s_pos :=
              Finset.mem_filter.mpr ⟨hi₀, by rw [← hi₀_deg]; exact hn_pos⟩
            exact (Finset.inf'_le _ hi₀).trans
              (Finset.le_sup' (fun i ↦ rootAt (p i) 0) hi₀_pos)
          | succ m =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            refine Finset.le_inf' hs_ne _ fun j hj ↦ ?_
            have hj_len : m + 1 < (p j).sortedRootsDesc.length := by
              rw [length_sortedRootsDesc_of_splits (hp j hj).splits]
              have := hdeg_bound j hj; omega
            calc s.inf' hs_ne (fun j ↦ rootAt (p j) (m + 1))
                ≤ rootAt (p j) (m + 1) := Finset.inf'_le _ hj
              _ = (p j).sortedRootsDesc[m + 1] := rootAt_eq hj_len
              _ ≤ (p j).sortedRootsDesc[m] :=
                sortedRootsDesc_antitone (by omega) hj_len (Nat.le_succ m)
              _ = rootAt (p j) m := (rootAt_eq (by omega)).symm
        intro k₁ k₂ hk₁ hk₂ hle
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        induction d with
        | zero => exact le_rfl
        | succ d ih => exact (hstep (k₁ + d) hk₂).trans (ih (by omega) (Nat.le_add_right k₁ d))
      set h : ℝ[X] := ∏ k : Fin n, (X - C (r_h k))
      have hh_monic : h.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (r_h k)
      have hh_splits : h.Splits := Splits.prod fun k _ ↦ Splits.X_sub_C (r_h k)
      have hh_pos : h.IsPosLeadRealRooted := ⟨hh_splits, hh_monic.leadingCoeff ▸ zero_lt_one⟩
      have hh_roots : h.roots = (List.ofFn r_h : Multiset ℝ) := by
        have hprod : h = ((List.ofFn r_h).map fun r ↦ X - C r).prod := by
          simp only [h, List.map_ofFn, ← List.prod_ofFn]; rfl
        rw [hprod, ← Multiset.prod_coe, ← Multiset.map_coe, roots_multiset_prod_X_sub_C]
      have hh_sorted : h.sortedRootsDesc = List.ofFn r_h := by
        have hpair : (List.ofFn r_h).Pairwise (· ≥ ·) :=
          List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
            simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn]
            exact hr_anti a b ha hb hab.le
        have hperm : h.sortedRootsDesc.Perm (List.ofFn r_h) := by
          rw [← Multiset.coe_eq_coe, coe_sortedRootsDesc, hh_roots]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
          (pairwise_ge_sortedRootsDesc h) hpair
      refine ⟨h, hh_pos, fun i hi ↦ ?_⟩
      have hpi := hp i hi
      have hlen_i : (p i).sortedRootsDesc.length = (p i).natDegree :=
        length_sortedRootsDesc_of_splits hpi.splits
      have hlen_h : h.sortedRootsDesc.length = n := by rw [hh_sorted, List.length_ofFn]
      have hdeg_le_n : (p i).natDegree ≤ n := Finset.le_sup (f := fun j ↦ (p j).natDegree) hi
      have hn_le_succ := hdeg_bound i hi
      refine ⟨by rw [hlen_h, hlen_i]; omega, fun m hm hm' ↦ ?_, fun m hm hm' ↦ ?_⟩
      · simp only [hh_sorted, List.getElem_ofFn]
        cases m with
        | zero =>
          have hi_pos : i ∈ s_pos := Finset.mem_filter.mpr ⟨hi, by rw [← hlen_i]; exact hm⟩
          simp only [r_h, ↓reduceIte, ← rootAt_eq hm]
          exact Finset.le_sup' (fun j ↦ rootAt (p j) 0) hi_pos
        | succ k =>
          simp only [r_h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
          refine Finset.le_inf' hs_ne _ fun j hj ↦ ?_
          have hkn : k + 1 < n := by rwa [hlen_h] at hm'
          have hj_len : k < (p j).sortedRootsDesc.length := by
            rw [length_sortedRootsDesc_of_splits (hp j hj).splits]
            have := hdeg_bound j hj; omega
          rw [rootAt_eq hj_len]
          exact sortedRootsDesc_le_of_compatiblePair hpi (hp j hj) (hfam.pair hi hj)
            (Nat.succ_pos k) hm hj_len
      · simp only [hh_sorted, List.getElem_ofFn]
        simp only [r_h, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, ← rootAt_eq hm]
        exact Finset.inf'_le (fun j ↦ rootAt (p j) m) hi
  · rintro ⟨h, hh, hint⟩
    refine ⟨fun i hi ↦ (hp i hi).ne_zero, fun c hc_nn hc_pos ↦ ?_⟩
    have hbi : ∀ i ∈ s, (p i).BrandenInterlaces h := fun i hi ↦
      brandenInterlaces_of_hasInterlacingRoots (hp i hi) hh (hint i hi)
    obtain ⟨hsum_pos, _⟩ :=
      isPosLeadRealRooted_sum_of_brandenInterlaces s p h hh hp hbi c hc_nn hc_pos
    exact ⟨hsum_pos.ne_zero, hsum_pos.splits⟩

/-- A finite family of positive-leading real-rooted polynomials is compatible if and only if it
admits a common interleaver (`HasCommonInterleaver`). -/
theorem chudnovskySeymour_iff_hasCommonInterleaver {ι : Type*} (s : Finset ι) (p : ι → ℝ[X])
    (hp : ∀ i ∈ s, (p i).IsPosLeadRealRooted) :
    IsCompatibleFamily s p ↔ HasCommonInterleaver s p := by
  rw [chudnovskySeymour_iff s p hp, hasCommonInterleaver_iff]
  refine ⟨fun ⟨h, hh, hint⟩ ↦ ⟨h, hh.ne_zero, hh.splits, fun i hi ↦
      ⟨(hp i hi).ne_zero, (hp i hi).splits, hint i hi⟩⟩,
    fun ⟨h, hh0, hhsp, hint⟩ ↦ ?_⟩
  have hlc_ne : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hh0
  rcases lt_or_gt_of_ne hlc_ne with hneg | hpos
  · refine ⟨-h, ⟨hhsp.neg, by rw [leadingCoeff_neg]; linarith⟩, fun i hi ↦ ?_⟩
    simpa only [hasInterlacingRoots_iff, sortedRootsDesc_def, roots_neg] using (hint i hi).2.2
  · exact ⟨h, ⟨hhsp, hpos⟩, fun i hi ↦ (hint i hi).2.2⟩

/-- Pair specialization of the Chudnovsky–Seymour criterion: two positive-leading real-rooted
polynomials `p, q` form a compatible pair if and only if they share a positive-leading real-rooted
common interleaver `h`. -/
theorem isCompatiblePair_iff_exists_commonInterleaver {p q : ℝ[X]}
    (hp : p.IsPosLeadRealRooted) (hq : q.IsPosLeadRealRooted) :
    IsCompatiblePair p q ↔
      ∃ h : ℝ[X], h.IsPosLeadRealRooted ∧ p.HasInterlacingRoots h ∧ q.HasInterlacingRoots h := by
  rw [isCompatiblePair_iff_isCompatibleFamily_finTwo,
    chudnovskySeymour_iff (Finset.univ : Finset (Fin 2)) ![p, q]
      (fun i _ ↦ by fin_cases i <;> assumption)]
  constructor
  · rintro ⟨h, hh, hint⟩
    exact ⟨h, hh, hint 0 (Finset.mem_univ _), hint 1 (Finset.mem_univ _)⟩
  · rintro ⟨h, hh, hph, hqh⟩
    exact ⟨h, hh, fun i _ ↦ by fin_cases i <;> assumption⟩

/-! ### Nontrivial witnesses and sharpness examples -/

private lemma roots_X_sub_C_mul_X_sub_C (a b : ℝ) :
    ((X - C a) * (X - C b) : ℝ[X]).roots = a ::ₘ {b} := by
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) (X_sub_C_ne_zero b)),
    roots_X_sub_C, roots_X_sub_C]; rfl

private lemma isPosLead_quad (a b : ℝ) : ((X - C a) * (X - C b) : ℝ[X]).IsPosLeadRealRooted :=
  isPosLeadRealRooted_mul (isPosLeadRealRooted_X_sub_C a) (isPosLeadRealRooted_X_sub_C b)

/-- Positive compatibility witness: `p = (X - 1)(X - 4)` and `q = (X - 2)(X - 3)` form a
compatible pair, admitting the common interleaver `h = (X - 3)(X - 4)`. -/
theorem isCompatiblePair_quad_witness :
    IsCompatiblePair ((X - C 1) * (X - C 4)) ((X - C 2) * (X - C 3)) := by
  rw [isCompatiblePair_iff_exists_commonInterleaver (isPosLead_quad 1 4) (isPosLead_quad 2 3)]
  refine ⟨(X - C 3) * (X - C 4), isPosLead_quad 3 4, ?_, ?_⟩ <;>
  · rw [hasInterlacingRoots_iff_count_ge, roots_X_sub_C_mul_X_sub_C, roots_X_sub_C_mul_X_sub_C]
    refine ⟨Or.inl rfl, fun t ↦ ?_⟩
    simp only [Multiset.filter_cons, Multiset.filter_singleton]; split_ifs <;> simp <;> linarith

/-- Neither `(X - 1)(X - 4)` nor `(X - 2)(X - 3)` interlaces the other, even though they form a
compatible pair. -/
theorem not_brandenInterlaces_quad_witness :
    ¬ ((X - C 1) * (X - C 4) : ℝ[X]).BrandenInterlaces ((X - C 2) * (X - C 3)) ∧
    ¬ ((X - C 2) * (X - C 3) : ℝ[X]).BrandenInterlaces ((X - C 1) * (X - C 4)) := by
  have hp0 := (isPosLead_quad 1 4).ne_zero
  have hq0 := (isPosLead_quad 2 3).ne_zero
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (((hasInterlacingRoots_iff_count_ge _ _).mp (h.hasInterlacingRoots hp0 hq0)).2 4).1
    rw [roots_X_sub_C_mul_X_sub_C, roots_X_sub_C_mul_X_sub_C] at h1
    simp only [Multiset.filter_cons, Multiset.filter_singleton] at h1
    split_ifs at h1 <;> simp at h1 <;> linarith
  · have h1 := (((hasInterlacingRoots_iff_count_ge _ _).mp (h.hasInterlacingRoots hq0 hp0)).2 2).1
    rw [roots_X_sub_C_mul_X_sub_C, roots_X_sub_C_mul_X_sub_C] at h1
    simp only [Multiset.filter_cons, Multiset.filter_singleton] at h1
    split_ifs at h1 <;> simp at h1 <;> linarith

/-- Degree-gap sharpness witness: `1` and `X ^ 2` do not form a compatible pair because
`X ^ 2 + 1` fails to split over `ℝ`. -/
theorem not_isCompatiblePair_one_X_sq : ¬ IsCompatiblePair 1 (X ^ 2) := fun h ↦ by
  have hsp : (1 + X ^ 2 : ℝ[X]).Splits := by
    simpa only [C_1, one_mul] using (h.2.2 1 1 zero_le_one zero_le_one (by norm_num)).2
  have hnd : (1 + X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hdeg : (1 + X ^ 2 : ℝ[X]).degree ≠ 0 := degree_ne_of_natDegree_ne (by rw [hnd]; decide)
  obtain ⟨r, hr⟩ := hsp.exists_eval_eq_zero hdeg
  simp only [eval_add, eval_one, eval_pow, eval_X] at hr; nlinarith [sq_nonneg r]

/-- Leading-sign sharpness witness: `X - 1` and `-(X - 1)` do not form a compatible pair because
their sum vanishes. -/
theorem not_isCompatiblePair_neg_opposite : ¬ IsCompatiblePair (X - C 1) (-(X - C 1)) :=
  fun h ↦ (h.2.2 1 1 zero_le_one zero_le_one (by norm_num)).1 (by simp)

end MainTheorem

end Polynomial
