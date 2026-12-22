module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Waterman's Algorithm R and Uniform Reservoir Sampling

This module formalizes Waterman's one-pass reservoir sampling algorithm (Algorithm R) as an exact
probability mass function on injective reservoir arrays `Fin k ↪ Fin m` and `k`-subsets of `Fin m`
under standard Lean axioms. We prove exact uniformity over all `Nat.choose m k` subsets of size
`k`, exact marginal inclusion probability `k / m` for every stream index, and distributional
equality with the `k`-element prefix of a uniformly random permutation in `Equiv.Perm (Fin m)`.

## Main definitions

- `PaperLib.ProbabilityTheory.reservoirUpdate`: deterministic single-step replacement rule of
  Algorithm R on `r : Fin k ↪ Fin t` given draw `j : Fin (t + 1)`.
- `PaperLib.ProbabilityTheory.reservoirStep`: single-step Markov transition kernel pushing
  the uniform `PMF` on `Fin (t + 1)` forward along `reservoirUpdate r`.
- `PaperLib.ProbabilityTheory.reservoirEmbPMF`, `PaperLib.ProbabilityTheory.reservoirSetPMF`:
  iterated ordered-reservoir distribution on `Fin k ↪ Fin m` and induced subset distribution on
  `Finset (Fin m)` for `k ≤ m`.

## Main results

- `PaperLib.ProbabilityTheory.reservoirSetPMF_apply`: `reservoirSetPMF k m hkm` assigns mass
  `(Nat.choose m k : ℝ≥0∞)⁻¹` to every `k`-subset of `Fin m` and `0` to all other subsets.
- `PaperLib.ProbabilityTheory.reservoirSetPMF_toOuterMeasure_mem`,
  `PaperLib.ProbabilityTheory.reservoir_mem_prob`: every index `i : Fin m` belongs to the sampled
  reservoir with exact probability `k / m`.
- `PaperLib.ProbabilityTheory.reservoir_eq_uniform_perm_prefix`: the `k`-prefix image of
  the uniform `PMF` on `Equiv.Perm (Fin m)` has distribution `reservoirSetPMF k m hkm`.

## References

- J. S. Vitter, *Random sampling with a reservoir*, ACM Trans. Math. Softw. 11 (1985), no. 1,
  37–57, doi:10.1145/3147.3165.
- D. E. Knuth, *The Art of Computer Programming, Vol. 2: Seminumerical Algorithms*, 3rd ed.,
  Addison-Wesley, 1997, Section 3.4.2, ISBN 978-0-201-89684-8.
-/

public section

open scoped BigOperators ENNReal

namespace PaperLib.ProbabilityTheory

section ReservoirDefs

/-- Deterministic single-step update of Waterman's Algorithm R on an injective reservoir
`r : Fin k ↪ Fin t` given random choice `j : Fin (t + 1)`: if `j.val < k`, slot `⟨j.val, hj⟩`
is overwritten by the incoming element `Fin.last t`; otherwise all slots shift via
`Fin.castSucc`. -/
def reservoirUpdate {k t : ℕ} (r : Fin k ↪ Fin t) (j : Fin (t + 1)) : Fin k ↪ Fin (t + 1) :=
  if hj : j.val < k then
    ⟨fun i ↦ if i = ⟨j.val, hj⟩ then Fin.last t else Fin.castSucc (r i), by
      intro i₁ i₂ hEq
      dsimp only at hEq
      by_cases h1 : i₁ = ⟨j.val, hj⟩ <;> by_cases h2 : i₂ = ⟨j.val, hj⟩
      · exact h1.trans h2.symm
      · simp only [h1, ↓reduceIte, h2] at hEq
        exact absurd hEq.symm (Fin.castSucc_lt_last (r i₂)).ne
      · simp only [h1, ↓reduceIte, h2] at hEq
        exact absurd hEq (Fin.castSucc_lt_last (r i₁)).ne
      · simp only [h1, ↓reduceIte, h2] at hEq
        exact r.injective (Fin.castSucc_injective _ hEq)⟩
  else
    r.trans Fin.castSuccEmb


/-- Evaluation of `reservoirUpdate r j` when `j.val < k`. -/
lemma reservoirUpdate_of_lt {k t : ℕ} (r : Fin k ↪ Fin t) {j : Fin (t + 1)} (hj : j.val < k)
    (i : Fin k) :
    reservoirUpdate r j i = if i = ⟨j.val, hj⟩ then Fin.last t else Fin.castSucc (r i) := by
  simp only [reservoirUpdate, hj, ↓reduceDIte]; rfl

/-- Evaluation of `reservoirUpdate r j` when `k ≤ j.val`. -/
lemma reservoirUpdate_of_ge {k t : ℕ} (r : Fin k ↪ Fin t) {j : Fin (t + 1)} (hj : k ≤ j.val)
    (i : Fin k) :
    reservoirUpdate r j i = Fin.castSucc (r i) := by
  have hnot : ¬ j.val < k := not_lt.mpr hj
  simp only [reservoirUpdate, hnot, ↓reduceDIte, Function.Embedding.trans_apply,
    Fin.castSuccEmb_apply]

/-- Underlying reservoir subset after `reservoirUpdate r j` when `j.val < k`. -/
lemma image_reservoirUpdate_of_lt {k t : ℕ} (r : Fin k ↪ Fin t) {j : Fin (t + 1)}
    (hj : j.val < k) :
    Finset.univ.map (reservoirUpdate r j) =
      insert (Fin.last t) (((Finset.univ.map r).erase (r ⟨j.val, hj⟩)).map Fin.castSuccEmb) := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩
    rw [reservoirUpdate_of_lt r hj i]
    split_ifs with hi
    · exact Or.inl rfl
    · exact Or.inr ⟨r i, ⟨fun hEq ↦ hi (r.injective hEq), i, rfl⟩, rfl⟩
  · rintro (rfl | ⟨y, ⟨hne, i, rfl⟩, rfl⟩)
    · exact ⟨⟨j.val, hj⟩, by simp [reservoirUpdate_of_lt r hj]⟩
    · have hi : i ≠ ⟨j.val, hj⟩ := fun hEq ↦ hne (congrArg r hEq)
      exact ⟨i, by simp [reservoirUpdate_of_lt r hj, hi]⟩

/-- Underlying reservoir subset after `reservoirUpdate r j` when `k ≤ j.val`. -/
lemma image_reservoirUpdate_of_ge {k t : ℕ} (r : Fin k ↪ Fin t) {j : Fin (t + 1)}
    (hj : k ≤ j.val) :
    Finset.univ.map (reservoirUpdate r j) = (Finset.univ.map r).map Fin.castSuccEmb := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨r i, ⟨i, rfl⟩, (reservoirUpdate_of_ge r hj i).symm⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, reservoirUpdate_of_ge r hj i⟩

/-- One randomized step of Waterman's Algorithm R from `Fin k ↪ Fin t` to
`Fin k ↪ Fin (t + 1)`. -/
noncomputable def reservoirStep {k t : ℕ} (r : Fin k ↪ Fin t) : PMF (Fin k ↪ Fin (t + 1)) :=
  (PMF.ofFintype (fun _ : Fin (t + 1) ↦ ((t + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by positivity) (by finiteness))).map (reservoirUpdate r)

/-- Uniform-choice pushforward formula for `PaperLib.ProbabilityTheory.reservoirStep r`. -/
lemma reservoirStep_eq_map {k t : ℕ} (r : Fin k ↪ Fin t) :
    reservoirStep r =
      (PMF.ofFintype (fun _ : Fin (t + 1) ↦ ((t + 1 : ℕ) : ℝ≥0∞)⁻¹) (by
        simp only [Nat.cast_add, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by positivity) (by finiteness))).map
          (reservoirUpdate r) := by
  rfl

/-- Distribution of the ordered reservoir `Fin k ↪ Fin m` after `m` stream steps (`k ≤ m`),
starting at the identity embedding on `Fin k` and iterating `reservoirStep`. -/
noncomputable def reservoirEmbPMF (k : ℕ) : ∀ (m : ℕ), k ≤ m → PMF (Fin k ↪ Fin m)
  | 0, hkm =>
    PMF.pure ⟨fun i ↦ Fin.cast (Nat.le_zero.mp hkm) i, fun _ _ hEq ↦
      Fin.ext (by simpa using congrArg (Fin.val : Fin 0 → ℕ) hEq)⟩
  | m + 1, hkm =>
    if h : k = m + 1 then
      PMF.pure ⟨fun i ↦ Fin.cast h i, fun _ _ hEq ↦
        Fin.ext (by simpa using congrArg (Fin.val : Fin (m + 1) → ℕ) hEq)⟩
    else
      (reservoirEmbPMF k m (Nat.le_of_lt_succ (lt_of_le_of_ne hkm h))).bind reservoirStep

/-- Base case of `reservoirEmbPMF` at stream length `m = k`. -/
@[simp]
lemma reservoirEmbPMF_self (k : ℕ) :
    reservoirEmbPMF k k le_rfl = PMF.pure (Function.Embedding.refl (Fin k)) := by
  cases k with
  | zero =>
    rw [reservoirEmbPMF]
    exact congrArg PMF.pure (Function.Embedding.ext fun i ↦ Fin.elim0 i)
  | succ m =>
    rw [reservoirEmbPMF]
    split_ifs with h
    · exact congrArg PMF.pure (Function.Embedding.ext fun _ ↦ rfl)
    · exact absurd rfl h

/-- Recursive step of `reservoirEmbPMF` from `m` to `m + 1` for `k ≤ m`. -/
lemma reservoirEmbPMF_succ {k m : ℕ} (hkm : k ≤ m) :
    reservoirEmbPMF k (m + 1) (Nat.le_succ_of_le hkm) =
      (reservoirEmbPMF k m hkm).bind reservoirStep := by
  have hne : k ≠ m + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hkm)
  rw [reservoirEmbPMF]
  split_ifs with h
  · exact absurd h hne
  · rfl

/-- Distribution on subsets `Finset (Fin m)` induced by Waterman's Algorithm R. -/
@[expose] noncomputable def reservoirSetPMF (k m : ℕ) (hkm : k ≤ m) : PMF (Finset (Fin m)) :=
  (reservoirEmbPMF k m hkm).map (fun r ↦ Finset.univ.map r)

private lemma reservoirSetPMF_def (k m : ℕ) (hkm : k ≤ m) :
    reservoirSetPMF k m hkm = (reservoirEmbPMF k m hkm).map (fun r ↦ Finset.univ.map r) := by
  rfl

/-- Base case of `reservoirSetPMF` at `m = k`: the full set `Finset.univ` with probability `1`. -/
@[simp]
lemma reservoirSetPMF_self (k : ℕ) :
    reservoirSetPMF k k le_rfl = PMF.pure (Finset.univ : Finset (Fin k)) := by
  rw [reservoirSetPMF_def, reservoirEmbPMF_self, PMF.pure_map]
  simp

/-- Recursive transition of `reservoirSetPMF` from `m` to `m + 1` for `k ≤ m`. -/
lemma reservoirSetPMF_succ {k m : ℕ} (hkm : k ≤ m) :
    reservoirSetPMF k (m + 1) (Nat.le_succ_of_le hkm) =
      (reservoirEmbPMF k m hkm).bind
        (fun r ↦ (reservoirStep r).map (fun r' ↦ Finset.univ.map r')) := by
  rw [reservoirSetPMF_def, reservoirEmbPMF_succ hkm, PMF.map_bind]

end ReservoirDefs

/-! ### Uniformity, Inclusion Probability, and Random-Order Equivalence -/

section ReservoirTheorems

private lemma ennreal_step_choose_inv {m k : ℕ} (hkm : k ≤ m) :
    ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞)⁻¹ =
      (Nat.choose (m + 1) k : ℝ≥0∞)⁻¹ := by
  have h2 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h3 : (Nat.choose m k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
  have htop2 : ((m + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htop3 : (Nat.choose m k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hnat : (Nat.choose (m + 1) k : ℝ≥0∞) * ((m + 1 - k : ℕ) : ℝ≥0∞) =
      ((m + 1 : ℕ) : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, (Nat.choose_mul_succ_eq m k).symm, mul_comm]
  have hmul :
      ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞)⁻¹ *
          (Nat.choose (m + 1) k : ℝ≥0∞) = 1 := by
    calc
      ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞)⁻¹ *
          (Nat.choose (m + 1) k : ℝ≥0∞)
          = ((Nat.choose (m + 1) k : ℝ≥0∞) * ((m + 1 - k : ℕ) : ℝ≥0∞)) *
              (((m + 1 : ℕ) : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞))⁻¹ := by
            rw [ENNReal.mul_inv (Or.inl h2) (Or.inl htop2)]; ring
      _ = (((m + 1 : ℕ) : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞)) *
            (((m + 1 : ℕ) : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞))⁻¹ := by rw [hnat]
      _ = 1 := ENNReal.mul_inv_cancel (mul_ne_zero h2 h3) (ENNReal.mul_ne_top htop2 htop3)
  exact ENNReal.eq_inv_of_mul_eq_one_left hmul

private lemma card_filter_ge_fin {k n : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card = n - k := by
  have heq : (Finset.univ.filter fun j : Fin n ↦ k ≤ j.val).card =
      Fintype.card (Fin (n - k)) := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun j ↦ ⟨j.val.val - k, by have := j.val.isLt; have := j.property; omega⟩
        invFun := fun i ↦ ⟨⟨i.val + k, by have := i.isLt; omega⟩, Nat.le_add_left k i.val⟩
        left_inv := fun j ↦ Subtype.ext (Fin.ext (by have := j.property; dsimp only; omega))
        right_inv := fun i ↦ Fin.ext (by simp) }
  rw [heq, Fintype.card_fin]

private lemma card_insert_subset_card_eq {m k : ℕ} {T' : Finset (Fin m)} (hk : 0 < k)
    (hT' : T'.card = k - 1) :
    (Finset.univ.filter fun S : Finset (Fin m) ↦ T' ⊆ S ∧ S.card = k).card = m + 1 - k := by
  have hfilt :
      (Finset.univ.filter fun S : Finset (Fin m) ↦ T' ⊆ S ∧ S.card = k) =
        (Finset.univ.powersetCard k).filter (T' ⊆ ·) := by
    ext S; simp [Finset.mem_powersetCard, and_comm]
  rw [hfilt, Finset.card_filter_powersetCard_subset T' Finset.univ k (Finset.subset_univ _)
    (by omega), Finset.card_univ, Fintype.card_fin, hT',
    show k - (k - 1) = 1 by omega, show m - (k - 1) = m + 1 - k by omega, Nat.choose_one_right]

private lemma reservoirSetPMF_succ_of_mem_last {k m : ℕ} (hkm : k ≤ m)
    (ih : ∀ S : Finset (Fin m), S.card = k → reservoirSetPMF k m hkm S = (Nat.choose m k : ℝ≥0∞)⁻¹)
    {T : Finset (Fin (m + 1))} (hT : T.card = k) (hlast : Fin.last m ∈ T) :
    reservoirSetPMF k (m + 1) (Nat.le_succ_of_le hkm) T = (Nat.choose (m + 1) k : ℝ≥0∞)⁻¹ := by
  classical
  have hk_pos : 0 < k := by rw [← hT, Finset.card_pos]; exact ⟨Fin.last m, hlast⟩
  let T' : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ Fin.castSucc x ∈ T
  have hT'_map : T = insert (Fin.last m) (T'.map Fin.castSuccEmb) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply, T', Finset.mem_filter]
    refine Fin.lastCases (by simp [hlast]) (fun y ↦ by simp) x
  have hT'_card : T'.card = k - 1 := by
    have hnot : Fin.last m ∉ T'.map Fin.castSuccEmb := by
      simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro y _; exact (Fin.castSucc_lt_last y).ne
    have hc : T.card = (T'.map Fin.castSuccEmb).card + 1 := by
      conv_lhs => rw [hT'_map, Finset.card_insert_of_notMem hnot]
    rw [Finset.card_map] at hc; omega
  have hstep_val : ∀ r : Fin k ↪ Fin m,
      ((reservoirStep r).map fun r' ↦ Finset.univ.map r') T =
        if T' ⊆ Finset.univ.map r then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun r ↦ by
    rw [reservoirStep_eq_map, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp only [Function.comp_def, PMF.ofFintype_apply]
    let S := Finset.univ.map r
    have hS_card : S.card = k := by simp [S]
    have hiff : ∀ j : Fin (m + 1),
        T = Finset.univ.map (reservoirUpdate r j) ↔
          ∃ hj : j.val < k, S.erase (r ⟨j.val, hj⟩) = T' := fun j ↦ by
      by_cases hj : j.val < k
      · rw [image_reservoirUpdate_of_lt r hj]
        refine ⟨fun hEq ↦ ⟨hj, ?_⟩, fun ⟨_, hEr⟩ ↦ by rw [hT'_map, hEr]⟩
        have hmap_eq : (S.erase (r ⟨j.val, hj⟩)).map Fin.castSuccEmb = T'.map Fin.castSuccEmb := by
          ext x
          have hx := congrArg (x ∈ ·) (hEq.symm.trans hT'_map)
          by_cases hxl : x = Fin.last m
          · subst hxl
            have h1 : Fin.last m ∉ (S.erase (r ⟨j.val, hj⟩)).map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro y _; exact (Fin.castSucc_lt_last y).ne
            have h2 : Fin.last m ∉ T'.map Fin.castSuccEmb := by
              simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
              intro y _; exact (Fin.castSucc_lt_last y).ne
            exact iff_of_false h1 h2
          · rw [Finset.mem_insert, Finset.mem_insert, eq_iff_iff] at hx
            simpa only [hxl, false_or] using hx
        exact Finset.map_injective Fin.castSuccEmb hmap_eq
      · rw [image_reservoirUpdate_of_ge r (not_lt.mp hj)]
        refine ⟨fun hEq ↦ ?_, fun ⟨hj', _⟩ ↦ (hj hj').elim⟩
        have hmem : Fin.last m ∈ S.map Fin.castSuccEmb := hEq ▸ hlast
        simp only [Finset.mem_map, Fin.castSuccEmb_apply] at hmem
        obtain ⟨y, _, hy⟩ := hmem
        exact absurd hy (Fin.castSucc_lt_last y).ne
    by_cases hsub : T' ⊆ S
    · split_ifs with h
      · have hdiff_card : (S \ T').card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hS_card, hT'_card]; omega
        obtain ⟨x₀, hx₀_uniq⟩ := Finset.card_eq_one.mp hdiff_card
        obtain ⟨slot, _, hslot⟩ :=
          Finset.mem_map.mp (Finset.mem_sdiff.mp (hx₀_uniq ▸ Finset.mem_singleton_self x₀)).1
        let j₀ : Fin (m + 1) := ⟨slot.val, lt_of_lt_of_le slot.isLt (Nat.le_succ_of_le hkm)⟩
        have hEr₀ : S.erase (r ⟨j₀.val, slot.isLt⟩) = T' := by
          have hslot' : (⟨j₀.val, slot.isLt⟩ : Fin k) = slot := Fin.ext rfl
          rw [hslot', hslot]
          ext y
          simp only [Finset.mem_erase]
          refine ⟨fun ⟨hy0, hyS⟩ ↦ ?_, fun hyT' ↦ ⟨fun hEq ↦ ?_, hsub hyT'⟩⟩
          · by_contra hyT'
            have hy_diff : y ∈ S \ T' := Finset.mem_sdiff.mpr ⟨hyS, hyT'⟩
            rw [hx₀_uniq, Finset.mem_singleton] at hy_diff
            exact hy0 hy_diff
          · exact (Finset.mem_sdiff.mp (hx₀_uniq ▸ Finset.mem_singleton_self x₀)).2 (hEq ▸ hyT')
        rw [Finset.sum_eq_single j₀]
        · simp only [(hiff j₀).mpr ⟨slot.isLt, hEr₀⟩, ↓reduceIte]
        · intro j _ hne
          split_ifs with hEq
          · exfalso; apply hne
            obtain ⟨hj, hEr⟩ := (hiff j).mp hEq
            have hmem_Er : r ⟨j.val, hj⟩ ∈ S \ T' := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
              rw [← hEr]; exact Finset.notMem_erase _ _
            rw [hx₀_uniq, Finset.mem_singleton, ← hslot] at hmem_Er
            exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (r.injective hmem_Er))
          · rfl
        · intro hj₀_not; exact absurd (Finset.mem_univ j₀) hj₀_not
      · exact absurd hsub h
    · split_ifs with h
      · exact absurd h hsub
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hEq
        · obtain ⟨_, hEr⟩ := (hiff j).mp hEq
          exact absurd (hEr ▸ Finset.erase_subset _ S) hsub
        · rfl
  rw [reservoirSetPMF_succ hkm, PMF.bind_apply, tsum_fintype]
  simp_rw [hstep_val]
  let good := Finset.univ.filter fun S : Finset (Fin m) ↦ T' ⊆ S ∧ S.card = k
  have hpart :
      (∑ r : Fin k ↪ Fin m, reservoirEmbPMF k m hkm r *
          if T' ⊆ Finset.univ.map r then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        ∑ S ∈ good, (∑ r ∈ Finset.univ.filter (fun r : Fin k ↪ Fin m ↦ Finset.univ.map r = S),
            reservoirEmbPMF k m hkm r) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin k ↪ Fin m))) (t := (Finset.univ : Finset (Finset (Fin m))))
      (g := fun r : Fin k ↪ Fin m ↦ Finset.univ.map r)
      (f := fun r ↦ reservoirEmbPMF k m hkm r *
        if T' ⊆ Finset.univ.map r then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hfib, ← Finset.sum_subset (Finset.subset_univ good)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS' := (Finset.mem_filter.mp hS).2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrS : Finset.univ.map r = S := (Finset.mem_filter.mp hr).2
      simp only [hrS, hS'.1, ↓reduceIte]
    · intro S _ hSnot
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hrS : Finset.univ.map r = S := (Finset.mem_filter.mp hr).2
      have hnot : ¬ T' ⊆ S := fun hsub ↦ hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub, by
        rw [← hrS, Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩)
      simp [hrS, hnot]
  have hfib_sum : ∀ S ∈ good,
      (∑ r ∈ Finset.univ.filter (fun r : Fin k ↪ Fin m ↦ Finset.univ.map r = S),
          reservoirEmbPMF k m hkm r) = (Nat.choose m k : ℝ≥0∞)⁻¹ := fun S hS ↦ by
    rw [← ih S (Finset.mem_filter.mp hS).2.2, reservoirSetPMF_def, PMF.map_apply, tsum_fintype,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 h1.symm).elim
    · exact (h1 h2.symm).elim
    · rfl
  rw [hpart, Finset.sum_congr rfl fun S hS ↦ congrArg (· * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) (hfib_sum S hS),
    Finset.sum_const, nsmul_eq_mul, card_insert_subset_card_eq hk_pos hT'_card]
  have hrw : ((m + 1 - k : ℕ) : ℝ≥0∞) *
      ((Nat.choose m k : ℝ≥0∞)⁻¹ * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) =
      ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞)⁻¹ := by
    ring
  rw [hrw, ennreal_step_choose_inv hkm]

private lemma reservoirSetPMF_succ_of_notMem_last {k m : ℕ} (hkm : k ≤ m)
    (ih : ∀ S : Finset (Fin m), S.card = k → reservoirSetPMF k m hkm S = (Nat.choose m k : ℝ≥0∞)⁻¹)
    {T : Finset (Fin (m + 1))} (hT : T.card = k) (hlast : Fin.last m ∉ T) :
    reservoirSetPMF k (m + 1) (Nat.le_succ_of_le hkm) T = (Nat.choose (m + 1) k : ℝ≥0∞)⁻¹ := by
  classical
  let T₀ : Finset (Fin m) := Finset.univ.filter fun x : Fin m ↦ Fin.castSucc x ∈ T
  have hT₀_map : T = T₀.map Fin.castSuccEmb := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castSuccEmb_apply, T₀,
      Finset.mem_filter]
    exact Fin.lastCases (by simp [hlast]) (fun y ↦ by simp) x
  have hT₀_card : T₀.card = k := by rw [← hT, hT₀_map, Finset.card_map]
  have hstep_val : ∀ r : Fin k ↪ Fin m,
      ((reservoirStep r).map fun r' ↦ Finset.univ.map r') T =
        if Finset.univ.map r = T₀ then
          ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := fun r ↦ by
    rw [reservoirStep_eq_map, PMF.map_comp, PMF.map_apply, tsum_fintype]
    simp only [Function.comp_def, PMF.ofFintype_apply]
    have hiff : ∀ j : Fin (m + 1),
        T = Finset.univ.map (reservoirUpdate r j) ↔
          k ≤ j.val ∧ Finset.univ.map r = T₀ := fun j ↦ by
      by_cases hj : j.val < k
      · rw [image_reservoirUpdate_of_lt r hj]
        exact ⟨fun hEq ↦ absurd (hEq ▸ Finset.mem_insert_self _ _) hlast,
          fun ⟨hle, _⟩ ↦ absurd hj (not_lt.mpr hle)⟩
      · have hge : k ≤ j.val := not_lt.mp hj
        rw [image_reservoirUpdate_of_ge r hge, hT₀_map]
        exact ⟨fun hEq ↦ ⟨hge, Finset.map_injective Fin.castSuccEmb hEq.symm⟩,
          fun ⟨_, hEq⟩ ↦ by rw [hEq]⟩
    by_cases hr_eq : Finset.univ.map r = T₀
    · simp only [hr_eq, ↓reduceIte]
      have hcond : ∀ j : Fin (m + 1),
          (T = Finset.univ.map (reservoirUpdate r j)) ↔ k ≤ j.val := fun j ↦
        ⟨fun h ↦ ((hiff j).mp h).1, fun h ↦ (hiff j).mpr ⟨h, hr_eq⟩⟩
      trans (∑ j : Fin (m + 1), if k ≤ j.val then ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0)
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 ((hcond j).mp h1)).elim
        · exact (h1 ((hcond j).mpr h2)).elim
        · rfl
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          card_filter_ge_fin (Nat.le_succ_of_le hkm)]
    · simp only [hr_eq, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hEq
      · exact absurd ((hiff j).mp hEq).2 hr_eq
      · rfl
  rw [reservoirSetPMF_succ hkm, PMF.bind_apply, tsum_fintype]
  simp_rw [hstep_val]
  have hsum_r :
      (∑ r : Fin k ↪ Fin m, reservoirEmbPMF k m hkm r *
          if Finset.univ.map r = T₀ then
            ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
        ((m + 1 - k : ℕ) : ℝ≥0∞) * ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          reservoirSetPMF k m hkm T₀ := by
    rw [reservoirSetPMF_def, PMF.map_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with h1 h2 h2
    · ring
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  rw [hsum_r, ih T₀ hT₀_card, ennreal_step_choose_inv hkm]

/-- Every `k`-subset of `Fin m` is sampled with equal probability `(Nat.choose m k)⁻¹` under
`reservoirSetPMF k m hkm`, and every subset of cardinality different from `k` has probability
`0`. -/
theorem reservoirSetPMF_apply {k m : ℕ} (hkm : k ≤ m) (T : Finset (Fin m)) :
    reservoirSetPMF k m hkm T = if T.card = k then (Nat.choose m k : ℝ≥0∞)⁻¹ else 0 := by
  classical
  by_cases hcard : T.card = k
  · simp only [hcard, ↓reduceIte]
    revert T
    induction m, hkm using Nat.le_induction with
    | base =>
      intro T hT
      rw [reservoirSetPMF_self, PMF.pure_apply]
      have hTun : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
      simp [hTun]
    | @succ m hkm ih =>
      intro T hT
      by_cases hlast : Fin.last m ∈ T
      · exact reservoirSetPMF_succ_of_mem_last hkm ih hT hlast
      · exact reservoirSetPMF_succ_of_notMem_last hkm ih hT hlast
  · simp only [hcard, ↓reduceIte, reservoirSetPMF_def, PMF.map_apply, tsum_eq_zero_iff]
    intro r
    have hne : T ≠ Finset.univ.map r := fun hEq ↦ by
      apply hcard
      rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    simp [hne]

/-- Exact probability of any `k`-subset `T : Finset (Fin m)` under `reservoirSetPMF k m hkm`. -/
lemma reservoirSetPMF_apply_of_card_eq {k m : ℕ} (hkm : k ≤ m) {T : Finset (Fin m)}
    (hT : T.card = k) :
    reservoirSetPMF k m hkm T = (Nat.choose m k : ℝ≥0∞)⁻¹ := by
  rw [reservoirSetPMF_apply hkm T]
  simp [hT]

/-- Any subset `T : Finset (Fin m)` of cardinality `≠ k` has probability `0` under
`reservoirSetPMF k m hkm`. -/
lemma reservoirSetPMF_apply_of_card_ne {k m : ℕ} (hkm : k ≤ m) {T : Finset (Fin m)}
    (hT : T.card ≠ k) :
    reservoirSetPMF k m hkm T = 0 := by
  rw [reservoirSetPMF_apply hkm T]
  simp [hT]

/-- Exact inclusion probability `(k : ℝ≥0∞) / (m : ℝ≥0∞)` for any element `i : Fin m` under
`reservoirSetPMF k m hkm` (in outer-measure form). -/
theorem reservoirSetPMF_toOuterMeasure_mem {k m : ℕ} (hkm : k ≤ m) (i : Fin m) :
    (reservoirSetPMF k m hkm).toOuterMeasure {T : Finset (Fin m) | i ∈ T} =
      (k : ℝ≥0∞) / (m : ℝ≥0∞) := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero :
        (∑ T : Finset (Fin m),
            ({T : Finset (Fin m) | i ∈ T}.indicator (reservoirSetPMF 0 m hkm)) T) = 0 := by
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      by_cases hi : i ∈ T
      · have hne : T.card ≠ 0 := (Finset.card_pos.mpr ⟨i, hi⟩).ne'
        rw [Set.indicator_of_mem (show T ∈ {T : Finset (Fin m) | i ∈ T} from hi),
          reservoirSetPMF_apply_of_card_ne hkm hne]
      · exact Set.indicator_of_notMem (show T ∉ {T : Finset (Fin m) | i ∈ T} from hi) _
    rw [hzero, Nat.cast_zero, ENNReal.zero_div]
  · have hind :
        (∑ T : Finset (Fin m),
            ({T : Finset (Fin m) | i ∈ T}.indicator (reservoirSetPMF k m hkm)) T) =
          ∑ T ∈ (Finset.univ.powersetCard k).filter ({i} ⊆ ·), (Nat.choose m k : ℝ≥0∞)⁻¹ := by
      rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ.powersetCard k).filter ({i} ⊆ ·)))]
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.singleton_subset_iff] at hT
        rw [Set.indicator_of_mem (show T ∈ {T : Finset (Fin m) | i ∈ T} from hT.2),
          reservoirSetPMF_apply_of_card_eq hkm hT.1]
      · intro T _ hTnot
        by_cases hi : i ∈ T
        · have hcard : T.card ≠ k := fun hc ↦ hTnot (Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩,
              Finset.singleton_subset_iff.mpr hi⟩)
          rw [Set.indicator_of_mem (show T ∈ {T : Finset (Fin m) | i ∈ T} from hi),
            reservoirSetPMF_apply_of_card_ne hkm hcard]
        · exact Set.indicator_of_notMem (show T ∉ {T : Finset (Fin m) | i ∈ T} from hi) _
    have hcard_pow :
        ((Finset.univ.powersetCard k).filter ({i} ⊆ ·)).card = Nat.choose (m - 1) (k - 1) := by
      have hsub : ({i} : Finset (Fin m)).card ≤ k := by simpa using Nat.succ_le_of_lt hk_pos
      convert Finset.card_filter_powersetCard_subset {i} Finset.univ k (Finset.subset_univ _) hsub
      · simp
      · exact (Finset.card_singleton i).symm
      · exact (Finset.card_singleton i).symm
    rw [hind, Finset.sum_const, nsmul_eq_mul, hcard_pow]
    have hm_pos : 0 < m := lt_of_lt_of_le hk_pos hkm
    have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hch_ne : (Nat.choose m k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne'
    have hch_top : (Nat.choose m k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have henn : (Nat.choose m k : ℝ≥0∞) * (k : ℝ≥0∞) =
        (m : ℝ≥0∞) * (Nat.choose (m - 1) (k - 1) : ℝ≥0∞) := by
      have h1 : ((m - 1) + 1) * Nat.choose (m - 1) (k - 1) =
          Nat.choose ((m - 1) + 1) ((k - 1) + 1) * ((k - 1) + 1) :=
        Nat.add_one_mul_choose_eq (m - 1) (k - 1)
      rw [Nat.sub_add_cancel hm_pos, Nat.sub_add_cancel hk_pos] at h1
      exact_mod_cast h1.symm
    rw [ENNReal.div_eq_inv_mul]
    calc
      (Nat.choose (m - 1) (k - 1) : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞)⁻¹
          = (m : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) * (Nat.choose (m - 1) (k - 1) : ℝ≥0∞)) *
              (Nat.choose m k : ℝ≥0∞)⁻¹ := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hm_ne (ENNReal.natCast_ne_top m), one_mul]
      _ = (m : ℝ≥0∞)⁻¹ * ((Nat.choose m k : ℝ≥0∞) * (k : ℝ≥0∞)) *
            (Nat.choose m k : ℝ≥0∞)⁻¹ := by rw [henn]
      _ = (m : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) *
            ((Nat.choose m k : ℝ≥0∞) * (Nat.choose m k : ℝ≥0∞)⁻¹) := by ring
      _ = (m : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hch_ne hch_top, mul_one]

/-- Exact real inclusion probability `(k : ℝ) / (m : ℝ)` for every stream element `i : Fin m`
under `reservoirSetPMF k m hkm`. -/
theorem reservoir_mem_prob {k m : ℕ} (hkm : k ≤ m) (i : Fin m) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) ↦ i ∈ T),
        (reservoirSetPMF k m hkm T).toReal = (k : ℝ) / (m : ℝ) := by
  have hreal := congrArg ENNReal.toReal (reservoirSetPMF_toOuterMeasure_mem hkm i)
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun T _ ↦ by
      by_cases hi : i ∈ T
      · rw [Set.indicator_of_mem (show T ∈ {T : Finset (Fin m) | i ∈ T} from hi)]
        exact (reservoirSetPMF k m hkm).apply_ne_top T
      · rw [Set.indicator_of_notMem (show T ∉ {T : Finset (Fin m) | i ∈ T} from hi)]
        exact ENNReal.zero_ne_top),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hreal
  rw [← hreal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  by_cases hi : i ∈ T
  · simp [hi, Set.indicator_of_mem]
  · simp [hi, Set.indicator_of_notMem]

private lemma card_perm_image_castLE_eq {k m : ℕ} (hkm : k ≤ m) {T : Finset (Fin m)}
    (hT : T.card = k) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        T = Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j))).card =
      Nat.factorial k * Nat.factorial (m - k) := by
  classical
  have hcard_T : Fintype.card (Fin k) = Fintype.card {x : Fin m // x ∈ T} := by
    rw [Fintype.card_fin, Fintype.card_coe, hT]
  have hcard_ge : Fintype.card {j : Fin m // k ≤ j.val} = m - k := by
    rw [Fintype.card_subtype, card_filter_ge_fin hkm]
  have hcard_Tc : Fintype.card {j : Fin m // k ≤ j.val} = Fintype.card {x : Fin m // x ∉ T} := by
    rw [hcard_ge, Fintype.card_subtype]
    have hcomp : (Finset.univ.filter fun x : Fin m ↦ x ∉ T) = Finset.univ \ T := by ext x; simp
    rw [hcomp, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hT]
  let ePerm :
      (Fin k ≃ {x : Fin m // x ∈ T}) × ({j : Fin m // k ≤ j.val} ≃ {x : Fin m // x ∉ T}) ≃
        {π : Equiv.Perm (Fin m) //
          Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j)) = T} :=
    { toFun := fun ⟨e₁, e₂⟩ ↦
        ⟨{ toFun := fun j ↦
             if hj : j.val < k then (e₁ ⟨j.val, hj⟩).val else (e₂ ⟨j, not_lt.mp hj⟩).val
           invFun := fun x ↦
             if hx : x ∈ T then Fin.castLE hkm (e₁.symm ⟨x, hx⟩) else (e₂.symm ⟨x, hx⟩).val
           left_inv := fun j ↦ by
             by_cases hj : j.val < k
             · simp only [hj, ↓reduceDIte, (e₁ ⟨j.val, hj⟩).property, Subtype.coe_eta,
                 Equiv.symm_apply_apply]
               rfl
             · simp only [hj, ↓reduceDIte, (e₂ ⟨j, not_lt.mp hj⟩).property, Subtype.coe_eta,
                 Equiv.symm_apply_apply]
           right_inv := fun x ↦ by
             by_cases hx : x ∈ T
             · simp only [hx, ↓reduceDIte, Fin.val_castLE, Fin.isLt, Fin.eta,
                 Equiv.apply_symm_apply]
             · have hnot : ¬ (e₂.symm ⟨x, hx⟩).val.val < k :=
                 not_lt.mpr (e₂.symm ⟨x, hx⟩).property
               simp only [hx, ↓reduceDIte, hnot, Subtype.coe_eta, Equiv.apply_symm_apply] },
          by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.coe_fn_mk,
              Fin.val_castLE]
            refine ⟨fun ⟨j, hjx⟩ ↦ by simp [j.isLt, ← hjx], fun hx ↦
              ⟨e₁.symm ⟨x, hx⟩, by simp [(e₁.symm ⟨x, hx⟩).isLt]⟩⟩⟩
      invFun := fun ⟨π, hπ⟩ ↦
        have hinj₁ : Function.Injective (fun j : Fin k ↦
            (⟨π (Fin.castLE hkm j), hπ ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩ :
              {x : Fin m // x ∈ T})) := fun _ _ hEq ↦
          Fin.castLE_injective hkm (π.injective (congrArg Subtype.val hEq))
        have hmem₂ : ∀ j : {j : Fin m // k ≤ j.val}, π j.val ∉ T := fun j hjT ↦ by
          rw [← hπ] at hjT
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hjT
          exact absurd (π.injective hi ▸ i.isLt) (not_lt.mpr j.property)
        have hinj₂ : Function.Injective (fun j : {j : Fin m // k ≤ j.val} ↦
            (⟨π j.val, hmem₂ j⟩ : {x : Fin m // x ∉ T})) := fun _ _ hEq ↦
          Subtype.ext (π.injective (congrArg Subtype.val hEq))
        ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj₁, hcard_T⟩),
          Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨hinj₂, hcard_Tc⟩)⟩
      left_inv := fun ⟨e₁, e₂⟩ ↦ by
        ext j
        · simp
        · simp [not_lt.mpr j.property]
      right_inv := fun ⟨π, hπ⟩ ↦ by
        ext j
        dsimp only [Equiv.coe_fn_mk, Equiv.ofBijective_apply]
        split_ifs with hj
        · exact congrArg (fun u ↦ (π u).val) (Fin.ext rfl)
        · rfl }
  have hcomm :
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
          T = Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j))).card =
        Fintype.card {π : Equiv.Perm (Fin m) //
          Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j)) = T} := by
    rw [Fintype.card_subtype]; congr 1; ext π; simp [eq_comm]
  rw [hcomm, ← Fintype.card_congr ePerm, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k))
      (Fintype.equivOfCardEq hcard_T).symm),
    Fintype.card_perm, Fintype.card_fin,
    Fintype.card_congr (Equiv.equivCongr (Equiv.refl {j : Fin m // k ≤ j.val})
      (Fintype.equivOfCardEq hcard_Tc).symm),
    Fintype.card_perm, hcard_ge]

/-- Taking the first `k` elements of a uniformly random permutation `π : Equiv.Perm (Fin m)`
produces the exact same `k`-subset distribution `reservoirSetPMF k m hkm` as Waterman's
Algorithm R. -/
theorem reservoir_eq_uniform_perm_prefix {k m : ℕ} (hkm : k ≤ m) :
    (PMF.ofFintype (fun _ : Equiv.Perm (Fin m) ↦ ((Nat.factorial m : ℕ) : ℝ≥0∞)⁻¹) (by
        simp [Fintype.card_perm, Fintype.card_fin,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
            (ENNReal.natCast_ne_top _)])).map
        (fun π : Equiv.Perm (Fin m) ↦
          Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j))) =
      reservoirSetPMF k m hkm := by
  classical
  ext T
  rw [PMF.map_apply, tsum_fintype]
  by_cases hT : T.card = k
  · simp only [PMF.ofFintype_apply]
    trans (((Finset.univ.filter fun π : Equiv.Perm (Fin m) ↦
        T = Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j))).card : ℝ≥0∞) *
        ((Nat.factorial m : ℕ) : ℝ≥0∞)⁻¹)
    · rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ ↦ ?_
      by_cases h : T = Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j)) <;> simp [h]
    rw [card_perm_image_castLE_eq hkm hT, reservoirSetPMF_apply_of_card_eq hkm hT]
    have hfac_ne : (Nat.factorial m : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hfac_top : (Nat.factorial m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul :
        ((Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ≥0∞) *
            (Nat.factorial m : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞) = 1 := by
      have henn : (Nat.choose m k : ℝ≥0∞) *
          ((Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ≥0∞) = (Nat.factorial m : ℝ≥0∞) := by
        exact_mod_cast (by rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkm)
      calc
        ((Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ≥0∞) *
            (Nat.factorial m : ℝ≥0∞)⁻¹ * (Nat.choose m k : ℝ≥0∞)
            = ((Nat.choose m k : ℝ≥0∞) *
                ((Nat.factorial k * Nat.factorial (m - k) : ℕ) : ℝ≥0∞)) *
                  (Nat.factorial m : ℝ≥0∞)⁻¹ := by ring
        _ = (Nat.factorial m : ℝ≥0∞) * (Nat.factorial m : ℝ≥0∞)⁻¹ := by rw [henn]
        _ = 1 := ENNReal.mul_inv_cancel hfac_ne hfac_top
    exact ENNReal.eq_inv_of_mul_eq_one_left hmul
  · rw [reservoirSetPMF_apply_of_card_ne hkm hT]
    refine Finset.sum_eq_zero fun π _ ↦ ?_
    have hne : T ≠ Finset.univ.image (fun j : Fin k ↦ π (Fin.castLE hkm j)) := fun hEq ↦ by
      apply hT
      have hinj : Function.Injective (fun j : Fin k ↦ π (Fin.castLE hkm j)) :=
        π.injective.comp (Fin.castLE_injective hkm)
      rw [hEq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    simp [hne]

private theorem reservoirSetPMF_two_four_pair :
    reservoirSetPMF 2 4 (by omega) ({0, 2} : Finset (Fin 4)) = (6 : ℝ≥0∞)⁻¹ := by
  rw [reservoirSetPMF_apply_of_card_eq (by omega) (by decide)]
  norm_num [show Nat.choose 4 2 = 6 by decide]

private theorem reservoir_mem_prob_two_four :
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin 4) ↦ (1 : Fin 4) ∈ T),
        (reservoirSetPMF 2 4 (by omega) T).toReal = 1 / 2 := by
  rw [reservoir_mem_prob (by omega) 1]
  norm_num

private theorem reservoirSetPMF_two_four_singleton_zero :
    reservoirSetPMF 2 4 (by omega) ({0} : Finset (Fin 4)) = 0 :=
  reservoirSetPMF_apply_of_card_ne (by omega) (by decide)

end ReservoirTheorems

end PaperLib.ProbabilityTheory
