module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Characteristic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card

/-!
# Non-Archimedean Second Main Theorem for Constant Targets

This module proves the **Second Main Theorem** of non-Archimedean Nevanlinna theory for constant
targets (including `∞`) over an algebraically closed complete ultrametric normed field `K` of
characteristic zero:

1. **Finite constant targets with explicit pole term** (`second_main_theorem_finite_with_pole`):
   for any nonconstant `f : MeromorphicFun K` and any `q` distinct constants `a₁, ..., a_q : K`,
   there exists `C : ℝ` such that for every `r ≥ 1`,
   `(q - 1) * T(r, f) ≤ \overline{N}(r, f) + ∑_{j=1}^q \overline{N}(r, 1/(f - a_j)) - log r + C`.
2. **Finite constant targets** (`second_main_theorem_finite`):
   `(q - 2) * T(r, f) ≤ ∑_{j=1}^q \overline{N}(r, 1/(f - a_j)) - log r + C` for every `r ≥ 1`.
3. **Projective constant targets including `∞`** (`second_main_theorem_withTop`): for any
   nonconstant `f : MeromorphicFun K` and any `q` distinct targets `a₁, ..., a_q : WithTop K`
   (mapped to `WithTop (MeromorphicFun K)` via `WithTop.map (algebraMap K (MeromorphicFun K))`),
   there exists `C : ℝ` such that for every `r ≥ 1`,
   `(q - 2) * T(r, f) ≤ ∑_{j=1}^q \overline{N}(r, 1/(f - a_j)) - log r + C`.

## Proof outline

Let `δ = min(1, min_{i ≠ j} ‖aᵢ - aⱼ‖) > 0`. By the ultrametric triangle inequality, at every
radius `r ≥ 1` at most one index `i₀` satisfies `|f - a_{i₀}|_r < δ`. In both cases (`∃ i₀` or
none), the sharp non-Archimedean Logarithmic Derivative Lemma `|f'|_r ≤ |f - c|_r / r` yields
`∑_{j=1}^q m(r, 1/(f - a_j)) ≤ m(r, f) - log |f'|_r - log r + q * log⁺(1/δ)`.
Substituting Poisson–Jensen for `f'` (`- log |f'|_r = N(r, f') - N(r, 1/f') - C_{f'}`), the First
Main Theorem for each `a_j`, and the characteristic-zero pointwise order cancellation
`N(r, f') - N(r, f) + ∑_j N(r, 1/(f - a_j)) - N(r, 1/f') ≤
  \overline{N}(r, f) + ∑_j \overline{N}(r, 1/(f - a_j))`
produces the exact sharp Second Main Theorem with `-log r + O(1)`.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.second_main_theorem_finite_with_pole`:
  `(q - 1) T(r, f) ≤ \overline{N}(r, f) + ∑_j \overline{N}(r, 1/(f - a_j)) - log r + C`.
* `PaperLib.NonarchimedeanNevanlinna.second_main_theorem_finite`:
  `(q - 2) T(r, f) ≤ ∑_j \overline{N}(r, 1/(f - a_j)) - log r + C` for distinct finite `a_j : K`.
* `PaperLib.NonarchimedeanNevanlinna.second_main_theorem_withTop`:
  `(q - 2) T(r, f) ≤ ∑_j \overline{N}(r, 1/(f - a_j)) - log r + C` for distinct `a_j : WithTop K`.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries Real Set
open scoped Topology

section SecondMainTheorem

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Pointwise characteristic-zero ramification bound for a finite family of distinct constants
`a : Fin q → K`: at every `z : K`,
`poleOrder (deriv f) z + ∑ j, poleOrder (f - a j)⁻¹ z ≤
  poleOrder f z + poleOrder (deriv f)⁻¹ z +
  (if poleOrder f z = 0 then 0 else 1) + ∑ j, (if poleOrder (f - a j)⁻¹ z = 0 then 0 else 1)`. -/
private theorem pointwise_ramification_bound [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) (z : K) :
    (poleOrder (deriv f) z : ℝ) +
        (∑ j : Fin q, (poleOrder (f - algebraMap K _ (a j))⁻¹ z : ℝ)) ≤
      (poleOrder f z : ℝ) + (poleOrder (deriv f)⁻¹ z : ℝ) +
      ((if poleOrder f z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) +
      ∑ j : Fin q,
        ((if poleOrder (f - algebraMap K _ (a j))⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
  have hpole_f : (poleOrder (deriv f) z : ℝ) ≤
      (poleOrder f z : ℝ) + ((if poleOrder f z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
    exact_mod_cast poleOrder_deriv_le_add_one f z
  have hzero_le :
      (∑ j : Fin q, (poleOrder (f - algebraMap K _ (a j))⁻¹ z : ℝ)) ≤
        (poleOrder (deriv f)⁻¹ z : ℝ) +
          ∑ j : Fin q,
            ((if poleOrder (f - algebraMap K _ (a j))⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
    have hatmost : ∀ i j : Fin q,
        0 < poleOrder (f - algebraMap K _ (a i))⁻¹ z →
        0 < poleOrder (f - algebraMap K _ (a j))⁻¹ z → i = j := by
      intro i j hi hj
      by_contra hij
      have hfi : f - algebraMap K _ (a i) ≠ 0 :=
        fun h0 ↦ hf (isConst_def.mpr ⟨a i, sub_eq_zero.mp h0⟩)
      have hfj : f - algebraMap K _ (a j) ≠ 0 :=
        fun h0 ↦ hf (isConst_def.mpr ⟨a j, sub_eq_zero.mp h0⟩)
      have hzi : 0 < zeroOrder (f - algebraMap K _ (a i)) z := by
        simpa [poleOrder_inv] using hi
      have hzj : 0 < zeroOrder (f - algebraMap K _ (a j)) z := by
        simpa [poleOrder_inv] using hj
      have hdivi : 0 < divOrder (f - algebraMap K _ (a i)) z := by
        rw [zeroOrder_def] at hzi; omega
      have hdivj : 0 < divOrder (f - algebraMap K _ (a j)) z := by
        rw [zeroOrder_def] at hzj; omega
      have hdiff_ne : algebraMap K (MeromorphicFun K) (a j - a i) ≠ 0 := by
        rw [ne_eq, ← map_zero (algebraMap K (MeromorphicFun K)), algebraMap_inj]
        exact sub_ne_zero.mpr (fun h ↦ hij (hinj h.symm))
      have heq : (f - algebraMap K _ (a i)) - (f - algebraMap K _ (a j)) =
          algebraMap K (MeromorphicFun K) (a j - a i) := by
        rw [map_sub]; ring
      have hmin := divOrder_sub_ge hfi hfj (heq ▸ hdiff_ne) z
      rw [heq, divOrder_algebraMap] at hmin
      omega
    by_cases hex : ∃ j₀ : Fin q, 0 < poleOrder (f - algebraMap K _ (a j₀))⁻¹ z
    · obtain ⟨j₀, hj₀⟩ := hex
      have hother : ∀ j : Fin q, j ≠ j₀ → poleOrder (f - algebraMap K _ (a j))⁻¹ z = 0 := by
        intro j hj
        by_contra hne
        exact hj (hatmost j j₀ (Nat.pos_of_ne_zero hne) hj₀)
      have hsumL : (∑ j : Fin q, (poleOrder (f - algebraMap K _ (a j))⁻¹ z : ℝ)) =
          (poleOrder (f - algebraMap K _ (a j₀))⁻¹ z : ℝ) := by
        rw [Finset.sum_eq_single j₀]
        · intro j _ hj; simp [hother j hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hsumR : (∑ j : Fin q,
            ((if poleOrder (f - algebraMap K _ (a j))⁻¹ z = 0 then (0 : ℕ) else 1 : ℕ) : ℝ)) =
          1 := by
        rw [Finset.sum_eq_single j₀]
        · rw [ite_eq_right hj₀.ne']; simp
        · intro j _ hj; simp [hother j hj]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      rw [hsumL, hsumR]
      have hzj₀ : 0 < zeroOrder (f - algebraMap K _ (a j₀)) z := by
        simpa [poleOrder_inv] using hj₀
      have hderiv_ord := (zeroOrder_deriv_of_pos hzj₀).1
      rw [deriv_sub_algebraMap] at hderiv_ord
      have hinv_df : poleOrder (deriv f)⁻¹ z = zeroOrder (deriv f) z := poleOrder_inv _ z
      have hinv_j₀ : poleOrder (f - algebraMap K _ (a j₀))⁻¹ z =
          zeroOrder (f - algebraMap K _ (a j₀)) z := poleOrder_inv _ z
      rw [hinv_df, hderiv_ord, hinv_j₀]
      have h1 : zeroOrder (f - algebraMap K _ (a j₀)) z ≤
          (zeroOrder (f - algebraMap K _ (a j₀)) z - 1) + 1 := by omega
      exact_mod_cast h1
    · push Not at hex
      have h0 : ∀ j : Fin q, poleOrder (f - algebraMap K _ (a j))⁻¹ z = 0 := fun j ↦
        Nat.eq_zero_of_le_zero (hex j)
      simp only [h0, Nat.cast_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
      exact Nat.cast_nonneg _
  linarith

/-- Integrated ramification inequality for distinct finite constants `a : Fin q → K` and `r ≥ 1`:
`N(r, f') + ∑ j, N(r, 1/(f - a j)) ≤
  N(r, f) + N(r, 1/f') + \overline{N}(r, f) + ∑ j, \overline{N}(r, 1/(f - a j))`. -/
private theorem ramification_valence_bound [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {r : ℝ} (hr : 1 ≤ r) :
    valence (deriv f) r + (∑ j : Fin q, valence (f - algebraMap K _ (a j))⁻¹ r) ≤
      valence f r + valence (deriv f)⁻¹ r + reducedValence f r +
        ∑ j : Fin q, reducedValence (f - algebraMap K _ (a j))⁻¹ r := by
  let s : Finset (Option (Fin q)) := Finset.univ
  let t : Finset (Fin 3 ⊕ Fin q) := Finset.univ
  let u : Option (Fin q) → MeromorphicFun K
    | none => deriv f
    | some j => (f - algebraMap K _ (a j))⁻¹
  let v : Fin 3 ⊕ Fin q → ℕ → ℕ
    | Sum.inl 0 => id
    | Sum.inl 1 => id
    | Sum.inl 2 => fun m ↦ if m = 0 then 0 else 1
    | Sum.inr _ => fun m ↦ if m = 0 then 0 else 1
  let g : Fin 3 ⊕ Fin q → MeromorphicFun K
    | Sum.inl 0 => f
    | Sum.inl 1 => (deriv f)⁻¹
    | Sum.inl 2 => f
    | Sum.inr j => (f - algebraMap K _ (a j))⁻¹
  have h := sum_weightedValence_le_of_pointwise s t (fun _ ↦ 1) (fun _ ↦ id) u
    (fun _ ↦ 1) v g (fun _ _ ↦ rfl)
    (fun x _ ↦ by
      rcases x with i | j
      · fin_cases i <;> simp [v]
      · simp [v])
    (fun z ↦ by
      simp only [s, t, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_three, one_mul,
        id_eq, u, v, g]
      linarith [pointwise_ramification_bound a hinj hf z]) hr
  simp only [s, t, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_three, one_mul, u, v, g,
    ← valence_def, ← reducedValence_def] at h
  linarith

omit [CompleteSpace K] [IsAlgClosed K] in
/-- Sharp ultrametric proximity bound for distinct finite constants `a : Fin q → K`:
there exists `C : ℝ` such that for all `r ≥ 1`,
`∑ j, m(r, 1/(f - a j)) ≤ m(r, f) - log |f'|_r - log r + C`. -/
private theorem sum_proximity_le_proximity_sub_log_deriv {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) (hdf : deriv f ≠ 0) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r →
      (∑ j : Fin q, proximity (f - algebraMap K _ (a j))⁻¹ r) ≤
        proximity f r - Real.log (gaussNorm (deriv f) r) - Real.log r + C := by
  classical
  let pairs : Finset (Fin q × Fin q) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let δ : ℝ :=
    if hne : pairs.Nonempty then min 1 (pairs.inf' hne fun p ↦ ‖a p.1 - a p.2‖) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hne' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hne' (hinj h)))
    · exact zero_lt_one
  have hδ_le_one : δ ≤ 1 := by
    dsimp only [δ]
    split_ifs <;> simp
  have hδ_le_dist : ∀ i j : Fin q, i ≠ j → δ ≤ ‖a i - a j‖ := by
    intro i j hij
    have hp : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hne : pairs.Nonempty := ⟨(i, j), hp⟩
    dsimp only [δ]
    rw [dite_eq_left hne]
    exact (min_le_right _ _).trans
      (Finset.inf'_le (f := fun p : Fin q × Fin q ↦ ‖a p.1 - a p.2‖) hp)
  have hlog_inv_δ : 0 ≤ Real.posLog δ⁻¹ := Real.posLog_nonneg
  refine ⟨(q : ℝ) * Real.posLog δ⁻¹, fun {r} hr ↦ ?_⟩
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hf_ne : f ≠ 0 := by rintro rfl; exact hf isConst_zero
  have hprox_ge_δ : ∀ j : Fin q, δ ≤ gaussNorm (f - algebraMap K _ (a j)) r →
      proximity (f - algebraMap K _ (a j))⁻¹ r ≤ Real.posLog δ⁻¹ := by
    intro j hj
    rw [proximity_def, gaussNorm_inv _ hrpos]
    have hinv_le : (gaussNorm (f - algebraMap K _ (a j)) r)⁻¹ ≤ δ⁻¹ :=
      inv_anti₀ hδ_pos hj
    have hnn : 0 ≤ (gaussNorm (f - algebraMap K (MeromorphicFun K) (a j)) r)⁻¹ :=
      inv_nonneg.mpr (gaussNorm_nonneg _ r)
    exact Real.posLog_le_posLog (by linarith) hinv_le
  by_cases hex : ∃ i₀ : Fin q, gaussNorm (f - algebraMap K _ (a i₀)) r < δ
  · obtain ⟨i₀, hi₀⟩ := hex
    have hfi₀ : f - algebraMap K _ (a i₀) ≠ 0 :=
      fun h0 ↦ hf (isConst_def.mpr ⟨a i₀, sub_eq_zero.mp h0⟩)
    have hother : ∀ j : Fin q, j ≠ i₀ → δ ≤ gaussNorm (f - algebraMap K _ (a j)) r := by
      intro j hj
      have hdist : δ ≤ gaussNorm (algebraMap K (MeromorphicFun K) (a j - a i₀)) r := by
        rw [gaussNorm_algebraMap _ hrpos]
        exact hδ_le_dist j i₀ hj
      have heq : algebraMap K (MeromorphicFun K) (a j - a i₀) =
          (f - algebraMap K _ (a i₀)) - (f - algebraMap K _ (a j)) := by
        rw [map_sub]; ring
      have htri := gaussNorm_sub_le (f - algebraMap K _ (a i₀)) (f - algebraMap K _ (a j)) hrpos
      rw [← heq] at htri
      rcases le_max_iff.mp (hdist.trans htri) with h | h
      · exact absurd (h.trans_lt hi₀) (lt_irrefl _)
      · exact h
    have hsplit : (∑ j : Fin q, proximity (f - algebraMap K _ (a j))⁻¹ r) =
        proximity (f - algebraMap K _ (a i₀))⁻¹ r +
          ∑ j ∈ Finset.univ.erase i₀, proximity (f - algebraMap K _ (a j))⁻¹ r :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have hsum_rest :
        (∑ j ∈ Finset.univ.erase i₀, proximity (f - algebraMap K _ (a j))⁻¹ r) ≤
          (q : ℝ) * Real.posLog δ⁻¹ := by
      calc (∑ j ∈ Finset.univ.erase i₀, proximity (f - algebraMap K _ (a j))⁻¹ r)
          ≤ ∑ _ ∈ Finset.univ.erase i₀, Real.posLog δ⁻¹ :=
            Finset.sum_le_sum fun j hj ↦ hprox_ge_δ j (hother j (Finset.ne_of_mem_erase hj))
        _ = ((Finset.univ.erase i₀).card : ℝ) * Real.posLog δ⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (q : ℝ) * Real.posLog δ⁻¹ := by
            gcongr
            have hcard : (Finset.univ.erase i₀).card ≤ (Finset.univ : Finset (Fin q)).card :=
              Finset.card_le_card (Finset.erase_subset _ _)
            simp
    have hi₀_bound : proximity (f - algebraMap K _ (a i₀))⁻¹ r ≤
        -Real.log (gaussNorm (deriv f) r) - Real.log r := by
      have hgn_pos : 0 < gaussNorm (f - algebraMap K _ (a i₀)) r := gaussNorm_pos hfi₀ hrpos
      have hgn_lt1 : gaussNorm (f - algebraMap K _ (a i₀)) r < 1 := hi₀.trans_le hδ_le_one
      have hinv_ge1 : 1 ≤ (gaussNorm (f - algebraMap K _ (a i₀)) r)⁻¹ :=
        (one_le_inv₀ hgn_pos).mpr hgn_lt1.le
      rw [proximity_def, gaussNorm_inv _ hrpos,
        Real.posLog_eq_log (by rw [abs_of_pos (inv_pos.mpr hgn_pos)]; exact hinv_ge1),
        Real.log_inv]
      have hldl := gaussNorm_deriv_div_le hfi₀ hrpos
      rw [deriv_sub_algebraMap, gaussNorm_div _ _ hrpos, div_le_iff₀ hgn_pos] at hldl
      have hlog := Real.log_le_log (gaussNorm_pos hdf hrpos) hldl
      rw [Real.log_mul (inv_pos.mpr hrpos).ne' hgn_pos.ne', Real.log_inv] at hlog
      linarith
    rw [hsplit]
    linarith [proximity_nonneg f r]
  · push Not at hex
    have hsum_all :
        (∑ j : Fin q, proximity (f - algebraMap K _ (a j))⁻¹ r) ≤ (q : ℝ) * Real.posLog δ⁻¹ := by
      calc (∑ j : Fin q, proximity (f - algebraMap K _ (a j))⁻¹ r)
          ≤ ∑ _ : Fin q, Real.posLog δ⁻¹ :=
            Finset.sum_le_sum fun j _ ↦ hprox_ge_δ j (hex j)
        _ = (q : ℝ) * Real.posLog δ⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hldl := gaussNorm_deriv_div_le hf_ne hrpos
    have hgnf_pos : 0 < gaussNorm f r := gaussNorm_pos hf_ne hrpos
    rw [gaussNorm_div _ _ hrpos, div_le_iff₀ hgnf_pos] at hldl
    have hlog := Real.log_le_log (gaussNorm_pos hdf hrpos) hldl
    rw [Real.log_mul (inv_pos.mpr hrpos).ne' hgnf_pos.ne', Real.log_inv] at hlog
    have hlog_le_m : Real.log (gaussNorm f r) ≤ proximity f r := by
      rw [proximity_def, Real.posLog_apply]
      exact le_max_right _ _
    linarith

/-- **Non-Archimedean Second Main Theorem for finite constants (with pole term)**:
in characteristic zero, for any nonconstant `f : MeromorphicFun K` and `q` distinct constants
`a : Fin q → K`, there exists `C : ℝ` such that for all `r ≥ 1`,
`(q - 1) * T(r, f) ≤ \overline{N}(r, f) + ∑ j, \overline{N}(r, 1/(f - a j)) - log r + C`. -/
theorem second_main_theorem_finite_with_pole [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r →
      ((q : ℝ) - 1) * characteristic f r ≤
        reducedValence f r + (∑ j : Fin q, reducedValence (f - algebraMap K _ (a j))⁻¹ r) -
          Real.log r + C := by
  have hdf : deriv f ≠ 0 := fun hd0 ↦ hf ((deriv_eq_zero_iff f).mp hd0)
  obtain ⟨C₁, hprox⟩ := sum_proximity_le_proximity_sub_log_deriv a hinj hf hdf
  obtain ⟨C₂, hPJ⟩ := poisson_jensen hdf
  have hfmt_ex : ∀ j : Fin q, ∃ C : ℝ, ∀ {r : ℝ}, 0 < r →
      |characteristic (f - algebraMap K _ (a j))⁻¹ r - characteristic f r| ≤ C := fun j ↦
    exists_characteristic_sub_algebraMap_inv_sub_le (fun h0 ↦ hf (isConst_def.mpr ⟨a j, h0⟩))
  choose C_fmt hC_fmt using hfmt_ex
  refine ⟨C₁ - C₂ + ∑ j : Fin q, C_fmt j, fun {r} hr ↦ ?_⟩
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hsum_fmt : (q : ℝ) * characteristic f r ≤
      (∑ j : Fin q, characteristic (f - algebraMap K _ (a j))⁻¹ r) + ∑ j : Fin q, C_fmt j := by
    have hqT : (q : ℝ) * characteristic f r = ∑ _ : Fin q, characteristic f r := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hqT, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs := (abs_le.mp (hC_fmt j hrpos)).1
    linarith
  have hsum_char :
      (∑ j : Fin q, characteristic (f - algebraMap K _ (a j))⁻¹ r) =
        (∑ j : Fin q, proximity (f - algebraMap K _ (a j))⁻¹ r) +
        (∑ j : Fin q, valence (f - algebraMap K _ (a j))⁻¹ r) := by
    simp only [characteristic_def, Finset.sum_add_distrib]
  have h1 := hprox hr
  have h2 := hPJ hrpos
  have h3 := ramification_valence_bound a hinj hf hr
  have hTf : characteristic f r = proximity f r + valence f r := characteristic_def f r
  linarith

/-- **Non-Archimedean Second Main Theorem for finite constants**:
in characteristic zero, for any nonconstant `f : MeromorphicFun K` and `q` distinct constants
`a : Fin q → K`, there exists `C : ℝ` such that for all `r ≥ 1`,
`(q - 2) * T(r, f) ≤ ∑ j, \overline{N}(r, 1/(f - a j)) - log r + C`. -/
theorem second_main_theorem_finite [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r →
      ((q : ℝ) - 2) * characteristic f r ≤
        (∑ j : Fin q, reducedValence (f - algebraMap K _ (a j))⁻¹ r) - Real.log r + C := by
  obtain ⟨C, hC⟩ := second_main_theorem_finite_with_pole a hinj hf
  refine ⟨C, fun {r} hr ↦ ?_⟩
  have h1 := hC hr
  have h2 := reducedValence_le_characteristic f hr
  linarith

/-- **Non-Archimedean Second Main Theorem for projective constant targets (including `∞`)**:
in characteristic zero, for any nonconstant `f : MeromorphicFun K` and `q` distinct targets
`a : Fin q → WithTop K`, there exists `C : ℝ` such that for all `r ≥ 1`,
`(q - 2) * T(r, f) ≤
  ∑ j, targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r - log r + C`.
-/
theorem second_main_theorem_withTop [CharZero K] {q : ℕ} (a : Fin q → WithTop K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r →
      ((q : ℝ) - 2) * characteristic f r ≤
        (∑ j : Fin q,
          targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r) -
          Real.log r + C := by
  classical
  by_cases htop : ∃ j₀ : Fin q, a j₀ = ⊤
  · obtain ⟨j₀, hj₀⟩ := htop
    have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact Fin.elim0 j₀)
    let e : Fin (q - 1) ≃ {j : Fin q // j ≠ j₀} := by
      have hcard : Fintype.card {j : Fin q // j ≠ j₀} = q - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      exact (Fintype.equivFinOfCardEq hcard).symm
    have hfin_ne : ∀ i : Fin (q - 1), a (e i).val ≠ ⊤ := fun i h ↦
      (e i).property (hinj (h.trans hj₀.symm))
    let b : Fin (q - 1) → K := fun i ↦ (a (e i).val).untop (hfin_ne i)
    have hbinj : Function.Injective b := by
      intro i₁ i₂ h
      have ha : a (e i₁).val = a (e i₂).val := by
        rw [← WithTop.coe_untop (a (e i₁).val) (hfin_ne i₁),
          ← WithTop.coe_untop (a (e i₂).val) (hfin_ne i₂)]
        exact congrArg (fun x : K ↦ (x : WithTop K)) h
      exact e.injective (Subtype.ext (hinj ha))
    obtain ⟨C, hC⟩ := second_main_theorem_finite_with_pole b hbinj hf
    refine ⟨C, fun {r} hr ↦ ?_⟩
    have h1 := hC hr
    have hqcast : ((q - 1 : ℕ) : ℝ) - 1 = (q : ℝ) - 2 := by
      rw [Nat.cast_sub hq_pos, Nat.cast_one]
      ring
    rw [hqcast] at h1
    have hsum_eq :
        (∑ j : Fin q,
          targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r) =
        reducedValence f r +
          ∑ i : Fin (q - 1), reducedValence (f - algebraMap K _ (b i))⁻¹ r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have htop_term :
          targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j₀)) r =
            reducedValence f r := by
        rw [hj₀]
        simp
      rw [htop_term]
      congr 1
      refine Finset.sum_bij (fun (j : Fin q) (hj : j ∈ Finset.univ.erase j₀) ↦
          e.symm ⟨j, Finset.ne_of_mem_erase hj⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have := congrArg Subtype.val (e.symm.injective heq)
          simpa using this)
        (fun i _ ↦ ⟨(e i).val, Finset.mem_erase.mpr ⟨(e i).property, Finset.mem_univ _⟩, by simp⟩)
        (fun j hj ↦ ?_)
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hb_eq : (b (e.symm ⟨j, hne⟩) : WithTop K) = a j := by
        dsimp only [b]
        simp [WithTop.coe_untop]
      rw [← hb_eq]
      simp
    rw [hsum_eq]
    exact h1
  · push Not at htop
    let b : Fin q → K := fun j ↦ (a j).untop (htop j)
    have hbinj : Function.Injective b := by
      intro j₁ j₂ h
      have ha : a j₁ = a j₂ := by
        rw [← WithTop.coe_untop (a j₁) (htop j₁), ← WithTop.coe_untop (a j₂) (htop j₂)]
        exact congrArg (fun x : K ↦ (x : WithTop K)) h
      exact hinj ha
    obtain ⟨C, hC⟩ := second_main_theorem_finite b hbinj hf
    refine ⟨C, fun {r} hr ↦ ?_⟩
    have hsum_eq :
        (∑ j : Fin q,
          targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r) =
        ∑ j : Fin q, reducedValence (f - algebraMap K _ (b j))⁻¹ r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hb_eq : (b j : WithTop K) = a j := WithTop.coe_untop (a j) (htop j)
      rw [← hb_eq]
      simp
    rw [hsum_eq]
    exact hC hr

/-- `O(1)`-form of the Second Main Theorem for finite constant targets:
`∃ E, E =O[atTop] 1 ∧
  ∀ᶠ r in atTop, (q - 2) * T(r, f) ≤ ∑ j, \overline{N}(r, 1/(f - a j)) - log r + E r`. -/
theorem second_main_theorem_finite_isBigO [CharZero K] {q : ℕ} (a : Fin q → K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ E : ℝ → ℝ, E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 2) * characteristic f r ≤
          (∑ j : Fin q, reducedValence (f - algebraMap K _ (a j))⁻¹ r) - Real.log r + E r := by
  obtain ⟨C, hC⟩ := second_main_theorem_finite a hinj hf
  refine ⟨fun _ ↦ C, Asymptotics.IsBigO.of_bound |C| (Eventually.of_forall fun _ ↦ by simp), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  exact hC hr

/-- `O(1)`-form of the Second Main Theorem for projective constant targets (including `∞`). -/
theorem second_main_theorem_withTop_isBigO [CharZero K] {q : ℕ} (a : Fin q → WithTop K)
    (hinj : Function.Injective a) {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ E : ℝ → ℝ, E =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ∀ᶠ r in atTop,
        ((q : ℝ) - 2) * characteristic f r ≤
          (∑ j : Fin q,
            targetReducedValence f (WithTop.map (algebraMap K (MeromorphicFun K)) (a j)) r) -
            Real.log r + E r := by
  obtain ⟨C, hC⟩ := second_main_theorem_withTop a hinj hf
  refine ⟨fun _ ↦ C, Asymptotics.IsBigO.of_bound |C| (Eventually.of_forall fun _ ↦ by simp), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  exact hC hr

end SecondMainTheorem

end PaperLib.NonarchimedeanNevanlinna
