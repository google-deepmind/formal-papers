module

public import PaperLib.Probability.SkorokhodSpace.Compactness
public import Mathlib.Probability.Independence.Basic

/-!
# Tightness of Monotone Random Walks in Skorokhod Space $\mathcal{D}[0, 1]$

This module establishes modulus bounds and Prokhorov tightness criteria for flat-right
piecewise-constant embeddings `ProbabilityTheory.flatRightInterpD01` of nondecreasing sequences
and partial sums of non-negative independent random variables in `ProbabilityTheory.SkorokhodD01`.

## Main declarations

- `ProbabilityTheory.skorokhodStepModulus_flatRightInterpD01_eq_zero_of_lt`: vanishing of the
  $\delta$-sparse step-partition modulus of `flatRightInterpD01 f m` when $\delta < 1 / (2m)$
  (or $\delta < 1$ for $m = 0$).
- `ProbabilityTheory.skorokhodModulus3_flatRightInterpD01_le_of_monotone`: bound on Billingsley's
  three-point modulus $w''(\Phi_m(f), 3\delta)$ for nondecreasing sequences with small-increment
  sum at most $M$ and separated large increments exceeding $a$.
- `ProbabilityTheory.skorokhodStepModulus_flatRightInterpD01_le_of_monotone`: bound
  $w'(\Phi_m(f), \delta) \le 4M$ under the additional left- and right-boundary large-jump
  exclusions.
- `ProbabilityTheory.isTightMeasureSet_flatRightInterpD01_of_nonneg_indep`: tightness in
  $\mathcal{D}[0, 1]$ of laws of flat-right partial-sum processes of non-negative independent
  triangular arrays satisfying endpoint tightness, small-jump $L^1$ control, and $O(1 / m_n)$
  large-jump tail bounds.
- `ProbabilityTheory.exists_isTightMeasureSet_flatRightInterpD01_nonneg_indep`: non-vacuity witness
  for `isTightMeasureSet_flatRightInterpD01_of_nonneg_indep` via pure-jump Bernoulli triangular
  arrays on `Fin (n + 1) → Bool` with step counts $m_n = n + 1$ and jump probability $1 / (n + 1)$.

## References

* Mohamedou Ould-Haye, Anne Philippe, *Asymptotics for irregularly observed long memory
  processes*, arXiv:2409.09498 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal unitInterval

private lemma flatRightInterpD01_zero_scale (f : ℕ → ℝ) :
    flatRightInterpD01 f 0 = SkorokhodD01.const (f 0) := by
  ext t
  simp [flatRightInterpD01_apply]

/-- For $\delta \in \mathbb{R}$ strictly below $1 / (2m)$ (or below $1$ when $m = 0$), the
$\delta$-sparse step-partition modulus of `flatRightInterpD01 f m` vanishes identically. -/
theorem skorokhodStepModulus_flatRightInterpD01_eq_zero_of_lt (f : ℕ → ℝ) (m : ℕ) {δ : ℝ}
    (hδm : m = 0 ∧ δ < 1 ∨ 0 < m ∧ δ < 1 / (2 * (m : ℝ))) :
    skorokhodStepModulus (flatRightInterpD01 f m) δ = 0 := by
  rcases hδm with ⟨rfl, _⟩ | ⟨hm, hδm⟩
  · rw [flatRightInterpD01_zero_scale, skorokhodStepModulus_const]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    let t : Fin (k + 2) → I := fun i ↦
      ⟨(i : ℝ) / ((k + 1 : ℕ) : ℝ),
        unitInterval.div_mem (Nat.cast_nonneg i) (Nat.cast_nonneg (k + 1))
          (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))⟩
    refine le_antisymm ?_ (skorokhodStepModulus_nonneg _ δ)
    refine skorokhodStepModulus_le_of_partition (k := k) (t := t) le_rfl
      (Subtype.ext (by simp [t]))
      (Subtype.ext (by
        change ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) = 1
        exact div_self hm_pos.ne'))
      (fun j ↦ ?_) (fun j u v hu1 hu2 hv1 hv2 ↦ ?_)
    · have hgap : (t j.succ : ℝ) - (t j.castSucc : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
        simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [hgap]
      have hhalf : 1 / (2 * ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) := by
        gcongr
        linarith
      exact hδm.trans hhalf
    · have hfloor : ∀ s : I, t j.castSucc ≤ s → s < t j.succ →
          ⌊((k + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ = j.val := fun s hs1 hs2 ↦ by
        rw [Nat.floor_eq_iff (mul_nonneg hm_pos.le s.property.1)]
        refine ⟨?_, ?_⟩
        · rw [mul_comm]
          exact (div_le_iff₀ hm_pos).mp hs1
        · rw [mul_comm]
          refine (lt_div_iff₀ hm_pos).mp ?_
          have hs2' : (s : ℝ) < (t j.succ : ℝ) := Subtype.coe_lt_coe.mpr hs2
          simpa [t, Fin.val_succ, Nat.cast_add, Nat.cast_one] using hs2'
      rw [flatRightInterpD01_apply, flatRightInterpD01_apply,
        hfloor u hu1 hu2, hfloor v hv1 hv2, sub_self, abs_zero]

private lemma sub_eq_sum_Ico_succ (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) :
    f v - f u = ∑ k ∈ Finset.Ico u v, (f (k + 1) - f k) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    rw [Finset.sum_Ico_succ_top huv, ← ih]
    ring

private lemma abs_sub_le_of_monotone_no_large_step (f : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ k < m, f k ≤ f (k + 1)) {a M : ℝ}
    (hsmall : ∑ k ∈ Finset.range m, (if f (k + 1) - f k ≤ a then f (k + 1) - f k else 0) ≤ M)
    {u v : ℕ} (huv : u ≤ v) (hvm : v ≤ m)
    (hno : ∀ k ∈ Finset.Ico u v, ¬ (a < f (k + 1) - f k)) :
    |f v - f u| ≤ M := by
  have hdiff_nonneg : 0 ≤ f v - f u := by
    rw [sub_eq_sum_Ico_succ f huv]
    refine Finset.sum_nonneg fun k hk ↦ ?_
    exact sub_nonneg.mpr (hmono k ((Finset.mem_Ico.mp hk).2.trans_le hvm))
  rw [abs_of_nonneg hdiff_nonneg, sub_eq_sum_Ico_succ f huv]
  have heq : ∑ k ∈ Finset.Ico u v, (f (k + 1) - f k) =
      ∑ k ∈ Finset.Ico u v, (if f (k + 1) - f k ≤ a then f (k + 1) - f k else 0) :=
    Finset.sum_congr rfl fun k hk ↦
      (ite_eq_left_iff.mpr fun hgt ↦ absurd (not_lt.mp (hno k hk)) hgt).symm
  rw [heq]
  have hsub : Finset.Ico u v ⊆ Finset.range m := fun k hk ↦
    Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hvm)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ ↦ ?_).trans hsmall
  split_ifs
  · exact sub_nonneg.mpr (hmono k (Finset.mem_range.mp hk))
  · exact le_rfl

private lemma floor_mul_sub_le_floor_add_one (m : ℕ) {t₁ t₂ : I} (h12 : t₁ ≤ t₂)
    {r : ℝ} (hr : (t₂ : ℝ) - (t₁ : ℝ) ≤ r) :
    ⌊(m : ℝ) * (t₂ : ℝ)⌋₊ - ⌊(m : ℝ) * (t₁ : ℝ)⌋₊ ≤ ⌊r * (m : ℝ)⌋₊ + 1 := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hr_nonneg : 0 ≤ r := (sub_nonneg.mpr (show (t₁ : ℝ) ≤ (t₂ : ℝ) from h12)).trans hr
  have hfl_le : ⌊(m : ℝ) * (t₁ : ℝ)⌋₊ ≤ ⌊(m : ℝ) * (t₂ : ℝ)⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left h12 hm_nonneg)
  have h1 : (⌊(m : ℝ) * (t₂ : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) * (t₂ : ℝ) :=
    Nat.floor_le (mul_nonneg hm_nonneg t₂.property.1)
  have h2 : (m : ℝ) * (t₁ : ℝ) < (⌊(m : ℝ) * (t₁ : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h3 : r * (m : ℝ) < (⌊r * (m : ℝ)⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h4 : (m : ℝ) * ((t₂ : ℝ) - (t₁ : ℝ)) ≤ r * (m : ℝ) := by
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left hr hm_nonneg
  have hcast : ((⌊(m : ℝ) * (t₂ : ℝ)⌋₊ - ⌊(m : ℝ) * (t₁ : ℝ)⌋₊ : ℕ) : ℝ) <
      ((⌊r * (m : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hfl_le, Nat.cast_add, Nat.cast_ofNat]
    linarith
  exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hcast)

private lemma floor_mul_le_self_of_unitInterval (m : ℕ) (t : I) :
    ⌊(m : ℝ) * (t : ℝ)⌋₊ ≤ m :=
  Nat.floor_le_of_le (by simpa using mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg m))

/-- Bound on Billingsley's three-point modulus $w''(\Phi_m(f), 3\delta)$ for a nondecreasing
sequence $f$ whose increments bounded by $a$ sum to at most $M$ and whose increments strictly
exceeding $a$ are separated by more than $\lfloor 3 \delta m \rfloor_+ + 1$ steps. -/
theorem skorokhodModulus3_flatRightInterpD01_le_of_monotone (f : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ k < m, f k ≤ f (k + 1)) {a M δ : ℝ} (hM : 0 ≤ M)
    (hsmall : ∑ k ∈ Finset.range m, (if f (k + 1) - f k ≤ a then f (k + 1) - f k else 0) ≤ M)
    (hsep : ∀ k₁ < m, ∀ k₂ < m, k₁ < k₂ → k₂ - k₁ ≤ ⌊3 * δ * (m : ℝ)⌋₊ + 1 →
      ¬ (a < f (k₁ + 1) - f k₁ ∧ a < f (k₂ + 1) - f k₂)) :
    skorokhodModulus3 (flatRightInterpD01 f m) (3 * δ) ≤ M := by
  refine skorokhodModulus3_le hM fun t₁ t t₂ h1 h2 hδ ↦ ?_
  simp only [flatRightInterpD01_apply]
  set i₁ := ⌊(m : ℝ) * (t₁ : ℝ)⌋₊
  set i := ⌊(m : ℝ) * (t : ℝ)⌋₊
  set i₂ := ⌊(m : ℝ) * (t₂ : ℝ)⌋₊
  have hi₁_le : i₁ ≤ i := Nat.floor_mono (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m))
  have hi_le : i ≤ i₂ := Nat.floor_mono (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m))
  have hi₂_le : i₂ ≤ m := floor_mul_le_self_of_unitInterval m t₂
  have hspan : i₂ - i₁ ≤ ⌊3 * δ * (m : ℝ)⌋₊ + 1 :=
    floor_mul_sub_le_floor_add_one m (h1.trans h2) hδ
  by_contra! hgt
  obtain ⟨hgt1, hgt2⟩ := lt_min_iff.mp hgt
  have hex1 : ∃ k₁ ∈ Finset.Ico i₁ i, a < f (k₁ + 1) - f k₁ := by
    by_contra! hno
    exact not_lt_of_ge
      (abs_sub_le_of_monotone_no_large_step f m hmono hsmall hi₁_le (hi_le.trans hi₂_le)
        fun k hk ↦ not_lt.mpr (hno k hk)) hgt1
  have hex2 : ∃ k₂ ∈ Finset.Ico i i₂, a < f (k₂ + 1) - f k₂ := by
    by_contra! hno
    exact not_lt_of_ge
      (abs_sub_le_of_monotone_no_large_step f m hmono hsmall hi_le hi₂_le
        fun k hk ↦ not_lt.mpr (hno k hk)) hgt2
  rcases hex1 with ⟨k₁, hk₁, hk₁_gt⟩
  rcases hex2 with ⟨k₂, hk₂, hk₂_gt⟩
  rcases Finset.mem_Ico.mp hk₁ with ⟨hi₁_k₁, hk₁_i⟩
  rcases Finset.mem_Ico.mp hk₂ with ⟨hi_k₂, hk₂_i₂⟩
  exact hsep k₁ (hk₁_i.trans_le (hi_le.trans hi₂_le)) k₂ (hk₂_i₂.trans_le hi₂_le)
    (hk₁_i.trans_le hi_k₂) (by omega) ⟨hk₁_gt, hk₂_gt⟩

/-- Bound $w'(\Phi_m(f), \delta) \le 4M$ for the $\delta$-sparse step-partition modulus of a
nondecreasing sequence under small-increment sum control, separation of large jumps by more than
$\lfloor 4 \delta m \rfloor_+ + 1$ steps, and absence of large jumps near the endpoints. -/
theorem skorokhodStepModulus_flatRightInterpD01_le_of_monotone (f : ℕ → ℝ) (m : ℕ)
    (hmono : ∀ k < m, f k ≤ f (k + 1)) {a M δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hM : 0 ≤ M)
    (hsmall : ∑ k ∈ Finset.range m, (if f (k + 1) - f k ≤ a then f (k + 1) - f k else 0) ≤ M)
    (hsep : ∀ k₁ < m, ∀ k₂ < m, k₁ < k₂ → k₂ - k₁ ≤ ⌊4 * δ * (m : ℝ)⌋₊ + 1 →
      ¬ (a < f (k₁ + 1) - f k₁ ∧ a < f (k₂ + 1) - f k₂))
    (hleft : ∀ k < min m (⌊2 * δ * (m : ℝ)⌋₊ + 1), ¬ (a < f (k + 1) - f k))
    (hright : ∀ k ∈ Finset.Ico (m - (⌊4 * δ * (m : ℝ)⌋₊ + 1)) m, ¬ (a < f (k + 1) - f k)) :
    skorokhodStepModulus (flatRightInterpD01 f m) δ ≤ 4 * M := by
  refine skorokhodStepModulus_le_of_skorokhodModulus3 (flatRightInterpD01 f m) hδ0 hδ4 hM ?_ ?_ ?_
  · refine skorokhodModulus3_flatRightInterpD01_le_of_monotone f m hmono hM hsmall ?_
    intro k₁ hk₁ k₂ hk₂ hk₁₂ hdiff
    have hfl34 : ⌊3 * δ * (m : ℝ)⌋₊ ≤ ⌊4 * δ * (m : ℝ)⌋₊ :=
      Nat.floor_mono (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    exact hsep k₁ hk₁ k₂ hk₂ hk₁₂ (hdiff.trans (Nat.add_le_add_right hfl34 1))
  · intro s hs
    rw [flatRightInterpD01_zero, flatRightInterpD01_apply]
    set i := ⌊(m : ℝ) * (s : ℝ)⌋₊
    have hi_le_m : i ≤ m := floor_mul_le_self_of_unitInterval m s
    have hi_le_span : i ≤ ⌊2 * δ * (m : ℝ)⌋₊ + 1 := by
      simpa using floor_mul_sub_le_floor_add_one m (unitInterval.nonneg' (t := s))
        (by simpa using hs.le)
    refine abs_sub_le_of_monotone_no_large_step f m hmono hsmall (Nat.zero_le i) hi_le_m ?_
    intro k hk
    have hk_lt : k < i := (Finset.mem_Ico.mp hk).2
    exact hleft k (lt_min (hk_lt.trans_le hi_le_m) (hk_lt.trans_le hi_le_span))
  · intro s hs1 _
    let t₁ : I := ⟨1 - 4 * δ, by linarith, by linarith⟩
    have ht₁_le_s : t₁ ≤ s := hs1
    rw [flatRightInterpD01_apply, flatRightInterpD01_apply]
    set i₁ := ⌊(m : ℝ) * (t₁ : ℝ)⌋₊
    set i := ⌊(m : ℝ) * (s : ℝ)⌋₊
    have hi₁_le_i : i₁ ≤ i :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left ht₁_le_s (Nat.cast_nonneg m))
    have hi_le_m : i ≤ m := floor_mul_le_self_of_unitInterval m s
    have hm_sub_i₁ : m - i₁ ≤ ⌊4 * δ * (m : ℝ)⌋₊ + 1 := by
      simpa using floor_mul_sub_le_floor_add_one m (unitInterval.le_one' (t := t₁))
        (by change (1 : ℝ) - (1 - 4 * δ) ≤ 4 * δ; linarith)
    refine abs_sub_le_of_monotone_no_large_step f m hmono hsmall hi₁_le_i hi_le_m ?_
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hi₁_k, hk_i⟩
    refine hright k (Finset.mem_Ico.mpr ⟨?_, hk_i.trans_le hi_le_m⟩)
    omega

private noncomputable def closeIndexPairs (m : ℕ) (δ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.range m).biUnion fun j₁ ↦
    (Finset.Ioc j₁ (min (m - 1) (j₁ + ⌊4 * δ * (m : ℝ)⌋₊ + 1))).image fun j₂ ↦ (j₁, j₂)

private lemma mem_closeIndexPairs {m k₁ k₂ : ℕ} {δ : ℝ}
    (hk₂m : k₂ < m) (hk₁₂ : k₁ < k₂) (hdiff : k₂ - k₁ ≤ ⌊4 * δ * (m : ℝ)⌋₊ + 1) :
    (k₁, k₂) ∈ closeIndexPairs m δ := by
  refine Finset.mem_biUnion.mpr ⟨k₁, Finset.mem_range.mpr (hk₁₂.trans hk₂m), ?_⟩
  refine Finset.mem_image.mpr ⟨k₂, Finset.mem_Ioc.mpr ⟨hk₁₂, le_min (by omega) (by omega)⟩, rfl⟩

private lemma fst_lt_snd_of_mem_closeIndexPairs {m : ℕ} {δ : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ closeIndexPairs m δ) : p.1 < p.2 ∧ p.1 < m ∧ p.2 < m := by
  rcases Finset.mem_biUnion.mp hp with ⟨j₁, hj₁, hp'⟩
  rcases Finset.mem_image.mp hp' with ⟨j₂, hj₂, rfl⟩
  rcases Finset.mem_Ioc.mp hj₂ with ⟨hj₁₂, hj₂_le⟩
  have hj₁m : j₁ < m := Finset.mem_range.mp hj₁
  have hj₂m : j₂ < m := by
    have := hj₂_le.trans (min_le_left _ _)
    omega
  exact ⟨hj₁₂, hj₁m, hj₂m⟩

private lemma card_closeIndexPairs_le (m : ℕ) (δ : ℝ) :
    (closeIndexPairs m δ).card ≤ m * (⌊4 * δ * (m : ℝ)⌋₊ + 1) := by
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ j₁ ∈ Finset.range m,
        ((Finset.Ioc j₁ (min (m - 1) (j₁ + ⌊4 * δ * (m : ℝ)⌋₊ + 1))).image
          fun j₂ ↦ (j₁, j₂)).card
      ≤ ∑ _j₁ ∈ Finset.range m, (⌊4 * δ * (m : ℝ)⌋₊ + 1) := by
        refine Finset.sum_le_sum fun j₁ _ ↦ Finset.card_image_le.trans ?_
        rw [Nat.card_Ioc]
        have := min_le_right (m - 1) (j₁ + ⌊4 * δ * (m : ℝ)⌋₊ + 1)
        omega
    _ = m * (⌊4 * δ * (m : ℝ)⌋₊ + 1) := by simp

private lemma measurable_flatRight_partialSum {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {m : ℕ} (hX : ∀ j < m, Measurable (X j)) :
    Measurable (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X j ω) m) := by
  refine measurable_flatRightInterpD01 fun k hk ↦ ?_
  exact Finset.measurable_sum (Finset.range k) fun j hj ↦
    hX j ((Finset.mem_range.mp hj).trans_le hk)

private lemma ofReal_sum_le_sum_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

private lemma div_le_div_of_div_le {a b x : ℝ} (hb : 0 < b) (hx : 0 < x) (h : a / b ≤ x) :
    a / x ≤ b := by
  rw [div_le_iff₀ hx]
  rw [div_le_iff₀ hb] at h
  linarith

private lemma ennreal_mul_div_le_ofReal {A : ℕ} {c m η : ℝ} (hm : 0 < m)
    (hA : (A : ℝ) * (c / m) ≤ η) :
    (A : ℝ≥0∞) * ((ENNReal.ofReal c) / (ENNReal.ofReal m)) ≤ ENNReal.ofReal η := by
  have hcast : (A : ℝ≥0∞) = ENNReal.ofReal (A : ℝ) := (ENNReal.ofReal_natCast A).symm
  rw [hcast, ← ENNReal.ofReal_div_of_pos hm, ← ENNReal.ofReal_mul (Nat.cast_nonneg A)]
  exact ENNReal.ofReal_le_ofReal hA

private lemma ennreal_mul_div_sq_le_ofReal {A : ℕ} {c m η : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hA : (A : ℝ) * ((c / m) * (c / m)) ≤ η) :
    (A : ℝ≥0∞) * (((ENNReal.ofReal c) / (ENNReal.ofReal m)) *
      ((ENNReal.ofReal c) / (ENNReal.ofReal m))) ≤ ENNReal.ofReal η := by
  have hcast : (A : ℝ≥0∞) = ENNReal.ofReal (A : ℝ) := (ENNReal.ofReal_natCast A).symm
  have hdiv : (ENNReal.ofReal c) / (ENNReal.ofReal m) = ENNReal.ofReal (c / m) :=
    (ENNReal.ofReal_div_of_pos hm).symm
  rw [hcast, hdiv, ← ENNReal.ofReal_mul (div_nonneg hc hm.le),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg A)]
  exact ENNReal.ofReal_le_ofReal hA

/-- Tightness in $\mathcal{D}[0, 1]$ of the laws of flat-right partial-sum processes of a
triangular array of non-negative independent random variables, under uniform endpoint tightness,
uniform small-jump $L^1$ control, and $O(1 / m_n)$ large-jump tail bounds. -/
theorem isTightMeasureSet_flatRightInterpD01_of_nonneg_indep
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : (n : ℕ) → ℕ → Ω n → ℝ}
    (hX_meas : ∀ n j, j < m n → Measurable (X n j))
    (hX_nonneg : ∀ n j, j < m n → ∀ᵐ ω ∂P n, 0 ≤ X n j ω)
    (hindep : ∀ n, iIndepFun (X n) (P n))
    (h_end : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, (P n) {ω | M < ∑ j ∈ Finset.range (m n), X n j ω} ≤ η)
    (h_small : ∀ r > 0, ∃ a > 0, ∀ n,
      (∫⁻ ω, ∑ j ∈ Finset.range (m n),
        ENNReal.ofReal (if X n j ω ≤ a then X n j ω else 0) ∂P n) ≤ ENNReal.ofReal r)
    (h_large : ∀ a > 0, ∃ C : ℝ≥0, ∀ n j, j < m n →
      (P n) {ω | a < X n j ω} ≤ (C : ℝ≥0∞) / (m n)) :
    IsTightMeasureSet (Set.range fun n ↦
      (P n).map (fun ω ↦ flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n))) := by
  let W : (n : ℕ) → Ω n → SkorokhodD01 := fun n ω ↦
    flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n)
  have hW_meas : ∀ n, Measurable (W n) := fun n ↦ measurable_flatRight_partialSum (hX_meas n)
  refine isTightMeasureSet_skorokhodD01_of_modulus ?_ ?_
  · intro η hη
    rcases h_end η hη with ⟨M, hM0, hM_end⟩
    refine ⟨M, hM0, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hm_set : MeasurableSet {f : SkorokhodD01 | M < supAbsFunctional f} :=
      (isOpen_Ioi.preimage continuous_supAbsFunctional).measurableSet
    rw [Measure.map_apply (hW_meas n) hm_set]
    have hae_nonneg : ∀ᵐ ω ∂P n, ∀ j ∈ Finset.range (m n), 0 ≤ X n j ω :=
      (eventually_all_finset (Finset.range (m n))).mpr fun j hj ↦
        hX_nonneg n j (Finset.mem_range.mp hj)
    refine (measure_mono_ae ?_).trans (hM_end n)
    filter_upwards [hae_nonneg] with ω hω hsup_gt
    change M < supAbsFunctional (W n ω) at hsup_gt
    rw [supAbsFunctional_flatRightInterpD01] at hsup_gt
    rcases (Finset.lt_sup'_iff _).mp hsup_gt with ⟨k, hk, hk_gt⟩
    have hk_le : k ≤ m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range k, X n j ω :=
      Finset.sum_nonneg fun j hj ↦
        hω j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hk_le))
    have hsum_le : ∑ j ∈ Finset.range k, X n j ω ≤ ∑ j ∈ Finset.range (m n), X n j ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk_le) fun j hj _ ↦ hω j hj
    rw [abs_of_nonneg hsum_nonneg] at hk_gt
    exact hk_gt.trans_le hsum_le
  · intro ε hε η hη
    by_cases hη_top : η = ⊤
    · subst hη_top
      exact ⟨1 / 2, by norm_num, by norm_num, fun _ _ ↦ le_top⟩
    have hη₀ : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    set η₀ := η.toReal
    set M := ε / 8
    have hM0 : 0 < M := by positivity
    set r := M * (η₀ / 4)
    have hr0 : 0 < r := by positivity
    rcases h_small r hr0 with ⟨a, ha, ha_small⟩
    rcases h_large a ha with ⟨C, hC_large⟩
    set c : ℝ := (C : ℝ)
    have hc0 : 0 ≤ c := C.coe_nonneg
    set δ₁ : ℝ := min (1 / 8) (min ((η₀ / 8) / (4 * c ^ 2 + 1)) ((η₀ / 8) / (6 * c + 1)))
    have hδ₁_pos : 0 < δ₁ := by positivity
    have hδ₁_lt4 : δ₁ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ₁_c2 : 4 * δ₁ * c ^ 2 ≤ η₀ / 8 := by
      have h1 : δ₁ ≤ (η₀ / 8) / (4 * c ^ 2 + 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δ₁ * (4 * c ^ 2 + 1) ≤ η₀ / 8 := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    have hδ₁_c1 : 6 * δ₁ * c ≤ η₀ / 8 := by
      have h1 : δ₁ ≤ (η₀ / 8) / (6 * c + 1) :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : δ₁ * (6 * c + 1) ≤ η₀ / 8 := (le_div_iff₀ (by positivity)).mp h1
      nlinarith
    obtain ⟨K, hK⟩ := exists_nat_gt (max 1 (max (c ^ 2 / (η₀ / 8)) (2 * c / (η₀ / 8))))
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hm K
    let B : ℕ := (Finset.range N).sup m
    let δ : ℝ := min δ₁ (1 / (4 * ((B : ℝ) + 1)))
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
    have hδ_lt4 : δ < 1 / 4 := hδ_le_δ₁.trans_lt hδ₁_lt4
    refine ⟨δ, hδ_pos, hδ_lt4.trans (by norm_num), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hm_set : MeasurableSet {f : SkorokhodD01 | ε ≤ skorokhodStepModulus f δ} :=
      (isClosed_skorokhodStepModulus_ge (hδ_lt4.trans (by norm_num)) ε).measurableSet
    rw [Measure.map_apply (hW_meas n) hm_set]
    by_cases hnN : n < N
    · have hmn_le_B : m n ≤ B := Finset.le_sup (Finset.mem_range.mpr hnN)
      have hzero : ∀ ω, skorokhodStepModulus (W n ω) δ = 0 := fun ω ↦ by
        refine skorokhodStepModulus_flatRightInterpD01_eq_zero_of_lt _ (m n) ?_
        rcases Nat.eq_zero_or_pos (m n) with hm0 | hm_pos
        · exact Or.inl ⟨hm0, hδ_lt4.trans (by norm_num)⟩
        · refine Or.inr ⟨hm_pos, (min_le_right _ _).trans_lt ?_⟩
          have hmn_lt : (m n : ℝ) < (B : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_le hmn_le_B
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hemp : {ω | ε ≤ skorokhodStepModulus (W n ω) δ} = ∅ := by
        ext ω
        simp [hzero ω, not_le.mpr hε]
      simp [hemp]
    · push Not at hnN
      have hK_le : K ≤ m n := hN n hnN
      have h1K : ((1 : ℕ) : ℝ) < (K : ℝ) := by
        simpa using (le_max_left (1 : ℝ) _).trans_lt hK
      have hK1 : 1 < K := Nat.cast_lt.mp h1K
      have hm_pos : 0 < m n := lt_of_lt_of_le (Nat.zero_lt_of_lt hK1) hK_le
      have hm_r_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_c2 : c ^ 2 / (m n : ℝ) ≤ η₀ / 8 :=
        div_le_div_of_div_le (by positivity) hm_r_pos
          (((le_max_left (c ^ 2 / (η₀ / 8)) (2 * c / (η₀ / 8))).trans
            (le_max_right (1 : ℝ) _)).trans (hK.le.trans (Nat.cast_le.mpr hK_le)))
      have hle_c1 : 2 * c / (η₀ / 8) ≤ (m n : ℝ) := by
        have h1 : 2 * c / (η₀ / 8) ≤ max (c ^ 2 / (η₀ / 8)) (2 * c / (η₀ / 8)) :=
          le_max_right _ _
        have h2 : max (c ^ 2 / (η₀ / 8)) (2 * c / (η₀ / 8)) ≤
            max (1 : ℝ) (max (c ^ 2 / (η₀ / 8)) (2 * c / (η₀ / 8))) :=
          le_max_right _ _
        exact (h1.trans h2).trans (hK.le.trans (Nat.cast_le.mpr hK_le))
      have hm_c1 : 2 * c / (m n : ℝ) ≤ η₀ / 8 :=
        div_le_div_of_div_le (by positivity) hm_r_pos hle_c1
      let E₁ : Set (Ω n) :=
        {ω | M < ∑ j ∈ Finset.range (m n), (if X n j ω ≤ a then X n j ω else 0)}
      let E₂ : Set (Ω n) :=
        ⋃ p ∈ closeIndexPairs (m n) δ, ({ω | a < X n p.1 ω} ∩ {ω | a < X n p.2 ω})
      let E₃ : Set (Ω n) :=
        ⋃ j ∈ Finset.range (min (m n) (⌊2 * δ * (m n : ℝ)⌋₊ + 1)), {ω | a < X n j ω}
      let E₄ : Set (Ω n) :=
        ⋃ j ∈ Finset.Ico (m n - (⌊4 * δ * (m n : ℝ)⌋₊ + 1)) (m n), {ω | a < X n j ω}
      have hae_nonneg : ∀ᵐ ω ∂P n, ∀ j ∈ Finset.range (m n), 0 ≤ X n j ω :=
        (eventually_all_finset (Finset.range (m n))).mpr fun j hj ↦
          hX_nonneg n j (Finset.mem_range.mp hj)
      have hae_sub : ∀ᵐ ω ∂P n,
          ω ∈ {ω | ε ≤ skorokhodStepModulus (W n ω) δ} → ω ∈ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
        filter_upwards [hae_nonneg] with ω hω hmod_ge
        by_contra hnot
        simp only [mem_union, not_or] at hnot
        rcases hnot with ⟨hnot1, hnot2, hnot3, hnot4⟩
        simp only [E₁, mem_ofPred_eq, not_lt] at hnot1
        have hstep_le : skorokhodStepModulus (W n ω) δ ≤ 4 * M := by
          refine skorokhodStepModulus_flatRightInterpD01_le_of_monotone (a := a)
            (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n)
            (fun k hk ↦ by
              rw [Finset.sum_range_succ]
              linarith [hω k (Finset.mem_range.mpr hk)])
            hδ_pos hδ_lt4 hM0.le ?_ ?_ ?_ ?_
          · simpa [Finset.sum_range_succ] using hnot1
          · intro k₁ _ k₂ hk₂m hk₁₂ hdiff ⟨hk₁_gt, hk₂_gt⟩
            rw [Finset.sum_range_succ, add_sub_cancel_left] at hk₁_gt hk₂_gt
            exact hnot2 (mem_iUnion₂.mpr ⟨(k₁, k₂), mem_closeIndexPairs hk₂m hk₁₂ hdiff,
              hk₁_gt, hk₂_gt⟩)
          · intro k hk hk_gt
            rw [Finset.sum_range_succ, add_sub_cancel_left] at hk_gt
            exact hnot3 (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hk_gt⟩)
          · intro k hk hk_gt
            rw [Finset.sum_range_succ, add_sub_cancel_left] at hk_gt
            exact hnot4 (mem_iUnion₂.mpr ⟨k, hk, hk_gt⟩)
        have h4M : 4 * M < ε := by dsimp [M]; linarith
        linarith [show ε ≤ skorokhodStepModulus (W n ω) δ from hmod_ge]
      have hE₁ : (P n) E₁ ≤ ENNReal.ofReal (η₀ / 4) := by
        let g : Ω n → ℝ≥0∞ := fun ω ↦
          ∑ j ∈ Finset.range (m n), ENNReal.ofReal (if X n j ω ≤ a then X n j ω else 0)
        have hg_meas : Measurable g := by
          refine Finset.measurable_sum (Finset.range (m n)) fun j hj ↦ ?_
          have hXj := hX_meas n j (Finset.mem_range.mp hj)
          exact ENNReal.measurable_ofReal.comp
            (Measurable.ite (measurableSet_le hXj measurable_const) hXj measurable_const)
        have hE₁_sub : E₁ ⊆ {ω | ENNReal.ofReal M ≤ g ω} := fun ω hω ↦
          (ENNReal.ofReal_le_ofReal (le_of_lt hω)).trans (ofReal_sum_le_sum_ofReal _ _)
        have hmarkov := mul_meas_ge_le_lintegral (μ := P n) hg_meas (ENNReal.ofReal M)
        have hdiv_le : (P n) {ω | ENNReal.ofReal M ≤ g ω} ≤
            ENNReal.ofReal r / ENNReal.ofReal M := by
          rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hM0).ne')
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact hmarkov.trans (ha_small n)
        have hrM : ENNReal.ofReal r / ENNReal.ofReal M = ENNReal.ofReal (η₀ / 4) := by
          rw [← ENNReal.ofReal_div_of_pos hM0]
          congr 1; dsimp [r]; field_simp [hM0.ne']
        exact (measure_mono hE₁_sub).trans (hdiv_le.trans_eq hrM)
      have hE₂ : (P n) E₂ ≤ ENNReal.ofReal (η₀ / 4) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hpair : ∀ p ∈ closeIndexPairs (m n) δ,
            (P n) ({ω | a < X n p.1 ω} ∩ {ω | a < X n p.2 ω}) ≤
              ((C : ℝ≥0∞) / (m n)) * ((C : ℝ≥0∞) / (m n)) := fun p hp ↦ by
          rcases fst_lt_snd_of_mem_closeIndexPairs hp with ⟨hp12, hp1m, hp2m⟩
          have hind : IndepFun (X n p.1) (X n p.2) (P n) := (hindep n).indepFun hp12.ne
          have hinter : {ω | a < X n p.1 ω} ∩ {ω | a < X n p.2 ω} =
              (X n p.1) ⁻¹' Set.Ioi a ∩ (X n p.2) ⁻¹' Set.Ioi a := rfl
          rw [hinter, hind.measure_inter_preimage_eq_mul (Set.Ioi a) (Set.Ioi a)
            measurableSet_Ioi measurableSet_Ioi]
          exact mul_le_mul' (hC_large n p.1 hp1m) (hC_large n p.2 hp2m)
        refine (Finset.sum_le_sum hpair).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_closeIndexPairs_le (m n) δ)) (by positivity)).trans ?_
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast (m n)]
        refine ennreal_mul_div_sq_le_ofReal hc0 hm_r_pos ?_
        have hfl_le : ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * δ * (m n : ℝ) + 1 := by
          push_cast; linarith [Nat.floor_le (show 0 ≤ 4 * δ * (m n : ℝ) by positivity)]
        have hbound : ((m n * (⌊4 * δ * (m n : ℝ)⌋₊ + 1) : ℕ) : ℝ) *
            ((c / (m n : ℝ)) * (c / (m n : ℝ))) ≤ 4 * δ * c ^ 2 + c ^ 2 / (m n : ℝ) := by
          rw [Nat.cast_mul]
          calc (m n : ℝ) * ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ) *
                ((c / (m n : ℝ)) * (c / (m n : ℝ)))
              ≤ (m n : ℝ) * (4 * δ * (m n : ℝ) + 1) *
                  ((c / (m n : ℝ)) * (c / (m n : ℝ))) := by gcongr
            _ = 4 * δ * c ^ 2 + c ^ 2 / (m n : ℝ) := by field_simp [hm_r_pos.ne']
        have hδ_c2 : 4 * δ * c ^ 2 ≤ η₀ / 8 := by nlinarith
        linarith
      have hE₃ : (P n) E₃ ≤
          ((⌊2 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) / (m n)) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hterm : ∀ j ∈ Finset.range (min (m n) (⌊2 * δ * (m n : ℝ)⌋₊ + 1)),
            (P n) {ω | a < X n j ω} ≤ (C : ℝ≥0∞) / (m n) := fun j hj ↦
          hC_large n j ((Finset.mem_range.mp hj).trans_le (min_le_left _ _))
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) (by positivity)
      have hE₄ : (P n) E₄ ≤
          ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) / (m n)) := by
        refine (measure_biUnion_finset_le _ _).trans ?_
        have hterm : ∀ j ∈ Finset.Ico (m n - (⌊4 * δ * (m n : ℝ)⌋₊ + 1)) (m n),
            (P n) {ω | a < X n j ω} ≤ (C : ℝ≥0∞) / (m n) := fun j hj ↦
          hC_large n j (Finset.mem_Ico.mp hj).2
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)
      have hE₃₄ : (P n) E₃ + (P n) E₄ ≤ ENNReal.ofReal (η₀ / 4) := by
        have hsum_cast :
            ((⌊2 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) / (m n)) +
              ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) * ((C : ℝ≥0∞) / (m n)) =
            (((⌊2 * δ * (m n : ℝ)⌋₊ + 1) + (⌊4 * δ * (m n : ℝ)⌋₊ + 1) : ℕ) : ℝ≥0∞) *
              ((ENNReal.ofReal c) / (ENNReal.ofReal (m n : ℝ))) := by
          rw [Nat.cast_add (⌊2 * δ * (m n : ℝ)⌋₊ + 1) (⌊4 * δ * (m n : ℝ)⌋₊ + 1),
            add_mul, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast (m n)]
        refine (add_le_add hE₃ hE₄).trans (hsum_cast.le.trans ?_)
        refine ennreal_mul_div_le_ofReal hm_r_pos ?_
        have hfl2 : ((⌊2 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * δ * (m n : ℝ) + 1 := by
          push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * δ * (m n : ℝ) by positivity)]
        have hfl4 : ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * δ * (m n : ℝ) + 1 := by
          push_cast; linarith [Nat.floor_le (show 0 ≤ 4 * δ * (m n : ℝ) by positivity)]
        have hbound : (((⌊2 * δ * (m n : ℝ)⌋₊ + 1) + (⌊4 * δ * (m n : ℝ)⌋₊ + 1) : ℕ) : ℝ) *
            (c / (m n : ℝ)) ≤ 6 * δ * c + 2 * c / (m n : ℝ) := by
          rw [Nat.cast_add (⌊2 * δ * (m n : ℝ)⌋₊ + 1) (⌊4 * δ * (m n : ℝ)⌋₊ + 1)]
          calc (((⌊2 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ) +
                ((⌊4 * δ * (m n : ℝ)⌋₊ + 1 : ℕ) : ℝ)) * (c / (m n : ℝ))
              ≤ ((2 * δ * (m n : ℝ) + 1) + (4 * δ * (m n : ℝ) + 1)) * (c / (m n : ℝ)) := by gcongr
            _ = 6 * δ * c + 2 * c / (m n : ℝ) := by field_simp [hm_r_pos.ne']; ring
        have hδ_c1 : 6 * δ * c ≤ η₀ / 8 := by nlinarith
        linarith
      calc (P n) {ω | ε ≤ skorokhodStepModulus (W n ω) δ}
          ≤ (P n) (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) := measure_mono_ae hae_sub
        _ ≤ (P n) E₁ + (P n) (E₂ ∪ (E₃ ∪ E₄)) := measure_union_le _ _
        _ ≤ (P n) E₁ + ((P n) E₂ + (P n) (E₃ ∪ E₄)) :=
            add_le_add le_rfl (measure_union_le _ _)
        _ ≤ (P n) E₁ + ((P n) E₂ + ((P n) E₃ + (P n) E₄)) :=
            add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
        _ ≤ ENNReal.ofReal (η₀ / 4) + (ENNReal.ofReal (η₀ / 4) + ENNReal.ofReal (η₀ / 4)) :=
            add_le_add hE₁ (add_le_add hE₂ hE₃₄)
        _ ≤ ENNReal.ofReal η₀ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        _ = η := ENNReal.ofReal_toReal hη_top

private noncomputable def bernoulliJumpMeasure (n : ℕ) : Measure Bool :=
  (1 - ((n : ℝ≥0∞) + 1)⁻¹) • Measure.dirac false +
    ((n : ℝ≥0∞) + 1)⁻¹ • Measure.dirac true

private lemma isProbabilityMeasure_bernoulliJumpMeasure (n : ℕ) :
    IsProbabilityMeasure (bernoulliJumpMeasure n) := by
  refine ⟨?_⟩
  have hinv_le : ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr le_add_self
  simp [bernoulliJumpMeasure, tsub_add_cancel_of_le hinv_le]

private lemma isProbabilityMeasure_pi_bernoulli (n : ℕ) :
    IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliJumpMeasure n) := by
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (bernoulliJumpMeasure n) :=
    fun _ ↦ isProbabilityMeasure_bernoulliJumpMeasure n
  infer_instance

private lemma bernoulli_pi_pi (n : ℕ) (t : Fin (n + 1) → Set Bool) :
    (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliJumpMeasure n) (Set.pi Set.univ t) =
      ∏ i : Fin (n + 1), bernoulliJumpMeasure n (t i) := by
  have : ∀ _ : Fin (n + 1), IsProbabilityMeasure (bernoulliJumpMeasure n) :=
    fun _ ↦ isProbabilityMeasure_bernoulliJumpMeasure n
  exact Measure.pi_pi _ t

private lemma bernoulli_pi_map_eval_aux (μ : Measure Bool) [IsProbabilityMeasure μ]
    (n : ℕ) (i : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ μ).map (fun ω ↦ ω i) = μ :=
  (measurePreserving_eval (μ := fun _ ↦ μ) i).map_eq

private lemma bernoulli_pi_map_eval (n : ℕ) (i : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliJumpMeasure n).map (fun ω ↦ ω i) =
      bernoulliJumpMeasure n :=
  @bernoulli_pi_map_eval_aux (bernoulliJumpMeasure n)
    (isProbabilityMeasure_bernoulliJumpMeasure n) n i

private lemma bernoulli_pi_lintegral_eval_aux (μ : Measure Bool) [IsProbabilityMeasure μ]
    (n : ℕ) (i : Fin (n + 1)) (g : Bool → ℝ≥0∞) :
    ∫⁻ ω : Fin (n + 1) → Bool, g (ω i) ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫⁻ b : Bool, g b ∂μ :=
  (measurePreserving_eval (μ := fun _ ↦ μ) i).lintegral_comp measurable_from_top

private lemma bernoulli_pi_lintegral_eval (n : ℕ) (i : Fin (n + 1)) (g : Bool → ℝ≥0∞) :
    ∫⁻ ω : Fin (n + 1) → Bool, g (ω i)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ bernoulliJumpMeasure n) =
      ∫⁻ b : Bool, g b ∂(bernoulliJumpMeasure n) :=
  @bernoulli_pi_lintegral_eval_aux (bernoulliJumpMeasure n)
    (isProbabilityMeasure_bernoulliJumpMeasure n) n i g

private def bernoulliJumpRV (n j : ℕ) (ω : Fin (n + 1) → Bool) : ℝ :=
  if h : j < n + 1 then (if ω ⟨j, h⟩ then 1 else 0) else 0

private lemma bernoulliJumpRV_of_lt {n j : ℕ} (h : j < n + 1) (ω : Fin (n + 1) → Bool) :
    bernoulliJumpRV n j ω = if ω ⟨j, h⟩ then 1 else 0 := by
  simp only [bernoulliJumpRV, h, ↓reduceDIte]

private lemma bernoulliJumpRV_of_not_lt {n j : ℕ} (h : ¬ j < n + 1)
    (ω : Fin (n + 1) → Bool) :
    bernoulliJumpRV n j ω = 0 :=
  dite_eq_right_iff.mpr fun h' ↦ absurd h' h

private lemma iIndepFun_bernoulliJumpArray (n : ℕ) :
    iIndepFun (bernoulliJumpRV n)
      (Measure.pi fun _ : Fin (n + 1) ↦ bernoulliJumpMeasure n) := by
  let P : Measure (Fin (n + 1) → Bool) := Measure.pi fun _ ↦ bernoulliJumpMeasure n
  let X : ℕ → (Fin (n + 1) → Bool) → ℝ := bernoulliJumpRV n
  change iIndepFun X P
  have : IsProbabilityMeasure P := isProbabilityMeasure_pi_bernoulli n
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _hsets
  by_cases hzero : ∃ j ∈ S, ¬ j < n + 1 ∧ (0 : ℝ) ∉ sets j
  · rcases hzero with ⟨j, hjS, hjn, hj0⟩
    have hemp : X j ⁻¹' sets j = ∅ := by
      ext ω
      simp [X, bernoulliJumpRV_of_not_lt hjn, hj0]
    have hinter : (⋂ k ∈ S, X k ⁻¹' sets k) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ ?_
      have hωj : ω ∈ X j ⁻¹' sets j := Set.mem_iInter₂.mp hω j hjS
      rw [hemp] at hωj
      exact hωj
    rw [hinter, measure_empty]
    exact (Finset.prod_eq_zero hjS (by rw [hemp, measure_empty])).symm
  · push Not at hzero
    let t : Fin (n + 1) → Set Bool := fun i ↦
      if (i : ℕ) ∈ S then {b : Bool | (if b then (1 : ℝ) else 0) ∈ sets (i : ℕ)} else Set.univ
    have hinter : (⋂ j ∈ S, X j ⁻¹' sets j) = Set.pi Set.univ t := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      constructor
      · intro h i
        dsimp [t]
        split_ifs with hiS
        · simpa [X, bernoulliJumpRV_of_lt i.isLt] using h (i : ℕ) hiS
        · trivial
      · intro h j hjS
        by_cases hj : j < n + 1
        · have hi := h ⟨j, hj⟩
          dsimp [t] at hi
          simp only [hjS, ↓reduceIte] at hi
          simpa [X, bernoulliJumpRV_of_lt hj] using hi
        · simpa [X, bernoulliJumpRV_of_not_lt hj] using hzero j hjS (Nat.le_of_not_lt hj)
    have hfactor : ∀ j ∈ S, ∀ hj : j < n + 1,
        P (X j ⁻¹' sets j) = bernoulliJumpMeasure n (t ⟨j, hj⟩) := by
      intro j hjS hj
      have hpre : X j ⁻¹' sets j =
          (fun ω : Fin (n + 1) → Bool ↦ ω ⟨j, hj⟩) ⁻¹' t ⟨j, hj⟩ := by
        ext ω
        simp [X, bernoulliJumpRV_of_lt hj, t, hjS]
      have ht_meas : MeasurableSet (t ⟨j, hj⟩) := trivial
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (⟨j, hj⟩ : Fin (n + 1))) ht_meas,
        bernoulli_pi_map_eval n ⟨j, hj⟩]
    have hfactor_out : ∀ j ∈ S, ¬ j < n + 1 → P (X j ⁻¹' sets j) = 1 := by
      intro j hjS hj
      have huniv : X j ⁻¹' sets j = Set.univ := by
        ext ω
        simp [X, bernoulliJumpRV_of_not_lt hj, hzero j hjS (Nat.le_of_not_lt hj)]
      rw [huniv, measure_univ]
    rw [hinter, bernoulli_pi_pi n t]
    calc ∏ i : Fin (n + 1), bernoulliJumpMeasure n (t i)
        = (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ∈ S),
            bernoulliJumpMeasure n (t i)) *
          (∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ∉ S),
            bernoulliJumpMeasure n (t i)) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin (n + 1) ↦ (i : ℕ) ∈ S) _).symm
      _ = ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ∈ S),
            bernoulliJumpMeasure n (t i) := by
          have hrest : ∏ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) ∉ S),
              bernoulliJumpMeasure n (t i) = 1 :=
            Finset.prod_eq_one fun i hi ↦ by
              have hi_not : (i : ℕ) ∉ S := (Finset.mem_filter.mp hi).2
              have h_univ : t i = Set.univ :=
                ite_eq_right_iff.mpr fun h_mem ↦ absurd h_mem hi_not
              rw [h_univ]
              exact @measure_univ _ _ (bernoulliJumpMeasure n)
                (isProbabilityMeasure_bernoulliJumpMeasure n)
          rw [hrest, mul_one]
      _ = ∏ j ∈ S.filter (fun j ↦ j < n + 1), P (X j ⁻¹' sets j) := by
          refine Finset.prod_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
          · intro i₁ _ i₂ _ h
            exact Fin.ext h
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjS, hjn⟩
            exact ⟨⟨j, hjn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjS⟩, rfl⟩
          · intro i hi
            have hiS : (i : ℕ) ∈ S := (Finset.mem_filter.mp hi).2
            exact (hfactor (i : ℕ) hiS i.isLt).symm
      _ = (∏ j ∈ S.filter (fun j ↦ j < n + 1), P (X j ⁻¹' sets j)) *
          (∏ j ∈ S.filter (fun j ↦ ¬ j < n + 1), P (X j ⁻¹' sets j)) := by
          have hrest : ∏ j ∈ S.filter (fun j ↦ ¬ j < n + 1), P (X j ⁻¹' sets j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              rcases Finset.mem_filter.mp hj with ⟨hjS, hjn⟩
              exact hfactor_out j hjS hjn
          rw [hrest, mul_one]
      _ = ∏ j ∈ S, P (X j ⁻¹' sets j) :=
          Finset.prod_filter_mul_prod_filter_not S (fun j ↦ j < n + 1) _

/-- Non-vacuity witness for `isTightMeasureSet_flatRightInterpD01_of_nonneg_indep`: the
pure-jump Bernoulli triangular array on `Fin (n + 1) → Bool` with step counts $m_n = n + 1$ and
independent $\mathrm{Bernoulli}(1 / (n + 1))$ increments satisfies all hypotheses of the tightness
criterion and yields a tight family of laws in `SkorokhodD01`. -/
theorem exists_isTightMeasureSet_flatRightInterpD01_nonneg_indep :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : (n : ℕ) → Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
      (m : ℕ → ℕ) (X : (n : ℕ) → ℕ → Ω n → ℝ),
      Tendsto m atTop atTop ∧
      (∀ n j, j < m n → Measurable (X n j)) ∧
      (∀ n j, j < m n → ∀ᵐ ω ∂P n, 0 ≤ X n j ω) ∧
      (∀ n, iIndepFun (X n) (P n)) ∧
      (∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
        ∀ n, (P n) {ω | M < ∑ j ∈ Finset.range (m n), X n j ω} ≤ η) ∧
      (∀ r > 0, ∃ a > 0, ∀ n,
        (∫⁻ ω, ∑ j ∈ Finset.range (m n),
          ENNReal.ofReal (if X n j ω ≤ a then X n j ω else 0) ∂P n) ≤ ENNReal.ofReal r) ∧
      (∀ a > 0, ∃ C : ℝ≥0, ∀ n j, j < m n →
        (P n) {ω | a < X n j ω} ≤ (C : ℝ≥0∞) / (m n)) ∧
      (∀ n j, j < m n → 0 < (P n) {ω | 0 < X n j ω}) ∧
      IsTightMeasureSet (Set.range fun n ↦
        (P n).map (fun ω ↦
          flatRightInterpD01 (fun k ↦ ∑ j ∈ Finset.range k, X n j ω) (m n))) := by
  let Ω : ℕ → Type := fun n ↦ Fin (n + 1) → Bool
  let P : (n : ℕ) → Measure (Ω n) := fun n ↦ Measure.pi fun _ ↦ bernoulliJumpMeasure n
  let hP_prob : ∀ n, IsProbabilityMeasure (P n) := isProbabilityMeasure_pi_bernoulli
  let m : ℕ → ℕ := fun n ↦ n + 1
  let X : (n : ℕ) → ℕ → Ω n → ℝ := bernoulliJumpRV
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp [m]; omega⟩
  have hX_meas : ∀ n j, j < m n → Measurable (X n j) := fun n j hj ↦ by
    have heq : X n j =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω : Ω n ↦ ω ⟨j, hj⟩) := by
      ext ω
      simp [X, bernoulliJumpRV_of_lt hj]
    rw [heq]
    exact measurable_from_top.comp (measurable_pi_apply (⟨j, hj⟩ : Fin (n + 1)))
  have hX_nonneg : ∀ n j, j < m n → ∀ᵐ ω ∂P n, 0 ≤ X n j ω := fun _ _ _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp [X, bernoulliJumpRV]
      split_ifs <;> norm_num
  have hindep : ∀ n, iIndepFun (X n) (P n) := iIndepFun_bernoulliJumpArray
  have h_end : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, (P n) {ω | M < ∑ j ∈ Finset.range (m n), X n j ω} ≤ η := by
    intro η hη
    by_cases hη_top : η = ⊤
    · subst hη_top
      exact ⟨0, le_rfl, fun _ ↦ le_top⟩
    have hη_pos : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη_top
    refine ⟨η.toReal⁻¹, by positivity, fun n ↦ ?_⟩
    let f : Ω n → ℝ≥0∞ := fun ω ↦ ∑ j ∈ Finset.range (n + 1), ENNReal.ofReal (X n j ω)
    have hf_meas : Measurable f := by
      refine Finset.measurable_sum (Finset.range (n + 1)) fun j hj ↦ ?_
      exact ENNReal.measurable_ofReal.comp (hX_meas n j (Finset.mem_range.mp hj))
    have h_lint : ∫⁻ ω, f ω ∂(P n) ≤ 1 := by
      have h_lint_eq : ∫⁻ ω, f ω ∂(P n) =
          ∑ j ∈ Finset.range (n + 1), ∫⁻ ω, ENNReal.ofReal (X n j ω) ∂(P n) :=
        lintegral_finsetSum (Finset.range (n + 1)) fun j hj ↦
          ENNReal.measurable_ofReal.comp (hX_meas n j (Finset.mem_range.mp hj))
      rw [h_lint_eq]
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ∫⁻ ω, ENNReal.ofReal (X n j ω) ∂(P n) = ((n : ℝ≥0∞) + 1)⁻¹ := fun j hj ↦ by
        have hjn : j < n + 1 := Finset.mem_range.mp hj
        have hcomp : ∀ ω : Ω n,
            ENNReal.ofReal (X n j ω) = if ω ⟨j, hjn⟩ then (1 : ℝ≥0∞) else 0 := fun ω ↦ by
          simp only [X, bernoulliJumpRV_of_lt hjn]
          cases ω ⟨j, hjn⟩ <;> simp
        simp_rw [hcomp]
        rw [bernoulli_pi_lintegral_eval n ⟨j, hjn⟩ (fun b : Bool ↦ if b then (1 : ℝ≥0∞) else 0)]
        simp [bernoulliJumpMeasure]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      exact ENNReal.mul_inv_le_one ((n : ℝ≥0∞) + 1)
    have hsub : {ω | η.toReal⁻¹ < ∑ j ∈ Finset.range (m n), X n j ω} ⊆
        {ω | ENNReal.ofReal η.toReal⁻¹ ≤ f ω} := fun ω hω ↦ by
      change η.toReal⁻¹ < ∑ j ∈ Finset.range (n + 1), X n j ω at hω
      have hsum_eq : ENNReal.ofReal (∑ j ∈ Finset.range (n + 1), X n j ω) = f ω :=
        ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by
          dsimp [X, bernoulliJumpRV]; split_ifs <;> norm_num
      exact (ENNReal.ofReal_le_ofReal hω.le).trans_eq hsum_eq
    have hmarkov := (mul_meas_ge_le_lintegral hf_meas (ENNReal.ofReal η.toReal⁻¹)).trans h_lint
    have hm_pos : 0 < ENNReal.ofReal η.toReal⁻¹ := ENNReal.ofReal_pos.mpr (by positivity)
    have hmul_eq : ENNReal.ofReal η.toReal⁻¹ * η = 1 := by
      nth_rw 2 [← ENNReal.ofReal_toReal hη_top]
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hη_pos.ne', ENNReal.ofReal_one]
    have hle : ENNReal.ofReal η.toReal⁻¹ * (P n) {ω | ENNReal.ofReal η.toReal⁻¹ ≤ f ω} ≤
        ENNReal.ofReal η.toReal⁻¹ * η := hmarkov.trans hmul_eq.ge
    exact (measure_mono hsub).trans
      ((ENNReal.mul_le_mul_iff_right hm_pos.ne' ENNReal.ofReal_ne_top).mp hle)
  have h_small : ∀ r > 0, ∃ a > 0, ∀ n,
      (∫⁻ ω, ∑ j ∈ Finset.range (m n),
        ENNReal.ofReal (if X n j ω ≤ a then X n j ω else 0) ∂P n) ≤ ENNReal.ofReal r := by
    intro r _hr
    refine ⟨1 / 2, by norm_num, fun n ↦ ?_⟩
    have hzero : ∀ ω : Ω n, ∑ j ∈ Finset.range (m n),
        ENNReal.ofReal (if X n j ω ≤ 1 / 2 then X n j ω else 0) = 0 := fun ω ↦ by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hval : (if X n j ω ≤ 1 / 2 then X n j ω else 0) = 0 := by
        dsimp [X, bernoulliJumpRV]
        split_ifs <;> norm_num at *
      rw [hval, ENNReal.ofReal_zero]
    simp_rw [hzero]
    simp
  have h_large : ∀ a > 0, ∃ C : ℝ≥0, ∀ n j, j < m n →
      (P n) {ω | a < X n j ω} ≤ (C : ℝ≥0∞) / (m n) := by
    intro a ha
    refine ⟨1, fun n j hj ↦ ?_⟩
    by_cases ha1 : 1 ≤ a
    · have hemp : {ω | a < X n j ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have hle1 : X n j ω ≤ 1 := by dsimp [X, bernoulliJumpRV]; split_ifs <;> norm_num
        exact hle1.trans ha1
      rw [hemp, measure_empty]
      exact zero_le
    · push Not at ha1
      have hpre : {ω | a < X n j ω} =
          (fun ω : Ω n ↦ ω ⟨j, hj⟩) ⁻¹' ({true} : Set Bool) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X,
          bernoulliJumpRV_of_lt hj]
        cases ω ⟨j, hj⟩
        · simp [ha.le]
        · simp [ha1]
      rw [hpre, ← Measure.map_apply (measurable_pi_apply (⟨j, hj⟩ : Fin (n + 1)))
          (measurableSet_singleton true),
        bernoulli_pi_map_eval n ⟨j, hj⟩]
      simp [bernoulliJumpMeasure, m, Nat.cast_add, Nat.cast_one, one_div]
  have h_nondeg : ∀ n j, j < m n → 0 < (P n) {ω | 0 < X n j ω} := by
    intro n j hj
    have hpre : {ω | 0 < X n j ω} =
        (fun ω : Ω n ↦ ω ⟨j, hj⟩) ⁻¹' ({true} : Set Bool) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, X,
        bernoulliJumpRV_of_lt hj]
      cases ω ⟨j, hj⟩ <;> simp
    rw [hpre, ← Measure.map_apply (measurable_pi_apply (⟨j, hj⟩ : Fin (n + 1)))
        (measurableSet_singleton true),
      bernoulli_pi_map_eval n ⟨j, hj⟩]
    have hmeas : bernoulliJumpMeasure n {true} = ((n : ℝ≥0∞) + 1)⁻¹ := by
      simp [bernoulliJumpMeasure]
    rw [hmeas, ENNReal.inv_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩
  refine ⟨Ω, inferInstance, P, hP_prob, m, X, hm, hX_meas, hX_nonneg, hindep, h_end,
    h_small, h_large, h_nondeg,
    isTightMeasureSet_flatRightInterpD01_of_nonneg_indep hm hX_meas hX_nonneg hindep
      h_end h_small h_large⟩

end ProbabilityTheory
