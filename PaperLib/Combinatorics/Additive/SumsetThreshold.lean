module

public import PaperLib.Combinatorics.Additive.CubeLinearForm
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy–Davenport Sumset Thresholds and Linear-Form Escape

This module develops the iterated Cauchy–Davenport sumset lower bound and associated support-size
escape thresholds for linear forms over finite prime fields `ZMod p` restricted to combinatorial
cubes `S ^ n`:

1. **Iterated Cauchy–Davenport lower bound (`Finset.card_sum_smul_ge_cauchy_davenport`,
   `Finset.exists_sumset_not_subset`)**: For prime `p`, nonempty `S : Finset (ZMod p)`, and nonzero
   scalars `c : Fin m → ZMod p`, the dilated sumset `∑ i, c i • S` has cardinality at least
   `min p (m * (S.card - 1) + 1)`; when `2 ≤ S.card` and `E ≠ Finset.univ`, all sufficiently long
   dilated sumsets escape `E`.
2. **Sumset escape thresholds (`Finset.sumsetThreshold`, `Finset.transSumsetThreshold`)**:
   `L(S, E)` (`Finset.sumsetThreshold S E`) is the minimal length beyond which every nonzero-scaled
   sumset of `S` escapes `E`, and `L*(S, E)` (`Finset.transSumsetThreshold S E`) is its
   translation-invariant maximum over shifts `E.image (· - y)`, equipped with Cauchy–Davenport
   upper bounds, minimality, boundary evaluations, and shift invariance.
3. **Linear-form escape and `ZMod 5` separation witnesses
   (`Finset.linearForm_not_mapsTo_of_transSumsetThreshold_le`,
   `Finset.sumsetThreshold_witness_zmod_five`,
   `Finset.transSumsetThreshold_witness_zmod_five`)**: Any `ZMod p`-linear form whose support size
   is at least `transSumsetThreshold S E` escapes every translate of `E` on `S ^ n`, and
   `S = {0, 1}`, `E = {1, 2}` in `ZMod 5` witnesses the strict gap
   `0 = sumsetThreshold S E < transSumsetThreshold S E = 2`.

## Main declarations

* `Finset.card_sum_smul_ge_cauchy_davenport`, `Finset.exists_sumset_not_subset`: iterated
  Cauchy–Davenport sumset growth and escape existence.
* `Finset.sumsetThreshold`, `Finset.sumsetThreshold_spec`, `Finset.sumsetThreshold_min`,
  `Finset.sumsetThreshold_le`, `Finset.sumsetThreshold_le_card`, `Finset.sumsetThreshold_empty`,
  `Finset.sumsetThreshold_pos_of_zero_mem`,
  `Finset.sumsetThreshold_eq_zero_of_zero_notMem_of_zero_mem_S`: the sumset threshold `L(S, E)` and
  its specification, minimality, and bounds.
* `Finset.transSumsetThreshold`, `Finset.transSumsetThreshold_def`,
  `Finset.sumsetThreshold_image_sub_le_transSumsetThreshold`, `Finset.transSumsetThreshold_le`,
  `Finset.transSumsetThreshold_le_card`, `Finset.transSumsetThreshold_empty`,
  `Finset.one_le_transSumsetThreshold`, `Finset.transSumsetThreshold_image_add`: the
  translation-invariant threshold `L*(S, E)` and shift-invariance API.
* `Finset.linearForm_not_mapsTo_of_transSumsetThreshold_le`: escape of large-support linear forms
  from shifted target sets on `S ^ n`.
* `Finset.sumsetThreshold_witness_zmod_five`, `Finset.transSumsetThreshold_witness_zmod_five`:
  concrete separation witnesses on `ZMod 5`.

## References

* Thomas Karam, *On small densities defined without pseudorandomness*, arXiv:2405.04391 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

namespace Finset

section SumsetThreshold

/-- Iterated Cauchy–Davenport lower bound: for prime `p`, nonempty `S : Finset (ZMod p)`, and
nonzero scalars `c : Fin m → ZMod p`, `∑ i, c i • S` has cardinality at least
`min p (m * (S.card - 1) + 1)`. -/
theorem card_sum_smul_ge_cauchy_davenport {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    ∀ {m : ℕ} (c : Fin m → ZMod p), (∀ i, c i ≠ 0) →
      min p (m * (S.card - 1) + 1) ≤ #(∑ i : Fin m, c i • S)
  | 0, _, _ => by
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    simp [Nat.min_eq_right hp]
  | m + 1, c, hc => by
    rw [Fin.sum_univ_castSucc]
    have ih := card_sum_smul_ge_cauchy_davenport hS
      (fun i : Fin m ↦ c (Fin.castSucc i)) (fun i ↦ hc (Fin.castSucc i))
    have hA_ne : (∑ i : Fin m, c (Fin.castSucc i) • S).Nonempty := by
      rw [← Finset.card_pos]
      exact (le_min (Fact.out : p.Prime).one_lt.le (Nat.le_add_left 1 _)).trans ih
    have hlast_card : #(c (Fin.last m) • S) = S.card := by
      rw [Finset.smul_finset_def]
      exact Finset.card_image_of_injective S fun _ _ hxy ↦ mul_left_cancel₀ (hc (Fin.last m)) hxy
    have hB_ne : (c (Fin.last m) • S).Nonempty := by
      rw [← Finset.card_pos, hlast_card]
      exact hS.card_pos
    refine le_trans ?_ (ZMod.cauchy_davenport (Fact.out : p.Prime) hA_ne hB_ne)
    rw [hlast_card]
    have h1 : 1 ≤ S.card := hS.card_pos
    rcases le_or_gt p (m * (S.card - 1) + 1) with hp | hp
    · have ihp : p ≤ #(∑ i : Fin m, c (Fin.castSucc i) • S) := by
        simpa [Nat.min_eq_left hp] using ih
      exact (min_le_left _ _).trans (le_min le_rfl (by omega))
    · have ihm : m * (S.card - 1) + 1 ≤ #(∑ i : Fin m, c (Fin.castSucc i) • S) := by
        simpa [Nat.min_eq_right hp.le] using ih
      have hle : (m + 1) * (S.card - 1) + 1 ≤
          #(∑ i : Fin m, c (Fin.castSucc i) • S) + S.card - 1 := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans hle)

private lemma sumset_not_subset_of_bound_le {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ) :
    ∀ m, (if E.Nonempty then (E.card - 1) / (S.card - 1) + 1 else 0) ≤ m →
      ∀ c : Fin m → ZMod p, (∀ i, c i ≠ 0) → ¬ (∑ i : Fin m, c i • S) ⊆ E := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  intro m hm c hc hsub
  have hmin_le : min p (m * (S.card - 1) + 1) ≤ E.card :=
    (card_sum_smul_ge_cauchy_davenport hSne c hc).trans (Finset.card_le_card hsub)
  by_cases hEne : E.Nonempty
  · simp only [hEne, ↓reduceIte] at hm
    have hE_lt_p : E.card < p := by
      simpa [ZMod.card] using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hE)
    have hdiv : E.card - 1 < (S.card - 1) * ((E.card - 1) / (S.card - 1) + 1) :=
      Nat.lt_mul_div_succ (E.card - 1) (by omega)
    have hmul : E.card - 1 < m * (S.card - 1) :=
      hdiv.trans_le (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hm)
    have hE_lt_m : E.card < m * (S.card - 1) + 1 := by
      have := hEne.card_pos
      omega
    exact ((lt_min hE_lt_p hE_lt_m).trans_le hmin_le).false
  · rw [Finset.not_nonempty_iff_eq_empty] at hEne
    rw [hEne, Finset.card_empty] at hmin_le
    have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have h1 : 1 ≤ min p (m * (S.card - 1) + 1) := le_min hp (Nat.le_add_left 1 _)
    omega

/-- For `2 ≤ S.card` and `E ≠ Finset.univ` in `ZMod p` (`p` prime), there exists a threshold `k`
such that every `m ≥ k` and every tuple of nonzero coefficients `c : Fin m → ZMod p` satisfies
`¬ (∑ i : Fin m, c i • S) ⊆ E`. -/
theorem exists_sumset_not_subset {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ) :
    ∃ k : ℕ, ∀ m, k ≤ m → ∀ c : Fin m → ZMod p, (∀ i, c i ≠ 0) →
      ¬ (∑ i : Fin m, c i • S) ⊆ E :=
  ⟨if E.Nonempty then (E.card - 1) / (S.card - 1) + 1 else 0,
    sumset_not_subset_of_bound_le hS hE⟩

/-- The Cauchy–Davenport sumset threshold `L(S, E)`: the smallest `k : ℕ` such that for all
`m ≥ k` and all nonzero coefficients `c : Fin m → ZMod p`, `∑ i, c i • S` is not contained in `E`
(totalized to `0` when `S.card < 2` or `E = Finset.univ`). -/
noncomputable def sumsetThreshold {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) : ℕ := by
  classical
  exact if h : 2 ≤ S.card ∧ E ≠ Finset.univ then
    Nat.find (exists_sumset_not_subset h.1 h.2)
  else
    0

/-- For `2 ≤ S.card` and `E ≠ Finset.univ`, every `m ≥ sumsetThreshold S E` and every nonzero
coefficient tuple `c : Fin m → ZMod p` yields `¬ (∑ i : Fin m, c i • S) ⊆ E`. -/
theorem sumsetThreshold_spec {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ) :
    ∀ m, sumsetThreshold S E ≤ m → ∀ c : Fin m → ZMod p, (∀ i, c i ≠ 0) →
      ¬ (∑ i : Fin m, c i • S) ⊆ E := by
  classical
  have h : 2 ≤ S.card ∧ E ≠ Finset.univ := ⟨hS, hE⟩
  simpa [sumsetThreshold, h] using Nat.find_spec (exists_sumset_not_subset hS hE)

/-- Minimality of `Finset.sumsetThreshold`: any `m < sumsetThreshold S E` admits some `m' ≥ m`
and nonzero coefficients `c : Fin m' → ZMod p` with `∑ i, c i • S ⊆ E`. -/
theorem sumsetThreshold_min {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    {m : ℕ} (hm : m < sumsetThreshold S E) :
    ∃ m' ≥ m, ∃ c : Fin m' → ZMod p, (∀ i, c i ≠ 0) ∧ (∑ i : Fin m', c i • S) ⊆ E := by
  classical
  by_cases h : 2 ≤ S.card ∧ E ≠ Finset.univ
  · have hm' : m < Nat.find (exists_sumset_not_subset h.1 h.2) := by
      simpa [sumsetThreshold, h] using hm
    have hnot := Nat.find_min (exists_sumset_not_subset h.1 h.2) hm'
    push Not at hnot
    exact hnot
  · simp [sumsetThreshold, h] at hm

/-- Cauchy–Davenport upper bound on `Finset.sumsetThreshold`. -/
theorem sumsetThreshold_le {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) :
    sumsetThreshold S E ≤ if E.Nonempty then (E.card - 1) / (S.card - 1) + 1 else 0 := by
  classical
  by_cases h : 2 ≤ S.card ∧ E ≠ Finset.univ
  · rw [sumsetThreshold, dite_eq_left h]
    exact Nat.find_le (sumset_not_subset_of_bound_le h.1 h.2)
  · rw [sumsetThreshold, dite_eq_right h]
    exact Nat.zero_le _

/-- `Finset.sumsetThreshold S E` is always bounded above by `E.card`. -/
theorem sumsetThreshold_le_card {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) :
    sumsetThreshold S E ≤ E.card := by
  refine (sumsetThreshold_le S E).trans ?_
  split_ifs with hE
  · have hpos : 1 ≤ E.card := hE.card_pos
    have hdiv : (E.card - 1) / (S.card - 1) ≤ E.card - 1 := Nat.div_le_self _ _
    omega
  · exact Nat.zero_le _

/-- The sumset threshold of the empty target set is `0`. -/
@[simp]
theorem sumsetThreshold_empty {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    sumsetThreshold S ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using sumsetThreshold_le_card S ∅)

/-- When `2 ≤ S.card`, `E ≠ Finset.univ`, and `0 ∈ E`, the sumset threshold is positive. -/
theorem sumsetThreshold_pos_of_zero_mem {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ) (h0 : (0 : ZMod p) ∈ E) :
    0 < sumsetThreshold S E := by
  rw [Nat.pos_iff_ne_zero]
  intro hzero
  exact sumsetThreshold_spec hS hE 0 hzero.le Fin.elim0 (fun i ↦ i.elim0) fun x hx ↦ by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero] at hx
    simpa [hx] using h0

private lemma zero_mem_sum_smul {p : ℕ} {S : Finset (ZMod p)} (h0S : (0 : ZMod p) ∈ S) :
    ∀ {m : ℕ} (c : Fin m → ZMod p), (0 : ZMod p) ∈ ∑ i : Fin m, c i • S
  | 0, _ => by simp
  | m + 1, c => by
    rw [Fin.sum_univ_castSucc]
    have hlast : (0 : ZMod p) ∈ c (Fin.last m) • S :=
      Finset.mem_smul_finset.mpr ⟨0, h0S, smul_zero _⟩
    simpa using Finset.add_mem_add
      (zero_mem_sum_smul h0S (fun i : Fin m ↦ c (Fin.castSucc i))) hlast

/-- When `0 ∉ E` and `0 ∈ S`, the sumset threshold vanishes. -/
theorem sumsetThreshold_eq_zero_of_zero_notMem_of_zero_mem_S {p : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (h0E : (0 : ZMod p) ∉ E) (h0S : (0 : ZMod p) ∈ S) :
    sumsetThreshold S E = 0 := by
  classical
  by_cases h : 2 ≤ S.card ∧ E ≠ Finset.univ
  · rw [sumsetThreshold, dite_eq_left h, Nat.find_eq_zero]
    exact fun m _ c _ hsub ↦ h0E (hsub (zero_mem_sum_smul h0S c))
  · rw [sumsetThreshold, dite_eq_right h]

/-- The translation-invariant Cauchy–Davenport sumset threshold `L*(S, E)`, defined as the
maximum of `sumsetThreshold S (E.image (· - y))` over all shifts `y : ZMod p`. -/
noncomputable def transSumsetThreshold {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) : ℕ :=
  (Finset.univ : Finset (ZMod p)).sup fun y ↦ sumsetThreshold S (E.image (· - y))

/-- Definitional unfolding of `Finset.transSumsetThreshold`. -/
theorem transSumsetThreshold_def {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) :
    transSumsetThreshold S E =
      (Finset.univ : Finset (ZMod p)).sup fun y ↦ sumsetThreshold S (E.image (· - y)) := by rfl

/-- Each shifted sumset threshold is bounded above by `Finset.transSumsetThreshold`. -/
theorem sumsetThreshold_image_sub_le_transSumsetThreshold {p : ℕ} [Fact p.Prime]
    (S E : Finset (ZMod p)) (y : ZMod p) :
    sumsetThreshold S (E.image (· - y)) ≤ transSumsetThreshold S E :=
  Finset.le_sup (f := fun z ↦ sumsetThreshold S (E.image (· - z))) (Finset.mem_univ y)

/-- Cauchy–Davenport upper bound on `Finset.transSumsetThreshold`. -/
theorem transSumsetThreshold_le {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) :
    transSumsetThreshold S E ≤ if E.Nonempty then (E.card - 1) / (S.card - 1) + 1 else 0 := by
  rw [transSumsetThreshold_def]
  refine Finset.sup_le fun y _ ↦ ?_
  refine (sumsetThreshold_le S (E.image (· - y))).trans ?_
  simp only [Finset.image_nonempty, Finset.card_image_of_injective E sub_left_injective, le_rfl]

/-- `Finset.transSumsetThreshold S E` is always bounded above by `E.card`. -/
theorem transSumsetThreshold_le_card {p : ℕ} [Fact p.Prime] (S E : Finset (ZMod p)) :
    transSumsetThreshold S E ≤ E.card := by
  rw [transSumsetThreshold_def]
  exact Finset.sup_le fun y _ ↦ (sumsetThreshold_le_card S _).trans Finset.card_image_le

/-- The translation-invariant threshold of the empty target set is `0`. -/
@[simp]
theorem transSumsetThreshold_empty {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) :
    transSumsetThreshold S ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using transSumsetThreshold_le_card S ∅)

private lemma image_sub_ne_univ {p : ℕ} [NeZero p] {E : Finset (ZMod p)}
    (hE : E ≠ Finset.univ) (y : ZMod p) : E.image (· - y) ≠ Finset.univ := by
  intro heq
  have hlt : E.card < (Finset.univ : Finset (ZMod p)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hE)
  have hle : (Finset.univ : Finset (ZMod p)).card ≤ E.card := by
    calc
      (Finset.univ : Finset (ZMod p)).card = (E.image (· - y)).card := by rw [heq]
      _ ≤ E.card := Finset.card_image_le
  omega

/-- When `2 ≤ S.card`, `E ≠ Finset.univ`, and `E` is nonempty, `1 ≤ transSumsetThreshold S E`. -/
theorem one_le_transSumsetThreshold {p : ℕ} [Fact p.Prime] {S E : Finset (ZMod p)}
    (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ) (hEne : E.Nonempty) :
    1 ≤ transSumsetThreshold S E := by
  obtain ⟨y, hy⟩ := hEne
  have h0 : (0 : ZMod p) ∈ E.image (· - y) := Finset.mem_image.mpr ⟨y, hy, sub_self y⟩
  exact (sumsetThreshold_pos_of_zero_mem hS (image_sub_ne_univ hE y) h0).trans_le
    (sumsetThreshold_image_sub_le_transSumsetThreshold S E y)

/-- `Finset.transSumsetThreshold` is invariant under shifting `E` by a constant. -/
theorem transSumsetThreshold_image_add {p : ℕ} [Fact p.Prime]
    (S E : Finset (ZMod p)) (t : ZMod p) :
    transSumsetThreshold S (E.image (· + t)) = transSumsetThreshold S E := by
  have himg : ∀ y : ZMod p, (E.image (· + t)).image (· - y) = E.image (· - (y - t)) := fun y ↦ by
    ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, by ring⟩
    · rintro ⟨e, he, rfl⟩; exact ⟨e + t, ⟨e, he, rfl⟩, by ring⟩
  rw [transSumsetThreshold_def, transSumsetThreshold_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun y _ ↦ ?_
    rw [himg y]
    exact Finset.le_sup (f := fun z ↦ sumsetThreshold S (E.image (· - z))) (Finset.mem_univ (y - t))
  · refine Finset.sup_le fun y _ ↦ ?_
    have h := Finset.le_sup
      (f := fun z ↦ sumsetThreshold S ((E.image (· + t)).image (· - z)))
      (Finset.mem_univ (y + t))
    simp only [himg (y + t), add_sub_cancel_right] at h
    exact h

private lemma exists_coeff_sum_eq_of_mem_sum_smul {p : ℕ} {S : Finset (ZMod p)} :
    ∀ {m : ℕ} (d : Fin m → ZMod p) {w : ZMod p}, w ∈ ∑ j : Fin m, d j • S →
      ∃ s : Fin m → ZMod p, (∀ j, s j ∈ S) ∧ ∑ j, d j * s j = w
  | 0, _, w, hw => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_zero] at hw
    exact ⟨Fin.elim0, fun j ↦ j.elim0, by simp [hw]⟩
  | m + 1, d, w, hw => by
    rw [Fin.sum_univ_castSucc] at hw
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨s₁, hs₁, hsum₁⟩ :=
      exists_coeff_sum_eq_of_mem_sum_smul (fun j ↦ d (Fin.castSucc j)) hw₁
    rw [Finset.mem_smul_finset] at hw₂
    obtain ⟨s₂, hs₂, rfl⟩ := hw₂
    refine ⟨Fin.snoc (α := fun _ ↦ ZMod p) s₁ s₂,
      fun j ↦ Fin.lastCases (by simpa using hs₂) (fun k ↦ by simpa using hs₁ k) j, ?_⟩
    rw [Fin.sum_univ_castSucc]
    have hcongr :
        (∑ k : Fin m, d (Fin.castSucc k) *
          Fin.snoc (α := fun _ ↦ ZMod p) s₁ s₂ (Fin.castSucc k)) =
          ∑ k : Fin m, d (Fin.castSucc k) * s₁ k :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hcongr, hsum₁]
    simp [smul_eq_mul]

/-- If a `ZMod p`-linear form `φ` has support of size at least `transSumsetThreshold S E`
(with `2 ≤ S.card` and `E ≠ Finset.univ`), then `φ` cannot map `S ^ n` into any translate of `E`. -/
theorem linearForm_not_mapsTo_of_transSumsetThreshold_le {p n : ℕ} [Fact p.Prime]
    {S E : Finset (ZMod p)} (hS : 2 ≤ S.card) (hE : E ≠ Finset.univ)
    {φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hle : transSumsetThreshold S E ≤ φ.zmodSupport.card) (y : ZMod p) :
    ∃ x ∈ Fintype.piFinset (fun _ : Fin n ↦ S), φ x ∉ E.image (· - y) := by
  have hle' : sumsetThreshold S (E.image (· - y)) ≤ φ.zmodSupport.card :=
    (sumsetThreshold_image_sub_le_transSumsetThreshold S E y).trans hle
  let e : φ.zmodSupport ≃ Fin φ.zmodSupport.card := φ.zmodSupport.equivFin
  let c : Fin φ.zmodSupport.card → ZMod p := fun j ↦ φ (Pi.single (e.symm j).val 1)
  have hc : ∀ j, c j ≠ 0 := fun j ↦ (LinearMap.mem_zmodSupport_iff φ _).mp (e.symm j).property
  have hnot := sumsetThreshold_spec hS (image_sub_ne_univ hE y) φ.zmodSupport.card hle' c hc
  rw [Finset.not_subset] at hnot
  obtain ⟨z, hz_sum, hz_not⟩ := hnot
  obtain ⟨s, hs_mem, hs_sum⟩ := exists_coeff_sum_eq_of_mem_sum_smul c hz_sum
  obtain ⟨s₀, hs₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let x : Fin n → ZMod p := fun i ↦ if hi : i ∈ φ.zmodSupport then s (e ⟨i, hi⟩) else s₀
  refine ⟨x, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
  · dsimp [x]; split_ifs with hi <;> [exact hs_mem _; exact hs₀]
  · have hφx : φ x = z := by
      rw [LinearMap.linearForm_apply_eq_sum_zmodSupport]
      calc
        ∑ i ∈ φ.zmodSupport, x i * φ (Pi.single i 1)
            = ∑ i ∈ φ.zmodSupport.attach, x i.val * φ (Pi.single i.val 1) :=
                (Finset.sum_attach φ.zmodSupport fun i ↦ x i * φ (Pi.single i 1)).symm
        _ = ∑ i : φ.zmodSupport, s (e i) * φ (Pi.single i.val 1) :=
                Finset.sum_congr rfl fun i _ ↦ by
                  dsimp only [x]; split_ifs with hi <;> [rfl; exact absurd i.property hi]
        _ = ∑ j : Fin φ.zmodSupport.card, s j * c j :=
                Fintype.sum_equiv e _ _ fun i ↦ by simp [c]
        _ = ∑ j : Fin φ.zmodSupport.card, c j * s j :=
                Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ = z := hs_sum
    rwa [hφx]

section Witnesses

local instance instFactPrimeFiveSumset : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Concrete witness on `ZMod 5` with `S = {0, 1}` and `E = {1, 2}`: `sumsetThreshold S E = 0`. -/
theorem sumsetThreshold_witness_zmod_five :
    sumsetThreshold ({0, 1} : Finset (ZMod 5)) {1, 2} = 0 :=
  sumsetThreshold_eq_zero_of_zero_notMem_of_zero_mem_S (S := ({0, 1} : Finset (ZMod 5)))
    (E := {1, 2}) (by decide) (by decide)

/-- Concrete witness on `ZMod 5` with `S = {0, 1}` and `E = {1, 2}`:
`transSumsetThreshold S E = 2` while `sumsetThreshold S E = 0`. -/
theorem transSumsetThreshold_witness_zmod_five :
    transSumsetThreshold ({0, 1} : Finset (ZMod 5)) {1, 2} = 2 := by
  have hle : transSumsetThreshold ({0, 1} : Finset (ZMod 5)) {1, 2} ≤ 2 :=
    (transSumsetThreshold_le _ _).trans (by decide)
  have hge : 2 ≤ transSumsetThreshold ({0, 1} : Finset (ZMod 5)) {1, 2} := by
    refine le_trans ?_ (sumsetThreshold_image_sub_le_transSumsetThreshold
      ({0, 1} : Finset (ZMod 5)) {1, 2} 1)
    have himg : ({1, 2} : Finset (ZMod 5)).image (· - 1) = {0, 1} := by decide
    rw [himg]
    by_contra hlt
    push Not at hlt
    have hm : sumsetThreshold ({0, 1} : Finset (ZMod 5)) {0, 1} ≤ 1 := Nat.lt_succ_iff.mp hlt
    have hspec := sumsetThreshold_spec (p := 5) (S := {0, 1}) (E := {0, 1})
      (by decide) (by decide) 1 hm (fun _ ↦ 1) (by decide)
    exact hspec fun z hz ↦ by simpa using hz
  exact le_antisymm hle hge

end Witnesses

end SumsetThreshold

end Finset
