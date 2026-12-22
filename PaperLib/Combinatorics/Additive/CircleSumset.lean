module

public import PaperLib.Combinatorics.Additive.SumsetIntersection
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Raikov–Kemperman Sumset Inequality on the Additive Circle

This module proves the Raikov–Kemperman lower bound for sumsets on the additive circle
`AddCircle T = ℝ ⧸ (ℤ ∙ T)` (`0 < T`) equipped with the normalized Haar probability measure
`AddCircle.haarAddCircle`:

1. **Compact sumset bound (`AddCircle.haarAddCircle_add_ge_min`,
   `AddCircle.haarAddCircle_real_add_ge_min`)**: for nonempty compact subsets `A, B ⊆ AddCircle T`,
   `min 1 (haarAddCircle A + haarAddCircle B) ≤ haarAddCircle (A + B)` (and similarly for
   `haarAddCircle.real`), with strict additivity `haarAddCircle A + haarAddCircle B ≤
   haarAddCircle (A + B)` whenever `A + B ≠ Set.univ`.
2. **Measurable extension (`AddCircle.haarAddCircle_add_ge_min_measurable`)**: by inner
   regularity of finite Borel measures on `AddCircle T` with respect to compact sets, the bound
   extends to arbitrary nonempty measurable subsets `A, B ⊆ AddCircle T`.
3. **Iterated sumset inequality (`AddCircle.haarAddCircle_iterAdd_ge_min`,
   `AddCircle.haarAddCircle_iterAdd_ge_of_ne_univ`,
   `AddCircle.haarAddCircle_real_iterAdd_ge_min`,
   `AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ`)**: for any nonempty compact subset
   `A ⊆ AddCircle T` and positive integer order `m : ℕ+`,
   `min 1 ((m : ℝ≥0∞) * haarAddCircle A) ≤ haarAddCircle (Set.iterAdd m A)`.
4. **Positive and sharpness witnesses (under standard Lean axioms)**: equality witnesses in
   `UnitAddCircle` both below `1` and hitting the `min 1` cap, together with an empty-set
   counterexample demonstrating that nonemptiness of both summands is essential.

## Main declarations

* `AddCircle.haarAddCircle_add_ge_min`, `AddCircle.haarAddCircle_real_add_ge_min`:
  Raikov–Kemperman lower bound for compact subsets of `AddCircle T`.
* `AddCircle.haarAddCircle_add_ge_of_ne_univ`, `AddCircle.haarAddCircle_real_add_ge_of_ne_univ`:
  additive lower bound when `A + B ≠ Set.univ`.
* `AddCircle.haarAddCircle_add_ge_min_measurable`:
  measurable extension via inner compact regularity.
* `AddCircle.haarAddCircle_iterAdd_ge_min`, `AddCircle.haarAddCircle_real_iterAdd_ge_min`,
  `AddCircle.haarAddCircle_iterAdd_ge_of_ne_univ`,
  `AddCircle.haarAddCircle_real_iterAdd_ge_of_ne_univ`:
  iterated `m`-fold sumset inequalities on `AddCircle T`.
* `AddCircle.exists_compact_add_eq_unitAddCircle_witness`,
  `AddCircle.exists_compact_add_cap_one_witness`,
  `AddCircle.exists_empty_add_sharpness_witness`:
  positive tightness and empty-set sharpness witnesses under standard Lean axioms.

## References

* Anup Rao, Amir Yehudayoff, *Anti-concentration in most directions*, arXiv:1811.06510 (2018)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Pointwise Topology

namespace AddCircle

section CompactSumset

private noncomputable def circleBin (T : ℝ) (p : ℕ) (k : ZMod p) : Set (AddCircle T) :=
  ((↑) : ℝ → AddCircle T) '' Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p)

private lemma mem_circleBin_iff {T : ℝ} [hT : Fact (0 < T)] {p : ℕ} [NeZero p]
    {k : ZMod p} {y : AddCircle T} :
    y ∈ circleBin T p k ↔
      (equivIoc T 0 y : ℝ) ∈ Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p) := by
  have hTpos : 0 < T := hT.out
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hklt : (k.val : ℝ) + 1 ≤ p := by
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  have hsub : Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p) ⊆ Ioc 0 (0 + T) := by
    intro t ⟨ht1, ht2⟩
    refine ⟨lt_of_le_of_lt (by positivity) ht1, ?_⟩
    rw [zero_add]
    calc
      t ≤ ((k.val : ℝ) + 1) * T / p := ht2
      _ ≤ (p : ℝ) * T / p := by gcongr
      _ = T := mul_div_cancel_left₀ T hppos.ne'
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht' : t ∈ Ioc 0 (0 + T) := hsub ht
    rw [equivIoc_coe_of_mem ht']
    exact ht
  · intro hy
    refine ⟨(equivIoc T 0 y : ℝ), hy, ?_⟩
    exact coe_equivIoc

private lemma measurableSet_circleBin {T : ℝ} [Fact (0 < T)] {p : ℕ} [NeZero p]
    (k : ZMod p) : MeasurableSet (circleBin T p k) := by
  have heq : circleBin T p k = (equivIoc T 0) ⁻¹'
      {x : Ioc (0 : ℝ) (0 + T) |
        (x : ℝ) ∈ Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p)} := by
    ext y
    exact mem_circleBin_iff
  rw [heq]
  exact ((measurableEquivIoc T 0).measurable)
    (measurable_subtypeVal measurableSet_Ioc)

private lemma circleBin_disjoint {T : ℝ} [hT : Fact (0 < T)] {p : ℕ} [NeZero p] :
    Pairwise fun k₁ k₂ ↦ Disjoint (circleBin T p k₁) (circleBin T p k₂) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_circleBin_iff] at hy₁ hy₂
  have hTp : 0 < T / p := div_pos hT.out (Nat.cast_pos.mpr (NeZero.pos p))
  have h12 : (k₁.val : ℝ) * (T / p) < ((k₂.val : ℝ) + 1) * (T / p) := by
    have a1 : (k₁.val : ℝ) * T / p < (equivIoc T 0 y : ℝ) := hy₁.1
    have a2 : (equivIoc T 0 y : ℝ) ≤ ((k₂.val : ℝ) + 1) * T / p := hy₂.2
    nlinarith [mul_div_assoc (k₁.val : ℝ) T p, mul_div_assoc ((k₂.val : ℝ) + 1) T p]
  have h21 : (k₂.val : ℝ) * (T / p) < ((k₁.val : ℝ) + 1) * (T / p) := by
    have a1 : (k₂.val : ℝ) * T / p < (equivIoc T 0 y : ℝ) := hy₂.1
    have a2 : (equivIoc T 0 y : ℝ) ≤ ((k₁.val : ℝ) + 1) * T / p := hy₁.2
    nlinarith [mul_div_assoc (k₂.val : ℝ) T p, mul_div_assoc ((k₁.val : ℝ) + 1) T p]
  have h12' : k₁.val < k₂.val + 1 := by
    have : (k₁.val : ℝ) < (k₂.val : ℝ) + 1 := lt_of_mul_lt_mul_right h12 hTp.le
    exact_mod_cast this
  have h21' : k₂.val < k₁.val + 1 := by
    have : (k₂.val : ℝ) < (k₁.val : ℝ) + 1 := lt_of_mul_lt_mul_right h21 hTp.le
    exact_mod_cast this
  exact hne (ZMod.val_injective p (by omega))

private lemma iUnion_circleBin {T : ℝ} [hT : Fact (0 < T)] {p : ℕ} [NeZero p] :
    ⋃ k : ZMod p, circleBin T p k = Set.univ := by
  ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hTpos : 0 < T := hT.out
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have ht := (equivIoc T 0 y).property
  have ht1 : 0 < (equivIoc T 0 y : ℝ) := ht.1
  have ht2 : (equivIoc T 0 y : ℝ) ≤ T := by simpa using ht.2
  set t : ℝ := (equivIoc T 0 y : ℝ)
  have hpt_pos : 0 < (p : ℝ) * t / T := by positivity
  have hpt_le : (p : ℝ) * t / T ≤ p := by
    calc
      (p : ℝ) * t / T ≤ (p : ℝ) * T / T := by gcongr
      _ = p := mul_div_cancel_right₀ (p : ℝ) hTpos.ne'
  set m : ℕ := Nat.ceil ((p : ℝ) * t / T)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hpt_pos
  have hm_le : m ≤ p := Nat.ceil_le.mpr hpt_le
  set k : ZMod p := ((m - 1 : ℕ) : ZMod p)
  have hk_val : k.val = m - 1 := by
    dsimp [k]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine Set.mem_iUnion.mpr ⟨k, mem_circleBin_iff.mpr ?_⟩
  rw [hk_val]
  have hsub_lt : ((m - 1 : ℕ) : ℝ) < (p : ℝ) * t / T := by
    have : (m - 1 : ℕ) < m := Nat.sub_lt hm_pos Nat.one_pos
    exact Nat.lt_ceil.mp this
  have hle_ceil : (p : ℝ) * t / T ≤ ((m - 1 : ℕ) : ℝ) + 1 := by
    have h1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      norm_cast
      omega
    rw [h1]
    exact Nat.le_ceil _
  constructor
  · calc
      ((m - 1 : ℕ) : ℝ) * T / p
        < ((p : ℝ) * t / T) * T / p := by gcongr
      _ = t := by field_simp
  · calc
      t = ((p : ℝ) * t / T) * T / p := by field_simp
      _ ≤ (((m - 1 : ℕ) : ℝ) + 1) * T / p := by gcongr

private lemma haarAddCircle_circleBin {T : ℝ} [hT : Fact (0 < T)] {p : ℕ} [NeZero p]
    (k : ZMod p) :
    (haarAddCircle : Measure (AddCircle T)) (circleBin T p k) = (p : ℝ≥0∞)⁻¹ := by
  have hTpos : 0 < T := hT.out
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hklt : (k.val : ℝ) + 1 ≤ p := by
    exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt k)
  have hsub : Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p) ⊆ Ioc 0 (0 + T) := by
    intro t ⟨ht1, ht2⟩
    refine ⟨lt_of_le_of_lt (by positivity) ht1, ?_⟩
    rw [zero_add]
    calc
      t ≤ ((k.val : ℝ) + 1) * T / p := ht2
      _ ≤ (p : ℝ) * T / p := by gcongr
      _ = T := mul_div_cancel_left₀ T hppos.ne'
  have hpre : QuotientAddGroup.mk ⁻¹' circleBin T p k ∩ Ioc 0 (0 + T) =
      Ioc ((k.val : ℝ) * T / p) (((k.val : ℝ) + 1) * T / p) := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨ht, ht0⟩
      rw [mem_circleBin_iff] at ht
      change (equivIoc T 0 (t : AddCircle T) : ℝ) ∈ _ at ht
      rwa [equivIoc_coe_of_mem ht0] at ht
    · intro ht
      exact ⟨⟨t, ht, rfl⟩, hsub ht⟩
  have hvol : (volume : Measure (AddCircle T)) (circleBin T p k) = ENNReal.ofReal (T / p) := by
    rw [add_projection_respects_measure T 0 (measurableSet_circleBin k), hpre, Real.volume_Ioc]
    congr 1
    ring
  rw [volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hvol
  have hTne0 : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hTpos).ne'
  have hTneTop : ENNReal.ofReal T ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : ENNReal.ofReal T * (haarAddCircle : Measure (AddCircle T)) (circleBin T p k) =
      ENNReal.ofReal T * (p : ℝ≥0∞)⁻¹ := by
    rw [hvol, div_eq_mul_inv, ENNReal.ofReal_mul hTpos.le]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos hppos, ENNReal.ofReal_natCast]
  exact (ENNReal.mul_right_inj hTne0 hTneTop).mp heq

private lemma dist_add_mem_circleBin_le {T : ℝ} [hT : Fact (0 < T)] {p : ℕ} [NeZero p]
    {k₁ k₂ : ZMod p} {a b z : AddCircle T}
    (ha : a ∈ circleBin T p k₁) (hb : b ∈ circleBin T p k₂) (hz : z ∈ circleBin T p (k₁ + k₂)) :
    dist z (a + b) ≤ 2 * T / p := by
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := ha
  obtain ⟨y, ⟨hy1, hy2⟩, rfl⟩ := hb
  obtain ⟨w, ⟨hw1, hw2⟩, rfl⟩ := hz
  have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hTpos : 0 < T := hT.out
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hmod : (k₁ + k₂).val = (k₁.val + k₂.val) % p := by simp [ZMod.val_add]
  let q : ℕ := (k₁.val + k₂.val) / p
  have hdivmod : k₁.val + k₂.val = p * q + (k₁ + k₂).val := by
    rw [hmod]
    exact (Nat.div_add_mod (k₁.val + k₂.val) p).symm
  let δ : ℝ := (w - ((k₁ + k₂).val : ℝ) * T / p) - (x - (k₁.val : ℝ) * T / p) -
    (y - (k₂.val : ℝ) * T / p)
  have hdiff_eq : w - (x + y) + (q : ℝ) * T = δ := by
    have hq : ((k₁.val : ℝ) + (k₂.val : ℝ)) = (p : ℝ) * (q : ℝ) + ((k₁ + k₂).val : ℝ) := by
      exact_mod_cast hdivmod
    have hqT : ((k₁.val : ℝ) * T / p + (k₂.val : ℝ) * T / p) -
        ((k₁ + k₂).val : ℝ) * T / p = (q : ℝ) * T := by
      calc
        ((k₁.val : ℝ) * T / p + (k₂.val : ℝ) * T / p) - ((k₁ + k₂).val : ℝ) * T / p
          = (((k₁.val : ℝ) + (k₂.val : ℝ)) - ((k₁ + k₂).val : ℝ)) * T / p := by ring
        _ = ((p : ℝ) * (q : ℝ)) * T / p := by rw [hq]; ring
        _ = (q : ℝ) * T := by field_simp
    calc
      w - (x + y) + (q : ℝ) * T
        = w - (x + y) + (((k₁.val : ℝ) * T / p + (k₂.val : ℝ) * T / p) -
            ((k₁ + k₂).val : ℝ) * T / p) := by rw [hqT]
      _ = δ := by dsimp [δ]; ring
  have hcoe_eq :
      (↑w : AddCircle T) - ((↑x : AddCircle T) + (↑y : AddCircle T)) = (↑δ : AddCircle T) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub]
    apply QuotientAddGroup.eq.mpr
    refine ⟨(q : ℤ), ?_⟩
    change (q : ℤ) • T = -(w - (x + y)) + δ
    rw [zsmul_eq_mul, Int.cast_natCast]
    linarith [hdiff_eq]
  have hδ_le : |δ| ≤ 2 * T / p := by
    have hw_lo : 0 < w - ((k₁ + k₂).val : ℝ) * T / p := sub_pos.mpr hw1
    have hw_hi : w - ((k₁ + k₂).val : ℝ) * T / p ≤ T / p := by
      calc
        w - ((k₁ + k₂).val : ℝ) * T / p ≤ ((k₁ + k₂).val + 1 : ℝ) * T / p -
            ((k₁ + k₂).val : ℝ) * T / p := by gcongr
        _ = T / p := by ring
    have hx_lo : 0 < x - (k₁.val : ℝ) * T / p := sub_pos.mpr hx1
    have hx_hi : x - (k₁.val : ℝ) * T / p ≤ T / p := by
      calc
        x - (k₁.val : ℝ) * T / p ≤ ((k₁.val : ℝ) + 1) * T / p - (k₁.val : ℝ) * T / p := by
          gcongr
        _ = T / p := by ring
    have hy_lo : 0 < y - (k₂.val : ℝ) * T / p := sub_pos.mpr hy1
    have hy_hi : y - (k₂.val : ℝ) * T / p ≤ T / p := by
      calc
        y - (k₂.val : ℝ) * T / p ≤ ((k₂.val : ℝ) + 1) * T / p - (k₂.val : ℝ) * T / p := by
          gcongr
        _ = T / p := by ring
    have hTp0 : 0 ≤ T / p := div_nonneg hTpos.le hppos.le
    have h2Tp : 2 * T / p = T / p + T / p := by ring
    rw [h2Tp]
    exact abs_le.mpr ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  calc
    dist (↑w : AddCircle T) ((↑x : AddCircle T) + (↑y : AddCircle T))
      = ‖(↑w : AddCircle T) - ((↑x : AddCircle T) + (↑y : AddCircle T))‖ := dist_eq_norm _ _
    _ = ‖(↑δ : AddCircle T)‖ := by rw [hcoe_eq]
    _ = Metric.infDist 0 {m : ℝ | (m : AddCircle T) = (↑δ : AddCircle T)} :=
      QuotientAddGroup.norm_eq_infDist _
    _ ≤ dist (0 : ℝ) δ := Metric.infDist_le_dist_of_mem rfl
    _ = |δ| := by simp
    _ ≤ 2 * T / p := hδ_le

private lemma haarAddCircle_cthickening_add_ge {T : ℝ} [hT : Fact (0 < T)] {p : ℕ}
    [hp : Fact p.Prime] {A B : Set (AddCircle T)} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B - (p : ℝ≥0∞)⁻¹) ≤
      haarAddCircle (Metric.cthickening (2 * T / p) (A + B)) := by
  classical
  have hTpos : 0 < T := hT.out
  have hppos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  let S : Finset (ZMod p) := Finset.univ.filter fun k ↦ (A ∩ circleBin T p k).Nonempty
  let U : Finset (ZMod p) := Finset.univ.filter fun k ↦ (B ∩ circleBin T p k).Nonempty
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    have haU : a ∈ ⋃ k : ZMod p, circleBin T p k := by rw [iUnion_circleBin]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp haU
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨a, ha, hk⟩⟩⟩
  have hUne : U.Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    have hbU : b ∈ ⋃ k : ZMod p, circleBin T p k := by rw [iUnion_circleBin]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hbU
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨b, hb, hk⟩⟩⟩
  have hA_cov : A ⊆ ⋃ k ∈ S, circleBin T p k := by
    intro a ha
    have haU : a ∈ ⋃ k : ZMod p, circleBin T p k := by rw [iUnion_circleBin]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp haU
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨a, ha, hk⟩⟩) hk
  have hB_cov : B ⊆ ⋃ k ∈ U, circleBin T p k := by
    intro b hb
    have hbU : b ∈ ⋃ k : ZMod p, circleBin T p k := by rw [iUnion_circleBin]; trivial
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hbU
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨b, hb, hk⟩⟩) hk
  have hA_le : haarAddCircle A ≤ (S.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    calc
      haarAddCircle A ≤ haarAddCircle (⋃ k ∈ S, circleBin T p k) := measure_mono hA_cov
      _ ≤ ∑ k ∈ S, haarAddCircle (circleBin T p k) := measure_biUnion_finset_le S (circleBin T p)
      _ = ∑ _k ∈ S, (p : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun k _ ↦ haarAddCircle_circleBin k
      _ = (S.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by simp
  have hB_le : haarAddCircle B ≤ (U.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    calc
      haarAddCircle B ≤ haarAddCircle (⋃ k ∈ U, circleBin T p k) := measure_mono hB_cov
      _ ≤ ∑ k ∈ U, haarAddCircle (circleBin T p k) := measure_biUnion_finset_le U (circleBin T p)
      _ = ∑ _k ∈ U, (p : ℝ≥0∞)⁻¹ := Finset.sum_congr rfl fun k _ ↦ haarAddCircle_circleBin k
      _ = (U.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by simp
  have hsum_sub : ⋃ m ∈ S + U, circleBin T p m ⊆ Metric.cthickening (2 * T / p) (A + B) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    obtain ⟨m, hm, hzm⟩ := hz
    obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := Finset.mem_add.mp hm
    obtain ⟨a, haA, haBin⟩ := (Finset.mem_filter.mp hk₁).2
    obtain ⟨b, hbB, hbBin⟩ := (Finset.mem_filter.mp hk₂).2
    rw [Metric.mem_cthickening_iff]
    calc
      Metric.infEDist z (A + B) ≤ edist z (a + b) :=
        Metric.infEDist_le_edist_of_mem (Set.add_mem_add haA hbB)
      _ = ENNReal.ofReal (dist z (a + b)) := edist_dist z (a + b)
      _ ≤ ENNReal.ofReal (2 * T / p) :=
        ENNReal.ofReal_le_ofReal (dist_add_mem_circleBin_le haBin hbBin hzm)
  have hdisj : ((S + U : Finset (ZMod p)) : Set (ZMod p)).PairwiseDisjoint (circleBin T p) :=
    fun _ _ _ _ hne ↦ circleBin_disjoint hne
  have hmeas_bin : ∀ m ∈ S + U, MeasurableSet (circleBin T p m) :=
    fun m _ ↦ measurableSet_circleBin m
  have hU_meas : haarAddCircle (⋃ m ∈ S + U, circleBin T p m) =
      ((S + U).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    rw [measure_biUnion_finset hdisj hmeas_bin]
    simp [haarAddCircle_circleBin]
  have hcd := ZMod.cauchy_davenport hp.out hSne hUne
  have hpne0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpneTop : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hcd_ennreal : min 1 (((S.card + U.card - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) ≤
      ((S + U).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    rcases le_total p (S.card + U.card - 1) with hle | hle
    · rw [min_eq_left]
      · have h1 : (1 : ℝ≥0∞) = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel hpne0 hpneTop).symm
        rw [h1]
        have hcd' : p ≤ (S + U).card := by
          have := hcd
          rwa [min_eq_left hle] at this
        gcongr
      · have h1 : (1 : ℝ≥0∞) = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel hpne0 hpneTop).symm
        rw [h1]
        gcongr
    · rw [min_eq_right]
      · have hcd' : S.card + U.card - 1 ≤ (S + U).card := by
          have := hcd
          rwa [min_eq_right hle] at this
        gcongr
      · have h1 : (1 : ℝ≥0∞) = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel hpne0 hpneTop).symm
        rw [h1]
        gcongr
  have h1S : 1 ≤ S.card := hSne.card_pos
  have h_sub_ineq :
      haarAddCircle A + haarAddCircle B - (p : ℝ≥0∞)⁻¹ ≤
        ((S.card + U.card - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := by
    have hnat : ((S.card + U.card - 1 : ℕ) : ℝ≥0∞) =
        (S.card : ℝ≥0∞) + (U.card : ℝ≥0∞) - 1 := by
      have hle : 1 ≤ S.card + U.card := le_trans h1S (Nat.le_add_right _ _)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hle
      have hk' : (S.card : ℝ≥0∞) + (U.card : ℝ≥0∞) = (k : ℝ≥0∞) + 1 := by exact_mod_cast hk
      rw [hk, Nat.add_sub_cancel, hk', ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
    rw [hnat, ENNReal.sub_mul (fun _ _ ↦ ENNReal.inv_ne_top.mpr hpne0), one_mul, add_mul]
    exact tsub_le_tsub (add_le_add hA_le hB_le) le_rfl
  calc
    min 1 (haarAddCircle A + haarAddCircle B - (p : ℝ≥0∞)⁻¹)
      ≤ min 1 (((S.card + U.card - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) := min_le_min le_rfl h_sub_ineq
    _ ≤ ((S + U).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ := hcd_ennreal
    _ = haarAddCircle (⋃ m ∈ S + U, circleBin T p m) := hU_meas.symm
    _ ≤ haarAddCircle (Metric.cthickening (2 * T / p) (A + B)) := measure_mono hsum_sub

/-- **Raikov–Kemperman sumset inequality on `AddCircle T` (compact case)**: for nonempty compact
subsets `A, B` of the additive circle `AddCircle T` (`0 < T`), the normalized Haar probability
measure of `A + B` satisfies `min 1 (haarAddCircle A + haarAddCircle B) ≤ haarAddCircle (A + B)`. -/
theorem haarAddCircle_add_ge_min {T : ℝ} [hT : Fact (0 < T)] {A B : Set (AddCircle T)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B) ≤
      haarAddCircle (A + B) := by
  have hTpos : 0 < T := hT.out
  let δ : ℕ → ℝ := fun n ↦ 2 * T / (n + 1 : ℝ)
  let p : ℕ → ℕ := fun n ↦ Classical.choose (Nat.exists_infinite_primes (n + 1))
  have hp_spec : ∀ n : ℕ, n + 1 ≤ p n ∧ (p n).Prime :=
    fun n ↦ Classical.choose_spec (Nat.exists_infinite_primes (n + 1))
  have hAB_compact : IsCompact (A + B) := hA.add hB
  have hAB_closed : IsClosed (A + B) := hAB_compact.isClosed
  have hinter : (⋂ n : ℕ, Metric.cthickening (δ n) (A + B)) = A + B := by
    ext z
    constructor
    · intro hz
      rw [← hAB_closed.closure_eq, Metric.mem_closure_iff_infEDist_zero]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < (ε : ℝ) / (2 * T))
      have hle : Metric.infEDist z (A + B) ≤ ENNReal.ofReal (δ n) :=
        Metric.mem_cthickening_iff.mp (Set.mem_iInter.mp hz n)
      refine hle.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_coe_nnreal.le)
      have hn' : (2 * T) / ((n : ℝ) + 1) < (ε : ℝ) := by
        rw [one_div] at hn
        have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)).mp hn
        rw [div_eq_mul_inv, mul_comm]
        exact hlt
      exact le_of_lt hn'
    · intro hz
      refine Set.mem_iInter.mpr fun n ↦ ?_
      exact Metric.mem_cthickening_iff.mpr <|
        (Metric.infEDist_le_edist_of_mem hz).trans (by simp)
  have htend_meas : Tendsto (fun n ↦ (haarAddCircle : Measure (AddCircle T))
      (Metric.cthickening (δ n) (A + B))) atTop (nhds (haarAddCircle (A + B))) := by
    conv_rhs => rw [← hinter]
    refine tendsto_measure_iInter_atTop (fun n ↦ Metric.isClosed_cthickening.nullMeasurableSet)
      (fun m n hmn ↦ ?_)
      ⟨0, measure_ne_top haarAddCircle _⟩
    dsimp [δ]
    exact Metric.cthickening_mono (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * T)
      (by positivity : (0 : ℝ) < (m : ℝ) + 1) (add_le_add (Nat.cast_le.mpr hmn) le_rfl)) (A + B)
  have hlow : ∀ n : ℕ,
      min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B - (p n : ℝ≥0∞)⁻¹) ≤
        haarAddCircle (Metric.cthickening (δ n) (A + B)) := by
    intro n
    have : Fact (p n).Prime := ⟨(hp_spec n).2⟩
    refine (haarAddCircle_cthickening_add_ge hAne hBne).trans (measure_mono ?_)
    have hpn : (n + 1 : ℝ) ≤ p n := by exact_mod_cast (hp_spec n).1
    dsimp [δ]
    exact Metric.cthickening_mono (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2 * T)
      (by positivity : (0 : ℝ) < (n : ℝ) + 1) hpn) (A + B)
  have htend_inv : Tendsto (fun n : ℕ ↦ (p n : ℝ≥0∞)⁻¹) atTop (nhds 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : (N : ℝ≥0∞) ≤ p n := by
      have : N ≤ p n := le_trans hn (le_trans (Nat.le_succ n) (hp_spec n).1)
      exact_mod_cast this
    rcases eq_or_ne N 0 with rfl | hN0
    · rw [Nat.cast_zero, ENNReal.inv_zero] at hN
      exact absurd hN not_top_lt
    · exact (ENNReal.inv_le_inv.mpr h1).trans hN.le
  have htend_lhs : Tendsto (fun n ↦ min (1 : ℝ≥0∞)
      ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B - (p n : ℝ≥0∞)⁻¹)) atTop
      (nhds (min 1 (haarAddCircle A + haarAddCircle B))) := by
    have hne : (haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
    have hsub : Tendsto (fun n ↦ (haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B -
        (p n : ℝ≥0∞)⁻¹) atTop (nhds (haarAddCircle A + haarAddCircle B - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds htend_inv (Or.inl hne)
    rw [tsub_zero] at hsub
    exact tendsto_const_nhds.min hsub
  exact le_of_tendsto_of_tendsto htend_lhs htend_meas (Eventually.of_forall hlow)

/-- Real-valued form of `AddCircle.haarAddCircle_add_ge_min` for nonempty compact subsets
`A, B ⊆ AddCircle T`. -/
theorem haarAddCircle_real_add_ge_min {T : ℝ} [Fact (0 < T)] {A B : Set (AddCircle T)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    min 1 ((haarAddCircle : Measure (AddCircle T)).real A + haarAddCircle.real B) ≤
      haarAddCircle.real (A + B) := by
  have h := haarAddCircle_add_ge_min hA hB hAne hBne
  have h1 : (haarAddCircle : Measure (AddCircle T)) (A + B) ≠ ⊤ := measure_ne_top _ _
  have hto := ENNReal.toReal_mono h1 h
  rw [ENNReal.toReal_min ENNReal.one_ne_top
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
    ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
  simpa only [Measure.real_def] using hto

/-- When `A, B ⊆ AddCircle T` are nonempty compact sets whose sumset is not all of `AddCircle T`,
the normalized Haar probability measure satisfies
`haarAddCircle A + haarAddCircle B ≤ haarAddCircle (A + B)`. -/
theorem haarAddCircle_add_ge_of_ne_univ {T : ℝ} [Fact (0 < T)] {A B : Set (AddCircle T)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hne : A + B ≠ Set.univ) :
    (haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B ≤ haarAddCircle (A + B) := by
  have hopen : IsOpen (A + B)ᶜ := (hA.add hB).isClosed.isOpen_compl
  have hcne : ((A + B)ᶜ).Nonempty := Set.nonempty_compl.mpr hne
  have hpos : 0 < (haarAddCircle : Measure (AddCircle T)) (A + B)ᶜ :=
    hopen.measure_pos haarAddCircle hcne
  have hlt : (haarAddCircle : Measure (AddCircle T)) (A + B) < 1 := by
    have huniv : haarAddCircle (A + B) + haarAddCircle (A + B)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right ((hA.add hB).isClosed.measurableSet.compl),
        Set.union_compl_self, measure_univ]
    have h1_lt : haarAddCircle (A + B) < haarAddCircle (A + B) + haarAddCircle (A + B)ᶜ :=
      ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
    rwa [huniv] at h1_lt
  have hmin := haarAddCircle_add_ge_min hA hB hAne hBne
  rcases le_or_gt 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B) with h1 | h1
  · rw [min_eq_left h1] at hmin
    exact absurd (lt_of_le_of_lt hmin hlt) (lt_irrefl _)
  · rwa [min_eq_right h1.le] at hmin

/-- Real-valued form of `AddCircle.haarAddCircle_add_ge_of_ne_univ`. -/
theorem haarAddCircle_real_add_ge_of_ne_univ {T : ℝ} [Fact (0 < T)] {A B : Set (AddCircle T)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hne : A + B ≠ Set.univ) :
    (haarAddCircle : Measure (AddCircle T)).real A + haarAddCircle.real B ≤
      haarAddCircle.real (A + B) := by
  have h := haarAddCircle_add_ge_of_ne_univ hA hB hAne hBne hne
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
  simpa only [Measure.real_def] using hto

end CompactSumset

section MeasurableAndIterated

/-- **Raikov–Kemperman sumset inequality on `AddCircle T` (measurable case)**: for nonempty
measurable subsets `A, B` of `AddCircle T` (`0 < T`),
`min 1 (haarAddCircle A + haarAddCircle B) ≤ haarAddCircle (A + B)`. -/
theorem haarAddCircle_add_ge_min_measurable {T : ℝ} [Fact (0 < T)] {A B : Set (AddCircle T)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B) ≤
      haarAddCircle (A + B) := by
  have hreg : (haarAddCircle : Measure (AddCircle T)).InnerRegularWRT
      (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet :=
    innerRegular_isCompact_isClosed_measurableSet_of_finite haarAddCircle
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_pos.mpr hε).ne'
  obtain ⟨K₁, hK₁A, hK₁c, hK₁m⟩ : ∃ K₁ ⊆ A, IsCompact K₁ ∧
      haarAddCircle A ≤ haarAddCircle K₁ + (ε : ℝ≥0∞) / 2 := by
    by_cases hA0 : (haarAddCircle : Measure (AddCircle T)) A ≤ (ε : ℝ≥0∞) / 2
    · exact ⟨{a₀}, Set.singleton_subset_iff.mpr ha₀, isCompact_singleton,
        hA0.trans le_add_self⟩
    · have hAgt : (ε : ℝ≥0∞) / 2 < haarAddCircle A := lt_of_not_ge hA0
      have hlt : (haarAddCircle : Measure (AddCircle T)) A - (ε : ℝ≥0∞) / 2 <
          haarAddCircle A :=
        ENNReal.sub_lt_self (measure_ne_top _ _) (lt_trans hε2 hAgt).ne' hε2.ne'
      obtain ⟨K₁, hK₁A, ⟨hK₁c, _⟩, hK₁lt⟩ := hreg hA _ hlt
      exact ⟨K₁, hK₁A, hK₁c, (tsub_le_iff_left.mp hK₁lt.le).trans (by rw [add_comm])⟩
  obtain ⟨K₂, hK₂B, hK₂c, hK₂m⟩ : ∃ K₂ ⊆ B, IsCompact K₂ ∧
      haarAddCircle B ≤ haarAddCircle K₂ + (ε : ℝ≥0∞) / 2 := by
    by_cases hB0 : (haarAddCircle : Measure (AddCircle T)) B ≤ (ε : ℝ≥0∞) / 2
    · exact ⟨{b₀}, Set.singleton_subset_iff.mpr hb₀, isCompact_singleton,
        hB0.trans le_add_self⟩
    · have hBgt : (ε : ℝ≥0∞) / 2 < haarAddCircle B := lt_of_not_ge hB0
      have hlt : (haarAddCircle : Measure (AddCircle T)) B - (ε : ℝ≥0∞) / 2 <
          haarAddCircle B :=
        ENNReal.sub_lt_self (measure_ne_top _ _) (lt_trans hε2 hBgt).ne' hε2.ne'
      obtain ⟨K₂, hK₂B, ⟨hK₂c, _⟩, hK₂lt⟩ := hreg hB _ hlt
      exact ⟨K₂, hK₂B, hK₂c, (tsub_le_iff_left.mp hK₂lt.le).trans (by rw [add_comm])⟩
  let K₁' := insert a₀ K₁
  let K₂' := insert b₀ K₂
  have hK₁'c : IsCompact K₁' := isCompact_singleton.union hK₁c
  have hK₂'c : IsCompact K₂' := isCompact_singleton.union hK₂c
  have hK₁'A : K₁' ⊆ A := Set.insert_subset ha₀ hK₁A
  have hK₂'B : K₂' ⊆ B := Set.insert_subset hb₀ hK₂B
  have hsum : haarAddCircle A + haarAddCircle B ≤
      haarAddCircle K₁' + haarAddCircle K₂' + (ε : ℝ≥0∞) := by
    have hm₁ : haarAddCircle A ≤ haarAddCircle K₁' + (ε : ℝ≥0∞) / 2 :=
      hK₁m.trans (add_le_add (measure_mono (Set.subset_insert _ _)) le_rfl)
    have hm₂ : haarAddCircle B ≤ haarAddCircle K₂' + (ε : ℝ≥0∞) / 2 :=
      hK₂m.trans (add_le_add (measure_mono (Set.subset_insert _ _)) le_rfl)
    calc
      haarAddCircle A + haarAddCircle B
        ≤ (haarAddCircle K₁' + (ε : ℝ≥0∞) / 2) + (haarAddCircle K₂' + (ε : ℝ≥0∞) / 2) :=
          add_le_add hm₁ hm₂
      _ = haarAddCircle K₁' + haarAddCircle K₂' + ((ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2) := by ring
      _ = haarAddCircle K₁' + haarAddCircle K₂' + (ε : ℝ≥0∞) := by rw [ENNReal.add_halves]
  have hmin : min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B) ≤
      min 1 (haarAddCircle K₁' + haarAddCircle K₂') + (ε : ℝ≥0∞) := by
    have h1 : min 1 ((haarAddCircle : Measure (AddCircle T)) A + haarAddCircle B) ≤
        min (1 + (ε : ℝ≥0∞)) (haarAddCircle K₁' + haarAddCircle K₂' + (ε : ℝ≥0∞)) :=
      le_min (le_trans (min_le_left _ _) le_self_add) (le_trans (min_le_right _ _) hsum)
    exact h1.trans (min_add_add_right (1 : ℝ≥0∞) (haarAddCircle K₁' + haarAddCircle K₂')
      (ε : ℝ≥0∞)).le
  refine hmin.trans (add_le_add ?_ le_rfl)
  exact (haarAddCircle_add_ge_min hK₁'c hK₂'c (Set.insert_nonempty _ _)
    (Set.insert_nonempty _ _)).trans (measure_mono (Set.add_subset_add hK₁'A hK₂'B))

/-- **Iterated Raikov–Kemperman sumset inequality on `AddCircle T`**: for any nonempty compact
subset `A ⊆ AddCircle T` (`0 < T`) and positive integer order `m : ℕ+`,
`min 1 ((m : ℝ≥0∞) * haarAddCircle A) ≤ haarAddCircle (Set.iterAdd m A)`. -/
theorem haarAddCircle_iterAdd_ge_min {T : ℝ} [Fact (0 < T)] {A : Set (AddCircle T)}
    (hA : IsCompact A) (hAne : A.Nonempty) (m : ℕ+) :
    min 1 ((m : ℝ≥0∞) * (haarAddCircle : Measure (AddCircle T)) A) ≤
      haarAddCircle (Set.iterAdd m A) := by
  induction m using PNat.recOn with
  | one =>
    simp only [PNat.val_ofNat, Nat.cast_one, one_mul, Set.iterAdd_one]
    exact min_le_right _ _
  | succ m ih =>
    rw [Set.iterAdd_succ]
    have hm_compact : IsCompact (Set.iterAdd m A) := hA.iterAdd m
    have hm_ne : (Set.iterAdd m A).Nonempty := hAne.iterAdd m
    have hstep := haarAddCircle_add_ge_min hm_compact hA hm_ne hAne
    have hcast : (((m + 1 : ℕ+) : ℕ) : ℝ≥0∞) * haarAddCircle A =
        (m : ℝ≥0∞) * haarAddCircle A + haarAddCircle A := by
      rw [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [hcast]
    have h1 : min 1 ((m : ℝ≥0∞) * haarAddCircle A + haarAddCircle A) ≤
        min 1 (min 1 ((m : ℝ≥0∞) * haarAddCircle A) + haarAddCircle A) := by
      rcases le_total 1 ((m : ℝ≥0∞) * haarAddCircle A) with hm1 | hm1
      · rw [min_eq_left hm1]
        have hm2 : 1 ≤ (m : ℝ≥0∞) * haarAddCircle A + haarAddCircle A :=
          hm1.trans le_self_add
        have hm3 : 1 ≤ 1 + haarAddCircle A := le_self_add
        rw [min_eq_left hm2, min_eq_left hm3]
      · rw [min_eq_right hm1]
    exact h1.trans ((min_le_min le_rfl (add_le_add ih le_rfl)).trans hstep)

/-- Real-valued form of `AddCircle.haarAddCircle_iterAdd_ge_min`. -/
theorem haarAddCircle_real_iterAdd_ge_min {T : ℝ} [Fact (0 < T)] {A : Set (AddCircle T)}
    (hA : IsCompact A) (hAne : A.Nonempty) (m : ℕ+) :
    min 1 ((m : ℝ) * (haarAddCircle : Measure (AddCircle T)).real A) ≤
      haarAddCircle.real (Set.iterAdd m A) := by
  have h := haarAddCircle_iterAdd_ge_min hA hAne m
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_min ENNReal.one_ne_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  simpa only [Measure.real_def] using hto

/-- When `Set.iterAdd m A ≠ Set.univ` for a nonempty compact subset `A ⊆ AddCircle T`,
`(m : ℝ≥0∞) * haarAddCircle A ≤ haarAddCircle (Set.iterAdd m A)`. -/
theorem haarAddCircle_iterAdd_ge_of_ne_univ {T : ℝ} [Fact (0 < T)] {A : Set (AddCircle T)}
    (hA : IsCompact A) (hAne : A.Nonempty) (m : ℕ+) (hne : Set.iterAdd m A ≠ Set.univ) :
    (m : ℝ≥0∞) * (haarAddCircle : Measure (AddCircle T)) A ≤
      haarAddCircle (Set.iterAdd m A) := by
  have hopen : IsOpen (Set.iterAdd m A)ᶜ := (hA.iterAdd m).isClosed.isOpen_compl
  have hcne : (Set.iterAdd m A)ᶜ.Nonempty := Set.nonempty_compl.mpr hne
  have hpos : 0 < (haarAddCircle : Measure (AddCircle T)) (Set.iterAdd m A)ᶜ :=
    hopen.measure_pos haarAddCircle hcne
  have hlt : (haarAddCircle : Measure (AddCircle T)) (Set.iterAdd m A) < 1 := by
    have huniv : haarAddCircle (Set.iterAdd m A) + haarAddCircle (Set.iterAdd m A)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right ((hA.iterAdd m).isClosed.measurableSet.compl),
        Set.union_compl_self, measure_univ]
    have h1_lt : haarAddCircle (Set.iterAdd m A) <
        haarAddCircle (Set.iterAdd m A) + haarAddCircle (Set.iterAdd m A)ᶜ :=
      ENNReal.lt_add_right (measure_ne_top _ _) hpos.ne'
    rwa [huniv] at h1_lt
  have hmin := haarAddCircle_iterAdd_ge_min hA hAne m
  rcases le_or_gt 1 ((m : ℝ≥0∞) * (haarAddCircle : Measure (AddCircle T)) A) with h1 | h1
  · rw [min_eq_left h1] at hmin
    exact absurd (lt_of_le_of_lt hmin hlt) (lt_irrefl _)
  · rwa [min_eq_right h1.le] at hmin

/-- Real-valued form of `AddCircle.haarAddCircle_iterAdd_ge_of_ne_univ`. -/
theorem haarAddCircle_real_iterAdd_ge_of_ne_univ {T : ℝ} [Fact (0 < T)] {A : Set (AddCircle T)}
    (hA : IsCompact A) (hAne : A.Nonempty) (m : ℕ+) (hne : Set.iterAdd m A ≠ Set.univ) :
    (m : ℝ) * (haarAddCircle : Measure (AddCircle T)).real A ≤
      haarAddCircle.real (Set.iterAdd m A) := by
  have h := haarAddCircle_iterAdd_ge_of_ne_univ hA hAne m hne
  have hto := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hto
  simpa only [Measure.real_def] using hto

end MeasurableAndIterated

section Witnesses

private lemma haarAddCircle_singleton_zero :
    (haarAddCircle : Measure UnitAddCircle) {0} = 0 := by
  have hpre : QuotientAddGroup.mk ⁻¹' ({0} : Set UnitAddCircle) ∩ Ioc 0 (0 + 1) = {1} := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨ht0, ht1, ht2⟩
      have h1 : (1 : ℝ) ∈ Ioc 0 (0 + (1 : ℝ)) := by norm_num
      have ht_mem : t ∈ Ioc 0 (0 + (1 : ℝ)) := ⟨ht1, ht2⟩
      have h1zero : ((1 : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨1, by simp⟩
      have hcoe : (t : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := ht0.trans h1zero.symm
      have he1 := equivIoc_coe_of_mem ht_mem
      have he2 := equivIoc_coe_of_mem h1
      rw [hcoe] at he1
      rw [← he1, he2]
    · rintro rfl
      exact ⟨(AddCircle.coe_eq_zero_iff 1).mpr ⟨1, by simp⟩, by norm_num, by norm_num⟩
  have hvol := add_projection_respects_measure 1 0 (measurableSet_singleton 0)
  rw [hpre, Real.volume_singleton, volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul,
    ENNReal.ofReal_one, one_mul] at hvol
  exact hvol

private lemma haarAddCircle_coe_image_Icc {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (haarAddCircle : Measure UnitAddCircle) (((↑) : ℝ → UnitAddCircle) '' Icc 0 b) =
      ENNReal.ofReal b := by
  have hIoc : (((↑) : ℝ → UnitAddCircle) '' Ioc 0 b) ∪ ({0} : Set UnitAddCircle) =
      ((↑) : ℝ → UnitAddCircle) '' Icc 0 b := by
    ext x
    constructor
    · rintro (⟨t, ht, rfl⟩ | rfl)
      · exact ⟨t, Ioc_subset_Icc_self ht, rfl⟩
      · exact ⟨0, ⟨le_rfl, hb0⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, htb⟩, rfl⟩
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact Or.inr rfl
      · exact Or.inl ⟨t, ⟨ht0', htb⟩, rfl⟩
  have hsub : Ioc 0 b ⊆ Ioc 0 (0 + 1) := Ioc_subset_Ioc_right (by linarith)
  have hmeas_ioc : MeasurableSet (((↑) : ℝ → UnitAddCircle) '' Ioc 0 b) := by
    have heq : (((↑) : ℝ → UnitAddCircle) '' Ioc 0 b) =
        (equivIoc 1 0) ⁻¹' {x : Ioc (0 : ℝ) (0 + 1) | (x : ℝ) ∈ Ioc 0 b} := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        change (equivIoc 1 0 (t : UnitAddCircle) : ℝ) ∈ Ioc 0 b
        rw [equivIoc_coe_of_mem (hsub ht)]
        exact ht
      · intro hy
        exact ⟨(equivIoc 1 0 y : ℝ), hy, coe_equivIoc⟩
    rw [heq]
    exact ((measurableEquivIoc 1 0).measurable)
      (measurable_subtypeVal measurableSet_Ioc)
  have hpre : QuotientAddGroup.mk ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Ioc 0 b) ∩ Ioc 0 (0 + 1) =
      Ioc 0 b := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨⟨s, hs, hst⟩, ht0⟩
      have hs0 : s ∈ Ioc 0 (0 + 1) := hsub hs
      have h1 := equivIoc_coe_of_mem hs0
      have h2 := equivIoc_coe_of_mem ht0
      rw [hst] at h1
      rw [h1] at h2
      rwa [← h2]
    · intro ht
      exact ⟨⟨t, ht, rfl⟩, hsub ht⟩
  have hIoc_eq : (haarAddCircle : Measure UnitAddCircle)
      (((↑) : ℝ → UnitAddCircle) '' Ioc 0 b) = ENNReal.ofReal b := by
    have hvol := add_projection_respects_measure 1 0 hmeas_ioc
    rw [hpre, Real.volume_Ioc, sub_zero, volume_eq_smul_haarAddCircle, smul_apply,
      smul_eq_mul, ENNReal.ofReal_one, one_mul] at hvol
    exact hvol
  have hle1 : (haarAddCircle : Measure UnitAddCircle)
      (((↑) : ℝ → UnitAddCircle) '' Icc 0 b) ≤ ENNReal.ofReal b := by
    rw [← hIoc]
    exact (measure_union_le _ _).trans (by rw [hIoc_eq, haarAddCircle_singleton_zero, add_zero])
  have hle2 : ENNReal.ofReal b ≤ (haarAddCircle : Measure UnitAddCircle)
      (((↑) : ℝ → UnitAddCircle) '' Icc 0 b) := by
    rw [← hIoc_eq]
    exact measure_mono (Set.image_mono Ioc_subset_Icc_self)
  exact le_antisymm hle1 hle2

/-- Positive tightness witness under standard Lean axioms: for `A = (↑) '' [0, 1/4]` and
`B = (↑) '' [0, 1/3]` in `UnitAddCircle`, `A` and `B` are nonempty compact sets satisfying
`haarAddCircle (A + B) = haarAddCircle A + haarAddCircle B = 7 / 12 < 1`. -/
theorem exists_compact_add_eq_unitAddCircle_witness :
    ∃ A B : Set UnitAddCircle,
      IsCompact A ∧ IsCompact B ∧ A.Nonempty ∧ B.Nonempty ∧
      (haarAddCircle : Measure UnitAddCircle) A = ENNReal.ofReal (1 / 4) ∧
      (haarAddCircle : Measure UnitAddCircle) B = ENNReal.ofReal (1 / 3) ∧
      (haarAddCircle : Measure UnitAddCircle) (A + B) =
        haarAddCircle A + haarAddCircle B := by
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Icc 0 (1 / 4),
    ((↑) : ℝ → UnitAddCircle) '' Icc 0 (1 / 3),
    isCompact_Icc.image (AddCircle.continuous_mk' 1),
    isCompact_Icc.image (AddCircle.continuous_mk' 1),
    ⟨0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩,
    ⟨0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩,
    haarAddCircle_coe_image_Icc (by norm_num) (by norm_num),
    haarAddCircle_coe_image_Icc (by norm_num) (by norm_num), ?_⟩
  have hAB : ((↑) : ℝ → UnitAddCircle) '' Icc 0 (1 / 4) +
      ((↑) : ℝ → UnitAddCircle) '' Icc 0 (1 / 3) =
      ((↑) : ℝ → UnitAddCircle) '' Icc 0 (7 / 12) := by
    ext z
    constructor
    · rintro ⟨a, ⟨x, ⟨hx0, hx1⟩, rfl⟩, b, ⟨y, ⟨hy0, hy1⟩, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨by linarith, by linarith⟩, QuotientAddGroup.mk_add _ x y⟩
    · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
      let x := min w (1 / 4 : ℝ)
      let y := w - x
      refine ⟨↑x, ⟨x, ⟨le_min hw0 (by norm_num), min_le_right _ _⟩, rfl⟩,
        ↑y, ⟨y, ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩, rfl⟩, ?_⟩
      · dsimp [x, y]
        rcases le_total w (1 / 4) with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      · change (x : UnitAddCircle) + (y : UnitAddCircle) = (w : UnitAddCircle)
        rw [← QuotientAddGroup.mk_add]
        simp [y]
  rw [hAB, haarAddCircle_coe_image_Icc (by norm_num) (by norm_num),
    haarAddCircle_coe_image_Icc (by norm_num) (by norm_num),
    haarAddCircle_coe_image_Icc (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Positive cap-one witness under standard Lean axioms: for `A = (↑) '' [0, 2/3]` in
`UnitAddCircle`, `A + A = Set.univ`, so `haarAddCircle (A + A) = 1 = min 1 (2 * haarAddCircle A)`
while `haarAddCircle A + haarAddCircle A = 4 / 3 > 1`. -/
theorem exists_compact_add_cap_one_witness :
    ∃ A : Set UnitAddCircle,
      IsCompact A ∧ A.Nonempty ∧
      (haarAddCircle : Measure UnitAddCircle) A = ENNReal.ofReal (2 / 3) ∧
      A + A = Set.univ ∧
      (haarAddCircle : Measure UnitAddCircle) (A + A) = 1 := by
  have huniv : ((↑) : ℝ → UnitAddCircle) '' Icc 0 (2 / 3) +
      ((↑) : ℝ → UnitAddCircle) '' Icc 0 (2 / 3) = Set.univ := by
    ext z
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    let t := (equivIoc 1 0 z : ℝ)
    have ht := (equivIoc 1 0 z).property
    have ht1 : 0 < t := ht.1
    have ht2 : t ≤ 1 := by simpa using ht.2
    let x := min t (2 / 3 : ℝ)
    let y := t - x
    refine ⟨↑x, ⟨x, ⟨le_min ht1.le (by norm_num), min_le_right _ _⟩, rfl⟩,
      ↑y, ⟨y, ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩, rfl⟩, ?_⟩
    · dsimp [x, y]
      rcases le_total t (2 / 3) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · change (x : UnitAddCircle) + (y : UnitAddCircle) = z
      rw [← QuotientAddGroup.mk_add]
      have hxy : x + y = t := by simp [y]
      rw [hxy]
      exact coe_equivIoc
  refine ⟨((↑) : ℝ → UnitAddCircle) '' Icc 0 (2 / 3),
    isCompact_Icc.image (AddCircle.continuous_mk' 1),
    ⟨0, ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩⟩,
    haarAddCircle_coe_image_Icc (by norm_num) (by norm_num), huniv, ?_⟩
  rw [huniv, measure_univ]

/-- Sharpness witness under standard Lean axioms showing that nonemptiness of both summands is
essential in `AddCircle.haarAddCircle_add_ge_min`: for `A = ∅` and `B = Set.univ` in
`UnitAddCircle`, both sets are compact, yet
`haarAddCircle (A + B) = 0 < 1 = min 1 (haarAddCircle A + haarAddCircle B)`. -/
theorem exists_empty_add_sharpness_witness :
    ∃ A B : Set UnitAddCircle,
      IsCompact A ∧ IsCompact B ∧
      (haarAddCircle : Measure UnitAddCircle) (A + B) <
        min 1 (haarAddCircle A + haarAddCircle B) := by
  refine ⟨∅, Set.univ, isCompact_empty, isCompact_univ, ?_⟩
  simp

end Witnesses

end AddCircle
