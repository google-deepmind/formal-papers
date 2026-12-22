module

public import PaperLib.Combinatorics.Ramsey.PartitionRegular
public import PaperLib.Combinatorics.Ramsey.RadoNumber

import Mathlib.Topology.Compactness.Compact

/-!
# Infinitary Color Regularity, Tychonoff Compactness, and Homogeneous Regularity Families

This module proves Tychonoff compactness equating infinitary `r`-regularity over `ℕ+` with
finiteness of `Combinatorics.radoNumber`, connects full regularity of single homogeneous equations
with `Matrix.IsPartitionRegular`, and develops the homogeneous `r`-regular and zero-sum regular
equation families `ℱ_r` and `ℱ_{ℤ/kℤ}` together with open containment conjectures.

## Main declarations

- `Combinatorics.IsColorRegular`, `Combinatorics.isColorRegular_iff_radoNumber_ne_top`,
  `Combinatorics.forall_isColorRegular_linearEqSolSet_zero_iff_isPartitionRegular`.
- `Combinatorics.homogRegularFamily`, `Combinatorics.homogZeroSumRegularFamily`,
  `Combinatorics.homogRegularFamily_anti`,
  `Combinatorics.homogRegularFamily_subset_homogZeroSumRegularFamily`,
  `Combinatorics.homogZeroSumRegularFamily_subset_homogRegularFamily_two`.
- `Combinatorics.ZeroSumThreeStrictSubfamilyConjecture`,
  `Combinatorics.ZeroSumStrictSuperfamilyConjecture`,
  `Combinatorics.ZeroSumSubfamilyPredColorConjecture`.

## References

* Mario Huicochea, Amanda Montejano, *Erd\H{o}s-Ginzburg-Ziv type generalizations for linear
  equations and linear inequalities in three variables*, arXiv:2109.07539 (2021) (source
  licensed under CC0 1.0).
-/

public section

namespace Combinatorics

/-! ### 1. Infinitary `r`-Regularity and Tychonoff Compactness -/

section Compactness

/-- A system `S : Set (ι → ℕ+)` is `r`-regular on `ℕ+` if every `r`-coloring `χ : ℕ+ → Fin r`
contains a monochromatic solution `x ∈ S`. -/
def IsColorRegular {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) : Prop :=
  ∀ χ : ℕ+ → Fin r, ∃ x ∈ S, IsMonoTuple χ x

/-- Definitional equality for `Combinatorics.IsColorRegular`. -/
lemma isColorRegular_def {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) :
    IsColorRegular S r = (∀ χ : ℕ+ → Fin r, ∃ x ∈ S, IsMonoTuple χ x) := by rfl

lemma isColorRegular_iff {ι : Type*} {S : Set (ι → ℕ+)} {r : ℕ} :
    IsColorRegular S r ↔ ∀ χ : ℕ+ → Fin r, ∃ x ∈ S, IsMonoTuple χ x := by rfl

/-- Decreasing the number of colors `1 ≤ r₁ ≤ r₂` preserves `IsColorRegular`. -/
theorem IsColorRegular.anti_right {ι : Type*} {S : Set (ι → ℕ+)} {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) (h : IsColorRegular S r₂) : IsColorRegular S r₁ := by
  rw [isColorRegular_iff] at h ⊢
  intro χ
  obtain ⟨x, hxS, hxc⟩ := h fun n ↦ ⟨(χ n).val, lt_of_lt_of_le (χ n).isLt hr⟩
  rw [isMonoTuple_iff] at hxc
  obtain ⟨c, hxc⟩ := hxc
  let c₀ : Fin r₁ := if hc : c.val < r₁ then ⟨c.val, hc⟩ else ⟨0, hr₁⟩
  refine ⟨x, hxS, isMonoTuple_iff.mpr ⟨c₀, fun i ↦ ?_⟩⟩
  have hci : (χ (x i)).val = c.val := congrArg Fin.val (hxc i)
  have hlt : c.val < r₁ := hci ▸ (χ (x i)).isLt
  apply Fin.ext
  simp [c₀, hlt, hci]

private def monoAvoidanceSet {ι : Type*} (S : Set (ι → ℕ+)) (r n : ℕ) : Set (ℕ+ → Fin r) :=
  {χ | ∀ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n},
    toPNatVec x ∈ S → ¬ IsMonoTuple (fun m ↦ χ ⟨m.val, m.property.1⟩) x}

private lemma isClosed_monoAvoidanceSet {ι : Type*} [Finite ι] (S : Set (ι → ℕ+)) (r n : ℕ) :
    IsClosed (monoAvoidanceSet S r n) := by
  have heq : monoAvoidanceSet S r n =
      ⋂ (x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}) (_ : toPNatVec x ∈ S) (c : Fin r),
        ⋃ i : ι, {χ : ℕ+ → Fin r | χ ⟨(x i).val, (x i).property.1⟩ ≠ c} := by
    ext χ
    simp only [monoAvoidanceSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      isMonoTuple_iff]
    constructor
    · intro h x hxS c
      by_contra hcon
      push Not at hcon
      exact h x hxS ⟨c, hcon⟩
    · rintro h x hxS ⟨c, hc⟩
      obtain ⟨i, hi⟩ := h x hxS c
      exact hi (hc i)
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun c ↦
    isClosed_iUnion_of_finite fun i ↦ ?_
  have hpre : {χ : ℕ+ → Fin r | χ ⟨(x i).val, (x i).property.1⟩ ≠ c} =
      (fun χ : ℕ+ → Fin r ↦ χ ⟨(x i).val, (x i).property.1⟩) ⁻¹' ({c}ᶜ) := rfl
  rw [hpre]
  exact IsClosed.preimage (continuous_apply (⟨(x i).val, (x i).property.1⟩ : ℕ+))
    (isClosed_discrete ({c}ᶜ : Set (Fin r)))

/-- Tychonoff compactness equivalence: for a finite variable set `ι` and `1 ≤ r`, `S` is
`r`-regular over `ℕ+` if and only if its `r`-color Rado number `radoNumber S r` is finite. -/
theorem isColorRegular_iff_radoNumber_ne_top {ι : Type*} [Finite ι] {S : Set (ι → ℕ+)}
    {r : ℕ} (hr : 1 ≤ r) :
    IsColorRegular S r ↔ radoNumber S r ≠ ⊤ := by
  rw [isColorRegular_iff, radoNumber_ne_top_iff]
  constructor
  · intro hreg
    by_contra hnone
    push Not at hnone
    have hne : ∀ k : ℕ, (monoAvoidanceSet S r (k + 1)).Nonempty := by
      intro k
      have hk := hnone (k + 1)
      rw [hasMonoSolAt_iff] at hk
      push Not at hk
      obtain ⟨χ₀, hχ₀⟩ := hk (Nat.le_add_left 1 k)
      let f : ℕ+ → Fin r :=
          fun p ↦ if hp : p.val ≤ k + 1 then χ₀ ⟨p.val, p.property, hp⟩ else ⟨0, hr⟩
      refine ⟨f, fun x hxS hmono ↦ hχ₀ x hxS ?_⟩
      rw [isMonoTuple_iff] at hmono ⊢
      obtain ⟨c, hc⟩ := hmono
      refine ⟨c, fun i ↦ ?_⟩
      have hci := hc i
      dsimp only [f] at hci
      rw [dite_eq_iff] at hci
      rcases hci with ⟨_, hval⟩ | ⟨hnot, _⟩
      · exact hval
      · exact absurd (x i).property.2 hnot
    have hsub : ∀ k : ℕ, monoAvoidanceSet S r (k + 2) ⊆ monoAvoidanceSet S r (k + 1) := by
      intro k χ hχ x hxS hmono
      let x' : ι → {m : ℕ // 1 ≤ m ∧ m ≤ k + 2} :=
        fun i ↦ ⟨(x i).val, (x i).property.1, (x i).property.2.trans (Nat.le_succ (k + 1))⟩
      have hx'S : toPNatVec x' ∈ S := by
        have : toPNatVec x' = toPNatVec x := by ext i; exact PNat.eq (by simp [x', toPNatVec_def])
        rwa [this]
      rw [isMonoTuple_iff] at hmono
      exact hχ x' hx'S (isMonoTuple_iff.mpr hmono)
    obtain ⟨χ, hχ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k ↦ monoAvoidanceSet S r (k + 1)) hsub hne
      (isClosed_monoAvoidanceSet S r 1).isCompact
      (fun k ↦ isClosed_monoAvoidanceSet S r (k + 1))
    obtain ⟨x, hxS, hmono⟩ := hreg χ
    cases nonempty_fintype ι
    let M : ℕ := Finset.univ.sup fun i : ι ↦ (x i : ℕ)
    have hxM : ∀ i : ι, 1 ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ M + 1 := fun i ↦
      ⟨(x i).property, (Finset.le_sup (f := fun j : ι ↦ (x j : ℕ)) (Finset.mem_univ i)).trans
        (Nat.le_succ M)⟩
    have hχM := Set.mem_iInter.mp hχ M
    let y : ι → {m : ℕ // 1 ≤ m ∧ m ≤ M + 1} := fun i ↦ ⟨(x i : ℕ), hxM i⟩
    have hyS : toPNatVec y ∈ S := by
      have : toPNatVec y = x := by ext i; exact PNat.eq (by simp [y, toPNatVec_def])
      rwa [this]
    have hymono : IsMonoTuple (fun m : {m : ℕ // 1 ≤ m ∧
        m ≤ M + 1} ↦ χ ⟨m.val, m.property.1⟩) y := by
      rw [isMonoTuple_iff] at hmono ⊢
      obtain ⟨c, hc⟩ := hmono
      refine ⟨c, fun i ↦ ?_⟩
      have : (⟨(y i).val, (y i).property.1⟩ : ℕ+) = x i := PNat.eq rfl
      rw [this]
      exact hc i
    exact hχM y hyS hymono
  · rintro ⟨n, hn⟩ χ
    rw [hasMonoSolAt_iff] at hn
    obtain ⟨x, hxS, hxM⟩ := hn.2 fun m ↦ χ ⟨m.val, m.property.1⟩
    rw [isMonoTuple_iff] at hxM
    obtain ⟨c, hc⟩ := hxM
    refine ⟨toPNatVec x, hxS, isMonoTuple_iff.mpr ⟨c, fun i ↦ ?_⟩⟩
    have : toPNatVec x i = ⟨(x i).val, (x i).property.1⟩ := PNat.eq (by simp)
    rw [this]
    exact hc i

/-- Equivalence between `r`-regularity of `linearEqSolSet c 0` for all `r ≥ 1` and
`Matrix.IsPartitionRegular (Matrix.singleEqMatrix c)`. -/
theorem forall_isColorRegular_linearEqSolSet_zero_iff_isPartitionRegular
    {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    (∀ r : ℕ, 1 ≤ r → IsColorRegular (linearEqSolSet c 0) r) ↔
      (Matrix.singleEqMatrix c).IsPartitionRegular := by
  rw [Matrix.isPartitionRegular_singleEqMatrix_iff]
  constructor
  · intro h κ _ _ χ
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    have hr : 1 ≤ r := by
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      have hlt := (e k₀).isLt
      omega
    obtain ⟨x, hxS, hxM⟩ := (isColorRegular_iff.mp (h r hr)) (e ∘ χ)
    rw [isMonoTuple_iff] at hxM
    obtain ⟨col, hxM⟩ := hxM
    refine ⟨x, Matrix.isMonoVec_iff.mpr ⟨e.symm col, fun i ↦ e.injective ?_⟩, ?_⟩
    · simpa using hxM i
    · simpa [mem_linearEqSolSet_iff] using hxS
  · intro h r hr
    rw [isColorRegular_iff]
    intro χ
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    obtain ⟨x, hxM, hxS⟩ := h (Fin r) χ
    obtain ⟨col, hxM⟩ := Matrix.isMonoVec_iff.mp hxM
    refine ⟨x, ?_, isMonoTuple_iff.mpr ⟨col, hxM⟩⟩
    simpa [mem_linearEqSolSet_iff] using hxS

end Compactness

/-! ### 2. Homogeneous Regularity Families `ℱ_r` and `ℱ_{ℤ/kℤ}` and Open Conjectures -/

section HomogeneousFamilies

/-- The family `ℱ_r` of `k`-variable homogeneous linear equations `∑ i, c i * x i = 0` with nonzero
integer coefficients (`∀ i, c i ≠ 0`) whose `r`-color Rado number is finite. -/
def homogRegularFamily (k r : ℕ) : Set (Fin k → ℤ) :=
  {c | (∀ i : Fin k, c i ≠ 0) ∧ radoNumber (linearEqSolSet c 0) r ≠ ⊤}

/-- Definitional equality for `Combinatorics.homogRegularFamily`. -/
lemma homogRegularFamily_def (k r : ℕ) :
    homogRegularFamily k r =
      {c | (∀ i : Fin k, c i ≠ 0) ∧ radoNumber (linearEqSolSet c 0) r ≠ ⊤} := by rfl

@[simp, grind =]
lemma mem_homogRegularFamily_iff {k r : ℕ} {c : Fin k → ℤ} :
    c ∈ homogRegularFamily k r ↔
      (∀ i : Fin k, c i ≠ 0) ∧ radoNumber (linearEqSolSet c 0) r ≠ ⊤ := by rfl

/-- Equivalence of membership in `homogRegularFamily k r` (`1 ≤ r`) with infinitary `r`-regularity
on `ℕ+`. -/
theorem mem_homogRegularFamily_iff_isColorRegular {k r : ℕ} (hr : 1 ≤ r) {c : Fin k → ℤ} :
    c ∈ homogRegularFamily k r ↔
      (∀ i : Fin k, c i ≠ 0) ∧ IsColorRegular (linearEqSolSet c 0) r := by
  rw [mem_homogRegularFamily_iff, isColorRegular_iff_radoNumber_ne_top hr]

/-- The family `ℱ_{ℤ/kℤ}` of `k`-variable homogeneous linear equations `∑ i, c i * x i = 0` with
nonzero integer coefficients whose zero-sum `(ℤ/kℤ)`-Rado number is finite. -/
def homogZeroSumRegularFamily (k : ℕ) : Set (Fin k → ℤ) :=
  {c | (∀ i : Fin k, c i ≠ 0) ∧ zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤}

/-- Definitional equality for `Combinatorics.homogZeroSumRegularFamily`. -/
lemma homogZeroSumRegularFamily_def (k : ℕ) :
    homogZeroSumRegularFamily k =
      {c | (∀ i : Fin k, c i ≠ 0) ∧ zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤} := by rfl

@[simp, grind =]
lemma mem_homogZeroSumRegularFamily_iff {k : ℕ} {c : Fin k → ℤ} :
    c ∈ homogZeroSumRegularFamily k ↔
      (∀ i : Fin k, c i ≠ 0) ∧ zeroSumRadoNumber (linearEqSolSet c 0) k ≠ ⊤ := by rfl

/-- Antitonicity `ℱ_{r₂} ⊆ ℱ_{r₁}` for `1 ≤ r₁ ≤ r₂`. -/
theorem homogRegularFamily_anti {k r₁ r₂ : ℕ} (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    homogRegularFamily k r₂ ⊆ homogRegularFamily k r₁ := by
  intro c hc
  rw [mem_homogRegularFamily_iff] at hc ⊢
  exact ⟨hc.1, ne_top_of_le_ne_top hc.2 (radoNumber_mono_right _ hr₁ hr)⟩

/-- Inclusion `ℱ_k ⊆ ℱ_{ℤ/kℤ}` for every `k`. -/
theorem homogRegularFamily_subset_homogZeroSumRegularFamily {k : ℕ} :
    homogRegularFamily k k ⊆ homogZeroSumRegularFamily k := by
  intro c hc
  rw [mem_homogRegularFamily_iff] at hc
  rw [mem_homogZeroSumRegularFamily_iff]
  refine ⟨hc.1, ne_top_of_le_ne_top hc.2 ?_⟩
  simpa using zeroSumRadoNumber_le_radoNumber (linearEqSolSet c 0)

/-- Inclusion `ℱ_{ℤ/kℤ} ⊆ ℱ_2` for every `k ≥ 1`. -/
theorem homogZeroSumRegularFamily_subset_homogRegularFamily_two {k : ℕ} (hk : 1 ≤ k) :
    homogZeroSumRegularFamily k ⊆ homogRegularFamily k 2 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  intro c hc
  rw [mem_homogZeroSumRegularFamily_iff] at hc
  rw [mem_homogRegularFamily_iff]
  refine ⟨hc.1, ne_top_of_le_ne_top hc.2 ?_⟩
  simpa using radoNumber_two_le_zeroSumRadoNumber (linearEqSolSet c 0)

/-- Open problem (Huicochea and Montejano, 2021, Problem 1): whether the containment
`ℱ_{ℤ/3ℤ} ⊆ ℱ_2` among `3`-variable homogeneous linear equations is strict. -/
def ZeroSumThreeStrictSubfamilyConjecture : Prop :=
  homogZeroSumRegularFamily 3 ⊂ homogRegularFamily 3 2

/-- Definitional equality for `Combinatorics.ZeroSumThreeStrictSubfamilyConjecture`. -/
lemma zeroSumThreeStrictSubfamilyConjecture_def :
    ZeroSumThreeStrictSubfamilyConjecture =
      (homogZeroSumRegularFamily 3 ⊂ homogRegularFamily 3 2) := by rfl

lemma zeroSumThreeStrictSubfamilyConjecture_iff :
    ZeroSumThreeStrictSubfamilyConjecture ↔
      homogZeroSumRegularFamily 3 ⊂ homogRegularFamily 3 2 := by rfl

/-- Open problem (Huicochea and Montejano, 2021, Problem 2): whether `ℱ_k ⊂ ℱ_{ℤ/kℤ}` holds
strictly for every `k ≥ 3`. -/
def ZeroSumStrictSuperfamilyConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → homogRegularFamily k k ⊂ homogZeroSumRegularFamily k

/-- Definitional equality for `Combinatorics.ZeroSumStrictSuperfamilyConjecture`. -/
lemma zeroSumStrictSuperfamilyConjecture_def :
    ZeroSumStrictSuperfamilyConjecture =
      (∀ k : ℕ, 3 ≤ k → homogRegularFamily k k ⊂ homogZeroSumRegularFamily k) := by rfl

lemma zeroSumStrictSuperfamilyConjecture_iff :
    ZeroSumStrictSuperfamilyConjecture ↔
      ∀ k : ℕ, 3 ≤ k → homogRegularFamily k k ⊂ homogZeroSumRegularFamily k := by rfl

/-- Open problem (Huicochea and Montejano, 2021, Problem 3): whether `ℱ_{ℤ/kℤ} ⊆ ℱ_{k-1}` holds for
every `k ≥ 3`. -/
def ZeroSumSubfamilyPredColorConjecture : Prop :=
  ∀ k : ℕ, 3 ≤ k → homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1)

/-- Definitional equality for `Combinatorics.ZeroSumSubfamilyPredColorConjecture`. -/
lemma zeroSumSubfamilyPredColorConjecture_def :
    ZeroSumSubfamilyPredColorConjecture =
      (∀ k : ℕ, 3 ≤ k → homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1)) := by rfl

lemma zeroSumSubfamilyPredColorConjecture_iff :
    ZeroSumSubfamilyPredColorConjecture ↔
      ∀ k : ℕ, 3 ≤ k → homogZeroSumRegularFamily k ⊆ homogRegularFamily k (k - 1) := by rfl

end HomogeneousFamilies

end Combinatorics
