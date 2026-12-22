module

public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# Dyadic Carleson Packing Sequences and Basic Calculus

This module defines the dyadic Carleson constant `MeasureTheory.dyadicCarlesonConst` and the finite
Carleson packing predicates `MeasureTheory.IsDyadicCarlesonSeqWith` and
`MeasureTheory.IsDyadicCarlesonSeq` over standard Euclidean dyadic cubes `TauCeti.dyadicCube` in
`ι → ℝ`. It develops the basic calculus of Carleson constants (cube-packing characterization,
monotonicity, subadditivity, nonnegative scalar homogeneity), exact evaluations on Kronecker
single-cube and single-scale volume sequences, divergence of nonzero constant sequences, and
positive and negative examples on `Fin 1 → ℝ`.

## Main declarations

* `MeasureTheory.instDecidableSubsetDyadicCube`: classical decidability of dyadic cube inclusion.
* `MeasureTheory.dyadicCarlesonConst`, `MeasureTheory.dyadicCarlesonConst_def`,
  `MeasureTheory.tsum_ite_subset_dyadicCube_le`, `MeasureTheory.dyadicCarlesonConst_le_iff`:
  the dyadic Carleson constant `‖λ‖_𝒞 ∈ ℝ≥0∞` and its packing bound characterization.
* `MeasureTheory.IsDyadicCarlesonSeqWith`, `MeasureTheory.isDyadicCarlesonSeqWith_iff`,
  `MeasureTheory.IsDyadicCarlesonSeq`, `MeasureTheory.isDyadicCarlesonSeq_def`,
  `MeasureTheory.isDyadicCarlesonSeq_iff`: finite Carleson packing predicates and cone closure
  (`mono`, `add`, `smul`).
* `MeasureTheory.dyadicCarlesonConst_single`, `MeasureTheory.dyadicCarlesonConst_single_volume`,
  `MeasureTheory.dyadicCarlesonConst_ite_eq_scale_volume`,
  `MeasureTheory.dyadicCarlesonConst_const_eq_top`: exact single-cube, single-scale, and constant
  evaluations.
* `MeasureTheory.exists_isDyadicCarlesonSeq_fin_one`,
  `MeasureTheory.exists_not_isDyadicCarlesonSeq_fin_one`: positive and negative examples on
  `Fin 1 → ℝ`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Dyadic Carleson Packing Sequences and Basic Calculus -/

section CarlesonDefs

/-- Classical decidability of inclusion between standard Euclidean dyadic cubes, enabling clean
`if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then ... else 0` summands. -/
instance instDecidableSubsetDyadicCube {ι : Type*} (k k₀ : ℤ) (m m₀ : ι → ℤ) :
    Decidable (TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube k₀ m₀) :=
  Classical.propDecidable _

variable {ι : Type*} [Fintype ι]

/-- The **dyadic Carleson constant** `‖λ‖_𝒞 ∈ ℝ≥0∞` of a weight sequence
`lam : ℤ × (ι → ℤ) → ℝ≥0∞` indexed by scale `k : ℤ` and position `m : ι → ℤ`. -/
def dyadicCarlesonConst (lam : ℤ × (ι → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (k₀ : ℤ) (m₀ : ι → ℤ), (volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
    ∑' p : ℤ × (ι → ℤ),
      if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0

/-- Definitional formula for `MeasureTheory.dyadicCarlesonConst`. -/
theorem dyadicCarlesonConst_def (lam : ℤ × (ι → ℤ) → ℝ≥0∞) :
    dyadicCarlesonConst lam = ⨆ (k₀ : ℤ) (m₀ : ι → ℤ), (volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
      ∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0 := by rfl

/-- A weight sequence `lam : ℤ × (ι → ℤ) → ℝ≥0∞` is a **dyadic Carleson sequence with constant
`C : ℝ≥0`** if `dyadicCarlesonConst lam ≤ C`. -/
def IsDyadicCarlesonSeqWith (C : ℝ≥0) (lam : ℤ × (ι → ℤ) → ℝ≥0∞) : Prop :=
  dyadicCarlesonConst lam ≤ C

/-- Equivalence characterizing `MeasureTheory.IsDyadicCarlesonSeqWith`. -/
@[simp, grind =]
theorem isDyadicCarlesonSeqWith_iff {C : ℝ≥0} {lam : ℤ × (ι → ℤ) → ℝ≥0∞} :
    IsDyadicCarlesonSeqWith C lam ↔ dyadicCarlesonConst lam ≤ C := Iff.rfl

/-- A weight sequence `lam : ℤ × (ι → ℤ) → ℝ≥0∞` is a **dyadic Carleson sequence** if it satisfies
the dyadic Carleson packing condition with some finite constant `C : ℝ≥0`. -/
def IsDyadicCarlesonSeq (lam : ℤ × (ι → ℤ) → ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, IsDyadicCarlesonSeqWith C lam

/-- Definitional formula for `MeasureTheory.IsDyadicCarlesonSeq`. -/
theorem isDyadicCarlesonSeq_def (lam : ℤ × (ι → ℤ) → ℝ≥0∞) :
    IsDyadicCarlesonSeq lam = ∃ C : ℝ≥0, IsDyadicCarlesonSeqWith C lam := by rfl

/-- A weight sequence is dyadic Carleson iff its Carleson constant is finite. -/
@[simp, grind =]
theorem isDyadicCarlesonSeq_iff {lam : ℤ × (ι → ℤ) → ℝ≥0∞} :
    IsDyadicCarlesonSeq lam ↔ dyadicCarlesonConst lam ≠ ∞ := by
  simp only [IsDyadicCarlesonSeq, isDyadicCarlesonSeqWith_iff]
  exact ⟨fun ⟨_, hC⟩ ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top hC,
    fun hfin ↦ ⟨(dyadicCarlesonConst lam).toNNReal, (ENNReal.coe_toNNReal hfin).ge⟩⟩

/-- Forgetting the explicit constant maps `IsDyadicCarlesonSeqWith C` to `IsDyadicCarlesonSeq`. -/
theorem IsDyadicCarlesonSeqWith.isDyadicCarlesonSeq {C : ℝ≥0} {lam : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h : IsDyadicCarlesonSeqWith C lam) : IsDyadicCarlesonSeq lam := ⟨C, h⟩

/-- Packing bound on any fixed dyadic cube `Q_{k₀, m₀}` from `dyadicCarlesonConst`. -/
theorem tsum_ite_subset_dyadicCube_le (lam : ℤ × (ι → ℤ) → ℝ≥0∞) (k₀ : ℤ) (m₀ : ι → ℤ) :
    (∑' p : ℤ × (ι → ℤ),
      if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0) ≤
      dyadicCarlesonConst lam * volume (TauCeti.dyadicCube k₀ m₀) := by
  have hle := le_iSup₂ (f := fun k₀ m₀ ↦ (volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
    ∑' p : ℤ × (ι → ℤ),
      if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0) k₀ m₀
  calc (∑' p : ℤ × (ι → ℤ),
          if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0)
      = volume (TauCeti.dyadicCube k₀ m₀) * ((volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
          ∑' p : ℤ × (ι → ℤ),
            if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (TauCeti.volume_dyadicCube_pos k₀ m₀).ne'
          (TauCeti.volume_dyadicCube_ne_top k₀ m₀), one_mul]
    _ ≤ dyadicCarlesonConst lam * volume (TauCeti.dyadicCube k₀ m₀) :=
        (mul_le_mul_right hle _).trans_eq (mul_comm _ _)

/-- Upper bound introduction criterion for `MeasureTheory.dyadicCarlesonConst`. -/
theorem dyadicCarlesonConst_le_iff {lam : ℤ × (ι → ℤ) → ℝ≥0∞} {K : ℝ≥0∞} :
    dyadicCarlesonConst lam ≤ K ↔ ∀ (k₀ : ℤ) (m₀ : ι → ℤ),
      (∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0) ≤
        K * volume (TauCeti.dyadicCube k₀ m₀) := by
  refine ⟨fun h k₀ m₀ ↦ (tsum_ite_subset_dyadicCube_le lam k₀ m₀).trans (mul_le_mul_left h _),
    fun h ↦ iSup₂_le fun k₀ m₀ ↦ (mul_le_mul_right (h k₀ m₀) _).trans_eq ?_⟩
  rw [mul_left_comm, ENNReal.inv_mul_cancel (TauCeti.volume_dyadicCube_pos k₀ m₀).ne'
    (TauCeti.volume_dyadicCube_ne_top k₀ m₀), mul_one]

/-- The zero weight sequence has dyadic Carleson constant `0`. -/
@[simp, grind =]
theorem dyadicCarlesonConst_zero : dyadicCarlesonConst (0 : ℤ × (ι → ℤ) → ℝ≥0∞) = 0 := by
  simp [dyadicCarlesonConst_def]

/-- Monotonicity of `MeasureTheory.dyadicCarlesonConst` in the weight sequence. -/
theorem dyadicCarlesonConst_mono {lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞} (h : lam₁ ≤ lam₂) :
    dyadicCarlesonConst lam₁ ≤ dyadicCarlesonConst lam₂ :=
  iSup₂_mono fun _ _ ↦ mul_le_mul_right (tsum_le_tsum fun p ↦ by split_ifs; exacts [h p, le_rfl]) _

/-- Monotonicity of `IsDyadicCarlesonSeqWith` in both the sequence and the packing constant. -/
theorem IsDyadicCarlesonSeqWith.mono {C₁ C₂ : ℝ≥0} {lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h : IsDyadicCarlesonSeqWith C₁ lam₂) (hlam : lam₁ ≤ lam₂) (hC : C₁ ≤ C₂) :
    IsDyadicCarlesonSeqWith C₂ lam₁ :=
  (dyadicCarlesonConst_mono hlam).trans (h.trans (ENNReal.coe_le_coe.mpr hC))

/-- Downward hereditary closure of `IsDyadicCarlesonSeq` under pointwise domination. -/
theorem IsDyadicCarlesonSeq.mono {lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h : IsDyadicCarlesonSeq lam₂) (hlam : lam₁ ≤ lam₂) : IsDyadicCarlesonSeq lam₁ :=
  isDyadicCarlesonSeq_iff.mpr (ne_top_of_le_ne_top (isDyadicCarlesonSeq_iff.mp h)
    (dyadicCarlesonConst_mono hlam))

/-- Subadditivity of `MeasureTheory.dyadicCarlesonConst`. -/
theorem dyadicCarlesonConst_add_le (lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞) :
    dyadicCarlesonConst (lam₁ + lam₂) ≤ dyadicCarlesonConst lam₁ + dyadicCarlesonConst lam₂ := by
  rw [dyadicCarlesonConst_le_iff]; intro k₀ m₀
  have hsplit : (∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then (lam₁ + lam₂) p else 0) =
      (∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam₁ p else 0) +
      (∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam₂ p else 0) :=
    (tsum_add.symm.trans (tsum_congr fun _ ↦ by split_ifs <;> simp)).symm
  rw [hsplit, add_mul]
  exact add_le_add (tsum_ite_subset_dyadicCube_le lam₁ k₀ m₀)
    (tsum_ite_subset_dyadicCube_le lam₂ k₀ m₀)

/-- Additive closure of `IsDyadicCarlesonSeqWith` with summed constants `C₁ + C₂`. -/
theorem IsDyadicCarlesonSeqWith.add {C₁ C₂ : ℝ≥0} {lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h₁ : IsDyadicCarlesonSeqWith C₁ lam₁) (h₂ : IsDyadicCarlesonSeqWith C₂ lam₂) :
    IsDyadicCarlesonSeqWith (C₁ + C₂) (lam₁ + lam₂) := by
  rw [isDyadicCarlesonSeqWith_iff, ENNReal.coe_add]
  exact (dyadicCarlesonConst_add_le lam₁ lam₂).trans (add_le_add h₁ h₂)

/-- Additive closure of `IsDyadicCarlesonSeq`. -/
theorem IsDyadicCarlesonSeq.add {lam₁ lam₂ : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h₁ : IsDyadicCarlesonSeq lam₁) (h₂ : IsDyadicCarlesonSeq lam₂) :
    IsDyadicCarlesonSeq (lam₁ + lam₂) :=
  let ⟨_, hC₁⟩ := h₁; let ⟨_, hC₂⟩ := h₂; (hC₁.add hC₂).isDyadicCarlesonSeq

/-- Scalar homogeneity of `MeasureTheory.dyadicCarlesonConst` under `ℝ≥0` scaling. -/
@[simp, grind =]
theorem dyadicCarlesonConst_nnreal_smul (c : ℝ≥0) (lam : ℤ × (ι → ℤ) → ℝ≥0∞) :
    dyadicCarlesonConst (c • lam) = c * dyadicCarlesonConst lam := by
  simp only [dyadicCarlesonConst_def, ENNReal.mul_iSup]
  refine iSup_congr fun k₀ ↦ iSup_congr fun m₀ ↦ ?_
  have htsum : (∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then (c • lam) p else 0) =
      (c : ℝ≥0∞) * ∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then lam p else 0 := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ ↦ by
      simp only [Pi.smul_apply, ENNReal.smul_def, smul_eq_mul]; split_ifs <;> simp
  rw [htsum]; ring

/-- Closure of `IsDyadicCarlesonSeqWith` under nonnegative scalar multiplication. -/
theorem IsDyadicCarlesonSeqWith.smul {C : ℝ≥0} {lam : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h : IsDyadicCarlesonSeqWith C lam) (c : ℝ≥0) : IsDyadicCarlesonSeqWith (c * C) (c • lam) := by
  rw [isDyadicCarlesonSeqWith_iff, dyadicCarlesonConst_nnreal_smul, ENNReal.coe_mul]
  exact mul_le_mul_right h c

/-- Closure of `IsDyadicCarlesonSeq` under nonnegative scalar multiplication. -/
theorem IsDyadicCarlesonSeq.smul {lam : ℤ × (ι → ℤ) → ℝ≥0∞}
    (h : IsDyadicCarlesonSeq lam) (c : ℝ≥0) : IsDyadicCarlesonSeq (c • lam) :=
  let ⟨_, hC⟩ := h; (hC.smul c).isDyadicCarlesonSeq

/-- Exact evaluation of `MeasureTheory.dyadicCarlesonConst` on `Pi.single q₀ c`. -/
@[simp, grind =]
theorem dyadicCarlesonConst_single [DecidableEq (ι → ℤ)] (q₀ : ℤ × (ι → ℤ)) (c : ℝ≥0∞) :
    dyadicCarlesonConst (Pi.single q₀ c) = (volume (TauCeti.dyadicCube q₀.1 q₀.2))⁻¹ * c := by
  refine le_antisymm (iSup₂_le fun k₀ m₀ ↦ ?_) ?_
  · rw [tsum_eq_single q₀ (fun p hp ↦ by simp [Pi.single_eq_of_ne hp])]
    split_ifs with hsub
    · rw [Pi.single_eq_same]; exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (measure_mono hsub)) c
    · simp
  · refine le_trans ?_ (le_iSup₂ (f := fun k₀ m₀ ↦ (volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
      ∑' p : ℤ × (ι → ℤ),
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then Pi.single q₀ c p else 0)
      q₀.1 q₀.2)
    rw [tsum_eq_single q₀ (fun p hp ↦ by simp [Pi.single_eq_of_ne hp])]; simp

/-- A single-cube Kronecker sequence weighted by `volume Q_{q₀}` has Carleson constant `1`. -/
theorem dyadicCarlesonConst_single_volume [DecidableEq (ι → ℤ)] (q₀ : ℤ × (ι → ℤ)) :
    dyadicCarlesonConst (Pi.single q₀ (volume (TauCeti.dyadicCube q₀.1 q₀.2))) = 1 :=
  (dyadicCarlesonConst_single q₀ _).trans <|
    ENNReal.inv_mul_cancel (TauCeti.volume_dyadicCube_pos q₀.1 q₀.2).ne'
      (TauCeti.volume_dyadicCube_ne_top q₀.1 q₀.2)

/-- Single-scale volume sequence: assigning `volume (TauCeti.dyadicCube p.1 p.2)` at a fixed scale
`k₁ : ℤ` and `0` elsewhere has exact dyadic Carleson constant `1`. -/
theorem dyadicCarlesonConst_ite_eq_scale_volume (k₁ : ℤ) :
    dyadicCarlesonConst
      (fun p : ℤ × (ι → ℤ) ↦ if p.1 = k₁ then volume (TauCeti.dyadicCube p.1 p.2) else 0) = 1 := by
  refine le_antisymm (dyadicCarlesonConst_le_iff.mpr fun k₀ m₀ ↦ ?_) ?_
  · rw [one_mul]
    set S : Set (ι → ℤ) := {m : ι → ℤ | TauCeti.dyadicCube k₁ m ⊆ TauCeti.dyadicCube k₀ m₀}
    let f : ℤ → (ι → ℤ) → ℝ≥0∞ := fun k m ↦
      if TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube k₀ m₀ then
        (if k = k₁ then volume (TauCeti.dyadicCube k m) else 0) else 0
    have htsum_eq : (∑' p : ℤ × (ι → ℤ), f p.1 p.2) =
        ∑' m : S, volume (TauCeti.dyadicCube k₁ m.val) := by
      rw [tsum_prod (f := f), tsum_eq_single k₁ (fun k hk ↦ by simp [f, hk]),
        tsum_subtype S (fun m ↦ volume (TauCeti.dyadicCube k₁ m))]
      exact tsum_congr fun m ↦ by simp [f, Set.indicator_apply, S]
    change (∑' p : ℤ × (ι → ℤ), f p.1 p.2) ≤ _
    rw [htsum_eq, ← measure_biUnion S.to_countable
      (fun _ _ _ _ hne ↦ TauCeti.disjoint_dyadicCube.mpr hne)
      (fun m _ ↦ TauCeti.measurableSet_dyadicCube k₁ m)]
    exact measure_mono (iUnion₂_subset fun _ hm ↦ hm)
  · set lam : ℤ × (ι → ℤ) → ℝ≥0∞ :=
      fun p ↦ if p.1 = k₁ then volume (TauCeti.dyadicCube p.1 p.2) else 0
    have hle : lam (k₁, 0) ≤ dyadicCarlesonConst lam * volume (TauCeti.dyadicCube k₁ 0) :=
      (le_trans (by simp) (le_tsum (fun p : ℤ × (ι → ℤ) ↦
        if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₁ 0 then lam p else 0) (k₁, 0))).trans
        (tsum_ite_subset_dyadicCube_le lam k₁ 0)
    simp only [lam, ↓reduceIte] at hle
    exact (ENNReal.mul_le_mul_iff_left (TauCeti.volume_dyadicCube_pos k₁ 0).ne'
      (TauCeti.volume_dyadicCube_ne_top k₁ 0)).mp (by rwa [one_mul])

/-- Any nonzero constant weight sequence `lam ≡ c` (`c ≠ 0`) across all dyadic scales has infinite
dyadic Carleson constant `∞`. -/
theorem dyadicCarlesonConst_const_eq_top {c : ℝ≥0∞} (hc : c ≠ 0) :
    dyadicCarlesonConst (Function.const (ℤ × (ι → ℤ)) c) = ∞ := by
  rw [eq_top_iff]
  have hvol : volume (TauCeti.dyadicCube (0 : ℤ) (0 : ι → ℤ)) = 1 := by
    rw [TauCeti.volume_dyadicCube, zpow_zero, one_pow, ENNReal.ofReal_one]
  refine le_trans ?_ (le_iSup₂ (f := fun k₀ m₀ ↦ (volume (TauCeti.dyadicCube k₀ m₀))⁻¹ *
    ∑' p : ℤ × (ι → ℤ),
      if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube k₀ m₀ then c else 0) 0 0)
  rw [hvol, inv_one, one_mul]
  let emb : ℕ → ℤ × (ι → ℤ) := fun n ↦ (-(n : ℤ), 0)
  have hinj : Function.Injective emb := fun a b h ↦ by
    have h1 : -(a : ℤ) = -(b : ℤ) := congrArg Prod.fst h; omega
  have hsub (n : ℕ) : TauCeti.dyadicCube (emb n).1 (emb n).2 ⊆ TauCeti.dyadicCube 0 0 := by
    have h0 (k : ℤ) : (0 : ι → ℝ) ∈ TauCeti.dyadicCube k 0 :=
      TauCeti.mem_dyadicCube.mpr (funext fun _ ↦ by
        rw [TauCeti.dyadicIndex_apply, Pi.zero_apply, zero_div, Int.floor_zero, Pi.zero_apply])
    have hb := TauCeti.dyadicCube_subset_dyadicCube
      (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg n)) (h0 (-(n : ℤ)))
    rwa [TauCeti.mem_dyadicCube.mp (h0 0)] at hb
  let g : ℤ × (ι → ℤ) → ℝ≥0∞ :=
    fun p ↦ if TauCeti.dyadicCube p.1 p.2 ⊆ TauCeti.dyadicCube 0 0 then c else 0
  calc (∞ : ℝ≥0∞) = ∑' _ : ℕ, c := (ENNReal.tsum_const_eq_top_of_ne_zero hc).symm
    _ = ∑' n : ℕ, g (emb n) := tsum_congr fun n ↦ (ite_eq_left (hsub n)).symm
    _ ≤ ∑' p : ℤ × (ι → ℤ), g p := tsum_comp_le_tsum_of_injective hinj g

/-- Example on `Fin 1 → ℝ`: the single-scale `k = 0` volume sequence is a nonzero dyadic Carleson
sequence with `dyadicCarlesonConst = 1`. -/
theorem exists_isDyadicCarlesonSeq_fin_one :
    ∃ lam : ℤ × (Fin 1 → ℤ) → ℝ≥0∞, lam ≠ 0 ∧ dyadicCarlesonConst lam = 1 ∧
      IsDyadicCarlesonSeq lam := by
  refine ⟨fun p ↦ if p.1 = 0 then volume (TauCeti.dyadicCube p.1 p.2) else 0, fun h0 ↦ ?_,
    dyadicCarlesonConst_ite_eq_scale_volume 0, ?_⟩
  · have h := congrFun h0 (0, 0)
    simp only [↓reduceIte, Pi.zero_apply] at h
    exact (TauCeti.volume_dyadicCube_pos 0 (0 : Fin 1 → ℤ)).ne' h
  · rw [isDyadicCarlesonSeq_iff, dyadicCarlesonConst_ite_eq_scale_volume]
    exact ENNReal.one_ne_top

/-- Counterexample on `Fin 1 → ℝ`: the constant sequence `lam ≡ 1` is not dyadic Carleson. -/
theorem exists_not_isDyadicCarlesonSeq_fin_one :
    ∃ lam : ℤ × (Fin 1 → ℤ) → ℝ≥0∞, (∀ q, lam q = 1) ∧ ¬ IsDyadicCarlesonSeq lam :=
  ⟨Function.const _ 1, fun _ ↦ rfl, by
    rw [isDyadicCarlesonSeq_iff, dyadicCarlesonConst_const_eq_top one_ne_zero]
    exact not_not.mpr rfl⟩

end CarlesonDefs

end MeasureTheory

end
