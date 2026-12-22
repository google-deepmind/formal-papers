/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Variation

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.InnerProductSpace.OperatorIdentities
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.MeasureTheory.Measure.DisjointUnion
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Positive Operator-Valued and Semispectral Measures

Unifies unnormalized operator-valued semispectral measures (`MeasureTheory.SemispectralMeasure`) and
normalized positive operator-valued measures (`OperatorDilation.PosOpValMeasure`) on an arbitrary
measurable space acting on a complex Hilbert space `H`.

## Main definitions

- `MeasureTheory.SemispectralMeasure`: bundled positive operator-valued measure (not necessarily
  normalized) with `op`, finite diagonal measures `diag`, `diag_finite`, and `inner_op`.
- `SemispectralMeasure.instZero`, `SemispectralMeasure.instAdd`,
  `SemispectralMeasure.instSMulNNReal`, `SemispectralMeasure.map`, `SemispectralMeasure.conj`,
  `SemispectralMeasure.dirac`, `SemispectralMeasure.ofWeakCountablyAdditive`,
  `SemispectralMeasure.ofStrongCountablyAdditive`: cone operations, pushforward, compression,
  point-mass measures, and weak/strong countable-additivity constructors.
- `SemispectralMeasure.IsSupportedIn`, `SemispectralMeasure.HasCompactSupport`,
  `SemispectralMeasure.diagComplex`, `SemispectralMeasure.polarizedComplexMeasure`,
  `SemispectralMeasure.IsNormalized`, `SemispectralMeasure.IsProjValued`,
  `TauCeti.ProjValMeasure.toSemispectralMeasure`, `SemispectralMeasure.toProjValMeasure`.
- `OperatorDilation.PosOpValMeasure`: normalized POVM (`op Set.univ _ = ContinuousLinearMap.id`),
  with `PosOpValMeasure.toSemispectralMeasure`, `PosOpValMeasure.map`,
  `PosOpValMeasure.polarizedComplexMeasure`, `PosOpValMeasure.ofWeakCountablyAdditive`,
  `PosOpValMeasure.ofStrongCountablyAdditive`,
  `OperatorDilation.projValMeasureOfWeakCountablyAdditive`, and
  `TauCeti.ProjValMeasure.toPosOpValMeasure`.

## Main results

- Positivity, self-adjointness, Loewner order and operator-norm bounds (`norm_op_le_univ`,
  `norm_sq_op_apply_le`, `op_le_one`, `op_norm_le_one`), finite additivity, and countable additivity
  (`tendsto_sum_op_of_pairwise_disjoint`, `hasSum_op_of_pairwise_disjoint`,
  `hasSum_inner_op_of_pairwise_disjoint`).
- Polarized complex measure sesquilinearity, Young domination
  (`norm_polarizedComplexMeasure_apply_le`), total-variation estimates
  (`polarizedComplexMeasure_variation_univ_le`), and diagonal vector-integral identification.
- Extensionality (`ext_of_diag`, `ext`, `ext_iff_diag`), spectral-measure correspondence, and a
  non-projective qubit witness (`OperatorDilation.exists_nonProjective_posOpValMeasure_witness`).

## References

- V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge Univ. Press, 2003,
  DOI: `10.1017/cbo9780511546631`.
- B. Sz.-Nagy, C. Foias, H. Bercovici, L. Kérchy, *Harmonic Analysis of Operators on Hilbert
  Space*, Springer, 2010, DOI: `10.1007/978-1-4419-6094-8`.
- A. S. Holevo, *Probabilistic and Statistical Aspects of Quantum Theory*, Edizioni della Normale,
  2011, DOI: `10.1007/978-88-7642-378-9`.
- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, DOI: `10.1007/978-1-4612-6188-9`.
- K. Yosida, *Functional Analysis*, Springer, 1965, DOI: `10.1007/978-3-642-52814-9`.
- V. I. Bogachev, *Measure Theory*, Springer, 2007, DOI: `10.1007/978-3-540-34514-5`.
- W. F. Stinespring, *Positive functions on C*-algebras*, Proc. Amer. Math. Soc. **6** (1955),
  211–216, DOI: `10.1090/s0002-9939-1955-0069403-4`.
- M. Rosenberg, *Quasi-isometric dilations of operator-valued measures and Grothendieck's
  inequality*, Pacific J. Math. **103** (1982), 135–161, DOI: `10.2140/pjm.1982.103.135`.
- V. Kaftal, D. R. Larson, S. Zhang, *Operator-valued frames*, Trans. Amer. Math. Soc. **361**
  (2009), DOI: `10.1090/s0002-9947-09-04915-0`.
* Palle E. T. Jorgensen, James Tian, *From Classical to Quantum: Polymorphisms in
  Non-Commutative Probability*, arXiv:2407.11846 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Function Set
open scoped InnerProduct InnerProductSpace ENNReal NNReal Topology ComplexOrder

namespace MeasureTheory

section SemispectralDefinitions

/-- An **operator-valued semispectral measure** on a measurable space `Ω`, acting on a complex
Hilbert space `H` without assuming normalization `F(Ω) = 1`. -/
structure SemispectralMeasure (Ω : Type*) [MeasurableSpace Ω] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The bounded positive operator assigned to each measurable set. -/
  op : ∀ Δ : Set Ω, MeasurableSet Δ → (H →L[ℂ] H)
  /-- The finite diagonal scalar measures `ξ ↦ ⟨F(·) ξ, ξ⟩`. -/
  diag : H → Measure Ω
  /-- Each diagonal scalar measure is finite. -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements of `op` equal the diagonal scalar measures. -/
  inner_op : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ) (ξ : H),
    ⟪ξ, op Δ hΔ ξ⟫_ℂ = (((diag ξ) Δ).toReal : ℂ)

end SemispectralDefinitions

namespace SemispectralMeasure

noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-! ### Basic properties, positivity, additivity, and countable additivity -/

section BasicProps

/-- Each scalar diagonal measure of a semispectral measure is finite. -/
instance instIsFiniteMeasureDiag (F : SemispectralMeasure Ω H) (ξ : H) :
    IsFiniteMeasure (F.diag ξ) :=
  F.diag_finite ξ

/-- Evaluation of `F.op` is independent of the measurability proof. -/
lemma op_congr (F : SemispectralMeasure Ω H) {Δ₁ Δ₂ : Set Ω} (h : Δ₁ = Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    F.op Δ₁ h₁ = F.op Δ₂ h₂ := by
  subst h; rfl

/-- Diagonal inner product with the operator in the first slot. -/
lemma inner_op_apply_left (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ)
    (ξ : H) : ⟪F.op Δ hΔ ξ, ξ⟫_ℂ = (((F.diag ξ) Δ).toReal : ℂ) := by
  rw [← inner_conj_symm (F.op Δ hΔ ξ) ξ, F.inner_op Δ hΔ ξ, Complex.conj_ofReal]

/-- Every operator value `F.op Δ hΔ` is positive on `H`. -/
theorem isPositive_op (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (F.op Δ hΔ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  exact fun ξ ↦ by simp [F.inner_op_apply_left Δ hΔ ξ, ENNReal.toReal_nonneg]

/-- Every operator value `F.op Δ hΔ` is nonnegative in the Loewner order. -/
theorem op_nonneg (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    0 ≤ F.op Δ hΔ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (F.isPositive_op Δ hΔ)

/-- Every operator value `F.op Δ hΔ` is self-adjoint. -/
theorem isSelfAdjoint_op (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    IsSelfAdjoint (F.op Δ hΔ) :=
  (F.isPositive_op Δ hΔ).isSelfAdjoint

/-- Real part of the diagonal inner product equals `(F.diag ξ).real Δ`. -/
@[simp] lemma re_inner_op (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ)
    (ξ : H) : (⟪ξ, F.op Δ hΔ ξ⟫_ℂ).re = (F.diag ξ).real Δ := by
  rw [F.inner_op Δ hΔ ξ, Complex.ofReal_re, measureReal_def]

/-- The operator assigned to the empty set is `0`. -/
@[simp] theorem op_empty (F : SemispectralMeasure Ω H) : F.op ∅ MeasurableSet.empty = 0 := by
  apply ContinuousLinearMap.eq_of_diagonal
  exact fun ξ ↦ by simp [F.inner_op]

/-- Finite additivity of a semispectral measure on disjoint measurable sets. -/
theorem op_union (F : SemispectralMeasure Ω H) {Δ₁ Δ₂ : Set Ω}
    (hΔ₁ : MeasurableSet Δ₁) (hΔ₂ : MeasurableSet Δ₂) (hd : Disjoint Δ₁ Δ₂) :
    F.op (Δ₁ ∪ Δ₂) (hΔ₁.union hΔ₂) = F.op Δ₁ hΔ₁ + F.op Δ₂ hΔ₂ := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  simp only [_root_.add_apply, inner_add_right, F.inner_op, measure_union hd hΔ₂,
    ENNReal.toReal_add (measure_ne_top (F.diag ξ) Δ₁) (measure_ne_top (F.diag ξ) Δ₂)]
  push_cast; ring

/-- Set-difference additivity: `F(Δ₂ \ Δ₁) = F(Δ₂) - F(Δ₁)` whenever `Δ₁ ⊆ Δ₂`. -/
theorem op_diff (F : SemispectralMeasure Ω H) {Δ₁ Δ₂ : Set Ω} (hsub : Δ₁ ⊆ Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    F.op (Δ₂ \ Δ₁) (h₂.diff h₁) = F.op Δ₂ h₂ - F.op Δ₁ h₁ := by
  have hu := F.op_union h₁ (h₂.diff h₁) disjoint_sdiff_self_right
  rw [F.op_congr (Set.union_sdiff_cancel hsub) (h₁.union (h₂.diff h₁)) h₂] at hu
  exact eq_sub_of_add_eq' hu.symm

/-- Complement identity: `F(Δᶜ) = F(Ω) - F(Δ)`. -/
theorem op_compl (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    F.op Δᶜ hΔ.compl = F.op Set.univ MeasurableSet.univ - F.op Δ hΔ := by
  simpa [F.op_congr (Set.compl_eq_univ_sdiff Δ) hΔ.compl (MeasurableSet.univ.diff hΔ)] using
    F.op_diff (Set.subset_univ Δ) hΔ MeasurableSet.univ

/-- Monotonicity in the Loewner order: if `Δ₁ ⊆ Δ₂`, then `F(Δ₁) ≤ F(Δ₂)`. -/
theorem op_mono (F : SemispectralMeasure Ω H) {Δ₁ Δ₂ : Set Ω} (hsub : Δ₁ ⊆ Δ₂)
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    F.op Δ₁ h₁ ≤ F.op Δ₂ h₂ := by
  rw [ContinuousLinearMap.le_def, ← F.op_diff hsub h₁ h₂]
  exact F.isPositive_op (Δ₂ \ Δ₁) (h₂.diff h₁)

/-- Every measurable-set operator is bounded in Loewner order by `F(Ω)`. -/
theorem op_le_univ (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    F.op Δ hΔ ≤ F.op Set.univ MeasurableSet.univ :=
  F.op_mono (Set.subset_univ Δ) hΔ MeasurableSet.univ

private lemma op_finset_biUnion_aux {ι : Type*} (F : SemispectralMeasure Ω H) (s : Finset ι)
    {f : ι → Set Ω} (hd : Set.PairwiseDisjoint (↑s) f)
    (hm : ∀ b ∈ s, MeasurableSet (f b)) :
    F.op (⋃ b ∈ s, f b) (Finset.measurableSet_biUnion s hm) =
      ∑ p ∈ s.attach, F.op (f p.val) (hm p.val p.property) := by
  apply ContinuousLinearMap.eq_of_diagonal
  intro ξ
  have hfin : ∀ p ∈ s, F.diag ξ (f p) ≠ ⊤ := fun p _ ↦ measure_ne_top (F.diag ξ) (f p)
  rw [_root_.sum_apply, inner_sum]
  have hsum_eq : (∑ p ∈ s.attach, ⟪ξ, F.op (f p.val) (hm p.val p.property) ξ⟫_ℂ) =
      ∑ p ∈ s, (((F.diag ξ) (f p)).toReal : ℂ) := by
    rw [← Finset.sum_attach s fun p ↦ (((F.diag ξ) (f p)).toReal : ℂ)]
    exact Finset.sum_congr rfl fun p _ ↦ F.inner_op (f p.val) (hm p.val p.property) ξ
  rw [F.inner_op, hsum_eq, measure_biUnion_finset hd hm, ENNReal.toReal_sum hfin,
    Complex.ofReal_sum]

/-- Finite additivity over a `Finset` of pairwise disjoint measurable sets. -/
theorem op_biUnion_finset {ι : Type*} (F : SemispectralMeasure Ω H) (s : Finset ι)
    (Δ : ι → Set Ω) (hΔ : ∀ i, MeasurableSet (Δ i)) (hdisj : Pairwise (Disjoint on Δ)) :
    F.op (⋃ i ∈ s, Δ i) (Finset.measurableSet_biUnion s fun i _ ↦ hΔ i) =
      ∑ i ∈ s, F.op (Δ i) (hΔ i) := by
  rw [F.op_finset_biUnion_aux s (fun i _ j _ hij ↦ hdisj hij) (fun i _ ↦ hΔ i),
    ← Finset.sum_attach s fun p ↦ F.op (Δ p) (hΔ p)]

/-- Uniform operator-norm bound `‖F(Δ)‖ ≤ ‖F(Ω)‖`. -/
theorem norm_op_le_univ (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    ‖F.op Δ hΔ‖ ≤ ‖F.op Set.univ MeasurableSet.univ‖ :=
  ContinuousLinearMap.norm_le_norm_of_nonneg_of_le (F.op_nonneg Δ hΔ) (F.op_le_univ Δ hΔ)

/-- Quadratic norm bound `‖F(Δ) ξ‖ ^ 2 ≤ ‖F(Ω)‖ * (F.diag ξ).real Δ`. -/
theorem norm_sq_op_apply_le (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ)
    (ξ : H) :
    ‖F.op Δ hΔ ξ‖ ^ 2 ≤ ‖F.op Set.univ MeasurableSet.univ‖ * (F.diag ξ).real Δ := by
  have hsq := ContinuousLinearMap.norm_apply_sq_le_of_nonneg_of_le
    (F.op_nonneg Δ hΔ) (F.op_le_univ Δ hΔ) ξ
  rwa [F.inner_op_apply_left Δ hΔ ξ, RCLike.re_eq_complex_re, Complex.ofReal_re,
    ← measureReal_def] at hsq

/-- Real total mass of the diagonal scalar measure equals `re ⟪ξ, F(Ω) ξ⟫`. -/
theorem diag_real_univ (F : SemispectralMeasure Ω H) (ξ : H) :
    (F.diag ξ).real Set.univ = (⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ).re := by
  rw [F.re_inner_op]

/-- Real total mass of `F.diag ξ` is bounded by `‖F(Ω)‖ * ‖ξ‖ ^ 2`. -/
theorem diag_real_univ_le (F : SemispectralMeasure Ω H) (ξ : H) :
    (F.diag ξ).real Set.univ ≤ ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 := by
  rw [F.diag_real_univ]
  calc (⟪ξ, F.op Set.univ MeasurableSet.univ ξ⟫_ℂ).re
      ≤ ‖ξ‖ * ‖F.op Set.univ MeasurableSet.univ ξ‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖ξ‖ * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left ((F.op Set.univ MeasurableSet.univ).le_opNorm ξ) (norm_nonneg ξ)
    _ = ‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2 := by ring

/-- Extended total mass of `F.diag ξ` is bounded by `ENNReal.ofReal (‖F(Ω)‖ * ‖ξ‖ ^ 2)`. -/
theorem diag_univ_le (F : SemispectralMeasure Ω H) (ξ : H) :
    F.diag ξ Set.univ ≤ ENNReal.ofReal (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2) := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (F.diag_real_univ_le ξ)

/-- Strong countable additivity (partial-sum convergence): for pairwise disjoint measurable sets
`Δ n`, `(∑ k < n, F(Δ k)) ξ → F(⋃ k, Δ k) ξ` in norm. -/
theorem tendsto_sum_op_of_pairwise_disjoint (F : SemispectralMeasure Ω H) {Δ : ℕ → Set Ω}
    (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) (ξ : H) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k) : H →L[ℂ] H) ξ) atTop
      (𝓝 (F.op (⋃ k, Δ k) (MeasurableSet.iUnion hΔ) ξ)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  set U : Set Ω := ⋃ k, Δ k
  have hU : MeasurableSet U := MeasurableSet.iUnion hΔ
  have hmass : Tendsto (fun n ↦
      (F.diag ξ U - ∑ k ∈ Finset.range n, F.diag ξ (Δ k)).toReal) atTop (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_measure_iUnion_sub_sum_range (μ := F.diag ξ) (fun k ↦ (hΔ k).nullMeasurableSet)
        hdisj.aedisjoint (measure_ne_top _ _))
    simpa only [Function.comp_def, ENNReal.toReal_zero, U] using ht
  let R : ℕ → H →L[ℂ] H := fun n ↦ F.op (U \ ⋃ k ∈ Finset.range n, Δ k)
    (hU.diff (Finset.measurableSet_biUnion _ fun k _ ↦ hΔ k))
  have hR_eq : ∀ n, R n = F.op U hU - ∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k) := fun n ↦ by
    rw [← F.op_biUnion_finset (Finset.range n) Δ hΔ hdisj]
    exact F.op_diff (Set.iUnion₂_subset fun k _ ↦ Set.subset_iUnion Δ k)
      (Finset.measurableSet_biUnion _ fun k _ ↦ hΔ k) hU
  have hsq_bnd : ∀ n, ‖(∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k) : H →L[ℂ] H) ξ -
      F.op U hU ξ‖ ^ 2 ≤ ‖F.op Set.univ MeasurableSet.univ‖ *
        (F.diag ξ U - ∑ k ∈ Finset.range n, F.diag ξ (Δ k)).toReal := fun n ↦ by
    have hnorm := F.norm_sq_op_apply_le (U \ ⋃ k ∈ Finset.range n, Δ k)
      (hU.diff (Finset.measurableSet_biUnion (Finset.range n) fun k _ ↦ hΔ k)) ξ
    rw [show ‖(∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k) : H →L[ℂ] H) ξ - F.op U hU ξ‖ ^ 2 =
        ‖R n ξ‖ ^ 2 by rw [← norm_neg (R n ξ), hR_eq n, _root_.sub_apply, neg_sub]]
    refine hnorm.trans_eq ?_
    congr 1
    have hmeas' : (F.diag ξ).real (U \ ⋃ k ∈ Finset.range n, Δ k) =
        (⟪ξ, (F.op U hU - ∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k)) ξ⟫_ℂ).re := by
      have h0 : (F.diag ξ).real (U \ ⋃ k ∈ Finset.range n, Δ k) = (⟪ξ, R n ξ⟫_ℂ).re :=
        (F.re_inner_op _ _ ξ).symm
      simpa only [hR_eq n] using h0
    rw [hmeas', _root_.sub_apply, inner_sub_right, Complex.sub_re, _root_.sum_apply, inner_sum,
      Complex.re_sum]
    simp_rw [F.re_inner_op, measureReal_def]
    have hUle := sum_measure_le_measure_iUnion (μ := F.diag ξ)
      (fun k ↦ (hΔ k).nullMeasurableSet) hdisj.aedisjoint (Finset.range n)
    rw [ENNReal.toReal_sub_of_le hUle (measure_ne_top _ _),
      ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _]
  refine squeeze_zero (g := fun n ↦ Real.sqrt (‖F.op Set.univ MeasurableSet.univ‖ *
      (F.diag ξ U - ∑ k ∈ Finset.range n, F.diag ξ (Δ k)).toReal))
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
  · have hsqrt := Real.sqrt_le_sqrt (hsq_bnd n)
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  · simpa using (tendsto_const_nhds (x := ‖F.op Set.univ MeasurableSet.univ‖).mul hmass).sqrt

/-- Unconditional strong countable additivity (`HasSum`) for a semispectral measure: disjoint
measurable-set operators applied to `ξ` are unconditionally summable in `H` with sum
`F(⋃ n, Δ n) ξ`. -/
theorem hasSum_op_of_pairwise_disjoint (F : SemispectralMeasure Ω H) {Δ : ℕ → Set Ω}
    (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) (ξ : H) :
    HasSum (fun n ↦ F.op (Δ n) (hΔ n) ξ)
      (F.op (⋃ n, Δ n) (MeasurableSet.iUnion hΔ) ξ) := by
  have htend : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, F.op (Δ k) (hΔ k) ξ) atTop
      (𝓝 (F.op (⋃ n, Δ n) (MeasurableSet.iUnion hΔ) ξ)) := by
    simpa only [_root_.sum_apply] using F.tendsto_sum_op_of_pairwise_disjoint hΔ hdisj ξ
  have hsum_meas : Summable fun n ↦ (F.diag ξ).real (Δ n) := by
    have hmass : (∑' n, (F.diag ξ) (Δ n)) ≠ ∞ := by
      rw [← measure_iUnion₀ hdisj.aedisjoint (fun n ↦ (hΔ n).nullMeasurableSet)]
      exact measure_ne_top (μ := F.diag ξ) (s := ⋃ n, Δ n)
    simpa only [measureReal_def] using ENNReal.summable_toReal hmass
  have hs : Summable fun n ↦ F.op (Δ n) (hΔ n) ξ := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    set C : ℝ := ‖F.op Set.univ MeasurableSet.univ‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hsum_meas (ε ^ 2 / C) (by positivity)
    refine ⟨s, fun t ht ↦ ?_⟩
    have hUt : MeasurableSet (⋃ k ∈ t, Δ k) := Finset.measurableSet_biUnion t fun k _ ↦ hΔ k
    have hsum_op : ∑ k ∈ t, F.op (Δ k) (hΔ k) ξ = F.op (⋃ k ∈ t, Δ k) hUt ξ := by
      rw [← _root_.sum_apply, ← F.op_biUnion_finset t Δ hΔ hdisj]
    have hsum_meas_t : (F.diag ξ).real (⋃ k ∈ t, Δ k) = ∑ k ∈ t, (F.diag ξ).real (Δ k) := by
      rw [measureReal_def, measure_biUnion_finset (hdisj.pairwiseDisjoint (t : Set ℕ))
        (fun k _ ↦ hΔ k), ENNReal.toReal_sum fun k _ ↦ measure_ne_top _ _]; rfl
    have hsq : ‖∑ k ∈ t, F.op (Δ k) (hΔ k) ξ‖ ^ 2 < ε ^ 2 := by
      have h2 := hs t ht
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ measureReal_nonneg)] at h2
      have h1 := (F.norm_sq_op_apply_le (⋃ k ∈ t, Δ k) hUt ξ).trans_eq (by rw [hsum_meas_t])
      have hsum_nn : 0 ≤ ∑ k ∈ t, (F.diag ξ).real (Δ k) :=
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      calc ‖∑ k ∈ t, F.op (Δ k) (hΔ k) ξ‖ ^ 2
          = ‖F.op (⋃ k ∈ t, Δ k) hUt ξ‖ ^ 2 := by rw [hsum_op]
        _ ≤ ‖F.op Set.univ MeasurableSet.univ‖ * ∑ k ∈ t, (F.diag ξ).real (Δ k) := h1
        _ ≤ C * ∑ k ∈ t, (F.diag ξ).real (Δ k) :=
            mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hsum_nn
        _ < C * (ε ^ 2 / C) := mul_lt_mul_of_pos_left h2 hC
        _ = ε ^ 2 := mul_div_cancel₀ _ hC.ne'
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hsqrt
  exact (hs.hasSum_iff_tendsto_nat).mpr htend

/-- Weak countable additivity of a semispectral measure on pairwise disjoint measurable sets. -/
theorem hasSum_inner_op_of_pairwise_disjoint (F : SemispectralMeasure Ω H) {Δ : ℕ → Set Ω}
    (hΔ : ∀ n, MeasurableSet (Δ n)) (hdisj : Pairwise (Disjoint on Δ)) (ψ ξ : H) :
    HasSum (fun n ↦ ⟪ψ, F.op (Δ n) (hΔ n) ξ⟫_ℂ)
      ⟪ψ, F.op (⋃ n, Δ n) (MeasurableSet.iUnion hΔ) ξ⟫_ℂ :=
  (innerSL ℂ ψ).hasSum (F.hasSum_op_of_pairwise_disjoint hΔ hdisj ξ)

end BasicProps

/-! ### Extensionality -/

section Ext

private lemma ext_fields {F G : SemispectralMeasure Ω H} (hop : F.op = G.op)
    (hdiag : F.diag = G.diag) : F = G := by
  obtain ⟨o₁, d₁, _, _⟩ := F; obtain ⟨o₂, d₂, _, _⟩ := G
  obtain rfl : o₁ = o₂ := hop; obtain rfl : d₁ = d₂ := hdiag; rfl

/-- Two semispectral measures with identical diagonal scalar measures are equal. -/
theorem ext_of_diag {F G : SemispectralMeasure Ω H} (h : ∀ ξ : H, F.diag ξ = G.diag ξ) :
    F = G := by
  refine ext_fields ?_ (funext h)
  funext Δ hΔ
  exact ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ by rw [F.inner_op, G.inner_op, h ξ]

/-- Two semispectral measures agreeing on every measurable set are equal. -/
@[ext] theorem ext {F G : SemispectralMeasure Ω H}
    (h : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), F.op Δ hΔ = G.op Δ hΔ) : F = G := by
  refine ext_of_diag fun ξ ↦ Measure.ext fun Δ hΔ ↦ ?_
  have hr : (((F.diag ξ) Δ).toReal : ℂ) = (((G.diag ξ) Δ).toReal : ℂ) := by
    rw [← F.inner_op Δ hΔ ξ, ← G.inner_op Δ hΔ ξ, h Δ hΔ]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (F.diag ξ) Δ)
    (measure_ne_top (G.diag ξ) Δ)).mp (by exact_mod_cast hr)

/-- Equality of semispectral measures is equivalent to equality of diagonal scalar measures. -/
theorem ext_iff_diag {F G : SemispectralMeasure Ω H} :
    F = G ↔ ∀ ξ : H, F.diag ξ = G.diag ξ :=
  ⟨fun h ξ ↦ by rw [h], ext_of_diag⟩

end Ext

/-! ### Algebraic operations, pushforward, compression, point-mass measures, and constructors -/

section Operations

/-- The zero semispectral measure. -/
instance instZero : Zero (SemispectralMeasure Ω H) where
  zero := { op _ _ := 0, diag _ := 0, diag_finite _ := inferInstance, inner_op _ _ _ := by simp }

@[simp] theorem zero_op (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (0 : SemispectralMeasure Ω H).op Δ hΔ = 0 := by rfl

@[simp] theorem zero_diag (ξ : H) : (0 : SemispectralMeasure Ω H).diag ξ = 0 := by rfl

/-- Sum of two semispectral measures. -/
instance instAdd : Add (SemispectralMeasure Ω H) where
  add F G :=
    { op Δ hΔ := F.op Δ hΔ + G.op Δ hΔ
      diag ξ := F.diag ξ + G.diag ξ
      diag_finite _ := inferInstance
      inner_op Δ hΔ ξ := by
        simp only [_root_.add_apply, inner_add_right, F.inner_op, G.inner_op,
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
        push_cast; ring }

@[simp] theorem add_op (F G : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (F + G).op Δ hΔ = F.op Δ hΔ + G.op Δ hΔ := by rfl

@[simp] theorem add_diag (F G : SemispectralMeasure Ω H) (ξ : H) :
    (F + G).diag ξ = F.diag ξ + G.diag ξ := by rfl

/-- Nonnegative real scalar multiple of a semispectral measure. -/
instance instSMulNNReal : SMul ℝ≥0 (SemispectralMeasure Ω H) where
  smul c F :=
    { op Δ hΔ := (c : ℂ) • F.op Δ hΔ
      diag ξ := (c : ℝ≥0∞) • F.diag ξ
      diag_finite ξ := ⟨by
        simp only [smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (F.diag ξ) Set.univ)⟩
      inner_op Δ hΔ ξ := by
        simp only [_root_.smul_apply, inner_smul_right, F.inner_op, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.coe_toReal]
        push_cast; ring }

@[simp] theorem smul_op (c : ℝ≥0) (F : SemispectralMeasure Ω H) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (c • F).op Δ hΔ = (c : ℂ) • F.op Δ hΔ := by rfl

@[simp] theorem smul_diag (c : ℝ≥0) (F : SemispectralMeasure Ω H) (ξ : H) :
    (c • F).diag ξ = (c : ℝ≥0∞) • F.diag ξ := by rfl

/-- Pushforward of a semispectral measure along a measurable map `κ : Ω → Ω'`. -/
@[expose] def map (F : SemispectralMeasure Ω H) (κ : Ω → Ω') (hκ : Measurable κ) :
    SemispectralMeasure Ω' H where
  op Δ hΔ := F.op (κ ⁻¹' Δ) (hκ hΔ)
  diag ξ := Measure.map κ (F.diag ξ)
  diag_finite _ := inferInstance
  inner_op Δ hΔ ξ := by
    simpa only [Measure.map_apply hκ hΔ] using F.inner_op (κ ⁻¹' Δ) (hκ hΔ) ξ

@[simp] theorem map_op (F : SemispectralMeasure Ω H) (κ : Ω → Ω') (hκ : Measurable κ) (Δ : Set Ω')
    (hΔ : MeasurableSet Δ) : (F.map κ hκ).op Δ hΔ = F.op (κ ⁻¹' Δ) (hκ hΔ) := by rfl

@[simp] theorem map_diag (F : SemispectralMeasure Ω H) (κ : Ω → Ω') (hκ : Measurable κ) (ξ : H) :
    (F.map κ hκ).diag ξ = Measure.map κ (F.diag ξ) := by rfl

@[simp] theorem map_id (F : SemispectralMeasure Ω H) :
    F.map (id : Ω → Ω) measurable_id = F := by ext Δ hΔ; simp

@[simp] theorem map_map {Ω'' : Type*} [MeasurableSpace Ω''] (F : SemispectralMeasure Ω H)
    (f : Ω → Ω') (g : Ω' → Ω'') (hf : Measurable f) (hg : Measurable g) :
    (F.map f hf).map g hg = F.map (g ∘ f) (hg.comp hf) := by ext Δ hΔ; simp [Set.preimage_comp]

/-- Operator compression `Δ ↦ V† ∘L F(Δ) ∘L V` of a semispectral measure along `V : H' →L[ℂ] H`. -/
@[expose] def conj (F : SemispectralMeasure Ω H) (V : H' →L[ℂ] H) : SemispectralMeasure Ω H' where
  op Δ hΔ := V.adjoint ∘L (F.op Δ hΔ) ∘L V
  diag ξ := F.diag (V ξ)
  diag_finite _ := inferInstance
  inner_op Δ hΔ ξ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, F.inner_op Δ hΔ (V ξ)]

@[simp] theorem conj_op (F : SemispectralMeasure Ω H) (V : H' →L[ℂ] H) (Δ : Set Ω)
    (hΔ : MeasurableSet Δ) : (F.conj V).op Δ hΔ = V.adjoint ∘L (F.op Δ hΔ) ∘L V := by rfl

@[simp] theorem conj_diag (F : SemispectralMeasure Ω H) (V : H' →L[ℂ] H) (ξ : H') :
    (F.conj V).diag ξ = F.diag (V ξ) := by rfl

/-- Point-mass semispectral measure supported at `x₀ : Ω` with positive operator weight
`A : H →L[ℂ] H`. -/
@[expose] def dirac (x₀ : Ω) (A : H →L[ℂ] H) (hA : A.IsPositive) : SemispectralMeasure Ω H where
  op Δ _ := by classical exact if x₀ ∈ Δ then A else 0
  diag ξ := ENNReal.ofReal (⟪ξ, A ξ⟫_ℂ).re • Measure.dirac x₀
  diag_finite ξ := ⟨by simp [ENNReal.ofReal_lt_top]⟩
  inner_op Δ hΔ ξ := by
    classical
    have hre : ((⟪ξ, A ξ⟫_ℂ).re : ℂ) = ⟪ξ, A ξ⟫_ℂ :=
      RCLike.conj_eq_iff_re.mp ((inner_conj_symm _ _).trans (hA.isSymmetric ξ ξ))
    have hnn : 0 ≤ (⟪ξ, A ξ⟫_ℂ).re := hA.re_inner_nonneg_right ξ
    by_cases hx : x₀ ∈ Δ
    · simp [hx, Measure.dirac_apply' _ hΔ, ENNReal.toReal_ofReal hnn, hre]
    · simp [hx, Measure.dirac_apply' _ hΔ]

theorem dirac_op_of_mem {x₀ : Ω} {A : H →L[ℂ] H} (hA : A.IsPositive) {Δ : Set Ω}
    (hΔ : MeasurableSet Δ) (hx : x₀ ∈ Δ) : (dirac x₀ A hA).op Δ hΔ = A := by
  classical change (if x₀ ∈ Δ then A else 0) = A; simp [hx]

theorem dirac_op_of_notMem {x₀ : Ω} {A : H →L[ℂ] H} (hA : A.IsPositive) {Δ : Set Ω}
    (hΔ : MeasurableSet Δ) (hx : x₀ ∉ Δ) : (dirac x₀ A hA).op Δ hΔ = 0 := by
  classical change (if x₀ ∈ Δ then A else 0) = 0; simp [hx]

@[simp] theorem dirac_diag (x₀ : Ω) (A : H →L[ℂ] H) (hA : A.IsPositive) (ξ : H) :
    (dirac x₀ A hA).diag ξ = ENNReal.ofReal (⟪ξ, A ξ⟫_ℂ).re • Measure.dirac x₀ := by rfl

/-- Constructs a `SemispectralMeasure` from an operator-valued map `op` satisfying `op ∅ = 0`,
positivity, and weak diagonal countable additivity. -/
@[expose] def ofWeakCountablyAdditive
    (op : ∀ Δ : Set Ω, MeasurableSet Δ → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (isPositive_op : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), (op Δ hΔ).IsPositive)
    (hasSum_inner_op : ∀ (f : ℕ → Set Ω) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, op (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :
    SemispectralMeasure Ω H where
  op := op
  diag ξ := Measure.ofMeasurable
    (fun Δ hΔ ↦ ENNReal.ofReal (RCLike.re ⟪ξ, op Δ hΔ ξ⟫_ℂ)) (by simp [op_empty])
    (fun f hf hdisj ↦ by
      have hsum : HasSum (fun n ↦ RCLike.re ⟪ξ, op (f n) (hf n) ξ⟫_ℂ)
          (RCLike.re ⟪ξ, op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :=
        RCLike.reCLM.hasSum (hasSum_inner_op f hf hdisj ξ)
      have hnn : ∀ n, 0 ≤ RCLike.re ⟪ξ, op (f n) (hf n) ξ⟫_ℂ := fun n ↦
        (isPositive_op (f n) (hf n)).re_inner_nonneg_right ξ
      rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsum.summable])
  diag_finite ξ := ⟨by
    rw [Measure.ofMeasurable_apply Set.univ MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  inner_op Δ hΔ ξ := by
    rw [Measure.ofMeasurable_apply Δ hΔ,
      ENNReal.toReal_ofReal ((isPositive_op Δ hΔ).re_inner_nonneg_right ξ)]
    have hc := ((ContinuousLinearMap.isPositive_iff_complex (op Δ hΔ)).mp
      (isPositive_op Δ hΔ) ξ).1
    rw [← (isPositive_op Δ hΔ).inner_left_eq_inner_right ξ ξ]
    exact hc.symm

@[simp] theorem ofWeakCountablyAdditive_op
    (op : ∀ Δ : Set Ω, MeasurableSet Δ → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (isPositive_op : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), (op Δ hΔ).IsPositive)
    (hasSum_inner_op : ∀ (f : ℕ → Set Ω) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, op (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ)
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (ofWeakCountablyAdditive op op_empty isPositive_op hasSum_inner_op).op Δ hΔ = op Δ hΔ := rfl

/-- Constructs a `SemispectralMeasure` from an operator-valued map `op` satisfying `op ∅ = 0`,
positivity, and strong operator topology countable additivity. -/
@[expose] def ofStrongCountablyAdditive
    (op : ∀ Δ : Set Ω, MeasurableSet Δ → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (isPositive_op : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), (op Δ hΔ).IsPositive)
    (hasSum_op : ∀ (f : ℕ → Set Ω) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ op (f n) (hf n) ξ) (op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ)) :
    SemispectralMeasure Ω H :=
  ofWeakCountablyAdditive op op_empty isPositive_op
    fun f hf hdisj ξ ↦ (innerSL ℂ ξ).hasSum (hasSum_op f hf hdisj ξ)

@[simp] theorem ofStrongCountablyAdditive_op
    (op : ∀ Δ : Set Ω, MeasurableSet Δ → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (isPositive_op : ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), (op Δ hΔ).IsPositive)
    (hasSum_op : ∀ (f : ℕ → Set Ω) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ op (f n) (hf n) ξ) (op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ))
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (ofStrongCountablyAdditive op op_empty isPositive_op hasSum_op).op Δ hΔ = op Δ hΔ := rfl

end Operations

/-! ### Support and compact support -/

section Support

/-- A semispectral measure `F` is **supported in** `K : Set Ω` if every diagonal measure assigns
zero mass to `Kᶜ`. -/
def IsSupportedIn (F : SemispectralMeasure Ω H) (K : Set Ω) : Prop :=
  ∀ ξ : H, F.diag ξ Kᶜ = 0

theorem isSupportedIn_def (F : SemispectralMeasure Ω H) (K : Set Ω) :
    F.IsSupportedIn K = ∀ ξ : H, F.diag ξ Kᶜ = 0 := by rfl

@[grind =] theorem isSupportedIn_iff (F : SemispectralMeasure Ω H) (K : Set Ω) :
    F.IsSupportedIn K ↔ ∀ ξ : H, F.diag ξ Kᶜ = 0 := Iff.rfl

/-- For a measurable set `K`, `F` is supported in `K` iff `F(Kᶜ) = 0`. -/
theorem isSupportedIn_iff_op_compl_eq_zero (F : SemispectralMeasure Ω H) {K : Set Ω}
    (hK : MeasurableSet K) : F.IsSupportedIn K ↔ F.op Kᶜ hK.compl = 0 := by
  refine ⟨fun h ↦ ContinuousLinearMap.eq_of_diagonal _ _ fun ξ ↦ by simp [F.inner_op, h ξ],
    fun h ξ ↦ ?_⟩
  have hdiag := congrArg (fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ) h
  rw [F.inner_op, zero_apply, inner_zero_right] at hdiag
  exact (measureReal_eq_zero_iff (measure_ne_top (F.diag ξ) Kᶜ)).mp (by
    rw [measureReal_def]; exact_mod_cast hdiag)

theorem op_compl_eq_zero_of_isSupportedIn {F : SemispectralMeasure Ω H} {K : Set Ω}
    (hK : MeasurableSet K) (hsupp : F.IsSupportedIn K) : F.op Kᶜ hK.compl = 0 :=
  (F.isSupportedIn_iff_op_compl_eq_zero hK).mp hsupp

theorem op_eq_zero_of_disjoint_isSupportedIn {F : SemispectralMeasure Ω H} {K Δ : Set Ω}
    (hK : MeasurableSet K) (hsupp : F.IsSupportedIn K) (hΔ : MeasurableSet Δ)
    (hd : Disjoint Δ K) : F.op Δ hΔ = 0 :=
  le_antisymm ((F.op_mono hd.subset_compl_right hΔ hK.compl).trans_eq
    (F.op_compl_eq_zero_of_isSupportedIn hK hsupp)) (F.op_nonneg Δ hΔ)

theorem op_inter_eq_of_isSupportedIn {F : SemispectralMeasure Ω H} {K Δ : Set Ω}
    (hK : MeasurableSet K) (hsupp : F.IsSupportedIn K) (hΔ : MeasurableSet Δ) :
    F.op (Δ ∩ K) (hΔ.inter hK) = F.op Δ hΔ := by
  have h1 := F.op_union (hΔ.inter hK) (hΔ.diff hK)
    (disjoint_sdiff_self_right.mono_left inter_subset_right)
  have h0 : F.op (Δ \ K) (hΔ.diff hK) = 0 :=
    F.op_eq_zero_of_disjoint_isSupportedIn hK hsupp (hΔ.diff hK) disjoint_sdiff_self_left
  rw [F.op_congr (Set.inter_union_sdiff Δ K) ((hΔ.inter hK).union (hΔ.diff hK)) hΔ, h0,
    add_zero] at h1
  exact h1.symm

/-- A semispectral measure on a topological space has **compact support** if it is supported in some
compact set `K`. -/
def HasCompactSupport [TopologicalSpace Ω] (F : SemispectralMeasure Ω H) : Prop :=
  ∃ K : Set Ω, IsCompact K ∧ F.IsSupportedIn K

theorem hasCompactSupport_def [TopologicalSpace Ω] (F : SemispectralMeasure Ω H) :
    F.HasCompactSupport = ∃ K : Set Ω, IsCompact K ∧ F.IsSupportedIn K := by rfl

@[grind =] theorem hasCompactSupport_iff [TopologicalSpace Ω] (F : SemispectralMeasure Ω H) :
    F.HasCompactSupport ↔ ∃ K : Set Ω, IsCompact K ∧ F.IsSupportedIn K := Iff.rfl

/-- Every semispectral measure on a compact space has compact support. -/
theorem hasCompactSupport_of_compactSpace [TopologicalSpace Ω] [CompactSpace Ω]
    (F : SemispectralMeasure Ω H) : F.HasCompactSupport :=
  ⟨Set.univ, isCompact_univ, fun _ ↦ by simp⟩

/-- Pushing forward along a continuous map into a Hausdorff Borel space preserves compact
support. -/
theorem HasCompactSupport.map [TopologicalSpace Ω] [TopologicalSpace Ω'] [T2Space Ω']
    [OpensMeasurableSpace Ω'] {F : SemispectralMeasure Ω H} (hF : F.HasCompactSupport)
    {κ : Ω → Ω'} (hκc : Continuous κ) (hκm : Measurable κ) :
    (F.map κ hκm).HasCompactSupport := by
  obtain ⟨K, hKc, hKs⟩ := hF
  have hK' : IsCompact (κ '' K) := hKc.image hκc
  refine ⟨κ '' K, hK', fun ξ ↦ ?_⟩
  rw [map_diag, Measure.map_apply hκm hK'.isClosed.measurableSet.compl]
  refine measure_mono_null (fun x hx ↦ ?_) (hKs ξ)
  exact fun hxK ↦ hx ⟨x, hxK, rfl⟩

end Support

/-! ### Polarized complex measures and finite-variation bounds -/

section Polarization

/-- Finite diagonal measure embedded as a complex vector measure. -/
def diagComplex (F : SemispectralMeasure Ω H) (v : H) : ComplexMeasure Ω :=
  (@Measure.toSignedMeasure Ω _ (F.diag v) (F.diag_finite v)).toComplexMeasure 0

@[simp] theorem diagComplex_apply (F : SemispectralMeasure Ω H) (v : H) (Δ : Set Ω)
    (hΔ : MeasurableSet Δ) : diagComplex F v Δ = (((F.diag v) Δ).toReal : ℂ) := by
  rw [diagComplex, SignedMeasure.toComplexMeasure_apply,
    Measure.toSignedMeasure_apply_measurable hΔ, measureReal_def]; rfl

/-- The polarized complex vector measure `(ψ, ξ) ↦ ⟪ψ, F(·) ξ⟫_ℂ` of a semispectral measure. -/
def polarizedComplexMeasure (F : SemispectralMeasure Ω H) (ψ ξ : H) : ComplexMeasure Ω :=
  (1 / 4 : ℂ) •
    (diagComplex F (ξ + ψ) + Complex.I • diagComplex F (ξ + Complex.I • ψ) -
      diagComplex F (ξ - ψ) - Complex.I • diagComplex F (ξ - Complex.I • ψ))

/-- Polarization evaluates to the matrix element `⟪ψ, F(Δ) ξ⟫_ℂ`. -/
@[simp] theorem polarizedComplexMeasure_apply (F : SemispectralMeasure Ω H) (ψ ξ : H)
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    F.polarizedComplexMeasure ψ ξ Δ = ⟪ψ, F.op Δ hΔ ξ⟫_ℂ := by
  have hpol := LinearMap.inner_polarization (F.op Δ hΔ).toLinearMap ψ ξ
  simp only [ContinuousLinearMap.coe_coe] at hpol
  rw [F.inner_op Δ hΔ (ξ + ψ), F.inner_op Δ hΔ (ξ + Complex.I • ψ),
    F.inner_op Δ hΔ (ξ - ψ), F.inner_op Δ hΔ (ξ - Complex.I • ψ)] at hpol
  simpa only [polarizedComplexMeasure, _root_.smul_apply, _root_.add_apply, _root_.sub_apply,
    diagComplex_apply F (ξ + ψ) Δ hΔ, diagComplex_apply F (ξ + Complex.I • ψ) Δ hΔ,
    diagComplex_apply F (ξ - ψ) Δ hΔ, diagComplex_apply F (ξ - Complex.I • ψ) Δ hΔ,
    smul_eq_mul] using hpol

/-- On the diagonal, the polarized complex measure recovers the diagonal scalar measure. -/
theorem polarizedComplexMeasure_diag (F : SemispectralMeasure Ω H) (ξ : H)
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    F.polarizedComplexMeasure ξ ξ Δ = (((F.diag ξ) Δ).toReal : ℂ) := by
  rw [F.polarizedComplexMeasure_apply ξ ξ Δ hΔ, F.inner_op Δ hΔ ξ]

/-- On the diagonal, the polarized complex measure is `F.diag ξ` with constant density `1`. -/
theorem polarizedComplexMeasure_self_eq_withDensityᵥ (F : SemispectralMeasure Ω H) (ξ : H) :
    F.polarizedComplexMeasure ξ ξ = (F.diag ξ).withDensityᵥ fun _ ↦ (1 : ℂ) := by
  ext Δ hΔ
  rw [polarizedComplexMeasure_apply F ξ ξ Δ hΔ, F.inner_op Δ hΔ ξ,
    withDensityᵥ_apply (integrable_const _) hΔ, setIntegral_const, measureReal_def,
    Complex.real_smul, mul_one]

@[simp] theorem polarizedComplexMeasure_zero_left (F : SemispectralMeasure Ω H) (ξ : H) :
    F.polarizedComplexMeasure 0 ξ = 0 := by
  ext Δ hΔ; simp [F.polarizedComplexMeasure_apply _ _ Δ hΔ]

@[simp] theorem polarizedComplexMeasure_zero_right (F : SemispectralMeasure Ω H) (ψ : H) :
    F.polarizedComplexMeasure ψ 0 = 0 := by
  ext Δ hΔ; simp [F.polarizedComplexMeasure_apply _ _ Δ hΔ]

theorem polarizedComplexMeasure_add_left (F : SemispectralMeasure Ω H) (ψ ψ' ξ : H) :
    F.polarizedComplexMeasure (ψ + ψ') ξ =
      F.polarizedComplexMeasure ψ ξ + F.polarizedComplexMeasure ψ' ξ := by
  ext Δ hΔ; simp only [_root_.add_apply, F.polarizedComplexMeasure_apply _ _ Δ hΔ, inner_add_left]

theorem polarizedComplexMeasure_add_right (F : SemispectralMeasure Ω H) (ψ ξ ξ' : H) :
    F.polarizedComplexMeasure ψ (ξ + ξ') =
      F.polarizedComplexMeasure ψ ξ + F.polarizedComplexMeasure ψ ξ' := by
  ext Δ hΔ
  simp only [_root_.add_apply, F.polarizedComplexMeasure_apply _ _ Δ hΔ, map_add, inner_add_right]

theorem polarizedComplexMeasure_smul_left (F : SemispectralMeasure Ω H) (c : ℂ) (ψ ξ : H) :
    F.polarizedComplexMeasure (c • ψ) ξ = (star c) • F.polarizedComplexMeasure ψ ξ := by
  ext Δ hΔ
  simp only [_root_.smul_apply, F.polarizedComplexMeasure_apply _ _ Δ hΔ, inner_smul_left,
    starRingEnd_apply, smul_eq_mul]

theorem polarizedComplexMeasure_smul_right (F : SemispectralMeasure Ω H) (c : ℂ) (ψ ξ : H) :
    F.polarizedComplexMeasure ψ (c • ξ) = c • F.polarizedComplexMeasure ψ ξ := by
  ext Δ hΔ
  simp only [_root_.smul_apply, F.polarizedComplexMeasure_apply _ _ Δ hΔ, map_smul,
    inner_smul_right, smul_eq_mul]

private theorem norm_polarizedComplexMeasure_apply_le_of_ne_zero (F : SemispectralMeasure Ω H)
    {ψ ξ : H} (hψz : ψ ≠ 0) (hξz : ξ ≠ 0) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    ‖F.polarizedComplexMeasure ψ ξ Δ‖ ≤
      (‖ξ‖ / (2 * ‖ψ‖)) * (F.diag ψ).real Δ + (‖ψ‖ / (2 * ‖ξ‖)) * (F.diag ξ).real Δ := by
  have hψ : 0 < ‖ψ‖ := norm_pos_iff.mpr hψz
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξz
  set z : ℂ := F.polarizedComplexMeasure ψ ξ Δ
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    have := measureReal_nonneg (μ := F.diag ψ) (s := Δ)
    have := measureReal_nonneg (μ := F.diag ξ) (s := Δ)
    positivity
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set t : ℝ := Real.sqrt (‖ξ‖ / ‖ψ‖)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hξ hψ)
  set c : ℂ := star z / (‖z‖ : ℂ)
  have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzn.ne'
  have hc_mul : c * z = (‖z‖ : ℂ) := by
    have hmul : star z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.conj_mul']
    calc c * z = (star z * z) / (‖z‖ : ℂ) := div_mul_eq_mul_div _ _ _
      _ = (‖z‖ : ℂ) ^ 2 / (‖z‖ : ℂ) := by rw [hmul]
      _ = (‖z‖ : ℂ) := by field_simp [hnorm_ne]
  have hc_norm : star c * c = 1 := by
    have hmul : z * star z = (‖z‖ : ℂ) ^ 2 := by
      rw [RCLike.star_def, Complex.mul_conj']
    simp only [c, star_div₀, star_star]
    rw [show star (‖z‖ : ℂ) = (‖z‖ : ℂ) by rw [RCLike.star_def, Complex.conj_ofReal]]
    calc z / (‖z‖ : ℂ) * (star z / (‖z‖ : ℂ))
        = (z * star z) / (‖z‖ : ℂ) ^ 2 := by ring
      _ = (‖z‖ : ℂ) ^ 2 / (‖z‖ : ℂ) ^ 2 := by rw [hmul]
      _ = 1 := div_self (pow_ne_zero 2 hnorm_ne)
  have hpos : LinearMap.IsPositive (F.op Δ hΔ).toLinearMap := F.isPositive_op Δ hΔ
  set s : ℂ := ((t⁻¹ : ℝ) : ℂ)
  have hineq := hpos.two_mul_re_inner_le ((t : ℂ) • ψ) ((s * c) • ξ)
  have hlhs : RCLike.re ⟪(t : ℂ) • ψ, (F.op Δ hΔ).toLinearMap ((s * c) • ξ)⟫_ℂ = ‖z‖ := by
    change (⟪(t : ℂ) • ψ, F.op Δ hΔ ((s * c) • ξ)⟫_ℂ).re = ‖z‖
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      ← F.polarizedComplexMeasure_apply ψ ξ Δ hΔ]
    have hsimp : (t : ℂ) * (s * c * z) = (‖z‖ : ℂ) := by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      calc (t : ℂ) * (s * c * z)
          = ((t : ℂ) * (t : ℂ)⁻¹) * (c * z) := by
              rw [show s = (t : ℂ)⁻¹ from Complex.ofReal_inv t]; ring
        _ = 1 * (‖z‖ : ℂ) := by rw [mul_inv_cancel₀ ht_ne, hc_mul]
        _ = (‖z‖ : ℂ) := one_mul _
    rw [hsimp, Complex.ofReal_re]
  have hrhs1 : RCLike.re ⟪(t : ℂ) • ψ, (F.op Δ hΔ).toLinearMap ((t : ℂ) • ψ)⟫_ℂ =
      (‖ξ‖ / ‖ψ‖) * (F.diag ψ).real Δ := by
    change (⟪(t : ℂ) • ψ, F.op Δ hΔ ((t : ℂ) • ψ)⟫_ℂ).re = _
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      F.inner_op Δ hΔ ψ, ← measureReal_def]
    have hsq : t * t = ‖ξ‖ / ‖ψ‖ := Real.mul_self_sqrt (div_pos hξ hψ).le
    rw [← mul_assoc, ← Complex.ofReal_mul, hsq, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hrhs2 : RCLike.re ⟪(s * c) • ξ, (F.op Δ hΔ).toLinearMap ((s * c) • ξ)⟫_ℂ =
      (‖ψ‖ / ‖ξ‖) * (F.diag ξ).real Δ := by
    change (⟪(s * c) • ξ, F.op Δ hΔ ((s * c) • ξ)⟫_ℂ).re = _
    rw [map_smul, inner_smul_left, inner_smul_right, F.inner_op Δ hΔ ξ, ← measureReal_def]
    have hstar : (starRingEnd ℂ) (s * c) * (s * c) = ((‖ψ‖ / ‖ξ‖ : ℝ) : ℂ) := by
      have hsq : t⁻¹ * t⁻¹ = ‖ψ‖ / ‖ξ‖ := by
        rw [← mul_inv, Real.mul_self_sqrt (div_pos hξ hψ).le, inv_div]
      calc (starRingEnd ℂ) (s * c) * (s * c)
          = (s * s) * (star c * c) := by
              rw [map_mul, Complex.conj_ofReal, RCLike.star_def]; ring
        _ = ((t⁻¹ * t⁻¹ : ℝ) : ℂ) * 1 := by rw [hc_norm, Complex.ofReal_mul]
        _ = ((‖ψ‖ / ‖ξ‖ : ℝ) : ℂ) := by rw [mul_one, hsq]
    rw [← mul_assoc, hstar, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs1, hrhs2] at hineq
  have h1 : ‖ξ‖ / ‖ψ‖ = 2 * (‖ξ‖ / (2 * ‖ψ‖)) := by field_simp [hψ.ne']
  have h2 : ‖ψ‖ / ‖ξ‖ = 2 * (‖ψ‖ / (2 * ‖ξ‖)) := by field_simp [hξ.ne']
  rw [h1, h2] at hineq
  linarith

/-- Pointwise Young-type inequality for matrix elements of `F(Δ)`. -/
theorem norm_polarizedComplexMeasure_apply_le (F : SemispectralMeasure Ω H) {ψ ξ : H}
    (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    ‖F.polarizedComplexMeasure ψ ξ Δ‖ ≤
      (‖ξ‖ / (2 * ‖ψ‖)) * (F.diag ψ).real Δ + (‖ψ‖ / (2 * ‖ξ‖)) * (F.diag ξ).real Δ := by
  by_cases hψz : ψ = 0
  · subst ψ; simp only [F.polarizedComplexMeasure_zero_left, _root_.zero_apply, norm_zero]
    have := measureReal_nonneg (μ := F.diag ξ) (s := Δ)
    have := measureReal_nonneg (μ := F.diag (0 : H)) (s := Δ); positivity
  by_cases hξz : ξ = 0
  · subst ξ; simp only [F.polarizedComplexMeasure_zero_right, _root_.zero_apply, norm_zero]
    have := measureReal_nonneg (μ := F.diag ψ) (s := Δ)
    have := measureReal_nonneg (μ := F.diag (0 : H)) (s := Δ); positivity
  exact F.norm_polarizedComplexMeasure_apply_le_of_ne_zero hψz hξz Δ hΔ

/-- Variation bound for a polarized complex measure:
`(F.polarizedComplexMeasure ψ ξ).variation Set.univ ≤ ofReal (‖F(Ω)‖ * ‖ψ‖ * ‖ξ‖)`. -/
theorem polarizedComplexMeasure_variation_univ_le (F : SemispectralMeasure Ω H) (ψ ξ : H) :
    (F.polarizedComplexMeasure ψ ξ).variation Set.univ ≤
      ENNReal.ofReal (‖F.op Set.univ MeasurableSet.univ‖ * ‖ψ‖ * ‖ξ‖) := by
  by_cases hψz : ψ = 0
  · subst ψ; simp [F.polarizedComplexMeasure_zero_left]
  by_cases hξz : ξ = 0
  · subst ξ; simp [F.polarizedComplexMeasure_zero_right]
  have hψ : 0 < ‖ψ‖ := norm_pos_iff.mpr hψz
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξz
  let a : ℝ≥0 := ⟨‖ξ‖ / (2 * ‖ψ‖), by positivity⟩
  let b : ℝ≥0 := ⟨‖ψ‖ / (2 * ‖ξ‖), by positivity⟩
  let m : Measure Ω := a • F.diag ψ + b • F.diag ξ
  have hm (Δ : Set Ω) :
      m.real Δ = (a : ℝ) * (F.diag ψ).real Δ + (b : ℝ) * (F.diag ξ).real Δ := by
    simp only [m]
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply, measureReal_nnreal_smul_apply]
  have hmajor : (F.polarizedComplexMeasure ψ ξ).variation ≤ m := by
    refine MeasureTheory.VectorMeasure.variation_le_of_forall_eNorm_le fun Δ hΔ ↦ ?_
    have hbound : ‖F.polarizedComplexMeasure ψ ξ Δ‖ ≤ m.real Δ :=
      (F.norm_polarizedComplexMeasure_apply_le Δ hΔ).trans_eq (hm Δ).symm
    simpa only [measureReal_def, ofReal_norm] using ENNReal.ofReal_le_of_le_toReal hbound
  have hmass : m.real Set.univ ≤ ‖F.op Set.univ MeasurableSet.univ‖ * ‖ψ‖ * ‖ξ‖ := by
    rw [hm Set.univ]
    calc (a : ℝ) * (F.diag ψ).real Set.univ + (b : ℝ) * (F.diag ξ).real Set.univ
        ≤ (a : ℝ) * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ψ‖ ^ 2) +
            (b : ℝ) * (‖F.op Set.univ MeasurableSet.univ‖ * ‖ξ‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left (F.diag_real_univ_le ψ) a.val_nonneg)
            (mul_le_mul_of_nonneg_left (F.diag_real_univ_le ξ) b.val_nonneg)
      _ = ‖F.op Set.univ MeasurableSet.univ‖ * ‖ψ‖ * ‖ξ‖ := by
          rw [show (a : ℝ) = ‖ξ‖ / (2 * ‖ψ‖) from rfl,
            show (b : ℝ) = ‖ψ‖ / (2 * ‖ξ‖) from rfl]
          field_simp [hψ.ne', hξ.ne']; ring
  calc (F.polarizedComplexMeasure ψ ξ).variation Set.univ
      ≤ m Set.univ := hmajor Set.univ
    _ = ENNReal.ofReal (m.real Set.univ) := (ofReal_measureReal (μ := m) (s := Set.univ)).symm
    _ ≤ ENNReal.ofReal (‖F.op Set.univ MeasurableSet.univ‖ * ‖ψ‖ * ‖ξ‖) :=
        ENNReal.ofReal_le_ofReal hmass

/-- The variation of any polarized complex measure of a semispectral measure is finite. -/
instance instIsFiniteMeasurePolarizedVariation (F : SemispectralMeasure Ω H) (ψ ξ : H) :
    IsFiniteMeasure (F.polarizedComplexMeasure ψ ξ).variation :=
  ⟨(F.polarizedComplexMeasure_variation_univ_le ψ ξ).trans_lt ENNReal.ofReal_lt_top⟩

@[simp] theorem variation_polarizedComplexMeasure_self (F : SemispectralMeasure Ω H) (ξ : H) :
    (F.polarizedComplexMeasure ξ ξ).variation = F.diag ξ := by
  rw [F.polarizedComplexMeasure_self_eq_withDensityᵥ,
    Measure.variation_withDensityᵥ (integrable_const _)]
  simp

@[simp] theorem integral_polarizedComplexMeasure_self (F : SemispectralMeasure Ω H) (f : Ω → ℂ)
    (ξ : H) :
    ∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; F.polarizedComplexMeasure ξ ξ] =
      ∫ x, f x ∂(F.diag ξ) := by
  rw [F.polarizedComplexMeasure_self_eq_withDensityᵥ, VectorMeasure.integral_mul_withDensityᵥ_one]

end Polarization

/-! ### Normalization and projection-valued spectral measures -/

section SpectralBridge

/-- A semispectral measure `F` is **normalized** if `F(Ω) = 1`. -/
def IsNormalized (F : SemispectralMeasure Ω H) : Prop :=
  F.op Set.univ MeasurableSet.univ = 1

theorem isNormalized_def (F : SemispectralMeasure Ω H) :
    F.IsNormalized = (F.op Set.univ MeasurableSet.univ = 1) := by rfl

@[simp, grind =] theorem isNormalized_iff (F : SemispectralMeasure Ω H) :
    F.IsNormalized ↔ F.op Set.univ MeasurableSet.univ = 1 := Iff.rfl

/-- A semispectral measure `F` is **orthogonal projection-valued** if `F(Δ)` is an orthogonal
(`star`) projection for every measurable set `Δ`. -/
def IsProjValued (F : SemispectralMeasure Ω H) : Prop :=
  ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), IsStarProjection (F.op Δ hΔ)

theorem isProjValued_def (F : SemispectralMeasure Ω H) :
    F.IsProjValued = ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), IsStarProjection (F.op Δ hΔ) := by rfl

@[grind =] theorem isProjValued_iff (F : SemispectralMeasure Ω H) :
    F.IsProjValued ↔ ∀ (Δ : Set Ω) (hΔ : MeasurableSet Δ), IsStarProjection (F.op Δ hΔ) :=
  Iff.rfl

end SpectralBridge

end

end SemispectralMeasure
end MeasureTheory

namespace TauCeti.ProjValMeasure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Viewing a `TauCeti.ProjValMeasure` as a normalized, projection-valued `SemispectralMeasure`. -/
@[expose] def toSemispectralMeasure (P : ProjValMeasure Ω H) :
    MeasureTheory.SemispectralMeasure Ω H where
  op := P.proj
  diag := P.diag
  diag_finite := P.diag_finite
  inner_op := P.inner_proj

@[simp] theorem toSemispectralMeasure_op (P : ProjValMeasure Ω H) (Δ : Set Ω)
    (hΔ : MeasurableSet Δ) : P.toSemispectralMeasure.op Δ hΔ = P.proj Δ hΔ := by rfl

@[simp] theorem toSemispectralMeasure_diag (P : ProjValMeasure Ω H) (ξ : H) :
    P.toSemispectralMeasure.diag ξ = P.diag ξ := by rfl

theorem isNormalized_toSemispectralMeasure (P : ProjValMeasure Ω H) :
    P.toSemispectralMeasure.IsNormalized := by
  rw [MeasureTheory.SemispectralMeasure.isNormalized_iff]
  simp [ContinuousLinearMap.one_def]

theorem isProjValued_toSemispectralMeasure (P : ProjValMeasure Ω H) :
    P.toSemispectralMeasure.IsProjValued :=
  fun Δ hΔ ↦ P.isStarProjection_proj Δ hΔ

end TauCeti.ProjValMeasure

namespace MeasureTheory.SemispectralMeasure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Disjoint projections of a normalized projection-valued semispectral measure multiply to `0`. -/
theorem op_mul_eq_zero_of_disjoint_of_isProjValued {F : SemispectralMeasure Ω H}
    (hnorm : F.IsNormalized) (hproj : F.IsProjValued) {Δ₁ Δ₂ : Set Ω}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) (hd : Disjoint Δ₁ Δ₂) :
    F.op Δ₁ h₁ * F.op Δ₂ h₂ = 0 := by
  let P := F.op Δ₁ h₁; let Q := F.op Δ₂ h₂
  have hP := hproj Δ₁ h₁; have hQ := hproj Δ₂ h₂
  have hQ_le : Q ≤ 1 - P := le_sub_iff_add_le'.mpr (by
    rw [← F.op_union h₁ h₂ hd, ← (isNormalized_iff F).mp hnorm]; exact F.op_le_univ _ _)
  have hQP_zero : ∀ ξ : H, Q (P ξ) = 0 := fun ξ ↦ by
    have hPu : P (P ξ) = P ξ := by
      simpa [ContinuousLinearMap.mul_def] using
        congrArg (fun f : H →L[ℂ] H ↦ f ξ) hP.isIdempotentElem.eq
    have hre_le : RCLike.re ⟪Q (P ξ), P ξ⟫_ℂ ≤ 0 := by
      have hsub := (ContinuousLinearMap.le_def.mp hQ_le).re_inner_nonneg_left (P ξ)
      simp only [_root_.sub_apply, _root_.one_apply_eq_self, hPu, sub_self, zero_sub,
        inner_neg_left, map_neg, Left.nonneg_neg_iff] at hsub
      exact hsub
    have hnorm_sq : ‖Q (P ξ)‖ ^ 2 = RCLike.re ⟪Q (P ξ), P ξ⟫_ℂ := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]; congr 1
      have hQu : Q (Q (P ξ)) = Q (P ξ) := by
        simpa [ContinuousLinearMap.mul_def] using
          congrArg (fun f : H →L[ℂ] H ↦ f (P ξ)) hQ.isIdempotentElem.eq
      calc ⟪Q (P ξ), Q (P ξ)⟫_ℂ
          = ⟪P ξ, Q.adjoint (Q (P ξ))⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪P ξ, Q (P ξ)⟫_ℂ := by rw [hQ.isSelfAdjoint.adjoint_eq, hQu]
        _ = ⟪Q (P ξ), P ξ⟫_ℂ := (hQ.isSelfAdjoint.isSymmetric (P ξ) (P ξ)).symm
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm (hnorm_sq ▸ hre_le) (sq_nonneg _)))
  have hadj : star (Q * P) = 0 := by simp [show Q * P = 0 from by ext ξ; exact hQP_zero ξ]
  rwa [star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq] at hadj

/-- Multiplicativity on intersections for a normalized projection-valued semispectral measure. -/
theorem op_mul_eq_inter_of_isProjValued {F : SemispectralMeasure Ω H}
    (hnorm : F.IsNormalized) (hproj : F.IsProjValued) {Δ₁ Δ₂ : Set Ω}
    (h₁ : MeasurableSet Δ₁) (h₂ : MeasurableSet Δ₂) :
    F.op Δ₁ h₁ * F.op Δ₂ h₂ = F.op (Δ₁ ∩ Δ₂) (h₁.inter h₂) := by
  have hA : F.op Δ₁ h₁ = F.op (Δ₁ \ Δ₂) (h₁.diff h₂) + F.op (Δ₁ ∩ Δ₂) (h₁.inter h₂) := by
    rw [← F.op_union (h₁.diff h₂) (h₁.inter h₂) disjoint_sdiff_inter]
    exact F.op_congr (Set.sdiff_union_inter Δ₁ Δ₂).symm h₁ ((h₁.diff h₂).union (h₁.inter h₂))
  have hB : F.op Δ₂ h₂ = F.op (Δ₂ \ Δ₁) (h₂.diff h₁) + F.op (Δ₁ ∩ Δ₂) (h₁.inter h₂) := by
    rw [← F.op_union (h₂.diff h₁) (h₁.inter h₂)
      (disjoint_sdiff_inter.mono_right (Set.inter_comm Δ₁ Δ₂).le)]
    exact F.op_congr (by rw [Set.inter_comm]; exact (Set.sdiff_union_inter Δ₂ Δ₁).symm)
      h₂ ((h₂.diff h₁).union (h₁.inter h₂))
  rw [hA, hB, add_mul, mul_add, mul_add,
    op_mul_eq_zero_of_disjoint_of_isProjValued hnorm hproj (h₁.diff h₂) (h₂.diff h₁)
      (disjoint_sdiff_self_left.mono_right Set.sdiff_subset),
    op_mul_eq_zero_of_disjoint_of_isProjValued hnorm hproj (h₁.diff h₂) (h₁.inter h₂)
      disjoint_sdiff_inter,
    op_mul_eq_zero_of_disjoint_of_isProjValued hnorm hproj (h₁.inter h₂) (h₂.diff h₁)
      (disjoint_sdiff_inter.symm.mono_left (Set.inter_comm Δ₁ Δ₂).le),
    (hproj (Δ₁ ∩ Δ₂) (h₁.inter h₂)).isIdempotentElem]
  simp

/-- Upgrade a normalized, projection-valued `SemispectralMeasure` to a `TauCeti.ProjValMeasure`. -/
@[expose] def toProjValMeasure (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized)
    (hproj : F.IsProjValued) : TauCeti.ProjValMeasure Ω H where
  proj := F.op
  diag := F.diag
  diag_finite := F.diag_finite
  inner_proj := F.inner_op
  proj_univ := by simpa [ContinuousLinearMap.one_def] using (isNormalized_iff F).mp hnorm
  proj_inter Δ₁ Δ₂ h₁ h₂ := op_mul_eq_inter_of_isProjValued hnorm hproj h₁ h₂

@[simp] theorem toProjValMeasure_proj (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized)
    (hproj : F.IsProjValued) (Δ : Set Ω) (hΔ : MeasurableSet Δ) :
    (F.toProjValMeasure hnorm hproj).proj Δ hΔ = F.op Δ hΔ := by rfl

@[simp] theorem toProjValMeasure_diag (F : SemispectralMeasure Ω H) (hnorm : F.IsNormalized)
    (hproj : F.IsProjValued) (ξ : H) :
    (F.toProjValMeasure hnorm hproj).diag ξ = F.diag ξ := by rfl

@[simp] theorem toProjValMeasure_toSemispectralMeasure (F : SemispectralMeasure Ω H)
    (hnorm : F.IsNormalized) (hproj : F.IsProjValued) :
    (F.toProjValMeasure hnorm hproj).toSemispectralMeasure = F := by
  ext Δ hΔ; rw [TauCeti.ProjValMeasure.toSemispectralMeasure_op, toProjValMeasure_proj]

end MeasureTheory.SemispectralMeasure

namespace TauCeti.ProjValMeasure

variable {Ω : Type*} [MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] theorem toSemispectralMeasure_toProjValMeasure (P : ProjValMeasure Ω H) :
    P.toSemispectralMeasure.toProjValMeasure P.isNormalized_toSemispectralMeasure
      P.isProjValued_toSemispectralMeasure = P := by
  ext Δ hΔ; rw [MeasureTheory.SemispectralMeasure.toProjValMeasure_proj, toSemispectralMeasure_op]

end TauCeti.ProjValMeasure

/-! ### Normalized positive operator-valued measures (`OperatorDilation.PosOpValMeasure`) -/

namespace OperatorDilation

/-- A normalized **positive operator-valued measure** (POVM) on the measurable sets of `X`,
acting on a complex Hilbert space `H`. -/
structure PosOpValMeasure (X : Type*) [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The positive operator assigned to each measurable set. -/
  op : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H)
  /-- The diagonal scalar measures, carried as data. -/
  diag : H → Measure X
  /-- Each diagonal scalar measure is finite. -/
  diag_finite : ∀ ξ : H, IsFiniteMeasure (diag ξ)
  /-- Diagonal matrix elements of the POVM operators coincide with the diagonal measures. -/
  inner_op : ∀ (B : Set X) (hB : MeasurableSet B) (ξ : H),
    ⟪ξ, op B hB ξ⟫_ℂ = (((diag ξ) B).toReal : ℂ)
  /-- Normalization on the whole space. -/
  op_univ : op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H

attribute [simp] PosOpValMeasure.op_univ

section PosOpValMeasureSection

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace PosOpValMeasure

/-- View a normalized `PosOpValMeasure` as a `MeasureTheory.SemispectralMeasure`. -/
@[expose] def toSemispectralMeasure (Q : PosOpValMeasure X H) :
    MeasureTheory.SemispectralMeasure X H :=
  ⟨Q.op, Q.diag, Q.diag_finite, Q.inner_op⟩

@[simp] theorem toSemispectralMeasure_op (Q : PosOpValMeasure X H) (B : Set X)
    (hB : MeasurableSet B) : Q.toSemispectralMeasure.op B hB = Q.op B hB := rfl

@[simp] theorem toSemispectralMeasure_diag (Q : PosOpValMeasure X H) (ξ : H) :
    Q.toSemispectralMeasure.diag ξ = Q.diag ξ := rfl

theorem isNormalized_toSemispectralMeasure (Q : PosOpValMeasure X H) :
    Q.toSemispectralMeasure.IsNormalized := by
  rw [MeasureTheory.SemispectralMeasure.isNormalized_iff, toSemispectralMeasure_op, Q.op_univ,
    ContinuousLinearMap.one_def]

private lemma toSemispectralMeasure_injective :
    Function.Injective (PosOpValMeasure.toSemispectralMeasure (X := X) (H := H)) := by
  rintro ⟨o₁, d₁, _, _, _⟩ ⟨o₂, d₂, _, _, _⟩ h; cases h; rfl

/-- Each diagonal scalar measure of a POVM is finite. -/
instance instIsFiniteMeasureDiag (Q : PosOpValMeasure X H) (ξ : H) :
    IsFiniteMeasure (Q.diag ξ) := Q.diag_finite ξ

lemma op_congr (Q : PosOpValMeasure X H) {B₁ B₂ : Set X} (h : B₁ = B₂)
    (h₁ : MeasurableSet B₁) (h₂ : MeasurableSet B₂) : Q.op B₁ h₁ = Q.op B₂ h₂ :=
  Q.toSemispectralMeasure.op_congr h h₁ h₂

lemma inner_op_apply_left (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) (ξ : H) :
    ⟪Q.op B hB ξ, ξ⟫_ℂ = (((Q.diag ξ) B).toReal : ℂ) :=
  Q.toSemispectralMeasure.inner_op_apply_left B hB ξ

@[simp] lemma op_empty (Q : PosOpValMeasure X H) : Q.op ∅ MeasurableSet.empty = 0 :=
  Q.toSemispectralMeasure.op_empty

lemma isSelfAdjoint_op (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    IsSelfAdjoint (Q.op B hB) := Q.toSemispectralMeasure.isSelfAdjoint_op B hB

theorem isPositive_op (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    (Q.op B hB).IsPositive := Q.toSemispectralMeasure.isPositive_op B hB

theorem op_nonneg (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    0 ≤ Q.op B hB := Q.toSemispectralMeasure.op_nonneg B hB

lemma op_union (Q : PosOpValMeasure X H) {B₁ B₂ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hd : Disjoint B₁ B₂) :
    Q.op (B₁ ∪ B₂) (hB₁.union hB₂) = Q.op B₁ hB₁ + Q.op B₂ hB₂ :=
  Q.toSemispectralMeasure.op_union hB₁ hB₂ hd

/-- Finite additivity of a POVM over pairwise disjoint measurable sets indexed by a `Finset`. -/
theorem op_finset_biUnion (Q : PosOpValMeasure X H) {ι : Type*} (s : Finset ι)
    {f : ι → Set X} (hd : Set.PairwiseDisjoint (↑s) f) (hm : ∀ b ∈ s, MeasurableSet (f b)) :
    Q.op (⋃ b ∈ s, f b) (Finset.measurableSet_biUnion s hm) =
      ∑ p ∈ s.attach, Q.op (f p.val) (hm p.val p.property) :=
  Q.toSemispectralMeasure.op_finset_biUnion_aux s hd hm

@[simp] lemma op_compl (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    Q.op Bᶜ hB.compl = 1 - Q.op B hB := by
  simpa [ContinuousLinearMap.one_def] using Q.toSemispectralMeasure.op_compl B hB

/-- Every measurable-set value of a POVM is bounded above by `1` in the Loewner order. -/
theorem op_le_one (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) : Q.op B hB ≤ 1 := by
  simpa [ContinuousLinearMap.one_def] using Q.toSemispectralMeasure.op_le_univ B hB

/-- Every measurable-set value of a POVM is a contraction: `‖Q(B)‖ ≤ 1`. -/
theorem op_norm_le_one (Q : PosOpValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    ‖Q.op B hB‖ ≤ 1 :=
  (Q.toSemispectralMeasure.norm_op_le_univ B hB).trans (by
    simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H))

lemma op_sdiff (Q : PosOpValMeasure X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    Q.op (B₂ \ B₁) (hB₂.diff hB₁) = Q.op B₂ hB₂ - Q.op B₁ hB₁ :=
  Q.toSemispectralMeasure.op_diff hsub hB₁ hB₂

theorem op_mono (Q : PosOpValMeasure X H) {B₁ B₂ : Set X} (hsub : B₁ ⊆ B₂)
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) : Q.op B₁ hB₁ ≤ Q.op B₂ hB₂ :=
  Q.toSemispectralMeasure.op_mono hsub hB₁ hB₂

@[simp] theorem diag_real_univ (Q : PosOpValMeasure X H) (ξ : H) :
    (Q.diag ξ).real Set.univ = ‖ξ‖ ^ 2 := by
  rw [← Q.toSemispectralMeasure_diag, Q.toSemispectralMeasure.diag_real_univ ξ,
    toSemispectralMeasure_op, Q.op_univ, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K, ← RCLike.re_eq_complex_re, ← RCLike.ofReal_pow, RCLike.ofReal_re]

@[simp] theorem diag_univ (Q : PosOpValMeasure X H) (ξ : H) :
    Q.diag ξ Set.univ = ‖ξ‖ₑ ^ 2 := by
  rw [← ofReal_measureReal, Q.diag_real_univ ξ, ENNReal.ofReal_pow (norm_nonneg ξ), ofReal_norm]

/-! ### Polarized complex measures and total variation -/

/-- The polarized complex measure associated with `(ψ, ξ)`, satisfying
`Q.polarizedComplexMeasure ψ ξ B = ⟪ψ, Q.op B hB ξ⟫_ℂ` on measurable sets. -/
noncomputable def polarizedComplexMeasure (Q : PosOpValMeasure X H) (ψ ξ : H) :
    ComplexMeasure X :=
  Q.toSemispectralMeasure.polarizedComplexMeasure ψ ξ

@[simp] theorem polarizedComplexMeasure_apply (Q : PosOpValMeasure X H) (ψ ξ : H)
    (B : Set X) (hB : MeasurableSet B) : Q.polarizedComplexMeasure ψ ξ B = ⟪ψ, Q.op B hB ξ⟫_ℂ :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_apply ψ ξ B hB

theorem polarizedComplexMeasure_diag (Q : PosOpValMeasure X H) (ξ : H)
    (B : Set X) (hB : MeasurableSet B) :
    Q.polarizedComplexMeasure ξ ξ B = (((Q.diag ξ) B).toReal : ℂ) :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_diag ξ B hB

@[simp] theorem polarizedComplexMeasure_zero_left (Q : PosOpValMeasure X H) (ξ : H) :
    Q.polarizedComplexMeasure 0 ξ = 0 :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_zero_left ξ

@[simp] theorem polarizedComplexMeasure_zero_right (Q : PosOpValMeasure X H) (ψ : H) :
    Q.polarizedComplexMeasure ψ 0 = 0 :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_zero_right ψ

theorem polarizedComplexMeasure_add_left (Q : PosOpValMeasure X H) (ψ ψ' ξ : H) :
    Q.polarizedComplexMeasure (ψ + ψ') ξ =
      Q.polarizedComplexMeasure ψ ξ + Q.polarizedComplexMeasure ψ' ξ :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_add_left ψ ψ' ξ

theorem polarizedComplexMeasure_add_right (Q : PosOpValMeasure X H) (ψ ξ ξ' : H) :
    Q.polarizedComplexMeasure ψ (ξ + ξ') =
      Q.polarizedComplexMeasure ψ ξ + Q.polarizedComplexMeasure ψ ξ' :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_add_right ψ ξ ξ'

theorem polarizedComplexMeasure_smul_left (Q : PosOpValMeasure X H) (c : ℂ) (ψ ξ : H) :
    Q.polarizedComplexMeasure (c • ψ) ξ = (star c) • Q.polarizedComplexMeasure ψ ξ :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_smul_left c ψ ξ

theorem polarizedComplexMeasure_smul_right (Q : PosOpValMeasure X H) (c : ℂ) (ψ ξ : H) :
    Q.polarizedComplexMeasure ψ (c • ξ) = c • Q.polarizedComplexMeasure ψ ξ :=
  Q.toSemispectralMeasure.polarizedComplexMeasure_smul_right c ψ ξ

/-- Pointwise Young-type bound on `‖Q.polarizedComplexMeasure ψ ξ B‖` for nonzero vectors. -/
theorem norm_polarizedComplexMeasure_apply_le (Q : PosOpValMeasure X H) {ψ ξ : H}
    (hψz : ψ ≠ 0) (hξz : ξ ≠ 0) (B : Set X) (hB : MeasurableSet B) :
    ‖Q.polarizedComplexMeasure ψ ξ B‖ ≤
      (‖ξ‖ / (2 * ‖ψ‖)) * (Q.diag ψ).real B + (‖ψ‖ / (2 * ‖ξ‖)) * (Q.diag ξ).real B :=
  Q.toSemispectralMeasure.norm_polarizedComplexMeasure_apply_le_of_ne_zero hψz hξz B hB

/-- Sharp total variation bound for the polarized complex measure of a POVM. -/
theorem polarizedComplexMeasure_variation_univ_le (Q : PosOpValMeasure X H) (ψ ξ : H) :
    (Q.polarizedComplexMeasure ψ ξ).variation Set.univ ≤ ENNReal.ofReal (‖ψ‖ * ‖ξ‖) := by
  refine (Q.toSemispectralMeasure.polarizedComplexMeasure_variation_univ_le ψ ξ).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [toSemispectralMeasure_op, Q.op_univ]
  have hle : ‖ContinuousLinearMap.id ℂ H‖ * ‖ψ‖ * ‖ξ‖ ≤ 1 * ‖ψ‖ * ‖ξ‖ := by
    gcongr; exact ContinuousLinearMap.norm_id_le
  simpa using hle

/-- The total variation measure of `Q.polarizedComplexMeasure ψ ξ` is finite. -/
instance instIsFiniteMeasurePolarizedVariation (Q : PosOpValMeasure X H) (ψ ξ : H) :
    IsFiniteMeasure (Q.polarizedComplexMeasure ψ ξ).variation :=
  Q.toSemispectralMeasure.instIsFiniteMeasurePolarizedVariation ψ ξ

/-! ### Strong and weak countable additivity -/

/-- Strong operator topology convergence of partial sums of a POVM over disjoint sets. -/
theorem tendsto_sum_op_of_pairwise_disjoint (Q : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ξ : H) :
    Tendsto (fun n ↦ (∑ k < n, Q.op (f k) (hf k) : H →L[ℂ] H) ξ) Filter.atTop
      (𝓝 (Q.op (⋃ k, f k) (MeasurableSet.iUnion hf) ξ)) := by
  simpa only [Nat.Iio_eq_range, toSemispectralMeasure_op] using
    Q.toSemispectralMeasure.tendsto_sum_op_of_pairwise_disjoint hf hdisj ξ

/-- Unconditional strong countable additivity of a POVM on pairwise disjoint measurable sets. -/
theorem hasSum_op_of_pairwise_disjoint (Q : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ξ : H) :
    HasSum (fun n ↦ Q.op (f n) (hf n) ξ) (Q.op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) :=
  Q.toSemispectralMeasure.hasSum_op_of_pairwise_disjoint hf hdisj ξ

/-- Weak countable additivity of a POVM on pairwise disjoint measurable sets. -/
theorem hasSum_inner_op_of_pairwise_disjoint (Q : PosOpValMeasure X H) {f : ℕ → Set X}
    (hf : ∀ n, MeasurableSet (f n)) (hdisj : Pairwise (Disjoint on f)) (ψ ξ : H) :
    HasSum (fun n ↦ ⟪ψ, Q.op (f n) (hf n) ξ⟫_ℂ)
      ⟪ψ, Q.op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ :=
  Q.toSemispectralMeasure.hasSum_inner_op_of_pairwise_disjoint hf hdisj ψ ξ

/-! ### Constructors from textbook axioms -/

/-- Constructs a `PosOpValMeasure` from an operator-valued map `op` satisfying normalization,
positivity, and weak diagonal countable additivity. -/
@[expose] noncomputable def ofWeakCountablyAdditive
    (op : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (op_univ : op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (isPositive_op : ∀ (B : Set X) (hB : MeasurableSet B), (op B hB).IsPositive)
    (hasSum_inner_op : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, op (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :
    PosOpValMeasure X H where
  op := op
  diag := (MeasureTheory.SemispectralMeasure.ofWeakCountablyAdditive
    op op_empty isPositive_op hasSum_inner_op).diag
  diag_finite := (MeasureTheory.SemispectralMeasure.ofWeakCountablyAdditive
    op op_empty isPositive_op hasSum_inner_op).diag_finite
  inner_op := (MeasureTheory.SemispectralMeasure.ofWeakCountablyAdditive
    op op_empty isPositive_op hasSum_inner_op).inner_op
  op_univ := op_univ

@[simp] lemma ofWeakCountablyAdditive_op
    (op : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (op_univ : op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (isPositive_op : ∀ (B : Set X) (hB : MeasurableSet B), (op B hB).IsPositive)
    (hasSum_inner_op : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, op (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ)
    (B : Set X) (hB : MeasurableSet B) :
    (ofWeakCountablyAdditive op op_empty op_univ isPositive_op hasSum_inner_op).op B hB =
      op B hB := rfl

/-- Constructs a `PosOpValMeasure` from an operator-valued map `op` satisfying normalization,
positivity, and strong operator topology countable additivity. -/
@[expose] noncomputable def ofStrongCountablyAdditive
    (op : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (op_univ : op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (isPositive_op : ∀ (B : Set X) (hB : MeasurableSet B), (op B hB).IsPositive)
    (hasSum_op : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ op (f n) (hf n) ξ) (op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ)) :
    PosOpValMeasure X H where
  op := op
  diag := (MeasureTheory.SemispectralMeasure.ofStrongCountablyAdditive
    op op_empty isPositive_op hasSum_op).diag
  diag_finite := (MeasureTheory.SemispectralMeasure.ofStrongCountablyAdditive
    op op_empty isPositive_op hasSum_op).diag_finite
  inner_op := (MeasureTheory.SemispectralMeasure.ofStrongCountablyAdditive
    op op_empty isPositive_op hasSum_op).inner_op
  op_univ := op_univ

@[simp] lemma ofStrongCountablyAdditive_op
    (op : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (op_empty : op ∅ MeasurableSet.empty = 0)
    (op_univ : op Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (isPositive_op : ∀ (B : Set X) (hB : MeasurableSet B), (op B hB).IsPositive)
    (hasSum_op : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ op (f n) (hf n) ξ) (op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ))
    (B : Set X) (hB : MeasurableSet B) :
    (ofStrongCountablyAdditive op op_empty op_univ isPositive_op hasSum_op).op B hB =
      op B hB := rfl

/-! ### Pushforward and extensionality -/

/-- Pushforward of a `PosOpValMeasure` along a measurable map. -/
@[expose] noncomputable def map (Q : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f) :
    PosOpValMeasure Y H :=
  let F := Q.toSemispectralMeasure.map f hf
  { op := F.op, diag := F.diag, diag_finite := F.diag_finite, inner_op := F.inner_op
    op_univ := by
      simpa only [F, MeasureTheory.SemispectralMeasure.map_op, toSemispectralMeasure_op,
        Set.preimage_univ] using Q.op_univ }

@[simp] theorem map_op (Q : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f)
    (B : Set Y) (hB : MeasurableSet B) : (Q.map f hf).op B hB = Q.op (f ⁻¹' B) (hf hB) := rfl

@[simp] theorem map_diag (Q : PosOpValMeasure X H) (f : X → Y) (hf : Measurable f) (ξ : H) :
    (Q.map f hf).diag ξ = Measure.map f (Q.diag ξ) := rfl

/-- Two POVMs with the same diagonal scalar measures are equal. -/
theorem ext_of_diag {Q₁ Q₂ : PosOpValMeasure X H}
    (h : ∀ ξ : H, Q₁.diag ξ = Q₂.diag ξ) : Q₁ = Q₂ :=
  toSemispectralMeasure_injective (MeasureTheory.SemispectralMeasure.ext_of_diag h)

/-- Two POVMs agreeing on all measurable-set operators are equal. -/
@[ext] theorem ext {Q₁ Q₂ : PosOpValMeasure X H}
    (h : ∀ (B : Set X) (hB : MeasurableSet B), Q₁.op B hB = Q₂.op B hB) : Q₁ = Q₂ :=
  toSemispectralMeasure_injective (MeasureTheory.SemispectralMeasure.ext h)

theorem ext_iff_diag {Q₁ Q₂ : PosOpValMeasure X H} :
    Q₁ = Q₂ ↔ ∀ ξ : H, Q₁.diag ξ = Q₂.diag ξ := ⟨fun h ξ ↦ by rw [h], ext_of_diag⟩

@[simp] theorem map_id (Q : PosOpValMeasure X H) :
    Q.map (id : X → X) measurable_id = Q :=
  toSemispectralMeasure_injective Q.toSemispectralMeasure.map_id

@[simp] theorem map_map (Q : PosOpValMeasure X H) (f : X → Y) (g : Y → Z)
    (hf : Measurable f) (hg : Measurable g) :
    (Q.map f hf).map g hg = Q.map (g ∘ f) (hg.comp hf) :=
  toSemispectralMeasure_injective (Q.toSemispectralMeasure.map_map f g hf hg)

end PosOpValMeasure

/-- Constructs a `TauCeti.ProjValMeasure` from a self-adjoint multiplicative operator-valued map
satisfying normalization on `Set.univ` and weak diagonal countable additivity. -/
@[expose] noncomputable def projValMeasureOfWeakCountablyAdditive
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (proj_univ : proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (proj_inter : ∀ (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂),
      proj B₁ hB₁ * proj B₂ hB₂ = proj (B₁ ∩ B₂) (hB₁.inter hB₂))
    (isSelfAdjoint_proj : ∀ (B : Set X) (hB : MeasurableSet B), IsSelfAdjoint (proj B hB))
    (hasSum_inner_proj : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, proj (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ) :
    TauCeti.ProjValMeasure X H :=
  have hpos : ∀ (B : Set X) (hB : MeasurableSet B), (proj B hB).IsPositive := fun B hB ↦ by
    have hidem : (proj B hB).adjoint ∘L proj B hB = proj B hB := by
      rw [(isSelfAdjoint_proj B hB).adjoint_eq, ← ContinuousLinearMap.mul_def, proj_inter B B hB hB]
      congr 1; exact Set.inter_self B
    exact hidem ▸ ContinuousLinearMap.isPositive_adjoint_comp_self (proj B hB)
  have hempty : proj ∅ MeasurableSet.empty = 0 := by
    apply ContinuousLinearMap.eq_of_diagonal
    intro ξ
    have hsum : HasSum (fun _ : ℕ ↦ ⟪ξ, proj ∅ MeasurableSet.empty ξ⟫_ℂ)
        ⟪ξ, proj ∅ MeasurableSet.empty ξ⟫_ℂ := by
      simpa only [Set.iUnion_empty] using hasSum_inner_proj (fun _ ↦ ∅)
        (fun _ ↦ MeasurableSet.empty) (fun _ _ _ ↦ by simp) ξ
    rw [tendsto_nhds_unique tendsto_const_nhds hsum.summable.tendsto_atTop_zero,
      _root_.zero_apply, inner_zero_right]
  let Q := PosOpValMeasure.ofWeakCountablyAdditive proj hempty proj_univ hpos hasSum_inner_proj
  { proj := proj, diag := Q.diag, diag_finite := Q.diag_finite,
    inner_proj := Q.inner_op, proj_univ := proj_univ, proj_inter := proj_inter }

@[simp] theorem projValMeasureOfWeakCountablyAdditive_proj
    (proj : ∀ B : Set X, MeasurableSet B → (H →L[ℂ] H))
    (proj_univ : proj Set.univ MeasurableSet.univ = ContinuousLinearMap.id ℂ H)
    (proj_inter : ∀ (B₁ B₂ : Set X) (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂),
      proj B₁ hB₁ * proj B₂ hB₂ = proj (B₁ ∩ B₂) (hB₁.inter hB₂))
    (isSelfAdjoint_proj : ∀ (B : Set X) (hB : MeasurableSet B), IsSelfAdjoint (proj B hB))
    (hasSum_inner_proj : ∀ (f : ℕ → Set X) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : H,
        HasSum (fun n ↦ ⟪ξ, proj (f n) (hf n) ξ⟫_ℂ)
          ⟪ξ, proj (⋃ n, f n) (MeasurableSet.iUnion hf) ξ⟫_ℂ)
    (B : Set X) (hB : MeasurableSet B) :
    (projValMeasureOfWeakCountablyAdditive proj proj_univ proj_inter isSelfAdjoint_proj
      hasSum_inner_proj).proj B hB = proj B hB := rfl

end PosOpValMeasureSection

section NonVacuityWitnesses

/-- Concrete witness of a non-projective POVM on `Bool` acting on `EuclideanSpace ℂ (Fin 2)`:
the noisy coin-flip measurement assigning `(3 / 4) • 1` to `true` and `(1 / 4) • 1` to
`false`. -/
theorem exists_nonProjective_posOpValMeasure_witness :
    ∃ Q : PosOpValMeasure Bool (EuclideanSpace ℂ (Fin 2)),
      Q.op {true} (MeasurableSet.singleton true) *
        Q.op {true} (MeasurableSet.singleton true) ≠
        Q.op {true} (MeasurableSet.singleton true) := by
  classical
  let E : Bool → (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun b ↦
    if b then (3 / 4 : ℂ) • 1 else (1 / 4 : ℂ) • 1
  have hE_pos : ∀ b, (E b).IsPositive := fun b ↦ by
    cases b <;> refine ContinuousLinearMap.isPositive_one.smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩)
  let op : ∀ B : Set Bool, MeasurableSet B →
      (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := fun B _ ↦
    (if true ∈ B then E true else 0) + (if false ∈ B then E false else 0)
  have hop_empty : op ∅ MeasurableSet.empty = 0 := by simp [op]
  have hop_univ : op Set.univ MeasurableSet.univ =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    ext x i
    simp only [op, Set.mem_univ, ↓reduceIte, Bool.false_eq_true, E, _root_.add_apply,
      _root_.smul_apply, _root_.one_apply_eq_self, ContinuousLinearMap.id_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have hop_pos : ∀ (B : Set Bool) (hB : MeasurableSet B), (op B hB).IsPositive := fun B _ ↦
    ContinuousLinearMap.IsPositive.add
      (by split_ifs <;> [exact hE_pos true; exact ContinuousLinearMap.isPositive_zero])
      (by split_ifs <;> [exact hE_pos false; exact ContinuousLinearMap.isPositive_zero])
  have hop_sum : ∀ (f : ℕ → Set Bool) (hf : ∀ n, MeasurableSet (f n)),
      Pairwise (Disjoint on f) → ∀ ξ : EuclideanSpace ℂ (Fin 2),
        HasSum (fun n ↦ op (f n) (hf n) ξ) (op (⋃ n, f n) (MeasurableSet.iUnion hf) ξ) := by
    intro f hf hdisj ξ
    have hbranch : ∀ b : Bool, HasSum (fun n ↦ (if b ∈ f n then E b else 0) ξ)
        ((if b ∈ ⋃ n, f n then E b else 0) ξ) := fun b ↦ by
      by_cases hb : b ∈ ⋃ n, f n
      · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hb
        have huniq : ∀ n, (if b ∈ f n then E b else 0) ξ =
            if n = n₀ then E b ξ else 0 := fun n ↦ by
          by_cases hn : n = n₀
          · subst hn; simp [hn₀]
          · have hnot : b ∉ f n := fun hbn ↦ (Set.disjoint_left.mp (hdisj hn) hbn hn₀).elim
            simp [hnot, hn]
        simp only [hb, ↓reduceIte, huniq]; exact hasSum_ite_eq n₀ (E b ξ)
      · have hnone : ∀ n, (if b ∈ f n then E b else 0) ξ = 0 := fun n ↦ by
          simp [show b ∉ f n from fun hbn ↦ hb (Set.mem_iUnion.mpr ⟨n, hbn⟩)]
        simp only [hb, ↓reduceIte, _root_.zero_apply, hnone]; exact hasSum_zero
    rw [show (fun n ↦ op (f n) (hf n) ξ) =
        fun n ↦ (if true ∈ f n then E true else 0) ξ + (if false ∈ f n then E false else 0) ξ
      from funext fun _ ↦ rfl]
    simpa only [op, _root_.add_apply] using (hbranch true).add (hbranch false)
  let Q := PosOpValMeasure.ofStrongCountablyAdditive op hop_empty hop_univ hop_pos hop_sum
  refine ⟨Q, fun hidem ↦ ?_⟩
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : e0 0 = 1 := by simp [e0]
  have heval := congrArg
    (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ T e0) hidem
  rw [show Q.op {true} (MeasurableSet.singleton true) = (3 / 4 : ℂ) • 1 by simp [Q, op, E]]
    at heval
  simp only [_root_.mul_apply_eq_comp, _root_.smul_apply, _root_.one_apply_eq_self, smul_smul]
    at heval
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) heval
  simp only [PiLp.smul_apply, smul_eq_mul, he0, mul_one] at h0
  norm_num at h0

end NonVacuityWitnesses

end OperatorDilation

namespace TauCeti.ProjValMeasure

open MeasureTheory
open scoped InnerProductSpace

variable {X : Type*} [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every projection-valued measure defines a `PosOpValMeasure` with the same operators and
diagonal measures. -/
@[expose] def toPosOpValMeasure (P : ProjValMeasure X H) :
    OperatorDilation.PosOpValMeasure X H where
  op := P.toSemispectralMeasure.op
  diag := P.toSemispectralMeasure.diag
  diag_finite := P.toSemispectralMeasure.diag_finite
  inner_op := P.toSemispectralMeasure.inner_op
  op_univ := P.proj_univ

@[simp] theorem toPosOpValMeasure_op (P : ProjValMeasure X H) (B : Set X) (hB : MeasurableSet B) :
    P.toPosOpValMeasure.op B hB = P.proj B hB := rfl

@[simp] theorem toPosOpValMeasure_diag (P : ProjValMeasure X H) (ξ : H) :
    P.toPosOpValMeasure.diag ξ = P.diag ξ := rfl

/-- Polarized complex measures of `P.toPosOpValMeasure` agree with those of `P`. -/
theorem polarizedComplexMeasure_toPosOpValMeasure (P : ProjValMeasure X H) (ψ ξ : H) :
    P.toPosOpValMeasure.polarizedComplexMeasure ψ ξ = P.polarizedComplexMeasure ψ ξ := by
  ext B hB
  rw [OperatorDilation.PosOpValMeasure.polarizedComplexMeasure_apply _ _ _ _ hB,
    toPosOpValMeasure_op, ProjValMeasure.polarizedComplexMeasure_apply]

end TauCeti.ProjValMeasure
