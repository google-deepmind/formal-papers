module

public import PaperLib.MeasureTheory.OptimalTransport.ArensEells
public import Mathlib.Analysis.Normed.Module.Completion

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Pointed Lipschitz Banach Completeness, Arens–Eells Predual, and Non-Separability

This module develops the Banach-space and duality theory of `OptimalTransport.LipZero` and the
Arens–Eells (Lipschitz-free) Banach space `OptimalTransport.ArensEellsSpace`:

1. **Completeness, linear embedding, and radial truncation on `LipZero`**:
   `OptimalTransport.LipZero.instCompleteSpace`, the isometric linear embedding
   `OptimalTransport.LipZero.linearEmbed : ℝ →ₗᵢ[ℝ] LipZero ℝ 0`, and the continuous radial norm
   truncation `OptimalTransport.LipZero.radialTruncate`.
2. **Arens–Eells Banach space and pointed Dirac molecules**:
   `OptimalTransport.ArensEellsSpace X` as `UniformSpace.Completion (ZeroMassSignedMeasure X)`,
   pointed Dirac molecules `OptimalTransport.ArensEellsSpace.molecule` with isometric separation
   `‖molecule o x - molecule o y‖ = dist x y`, finite molecule spanning in
   `OptimalTransport.ZeroMassSignedMeasure.mem_span_range_ofSub_dirac`, and density
   `OptimalTransport.ArensEellsSpace.dense_span_range_molecule`.
3. **Predual isometry, dual embedding, and evaluation measurability**:
   the canonical isometric isomorphism
   `OptimalTransport.arensEellsDualEquiv M o : StrongDual ℝ (ArensEellsSpace M) ≃ₗᵢ[ℝ] LipZero M o`,
   the canonical isometric dual embedding
   `OptimalTransport.toLipZeroDual M o : ArensEellsSpace M →ₗᵢ[ℝ] StrongDual ℝ (LipZero M o)`,
   and the pointwise-evaluation measurability equivalence
   `OptimalTransport.measurable_comp_toLipZeroDual_iff`.
4. **Non-separability of `LipZero ℝ 0` and bounded Lipschitz functions on `ℝ`**:
   the $1$-Lipschitz separating family `OptimalTransport.lipZeroSepFamily` indexed by `Set ℕ`,
   exact uniform and Lipschitz-norm separation estimates, and non-separability proofs
   `OptimalTransport.not_separableSpace_lipZero_real`,
   `OptimalTransport.not_separableSpace_boundedLipschitzSubmodule_real`, and
   `OptimalTransport.not_isSeparable_boundedLipschitz_real`.

## Main declarations

- `OptimalTransport.LipZero.instMeasurableSpace`, `OptimalTransport.LipZero.instBorelSpace`,
  `OptimalTransport.LipZero.instCompleteSpace`
- `OptimalTransport.LipZero.linearEmbed`, `OptimalTransport.LipZero.linearEmbed_apply`,
  `OptimalTransport.LipZero.norm_linearEmbed`
- `OptimalTransport.LipZero.radialTruncate`, `OptimalTransport.LipZero.radialTruncate_def`,
  `OptimalTransport.LipZero.radialTruncate_apply`, `OptimalTransport.LipZero.radialTruncate_zero`,
  `OptimalTransport.LipZero.norm_radialTruncate_le`,
  `OptimalTransport.LipZero.radialTruncate_eq_self`,
  `OptimalTransport.LipZero.continuous_radialTruncate`
- `OptimalTransport.ArensEellsSpace`
- `OptimalTransport.ArensEellsSpace.molecule`, `OptimalTransport.ArensEellsSpace.molecule_def`,
  `OptimalTransport.ArensEellsSpace.molecule_self`,
  `OptimalTransport.ArensEellsSpace.molecule_sub_molecule`,
  `OptimalTransport.ArensEellsSpace.norm_molecule_sub_molecule`,
  `OptimalTransport.ArensEellsSpace.norm_molecule`,
  `OptimalTransport.ZeroMassSignedMeasure.mem_span_range_ofSub_dirac`,
  `OptimalTransport.ArensEellsSpace.dense_span_range_molecule`
- `OptimalTransport.arensEellsDualEquiv`, `OptimalTransport.arensEellsDualEquiv_apply`,
  `OptimalTransport.arensEellsDualEquiv_symm_apply_molecule`,
  `OptimalTransport.arensEellsDualEquiv_symm_apply_coe`,
  `OptimalTransport.toLipZeroDual`, `OptimalTransport.toLipZeroDual_apply`,
  `OptimalTransport.toLipZeroDual_molecule`, `OptimalTransport.measurable_comp_toLipZeroDual_iff`
- `OptimalTransport.lipZeroSepFamily`, `OptimalTransport.lipZeroSepFamily_apply`,
  `OptimalTransport.lipZeroSepFamily_nonneg`, `OptimalTransport.lipZeroSepFamily_le`,
  `OptimalTransport.norm_lipZeroSepFamily`,
  `OptimalTransport.exists_nat_ne_zero_abs_lipZeroSepFamily_sub_eq`,
  `OptimalTransport.norm_lipZeroSepFamily_sub`,
  `OptimalTransport.not_separableSpace_lipZero_real`,
  `OptimalTransport.boundedLipschitzSubmodule`,
  `OptimalTransport.mem_boundedLipschitzSubmodule_iff`,
  `OptimalTransport.coe_boundedLipschitzSubmodule`,
  `OptimalTransport.not_separableSpace_boundedLipschitzSubmodule_real`,
  `OptimalTransport.not_isSeparable_boundedLipschitz_real`

## References

* Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez, *Lattice Lipschitz
  superposition operators on Banach function spaces*, arXiv:2406.03895 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace OptimalTransport

/-! ### 1. Completeness, linear embedding, and radial truncation on `LipZero` -/

namespace LipZero

section Complete
variable {M : Type*} [MetricSpace M] {o : M}

/-- Canonical Borel measurable space on `LipZero M o`. -/
instance instMeasurableSpace : MeasurableSpace (LipZero M o) := borel (LipZero M o)

/-- `LipZero M o` carries its Borel σ-algebra. -/
instance instBorelSpace : BorelSpace (LipZero M o) := ⟨rfl⟩

/-- Pointwise limit construction proving that `LipZero M o` is a complete Banach space. -/
instance instCompleteSpace : CompleteSpace (LipZero M o) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpoint : ∀ x : M, ∃ y : ℝ, Tendsto (fun n ↦ u n x) atTop (nhds y) := by
    intro x
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε ↦ ?_)
    have hpos : 0 < dist x o + 1 := add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / (dist x o + 1)) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : dist (u m) (u n) < ε / (dist x o + 1) := hN m hm n hn
    rw [dist_eq_norm, norm_def] at hdiff
    calc
      dist (u m x) (u n x) = |(u m - u n) x| := by rw [Real.dist_eq, sub_apply]
      _ ≤ (u m - u n).lipschitzConst * dist x o := abs_apply_le_lipschitzConst_mul_dist _ x
      _ ≤ (u m - u n).lipschitzConst * (dist x o + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (lipschitzConst_nonneg _)
      _ < (ε / (dist x o + 1)) * (dist x o + 1) := mul_lt_mul_of_pos_right hdiff hpos
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  choose fFun hf_lim using hpoint
  obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hu 1 zero_lt_one
  have hne_range : (Finset.range (N₁ + 1)).Nonempty :=
    ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N₁)⟩
  let C : ℝ := ((Finset.range (N₁ + 1)).sup' hne_range fun k ↦ ‖u k‖) + (‖u N₁‖ + 1)
  have hC0 : 0 ≤ C := add_nonneg
    ((Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.2 (Nat.zero_lt_succ N₁))).trans'
      (norm_nonneg _))
    (add_nonneg (norm_nonneg _) zero_le_one)
  have hbound : ∀ n : ℕ, ‖u n‖ ≤ C := fun n ↦ by
    rcases le_or_gt n N₁ with hn | hn
    · exact (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))).trans
        (le_add_of_nonneg_right (add_nonneg (norm_nonneg _) zero_le_one))
    · have hd : dist (u n) (u N₁) < 1 := hN₁ n hn.le N₁ le_rfl
      have hnorm : ‖u n‖ ≤ ‖u N₁‖ + 1 := by
        have hle : ‖(u n - u N₁) + u N₁‖ ≤ ‖u n - u N₁‖ + ‖u N₁‖ := norm_add_le _ _
        rw [sub_add_cancel, ← dist_eq_norm] at hle
        linarith
      exact hnorm.trans (le_add_of_nonneg_left ((norm_nonneg (u 0)).trans
        (Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_range.2 (Nat.zero_lt_succ N₁)))))
  have hf_lip : LipschitzWith ⟨C, hC0⟩ fFun := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    refine le_of_tendsto ((hf_lim x).sub (hf_lim y)).abs (Eventually.of_forall fun n ↦ ?_)
    calc
      |u n x - u n y| ≤ (u n).lipschitzConst * dist x y :=
        abs_sub_le_lipschitzConst_mul_dist (u n) x y
      _ = ‖u n‖ * dist x y := by rw [norm_def]
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (hbound n) dist_nonneg
  have hf_zero : fFun o = 0 :=
    tendsto_nhds_unique (hf_lim o) (by simp [apply_basepoint])
  let f : LipZero M o := ⟨fFun, ⟨⟨C, hC0⟩, hf_lip⟩, hf_zero⟩
  have hf_apply : ∀ z : M, f z = fFun z := fun _ ↦ rfl
  refine ⟨f, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, norm_def]
  have hle : (u m - f).lipschitzConst ≤ ε / 2 := by
    refine ((u m - f).lipschitzConst_le_iff (half_pos hε).le).2 fun x y ↦ ?_
    have h1 : Tendsto (fun n ↦ (u m - u n) x) atTop (nhds ((u m - f) x)) := by
      simpa [sub_apply, hf_apply] using tendsto_const_nhds.sub (hf_lim x)
    have h2 : Tendsto (fun n ↦ (u m - u n) y) atTop (nhds ((u m - f) y)) := by
      simpa [sub_apply, hf_apply] using tendsto_const_nhds.sub (hf_lim y)
    refine le_of_tendsto (h1.sub h2).abs (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
    calc
      |(u m - u n) x - (u m - u n) y| ≤ (u m - u n).lipschitzConst * dist x y :=
        abs_sub_le_lipschitzConst_mul_dist _ x y
      _ = dist (u m) (u n) * dist x y := by rw [← norm_def, ← dist_eq_norm]
      _ ≤ (ε / 2) * dist x y := mul_le_mul_of_nonneg_right (hN m hm n hn).le dist_nonneg
  linarith

end Complete

section LinearEmbed

private def linearEmbedFun (r : ℝ) : LipZero ℝ 0 where
  toFun x := r * x
  lipschitz := ⟨⟨|r|, abs_nonneg r⟩, LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [Real.dist_eq, ← mul_sub, abs_mul]; exact le_rfl⟩
  map_zero_pt := by simp

/-- The canonical isometric linear embedding `r ↦ (x ↦ r * x)` from `ℝ` into `LipZero ℝ 0`. -/
def linearEmbed : ℝ →ₗᵢ[ℝ] LipZero ℝ 0 where
  toFun := linearEmbedFun
  map_add' r s := DFunLike.ext _ _ fun x ↦ by
    change linearEmbedFun (r + s) x = (linearEmbedFun r + linearEmbedFun s) x
    rw [LipZero.add_apply]
    exact add_mul r s x
  map_smul' c r := DFunLike.ext _ _ fun x ↦ by
    change linearEmbedFun (c * r) x = (c • linearEmbedFun r) x
    rw [LipZero.smul_apply]
    exact mul_assoc c r x
  norm_map' r := by
    rw [Real.norm_eq_abs, norm_def]
    refine le_antisymm (((linearEmbedFun r).lipschitzConst_le_iff (abs_nonneg r)).2 fun x y ↦ ?_)
      ?_
    · change |r * x - r * y| ≤ |r| * dist x y
      rw [← mul_sub, abs_mul, Real.dist_eq]
    · simpa [linearEmbedFun] using abs_apply_le_lipschitzConst_mul_dist (linearEmbedFun r) 1

@[simp, grind =]
theorem linearEmbed_apply (r x : ℝ) : linearEmbed r x = r * x := by rfl

/-- The norm of `linearEmbed r` in `LipZero ℝ 0` equals `|r|`. -/
theorem norm_linearEmbed (r : ℝ) : ‖linearEmbed r‖ = |r| := by
  simp [Real.norm_eq_abs]

end LinearEmbed

section RadialTruncate
variable {M : Type*} [MetricSpace M] {o : M}

/-- Continuous radial truncation onto the closed ball of radius `max R 0` in `LipZero M o`. -/
def radialTruncate (R : ℝ) (φ : LipZero M o) : LipZero M o :=
  (if ‖φ‖ ≤ R then (1 : ℝ) else max R 0 / ‖φ‖) • φ

theorem radialTruncate_def (R : ℝ) (φ : LipZero M o) :
    radialTruncate R φ = (if ‖φ‖ ≤ R then (1 : ℝ) else max R 0 / ‖φ‖) • φ := by rfl

@[simp, grind =]
theorem radialTruncate_apply (R : ℝ) (φ : LipZero M o) (x : M) :
    radialTruncate R φ x = (if ‖φ‖ ≤ R then (1 : ℝ) else max R 0 / ‖φ‖) * φ x := by
  rw [radialTruncate_def, smul_apply]

@[simp]
theorem radialTruncate_zero (R : ℝ) : radialTruncate R (0 : LipZero M o) = 0 := by
  rw [radialTruncate_def, smul_zero]

/-- For `0 ≤ R`, `radialTruncate R φ` has norm at most `R`. -/
theorem norm_radialTruncate_le {R : ℝ} (hR : 0 ≤ R) (φ : LipZero M o) :
    ‖radialTruncate R φ‖ ≤ R := by
  rw [radialTruncate_def]
  split_ifs with h
  · simpa using h
  · have hφ : 0 < ‖φ‖ := lt_of_le_of_lt hR (lt_of_not_ge h)
    rw [norm_smul, Real.norm_eq_abs, max_eq_left hR, abs_div, abs_of_nonneg hR, abs_of_pos hφ,
      div_mul_cancel₀ _ hφ.ne']

/-- When `‖φ‖ ≤ R`, radial truncation leaves `φ` unchanged. -/
theorem radialTruncate_eq_self {R : ℝ} {φ : LipZero M o} (h : ‖φ‖ ≤ R) :
    radialTruncate R φ = φ := by
  simp [radialTruncate_def, h]

/-- For every `R : ℝ`, `radialTruncate R` is continuous on `LipZero M o`. -/
theorem continuous_radialTruncate (R : ℝ) :
    Continuous (radialTruncate R : LipZero M o → LipZero M o) := by
  rcases le_or_gt R 0 with hR0 | hRpos
  · have hzero : (radialTruncate R : LipZero M o → LipZero M o) = fun _ ↦ 0 := by
      funext φ
      rw [radialTruncate_def]
      split_ifs with hφ
      · rw [one_smul, norm_eq_zero.1 (le_antisymm (hφ.trans hR0) (norm_nonneg φ))]
      · rw [max_eq_right hR0, zero_div, zero_smul]
    rw [hzero]
    exact continuous_const
  · have heq : (radialTruncate R : LipZero M o → LipZero M o) =
        fun φ ↦ (R / max R ‖φ‖) • φ := by
      funext φ
      rw [radialTruncate_def]
      split_ifs with hφ
      · rw [max_eq_left hφ, div_self hRpos.ne']
      · rw [max_eq_left hRpos.le, max_eq_right (lt_of_not_ge hφ).le]
    rw [heq]
    have hdenom : ∀ φ : LipZero M o, max R ‖φ‖ ≠ 0 := fun φ ↦
      (lt_of_lt_of_le hRpos (le_max_left R ‖φ‖)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hdenom).smul continuous_id

end RadialTruncate

end LipZero

/-! ### 2. Arens–Eells Banach space and pointed Dirac molecules -/

/-- The Arens–Eells (Lipschitz-free) Banach space on a metric space `X`, defined as the metric
completion of `ZeroMassSignedMeasure X`. -/
abbrev ArensEellsSpace (X : Type*) [MetricSpace X] : Type _ :=
  UniformSpace.Completion (ZeroMassSignedMeasure X)

namespace ZeroMassSignedMeasure

/-- Every finitely supported zero-mass signed measure on `X` belongs to the `ℝ`-linear span of the
pointed Dirac differences `{δ_x - δ_o | x : X}`. -/
theorem mem_span_range_ofSub_dirac {X : Type*} (o : X) (ν : ZeroMassSignedMeasure X) :
    ν ∈ Submodule.span ℝ
      (Set.range fun x : X ↦ ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o)) := by
  have hdecomp :
      ν = ∑ x ∈ ν.toFun.support,
        ν.toFun x • ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o) := by
    let toFinsupp : ZeroMassSignedMeasure X →ₗ[ℝ] (X →₀ ℝ) :=
      { toFun := ZeroMassSignedMeasure.toFun
        map_add' := add_toFun
        map_smul' := smul_toFun }
    apply ZeroMassSignedMeasure.ext
    change toFinsupp ν = toFinsupp (∑ x ∈ ν.toFun.support,
      ν.toFun x • ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o))
    rw [map_sum]
    simp only [toFinsupp, LinearMap.coe_mk, AddHom.coe_mk, smul_toFun, ofSub_toFun,
      FiniteProbMeasure.dirac_toFun, smul_sub, Finset.sum_sub_distrib]
    have h1 :
        ∑ x ∈ ν.toFun.support, ν.toFun x • Finsupp.single x (1 : ℝ) = ν.toFun := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.sum_single ν.toFun
    have h2 :
        ∑ x ∈ ν.toFun.support, ν.toFun x • Finsupp.single o (1 : ℝ) = 0 := by
      rw [← Finset.sum_smul]
      rw [show ∑ x ∈ ν.toFun.support, ν.toFun x = 0 from ν.sum_eq_zero, zero_smul]
    rw [h1, h2, sub_zero]
  rw [hdecomp]
  exact Submodule.sum_mem _ fun x _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end ZeroMassSignedMeasure

namespace ArensEellsSpace
section Molecules
variable {X : Type*} [MetricSpace X]

/-- The pointed Dirac molecule `δ_x - δ_o` in `ArensEellsSpace X`. -/
def molecule (o x : X) : ArensEellsSpace X :=
  (ZeroMassSignedMeasure.ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o) :
    ArensEellsSpace X)

theorem molecule_def (o x : X) :
    molecule o x =
      (ZeroMassSignedMeasure.ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o) :
        ArensEellsSpace X) := by rfl

@[simp, grind =]
theorem molecule_self (o : X) : molecule o o = 0 := by
  rw [molecule_def, ZeroMassSignedMeasure.ofSub_self, UniformSpace.Completion.coe_zero]

/-- Subtracting two `o`-based Dirac molecules cancels the basepoint `o`. -/
theorem molecule_sub_molecule (o x y : X) : molecule o x - molecule o y = molecule y x := by
  rw [molecule_def, molecule_def, molecule_def, sub_eq_add_neg,
    ← UniformSpace.Completion.coe_neg, ZeroMassSignedMeasure.ofSub_neg,
    ← UniformSpace.Completion.coe_add, ZeroMassSignedMeasure.ofSub_add_ofSub]

@[simp]
theorem norm_molecule (o x : X) : ‖molecule o x‖ = dist x o := by
  rw [molecule_def, UniformSpace.Completion.norm_coe, ← FiniteProbMeasure.dist_eq_krNorm_sub,
    FiniteProbMeasure.dist_dirac_dirac]

@[simp]
theorem norm_molecule_sub_molecule (o x y : X) :
    ‖molecule o x - molecule o y‖ = dist x y := by
  rw [molecule_sub_molecule, norm_molecule]

/-- The linear span of the pointed Dirac molecules `{molecule o x | x : X}` is dense in
`ArensEellsSpace X`. -/
theorem dense_span_range_molecule (o : X) :
    Dense (Submodule.span ℝ (Set.range (molecule o)) : Set (ArensEellsSpace X)) := by
  refine UniformSpace.Completion.denseRange_coe.mono ?_
  rintro _ ⟨ν, rfl⟩
  let e : ZeroMassSignedMeasure X →ₗ[ℝ] ArensEellsSpace X :=
    (UniformSpace.Completion.toComplₗᵢ :
      ZeroMassSignedMeasure X →ₗᵢ[ℝ] ArensEellsSpace X).toLinearMap
  have hmap :
      (Submodule.span ℝ (Set.range fun x : X ↦
        ZeroMassSignedMeasure.ofSub (FiniteProbMeasure.dirac x) (FiniteProbMeasure.dirac o))).map e
        = Submodule.span ℝ (Set.range (molecule o)) := by
    rw [LinearMap.map_span]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx⟩⟩
  change e ν ∈ _
  rw [SetLike.mem_coe, ← hmap]
  exact Submodule.mem_map_of_mem (ZeroMassSignedMeasure.mem_span_range_ofSub_dirac o ν)

end Molecules
end ArensEellsSpace

/-! ### 3. Predual isometry, dual embedding, and evaluation measurability -/

section Predual

private theorem abs_integral_le_norm_mul_norm {M : Type*} [MetricSpace M] {o : M}
    (f : LipZero M o) (ν : ZeroMassSignedMeasure M) : |ν.integral f| ≤ ‖f‖ * ‖ν‖ := by
  by_cases hf0 : ‖f‖ = 0
  · have hfzero : f = 0 := norm_eq_zero.1 hf0
    have hint0 : ν.integral f = 0 := by
      rw [ZeroMassSignedMeasure.integral_def, Finsupp.sum]
      exact Finset.sum_eq_zero fun x _ ↦ by rw [hfzero, LipZero.zero_apply, mul_zero]
    rw [hint0, abs_zero, hf0, zero_mul]
  · have hfpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
    let g : LipZero M o := (‖f‖⁻¹) • f
    have hg1 : ‖g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hfpos, inv_mul_cancel₀ hf0]
    have hkr := ZeroMassSignedMeasure.abs_integral_le_krNorm ν
      ((LipZero.norm_le_one_iff_lipschitzWith g).1 hg1)
    rw [← ZeroMassSignedMeasure.norm_def] at hkr
    have hg_int : ν.integral g = ‖f‖⁻¹ * ν.integral f := by
      simp only [ZeroMassSignedMeasure.integral_def, Finsupp.sum, g, LipZero.smul_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hg_int, abs_mul, abs_inv, abs_of_pos hfpos, inv_mul_le_iff₀ hfpos] at hkr
    exact hkr

private def integralZeroMassCLM {M : Type*} [MetricSpace M] {o : M} (f : LipZero M o) :
    StrongDual ℝ (ZeroMassSignedMeasure M) :=
  LinearMap.mkContinuous
    { toFun := fun ν ↦ ν.integral f
      map_add' := fun μ ν ↦ ZeroMassSignedMeasure.integral_add μ ν f
      map_smul' := fun c ν ↦ by simp [ZeroMassSignedMeasure.integral_smul] }
    ‖f‖ (fun ν ↦ by simpa [Real.norm_eq_abs] using abs_integral_le_norm_mul_norm f ν)

private def arensEellsToLipZero (M : Type*) [MetricSpace M] (o : M)
    (ℓ : StrongDual ℝ (ArensEellsSpace M)) : LipZero M o where
  toFun x := ℓ (ArensEellsSpace.molecule o x)
  lipschitz := ⟨‖ℓ‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, ← map_sub, ← Real.norm_eq_abs, coe_nnNorm]
    exact (ℓ.le_opNorm _).trans_eq (by rw [ArensEellsSpace.norm_molecule_sub_molecule])⟩
  map_zero_pt := by simp

private def lipZeroToArensEellsDual (M : Type*) [MetricSpace M] (o : M) (f : LipZero M o) :
    StrongDual ℝ (ArensEellsSpace M) :=
  (integralZeroMassCLM f).fromCompletion

private theorem lipZeroToArensEellsDual_left_inv {M : Type*} [MetricSpace M] (o : M)
    (ℓ : StrongDual ℝ (ArensEellsSpace M)) :
    lipZeroToArensEellsDual M o (arensEellsToLipZero M o ℓ) = ℓ := by
  refine ContinuousLinearMap.fromCompletion_unique _ ℓ fun ν ↦ ?_
  change ν.integral (arensEellsToLipZero M o ℓ) = ℓ (ν : ArensEellsSpace M)
  refine Submodule.span_induction (p := fun (η : ZeroMassSignedMeasure M) _ ↦
      η.integral (arensEellsToLipZero M o ℓ) = ℓ (η : ArensEellsSpace M))
    ?_ (by simp)
    (fun μ η _ _ hμ hη ↦ by
      rw [ZeroMassSignedMeasure.integral_add, UniformSpace.Completion.coe_add, map_add, hμ, hη])
    (fun c η _ hη ↦ by
      rw [ZeroMassSignedMeasure.integral_smul, UniformSpace.Completion.coe_smul, map_smul,
        smul_eq_mul, hη])
    (ZeroMassSignedMeasure.mem_span_range_ofSub_dirac o ν)
  rintro _ ⟨x, rfl⟩
  rw [ZeroMassSignedMeasure.integral_ofSub, FiniteProbMeasure.integral_dirac,
    FiniteProbMeasure.integral_dirac]
  have h0 : arensEellsToLipZero M o ℓ o = 0 := (arensEellsToLipZero M o ℓ).apply_basepoint
  rw [h0, sub_zero]
  rfl

/-- Canonical isometric isomorphism between the continuous dual of `ArensEellsSpace M` and the
pointed Lipschitz space `LipZero M o`. -/
def arensEellsDualEquiv (M : Type*) [MetricSpace M] (o : M) :
    StrongDual ℝ (ArensEellsSpace M) ≃ₗᵢ[ℝ] LipZero M o where
  toFun := arensEellsToLipZero M o
  invFun := lipZeroToArensEellsDual M o
  map_add' ℓ₁ ℓ₂ := DFunLike.ext _ _ fun x ↦ by
    change (ℓ₁ + ℓ₂) (ArensEellsSpace.molecule o x) =
      (arensEellsToLipZero M o ℓ₁ + arensEellsToLipZero M o ℓ₂) x
    rw [LipZero.add_apply, add_apply]
    rfl
  map_smul' c ℓ := DFunLike.ext _ _ fun x ↦ by
    change (c • ℓ) (ArensEellsSpace.molecule o x) = (c • arensEellsToLipZero M o ℓ) x
    rw [LipZero.smul_apply, smul_apply, smul_eq_mul]
    rfl
  left_inv := lipZeroToArensEellsDual_left_inv o
  right_inv f := DFunLike.ext _ _ fun x ↦ by
    change (integralZeroMassCLM f).fromCompletion (ArensEellsSpace.molecule o x) = f x
    rw [ArensEellsSpace.molecule_def, ContinuousLinearMap.fromCompletion_apply_coe]
    simp [integralZeroMassCLM, ZeroMassSignedMeasure.integral_ofSub]
  norm_map' ℓ := by
    have hle : ‖arensEellsToLipZero M o ℓ‖ ≤ ‖ℓ‖ := by
      rw [LipZero.norm_def, LipZero.lipschitzConst_le_iff _ (norm_nonneg ℓ)]
      intro x y
      change |ℓ (ArensEellsSpace.molecule o x) - ℓ (ArensEellsSpace.molecule o y)| ≤
        ‖ℓ‖ * dist x y
      rw [← map_sub, ← ArensEellsSpace.norm_molecule_sub_molecule o x y, ← Real.norm_eq_abs]
      exact ℓ.le_opNorm _
    have hge : ‖ℓ‖ ≤ ‖arensEellsToLipZero M o ℓ‖ := by
      set f := arensEellsToLipZero M o ℓ
      calc
        ‖ℓ‖ = ‖lipZeroToArensEellsDual M o f‖ := by rw [lipZeroToArensEellsDual_left_inv o ℓ]
        _ ≤ ‖f‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun p ↦ ?_
          refine UniformSpace.Completion.induction_on p
            (isClosed_le (by fun_prop) (continuous_const.mul continuous_norm)) fun ν ↦ ?_
          rw [UniformSpace.Completion.norm_coe]
          change ‖(integralZeroMassCLM f).fromCompletion (ν : ArensEellsSpace M)‖ ≤ ‖f‖ * ‖ν‖
          rw [ContinuousLinearMap.fromCompletion_apply_coe, Real.norm_eq_abs]
          exact abs_integral_le_norm_mul_norm f ν
    exact le_antisymm hle hge

@[simp, grind =]
theorem arensEellsDualEquiv_apply (M : Type*) [MetricSpace M] (o : M)
    (ℓ : StrongDual ℝ (ArensEellsSpace M)) (x : M) :
    arensEellsDualEquiv M o ℓ x = ℓ (ArensEellsSpace.molecule o x) := by rfl

@[simp, grind =]
theorem arensEellsDualEquiv_symm_apply_molecule (M : Type*) [MetricSpace M] (o : M)
    (f : LipZero M o) (x : M) :
    (arensEellsDualEquiv M o).symm f (ArensEellsSpace.molecule o x) = f x := by
  rw [← arensEellsDualEquiv_apply, (arensEellsDualEquiv M o).apply_symm_apply]

/-- Evaluation of `(arensEellsDualEquiv M o).symm f` on an embedded zero-mass signed measure `ν`
equals `ν.integral f`. -/
theorem arensEellsDualEquiv_symm_apply_coe (M : Type*) [MetricSpace M] (o : M)
    (f : LipZero M o) (ν : ZeroMassSignedMeasure M) :
    (arensEellsDualEquiv M o).symm f (ν : ArensEellsSpace M) = ν.integral f := by
  change (integralZeroMassCLM f).fromCompletion (ν : ArensEellsSpace M) = ν.integral f
  rw [ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private def toLipZeroDualCLM (M : Type*) [MetricSpace M] (o : M) (p : ArensEellsSpace M) :
    StrongDual ℝ (LipZero M o) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (arensEellsDualEquiv M o).symm f p
      map_add' := fun f g ↦ by rw [map_add, add_apply]
      map_smul' := fun c f ↦ by simp [map_smul, smul_apply] }
    ‖p‖ (fun f ↦ by
      calc
        ‖(arensEellsDualEquiv M o).symm f p‖
            ≤ ‖(arensEellsDualEquiv M o).symm f‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ p
        _ = ‖p‖ * ‖f‖ := by rw [(arensEellsDualEquiv M o).symm.norm_map, mul_comm])

/-- The canonical isometric linear embedding of `ArensEellsSpace M` into the continuous dual of
`LipZero M o`, given by `p ↦ (f ↦ (arensEellsDualEquiv M o).symm f p)`. -/
def toLipZeroDual (M : Type*) [MetricSpace M] (o : M) :
    ArensEellsSpace M →ₗᵢ[ℝ] StrongDual ℝ (LipZero M o) where
  toLinearMap :=
    { toFun := toLipZeroDualCLM M o
      map_add' := fun p q ↦ by ext f; simp [toLipZeroDualCLM]
      map_smul' := fun c p ↦ by ext f; simp [toLipZeroDualCLM] }
  norm_map' p := by
    refine le_antisymm ((toLipZeroDualCLM M o p).opNorm_le_bound (norm_nonneg p) fun f ↦ ?_) ?_
    · change ‖(arensEellsDualEquiv M o).symm f p‖ ≤ ‖p‖ * ‖f‖
      calc
        ‖(arensEellsDualEquiv M o).symm f p‖
            ≤ ‖(arensEellsDualEquiv M o).symm f‖ * ‖p‖ := ContinuousLinearMap.le_opNorm _ p
        _ = ‖p‖ * ‖f‖ := by rw [(arensEellsDualEquiv M o).symm.norm_map, mul_comm]
    · obtain ⟨ℓ, hℓ1, hℓp⟩ := exists_dual_vector'' ℝ p
      have hval : ‖p‖ = ‖toLipZeroDualCLM M o p (arensEellsDualEquiv M o ℓ)‖ := by
        change ‖p‖ = ‖(arensEellsDualEquiv M o).symm (arensEellsDualEquiv M o ℓ) p‖
        simp [(arensEellsDualEquiv M o).symm_apply_apply, hℓp]
      calc
        ‖p‖ = ‖toLipZeroDualCLM M o p (arensEellsDualEquiv M o ℓ)‖ := hval
        _ ≤ ‖toLipZeroDualCLM M o p‖ * ‖arensEellsDualEquiv M o ℓ‖ :=
          (toLipZeroDualCLM M o p).le_opNorm _
        _ = ‖toLipZeroDualCLM M o p‖ * ‖ℓ‖ := by rw [(arensEellsDualEquiv M o).norm_map]
        _ ≤ ‖toLipZeroDualCLM M o p‖ * 1 := mul_le_mul_of_nonneg_left hℓ1 (norm_nonneg _)
        _ = ‖toLipZeroDualCLM M o p‖ := mul_one _

@[simp, grind =]
theorem toLipZeroDual_apply (M : Type*) [MetricSpace M] (o : M)
    (p : ArensEellsSpace M) (f : LipZero M o) :
    toLipZeroDual M o p f = (arensEellsDualEquiv M o).symm f p := by rfl

/-- Evaluating the canonical isometric predual embedding at a molecule `molecule o x` recovers
pointwise evaluation at `x`. -/
@[grind =]
theorem toLipZeroDual_molecule (M : Type*) [MetricSpace M] (o x : M) (f : LipZero M o) :
    toLipZeroDual M o (ArensEellsSpace.molecule o x) f = f x := by
  rw [toLipZeroDual_apply, arensEellsDualEquiv_symm_apply_molecule]

/-- A map `Φ : Ω → LipZero M o` is measurable against every `p ∈ ArensEellsSpace M` (via
`toLipZeroDual M o`) if and only if each pointwise evaluation `w ↦ Φ w x` is measurable. -/
theorem measurable_comp_toLipZeroDual_iff {Ω : Type*} [MeasurableSpace Ω]
    {M : Type*} [MetricSpace M] (o : M) (Φ : Ω → LipZero M o) :
    (∀ p : ArensEellsSpace M, Measurable fun w ↦ toLipZeroDual M o p (Φ w)) ↔
      ∀ x : M, Measurable fun w ↦ Φ w x := by
  refine ⟨fun h x ↦ ?_, fun h p ↦ ?_⟩
  · simpa [toLipZeroDual_molecule] using h (ArensEellsSpace.molecule o x)
  · have hspan : ∀ q ∈ Submodule.span ℝ (Set.range (ArensEellsSpace.molecule o)),
        Measurable fun w ↦ toLipZeroDual M o q (Φ w) := by
      intro q hq
      refine Submodule.span_induction (p := fun r _ ↦
          Measurable fun w ↦ toLipZeroDual M o r (Φ w)) ?_ (by simp)
        (fun r s _ _ hr hs ↦ by simp only [map_add, add_apply]; exact hr.add hs)
        (fun c r _ hr ↦ by simp only [map_smul, smul_apply, smul_eq_mul]; exact hr.const_mul c)
        hq
      rintro _ ⟨x, rfl⟩
      simpa [toLipZeroDual_molecule] using h x
    have hp : p ∈ closure (Submodule.span ℝ (Set.range (ArensEellsSpace.molecule o)) :
        Set (ArensEellsSpace M)) := by
      rw [(ArensEellsSpace.dense_span_range_molecule o).closure_eq]
      exact mem_univ p
    have hseq : ∀ n : ℕ, ∃ q ∈ Submodule.span ℝ (Set.range (ArensEellsSpace.molecule o)),
        dist q p < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨q, hq_mem, hq_dist⟩ :=
        Metric.mem_closure_iff.1 hp (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨q, hq_mem, by simpa [dist_comm] using hq_dist⟩
    choose q hq_mem hq_dist using hseq
    have hq_tendsto : Tendsto q atTop (nhds p) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hq_dist n).trans_le ?_⟩
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans hN.le
      exact_mod_cast Nat.succ_le_succ hn
    refine measurable_of_tendsto_metrizable (f := fun n w ↦ toLipZeroDual M o (q n) (Φ w))
      (fun n ↦ hspan (q n) (hq_mem n)) (tendsto_pi_nhds.2 fun w ↦ ?_)
    have hcont : Continuous fun r : ArensEellsSpace M ↦ toLipZeroDual M o r (Φ w) :=
      (ContinuousLinearMap.apply ℝ ℝ (Φ w)).continuous.comp (toLipZeroDual M o).continuous
    exact (hcont.tendsto p).comp hq_tendsto

end Predual

/-! ### 4. Non-separability of `LipZero ℝ 0` and bounded Lipschitz functions on `ℝ` -/

section NonSeparable

private abbrev sepSupportSet (S : Set ℕ) : Set ℝ :=
  insert (0 : ℝ) ((Nat.cast : ℕ → ℝ) '' (S \ {0}))

private theorem sepSupportSet_nonempty (S : Set ℕ) : (sepSupportSet S).Nonempty :=
  Set.insert_nonempty 0 _

private theorem mem_sepSupportSet_iff (S : Set ℕ) {a : ℝ} :
    a ∈ sepSupportSet S ↔ ∃ n : ℕ, (n = 0 ∨ n ∈ S \ {0}) ∧ (n : ℝ) = a := by
  simp only [sepSupportSet, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨n, hn, rfl⟩)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨n, Or.inr hn, rfl⟩
  · rintro ⟨n, rfl | hn, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨n, hn, rfl⟩

/-- The `1`-Lipschitz separating family `r ↦ min c (dist r ({0} ∪ (S \ {0})))` in `LipZero ℝ 0`,
indexed by subsets `S : Set ℕ`. -/
def lipZeroSepFamily (c : ℝ) (hc0 : 0 ≤ c) (S : Set ℕ) : LipZero ℝ 0 where
  toFun r := min c (Metric.infDist r (sepSupportSet S))
  lipschitz := ⟨1, (Metric.lipschitz_infDist_pt _).const_min c⟩
  map_zero_pt := by
    rw [Metric.infDist_zero_of_mem (Set.mem_insert 0 _), min_eq_right hc0]

@[simp, grind =]
theorem lipZeroSepFamily_apply (c : ℝ) (hc0 : 0 ≤ c) (S : Set ℕ) (r : ℝ) :
    lipZeroSepFamily c hc0 S r =
      min c (Metric.infDist r (insert (0 : ℝ) ((Nat.cast : ℕ → ℝ) '' (S \ {0})))) := by rfl

theorem lipZeroSepFamily_nonneg (c : ℝ) (hc0 : 0 ≤ c) (S : Set ℕ) (r : ℝ) :
    0 ≤ lipZeroSepFamily c hc0 S r :=
  le_min hc0 Metric.infDist_nonneg

theorem lipZeroSepFamily_le (c : ℝ) (hc0 : 0 ≤ c) (S : Set ℕ) (r : ℝ) :
    lipZeroSepFamily c hc0 S r ≤ c :=
  min_le_left _ _

private theorem lipZeroSepFamily_lipschitzWith (c : ℝ) (hc0 : 0 ≤ c) (S : Set ℕ) :
    LipschitzWith 1 (lipZeroSepFamily c hc0 S) :=
  (Metric.lipschitz_infDist_pt _).const_min c

private theorem dist_nat_ge_one {m n : ℕ} (hne : m ≠ n) : (1 : ℝ) ≤ dist (m : ℝ) (n : ℝ) := by
  rw [Real.dist_eq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

/-- Every member of `lipZeroSepFamily` with `0 < c ≤ 1 / 2` has Lipschitz norm `1`. -/
theorem norm_lipZeroSepFamily {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1 / 2) (S : Set ℕ) :
    ‖lipZeroSepFamily c hc0.le S‖ = 1 := by
  refine le_antisymm ((LipZero.norm_le_one_iff_lipschitzWith _).2
    (lipZeroSepFamily_lipschitzWith c hc0.le S)) ?_
  have hc_inf : c ≤ Metric.infDist c (sepSupportSet S) := by
    refine (Metric.le_infDist (sepSupportSet_nonempty S)).2 fun a ha ↦ ?_
    obtain ⟨n, -, rfl⟩ := (mem_sepSupportSet_iff S).1 ha
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [abs_of_pos hc0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
  have hval : lipZeroSepFamily c hc0.le S c = c := by
    rw [lipZeroSepFamily_apply]
    exact min_eq_left hc_inf
  have hbound := LipZero.abs_apply_le_lipschitzConst_mul_dist (lipZeroSepFamily c hc0.le S) c
  rw [hval, abs_of_pos hc0, Real.dist_eq, sub_zero, abs_of_pos hc0,
    ← LipZero.norm_def] at hbound
  exact (le_mul_iff_one_le_left hc0).1 hbound

private theorem lipZeroSepFamily_eq_of_near_mem {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    {S : Set ℕ} {r : ℝ} {k : ℕ} (hk : k ∈ S \ {0} ∨ k = 0) (hr : dist r k < c) :
    lipZeroSepFamily c hc0 S r = dist r k := by
  have hk_mem : (k : ℝ) ∈ sepSupportSet S :=
    hk.elim (fun h ↦ Set.mem_insert_of_mem 0 ⟨k, h, rfl⟩) (by rintro rfl; simp)
  have hinf : Metric.infDist r (sepSupportSet S) = dist r k := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hk_mem)
      ((Metric.le_infDist (sepSupportSet_nonempty S)).2 fun a ha ↦ ?_)
    obtain ⟨m, -, rfl⟩ := (mem_sepSupportSet_iff S).1 ha
    rcases eq_or_ne m k with rfl | hne
    · exact le_rfl
    · have h1 := dist_nat_ge_one hne
      have htri : dist (m : ℝ) k ≤ dist (m : ℝ) r + dist r k := dist_triangle _ _ _
      rw [dist_comm (m : ℝ) r] at htri
      linarith
  rw [lipZeroSepFamily_apply]
  change min c (Metric.infDist r (sepSupportSet S)) = dist r k
  rw [hinf, min_eq_right hr.le]

private theorem lipZeroSepFamily_eq_of_near_notMem {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    {S : Set ℕ} {r : ℝ} {k : ℕ} (hk0 : k ≠ 0) (hkS : k ∉ S \ {0}) (hr : dist r k < c) :
    lipZeroSepFamily c hc0 S r = c := by
  have hinf : c ≤ Metric.infDist r (sepSupportSet S) := by
    refine (Metric.le_infDist (sepSupportSet_nonempty S)).2 fun a ha ↦ ?_
    obtain ⟨m, hm, rfl⟩ := (mem_sepSupportSet_iff S).1 ha
    have hne : m ≠ k := by rintro rfl; exact hm.elim hk0 hkS
    have h1 := dist_nat_ge_one hne
    have htri : dist (m : ℝ) k ≤ dist (m : ℝ) r + dist r k := dist_triangle _ _ _
    rw [dist_comm (m : ℝ) r] at htri
    linarith
  rw [lipZeroSepFamily_apply]
  change min c (Metric.infDist r (sepSupportSet S)) = c
  exact min_eq_left hinf

/-- Whenever `S₁ \ {0} ≠ S₂ \ {0}`, the functions `lipZeroSepFamily c hc0 S₁` and
`lipZeroSepFamily c hc0 S₂` differ by `c` at some nonzero natural number `n`. -/
theorem exists_nat_ne_zero_abs_lipZeroSepFamily_sub_eq {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    {S₁ S₂ : Set ℕ} (hS : S₁ \ {0} ≠ S₂ \ {0}) :
    ∃ n : ℕ, n ≠ 0 ∧ |lipZeroSepFamily c hc0 S₁ n - lipZeroSepFamily c hc0 S₂ n| = c := by
  have hwit : ∀ {A B : Set ℕ} {n : ℕ}, n ∈ A \ {0} → n ∉ B \ {0} →
      |lipZeroSepFamily c hc0 A n - lipZeroSepFamily c hc0 B n| = c := fun {A B n} hnA hnB ↦ by
    rcases eq_or_lt_of_le hc0 with rfl | hcpos
    · have h0 : ∀ S : Set ℕ, lipZeroSepFamily 0 hc0 S n = 0 := fun S ↦
        le_antisymm (lipZeroSepFamily_le 0 hc0 S n) (lipZeroSepFamily_nonneg 0 hc0 S n)
      simp [h0]
    · have h1 := lipZeroSepFamily_eq_of_near_mem hc0 hc1 (r := (n : ℝ)) (Or.inl hnA)
        (by simpa using hcpos)
      have h2 := lipZeroSepFamily_eq_of_near_notMem hc0 hc1 (r := (n : ℝ)) hnA.2 hnB
        (by simpa using hcpos)
      rw [h1, h2, dist_self, zero_sub, abs_neg, abs_of_nonneg hc0]
  have hne : (∃ n ∈ S₁ \ {0}, n ∉ S₂ \ {0}) ∨ (∃ n ∈ S₂ \ {0}, n ∉ S₁ \ {0}) := by
    by_contra h
    push Not at h
    exact hS (Set.Subset.antisymm h.1 h.2)
  rcases hne with ⟨n, hn1, hn2⟩ | ⟨n, hn2, hn1⟩
  · exact ⟨n, hn1.2, hwit hn1 hn2⟩
  · exact ⟨n, hn2.2, by rw [abs_sub_comm]; exact hwit hn2 hn1⟩

private theorem sepFamily_diff_cases {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    {S₁ S₂ : Set ℕ} {r : ℝ}
    (hne : lipZeroSepFamily c hc0 S₁ r ≠ lipZeroSepFamily c hc0 S₂ r) :
    ∃ k : ℕ, k ≠ 0 ∧ dist r k < c ∧
      ((k ∈ S₁ \ {0} ∧ k ∉ S₂ \ {0} ∧
          lipZeroSepFamily c hc0 S₁ r - lipZeroSepFamily c hc0 S₂ r = dist r k - c) ∨
       (k ∈ S₂ \ {0} ∧ k ∉ S₁ \ {0} ∧
          lipZeroSepFamily c hc0 S₁ r - lipZeroSepFamily c hc0 S₂ r = c - dist r k)) := by
  have hlt : Metric.infDist r (sepSupportSet S₁) < c ∨
      Metric.infDist r (sepSupportSet S₂) < c := by
    by_contra hge
    push Not at hge
    apply hne
    rw [lipZeroSepFamily_apply, lipZeroSepFamily_apply]
    change min c (Metric.infDist r (sepSupportSet S₁)) =
      min c (Metric.infDist r (sepSupportSet S₂))
    rw [min_eq_left hge.1, min_eq_left hge.2]
  have hex : ∃ k : ℕ, (k = 0 ∨ k ∈ S₁ \ {0} ∨ k ∈ S₂ \ {0}) ∧ dist r k < c := by
    rcases hlt with h1 | h2
    · obtain ⟨a, ha, har⟩ := (Metric.infDist_lt_iff (sepSupportSet_nonempty S₁)).1 h1
      obtain ⟨k, hk, rfl⟩ := (mem_sepSupportSet_iff S₁).1 ha
      exact ⟨k, hk.imp_right Or.inl, har⟩
    · obtain ⟨a, ha, har⟩ := (Metric.infDist_lt_iff (sepSupportSet_nonempty S₂)).1 h2
      obtain ⟨k, hk, rfl⟩ := (mem_sepSupportSet_iff S₂).1 ha
      exact ⟨k, hk.imp_right Or.inr, har⟩
  obtain ⟨k, -, hk_dist⟩ := hex
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by
      rw [lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inr rfl) hk_dist,
        lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inr rfl) hk_dist])
  by_cases h1 : k ∈ S₁ \ {0} <;> by_cases h2 : k ∈ S₂ \ {0}
  · exact absurd (by
      rw [lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl h1) hk_dist,
        lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl h2) hk_dist]) hne
  · refine ⟨k, hk0, hk_dist, Or.inl ⟨h1, h2, ?_⟩⟩
    rw [lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl h1) hk_dist,
      lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 h2 hk_dist]
  · refine ⟨k, hk0, hk_dist, Or.inr ⟨h2, h1, ?_⟩⟩
    rw [lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 h1 hk_dist,
      lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl h2) hk_dist]
  · exact absurd (by
      rw [lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 h1 hk_dist,
        lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 h2 hk_dist]) hne

private theorem abs_sepFamily_sub_of_eq_ne {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 2)
    {S₁ S₂ : Set ℕ} {x y : ℝ}
    (hx : lipZeroSepFamily c hc0 S₁ x = lipZeroSepFamily c hc0 S₂ x)
    (hy : lipZeroSepFamily c hc0 S₁ y ≠ lipZeroSepFamily c hc0 S₂ y) :
    |(lipZeroSepFamily c hc0 S₁ x - lipZeroSepFamily c hc0 S₂ x) -
      (lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y)| ≤ dist x y := by
  obtain ⟨k, hk0, hky, hcase⟩ := sepFamily_diff_cases hc0 hc1 hy
  have hge_c : c ≤ dist x k := by
    by_contra hlt
    push Not at hlt
    rcases hcase with ⟨hk1, hk2, _⟩ | ⟨hk2, hk1, _⟩
    · have h1 := lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl hk1) hlt
      have h2 := lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 hk2 hlt
      rw [h1, h2] at hx
      linarith
    · have h1 := lipZeroSepFamily_eq_of_near_notMem hc0 hc1 hk0 hk1 hlt
      have h2 := lipZeroSepFamily_eq_of_near_mem hc0 hc1 (Or.inl hk2) hlt
      rw [h1, h2] at hx
      linarith
  have habs_y : |lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y| = c - dist y k := by
    rcases hcase with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
    · rw [heq, abs_of_neg (sub_neg.2 hky)]; ring
    · rw [heq, abs_of_nonneg (sub_nonneg.2 hky.le)]
  have htri : dist x k ≤ dist x y + dist y k := dist_triangle x y k
  rw [hx, sub_self, zero_sub, abs_neg, habs_y]
  linarith

/-- Whenever `0 < c ≤ 1 / 2` and `S₁ \ {0} ≠ S₂ \ {0}`, the difference
`lipZeroSepFamily c hc0 S₁ - lipZeroSepFamily c hc0 S₂` has Lipschitz norm `1`. -/
theorem norm_lipZeroSepFamily_sub {c : ℝ} (hc0 : 0 ≤ c) (hcpos : 0 < c) (hc1 : c ≤ 1 / 2)
    {S₁ S₂ : Set ℕ} (hS : S₁ \ {0} ≠ S₂ \ {0}) :
    ‖lipZeroSepFamily c hc0 S₁ - lipZeroSepFamily c hc0 S₂‖ = 1 := by
  have hle : ‖lipZeroSepFamily c hc0 S₁ - lipZeroSepFamily c hc0 S₂‖ ≤ 1 := by
    rw [LipZero.norm_def, LipZero.lipschitzConst_le_iff _ zero_le_one]
    intro x y
    rw [one_mul]
    change |(lipZeroSepFamily c hc0 S₁ x - lipZeroSepFamily c hc0 S₂ x) -
      (lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y)| ≤ dist x y
    by_cases hx : lipZeroSepFamily c hc0 S₁ x = lipZeroSepFamily c hc0 S₂ x <;>
        by_cases hy : lipZeroSepFamily c hc0 S₁ y = lipZeroSepFamily c hc0 S₂ y
    · rw [hx, hy, sub_self, sub_self, sub_self, abs_zero]; exact dist_nonneg
    · exact abs_sepFamily_sub_of_eq_ne hc0 hc1 hx hy
    · rw [abs_sub_comm, dist_comm]; exact abs_sepFamily_sub_of_eq_ne hc0 hc1 hy hx
    · obtain ⟨k₁, _, hkx, hcx⟩ := sepFamily_diff_cases hc0 hc1 hx
      obtain ⟨k₂, _, hky, hcy⟩ := sepFamily_diff_cases hc0 hc1 hy
      rcases eq_or_ne k₁ k₂ with rfl | hne
      · have hsame : (lipZeroSepFamily c hc0 S₁ x - lipZeroSepFamily c hc0 S₂ x) -
              (lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y) =
            dist x k₁ - dist y k₁ ∨
            (lipZeroSepFamily c hc0 S₁ x - lipZeroSepFamily c hc0 S₂ x) -
              (lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y) =
            dist y k₁ - dist x k₁ := by
          rcases hcx with ⟨h11, _, hx_eq⟩ | ⟨_, h11, hx_eq⟩ <;>
            rcases hcy with ⟨h21, _, hy_eq⟩ | ⟨_, h21, hy_eq⟩
          · exact Or.inl (by rw [hx_eq, hy_eq]; ring)
          · exact absurd h11 h21
          · exact absurd h21 h11
          · exact Or.inr (by rw [hx_eq, hy_eq]; ring)
        rcases hsame with h | h <;> rw [h]
        · exact abs_dist_sub_le x y k₁
        · rw [abs_sub_comm]; exact abs_dist_sub_le x y k₁
      · have habs_x :
            |lipZeroSepFamily c hc0 S₁ x - lipZeroSepFamily c hc0 S₂ x| = c - dist x k₁ := by
          rcases hcx with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
          · rw [heq, abs_of_neg (sub_neg.2 hkx)]; ring
          · rw [heq, abs_of_nonneg (sub_nonneg.2 hkx.le)]
        have habs_y :
            |lipZeroSepFamily c hc0 S₁ y - lipZeroSepFamily c hc0 S₂ y| = c - dist y k₂ := by
          rcases hcy with ⟨_, _, heq⟩ | ⟨_, _, heq⟩
          · rw [heq, abs_of_neg (sub_neg.2 hky)]; ring
          · rw [heq, abs_of_nonneg (sub_nonneg.2 hky.le)]
        have hk_dist : 2 * c ≤ dist (k₁ : ℝ) (k₂ : ℝ) := by linarith [dist_nat_ge_one hne]
        have htri : dist (k₁ : ℝ) (k₂ : ℝ) ≤ dist (k₁ : ℝ) x + dist x y + dist y (k₂ : ℝ) := by
          linarith [dist_triangle (k₁ : ℝ) y (k₂ : ℝ), dist_triangle (k₁ : ℝ) x y]
        rw [dist_comm (k₁ : ℝ) x] at htri
        exact (abs_sub _ _).trans (by rw [habs_x, habs_y]; linarith)
  refine le_antisymm hle ?_
  have hne : (∃ n ∈ S₁ \ {0}, n ∉ S₂ \ {0}) ∨ (∃ n ∈ S₂ \ {0}, n ∉ S₁ \ {0}) := by
    by_contra h
    push Not at h
    exact hS (Set.Subset.antisymm h.1 h.2)
  have hwitness : ∀ {A B : Set ℕ} {n : ℕ}, n ∈ A \ {0} → n ∉ B \ {0} →
      1 ≤ ‖lipZeroSepFamily c hc0 A - lipZeroSepFamily c hc0 B‖ := fun {A B n} hnA hnB ↦ by
    have hd_nc : dist ((n : ℝ) + c) (n : ℝ) = c := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hcpos]
    have hA_n := lipZeroSepFamily_eq_of_near_mem hc0 hc1 (r := (n : ℝ)) (Or.inl hnA)
      (by simpa using hcpos)
    have hB_n := lipZeroSepFamily_eq_of_near_notMem hc0 hc1 (r := (n : ℝ)) hnA.2 hnB
      (by simpa using hcpos)
    have hge_c_dist : ∀ S : Set ℕ, c ≤ Metric.infDist ((n : ℝ) + c) (sepSupportSet S) := fun S ↦
      (Metric.le_infDist (sepSupportSet_nonempty S)).2 fun a ha ↦ by
        obtain ⟨m, -, rfl⟩ := (mem_sepSupportSet_iff S).1 ha
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · have hcast : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
        · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hcpos]
        · have hcast : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
          rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have hA_nc : lipZeroSepFamily c hc0 A ((n : ℝ) + c) = c := by
      rw [lipZeroSepFamily_apply]; exact min_eq_left (hge_c_dist A)
    have hB_nc : lipZeroSepFamily c hc0 B ((n : ℝ) + c) = c := by
      rw [lipZeroSepFamily_apply]; exact min_eq_left (hge_c_dist B)
    have hbound := LipZero.abs_sub_le_lipschitzConst_mul_dist
      (lipZeroSepFamily c hc0 A - lipZeroSepFamily c hc0 B) ((n : ℝ) + c) (n : ℝ)
    rw [LipZero.sub_apply, LipZero.sub_apply, hA_nc, hB_nc, hA_n, hB_n, dist_self, sub_self,
      zero_sub, zero_sub, neg_neg, abs_of_pos hcpos, hd_nc, ← LipZero.norm_def] at hbound
    exact (le_mul_iff_one_le_left hcpos).1 hbound
  rcases hne with ⟨n, hn1, hn2⟩ | ⟨n, hn2, hn1⟩
  · exact hwitness hn1 hn2
  · rw [← norm_neg, neg_sub]; exact hwitness hn2 hn1

private theorem not_countable_set_nat : ¬ Countable (Set ℕ) := by
  rintro ⟨f, hf⟩
  let g : ℕ → Set ℕ := fun n ↦ {k : ℕ | ∃ S : Set ℕ, f S = n ∧ k ∈ S}
  exact Function.cantor_surjective g fun S ↦ ⟨f S, by
    ext k; exact ⟨fun ⟨T, hT, hk⟩ ↦ hf hT ▸ hk, fun hk ↦ ⟨S, rfl, hk⟩⟩⟩

private theorem succ_image_sdiff_zero_ne {S₁ S₂ : Set ℕ} (h : S₁ ≠ S₂) :
    (Nat.succ '' S₁) \ {0} ≠ (Nat.succ '' S₂) \ {0} := by
  intro heq
  apply h
  ext n
  have hmem : n + 1 ∈ (Nat.succ '' S₁) \ {0} ↔ n + 1 ∈ (Nat.succ '' S₂) \ {0} := by
    rw [heq]
  simpa [Nat.succ_ne_zero] using hmem

/-- `LipZero ℝ 0` is not separable. -/
theorem not_separableSpace_lipZero_real : ¬ TopologicalSpace.SeparableSpace (LipZero ℝ 0) := by
  intro hsep
  let F : Set ℕ → LipZero ℝ 0 :=
    fun S ↦ lipZeroSepFamily (1 / 2) (by norm_num) (Nat.succ '' S)
  let s : Set ℕ → Set (LipZero ℝ 0) := fun S ↦ Metric.ball (F S) (1 / 2)
  have hdisj : Pairwise fun S₁ S₂ ↦ Disjoint (s S₁) (s S₂) := fun S₁ S₂ hne ↦ by
    refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm, norm_lipZeroSepFamily_sub (by norm_num) (by norm_num) (by norm_num)
      (succ_image_sdiff_zero_ne hne)]
    norm_num
  exact not_countable_set_nat (hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.2 (by norm_num)))

/-- The `ℝ`-submodule of bounded Lipschitz functions on a pseudometric space `M`, equipped with the
induced uniform norm on `M →ᵇ ℝ`. -/
def boundedLipschitzSubmodule (M : Type*) [PseudoMetricSpace M] : Submodule ℝ (M →ᵇ ℝ) where
  carrier := {f : M →ᵇ ℝ | ∃ K : ℝ≥0, LipschitzWith K f}
  zero_mem' := ⟨0, LipschitzWith.const 0⟩
  add_mem' := fun ⟨Kf, hf⟩ ⟨Kg, hg⟩ ↦ ⟨Kf + Kg, hf.add hg⟩
  smul_mem' := fun c _ ⟨K, hf⟩ ↦
    ⟨‖c‖₊ * K, LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (c * _) (c * _) ≤ (‖c‖₊ * K : ℝ≥0) * dist x y
      rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
        (abs_nonneg c)⟩

@[simp, grind =]
theorem mem_boundedLipschitzSubmodule_iff {M : Type*} [PseudoMetricSpace M] (f : M →ᵇ ℝ) :
    f ∈ boundedLipschitzSubmodule M ↔ ∃ K : ℝ≥0, LipschitzWith K f := Iff.rfl

theorem coe_boundedLipschitzSubmodule (M : Type*) [PseudoMetricSpace M] :
    (boundedLipschitzSubmodule M : Set (M →ᵇ ℝ)) = {f : M →ᵇ ℝ | ∃ K : ℝ≥0, LipschitzWith K f} := by
  rfl

/-- The normed space of bounded Lipschitz functions `{f : ℝ →ᵇ ℝ | ∃ K : ℝ≥0, LipschitzWith K f}`
(as a `Submodule ℝ (ℝ →ᵇ ℝ)` with the uniform norm) is not separable. -/
theorem not_separableSpace_boundedLipschitzSubmodule_real :
    ¬ TopologicalSpace.SeparableSpace (boundedLipschitzSubmodule ℝ) := by
  intro hsep
  let mkBdd : Set ℕ → boundedLipschitzSubmodule ℝ := fun S ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (lipZeroSepFamily (1 / 2) (by norm_num) (Nat.succ '' S))
      (lipZeroSepFamily_lipschitzWith (1 / 2) (by norm_num) (Nat.succ '' S)).continuous
      (1 / 2)
      (fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lipZeroSepFamily_nonneg _ _ _ _)]
        exact lipZeroSepFamily_le _ _ _ _),
      ⟨1, by simpa using lipZeroSepFamily_lipschitzWith (1 / 2) (by norm_num) (Nat.succ '' S)⟩⟩
  let s : Set ℕ → Set (boundedLipschitzSubmodule ℝ) := fun S ↦ Metric.ball (mkBdd S) (1 / 4)
  have hdisj : Pairwise fun S₁ S₂ ↦ Disjoint (s S₁) (s S₂) := fun S₁ S₂ hne ↦ by
    refine Metric.ball_disjoint_ball ?_
    obtain ⟨n, -, hn⟩ := exists_nat_ne_zero_abs_lipZeroSepFamily_sub_eq
      (c := 1 / 2) (by norm_num) (by norm_num) (succ_image_sdiff_zero_ne hne)
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist
      (f := (mkBdd S₁ : ℝ →ᵇ ℝ)) (g := (mkBdd S₂ : ℝ →ᵇ ℝ)) (n : ℝ)
    rw [Subtype.dist_eq]
    have heq1 : ((mkBdd S₁ : ℝ →ᵇ ℝ) : ℝ → ℝ) (n : ℝ) =
        lipZeroSepFamily (1 / 2) (by norm_num) (Nat.succ '' S₁) (n : ℝ) := rfl
    have heq2 : ((mkBdd S₂ : ℝ →ᵇ ℝ) : ℝ → ℝ) (n : ℝ) =
        lipZeroSepFamily (1 / 2) (by norm_num) (Nat.succ '' S₂) (n : ℝ) := rfl
    rw [heq1, heq2, Real.dist_eq, hn] at hcoe
    linarith
  exact not_countable_set_nat (hdisj.countable_of_isOpen_disjoint
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.2 (by norm_num)))

/-- The set `{f : ℝ →ᵇ ℝ | ∃ K : ℝ≥0, LipschitzWith K f}` of bounded Lipschitz functions on `ℝ`
is not separable in the uniform-norm topology. -/
theorem not_isSeparable_boundedLipschitz_real :
    ¬ TopologicalSpace.IsSeparable {f : ℝ →ᵇ ℝ | ∃ K : ℝ≥0, LipschitzWith K f} :=
  fun hsep ↦ not_separableSpace_boundedLipschitzSubmodule_real hsep.separableSpace

end NonSeparable

end OptimalTransport
