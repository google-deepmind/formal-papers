module

public import PaperLib.Analysis.SchauderFrame.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis
import PaperLib.Analysis.WeakSeries.OrliczPettis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Module.BoundedCoefficients
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# Unconditional Schauder Frames, Dual Frames, and Hilbert Frames

Bounded multiplier theory for unconditional Schauder frames in Banach spaces, duality of
unconditional Schauder frames in reflexive Banach spaces and Hilbert spaces, and the
characterization that an unconditional Schauder frame of a Hilbert space whose primal and dual
vectors are uniformly bounded below in norm consists of a pair of Hilbert frames.

## Main declarations

* `NormedSpace.IsKunconditionalSchauderFrame`: quantitative `K`-unconditional Schauder frame
  predicate (`IsUnconditionalSchauderFrame` together with uniform boundedness of all unit-bounded
  scalar multipliers), with `isKunconditionalSchauderFrame_def`,
  `isKunconditionalSchauderFrame_iff`, accessors, monotonicity, `M`-scaled multiplier bounds,
  finite-set bounds, and subset subseries bounds.
* `NormedSpace.IsUnconditionalSchauderFrame.exists_multiplier_finset_bound`,
  `NormedSpace.IsUnconditionalSchauderFrame.exists_unconditional_multiplier_bound`,
  `NormedSpace.IsUnconditionalSchauderFrame.exists_isKunconditionalSchauderFrame`: every
  unconditional Schauder frame of a real or complex Banach space admits a uniform unconditional
  multiplier constant `K ≥ 0`.
* `NormedSpace.IsUnconditionalSchauderFrame.strongDual_of_surjective_inclusionInDoubleDual`: in a
  reflexive real or complex normed space, the dual pair `(bDual, inclusionInDoubleDual ∘ a)` of an
  unconditional Schauder frame is an unconditional Schauder frame of `StrongDual 𝕜 E`.
* `NormedSpace.IsUnconditionalSchauderFrame.hilbert_symm`: symmetry between the primal and dual
  sequences of an unconditional Schauder frame in a Hilbert space.
* `InnerProductSpace.pos_iInf_norm_iff_exists_pos_le`: equivalence between `0 < ⨅ i, ‖v i‖` and a
  uniform positive lower norm bound.
* `InnerProductSpace.isBesselFamily_of_isUnconditionalSchauderFrame`,
  `InnerProductSpace.isHilbertFrame_of_isUnconditionalSchauderFrame_of_exists_pos_le`,
  `InnerProductSpace.isHilbertFrame_of_isUnconditionalSchauderFrame`: Rademacher averaging shows
  that a uniform positive lower norm bound on the primal vectors forces the dual sequence to be
  Bessel, and uniform positive lower norm bounds on both sequences force both to be Hilbert frames.
* Non-vacuity and sharpness witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2` and nontrivial normed spaces:
  `NormedSpace.isKunconditionalSchauderFrame_lp_two`,
  `NormedSpace.not_isKunconditionalSchauderFrame_zero`,
  `NormedSpace.not_isKunconditionalSchauderFrame_lp_two_of_lt_one`, and
  `InnerProductSpace.exists_unconditionalSchauderFrame_not_isHilbertFrame_lp_two`.

## References

* Nir Lev, Anton Tselishchev, *There are no unconditional Schauder frames of translates in
  $L^p(\mathbb{R})$, $1 \le p \le 2$*, arXiv:2312.01757 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace BigOperators

namespace NormedSpace

/-! ### Quantitative `K`-unconditional Schauder frames -/

section Kunconditional

variable (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E]

/-- A pair `(a, bDual)` is a *`K`-unconditional Schauder frame* of `E` if it is an unconditional
Schauder frame of `E`, `0 ≤ K`, and for every `x : E` and every scalar multiplier `θ : ℕ → 𝕜`
with `∀ j, ‖θ j‖ ≤ 1`, the multiplied series `(θ j * bDual j x) • a j` is summable with sum of
norm at most `K * ‖x‖`. -/
def IsKunconditionalSchauderFrame (K : ℝ) (a : ℕ → E) (bDual : ℕ → StrongDual 𝕜 E) : Prop :=
  IsUnconditionalSchauderFrame 𝕜 a bDual ∧ 0 ≤ K ∧
    ∀ (x : E) (θ : ℕ → 𝕜), (∀ j, ‖θ j‖ ≤ 1) →
      Summable (fun j ↦ (θ j * bDual j x) • a j) ∧
        ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖

variable {𝕜} {K K' : ℝ} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

lemma isKunconditionalSchauderFrame_def :
    IsKunconditionalSchauderFrame 𝕜 K a bDual ↔
      IsUnconditionalSchauderFrame 𝕜 a bDual ∧ 0 ≤ K ∧
        ∀ (x : E) (θ : ℕ → 𝕜), (∀ j, ‖θ j‖ ≤ 1) →
          Summable (fun j ↦ (θ j * bDual j x) • a j) ∧
            ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := Iff.rfl

@[simp, grind =]
lemma isKunconditionalSchauderFrame_iff :
    IsKunconditionalSchauderFrame 𝕜 K a bDual ↔
      IsUnconditionalSchauderFrame 𝕜 a bDual ∧ 0 ≤ K ∧
        ∀ (x : E) (θ : ℕ → 𝕜), (∀ j, ‖θ j‖ ≤ 1) →
          Summable (fun j ↦ (θ j * bDual j x) • a j) ∧
            ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := Iff.rfl

lemma IsKunconditionalSchauderFrame.isUnconditionalSchauderFrame
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) :
    IsUnconditionalSchauderFrame 𝕜 a bDual := hf.1

lemma IsKunconditionalSchauderFrame.nonneg
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) : 0 ≤ K := hf.2.1

lemma IsKunconditionalSchauderFrame.summable_mul
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j, ‖θ j‖ ≤ 1) :
    Summable (fun j ↦ (θ j * bDual j x) • a j) :=
  (hf.2.2 x θ hθ).1

lemma IsKunconditionalSchauderFrame.norm_tsum_mul_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j, ‖θ j‖ ≤ 1) :
    ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ :=
  (hf.2.2 x θ hθ).2

/-- Monotonicity of the unconditional multiplier constant `K`. -/
theorem IsKunconditionalSchauderFrame.mono (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual)
    (hKK' : K ≤ K') : IsKunconditionalSchauderFrame 𝕜 K' a bDual :=
  ⟨hf.1, hf.2.1.trans hKK', fun x θ hθ ↦
    ⟨hf.summable_mul x (θ := θ) hθ,
      (hf.norm_tsum_mul_le x (θ := θ) hθ).trans
        (mul_le_mul_of_nonneg_right hKK' (norm_nonneg x))⟩⟩

/-- Finite-sum bounded multiplier estimate for a `K`-unconditional Schauder frame. -/
theorem IsKunconditionalSchauderFrame.norm_sum_mul_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (F : Finset ℕ) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j ∈ F, ‖θ j‖ ≤ 1) :
    ‖∑ j ∈ F, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := by
  classical
  let θ' : ℕ → 𝕜 := fun j ↦ if j ∈ F then θ j else 0
  have hθ' : ∀ j, ‖θ' j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j ∈ F
    · simpa [θ', hj] using hθ j hj
    · simp [θ', hj]
  have htsum : ∑' j, (θ' j * bDual j x) • a j = ∑ j ∈ F, (θ j * bDual j x) • a j := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [θ', hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [θ', hj]
  simpa only [htsum] using hf.norm_tsum_mul_le x hθ'

/-- Finite-sum bound without multipliers (`θ = 1`) for a `K`-unconditional Schauder frame. -/
theorem IsKunconditionalSchauderFrame.norm_sum_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (F : Finset ℕ) (x : E) :
    ‖∑ j ∈ F, bDual j x • a j‖ ≤ K * ‖x‖ := by
  simpa using hf.norm_sum_mul_le F x (θ := fun _ ↦ (1 : 𝕜)) fun _ _ ↦ by simp

/-- Any subseries of a `K`-unconditional Schauder frame multiplied by unit-bounded scalars is
summable. -/
theorem IsKunconditionalSchauderFrame.summable_subtype_mul
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (S : Set ℕ) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j ∈ S, ‖θ j‖ ≤ 1) :
    Summable (fun j : S ↦ (θ j * bDual j x) • a j) := by
  classical
  let θ' : ℕ → 𝕜 := fun j ↦ if j ∈ S then θ j else 0
  have hθ' : ∀ j, ‖θ' j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j ∈ S
    · simpa [θ', hj] using hθ j hj
    · simp [θ', hj]
  have hind : S.indicator (fun j ↦ (θ j * bDual j x) • a j) =
      fun j ↦ (θ' j * bDual j x) • a j := by
    ext j; by_cases hj : j ∈ S <;> simp [θ', hj]
  exact (summable_subtype_iff_indicator).2 (hind.symm ▸ hf.summable_mul x hθ')

/-- Any subseries of a `K`-unconditional Schauder frame multiplied by unit-bounded scalars has norm
at most `K * ‖x‖`. -/
theorem IsKunconditionalSchauderFrame.norm_tsum_subtype_mul_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (S : Set ℕ) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j ∈ S, ‖θ j‖ ≤ 1) :
    ‖∑' j : S, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := by
  classical
  let θ' : ℕ → 𝕜 := fun j ↦ if j ∈ S then θ j else 0
  have hθ' : ∀ j, ‖θ' j‖ ≤ 1 := fun j ↦ by
    by_cases hj : j ∈ S
    · simpa [θ', hj] using hθ j hj
    · simp [θ', hj]
  have hind : S.indicator (fun j ↦ (θ j * bDual j x) • a j) =
      fun j ↦ (θ' j * bDual j x) • a j := by
    ext j; by_cases hj : j ∈ S <;> simp [θ', hj]
  rw [tsum_subtype S (fun j ↦ (θ j * bDual j x) • a j), hind]
  exact hf.norm_tsum_mul_le x hθ'

/-- Every subseries of a `K`-unconditional Schauder frame is summable. -/
theorem IsKunconditionalSchauderFrame.summable_subtype
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (S : Set ℕ) (x : E) :
    Summable (fun j : S ↦ bDual j x • a j) := by
  simpa using hf.summable_subtype_mul S x (θ := fun _ ↦ (1 : 𝕜)) fun _ _ ↦ by simp

/-- Every subseries of a `K`-unconditional Schauder frame has sum of norm at most `K * ‖x‖`. -/
theorem IsKunconditionalSchauderFrame.norm_tsum_subtype_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) (S : Set ℕ) (x : E) :
    ‖∑' j : S, bDual j x • a j‖ ≤ K * ‖x‖ := by
  simpa using hf.norm_tsum_subtype_mul_le S x (θ := fun _ ↦ (1 : 𝕜)) fun _ _ ↦ by simp

end Kunconditional

section KunconditionalRCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [T2Space E]
  {K : ℝ} {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Over `ℝ` or `ℂ`, a `K`-unconditional Schauder frame scales bounded multipliers with bound
`M ≥ 0` to a summable series of norm at most `K * M * ‖x‖`. -/
theorem IsKunconditionalSchauderFrame.summable_and_norm_tsum_mul_le_of_le
    (hf : IsKunconditionalSchauderFrame 𝕜 K a bDual) {M : ℝ} (hM : 0 ≤ M) (x : E) {θ : ℕ → 𝕜}
    (hθ : ∀ j, ‖θ j‖ ≤ M) :
    Summable (fun j ↦ (θ j * bDual j x) • a j) ∧
      ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * M * ‖x‖ := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hzero : ∀ j, (θ j * bDual j x) • a j = 0 := fun j ↦ by
      have hθj : θ j = 0 := norm_le_zero_iff.mp (hθ j)
      simp [hθj]
    simp [hzero, summable_zero]
  · let θ' : ℕ → 𝕜 := fun j ↦ ((M : 𝕜)⁻¹) * θ j
    have hθ' : ∀ j, ‖θ' j‖ ≤ 1 := fun j ↦ by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hMpos]
      exact (inv_mul_le_iff₀ hMpos).mpr (by simpa using hθ j)
    obtain ⟨hsum', hle'⟩ := hf.2.2 x θ' hθ'
    have hMne : (M : 𝕜) ≠ 0 := by exact_mod_cast hMpos.ne'
    have heq : (fun j ↦ (θ j * bDual j x) • a j) =
        fun j ↦ (M : 𝕜) • ((θ' j * bDual j x) • a j) := by
      ext j
      rw [smul_smul, ← mul_assoc]
      simp [θ', mul_inv_cancel_left₀ hMne]
    rw [heq]
    refine ⟨hsum'.const_smul (M : 𝕜), ?_⟩
    rw [hsum'.tsum_const_smul (M : 𝕜), norm_smul, RCLike.norm_ofReal, abs_of_pos hMpos]
    calc M * ‖∑' j, (θ' j * bDual j x) • a j‖
        ≤ M * (K * ‖x‖) := mul_le_mul_of_nonneg_left hle' hMpos.le
      _ = K * M * ‖x‖ := by ring

end KunconditionalRCLike

/-! ### Bounded multiplier theorem for unconditional Schauder frames -/

section MultiplierTheorem

private lemma exists_norm_sum_le_of_hasSum {E ι : Type*} [SeminormedAddCommGroup E]
    {g : ι → E} {x : E} (hg : HasSum g x) :
    ∃ M : ℝ, ∀ F : Finset ι, ‖∑ i ∈ F, g i‖ ≤ M := by
  classical
  obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp hg 1 zero_lt_one
  refine ⟨2 + ∑ i ∈ F₀, ‖g i‖, fun F ↦ ?_⟩
  have h1 : ‖(∑ i ∈ F₀ ∪ F, g i) - x‖ ≤ 1 := by
    simpa [dist_eq_norm] using (hF₀ (F₀ ∪ F) Finset.subset_union_left).le
  have h2 : ‖(∑ i ∈ F₀, g i) - x‖ ≤ 1 := by
    simpa [dist_eq_norm] using (hF₀ F₀ Finset.Subset.rfl).le
  have hdiff : ∑ i ∈ F \ F₀, g i = ((∑ i ∈ F₀ ∪ F, g i) - x) - ((∑ i ∈ F₀, g i) - x) := by
    have hunion : ∑ i ∈ F₀ ∪ F, g i = (∑ i ∈ F₀, g i) + ∑ i ∈ F \ F₀, g i := by
      rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
    rw [hunion]; abel
  have hnorm_sdiff : ‖∑ i ∈ F \ F₀, g i‖ ≤ 2 := by
    rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
  have hsplit : ∑ i ∈ F, g i = (∑ i ∈ F \ F₀, g i) + ∑ i ∈ F ∩ F₀, g i := by
    rw [← Finset.sum_union (Finset.sdiff_disjoint.mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have hnorm_inter : ‖∑ i ∈ F ∩ F₀, g i‖ ≤ ∑ i ∈ F₀, ‖g i‖ :=
    (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hnorm_sdiff hnorm_inter)

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- Every unconditional Schauder frame of a real or complex Banach space satisfies a uniform
finite-sum bounded multiplier inequality `‖∑ j ∈ F, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖`. -/
theorem IsUnconditionalSchauderFrame.exists_multiplier_finset_bound
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Finset ℕ) (x : E) (θ : ℕ → 𝕜), (∀ j ∈ F, ‖θ j‖ ≤ 1) →
      ‖∑ j ∈ F, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := by
  let P : Finset ℕ → E →L[𝕜] E := fun s ↦ ∑ j ∈ s, (bDual j).smulRight (a j)
  have hP_apply (s : Finset ℕ) (x : E) : P s x = ∑ j ∈ s, bDual j x • a j := by
    simp [P]
  have hpt : ∀ x : E, ∃ M : ℝ, ∀ s : Finset ℕ, ‖P s x‖ ≤ M := fun x ↦ by
    obtain ⟨M, hM⟩ := exists_norm_sum_le_of_hasSum (hf.hasSum x)
    exact ⟨M, fun s ↦ by simpa [hP_apply] using hM s⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := P) hpt
  have hC0 : 0 ≤ C := (norm_nonneg (P ∅)).trans (hC ∅)
  refine ⟨4 * C, by positivity, fun F x θ hθ ↦ ?_⟩
  have hsub : ∀ u ⊆ F, ‖∑ j ∈ u, bDual j x • a j‖ ≤ C * ‖x‖ := fun u _ ↦ by
    rw [← hP_apply u]
    exact (P u).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hC u) (norm_nonneg x))
  have hmul := TauCeti.norm_sum_smul_le_four_mul hsub zero_le_one hθ
  simpa [smul_smul, mul_assoc] using hmul

/-- **Bounded multiplier property of unconditional Schauder frames**: every unconditional Schauder
frame of a real or complex Banach space admits a constant `K ≥ 0` such that every unit-bounded
scalar sequence `θ` acts as a bounded multiplier of norm at most `K`. -/
theorem IsUnconditionalSchauderFrame.exists_unconditional_multiplier_bound
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E) (θ : ℕ → 𝕜), (∀ j, ‖θ j‖ ≤ 1) →
      Summable (fun j ↦ (θ j * bDual j x) • a j) ∧
        ‖∑' j, (θ j * bDual j x) • a j‖ ≤ K * ‖x‖ := by
  obtain ⟨K, hK0, hfin⟩ := hf.exists_multiplier_finset_bound
  refine ⟨K, hK0, fun x θ hθ ↦ ?_⟩
  have hsum : Summable (fun j ↦ (θ j * bDual j x) • a j) := by
    refine summable_iff_vanishing_norm.2 fun ε hε ↦ ?_
    obtain ⟨A₀, hA₀⟩ := summable_iff_vanishing_norm.1 (hf.summable x) (ε / 5) (by positivity)
    refine ⟨A₀, fun B hB ↦ ?_⟩
    have hsub : ∀ u ⊆ B, ‖∑ j ∈ u, bDual j x • a j‖ ≤ ε / 5 := fun u hu ↦
      (hA₀ u (hB.mono_left hu)).le
    have hmul := TauCeti.norm_sum_smul_le_four_mul hsub zero_le_one (a := θ) fun j _ ↦ hθ j
    have hrew : (∑ j ∈ B, (θ j * bDual j x) • a j) = ∑ j ∈ B, θ j • (bDual j x • a j) :=
      Finset.sum_congr rfl fun j _ ↦ (smul_smul ..).symm
    rw [hrew]
    exact hmul.trans_lt (by linarith)
  exact ⟨hsum, le_of_tendsto' hsum.hasSum.norm fun F ↦ hfin F x θ fun j _ ↦ hθ j⟩

/-- Every unconditional Schauder frame of a real or complex Banach space is `K`-unconditional for
some `K ≥ 0`. -/
theorem IsUnconditionalSchauderFrame.exists_isKunconditionalSchauderFrame
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual) :
    ∃ K : ℝ, IsKunconditionalSchauderFrame 𝕜 K a bDual := by
  obtain ⟨K, hK0, hbound⟩ := hf.exists_unconditional_multiplier_bound
  exact ⟨K, hf, hK0, hbound⟩

end MultiplierTheorem

/-! ### Reflexive dual unconditional Schauder frames -/

section ReflexiveDual

private lemma summable_norm_of_summable_rcLike {𝕜 ι : Type*} [RCLike 𝕜] {f : ι → 𝕜}
    (hf : Summable f) : Summable (fun i ↦ ‖f i‖) := by
  have hre : Summable (fun i ↦ |RCLike.re (f i)|) := (RCLike.reCLM.summable hf).abs
  have him : Summable (fun i ↦ |RCLike.im (f i)|) := (RCLike.imCLM.summable hf).abs
  refine (hre.add him).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun i ↦ ?_
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by rw [RCLike.norm_I]; split_ifs <;> norm_num
  calc ‖f i‖ = ‖(RCLike.re (f i) : 𝕜) + (RCLike.im (f i) : 𝕜) * RCLike.I‖ := by
        rw [RCLike.re_add_im]
    _ ≤ ‖(RCLike.re (f i) : 𝕜)‖ + ‖(RCLike.im (f i) : 𝕜) * RCLike.I‖ := norm_add_le _ _
    _ = |RCLike.re (f i)| + |RCLike.im (f i)| * ‖(RCLike.I : 𝕜)‖ := by
        rw [RCLike.norm_ofReal, norm_mul, RCLike.norm_ofReal]
    _ ≤ |RCLike.re (f i)| + |RCLike.im (f i)| := by
        linarith [mul_le_of_le_one_right (abs_nonneg (RCLike.im (f i))) hI]

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {a : ℕ → E} {bDual : ℕ → StrongDual 𝕜 E}

/-- **Dual unconditional Schauder frame in reflexive spaces**: if `E` is a reflexive real or
complex normed space and `(a, bDual)` is an unconditional Schauder frame of `E`, then
`(bDual, inclusionInDoubleDual ∘ a)` is an unconditional Schauder frame of `StrongDual 𝕜 E`. -/
theorem IsUnconditionalSchauderFrame.strongDual_of_surjective_inclusionInDoubleDual
    (hf : IsUnconditionalSchauderFrame 𝕜 a bDual)
    (hrefl : Function.Surjective (inclusionInDoubleDual 𝕜 E)) :
    IsUnconditionalSchauderFrame 𝕜 bDual (fun j ↦ inclusionInDoubleDual 𝕜 E (a j)) := by
  have hwsc : IsWeaklySeqComplete 𝕜 (StrongDual 𝕜 E) :=
    isWeaklySeqComplete_of_surjective_inclusionInDoubleDual
      (TauCeti.surjective_inclusionInDoubleDual_strongDual hrefl)
  refine isUnconditionalSchauderFrame_iff.mpr fun φ ↦ ?_
  let u : ℕ → StrongDual 𝕜 E := fun j ↦ inclusionInDoubleDual 𝕜 E (a j) φ • bDual j
  have heval (x : E) (j : ℕ) :
      inclusionInDoubleDual 𝕜 E x (u j) = φ (bDual j x • a j) := by
    change (inclusionInDoubleDual 𝕜 E (a j) φ) * bDual j x = φ (bDual j x • a j)
    rw [dual_def, map_smul, smul_eq_mul, mul_comm]
  have hu : IsWeaklyUnconditionallyCauchy 𝕜 u := isWeaklyUnconditionallyCauchy_iff.mpr fun Φ ↦ by
    obtain ⟨x, rfl⟩ := hrefl Φ
    simpa only [heval x] using
      summable_norm_of_summable_rcLike (φ.hasSum (hf.hasSum x)).summable
  obtain ⟨ψ, hψ⟩ := hu.hasSum_of_isWeaklySeqComplete hwsc
  have hψφ : ψ = φ := ContinuousLinearMap.ext fun x ↦ by
    have h1 : HasSum (fun j ↦ inclusionInDoubleDual 𝕜 E x (u j)) (ψ x) :=
      (inclusionInDoubleDual 𝕜 E x).hasSum hψ
    have h2 : HasSum (fun j ↦ inclusionInDoubleDual 𝕜 E x (u j)) (φ x) := by
      simpa only [heval x] using φ.hasSum (hf.hasSum x)
    exact h1.unique h2
  simpa only [u, hψφ] using hψ

end ReflexiveDual

end NormedSpace

/-! ### Hilbert-space reflexivity, dual symmetry, and Hilbert frame characterization -/

namespace InnerProductSpace

section HilbertReflexivity

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Hilbert-space symmetry of unconditional Schauder frames**: if `(x, ⟪y ·, -⟫)` is an
unconditional Schauder frame of a Hilbert space `H`, then `(y, ⟪x ·, -⟫)` is also an unconditional
Schauder frame of `H`. -/
theorem _root_.NormedSpace.IsUnconditionalSchauderFrame.hilbert_symm {x y : ℕ → H}
    (hf : NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n))) :
    NormedSpace.IsUnconditionalSchauderFrame 𝕜 y (fun n ↦ innerSL 𝕜 (x n)) := by
  have hdual := hf.strongDual_of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
  let e := toDual 𝕜 H
  refine NormedSpace.isUnconditionalSchauderFrame_iff.mpr fun z ↦ ?_
  have hmap : HasSum (fun n ↦ e.symm
      (NormedSpace.inclusionInDoubleDual 𝕜 H (x n) (e z) • innerSL 𝕜 (y n))) (e.symm (e z)) :=
    (hdual.hasSum (e z)).map e.symm.toAddMonoidHom e.symm.continuous
  have he_symm_inner (n : ℕ) : e.symm (innerSL 𝕜 (y n)) = y n :=
    e.symm_apply_eq.mpr (ContinuousLinearMap.ext fun w ↦ by simp [e, toDual_apply_apply])
  have hterm (n : ℕ) :
      e.symm (NormedSpace.inclusionInDoubleDual 𝕜 H (x n) (e z) • innerSL 𝕜 (y n)) =
        innerSL 𝕜 (x n) z • y n := by
    rw [NormedSpace.dual_def, map_smulₛₗ, he_symm_inner]
    change starRingEnd 𝕜 (e z (x n)) • y n = ⟪x n, z⟫_𝕜 • y n
    rw [show e z (x n) = ⟪z, x n⟫_𝕜 from toDual_apply_apply, inner_conj_symm]
  have hsum_congr :
      (fun n ↦ e.symm (NormedSpace.inclusionInDoubleDual 𝕜 H (x n) (e z) • innerSL 𝕜 (y n))) =
        fun n ↦ innerSL 𝕜 (x n) z • y n :=
    funext hterm
  rw [hsum_congr, e.symm_apply_apply] at hmap
  exact hmap

end HilbertReflexivity

section HilbertFrameCharacterization

/-- A nonempty family of vectors has positive infimum of norms iff it is uniformly bounded below by
some `c > 0`. -/
theorem pos_iInf_norm_iff_exists_pos_le {ι E : Type*} [Nonempty ι] [SeminormedAddCommGroup E]
    (v : ι → E) : 0 < ⨅ i, ‖v i‖ ↔ ∃ c > 0, ∀ i, c ≤ ‖v i‖ := by
  have hbdd : BddBelow (Set.range fun i ↦ ‖v i‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  exact ⟨fun h ↦ ⟨⨅ i, ‖v i‖, h, fun i ↦ ciInf_le hbdd i⟩,
    fun ⟨c, hc, hle⟩ ↦ hc.trans_le (le_ciInf hle)⟩

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- If `(x, ⟪y ·, -⟫)` is an unconditional Schauder frame of a Hilbert space `H` and the primal
vectors `x n` satisfy a uniform positive lower norm bound `c ≤ ‖x n‖`, then `y` is a Bessel
family. -/
theorem isBesselFamily_of_isUnconditionalSchauderFrame {x y : ℕ → H}
    (hf : NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n)))
    (hx : ∃ c > 0, ∀ n, c ≤ ‖x n‖) :
    ∃ B : ℝ, IsBesselFamily 𝕜 y B := by
  classical
  obtain ⟨K, hK⟩ := hf.exists_isKunconditionalSchauderFrame
  obtain ⟨c, hc, hcx⟩ := hx
  refine ⟨(K / c) ^ 2, isBesselFamily_iff.mpr ⟨sq_nonneg _, fun z ↦ ?_⟩⟩
  have hfin (F : Finset ℕ) : ∑ n ∈ F, ‖⟪y n, z⟫_𝕜‖ ^ 2 ≤ (K / c) ^ 2 * ‖z‖ ^ 2 := by
    let v : F → H := fun i ↦ ⟪y i, z⟫_𝕜 • x i
    have hexp := TauCeti.expect_norm_sum_units_smul_sq 𝕜 v
    have hupper : 𝔼 ε : F → ℤˣ, ‖∑ i : F, ε i • v i‖ ^ 2 ≤ (K * ‖z‖) ^ 2 := by
      refine Finset.expect_le Finset.univ_nonempty fun ε _ ↦ ?_
      let θ : ℕ → 𝕜 := fun n ↦ if h : n ∈ F then ((ε ⟨n, h⟩ : ℤ) : 𝕜) else 0
      have hθ : ∀ n ∈ F, ‖θ n‖ ≤ 1 := fun n hn ↦ by
        rw [show θ n = ((ε ⟨n, hn⟩ : ℤ) : 𝕜) from dite_eq_left hn]
        rcases Int.units_eq_one_or (ε ⟨n, hn⟩) with h1 | h1 <;> simp [h1]
      have hsum_eq : ∑ i : F, ε i • v i = ∑ n ∈ F, (θ n * innerSL 𝕜 (y n) z) • x n := by
        rw [← Finset.sum_coe_sort F (fun n ↦ (θ n * innerSL 𝕜 (y n) z) • x n)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show θ i.val = ((ε i : ℤ) : 𝕜) from dite_eq_left i.property]
        simp only [v, innerSL_apply_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul 𝕜, smul_smul]
      rw [hsum_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hK.norm_sum_mul_le F z hθ) 2
    have hlower : c ^ 2 * ∑ n ∈ F, ‖⟪y n, z⟫_𝕜‖ ^ 2 ≤ ∑ i : F, ‖v i‖ ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort F (fun n ↦ c ^ 2 * ‖⟪y n, z⟫_𝕜‖ ^ 2)]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [show ‖v i‖ ^ 2 = ‖⟪y i, z⟫_𝕜‖ ^ 2 * ‖x i‖ ^ 2 by simp [v, norm_smul, mul_pow],
        mul_comm (c ^ 2)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc.le (hcx i) 2) (sq_nonneg _)
    have hcomb : c ^ 2 * ∑ n ∈ F, ‖⟪y n, z⟫_𝕜‖ ^ 2 ≤ (K * ‖z‖) ^ 2 :=
      hlower.trans (hexp.symm.trans_le hupper)
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    calc ∑ n ∈ F, ‖⟪y n, z⟫_𝕜‖ ^ 2
        ≤ (K * ‖z‖) ^ 2 / c ^ 2 := (le_div_iff₀' hc2).mpr hcomb
      _ = (K / c) ^ 2 * ‖z‖ ^ 2 := by rw [mul_pow, div_pow, mul_div_right_comm]
  have hs := summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hs, hs.tsum_le_of_sum_le hfin⟩

private lemma exists_isHilbertFrame_left_of_isUnconditionalSchauderFrame {x y : ℕ → H}
    (hf : NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n)))
    (hx : ∃ cx > 0, ∀ n, cx ≤ ‖x n‖) (hy : ∃ cy > 0, ∀ n, cy ≤ ‖y n‖) :
    ∃ A B : ℝ, IsHilbertFrame 𝕜 x A B := by
  obtain ⟨Bx, hBx⟩ := isBesselFamily_of_isUnconditionalSchauderFrame hf.hilbert_symm hy
  obtain ⟨By, hBy⟩ := isBesselFamily_of_isUnconditionalSchauderFrame hf hx
  let K : ℝ := √By + 1
  have hK : 0 < K := by positivity
  refine ⟨K⁻¹ ^ 2, max (K⁻¹ ^ 2) Bx, hBx.isHilbertFrame_of_exists_synthesis_bound hK fun z ↦ ?_⟩
  refine ⟨hBy.analysisCLM z, ?_, ?_⟩
  · have h1 := hBx.hasSum_synthesisCLM (hBy.analysisCLM z)
    have h2 : HasSum (fun n ↦ ⟪y n, z⟫_𝕜 • x n) z := by
      simpa only [innerSL_apply_apply] using hf.hasSum z
    have h3 : HasSum (fun n ↦ (hBy.analysisCLM z n) • x n) z := by
      simpa only [IsBesselFamily.analysisCLM_apply] using h2
    exact h1.unique h3
  · calc ‖hBy.analysisCLM z‖ ≤ ‖hBy.analysisCLM‖ * ‖z‖ := hBy.analysisCLM.le_opNorm z
      _ ≤ √By * ‖z‖ := mul_le_mul_of_nonneg_right hBy.norm_analysisCLM_le (norm_nonneg z)
      _ ≤ K * ‖z‖ := mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg By]) (norm_nonneg z)

/-- If `(x, ⟪y ·, -⟫)` is an unconditional Schauder frame of a Hilbert space `H` and both `x` and
`y` satisfy uniform positive lower norm bounds, then both `x` and `y` are Hilbert frames of `H`. -/
theorem isHilbertFrame_of_isUnconditionalSchauderFrame_of_exists_pos_le {x y : ℕ → H}
    (hf : NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n)))
    (hx : ∃ cx > 0, ∀ n, cx ≤ ‖x n‖) (hy : ∃ cy > 0, ∀ n, cy ≤ ‖y n‖) :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 x A B) ∧ (∃ A B : ℝ, IsHilbertFrame 𝕜 y A B) :=
  ⟨exists_isHilbertFrame_left_of_isUnconditionalSchauderFrame hf hx hy,
    exists_isHilbertFrame_left_of_isUnconditionalSchauderFrame hf.hilbert_symm hy hx⟩

/-- **Unconditional Schauder frames with positive infimum norms are Hilbert frames**: if
`(x, ⟪y ·, -⟫)` is an unconditional Schauder frame of a Hilbert space `H` with `0 < ⨅ n, ‖x n‖`
and `0 < ⨅ n, ‖y n‖`, then both `x` and `y` are Hilbert frames of `H`. -/
theorem isHilbertFrame_of_isUnconditionalSchauderFrame {x y : ℕ → H}
    (hf : NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n)))
    (hx : 0 < ⨅ n, ‖x n‖) (hy : 0 < ⨅ n, ‖y n‖) :
    (∃ A B : ℝ, IsHilbertFrame 𝕜 x A B) ∧ (∃ A B : ℝ, IsHilbertFrame 𝕜 y A B) :=
  isHilbertFrame_of_isUnconditionalSchauderFrame_of_exists_pos_le hf
    ((pos_iInf_norm_iff_exists_pos_le x).mp hx)
    ((pos_iInf_norm_iff_exists_pos_le y).mp hy)

end HilbertFrameCharacterization

end InnerProductSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace NormedSpace

section Witnesses

/-- Positive witness: the canonical coordinate frame on `lp (fun _ : ℕ ↦ 𝕜) 2` is a
`1`-unconditional Schauder frame. -/
theorem isKunconditionalSchauderFrame_lp_two (𝕜 : Type*) [NontriviallyNormedField 𝕜] :
    IsKunconditionalSchauderFrame 𝕜 1
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) := by
  refine ⟨isUnconditionalSchauderFrame_lp_two 𝕜, zero_le_one, fun x θ hθ ↦ ?_⟩
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hxsum : Summable (fun j : ℕ ↦ ‖x j‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable (by rw [h2]; positivity)
  have hmem : Memℓp (fun j : ℕ ↦ θ j * x j) 2 := by
    refine memℓp_gen (hxsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_)
    rw [h2, Real.rpow_two, Real.rpow_two, norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (hθ j)) 2
  let y : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun j ↦ θ j * x j, hmem⟩
  have hy (j : ℕ) : y j = θ j * x j := rfl
  have hy_hasSum : HasSum (fun j : ℕ ↦ (θ j * lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 j x) •
      lp.single (2 : ℝ≥0∞) j (1 : 𝕜)) y := by
    simpa only [lp.evalCLM_apply, ← lp.single_smul, smul_eq_mul, mul_one, hy] using
      lp.hasSum_single (p := 2) (by norm_num) y
  refine ⟨hy_hasSum.summable, ?_⟩
  rw [hy_hasSum.tsum_eq, one_mul]
  exact lp.norm_mono (by norm_num) fun j ↦ by
    rw [hy j, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hθ j)

/-- Negative witness: the zero pair on any nontrivial normed space is not a `K`-unconditional
Schauder frame. -/
theorem not_isKunconditionalSchauderFrame_zero (𝕜 : Type*) {E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Nontrivial E] (K : ℝ) :
    ¬ IsKunconditionalSchauderFrame 𝕜 K (0 : ℕ → E) (0 : ℕ → StrongDual 𝕜 E) := fun hf ↦
  not_isSchauderFrame_zero 𝕜 hf.isUnconditionalSchauderFrame.isSchauderFrame

/-- Sharpness witness: the canonical coordinate frame on `lp (fun _ : ℕ ↦ 𝕜) 2` is not
`K`-unconditional for any `K < 1`. -/
theorem not_isKunconditionalSchauderFrame_lp_two_of_lt_one (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {K : ℝ} (hK : K < 1) :
    ¬ IsKunconditionalSchauderFrame 𝕜 K
      (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : 𝕜))
      (fun n : ℕ ↦ lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 n) := by
  intro hf
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 (1 : 𝕜)
  have hle := hf.norm_sum_le {0} e₀
  have hsum : (∑ j ∈ ({0} : Finset ℕ),
      (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) 2 j e₀) • lp.single (2 : ℝ≥0∞) j (1 : 𝕜)) = e₀ := by
    simp [e₀, lp.evalCLM_apply]
  rw [hsum, lp.norm_single (by norm_num), norm_one] at hle
  linarith

end Witnesses

end NormedSpace

namespace InnerProductSpace

section SharpnessWitness

/-- Sharpness witness for `isHilbertFrame_of_isUnconditionalSchauderFrame`: on
`lp (fun _ : ℕ ↦ 𝕜) 2` (`[RCLike 𝕜]`), the dyadically rescaled pair
`x n = 2ⁿ eₙ`, `y n = 2⁻ⁿ eₙ` is an unconditional Schauder frame satisfying `0 < ⨅ n, ‖x n‖`
and `⨅ n, ‖y n‖ = 0`, yet neither `x` nor `y` is a Hilbert frame. -/
theorem exists_unconditionalSchauderFrame_not_isHilbertFrame_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ x y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      NormedSpace.IsUnconditionalSchauderFrame 𝕜 x (fun n ↦ innerSL 𝕜 (y n)) ∧
      0 < ⨅ n, ‖x n‖ ∧
      (⨅ n, ‖y n‖) = 0 ∧
      (∀ A B : ℝ, ¬ IsHilbertFrame 𝕜 x A B) ∧
      (∀ A B : ℝ, ¬ IsHilbertFrame 𝕜 y A B) := by
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 n (1 : 𝕜)
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ (((2 : ℝ) ^ n : ℝ) : 𝕜) • e n
  let y : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ ((((2 : ℝ) ^ n)⁻¹ : ℝ) : 𝕜) • e n
  have he_norm (n : ℕ) : ‖e n‖ = 1 := by simp [e, lp.norm_single]
  have hx_norm (n : ℕ) : ‖x n‖ = (2 : ℝ) ^ n := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), he_norm, mul_one]
  have hy_norm (n : ℕ) : ‖y n‖ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (by positivity), he_norm, mul_one]
  have hinner_e (n : ℕ) (z : lp (fun _ : ℕ ↦ 𝕜) 2) : ⟪e n, z⟫_𝕜 = z n := by
    simp [e, lp.inner_single_left]
  refine ⟨x, y, ?_, ?_, ?_, ?_, ?_⟩
  · refine NormedSpace.isUnconditionalSchauderFrame_iff.mpr fun z ↦ ?_
    have hterm (n : ℕ) : innerSL 𝕜 (y n) z • x n = lp.single 2 n (z n) := by
      have hpos : ((2 : ℝ) ^ n : ℝ) ≠ 0 := by positivity
      have hinner : innerSL 𝕜 (y n) z = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : 𝕜) * z n := by
        simp [y, hinner_e, RCLike.conj_ofReal]
      rw [hinner, smul_smul, mul_comm _ (z n), mul_assoc, ← RCLike.ofReal_mul,
        inv_mul_cancel₀ hpos, RCLike.ofReal_one, mul_one]
      simp [e, ← lp.single_smul]
    simpa only [hterm] using lp.hasSum_single (p := 2) (by norm_num) z
  · refine (pos_iInf_norm_iff_exists_pos_le x).mpr ⟨1, zero_lt_one, fun n ↦ ?_⟩
    rw [hx_norm n]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  · refine le_antisymm ?_ (Real.iInf_nonneg fun _ ↦ norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    have hbdd : BddBelow (Set.range fun k ↦ ‖y k‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ ε := by
      rw [inv_le_comm₀ (by positivity) hε]
      exact hn.le.trans hpow
    calc ⨅ k, ‖y k‖ ≤ ‖y n‖ := ciInf_le hbdd n
      _ = ((2 : ℝ) ^ n)⁻¹ := hy_norm n
      _ ≤ 0 + ε := by linarith
  · intro A B hf
    obtain ⟨N, hN⟩ := exists_nat_gt B
    have hsum := hf.isBesselFamily.summable (e N)
    have hle := hf.isBesselFamily.tsum_le (e N)
    rw [he_norm N, one_pow, mul_one] at hle
    have hsingle : ‖⟪x N, e N⟫_𝕜‖ ^ 2 ≤ B :=
      (hsum.le_tsum N fun _ _ ↦ sq_nonneg _).trans hle
    have hval : ‖⟪x N, e N⟫_𝕜‖ = (2 : ℝ) ^ N := by
      have h1 : ⟪x N, e N⟫_𝕜 = (((2 : ℝ) ^ N : ℝ) : 𝕜) := by
        simp [x, inner_smul_left, e, RCLike.conj_ofReal]
      rw [h1, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [hval] at hsingle
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  · intro A B hf
    obtain ⟨hA, _, hbound⟩ := isHilbertFrame_iff.mp hf
    obtain ⟨N, hN⟩ := exists_nat_gt A⁻¹
    have hlow := (hbound (e N)).2.1
    rw [he_norm N, one_pow, mul_one] at hlow
    have hsupp : ∀ n : ℕ, n ∉ ({N} : Finset ℕ) → ‖⟪y n, e N⟫_𝕜‖ ^ 2 = 0 := fun n hn ↦ by
      have hne : n ≠ N := by simpa using hn
      simp [y, inner_smul_left, hinner_e, e, lp.single_apply, Pi.single_eq_of_ne hne]
    have htsum : (∑' n : ℕ, ‖⟪y n, e N⟫_𝕜‖ ^ 2) = (((2 : ℝ) ^ N)⁻¹) ^ 2 := by
      rw [tsum_eq_sum hsupp, Finset.sum_singleton]
      have h1 : ⟪y N, e N⟫_𝕜 = ((((2 : ℝ) ^ N)⁻¹ : ℝ) : 𝕜) := by
        simp [y, inner_smul_left, e, RCLike.conj_ofReal]
      rw [h1, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rw [htsum] at hlow
    have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
    have hinv_lt : ((2 : ℝ) ^ N)⁻¹ < A := (inv_lt_comm₀ (by positivity) hA).mpr (hN.trans_le hN_le)
    have hinv_le_one : ((2 : ℝ) ^ N)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    nlinarith [inv_nonneg.mpr (show (0 : ℝ) ≤ (2 : ℝ) ^ N by positivity)]

end SharpnessWitness

end InnerProductSpace
