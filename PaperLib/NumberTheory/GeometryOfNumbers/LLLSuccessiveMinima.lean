module

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLApprox
public import PaperLib.NumberTheory.GeometryOfNumbers.EuclideanMinkowski

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# General-Parameter LLL All-Minima Bounds and Unconditional Reduced Lattice Bases

All-minima approximation bounds for Lovász-reduced lattice bases with arbitrary parameter
`δ ∈ (1/4, 1]` (Lenstra–Lenstra–Lovász 1982, Proposition 1.12), monotone norm-sorting
preservation, and unconditional existence of `δ`-Lovász-reduced `ℤ`-bases achieving the
`α(δ)^((d-1)/2)` all-minima bound for integer matrices and full discrete integer lattices in
`EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Approximation base identity**: `ZLattice.lovaszApproxBase_eq_inv_sub_quarter`,
  `ZLattice.four_thirds_le_lovaszApproxBase`.
- **GSO-to-basis and all-minima bounds**:
  `ZLattice.IsLovaszReduced.norm_sq_le_pow_mul_gsoVec_norm_sq`,
  `ZLattice.IsLovaszReduced.norm_sq_le_pow_mul_max_norm_sq`,
  `ZLattice.IsLovaszReduced.norm_le_rpow_mul_max_norm`.
- **Euclidean successive-minima bounds**:
  `ZLattice.IsLovaszReduced.norm_le_rpow_mul_successiveMin`,
  `ZLattice.IsLovaszReduced.norm_comp_le_rpow_mul_successiveMin_of_monotone`.
- **Unconditional LLL all-minima existence**:
  `Matrix.exists_gl_isLovaszReduced_all_minima`,
  `ZLattice.exists_basis_isLovaszReduced_norm_le_successiveMin`.

## Formalization notes

None.

## References

* Luca Notarnicola, Gabor Wiese, *The Hidden Lattice Problem*, arXiv:2111.05436 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Module

/-! ## Lovász Approximation Base Identity -/

namespace ZLattice

/-- Rewrites `lovaszApproxBase δ = 4 / (4 * δ - 1)` in inverse shifted form `(δ - 1 / 4)⁻¹`. -/
theorem lovaszApproxBase_eq_inv_sub_quarter (δ : ℝ) :
    lovaszApproxBase δ = (δ - 1 / 4)⁻¹ := by
  rw [lovaszApproxBase_def]
  by_cases h : 4 * δ - 1 = 0
  · have h' : δ - 1 / 4 = 0 := by linarith
    rw [h, h', div_zero, inv_zero]
  · have h' : δ - 1 / 4 ≠ 0 := fun hz ↦ h (by linarith)
    field_simp [h, h']

/-- For `1 / 4 < δ ≤ 1`, the Lovász approximation base satisfies `4 / 3 ≤ lovaszApproxBase δ`. -/
theorem four_thirds_le_lovaszApproxBase {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) :
    (4 / 3 : ℝ) ≤ lovaszApproxBase δ := by
  rw [lovaszApproxBase_def, le_div_iff₀ (by linarith)]
  linarith

section AllMinima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ} {δ : ℝ} {b : Fin d → E}

private lemma sum_norm_sq_smul_of_orthogonal {ι : Type*} (s : Finset ι)
    (v : ι → E) (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℝ (v i) (v j) = 0)
    (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, c i ^ 2 * ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real]
    have hinner : inner ℝ (c a • v a) (∑ i ∈ s, c i • v i) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [hv a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne]
      simp
    have hnorm_a : ‖c a • v a‖ ^ 2 = c a ^ 2 * ‖v a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hs := ih fun i hi j hj hij ↦
      hv i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [hinner, mul_zero, add_zero, hnorm_a, hs]

private lemma one_add_quarter_sum_pow_sub_le {c : ℝ} (hc : 4 / 3 ≤ c) (n : ℕ) :
    1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, c ^ (n - k) ≤ c ^ n := by
  have hc0 : 0 ≤ c := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∑ k ∈ Finset.range (n + 1), c ^ (n + 1 - k) =
        c * (∑ k ∈ Finset.range n, c ^ (n - k) + 1) := by
      rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one, mul_add,
        Finset.mul_sum, mul_one]
      have hsub : ∑ x ∈ Finset.range n, c ^ (n + 1 - x) =
          ∑ k ∈ Finset.range n, c * c ^ (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ n := (Finset.mem_range.mp hk).le
        rw [show n + 1 - k = (n - k) + 1 by omega, pow_succ']
      rw [hsub]
    have h_eq : (1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range (n + 1), c ^ (n + 1 - k)) =
        c * (1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, c ^ (n - k)) + (1 - (3 / 4 : ℝ) * c) := by
      rw [hsplit]
      ring
    have htail : 1 - (3 / 4 : ℝ) * c ≤ 0 := by linarith
    calc 1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range (n + 1), c ^ (n + 1 - k)
        = c * (1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, c ^ (n - k)) + (1 - (3 / 4 : ℝ) * c) :=
          h_eq
      _ ≤ c * c ^ n + 0 := add_le_add (mul_le_mul_of_nonneg_left ih hc0) htail
      _ = c ^ (n + 1) := by rw [add_zero, ← pow_succ']

/-- **Gram–Schmidt to basis norm bound**: for a Lovász-reduced family `b : Fin d → E` with
parameter `1/4 < δ ≤ 1`, every basis vector `b j` satisfies
`‖b j‖ ^ 2 ≤ lovaszApproxBase δ ^ j.1 * ‖gsoVec b j‖ ^ 2`. -/
theorem IsLovaszReduced.norm_sq_le_pow_mul_gsoVec_norm_sq
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (j : Fin d) :
    ‖b j‖ ^ 2 ≤ lovaszApproxBase δ ^ j.val * ‖gsoVec b j‖ ^ 2 := by
  set c := lovaszApproxBase δ
  have hc : 4 / 3 ≤ c := four_thirds_le_lovaszApproxBase hδ hδ1
  have hbj : b j = gsoVec b j + ∑ k ∈ Finset.Iio j, gsoMu b j k • gsoVec b k :=
    eq_gsoVec_add_sum b j
  have hsum_ortho :
      ‖∑ k ∈ Finset.Iio j, gsoMu b j k • gsoVec b k‖ ^ 2 =
        ∑ k ∈ Finset.Iio j, gsoMu b j k ^ 2 * ‖gsoVec b k‖ ^ 2 :=
    sum_norm_sq_smul_of_orthogonal (Finset.Iio j) (gsoVec b)
      (fun k₁ _ k₂ _ hne ↦ gsoVec_orthogonal b hne) (gsoMu b j)
  have hinner_zero :
      inner ℝ (gsoVec b j) (∑ k ∈ Finset.Iio j, gsoMu b j k • gsoVec b k) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [inner_smul_right, gsoVec_orthogonal b (Finset.mem_Iio.mp hk).ne', mul_zero]
  have hnorm_eq :
      ‖b j‖ ^ 2 = ‖gsoVec b j‖ ^ 2 + ∑ k ∈ Finset.Iio j, gsoMu b j k ^ 2 * ‖gsoVec b k‖ ^ 2 := by
    conv_lhs => rw [hbj]
    rw [norm_add_sq_real, hinner_zero, mul_zero, add_zero, hsum_ortho]
  have hterm_le : ∀ k ∈ Finset.Iio j,
      gsoMu b j k ^ 2 * ‖gsoVec b k‖ ^ 2 ≤
        (1 / 4 : ℝ) * (c ^ (j.val - k.val) * ‖gsoVec b j‖ ^ 2) := fun k hk ↦ by
    have hkj : k < j := Finset.mem_Iio.mp hk
    have hmu : |gsoMu b j k| ≤ 1 / 2 := ((isSizeReduced_iff b).mp hred.1) j k hkj
    have hmu_sq : gsoMu b j k ^ 2 ≤ 1 / 4 := by
      simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hmu 2).trans (by norm_num)
    have hdecay := hred.gsoVec_norm_sq_le_pow hδ hkj.le
    exact mul_le_mul hmu_sq hdecay (sq_nonneg _) (by norm_num)
  have hsum_Iio_eq :
      ∑ k ∈ Finset.Iio j, c ^ (j.val - k.val) = ∑ k ∈ Finset.range j.val, c ^ (j.val - k) := by
    refine Finset.sum_bij (fun k _ ↦ k.val)
      (fun k hk ↦ Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_Iio.mp hk)))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans j.isLt⟩,
        Finset.mem_Iio.mpr (Finset.mem_range.mp hk), rfl⟩)
      (fun _ _ ↦ rfl)
  calc ‖b j‖ ^ 2
      = ‖gsoVec b j‖ ^ 2 + ∑ k ∈ Finset.Iio j, gsoMu b j k ^ 2 * ‖gsoVec b k‖ ^ 2 := hnorm_eq
    _ ≤ ‖gsoVec b j‖ ^ 2 +
          ∑ k ∈ Finset.Iio j, (1 / 4 : ℝ) * (c ^ (j.val - k.val) * ‖gsoVec b j‖ ^ 2) :=
        add_le_add_right (Finset.sum_le_sum hterm_le) _
    _ = (1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.Iio j, c ^ (j.val - k.val)) * ‖gsoVec b j‖ ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = (1 + (1 / 4 : ℝ) * ∑ k ∈ Finset.range j.val, c ^ (j.val - k)) * ‖gsoVec b j‖ ^ 2 := by
        rw [hsum_Iio_eq]
    _ ≤ c ^ j.val * ‖gsoVec b j‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (one_add_quarter_sum_pow_sub_le hc j.val) (sq_nonneg _)

/-- **All-minima squared norm bound against independent integer combinations**: for a linearly
independent Lovász-reduced family `b : Fin d → E` (`1/4 < δ ≤ 1`), any `j ≤ i : Fin d`, and any
`i.1 + 1` `ℝ`-linearly independent vectors `v r ∈ span ℤ (range b)` with `‖v r‖ ≤ M`,
`‖b j‖ ^ 2 ≤ lovaszApproxBase δ ^ (d - 1) * M ^ 2`. -/
theorem IsLovaszReduced.norm_sq_le_pow_mul_max_norm_sq
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hji : j ≤ i)
    {v : Fin (i.val + 1) → E} (hv : LinearIndependent ℝ v)
    (hvZ : ∀ r, v r ∈ Submodule.span ℤ (Set.range b))
    {M : ℝ} (hvM : ∀ r, ‖v r‖ ≤ M) :
    ‖b j‖ ^ 2 ≤ lovaszApproxBase δ ^ (d - 1) * M ^ 2 := by
  classical
  have hrep : ∀ r : Fin (i.val + 1), ∃ Z : Fin d → ℤ, ∑ k : Fin d, (Z k : ℝ) • b k = v r := by
    intro r
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hvZ r)
    refine ⟨c, ?_⟩
    simpa only [Int.cast_smul_eq_zsmul] using hc
  choose Z hZ using hrep
  have hex : ∃ r : Fin (i.val + 1), ∃ k : Fin d, i ≤ k ∧ Z r k ≠ 0 := by
    by_contra! hall
    have hsub : ∀ r : Fin (i.val + 1), v r ∈ Submodule.span ℝ (b '' Set.Iio i) := fun r ↦ by
      rw [← hZ r]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      by_cases hki : k < i
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hki, rfl⟩)
      · have hzero : Z r k = 0 := hall r k (not_lt.mp hki)
        simp [hzero]
    have hspan_le : Submodule.span ℝ (Set.range v) ≤ Submodule.span ℝ (b '' Set.Iio i) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hsub)
    have hcard : (b '' Set.Iio i).Finite := (Set.toFinite (Set.Iio i)).image b
    have := Module.Finite.span_of_finite ℝ hcard
    have hdim_le : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤
        Module.finrank ℝ (Submodule.span ℝ (b '' Set.Iio i)) :=
      Submodule.finrank_mono hspan_le
    have hdim_v : Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = i.val + 1 := by
      rw [finrank_span_eq_card hv, Fintype.card_fin]
    have hdim_b : Module.finrank ℝ (Submodule.span ℝ (b '' Set.Iio i)) ≤ i.val := by
      have hfin := hcard.fintype
      refine (finrank_span_le_card (R := ℝ) (b '' Set.Iio i)).trans ?_
      have hsub_fin : (b '' Set.Iio i).toFinset ⊆ (Finset.Iio i).image b := by
        intro x hx
        rcases Set.mem_toFinset.mp hx with ⟨k, hk, rfl⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr hk, rfl⟩
      calc (b '' Set.Iio i).toFinset.card ≤ ((Finset.Iio i).image b).card :=
            Finset.card_le_card hsub_fin
        _ ≤ (Finset.Iio i).card := Finset.card_image_le
        _ = i.val := Fin.card_Iio i
    omega
  obtain ⟨r, k₀, hik₀, hk₀_nz⟩ := hex
  let s : Finset (Fin d) := Finset.univ.filter fun k ↦ Z r k ≠ 0
  have hs : s.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_nz⟩⟩
  let k : Fin d := s.max' hs
  have hzk : Z r k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hik : i ≤ k := hik₀.trans (Finset.le_max' s k₀ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ k₀, hk₀_nz⟩))
  have hjk : j ≤ k := hji.trans hik
  have hinner_self : inner ℝ (b k) (gsoVec b k) = ‖gsoVec b k‖ ^ 2 := by
    have h := gsoMu_self hb k
    rwa [gsoMu_def, div_eq_one_iff_eq (gsoVec_norm_sq_pos hb k).ne'] at h
  have hinner_lt : ∀ m : Fin d, m < k → inner ℝ (b m) (gsoVec b k) = 0 := fun m hlt ↦ by
    have h := gsoMu_eq_zero_of_lt b hlt
    rw [gsoMu_def, div_eq_zero_iff] at h
    exact h.resolve_right (gsoVec_norm_sq_pos hb k).ne'
  have hinner : inner ℝ (v r) (gsoVec b k) = (Z r k : ℝ) * ‖gsoVec b k‖ ^ 2 := by
    rw [← hZ r, sum_inner]
    simp only [inner_smul_left, RCLike.conj_to_real]
    rw [Finset.sum_eq_single k]
    · rw [hinner_self]
    · intro m _ hmk
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · rw [hinner_lt m hlt, mul_zero]
      · have hzm : Z r m = 0 := by
          by_contra hne
          exact not_lt_of_ge
            (Finset.le_max' s m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩)) hgt
        rw [hzm, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hnorm_pos : 0 < ‖gsoVec b k‖ := norm_pos_iff.mpr (gsoVec_ne_zero hb k)
  have hnorm_le : ‖gsoVec b k‖ ≤ M := by
    refine (le_of_mul_le_mul_right (by
      calc ‖gsoVec b k‖ * ‖gsoVec b k‖ = 1 * ‖gsoVec b k‖ ^ 2 := by ring
        _ ≤ |(Z r k : ℝ)| * ‖gsoVec b k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Int.one_le_abs hzk) (sq_nonneg _)
        _ = |inner ℝ (v r) (gsoVec b k)| := by
            rw [hinner, abs_mul, abs_of_nonneg (sq_nonneg ‖gsoVec b k‖)]
        _ ≤ ‖v r‖ * ‖gsoVec b k‖ := abs_real_inner_le_norm (v r) (gsoVec b k)) hnorm_pos).trans
      (hvM r)
  have hbj := hred.norm_sq_le_pow_mul_gsoVec_norm_sq hδ hδ1 j
  have hdecay := hred.gsoVec_norm_sq_le_pow hδ hjk
  have hα0 : 0 ≤ lovaszApproxBase δ := (lovaszApproxBase_pos hδ).le
  have hα1 : 1 ≤ lovaszApproxBase δ := one_le_lovaszApproxBase hδ hδ1
  calc ‖b j‖ ^ 2
      ≤ lovaszApproxBase δ ^ j.val * ‖gsoVec b j‖ ^ 2 := hbj
    _ ≤ lovaszApproxBase δ ^ j.val *
          (lovaszApproxBase δ ^ (k.val - j.val) * ‖gsoVec b k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdecay (pow_nonneg hα0 j.val)
    _ = lovaszApproxBase δ ^ k.val * ‖gsoVec b k‖ ^ 2 := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
    _ ≤ lovaszApproxBase δ ^ (d - 1) * M ^ 2 :=
        mul_le_mul (pow_le_pow_right₀ hα1 (Nat.le_sub_one_of_lt k.isLt))
          (pow_le_pow_left₀ hnorm_pos.le hnorm_le 2) (sq_nonneg _) (pow_nonneg hα0 _)

/-- **All-minima norm bound against independent integer combinations**: for a linearly independent
Lovász-reduced family `b : Fin d → E` (`1/4 < δ ≤ 1`), any `j ≤ i : Fin d`, and any `i.1 + 1`
`ℝ`-linearly independent vectors `v r ∈ span ℤ (range b)` with `‖v r‖ ≤ M` (`0 ≤ M`),
`‖b j‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M`. -/
theorem IsLovaszReduced.norm_le_rpow_mul_max_norm
    (hred : IsLovaszReduced δ b) (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    (hb : LinearIndependent ℝ b) {i j : Fin d} (hji : j ≤ i)
    {v : Fin (i.val + 1) → E} (hv : LinearIndependent ℝ v)
    (hvZ : ∀ r, v r ∈ Submodule.span ℤ (Set.range b))
    {M : ℝ} (hM : 0 ≤ M) (hvM : ∀ r, ‖v r‖ ≤ M) :
    ‖b j‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M := by
  have hsq := hred.norm_sq_le_pow_mul_max_norm_sq hδ hδ1 hb hji hv hvZ hvM
  have hα : 0 ≤ lovaszApproxBase δ := (lovaszApproxBase_pos hδ).le
  have hrhs : 0 ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M :=
    mul_nonneg (Real.rpow_nonneg hα _) hM
  have hsq' : ‖b j‖ ^ 2 ≤ (lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2)) 2,
      ← Real.rpow_mul hα]
    have hexp : (((d - 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = ((d - 1 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    exact hsq
  exact (sq_le_sq₀ (norm_nonneg _) hrhs).mp hsq'

end AllMinima

/-! ## Euclidean Successive-Minima Bounds and Unconditional Existence -/

section SuccessiveMinima

/-- **All-minima LLL bound against Euclidean successive minima**: if `b` is a `ℤ`-basis of a full
discrete lattice `L` in `EuclideanSpace ℝ (Fin d)` whose ambient vectors are Lovász-reduced with
parameter `δ ∈ (1/4, 1]`, then for all `j ≤ i : Fin d`,
`‖(b j : EuclideanSpace ℝ (Fin d))‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * λ_i(L)`. -/
theorem IsLovaszReduced.norm_le_rpow_mul_successiveMin {d : ℕ} {δ : ℝ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin d) ℤ L)
    (hred : IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin d))))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) {j i : Fin d} (hji : j ≤ i) :
    ‖(b j : EuclideanSpace ℝ (Fin d))‖ ≤
      lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) *
        ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d)
          ⟨i.val, by rw [finrank_euclideanSpace_fin]; exact i.isLt⟩ := by
  let i' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
    ⟨i.val, by rw [finrank_euclideanSpace_fin]; exact i.isLt⟩
  set lam := ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d) i'
  have hlam : 0 ≤ lam := ZLattice.successiveMin_nonneg L (ConvexBody.euclideanUnitBall d) i'
  obtain ⟨v, hv_li, hvLK⟩ :=
    (ZLattice.successiveMin_le_iff L (ConvexBody.zero_mem_interior_euclideanUnitBall d) hlam).mp
      le_rfl
  have hrange : (fun k : Fin d ↦ (b k : EuclideanSpace ℝ (Fin d))) = ⇑(b.ofZLatticeBasis ℝ L) :=
    funext fun k ↦ (b.ofZLatticeBasis_apply ℝ L k).symm
  have hvZ : ∀ r, v r ∈ Submodule.span ℤ
      (Set.range fun k ↦ (b k : EuclideanSpace ℝ (Fin d))) := fun r ↦ by
    rw [hrange, b.ofZLatticeBasis_span ℝ L]
    exact (hvLK r).1
  have hvM : ∀ r, ‖v r‖ ≤ lam := fun r ↦ by
    have hpos : 0 < lam :=
      ZLattice.successiveMin_pos L (ConvexBody.zero_mem_interior_euclideanUnitBall d) i'
    rw [← ConvexBody.gauge_euclideanUnitBall (v r),
      ConvexBody.gauge_le_iff_mem_smul (ConvexBody.zero_mem_interior_euclideanUnitBall d) hpos]
    exact (hvLK r).2
  have hb_li : LinearIndependent ℝ (fun k ↦ (b k : EuclideanSpace ℝ (Fin d))) := by
    rw [hrange]
    exact (b.ofZLatticeBasis ℝ L).linearIndependent
  exact hred.norm_le_rpow_mul_max_norm hδ hδ1 hb_li hji hv_li hvZ hlam hvM

/-- **Norm-sorted all-minima LLL bound**: if `b` is a Lovász-reduced `ℤ`-basis of `L` with
`1/4 < δ ≤ 1` and `σ` sorts the basis norms into nondecreasing order, then
`‖(b (σ j) : EuclideanSpace ℝ (Fin d))‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * λ_i(L)`
for all `j ≤ i : Fin d`. -/
theorem IsLovaszReduced.norm_comp_le_rpow_mul_successiveMin_of_monotone {d : ℕ} {δ : ℝ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin d) ℤ L)
    (hred : IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin d))))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1)
    {σ : Equiv.Perm (Fin d)}
    (hmono : Monotone fun k ↦ ‖(b (σ k) : EuclideanSpace ℝ (Fin d))‖)
    {j i : Fin d} (hji : j ≤ i) :
    ‖(b (σ j) : EuclideanSpace ℝ (Fin d))‖ ≤
      lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) *
        ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d)
          ⟨i.val, by rw [finrank_euclideanSpace_fin]; exact i.isLt⟩ := by
  let S : Finset (Fin d) := Finset.Ici i
  have hS_card : S.card = d - i.val := Fin.card_Ici i
  have hex : ∃ k ∈ S, σ k ≤ i := by
    by_contra! hall
    have himg : S.image σ ⊆ Finset.Ioi i := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact Finset.mem_Ioi.mpr (hall k hk)
    have hcard := (Finset.card_image_of_injective S σ.injective).symm.trans_le
      ((Finset.card_le_card himg).trans_eq (Fin.card_Ioi i))
    omega
  obtain ⟨k, hkS, hki⟩ := hex
  have hjk : j ≤ k := hji.trans (Finset.mem_Ici.mp hkS)
  exact (hmono hjk).trans (hred.norm_le_rpow_mul_successiveMin L b hδ hδ1 hki)

/-- **Unconditional existence of a `δ`-Lovász-reduced basis satisfying the all-minima Euclidean
successive-minima bound**: for any full discrete integer lattice
`L : Submodule ℤ (EuclideanSpace ℝ (Fin d))` (all entries in `ℤ`) and any `δ ∈ (1/4, 1)`, there
exists a `ℤ`-basis `b` of `L` whose ambient vectors are `IsLovaszReduced δ` and satisfy
`‖(b j : EuclideanSpace ℝ (Fin d))‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * λ_i(L)`
for all `j ≤ i : Fin d`. -/
theorem exists_basis_isLovaszReduced_norm_le_successiveMin {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hZ : ∀ x ∈ L, ∀ k, ∃ z : ℤ, x k = z)
    {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ b : Basis (Fin d) ℤ L,
      IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin d))) ∧
      ∀ j i : Fin d, j ≤ i →
        ‖(b j : EuclideanSpace ℝ (Fin d))‖ ≤
          lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) *
            ZLattice.successiveMin L (ConvexBody.euclideanUnitBall d)
              ⟨i.val, by rw [finrank_euclideanSpace_fin]; exact i.isLt⟩ := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let b₀ : Basis (Fin d) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex (Fintype.equivOfCardEq (by
      rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, finrank_euclideanSpace_fin,
        Fintype.card_fin]))
  choose entry hentry using fun j k ↦ hZ (b₀ j : EuclideanSpace ℝ (Fin d)) (b₀ j).property k
  let B : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun k j ↦ entry j k
  have hBcol : B.colVec = fun j ↦ (b₀ j : EuclideanSpace ℝ (Fin d)) := by
    ext j k
    simp [B, hentry]
  have hBli : LinearIndependent ℝ B.colVec := by
    have hrange : (fun j : Fin d ↦ (b₀ j : EuclideanSpace ℝ (Fin d))) =
        ⇑(b₀.ofZLatticeBasis ℝ L) :=
      funext fun j ↦ (b₀.ofZLatticeBasis_apply ℝ L j).symm
    rw [hBcol, hrange]
    exact (b₀.ofZLatticeBasis ℝ L).linearIndependent
  obtain ⟨U, hUred⟩ := Matrix.exists_gl_isLovaszReduced B hBli hδ1
  let eU : L ≃ₗ[ℤ] L := (Matrix.GeneralLinearGroup.toLin' b₀ U).toLinearEquiv
  let b : Basis (Fin d) ℤ L := b₀.map eU
  have hb_coe : (fun j : Fin d ↦ (b j : EuclideanSpace ℝ (Fin d))) =
      (B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec := by
    ext j k
    have heU_j : eU (b₀ j) = ∑ r : Fin d, (U : Matrix (Fin d) (Fin d) ℤ) r j • b₀ r := by
      change (Matrix.GeneralLinearGroup.toLin' b₀ U).toLinearEquiv (b₀ j) = _
      rw [Matrix.GeneralLinearGroup.toLin'_apply]
      simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Finsupp.single_apply]
    have hb_j : b j = ∑ r : Fin d, (U : Matrix (Fin d) (Fin d) ℤ) r j • b₀ r := by
      simpa [b] using heU_j
    have hsum_coe : (b j : EuclideanSpace ℝ (Fin d)) =
        ∑ r : Fin d, ((U : Matrix (Fin d) (Fin d) ℤ) r j : ℝ) •
          (b₀ r : EuclideanSpace ℝ (Fin d)) := by
      rw [hb_j]
      simp only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul]
    rw [hsum_coe, Matrix.colVec_mul, hBcol]
  have hUred' : IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin d))) := by
    rw [hb_coe]
    exact hUred
  refine ⟨b, hUred', fun j i hji ↦ hUred'.norm_le_rpow_mul_successiveMin L b hδ hδ1.le hji⟩

end SuccessiveMinima

end ZLattice

namespace Matrix
open ZLattice

/-- **Unconditional integer-matrix LLL existence with all-minima bound**: every integer matrix
`B : Matrix (Fin m) (Fin d) ℤ` with linearly independent columns admits a unimodular matrix
`U ∈ GL_d(ℤ)` whose reduced columns `B' = (B * U).colVec` are `δ`-Lovász-reduced and satisfy
`‖B'.colVec j‖ ≤ lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M` whenever `j ≤ i` and `i + 1`
linearly independent vectors in `B.euclideanColLattice` have norm at most `M`. -/
theorem exists_gl_isLovaszReduced_all_minima {m d : ℕ}
    (B : Matrix (Fin m) (Fin d) ℤ) (hB : LinearIndependent ℝ B.colVec)
    {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ U : GL (Fin d) ℤ,
      IsLovaszReduced δ (B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec ∧
      ∀ (i j : Fin d), j ≤ i →
        ∀ (v : Fin (i.val + 1) → EuclideanSpace ℝ (Fin m)) (M : ℝ),
          0 ≤ M → LinearIndependent ℝ v →
          (∀ r, v r ∈ (B.map (Int.cast : ℤ → ℝ)).euclideanColLattice) →
          (∀ r, ‖v r‖ ≤ M) →
          ‖(B * (U : Matrix (Fin d) (Fin d) ℤ)).colVec j‖ ≤
            lovaszApproxBase δ ^ (((d - 1 : ℕ) : ℝ) / 2) * M := by
  obtain ⟨U, hUred⟩ := Matrix.exists_gl_isLovaszReduced B hB hδ1
  let B' := B * (U : Matrix (Fin d) (Fin d) ℤ)
  have hB'li : LinearIndependent ℝ B'.colVec := Matrix.linearIndependent_colVec_mul_gl hB U
  refine ⟨U, hUred, fun i j hji v M hM hv hvB hvM ↦ ?_⟩
  have hcol_span : (B.map (Int.cast : ℤ → ℝ)).euclideanColLattice =
      Submodule.span ℤ (Set.range B'.colVec) := by
    ext x
    rw [Matrix.mem_euclideanColLattice_iff_ofLp_mem_colLattice,
      ← Matrix.colLattice_map_mul_gl_eq B U, Matrix.mem_colLattice_iff_sum,
      Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun z ↦ ?_
    have hsum : ∑ k : Fin d, (z k : ℝ) • ((B'.map (Int.cast : ℤ → ℝ)).col k) =
        WithLp.ofLp (∑ k : Fin d, z k • B'.colVec k) := by
      ext r
      simp [B', colVec_apply, mul_comm, Finset.sum_apply]
    rw [hsum]
    exact ⟨fun h ↦ by ext r; exact congrFun h r, fun h ↦ by rw [h]⟩
  have hvZ : ∀ r, v r ∈ Submodule.span ℤ (Set.range B'.colVec) := fun r ↦ by
    rw [← hcol_span]
    exact hvB r
  exact hUred.norm_le_rpow_mul_max_norm hδ hδ1.le hB'li hji hv hvZ hM hvM

end Matrix
