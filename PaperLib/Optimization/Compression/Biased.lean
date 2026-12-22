/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.TopK
public import Mathlib.Basic.Real.Sign

/-!
# Biased $q$-Deviate, Grouped Sign, and Heavy-Sign Compression Operators

Reusable theory of deterministic biased $q$-deviate compression operators $C : H \to H$ on real
normed and inner product spaces $H$, extending `Optimization.IsDetContractiveCompressor` and
`Optimization.topKApply` with blockwise Grouped Sign and composed Heavy-Sign compressors:

- **Biased $q$-deviate compressors (`Optimization.IsDeviateCompressor`)**: $0 \le q < 1$ and
  $\|C(x) - x\|^2 \le q^2 \|x\|^2$ for all $x \in H$, equivalence with
  `Optimization.IsDetContractiveCompressor C (1 - q ^ 2)`, parameter monotonicity, and identity
  compression ($q = 0$).
- **Top-$K$ energy retention & deviate-compressor bridge**: energy lower bound
  $(r / d)\|x\|^2 \le \|C_{\mathrm{Top}K}(x)\|^2$ (`Optimization.mul_norm_sq_le_norm_topKApply_sq`)
  and `Optimization.isDeviateCompressor_topK` ($q = \sqrt{1 - r / d}$).
- **Grouped Sign compressor (`Optimization.blockSize`, `Optimization.groupedSignApply`)**: maps
  each block $I_g$ of a coordinate partition `grp : ι → κ` to
  $(\|x_{I_g}\|_1 / |I_g|)\,\mathrm{sign}(x_{I_g})$, with Borel measurability and $q$-deviate
  contraction $q = \sqrt{1 - 1 / D}$ where $D \ge \max_g |I_g|$.
- **Heavy-Sign compressor (`Optimization.heavySignApply`)**: composition
  $C_{\mathrm{hv}}(x) = C_s(C_{\mathrm{Top}K}(x))$, exploiting coordinate orthogonality
  $\langle C_s(C_{\mathrm{Top}K}(x)) - C_{\mathrm{Top}K}(x), C_{\mathrm{Top}K}(x) - x\rangle = 0$
  (preserved by $\mathrm{sign}(0) = 0$) to establish Borel measurability and $q$-deviate
  contraction with $q = \sqrt{1 - r / (d \cdot D)}$.
- **Sharpness and counterexample witnesses**: Top-$K$ contraction sharpness and failure of
  contraction under an unzeroed $\pm 1$ sign map.

## Main declarations

- **Biased $q$-deviate predicate & bridges**: `Optimization.IsDeviateCompressor`,
  `Optimization.isDeviateCompressor_def`, `Optimization.isDeviateCompressor_iff`,
  `Optimization.IsDeviateCompressor.nonneg`, `Optimization.IsDeviateCompressor.lt_one`,
  `Optimization.IsDeviateCompressor.norm_sub_sq_le`,
  `Optimization.IsDeviateCompressor.isDetContractiveCompressor`,
  `Optimization.isDeviateCompressor_iff_isDetContractiveCompressor`,
  `Optimization.IsDeviateCompressor.mono`, `Optimization.isDeviateCompressor_id`.
- **Top-$K$ energy & deviate bound**: `Optimization.mul_norm_sq_le_norm_topKApply_sq`,
  `Optimization.isDeviateCompressor_topK`.
- **Grouped Sign compressor**: `Optimization.blockSize`, `Optimization.blockSize_def`,
  `Optimization.blockSize_pos_of_mem`, `Optimization.groupedSignApply`,
  `Optimization.groupedSignApply_def`, `Optimization.groupedSignApply_apply`,
  `Optimization.measurable_groupedSignApply`, `Optimization.norm_groupedSignApply_sub_sq_le`,
  `Optimization.isDeviateCompressor_groupedSign`.
- **Heavy-Sign compressor**: `Optimization.heavySignApply`, `Optimization.heavySignApply_def`,
  `Optimization.heavySignApply_apply`, `Optimization.measurable_heavySignApply`,
  `Optimization.inner_heavySignApply_sub_topKApply_sub`,
  `Optimization.norm_heavySignApply_sub_sq_le`, `Optimization.isDeviateCompressor_heavySign`.
- **Witnesses**: `Optimization.not_isDeviateCompressor_topK_of_lt`,
  `Optimization.exists_unitSign_heavySign_noncontraction`.

## References

* Xiaoyun Li, Ping Li, *Analysis of Error Feedback in Federated Non-Convex Optimization with
  Biased Compression*, arXiv:2211.14292 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory
open scoped RealInnerProductSpace

namespace Optimization

/-! ### General $q$-deviate compressor predicate and contractive bridge -/

section DeviateDef

variable {H : Type*} [NormedAddCommGroup H]

/-- A deterministic operator $C : H \to H$ is a biased $q$-deviate compressor if $0 \le q < 1$
and $\|C(x) - x\|^2 \le q^2 \|x\|^2$ for every $x \in H$. -/
def IsDeviateCompressor (C : H → H) (q : ℝ) : Prop :=
  0 ≤ q ∧ q < 1 ∧ ∀ x : H, ‖C x - x‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2

/-- Definitional unfolding of `Optimization.IsDeviateCompressor`. -/
theorem isDeviateCompressor_def (C : H → H) (q : ℝ) :
    IsDeviateCompressor C q = (0 ≤ q ∧ q < 1 ∧ ∀ x : H, ‖C x - x‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2) := by
  rfl

/-- Characterization of `Optimization.IsDeviateCompressor`. -/
theorem isDeviateCompressor_iff {C : H → H} {q : ℝ} :
    IsDeviateCompressor C q ↔ 0 ≤ q ∧ q < 1 ∧ ∀ x : H, ‖C x - x‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2 :=
  Iff.rfl

variable {C : H → H} {q : ℝ}

/-- Nonnegativity of the deviation parameter $q$. -/
theorem IsDeviateCompressor.nonneg (hC : IsDeviateCompressor C q) : 0 ≤ q :=
  hC.1

/-- Strict sub-unit bound $q < 1$ of the deviation parameter. -/
theorem IsDeviateCompressor.lt_one (hC : IsDeviateCompressor C q) : q < 1 :=
  hC.2.1

/-- Contraction bound $\|C(x) - x\|^2 \le q^2 \|x\|^2$. -/
theorem IsDeviateCompressor.norm_sub_sq_le (hC : IsDeviateCompressor C q) (x : H) :
    ‖C x - x‖ ^ 2 ≤ q ^ 2 * ‖x‖ ^ 2 :=
  hC.2.2 x

/-- Every biased $q$-deviate compressor is a deterministic $(1 - q^2)$-contractive compressor. -/
theorem IsDeviateCompressor.isDetContractiveCompressor (hC : IsDeviateCompressor C q) :
    IsDetContractiveCompressor C (1 - q ^ 2) := fun x ↦ by
  simpa using hC.norm_sub_sq_le x

/-- Equivalence between `Optimization.IsDeviateCompressor C q` and
`Optimization.IsDetContractiveCompressor C (1 - q ^ 2)` for $0 \le q < 1$. -/
theorem isDeviateCompressor_iff_isDetContractiveCompressor :
    IsDeviateCompressor C q ↔ 0 ≤ q ∧ q < 1 ∧ IsDetContractiveCompressor C (1 - q ^ 2) := by
  simp [isDeviateCompressor_iff, isDetContractiveCompressor_iff]

/-- Monotonicity of `IsDeviateCompressor` in $q \le q' < 1$. -/
theorem IsDeviateCompressor.mono {q' : ℝ} (hC : IsDeviateCompressor C q)
    (hqq' : q ≤ q') (hq' : q' < 1) :
    IsDeviateCompressor C q' := by
  refine ⟨hC.nonneg.trans hqq', hq', fun x ↦ ?_⟩
  have hsq : q ^ 2 ≤ q' ^ 2 := sq_le_sq' (by linarith [hC.nonneg]) hqq'
  exact (hC.norm_sub_sq_le x).trans (mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖x‖))

/-- The identity map is a $0$-deviate compressor on any normed additive commutative group. -/
theorem isDeviateCompressor_id : IsDeviateCompressor (id : H → H) 0 := by
  simp [isDeviateCompressor_iff]

end DeviateDef

/-! ### Top-K energy lower bound and deviate-compressor bridge -/

section TopKBridge

/-- Energy lower bound for `Optimization.topKApply`: when `r ≤ Fintype.card ι`,
$(r / d)\|x\|^2 \le \|C_{\mathrm{Top}K}(x)\|^2$. -/
theorem mul_norm_sq_le_norm_topKApply_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr : r ≤ Fintype.card ι) (x : EuclideanSpace ℝ ι) :
    ((r : ℝ) / Fintype.card ι) * ‖x‖ ^ 2 ≤ ‖topKApply ι r x‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd0 | hd_pos
  · have hr0 : r = 0 := by omega
    subst hr0
    simp
  · have hpyth := norm_topKApply_sq_add_norm_sub_sq ι r x
    have hsub := norm_topKApply_sub_sq_le_div hd_pos hr x
    linarith

/-- `Optimization.topKApply ι r` is an `Optimization.IsDeviateCompressor` with
$q = \sqrt{1 - r / d}$ whenever `1 ≤ r ≤ Fintype.card ι`. -/
theorem isDeviateCompressor_topK {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (hr_pos : 1 ≤ r) (hr : r ≤ Fintype.card ι) :
    IsDeviateCompressor (topKApply ι r) (Real.sqrt (1 - (r : ℝ) / Fintype.card ι)) := by
  have hd_nat : 1 ≤ Fintype.card ι := hr_pos.trans hr
  have hd_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hd_nat
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have hle_one : (r : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hr)
  have hsub_nn : 0 ≤ 1 - (r : ℝ) / Fintype.card ι := sub_nonneg.mpr hle_one
  have hsub_lt : 1 - (r : ℝ) / Fintype.card ι < 1 := by
    linarith [div_pos hr_real hd_pos]
  rw [isDeviateCompressor_iff]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hsub_lt), fun x ↦ ?_⟩
  rw [Real.sq_sqrt hsub_nn]
  exact norm_topKApply_sub_sq_le_div hd_nat hr x

end TopKBridge

/-! ### Grouped Sign and Heavy-Sign compressors -/

section GroupedSign

/-- Cardinality of the coordinate block assigned to group `g : κ` under partition map
`grp : ι → κ`. -/
def blockSize {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ) (g : κ) : ℕ :=
  (Finset.univ.filter fun j : ι ↦ grp j = g).card

/-- Definitional unfolding of `Optimization.blockSize`. -/
theorem blockSize_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ) (g : κ) :
    blockSize grp g = (Finset.univ.filter fun j : ι ↦ grp j = g).card := by
  rfl

/-- Any group `grp j` containing coordinate `j : ι` has strictly positive block size. -/
theorem blockSize_pos_of_mem {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ) (j : ι) :
    0 < blockSize grp (grp j) :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩

/-- Grouped Sign compressor on `EuclideanSpace ℝ ι` partitioned by `grp : ι → κ`: maps each
coordinate `j` in block `g = grp j` to
`((∑ l ∈ I_g, |x l|) / |I_g|) * Real.sign (x j)`. -/
noncomputable def groupedSignApply {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun j ↦
    ((∑ l ∈ Finset.univ.filter (fun l : ι ↦ grp l = grp j), |x l|) /
      (blockSize grp (grp j) : ℝ)) * Real.sign (x j)

/-- Definitional unfolding of `Optimization.groupedSignApply`. -/
theorem groupedSignApply_def {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ)
    (x : EuclideanSpace ℝ ι) :
    groupedSignApply grp x =
      WithLp.toLp 2 fun j ↦
        ((∑ l ∈ Finset.univ.filter (fun l : ι ↦ grp l = grp j), |x l|) /
          (blockSize grp (grp j) : ℝ)) * Real.sign (x j) := by
  rfl

/-- Coordinatewise evaluation of `Optimization.groupedSignApply`. -/
@[simp, grind =]
theorem groupedSignApply_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ] (grp : ι → κ)
    (x : EuclideanSpace ℝ ι) (j : ι) :
    groupedSignApply grp x j =
      ((∑ l ∈ Finset.univ.filter (fun l : ι ↦ grp l = grp j), |x l|) /
        (blockSize grp (grp j) : ℝ)) * Real.sign (x j) := by
  rfl

private lemma measurable_euclideanSpace_iff {α ι : Type*} [MeasurableSpace α]
    (φ : α → EuclideanSpace ℝ ι) :
    Measurable φ ↔ ∀ j : ι, Measurable (fun a ↦ φ a j) := by
  constructor
  · intro hφ j
    exact (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hφ)
  · intro hcoord
    have heq : φ = fun a ↦ WithLp.toLp 2 (fun j ↦ φ a j) := by
      ext a j
      rfl
    rw [heq]
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr hcoord)

/-- Borel measurability of `Optimization.groupedSignApply` on `EuclideanSpace ℝ ι`. -/
theorem measurable_groupedSignApply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (grp : ι → κ) :
    Measurable (groupedSignApply grp) := by
  rw [measurable_euclideanSpace_iff]
  intro j
  simp_rw [groupedSignApply_apply]
  have hcoord : ∀ l : ι, Measurable (fun x : EuclideanSpace ℝ ι ↦ x l) := fun l ↦
    (measurable_pi_apply l).comp (WithLp.measurable_ofLp 2 (ι → ℝ))
  have hsum :
      Measurable (fun x : EuclideanSpace ℝ ι ↦
        ∑ l ∈ Finset.univ.filter (fun l : ι ↦ grp l = grp j), |x l|) :=
    Finset.measurable_sum _ fun l _ ↦ continuous_abs.measurable.comp (hcoord l)
  have hsign : Measurable Real.sign := by
    have hsign_eq : Real.sign = fun r : ℝ ↦ if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0 := by
      ext r
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · simp [Real.sign_of_neg hr, hr, not_lt.mpr hr.le]
      · simp
      · simp [Real.sign_of_pos hr, hr]
    rw [hsign_eq]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const)
  exact (hsum.div_const _).mul (hsign.comp (hcoord j))

private lemma sign_sq_le_one (r : ℝ) : (Real.sign r) ^ 2 ≤ 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

private lemma sum_block_groupedSign_sub_sq_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (grp : ι → κ) (x : EuclideanSpace ℝ ι) (g : κ) :
    ∑ j ∈ Finset.univ.filter (fun j : ι ↦ grp j = g), (groupedSignApply grp x j - x j) ^ 2 ≤
      (1 - (blockSize grp g : ℝ)⁻¹) *
        ∑ j ∈ Finset.univ.filter (fun j : ι ↦ grp j = g), (x j) ^ 2 := by
  let I := Finset.univ.filter (fun j : ι ↦ grp j = g)
  rcases Finset.eq_empty_or_nonempty I with hI | ⟨j₀, hj₀⟩
  · simp [I, hI]
  · have hdg_pos : (0 : ℝ) < blockSize grp g := by
      exact_mod_cast (Finset.card_pos.mpr ⟨j₀, hj₀⟩ : 0 < I.card)
    let S : ℝ := ∑ l ∈ I, |x l|
    have hcoord : ∀ j ∈ I,
        (groupedSignApply grp x j - x j) ^ 2 ≤
          (x j) ^ 2 + (S / (blockSize grp g : ℝ)) ^ 2 -
            2 * (S / (blockSize grp g : ℝ)) * |x j| := by
      intro j hj
      have hjg : grp j = g := (Finset.mem_filter.mp hj).2
      have hval : groupedSignApply grp x j = (S / (blockSize grp g : ℝ)) * Real.sign (x j) := by
        rw [groupedSignApply_apply, hjg]
      rw [hval]
      have hsq :
          ((S / (blockSize grp g : ℝ)) * Real.sign (x j) - x j) ^ 2 =
            (x j) ^ 2 + (S / (blockSize grp g : ℝ)) ^ 2 * (Real.sign (x j)) ^ 2 -
              2 * (S / (blockSize grp g : ℝ)) * (Real.sign (x j) * x j) := by
        ring
      rw [hsq, sign_mul_self_eq_abs]
      have h1 :
          (S / (blockSize grp g : ℝ)) ^ 2 * (Real.sign (x j)) ^ 2 ≤
            (S / (blockSize grp g : ℝ)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (sign_sq_le_one (x j)) (sq_nonneg _)
      linarith
    have hsum1 :
        ∑ j ∈ I, (groupedSignApply grp x j - x j) ^ 2 ≤
          ∑ j ∈ I, (x j) ^ 2 - S ^ 2 / (blockSize grp g : ℝ) := by
      calc
        ∑ j ∈ I, (groupedSignApply grp x j - x j) ^ 2
          ≤ ∑ j ∈ I, ((x j) ^ 2 + (S / (blockSize grp g : ℝ)) ^ 2 -
              2 * (S / (blockSize grp g : ℝ)) * |x j|) := Finset.sum_le_sum hcoord
        _ = (∑ j ∈ I, (x j) ^ 2) + (I.card : ℝ) * (S / (blockSize grp g : ℝ)) ^ 2 -
              2 * (S / (blockSize grp g : ℝ)) * S := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              nsmul_eq_mul, ← Finset.mul_sum]
            rfl
        _ = (∑ j ∈ I, (x j) ^ 2) - S ^ 2 / (blockSize grp g : ℝ) := by
            have hcard_eq : (I.card : ℝ) = blockSize grp g := by
              simp [I, blockSize_def]
            rw [hcard_eq]
            field_simp [hdg_pos.ne']
            ring
    have hl1_l2 : ∑ j ∈ I, (x j) ^ 2 ≤ S ^ 2 := by
      have hsq_eq : ∑ j ∈ I, (x j) ^ 2 = ∑ j ∈ I, |x j| ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ (sq_abs (x j)).symm
      rw [hsq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg (x j)
    have hdiv_le :
        (blockSize grp g : ℝ)⁻¹ * ∑ j ∈ I, (x j) ^ 2 ≤ S ^ 2 / (blockSize grp g : ℝ) := by
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hl1_l2 hdg_pos.le
    calc
      ∑ j ∈ I, (groupedSignApply grp x j - x j) ^ 2
        ≤ ∑ j ∈ I, (x j) ^ 2 - S ^ 2 / (blockSize grp g : ℝ) := hsum1
      _ ≤ ∑ j ∈ I, (x j) ^ 2 - (blockSize grp g : ℝ)⁻¹ * ∑ j ∈ I, (x j) ^ 2 := by linarith
      _ = (1 - (blockSize grp g : ℝ)⁻¹) * ∑ j ∈ I, (x j) ^ 2 := by ring

private lemma sum_fiberwise_image {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (grp : ι → κ) (f : ι → ℝ) :
    ∑ g ∈ Finset.univ.image grp,
      ∑ j ∈ Finset.univ.filter (fun j : ι ↦ grp j = g), f j = ∑ j : ι, f j :=
  Finset.sum_fiberwise_of_maps_to (fun _ hj ↦ Finset.mem_image_of_mem grp hj) f

/-- Contraction bound for `Optimization.groupedSignApply`: if every group block has cardinality at
most `D` (with `1 ≤ D`), then
$\|\mathcal{C}_s(x) - x\|^2 \le (1 - 1 / D)\|x\|^2$. -/
theorem norm_groupedSignApply_sub_sq_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (grp : ι → κ) {D : ℕ} (hD_pos : 1 ≤ D) (hD : ∀ g : κ, blockSize grp g ≤ D)
    (x : EuclideanSpace ℝ ι) :
    ‖groupedSignApply grp x - x‖ ^ 2 ≤ (1 - (D : ℝ)⁻¹) * ‖x‖ ^ 2 := by
  have _ : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp_rw [PiLp.sub_apply]
  rw [← sum_fiberwise_image grp (fun j ↦ (groupedSignApply grp x j - x j) ^ 2),
    ← sum_fiberwise_image grp (fun j ↦ (x j) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  refine (sum_block_groupedSign_sub_sq_le grp x g).trans ?_
  rcases Nat.eq_zero_or_pos (blockSize grp g) with hg0 | hg_pos
  · have hemp : Finset.univ.filter (fun j : ι ↦ grp j = g) = ∅ :=
      Finset.card_eq_zero.mp hg0
    simp [hemp]
  · have hg_real : (0 : ℝ) < blockSize grp g := Nat.cast_pos.mpr hg_pos
    have hcoeff : 1 - (blockSize grp g : ℝ)⁻¹ ≤ 1 - (D : ℝ)⁻¹ := by
      have hle : (blockSize grp g : ℝ) ≤ D := by exact_mod_cast hD g
      linarith [inv_anti₀ hg_real hle]
    exact mul_le_mul_of_nonneg_right hcoeff
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `Optimization.groupedSignApply grp` is an `Optimization.IsDeviateCompressor` with
$q = \sqrt{1 - 1 / D}$ whenever `1 ≤ D` and every group has size at most `D`. -/
theorem isDeviateCompressor_groupedSign {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (grp : ι → κ) {D : ℕ} (hD_pos : 1 ≤ D) (hD : ∀ g : κ, blockSize grp g ≤ D) :
    IsDeviateCompressor (groupedSignApply grp) (Real.sqrt (1 - (D : ℝ)⁻¹)) := by
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hle_one : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD_pos)
  have hsub_nn : 0 ≤ 1 - (D : ℝ)⁻¹ := sub_nonneg.mpr hle_one
  have hsub_lt : 1 - (D : ℝ)⁻¹ < 1 := by linarith [inv_pos.mpr hD_real]
  rw [isDeviateCompressor_iff]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hsub_lt), fun x ↦ ?_⟩
  rw [Real.sq_sqrt hsub_nn]
  exact norm_groupedSignApply_sub_sq_le grp hD_pos hD x

/-- Heavy-Sign compressor on `EuclideanSpace ℝ ι`: composition
$\mathcal{C}_{\mathrm{hv}}(x) = \mathcal{C}_s(\mathcal{C}_{\mathrm{Top}K}(x))$ of Grouped Sign
after Top-$K$. -/
noncomputable def heavySignApply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (grp : ι → κ) (r : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  groupedSignApply grp (topKApply ι r x)

/-- Definitional unfolding of `Optimization.heavySignApply`. -/
theorem heavySignApply_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (grp : ι → κ) (r : ℕ) (x : EuclideanSpace ℝ ι) :
    heavySignApply grp r x = groupedSignApply grp (topKApply ι r x) := by
  rfl

/-- Coordinatewise evaluation of `Optimization.heavySignApply`. -/
@[simp, grind =]
theorem heavySignApply_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (grp : ι → κ) (r : ℕ) (x : EuclideanSpace ℝ ι) (j : ι) :
    heavySignApply grp r x j =
      ((∑ l ∈ Finset.univ.filter (fun l : ι ↦ grp l = grp j), |topKApply ι r x l|) /
        (blockSize grp (grp j) : ℝ)) * Real.sign (topKApply ι r x j) := by
  rfl

/-- Borel measurability of `Optimization.heavySignApply` on `EuclideanSpace ℝ ι`. -/
theorem measurable_heavySignApply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (grp : ι → κ) (r : ℕ) :
    Measurable (heavySignApply grp r) :=
  (measurable_groupedSignApply grp).comp (measurable_topKApply ι r)

/-- Orthogonality of the Heavy-Sign residual
$\mathcal{C}_s(\mathcal{C}_{\mathrm{Top}K}(x)) - \mathcal{C}_{\mathrm{Top}K}(x)$ to the Top-$K$
residual $\mathcal{C}_{\mathrm{Top}K}(x) - x$. -/
theorem inner_heavySignApply_sub_topKApply_sub {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (grp : ι → κ) (r : ℕ) (x : EuclideanSpace ℝ ι) :
    ⟪heavySignApply grp r x - topKApply ι r x, topKApply ι r x - x⟫ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, heavySignApply_apply,
    topKApply_apply]
  by_cases hj : j ∈ topKSupport ι r x <;> simp [hj]

/-- Contraction bound for `Optimization.heavySignApply`:
$\|\mathcal{C}_{\mathrm{hv}}(x) - x\|^2 \le (1 - r / (d \cdot D))\|x\|^2$. -/
theorem norm_heavySignApply_sub_sq_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (grp : ι → κ) {r D : ℕ} (hr : r ≤ Fintype.card ι) (hD_pos : 1 ≤ D)
    (hD : ∀ g : κ, blockSize grp g ≤ D) (x : EuclideanSpace ℝ ι) :
    ‖heavySignApply grp r x - x‖ ^ 2 ≤
      (1 - (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ))) * ‖x‖ ^ 2 := by
  let y := topKApply ι r x
  have hpyth1 : ‖heavySignApply grp r x - x‖ ^ 2 =
      ‖heavySignApply grp r x - y‖ ^ 2 + ‖y - x‖ ^ 2 := by
    have hsplit : heavySignApply grp r x - x = (heavySignApply grp r x - y) + (y - x) := by abel
    rw [hsplit, norm_add_sq_real, inner_heavySignApply_sub_topKApply_sub, mul_zero, add_zero]
  have hsign : ‖heavySignApply grp r x - y‖ ^ 2 ≤ (1 - (D : ℝ)⁻¹) * ‖y‖ ^ 2 := by
    rw [heavySignApply_def]
    exact norm_groupedSignApply_sub_sq_le grp hD_pos hD y
  have hpyth2 : ‖y‖ ^ 2 + ‖y - x‖ ^ 2 = ‖x‖ ^ 2 := norm_topKApply_sq_add_norm_sub_sq ι r x
  have henergy : ((r : ℝ) / Fintype.card ι) * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 :=
    mul_norm_sq_le_norm_topKApply_sq hr x
  have hD_pos_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hmul_energy :
      ((r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ))) * ‖x‖ ^ 2 ≤ (D : ℝ)⁻¹ * ‖y‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left henergy (inv_nonneg.mpr hD_pos_real.le)
    refine h1.trans_eq' ?_
    ring
  calc
    ‖heavySignApply grp r x - x‖ ^ 2
      = ‖heavySignApply grp r x - y‖ ^ 2 + ‖y - x‖ ^ 2 := hpyth1
    _ ≤ (1 - (D : ℝ)⁻¹) * ‖y‖ ^ 2 + ‖y - x‖ ^ 2 := by linarith
    _ = ‖x‖ ^ 2 - (D : ℝ)⁻¹ * ‖y‖ ^ 2 := by linarith
    _ ≤ ‖x‖ ^ 2 - ((r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ))) * ‖x‖ ^ 2 := by linarith
    _ = (1 - (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ))) * ‖x‖ ^ 2 := by ring

/-- `Optimization.heavySignApply grp r` is an `Optimization.IsDeviateCompressor` with
$q = \sqrt{1 - r / (d \cdot D)}$ whenever `1 ≤ r ≤ Fintype.card ι`, `1 ≤ D`, and every group has
size at most `D`. -/
theorem isDeviateCompressor_heavySign {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (grp : ι → κ) {r D : ℕ} (hr_pos : 1 ≤ r) (hr : r ≤ Fintype.card ι)
    (hD_pos : 1 ≤ D) (hD : ∀ g : κ, blockSize grp g ≤ D) :
    IsDeviateCompressor (heavySignApply grp r)
      (Real.sqrt (1 - (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ)))) := by
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr (hr_pos.trans hr)
  have hD_real : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  have hr_real : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  have h1 : (r : ℝ) / Fintype.card ι ≤ 1 := (div_le_one hd_pos).mpr (by exact_mod_cast hr)
  have h2 : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hD_pos)
  have hle_one : (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ)) ≤ 1 := by
    rw [show (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ)) =
      ((r : ℝ) / Fintype.card ι) * (D : ℝ)⁻¹ by ring]
    exact (mul_le_of_le_one_right (div_nonneg hr_real.le hd_pos.le) h2).trans h1
  have hsub_nn : 0 ≤ 1 - (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ)) := sub_nonneg.mpr hle_one
  have hsub_lt : 1 - (r : ℝ) / ((Fintype.card ι : ℝ) * (D : ℝ)) < 1 := by
    linarith [div_pos hr_real (mul_pos hd_pos hD_real)]
  rw [isDeviateCompressor_iff]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).mpr (by simpa using hsub_lt), fun x ↦ ?_⟩
  rw [Real.sq_sqrt hsub_nn]
  exact norm_heavySignApply_sub_sq_le grp hr hD_pos hD x

end GroupedSign

/-! ### Sharpness and counterexample witnesses -/

section Witnesses

/-- Sharpness witness for Top-$K$: on `Fin 4` with `r = 1`, `topKApply (Fin 4) 1` fails
`IsDeviateCompressor` for every `q < Real.sqrt (3 / 4)`. -/
theorem not_isDeviateCompressor_topK_of_lt {q : ℝ} (hq : q < Real.sqrt (3 / 4)) :
    ¬ IsDeviateCompressor (topKApply (Fin 4) 1) q := by
  intro hC
  have hgt : ((1 : ℕ) : ℝ) / (4 : ℝ) < 1 - q ^ 2 := by
    have hlt_abs : |q| < |Real.sqrt (3 / 4)| := by
      rwa [abs_of_nonneg hC.nonneg, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq := sq_lt_sq.mpr hlt_abs
    rw [Real.sq_sqrt (by norm_num)] at hsq
    linarith
  exact not_topKApply_contraction_of_gt (d := 4) (K := 1) (by decide) (by decide) hgt
    hC.isDetContractiveCompressor

/-- Non-contraction counterexample for unzeroed $\pm 1$-sign Heavy-Sign: when $\mathrm{sign}(0)$
is replaced by $+1$ (`fun t ↦ if t < 0 then -1 else 1`), composing Grouped Sign after Top-1 on
$x = (1, -9/10, -9/10, -9/10) \in \mathbb{R}^4$ strictly expands the residual norm
$\|\widetilde{\mathcal{C}}_{\mathrm{hv}}(x) - x\|^2 = \frac{453}{100} > \frac{343}{100} = \|x\|^2$,
violating `IsDeviateCompressor` for every $q \in \mathbb{R}$. -/
theorem exists_unitSign_heavySign_noncontraction :
    ∀ q : ℝ, ¬ IsDeviateCompressor
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ WithLp.toLp 2 fun j ↦
        ((∑ l : Fin 4, |topKApply (Fin 4) 1 x l|) / 4) *
          (if topKApply (Fin 4) 1 x j < 0 then (-1 : ℝ) else 1)) q := by
  intro q hC
  let badHeavySign : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
    fun x ↦ WithLp.toLp 2 fun j ↦
      ((∑ l : Fin 4, |topKApply (Fin 4) 1 x l|) / 4) *
        (if topKApply (Fin 4) 1 x j < 0 then (-1 : ℝ) else 1)
  change IsDeviateCompressor badHeavySign q at hC
  let x : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 (fun j : Fin 4 ↦ if j = 0 then (1 : ℝ) else -(9 / 10 : ℝ))
  have hmem0 : (0 : Fin 4) ∈ topKSupport (Fin 4) 1 x := by
    by_contra h0
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (by rw [card_topKSupport]; norm_num : 0 < (topKSupport (Fin 4) 1 x).card)
    have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
    have hle0 := abs_le_abs_of_mem_topKSupport hi h0
    simp [x, hi0] at hle0
    norm_num at hle0
  have hsupp : topKSupport (Fin 4) 1 x = {0} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem0, fun j hj ↦ ?_⟩
    by_contra hj0
    have hcard : ({0, j} : Finset (Fin 4)).card ≤ (topKSupport (Fin 4) 1 x).card :=
      Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hmem0, Finset.singleton_subset_iff.mpr hj⟩)
    rw [Finset.card_pair (Ne.symm hj0), card_topKSupport] at hcard
    norm_num at hcard
  have hy_val : ∀ j : Fin 4, topKApply (Fin 4) 1 x j = if j = 0 then (1 : ℝ) else 0 := by
    intro j
    rw [topKApply_apply, hsupp]
    by_cases hj : j = 0 <;> simp [x, hj]
  have hsum_abs : ∑ l : Fin 4, |topKApply (Fin 4) 1 x l| = 1 := by
    simp_rw [hy_val]
    norm_num [Fin.sum_univ_four]
  have hbad_val : ∀ j : Fin 4, badHeavySign x j = 1 / 4 := by
    intro j
    dsimp only [badHeavySign]
    rw [hsum_abs, hy_val]
    by_cases hj : j = 0 <;> simp [hj]
  have hx_sq : ‖x‖ ^ 2 = 343 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [x, Fin.sum_univ_four]
  have hsub_sq : ‖badHeavySign x - x‖ ^ 2 = 453 / 100 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [PiLp.sub_apply, hbad_val]
    norm_num [x, Fin.sum_univ_four]
  have hle := hC.norm_sub_sq_le x
  rw [hsub_sq, hx_sq] at hle
  have hq_sq : q ^ 2 < 1 := by
    nlinarith [hC.nonneg, hC.lt_one]
  linarith

end Witnesses

end Optimization
