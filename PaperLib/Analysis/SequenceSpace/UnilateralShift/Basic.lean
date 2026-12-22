/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.FrechetShift
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Unilateral Weighted Shifts on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)`

Canonical Fréchet sequence space and unilateral basis instances on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)`,
consecutive weight products `SequenceSpace.blockProd`, continuous unilateral weighted backward
shifts `B_w` with exact continuity and surjectivity characterizations, weighted right-inverse
forward shifts `S_w` with iterate formulas and disjoint-support norm bounds, and concrete sharpness
witnesses.

## Main declarations

* `SequenceSpace.instIsFrechetSequenceSpaceC0Nat`, `SequenceSpace.instHasCanonicalBasisNatC0`,
  `SequenceSpace.separableSpace_c0_nat`, `SequenceSpace.instSeparableSpaceC0Nat`,
  `SequenceSpace.instIsFrechetSequenceSpaceLpNat`, `SequenceSpace.hasCanonicalBasisNatLp`,
  `SequenceSpace.separableSpace_lp_nat`, `SequenceSpace.lp_nat_nontrivial`.
* `SequenceSpace.blockProd` and its product-splitting, monotonicity, and positivity API.
* `SequenceSpace.isUniBackwardInv_c0_iff`, `SequenceSpace.exists_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.c0UniBackwardShiftCLM`, `SequenceSpace.c0UniForwardShiftCLM`,
  `SequenceSpace.surjective_c0UniBackwardShiftCLM_iff`,
  `SequenceSpace.norm_c0UniForwardShiftCLM_pow_le_add_ker`,
  `SequenceSpace.norm_c0UniForwardShiftCLM_pow_apply_le`.
* `SequenceSpace.isUniBackwardInv_lp_iff`, `SequenceSpace.exists_lpUniBackwardShiftCLM_iff`,
  `SequenceSpace.lpUniBackwardShiftCLM`, `SequenceSpace.lpUniForwardShiftCLM`,
  `SequenceSpace.surjective_lpUniBackwardShiftCLM_iff`,
  `SequenceSpace.norm_lpUniForwardShiftCLM_pow_le_add_ker`,
  `SequenceSpace.norm_lpUniForwardShiftCLM_pow_apply_le`.

## References

* Martin Liu, David Walmsley, James Xue, *Ultra hypercyclicity and its connections to mixing
  properties*, arXiv:2312.02899 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal Uniformity ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Unilateral Fréchet Sequence Space & Basis Instances -/

private theorem separableSpace_rcLike (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace 𝕜 := by
  let φ : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hcont : Continuous φ := (RCLike.continuous_ofReal.comp continuous_fst).add
    ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hrange : Set.range φ = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hrange]
  exact TopologicalSpace.isSeparable_range hcont

section C0NatInstances

/-- Canonical `IsFrechetSequenceSpace` structure on `C₀(ℕ, 𝕜)` with point evaluations. -/
noncomputable instance instIsFrechetSequenceSpaceC0Nat (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSequenceSpace 𝕜 ℕ C₀(ℕ, 𝕜) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := ZeroAtInftyContinuousMap.evalCLM 𝕜
  coord_injective _ _ h := DFunLike.ext _ _ fun j ↦ by
    simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using congrFun h j

@[simp, grind =] theorem seqCoord_c0_nat_apply {𝕜 : Type*} [RCLike 𝕜] (j : ℕ) (f : C₀(ℕ, 𝕜)) :
    seqCoord 𝕜 ℕ j f = f j := ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 j f

/-- Canonical `HasCanonicalBasisNat` structure on `C₀(ℕ, 𝕜)` given by `single j 1`. -/
noncomputable instance instHasCanonicalBasisNatC0 (𝕜 : Type*) [RCLike 𝕜] :
    HasCanonicalBasisNat 𝕜 C₀(ℕ, 𝕜) :=
  HasCanonicalBasisNat.ofHasSum (fun j : ℕ ↦ ZeroAtInftyContinuousMap.single j (1 : 𝕜))
    (fun i j ↦ by rw [seqCoord_c0_nat_apply, ZeroAtInftyContinuousMap.single_apply])
    (fun f ↦ (ZeroAtInftyContinuousMap.hasSum_smul_single_one f).congr fun s ↦
      Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [seqCoord_c0_nat_apply])

@[simp, grind =] theorem e_c0_nat_eq_single (𝕜 : Type*) [RCLike 𝕜] (j : ℕ) :
    HasCanonicalBasisNat.e (𝕜 := 𝕜) (E := C₀(ℕ, 𝕜)) j =
      ZeroAtInftyContinuousMap.single j (1 : 𝕜) :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun i ↦ by
    rw [HasCanonicalBasisNat.coord_e, seqCoord_c0_nat_apply, ZeroAtInftyContinuousMap.single_apply]

/-- `C₀(ℕ, 𝕜)` is separable for every `[RCLike 𝕜]`. -/
theorem separableSpace_c0_nat (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  set S : Set C₀(ℕ, 𝕜) := ⋃ j : ℕ, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ j)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun j ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ j).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span
        (Set.mem_iUnion.mpr ⟨j, f j, ZeroAtInftyContinuousMap.singleCLM_apply j (f j)⟩))

/-- Canonical `SeparableSpace` instance on `C₀(ℕ, 𝕜)` for every `[RCLike 𝕜]`. -/
instance instSeparableSpaceC0Nat (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace C₀(ℕ, 𝕜) := separableSpace_c0_nat 𝕜

/-- `C₀(ℕ, 𝕜)` is nontrivial for every `[RCLike 𝕜]`. -/
theorem c0_nat_nontrivial (𝕜 : Type*) [RCLike 𝕜] : Nontrivial C₀(ℕ, 𝕜) :=
  ⟨ZeroAtInftyContinuousMap.single 0 (1 : 𝕜), 0, by simp⟩

end C0NatInstances

section LpNatInstances

/-- Canonical `IsFrechetSequenceSpace` structure on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
noncomputable instance instIsFrechetSequenceSpaceLpNat (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsFrechetSequenceSpace 𝕜 ℕ (lp (fun _ : ℕ ↦ 𝕜) p) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p
  coord_injective _ _ h := lp.ext (funext fun j ↦ by
    simpa only [lp.evalCLM_apply] using congrFun h j)

@[simp, grind =] theorem seqCoord_lp_nat_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℕ) (f : lp (fun _ : ℕ ↦ 𝕜) p) : seqCoord 𝕜 ℕ j f = f j := lp.evalCLM_apply j f

/-- Canonical `HasCanonicalBasisNat` structure on `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p < ∞`). -/
@[instance_reducible] noncomputable def hasCanonicalBasisNatLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) : HasCanonicalBasisNat 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) :=
  HasCanonicalBasisNat.ofHasSum (fun j : ℕ ↦ lp.single p j (1 : 𝕜))
    (fun i j ↦ by rw [seqCoord_lp_nat_apply, lp.single_apply, Pi.single_apply])
    (fun f ↦ (lp.hasSum_single hp f).congr fun s ↦ Finset.sum_congr rfl fun j _ ↦
      lp.ext <| funext fun i ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, seqCoord_lp_nat_apply, lp.single_apply,
          lp.single_apply, Pi.single_apply, Pi.single_apply, mul_ite, mul_one, mul_zero])

/-- The `j`-th canonical unilateral basis vector of `hasCanonicalBasisNatLp` is `single p j 1`. -/
theorem hasCanonicalBasisNatLp_e (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (j : ℕ) : (hasCanonicalBasisNatLp 𝕜 p hp).e j = lp.single p j (1 : 𝕜) :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun i ↦ by
    rw [@HasCanonicalBasisNat.coord_e 𝕜 _ (lp (fun _ : ℕ ↦ 𝕜) p) _ _ _ _
      (hasCanonicalBasisNatLp 𝕜 p hp), seqCoord_lp_nat_apply, lp.single_apply, Pi.single_apply]

/-- `lp (fun _ : ℕ ↦ 𝕜) p` is separable whenever `[Fact (1 ≤ p)]` and `p ≠ ⊤`. -/
theorem separableSpace_lp_nat (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ 𝕜) p) := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  exact lp.separableSpace hp

/-- `lp (fun _ : ℕ ↦ 𝕜) p` is nontrivial for every `[RCLike 𝕜]` and `p : ℝ≥0∞`. -/
theorem lp_nat_nontrivial (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) :
    Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) :=
  inferInstance

end LpNatInstances

/-! ### Section 2: Consecutive Weight Products (`blockProd`) -/

section BlockProd

/-- Consecutive weight product `∏_{r = 0}^{j - 1} w(i + r)` for `w : ℕ → ℝ` and `i, j : ℕ`. -/
def blockProd (w : ℕ → ℝ) (i j : ℕ) : ℝ := ∏ r ∈ Finset.range j, w (i + r)

theorem blockProd_def (w : ℕ → ℝ) (i j : ℕ) :
    blockProd w i j = ∏ r ∈ Finset.range j, w (i + r) := (rfl)

@[simp, grind =] theorem blockProd_zero (w : ℕ → ℝ) (i : ℕ) : blockProd w i 0 = 1 := by
  simp [blockProd_def]

@[simp, grind =] theorem blockProd_one (w : ℕ → ℝ) (i : ℕ) : blockProd w i 1 = w i := by
  simp [blockProd_def]

/-- Right-step recurrence `blockProd w i (j + 1) = blockProd w i j * w (i + j)`. -/
theorem blockProd_succ (w : ℕ → ℝ) (i j : ℕ) :
    blockProd w i (j + 1) = blockProd w i j * w (i + j) := by
  rw [blockProd_def, Finset.prod_range_succ, blockProd_def]

/-- Left-step recurrence `blockProd w i (j + 1) = w i * blockProd w (i + 1) j`. -/
theorem blockProd_succ' (w : ℕ → ℝ) (i j : ℕ) :
    blockProd w i (j + 1) = w i * blockProd w (i + 1) j := by
  rw [blockProd_def, Finset.prod_range_succ', add_zero, mul_comm, blockProd_def]
  refine congrArg (w i * ·) (Finset.prod_congr rfl fun r _ ↦ congrArg w ?_); omega

/-- Multiplicative splitting `blockProd w i (j + k) = blockProd w i j * blockProd w (i + j) k`. -/
theorem blockProd_add (w : ℕ → ℝ) (i j k : ℕ) :
    blockProd w i (j + k) = blockProd w i j * blockProd w (i + j) k := by
  rw [blockProd_def, Finset.prod_range_add, blockProd_def, blockProd_def]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [add_assoc]

/-- Block-reindexing identity for `i < j`. -/
theorem blockProd_eq_mul_of_lt (w : ℕ → ℝ) {i j : ℕ} (hij : i < j) (n : ℕ) :
    blockProd w i n * blockProd w (i + n) (j - i) = blockProd w i (j - i) * blockProd w j n := by
  rw [← blockProd_add, add_comm n (j - i), blockProd_add, Nat.add_sub_of_le hij.le]

/-- Positivity of `blockProd w i j` when every factor `w (i + r)` (`r < j`) is positive. -/
theorem blockProd_pos {w : ℕ → ℝ} {i j : ℕ} (hw : ∀ r < j, 0 < w (i + r)) : 0 < blockProd w i j :=
  Finset.prod_pos fun r hr ↦ hw r (Finset.mem_range.mp hr)

/-- Nonvanishing of `blockProd w i j` when every factor `w (i + r)` (`r < j`) is nonzero. -/
theorem blockProd_ne_zero {w : ℕ → ℝ} {i j : ℕ} (hw : ∀ r < j, w (i + r) ≠ 0) :
    blockProd w i j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦ hw r (Finset.mem_range.mp hr)

/-- Upper power bound `blockProd w i j ≤ M ^ j` when `0 ≤ w (i + r) ≤ M` for `r < j`. -/
theorem blockProd_pow_le {w : ℕ → ℝ} {i j : ℕ} {M : ℝ} (hw0 : ∀ r < j, 0 ≤ w (i + r))
    (hwM : ∀ r < j, w (i + r) ≤ M) : blockProd w i j ≤ M ^ j := by
  simpa only [blockProd_def, Finset.prod_const, Finset.card_range] using Finset.prod_le_prod₀
    (fun r hr ↦ hw0 r (Finset.mem_range.mp hr)) (fun r hr ↦ hwM r (Finset.mem_range.mp hr))

/-- Lower power bound `δ ^ j ≤ blockProd w i j` when `0 ≤ δ ≤ w (i + r)` for `r < j`. -/
theorem pow_le_blockProd {w : ℕ → ℝ} {i j : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hwδ : ∀ r < j, δ ≤ w (i + r)) : δ ^ j ≤ blockProd w i j := by
  simpa only [blockProd_def, Finset.prod_const, Finset.card_range] using
    Finset.prod_le_prod₀ (fun _ _ ↦ hδ) (fun r hr ↦ hwδ r (Finset.mem_range.mp hr))

private theorem blockProd_pos_of_one_le {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 < w (n + 1))
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) : 0 < blockProd w i j :=
  blockProd_pos fun r _ ↦
    let ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
    hm ▸ by simpa only [add_right_comm] using hw (m + r)

private theorem ofReal_blockProd_eq_prod {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (i n : ℕ) :
    (blockProd w i n : 𝕜) = ∏ r ∈ Finset.range n, (w (i + r) : 𝕜) := by
  rw [blockProd_def, RCLike.ofReal_prod]

end BlockProd

/-! ### Section 3: General Unilateral Fréchet Shift Helpers -/

section GeneralHelpers

private theorem pos_of_pos_iInf {f : ℕ → ℝ} (hf : 0 < ⨅ n : ℕ, f n) (n : ℕ) : 0 < f n := by
  have hbdd : BddBelow (Set.range f) := by
    by_contra hnb; rw [Real.iInf_of_not_bddBelow hnb] at hf; exact lt_irrefl 0 hf
  exact hf.trans_le (ciInf_le hbdd n)

private theorem iInf_le_of_pos_iInf {f : ℕ → ℝ} (hf : 0 < ⨅ n : ℕ, f n) (n : ℕ) :
    (⨅ k : ℕ, f k) ≤ f n :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦ (pos_of_pos_iInf hf k).le⟩ n

private theorem pos_iInf_of_exists_pos_le {f : ℕ → ℝ}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ f n) : 0 < ⨅ n : ℕ, f n :=
  let ⟨_, hδ, hle⟩ := h; hδ.trans_le (le_ciInf hle)

private theorem not_pos_iInf_of_forall_lt {f : ℕ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, f n < δ) : ¬ 0 < ⨅ n : ℕ, f n := fun hpos ↦
  let ⟨n, hn⟩ := h _ hpos; hn.not_ge (iInf_le_of_pos_iInf hpos n)

private theorem norm_ofReal_inv_blockProd {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw : ∀ n : ℕ, 0 < w (n + 1)) {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    ‖((blockProd w i n : ℝ) : 𝕜)⁻¹‖ = (blockProd w i n)⁻¹ := by
  rw [norm_inv, RCLike.norm_ofReal, abs_of_pos (blockProd_pos_of_one_le hw hi n)]

private theorem prod_range_backward_eq_blockProd {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ) (j n : ℕ) :
    (∏ i ∈ Finset.range n, (w (j + i + 1) : 𝕜)) = (blockProd w (j + 1) n : 𝕜) := by
  rw [ofReal_blockProd_eq_prod]; exact Finset.prod_congr rfl fun i _ ↦ by rw [add_right_comm]

private theorem prod_range_inv_succ_eq_inv_blockProd {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (j n : ℕ) : (∏ r ∈ Finset.range n, ((w (j + r + 1) : ℝ) : 𝕜)⁻¹) =
      ((blockProd w (j + 1) n : ℝ) : 𝕜)⁻¹ := by
  rw [Finset.prod_inv_distrib, ofReal_blockProd_eq_prod]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by rw [add_right_comm]

section FrechetKernelAndInverse

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [IsFrechetSequenceSpace 𝕜 ℕ E]

/-- Kernel characterization of `B_w^n` on any unilateral Fréchet sequence space over `ℕ`. -/
theorem mem_ker_uniBackwardShiftCLM_pow_iff {w : ℕ → 𝕜} (hw : ∀ m : ℕ, w (m + 1) ≠ 0)
    (hmem : IsUniBackwardInv 𝕜 E w) (n : ℕ) (u : E) :
    u ∈ LinearMap.ker (((uniBackwardShiftCLM w hmem) ^ n).toLinearMap) ↔
      ∀ k : ℕ, n ≤ k → seqCoord 𝕜 ℕ k u = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    IsFrechetSequenceSpace.eq_zero_iff (𝕜 := 𝕜) (J := ℕ)]
  refine ⟨fun h k hk ↦ ?_, fun h j ↦ by
    rw [coord_uniBackwardShiftCLM_pow, h (j + n) (Nat.le_add_left n j), mul_zero]⟩
  have hj := h (k - n); rw [coord_uniBackwardShiftCLM_pow, Nat.sub_add_cancel hk] at hj
  exact (mul_eq_zero.mp hj).resolve_left (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hw _)

/-- Exact `k`-th coordinate formula for iterates of `uniForwardShiftCLM`. -/
theorem coord_uniForwardShiftCLM_pow (v : ℕ → 𝕜) (hmem : IsUniForwardInv 𝕜 E v) (n : ℕ) (x : E)
    (k : ℕ) : seqCoord 𝕜 ℕ k (((uniForwardShiftCLM v hmem) ^ n) x) =
      if k < n then 0 else (∏ r ∈ Finset.range n, v (k - n + r)) * seqCoord 𝕜 ℕ (k - n) x := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    cases k with
    | zero => simp [coord_uniForwardShiftCLM_zero]
    | succ m =>
      rw [coord_uniForwardShiftCLM_succ, ih m]
      by_cases hm : m < n
      · simp [hm, Nat.succ_lt_succ hm]
      · have hmn : n ≤ m := Nat.le_of_not_lt hm
        have hm1 : ¬ m + 1 < n + 1 := Nat.not_lt.mpr (Nat.succ_le_succ hmn)
        simp only [hm, ↓reduceIte, hm1, Nat.succ_sub_succ]
        rw [Finset.prod_range_succ, Nat.sub_add_cancel hmn]; ring

private theorem uniBackwardShiftCLM_uniForwardShiftCLM_eq_self {w v : ℕ → 𝕜}
    (hw : ∀ j : ℕ, w (j + 1) ≠ 0) (hv : ∀ j : ℕ, v j = (w (j + 1))⁻¹)
    (hbw : IsUniBackwardInv 𝕜 E w) (hfw : IsUniForwardInv 𝕜 E v) (x : E) :
    uniBackwardShiftCLM w hbw (uniForwardShiftCLM v hfw x) = x :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℕ) fun j ↦ by
    rw [coord_uniBackwardShiftCLM, coord_uniForwardShiftCLM_succ, hv j,
      mul_inv_cancel_left₀ (hw j)]

private theorem uniBackwardShiftCLM_pow_uniForwardShiftCLM_pow {w v : ℕ → 𝕜}
    (hw : ∀ j : ℕ, w (j + 1) ≠ 0) (hv : ∀ j : ℕ, v j = (w (j + 1))⁻¹)
    (hbw : IsUniBackwardInv 𝕜 E w) (hfw : IsUniForwardInv 𝕜 E v) (n : ℕ) (x : E) :
    ((uniBackwardShiftCLM w hbw) ^ n) (((uniForwardShiftCLM v hfw) ^ n) x) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      uniBackwardShiftCLM_uniForwardShiftCLM_eq_self hw hv hbw hfw, ih]

end FrechetKernelAndInverse

end GeneralHelpers

/-! ### Section 4: Unilateral Weighted Shifts on `C₀(ℕ, 𝕜)` -/

section C0NatShifts

/-- Invariance of `C₀(ℕ, 𝕜)` under a nonnegative bounded unilateral backward shift. -/
theorem isUniBackwardInv_c0 {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    IsUniBackwardInv 𝕜 C₀(ℕ, 𝕜) (fun n ↦ (w n : 𝕜)) := fun f ↦ by
  have hf : Tendsto (fun n : ℕ ↦ ‖f (n + 1)‖) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (f.tendsto_cofinite.comp (Nat.succ_injective.tendsto_cofinite))
  have ht : Tendsto (fun n : ℕ ↦ (w (n + 1) : 𝕜) * f (n + 1)) cofinite (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using hf.const_mul (⨆ k : ℕ, w (k + 1))))
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw_nonneg n)]
    exact mul_le_mul_of_nonneg_right (le_ciSup hw_bdd n) (norm_nonneg _)
  exact ⟨ZeroAtInftyContinuousMap.mkOfDiscrete _ ht, fun j ↦ by
    rw [seqCoord_c0_nat_apply, seqCoord_c0_nat_apply]
    exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) j⟩

private theorem bddAbove_of_c0_clm {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) (T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜))
    (hT : ∀ (x : C₀(ℕ, 𝕜)) (n : ℕ), T x n = (w (n + 1) : 𝕜) * x (n + 1)) :
    BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) := by
  refine ⟨‖T‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have h1 := (ZeroAtInftyContinuousMap.norm_coe_le_norm
    (T (ZeroAtInftyContinuousMap.single (n + 1) (1 : 𝕜))) n).trans
    (T.le_opNorm (ZeroAtInftyContinuousMap.single (n + 1) (1 : 𝕜)))
  rw [hT, ZeroAtInftyContinuousMap.single_eq_same, mul_one, RCLike.norm_ofReal,
    abs_of_nonneg (hw_nonneg n), ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one] at h1
  exact h1

/-- **Continuity / invariance characterization on `C₀(ℕ, 𝕜)`**: `x ↦ (w (n + 1) • x (n + 1))`
preserves `C₀(ℕ, 𝕜)` iff `n ↦ w (n + 1)` is bounded above (for `∀ n, 0 ≤ w (n + 1)`). -/
theorem isUniBackwardInv_c0_iff {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) :
    IsUniBackwardInv 𝕜 C₀(ℕ, 𝕜) (fun n ↦ (w n : 𝕜)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
  ⟨fun hinv ↦ bddAbove_of_c0_clm hw_nonneg (uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) hinv)
    fun x n ↦ by simpa only [seqCoord_c0_nat_apply] using
      coord_uniBackwardShiftCLM (E := C₀(ℕ, 𝕜)) (fun n ↦ (w n : 𝕜)) hinv x n,
   fun hbdd ↦ isUniBackwardInv_c0 hw_nonneg hbdd⟩

/-- **Boundedness characterization on `C₀(ℕ, 𝕜)`**: there exists `T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜)`
with `(T x)_n = w (n + 1) • x (n + 1)` iff `n ↦ w (n + 1)` is bounded above. -/
theorem exists_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) :
    (∃ T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      ∀ (x : C₀(ℕ, 𝕜)) (n : ℕ), T x n = w (n + 1) • x (n + 1)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) := by
  refine ⟨fun ⟨T, hT⟩ ↦ bddAbove_of_c0_clm hw_nonneg T fun x n ↦ by
    rw [hT x n, RCLike.real_smul_eq_coe_mul], fun hbdd ↦ ?_⟩
  have hinv := isUniBackwardInv_c0 (𝕜 := 𝕜) hw_nonneg hbdd
  refine ⟨uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) hinv, fun x n ↦ ?_⟩
  rw [RCLike.real_smul_eq_coe_mul]
  simpa only [seqCoord_c0_nat_apply] using
    coord_uniBackwardShiftCLM (E := C₀(ℕ, 𝕜)) (fun n ↦ (w n : 𝕜)) hinv x n

/-- **Unilateral weighted backward shift on `C₀(ℕ, 𝕜)`**: `x ↦ (w (j + 1) : 𝕜) * x (j + 1)`. -/
noncomputable def c0UniBackwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) (isUniBackwardInv_c0 (fun n ↦ (hw_pos n).le) hw_bdd)

@[simp, grind =] theorem c0UniBackwardShiftCLM_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (x : C₀(ℕ, 𝕜)) (j : ℕ) :
    c0UniBackwardShiftCLM w hw_pos hw_bdd x j = (w (j + 1) : 𝕜) * x (j + 1) := by
  rw [c0UniBackwardShiftCLM]; simpa only [seqCoord_c0_nat_apply] using coord_uniBackwardShiftCLM
    (E := C₀(ℕ, 𝕜)) (fun n ↦ (w n : 𝕜)) (isUniBackwardInv_c0 (fun n ↦ (hw_pos n).le) hw_bdd) x j

/-- Exact coordinate formula `((B_w^n) x)_j = (blockProd w (j + 1) n : 𝕜) * x (j + n)`. -/
theorem c0UniBackwardShiftCLM_pow_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (n : ℕ) (x : C₀(ℕ, 𝕜)) (j : ℕ) :
    ((c0UniBackwardShiftCLM w hw_pos hw_bdd ^ n) x) j =
      (blockProd w (j + 1) n : 𝕜) * x (j + n) := by
  rw [c0UniBackwardShiftCLM]; simpa only [seqCoord_c0_nat_apply, prod_range_backward_eq_blockProd]
    using coord_uniBackwardShiftCLM_pow (E := C₀(ℕ, 𝕜)) (fun n ↦ (w n : 𝕜))
      (isUniBackwardInv_c0 (fun n ↦ (hw_pos n).le) hw_bdd) n x j

/-- Exact action of `B_w^n` on a canonical unit vector `single j 1` in `C₀(ℕ, 𝕜)`. -/
theorem c0UniBackwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (n j : ℕ) :
    (c0UniBackwardShiftCLM w hw_pos hw_bdd ^ n) (ZeroAtInftyContinuousMap.single j (1 : 𝕜)) =
      if n ≤ j then (blockProd w (j - n + 1) n : 𝕜) •
        ZeroAtInftyContinuousMap.single (j - n) (1 : 𝕜) else 0 := by
  rw [c0UniBackwardShiftCLM]; simpa only [e_c0_nat_eq_single, prod_range_backward_eq_blockProd]
    using uniBackwardShiftCLM_pow_e (E := C₀(ℕ, 𝕜)) (fun n ↦ (w n : 𝕜))
      (isUniBackwardInv_c0 (fun n ↦ (hw_pos n).le) hw_bdd) n j

/-- Operator norm bound `‖c0UniBackwardShiftCLM‖ ≤ ⨆ n, w (n + 1)`. -/
theorem norm_c0UniBackwardShiftCLM_le {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    ‖c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd‖ ≤ ⨆ n : ℕ, w (n + 1) := by
  have hM : 0 ≤ ⨆ n : ℕ, w (n + 1) := (hw_pos 0).le.trans (le_ciSup hw_bdd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
    (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hM (norm_nonneg x))).mpr fun j ↦ ?_
  rw [c0UniBackwardShiftCLM_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos j)]
  exact mul_le_mul (le_ciSup hw_bdd j) (ZeroAtInftyContinuousMap.norm_coe_le_norm x (j + 1))
    (norm_nonneg _) hM

/-- Operator norm bound `‖c0UniBackwardShiftCLM‖ ≤ M` from any uniform upper bound `M`. -/
theorem norm_c0UniBackwardShiftCLM_le_of_le {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) {M : ℝ} (hM : ∀ n : ℕ, w (n + 1) ≤ M) :
    ‖c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos ⟨M, Set.forall_mem_range.mpr hM⟩‖ ≤ M :=
  (norm_c0UniBackwardShiftCLM_le w hw_pos ⟨M, Set.forall_mem_range.mpr hM⟩).trans (ciSup_le hM)

/-- Kernel characterization of `B_w^n` on `C₀(ℕ, 𝕜)`: `u ∈ ker(B_w^n)` iff `u k = 0` for `k ≥ n`. -/
theorem mem_ker_c0UniBackwardShiftCLM_pow_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (n : ℕ) (u : C₀(ℕ, 𝕜)) :
    u ∈ LinearMap.ker (((c0UniBackwardShiftCLM w hw_pos hw_bdd) ^ n).toLinearMap) ↔
      ∀ k : ℕ, n ≤ k → u k = 0 := by
  have hw_ne : ∀ m : ℕ, (w (m + 1) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  rw [c0UniBackwardShiftCLM]; simpa only [seqCoord_c0_nat_apply] using
    mem_ker_uniBackwardShiftCLM_pow_iff (E := C₀(ℕ, 𝕜)) hw_ne
      (isUniBackwardInv_c0 (fun m ↦ (hw_pos m).le) hw_bdd) n u

/-- Invariance of `C₀(ℕ, 𝕜)` under the reciprocal weighted forward shift. -/
theorem isUniForwardInv_c0 {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → ℝ}
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    IsUniForwardInv 𝕜 C₀(ℕ, 𝕜) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) := fun f ↦ by
  have hf_atTop : Tendsto (fun n : ℕ ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹ * f n) atTop (𝓝 0) := by
    have hf0 : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (Nat.cofinite_eq_atTop ▸ f.tendsto_cofinite)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa only [mul_zero] using hf0.const_mul (⨅ k : ℕ, w (k + 1))⁻¹))
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (pos_of_pos_iInf hw_lb n)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hw_lb (iInf_le_of_pos_iInf hw_lb n))
      (norm_nonneg _)
  let g : ℕ → 𝕜 := Nat.rec 0 (fun n _ ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹ * f n)
  have hg_cof : Tendsto g cofinite (𝓝 0) :=
    Nat.cofinite_eq_atTop.symm ▸ (tendsto_add_atTop_iff_nat 1).mp hf_atTop
  refine ⟨ZeroAtInftyContinuousMap.mkOfDiscrete g hg_cof, ?_, fun j ↦ ?_⟩
  · rw [seqCoord_c0_nat_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]; rfl
  · rw [seqCoord_c0_nat_apply, seqCoord_c0_nat_apply, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- **Unilateral weighted forward shift on `C₀(ℕ, 𝕜)`** when `0 < ⨅ n, w (n + 1)`. -/
noncomputable def c0UniForwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  uniForwardShiftCLM (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_c0 hw_lb)

@[simp, grind =] theorem c0UniForwardShiftCLM_apply_zero {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (x : C₀(ℕ, 𝕜)) : c0UniForwardShiftCLM w hw_lb x 0 = 0 := by
  rw [c0UniForwardShiftCLM]; simpa only [seqCoord_c0_nat_apply] using coord_uniForwardShiftCLM_zero
    (E := C₀(ℕ, 𝕜)) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_c0 hw_lb) x

@[simp, grind =] theorem c0UniForwardShiftCLM_apply_succ {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (x : C₀(ℕ, 𝕜)) (j : ℕ) :
    c0UniForwardShiftCLM w hw_lb x (j + 1) = ((w (j + 1) : ℝ) : 𝕜)⁻¹ * x j := by
  rw [c0UniForwardShiftCLM]; simpa only [seqCoord_c0_nat_apply] using coord_uniForwardShiftCLM_succ
    (E := C₀(ℕ, 𝕜)) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_c0 hw_lb) x j

/-- Exact coordinate formula for iterates of `c0UniForwardShiftCLM`. -/
theorem c0UniForwardShiftCLM_pow_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) (x : C₀(ℕ, 𝕜)) (k : ℕ) :
    ((c0UniForwardShiftCLM w hw_lb ^ n) x) k =
      if k < n then 0 else ((blockProd w (k - n + 1) n : ℝ) : 𝕜)⁻¹ * x (k - n) := by
  rw [c0UniForwardShiftCLM]
  simpa only [seqCoord_c0_nat_apply, prod_range_inv_succ_eq_inv_blockProd] using
    coord_uniForwardShiftCLM_pow (E := C₀(ℕ, 𝕜)) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹)
      (isUniForwardInv_c0 hw_lb) n x k

/-- Exact action of `S_w^n` on a canonical unit vector `single j 1` in `C₀(ℕ, 𝕜)`. -/
theorem c0UniForwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n j : ℕ) :
    (c0UniForwardShiftCLM w hw_lb ^ n) (ZeroAtInftyContinuousMap.single j (1 : 𝕜)) =
      ((blockProd w (j + 1) n : ℝ) : 𝕜)⁻¹ •
        ZeroAtInftyContinuousMap.single (j + n) (1 : 𝕜) := by
  rw [c0UniForwardShiftCLM]; simpa only [e_c0_nat_eq_single, prod_range_inv_succ_eq_inv_blockProd]
    using uniForwardShiftCLM_pow_e (E := C₀(ℕ, 𝕜)) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹)
      (isUniForwardInv_c0 hw_lb) n j

@[simp, grind =] theorem norm_c0UniForwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n j : ℕ) :
    ‖(c0UniForwardShiftCLM w hw_lb ^ n) (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖ =
      (blockProd w (j + 1) n)⁻¹ := by
  rw [c0UniForwardShiftCLM_pow_single, norm_smul, ZeroAtInftyContinuousMap.norm_single, norm_one,
    mul_one, norm_ofReal_inv_blockProd (pos_of_pos_iInf hw_lb) (Nat.succ_pos j)]

/-- Operator norm bound `‖c0UniForwardShiftCLM‖ ≤ (⨅ n, w (n + 1))⁻¹`. -/
theorem norm_c0UniForwardShiftCLM_le {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    ‖c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb‖ ≤ (⨅ n : ℕ, w (n + 1))⁻¹ := by
  have hinv0 : 0 ≤ (⨅ n : ℕ, w (n + 1))⁻¹ := inv_nonneg.mpr hw_lb.le
  refine ContinuousLinearMap.opNorm_le_bound _ hinv0 fun x ↦
    (ZeroAtInftyContinuousMap.norm_le (mul_nonneg hinv0 (norm_nonneg x))).mpr fun
    | 0 => by simp only [c0UniForwardShiftCLM_apply_zero, norm_zero]; positivity
    | j + 1 => by
      rw [c0UniForwardShiftCLM_apply_succ, norm_mul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos (pos_of_pos_iInf hw_lb j)]
      exact mul_le_mul (inv_anti₀ hw_lb (iInf_le_of_pos_iInf hw_lb j))
        (ZeroAtInftyContinuousMap.norm_coe_le_norm x j) (norm_nonneg _) hinv0

/-- `c0UniForwardShiftCLM` is a right inverse of `c0UniBackwardShiftCLM`. -/
theorem rightInverse_c0UniForwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    Function.RightInverse (c0UniForwardShiftCLM (𝕜 := 𝕜) w hw_lb)
      (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) := fun x ↦ by
  rw [c0UniBackwardShiftCLM, c0UniForwardShiftCLM]
  exact uniBackwardShiftCLM_uniForwardShiftCLM_eq_self (E := C₀(ℕ, 𝕜))
    (fun j ↦ RCLike.ofReal_ne_zero.mpr (hw_pos j).ne') (fun _ ↦ rfl) _ _ x

/-- Iterate right-inverse identity `(B_w^n) ((S_w^n) x) = x` on `C₀(ℕ, 𝕜)`. -/
theorem c0UniBackwardShiftCLM_pow_c0UniForwardShiftCLM_pow {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) (x : C₀(ℕ, 𝕜)) :
    (c0UniBackwardShiftCLM w hw_pos hw_bdd ^ n) ((c0UniForwardShiftCLM w hw_lb ^ n) x) = x := by
  rw [c0UniBackwardShiftCLM, c0UniForwardShiftCLM]
  exact uniBackwardShiftCLM_pow_uniForwardShiftCLM_pow (E := C₀(ℕ, 𝕜))
    (fun j ↦ RCLike.ofReal_ne_zero.mpr (hw_pos j).ne') (fun _ ↦ rfl) _ _ n x

/-- **Surjectivity characterization on `C₀(ℕ, 𝕜)`**: `B_w` is surjective iff
`0 < ⨅ n, w (n + 1)`. -/
theorem surjective_c0UniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      0 < ⨅ n : ℕ, w (n + 1) := by
  refine ⟨fun hsurj ↦ ?_,
    fun hw_lb ↦ (rightInverse_c0UniForwardShiftCLM w hw_pos hw_bdd hw_lb).surjective⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd).exists_preimage_norm_le hsurj
  refine pos_iInf_of_exists_pos_le ⟨C⁻¹, inv_pos.mpr hC_pos, fun n ↦ ?_⟩
  obtain ⟨x, hx_eq, hx_norm⟩ := hC (ZeroAtInftyContinuousMap.single n (1 : 𝕜))
  rw [ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one] at hx_norm
  have h1 : (1 : ℝ) = w (n + 1) * ‖x (n + 1)‖ := by
    have hc := congrArg (fun f : C₀(ℕ, 𝕜) ↦ ‖f n‖) hx_eq
    simpa only [c0UniBackwardShiftCLM_apply, ZeroAtInftyContinuousMap.single_eq_same, norm_one,
      norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos n)] using hc.symm
  exact (inv_le_iff_one_le_mul₀ hC_pos).mpr (h1.le.trans (mul_le_mul_of_nonneg_left
    ((ZeroAtInftyContinuousMap.norm_coe_le_norm x (n + 1)).trans hx_norm) (hw_pos n).le))

/-- **Disjoint-support norm bound on `C₀(ℕ, 𝕜)`**: `‖S_w^n x‖ ≤ ‖S_w^n x + u‖` when
`u ∈ ker(B_w^n)`. -/
theorem norm_c0UniForwardShiftCLM_pow_le_add_ker {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)))
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) (x : C₀(ℕ, 𝕜)) {u : C₀(ℕ, 𝕜)}
    (hu : u ∈ LinearMap.ker (((c0UniBackwardShiftCLM w hw_pos hw_bdd) ^ n).toLinearMap)) :
    ‖(c0UniForwardShiftCLM w hw_lb ^ n) x‖ ≤ ‖(c0UniForwardShiftCLM w hw_lb ^ n) x + u‖ := by
  have hu0 := (mem_ker_c0UniBackwardShiftCLM_pow_iff w hw_pos hw_bdd n u).mp hu
  refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun k ↦ ?_
  by_cases hk : k < n
  · simp [c0UniForwardShiftCLM_pow_apply, hk]
  · calc ‖((c0UniForwardShiftCLM w hw_lb ^ n) x) k‖
        = ‖((c0UniForwardShiftCLM w hw_lb ^ n) x + u) k‖ := by simp [hu0 k (Nat.le_of_not_lt hk)]
      _ ≤ ‖(c0UniForwardShiftCLM w hw_lb ^ n) x + u‖ :=
        ZeroAtInftyContinuousMap.norm_coe_le_norm _ k

/-- **Uniform norm bound on `S_w^n` on `C₀(ℕ, 𝕜)`**: `‖S_w^n x‖ ≤ ‖x‖ / r` when
`0 < r ≤ blockProd w (i + 1) n` for all `i : ℕ`. -/
theorem norm_c0UniForwardShiftCLM_pow_apply_le {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ i : ℕ, r ≤ blockProd w (i + 1) n) (x : C₀(ℕ, 𝕜)) :
    ‖(c0UniForwardShiftCLM w hw_lb ^ n) x‖ ≤ ‖x‖ / r := by
  refine (ZeroAtInftyContinuousMap.norm_le (div_nonneg (norm_nonneg x) hr0.le)).mpr fun k ↦ ?_
  rw [c0UniForwardShiftCLM_pow_apply]
  split_ifs
  · rw [norm_zero]; exact div_nonneg (norm_nonneg x) hr0.le
  · rw [norm_mul, norm_ofReal_inv_blockProd (pos_of_pos_iInf hw_lb) (Nat.succ_pos _),
      div_eq_inv_mul]
    exact mul_le_mul (inv_anti₀ hr0 (hr (k - n))) (ZeroAtInftyContinuousMap.norm_coe_le_norm x _)
      (norm_nonneg _) (inv_nonneg.mpr hr0.le)

end C0NatShifts

/-! ### Section 5: Unilateral Weighted Shifts on `ℓ^p(ℕ, 𝕜)` -/

section LpNatShifts

private theorem norm_lp_le_of_shift_sub {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : lp (fun _ : ℕ ↦ 𝕜) p} {C : ℝ} (hC : 0 ≤ C) (n : ℕ)
    (hpt : ∀ k : ℕ, ‖y k‖ ≤ if k < n then 0 else C * ‖x (k - n)‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · refine lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun k ↦ (hpt k).trans ?_
    split_ifs
    · exact mul_nonneg hC (norm_nonneg x)
    · exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x (k - n)) hC
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hC (norm_nonneg x)) fun s ↦ ?_
    let s' : Finset ℕ := s.filter (fun k ↦ n ≤ k)
    have hsum_eq : ∑ k ∈ s, ‖y k‖ ^ p.toReal = ∑ k ∈ s', ‖y k‖ ^ p.toReal := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun k ↦ n ≤ k)]
      have hz : ∑ k ∈ s.filter (fun k ↦ ¬ n ≤ k), ‖y k‖ ^ p.toReal = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : k < n := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
          rw [le_antisymm (by simpa [hk'] using hpt k) (norm_nonneg _), Real.zero_rpow hp_pos.ne']
      rw [hz, add_zero]
    have hinj : Set.InjOn (fun k : ℕ ↦ k - n) (s' : Set ℕ) := fun a ha b hb hab ↦ by
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2; dsimp only at hab; omega
    calc ∑ k ∈ s, ‖y k‖ ^ p.toReal = ∑ k ∈ s', ‖y k‖ ^ p.toReal := hsum_eq
      _ ≤ ∑ k ∈ s', C ^ p.toReal * ‖x (k - n)‖ ^ p.toReal := Finset.sum_le_sum fun k hk ↦ by
          have hk' : ¬ k < n := Nat.not_lt.mpr (Finset.mem_filter.mp hk).2
          rw [← Real.mul_rpow hC (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (by simpa [hk'] using hpt k) hp_pos.le
      _ = C ^ p.toReal * ∑ i ∈ s'.image (fun k ↦ k - n), ‖x i‖ ^ p.toReal := by
          rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ C ^ p.toReal * ‖x‖ ^ p.toReal := by gcongr; exact lp.sum_rpow_le_norm_rpow hp_pos x _
      _ = (C * ‖x‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg x)).symm

private theorem norm_lp_le_of_shift_succ {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x y : lp (fun _ : ℕ ↦ 𝕜) p} {C : ℝ} (hC : 0 ≤ C)
    (hpt : ∀ j : ℕ, ‖y j‖ ≤ C * ‖x (j + 1)‖) : ‖y‖ ≤ C * ‖x‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact lp.norm_le_of_forall_le (mul_nonneg hC (norm_nonneg x)) fun j ↦
      (hpt j).trans (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm hp0 x (j + 1)) hC)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    refine lp.norm_le_of_forall_sum_le hp_pos (mul_nonneg hC (norm_nonneg x)) fun s ↦ ?_
    calc ∑ j ∈ s, ‖y j‖ ^ p.toReal ≤ ∑ j ∈ s, C ^ p.toReal * ‖x (j + 1)‖ ^ p.toReal :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [← Real.mul_rpow hC (norm_nonneg _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (hpt j) hp_pos.le
      _ = C ^ p.toReal * ∑ k ∈ s.image Nat.succ, ‖x k‖ ^ p.toReal := by
          rw [Finset.mul_sum, Finset.sum_image fun a _ b _ h ↦ Nat.succ_injective h]
      _ ≤ C ^ p.toReal * ‖x‖ ^ p.toReal := by gcongr; exact lp.sum_rpow_le_norm_rpow hp_pos x _
      _ = (C * ‖x‖) ^ p.toReal := (Real.mul_rpow hC (norm_nonneg x)).symm

/-- Invariance of `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) under a nonnegative bounded unilateral
backward shift. -/
theorem isUniBackwardInv_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    IsUniBackwardInv 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜)) := fun f ↦ by
  let M : ℝ := ⨆ n : ℕ, w (n + 1)
  have hM0 : 0 ≤ M := (hw_nonneg 0).trans (le_ciSup hw_bdd 0)
  have hpt (n : ℕ) : ‖(w (n + 1) : 𝕜) * f (n + 1)‖ ≤ M * ‖f (n + 1)‖ := by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hw_nonneg n)]
    exact mul_le_mul_of_nonneg_right (le_ciSup hw_bdd n) (norm_nonneg _)
  have hmem : Memℓp (fun n : ℕ ↦ (w (n + 1) : 𝕜) * f (n + 1)) p := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨B, hB⟩ := f.memℓp.bddAbove
      refine memℓp_infty ⟨M * max B 0, fun _ ⟨n, hn⟩ ↦ hn ▸ (hpt n).trans ?_⟩
      exact mul_le_mul_of_nonneg_left ((hB ⟨n + 1, rfl⟩).trans (le_max_left B 0)) hM0
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      refine memℓp_gen (((summable_nat_add_iff 1).mpr (f.memℓp.summable hp_pos) |>.mul_left
        (M ^ p.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_)
      calc ‖(w (n + 1) : 𝕜) * f (n + 1)‖ ^ p.toReal ≤ (M * ‖f (n + 1)‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hpt n) hp_pos.le
        _ = M ^ p.toReal * ‖f (n + 1)‖ ^ p.toReal := Real.mul_rpow hM0 (norm_nonneg _)
  exact ⟨⟨_, hmem⟩, fun j ↦ by rw [seqCoord_lp_nat_apply, seqCoord_lp_nat_apply, lp.coe_mk]⟩

private theorem bddAbove_of_lp_clm {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1))
    (T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p)
    (hT : ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ), T x n = (w (n + 1) : 𝕜) * x (n + 1)) :
    BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ⟨‖T‖, Set.forall_mem_range.mpr fun n ↦ ?_⟩
  have h1 := (lp.norm_apply_le_norm hp0 (T (lp.single p (n + 1) (1 : 𝕜))) n).trans
    (T.le_opNorm (lp.single p (n + 1) (1 : 𝕜)))
  rw [hT, lp.single_apply_self, mul_one, RCLike.norm_ofReal, abs_of_nonneg (hw_nonneg n),
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one, mul_one] at h1
  exact h1

/-- **Continuity / invariance characterization on `ℓ^p(ℕ, 𝕜)`**: `x ↦ (w (n + 1) • x (n + 1))`
preserves `lp (fun _ : ℕ ↦ 𝕜) p` iff `n ↦ w (n + 1)` is bounded above (for `∀ n, 0 ≤ w (n + 1)`).
-/
theorem isUniBackwardInv_lp_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) :
    IsUniBackwardInv 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
  ⟨fun hinv ↦ bddAbove_of_lp_clm hw_nonneg (uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) hinv)
    fun x n ↦ by simpa only [seqCoord_lp_nat_apply] using
      coord_uniBackwardShiftCLM (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜)) hinv x n,
   fun hbdd ↦ isUniBackwardInv_lp hw_nonneg hbdd⟩

/-- **Boundedness characterization on `ℓ^p(ℕ, 𝕜)`**: there exists `T` on `lp (fun _ : ℕ ↦ 𝕜) p`
with `(T x)_n = w (n + 1) • x (n + 1)` iff `n ↦ w (n + 1)` is bounded above. -/
theorem exists_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {w : ℕ → ℝ} (hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1)) :
    (∃ T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ), T x n = w (n + 1) • x (n + 1)) ↔
      BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) := by
  refine ⟨fun ⟨T, hT⟩ ↦ bddAbove_of_lp_clm hw_nonneg T fun x n ↦ by
    rw [hT x n, RCLike.real_smul_eq_coe_mul], fun hbdd ↦ ?_⟩
  have hinv := isUniBackwardInv_lp (𝕜 := 𝕜) (p := p) hw_nonneg hbdd
  refine ⟨uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) hinv, fun x n ↦ ?_⟩
  rw [RCLike.real_smul_eq_coe_mul]
  simpa only [seqCoord_lp_nat_apply] using
    coord_uniBackwardShiftCLM (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜)) hinv x n

/-- **Unilateral weighted backward shift on `ℓ^p(ℕ, 𝕜)`** (`1 ≤ p ≤ ∞`):
`x ↦ (w (j + 1) : 𝕜) * x (j + 1)`. -/
noncomputable def lpUniBackwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  uniBackwardShiftCLM (fun n ↦ (w n : 𝕜)) (isUniBackwardInv_lp (fun n ↦ (hw_pos n).le) hw_bdd)

@[simp, grind =] theorem lpUniBackwardShiftCLM_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (x : lp (fun _ : ℕ ↦ 𝕜) p) (j : ℕ) :
    lpUniBackwardShiftCLM p w hw_pos hw_bdd x j = (w (j + 1) : 𝕜) * x (j + 1) := by
  rw [lpUniBackwardShiftCLM]; simpa only [seqCoord_lp_nat_apply] using coord_uniBackwardShiftCLM
    (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜))
    (isUniBackwardInv_lp (fun n ↦ (hw_pos n).le) hw_bdd) x j

/-- Exact coordinate formula `((B_w^n) x)_j = (blockProd w (j + 1) n : 𝕜) * x (j + n)`. -/
theorem lpUniBackwardShiftCLM_pow_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p)
    (j : ℕ) :
    ((lpUniBackwardShiftCLM p w hw_pos hw_bdd ^ n) x) j =
      (blockProd w (j + 1) n : 𝕜) * x (j + n) := by
  rw [lpUniBackwardShiftCLM]
  simpa only [seqCoord_lp_nat_apply, prod_range_backward_eq_blockProd] using
    coord_uniBackwardShiftCLM_pow (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ (w n : 𝕜))
      (isUniBackwardInv_lp (fun n ↦ (hw_pos n).le) hw_bdd) n x j

/-- Exact action of `B_w^n` on a canonical unit vector `lp.single p j 1` in `ℓ^p(ℕ, 𝕜)`. -/
theorem lpUniBackwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (n j : ℕ) :
    (lpUniBackwardShiftCLM p w hw_pos hw_bdd ^ n) (lp.single p j (1 : 𝕜)) =
      if n ≤ j then (blockProd w (j - n + 1) n : 𝕜) • lp.single p (j - n) (1 : 𝕜) else 0 := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [lpUniBackwardShiftCLM_pow_apply, lp.single_apply, Pi.single_apply]
  by_cases hnj : n ≤ j
  · simp only [hnj, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
      Pi.single_apply]
    by_cases hm : m = j - n
    · subst hm; simp [Nat.sub_add_cancel hnj]
    · simp [hm, show m + n ≠ j by omega]
  · simp [hnj, show m + n ≠ j by omega]

/-- Operator norm bound `‖lpUniBackwardShiftCLM‖ ≤ ⨆ n, w (n + 1)`. -/
theorem norm_lpUniBackwardShiftCLM_le {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    ‖lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd‖ ≤ ⨆ n : ℕ, w (n + 1) := by
  have hM : 0 ≤ ⨆ n : ℕ, w (n + 1) := (hw_pos 0).le.trans (le_ciSup hw_bdd 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ norm_lp_le_of_shift_succ hM fun j ↦ ?_
  rw [lpUniBackwardShiftCLM_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos (hw_pos j)]
  exact mul_le_mul_of_nonneg_right (le_ciSup hw_bdd j) (norm_nonneg _)

/-- Operator norm bound `‖lpUniBackwardShiftCLM‖ ≤ M` from any uniform upper bound `M`. -/
theorem norm_lpUniBackwardShiftCLM_le_of_le {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1)) {M : ℝ} (hM : ∀ n : ℕ, w (n + 1) ≤ M) :
    ‖lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos ⟨M, Set.forall_mem_range.mpr hM⟩‖ ≤ M :=
  (norm_lpUniBackwardShiftCLM_le p w hw_pos ⟨M, Set.forall_mem_range.mpr hM⟩).trans (ciSup_le hM)

/-- Kernel characterization of `B_w^n` on `ℓ^p(ℕ, 𝕜)`: `u ∈ ker(B_w^n)` iff `u k = 0` for
`k ≥ n`. -/
theorem mem_ker_lpUniBackwardShiftCLM_pow_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (n : ℕ) (u : lp (fun _ : ℕ ↦ 𝕜) p) :
    u ∈ LinearMap.ker (((lpUniBackwardShiftCLM p w hw_pos hw_bdd) ^ n).toLinearMap) ↔
      ∀ k : ℕ, n ≤ k → u k = 0 := by
  have hw_ne : ∀ m : ℕ, (w (m + 1) : 𝕜) ≠ 0 := fun m ↦ RCLike.ofReal_ne_zero.mpr (hw_pos m).ne'
  rw [lpUniBackwardShiftCLM]; simpa only [seqCoord_lp_nat_apply] using
    mem_ker_uniBackwardShiftCLM_pow_iff (E := lp (fun _ : ℕ ↦ 𝕜) p) hw_ne
      (isUniBackwardInv_lp (fun m ↦ (hw_pos m).le) hw_bdd) n u

/-- Invariance of `lp (fun _ : ℕ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) under the reciprocal weighted forward
shift. -/
theorem isUniForwardInv_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℕ → ℝ}
    (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    IsUniForwardInv 𝕜 (lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) := fun f ↦ by
  let δ : ℝ := ⨅ n : ℕ, w (n + 1)
  let g : ℕ → 𝕜 := Nat.rec 0 (fun n _ ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹ * f n)
  have hstep (n : ℕ) : ‖g (n + 1)‖ ≤ δ⁻¹ * ‖f n‖ := by
    change ‖((w (n + 1) : ℝ) : 𝕜)⁻¹ * f n‖ ≤ δ⁻¹ * ‖f n‖
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos (pos_of_pos_iInf hw_lb n)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hw_lb (iInf_le_of_pos_iInf hw_lb n)) (norm_nonneg _)
  have hg_mem : Memℓp g p := by
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨B, hB⟩ := f.memℓp.bddAbove
      refine memℓp_infty ⟨δ⁻¹ * max B 0, fun _ ⟨k, hk⟩ ↦ hk ▸ ?_⟩
      cases k with
      | zero => change ‖(0 : 𝕜)‖ ≤ _; rw [norm_zero]; positivity
      | succ n => exact (hstep n).trans (mul_le_mul_of_nonneg_left
          ((hB ⟨n, rfl⟩).trans (le_max_left B 0)) (inv_nonneg.mpr hw_lb.le))
    · have hp_pos : 0 < p.toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
      refine memℓp_gen ((summable_nat_add_iff 1).mp (((f.memℓp.summable hp_pos).mul_left
        (δ⁻¹ ^ p.toReal)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_))
      calc ‖g (n + 1)‖ ^ p.toReal ≤ (δ⁻¹ * ‖f n‖) ^ p.toReal :=
            Real.rpow_le_rpow (norm_nonneg _) (hstep n) hp_pos.le
        _ = δ⁻¹ ^ p.toReal * ‖f n‖ ^ p.toReal :=
            Real.mul_rpow (inv_nonneg.mpr hw_lb.le) (norm_nonneg _)
  exact ⟨⟨g, hg_mem⟩, rfl, fun _ ↦ rfl⟩

/-- **Unilateral weighted forward shift on `ℓ^p(ℕ, 𝕜)`** (`1 ≤ p ≤ ∞`) when `0 < ⨅ n, w (n + 1)`.
-/
noncomputable def lpUniForwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p :=
  uniForwardShiftCLM (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_lp hw_lb)

@[simp, grind =] theorem lpUniForwardShiftCLM_apply_zero {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    lpUniForwardShiftCLM p w hw_lb x 0 = 0 := by
  rw [lpUniForwardShiftCLM]; simpa only [seqCoord_lp_nat_apply] using coord_uniForwardShiftCLM_zero
    (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_lp hw_lb) x

@[simp, grind =] theorem lpUniForwardShiftCLM_apply_succ {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (x : lp (fun _ : ℕ ↦ 𝕜) p)
    (j : ℕ) : lpUniForwardShiftCLM p w hw_lb x (j + 1) = ((w (j + 1) : ℝ) : 𝕜)⁻¹ * x j := by
  rw [lpUniForwardShiftCLM]; simpa only [seqCoord_lp_nat_apply] using coord_uniForwardShiftCLM_succ
    (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_lp hw_lb) x j

/-- Exact coordinate formula for iterates of `lpUniForwardShiftCLM`. -/
theorem lpUniForwardShiftCLM_pow_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) (k : ℕ) :
    ((lpUniForwardShiftCLM p w hw_lb ^ n) x) k =
      if k < n then 0 else ((blockProd w (k - n + 1) n : ℝ) : 𝕜)⁻¹ * x (k - n) := by
  rw [lpUniForwardShiftCLM]; simpa only [seqCoord_lp_nat_apply,
    prod_range_inv_succ_eq_inv_blockProd] using coord_uniForwardShiftCLM_pow
      (E := lp (fun _ : ℕ ↦ 𝕜) p) (fun n ↦ ((w (n + 1) : ℝ) : 𝕜)⁻¹) (isUniForwardInv_lp hw_lb) n x k

/-- Exact action of `S_w^n` on a canonical unit vector `lp.single p j 1` in `ℓ^p(ℕ, 𝕜)`. -/
theorem lpUniForwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n j : ℕ) :
    (lpUniForwardShiftCLM p w hw_lb ^ n) (lp.single p j (1 : 𝕜)) =
      ((blockProd w (j + 1) n : ℝ) : 𝕜)⁻¹ • lp.single p (j + n) (1 : 𝕜) := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [lpUniForwardShiftCLM_pow_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    lp.single_apply, Pi.single_apply, lp.single_apply, Pi.single_apply]
  by_cases hk : k < n
  · simp [hk, show k ≠ j + n by omega]
  · by_cases hkj : k = j + n
    · subst hkj; simp [Nat.not_lt.mpr (Nat.le_add_left n j)]
    · simp [hk, hkj, show k - n ≠ j by omega]

@[simp, grind =] theorem norm_lpUniForwardShiftCLM_pow_single {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n j : ℕ) :
    ‖(lpUniForwardShiftCLM p w hw_lb ^ n) (lp.single p j (1 : 𝕜))‖ =
      (blockProd w (j + 1) n)⁻¹ := by
  rw [lpUniForwardShiftCLM_pow_single, norm_smul,
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_one, mul_one,
    norm_ofReal_inv_blockProd (pos_of_pos_iInf hw_lb) (Nat.succ_pos j)]

/-- **Uniform norm bound on `S_w^n` on `ℓ^p(ℕ, 𝕜)`**: `‖S_w^n x‖ ≤ ‖x‖ / r` when
`0 < r ≤ blockProd w (i + 1) n` for all `i : ℕ`. -/
theorem norm_lpUniForwardShiftCLM_pow_apply_le {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) (n : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : ∀ i : ℕ, r ≤ blockProd w (i + 1) n) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    ‖(lpUniForwardShiftCLM p w hw_lb ^ n) x‖ ≤ ‖x‖ / r := by
  rw [div_eq_inv_mul]; refine norm_lp_le_of_shift_sub (inv_nonneg.mpr hr0.le) n fun k ↦ ?_
  rw [lpUniForwardShiftCLM_pow_apply]; split_ifs
  · simp
  · rw [norm_mul, norm_ofReal_inv_blockProd (pos_of_pos_iInf hw_lb) (Nat.succ_pos _)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr0 (hr (k - n))) (norm_nonneg _)

/-- Operator norm bound `‖lpUniForwardShiftCLM‖ ≤ (⨅ n, w (n + 1))⁻¹`. -/
theorem norm_lpUniForwardShiftCLM_le {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    ‖lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb‖ ≤ (⨅ n : ℕ, w (n + 1))⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hw_lb.le) fun x ↦ ?_
  simpa only [pow_one, div_eq_inv_mul] using norm_lpUniForwardShiftCLM_pow_apply_le p w hw_lb 1
    hw_lb (fun i ↦ by simpa only [blockProd_one] using iInf_le_of_pos_iInf hw_lb i) x

/-- `lpUniForwardShiftCLM` is a right inverse of `lpUniBackwardShiftCLM`. -/
theorem rightInverse_lpUniForwardShiftCLM {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1)) :
    Function.RightInverse (lpUniForwardShiftCLM (𝕜 := 𝕜) p w hw_lb)
      (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) := fun x ↦ by
  rw [lpUniBackwardShiftCLM, lpUniForwardShiftCLM]
  exact uniBackwardShiftCLM_uniForwardShiftCLM_eq_self (E := lp (fun _ : ℕ ↦ 𝕜) p)
    (fun j ↦ RCLike.ofReal_ne_zero.mpr (hw_pos j).ne') (fun _ ↦ rfl) _ _ x

/-- Iterate right-inverse identity `(B_w^n) ((S_w^n) x) = x` on `ℓ^p(ℕ, 𝕜)`. -/
theorem lpUniBackwardShiftCLM_pow_lpUniForwardShiftCLM_pow {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1))
    (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) :
    (lpUniBackwardShiftCLM p w hw_pos hw_bdd ^ n) ((lpUniForwardShiftCLM p w hw_lb ^ n) x) = x := by
  rw [lpUniBackwardShiftCLM, lpUniForwardShiftCLM]
  exact uniBackwardShiftCLM_pow_uniForwardShiftCLM_pow (E := lp (fun _ : ℕ ↦ 𝕜) p)
    (fun j ↦ RCLike.ofReal_ne_zero.mpr (hw_pos j).ne') (fun _ ↦ rfl) _ _ n x

/-- **Surjectivity characterization on `ℓ^p(ℕ, 𝕜)`**: `B_w` is surjective iff `0 < ⨅ n, w (n + 1)`.
-/
theorem surjective_lpUniBackwardShiftCLM_iff {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) :
    Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      0 < ⨅ n : ℕ, w (n + 1) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have hp0 : p ≠ 0 := hp_pos.ne'
  refine ⟨fun hsurj ↦ ?_,
    fun hw_lb ↦ (rightInverse_lpUniForwardShiftCLM p w hw_pos hw_bdd hw_lb).surjective⟩
  obtain ⟨C, hC_pos, hC⟩ :=
    (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd).exists_preimage_norm_le hsurj
  refine pos_iInf_of_exists_pos_le ⟨C⁻¹, inv_pos.mpr hC_pos, fun n ↦ ?_⟩
  obtain ⟨x, hx_eq, hx_norm⟩ := hC (lp.single p n (1 : 𝕜))
  rw [lp.norm_single hp_pos, norm_one, mul_one] at hx_norm
  have h1 : (1 : ℝ) = w (n + 1) * ‖x (n + 1)‖ := by
    have hc := congrArg (fun f : lp (fun _ : ℕ ↦ 𝕜) p ↦ ‖f n‖) hx_eq
    simpa only [lpUniBackwardShiftCLM_apply, lp.single_apply_self, norm_one, norm_mul,
      RCLike.norm_ofReal, abs_of_pos (hw_pos n)] using hc.symm
  exact (inv_le_iff_one_le_mul₀ hC_pos).mpr (h1.le.trans (mul_le_mul_of_nonneg_left
    ((lp.norm_apply_le_norm hp0 x (n + 1)).trans hx_norm) (hw_pos n).le))

/-- **Disjoint-support norm bound on `ℓ^p(ℕ, 𝕜)`**: `‖S_w^n x‖ ≤ ‖S_w^n x + u‖` when
`u ∈ ker(B_w^n)`. -/
theorem norm_lpUniForwardShiftCLM_pow_le_add_ker {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
    (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))) (hw_lb : 0 < ⨅ n : ℕ, w (n + 1))
    (n : ℕ) (x : lp (fun _ : ℕ ↦ 𝕜) p) {u : lp (fun _ : ℕ ↦ 𝕜) p}
    (hu : u ∈ LinearMap.ker (((lpUniBackwardShiftCLM p w hw_pos hw_bdd) ^ n).toLinearMap)) :
    ‖(lpUniForwardShiftCLM p w hw_lb ^ n) x‖ ≤ ‖(lpUniForwardShiftCLM p w hw_lb ^ n) x + u‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hu0 := (mem_ker_lpUniBackwardShiftCLM_pow_iff p w hw_pos hw_bdd n u).mp hu
  refine lp.norm_mono hp0 fun k ↦ ?_
  by_cases hk : k < n
  · simp [lpUniForwardShiftCLM_pow_apply, hk]
  · simp [hu0 k (Nat.le_of_not_lt hk)]

end LpNatShifts

/-! ### Section 6: Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `w ≡ 2` defines a continuous, surjective unilateral backward shift on
`C₀(ℕ, 𝕜)` and `lp (fun _ : ℕ ↦ 𝕜) p`. -/
theorem const_two_uniBackwardShift_surjective (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let w : ℕ → ℝ := fun _ ↦ 2
    have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun _ ↦ by norm_num
    have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
      ⟨2, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
    Nontrivial C₀(ℕ, 𝕜) ∧ Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) ∧
      Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ∧
      Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) := by
  dsimp only
  have hw_lb : 0 < ⨅ n : ℕ, (fun _ : ℕ ↦ (2 : ℝ)) (n + 1) :=
    pos_iInf_of_exists_pos_le ⟨2, by norm_num, fun _ ↦ le_rfl⟩
  exact ⟨c0_nat_nontrivial 𝕜, lp_nat_nontrivial 𝕜 p,
    (surjective_c0UniBackwardShiftCLM_iff _ _ _).mpr hw_lb,
    (surjective_lpUniBackwardShiftCLM_iff p _ _ _).mpr hw_lb⟩

/-- Negative witness (bounded, non-surjective): `w n = (n + 1)⁻¹` defines a continuous
unilateral backward shift on `C₀(ℕ, 𝕜)` and `lp (fun _ : ℕ ↦ 𝕜) p` that is not surjective. -/
theorem harmonic_decay_uniBackwardShift_not_surjective (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    let w : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hw_pos : ∀ n : ℕ, 0 < w (n + 1) := fun n ↦ by positivity
    have hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) :=
      ⟨1, Set.forall_mem_range.mpr fun n ↦
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    ¬ Function.Surjective (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ∧
      ¬ Function.Surjective (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) := by
  dsimp only
  have hnot_lb : ¬ 0 < ⨅ n : ℕ, (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := not_pos_iInf_of_forall_lt fun δ hδ ↦
    let ⟨N, hN⟩ := exists_nat_gt δ⁻¹; ⟨N, inv_lt_of_inv_lt₀ hδ (by push_cast; linarith)⟩
  exact ⟨fun hs ↦ hnot_lb ((surjective_c0UniBackwardShiftCLM_iff _ _ _).mp hs),
    fun hs ↦ hnot_lb ((surjective_lpUniBackwardShiftCLM_iff p _ _ _).mp hs)⟩

/-- Negative witness (unbounded): `w n = n + 1` admits no continuous unilateral backward shift
on `C₀(ℕ, 𝕜)` or `lp (fun _ : ℕ ↦ 𝕜) p`. -/
theorem nat_succ_uniBackwardShift_not_continuous (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    let w : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    (¬ ∃ T : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜),
      ∀ (x : C₀(ℕ, 𝕜)) (n : ℕ), T x n = w (n + 1) • x (n + 1)) ∧
    (¬ ∃ T : lp (fun _ : ℕ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℕ ↦ 𝕜) p,
      ∀ (x : lp (fun _ : ℕ ↦ 𝕜) p) (n : ℕ), T x n = w (n + 1) • x (n + 1)) := by
  let w : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hw_nonneg : ∀ n : ℕ, 0 ≤ w (n + 1) := fun n ↦ by positivity
  have hnot_bdd : ¬ BddAbove (Set.range fun n : ℕ ↦ w (n + 1)) := fun ⟨M, hM⟩ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt M
    have hle := hM ⟨N, rfl⟩; dsimp only [w] at hle; push_cast at hle; linarith
  exact ⟨fun h ↦ hnot_bdd ((exists_c0UniBackwardShiftCLM_iff hw_nonneg).mp h),
    fun h ↦ hnot_bdd ((exists_lpUniBackwardShiftCLM_iff p hw_nonneg).mp h)⟩

end Witnesses

end SequenceSpace
