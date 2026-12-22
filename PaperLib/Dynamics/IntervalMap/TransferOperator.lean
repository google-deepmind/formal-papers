module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import PaperLib.Dynamics.IntervalMap.PiecewiseMonotone
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Ruelle Transfer Operators, Asymptotic Growth Rates, and Lasota–Yorke on $BV([0, 1))$

Under standard Lean axioms, transfer-operator infrastructure for piecewise strictly monotone
interval maps
`Dynamics.IsPiecewiseMonotoneWith T b` on $[0, 1)$:
1. Pointwise Ruelle transfer operator `Dynamics.intervalTransferOp`, linearity, monotonicity,
   Birkhoff-sum iterate formula, branch-sum representation, Borel measurability, and
   `Dynamics.IsPiecewiseMonotoneWith.subset_openCylinder_of_disjoint`.
2. Asymptotic growth rates `Dynamics.potentialTopGrowth`, `Dynamics.potentialTopRate`,
   `Dynamics.transferVolGrowth`, `Dynamics.transferVolRate`, Fekete threshold
   `Dynamics.potentialTopRate_lt_iff`, and positivity under topological exactness.
3. $BV([0, 1))$ continuity (`Dynamics.intervalTransferCLM`), Lasota–Yorke inequality
   (`Dynamics.exists_lasotaYorke_intervalTransferCLM`), and covering lower bound
   (`Dynamics.exists_covering_lower_bound_intervalTransferCLM`).
4. Positive (`betaMap 2`) and negative (`id`) witnesses.

## Main declarations

* `Dynamics.intervalTransferOp`, `Dynamics.IsPiecewiseMonotoneWith.iterate_intervalTransferOp`,
  `Dynamics.IsPiecewiseMonotoneWith.intervalTransferOp_eq_ambient_branch_sum`,
  `Dynamics.IsPiecewiseMonotoneWith.intervalTransferOp_eq_sum_refinedInv`,
  `Dynamics.IsPiecewiseMonotoneWith.measurable_intervalTransferOp`,
  `Dynamics.IsPiecewiseMonotoneWith.subset_openCylinder_of_disjoint`: pointwise Ruelle transfer
  operator and cylinder containment.
* `Dynamics.potentialTopGrowth`, `Dynamics.potentialTopRate`, `Dynamics.transferVolGrowth`,
  `Dynamics.transferVolRate`, `Dynamics.potentialTopRate_lt_iff`,
  `Dynamics.IsPiecewiseMonotoneWith.exp_le_transferVolRate_of_isTopologicallyExactOn`,
  `Dynamics.IsPiecewiseMonotoneWith.transferVolRate_pos_of_isTopologicallyExactOn`: asymptotic
  growth rates and Fekete threshold.
* `Dynamics.intervalTransferOp_var_bound`, `Dynamics.intervalTransferCLM`,
  `Dynamics.exists_lasotaYorke_intervalTransferCLM`,
  `Dynamics.exists_covering_lower_bound_intervalTransferCLM`: continuous linear transfer operator
  on $BV([0, 1))$, Lasota–Yorke inequality, and covering lower bound.
* `Dynamics.intervalTransferOp_betaMap_two_zero_one`,
  `Dynamics.potentialTopRate_lt_transferVolRate_betaMap_two_zero`,
  `Dynamics.not_potentialTopRate_lt_transferVolRate_id_zero`: positive and negative witnesses.
-/

@[expose] public section

namespace Dynamics

/-! ### Section 1: Pointwise Ruelle transfer operator -/

section PointwiseTransferOperator
open Function MeasureTheory Set

/-- Pointwise Ruelle transfer operator $\mathcal{L}_{T,\varphi} w(x) = \sum_{y \in [0,1),\,
T(y)=x} e^{\varphi(y)} w(y)$. -/
noncomputable def intervalTransferOp (T : ℝ → ℝ) (φ w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | T y = x}, Real.exp (φ y) * w y

lemma intervalTransferOp_def (T : ℝ → ℝ) (φ w : ℝ → ℝ) (x : ℝ) :
    intervalTransferOp T φ w x =
      ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | T y = x}, Real.exp (φ y) * w y := rfl

/-- Additivity of `intervalTransferOp T φ` at any point `x` with finitely many preimages. -/
theorem intervalTransferOp_add {T φ w₁ w₂ : ℝ → ℝ} {x : ℝ}
    (hfin : {y ∈ Set.Ico (0 : ℝ) 1 | T y = x}.Finite) :
    intervalTransferOp T φ (w₁ + w₂) x =
      intervalTransferOp T φ w₁ x + intervalTransferOp T φ w₂ x := by
  simp only [intervalTransferOp_def, Pi.add_apply, mul_add,
    finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_add_distrib]

/-- Real scalar homogeneity of `intervalTransferOp T φ`. -/
theorem intervalTransferOp_smul (T φ : ℝ → ℝ) (c : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    intervalTransferOp T φ (c • w) x = c * intervalTransferOp T φ w x := by
  rw [intervalTransferOp_def, intervalTransferOp_def, mul_finsum_mem]
  exact finsum_mem_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Nonnegativity of `intervalTransferOp T φ w x` when `w ≥ 0` on $[0, 1)$. -/
theorem intervalTransferOp_nonneg {T φ w : ℝ → ℝ} (hw : ∀ y ∈ Set.Ico (0 : ℝ) 1, 0 ≤ w y)
    (x : ℝ) : 0 ≤ intervalTransferOp T φ w x :=
  finsum_nonneg fun y ↦ finsum_nonneg fun hy ↦ mul_nonneg (Real.exp_nonneg _) (hw y hy.1)

/-- Monotonicity of `intervalTransferOp T φ` at any point `x` with finitely many preimages. -/
theorem intervalTransferOp_mono {T φ w₁ w₂ : ℝ → ℝ} {x : ℝ}
    (hfin : {y ∈ Set.Ico (0 : ℝ) 1 | T y = x}.Finite)
    (hle : ∀ y ∈ Set.Ico (0 : ℝ) 1, w₁ y ≤ w₂ y) :
    intervalTransferOp T φ w₁ x ≤ intervalTransferOp T φ w₂ x := by
  simp only [intervalTransferOp_def, finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact Finset.sum_le_sum fun y hy ↦
    mul_le_mul_of_nonneg_left (hle y (hfin.mem_toFinset.mp hy).1) (Real.exp_nonneg _)

/-- Congruence of `intervalTransferOp` under potentials and weights agreeing on $[0, 1)$. -/
lemma intervalTransferOp_congr_Ico {T φ₁ φ₂ w₁ w₂ : ℝ → ℝ}
    (hφ : EqOn φ₁ φ₂ (Set.Ico 0 1)) (hw : EqOn w₁ w₂ (Set.Ico 0 1)) (x : ℝ) :
    intervalTransferOp T φ₁ w₁ x = intervalTransferOp T φ₂ w₂ x :=
  finsum_mem_congr rfl fun _ hy ↦ by rw [hφ hy.1, hw hy.1]

/-- `intervalTransferOp T φ w x = 0` for $x \notin [0, 1)$ when $T$ maps $[0, 1)$ into itself. -/
lemma intervalTransferOp_of_notMem_Ico {T : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (φ w : ℝ → ℝ) {x : ℝ} (hx : x ∉ Ico (0 : ℝ) 1) : intervalTransferOp T φ w x = 0 := by
  rw [intervalTransferOp_def, show {y ∈ Ico (0 : ℝ) 1 | T y = x} = ∅ from
    eq_empty_iff_forall_notMem.mpr fun _ ⟨hyI, hyx⟩ ↦ hx (hyx ▸ hT hyI), finsum_mem_empty]

private lemma partition_Ico_unique {K : ℕ} {c : Fin (K + 1) → ℝ} (hc : StrictMono c)
    (h0 : c 0 = 0) (h1 : c (Fin.last K) = 1) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃! j : Fin K, y ∈ Ico (c j.castSucc) (c j.succ) := by
  let F := Finset.univ.filter fun r : Fin (K + 1) ↦ c r ≤ y
  have hFne : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0.symm ▸ hy.1⟩⟩
  let r := F.max' hFne; have hcr : c r ≤ y := (Finset.mem_filter.mp (Finset.max'_mem F hFne)).2
  have hr_lt : r.val < K := by
    by_contra hge; have hre : r = Fin.last K := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hre, h1] at hcr; linarith [hy.2]
  let j : Fin K := ⟨r.val, hr_lt⟩
  have hj : y ∈ Ico (c j.castSucc) (c j.succ) := ⟨hcr, by
    by_contra hge; push Not at hge
    have hle : j.succ ≤ r :=
      Finset.le_max' F j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
    exact absurd (Fin.le_iff_val_le_val.mp hle) (by simp [j])⟩
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · linarith [hj'.2, hj.1, hc.monotone (Fin.le_iff_val_le_val.mpr
      (by simp [Fin.val_succ, Fin.val_castSucc]; omega) : j'.succ ≤ j.castSucc)]
  · linarith [hj.2, hj'.1, hc.monotone (Fin.le_iff_val_le_val.mpr
      (by simp [Fin.val_succ, Fin.val_castSucc]; omega) : j.succ ≤ j'.castSucc)]

private lemma finsum_preimage_Ico_eq_partition_sum {K : ℕ} {c : Fin (K + 1) → ℝ}
    (hc : StrictMono c) (h0 : c 0 = 0) (h1 : c (Fin.last K) = 1) {F f : ℝ → ℝ}
    {g : Fin K → ℝ → ℝ}
    (hg_mem : ∀ j z, z ∈ F '' Ioo (c j.castSucc) (c j.succ) → g j z ∈ Ioo (c j.castSucc) (c j.succ))
    (hg_inv : ∀ j z, z ∈ F '' Ioo (c j.castSucc) (c j.succ) → F (g j z) = z)
    (hg_left : ∀ j y, y ∈ Ioo (c j.castSucc) (c j.succ) → g j (F y) = y)
    {x : ℝ} (hfin : {y ∈ Ico (0 : ℝ) 1 | F y = x}.Finite) :
    (∑ᶠ y ∈ {y ∈ Ico (0 : ℝ) 1 | F y = x}, f y) =
      (∑ j : Fin K, ({F (c j.castSucc)} : Set ℝ).indicator (fun _ ↦ f (c j.castSucc)) x) +
      (∑ j : Fin K, (F '' Ioo (c j.castSucc) (c j.succ)).indicator (fun z ↦ f (g j z)) x) := by
  classical
  have hsub : ∀ j : Fin K, Ico (c j.castSucc) (c j.succ) ⊆ Ico (0 : ℝ) 1 := fun j _ hy ↦
    ⟨(h0 ▸ hc.monotone (Fin.zero_le j.castSucc)).trans hy.1,
      hy.2.trans_le (h1 ▸ hc.monotone (Fin.le_last j.succ))⟩
  let A := Finset.univ.filter fun j : Fin K ↦ F (c j.castSucc) = x
  let B := Finset.univ.filter fun j : Fin K ↦ x ∈ F '' Ioo (c j.castSucc) (c j.succ)
  have hdisj : Disjoint (A.image fun j ↦ c j.castSucc) (B.image fun j ↦ g j x) :=
    Finset.disjoint_left.mpr fun y hyA hyB ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyA; obtain ⟨j, hjB, heq⟩ := Finset.mem_image.mp hyB
      have hm := heq ▸ hg_mem j x (Finset.mem_filter.mp hjB).2
      have hiu := (partition_Ico_unique hc h0 h1
        (hsub i ⟨le_rfl, hc i.castSucc_lt_succ⟩)).unique
        ⟨le_rfl, hc i.castSucc_lt_succ⟩ ⟨hm.1.le, hm.2⟩
      subst hiu; linarith [hm.1]
  have hset : hfin.toFinset = (A.image fun j ↦ c j.castSucc) ∪ (B.image fun j ↦ g j x) := by
    ext y; simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, A, B]
    refine ⟨fun ⟨hyI, hyx⟩ ↦ ?_, fun h ↦ h.elim
      (fun ⟨j, hjx, hj⟩ ↦ hj ▸ ⟨hsub j ⟨le_rfl, hc j.castSucc_lt_succ⟩, hjx⟩)
      (fun ⟨j, hxj, hj⟩ ↦ hj ▸ ⟨hsub j ⟨(hg_mem j x hxj).1.le, (hg_mem j x hxj).2⟩,
        hg_inv j x hxj⟩)⟩
    obtain ⟨j, hj, _⟩ := partition_Ico_unique hc h0 h1 hyI
    rcases eq_or_lt_of_le hj.1 with hbp | hgt
    · exact Or.inl ⟨j, hbp ▸ hyx, hbp⟩
    · exact Or.inr ⟨j, ⟨y, ⟨hgt, hj.2⟩, hyx⟩, hyx ▸ hg_left j y ⟨hgt, hj.2⟩⟩
  have hinjA : Set.InjOn (fun j : Fin K ↦ c j.castSucc) (A : Set (Fin K)) := fun _ _ _ _ h ↦
    Fin.castSucc_inj.mp (hc.injective h)
  have hinjB : Set.InjOn (fun j : Fin K ↦ g j x) (B : Set (Fin K)) := fun i hi j hj h ↦ by
    dsimp only at h; have hmi := hg_mem i x (Finset.mem_filter.mp hi).2
    have hmj : g i x ∈ Ioo (c j.castSucc) (c j.succ) := h ▸ hg_mem j x (Finset.mem_filter.mp hj).2
    exact (partition_Ico_unique hc h0 h1 (hsub i ⟨hmi.1.le, hmi.2⟩)).unique
      ⟨hmi.1.le, hmi.2⟩ ⟨hmj.1.le, hmj.2⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, hset, Finset.sum_union hdisj,
    Finset.sum_image hinjA, Finset.sum_image hinjB, Finset.sum_filter, Finset.sum_filter]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : F (c j.castSucc) = x <;> [simp [h]; simp [h, Ne.symm h]]

namespace IsPiecewiseMonotoneWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}

/-- Ambient branch-sum decomposition of `intervalTransferOp T φ w x` on $\mathbb{R}$. -/
theorem intervalTransferOp_eq_ambient_branch_sum (hd : IsPiecewiseMonotoneWith T b)
    (φ w : ℝ → ℝ) (x : ℝ) :
    intervalTransferOp T φ w x =
      (∑ i : Fin N, ({T (b i.castSucc)} : Set ℝ).indicator
        (fun _ ↦ Real.exp (φ (b i.castSucc)) * w (b i.castSucc)) x) +
      (∑ i : Fin N, (openBranchImage T b i).indicator
        (fun z ↦ Real.exp (φ (branchInv T b i z)) * w (branchInv T b i z)) x) :=
  finsum_preimage_Ico_eq_partition_sum hd.strictMono_breakpoint hd.breakpoint_zero
    hd.breakpoint_last (g := branchInv T b) (fun i _ h ↦ branchInv_mem_openBranch i h)
    (fun i _ h ↦ branchInv_right_inv i h) (fun i _ h ↦ hd.branchInv_left_inv i h)
    (hd.finite_preimage_Ico x)

/-- Branch-sum representation of `intervalTransferOp T φ w` on `Set.Ico (0 : ℝ) 1`. -/
theorem intervalTransferOp_eq_sum_refinedInv (hd : IsPiecewiseMonotoneWith T b)
    (φ w : ℝ → ℝ) (x : Set.Ico (0 : ℝ) 1) :
    intervalTransferOp T φ w x.val =
      ∑ a : Fin N ⊕ Fin N, (refinedDomain T b a).indicator
        (fun z ↦ Real.exp (φ (refinedInv T b a z).val) * w (refinedInv T b a z).val) x := by
  rw [hd.intervalTransferOp_eq_ambient_branch_sum φ w x.val, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · by_cases hx : x.val = T (b i.castSucc)
    · rw [indicator_of_mem (mem_singleton_iff.mpr hx),
        indicator_of_mem (by simpa [refinedDomain_inl] using hx),
        refinedInv_inl, coe_restrictIcoMap_const (hd.breakpoint_castSucc_mem_Ico i)]
    · rw [indicator_of_notMem (by simpa using hx),
        indicator_of_notMem (by simpa [refinedDomain_inl] using hx)]
  · by_cases hx : x.val ∈ openBranchImage T b i
    · rw [indicator_of_mem hx, indicator_of_mem (by simpa [refinedDomain_inr] using hx),
        refinedInv_inr, coe_restrictIcoMap_of_mem
          (hd.openBranch_subset_Ico i (branchInv_mem_openBranch i hx))]
    · rw [indicator_of_notMem hx, indicator_of_notMem (by simpa [refinedDomain_inr] using hx)]

/-- Every point $x \in \mathbb{R}$ has finitely many preimages under $T^{[n]}$ in $[0, 1)$. -/
theorem finite_preimage_iterate_Ico (hd : IsPiecewiseMonotoneWith T b) (n : ℕ) (x : ℝ) :
    {y ∈ Ico (0 : ℝ) 1 | (T^[n]) y = x}.Finite := by
  induction n generalizing x with
  | zero => exact (finite_singleton x).subset fun _ hy ↦ by simpa using hy.2
  | succ k ih =>
    refine ((hd.finite_preimage_Ico x).biUnion fun z _ ↦ ih z).subset fun y ⟨hyI, hyx⟩ ↦ ?_
    rw [Function.iterate_succ_apply'] at hyx
    exact mem_biUnion ⟨hd.mapsTo_Ico.iterate k hyI, hyx⟩ ⟨hyI, rfl⟩

/-- Cardinality bound $|\{y \in [0, 1) : T^{[n]}(y) = x\}| \le (2N)^n$. -/
theorem ncard_preimage_iterate_Ico_le (hd : IsPiecewiseMonotoneWith T b) (n : ℕ) (x : ℝ) :
    {y ∈ Ico (0 : ℝ) 1 | (T^[n]) y = x}.ncard ≤ (2 * N) ^ n := by
  induction n generalizing x with
  | zero =>
    rcases (show {y ∈ Ico (0 : ℝ) 1 | (T^[0]) y = x}.Subsingleton from fun _ h1 _ h2 ↦ by
      simpa using h1.2.trans h2.2.symm).eq_empty_or_singleton with h | ⟨_, h⟩ <;> rw [h] <;> simp
  | succ k ih =>
    classical
    have hZ := hd.finite_preimage_Ico x
    have hbi : ∀ (s : Finset ℝ) (f : ℝ → Set ℝ), (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
      intro s f; induction s using Finset.induction with
      | empty => simp
      | @insert a t ha ihs =>
        rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
        exact (ncard_union_le _ _).trans (Nat.add_le_add_left ihs _)
    have hsub : {y ∈ Ico (0 : ℝ) 1 | (T^[k + 1]) y = x} ⊆
        ⋃ z ∈ hZ.toFinset, {y ∈ Ico (0 : ℝ) 1 | (T^[k]) y = z} := fun y ⟨hyI, hyx⟩ ↦ by
      rw [Function.iterate_succ_apply'] at hyx
      exact mem_biUnion (hZ.mem_toFinset.mpr ⟨hd.mapsTo_Ico.iterate k hyI, hyx⟩) ⟨hyI, rfl⟩
    refine ((ncard_le_ncard hsub
      (hZ.toFinset.finite_toSet.biUnion fun z _ ↦ hd.finite_preimage_iterate_Ico k z)).trans
      ((hbi _ _).trans (Finset.sum_le_sum fun z _ ↦ ih z))).trans ?_
    rw [Finset.sum_const, smul_eq_mul, ← ncard_eq_toFinset_card _ hZ, pow_succ']
    exact Nat.mul_le_mul_right _ (hd.ncard_preimage_Ico_le x)

/-- Birkhoff-sum iterate formula for `(intervalTransferOp T φ)^[n] w x` on $x \in [0, 1)$. -/
theorem iterate_intervalTransferOp (hd : IsPiecewiseMonotoneWith T b) (φ w : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (intervalTransferOp T φ)^[n] w x =
      ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | (T^[n]) y = x},
        Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) y)) * w y := by
  classical
  induction n generalizing x with
  | zero =>
    rw [iterate_zero, id_eq, show {y ∈ Ico (0 : ℝ) 1 | (T^[0]) y = x} = {x} from by
      ext y; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩, finsum_mem_singleton]; simp
  | succ m ih =>
    have hZ := hd.finite_preimage_Ico x
    have hstep : ∀ z ∈ hZ.toFinset,
        Real.exp (φ z) * (intervalTransferOp T φ)^[m] w z =
          ∑ y ∈ (hd.finite_preimage_iterate_Ico m z).toFinset,
            Real.exp (∑ k ∈ Finset.range (m + 1), φ ((T^[k]) y)) * w y := fun z hz ↦ by
      rw [ih (hZ.mem_toFinset.mp hz).1,
        finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico m z), Finset.mul_sum]
      exact Finset.sum_congr rfl fun y hy ↦ by
        rw [Finset.sum_range_succ, Real.exp_add,
          ((hd.finite_preimage_iterate_Ico m z).mem_toFinset.mp hy).2]; ring
    rw [Function.iterate_succ_apply', intervalTransferOp_def,
      finsum_mem_eq_finite_toFinset_sum _ hZ,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico (m + 1) x),
      Finset.sum_congr rfl hstep,
      ← Finset.sum_biUnion fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun y h1 h2 ↦
        hne (((hd.finite_preimage_iterate_Ico m z₁).mem_toFinset.mp h1).2.symm.trans
          ((hd.finite_preimage_iterate_Ico m z₂).mem_toFinset.mp h2).2)]
    refine Finset.sum_congr (by
      ext y; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact ⟨fun ⟨z, ⟨_, hzx⟩, hyI, hym⟩ ↦ ⟨hyI, by rw [Function.iterate_succ_apply', hym, hzx]⟩,
        fun ⟨hyI, hym1⟩ ↦ ⟨(T^[m]) y, ⟨hd.mapsTo_Ico.iterate m hyI,
          by rwa [Function.iterate_succ_apply'] at hym1⟩, hyI, rfl⟩⟩) fun _ _ ↦ rfl

/-- Birkhoff-sum iterate formula valid on all of $\mathbb{R}$ for $n \ge 1$. -/
theorem iterate_intervalTransferOp_of_pos (hd : IsPiecewiseMonotoneWith T b) (φ w : ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (intervalTransferOp T φ)^[n] w x =
      ∑ᶠ y ∈ {y ∈ Set.Ico (0 : ℝ) 1 | (T^[n]) y = x},
        Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) y)) * w y := by
  by_cases hx : x ∈ Ico (0 : ℝ) 1
  · exact hd.iterate_intervalTransferOp φ w n hx
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Function.iterate_succ_apply', intervalTransferOp_of_notMem_Ico hd.mapsTo_Ico _ _ hx,
      show {y ∈ Ico (0 : ℝ) 1 | (T^[k + 1]) y = x} = ∅ from eq_empty_iff_forall_notMem.mpr
        fun _ ⟨hyI, hyx⟩ ↦ hx (hyx ▸ hd.mapsTo_Ico.iterate (k + 1) hyI), finsum_mem_empty]

/-- Borel measurability of `intervalTransferOp T φ w` for Borel measurable `φ` and `w`. -/
theorem measurable_intervalTransferOp (hd : IsPiecewiseMonotoneWith T b) {φ w : ℝ → ℝ}
    (hφ : Measurable φ) (hw : Measurable w) : Measurable (intervalTransferOp T φ w) := by
  rw [show intervalTransferOp T φ w =
      (fun x ↦ ∑ i : Fin N, ({T (b i.castSucc)} : Set ℝ).indicator
        (fun _ ↦ Real.exp (φ (b i.castSucc)) * w (b i.castSucc)) x) +
      fun x ↦ ∑ i : Fin N, (openBranchImage T b i).indicator
        (fun z ↦ Real.exp (φ (branchInv T b i z)) * w (branchInv T b i z)) x from
    funext (hd.intervalTransferOp_eq_ambient_branch_sum φ w)]
  exact Measurable.add
    (Finset.measurable_sum Finset.univ fun _ _ ↦
      measurable_const.indicator (measurableSet_singleton _))
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (((Real.continuous_exp.measurable.comp (hφ.comp (hd.measurable_branchInv i))).mul
        (hw.comp (hd.measurable_branchInv i)))).indicator (hd.measurableSet_openBranchImage i))

/-- Borel measurability of every iterate `(intervalTransferOp T φ)^[n] w`. -/
theorem measurable_iterate_intervalTransferOp (hd : IsPiecewiseMonotoneWith T b) {φ w : ℝ → ℝ}
    (hφ : Measurable φ) (hw : Measurable w) (n : ℕ) :
    Measurable ((intervalTransferOp T φ)^[n] w) := by
  induction n with
  | zero => simpa using hw
  | succ _ ih => rw [Function.iterate_succ_apply']; exact hd.measurable_intervalTransferOp hφ ih


/-- Any nonempty convex subset `J ⊆ [0, 1)` disjoint from all preimages of breakpoints up to
time `n - 1` lies inside a single open rank-`n` cylinder `openCylinder T b n u`. -/
lemma subset_openCylinder_of_disjoint (hd : IsPiecewiseMonotoneWith T b) {n : ℕ} (hn : 0 < n)
    {J : Set ℝ} (hJc : Convex ℝ J) (hJs : J ⊆ Ico (0 : ℝ) 1) (hJne : J.Nonempty)
    (hJd : ∀ x ∈ J, ∀ k : Fin n, ∀ i : Fin N, (T^[k.val]) x ≠ b i.castSucc) :
    ∃ u : Fin n → Fin N, J ⊆ openCylinder T b n u := by
  have hcyl : ∀ x ∈ J, ∃ u : Fin n → Fin N, x ∈ openCylinder T b n u := fun x hxJ ↦ by
    have hstep : ∀ k : Fin n, ∃ i : Fin N, (T^[k.val]) x ∈ openBranch b i := fun k ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.mp
        (hd.iUnion_branchAtom.symm ▸ hd.mapsTo_Ico.iterate k.val (hJs hxJ))
      rcases eq_or_lt_of_le (mem_branchAtom_iff.mp hi).1 with hbp | hgt
      · exact False.elim (hJd x hxJ k i hbp.symm)
      · exact ⟨i, mem_openBranch_iff.mpr ⟨hgt, (mem_branchAtom_iff.mp hi).2⟩⟩
    choose u hu using hstep; exact ⟨u, mem_openCylinder_iff.mpr ⟨hJs hxJ, hu⟩⟩
  obtain ⟨x₀, hx₀J⟩ := hJne; obtain ⟨u₀, hx₀u⟩ := hcyl x₀ hx₀J
  refine ⟨u₀, hJc.isPreconnected.subset_left_of_subset_union (hd.isOpen_openCylinder hn u₀)
    (isOpen_biUnion (s := {u | u ≠ u₀}) fun u _ ↦ hd.isOpen_openCylinder hn u)
    (disjoint_left.mpr fun _ hxU hxV ↦ by
      obtain ⟨u, hu_ne, hxW⟩ := mem_iUnion₂.mp hxV; apply hu_ne; funext k; by_contra hne
      exact disjoint_left.mp (hd.pairwise_disjoint_branchAtom hne)
        (openBranch_subset_branchAtom b (u k) ((mem_openCylinder_iff.mp hxW).2 k))
        (openBranch_subset_branchAtom b (u₀ k) ((mem_openCylinder_iff.mp hxU).2 k)))
    (fun x hxJ ↦ let ⟨u, hxu⟩ := hcyl x hxJ
      if hu : u = u₀ then Or.inl (by rwa [← hu]) else Or.inr (mem_biUnion hu hxu))
    ⟨x₀, hx₀J, hx₀u⟩⟩

end IsPiecewiseMonotoneWith
end PointwiseTransferOperator

/-! ### Section 2: Asymptotic growth rates -/

section GrowthRates
open Filter Function MeasureTheory Set

/-- Supremum exponential Birkhoff weight $\sup_{x \in [0, 1)} \exp(S_n \varphi(x))$. -/
noncomputable def potentialTopGrowth (T φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  sSup ((fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x))) '' Set.Ico 0 1)

lemma potentialTopGrowth_def (T φ : ℝ → ℝ) (n : ℕ) : potentialTopGrowth T φ n =
    sSup ((fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x))) '' Set.Ico 0 1) := rfl

/-- Asymptotic exponential growth rate $\limsup_{n\to\infty} \mathrm{potentialTopGrowth}^{1/n}$. -/
noncomputable def potentialTopRate (T φ : ℝ → ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (potentialTopGrowth T φ n) ^ ((n : ℝ)⁻¹)) Filter.atTop

lemma potentialTopRate_def (T φ : ℝ → ℝ) : potentialTopRate T φ =
    Filter.limsup (fun n : ℕ ↦ (potentialTopGrowth T φ n) ^ ((n : ℝ)⁻¹)) Filter.atTop := rfl

/-- Lebesgue integral volume growth $\int_{[0, 1)} (\mathcal{L}_{T, \varphi}^n 1)(x)\, dx$. -/
noncomputable def transferVolGrowth (T φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ico (0 : ℝ) 1, (intervalTransferOp T φ)^[n] 1 x

lemma transferVolGrowth_def (T φ : ℝ → ℝ) (n : ℕ) : transferVolGrowth T φ n =
    ∫ x in Set.Ico (0 : ℝ) 1, (intervalTransferOp T φ)^[n] 1 x := rfl

/-- Asymptotic volume growth rate $\limsup_{n \to \infty} (\mathrm{transferVolGrowth})^{1/n}$. -/
noncomputable def transferVolRate (T φ : ℝ → ℝ) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ (transferVolGrowth T φ n) ^ ((n : ℝ)⁻¹)) Filter.atTop

lemma transferVolRate_def (T φ : ℝ → ℝ) : transferVolRate T φ =
    Filter.limsup (fun n : ℕ ↦ (transferVolGrowth T φ n) ^ ((n : ℝ)⁻¹)) Filter.atTop := rfl

@[simp] lemma potentialTopGrowth_zero (T φ : ℝ → ℝ) : potentialTopGrowth T φ 0 = 1 := by
  have hne : (Set.Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  simp [potentialTopGrowth_def, hne]

@[simp] lemma transferVolGrowth_zero (T φ : ℝ → ℝ) : transferVolGrowth T φ 0 = 1 := by
  simp [transferVolGrowth_def]

/-- The image of $\exp(\sum_{k<n}\varphi(T^k x))$ on $[0, 1)$ is bounded above. -/
lemma bddAbove_exp_birkhoff_image {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ : BddAbove (φ '' Ico (0 : ℝ) 1)) (n : ℕ) :
    BddAbove ((fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x))) '' Ico 0 1) := by
  obtain ⟨M, hM⟩ := hφ; refine ⟨Real.exp (n * M), ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun k _ ↦ hM ⟨_, hT.iterate k hx, rfl⟩).trans
    (by simp))

/-- Every Birkhoff weight on $[0, 1)$ is at most `potentialTopGrowth T φ n`. -/
lemma exp_birkhoff_le_potentialTopGrowth {T φ : ℝ → ℝ}
    (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1)) (hφ : BddAbove (φ '' Ico (0 : ℝ) 1))
    (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x)) ≤ potentialTopGrowth T φ n :=
  le_csSup (bddAbove_exp_birkhoff_image hT hφ n) ⟨x, hx, rfl⟩

lemma potentialTopGrowth_pos {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ : BddAbove (φ '' Ico (0 : ℝ) 1)) (n : ℕ) : 0 < potentialTopGrowth T φ n :=
  (Real.exp_pos _).trans_le (exp_birkhoff_le_potentialTopGrowth hT hφ n ⟨le_rfl, zero_lt_one⟩)

lemma potentialTopGrowth_le_exp_mul {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    {M : ℝ} (hM : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M) (n : ℕ) :
    potentialTopGrowth T φ n ≤ Real.exp M ^ n := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
  rw [← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun k _ ↦ hM _ (hT.iterate k hx)).trans (by simp))

/-- Submultiplicativity of `potentialTopGrowth T φ`. -/
theorem potentialTopGrowth_add_le {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ : BddAbove (φ '' Ico (0 : ℝ) 1)) (m n : ℕ) :
    potentialTopGrowth T φ (m + n) ≤ potentialTopGrowth T φ m * potentialTopGrowth T φ n := by
  refine csSup_le ⟨_, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
  dsimp only; rw [Finset.sum_range_add, Real.exp_add,
    show ∑ k ∈ Finset.range n, φ ((T^[m + k]) x) = ∑ k ∈ Finset.range n, φ ((T^[k]) ((T^[m]) x))
      from Finset.sum_congr rfl fun k _ ↦ by rw [add_comm m k, Function.iterate_add_apply]]
  exact mul_le_mul (exp_birkhoff_le_potentialTopGrowth hT hφ m hx)
    (exp_birkhoff_le_potentialTopGrowth hT hφ n (hT.iterate m hx))
    (Real.exp_nonneg _) (potentialTopGrowth_pos hT hφ m).le

private lemma potentialTopGrowth_mul_le {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ : BddAbove (φ '' Ico (0 : ℝ) 1)) (q m : ℕ) :
    potentialTopGrowth T φ (q * m) ≤ potentialTopGrowth T φ m ^ q := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (potentialTopGrowth_add_le hT hφ (k * m) m).trans
      (mul_le_mul_of_nonneg_right ih (potentialTopGrowth_pos hT hφ m).le)

private lemma rpow_pow_inv_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ ((n : ℝ)⁻¹) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

/-- Fekete-style threshold characterization: for `0 < lam`, `potentialTopRate T φ < lam` iff
`potentialTopGrowth T φ n < lam ^ n` for some `n ≥ 1`. -/
theorem potentialTopRate_lt_iff {T φ : ℝ → ℝ} (hT : MapsTo T (Ico (0 : ℝ) 1) (Ico 0 1))
    (hφ : BddAbove (φ '' Ico (0 : ℝ) 1)) {lam : ℝ} (hlam : 0 < lam) :
    potentialTopRate T φ < lam ↔ ∃ n ≥ 1, potentialTopGrowth T φ n < lam ^ n := by
  have ⟨M, hM⟩ := hφ; have hM' : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M := fun x hx ↦ hM ⟨x, hx, rfl⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (potentialTopGrowth T φ n) ^ ((n : ℝ)⁻¹)) :=
    isCoboundedUnder_le_of_le atTop fun n ↦ Real.rpow_nonneg (potentialTopGrowth_pos hT hφ n).le _
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (potentialTopGrowth T φ n) ^ ((n : ℝ)⁻¹)) :=
    isBoundedUnder_of ⟨max 1 (Real.exp M), fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (Real.rpow_le_rpow (potentialTopGrowth_pos hT hφ n).le
          (potentialTopGrowth_le_exp_mul hT hM' n) (by positivity)).trans
          (by rw [rpow_pow_inv_cancel (Real.exp_nonneg _) hn.ne']; exact le_max_right _ _)⟩
  refine ⟨fun hlt ↦ ?_, fun ⟨m, hm1, hm_lt⟩ ↦ ?_⟩
  · obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hlt hbdd)
    refine ⟨max N₀ 1, le_max_right _ _, ?_⟩
    have hp := Real.rpow_lt_rpow (Real.rpow_nonneg (potentialTopGrowth_pos hT hφ _).le _)
      (hN₀ (max N₀ 1) (le_max_left _ _)) (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < max N₀ 1)
    rwa [← Real.rpow_mul (potentialTopGrowth_pos hT hφ _).le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, Real.rpow_natCast] at hp
  · have hgm := potentialTopGrowth_pos hT hφ m
    let r : ℝ := (potentialTopGrowth T φ m) ^ ((m : ℝ)⁻¹)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hgm _
    have hr_pow : r ^ m = potentialTopGrowth T φ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgm.le,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    have hr_lt : r < lam := by
      by_contra hge; push Not at hge; linarith [pow_le_pow_left₀ hlam.le hge m]
    let C : ℝ := max 1 (Real.exp M) ^ m * (min 1 r)⁻¹ ^ m
    have hC_pos : 0 < C := by positivity
    have hbound : ∀ n ≥ 1,
        (potentialTopGrowth T φ n) ^ ((n : ℝ)⁻¹) ≤ C ^ ((n : ℝ)⁻¹) * r := fun n hn1 ↦ by
      let q := n / m; let rem := n % m
      have hdiv : q * m + rem = n := by rw [mul_comm]; exact Nat.div_add_mod n m
      have hrem_lt : rem < m := Nat.mod_lt n (by omega)
      have h1 : potentialTopGrowth T φ rem ≤ max 1 (Real.exp M) ^ m :=
        (potentialTopGrowth_le_exp_mul hT hM' rem).trans
          ((pow_le_pow_left₀ (Real.exp_nonneg _) (le_max_right _ _) rem).trans
            (pow_le_pow_right₀ (le_max_left _ _) hrem_lt.le))
      have hmin : 0 < min 1 r := lt_min zero_lt_one hr_pos
      have h2 : r ^ (q * m) ≤ r ^ n * (min 1 r)⁻¹ ^ m := by
        have hre : (r⁻¹) ^ rem ≤ (min 1 r)⁻¹ ^ m :=
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hmin (min_le_right _ _)) rem).trans
            (pow_le_pow_right₀ ((one_le_inv₀ hmin).mpr (min_le_left _ _)) hrem_lt.le)
        rw [show r ^ (q * m) = r ^ n * (r⁻¹) ^ rem by
          rw [← hdiv, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, mul_one]]
        exact mul_le_mul_of_nonneg_left hre (pow_nonneg hr_pos.le n)
      have hgn : potentialTopGrowth T φ n ≤ C * r ^ n := by
        have h12 := (hdiv ▸ potentialTopGrowth_add_le hT hφ (q * m) rem).trans
          (mul_le_mul (potentialTopGrowth_mul_le hT hφ q m) h1 (potentialTopGrowth_pos hT hφ rem).le
            (pow_nonneg hgm.le q))
        rw [show potentialTopGrowth T φ m ^ q = r ^ (q * m) by rw [mul_comm, pow_mul, hr_pow]]
          at h12
        dsimp only [C]
        nlinarith [h2, pow_nonneg (zero_le_one.trans (le_max_left (1 : ℝ) (Real.exp M))) m]
      exact (Real.rpow_le_rpow (potentialTopGrowth_pos hT hφ n).le hgn (by positivity)).trans_eq
        (by rw [Real.mul_rpow hC_pos.le (pow_nonneg hr_pos.le n),
          rpow_pow_inv_cancel hr_pos.le (by omega)])
    have htend : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * r) atTop (nhds r) := by
      have hC := (Real.continuousAt_const_rpow hC_pos.ne').tendsto.comp
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [Real.rpow_zero] at hC
      simpa only [one_mul, Function.comp_apply] using hC.mul (tendsto_const_nhds (x := r))
    exact ((potentialTopRate_def T φ ▸ htend.limsup_eq ▸
      limsup_le_limsup (eventually_atTop.mpr ⟨1, hbound⟩) hcob htend.isBoundedUnder_le)
      ).trans_lt hr_lt

private lemma setIntegral_Ico_const (r : ℝ) : ∫ _x in Ico (0 : ℝ) 1, r = r := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

namespace IsPiecewiseMonotoneWith
variable {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}

lemma iterate_intervalTransferOp_one_le (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ}
    {M : ℝ} (hM : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (intervalTransferOp T φ)^[n] 1 x ≤ ((2 * N : ℝ) * Real.exp M) ^ n := by
  rw [hd.iterate_intervalTransferOp φ 1 n hx,
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x)]
  have hc := hd.ncard_preimage_iterate_Ico_le n x
  rw [ncard_eq_toFinset_card _ (hd.finite_preimage_iterate_Ico n x)] at hc
  refine (Finset.sum_le_sum (g := fun _ ↦ Real.exp M ^ n) fun y hy ↦ by
    rw [Pi.one_apply, mul_one, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr ((Finset.sum_le_sum fun k _ ↦ hM _
      (hd.mapsTo_Ico.iterate k ((hd.finite_preimage_iterate_Ico n x).mem_toFinset.mp hy).1)
      ).trans (by simp))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (pow_nonneg (Real.exp_nonneg M) n)

lemma iterate_intervalTransferOp_nonneg (hd : IsPiecewiseMonotoneWith T b) (φ : ℝ → ℝ)
    {w : ℝ → ℝ} (hw : ∀ y ∈ Ico (0 : ℝ) 1, 0 ≤ w y) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 ≤ (intervalTransferOp T φ)^[n] w x := by
  rw [hd.iterate_intervalTransferOp φ w n hx]
  exact finsum_nonneg fun y ↦ finsum_nonneg fun hy ↦ mul_nonneg (Real.exp_nonneg _) (hw y hy.1)

lemma abs_iterate_intervalTransferOp_le (hd : IsPiecewiseMonotoneWith T b) (φ : ℝ → ℝ)
    {w : ℝ → ℝ} {C : ℝ} (hC : ∀ y ∈ Ico (0 : ℝ) 1, |w y| ≤ C) (n : ℕ) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) 1) :
    |(intervalTransferOp T φ)^[n] w x| ≤ C * (intervalTransferOp T φ)^[n] 1 x := by
  rw [hd.iterate_intervalTransferOp φ w n hx, hd.iterate_intervalTransferOp φ 1 n hx,
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x),
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Pi.one_apply, mul_one, mul_comm C]
  exact mul_le_mul_of_nonneg_left
    (hC y ((hd.finite_preimage_iterate_Ico n x).mem_toFinset.mp hy).1) (Real.exp_nonneg _)

/-- Integrability of `(intervalTransferOp T φ)^[n] w` on $[0, 1)$ for bounded measurable `w`. -/
lemma integrableOn_iterate_intervalTransferOp (hd : IsPiecewiseMonotoneWith T b) {φ w : ℝ → ℝ}
    (hφ_meas : Measurable φ) (hw_meas : Measurable w)
    {M C : ℝ} (hM : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M) (hC : ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) (n : ℕ) :
    IntegrableOn ((intervalTransferOp T φ)^[n] w) (Ico (0 : ℝ) 1) volume := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl, zero_lt_one⟩)
  refine Integrable.mono'
    (integrableOn_const (C := C * ((2 * N : ℝ) * Real.exp M) ^ n) measure_Ico_lt_top.ne)
    (hd.measurable_iterate_intervalTransferOp hφ_meas hw_meas n).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  rw [Real.norm_eq_abs]
  exact (hd.abs_iterate_intervalTransferOp_le φ hC n hx).trans
    (mul_le_mul_of_nonneg_left (hd.iterate_intervalTransferOp_one_le hM n hx) hC0)

/-- A topologically exact piecewise monotone map on $[0, 1)$ maps $[0, 1)$ onto $[0, 1)$. -/
lemma surjOn_Ico_of_isTopologicallyExactOn (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1)) : Ico (0 : ℝ) 1 ⊆ T '' Ico (0 : ℝ) 1 := by
  have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ Ico 0 1 := fun _ hx ↦ ⟨hx.1.le, hx.2.trans (by norm_num)⟩
  obtain ⟨m₁, hm₁⟩ := (isTopologicallyExactOn_iff.mp hex) (Ioo 0 (1 / 2))
    ⟨Ioo 0 (1 / 2), isOpen_Ioo, inter_eq_left.mpr hsub⟩ ⟨1 / 4, by norm_num⟩
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁_pos
  · linarith [(show (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) by
      simpa using hm₁ (by norm_num : (3 / 4 : ℝ) ∈ Ico 0 1)).2]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁_pos.ne'
    rw [Function.iterate_succ', image_comp] at hm₁
    exact hm₁.trans (image_mono (((hd.mapsTo_Ico.iterate k).mono hsub Subset.rfl).image_subset))

/-- Under topological exactness and `c ≤ φ ≤ M` on $[0, 1)$, `Real.exp c ≤ transferVolRate T φ`. -/
theorem exp_le_transferVolRate_of_isTopologicallyExactOn (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1)) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {c M : ℝ} (hc : ∀ x ∈ Ico (0 : ℝ) 1, c ≤ φ x) (hM : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M) :
    Real.exp c ≤ transferVolRate T φ := by
  have hsurj : ∀ n, Ico (0 : ℝ) 1 ⊆ (T^[n]) '' Ico (0 : ℝ) 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ _ ih =>
      rw [Function.iterate_succ', image_comp]
      exact (hd.surjOn_Ico_of_isTopologicallyExactOn hex).trans (image_mono ih)
  have hint := fun n ↦ hd.integrableOn_iterate_intervalTransferOp (w := 1) hφ_meas measurable_const
    hM (C := 1) (fun _ _ ↦ by simp) n
  have hgrow_ge : ∀ n, Real.exp c ^ n ≤ transferVolGrowth T φ n := fun n ↦ by
    rw [transferVolGrowth_def, ← setIntegral_Ico_const (Real.exp c ^ n)]
    refine setIntegral_mono_on (integrableOn_const measure_Ico_lt_top.ne) (hint n) measurableSet_Ico
      fun x hx ↦ ?_
    obtain ⟨y₀, hy₀I, hy₀x⟩ := hsurj n hx
    rw [hd.iterate_intervalTransferOp φ 1 n hx,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x)]
    refine (?_ : Real.exp c ^ n ≤ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) y₀)) *
      (1 : ℝ → ℝ) y₀).trans (Finset.single_le_sum
        (f := fun y ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) y)) * (1 : ℝ → ℝ) y)
        (fun _ _ ↦ mul_nonneg (Real.exp_nonneg _) zero_le_one)
        ((hd.finite_preimage_iterate_Ico n x).mem_toFinset.mpr ⟨hy₀I, hy₀x⟩))
    rw [Pi.one_apply, mul_one, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr ((by simp : (n : ℝ) * c = ∑ _k ∈ Finset.range n, c) ▸
      Finset.sum_le_sum fun k _ ↦ hc _ (hd.mapsTo_Ico.iterate k hy₀I))
  have hgrow_le : ∀ n, transferVolGrowth T φ n ≤ ((2 * N : ℝ) * Real.exp M) ^ n := fun n ↦ by
    rw [transferVolGrowth_def, ← setIntegral_Ico_const (((2 * N : ℝ) * Real.exp M) ^ n)]
    exact setIntegral_mono_on (hint n) (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
      fun _ hx ↦ hd.iterate_intervalTransferOp_one_le hM n hx
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ (transferVolGrowth T φ n) ^ ((n : ℝ)⁻¹)) :=
    isBoundedUnder_of ⟨max 1 ((2 * N : ℝ) * Real.exp M), fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact (Real.rpow_le_rpow ((pow_nonneg (Real.exp_nonneg c) n).trans (hgrow_ge n))
          (hgrow_le n) (by positivity)).trans
          (by rw [rpow_pow_inv_cancel (by positivity) hn.ne']; exact le_max_right _ _)⟩
  rw [transferVolRate_def]
  exact le_limsup_of_frequently_le (Eventually.frequently (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (rpow_pow_inv_cancel (Real.exp_nonneg c) (by omega)).symm.trans_le
      (Real.rpow_le_rpow (pow_nonneg (Real.exp_nonneg _) n) (hgrow_ge n) (by positivity)))) hbdd

/-- Strict positivity `0 < transferVolRate T φ` under topological exactness and boundedness of
`φ` on $[0, 1)$. -/
theorem transferVolRate_pos_of_isTopologicallyExactOn (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1)) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    {c M : ℝ} (hc : ∀ x ∈ Ico (0 : ℝ) 1, c ≤ φ x) (hM : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ M) :
    0 < transferVolRate T φ :=
  (Real.exp_pos c).trans_le (hd.exp_le_transferVolRate_of_isTopologicallyExactOn hex hφ_meas hc hM)

end IsPiecewiseMonotoneWith
end GrowthRates


/-! ### Section 3: BV continuity, Lasota–Yorke inequality, and covering lower bound -/

section BVContinuityAndLasotaYorke
open BoundedVariationFun Filter Function MeasureTheory Set Topology

private noncomputable def extIco (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) : ℝ → ℝ :=
  fun x ↦ if hx : x ∈ Ico (0 : ℝ) 1 then w ⟨x, hx⟩ else 0

private lemma eVariationOn_Ico_eq_subtype (f : ℝ → ℝ) :
    eVariationOn (fun x : Set.Ico (0 : ℝ) 1 ↦ f x.val) univ = eVariationOn f (Ico (0 : ℝ) 1) := by
  have h := eVariationOn.comp_eq_of_monotoneOn f (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ)
    (t := univ) (fun _ _ _ _ hle ↦ hle)
  rwa [image_univ, Subtype.range_coe] at h

private lemma eVariationOn_extIco (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    eVariationOn (extIco w) (Ico (0 : ℝ) 1) = eVariationOn w univ :=
  (eVariationOn_Ico_eq_subtype (extIco w)).symm.trans
    (eVariationOn.congr fun ⟨x, hx⟩ _ ↦ by simp [extIco, hx])

private lemma eVariationOn_sum_le {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ) (t : Set ℝ) :
    eVariationOn (fun x ↦ ∑ i ∈ s, F i x) t ≤ ∑ i ∈ s, eVariationOn (F i) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact le_of_eq (eVariationOn.constant_on fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (eVariationOn.add_le (f := F a) (g := fun x ↦ ∑ i ∈ s, F i x)).trans
      (add_le_add le_rfl ih)

private lemma eVariationOn_const_mul_le {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) (s : Set ℝ) :
    eVariationOn (fun x ↦ c * f x) s ≤ ENNReal.ofReal c * eVariationOn f s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
      = ENNReal.ofReal c * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_nonneg hc, ENNReal.ofReal_mul hc]
    _ ≤ ENNReal.ofReal c * eVariationOn f s := by
        gcongr; exact eVariationOn.sum_le hu hus

private lemma eVariationOn_exp_comp_le {ψ : ℝ → ℝ} {s : Set ℝ} {M : ℝ}
    (hM : ∀ x ∈ s, ψ x ≤ M) :
    eVariationOn (Real.exp ∘ ψ) s ≤ ENNReal.ofReal (Real.exp M) * eVariationOn ψ s := by
  have hlip : LipschitzOnWith (Real.toNNReal (Real.exp M)) Real.exp (Iic M) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (Real.exp_nonneg _), Real.dist_eq, Real.dist_eq]
    have hstep : ∀ {a b : ℝ}, a ≤ b → b ≤ M → Real.exp b - Real.exp a ≤ Real.exp M * (b - a) :=
      fun {a b} hab hbM ↦ by
        have h1 : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp (a - b)
        have h2 : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [h2]; nlinarith [Real.exp_pos b, Real.exp_le_exp.mpr hbM]
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
        abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hstep hxy hy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
        abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hstep hyx hx
  have h := hlip.comp_eVariationOn_le hM
  simpa only [ENNReal.ofReal] using h

private lemma eVariationOn_indicator_ordConnected_le {E : Set ℝ} (hE : E.OrdConnected)
    (f : ℝ → ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ E) :
    eVariationOn (E.indicator f) univ ≤ 3 * eVariationOn f E + 2 * edist (f x₀) 0 := by
  classical
  refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
  let A := (Finset.range n).filter fun k ↦ u k ∈ E ∧ u (k + 1) ∈ E
  let B := (Finset.range n).filter fun k ↦ u k ∉ E ∧ u (k + 1) ∈ E
  let C := (Finset.range n).filter fun k ↦ u k ∈ E ∧ u (k + 1) ∉ E
  have hbd_end : ∀ y ∈ E, edist (f y) 0 ≤ eVariationOn f E + edist (f x₀) 0 := fun y hy ↦
    (edist_triangle (f y) (f x₀) 0).trans (add_le_add (eVariationOn.edist_le f hy hx₀) le_rfl)
  have hsum_eq : ∑ k ∈ Finset.range n, edist (E.indicator f (u (k + 1))) (E.indicator f (u k)) =
      (∑ k ∈ A, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) +
      (∑ k ∈ B, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) +
      (∑ k ∈ C, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) := by
    have hsub : A ∪ B ∪ C ⊆ Finset.range n :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hABC : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_union.mp h1 with hA | hB
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hA).2.2
      · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp hB).2.2
    rw [← Finset.sum_subset hsub fun k hk hnot ↦ by
      have h1 : u k ∉ E := fun h ↦ by
        by_cases h2 : u (k + 1) ∈ E
        · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hk, h, h2⟩)))
        · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hk, h, h2⟩))
      have h2 : u (k + 1) ∉ E := fun h ↦
        hnot (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hk, h1, h⟩)))
      simp [indicator_of_notMem h1, indicator_of_notMem h2],
      Finset.sum_union hABC, Finset.sum_union hAB]
  have hA : ∑ k ∈ A, edist (E.indicator f (u (k + 1))) (E.indicator f (u k)) ≤
      eVariationOn f E := by
    by_cases hAn : A.Nonempty
    · let p := A.min' hAn; let q := A.max' hAn + 1
      have hpE : u p ∈ E := (Finset.mem_filter.mp (Finset.min'_mem A hAn)).2.1
      have hqE : u q ∈ E := (Finset.mem_filter.mp (Finset.max'_mem A hAn)).2.2
      let v : ℕ → ℝ := fun j ↦ u (min (p + j) q)
      have hv_m : Monotone v := fun _ _ h ↦ hu (min_le_min_right q (Nat.add_le_add_left h p))
      have hv_E : ∀ j, v j ∈ E := fun j ↦ hE.out hpE hqE
        ⟨hu (le_min (Nat.le_add_right p j)
            (by have := Finset.min'_le A _ (Finset.max'_mem A hAn); omega)),
          hu (min_le_right _ _)⟩
      have hsub : A ⊆ (Finset.range (q - p)).image (fun j ↦ p + j) := fun k hk ↦
        Finset.mem_image.mpr ⟨k - p, Finset.mem_range.mpr
          (by have := Finset.min'_le A k hk; have := Finset.le_max' A k hk; omega),
          by have := Finset.min'_le A k hk; omega⟩
      refine ((Finset.sum_le_sum_of_subset hsub).trans ?_).trans
        (eVariationOn.sum_le (n := q - p) hv_m hv_E)
      rw [Finset.sum_image fun _ _ _ _ h ↦ by omega]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjlt := Finset.mem_range.mp hj
      have h1 : u (p + j) ∈ E := by
        have hv1 := hv_E j; dsimp only [v] at hv1; rwa [min_eq_left (by omega : p + j ≤ q)] at hv1
      have h2 : u (p + j + 1) ∈ E := by
        have hv2 := hv_E (j + 1); dsimp only [v] at hv2
        rwa [show p + (j + 1) = p + j + 1 by omega, min_eq_left (by omega : p + j + 1 ≤ q)] at hv2
      rw [indicator_of_mem h2, indicator_of_mem h1]
      dsimp only [v]
      rw [show p + (j + 1) = p + j + 1 by omega, min_eq_left (by omega : p + j + 1 ≤ q),
        min_eq_left (by omega : p + j ≤ q)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAn, Finset.sum_empty]; exact bot_le
  have hB : ∑ k ∈ B, edist (E.indicator f (u (k + 1))) (E.indicator f (u k)) ≤
      eVariationOn f E + edist (f x₀) 0 := by
    by_cases hBn : B.Nonempty
    · obtain ⟨k, hk⟩ := hBn
      have hBeq : B = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun m hm ↦ by
        have ⟨hkn, hkp⟩ := (Finset.mem_filter.mp hk).2
        have ⟨hmn, hmp⟩ := (Finset.mem_filter.mp hm).2
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hkn (hE.out hmp hkp ⟨hu (by omega : m + 1 ≤ k), hu (by omega : k ≤ k + 1)⟩)
        · exact hmn (hE.out hkp hmp ⟨hu (by omega : k + 1 ≤ m), hu (by omega : m ≤ m + 1)⟩)⟩
      have ⟨hkn, hkp⟩ := (Finset.mem_filter.mp hk).2
      rw [hBeq, Finset.sum_singleton, indicator_of_mem hkp, indicator_of_notMem hkn]
      exact hbd_end _ hkp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBn, Finset.sum_empty]; exact bot_le
  have hC : ∑ k ∈ C, edist (E.indicator f (u (k + 1))) (E.indicator f (u k)) ≤
      eVariationOn f E + edist (f x₀) 0 := by
    by_cases hCn : C.Nonempty
    · obtain ⟨k, hk⟩ := hCn
      have hCeq : C = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, fun m hm ↦ by
        have ⟨hkp, hkn⟩ := (Finset.mem_filter.mp hk).2
        have ⟨hmp, hmn⟩ := (Finset.mem_filter.mp hm).2
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hmn (hE.out hmp hkp ⟨hu (by omega : m ≤ m + 1), hu (by omega : m + 1 ≤ k)⟩)
        · exact hkn (hE.out hkp hmp ⟨hu (by omega : k ≤ k + 1), hu (by omega : k + 1 ≤ m)⟩)⟩
      have ⟨hkp, hkn⟩ := (Finset.mem_filter.mp hk).2
      rw [hCeq, Finset.sum_singleton, indicator_of_notMem hkn, indicator_of_mem hkp, edist_comm]
      exact hbd_end _ hkp
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCn, Finset.sum_empty]; exact bot_le
  calc _ = (∑ k ∈ A, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) +
          (∑ k ∈ B, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) +
          (∑ k ∈ C, edist (E.indicator f (u (k + 1))) (E.indicator f (u k))) := hsum_eq
    _ ≤ eVariationOn f E + (eVariationOn f E + edist (f x₀) 0) +
          (eVariationOn f E + edist (f x₀) 0) := add_le_add (add_le_add hA hB) hC
    _ = 3 * eVariationOn f E + 2 * edist (f x₀) 0 := by ring

private lemma eVariationOn_singleton_indicator_le (a c : ℝ) (s : Set ℝ) :
    eVariationOn (({a} : Set ℝ).indicator (fun _ ↦ c)) s ≤ ENNReal.ofReal (2 * |c|) := by
  refine ((eVariationOn.mono _ (subset_univ _)).trans
    (eVariationOn_indicator_ordConnected_le ordConnected_singleton (fun _ ↦ c)
      (mem_singleton a))).trans ?_
  have h0 : eVariationOn (fun _ : ℝ ↦ c) {a} = 0 :=
    le_antisymm (iSup_le fun ⟨_, _, _, _⟩ ↦ by simp) bot_le
  rw [h0, mul_zero, zero_add, edist_zero_right, Real.eNorm_eq_ofReal_abs,
    show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]

private lemma eVariationOn_partition_sum_le {K : ℕ} {c : Fin (K + 1) → ℝ} (hc : StrictMono c)
    (h0 : c 0 = 0) (h1 : c (Fin.last K) = 1) (f : ℝ → ℝ) :
    ∑ j : Fin K, eVariationOn f (Ico (c j.castSucc) (c j.succ)) ≤
      eVariationOn f (Ico (0 : ℝ) 1) := by
  suffices h : ∀ (m : ℕ) (hm : m ≤ K),
      ∑ j : Fin m, eVariationOn f (Ico (c ⟨j.val, by omega⟩) (c ⟨j.val + 1, by omega⟩)) ≤
        eVariationOn f (Ico (c 0) (c ⟨m, by omega⟩)) by
    exact (h K le_rfl).trans_eq (by
      rw [h0, show (⟨K, by omega⟩ : Fin (K + 1)) = Fin.last K from rfl, h1])
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hle : Ico (c 0) (c ⟨m, by omega⟩) ∪ Ico (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩) =
        Ico (c 0) (c ⟨m + 1, by omega⟩) :=
      Ico_union_Ico_eq_Ico (hc.monotone (Fin.zero_le _)) (hc (show (⟨m, by omega⟩ : Fin (K + 1)) <
        ⟨m + 1, by omega⟩ from Nat.lt_succ_self m)).le
    have hadd := eVariationOn.add_le_union f (s := Ico (c 0) (c ⟨m, by omega⟩))
      (t := Ico (c ⟨m, by omega⟩) (c ⟨m + 1, by omega⟩)) fun _ hx _ hy ↦ hx.2.le.trans hy.1
    simp only [Fin.val_castSucc, Fin.val_last]
    exact (add_le_add (ih (by omega)) le_rfl).trans (hadd.trans_eq (by rw [hle]))

private lemma eVariationOn_branch_term_le {f g ψ w : ℝ → ℝ} {I : Set ℝ} {M Vψ Cw Vw : ℝ}
    (hIc : IsConnected I) (hfc : ContinuousOn f I) (hfm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hg_mem : ∀ z ∈ f '' I, g z ∈ I) (hg_inv : ∀ z ∈ f '' I, f (g z) = z)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) (hM : 0 < M) (hψM : ∀ y ∈ I, Real.exp (ψ y) ≤ M)
    (hVψ : 0 ≤ Vψ) (hψv : eVariationOn ψ I ≤ ENNReal.ofReal Vψ)
    (hCw : 0 ≤ Cw) (hVw : 0 ≤ Vw) (hwb : ∀ y ∈ I, |w y| ≤ Cw)
    (hwv : eVariationOn w I ≤ ENNReal.ofReal Vw) :
    eVariationOn ((f '' I).indicator (fun z ↦ Real.exp (ψ (g z)) * w (g z))) (Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal (3 * M * (Vw + Vψ * Cw) + 2 * M * |w x₀|) := by
  have hord : (f '' I).OrdConnected := (hIc.image f hfc).isPreconnected.ordConnected
  have hz₀ : f x₀ ∈ f '' I := ⟨x₀, hx₀, rfl⟩
  have hgx₀ : g (f x₀) = x₀ := hfm.elim
    (fun h ↦ h.injOn (hg_mem _ hz₀) hx₀ (hg_inv _ hz₀))
    (fun h ↦ h.injOn (hg_mem _ hz₀) hx₀ (hg_inv _ hz₀))
  have hcomp : eVariationOn (fun z ↦ Real.exp (ψ (g z)) * w (g z)) (f '' I) ≤
      eVariationOn (fun y ↦ Real.exp (ψ y) * w y) I := by
    rcases hfm with hinc | hdec
    · refine eVariationOn.comp_le_of_monotoneOn (fun y ↦ Real.exp (ψ y) * w y) g
        (fun z₁ h1 z₂ h2 hle ↦ by
          by_contra hgt; push Not at hgt
          have := hinc (hg_mem _ h2) (hg_mem _ h1) hgt; rw [hg_inv _ h2, hg_inv _ h1] at this
          linarith) hg_mem
    · refine eVariationOn.comp_le_of_antitoneOn (fun y ↦ Real.exp (ψ y) * w y) g
        (fun z₁ h1 z₂ h2 hle ↦ by
          by_contra hlt; push Not at hlt
          have := hdec (hg_mem _ h1) (hg_mem _ h2) hlt; rw [hg_inv _ h1, hg_inv _ h2] at this
          linarith) hg_mem
  have hexp_v : eVariationOn (Real.exp ∘ ψ) I ≤ ENNReal.ofReal (M * Vψ) := by
    refine (eVariationOn_exp_comp_le (M := Real.log M) fun y hy ↦
      (Real.le_log_iff_exp_le hM).mpr (hψM y hy)).trans ?_
    rw [Real.exp_log hM, ENNReal.ofReal_mul hM.le]; gcongr
  have hprod := eVariationOn_mul_le_of_norm_le (f := Real.exp ∘ ψ) (g := w) (s := I)
    (C := M) (D := Cw) hM.le hCw
    (fun y hy ↦ by
      rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hψM y hy)
    (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hwb y hy)
  have hed : edist (Real.exp (ψ (g (f x₀))) * w (g (f x₀))) 0 ≤ ENNReal.ofReal (M * |w x₀|) := by
    rw [hgx₀, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hψM _ hx₀) (abs_nonneg _))
  have hstep : eVariationOn ((f '' I).indicator (fun z ↦ Real.exp (ψ (g z)) * w (g z)))
      (Ico (0 : ℝ) 1) ≤
      3 * (ENNReal.ofReal M * ENNReal.ofReal Vw + ENNReal.ofReal Cw * ENNReal.ofReal (M * Vψ)) +
      2 * ENNReal.ofReal (M * |w x₀|) := by
    refine ((eVariationOn.mono _ (subset_univ _)).trans
      (eVariationOn_indicator_ordConnected_le hord _ hz₀)).trans ?_
    have hinner : eVariationOn (fun z ↦ Real.exp (ψ (g z)) * w (g z)) (f '' I) ≤
        ENNReal.ofReal M * ENNReal.ofReal Vw + ENNReal.ofReal Cw * ENNReal.ofReal (M * Vψ) :=
      (hcomp.trans hprod).trans (by gcongr)
    gcongr
  refine hstep.trans ?_
  rw [← ENNReal.ofReal_mul hM.le, ← ENNReal.ofReal_mul hCw,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num,
    show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Uniform $BV$ variation and supremum bounds for `intervalTransferOp T φ` on $[0, 1)$. -/
theorem intervalTransferOp_var_bound {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1)) :
    ∃ C_var C_sup : ℝ, 0 ≤ C_var ∧ 0 ≤ C_sup ∧
      ∀ w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
        eVariationOn (fun x : Set.Ico (0 : ℝ) 1 ↦ intervalTransferOp T φ
          (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val) univ ≤
          ENNReal.ofReal (C_var * ‖w‖) ∧
        ∀ x : Set.Ico (0 : ℝ) 1,
          |intervalTransferOp T φ (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val| ≤
            C_sup * ‖w‖ := by
  classical
  obtain ⟨Mφ, hMφ⟩ := hφ.bddAbove_image_norm
  have hMφ' : ∀ x ∈ Ico (0 : ℝ) 1, φ x ≤ Mφ := fun x hx ↦
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩)
  let Vφ : ℝ := (eVariationOn φ (Ico (0 : ℝ) 1)).toReal
  have hVφ_nn : 0 ≤ Vφ := ENNReal.toReal_nonneg
  let C_var : ℝ := (N : ℝ) * (2 * Real.exp Mφ + 3 * Real.exp Mφ * (1 + Vφ) + 2 * Real.exp Mφ)
  refine ⟨C_var, (2 * N : ℝ) * Real.exp Mφ, by positivity, by positivity, fun w ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · change eVariationOn (fun x : Set.Ico (0 : ℝ) 1 ↦ intervalTransferOp T φ
      (extIco w) x.val) univ ≤ _
    rw [eVariationOn_Ico_eq_subtype, show intervalTransferOp T φ (extIco w) =
      (fun x ↦ ∑ i : Fin N, ({T (b i.castSucc)} : Set ℝ).indicator
        (fun _ ↦ Real.exp (φ (b i.castSucc)) * extIco w (b i.castSucc)) x) +
      (fun x ↦ ∑ i : Fin N, (openBranchImage T b i).indicator
        (fun z ↦ Real.exp (φ (branchInv T b i z)) * extIco w (branchInv T b i z)) x) from
      funext (hd.intervalTransferOp_eq_ambient_branch_sum φ (extIco w))]
    have h1 : eVariationOn (fun x ↦ ∑ i : Fin N, ({T (b i.castSucc)} : Set ℝ).indicator
        (fun _ ↦ Real.exp (φ (b i.castSucc)) * extIco w (b i.castSucc)) x) (Ico (0 : ℝ) 1) ≤
        ∑ _i : Fin N, ENNReal.ofReal (2 * Real.exp Mφ * ‖w‖) :=
      (eVariationOn_sum_le Finset.univ _ _).trans (Finset.sum_le_sum fun i _ ↦
        (eVariationOn_singleton_indicator_le _ _ _).trans (ENNReal.ofReal_le_ofReal (by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          have hbi := hd.breakpoint_castSucc_mem_Ico i
          have hwb : |extIco w (b i.castSucc)| ≤ ‖w‖ := by
            simpa [extIco, hbi, Real.norm_eq_abs] using w.norm_apply_le_norm ⟨b i.castSucc, hbi⟩
          nlinarith [Real.exp_le_exp.mpr (hMφ' _ hbi), Real.exp_pos (φ (b i.castSucc)),
            Real.exp_pos Mφ, norm_nonneg w])))
    have h2 : eVariationOn (fun x ↦ ∑ i : Fin N, (openBranchImage T b i).indicator
        (fun z ↦ Real.exp (φ (branchInv T b i z)) * extIco w (branchInv T b i z)) x)
        (Ico (0 : ℝ) 1) ≤
        ∑ _i : Fin N, ENNReal.ofReal ((3 * Real.exp Mφ * (1 + Vφ) + 2 * Real.exp Mφ) * ‖w‖) :=
      (eVariationOn_sum_le Finset.univ _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨y₀, hy₀⟩ := nonempty_Ioo.mpr (hd.strictMono_breakpoint i.castSucc_lt_succ)
        have hb := eVariationOn_branch_term_le (f := T) (g := branchInv T b i) (ψ := φ)
          (w := extIco w) (I := openBranch b i) (M := Real.exp Mφ) (Vψ := Vφ) (Cw := w.supNorm)
          (Vw := w.variation) (isConnected_Ioo (hd.strictMono_breakpoint i.castSucc_lt_succ))
          (hd.continuousOn_openBranch i) (hd.strictMonoOn_or_strictAntiOn_openBranch i)
          (fun _ hz ↦ branchInv_mem_openBranch i hz) (fun _ hz ↦ branchInv_right_inv i hz)
          hy₀ (Real.exp_pos Mφ)
          (fun y hy ↦ Real.exp_le_exp.mpr (hMφ' y (hd.openBranch_subset_Ico i hy)))
          hVφ_nn ((eVariationOn.mono φ (hd.openBranch_subset_Ico i)).trans_eq
            (ENNReal.ofReal_toReal hφ).symm)
          w.supNorm_nonneg w.variation_nonneg
          (fun y hy ↦ by
            have hyI := hd.openBranch_subset_Ico i hy
            simpa [extIco, hyI, Real.norm_eq_abs] using w.norm_apply_le_supNorm ⟨y, hyI⟩)
          ((eVariationOn.mono _ (hd.openBranch_subset_Ico i)).trans_eq
            (by rw [eVariationOn_extIco, w.variation_def,
              ENNReal.ofReal_toReal w.eVariationOn_ne_top]))
        refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
        have hyI := hd.openBranch_subset_Ico i hy₀
        have hw0 : |extIco w y₀| ≤ ‖w‖ := by
          simpa [extIco, hyI, Real.norm_eq_abs] using w.norm_apply_le_norm ⟨y₀, hyI⟩
        rw [w.norm_def] at hw0 ⊢
        nlinarith [Real.exp_pos Mφ, mul_nonneg (Real.exp_pos Mφ).le w.supNorm_nonneg,
          mul_nonneg (Real.exp_pos Mφ).le (mul_nonneg hVφ_nn w.variation_nonneg)])
    refine (eVariationOn.add_le).trans ((add_le_add h1 h2).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [C_var]; ring_nf; rfl)
  · have h1 := hd.abs_iterate_intervalTransferOp_le φ (w := extIco w) (C := ‖w‖)
      (fun y hy ↦ by simpa [extIco, hy, Real.norm_eq_abs] using w.norm_apply_le_norm ⟨y, hy⟩) 1
          x.property
    have h2 := hd.iterate_intervalTransferOp_one_le hMφ' 1 x.property
    simp only [Function.iterate_one, pow_one] at h1 h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg w)).trans_eq (by ring))

/-- `intervalTransferOp T φ` maps bounded-variation functions on $[0, 1)$ to bounded-variation
functions on $[0, 1)$. -/
lemma boundedVariationOn_intervalTransferOp {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) :
    BoundedVariationOn (fun x : Set.Ico (0 : ℝ) 1 ↦ intervalTransferOp T φ
      (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val) univ :=
  (((intervalTransferOp_var_bound hd hφ).choose_spec.choose_spec.2.2 w).1.trans_lt
    ENNReal.ofReal_lt_top).ne

/-- The continuous linear Ruelle transfer operator on `BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ`
for a piecewise strictly monotone interval map `T` and bounded-variation potential `φ`. -/
noncomputable def intervalTransferCLM {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1)) :
    BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ →L[ℝ] BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun w ↦
        ⟨fun x ↦ intervalTransferOp T φ
            (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val,
          boundedVariationOn_intervalTransferOp hd hφ w⟩
      map_add' := fun w₁ w₂ ↦ by
        ext x
        simp only [BoundedVariationFun.coe_add, Pi.add_apply, BoundedVariationFun.mk_apply]
        rw [← intervalTransferOp_add (hd.finite_preimage_Ico x.val)]
        exact intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by
          simp only [hy, ↓reduceDIte, Pi.add_apply]) x.val
      map_smul' := fun r w ↦ by
        ext x
        simp only [RingHom.id_apply, BoundedVariationFun.coe_smul, Pi.smul_apply, smul_eq_mul,
          BoundedVariationFun.mk_apply]
        rw [← intervalTransferOp_smul]
        exact intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by
          simp only [hy, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]) x.val }
    ((intervalTransferOp_var_bound hd hφ).choose_spec.choose +
      (intervalTransferOp_var_bound hd hφ).choose)
    fun w ↦ by
      have hspec := (intervalTransferOp_var_bound hd hφ).choose_spec.choose_spec
      set Lw : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ :=
        ⟨fun x : Set.Ico (0 : ℝ) 1 ↦ intervalTransferOp T φ
          (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val,
          boundedVariationOn_intervalTransferOp hd hφ w⟩
      change ‖Lw‖ ≤ _
      rw [BoundedVariationFun.norm_def]
      have hsup : Lw.supNorm ≤ (intervalTransferOp_var_bound hd hφ).choose_spec.choose * ‖w‖ :=
        (BoundedVariationFun.supNorm_le_iff (mul_nonneg hspec.2.1 (norm_nonneg w))).mpr
          fun x ↦ by simpa [Lw, Real.norm_eq_abs] using (hspec.2.2 w).2 x
      have hvar : Lw.variation ≤ (intervalTransferOp_var_bound hd hφ).choose * ‖w‖ := by
        rw [BoundedVariationFun.variation_def]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hspec.2.2 w).1).trans
          (ENNReal.toReal_ofReal (mul_nonneg hspec.1 (norm_nonneg w))).le
      linarith

@[simp] theorem intervalTransferCLM_apply {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : Set.Ico (0 : ℝ) 1) :
    intervalTransferCLM hd hφ w x =
      intervalTransferOp T φ (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val := rfl

/-- Evaluates `intervalTransferCLM` via `intervalTransferOp` on any extension `g` on $[0, 1)$. -/
theorem intervalTransferCLM_apply_eq_of_eqOn {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) {g : ℝ → ℝ}
    (hg : ∀ y : Set.Ico (0 : ℝ) 1, g y.val = w y) (x : Set.Ico (0 : ℝ) 1) :
    intervalTransferCLM hd hφ w x = intervalTransferOp T φ g x.val := by
  rw [intervalTransferCLM_apply]
  exact intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by
    simp only [hy, ↓reduceDIte, hg ⟨y, hy⟩]) x.val

/-- Pointwise evaluation of `(intervalTransferCLM hd hφ) ^ n` via iterated `intervalTransferOp`. -/
theorem pow_intervalTransferCLM_apply {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    (n : ℕ) (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : Set.Ico (0 : ℝ) 1) :
    ((intervalTransferCLM hd hφ) ^ n) w x =
      (intervalTransferOp T φ)^[n]
        (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq, x.property, ↓reduceDIte]; rfl
  | succ k ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change intervalTransferCLM hd hφ (((intervalTransferCLM hd hφ) ^ k) w) x = _
    exact intervalTransferCLM_apply_eq_of_eqOn hd hφ _ (fun y ↦ (ih y).symm) x

theorem pow_smul_intervalTransferCLM_apply {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    (r : ℝ) (n : ℕ) (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) (x : Set.Ico (0 : ℝ) 1) :
    ((r • intervalTransferCLM hd hφ) ^ n) w x =
      r ^ n * (intervalTransferOp T φ)^[n]
        (fun y ↦ if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) x.val := by
  rw [smul_pow]
  change (r ^ n • (((intervalTransferCLM hd hφ) ^ n) w)) x = _
  rw [BoundedVariationFun.coe_smul, Pi.smul_apply, smul_eq_mul, pow_intervalTransferCLM_apply]

private lemma exists_anchor_of_pos_measure {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsFiniteMeasure ν]
    {a c : ℝ} (hpos : 0 < ν (Subtype.val ⁻¹' Ioo a c))
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ ∈ Ioo a c,
      |extIco w x₀| ≤ (ν (Subtype.val ⁻¹' Ioo a c)).toReal⁻¹ * (∫ x, |w x| ∂ν) + ε := by
  have hw_int : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ |w x|) ν :=
    Integrable.mono' (integrable_const w.supNorm)
      (continuous_abs.measurable.comp w.boundedVariationOn.measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact w.norm_apply_le_supNorm x)
  have hpos' : 0 < (ν (Subtype.val ⁻¹' Ioo a c)).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hpos, measure_lt_top _ _⟩
  by_contra hno; push Not at hno
  let A := (ν (Subtype.val ⁻¹' Ioo a c)).toReal⁻¹ * (∫ x, |w x| ∂ν) + ε
  have hset_le : A * (ν (Subtype.val ⁻¹' Ioo a c)).toReal ≤
      ∫ x in Subtype.val ⁻¹' Ioo a c, |w x| ∂ν := by
    rw [mul_comm, ← smul_eq_mul, ← Measure.real, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top ν _)) hw_int.integrableOn
      (isOpen_Ioo.measurableSet.preimage measurable_subtypeVal)
      fun x hx ↦ by simpa [extIco, x.property] using (hno x.val hx).le
  have hmono_int : ∫ x in Subtype.val ⁻¹' Ioo a c, |w x| ∂ν ≤ ∫ x, |w x| ∂ν :=
    setIntegral_le_integral hw_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hmul : A * (ν (Subtype.val ⁻¹' Ioo a c)).toReal =
      (∫ x, |w x| ∂ν) + ε * (ν (Subtype.val ⁻¹' Ioo a c)).toReal := by
    dsimp only [A]; field_simp [hpos'.ne']
  nlinarith [mul_pos hε hpos']

private lemma eVariationOn_iterate_branch_bound {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {m K : ℕ} {c : Fin (K + 1) → ℝ} (hc_mono : StrictMono c) (hc0 : c 0 = 0)
    (hc1 : c (Fin.last K) = 1) {u_cyl : Fin K → Fin m → Fin N}
    (hu_cyl : ∀ j, Ioo (c j.castSucc) (c j.succ) ⊆ openCylinder T b m (u_cyl j))
    {Mm : ℝ} (hMm_pos : 0 < Mm)
    (hSφ_le : ∀ y ∈ Ico (0 : ℝ) 1, Real.exp (∑ k ∈ Finset.range m, φ ((T^[k]) y)) ≤ Mm)
    (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ)
    {x₀ : Fin K → ℝ} (hx₀_mem : ∀ j, x₀ j ∈ Ioo (c j.castSucc) (c j.succ)) :
    eVariationOn ((intervalTransferOp T φ)^[m] (extIco w)) (Ico (0 : ℝ) 1) ≤
      ∑ j : Fin K,
        (ENNReal.ofReal (Mm * (5 + 3 * (m : ℝ) * (eVariationOn φ (Ico (0 : ℝ) 1)).toReal)) *
            eVariationOn (extIco w) (Ico (c j.castSucc) (c j.succ)) +
          ENNReal.ofReal (Mm * (4 + 3 * (m : ℝ) * (eVariationOn φ (Ico (0 : ℝ) 1)).toReal) *
            |extIco w (x₀ j)|)) := by
  classical
  let Vφ : ℝ := (eVariationOn φ (Ico (0 : ℝ) 1)).toReal
  have hVφ_nn : 0 ≤ Vφ := ENNReal.toReal_nonneg
  let Sφ : ℝ → ℝ := fun y ↦ ∑ k ∈ Finset.range m, φ ((T^[k]) y)
  let Ij : Fin K → Set ℝ := fun j ↦ Ioo (c j.castSucc) (c j.succ)
  let Jj : Fin K → Set ℝ := fun j ↦ Ico (c j.castSucc) (c j.succ)
  let gj : Fin K → ℝ → ℝ := fun j ↦ Function.invFunOn (T^[m]) (Ij j)
  have hIj_sub : ∀ j, Ij j ⊆ Ico (0 : ℝ) 1 := fun j _ hx ↦
    ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le j.castSucc)).trans hx.1.le,
      hx.2.trans_le (hc1 ▸ hc_mono.monotone (Fin.le_last j.succ))⟩
  have hJj_sub : ∀ j, Jj j ⊆ Ico (0 : ℝ) 1 := fun j _ hx ↦
    ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le j.castSucc)).trans hx.1,
      hx.2.trans_le (hc1 ▸ hc_mono.monotone (Fin.le_last j.succ))⟩
  have hdecomp : ∀ x ∈ Ico (0 : ℝ) 1,
      (intervalTransferOp T φ)^[m] (extIco w) x =
        (∑ j : Fin K, ({(T^[m]) (c j.castSucc)} : Set ℝ).indicator
          (fun _ ↦ Real.exp (Sφ (c j.castSucc)) * extIco w (c j.castSucc)) x) +
        (∑ j : Fin K, ((T^[m]) '' Ij j).indicator
          (fun z ↦ Real.exp (Sφ (gj j z)) * extIco w (gj j z)) x) := fun x hx ↦ by
    rw [hd.iterate_intervalTransferOp φ (extIco w) m hx]
    exact finsum_preimage_Ico_eq_partition_sum hc_mono hc0 hc1
      (F := T^[m]) (f := fun y ↦ Real.exp (Sφ y) * extIco w y) (g := gj)
      (fun j _ h ↦ Function.invFunOn_mem h) (fun j _ h ↦ Function.invFunOn_eq h)
      (fun j y hy ↦ hd.injOn_iterate_openCylinder m (u_cyl j)
        (hu_cyl j (Function.invFunOn_mem ⟨y, hy, rfl⟩)) (hu_cyl j hy)
        (Function.invFunOn_eq ⟨y, hy, rfl⟩))
      (hd.finite_preimage_iterate_Ico m x)
  rw [eVariationOn.congr hdecomp]
  refine (eVariationOn.add_le).trans ((add_le_add
    (eVariationOn_sum_le Finset.univ _ _) (eVariationOn_sum_le Finset.univ _ _)).trans ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hJj_fin : eVariationOn (extIco w) (Jj j) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [eVariationOn_extIco]; exact w.eVariationOn_ne_top)
      (eVariationOn.mono _ (hJj_sub j))
  let Vj := (eVariationOn (extIco w) (Jj j)).toReal
  have hVj_eq : eVariationOn (extIco w) (Jj j) = ENNReal.ofReal Vj :=
    (ENNReal.ofReal_toReal hJj_fin).symm
  have hw_dist : ∀ y ∈ Jj j, |extIco w y| ≤ |extIco w (x₀ j)| + Vj := fun y hy ↦ by
    have htr := ENNReal.toReal_mono hJj_fin
      (eVariationOn.edist_le (extIco w) hy ⟨(hx₀_mem j).1.le, (hx₀_mem j).2⟩)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at htr
    linarith [abs_sub_abs_le_abs_sub (extIco w y) (extIco w (x₀ j))]
  have hpt : eVariationOn (({(T^[m]) (c j.castSucc)} : Set ℝ).indicator
      (fun _ ↦ Real.exp (Sφ (c j.castSucc)) * extIco w (c j.castSucc))) (Ico (0 : ℝ) 1) ≤
      ENNReal.ofReal (2 * Mm * (|extIco w (x₀ j)| + Vj)) :=
    (eVariationOn_singleton_indicator_le _ _ _).trans (ENNReal.ofReal_le_ofReal (by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hcj : c j.castSucc ∈ Jj j := ⟨le_rfl, hc_mono j.castSucc_lt_succ⟩
      have hexp : Real.exp (Sφ (c j.castSucc)) ≤ Mm := hSφ_le _ (hJj_sub j hcj)
      nlinarith [hexp, hw_dist _ hcj, Real.exp_pos (Sφ (c j.castSucc)),
        abs_nonneg (extIco w (c j.castSucc))]))
  have hSφ_var : eVariationOn Sφ (Ij j) ≤ ENNReal.ofReal ((m : ℝ) * Vφ) := by
    refine (eVariationOn_sum_le (Finset.range m) (fun k y ↦ φ ((T^[k]) y)) (Ij j)).trans ?_
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal hφ])
    have hklt := Finset.mem_range.mp hk
    let uk : Fin k → Fin N := fun r ↦ u_cyl j ⟨r.val, by omega⟩
    have hsub_k : Ij j ⊆ openCylinder T b k uk := fun x hx ↦
      mem_openCylinder_iff.mpr ⟨hIj_sub j hx, fun r ↦
        (mem_openCylinder_iff.mp (hu_cyl j hx)).2 ⟨r.val, by omega⟩⟩
    rcases hd.strictMonoOn_or_strictAntiOn_iterate_openCylinder k uk with hinc | hdec
    · exact eVariationOn.comp_le_of_monotoneOn φ (T^[k])
        (hinc.monotoneOn.mono hsub_k) fun x hx ↦ hd.mapsTo_Ico.iterate k (hIj_sub j hx)
    · exact eVariationOn.comp_le_of_antitoneOn φ (T^[k])
        (hdec.antitoneOn.mono hsub_k) fun x hx ↦ hd.mapsTo_Ico.iterate k (hIj_sub j hx)
  have hop := eVariationOn_branch_term_le (f := T^[m]) (g := gj j) (ψ := Sφ) (w := extIco w)
    (I := Ij j) (M := Mm) (Vψ := (m : ℝ) * Vφ) (Cw := |extIco w (x₀ j)| + Vj) (Vw := Vj)
    (isConnected_Ioo (hc_mono j.castSucc_lt_succ))
    ((hd.continuousOn_iterate_openCylinder m (u_cyl j)).mono (hu_cyl j))
    ((hd.strictMonoOn_or_strictAntiOn_iterate_openCylinder m (u_cyl j)).imp
      (fun h ↦ h.mono (hu_cyl j)) (fun h ↦ h.mono (hu_cyl j)))
    (fun _ hz ↦ Function.invFunOn_mem hz) (fun _ hz ↦ Function.invFunOn_eq hz)
    (hx₀_mem j) hMm_pos (fun y hy ↦ hSφ_le y (hIj_sub j hy)) (by positivity) hSφ_var
    (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    (fun y hy ↦ hw_dist y ⟨hy.1.le, hy.2⟩)
    ((eVariationOn.mono (extIco w)
      (show Ij j ⊆ Jj j from fun _ hx ↦ ⟨hx.1.le, hx.2⟩)).trans_eq hVj_eq)
  refine (add_le_add hpt hop).trans ?_
  rw [hVj_eq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

/-- Lasota–Yorke inequality on $BV([0, 1))$ for `intervalTransferCLM` with respect to any finite
Borel measure $\nu$ giving positive mass to every nonempty open subinterval, whenever
`potentialTopRate T φ < lam`. -/
theorem exists_lasotaYorke_intervalTransferCLM {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1))
    {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsFiniteMeasure ν]
    (hν_open : ∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 → 0 < ν (Subtype.val ⁻¹' Ioo a c))
    {lam : ℝ} (hlam : 0 < lam) (hlt : potentialTopRate T φ < lam) :
    ∃ m ≥ 1, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ B ≥ 0,
      ∀ w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ,
        (((lam⁻¹ • intervalTransferCLM hd hφ) ^ m) w).variation ≤
          ρ * w.variation + B * ∫ x, |w x| ∂ν := by
  classical
  have ⟨Mφ, hMφ⟩ := hφ.bddAbove_image_norm
  have hφ_bdd : BddAbove (φ '' Ico (0 : ℝ) 1) := ⟨Mφ, by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩)⟩
  let Vφ : ℝ := (eVariationOn φ (Ico (0 : ℝ) 1)).toReal
  have hVφ_nn : 0 ≤ Vφ := ENNReal.toReal_nonneg
  obtain ⟨m₀, hm₀1, hm₀_lt⟩ := (potentialTopRate_lt_iff hd.mapsTo_Ico hφ_bdd hlam).mp hlt
  let θ := potentialTopGrowth T φ m₀ / lam ^ m₀
  have hθ_nn : 0 ≤ θ :=
    div_nonneg (potentialTopGrowth_pos hd.mapsTo_Ico hφ_bdd m₀).le (by positivity)
  have hθ_lt : θ < 1 := (div_lt_one (pow_pos hlam m₀)).mpr hm₀_lt
  have htend0 : Tendsto (fun q : ℕ ↦ (5 + 3 * ((q * m₀ : ℕ) : ℝ) * Vφ) * θ ^ q) atTop (nhds 0) := by
    have h1 := (tendsto_const_nhds (x := (5 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt)
    have h2 := (tendsto_const_nhds (x := 3 * (m₀ : ℝ) * Vφ)).mul
      (tendsto_self_mul_const_pow_of_lt_one hθ_nn hθ_lt)
    simpa only [mul_zero, add_zero] using (h1.add h2).congr fun q ↦ by push_cast; ring
  obtain ⟨q, hq1, hq_lt⟩ :=
    ((eventually_ge_atTop 1).and (htend0.eventually (Iio_mem_nhds zero_lt_one))).exists
  let m := q * m₀; have hm1 : 1 ≤ m := Nat.mul_pos hq1 hm₀1
  let Mm := potentialTopGrowth T φ m
  have hMm_pos : 0 < Mm := potentialTopGrowth_pos hd.mapsTo_Ico hφ_bdd m
  let ρ := (5 + 3 * (m : ℝ) * Vφ) * (lam⁻¹ ^ m * Mm)
  have hρ_lt : ρ < 1 := by
    have hle : lam⁻¹ ^ m * Mm ≤ θ ^ q := by
      have h1 : lam⁻¹ ^ (q * m₀) * potentialTopGrowth T φ (q * m₀) ≤
          (lam⁻¹ ^ m₀) ^ q * potentialTopGrowth T φ m₀ ^ q := by
        rw [show lam⁻¹ ^ (q * m₀) = (lam⁻¹ ^ m₀) ^ q by rw [mul_comm, pow_mul]]
        exact mul_le_mul_of_nonneg_left
          (potentialTopGrowth_mul_le hd.mapsTo_Ico hφ_bdd q m₀) (by positivity)
      exact h1.trans_eq (by dsimp [θ]; rw [div_pow, inv_pow, div_eq_mul_inv]; ring)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_lt hq_lt
  let Bm : Set ℝ :=
    (⋃ k : Fin m, ⋃ i : Fin N, {x ∈ Ico (0 : ℝ) 1 | (T^[k.val]) x = b i.castSucc}) ∪ {0, 1}
  have hBm_fin : Bm.Finite := (finite_iUnion fun k : Fin m ↦ finite_iUnion fun i : Fin N ↦
    hd.finite_preimage_iterate_Ico k.val (b i.castSucc)).union
    ((finite_singleton 0).union (finite_singleton 1))
  have h0_mem : (0 : ℝ) ∈ hBm_fin.toFinset := hBm_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have h1_mem : (1 : ℝ) ∈ hBm_fin.toFinset := hBm_fin.mem_toFinset.mpr (Or.inr (Or.inr rfl))
  have hBm_Icc : ∀ x ∈ hBm_fin.toFinset, x ∈ Icc (0 : ℝ) 1 := fun x hx ↦ by
    rcases hBm_fin.mem_toFinset.mp hx with h | h
    · obtain ⟨_, _, h1, _⟩ := mem_iUnion₂.mp h; exact Ico_subset_Icc_self h1
    · rcases h with rfl | rfl <;> norm_num
  have hcard2 : 2 ≤ hBm_fin.toFinset.card := (by norm_num : 2 ≤ ({0, 1} : Finset ℝ).card).trans
    (Finset.card_le_card fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
  let K := hBm_fin.toFinset.card - 1
  have hKeq : hBm_fin.toFinset.card = K + 1 := (Nat.sub_add_cancel (by omega)).symm
  let c := hBm_fin.toFinset.orderEmbOfFin hKeq
  have hc_mono : StrictMono c := c.strictMono
  have hc_mem : ∀ j, c j ∈ hBm_fin.toFinset := fun j ↦ Finset.orderEmbOfFin_mem _ hKeq j
  have hc_range : ∀ x ∈ hBm_fin.toFinset, ∃ j, c j = x := fun x hx ↦
    mem_range.mp (Finset.range_orderEmbOfFin hBm_fin.toFinset hKeq ▸ Finset.mem_coe.mpr hx)
  have hc0 : c 0 = 0 := let ⟨j, hj⟩ := hc_range 0 h0_mem
    le_antisymm (hj ▸ hc_mono.monotone (Fin.zero_le j)) (hBm_Icc _ (hc_mem 0)).1
  have hc1 : c (Fin.last K) = 1 := let ⟨j, hj⟩ := hc_range 1 h1_mem
    le_antisymm (hBm_Icc _ (hc_mem _)).2 (hj ▸ hc_mono.monotone (Fin.le_last j))
  let Ij : Fin K → Set ℝ := fun j ↦ Ioo (c j.castSucc) (c j.succ)
  have hIj_sub : ∀ j, Ij j ⊆ Ico (0 : ℝ) 1 := fun j _ hx ↦
    ⟨(hc0 ▸ hc_mono.monotone (Fin.zero_le j.castSucc)).trans hx.1.le,
      hx.2.trans_le (hc1 ▸ hc_mono.monotone (Fin.le_last j.succ))⟩
  have hc_cyl : ∀ j : Fin K, ∃ u : Fin m → Fin N, Ij j ⊆ openCylinder T b m u := fun j ↦
    hd.subset_openCylinder_of_disjoint hm1 (convex_Ioo _ _) (hIj_sub j)
      (nonempty_Ioo.mpr (hc_mono j.castSucc_lt_succ)) fun x hx k i hbp ↦ by
        obtain ⟨r, hr⟩ := hc_range x (hBm_fin.mem_toFinset.mpr
          (Or.inl (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, hIj_sub j hx, hbp⟩⟩)))
        have h1 : j.castSucc < r := hc_mono.lt_iff_lt.mp (hr ▸ hx.1)
        have h2 : r < j.succ := hc_mono.lt_iff_lt.mp (hr ▸ hx.2)
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega
  choose u_cyl hu_cyl using hc_cyl
  let B : ℝ := lam⁻¹ ^ m * Mm * (4 + 3 * (m : ℝ) * Vφ) *
    ∑ j : Fin K, (ν (Subtype.val ⁻¹' Ij j)).toReal⁻¹
  refine ⟨m, hm1, ρ, ⟨by positivity, hρ_lt⟩, B, by positivity, fun w ↦ ?_⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε₀ := ε / (lam⁻¹ ^ m * Mm * (4 + 3 * (m : ℝ) * Vφ) * (K : ℝ) + 1)
  have hε₀ : 0 < ε₀ := by positivity
  have hpos_j : ∀ j : Fin K, 0 < ν (Subtype.val ⁻¹' Ij j) := fun j ↦
    hν_open (c j.castSucc) (c j.succ) (hc0 ▸ hc_mono.monotone (Fin.zero_le j.castSucc))
      (hc_mono j.castSucc_lt_succ) (hc1 ▸ hc_mono.monotone (Fin.le_last j.succ))
  choose x₀ hx₀_mem hx₀_le using fun j ↦ exists_anchor_of_pos_measure (hpos_j j) w hε₀
  have hint_nn : 0 ≤ ∫ x, |w x| ∂ν := integral_nonneg fun _ ↦ abs_nonneg _
  have hvar_m : eVariationOn (fun x : Set.Ico (0 : ℝ) 1 ↦
      ((lam⁻¹ • intervalTransferCLM hd hφ) ^ m) w x) univ ≤
      ENNReal.ofReal (ρ * w.variation + B * (∫ x, |w x| ∂ν) + ε) := by
    have hfun : (fun x : Set.Ico (0 : ℝ) 1 ↦ ((lam⁻¹ • intervalTransferCLM hd hφ) ^ m) w x) =
        fun x ↦ lam⁻¹ ^ m * (intervalTransferOp T φ)^[m] (extIco w) x.val :=
      funext fun x ↦ pow_smul_intervalTransferCLM_apply hd hφ lam⁻¹ m w x
    rw [hfun, eVariationOn_Ico_eq_subtype (f := fun x ↦ lam⁻¹ ^ m *
      (intervalTransferOp T φ)^[m] (extIco w) x)]
    have hsmul : eVariationOn (fun x ↦ lam⁻¹ ^ m * (intervalTransferOp T φ)^[m] (extIco w) x)
        (Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (lam⁻¹ ^ m) *
          eVariationOn ((intervalTransferOp T φ)^[m] (extIco w)) (Ico (0 : ℝ) 1) :=
      eVariationOn_const_mul_le (by positivity) _ _
    have htot_var := eVariationOn_iterate_branch_bound hd hφ hc_mono hc0 hc1 hu_cyl hMm_pos
      (fun y hy ↦ exp_birkhoff_le_potentialTopGrowth hd.mapsTo_Ico hφ_bdd m hy) w hx₀_mem
    refine (hsmul.trans (mul_le_mul_of_nonneg_left htot_var zero_le)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hsum_v : ∑ j : Fin K, eVariationOn (extIco w) (Ico (c j.castSucc) (c j.succ)) ≤
        ENNReal.ofReal w.variation :=
      (eVariationOn_partition_sum_le hc_mono hc0 hc1 (extIco w)).trans_eq
        (by rw [eVariationOn_extIco, w.variation_def, ENNReal.ofReal_toReal w.eVariationOn_ne_top])
    have hsum_a : ENNReal.ofReal (lam⁻¹ ^ m) * ∑ j : Fin K,
        ENNReal.ofReal (Mm * (4 + 3 * (m : ℝ) * Vφ) * |extIco w (x₀ j)|) ≤
        ENNReal.ofReal (B * (∫ x, |w x| ∂ν) + ε) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∑ j : Fin K, Mm * (4 + 3 * (m : ℝ) * Vφ) * |extIco w (x₀ j)| ≤
          ∑ j : Fin K, Mm * (4 + 3 * (m : ℝ) * Vφ) *
            ((ν (Subtype.val ⁻¹' Ij j)).toReal⁻¹ * (∫ x, |w x| ∂ν) + ε₀) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx₀_le j) (by positivity)
      have h2 : lam⁻¹ ^ m * (∑ j : Fin K, Mm * (4 + 3 * (m : ℝ) * Vφ) *
          ((ν (Subtype.val ⁻¹' Ij j)).toReal⁻¹ * (∫ x, |w x| ∂ν) + ε₀)) =
          B * (∫ x, |w x| ∂ν) + lam⁻¹ ^ m * Mm * (4 + 3 * (m : ℝ) * Vφ) * (K : ℝ) * ε₀ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B]; ring
      have h3 : lam⁻¹ ^ m * Mm * (4 + 3 * (m : ℝ) * Vφ) * (K : ℝ) * ε₀ ≤ ε := by
        dsimp only [ε₀]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      nlinarith [pow_nonneg (inv_nonneg.mpr hlam.le) m]
    have hpart_v : ENNReal.ofReal (lam⁻¹ ^ m * (Mm * (5 + 3 * (m : ℝ) * Vφ))) *
        ∑ j : Fin K, eVariationOn (extIco w) (Ico (c j.castSucc) (c j.succ)) ≤
        ENNReal.ofReal (lam⁻¹ ^ m * (Mm * (5 + 3 * (m : ℝ) * Vφ))) *
          ENNReal.ofReal w.variation := by
      gcongr
    have hB_nn' : 0 ≤ B := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg)
    refine (add_le_add hpart_v hsum_a).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) w.variation_nonneg)
        (add_nonneg (mul_nonneg hB_nn' hint_nn) hε.le)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [ρ]; ring_nf; rfl)
  rw [BoundedVariationFun.variation_def]
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hnn : 0 ≤ ρ * w.variation + B * (∫ x, |w x| ∂ν) + ε :=
    add_nonneg (add_nonneg (mul_nonneg hρ_nn w.variation_nonneg) (mul_nonneg hB_nn hint_nn)) hε.le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar_m).trans (ENNReal.toReal_ofReal hnn).le

/-- Covering lower bound for iterates of `lam⁻¹ • intervalTransferCLM hd hφ` on finite families of
nonempty open subintervals of $[0, 1)$, matching the cone contraction hypothesis. -/
theorem exists_covering_lower_bound_intervalTransferCLM {T : ℝ → ℝ} {M : ℕ} {b : Fin (M + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1))
    {φ : ℝ → ℝ} (hφ : BoundedVariationOn φ (Ico (0 : ℝ) 1)) {lam : ℝ} (hlam : 0 < lam)
    {K : ℕ} (a c : Fin K → ℝ) (h0 : ∀ j, 0 ≤ a j) (hlt : ∀ j, a j < c j) (h1 : ∀ j, c j ≤ 1)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ N ≥ 1, m ∣ N ∧ ∃ c₀ > 0, ∀ (j : Fin K) (w : BoundedVariationFun (Set.Ico (0 : ℝ) 1) ℝ),
      (∀ x, 0 ≤ w x) → (∀ y : Set.Ico (0 : ℝ) 1, y.val ∈ Ioo (a j) (c j) → (1 / 4 : ℝ) ≤ w y) →
      ∀ x : Set.Ico (0 : ℝ) 1, c₀ ≤ (((lam⁻¹ • intervalTransferCLM hd hφ) ^ N) w) x := by
  classical
  have ⟨Mφ, hMφ⟩ := hφ.bddAbove_image_norm
  have hlo : ∀ x ∈ Ico (0 : ℝ) 1, -Mφ ≤ φ x := fun x hx ↦
    neg_le_of_abs_le (by simpa [Real.norm_eq_abs] using hMφ ⟨x, hx, rfl⟩)
  have hcov : ∀ j : Fin K, ∃ n : ℕ, Ico (0 : ℝ) 1 ⊆ (T^[n]) '' Ioo (a j) (c j) := fun j ↦
    (isTopologicallyExactOn_iff.mp hex) (Ioo (a j) (c j))
      ⟨Ioo (a j) (c j), isOpen_Ioo, inter_eq_left.mpr fun _ hx ↦
        ⟨(h0 j).trans hx.1.le, hx.2.trans_le (h1 j)⟩⟩
      ⟨(a j + c j) / 2, by linarith [hlt j], by linarith [hlt j]⟩
  choose nj hnj using hcov
  have hcov_ge : ∀ (j : Fin K) {k : ℕ}, nj j ≤ k → Ico (0 : ℝ) 1 ⊆ (T^[k]) '' Ioo (a j) (c j) :=
    fun j {k} hk ↦ by
      induction k, hk using Nat.le_induction with
      | base => exact hnj j
      | succ _ _ ih =>
        rw [Function.iterate_succ', image_comp]
        exact (hd.surjOn_Ico_of_isTopologicallyExactOn hex).trans (image_mono ih)
  let N := m * (Finset.univ.sup nj + 1)
  refine ⟨N, Nat.mul_pos hm (Nat.succ_pos _), dvd_mul_right m _,
    (1 / 4 : ℝ) * lam⁻¹ ^ N * Real.exp (-Mφ) ^ N, by positivity, fun j w hw_nn hw_low x ↦ ?_⟩
  rw [pow_smul_intervalTransferCLM_apply, hd.iterate_intervalTransferOp φ _ N x.property,
    finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico N x.val)]
  obtain ⟨y, hy_Ioo, hyx⟩ := hcov_ge j ((Finset.le_sup (Finset.mem_univ j)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm))) x.property
  have hyI : y ∈ Ico (0 : ℝ) 1 := ⟨(h0 j).trans hy_Ioo.1.le, hy_Ioo.2.trans_le (h1 j)⟩
  have hsingle : Real.exp (-Mφ) ^ N * (1 / 4 : ℝ) ≤
      Real.exp (∑ k ∈ Finset.range N, φ ((T^[k]) y)) *
        (if hy : y ∈ Ico (0 : ℝ) 1 then w ⟨y, hy⟩ else 0) := by
    simp only [hyI, ↓reduceDIte]; rw [← Real.exp_natCast_mul]
    exact mul_le_mul (Real.exp_le_exp.mpr ((by simp : (N : ℝ) * -Mφ = ∑ _k ∈ Finset.range N, -Mφ) ▸
      Finset.sum_le_sum fun k _ ↦ hlo _ (hd.mapsTo_Ico.iterate k hyI)))
      (hw_low ⟨y, hyI⟩ hy_Ioo) (by norm_num) (Real.exp_nonneg _)
  have hsum_ge : Real.exp (-Mφ) ^ N * (1 / 4 : ℝ) ≤
      ∑ u ∈ (hd.finite_preimage_iterate_Ico N x.val).toFinset,
        Real.exp (∑ k ∈ Finset.range N, φ ((T^[k]) u)) *
          (if hu : u ∈ Ico (0 : ℝ) 1 then w ⟨u, hu⟩ else 0) :=
    hsingle.trans (Finset.single_le_sum
      (f := fun u ↦ Real.exp (∑ k ∈ Finset.range N, φ ((T^[k]) u)) *
        (if hu : u ∈ Ico (0 : ℝ) 1 then w ⟨u, hu⟩ else 0))
      (fun u _ ↦ mul_nonneg (Real.exp_nonneg _) (by
        by_cases hu : u ∈ Ico (0 : ℝ) 1 <;> simp [hu, hw_nn]))
      ((hd.finite_preimage_iterate_Ico N x.val).mem_toFinset.mpr ⟨hyI, hyx⟩))
  calc (1 / 4 : ℝ) * lam⁻¹ ^ N * Real.exp (-Mφ) ^ N
      = lam⁻¹ ^ N * (Real.exp (-Mφ) ^ N * (1 / 4 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_ge (by positivity)

end BVContinuityAndLasotaYorke

/-! ### Section 4: Positive and negative witnesses -/

section Witnesses
open Filter Function MeasureTheory Set

/-- For the doubling map `betaMap 2` and zero potential, `intervalTransferOp (betaMap 2) 0 1 x = 2`
for every $x \in [0, 1)$. -/
theorem intervalTransferOp_betaMap_two_zero_one {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    intervalTransferOp (betaMap 2) 0 1 x = 2 := by
  have hpre : {y ∈ Ico (0 : ℝ) 1 | betaMap 2 y = x} = {x / 2, (x + 1) / 2} := by
    ext y; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, betaMap_def]
    refine ⟨fun ⟨⟨hy0, hy1⟩, hyx⟩ ↦ ?_, fun h ↦ h.elim (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1],
        by linarith [hx.2]⟩, by rw [show (2 : ℝ) * (x / 2) = x by ring, Int.fract_eq_self.mpr hx]⟩)
      (fun hy ↦ hy ▸ ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by
        rw [show (2 : ℝ) * ((x + 1) / 2) = x + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
          Int.fract_eq_self.mpr hx]⟩)⟩
    by_cases hhalf : y < 1 / 2
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx; exact Or.inl (by linarith)
    · push Not at hhalf
      rw [show (2 : ℝ) * y = (2 * y - 1) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hyx
      exact Or.inr (by linarith)
  rw [intervalTransferOp_def, hpre, finsum_mem_pair (by linarith : x / 2 ≠ (x + 1) / 2)]
  simp; norm_num

/-- Positive witness: `betaMap 2` with zero potential satisfies
`potentialTopRate < transferVolRate`. -/
theorem potentialTopRate_lt_transferVolRate_betaMap_two_zero :
    potentialTopRate (betaMap 2) 0 < transferVolRate (betaMap 2) 0 := by
  have hne : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  have htop : potentialTopRate (betaMap 2) 0 = 1 := by
    simp [potentialTopRate_def, show ∀ n, potentialTopGrowth (betaMap 2) 0 n = 1 from
      fun _ ↦ by simp [potentialTopGrowth_def, hne]]
  have hit : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1,
      (intervalTransferOp (betaMap 2) 0)^[n] 1 x = (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => intro _ _; simp
    | succ k ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      calc intervalTransferOp (betaMap 2) 0 ((intervalTransferOp (betaMap 2) 0)^[k] 1) x
          = intervalTransferOp (betaMap 2) 0 (((2 : ℝ) ^ k) • (1 : ℝ → ℝ)) x :=
            intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ by simp [ih y hy]) x
        _ = (2 : ℝ) ^ k * intervalTransferOp (betaMap 2) 0 1 x := intervalTransferOp_smul _ _ _ _ _
        _ = (2 : ℝ) ^ (k + 1) := by rw [intervalTransferOp_betaMap_two_zero_one hx, pow_succ]
  have hvol : transferVolRate (betaMap 2) 0 = 2 := by
    have hg : ∀ n, transferVolGrowth (betaMap 2) 0 n = (2 : ℝ) ^ n := fun n ↦ by
      rw [transferVolGrowth_def, setIntegral_congr_fun measurableSet_Ico fun x hx ↦ hit n x hx,
        setIntegral_Ico_const]
    rw [transferVolRate_def]
    exact (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rw [hg n, rpow_pow_inv_cancel zero_le_two (by omega)]⟩)).limsup_eq
  rw [htop, hvol]; norm_num

/-- Negative witness: `id` with `unitBreakpoint` and zero potential fails
`potentialTopRate < transferVolRate`. -/
theorem not_potentialTopRate_lt_transferVolRate_id_zero :
    ¬ potentialTopRate id 0 < transferVolRate id 0 := by
  have hne : (Ico (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_lt_one⟩
  have htop : potentialTopRate id 0 = 1 := by
    simp [potentialTopRate_def, show ∀ n, potentialTopGrowth id 0 n = 1 from
      fun _ ↦ by simp [potentialTopGrowth_def, hne]]
  have hvol : transferVolRate id 0 = 1 := by
    have hit : ∀ n, ∀ x ∈ Ico (0 : ℝ) 1, (intervalTransferOp id 0)^[n] 1 x = 1 := fun n ↦ by
      induction n with
      | zero => intro _ _; simp
      | succ k ih =>
        intro x hx; rw [Function.iterate_succ_apply']
        rw [intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) (fun y hy ↦ ih y hy) x,
          intervalTransferOp_def, show {y ∈ Ico (0 : ℝ) 1 | id y = x} = {x} by
            ext y; simp only [mem_ofPred_eq, id_eq, mem_singleton_iff]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hx, h⟩⟩, finsum_mem_singleton]; simp
    have hg : ∀ n, transferVolGrowth id 0 n = 1 := fun n ↦ by
      rw [transferVolGrowth_def, setIntegral_congr_fun measurableSet_Ico fun x hx ↦ hit n x hx,
        setIntegral_Ico_const]
    simp [transferVolRate_def, hg]
  rw [htop, hvol]; exact lt_irrefl 1

end Witnesses

end Dynamics
