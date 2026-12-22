/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Hill.Spectrum

/-!
# Courant--Fischer Bounds, Morse Index, Nullity, and Translation Invariance

This module establishes the Courant--Fischer min-max variational inequalities, Morse index
characterization, Sturm--Liouville nullity bound `z(L_Q) ≤ 2`, strict positivity criterion, and
spatial translation invariance for the periodic Hill operator `L_Q u := -u'' + Q u` on
`H²_per([0, L]) ⊂ L²(AddCircle L)`.

## Main declarations

* **Courant--Fischer variational inequalities**:
  `HillOperator.hillEigenvalue_le_hillForm_of_orthogonal`,
  `HillOperator.courant_lower_of_finrank`, `HillOperator.courant_upper_of_span`.
* **Morse index and nullity**:
  `HillOperator.hillNegIndex`, `HillOperator.hillNullity`,
  `HillOperator.hillNegIndex_def`, `HillOperator.hillNullity_def`,
  `HillOperator.hillEigenvalue_lt_zero_iff`, `HillOperator.hillEigenvalue_eq_zero_iff`,
  `HillOperator.hillEigenvalue_pos_iff`, `HillOperator.hillNegIndex_le_of_nonneg_on_ker`,
  `HillOperator.le_hillNegIndex_of_neg_on_submodule`,
  `HillOperator.le_hillNegIndex_add_hillNullity_of_nonpos`,
  `HillOperator.hillForm_neg_of_mem_neg_span`, `HillOperator.finrank_ker_hillOp_eq_hillNullity`,
  `HillOperator.hillNullity_le_two`,
  `HillOperator.hillNegIndex_eq_zero_and_hillNullity_eq_zero_of_pos`.
* **Spatial translation invariance**:
  `HillOperator.hillNegIndex_translate`, `HillOperator.hillNullity_translate`.

## References

* Giovana Alves, Fábio Natali, *Monotonicity of the period map for the equation
  $-\varphi''+\varphi-\varphi^{k}=0$*, arXiv:2212.07561 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped InnerProductSpace Real Topology

namespace HillOperator

section VariationalAndIndex

variable (L : ℝ) [hL : Fact (0 < L)] (Q : C(AddCircle L, ℝ))

private theorem hasSum_hillEigenbasis_inner_mul_const
    (u v : Lp ℝ 2 (volume : Measure (AddCircle L))) (c : ℝ) :
    HasSum (fun n : ℕ ↦
      c * ⟪u, (hillEigenfunction L Q n).val⟫_ℝ * ⟪(hillEigenfunction L Q n).val, v⟫_ℝ)
      (c * ⟪u, v⟫_ℝ) := by
  have h0 := ((hillEigenbasis L Q).hasSum_inner_mul_inner u v).mul_left c
  convert h0 using 1; ext n; rw [hillEigenbasis_apply]; ring

/-- Rayleigh lower bound for vectors orthogonal to the first `n` eigenfunctions. -/
theorem hillEigenvalue_le_hillForm_of_orthogonal (n : ℕ) (v : AddCircle.PeriodicH L 1)
    (horth : ∀ j < n, ⟪v.val, (hillEigenfunction L Q j).val⟫_ℝ = 0) :
    hillEigenvalue L Q n * ‖v.val‖ ^ 2 ≤ hillForm L Q v v := by
  have hts := hillForm_eq_tsum L Q v
  have hL2 : HasSum (fun k : ℕ ↦
      hillEigenvalue L Q n * ⟪v.val, (hillEigenfunction L Q k).val⟫_ℝ ^ 2)
      (hillEigenvalue L Q n * ‖v.val‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    convert hasSum_hillEigenbasis_inner_mul_const L Q v.val v.val (hillEigenvalue L Q n) using 1
    ext k; rw [real_inner_comm (hillEigenfunction L Q k).val]; ring
  rw [← hL2.tsum_eq, hts.2]
  refine hL2.summable.tsum_le_tsum (fun k ↦ ?_) hts.1
  by_cases hkn : k < n
  · simp [horth k hkn]
  · exact mul_le_mul_of_nonneg_right (monotone_hillEigenvalue L Q (not_lt.1 hkn)) (sq_nonneg _)

/-- **Courant--Fischer lower bound**: any subspace `W ⊆ H¹_per([0, L])` with `n < finrank W`
contains a nonzero vector `w` with `λₙ ‖w‖²_{L²} ≤ Q(w, w)`. -/
theorem courant_lower_of_finrank (n : ℕ) (W : Submodule ℝ (AddCircle.PeriodicH L 1))
    (hW : n < Module.finrank ℝ W) :
    ∃ w ∈ W, w ≠ 0 ∧ hillEigenvalue L Q n * ‖w.val‖ ^ 2 ≤ hillForm L Q w w := by
  have hfinW : Module.Finite ℝ W := Module.finite_of_finrank_pos (lt_of_le_of_lt (Nat.zero_le n) hW)
  let P : W →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun w j ↦ ⟪w.val.val, (hillEigenfunction L Q j.val).val⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by ext j; simp [inner_add_left]
      map_smul' := fun c w ↦ by ext j; simp [inner_smul_left] }
  have hker : LinearMap.ker P ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_range_add_finrank_ker P
    rw [hbot, finrank_bot, add_zero] at hle
    have hrng : Module.finrank ℝ (LinearMap.range P) ≤ n := by
      simpa using Submodule.finrank_le (LinearMap.range P)
    omega
  obtain ⟨⟨w, hwW⟩, hwker, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨w, hwW, by simpa using hwne,
    hillEigenvalue_le_hillForm_of_orthogonal L Q n w fun j hj ↦ ?_⟩
  exact congrFun (LinearMap.mem_ker.1 hwker) ⟨j, hj⟩

/-- **Courant--Fischer upper bound**: on the span of the first `n + 1` eigenfunctions,
`hillForm L Q w w ≤ λₙ ‖w‖²_{L²}`. -/
theorem courant_upper_of_span (n : ℕ) (w : AddCircle.PeriodicH L 1)
    (hw : w ∈ Submodule.span ℝ (Set.range (fun j : Fin (n + 1) ↦
      AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q j.val)))) :
    hillForm L Q w w ≤ hillEigenvalue L Q n * ‖w.val‖ ^ 2 := by
  have horth : ∀ k : ℕ, n < k → ⟪w.val, (hillEigenfunction L Q k).val⟫_ℝ = 0 := by
    intro k hk
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [AddCircle.PeriodicH.val_add, inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        rw [AddCircle.PeriodicH.val_smul, inner_smul_left, RCLike.conj_to_real, ha, mul_zero])
      hw
    rcases hz with ⟨j, rfl⟩
    rw [AddCircle.PeriodicH.val_toLower]
    exact (orthonormal_hillEigenfunction L Q).2 (by omega : j.val ≠ k)
  have hts := hillForm_eq_tsum L Q w
  have hL2 : HasSum (fun k : ℕ ↦
      hillEigenvalue L Q n * ⟪w.val, (hillEigenfunction L Q k).val⟫_ℝ ^ 2)
      (hillEigenvalue L Q n * ‖w.val‖ ^ 2) := by
    rw [← real_inner_self_eq_norm_sq]
    convert hasSum_hillEigenbasis_inner_mul_const L Q w.val w.val (hillEigenvalue L Q n) using 1
    ext k; rw [real_inner_comm (hillEigenfunction L Q k).val]; ring
  rw [hts.2, ← hL2.tsum_eq]
  refine hts.1.tsum_le_tsum (fun k ↦ ?_) hL2.summable
  by_cases hkn : k ≤ n
  · exact mul_le_mul_of_nonneg_right (monotone_hillEigenvalue L Q hkn) (sq_nonneg _)
  · simp [horth k (not_le.1 hkn)]



/-- The Morse index of the periodic Hill operator: number of strictly negative eigenvalues
counted with multiplicity. -/
def hillNegIndex : ℕ :=
  Set.ncard {n : ℕ | hillEigenvalue L Q n < 0}

/-- The nullity of the periodic Hill operator: multiplicity of `0` as an eigenvalue. -/
def hillNullity : ℕ :=
  Set.ncard {n : ℕ | hillEigenvalue L Q n = 0}

theorem hillNegIndex_def : hillNegIndex L Q = Set.ncard {n : ℕ | hillEigenvalue L Q n < 0} := by
  unfold hillNegIndex; rfl

theorem hillNullity_def : hillNullity L Q = Set.ncard {n : ℕ | hillEigenvalue L Q n = 0} := by
  unfold hillNullity; rfl

private theorem finite_setOf_hillEigenvalue_le (c : ℝ) :
    {n : ℕ | hillEigenvalue L Q n ≤ c}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 (tendsto_hillEigenvalue_atTop L Q)) (c + 1)
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range]; by_contra hle
  linarith [hN n (not_lt.1 hle), show hillEigenvalue L Q n ≤ c from hn]

private theorem downset_finite_eq_Iio {S : Set ℕ} (hfin : S.Finite)
    (hdown : ∀ {a b : ℕ}, a ≤ b → b ∈ S → a ∈ S) :
    S = Set.Iio S.ncard := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hne' : hfin.toFinset.Nonempty := ⟨x, hfin.mem_toFinset.2 hx⟩
    let m := hfin.toFinset.max' hne'
    have hmS : m ∈ S := hfin.mem_toFinset.1 (Finset.max'_mem _ _)
    have hS_eq : S = Set.Iio (m + 1) := by
      ext k; exact ⟨fun hk ↦ Nat.lt_succ_of_le (Finset.le_max' _ _ (hfin.mem_toFinset.2 hk)),
        fun hk ↦ hdown (Nat.lt_succ_iff.1 hk) hmS⟩
    have hcard : S.ncard = m + 1 := by
      rw [hS_eq, show Set.Iio (m + 1) = (Finset.range (m + 1) : Set ℕ) from by ext; simp,
        Set.ncard_coe_finset, Finset.card_range]
    exact hcard ▸ hS_eq
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [hne]

/-- `hillEigenvalue L Q n < 0` holds if and only if `n < hillNegIndex L Q`. -/
theorem hillEigenvalue_lt_zero_iff (n : ℕ) :
    hillEigenvalue L Q n < 0 ↔ n < hillNegIndex L Q := by
  have hfin : {k : ℕ | hillEigenvalue L Q k < 0}.Finite :=
    (finite_setOf_hillEigenvalue_le L Q 0).subset fun _ (hk : hillEigenvalue L Q _ < 0) ↦ hk.le
  have heq := downset_finite_eq_Iio hfin fun hab hb ↦
    lt_of_le_of_lt (monotone_hillEigenvalue L Q hab) hb
  rw [hillNegIndex_def]
  exact Set.ext_iff.1 heq n

private theorem hillEigenvalue_le_zero_iff (n : ℕ) :
    hillEigenvalue L Q n ≤ 0 ↔ n < hillNegIndex L Q + hillNullity L Q := by
  have hfin_le := finite_setOf_hillEigenvalue_le L Q 0
  have hfin_lt : {k : ℕ | hillEigenvalue L Q k < 0}.Finite :=
    hfin_le.subset fun _ (hk : hillEigenvalue L Q _ < 0) ↦ hk.le
  have hfin_eq : {k : ℕ | hillEigenvalue L Q k = 0}.Finite :=
    hfin_le.subset fun _ (hk : hillEigenvalue L Q _ = 0) ↦ hk.le
  have heq := downset_finite_eq_Iio hfin_le fun hab hb ↦
    le_trans (monotone_hillEigenvalue L Q hab) hb
  have hunion : {k : ℕ | hillEigenvalue L Q k ≤ 0} =
      {k : ℕ | hillEigenvalue L Q k < 0} ∪ {k : ℕ | hillEigenvalue L Q k = 0} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_union]; exact le_iff_lt_or_eq
  have hdisj : Disjoint {k : ℕ | hillEigenvalue L Q k < 0}
      {k : ℕ | hillEigenvalue L Q k = 0} :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ ne_of_lt h1 h2
  have hcard : {k : ℕ | hillEigenvalue L Q k ≤ 0}.ncard =
      hillNegIndex L Q + hillNullity L Q := by
    rw [hunion, Set.ncard_union_eq hdisj hfin_lt hfin_eq, hillNegIndex_def, hillNullity_def]
  exact (Set.ext_iff.1 heq n).trans (by rw [hcard]; rfl)

/-- `hillEigenvalue L Q n = 0` holds if and only if
`hillNegIndex L Q ≤ n < hillNegIndex L Q + hillNullity L Q`. -/
theorem hillEigenvalue_eq_zero_iff (n : ℕ) :
    hillEigenvalue L Q n = 0 ↔
      hillNegIndex L Q ≤ n ∧ n < hillNegIndex L Q + hillNullity L Q := by
  rw [le_antisymm_iff, hillEigenvalue_le_zero_iff, ← not_lt, hillEigenvalue_lt_zero_iff,
    not_lt, and_comm]

/-- `0 < hillEigenvalue L Q n` holds if and only if `hillNegIndex L Q + hillNullity L Q ≤ n`. -/
theorem hillEigenvalue_pos_iff (n : ℕ) :
    0 < hillEigenvalue L Q n ↔ hillNegIndex L Q + hillNullity L Q ≤ n := by
  rw [← not_le, hillEigenvalue_le_zero_iff, not_lt]

/-- Upper bound on the Morse index from nonnegativity of `hillForm` on the kernel of `k` linear
functionals. -/
theorem hillNegIndex_le_of_nonneg_on_ker {k : ℕ}
    (f : AddCircle.PeriodicH L 1 →ₗ[ℝ] (Fin k → ℝ))
    (hf : ∀ v ∈ LinearMap.ker f, 0 ≤ hillForm L Q v v) :
    hillNegIndex L Q ≤ k := by
  by_contra hlt
  have hk_lt : k < hillNegIndex L Q := not_le.1 hlt
  let m := hillNegIndex L Q
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le k) hk_lt
  let u : Fin m → AddCircle.PeriodicH L 1 :=
    fun j ↦ AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q j.val)
  let W : Submodule ℝ (AddCircle.PeriodicH L 1) := Submodule.span ℝ (Set.range u)
  have hu_li : LinearIndependent ℝ u := by
    have horth := (orthonormal_hillEigenfunction L Q).comp (fun j : Fin m ↦ j.val) Fin.val_injective
    refine LinearIndependent.of_comp (AddCircle.PeriodicH.toL2 L 1).toLinearMap ?_
    have hfun : ((AddCircle.PeriodicH.toL2 L 1).toLinearMap ∘ u) =
        ((fun n ↦ (hillEigenfunction L Q n).val) ∘ fun j : Fin m ↦ j.val) := by
      ext j; simp [u, AddCircle.PeriodicH.toL2_apply]
    rw [hfun]; exact horth.linearIndependent
  have hfinW : Module.finrank ℝ W = m := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
  have hfinW' : Module.Finite ℝ W := Module.finite_of_finrank_pos (hfinW ▸ hm_pos)
  let fW : W →ₗ[ℝ] (Fin k → ℝ) := f.comp W.subtype
  have hker : LinearMap.ker fW ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_range_add_finrank_ker fW
    rw [hbot, finrank_bot, add_zero, hfinW] at hle
    have hrng : Module.finrank ℝ (LinearMap.range fW) ≤ k := by
      simpa using Submodule.finrank_le (LinearMap.range fW)
    omega
  obtain ⟨⟨w, hwW⟩, hwker, hwne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hnonneg : 0 ≤ hillForm L Q w w := hf w (LinearMap.mem_ker.1 hwker)
  have hw_val_ne0 : w.val ≠ 0 :=
    fun h ↦ hwne (Subtype.ext (AddCircle.PeriodicH.val_injective h))
  have hW_span : w ∈ Submodule.span ℝ (Set.range (fun j : Fin ((m - 1) + 1) ↦
      AddCircle.PeriodicH.toLower L (by decide) (hillEigenfunction L Q j.val))) := by
    convert hwW using 2; ext x; simp only [Set.mem_range, u]
    exact ⟨fun ⟨j, h⟩ ↦ ⟨⟨j.val, by omega⟩, h⟩, fun ⟨j, h⟩ ↦ ⟨⟨j.val, by omega⟩, h⟩⟩
  have hup := courant_upper_of_span L Q (m - 1) w hW_span
  have hlam_neg : hillEigenvalue L Q (m - 1) < 0 :=
    (hillEigenvalue_lt_zero_iff L Q (m - 1)).2 (Nat.sub_lt hm_pos zero_lt_one)
  have hneg : hillForm L Q w w < 0 :=
    lt_of_le_of_lt hup (mul_neg_of_neg_of_pos hlam_neg (sq_pos_of_pos (norm_pos_iff.2 hw_val_ne0)))
  linarith

/-- Lower bound on the Morse index from a finite-dimensional negative-definite subspace. -/
theorem le_hillNegIndex_of_neg_on_submodule {k : ℕ}
    (W : Submodule ℝ (AddCircle.PeriodicH L 1)) (hW : Module.finrank ℝ W = k)
    (hneg : ∀ w ∈ W, w ≠ 0 → hillForm L Q w w < 0) :
    k ≤ hillNegIndex L Q := by
  by_contra hlt
  obtain ⟨w, hwW, hwne, hlow⟩ := courant_lower_of_finrank L Q (hillNegIndex L Q) W
    (hW ▸ not_le.1 hlt)
  have hlam_nn : 0 ≤ hillEigenvalue L Q (hillNegIndex L Q) :=
    not_lt.1 fun h ↦ lt_irrefl _ ((hillEigenvalue_lt_zero_iff L Q _).1 h)
  exact absurd (hneg w hwW hwne) (not_lt.2 (le_trans (mul_nonneg hlam_nn (sq_nonneg _)) hlow))

/-- Lower bound on `hillNegIndex + hillNullity` from a nonpositive subspace. -/
theorem le_hillNegIndex_add_hillNullity_of_nonpos {k : ℕ}
    (W : Submodule ℝ (AddCircle.PeriodicH L 1)) (hW : k ≤ Module.finrank ℝ W)
    (hnp : ∀ w ∈ W, hillForm L Q w w ≤ 0) :
    k ≤ hillNegIndex L Q + hillNullity L Q := by
  by_contra hlt
  obtain ⟨w, hwW, hwne, hlow⟩ := courant_lower_of_finrank L Q
    (hillNegIndex L Q + hillNullity L Q) W (lt_of_lt_of_le (not_le.1 hlt) hW)
  have hw_val_ne0 : w.val ≠ 0 := fun h ↦ hwne (AddCircle.PeriodicH.val_injective h)
  have hlam_pos : 0 < hillEigenvalue L Q (hillNegIndex L Q + hillNullity L Q) :=
    (hillEigenvalue_pos_iff L Q _).2 le_rfl
  linarith [hnp w hwW,
    lt_of_lt_of_le (mul_pos hlam_pos (sq_pos_of_pos (norm_pos_iff.2 hw_val_ne0))) hlow]

/-- Identification of `Module.finrank ℝ (LinearMap.ker (hillOp L Q).toLinearMap)` with
`hillNullity L Q`. -/
theorem finrank_ker_hillOp_eq_hillNullity :
    Module.finrank ℝ (LinearMap.ker (hillOp L Q).toLinearMap) = hillNullity L Q := by
  let a := hillNegIndex L Q
  let m := hillNullity L Q
  let u : Fin m → LinearMap.ker (hillOp L Q).toLinearMap := fun j ↦
    ⟨hillEigenfunction L Q (a + j.val), by
      change hillOp L Q (hillEigenfunction L Q (a + j.val)) = 0
      rw [hillOp_hillEigenfunction]
      have h0 : hillEigenvalue L Q (a + j.val) = 0 :=
        (hillEigenvalue_eq_zero_iff L Q (a + j.val)).2 ⟨Nat.le_add_right a j.val, by omega⟩
      rw [h0, zero_smul]⟩
  have hu_li : LinearIndependent ℝ u := by
    have horth := (orthonormal_hillEigenfunction L Q).comp
      (fun j : Fin m ↦ a + j.val) (fun i j hij ↦ by ext; exact Nat.add_left_cancel hij)
    refine LinearIndependent.of_comp
      ((AddCircle.PeriodicH.toL2 L 2).toLinearMap.comp
        (LinearMap.ker (hillOp L Q).toLinearMap).subtype)
      ?_
    have hfun : (((AddCircle.PeriodicH.toL2 L 2).toLinearMap.comp
        (LinearMap.ker (hillOp L Q).toLinearMap).subtype) ∘ u) =
        ((fun n ↦ (hillEigenfunction L Q n).val) ∘ fun j : Fin m ↦ a + j.val) := by
      ext j; simp [u, AddCircle.PeriodicH.toL2_apply]
    rw [hfun]; exact horth.linearIndependent
  have hu_span : ⊤ ≤ Submodule.span ℝ (Set.range u) := by
    rintro ⟨p, hp⟩ -
    have hker : hillOp L Q p = 0 := hp
    have horth : ∀ k : ℕ, hillEigenvalue L Q k ≠ 0 →
        ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ = 0 := fun k hk ↦ by
      have h1 : ⟪p.val, hillOp L Q (hillEigenfunction L Q k)⟫_ℝ = 0 := by
        rw [← inner_hillOp_comm, hker, inner_zero_left]
      rw [hillOp_hillEigenfunction, inner_smul_right, mul_eq_zero] at h1
      rw [hillEigenbasis_apply, real_inner_comm]; exact h1.resolve_left hk
    have hsum := (hillEigenbasis L Q).hasSum_repr p.val
    have hfin : HasSum (fun k : ℕ ↦ (hillEigenbasis L Q).repr p.val k •
        (hillEigenbasis L Q) k)
        (∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ •
          (hillEigenfunction L Q (a + j.val)).val) := by
      have hterm : (fun k : ℕ ↦ (hillEigenbasis L Q).repr p.val k •
          (hillEigenbasis L Q) k) =
          fun k : ℕ ↦ if k ∈ Finset.Ico a (a + m) then
            ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ • (hillEigenfunction L Q k).val else 0 := by
        funext k; rw [(hillEigenbasis L Q).repr_apply_apply, hillEigenbasis_apply]
        by_cases hk : k ∈ Finset.Ico a (a + m)
        · exact (ite_eq_left_iff.2 fun h ↦ absurd hk h).symm
        · rw [Finset.mem_Ico] at hk
          have hne0 : hillEigenvalue L Q k ≠ 0 := by
            rw [ne_eq, hillEigenvalue_eq_zero_iff]; exact hk
          have hz := horth k hne0; rw [hillEigenbasis_apply] at hz
          rw [ite_eq_right_iff.2 fun h ↦ absurd h (Finset.mem_Ico.not.2 hk), hz, zero_smul]
      rw [hterm]
      have hhas : HasSum
          (fun k : ℕ ↦ if k ∈ Finset.Ico a (a + m) then
            ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ • (hillEigenfunction L Q k).val else 0)
          (∑ k ∈ Finset.Ico a (a + m),
            ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ • (hillEigenfunction L Q k).val) := by
        have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
          (s := Finset.Ico a (a + m))
          (f := fun k : ℕ ↦ if k ∈ Finset.Ico a (a + m) then
            ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ • (hillEigenfunction L Q k).val else 0)
          fun k hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk
        convert h using 2 with k hk
        exact (ite_eq_left_iff.2 fun h ↦ absurd hk h).symm
      have hsum_eq : (∑ k ∈ Finset.Ico a (a + m),
          ⟪(hillEigenbasis L Q) k, p.val⟫_ℝ • (hillEigenfunction L Q k).val) =
          ∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ •
            (hillEigenfunction L Q (a + j.val)).val := by
        refine Finset.sum_bij'
          (fun k hk ↦ (⟨k - a, by rw [Finset.mem_Ico] at hk; omega⟩ : Fin m))
          (fun (j : Fin m) _ ↦ a + j.val)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun (j : Fin m) _ ↦ Finset.mem_Ico.2 ⟨Nat.le_add_right a j.val, by omega⟩)
          (fun k hk ↦ Nat.add_sub_cancel' (Finset.mem_Ico.1 hk).1)
          (fun (j : Fin m) _ ↦ Fin.ext (Nat.add_sub_cancel_left a j.val))
          (fun k hk ↦ by rw [Nat.add_sub_cancel' (Finset.mem_Ico.1 hk).1])
      exact hsum_eq ▸ hhas
    have hp_eq : (⟨p, hp⟩ : LinearMap.ker (hillOp L Q).toLinearMap) =
        ∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ • u j := by
      ext1; apply AddCircle.PeriodicH.val_injective
      have hp_sum : p.val = ∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ •
          (hillEigenfunction L Q (a + j.val)).val := hsum.unique hfin
      have hval_rhs : (∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ • u j).val.val =
          ∑ j : Fin m, ⟪(hillEigenbasis L Q) (a + j.val), p.val⟫_ℝ •
            (hillEigenfunction L Q (a + j.val)).val := by
        have hsub : ∀ x : LinearMap.ker (hillOp L Q).toLinearMap,
            x.val.val = ((AddCircle.PeriodicH.toL2 L 2).toLinearMap.comp
              (LinearMap.ker (hillOp L Q).toLinearMap).subtype) x := fun x ↦ by
          simp [AddCircle.PeriodicH.toL2_apply]
        rw [hsub, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [u, AddCircle.PeriodicH.toL2_apply]
      exact hp_sum.trans hval_rhs.symm
    rw [hp_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rw [← finrank_top ℝ (LinearMap.ker (hillOp L Q).toLinearMap),
    le_antisymm hu_span le_top, finrank_span_eq_card hu_li, Fintype.card_fin]

/-- Sturm--Liouville nullity bound: the periodic kernel of `-u'' + Q u = 0` has dimension at
most `2`. -/
theorem hillNullity_le_two : hillNullity L Q ≤ 2 := by
  rw [← finrank_ker_hillOp_eq_hillNullity L Q]
  let Q_r : ℝ → ℝ := fun x : ℝ ↦ Q (x : AddCircle L)
  have hQr : Continuous Q_r := Q.continuous.comp (AddCircle.continuous_mk' L)
  have hpQr : Function.Periodic Q_r L := fun x ↦ by simp [Q_r]
  have hQl : AddCircle.liftContinuous L hQr hpQr = Q := by
    ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp [AddCircle.liftContinuous_coe, Q_r]
  have hsol : ∀ p : LinearMap.ker (hillOp L Q).toLinearMap,
      IsHillSol Q_r (fun x : ℝ ↦ p.val.toContinuousMap L (by decide) x) := fun ⟨p, hp⟩ ↦ by
    rw [← hillOp_eq_zero_iff_isHillSol L hQr hpQr, hQl]; exact hp
  have hdiff : ∀ p : LinearMap.ker (hillOp L Q).toLinearMap,
      DifferentiableAt ℝ (fun x : ℝ ↦ p.val.toContinuousMap L (by decide) x) 0 := fun p ↦
    ((isHillSol_iff _ _).1 (hsol p)).1.differentiable (by norm_num) 0
  let ev : LinearMap.ker (hillOp L Q).toLinearMap →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p ↦ (p.val.toContinuousMap L (by decide) (0 : ℝ),
        _root_.deriv (fun x : ℝ ↦ p.val.toContinuousMap L (by decide) x) 0)
      map_add' := fun p q ↦ by
        have hsum : (fun x : ℝ ↦ (p + q).val.toContinuousMap L (by decide) x) =
            (fun x : ℝ ↦ p.val.toContinuousMap L (by decide) x) +
              (fun x : ℝ ↦ q.val.toContinuousMap L (by decide) x) := by
          ext x; simp
        ext
        · simp
        · change _root_.deriv (fun x : ℝ ↦ (p + q).val.toContinuousMap L (by decide) x) 0 = _
          rw [hsum, deriv_add (hdiff p) (hdiff q)]; rfl
      map_smul' := fun c p ↦ by
        have hsmul : (fun x : ℝ ↦ (c • p).val.toContinuousMap L (by decide) x) =
            (fun x : ℝ ↦ c * p.val.toContinuousMap L (by decide) x) := by
          ext x; simp [smul_eq_mul]
        ext
        · simp [smul_eq_mul]
        · change _root_.deriv (fun x : ℝ ↦ (c • p).val.toContinuousMap L (by decide) x) 0 = _
          rw [hsmul, deriv_const_mul c (hdiff p)]; rfl }
  have hev_inj : Function.Injective ev := fun p q hpq ↦ by
    have hpq0 := sub_eq_zero.2 hpq; rw [← map_sub] at hpq0
    have hz := (hsol (p - q)).eq_zero_of_init_zero hQr (congrArg Prod.fst hpq0)
      (congrArg Prod.snd hpq0)
    have hcmap : (p - q).val.toContinuousMap L (by decide) = 0 := by
      ext x; obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x; exact hz y
    exact sub_eq_zero.1 (Subtype.ext (AddCircle.PeriodicH.toContinuousMap_injective L (by decide)
      (hcmap.trans (map_zero _).symm)))
  have hfin_ker : Module.Finite ℝ (LinearMap.ker (hillOp L Q).toLinearMap) :=
    FiniteDimensional.of_injective ev hev_inj
  simpa using LinearMap.finrank_le_finrank_of_injective hev_inj


/-- Strict positivity of a continuous periodic potential forces every Hill eigenvalue to be
strictly positive, hence both the Morse index and the nullity vanish. -/
theorem hillNegIndex_eq_zero_and_hillNullity_eq_zero_of_pos
    (hQ : ∀ x : AddCircle L, 0 < Q x) :
    hillNegIndex L Q = 0 ∧ hillNullity L Q = 0 := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty Q.continuous.continuousOn
  have hc : 0 < Q x₀ := hQ x₀
  have hpos_eig : ∀ n : ℕ, 0 < hillEigenvalue L Q n := fun n ↦ by
    let u₁ := AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q n)
    have h1 := hillForm_hillEigenfunction_right L Q n u₁
    have hnorm : ‖(hillEigenfunction L Q n).val‖ = 1 := (orthonormal_hillEigenfunction L Q).1 n
    change hillForm L Q u₁ u₁ = _ at h1
    rw [AddCircle.PeriodicH.val_toLower, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
      hillForm_apply, AddCircle.PeriodicH.val_toLower] at h1
    have hmul_pos : Q x₀ ≤ ⟪AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val,
        (hillEigenfunction L Q n).val⟫_ℝ := by
      have hnorm_sq : Q x₀ * ‖(hillEigenfunction L Q n).val‖ ^ 2 ≤
          ⟪AddCircle.mulContL2 L Q (hillEigenfunction L Q n).val,
            (hillEigenfunction L Q n).val⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae
          ((L2.integrable_inner _ _).const_mul _) (L2.integrable_inner _ _) ?_
        filter_upwards [AddCircle.coeFn_mulContL2 L Q (hillEigenfunction L Q n).val] with x hx
        simp only [hx, RCLike.inner_apply, conj_trivial]
        have hmin : Q x₀ ≤ Q x := hx₀ (Set.mem_univ x)
        nlinarith [sq_nonneg ((hillEigenfunction L Q n).val x)]
      simpa [hnorm] using hnorm_sq
    have hder : 0 ≤ ⟪u₁.deriv 1, u₁.deriv 1⟫_ℝ := real_inner_self_nonneg
    linarith [hc]
  have hneg : {n : ℕ | hillEigenvalue L Q n < 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ absurd (hpos_eig n) (not_lt.2 (le_of_lt hn))
  have hzero : {n : ℕ | hillEigenvalue L Q n = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n hn ↦ (hpos_eig n).ne' hn
  rw [hillNegIndex_def, hillNullity_def, hneg, hzero]; simp

/-- Strict negativity of `hillForm L Q` on nonzero elements of the negative eigenspace span. -/
theorem hillForm_neg_of_mem_neg_span {w : AddCircle.PeriodicH L 1} (hw_ne : w ≠ 0)
    (hw_span : w ∈ Submodule.span ℝ (Set.range fun j : Fin (hillNegIndex L Q) ↦
      AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val))) :
    hillForm L Q w w < 0 := by
  have hm : 0 < hillNegIndex L Q := by
    by_contra h0
    have hz : hillNegIndex L Q = 0 := by omega
    have hbot : Submodule.span ℝ (Set.range fun j : Fin (hillNegIndex L Q) ↦
        AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) = ⊥ := by
      rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩
      have hlt : j.val < 0 := by omega
      exact absurd hlt (Nat.not_lt_zero _)
    rw [hbot, Submodule.mem_bot] at hw_span; exact hw_ne hw_span
  have hup := courant_upper_of_span L Q (hillNegIndex L Q - 1) w (by
    convert hw_span using 2; ext z; simp only [Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩⟩)
  have hlam_neg : hillEigenvalue L Q (hillNegIndex L Q - 1) < 0 :=
    (hillEigenvalue_lt_zero_iff L Q (hillNegIndex L Q - 1)).2 (Nat.sub_lt hm zero_lt_one)
  have hw_val_ne : w.val ≠ 0 := fun h ↦ hw_ne (AddCircle.PeriodicH.val_injective h)
  exact lt_of_le_of_lt hup
    (mul_neg_of_neg_of_pos hlam_neg (sq_pos_of_pos (norm_pos_iff.2 hw_val_ne)))

end VariationalAndIndex

/-! ### 2. Spatial translation invariance of Morse index and nullity -/

section TranslationInvariance

private theorem coeff_translateRealL2 {L : ℝ} [hL : Fact (0 < L)] (r : ℝ)
    (u : Lp ℝ 2 (volume : Measure (AddCircle L))) (n : ℤ) :
    ‖(AddCircle.realL2ToCircleSobolev0 L (AddCircle.translateRealL2 L r u)).coeff n‖ =
      ‖(AddCircle.realL2ToCircleSobolev0 L u).coeff n‖ := by
  rw [AddCircle.coeff_realL2ToCircleSobolev0, AddCircle.coeff_realL2ToCircleSobolev0]
  have hae : AddCircle.fourierCoeff
      (fun x : AddCircle L ↦ (AddCircle.translateRealL2 L r u x : ℂ)) n =
      AddCircle.fourierCoeff (fun x : AddCircle L ↦ (u (x - (r : AddCircle L)) : ℂ)) n := by
    refine congrFun (AddCircle.fourierCoeff_congr_ae ?_) n
    have h0 : (AddCircle.translateRealL2 L r u : AddCircle L → ℝ)
        =ᵐ[ENNReal.ofReal L • AddCircle.haarAddCircle]
        fun x ↦ u (x - (r : AddCircle L)) := by
      rw [← AddCircle.volume_eq_smul_haarAddCircle (T := L)]
      exact AddCircle.coeFn_translateRealL2 L r u
    exact ((Measure.ae_ennreal_smul_measure_iff
      (p := fun x ↦ (AddCircle.translateRealL2 L r u x) = u (x - (r : AddCircle L)))
      (ENNReal.ofReal_pos.2 hL.out).ne').1 h0).mono fun x hx ↦ congrArg Complex.ofReal hx
  rw [hae]
  have hshift : AddCircle.fourierCoeff
      (fun x : AddCircle L ↦ (u (x - (r : AddCircle L)) : ℂ)) n =
      AddCircle.fourier (-n) (r : AddCircle L) *
        AddCircle.fourierCoeff (fun x : AddCircle L ↦ (u x : ℂ)) n := by
    simp only [AddCircle.fourierCoeff_eq_intervalIntegral (T := L) _ n 0, zero_add]
    have hinv : (∫ x in (0 : ℝ)..L, AddCircle.fourier (-n) (x : AddCircle L) *
          (u ((x : AddCircle L) - (r : AddCircle L)) : ℂ)) =
        ∫ y in (-r)..(L - r), AddCircle.fourier (-n) ((y + r : ℝ) : AddCircle L) *
          (u (y : AddCircle L) : ℂ) := by
      have h1 := intervalIntegral.integral_comp_sub_right
        (fun x : ℝ ↦ AddCircle.fourier (-n) ((x + r : ℝ) : AddCircle L) *
          (u (x : AddCircle L) : ℂ)) r (a := 0) (b := L)
      simp only [zero_sub] at h1
      rw [← h1]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [sub_add_cancel, AddCircle.coe_sub]
    have hper : Function.Periodic
        (fun y : ℝ ↦ AddCircle.fourier (-n) ((y + r : ℝ) : AddCircle L) *
          (u (y : AddCircle L) : ℂ)) L := by
      intro y; simp
    have hper_int := hper.intervalIntegral_add_eq (-r) 0
    rw [show (-r) + L = L - r by ring, zero_add] at hper_int
    have hpull : (∫ y in (0 : ℝ)..L, AddCircle.fourier (-n) ((y + r : ℝ) : AddCircle L) *
          (u (y : AddCircle L) : ℂ)) =
        AddCircle.fourier (-n) (r : AddCircle L) *
          ∫ y in (0 : ℝ)..L, AddCircle.fourier (-n) (y : AddCircle L) *
            (u (y : AddCircle L) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [AddCircle.coe_add, AddCircle.fourier_apply, AddCircle.fourier_apply,
        AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
      ring
    simp only [Complex.real_smul, Complex.ofReal_inv, one_div, smul_eq_mul]
    rw [hinv, hper_int, hpull]; ring
  have hnf : ‖AddCircle.fourier (-n) (r : AddCircle L)‖ = 1 := by
    rw [AddCircle.fourier_apply, Circle.norm_coe]
  rw [hshift, norm_mul, hnf, one_mul]

private theorem norm_periodicIterDeriv_translateRealL2 {L : ℝ} [hL : Fact (0 < L)] (r : ℝ)
    {u : Lp ℝ 2 (volume : Measure (AddCircle L))} (hu : AddCircle.MemPeriodicH L 1 u) :
    ∃ hu' : AddCircle.MemPeriodicH L 1 (AddCircle.translateRealL2 L r u),
      ‖AddCircle.periodicIterDeriv L 1 hu' le_rfl‖ =
        ‖AddCircle.periodicIterDeriv L 1 hu le_rfl‖ := by
  have hu' : AddCircle.MemPeriodicH L 1 (AddCircle.translateRealL2 L r u) := by
    rw [AddCircle.memPeriodicH_iff] at hu ⊢
    exact hu.congr fun n ↦ by rw [coeff_translateRealL2]
  refine ⟨hu', (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_⟩
  rw [AddCircle.norm_sq_periodicIterDeriv, AddCircle.norm_sq_periodicIterDeriv]
  congr 1; exact tsum_congr fun n ↦ by rw [coeff_translateRealL2]

private noncomputable def translateH1 {L : ℝ} [hL : Fact (0 < L)] (r : ℝ) :
    AddCircle.PeriodicH L 1 ≃ₗᵢ[ℝ] AddCircle.PeriodicH L 1 where
  toFun u := ⟨AddCircle.translateRealL2 L r u.val,
    (norm_periodicIterDeriv_translateRealL2 r u.mem).choose⟩
  invFun u := ⟨AddCircle.translateRealL2 L (-r) u.val,
    (norm_periodicIterDeriv_translateRealL2 (-r) u.mem).choose⟩
  map_add' u v := by apply AddCircle.PeriodicH.ext; simp [AddCircle.PeriodicH.val_add]
  map_smul' c u := by apply AddCircle.PeriodicH.ext; simp [AddCircle.PeriodicH.val_smul]
  left_inv u := by
    apply AddCircle.PeriodicH.ext
    apply Lp.ext
    have hmp := AddCircle.measurePreserving_add_right_circle L (r : AddCircle L)
    filter_upwards [AddCircle.coeFn_translateRealL2 L (-r) (AddCircle.translateRealL2 L r u.val),
      hmp.quasiMeasurePreserving.ae_eq_comp (AddCircle.coeFn_translateRealL2 L r u.val)]
      with x h1 h2
    have h2' : (AddCircle.translateRealL2 L r u.val) (x + (r : AddCircle L)) =
        u.val (x + (r : AddCircle L) - (r : AddCircle L)) := h2
    rw [h1, AddCircle.coe_neg, sub_neg_eq_add, h2', add_sub_cancel_right]
  right_inv u := by
    apply AddCircle.PeriodicH.ext
    apply Lp.ext
    have hmp := AddCircle.measurePreserving_sub_right_circle L (r : AddCircle L)
    filter_upwards [AddCircle.coeFn_translateRealL2 L r (AddCircle.translateRealL2 L (-r) u.val),
      hmp.quasiMeasurePreserving.ae_eq_comp (AddCircle.coeFn_translateRealL2 L (-r) u.val)]
      with x h1 h2
    have h2' : (AddCircle.translateRealL2 L (-r) u.val) (x - (r : AddCircle L)) =
        u.val (x - (r : AddCircle L) - (-r : AddCircle L)) := h2
    rw [h1, h2', sub_neg_eq_add, sub_add_cancel]
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [AddCircle.PeriodicH.norm_sq_eq, AddCircle.PeriodicH.norm_sq_eq,
      Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    have hv : ‖AddCircle.translateRealL2 L r u.val‖ = ‖u.val‖ :=
      (AddCircle.translateRealL2 L r).norm_map u.val
    have hd := (norm_periodicIterDeriv_translateRealL2 r u.mem).choose_spec
    rw [AddCircle.PeriodicH.deriv_of_le le_rfl, AddCircle.PeriodicH.deriv_of_le le_rfl] at *
    change ‖AddCircle.translateRealL2 L r u.val‖ ^ 2 +
        ‖AddCircle.periodicIterDeriv L 1 _ le_rfl‖ ^ 2 =
      ‖u.val‖ ^ 2 + ‖AddCircle.periodicIterDeriv L 1 u.mem le_rfl‖ ^ 2
    rw [hv, hd]

private theorem continuous_sub_const {Q_r : ℝ → ℝ} (hQr : Continuous Q_r) (r : ℝ) :
    Continuous (fun x ↦ Q_r (x - r)) :=
  hQr.comp (continuous_id.sub continuous_const)

private theorem periodic_sub_const {L : ℝ} {Q_r : ℝ → ℝ}
    (hpQr : Function.Periodic Q_r L) (r : ℝ) :
    Function.Periodic (fun x ↦ Q_r (x - r)) L :=
  fun x ↦ (congrArg Q_r (add_sub_right_comm x L r)).trans (hpQr (x - r))

private theorem hillForm_translateH1 {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) (r : ℝ)
    (u v : AddCircle.PeriodicH L 1) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    let Q_t := AddCircle.liftContinuous L (continuous_sub_const hQr r) (periodic_sub_const hpQr r)
    hillForm L Q_t (translateH1 r u) (translateH1 r v) = hillForm L Q u v := by
  intro Q Q_t
  rw [hillForm_apply, hillForm_apply]
  have h1 : ⟪(translateH1 r u).deriv 1, (translateH1 r v).deriv 1⟫_ℝ =
      ⟪u.deriv 1, v.deriv 1⟫_ℝ := by
    have hnorm_sum : ‖(translateH1 r (u + v)).deriv 1‖ ^ 2 = ‖(u + v).deriv 1‖ ^ 2 := by
      have hn := congrArg (· ^ 2) ((translateH1 r).norm_map (u + v))
      rw [AddCircle.PeriodicH.norm_sq_eq, AddCircle.PeriodicH.norm_sq_eq,
        Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton] at hn
      have hv : ‖(translateH1 r (u + v)).val‖ = ‖(u + v).val‖ :=
        (AddCircle.translateRealL2 L r).norm_map _
      rw [hv] at hn; linarith
    have hnorm_sub : ‖(translateH1 r (u - v)).deriv 1‖ ^ 2 = ‖(u - v).deriv 1‖ ^ 2 := by
      have hn := congrArg (· ^ 2) ((translateH1 r).norm_map (u - v))
      rw [AddCircle.PeriodicH.norm_sq_eq, AddCircle.PeriodicH.norm_sq_eq,
        Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton] at hn
      have hv : ‖(translateH1 r (u - v)).val‖ = ‖(u - v).val‖ :=
        (AddCircle.translateRealL2 L r).norm_map _
      rw [hv] at hn; linarith
    rw [map_add, AddCircle.PeriodicH.deriv_add, AddCircle.PeriodicH.deriv_add,
      norm_add_sq_real, norm_add_sq_real] at hnorm_sum
    rw [map_sub, AddCircle.PeriodicH.deriv_sub, AddCircle.PeriodicH.deriv_sub,
      norm_sub_sq_real, norm_sub_sq_real] at hnorm_sub
    linarith
  have h2 : ⟪AddCircle.mulContL2 L Q_t (translateH1 r u).val, (translateH1 r v).val⟫_ℝ =
      ⟪AddCircle.mulContL2 L Q u.val, v.val⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    have hQ_eq : ∀ z : AddCircle L, Q_t z = Q (z - (r : AddCircle L)) := fun z ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
      rw [← AddCircle.coe_sub]
      have hQt : Q_t (x : AddCircle L) = Q_r (x - r) :=
        AddCircle.liftContinuous_coe L (continuous_sub_const hQr r) (periodic_sub_const hpQr r) x
      have hQx : Q ((x - r : ℝ) : AddCircle L) = Q_r (x - r) :=
        AddCircle.liftContinuous_coe L hQr hpQr (x - r)
      exact hQt.trans hQx.symm
    have hae : (fun x : AddCircle L ↦
          ⟪AddCircle.mulContL2 L Q_t (translateH1 r u).val x, (translateH1 r v).val x⟫_ℝ) =ᵐ[volume]
        fun x : AddCircle L ↦
          ⟪AddCircle.mulContL2 L Q u.val (x - (r : AddCircle L)),
            v.val (x - (r : AddCircle L))⟫_ℝ := by
      have hmp := AddCircle.measurePreserving_sub_right_circle L (r : AddCircle L)
      filter_upwards [AddCircle.coeFn_mulContL2 L Q_t (translateH1 r u).val,
        AddCircle.coeFn_translateRealL2 L r u.val,
        AddCircle.coeFn_translateRealL2 L r v.val,
        hmp.quasiMeasurePreserving.ae_eq_comp (AddCircle.coeFn_mulContL2 L Q u.val)]
        with x h1 h2 h3 h4
      have h2' : ((translateH1 r u).val) x = u.val (x - (r : AddCircle L)) := h2
      have h3' : ((translateH1 r v).val) x = v.val (x - (r : AddCircle L)) := h3
      have h4' : (AddCircle.mulContL2 L Q u.val) (x - (r : AddCircle L)) =
          Q (x - (r : AddCircle L)) * u.val (x - (r : AddCircle L)) := h4
      rw [h1, h2', h3', h4', hQ_eq]
    rw [integral_congr_ae hae]
    exact (AddCircle.measurePreserving_sub_right_circle L (r : AddCircle L)).integral_comp'
      (f := MeasurableEquiv.subRight (r : AddCircle L))
      (fun y : AddCircle L ↦ ⟪AddCircle.mulContL2 L Q u.val y, v.val y⟫_ℝ)
  rw [h1, h2]

private theorem hillIndex_translate_le {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) (r : ℝ) :
    let Q := AddCircle.liftContinuous L hQr hpQr
    let Q_t := AddCircle.liftContinuous L (continuous_sub_const hQr r) (periodic_sub_const hpQr r)
    hillNegIndex L Q ≤ hillNegIndex L Q_t ∧
      hillNegIndex L Q + hillNullity L Q ≤ hillNegIndex L Q_t + hillNullity L Q_t := by
  intro Q Q_t
  let T := translateH1 (L := L) r
  let m := hillNegIndex L Q
  let z := hillNullity L Q
  have hm : m ≤ hillNegIndex L Q_t := by
    let u : Fin m → AddCircle.PeriodicH L 1 := fun j ↦
      T (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val))
    let W : Submodule ℝ (AddCircle.PeriodicH L 1) := Submodule.span ℝ (Set.range u)
    have hu_li : LinearIndependent ℝ u := by
      have horth := (orthonormal_hillEigenfunction L Q).comp (fun j : Fin m ↦ j.val)
        Fin.val_injective
      have hli0 : LinearIndependent ℝ (fun j : Fin m ↦
          AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) := by
        refine LinearIndependent.of_comp (AddCircle.PeriodicH.toL2 L 1).toLinearMap ?_
        have hfun : ((AddCircle.PeriodicH.toL2 L 1).toLinearMap ∘ fun j : Fin m ↦
            AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) =
            ((fun n ↦ (hillEigenfunction L Q n).val) ∘ fun j : Fin m ↦ j.val) := by
          ext j; simp [AddCircle.PeriodicH.toL2_apply]
        rw [hfun]; exact horth.linearIndependent
      exact hli0.map' T.toLinearEquiv.toLinearMap T.toLinearEquiv.ker
    have hfinW : Module.finrank ℝ W = m := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
    refine le_hillNegIndex_of_neg_on_submodule L Q_t W hfinW fun w hw hwne ↦ ?_
    let w₀ : AddCircle.PeriodicH L 1 := T.symm w
    have hw₀_ne : w₀ ≠ 0 := fun h ↦ hwne (by simpa [w₀] using congrArg T h)
    have hw₀_span : w₀ ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦
        AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) := by
      have him : W = Submodule.map T.toLinearEquiv.toLinearMap
          (Submodule.span ℝ (Set.range fun j : Fin m ↦
            AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val))) := by
        dsimp [W]; rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [him, Submodule.mem_map] at hw
      obtain ⟨v, hv, hTv⟩ := hw
      change T v = w at hTv
      have hv_eq : v = w₀ := by dsimp [w₀]; rw [← hTv, T.symm_apply_apply]
      rwa [← hv_eq]
    have hneg0 : hillForm L Q w₀ w₀ < 0 := hillForm_neg_of_mem_neg_span L Q hw₀_ne hw₀_span
    have htw : T w₀ = w := T.apply_symm_apply w
    rw [← htw, hillForm_translateH1 hQr hpQr r w₀ w₀]
    exact hneg0
  have hmz : m + z ≤ hillNegIndex L Q_t + hillNullity L Q_t := by
    let u : Fin (m + z) → AddCircle.PeriodicH L 1 := fun j ↦
      T (AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val))
    let W : Submodule ℝ (AddCircle.PeriodicH L 1) := Submodule.span ℝ (Set.range u)
    have hu_li : LinearIndependent ℝ u := by
      have horth := (orthonormal_hillEigenfunction L Q).comp (fun j : Fin (m + z) ↦ j.val)
        Fin.val_injective
      have hli0 : LinearIndependent ℝ (fun j : Fin (m + z) ↦
          AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) := by
        refine LinearIndependent.of_comp (AddCircle.PeriodicH.toL2 L 1).toLinearMap ?_
        have hfun : ((AddCircle.PeriodicH.toL2 L 1).toLinearMap ∘ fun j : Fin (m + z) ↦
            AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) =
            ((fun n ↦ (hillEigenfunction L Q n).val) ∘ fun j : Fin (m + z) ↦ j.val) := by
          ext j; simp [AddCircle.PeriodicH.toL2_apply]
        rw [hfun]; exact horth.linearIndependent
      exact hli0.map' T.toLinearEquiv.toLinearMap T.toLinearEquiv.ker
    have hfinW : Module.finrank ℝ W = m + z := by rw [finrank_span_eq_card hu_li, Fintype.card_fin]
    refine le_hillNegIndex_add_hillNullity_of_nonpos L Q_t W (le_of_eq hfinW.symm) fun w hw ↦ ?_
    rcases Nat.eq_zero_or_pos (m + z) with h0 | hpos
    · have hbot : W = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨j, rfl⟩
        have hlt : j.val < 0 := by omega
        exact absurd hlt (Nat.not_lt_zero _)
      rw [hbot, Submodule.mem_bot] at hw; subst hw; simp
    · let w₀ : AddCircle.PeriodicH L 1 := T.symm w
      have hw₀_span : w₀ ∈ Submodule.span ℝ (Set.range fun j : Fin ((m + z - 1) + 1) ↦
          AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2) (hillEigenfunction L Q j.val)) := by
        have him : W = Submodule.map T.toLinearEquiv.toLinearMap
            (Submodule.span ℝ (Set.range fun j : Fin (m + z) ↦
              AddCircle.PeriodicH.toLower L (by decide : 1 ≤ 2)
                (hillEigenfunction L Q j.val))) := by
          dsimp [W]; rw [Submodule.map_span, ← Set.range_comp]; rfl
        rw [him, Submodule.mem_map] at hw
        obtain ⟨v, hv, hTv⟩ := hw
        change T v = w at hTv
        have hv_eq : v = w₀ := by dsimp [w₀]; rw [← hTv, T.symm_apply_apply]
        rw [← hv_eq]
        convert hv using 2; ext z'; simp only [Set.mem_range]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.val, by omega⟩, hj⟩⟩
      have hup := courant_upper_of_span L Q (m + z - 1) w₀ hw₀_span
      have hle0 : hillEigenvalue L Q (m + z - 1) ≤ 0 := by
        by_contra hgt; push Not at hgt
        have h1 := (hillEigenvalue_pos_iff L Q (m + z - 1)).1 hgt
        omega
      have hnp : hillForm L Q w₀ w₀ ≤ 0 :=
        le_trans hup (mul_nonpos_of_nonpos_of_nonneg hle0 (sq_nonneg _))
      have htw : T w₀ = w := T.apply_symm_apply w
      rwa [← htw, hillForm_translateH1 hQr hpQr r w₀ w₀]
  exact ⟨hm, hmz⟩

/-- **Spatial translation invariance of the Morse index**: shifting a continuous `L`-periodic
potential `Q_r` by `r` preserves `hillNegIndex`. -/
theorem hillNegIndex_translate {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) (r : ℝ)
    (hQr_t : Continuous (fun x ↦ Q_r (x - r)) := hQr.comp (continuous_id.sub continuous_const))
    (hpQr_t : Function.Periodic (fun x ↦ Q_r (x - r)) L :=
      fun x ↦ (congrArg Q_r (add_sub_right_comm x L r)).trans (hpQr (x - r))) :
    hillNegIndex L (AddCircle.liftContinuous L hQr_t hpQr_t) =
      hillNegIndex L (AddCircle.liftContinuous L hQr hpQr) := by
  have h1 := (hillIndex_translate_le hQr hpQr r).1
  have h2 := (hillIndex_translate_le hQr_t hpQr_t (-r)).1
  have hQ_back : AddCircle.liftContinuous L
      (continuous_sub_const hQr_t (-r)) (periodic_sub_const hpQr_t (-r)) =
      AddCircle.liftContinuous L hQr hpQr := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp [AddCircle.liftContinuous_coe]
  rw [hQ_back] at h2
  exact le_antisymm h2 h1

/-- **Spatial translation invariance of the nullity**: shifting a continuous `L`-periodic
potential `Q_r` by `r` preserves `hillNullity`. -/
theorem hillNullity_translate {L : ℝ} [hL : Fact (0 < L)] {Q_r : ℝ → ℝ}
    (hQr : Continuous Q_r) (hpQr : Function.Periodic Q_r L) (r : ℝ)
    (hQr_t : Continuous (fun x ↦ Q_r (x - r)) := hQr.comp (continuous_id.sub continuous_const))
    (hpQr_t : Function.Periodic (fun x ↦ Q_r (x - r)) L :=
      fun x ↦ (congrArg Q_r (add_sub_right_comm x L r)).trans (hpQr (x - r))) :
    hillNullity L (AddCircle.liftContinuous L hQr_t hpQr_t) =
      hillNullity L (AddCircle.liftContinuous L hQr hpQr) := by
  have hidx := hillNegIndex_translate hQr hpQr r hQr_t hpQr_t
  have h1 := (hillIndex_translate_le hQr hpQr r).2
  have h2 := (hillIndex_translate_le hQr_t hpQr_t (-r)).2
  have hQ_back : AddCircle.liftContinuous L
      (continuous_sub_const hQr_t (-r)) (periodic_sub_const hpQr_t (-r)) =
      AddCircle.liftContinuous L hQr hpQr := by
    ext z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp [AddCircle.liftContinuous_coe]
  rw [hQ_back] at h2
  omega

end TranslationInvariance

end HillOperator
