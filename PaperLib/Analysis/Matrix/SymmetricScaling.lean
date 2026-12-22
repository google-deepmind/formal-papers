/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.Hall.Basic

/-!
# Symmetric Diagonal Scaling to Doubly Stochastic Matrices

This module develops the theory of doubly stochastic matrices over `ℝ` and proves the
Csima–Datta symmetric `DAD` scaling theorem together with its Hall-type block-zero corollary.

A square real matrix `P` is doubly stochastic (`Matrix.IsDoublyStochastic P`) if all entries are
nonnegative and all row and column sums equal `1`. Given a symmetric nonnegative real matrix `M`
(satisfying `M ≠ 0` when `V` is nonempty), `M` admits a strictly positive symmetric diagonal
scaling `diagonal d * M * diagonal d` that is doubly stochastic if and only if every nonzero entry
of `M` lies on a permutation diagonal of nonzero entries
(`Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_iff`).

## Main declarations

- **Doubly stochastic predicate and API**: `Matrix.IsDoublyStochastic`,
  `Matrix.isDoublyStochastic_def`, `Matrix.isDoublyStochastic_iff`,
  `Matrix.IsDoublyStochastic.nonneg`, `Matrix.IsDoublyStochastic.rowSum_eq_one`,
  `Matrix.IsDoublyStochastic.colSum_eq_one`, `Matrix.IsDoublyStochastic.transpose`,
  `Matrix.isDoublyStochastic_transpose`, `Matrix.isDoublyStochastic_one`,
  `Matrix.IsDoublyStochastic.diagonal_mul_self_iff`.
- **Csima–Datta symmetric `DAD` scaling theorem**:
  `Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_iff`.
- **Hall-condition scaling corollary**:
  `Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_of_card_add_lt`.
- **Positive and sharpness witnesses (`Fin 2`)**:
  `Matrix.exists_pos_diagonal_mul_self_isDoublyStochastic_finTwo_witness`,
  `Matrix.not_exists_isDoublyStochastic_zero_finTwo_witness`,
  `Matrix.not_exists_pos_diagonal_mul_self_isDoublyStochastic_finTwo_witness`.

## References

* Matthew Kwan, Yuval Wigderson, *The inertia bound is far from tight*, arXiv:2312.04925 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### 1. Doubly Stochastic Matrices and Symmetric Diagonal Scaling -/

section DoublyStochastic

variable {V : Type*} [Fintype V]

/-- A real square matrix `P` is doubly stochastic if every entry is nonnegative and every row
sum and column sum equals `1`. -/
def IsDoublyStochastic (P : Matrix V V ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

/-- Definitional expansion of `Matrix.IsDoublyStochastic`. -/
theorem isDoublyStochastic_def (P : Matrix V V ℝ) :
    P.IsDoublyStochastic ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) :=
  Iff.rfl

/-- Characterization of `Matrix.IsDoublyStochastic` by entrywise nonnegativity and unit row and
column sums. -/
@[simp, grind =]
theorem isDoublyStochastic_iff (P : Matrix V V ℝ) :
    P.IsDoublyStochastic ↔
      (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) :=
  Iff.rfl

/-- Every entry of a doubly stochastic matrix is nonnegative. -/
theorem IsDoublyStochastic.nonneg {P : Matrix V V ℝ} (hP : P.IsDoublyStochastic) (i j : V) :
    0 ≤ P i j :=
  hP.1 i j

/-- Every row sum of a doubly stochastic matrix equals `1`. -/
theorem IsDoublyStochastic.rowSum_eq_one {P : Matrix V V ℝ} (hP : P.IsDoublyStochastic) (i : V) :
    ∑ j, P i j = 1 :=
  hP.2.1 i

/-- Every column sum of a doubly stochastic matrix equals `1`. -/
theorem IsDoublyStochastic.colSum_eq_one {P : Matrix V V ℝ} (hP : P.IsDoublyStochastic) (j : V) :
    ∑ i, P i j = 1 :=
  hP.2.2 j

/-- The transpose of a doubly stochastic matrix is doubly stochastic. -/
theorem IsDoublyStochastic.transpose {P : Matrix V V ℝ} (hP : P.IsDoublyStochastic) :
    Pᵀ.IsDoublyStochastic :=
  ⟨fun j i ↦ hP.nonneg i j, hP.colSum_eq_one, hP.rowSum_eq_one⟩

/-- A matrix is doubly stochastic if and only if its transpose is doubly stochastic. -/
@[grind =]
theorem isDoublyStochastic_transpose (P : Matrix V V ℝ) :
    Pᵀ.IsDoublyStochastic ↔ P.IsDoublyStochastic :=
  ⟨fun h ↦ by simpa only [Matrix.transpose_transpose] using h.transpose,
    IsDoublyStochastic.transpose⟩

/-- The identity matrix is doubly stochastic. -/
theorem isDoublyStochastic_one [DecidableEq V] : (1 : Matrix V V ℝ).IsDoublyStochastic := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]

private lemma diagonal_mul_mul_diagonal_apply [DecidableEq V] (d : V → ℝ) (M : Matrix V V ℝ)
    (i j : V) :
    (diagonal d * M * diagonal d) i j = d i * M i j * d j := by
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- For a symmetric matrix `M` and diagonal weights `d`, `diagonal d * M * diagonal d` is
doubly stochastic if and only if all entries `d i * M i j * d j` are nonnegative and all row
sums equal `1`. -/
theorem IsDoublyStochastic.diagonal_mul_self_iff [DecidableEq V] {M : Matrix V V ℝ}
    (hSymm : M.IsSymm) (d : V → ℝ) :
    (diagonal d * M * diagonal d).IsDoublyStochastic ↔
      (∀ i j, 0 ≤ d i * M i j * d j) ∧ ∀ i, ∑ j, d i * M i j * d j = 1 := by
  simp only [isDoublyStochastic_iff, diagonal_mul_mul_diagonal_apply]
  refine ⟨fun ⟨hnn, hrow, _⟩ ↦ ⟨hnn, hrow⟩, fun ⟨hnn, hrow⟩ ↦ ⟨hnn, hrow, fun j ↦ ?_⟩⟩
  calc ∑ i, d i * M i j * d j
      = ∑ i, d j * M j i * d i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : M i j = M j i := by simpa [Matrix.IsSymm] using congrFun (congrFun hSymm.eq j) i
        rw [hji]
        ring
    _ = 1 := hrow j

end DoublyStochastic

/-! ### 2. Csima–Datta Symmetric Scaling Theorem -/

section CsimaDatta

private lemma exists_perm_of_exists_injective {V : Type*} [Finite V]
    (P : V → V → Prop) {a b : V} (hab : P a b)
    (hf : ∃ f : {x : V // x ≠ a} → {y : V // y ≠ b},
      Function.Injective f ∧ ∀ x, P x.val (f x).val) :
    ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, P i (π i) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  rcases hf with ⟨f, hf_inj, hf_mem⟩
  have hcard : Fintype.card {x : V // x ≠ a} = Fintype.card {y : V // y ≠ b} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_unique]
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  let e : {x : V // x ≠ a} ≃ {y : V // y ≠ b} := Equiv.ofBijective f hf_bij
  refine ⟨{
    toFun := fun x ↦ if hx : x = a then b else (e ⟨x, hx⟩).val
    invFun := fun y ↦ if hy : y = b then a else (e.symm ⟨y, hy⟩).val
    left_inv := fun x ↦ by
      by_cases hx : x = a
      · simp [hx]
      · have hne : (e ⟨x, hx⟩).val ≠ b := (e ⟨x, hx⟩).property
        simp [hx, hne]
    right_inv := fun y ↦ by
      by_cases hy : y = b
      · simp [hy]
      · have hne : (e.symm ⟨y, hy⟩).val ≠ a := (e.symm ⟨y, hy⟩).property
        simp [hy, hne]
  }, by simp, fun i ↦ ?_⟩
  by_cases hi : i = a
  · subst hi; simpa using hab
  · simpa [hi, e] using hf_mem ⟨i, hi⟩

private lemma exists_perm_ne_zero_of_isDoublyStochastic {V : Type*} [Fintype V]
    {P : Matrix V V ℝ} (hP : P.IsDoublyStochastic) {a b : V} (hab : P a b ≠ 0) :
    ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, P i (π i) ≠ 0 := by
  classical
  have hPab_pos : 0 < P a b := lt_of_le_of_ne (hP.nonneg a b) (Ne.symm hab)
  let t : {x : V // x ≠ a} → Finset {y : V // y ≠ b} :=
    fun x ↦ Finset.univ.filter fun y ↦ 0 < P x.val y.val
  have hhall : ∀ s : Finset {x : V // x ≠ a}, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let T : Finset V := (s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_card : S.card = s.card := Finset.card_map _
    have hT_card : T.card = (s.biUnion t).card := Finset.card_map _
    have ha_not_S : a ∉ S := by
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro x _ hx
      exact x.property hx
    have hb_not_T : b ∉ T := by
      simp only [T, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
      intro y _ hy
      exact y.property hy
    have hrow_le : ∑ i ∈ S, P i b ≤ 1 - P a b := by
      have hsub : S ⊆ Finset.univ.erase a := by
        intro i hi
        exact Finset.mem_erase.mpr ⟨fun hia ↦ ha_not_S (hia ▸ hi), Finset.mem_univ i⟩
      have hsum_le : ∑ i ∈ S, P i b ≤ ∑ i ∈ Finset.univ.erase a, P i b :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hP.nonneg i b
      have herase : ∑ i ∈ Finset.univ.erase a, P i b + P a b = ∑ i, P i b :=
        Finset.sum_erase_add _ (fun i ↦ P i b) (Finset.mem_univ a)
      linarith [hP.colSum_eq_one b]
    have hcol_le : ∑ i ∈ S, ∑ j ∈ T, P i j ≤ (T.card : ℝ) := by
      calc ∑ i ∈ S, ∑ j ∈ T, P i j
          = ∑ j ∈ T, ∑ i ∈ S, P i j := Finset.sum_comm
        _ ≤ ∑ j ∈ T, ∑ i, P i j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact Finset.sum_le_univ_sum_of_nonneg (fun i ↦ hP.nonneg i j)
        _ = (T.card : ℝ) := by simp [hP.colSum_eq_one]
    have hS_eq : (S.card : ℝ) = ∑ i ∈ S, P i b + ∑ i ∈ S, ∑ j ∈ T, P i j := by
      have hsplit : ∀ i ∈ S, ∑ j, P i j = P i b + ∑ j ∈ T, P i j := by
        intro i hi
        have hsub : insert b T ⊆ Finset.univ := Finset.subset_univ _
        have hzero : ∀ j ∈ Finset.univ, j ∉ insert b T → P i j = 0 := by
          intro j _ hj
          by_contra hnz
          have hj_pos : 0 < P i j := lt_of_le_of_ne (hP.nonneg i j) (Ne.symm hnz)
          have hjb : j ≠ b := fun h ↦ hj (h ▸ Finset.mem_insert_self b T)
          have hjT : j ∈ T := by
            simp only [T, Finset.mem_map, Function.Embedding.coeFn_mk]
            obtain ⟨x, hx, hxi⟩ := Finset.mem_map.mp hi
            have hxi' : x.val = i := hxi
            refine ⟨⟨j, hjb⟩, Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, rfl⟩
            simp only [t, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hxi']
            exact hj_pos
          exact hj (Finset.mem_insert_of_mem hjT)
        rw [← Finset.sum_subset hsub hzero, Finset.sum_insert hb_not_T]
      calc (S.card : ℝ) = ∑ i ∈ S, (1 : ℝ) := by simp
        _ = ∑ i ∈ S, ∑ j, P i j := by
            refine Finset.sum_congr rfl fun i _ ↦ (hP.rowSum_eq_one i).symm
        _ = ∑ i ∈ S, (P i b + ∑ j ∈ T, P i j) := Finset.sum_congr rfl hsplit
        _ = ∑ i ∈ S, P i b + ∑ i ∈ S, ∑ j ∈ T, P i j := Finset.sum_add_distrib
    have hlt : (S.card : ℝ) < (T.card : ℝ) + 1 := by linarith
    have hnat : S.card < T.card + 1 := by exact_mod_cast hlt
    rw [← hS_card, ← hT_card]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact exists_perm_of_exists_injective (fun i j ↦ P i j ≠ 0) hPab_pos.ne'
    ⟨f, hf_inj, fun x ↦ ((Finset.mem_filter.mp (hf_mem x)).2).ne'⟩

private noncomputable def scalingEnergy {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (u : EuclideanSpace ℝ V) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, M i j * Real.exp (u i + u j)

private lemma continuous_scalingEnergy {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Continuous (scalingEnergy M) := by
  unfold scalingEnergy
  fun_prop

private lemma scalingEnergy_add_eq {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (w v : EuclideanSpace ℝ V) (hv : ∀ i j, M i j ≠ 0 → v i + v j = 0) :
    scalingEnergy M (w + v) = scalingEnergy M w := by
  unfold scalingEnergy
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : M i j = 0
  · simp [hij]
  · have hadd : (w + v) i + (w + v) j = w i + w j := by
      have h1 : (w + v) i = w i + v i := rfl
      have h2 : (w + v) j = w j + v j := rfl
      linarith [hv i j hij]
    rw [hadd]

private noncomputable def zeroSumSubmodule (V : Type*) [Fintype V] :
    Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {u | ∑ i, u i = 0}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    linarith
  smul_mem' := fun c {x} hx ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hx ⊢
    simp [hx]

private noncomputable def kernelSumSubmodule {V : Type*} [Fintype V] (M : Matrix V V ℝ) :
    Submodule ℝ (EuclideanSpace ℝ V) where
  carrier := {v | v ∈ zeroSumSubmodule V ∧ ∀ i j, M i j ≠ 0 → v i + v j = 0}
  zero_mem' := ⟨(zeroSumSubmodule V).zero_mem, fun _ _ _ ↦ by simp⟩
  add_mem' := fun {x y} hx hy ↦ ⟨(zeroSumSubmodule V).add_mem hx.1 hy.1, fun i j hij ↦ by
    have h1 : (x + y) i = x i + y i := rfl
    have h2 : (x + y) j = x j + y j := rfl
    linarith [hx.2 i j hij, hy.2 i j hij]⟩
  smul_mem' := fun c {x} hx ↦ ⟨(zeroSumSubmodule V).smul_mem c hx.1, fun i j hij ↦ by
    have h1 : (c • x) i = c * x i := rfl
    have h2 : (c • x) j = c * x j := rfl
    rw [h1, h2, ← mul_add, hx.2 i j hij, mul_zero]⟩

private lemma exists_coercive_bound_on_orth {V : Type*} [Fintype V] {M : Matrix V V ℝ}
    (hNonneg : ∀ i j, 0 ≤ M i j) (hNe : M ≠ 0)
    (hPerm : ∀ a b : V, M a b ≠ 0 → ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, M i (π i) ≠ 0)
    (hW : (kernelSumSubmodule M)ᗮ ⊓ zeroSumSubmodule V ≠ ⊥) :
    ∃ (cmin δ : ℝ), 0 < cmin ∧ 0 < δ ∧
      ∀ w ∈ (kernelSumSubmodule M)ᗮ ⊓ zeroSumSubmodule V, w ≠ 0 →
        (1 / 2 : ℝ) * cmin * Real.exp (δ * ‖w‖) ≤ scalingEnergy M w := by
  let K := kernelSumSubmodule M
  let S := zeroSumSubmodule V
  let W := Kᗮ ⊓ S
  obtain ⟨w₀, hw₀W, hw₀_ne⟩ : ∃ w₀ ∈ W, w₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hW ((Submodule.eq_bot_iff W).mpr h)
  let supp : Finset (V × V) := Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0
  have hsupp : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hNe
    ext i j
    by_contra hij
    have hmem : (i, j) ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    rw [hempty] at hmem
    simp at hmem
  let g : EuclideanSpace ℝ V → ℝ := fun w ↦ supp.sup' hsupp fun p ↦ w p.1 + w p.2
  have hg_cont : Continuous g := by
    have hcont : Continuous (supp.sup' hsupp fun (p : V × V) (w : EuclideanSpace ℝ V) ↦
        w p.1 + w p.2) :=
      Continuous.finset_sup' hsupp fun p _ ↦ by fun_prop
    convert hcont using 1
    ext w
    simp [g]
  let Sph : Set (EuclideanSpace ℝ V) := (W : Set (EuclideanSpace ℝ V)) ∩ Metric.sphere 0 1
  have hSph_ne : Sph.Nonempty := by
    have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    refine ⟨‖w₀‖⁻¹ • w₀, W.smul_mem _ hw₀W, ?_⟩
    simp [norm_smul, hnorm_pos.ne']
  have hSph_comp : IsCompact Sph :=
    (isCompact_sphere (0 : EuclideanSpace ℝ V) 1).inter_left
      (Submodule.isClosed_of_finiteDimensional W)
  obtain ⟨u_sph, hu_sph, hmin_sph⟩ := hSph_comp.exists_isMinOn hSph_ne hg_cont.continuousOn
  have hg_pos : ∀ w ∈ Sph, 0 < g w := by
    intro w ⟨hwW, hw_sph⟩
    have hw_norm1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    by_contra hle
    push Not at hle
    have hle_entry : ∀ i j, M i j ≠ 0 → w i + w j ≤ 0 := by
      intro i j hij
      have hmem : (i, j) ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (Finset.le_sup' (fun p : V × V ↦ w p.1 + w p.2) hmem).trans hle
    have heq_zero : ∀ a b, M a b ≠ 0 → w a + w b = 0 := by
      intro a b hab
      obtain ⟨π, hπab, hπnz⟩ := hPerm a b hab
      have hsum_le : ∀ i, w i + w (π i) ≤ 0 := fun i ↦ hle_entry i (π i) (hπnz i)
      have hsum_eq : ∑ i, (w i + w (π i)) = 0 := by
        have hwS : ∑ i, w i = 0 := hwW.2
        have hπ_sum : ∑ i, w (π i) = ∑ i, w i := Equiv.sum_comp π w
        rw [Finset.sum_add_distrib, hπ_sum, hwS, add_zero]
      have h_all_zero : ∀ i ∈ Finset.univ, -(w i + w (π i)) = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ neg_nonneg.mpr (hsum_le i)).mp ?_
        rw [Finset.sum_neg_distrib, hsum_eq, neg_zero]
      have ha0 := h_all_zero a (Finset.mem_univ a)
      rw [hπab] at ha0
      linarith
    have hwK : w ∈ K := ⟨hwW.2, heq_zero⟩
    have hw_inner : @inner ℝ (EuclideanSpace ℝ V) _ w w = 0 := hwW.1 w hwK
    have hw_eq0 : w = 0 := inner_self_eq_zero.mp hw_inner
    rw [hw_eq0, norm_zero] at hw_norm1
    norm_num at hw_norm1
  let δ : ℝ := g u_sph
  have hδ_pos : 0 < δ := hg_pos u_sph hu_sph
  let cmin : ℝ := supp.inf' hsupp fun p ↦ M p.1 p.2
  have hcmin_pos : 0 < cmin := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    exact lt_of_le_of_ne (hNonneg p.1 p.2) (Ne.symm (Finset.mem_filter.mp hp).2)
  refine ⟨cmin, δ, hcmin_pos, hδ_pos, fun w hwW hw_ne ↦ ?_⟩
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ V := ‖w‖⁻¹ • w
  have hu_sph : u ∈ Sph :=
    ⟨W.smul_mem _ hwW, by simp [u, norm_smul, hnorm_pos.ne']⟩
  have hgu : δ ≤ g u := hmin_sph hu_sph
  obtain ⟨p, hp_supp, hp_eq⟩ := Finset.exists_mem_eq_sup' hsupp fun p : V × V ↦ u p.1 + u p.2
  have hpu_ge : δ ≤ u p.1 + u p.2 := by simpa [g, hp_eq] using hgu
  have hpw_ge : δ * ‖w‖ ≤ w p.1 + w p.2 := by
    have hu1 : u p.1 = ‖w‖⁻¹ * w p.1 := rfl
    have hu2 : u p.2 = ‖w‖⁻¹ * w p.2 := rfl
    rw [hu1, hu2] at hpu_ge
    calc δ * ‖w‖ ≤ (‖w‖⁻¹ * w p.1 + ‖w‖⁻¹ * w p.2) * ‖w‖ :=
          mul_le_mul_of_nonneg_right hpu_ge hnorm_pos.le
      _ = w p.1 + w p.2 := by field_simp [hnorm_pos.ne']
  have hterm_le : cmin * Real.exp (δ * ‖w‖) ≤ M p.1 p.2 * Real.exp (w p.1 + w p.2) :=
    mul_le_mul (Finset.inf'_le _ hp_supp) (Real.exp_le_exp.mpr hpw_ge)
      (Real.exp_pos _).le (hNonneg p.1 p.2)
  have hsum_ge : M p.1 p.2 * Real.exp (w p.1 + w p.2) ≤
      ∑ i, ∑ j, M i j * Real.exp (w i + w j) := by
    have hinner : M p.1 p.2 * Real.exp (w p.1 + w p.2) ≤
        ∑ j, M p.1 j * Real.exp (w p.1 + w j) :=
      Finset.single_le_sum (f := fun j ↦ M p.1 j * Real.exp (w p.1 + w j))
        (fun j _ ↦ mul_nonneg (hNonneg p.1 j) (Real.exp_pos _).le) (Finset.mem_univ p.2)
    have houter : ∑ j, M p.1 j * Real.exp (w p.1 + w j) ≤
        ∑ i, ∑ j, M i j * Real.exp (w i + w j) :=
      Finset.single_le_sum (f := fun i ↦ ∑ j, M i j * Real.exp (w i + w j))
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hNonneg i j) (Real.exp_pos _).le)
        (Finset.mem_univ p.1)
    exact hinner.trans houter
  unfold scalingEnergy
  linarith

private lemma exists_min_scalingEnergy_on_zeroSum {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hNonneg : ∀ i j, 0 ≤ M i j) (hNe : M ≠ 0)
    (hPerm : ∀ a b : V, M a b ≠ 0 → ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, M i (π i) ≠ 0) :
    ∃ u : EuclideanSpace ℝ V, (∑ i, u i = 0) ∧
      ∀ v : EuclideanSpace ℝ V, (∑ i, v i = 0) → scalingEnergy M u ≤ scalingEnergy M v := by
  let S := zeroSumSubmodule V
  let K := kernelSumSubmodule M
  let W := Kᗮ ⊓ S
  have hK_le_S : K ≤ S := fun _ hv ↦ hv.1
  have hproj_decomp : ∀ u ∈ S, ∃ w ∈ W, ∃ v ∈ K, u = w + v ∧
      scalingEnergy M u = scalingEnergy M w := by
    intro u hu
    let v : EuclideanSpace ℝ V := K.starProjection u
    have hvK : v ∈ K := Submodule.starProjection_apply_mem K u
    have hwK : u - v ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have hwS : u - v ∈ S := S.sub_mem hu (hK_le_S hvK)
    refine ⟨u - v, ⟨hwK, hwS⟩, v, hvK, (sub_add_cancel u v).symm, ?_⟩
    conv_lhs => rw [← sub_add_cancel u v]
    exact scalingEnergy_add_eq M (u - v) v hvK.2
  by_cases hW : W = ⊥
  · refine ⟨0, by simp, fun u hu ↦ ?_⟩
    obtain ⟨w, hwW, -, -, -, heq⟩ := hproj_decomp u hu
    have hw0 : w = 0 := by rwa [hW, Submodule.mem_bot] at hwW
    rw [heq, hw0]
  · obtain ⟨cmin, δ, hcmin_pos, hδ_pos, hcoercive⟩ :=
      exists_coercive_bound_on_orth hNonneg hNe hPerm hW
    have htend : Filter.Tendsto (fun r : ℝ ↦ (1 / 2 : ℝ) * cmin * Real.exp (δ * r))
        Filter.atTop Filter.atTop := by
      have hexp : Filter.Tendsto (fun r : ℝ ↦ Real.exp (δ * r)) Filter.atTop Filter.atTop :=
        Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hδ_pos Filter.tendsto_id)
      exact Filter.Tendsto.const_mul_atTop (by positivity) hexp
    obtain ⟨R, hR_pos, hR_gt⟩ :
        ∃ R : ℝ, 0 < R ∧ ∀ r ≥ R, scalingEnergy M 0 < (1 / 2 : ℝ) * cmin * Real.exp (δ * r) := by
      have hmem := (Filter.tendsto_atTop.mp htend) (scalingEnergy M 0 + 1)
      rw [Filter.eventually_atTop] at hmem
      obtain ⟨R₀, hR₀⟩ := hmem
      refine ⟨max R₀ 1, by positivity, fun r hr ↦ ?_⟩
      linarith [hR₀ r ((le_max_left R₀ 1).trans hr)]
    let B : Set (EuclideanSpace ℝ V) := (W : Set (EuclideanSpace ℝ V)) ∩ Metric.closedBall 0 R
    have hB_ne : B.Nonempty := ⟨0, W.zero_mem, Metric.mem_closedBall_self hR_pos.le⟩
    have hB_comp : IsCompact B :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ V) R).inter_left
        (Submodule.isClosed_of_finiteDimensional W)
    obtain ⟨u_min, hu_B, hu_min⟩ :=
      hB_comp.exists_isMinOn hB_ne (continuous_scalingEnergy M).continuousOn
    refine ⟨u_min, hu_B.1.2, fun u huS ↦ ?_⟩
    obtain ⟨w, hwW, -, -, -, heq⟩ := hproj_decomp u huS
    rw [heq]
    by_cases hball : ‖w‖ ≤ R
    · exact hu_min ⟨hwW, by simpa [Metric.mem_closedBall, dist_zero_right] using hball⟩
    · have hw_gt : R < ‖w‖ := lt_of_not_ge hball
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, norm_zero] at hw_gt
        linarith
      have h0_le : scalingEnergy M u_min ≤ scalingEnergy M 0 :=
        hu_min ⟨W.zero_mem, Metric.mem_closedBall_self hR_pos.le⟩
      exact h0_le.trans ((hR_gt ‖w‖ hw_gt.le).le.trans (hcoercive w hwW hw_ne))

private lemma hasDerivAt_scalingEnergy_line {V : Type*} [Fintype V] (M : Matrix V V ℝ)
    (u h : EuclideanSpace ℝ V) :
    HasDerivAt (fun t : ℝ ↦ scalingEnergy M (u + t • h))
      ((1 / 2 : ℝ) * ∑ i, ∑ j, M i j * (Real.exp (u i + u j) * (h i + h j))) 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : V, ∑ j : V, M i j * Real.exp ((u + t • h) i + (u + t • h) j))
      (∑ i : V, ∑ j : V, M i j * (Real.exp (u i + u j) * (h i + h j))) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ (u + t • h) i + (u + t • h) j) (h i + h j) 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ u i + t * h i) (h i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (u i)
      have hb : HasDerivAt (fun t : ℝ ↦ u j + t * h j) (h j) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h j)).const_add (u j)
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using ha.fun_add hb
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp ((u + t • h) i + (u + t • h) j))
        (Real.exp (u i + u j) * (h i + h j)) 0 := by
      simpa using hexp_arg.exp
    exact hexp.const_mul (M i j)
  simpa [scalingEnergy] using hsum.const_mul (1 / 2 : ℝ)

private lemma exists_pos_diagonal_of_min_scalingEnergy {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {M : Matrix V V ℝ} (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (hNe : M ≠ 0) (u : EuclideanSpace ℝ V) (huS : ∑ i, u i = 0)
    (hmin : ∀ v : EuclideanSpace ℝ V, (∑ i, v i = 0) → scalingEnergy M u ≤ scalingEnergy M v) :
    ∃ d : V → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic := by
  let r : V → ℝ := fun i ↦ ∑ j, M i j * Real.exp (u i + u j)
  have hderiv_zero : ∀ h : EuclideanSpace ℝ V, (∑ i, h i = 0) → ∑ i, r i * h i = 0 := by
    intro h hhS
    have hlocal : IsLocalMin (fun t : ℝ ↦ scalingEnergy M (u + t • h)) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      simpa using hmin (u + t • h) (by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, huS, hhS])
    have hzd := hlocal.hasDerivAt_eq_zero (hasDerivAt_scalingEnergy_line M u h)
    have hsum0 : ∑ i, ∑ j, M i j * (Real.exp (u i + u j) * (h i + h j)) = 0 := by linarith
    have hsplit : ∑ i, ∑ j, M i j * (Real.exp (u i + u j) * (h i + h j)) =
        (∑ i, r i * h i) + (∑ i, r i * h i) := by
      have h1 : ∀ i j, M i j * (Real.exp (u i + u j) * (h i + h j)) =
          (M i j * Real.exp (u i + u j)) * h i + (M i j * Real.exp (u i + u j)) * h j := by
        intro i j; ring
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [r, Finset.sum_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [r, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hji : M i j = M j i := by simpa [Matrix.IsSymm] using congrFun (congrFun hSymm.eq j) i
        rw [hji, add_comm (u j) (u i)]
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hr_const : ∀ i, r i = r i₀ := by
    intro i
    let h : EuclideanSpace ℝ V := WithLp.toLp 2 fun k ↦
      (if k = i then (1 : ℝ) else 0) - (if k = i₀ then 1 else 0)
    have hhS : ∑ k, h k = 0 := by
      simp [h, Finset.sum_sub_distrib]
    have hdot := hderiv_zero h hhS
    have hdot_eval : ∑ k, r k * h k = r i - r i₀ := by
      simp [h, mul_sub, Finset.sum_sub_distrib]
    linarith
  let c : ℝ := r i₀
  have hc_pos : 0 < c := by
    obtain ⟨a, b, hab⟩ : ∃ a b : V, M a b ≠ 0 := by
      by_contra h
      push Not at h
      exact hNe (Matrix.ext h)
    have hMab_pos : 0 < M a b := lt_of_le_of_ne (hNonneg a b) (Ne.symm hab)
    have hterm_pos : 0 < M a b * Real.exp (u a + u b) := mul_pos hMab_pos (Real.exp_pos _)
    have hle : M a b * Real.exp (u a + u b) ≤ r a :=
      Finset.single_le_sum (f := fun j ↦ M a j * Real.exp (u a + u j))
        (fun j _ ↦ mul_nonneg (hNonneg a j) (Real.exp_pos _).le) (Finset.mem_univ b)
    rw [hr_const a] at hle
    exact hterm_pos.trans_le hle
  let d : V → ℝ := fun i ↦ Real.exp (u i) / Real.sqrt c
  refine ⟨d, fun i ↦ div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hc_pos), ?_⟩
  rw [IsDoublyStochastic.diagonal_mul_self_iff hSymm d]
  refine ⟨fun i j ↦ mul_nonneg (mul_nonneg (div_pos (Real.exp_pos _)
      (Real.sqrt_pos.mpr hc_pos)).le (hNonneg i j))
      (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hc_pos)).le, fun i ↦ ?_⟩
  calc ∑ j, d i * M i j * d j
      = ∑ j, (M i j * Real.exp (u i + u j)) / c := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [d]
        rw [Real.exp_add]
        field_simp [hc_pos.ne', (Real.sqrt_pos.mpr hc_pos).ne']
        rw [Real.sq_sqrt hc_pos.le, mul_comm]
    _ = r i / c := by rw [← Finset.sum_div]
    _ = 1 := by rw [hr_const i, div_self hc_pos.ne']

/-- **Csima–Datta symmetric `DAD` scaling theorem.** Let `M` be a symmetric nonnegative real
matrix on a finite index type `V`, satisfying `M ≠ 0` when `V` is nonempty. Then there exists a
strictly positive vector `d : V → ℝ` such that `diagonal d * M * diagonal d` is doubly stochastic
if and only if every nonzero entry of `M` lies on a permutation diagonal of nonzero entries. -/
theorem exists_pos_diagonal_mul_self_isDoublyStochastic_iff {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (hNe : Nonempty V → M ≠ 0) :
    (∃ d : V → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic) ↔
      ∀ a b : V, M a b ≠ 0 → ∃ π : Equiv.Perm V, π a = b ∧ ∀ i, M i (π i) ≠ 0 := by
  constructor
  · rintro ⟨d, hd, hP⟩ a b hab
    have hPab : (diagonal d * M * diagonal d) a b ≠ 0 := by
      rw [diagonal_mul_mul_diagonal_apply]
      exact mul_ne_zero (mul_ne_zero (hd a).ne' hab) (hd b).ne'
    obtain ⟨π, hπab, hπnz⟩ := exists_perm_ne_zero_of_isDoublyStochastic hP hPab
    refine ⟨π, hπab, fun i ↦ ?_⟩
    have hi := hπnz i
    rw [diagonal_mul_mul_diagonal_apply] at hi
    intro hzero
    simp [hzero] at hi
  · intro hPerm
    by_cases hV : Nonempty V
    · have hM_ne : M ≠ 0 := hNe hV
      obtain ⟨u, huS, hu_min⟩ := exists_min_scalingEnergy_on_zeroSum hNonneg hM_ne hPerm
      exact exists_pos_diagonal_of_min_scalingEnergy hSymm hNonneg hM_ne u huS hu_min
    · have : IsEmpty V := not_nonempty_iff.mp hV
      refine ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i, ?_⟩
      simp [isDoublyStochastic_iff]

end CsimaDatta

/-! ### 3. Hall-Type Block-Zero Scaling Corollary -/

section HallCorollary

/-- **Hall-condition symmetric scaling theorem.** Let `M` be a symmetric nonnegative real matrix
on a finite index type `V` such that every pair of nonempty zero-submatrix blocks `S, T ⊆ V`
satisfies `S.card + T.card < Fintype.card V`. Then there exists `d : V → ℝ` with `∀ i, 0 < d i`
such that `diagonal d * M * diagonal d` is doubly stochastic. -/
theorem exists_pos_diagonal_mul_self_isDoublyStochastic_of_card_add_lt {V : Type*} [Fintype V]
    [DecidableEq V] {M : Matrix V V ℝ} (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (hHall : ∀ S T : Finset V, S.Nonempty → T.Nonempty →
      (∀ s ∈ S, ∀ t ∈ T, M s t = 0) → S.card + T.card < Fintype.card V) :
    ∃ d : V → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic := by
  have hNe : Nonempty V → M ≠ 0 := by
    rintro ⟨v⟩ hM0
    have hlt := hHall {v} Finset.univ ⟨v, Finset.mem_singleton_self v⟩ ⟨v, Finset.mem_univ v⟩
      fun s _ t _ ↦ by simp [hM0]
    simp at hlt
  rw [exists_pos_diagonal_mul_self_isDoublyStochastic_iff hSymm hNonneg hNe]
  intro a b hab
  let t : {x : V // x ≠ a} → Finset {y : V // y ≠ b} :=
    fun x ↦ Finset.univ.filter fun y ↦ M x.val y.val ≠ 0
  have hhall_cond : ∀ s : Finset {x : V // x ≠ a}, s.card ≤ (s.biUnion t).card := by
    intro s
    by_contra hlt
    push Not at hlt
    let S : Finset V := s.map ⟨Subtype.val, Subtype.val_injective⟩
    let NS : Finset V := (s.biUnion t).map ⟨Subtype.val, Subtype.val_injective⟩
    let T : Finset V := (Finset.univ.erase b) \ NS
    have hs_pos : 0 < s.card := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hS_card : S.card = s.card := Finset.card_map _
    have hNS_card : NS.card = (s.biUnion t).card := Finset.card_map _
    have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card ▸ hs_pos)
    have hS_sub : S ⊆ Finset.univ.erase a := by
      intro i hi
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ x.val⟩
    have hNS_sub : NS ⊆ Finset.univ.erase b := by
      intro j hj
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hj
      exact Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ y.val⟩
    have hS_le : S.card ≤ Fintype.card V - 1 := by
      calc S.card ≤ (Finset.univ.erase a).card := Finset.card_le_card hS_sub
        _ = Fintype.card V - 1 := by simp [Finset.card_erase_of_mem]
    have hNS_lt : NS.card < (Finset.univ.erase b).card := by
      have hV_erase : (Finset.univ.erase b).card = Fintype.card V - 1 := by
        simp [Finset.card_erase_of_mem]
      rw [hV_erase, hNS_card]
      exact hlt.trans_le (hS_card ▸ hS_le)
    have hT_card : T.card = (Finset.univ.erase b).card - NS.card := by
      rw [Finset.card_sdiff_of_subset hNS_sub]
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hzero : ∀ s' ∈ S, ∀ t' ∈ T, M s' t' = 0 := by
      intro s' hs' t' ht'
      by_contra hnz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hs'
      change M x.val t' ≠ 0 at hnz
      have ht'_mem := Finset.mem_sdiff.mp ht'
      have ht'_ne : t' ≠ b := (Finset.mem_erase.mp ht'_mem.1).1
      apply ht'_mem.2
      refine Finset.mem_map.mpr ⟨⟨t', ht'_ne⟩, Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩, rfl⟩
      simp [t, hnz]
    have hcontra := hHall S T hS_ne hT_ne hzero
    have hcard_eq : (Finset.univ.erase b).card = Fintype.card V - 1 := by
      simp [Finset.card_erase_of_mem]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall_cond
  exact exists_perm_of_exists_injective (fun i j ↦ M i j ≠ 0) hab
    ⟨f, hf_inj, fun x ↦ (Finset.mem_filter.mp (hf_mem x)).2⟩

end HallCorollary

/-! ### 4. Positive and Sharpness Witnesses (`Fin 2`) -/

section Witnesses

/-- Positive `Fin 2` witness: the off-diagonal symmetric matrix with entries `2` off the diagonal
and `0` on the diagonal admits a strictly positive symmetric doubly stochastic scaling. -/
theorem exists_pos_diagonal_mul_self_isDoublyStochastic_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 2
    M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0 ∧
      ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic := by
  intro M
  have hSymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine ⟨hSymm, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M], fun h0 ↦ ?_,
    fun _ ↦ 1 / Real.sqrt 2, fun _ ↦ by positivity, ?_⟩
  · have h01 := congrFun (congrFun h0 0) 1
    simp [M] at h01
  · rw [IsDoublyStochastic.diagonal_mul_self_iff hSymm]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [M]
    · fin_cases i
      · simp only [M, of_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, zero_add, one_div]
        calc (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹
            = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = 1 := by rw [Real.mul_self_sqrt (by norm_num), div_self (by norm_num)]
      · simp only [M, of_apply, Fin.sum_univ_two, Fin.isValue, Fin.mk_one,
          ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, one_div]
        calc (Real.sqrt 2)⁻¹ * 2 * (Real.sqrt 2)⁻¹
            = 2 / (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = 1 := by rw [Real.mul_self_sqrt (by norm_num), div_self (by norm_num)]

/-- Sharpness witness for `Nonempty V → M ≠ 0`: the `Fin 2` zero matrix is symmetric,
nonnegative, and satisfies the permutation-diagonal condition vacuously, yet admits no doubly
stochastic scaling. -/
theorem not_exists_isDoublyStochastic_zero_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧
      (∀ a b : Fin 2, M a b ≠ 0 → ∃ π : Equiv.Perm (Fin 2), π a = b ∧ ∀ i, M i (π i) ≠ 0) ∧
      ¬ ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic := by
  intro M
  refine ⟨isSymm_zero, fun _ _ ↦ le_refl 0, fun a b hab ↦ by simp [M] at hab, ?_⟩
  rintro ⟨d, -, hP⟩
  have hrow := hP.rowSum_eq_one 0
  simp [M] at hrow

/-- Negative `Fin 2` witness: the rank-one matrix with a single `1` at `(0, 0)` and zeros
elsewhere is symmetric, nonnegative, and nonzero, yet fails both the permutation-diagonal
condition and doubly stochastic scaling. -/
theorem not_exists_pos_diagonal_mul_self_isDoublyStochastic_finTwo_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧ M ≠ 0 ∧
      ¬ (∀ a b : Fin 2, M a b ≠ 0 → ∃ π : Equiv.Perm (Fin 2), π a = b ∧ ∀ i, M i (π i) ≠ 0) ∧
      ¬ ∃ d : Fin 2 → ℝ, (∀ i, 0 < d i) ∧ (diagonal d * M * diagonal d).IsDoublyStochastic := by
  intro M
  have hSymm : M.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M]
  refine ⟨hSymm, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [M], fun h0 ↦ ?_,
    fun hPerm ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h0 0) 0
    simp [M] at h00
  · obtain ⟨π, hπ0, hπnz⟩ := hPerm 0 0 (by simp [M])
    have hπ1 : π 1 = 1 := by
      have hne : π 1 ≠ 0 := by simpa [hπ0] using π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      omega
    have h1 := hπnz 1
    simp [M, hπ1] at h1
  · rintro ⟨d, -, hP⟩
    have hrow := hP.rowSum_eq_one 1
    simp [M] at hrow

end Witnesses

end Matrix
