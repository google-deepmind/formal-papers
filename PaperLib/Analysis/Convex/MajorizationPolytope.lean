/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.LocallyConvex.Separation
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import PaperLib.Analysis.Convex.ArrangementOrder
import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology

/-!
# Majorization Polytopes, Support-Function Duality, and Fundamental Chamber Reduction

Polytope geometry and dual linear-functional characterizations of majorization on `Fin n → ℝ`
and closed convex sets in locally convex spaces:

1. **Fundamental dual basis and Abel summation**: `Convex.fundamentalDualVec`,
   `Convex.antitone_decomposition_fundamentalDualVec`, `Convex.sum_mul_eq_abel_summation`,
   `Convex.majorizedBy_iff_forall_antitone_sum_mul_le`.
2. **Support functions of closed convex sets and polytopes**:
   `Convex.mem_iff_forall_dual_exists_le`, `Convex.mem_iff_forall_dual_le_sup`,
   `Convex.mem_convexHull_finset_iff_forall_exists_le`, `Convex.convexHull_subset_iff_support`.
3. **Multi-generator permutation-invariant polytopes (`Convex.permOrbitHull`)**:
   multi-generator Rado theorems (`mem_permOrbitHull_iff_exists_mem_convexHull_decSort_majorizedBy`,
   `mem_permOrbitHull_iff_exists_mem_convexHull_majorizedBy`), fundamental chamber reductions
   (`mem_permOrbitHull_iff_antitone_support_decSort`, `mem_permOrbitHull_iff_antitone_support`,
   `permOrbitHull_subset_iff_antitone_support`), and singleton Rado.
4. **Low-dimensional witnesses**: `Fin 3` separations and `Fin 2` antitone-generator sharpness.

## References

* Julia Liebert, Federico Castillo, Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling,
  *Solving one-body ensemble N-representability problems with spin*, arXiv:2412.01805 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Function Set

namespace Convex

/-! ### 1. Fundamental Dual Basis and Abel Summation by Parts -/

section DualBasisAndAbel

/-- The `i`-th fundamental dual vector `f_i = ∑ j ≤ i, e_j` in `Fin d → ℝ`. -/
def fundamentalDualVec (d : ℕ) (i : Fin d) : Fin d → ℝ := fun j ↦ if j ≤ i then 1 else 0

/-- Definitional expansion of `Convex.fundamentalDualVec`. -/
theorem fundamentalDualVec_def (d : ℕ) (i : Fin d) :
    fundamentalDualVec d i = fun j ↦ if j ≤ i then 1 else 0 := by delta fundamentalDualVec; rfl

/-- Coordinate evaluation of `Convex.fundamentalDualVec`. -/
@[simp, grind =]
theorem fundamentalDualVec_apply (d : ℕ) (i j : Fin d) :
    fundamentalDualVec d i j = if j ≤ i then 1 else 0 := by rw [fundamentalDualVec_def]

/-- Each fundamental dual vector `Convex.fundamentalDualVec d i` is antitone. -/
theorem fundamentalDualVec_antitone (d : ℕ) (i : Fin d) : Antitone (fundamentalDualVec d i) := by
  intro j₁ j₂ hj; simp only [fundamentalDualVec_apply]
  split_ifs with h₂ h₁ <;> first | exact le_rfl | exact absurd (hj.trans h₂) h₁ | exact zero_le_one

/-- Pairing `Convex.fundamentalDualVec d i` with `x` extracts `∑ j ∈ Iic i, x j`. -/
theorem sum_fundamentalDualVec_mul {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    ∑ j, fundamentalDualVec d i j * x j = ∑ j ∈ Finset.Iic i, x j := by
  simp only [fundamentalDualVec_apply, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact Finset.sum_congr (by ext j; simp [Finset.mem_filter, Finset.mem_Iic]) fun _ _ ↦ rfl

/-- Pairing `Convex.fundamentalDualVec d i` with `x` equals `TauCeti.prefixSum (i.1 + 1) x`. -/
theorem sum_fundamentalDualVec_mul_eq_prefixSum {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    ∑ j, fundamentalDualVec d i j * x j = TauCeti.prefixSum (i.val + 1) x := by
  rw [sum_fundamentalDualVec_mul, TauCeti.prefixSum_def]
  refine Finset.sum_congr (by
    ext j; simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    omega) fun _ _ ↦ rfl

/-- Every vector `η : Fin (d + 1) → ℝ` expands in the fundamental dual basis. -/
theorem eq_sum_smul_fundamentalDualVec :
    ∀ {d : ℕ} (η : Fin (d + 1) → ℝ),
      η = (∑ j : Fin d, (η j.castSucc - η j.succ) •
        fundamentalDualVec (d + 1) j.castSucc) + η (Fin.last d) • fun _ ↦ 1
  | 0, η => by ext k; fin_cases k; simp
  | d + 1, η => by
    have ih := eq_sum_smul_fundamentalDualVec (d := d) (η ∘ Fin.succ)
    have hlast : (Fin.last d).succ = Fin.last (d + 1) := rfl
    ext k; rw [Pi.add_apply, Finset.sum_apply, Fin.sum_univ_succ]
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    cases k using Fin.cases with
    | zero =>
      have hih0 := congr_fun ih 0
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        Function.comp_apply, Fin.succ_zero_eq_one, fundamentalDualVec_apply, Fin.zero_le,
        ↓reduceIte, Fin.castSucc_zero, Fin.succ_castSucc] at hih0 ⊢
      rw [hlast] at hih0; linarith
    | succ i =>
      have hihi := congr_fun ih i
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one,
        Function.comp_apply, fundamentalDualVec_apply, Fin.castSucc_zero,
        Fin.not_le.mpr (Fin.succ_pos i), ↓reduceIte, mul_zero, zero_add] at hihi ⊢
      have hcongr : ∑ x : Fin d, (η x.succ.castSucc - η x.succ.succ) *
          (if i.succ ≤ x.succ.castSucc then (1 : ℝ) else 0) =
          ∑ x : Fin d, (η x.castSucc.succ - η x.succ.succ) *
            (if i ≤ x.castSucc then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ by simp only [← Fin.succ_castSucc, Fin.succ_le_succ_iff]
      rw [hlast] at hihi; rw [hcongr]; exact hihi

/-- Every antitone `η : Fin (d + 1) → ℝ` is a nonnegative combination of fundamental dual vectors
plus a constant multiple of the all-ones vector. -/
theorem antitone_decomposition_fundamentalDualVec {d : ℕ} {η : Fin (d + 1) → ℝ}
    (hη : Antitone η) :
    ∃ c : Fin d → ℝ, (∀ j, 0 ≤ c j) ∧
      η = (∑ j : Fin d, c j • fundamentalDualVec (d + 1) j.castSucc) +
        η (Fin.last d) • fun _ ↦ 1 :=
  ⟨fun j ↦ η j.castSucc - η j.succ, fun j ↦ sub_nonneg.mpr (hη (Fin.castSucc_le_succ j)),
    eq_sum_smul_fundamentalDualVec η⟩

/-- **Abel summation by parts** on `Fin (d + 1)` via prefix sums `∑ k ∈ Iic j.castSucc, x k`. -/
theorem sum_mul_eq_abel_summation {d : ℕ} (η x : Fin (d + 1) → ℝ) :
    ∑ j, η j * x j =
      ∑ j : Fin d, (η j.castSucc - η j.succ) * (∑ k ∈ Finset.Iic j.castSucc, x k) +
        η (Fin.last d) * ∑ k, x k := by
  have hexp : ∀ j, η j * x j = (∑ i : Fin d, (η i.castSucc - η i.succ) *
      (fundamentalDualVec (d + 1) i.castSucc j * x j)) + η (Fin.last d) * x j := fun j ↦ by
    have h := congr_fun (eq_sum_smul_fundamentalDualVec η) j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h
    rw [h, add_mul, Finset.sum_mul]
    exact congrArg (· + η (Fin.last d) * x j) (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_fundamentalDualVec_mul]

/-- **Abel summation by parts** expressed via `TauCeti.prefixSum`. -/
theorem sum_mul_eq_abel_summation_prefixSum {d : ℕ} (η x : Fin (d + 1) → ℝ) :
    ∑ j, η j * x j =
      ∑ j : Fin d, (η j.castSucc - η j.succ) * TauCeti.prefixSum (j.val + 1) x +
        η (Fin.last d) * ∑ k, x k := by
  rw [sum_mul_eq_abel_summation]
  refine congrArg (· + η (Fin.last d) * ∑ k, x k) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← sum_fundamentalDualVec_mul, sum_fundamentalDualVec_mul_eq_prefixSum]; rfl

/-- **Dual characterization of majorization**: `x ≺ y` iff every antitone `η` satisfies
`∑ i, η i * decSort x i ≤ ∑ i, η i * decSort y i`. -/
theorem majorizedBy_iff_forall_antitone_sum_mul_le {n : ℕ} {x y : Fin n → ℝ} :
    TauCeti.MajorizedBy x y ↔
      ∀ η : Fin n → ℝ, Antitone η →
        ∑ i, η i * TauCeti.decSort x i ≤ ∑ i, η i * TauCeti.decSort y i := by
  cases n with
  | zero =>
    have hxy : x = y := Subsingleton.elim x y; subst hxy
    exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ TauCeti.MajorizedBy.refl x⟩
  | succ d =>
    refine ⟨fun hxy η hη ↦ ?_, fun h ↦ ?_⟩
    · rw [sum_mul_eq_abel_summation η (TauCeti.decSort x),
        sum_mul_eq_abel_summation η (TauCeti.decSort y)]
      have hprefix := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp hxy.weaklySubmajorizedBy
      have hsum : ∑ k, TauCeti.decSort x k = ∑ k, TauCeti.decSort y k := by
        simpa only [TauCeti.sum_decSort] using hxy.sum_eq
      rw [hsum]
      exact add_le_add (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (hprefix j.castSucc) (sub_nonneg.mpr (hη (Fin.castSucc_le_succ j)))) le_rfl
    · rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
        TauCeti.weaklySubmajorizedBy_iff_forall_fin]
      refine ⟨fun k ↦ ?_, ?_⟩
      · have hk := h (fundamentalDualVec (d + 1) k) (fundamentalDualVec_antitone (d + 1) k)
        rwa [sum_fundamentalDualVec_mul, sum_fundamentalDualVec_mul] at hk
      · have h1 : ∑ i, TauCeti.decSort x i ≤ ∑ i, TauCeti.decSort y i := by
          simpa using h (fun _ ↦ 1) antitone_const
        have h2 := h (fun _ ↦ -1) antitone_const
        simp only [neg_mul, one_mul, sum_neg_distrib, neg_le_neg_iff] at h2
        simpa only [TauCeti.sum_decSort] using le_antisymm h1 h2

end DualBasisAndAbel

/-! ### 2. Support-Function Characterization of Closed Convex Sets and Compact Polytopes -/

section ClosedConvexSupport

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- A closed convex set in a locally convex space consists of points dominated by `C` under
every continuous linear functional. -/
theorem mem_iff_forall_dual_exists_le {C : Set E} (hconv : Convex ℝ C) (hclosed : IsClosed C)
    {x : E} :
    x ∈ C ↔ ∀ l : StrongDual ℝ E, ∃ v ∈ C, l x ≤ l v := by
  have h := Set.ext_iff.mp (iInter_halfSpaces_eq hconv hclosed) x
  simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h.symm

/-- A nonempty closed convex set with bounded dual images is characterized by `l x ≤ sSup (l '' C)`
for all `l : StrongDual ℝ E`. -/
theorem mem_iff_forall_dual_le_sup {C : Set E} (hC : C.Nonempty) (hconv : Convex ℝ C)
    (hclosed : IsClosed C) (hbdd : ∀ l : StrongDual ℝ E, BddAbove (l '' C)) {x : E} :
    x ∈ C ↔ ∀ l : StrongDual ℝ E, l x ≤ sSup (l '' C) := by
  refine ⟨fun hx l ↦ le_csSup (hbdd l) (Set.mem_image_of_mem l hx), fun h ↦ ?_⟩
  by_contra hx; obtain ⟨l, u, hlC, hlx⟩ := geometric_hahn_banach_closed_point hconv hclosed hx
  exact (hlx.trans_le (h l)).not_ge
    (csSup_le (hC.image l) fun _ ⟨a, ha, hfa⟩ ↦ hfa ▸ (hlC a ha).le)

/-- Support-function membership criterion for a nonempty compact convex set in a Hausdorff locally
convex space. -/
theorem mem_iff_forall_dual_le_sup_of_isCompact [T2Space E] {C : Set E} (hC : C.Nonempty)
    (hconv : Convex ℝ C) (hcpt : IsCompact C) {x : E} :
    x ∈ C ↔ ∀ l : StrongDual ℝ E, l x ≤ sSup (l '' C) :=
  mem_iff_forall_dual_le_sup hC hconv hcpt.isClosed fun l ↦ (hcpt.image l.continuous).bddAbove

end ClosedConvexSupport

section PolytopeSupport

private lemma strongDual_apply_fin {d : ℕ} (l : StrongDual ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    l x = ∑ i, l (Pi.single i 1) * x i := by
  have hx : x = ∑ i, x i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hx]; simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **Polytope membership via dual linear functionals**: `x ∈ convexHull ℝ (S : Set _)` iff
every `η : Fin d → ℝ` attains a value at some `v ∈ S` at least `∑ i, η i * x i`. -/
theorem mem_convexHull_finset_iff_forall_exists_le {d : ℕ} {S : Finset (Fin d → ℝ)}
    {x : Fin d → ℝ} :
    x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔
      ∀ η : Fin d → ℝ, ∃ v ∈ S, ∑ i, η i * x i ≤ ∑ i, η i * v i := by
  constructor
  · intro hx η
    by_cases hS : S.Nonempty
    · let M : ℝ := S.sup' hS fun v ↦ ∑ i, η i * v i
      have hconv : Convex ℝ {y : Fin d → ℝ | ∑ i, η i * y i ≤ M} := fun y₁ hy₁ y₂ hy₂ a b ha hb
          hab ↦ by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy₁ hy₂ ⊢
        calc ∑ i, η i * (a * y₁ i + b * y₂ i)
            = a * ∑ i, η i * y₁ i + b * ∑ i, η i * y₂ i := by
                simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ a * M + b * M :=
                add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
          _ = M := by linear_combination M * hab
      obtain ⟨v, hvS, hvM⟩ := Finset.exists_mem_eq_sup' hS fun v ↦ ∑ i, η i * v i
      exact ⟨v, hvS, (convexHull_min (fun v hv ↦ Finset.le_sup' (fun v ↦ ∑ i, η i * v i) hv)
        hconv hx).trans_eq hvM⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.coe_empty, convexHull_empty] at hx
      exact False.elim hx
  · intro h
    rw [mem_iff_forall_dual_exists_le (convex_convexHull ℝ _)
      (S.finite_toSet.isClosed_convexHull ℝ)]
    intro l; obtain ⟨v, hvS, hle⟩ := h (fun i ↦ l (Pi.single i 1))
    refine ⟨v, subset_convexHull ℝ _ hvS, ?_⟩
    rwa [strongDual_apply_fin l x, strongDual_apply_fin l v]

/-- **Polytope membership via support function**: for nonempty finite `S`, `x` lies in
`convexHull ℝ (S : Set _)` iff `∑ i, η i * x i ≤ S.sup' hS (fun v ↦ ∑ i, η i * v i)`. -/
theorem mem_convexHull_finset_iff_forall_le_sup {d : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : S.Nonempty) {x : Fin d → ℝ} :
    x ∈ convexHull ℝ (S : Set (Fin d → ℝ)) ↔
      ∀ η : Fin d → ℝ, ∑ i, η i * x i ≤ S.sup' hS fun v ↦ ∑ i, η i * v i := by
  rw [mem_convexHull_finset_iff_forall_exists_le]
  refine ⟨fun h η ↦ let ⟨_, hv, hle⟩ := h η
      hle.trans (Finset.le_sup' (fun v ↦ ∑ i, η i * v i) hv), fun h η ↦ ?_⟩
  obtain ⟨v, hvS, hvM⟩ := Finset.exists_mem_eq_sup' hS fun v ↦ ∑ i, η i * v i
  exact ⟨v, hvS, (h η).trans_eq hvM⟩

/-- Containment between two polytopes characterized via vertex-wise dual domination. -/
theorem convexHull_subset_iff_forall_exists_le {d : ℕ} {S T : Finset (Fin d → ℝ)} :
    convexHull ℝ (S : Set (Fin d → ℝ)) ⊆ convexHull ℝ (T : Set (Fin d → ℝ)) ↔
      ∀ u ∈ S, ∀ η : Fin d → ℝ, ∃ v ∈ T, ∑ i, η i * u i ≤ ∑ i, η i * v i := by
  rw [convexHull_subset_iff (convex_convexHull ℝ _)]
  simp only [Set.subset_def, Finset.mem_coe, mem_convexHull_finset_iff_forall_exists_le]

/-- **Support-function containment between polytopes**: for nonempty finite `S` and `T`,
`convexHull ℝ (S : Set _) ⊆ convexHull ℝ (T : Set _)` iff `S.sup' ≤ T.sup'` pointwise. -/
theorem convexHull_subset_iff_support {d : ℕ} {S T : Finset (Fin d → ℝ)}
    (hS : S.Nonempty) (hT : T.Nonempty) :
    convexHull ℝ (S : Set (Fin d → ℝ)) ⊆ convexHull ℝ (T : Set (Fin d → ℝ)) ↔
      ∀ η : Fin d → ℝ,
        (S.sup' hS fun u ↦ ∑ i, η i * u i) ≤ T.sup' hT fun v ↦ ∑ i, η i * v i := by
  rw [convexHull_subset_iff (convex_convexHull ℝ _)]
  refine ⟨fun h η ↦ ?_, fun h u huS ↦ (mem_convexHull_finset_iff_forall_le_sup hT).mpr
    fun η ↦ (Finset.le_sup' (fun u ↦ ∑ i, η i * u i) huS).trans (h η)⟩
  obtain ⟨u, huS, huM⟩ := Finset.exists_mem_eq_sup' hS fun u ↦ ∑ i, η i * u i
  rw [huM]; exact (mem_convexHull_finset_iff_forall_le_sup hT).mp (h huS) η

end PolytopeSupport

/-! ### 3. Multi-Generator Permutation-Invariant Polytopes -/

section PermOrbitHull

/-- The multi-generator permutation-invariant polytope generated by `V : Set (Fin n → ℝ)`: the
convex hull of all coordinate permutations `v ∘ σ` of elements `v ∈ V`. -/
def permOrbitHull (n : ℕ) (V : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  convexHull ℝ {y | ∃ v ∈ V, ∃ σ : Equiv.Perm (Fin n), y = v ∘ σ}

/-- Definitional expansion of `Convex.permOrbitHull`. -/
theorem permOrbitHull_def (n : ℕ) (V : Set (Fin n → ℝ)) :
    permOrbitHull n V = convexHull ℝ {y | ∃ v ∈ V, ∃ σ : Equiv.Perm (Fin n), y = v ∘ σ} := by
  rw [permOrbitHull]

/-- Membership characterization for `Convex.permOrbitHull`. -/
@[simp]
theorem mem_permOrbitHull_iff {n : ℕ} {V : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ permOrbitHull n V ↔
      x ∈ convexHull ℝ {y | ∃ v ∈ V, ∃ σ : Equiv.Perm (Fin n), y = v ∘ σ} := by
  rw [permOrbitHull_def]

/-- `Convex.permOrbitHull n V` is convex. -/
theorem convex_permOrbitHull (n : ℕ) (V : Set (Fin n → ℝ)) : Convex ℝ (permOrbitHull n V) := by
  rw [permOrbitHull_def]; exact convex_convexHull ℝ _

/-- Every generator `v ∈ V` lies in `Convex.permOrbitHull n V`. -/
theorem subset_permOrbitHull {n : ℕ} (V : Set (Fin n → ℝ)) : V ⊆ permOrbitHull n V :=
  fun v hv ↦ (mem_permOrbitHull_iff).mpr (subset_convexHull ℝ _ ⟨v, hv, 1, rfl⟩)

/-- `Convex.permOrbitHull n V` is closed under coordinate permutations. -/
theorem comp_perm_mem_permOrbitHull {n : ℕ} {V : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ permOrbitHull n V) (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ permOrbitHull n V := by
  rw [mem_permOrbitHull_iff] at hx ⊢
  have himage : LinearMap.funLeft ℝ ℝ σ ''
      {y | ∃ v ∈ V, ∃ τ : Equiv.Perm (Fin n), y = v ∘ τ} ⊆
      {y | ∃ v ∈ V, ∃ τ : Equiv.Perm (Fin n), y = v ∘ τ} := by
    rintro _ ⟨_, ⟨v, hv, τ, rfl⟩, rfl⟩; exact ⟨v, hv, τ * σ, rfl⟩
  refine convexHull_mono himage ?_; rw [← LinearMap.image_convexHull]; exact ⟨x, hx, rfl⟩

/-- Coordinate permutation preserves membership in `Convex.permOrbitHull n V`. -/
theorem comp_perm_mem_permOrbitHull_iff {n : ℕ} {V : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (σ : Equiv.Perm (Fin n)) : x ∘ σ ∈ permOrbitHull n V ↔ x ∈ permOrbitHull n V :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using comp_perm_mem_permOrbitHull h σ⁻¹,
    fun h ↦ comp_perm_mem_permOrbitHull h σ⟩

/-- Monotonicity of `Convex.permOrbitHull` in the generator set `V`. -/
theorem permOrbitHull_mono {n : ℕ} {V W : Set (Fin n → ℝ)} (h : V ⊆ W) :
    permOrbitHull n V ⊆ permOrbitHull n W := by
  rw [permOrbitHull_def, permOrbitHull_def]
  exact convexHull_mono fun _ ⟨v, hv, σ, hσ⟩ ↦ ⟨v, h hv, σ, hσ⟩

/-- The permutation-orbit hull of the empty set is empty. -/
@[simp]
theorem permOrbitHull_empty (n : ℕ) : permOrbitHull n ∅ = ∅ := by rw [permOrbitHull_def]; simp

/-- `Convex.permOrbitHull n V` is nonempty if and only if `V` is nonempty. -/
theorem permOrbitHull_nonempty_iff {n : ℕ} {V : Set (Fin n → ℝ)} :
    (permOrbitHull n V).Nonempty ↔ V.Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ ↦ ⟨v, subset_permOrbitHull V hv⟩⟩
  by_contra hV; rw [Set.not_nonempty_iff_eq_empty.mp hV, permOrbitHull_empty] at h
  exact Set.not_nonempty_empty h

private noncomputable def permOrbitFinset {n : ℕ} (V : Finset (Fin n → ℝ)) :
    Finset (Fin n → ℝ) := by
  classical exact (V ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))).image fun p ↦ p.1 ∘ p.2

private lemma coe_permOrbitFinset {n : ℕ} (V : Finset (Fin n → ℝ)) :
    (permOrbitFinset V : Set (Fin n → ℝ)) =
      {y | ∃ v ∈ (V : Set (Fin n → ℝ)), ∃ σ : Equiv.Perm (Fin n), y = v ∘ σ} := by
  classical ext y; simp [permOrbitFinset, eq_comm]

/-- For finite `V`, `Convex.permOrbitHull n V` is compact. -/
theorem isCompact_permOrbitHull {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Finite) :
    IsCompact (permOrbitHull n V) := by
  rw [permOrbitHull_def, ← hV.coe_toFinset, ← coe_permOrbitFinset]
  exact (Finset.finite_toSet _).isCompact_convexHull ℝ

/-- For finite `V`, `Convex.permOrbitHull n V` is closed. -/
theorem isClosed_permOrbitHull {n : ℕ} {V : Set (Fin n → ℝ)} (hV : V.Finite) :
    IsClosed (permOrbitHull n V) := (isCompact_permOrbitHull hV).isClosed

/-- On `{v}`, `Convex.permOrbitHull n {v}` equals `convexHull ℝ (Set.range fun σ ↦ v ∘ σ)`. -/
theorem permOrbitHull_singleton (n : ℕ) (v : Fin n → ℝ) :
    permOrbitHull n {v} = convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ v ∘ σ) := by
  rw [permOrbitHull_def]; congr 1; ext y; simp [eq_comm]

/-- **Single-generator Rado theorem**: `x ∈ permOrbitHull n {v}` iff `TauCeti.MajorizedBy x v`. -/
theorem mem_permOrbitHull_singleton_iff_majorizedBy {n : ℕ} {x v : Fin n → ℝ} :
    x ∈ permOrbitHull n {v} ↔ TauCeti.MajorizedBy x v := by
  rw [permOrbitHull_singleton, TauCeti.majorizedBy_iff_mem_convexHull_perm]

/-- Downward closure under majorization: if `y ∈ permOrbitHull n V` and `x ≺ y`, then
`x ∈ permOrbitHull n V`. -/
theorem majorizedBy_mem_permOrbitHull {n : ℕ} {V : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hy : y ∈ permOrbitHull n V) (hxy : TauCeti.MajorizedBy x y) : x ∈ permOrbitHull n V := by
  rw [TauCeti.majorizedBy_iff_mem_convexHull_perm] at hxy
  exact convexHull_min (by rintro _ ⟨σ, rfl⟩; exact comp_perm_mem_permOrbitHull hy σ)
    (convex_permOrbitHull n V) hxy

/-- Replacing generators by their decreasing rearrangements preserves `Convex.permOrbitHull`. -/
theorem permOrbitHull_decSort_image (n : ℕ) (V : Set (Fin n → ℝ)) :
    permOrbitHull n (TauCeti.decSort '' V) = permOrbitHull n V := by
  rw [permOrbitHull_def, permOrbitHull_def]; congr 1; ext y
  refine ⟨fun ⟨_, ⟨v, hv, rfl⟩, σ, hσ⟩ ↦ ⟨v, hv, Tuple.sortDesc v * σ, by
      rw [hσ, TauCeti.decSort_eq_comp_sortDesc]; rfl⟩,
    fun ⟨v, hv, σ, hσ⟩ ↦ ⟨TauCeti.decSort v, ⟨v, hv, rfl⟩, (Tuple.sortDesc v)⁻¹ * σ, by
      rw [hσ, TauCeti.decSort_eq_comp_sortDesc]; ext i; simp [Function.comp_apply]⟩⟩

private lemma card_filter_lt_eq_min {n : ℕ} (m : ℕ) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < m).card = min m n := by
  rw [show Finset.univ.filter (fun i : Fin n ↦ i.val < m) =
      Finset.univ.map (Fin.castLEEmb (min_le_right m n)) from by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i.val, Nat.lt_min.mpr ⟨hi, i.isLt⟩⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ (Nat.lt_min.mp j.isLt).1⟩,
    card_map, card_fin]

/-- **Multi-generator Rado theorem (general generators)**: `x ∈ permOrbitHull n V` iff `x` is
majorized by some point in the convex hull of `TauCeti.decSort '' V`. -/
theorem mem_permOrbitHull_iff_exists_mem_convexHull_decSort_majorizedBy {n : ℕ}
    {V : Set (Fin n → ℝ)} {x : Fin n → ℝ} :
    x ∈ permOrbitHull n V ↔
      ∃ u ∈ convexHull ℝ (TauCeti.decSort '' V), TauCeti.MajorizedBy x u := by
  constructor
  · intro hx
    rw [mem_permOrbitHull_iff, mem_convexHull_iff_exists_fintype] at hx
    obtain ⟨ι, _, w, z, hw0, hw1, hz, rfl⟩ := hx
    choose v hv σ hzv using (hz : ∀ k : ι, ∃ v ∈ V, ∃ σ : Equiv.Perm (Fin n), z k = v ∘ σ)
    let u : Fin n → ℝ := ∑ k : ι, w k • TauCeti.decSort (v k)
    refine ⟨u, mem_convexHull_of_exists_fintype w (fun k ↦ TauCeti.decSort (v k)) hw0 hw1
      (fun k ↦ ⟨v k, hv k, rfl⟩) rfl, ?_⟩
    have hu_anti : Antitone u := fun i j hij ↦ by
      simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (TauCeti.decSort_antitone (v k) hij) (hw0 k)
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_iff]
    refine ⟨fun m ↦ ?_, ?_⟩
    · let S : Finset (Fin n) := (Finset.univ.filter fun i : Fin n ↦ i.val < m).map
        (Tuple.sortDesc (∑ k : ι, w k • z k)).toEmbedding
      have hScard : S.card = min m n := by rw [Finset.card_map, card_filter_lt_eq_min]
      have hpref : TauCeti.prefixSum m (TauCeti.decSort (∑ k : ι, w k • z k)) =
          ∑ i ∈ S, (∑ k : ι, w k • z k) i := by
        rw [TauCeti.prefixSum_def, Finset.sum_map]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [TauCeti.decSort_eq_comp_sortDesc]; rfl
      calc TauCeti.prefixSum m (TauCeti.decSort (∑ k : ι, w k • z k))
          = ∑ k : ι, w k * ∑ i ∈ S, (v k ∘ σ k) i := by
              rw [hpref]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzv]
              rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
        _ ≤ ∑ k : ι, w k * TauCeti.prefixSum S.card (TauCeti.decSort (v k ∘ σ k)) :=
              Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                (TauCeti.sum_le_prefixSum_decSort (v k ∘ σ k) S) (hw0 k)
        _ = ∑ k : ι, w k * TauCeti.prefixSum m (TauCeti.decSort (v k)) :=
              Finset.sum_congr rfl fun k _ ↦ by
                rw [hScard, TauCeti.decSort_comp_perm, TauCeti.prefixSum_min]
        _ = TauCeti.prefixSum m (TauCeti.decSort u) := by
              rw [TauCeti.decSort_eq_self_of_antitone hu_anti]
              simp only [u, TauCeti.prefixSum_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
    · calc ∑ i, (∑ k : ι, w k • z k) i = ∑ k : ι, w k * ∑ i, v k (σ k i) := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzv, Function.comp_apply]
            rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
        _ = ∑ k : ι, w k * ∑ i, TauCeti.decSort (v k) i := Finset.sum_congr rfl fun k _ ↦ by
            rw [Equiv.sum_comp (σ k) (v k), TauCeti.sum_decSort]
        _ = ∑ i, u i := by
            simp only [u, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_comm]; simp only [← Finset.mul_sum]
  · rintro ⟨u, hu, hxu⟩
    have hsub : TauCeti.decSort '' V ⊆ permOrbitHull n V := by
      rw [← permOrbitHull_decSort_image n V]; exact subset_permOrbitHull _
    exact majorizedBy_mem_permOrbitHull (convexHull_min hsub (convex_permOrbitHull n V) hu) hxu

/-- **Multi-generator Rado theorem (antitone generators)**: when every generator in `V` is
antitone, `x ∈ permOrbitHull n V` iff `x` is majorized by some `u ∈ convexHull ℝ V`. -/
theorem mem_permOrbitHull_iff_exists_mem_convexHull_majorizedBy {n : ℕ} {V : Set (Fin n → ℝ)}
    (hV : ∀ v ∈ V, Antitone v) {x : Fin n → ℝ} :
    x ∈ permOrbitHull n V ↔ ∃ u ∈ convexHull ℝ V, TauCeti.MajorizedBy x u := by
  have himg : TauCeti.decSort '' V = V := Set.ext fun v ↦
    ⟨fun ⟨w, hw, h⟩ ↦ h ▸ (TauCeti.decSort_eq_self_of_antitone (hV w hw)).symm ▸ hw,
     fun hv ↦ ⟨v, hv, TauCeti.decSort_eq_self_of_antitone (hV v hv)⟩⟩
  rw [mem_permOrbitHull_iff_exists_mem_convexHull_decSort_majorizedBy, himg]

private lemma sum_mul_le_sum_mul_decSort_of_antitone {n : ℕ} {η y : Fin n → ℝ}
    (hη : Antitone η) : ∑ i, η i * y i ≤ ∑ i, η i * TauCeti.decSort y i := by
  have h := (TauCeti.arrangementLe_decSort_decSort_right η y).sum_mul_le
  rwa [TauCeti.decSort_eq_self_of_antitone hη] at h

/-- **Fundamental chamber support reduction**: for any finite `V`, `x ∈ permOrbitHull n V` iff
for every antitone `η`, `∑ i, η i * decSort x i ≤ ∑ i, η i * decSort v i` for some `v ∈ V`. -/
theorem mem_permOrbitHull_iff_antitone_support_decSort {n : ℕ} {V : Finset (Fin n → ℝ)}
    {x : Fin n → ℝ} :
    x ∈ permOrbitHull n (V : Set (Fin n → ℝ)) ↔
      ∀ η : Fin n → ℝ, Antitone η →
        ∃ v ∈ V, ∑ i, η i * TauCeti.decSort x i ≤ ∑ i, η i * TauCeti.decSort v i := by
  classical
  have hperm : x ∈ permOrbitHull n (V : Set (Fin n → ℝ)) ↔
      TauCeti.decSort x ∈ convexHull ℝ (permOrbitFinset V : Set (Fin n → ℝ)) := by
    rw [← comp_perm_mem_permOrbitHull_iff (Tuple.sortDesc x), ← TauCeti.decSort_eq_comp_sortDesc,
      mem_permOrbitHull_iff, coe_permOrbitFinset]
  rw [hperm, mem_convexHull_finset_iff_forall_exists_le]
  refine ⟨fun h η hη ↦ ?_, fun h η ↦ ?_⟩
  · obtain ⟨y, hy, hle⟩ := h η; rw [permOrbitFinset] at hy
    obtain ⟨⟨v, σ⟩, hvp, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨v, (Finset.mem_product.mp hvp).1, hle.trans ?_⟩
    simpa only [TauCeti.decSort_comp_perm] using
      sum_mul_le_sum_mul_decSort_of_antitone (y := v ∘ σ) hη
  · obtain ⟨v, hvV, hle⟩ := h (TauCeti.decSort η) (TauCeti.decSort_antitone η)
    have hleft : ∑ i, η i * TauCeti.decSort x i ≤
        ∑ i, TauCeti.decSort η i * TauCeti.decSort x i := by
      simpa only [TauCeti.decSort_decSort] using
        (TauCeti.arrangementLe_decSort_decSort_right η (TauCeti.decSort x)).sum_mul_le
    let σ : Equiv.Perm (Fin n) := Tuple.sortDesc v * (Tuple.sortDesc η)⁻¹
    have hy : v ∘ σ ∈ permOrbitFinset V := Finset.mem_image.mpr
      ⟨(v, σ), Finset.mem_product.mpr ⟨hvV, Finset.mem_univ σ⟩, rfl⟩
    have hright : ∑ i, TauCeti.decSort η i * TauCeti.decSort v i = ∑ i, η i * (v ∘ σ) i := by
      rw [← Equiv.sum_comp (Tuple.sortDesc η)⁻¹ (fun i ↦ TauCeti.decSort η i * TauCeti.decSort v i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.decSort_eq_comp_sortDesc η, TauCeti.decSort_eq_comp_sortDesc v]; simp [σ]
    exact ⟨v ∘ σ, hy, hleft.trans (hle.trans_eq hright)⟩

/-- **Fundamental chamber support reduction (antitone generators)**: when every `v ∈ V` is
antitone, `x ∈ permOrbitHull n V` iff for every antitone `η`, `∃ v ∈ V` with
`∑ i, η i * decSort x i ≤ ∑ i, η i * v i`. -/
theorem mem_permOrbitHull_iff_antitone_support {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hV : ∀ v ∈ V, Antitone v) {x : Fin n → ℝ} :
    x ∈ permOrbitHull n (V : Set (Fin n → ℝ)) ↔
      ∀ η : Fin n → ℝ, Antitone η →
        ∃ v ∈ V, ∑ i, η i * TauCeti.decSort x i ≤ ∑ i, η i * v i := by
  rw [mem_permOrbitHull_iff_antitone_support_decSort]
  refine forall₂_congr fun η _ ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [TauCeti.decSort_eq_self_of_antitone (hV v hv)]

/-- **Fundamental chamber support-function form**: for nonempty finite `V`, `x ∈ permOrbitHull n V`
iff `∑ i, η i * decSort x i ≤ V.sup' hVne (fun v ↦ ∑ i, η i * decSort v i)` for antitone `η`. -/
theorem mem_permOrbitHull_iff_antitone_sup {n : ℕ} {V : Finset (Fin n → ℝ)}
    (hVne : V.Nonempty) {x : Fin n → ℝ} :
    x ∈ permOrbitHull n (V : Set (Fin n → ℝ)) ↔
      ∀ η : Fin n → ℝ, Antitone η →
        ∑ i, η i * TauCeti.decSort x i ≤
          V.sup' hVne fun v ↦ ∑ i, η i * TauCeti.decSort v i := by
  rw [mem_permOrbitHull_iff_antitone_support_decSort]
  refine forall₂_congr fun η _ ↦ ⟨fun ⟨v, hvV, hle⟩ ↦
      hle.trans (Finset.le_sup' (fun v ↦ ∑ i, η i * TauCeti.decSort v i) hvV), fun h ↦ ?_⟩
  obtain ⟨v, hvV, hvM⟩ := Finset.exists_mem_eq_sup' hVne fun v ↦ ∑ i, η i * TauCeti.decSort v i
  exact ⟨v, hvV, h.trans_eq hvM⟩

/-- Inclusion between two permutation-orbit polytopes characterized in the fundamental chamber. -/
theorem permOrbitHull_subset_iff_antitone_support {n : ℕ} {U V : Finset (Fin n → ℝ)} :
    permOrbitHull n (U : Set (Fin n → ℝ)) ⊆ permOrbitHull n (V : Set (Fin n → ℝ)) ↔
      ∀ u ∈ U, ∀ η : Fin n → ℝ, Antitone η →
        ∃ v ∈ V, ∑ i, η i * TauCeti.decSort u i ≤ ∑ i, η i * TauCeti.decSort v i := by
  refine ⟨fun h u huU ↦ mem_permOrbitHull_iff_antitone_support_decSort.mp
      (h (subset_permOrbitHull (U : Set (Fin n → ℝ)) huU)), fun h ↦ ?_⟩
  rw [permOrbitHull_def]; refine convexHull_min ?_ (convex_permOrbitHull n _)
  rintro _ ⟨u, huU, σ, rfl⟩
  rw [comp_perm_mem_permOrbitHull_iff]
  exact mem_permOrbitHull_iff_antitone_support_decSort.mpr (h u huU)

end PermOrbitHull

/-! ### 4. Low-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma antitone_fin2 {a b : ℝ} (hab : b ≤ a) : Antitone (![a, b] : Fin 2 → ℝ) :=
  fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

private lemma antitone_fin3 {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℝ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (dsimp; linarith)

/-- Non-degenerate `Fin 3` witness separating a two-generator `permOrbitHull` from the union of
the single-generator permutohedra. -/
theorem exists_mem_permOrbitHull_not_mem_singleton_fin3 :
    ∃ (v₁ v₂ x : Fin 3 → ℝ),
      ¬ TauCeti.MajorizedBy v₁ v₂ ∧ ¬ TauCeti.MajorizedBy v₂ v₁ ∧
        x ∈ permOrbitHull 3 {v₁, v₂} ∧ x ∉ permOrbitHull 3 {v₁} ∧ x ∉ permOrbitHull 3 {v₂} := by
  let v₁ : Fin 3 → ℝ := ![4, 1, 1]; let v₂ : Fin 3 → ℝ := ![3, 3, 0]
  let x : Fin 3 → ℝ := ![(7 : ℝ) / 2, 2, 1 / 2]
  have ha₁ : Antitone v₁ := antitone_fin3 (by norm_num) (by norm_num)
  have ha₂ : Antitone v₂ := antitone_fin3 (by norm_num) (by norm_num)
  have hax : Antitone x := antitone_fin3 (by norm_num) (by norm_num)
  have hs0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
  have hs1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  refine ⟨v₁, v₂, x, fun h ↦ ?_, fun h ↦ ?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp h.weaklySubmajorizedBy 0
    rw [TauCeti.decSort_eq_self_of_antitone ha₁, TauCeti.decSort_eq_self_of_antitone ha₂, hs0]
      at h0; norm_num [v₁, v₂] at h0
  · have h1 := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp h.weaklySubmajorizedBy 1
    rw [TauCeti.decSort_eq_self_of_antitone ha₁, TauCeti.decSort_eq_self_of_antitone ha₂, hs1]
      at h1; norm_num [v₁, v₂] at h1
  · rw [show x = ((1 : ℝ) / 2) • v₁ + ((1 : ℝ) / 2) • v₂ by
      ext i; fin_cases i <;> norm_num [x, v₁, v₂]]
    exact (convex_permOrbitHull 3 {v₁, v₂}) (subset_permOrbitHull _ (by simp))
      (subset_permOrbitHull _ (by simp)) (by norm_num) (by norm_num) (by norm_num)
  · rw [mem_permOrbitHull_singleton_iff_majorizedBy] at h
    have h1 := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp h.weaklySubmajorizedBy 1
    rw [TauCeti.decSort_eq_self_of_antitone hax, TauCeti.decSort_eq_self_of_antitone ha₁, hs1]
      at h1; norm_num [x, v₁] at h1
  · rw [mem_permOrbitHull_singleton_iff_majorizedBy] at h
    have h0 := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp h.weaklySubmajorizedBy 0
    rw [TauCeti.decSort_eq_self_of_antitone hax, TauCeti.decSort_eq_self_of_antitone ha₂, hs0]
      at h0; norm_num [x, v₂] at h0

/-- Non-degenerate `Fin 3` witness showing that satisfying all coordinatewise-max prefix bounds
is strictly weaker than membership in `Convex.permOrbitHull`. -/
theorem exists_not_mem_permOrbitHull_despite_prefix_bounds_fin3 :
    let v₁ : Fin 3 → ℝ := ![4, 1, 1]
    let v₂ : Fin 3 → ℝ := ![3, 3, 0]
    let y : Fin 3 → ℝ := ![4, (3 : ℝ) / 2, 1 / 2]
    (∀ k : Fin 3,
      ∑ i ∈ Finset.Iic k, y i ≤ max (∑ i ∈ Finset.Iic k, v₁ i) (∑ i ∈ Finset.Iic k, v₂ i)) ∧
      ∑ i, y i = 6 ∧ y ∉ permOrbitHull 3 {v₁, v₂} := by
  intro v₁ v₂ y
  have hs0 : (Finset.Iic (0 : Fin 3)) = {0} := by decide
  have hs1 : (Finset.Iic (1 : Fin 3)) = {0, 1} := by decide
  have hs2 : (Finset.Iic (2 : Fin 3)) = Finset.univ := by decide
  refine ⟨fun k ↦ ?_, by norm_num [Fin.sum_univ_three, y], ?_⟩
  · fin_cases k
    · change ∑ i ∈ Finset.Iic (0 : Fin 3), _ ≤ max (∑ i ∈ Finset.Iic (0 : Fin 3), _)
        (∑ i ∈ Finset.Iic (0 : Fin 3), _)
      simp only [hs0]; norm_num [v₁, v₂, y]
    · change ∑ i ∈ Finset.Iic (1 : Fin 3), _ ≤ max (∑ i ∈ Finset.Iic (1 : Fin 3), _)
        (∑ i ∈ Finset.Iic (1 : Fin 3), _)
      simp only [hs1]; norm_num [v₁, v₂, y]
    · change ∑ i ∈ Finset.Iic (2 : Fin 3), _ ≤ max (∑ i ∈ Finset.Iic (2 : Fin 3), _)
        (∑ i ∈ Finset.Iic (2 : Fin 3), _)
      simp only [hs2]; norm_num [Fin.sum_univ_three, v₁, v₂, y]
  · rw [show ({v₁, v₂} : Set _) = (({v₁, v₂} : Finset _) : Set _) by simp,
      mem_permOrbitHull_iff_antitone_support]
    · intro h; obtain ⟨v, hv, hle⟩ := h ![2, 1, 0] (antitone_fin3 (by norm_num) (by norm_num))
      rw [TauCeti.decSort_eq_self_of_antitone (antitone_fin3 (by norm_num) (by norm_num))] at hle
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> norm_num [Fin.sum_univ_three, y, v₁, v₂] at hle
    · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact antitone_fin3 (by norm_num) (by norm_num)

/-- Sharpness of the antitone/rearrangement hypothesis in
`Convex.mem_permOrbitHull_iff_exists_mem_convexHull_majorizedBy` on `Fin 2 → ℝ`. -/
theorem exists_mem_permOrbitHull_not_majorizedBy_convexHull_fin2 :
    let V : Set (Fin 2 → ℝ) := {![(2 : ℝ), 0], ![-1, 1]}
    let x : Fin 2 → ℝ := ![(3 : ℝ) / 2, -1 / 2]
    x ∈ permOrbitHull 2 V ∧ ¬ ∃ u ∈ convexHull ℝ V, TauCeti.MajorizedBy x u := by
  intro V x; let v₁ : Fin 2 → ℝ := ![2, 0]; let v₂ : Fin 2 → ℝ := ![-1, 1]
  constructor
  · rw [show x = ((1 : ℝ) / 2) • v₁ + ((1 : ℝ) / 2) • (v₂ ∘ Equiv.swap 0 1) by
      ext i; fin_cases i <;> norm_num [x, v₁, v₂]]
    exact (convex_permOrbitHull 2 V) (subset_permOrbitHull V (by simp [V, v₁]))
      (comp_perm_mem_permOrbitHull (subset_permOrbitHull V (by simp [V, v₂])) (Equiv.swap 0 1))
      (by norm_num) (by norm_num) (by norm_num)
  · rintro ⟨u, hu, hxu⟩
    rw [show V = (({v₁, v₂} : Finset _) : Set _) by simp [V, v₁, v₂],
      Finset.mem_convexHull'] at hu
    obtain ⟨w, _, hw1, rfl⟩ := hu
    have hne : v₁ ≠ v₂ := fun h ↦ by have h0 := congr_fun h 0; norm_num [v₁, v₂] at h0
    have hsum_w : w v₁ + w v₂ = 1 := by simpa [Finset.sum_pair hne] using hw1
    have hsum_eq := hxu.sum_eq
    simp only [Finset.sum_pair hne, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      v₁, v₂, x, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum_eq
    have hw_val : w v₁ = 1 / 2 := by linarith
    have hw2_val : w v₂ = 1 / 2 := by linarith
    have h0 := TauCeti.weaklySubmajorizedBy_iff_forall_fin.mp hxu.weaklySubmajorizedBy 0
    have hu_eq : (∑ y ∈ ({v₁, v₂} : Finset (Fin 2 → ℝ)), w y • y) = ![1 / 2, 1 / 2] := by
      ext i; rw [Finset.sum_pair hne]; fin_cases i <;> norm_num [v₁, v₂, hw_val, hw2_val]
    rw [hu_eq, TauCeti.decSort_eq_self_of_antitone (antitone_fin2 (by norm_num)),
      TauCeti.decSort_eq_self_of_antitone (antitone_fin2 (by norm_num)),
      show (Finset.Iic (0 : Fin 2)) = {0} by decide] at h0
    norm_num [x] at h0

end Witnesses

end Convex
