/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Data.Finsupp.BigOperators
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Brehmer positivity and $*$-regular isometric dilations

This module develops the multivariable dilation theory of commuting contraction families
`T : ι → H →L[𝕜] H` on a Hilbert space `H` over an arbitrary `RCLike 𝕜` and arbitrary index
set `ι`:

1. **Commuting contractions, monomials, and Brehmer positivity**: `IsCommutingContraction`,
   `IsDoublyCommuting`, `IsPure`, `monomialOp`, `subsetOp`, `brehmerDefect`, `IsBrehmerPositive`,
   the recursion `brehmerDefect_insert`, and Brehmer positivity of doubly commuting contractions.
2. **Isometric, $*$-regular, and minimal dilations**: `IsIsometricDilation`,
   `IsStarRegularDilation`, `IsMinimalDilation`, `IsMinimalIsometricDilation`,
   `IsMinimalStarRegularDilation`, `IsMinimalDoublyCommutingDilation`, and automatic co-extension
   (`IsMinimalIsometricDilation.adjoint_apply_embed`).
3. **Sz.-Nagy–Brehmer–Halperin–Solel dilation theorem**: equivalence of Brehmer positivity,
   existence of a minimal $*$-regular isometric dilation, and existence of a minimal doubly
   commuting isometric dilation (`brehmer_dilation_tfae`), constructed directly from the
   positive-definite Sz.-Nagy–Brehmer Toeplitz kernel (`brehmerKernel`) via a finite-box Möbius
   identity; equivalence of $*$-regularity and double commutativity for minimal dilations;
   uniqueness up to unitary equivalence fixing `H`
   (`existsUnique_unitary_between_minimalStarRegularDilations`); and preservation of purity
   (`isPure_minimalDoublyCommutingDilation_iff`).

## Main declarations

* `OperatorDilation.IsCommutingContraction`, `OperatorDilation.IsDoublyCommuting`,
  `OperatorDilation.IsPure`, `OperatorDilation.monomialOp`, `OperatorDilation.subsetOp`,
  `OperatorDilation.brehmerDefect`, `OperatorDilation.IsBrehmerPositive`.
* `OperatorDilation.IsIsometricDilation`, `OperatorDilation.IsStarRegularDilation`,
  `OperatorDilation.IsMinimalDilation`, `OperatorDilation.IsMinimalIsometricDilation`,
  `OperatorDilation.IsMinimalStarRegularDilation`,
  `OperatorDilation.IsMinimalDoublyCommutingDilation`.
* `OperatorDilation.IsMinimalIsometricDilation.adjoint_apply_embed`,
  `OperatorDilation.IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed`.
* `OperatorDilation.brehmerKernel`,
  `OperatorDilation.isMinimalStarRegularDilation_iff_isMinimalDoublyCommutingDilation`,
  `OperatorDilation.exists_isMinimalStarRegularDilation_of_isBrehmerPositive`,
  `OperatorDilation.isBrehmerPositive_of_isMinimalStarRegularDilation`,
  `OperatorDilation.brehmer_dilation_tfae`,
  `OperatorDilation.existsUnique_unitary_between_minimalStarRegularDilations`,
  `OperatorDilation.isPure_minimalDoublyCommutingDilation_iff`.
-/

public section

open Filter Topology ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

namespace OperatorDilation

universe u v w₁ w₂

section BasicDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma norm_pow_le_one {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) (n : ℕ) : ‖A ^ n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact norm_id_le
  | succ k ih =>
    rw [pow_succ]
    exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (A ^ k), norm_nonneg A])

private lemma isometry_pow {A : H →L[𝕜] H} (hA : Isometry A) (n : ℕ) : Isometry (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isometry_id
  | succ k ih => rw [pow_succ]; exact ih.comp hA

private lemma one_comp_eq (A : H →L[𝕜] H) : (1 : H →L[𝕜] H) ∘L A = A := one_mul A

private lemma comp_one_eq (A : H →L[𝕜] H) : A ∘L (1 : H →L[𝕜] H) = A := mul_one A

private lemma adjoint_pow_eq [CompleteSpace H] (A : H →L[𝕜] H) (n : ℕ) :
    (A ^ n)† = (A†) ^ n := star_pow A n

private lemma adjoint_one_eq [CompleteSpace H] : (1 : H →L[𝕜] H)† = 1 := star_one (H →L[𝕜] H)

private lemma pow_succ_apply (A : H →L[𝕜] H) (n : ℕ) (x : H) :
    (A ^ (n + 1)) x = A ((A ^ n) x) := by
  rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]

/-- A family `T : ι → H →L[𝕜] H` is a **commuting family of contractions** if every `T i` has
operator norm at most `1` and all operators `T i`, `T j` commute. -/
def IsCommutingContraction {ι : Type*} (T : ι → H →L[𝕜] H) : Prop :=
  (∀ i, ‖T i‖ ≤ 1) ∧ ∀ i j, T i ∘L T j = T j ∘L T i

theorem isCommutingContraction_iff {ι : Type*} {T : ι → H →L[𝕜] H} :
    IsCommutingContraction T ↔ (∀ i, ‖T i‖ ≤ 1) ∧ ∀ i j, T i ∘L T j = T j ∘L T i := Iff.rfl

/-- Conjugation by a linear isometric equivalence preserves `IsCommutingContraction`. -/
theorem IsCommutingContraction.conj [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*}
    {T : ι → H →L[𝕜] H} (hT : IsCommutingContraction T) :
    IsCommutingContraction (fun i ↦ e.conjStarAlgEquiv (T i)) := by
  refine ⟨fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ ?_, fun i j ↦ ?_⟩
  · simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.norm_map,
      one_mul]
    exact ((T i).le_of_opNorm_le (hT.1 i) (e.symm x)).trans (by simp)
  · change e.conjStarAlgEquiv (T i) * e.conjStarAlgEquiv (T j) =
      e.conjStarAlgEquiv (T j) * e.conjStarAlgEquiv (T i)
    rw [← map_mul, ← map_mul]; exact congrArg e.conjStarAlgEquiv (hT.2 i j)

section CompleteDefs
variable [CompleteSpace H]

/-- Taking adjoints preserves `IsCommutingContraction`. -/
theorem IsCommutingContraction.adjoint {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) : IsCommutingContraction (fun i ↦ (T i)†) :=
  ⟨fun i ↦ by simpa only [ContinuousLinearMap.adjoint.norm_map] using hT.1 i,
   fun i j ↦ by rw [← adjoint_comp, hT.2 j i, adjoint_comp]⟩

/-- A family `T : ι → H →L[𝕜] H` is **doubly commuting** if it commutes pairwise and
`(T j)† ∘L T i = T i ∘L (T j)†` whenever `i ≠ j`. -/
def IsDoublyCommuting {ι : Type*} (T : ι → H →L[𝕜] H) : Prop :=
  (∀ i j, T i ∘L T j = T j ∘L T i) ∧ ∀ i j, i ≠ j → (T j)† ∘L T i = T i ∘L (T j)†

theorem isDoublyCommuting_iff {ι : Type*} {T : ι → H →L[𝕜] H} :
    IsDoublyCommuting T ↔
      (∀ i j, T i ∘L T j = T j ∘L T i) ∧ ∀ i j, i ≠ j → (T j)† ∘L T i = T i ∘L (T j)† := Iff.rfl

/-- Conjugation by a linear isometric equivalence preserves `IsDoublyCommuting`. -/
theorem IsDoublyCommuting.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsDoublyCommuting T) : IsDoublyCommuting (fun i ↦ e.conjStarAlgEquiv (T i)) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · change e.conjStarAlgEquiv (T i) * e.conjStarAlgEquiv (T j) =
      e.conjStarAlgEquiv (T j) * e.conjStarAlgEquiv (T i)
    rw [← map_mul, ← map_mul]; exact congrArg e.conjStarAlgEquiv (hT.1 i j)
  · change star (e.conjStarAlgEquiv (T j)) * e.conjStarAlgEquiv (T i) =
      e.conjStarAlgEquiv (T i) * star (e.conjStarAlgEquiv (T j))
    rw [← map_star, ← map_mul, ← map_mul]; exact congrArg e.conjStarAlgEquiv (hT.2 i j hij)

/-- A family `T : ι → H →L[𝕜] H` is **pure** (`C_{·0}`) if `((T i)† ^ n) x → 0` as `n → ∞` for
every `i : ι` and every `x : H`. -/
def IsPure {ι : Type*} (T : ι → H →L[𝕜] H) : Prop :=
  ∀ i x, Tendsto (fun n ↦ ((T i)† ^ n) x) atTop (𝓝 0)

theorem isPure_iff {ι : Type*} {T : ι → H →L[𝕜] H} :
    IsPure T ↔ ∀ i x, Tendsto (fun n ↦ ((T i)† ^ n) x) atTop (𝓝 0) := Iff.rfl

/-- Conjugation by a linear isometric equivalence preserves `IsPure`. -/
theorem IsPure.conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} {T : ι → H →L[𝕜] H} (hT : IsPure T) :
    IsPure (fun i ↦ e.conjStarAlgEquiv (T i)) := fun i x ↦ by
  have heq : (fun n ↦ (((e.conjStarAlgEquiv (T i))† ^ n) x)) =
      fun n ↦ e (((T i)† ^ n) (e.symm x)) := by
    ext n; change ((star (e.conjStarAlgEquiv (T i))) ^ n) x = e (((T i)† ^ n) (e.symm x))
    rw [← map_star, ← map_pow]; rfl
  rw [heq]
  simpa only [Function.comp_def, map_zero] using (e.continuous.tendsto 0).comp (hT i (e.symm x))

end CompleteDefs

/-- The **monomial operator** `T^α = ∏_{i ∈ supp(α)} (T i)^(α i)` associated to a family
`T : ι → H →L[𝕜] H` and a finitely supported multi-index `α : ι →₀ ℕ`. -/
noncomputable def monomialOp {ι : Type*} (T : ι → H →L[𝕜] H) (α : ι →₀ ℕ) : H →L[𝕜] H := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  exact ((α.support.sort (· ≤ ·)).map fun i ↦ T i ^ α i).prod

@[simp]
theorem monomialOp_zero {ι : Type*} (T : ι → H →L[𝕜] H) : monomialOp T 0 = 1 := by
  classical unfold monomialOp; simp

@[simp]
theorem monomialOp_single {ι : Type*} (T : ι → H →L[𝕜] H) (i : ι) (n : ℕ) :
    monomialOp T (Finsupp.single i n) = T i ^ n := by
  classical by_cases hn : n = 0
  · subst hn; simp
  · unfold monomialOp; simp [Finsupp.support_single i hn]

theorem monomialOp_single_one {ι : Type*} (T : ι → H →L[𝕜] H) (i : ι) :
    monomialOp T (Finsupp.single i 1) = T i := by simp

/-- Conjugating a family by a linear isometric equivalence conjugates `monomialOp`. -/
theorem monomialOp_conj [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*}
    (T : ι → H →L[𝕜] H) (α : ι →₀ ℕ) :
    monomialOp (fun i ↦ e.conjStarAlgEquiv (T i)) α = e.conjStarAlgEquiv (monomialOp T α) := by
  classical
  unfold monomialOp; dsimp only; rw [map_list_prod, List.map_map]; congr 1
  exact List.map_congr_left fun i _ ↦ (map_pow e.conjStarAlgEquiv (T i) (α i)).symm

private lemma monomialOp_eq_noncommProd {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (α : ι →₀ ℕ) {s : Finset ι} (hs : α.support ⊆ s) :
    monomialOp T α = s.noncommProd (fun i ↦ T i ^ α i)
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j)) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hpw : ∀ {t : Finset ι}, (t : Set ι).Pairwise fun i j ↦ Commute (T i ^ α i) (T j ^ α j) :=
    fun {_} i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j)
  have h1 : monomialOp T α = α.support.noncommProd (fun i ↦ T i ^ α i) hpw := by
    unfold monomialOp
    rw [← Finset.noncommProd_toFinset (α.support.sort (· ≤ ·)) (fun i ↦ T i ^ α i)
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j))
      (Finset.sort_nodup α.support (· ≤ ·))]
    exact Finset.noncommProd_congr (by ext x; simp) (fun _ _ ↦ rfl) _
  rw [h1]
  have hrest : (s \ α.support).noncommProd (fun i ↦ T i ^ α i) hpw = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi ↦ by
      rw [Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hi).2, pow_zero]).trans (one_pow _)
  have hsplit := Finset.noncommProd_union_of_disjoint (s := α.support) (t := s \ α.support)
    Finset.disjoint_sdiff (fun i ↦ T i ^ α i)
    (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j))
  rw [hrest, mul_one] at hsplit
  exact ((Finset.noncommProd_congr (Finset.union_sdiff_of_subset hs) (fun _ _ ↦ rfl) _).symm.trans
    hsplit).symm

/-- For a commuting family `T`, `monomialOp T` is a monoid homomorphism on `ι →₀ ℕ`. -/
theorem monomialOp_add {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (α β : ι →₀ ℕ) :
    monomialOp T (α + β) = monomialOp T α ∘L monomialOp T β := by
  classical
  let s : Finset ι := α.support ∪ β.support
  rw [monomialOp_eq_noncommProd hcomm (α + β) (s := s) Finsupp.support_add,
    monomialOp_eq_noncommProd hcomm α (s := s) Finset.subset_union_left,
    monomialOp_eq_noncommProd hcomm β (s := s) Finset.subset_union_right]
  exact (Finset.noncommProd_congr rfl (fun i _ ↦ pow_add (T i) (α i) (β i)) _).trans
    (Finset.noncommProd_mul_distrib (s := s) (fun i ↦ T i ^ α i) (fun i ↦ T i ^ β i)
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (α i) (α j))
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (β i) (β j))
      (fun i _ j _ _ ↦ (show Commute (T i) (T j) from hcomm i j).pow_pow (β i) (α j)))

/-- For a commuting family `T`, monomial operators commute pairwise. -/
theorem monomialOp_comm {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (α β : ι →₀ ℕ) :
    monomialOp T α ∘L monomialOp T β = monomialOp T β ∘L monomialOp T α := by
  rw [← monomialOp_add hcomm, add_comm, monomialOp_add hcomm]

/-- For a commuting family `T`, `(monomialOp T α)† = monomialOp (fun i ↦ (T i)†) α`. -/
theorem adjoint_monomialOp [CompleteSpace H] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (α : ι →₀ ℕ) :
    (monomialOp T α)† = monomialOp (fun i ↦ (T i)†) α := by
  classical
  have hcomm_adj : ∀ i j, (T i)† ∘L (T j)† = (T j)† ∘L (T i)† := fun i j ↦ by
    rw [← adjoint_comp, hcomm j i, adjoint_comp]
  induction α using Finsupp.induction with
  | zero => rw [monomialOp_zero, monomialOp_zero, adjoint_one_eq]
  | single_add i n α _ _ ih =>
    rw [monomialOp_add hcomm, adjoint_comp, ih, monomialOp_single, monomialOp_add hcomm_adj,
      monomialOp_comm hcomm_adj, monomialOp_single, adjoint_pow_eq]

/-- Every monomial of a commuting contraction family is a contraction. -/
theorem norm_monomialOp_le_one {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (α : ι →₀ ℕ) : ‖monomialOp T α‖ ≤ 1 := by
  classical
  induction α using Finsupp.induction with
  | zero => rw [monomialOp_zero]; exact norm_id_le
  | single_add i n α _ _ ih =>
    rw [monomialOp_add hT.2, monomialOp_single]
    exact (opNorm_comp_le _ _).trans (by
      nlinarith [norm_pow_le_one (hT.1 i) n, norm_nonneg (T i ^ n), norm_nonneg (monomialOp T α)])

/-- Every monomial of a commuting family of isometries is an isometry. -/
theorem isometry_monomialOp {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) (hiso : ∀ i, Isometry (T i)) (α : ι →₀ ℕ) :
    Isometry (monomialOp T α) := by
  classical
  induction α using Finsupp.induction with
  | zero => rw [monomialOp_zero]; exact isometry_id
  | single_add i n α _ _ ih =>
    rw [monomialOp_add hcomm, monomialOp_single]; exact (isometry_pow (hiso i) n).comp ih

/-- For a doubly commuting family `T`, `(monomialOp T α)†` commutes with `monomialOp T β`
whenever `α ⊓ β = 0`. -/
theorem monomialOp_comm_adjoint_of_disjoint [CompleteSpace H] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hT : IsDoublyCommuting T) {α β : ι →₀ ℕ} (hdisj : α ⊓ β = 0) :
    (monomialOp T α)† ∘L monomialOp T β = monomialOp T β ∘L (monomialOp T α)† := by
  classical
  have hstep : ∀ (i : ι) (n : ℕ) (γ : ι →₀ ℕ), γ i = 0 →
      ((T i)† ^ n) ∘L monomialOp T γ = monomialOp T γ ∘L ((T i)† ^ n) := fun i n γ hγi ↦ by
    induction γ using Finsupp.induction with
    | zero => rw [monomialOp_zero, comp_one_eq, one_comp_eq]
    | single_add j m γ hj hm ih =>
      have hij : i ≠ j := by
        rintro rfl
        have h0 : (Finsupp.single i m + γ) i = m := by simp [Finsupp.notMem_support_iff.mp hj]
        exact hm (h0.symm.trans hγi)
      have hγi' : γ i = 0 := by
        rwa [add_apply, Finsupp.single_eq_of_ne hij, zero_add] at hγi
      have hs : ((T i)† ^ n) ∘L (T j ^ m) = (T j ^ m) ∘L ((T i)† ^ n) :=
        (show Commute ((T i)†) (T j) from hT.2 j i hij.symm).pow_pow n m
      rw [monomialOp_add hT.1, monomialOp_single, ← comp_assoc, hs, comp_assoc, ih hγi',
        ← comp_assoc]
  rw [adjoint_monomialOp hT.1]
  have hcomm_adj : ∀ i j, (T i)† ∘L (T j)† = (T j)† ∘L (T i)† := fun i j ↦ by
    rw [← adjoint_comp, hT.1 j i, adjoint_comp]
  induction α using Finsupp.induction with
  | zero => rw [monomialOp_zero, one_comp_eq, comp_one_eq]
  | single_add i n α hi hm ih =>
    have hβi : β i = 0 := by
      have h0 : ((Finsupp.single i n + α) ⊓ β) i = 0 := by rw [hdisj]; rfl
      simp only [Finsupp.inf_apply, add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp hi, add_zero] at h0; omega
    have hdisj' : α ⊓ β = 0 := by
      ext j; have h0 : ((Finsupp.single i n + α) ⊓ β) j = 0 := by rw [hdisj]; rfl
      simp only [Finsupp.inf_apply, add_apply, FunLike.coe_zero, Pi.zero_apply] at h0 ⊢
      omega
    rw [monomialOp_add hcomm_adj, monomialOp_single, comp_assoc, ih hdisj', ← comp_assoc,
      hstep i n β hβi, comp_assoc]

/-- The **subset product** `T_G = ∏_{i ∈ G} T i` for a finite subset `G : Finset ι`. -/
noncomputable def subsetOp {ι : Type*} (T : ι → H →L[𝕜] H) (G : Finset ι) : H →L[𝕜] H :=
  monomialOp T (∑ i ∈ G, Finsupp.single i 1)

theorem subsetOp_def {ι : Type*} (T : ι → H →L[𝕜] H) (G : Finset ι) :
    subsetOp T G = monomialOp T (∑ i ∈ G, Finsupp.single i 1) := by rfl

@[simp]
theorem subsetOp_empty {ι : Type*} (T : ι → H →L[𝕜] H) : subsetOp T ∅ = 1 := by
  simp [subsetOp_def]

@[simp]
theorem subsetOp_singleton {ι : Type*} (T : ι → H →L[𝕜] H) (i : ι) : subsetOp T {i} = T i := by
  simp [subsetOp_def]

/-- Inserting a fresh index `j ∉ G` into `subsetOp T` multiplies on the left by `T j`. -/
theorem subsetOp_insert {ι : Type*} [DecidableEq ι] {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i j, T i ∘L T j = T j ∘L T i) {G : Finset ι} {j : ι} (hj : j ∉ G) :
    subsetOp T (insert j G) = T j ∘L subsetOp T G := by
  rw [subsetOp_def, Finset.sum_insert hj, monomialOp_add hcomm, monomialOp_single_one, subsetOp_def]

/-- Conjugating a family by a linear isometric equivalence conjugates `subsetOp`. -/
theorem subsetOp_conj [CompleteSpace H] {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*}
    (T : ι → H →L[𝕜] H) (G : Finset ι) :
    subsetOp (fun i ↦ e.conjStarAlgEquiv (T i)) G = e.conjStarAlgEquiv (subsetOp T G) :=
  monomialOp_conj e T _

section BrehmerDefect
variable [CompleteSpace H]

/-- The **finite Brehmer defect operator**
`Δ_F(T) = ∑_{G ⊆ F} (-1)^{|G|} T_G T_G†` associated to `T : ι → H →L[𝕜] H` and `F : Finset ι`. -/
noncomputable def brehmerDefect {ι : Type*} (T : ι → H →L[𝕜] H) (F : Finset ι) : H →L[𝕜] H :=
  ∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • (subsetOp T G ∘L (subsetOp T G)†)

theorem brehmerDefect_def {ι : Type*} (T : ι → H →L[𝕜] H) (F : Finset ι) :
    brehmerDefect T F =
      ∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • (subsetOp T G ∘L (subsetOp T G)†) := by rfl

@[simp]
theorem brehmerDefect_empty {ι : Type*} (T : ι → H →L[𝕜] H) : brehmerDefect T ∅ = 1 := by
  rw [brehmerDefect_def]; simp [one_comp_eq]

@[simp]
theorem brehmerDefect_singleton {ι : Type*} (T : ι → H →L[𝕜] H) (i : ι) :
    brehmerDefect T {i} = 1 - T i ∘L (T i)† := by
  classical
  have hps : ({i} : Finset ι).powerset = {∅, {i}} := by ext s; simp [Finset.subset_singleton_iff]
  rw [brehmerDefect_def, hps, Finset.sum_pair (Finset.singleton_nonempty i).ne_empty.symm]
  simp [one_comp_eq, sub_eq_add_neg]

private lemma insert_injOn_powerset {ι : Type*} [DecidableEq ι] {F : Finset ι} {j : ι}
    (hj : j ∉ F) : Set.InjOn (insert j) (F.powerset : Set (Finset ι)) := fun G₁ hG₁ G₂ hG₂ h ↦ by
  have := congrArg (fun s : Finset ι ↦ s.erase j) h
  simpa [Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp hG₁ h')),
    Finset.erase_insert (fun h' ↦ hj (Finset.mem_powerset.mp hG₂ h'))] using this

private lemma disjoint_powerset_image_insert {ι : Type*} [DecidableEq ι] {F : Finset ι} {j : ι}
    (hj : j ∉ F) : Disjoint F.powerset (F.powerset.image (insert j)) := by
  rw [Finset.disjoint_left]; rintro G hG himg
  rcases Finset.mem_image.mp himg with ⟨G', _, rfl⟩
  exact hj (Finset.mem_powerset.mp hG (Finset.mem_insert_self j G'))

/-- Fundamental recursion: `Δ_{F ∪ {j}}(T) = Δ_F(T) - T_j Δ_F(T) T_j†` for `j ∉ F`. -/
theorem brehmerDefect_insert {ι : Type*} [DecidableEq ι] {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) {F : Finset ι} {j : ι} (hj : j ∉ F) :
    brehmerDefect T (insert j F) = brehmerDefect T F - T j ∘L brehmerDefect T F ∘L (T j)† := by
  rw [brehmerDefect_def, Finset.powerset_insert, Finset.sum_union
    (disjoint_powerset_image_insert hj), Finset.sum_image (insert_injOn_powerset hj),
    ← brehmerDefect_def, sub_eq_add_neg]; congr 1
  rw [brehmerDefect_def]
  change ∑ G ∈ F.powerset, ((-1 : 𝕜) ^ (insert j G).card) •
      (subsetOp T (insert j G) * (subsetOp T (insert j G))†) =
    -(T j * (∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • (subsetOp T G * (subsetOp T G)†)) * (T j)†)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun G hG ↦ ?_
  have hjG : j ∉ G := fun h ↦ hj (Finset.mem_powerset.mp hG h)
  rw [Finset.card_insert_of_notMem hjG, pow_succ, mul_neg_one, neg_smul,
    subsetOp_insert hcomm hjG, adjoint_comp]
  change -((-1 : 𝕜) ^ G.card • ((T j * subsetOp T G) * ((subsetOp T G)† * (T j)†))) =
    -(T j * ((-1 : 𝕜) ^ G.card • (subsetOp T G * (subsetOp T G)†)) * (T j)†)
  rw [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, mul_assoc]

/-- Every finite Brehmer defect operator is self-adjoint. -/
theorem isSelfAdjoint_brehmerDefect {ι : Type*} (T : ι → H →L[𝕜] H) (F : Finset ι) :
    IsSelfAdjoint (brehmerDefect T F) := by
  rw [brehmerDefect_def, IsSelfAdjoint, star_sum]
  refine Finset.sum_congr rfl fun G _ ↦
    (show IsSelfAdjoint ((-1 : 𝕜) ^ G.card) by
      rw [IsSelfAdjoint, star_pow, star_neg, star_one]).smul
      (isPositive_self_comp_adjoint (subsetOp T G)).isSelfAdjoint

/-- Conjugating a family by a linear isometric equivalence conjugates `brehmerDefect`. -/
theorem brehmerDefect_conj {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (T : ι → H →L[𝕜] H) (F : Finset ι) :
    brehmerDefect (fun i ↦ e.conjStarAlgEquiv (T i)) F =
      e.conjStarAlgEquiv (brehmerDefect T F) := by
  rw [brehmerDefect_def, brehmerDefect_def, map_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [map_smul, subsetOp_conj]
  change ((-1 : 𝕜) ^ G.card) • (e.conjStarAlgEquiv (subsetOp T G) *
      star (e.conjStarAlgEquiv (subsetOp T G))) =
    ((-1 : 𝕜) ^ G.card) • e.conjStarAlgEquiv (subsetOp T G * star (subsetOp T G))
  rw [← map_star, ← map_mul]

/-- A family `T : ι → H →L[𝕜] H` satisfies **Brehmer positivity** if `0 ≤ brehmerDefect T F`
for every finite subset `F : Finset ι`. -/
def IsBrehmerPositive {ι : Type*} (T : ι → H →L[𝕜] H) : Prop :=
  ∀ F : Finset ι, 0 ≤ brehmerDefect T F

theorem isBrehmerPositive_iff {ι : Type*} {T : ι → H →L[𝕜] H} :
    IsBrehmerPositive T ↔ ∀ F : Finset ι, 0 ≤ brehmerDefect T F := Iff.rfl

/-- For a commuting family satisfying Brehmer positivity, `F ↦ brehmerDefect T F` is antitone. -/
theorem IsBrehmerPositive.antitone {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) (hB : IsBrehmerPositive T) :
    Antitone (brehmerDefect T) := by
  classical
  intro F₁ F₂ hsub
  have hstep : ∀ G : Finset ι, Disjoint F₁ G → brehmerDefect T (F₁ ∪ G) ≤ brehmerDefect T F₁ := by
    intro G; induction G using Finset.induction with
    | empty => intro _; simp
    | insert j G hj ih =>
      intro hdisj
      have hjF₁ : j ∉ F₁ := fun h ↦ (Finset.disjoint_left.mp hdisj h) (Finset.mem_insert_self j G)
      have hjU : j ∉ F₁ ∪ G := by simp [hj, hjF₁]
      rw [Finset.union_insert, brehmerDefect_insert hcomm hjU]
      exact (sub_le_self _ (nonneg_iff_isPositive.mpr
        ((nonneg_iff_isPositive.mp (hB (F₁ ∪ G))).conj_adjoint (T j)))).trans
        (ih (hdisj.mono_right (Finset.subset_insert j G)))
  simpa only [Finset.union_sdiff_of_subset hsub] using hstep (F₂ \ F₁) Finset.disjoint_sdiff

/-- Every finite Brehmer defect of a commuting Brehmer-positive family is bounded above by `1`. -/
theorem IsBrehmerPositive.le_one {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) (hB : IsBrehmerPositive T) (F : Finset ι) :
    brehmerDefect T F ≤ 1 := by
  simpa only [brehmerDefect_empty] using hB.antitone hcomm (Finset.empty_subset F)

private lemma isBrehmerPositive_conj_mp {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*}
    {T : ι → H →L[𝕜] H} (hT : IsBrehmerPositive T) :
    IsBrehmerPositive (fun i ↦ e.conjStarAlgEquiv (T i)) := fun F ↦ by
  rw [brehmerDefect_conj, LinearIsometryEquiv.conjStarAlgEquiv_apply, nonneg_iff_isPositive]
  simpa only [LinearIsometryEquiv.adjoint_eq_symm] using
    (nonneg_iff_isPositive.mp (hT F)).conj_adjoint (e : H →L[𝕜] H')

/-- Conjugating a family by a linear isometric equivalence preserves `IsBrehmerPositive`. -/
theorem isBrehmerPositive_congr {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H'] (e : H ≃ₗᵢ[𝕜] H') {ι : Type*} (T : ι → H →L[𝕜] H) :
    IsBrehmerPositive (fun i ↦ e.conjStarAlgEquiv (T i)) ↔ IsBrehmerPositive T :=
  ⟨fun h ↦ by convert isBrehmerPositive_conj_mp e.symm h using 1; ext i x; simp,
   isBrehmerPositive_conj_mp e⟩

section CommuteNonneg
attribute [local instance] realAlgebra realIsScalarTower
private lemma isPositive_comp_of_commute {A B : H →L[𝕜] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomm : A ∘L B = B ∘L A) : 0 ≤ A ∘L B := Commute.mul_nonneg hA hB hcomm
end CommuteNonneg

private lemma one_sub_self_comp_adjoint_nonneg {A : H →L[𝕜] H} (hA : ‖A‖ ≤ 1) :
    0 ≤ 1 - A ∘L A† := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨(IsSelfAdjoint.one (R := H →L[𝕜] H)).sub
    (isPositive_self_comp_adjoint A).isSelfAdjoint, fun x ↦ ?_⟩
  have hsub : ⟪(1 - A ∘L A†) x, x⟫_𝕜 = ⟪x, x⟫_𝕜 - ⟪(A†) x, (A†) x⟫_𝕜 := by
    rw [sub_apply, one_apply_eq_self, comp_apply, inner_sub_left, adjoint_inner_right]
  rw [reApplyInnerSelf_apply, hsub, map_sub, ← norm_sq_eq_re_inner (𝕜 := 𝕜),
    ← norm_sq_eq_re_inner (𝕜 := 𝕜)]
  have hle : ‖(A†) x‖ ≤ 1 * ‖x‖ := A†.le_of_opNorm_le
    (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hA) x
  nlinarith [norm_nonneg ((A†) x), norm_nonneg x]

/-- For a doubly commuting family `T`, `brehmerDefect T (insert j F)` factors as
`(1 - T j ∘L (T j)†) ∘L brehmerDefect T F` whenever `j ∉ F`. -/
theorem brehmerDefect_insert_of_isDoublyCommuting {ι : Type*} [DecidableEq ι]
    {T : ι → H →L[𝕜] H} (hT : IsDoublyCommuting T) {F : Finset ι} {j : ι} (hj : j ∉ F) :
    brehmerDefect T (insert j F) = (1 - T j ∘L (T j)†) ∘L brehmerDefect T F := by
  rw [brehmerDefect_insert hT.1 hj, sub_comp, one_comp_eq]
  have hcomm_adj : (T j)† ∘L brehmerDefect T F = brehmerDefect T F ∘L (T j)† := by
    rw [brehmerDefect_def]
    change (T j)† * (∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • (subsetOp T G * (subsetOp T G)†)) =
      (∑ G ∈ F.powerset, ((-1 : 𝕜) ^ G.card) • (subsetOp T G * (subsetOp T G)†)) * (T j)†
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]; congr 1
    have hjG : j ∉ G := fun h ↦ hj (Finset.mem_powerset.mp hG h)
    have hdisj : Finsupp.single j 1 ⊓ (∑ i ∈ G, Finsupp.single i 1) = 0 := by
      ext k; simp only [Finsupp.inf_apply, FunLike.coe_zero, Pi.zero_apply]
      by_cases hkj : k = j
      · subst hkj
        have hz : (∑ i ∈ G, Finsupp.single i 1) k = 0 := by
          change FunLike.evalAddMonoidHom (ι →₀ ℕ) k (∑ i ∈ G, Finsupp.single i 1) = 0
          rw [map_sum]
          exact Finset.sum_eq_zero fun i hi ↦
            Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi hjG).symm
        simp [hz]
      · simp [Finsupp.single_apply, Ne.symm hkj]
    have hc1 : (T j)† ∘L subsetOp T G = subsetOp T G ∘L (T j)† := by
      simpa only [monomialOp_single_one, subsetOp_def] using
        monomialOp_comm_adjoint_of_disjoint hT hdisj
    have hc2 : (T j)† ∘L (subsetOp T G)† = (subsetOp T G)† ∘L (T j)† := by
      rw [← adjoint_comp, ← adjoint_comp, subsetOp_def, ← monomialOp_single_one T j,
        monomialOp_comm hT.1]
    change (T j)† ∘L (subsetOp T G ∘L (subsetOp T G)†) =
      (subsetOp T G ∘L (subsetOp T G)†) ∘L (T j)†
    rw [← comp_assoc, hc1, comp_assoc, hc2, ← comp_assoc]
  rw [comp_assoc, hcomm_adj, ← comp_assoc]

/-- Every doubly commuting family of contractions satisfies Brehmer positivity. -/
theorem IsBrehmerPositive.of_isDoublyCommuting {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcontr : ∀ i, ‖T i‖ ≤ 1) (hdc : IsDoublyCommuting T) : IsBrehmerPositive T := by
  classical
  intro F; induction F using Finset.induction with
  | empty => rw [brehmerDefect_empty]; exact nonneg_iff_isPositive.mpr isPositive_one
  | insert j F hj ih =>
    rw [brehmerDefect_insert_of_isDoublyCommuting hdc hj]
    have hstar : ((1 - T j ∘L (T j)†) ∘L brehmerDefect T F)† =
        (1 - T j ∘L (T j)†) ∘L brehmerDefect T F := by
      rw [← brehmerDefect_insert_of_isDoublyCommuting hdc hj]
      exact (isSelfAdjoint_brehmerDefect T (insert j F)).adjoint_eq
    rw [adjoint_comp, ((IsSelfAdjoint.one (R := H →L[𝕜] H)).sub
      (isPositive_self_comp_adjoint (T j)).isSelfAdjoint).adjoint_eq,
      (isSelfAdjoint_brehmerDefect T F).adjoint_eq] at hstar
    exact isPositive_comp_of_commute (one_sub_self_comp_adjoint_nonneg (hcontr j)) ih hstar.symm

end BrehmerDefect
end BasicDefs

section Dilations

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]

/-- A dilation `(j, V)` is **minimal** if the closed linear span of
`{monomialOp V α (j h) | α, h}` is all of `K`. -/
def IsMinimalDilation {ι : Type*} (j : H →ₗᵢ[𝕜] K) (V : ι → K →L[𝕜] K) : Prop :=
  (Submodule.span 𝕜 {k : K | ∃ (α : ι →₀ ℕ) (h : H),
    monomialOp V α (j h) = k}).topologicalClosure = ⊤

theorem isMinimalDilation_iff {ι : Type*} {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} :
    IsMinimalDilation j V ↔
      (Submodule.span 𝕜 {k : K | ∃ (α : ι →₀ ℕ) (h : H),
        monomialOp V α (j h) = k}).topologicalClosure = ⊤ :=
  Iff.rfl

variable [CompleteSpace H] [CompleteSpace K]

/-- A commuting family of isometries `V` on `K` with a linear isometry `j : H →ₗᵢ[𝕜] K` is an
**isometric dilation** of `T` if `(monomialOp V α).compression j.toContinuousLinearMap =
monomialOp T α` for every `α : ι →₀ ℕ`. -/
def IsIsometricDilation {ι : Type*} (T : ι → H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) : Prop :=
  (∀ i, Isometry (V i)) ∧ (∀ i₁ i₂, V i₁ ∘L V i₂ = V i₂ ∘L V i₁) ∧
    ∀ α : ι →₀ ℕ, (monomialOp V α).compression j.toContinuousLinearMap = monomialOp T α

theorem isIsometricDilation_iff {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K}
    {V : ι → K →L[𝕜] K} :
    IsIsometricDilation T j V ↔
      (∀ i, Isometry (V i)) ∧ (∀ i₁ i₂, V i₁ ∘L V i₂ = V i₂ ∘L V i₁) ∧
        ∀ α : ι →₀ ℕ, (monomialOp V α).compression j.toContinuousLinearMap = monomialOp T α :=
  Iff.rfl

/-- An isometric dilation `(j, V)` of `T` is **$*$-regular** if for all `α, β : ι →₀ ℕ` with
`α ⊓ β = 0`, `((monomialOp V α)† ∘L monomialOp V β).compression j.toContinuousLinearMap =
monomialOp T β ∘L (monomialOp T α)†`. -/
def IsStarRegularDilation {ι : Type*} (T : ι → H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) : Prop :=
  IsIsometricDilation T j V ∧
    ∀ α β : ι →₀ ℕ, α ⊓ β = 0 →
      ((monomialOp V α)† ∘L monomialOp V β).compression j.toContinuousLinearMap =
        monomialOp T β ∘L (monomialOp T α)†

theorem isStarRegularDilation_iff {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K}
    {V : ι → K →L[𝕜] K} :
    IsStarRegularDilation T j V ↔
      IsIsometricDilation T j V ∧
        ∀ α β : ι →₀ ℕ, α ⊓ β = 0 →
          ((monomialOp V α)† ∘L monomialOp V β).compression j.toContinuousLinearMap =
            monomialOp T β ∘L (monomialOp T α)† :=
  Iff.rfl

/-- A **minimal isometric dilation** of `T`. -/
def IsMinimalIsometricDilation {ι : Type*} (T : ι → H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) : Prop :=
  IsIsometricDilation T j V ∧ IsMinimalDilation j V

theorem isMinimalIsometricDilation_iff {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K}
    {V : ι → K →L[𝕜] K} :
    IsMinimalIsometricDilation T j V ↔ IsIsometricDilation T j V ∧ IsMinimalDilation j V :=
  Iff.rfl

/-- A **minimal $*$-regular isometric dilation** of `T`. -/
def IsMinimalStarRegularDilation {ι : Type*} (T : ι → H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) : Prop :=
  IsStarRegularDilation T j V ∧ IsMinimalDilation j V

theorem isMinimalStarRegularDilation_iff {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K}
    {V : ι → K →L[𝕜] K} :
    IsMinimalStarRegularDilation T j V ↔ IsStarRegularDilation T j V ∧ IsMinimalDilation j V :=
  Iff.rfl

/-- A **minimal doubly commuting isometric dilation** of `T`. -/
def IsMinimalDoublyCommutingDilation {ι : Type*} (T : ι → H →L[𝕜] H) (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) : Prop :=
  IsIsometricDilation T j V ∧ IsDoublyCommuting V ∧ IsMinimalDilation j V

theorem isMinimalDoublyCommutingDilation_iff {ι : Type*} {T : ι → H →L[𝕜] H}
    {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} :
    IsMinimalDoublyCommutingDilation T j V ↔
      IsIsometricDilation T j V ∧ IsDoublyCommuting V ∧ IsMinimalDilation j V :=
  Iff.rfl

omit [CompleteSpace H] [CompleteSpace K] in
private lemma eq_of_inner_monomialOp_eq {ι : Type*} {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hmin : IsMinimalDilation j V) {x y : K}
    (h : ∀ (α : ι →₀ ℕ) (h₀ : H), ⟪x, monomialOp V α (j h₀)⟫_𝕜 = ⟪y, monomialOp V α (j h₀)⟫_𝕜) :
    x = y := by
  have hsub : (Submodule.span 𝕜 {k : K | ∃ (α : ι →₀ ℕ) (h₀ : H),
      monomialOp V α (j h₀) = k} : Set K) ⊆ {z : K | ⟪x - y, z⟫_𝕜 = 0} := fun k hk ↦
    Submodule.span_induction
      (fun z hz ↦ by
        rcases hz with ⟨α, h₀, rfl⟩
        change ⟪x - y, _⟫_𝕜 = 0; rw [inner_sub_left, h α h₀, sub_self])
      (by change ⟪x - y, 0⟫_𝕜 = 0; simp)
      (fun u v _ _ hu hv ↦ by
        change ⟪x - y, u⟫_𝕜 = 0 at hu; change ⟪x - y, v⟫_𝕜 = 0 at hv
        change ⟪x - y, u + v⟫_𝕜 = 0; rw [inner_add_right, hu, hv, add_zero])
      (fun c u _ hu ↦ by
        change ⟪x - y, u⟫_𝕜 = 0 at hu
        change ⟪x - y, c • u⟫_𝕜 = 0; rw [inner_smul_right, hu, mul_zero]) hk
  have hmem : x - y ∈ closure (Submodule.span 𝕜 {k : K | ∃ (α : ι →₀ ℕ) (h₀ : H),
      monomialOp V α (j h₀) = k} : Set K) := by
    change x - y ∈ (Submodule.span 𝕜 _).topologicalClosure; rw [hmin]; trivial
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (closure_minimal hsub (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      hmem))

omit [CompleteSpace H] [CompleteSpace K] in
private lemma clm_eq_of_minimal {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace 𝕜 K']
    {ι : Type*} {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} (hmin : IsMinimalDilation j V)
    {A B : K →L[𝕜] K'} (h : ∀ α h₀, A (monomialOp V α (j h₀)) = B (monomialOp V α (j h₀))) :
    A = B := by
  have hsub : (Submodule.span 𝕜 {z : K | ∃ (α : ι →₀ ℕ) (h₀ : H),
      monomialOp V α (j h₀) = z} : Set K) ⊆ {z : K | A z = B z} := fun x hx ↦
    Submodule.span_induction
      (fun z hz ↦ by rcases hz with ⟨α, h₀, rfl⟩; exact h α h₀)
      (by change A 0 = B 0; simp)
      (fun u v _ _ hu hv ↦ by
        change A u = B u at hu; change A v = B v at hv; change A _ = B _; simp [hu, hv])
      (fun c u _ hu ↦ by
        change A u = B u at hu; change A _ = B _; simp [hu]) hx
  ext x
  have hx : x ∈ closure (Submodule.span 𝕜 {z : K | ∃ (α : ι →₀ ℕ) (h₀ : H),
      monomialOp V α (j h₀) = z} : Set K) := by
    change x ∈ (Submodule.span 𝕜 _).topologicalClosure; rw [hmin]; trivial
  exact closure_minimal hsub (isClosed_eq A.continuous B.continuous) hx

/-- **Automatic co-extension of minimal isometric dilations.** If `(j, V)` is a minimal isometric
dilation of a commuting family `T`, then `((V i)†) (j h) = j (((T i)†) h)` for all `i, h`. -/
theorem IsMinimalIsometricDilation.adjoint_apply_embed {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hV : IsMinimalIsometricDilation T j V) (i : ι) (h : H) :
    ((V i)†) (j h) = j (((T i)†) h) := by
  refine eq_of_inner_monomialOp_eq hV.2 fun α k ↦ ?_
  have h1 : ⟪((V i)†) (j h), monomialOp V α (j k)⟫_𝕜 =
      ⟪h, monomialOp T (Finsupp.single i 1 + α) k⟫_𝕜 := by
    rw [adjoint_inner_left, ← comp_apply, ← monomialOp_single_one V i, ← monomialOp_add hV.1.2.1,
      ← hV.1.2.2 (Finsupp.single i 1 + α), inner_compression_apply]; rfl
  have h2 : ⟪j (((T i)†) h), monomialOp V α (j k)⟫_𝕜 =
      ⟪h, monomialOp T (Finsupp.single i 1 + α) k⟫_𝕜 := by
    rw [monomialOp_add hcomm, monomialOp_single_one, comp_apply, ← adjoint_inner_left (T i),
      ← hV.1.2.2 α, inner_compression_apply]; rfl
  exact h1.trans h2.symm

/-- Monomial automatic co-extension: `((monomialOp V α)†) (j h) = j (((monomialOp T α)†) h)`. -/
theorem IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hV : IsMinimalIsometricDilation T j V) (α : ι →₀ ℕ) (h : H) :
    ((monomialOp V α)†) (j h) = j (((monomialOp T α)†) h) := by
  classical
  have hpow : ∀ (i : ι) (n : ℕ) (x : H), ((V i)† ^ n) (j x) = j (((T i)† ^ n) x) := by
    intro i n; induction n with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ_apply, pow_succ_apply, ih,
        IsMinimalIsometricDilation.adjoint_apply_embed hcomm hV i]
  induction α using Finsupp.induction generalizing h with
  | zero => simp
  | single_add i n α _ _ ih =>
    rw [monomialOp_add hV.1.2.1, monomialOp_add hcomm, adjoint_comp, adjoint_comp,
      comp_apply, comp_apply, monomialOp_single, monomialOp_single,
      adjoint_pow_eq, adjoint_pow_eq, hpow i n, ih]

end Dilations

section BrehmerTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **Sz.-Nagy–Brehmer Toeplitz kernel**
`K(α, β) = T^{α - α ⊓ β} ∘L (T^{β - α ⊓ β})†` on multi-indices `α, β : ι →₀ ℕ`. -/
noncomputable def brehmerKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} (T : ι → H →L[𝕜] H) (α β : ι →₀ ℕ) : H →L[𝕜] H :=
  monomialOp T (α - α ⊓ β) ∘L (monomialOp T (β - α ⊓ β))†

theorem brehmerKernel_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} (T : ι → H →L[𝕜] H) (α β : ι →₀ ℕ) :
    brehmerKernel T α β = monomialOp T (α - α ⊓ β) ∘L (monomialOp T (β - α ⊓ β))† := by rfl

@[simp]
theorem brehmerKernel_zero_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} (T : ι → H →L[𝕜] H) : brehmerKernel T 0 0 = 1 := by
  rw [brehmerKernel_def]; simp [one_comp_eq]

/-- The Sz.-Nagy–Brehmer kernel is Hermitian: `(brehmerKernel T α β)† = brehmerKernel T β α`. -/
theorem adjoint_brehmerKernel {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} (T : ι → H →L[𝕜] H) (α β : ι →₀ ℕ) :
    (brehmerKernel T α β)† = brehmerKernel T β α := by
  rw [brehmerKernel_def, brehmerKernel_def, adjoint_comp, adjoint_adjoint, inf_comm]

/-- The Sz.-Nagy–Brehmer kernel is Toeplitz (translation-invariant under right addition). -/
theorem brehmerKernel_add_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {ι : Type*} (T : ι → H →L[𝕜] H) (α β γ : ι →₀ ℕ) :
    brehmerKernel T (α + γ) (β + γ) = brehmerKernel T α β := by
  have hinf : (α + γ) ⊓ (β + γ) = α ⊓ β + γ := by ext i; simp
  have h1 : (α + γ) - (α ⊓ β + γ) = α - α ⊓ β := by
    ext i; simp only [Finsupp.tsub_apply, add_apply, Finsupp.inf_apply]; omega
  have h2 : (β + γ) - (α ⊓ β + γ) = β - α ⊓ β := by
    ext i; simp only [Finsupp.tsub_apply, add_apply, Finsupp.inf_apply]; omega
  rw [brehmerKernel_def, brehmerKernel_def, hinf, h1, h2]

private lemma monomialOp_adjoint_comp_self_cancel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {ι : Type*} {V : ι → H →L[𝕜] H}
    (hiso : ∀ i, Isometry (V i)) (hcomm : ∀ i₁ i₂, V i₁ ∘L V i₂ = V i₂ ∘L V i₁) (α β : ι →₀ ℕ) :
    (monomialOp V α)† ∘L monomialOp V β =
      (monomialOp V (α - α ⊓ β))† ∘L monomialOp V (β - α ⊓ β) := by
  set γ := α ⊓ β
  have hα : α = γ + (α - γ) := by ext i; simp [γ]
  have hβ : β = γ + (β - γ) := by ext i; simp [γ]
  have hVγ : (monomialOp V γ)† ∘L monomialOp V γ = 1 :=
    (isometry_iff_adjoint_comp_self _).mp (isometry_monomialOp hcomm hiso γ)
  conv_lhs => rw [hα, hβ]
  rw [monomialOp_add hcomm, monomialOp_add hcomm, adjoint_comp, comp_assoc,
    ← comp_assoc _ (monomialOp V γ), hVγ, one_comp_eq]

private lemma inner_monomialOp_eq_brehmerKernel {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hV : IsStarRegularDilation T j V) (α β : ι →₀ ℕ) (h₁ h₂ : H) :
    ⟪monomialOp V α (j h₁), monomialOp V β (j h₂)⟫_𝕜 = ⟪brehmerKernel T α β h₁, h₂⟫_𝕜 := by
  have hdisj : (β - α ⊓ β) ⊓ (α - α ⊓ β) = 0 := by ext i; simp; omega
  have h1 : ⟪monomialOp V α (j h₁), monomialOp V β (j h₂)⟫_𝕜 =
      ⟪((monomialOp V β)† ∘L monomialOp V α) (j h₁), j h₂⟫_𝕜 := by
    rw [comp_apply, adjoint_inner_left]
  rw [h1, monomialOp_adjoint_comp_self_cancel hV.1.1 hV.1.2.1 β α, inf_comm β α]
  have hc := hV.2 (β - α ⊓ β) (α - α ⊓ β) hdisj
  have h2 : ⟪ContinuousLinearMap.compression
      ((monomialOp V (β - α ⊓ β))† ∘L monomialOp V (α - α ⊓ β)) j.toContinuousLinearMap h₁,
      h₂⟫_𝕜 = ⟪((monomialOp V (β - α ⊓ β))† ∘L monomialOp V (α - α ⊓ β)) (j h₁), j h₂⟫_𝕜 := by
    rw [compression_apply, adjoint_inner_left]; rfl
  rw [← h2, hc, brehmerKernel_def]

/-- A minimal isometric dilation of a commuting family `T` is $*$-regular if and only if it is
doubly commuting. -/
theorem isMinimalStarRegularDilation_iff_isMinimalDoublyCommutingDilation {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K]
    [InnerProductSpace 𝕜 K] [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} :
    IsMinimalStarRegularDilation T j V ↔ IsMinimalDoublyCommutingDilation T j V := by
  constructor
  · rintro ⟨hSR, hmin⟩
    refine ⟨hSR.1, ⟨hSR.1.2.1, fun i k hik ↦ ?_⟩, hmin⟩
    have haux : ∀ (r : ι) (γ : ι →₀ ℕ) (h : H), γ r = 0 →
        ((V r)†) (monomialOp V γ (j h)) = monomialOp V γ (j (((T r)†) h)) := by
      intro r γ h hγr
      refine eq_of_inner_monomialOp_eq hmin fun μ g ↦ ?_
      rw [adjoint_inner_left, ← comp_apply, ← monomialOp_single_one V r,
        ← monomialOp_add hSR.1.2.1, inner_monomialOp_eq_brehmerKernel hSR,
        inner_monomialOp_eq_brehmerKernel hSR, brehmerKernel_def, brehmerKernel_def]
      have hinf : γ ⊓ (Finsupp.single r 1 + μ) = γ ⊓ μ := by
        ext x; by_cases hxr : x = r
        · subst hxr; simp [hγr]
        · simp [Finsupp.single_eq_of_ne hxr]
      have hsub : Finsupp.single r 1 + μ - γ ⊓ μ = Finsupp.single r 1 + (μ - γ ⊓ μ) := by
        ext x; by_cases hxr : x = r
        · subst hxr; simp [hγr]
        · simp [Finsupp.single_eq_of_ne hxr]
      rw [hinf, hsub, monomialOp_add hcomm, monomialOp_single_one, adjoint_comp]; rfl
    refine clm_eq_of_minimal hmin fun α h₁ ↦ eq_of_inner_monomialOp_eq hmin fun β h₂ ↦ ?_
    by_cases hαk : 0 < α k
    · have hα' : α = Finsupp.single k 1 + (α - Finsupp.single k 1) := by
        ext x; by_cases hxk : x = k
        · subst hxk; simp; omega
        · simp [Finsupp.single_eq_of_ne hxk]
      have hVk : (V k)† ∘L V k = 1 := (isometry_iff_adjoint_comp_self _).mp (hSR.1.1 k)
      have hstep : ((V k)† ∘L V i) (monomialOp V α (j h₁)) =
          (V i ∘L (V k)†) (monomialOp V α (j h₁)) := by
        conv_lhs => rw [hα']
        conv_rhs => rw [hα']
        rw [monomialOp_add hSR.1.2.1, monomialOp_single_one, ← comp_apply, ← comp_apply,
          ← comp_assoc, ← comp_assoc, comp_assoc ((V k)†), hSR.1.2.1 i k, ← comp_assoc, hVk,
          one_comp_eq, comp_assoc (V i), hVk, comp_one_eq]
      rw [hstep]
    · by_cases hβi : 0 < β i
      · have hβ' : β = Finsupp.single i 1 + (β - Finsupp.single i 1) := by
          ext x; by_cases hxi : x = i
          · subst hxi; simp; omega
          · simp [Finsupp.single_eq_of_ne hxi]
        have hVi : (V i)† ∘L V i = 1 := (isometry_iff_adjoint_comp_self _).mp (hSR.1.1 i)
        have hL : ⟪((V k)† ∘L V i) (monomialOp V α (j h₁)), monomialOp V β (j h₂)⟫_𝕜 =
            ⟪monomialOp V α (j h₁), V k (monomialOp V (β - Finsupp.single i 1) (j h₂))⟫_𝕜 := by
          conv_lhs => rw [hβ']
          rw [monomialOp_add hSR.1.2.1, monomialOp_single_one, comp_apply, adjoint_inner_left,
            comp_apply, ← comp_apply (g := V k), hSR.1.2.1 k i, comp_apply,
            ← adjoint_inner_left (V i), ← comp_apply (g := (V i)†), hVi, one_apply_eq_self]
        have hR : ⟪(V i ∘L (V k)†) (monomialOp V α (j h₁)), monomialOp V β (j h₂)⟫_𝕜 =
            ⟪monomialOp V α (j h₁), V k (monomialOp V (β - Finsupp.single i 1) (j h₂))⟫_𝕜 := by
          conv_lhs => rw [hβ']
          rw [monomialOp_add hSR.1.2.1, monomialOp_single_one, comp_apply, comp_apply,
            ← adjoint_inner_right (V i), ← comp_apply (g := (V i)†), hVi, one_apply_eq_self,
            adjoint_inner_left]
        exact hL.trans hR.symm
      · have hαk0 : α k = 0 := Nat.eq_zero_of_not_pos hαk
        have hβi0 : β i = 0 := Nat.eq_zero_of_not_pos hβi
        have hL : ⟪((V k)† ∘L V i) (monomialOp V α (j h₁)), monomialOp V β (j h₂)⟫_𝕜 =
            ⟪brehmerKernel T (Finsupp.single i 1 + α) (Finsupp.single k 1 + β) h₁, h₂⟫_𝕜 := by
          rw [comp_apply, adjoint_inner_left, ← comp_apply, ← monomialOp_single_one V i,
            ← monomialOp_add hSR.1.2.1, ← comp_apply, ← monomialOp_single_one V k,
            ← monomialOp_add hSR.1.2.1, inner_monomialOp_eq_brehmerKernel hSR]
        have hR : ⟪(V i ∘L (V k)†) (monomialOp V α (j h₁)), monomialOp V β (j h₂)⟫_𝕜 =
            ⟪brehmerKernel T α β (((T k)†) h₁), ((T i)†) h₂⟫_𝕜 := by
          rw [comp_apply, ← adjoint_inner_right (V i), haux k α h₁ hαk0, haux i β h₂ hβi0,
            inner_monomialOp_eq_brehmerKernel hSR]
        rw [hL, hR, brehmerKernel_def, brehmerKernel_def]
        have hinf : (Finsupp.single i 1 + α) ⊓ (Finsupp.single k 1 + β) = α ⊓ β := by
          ext x; by_cases hxi : x = i
          · subst hxi; simp [Finsupp.single_eq_of_ne hik, hβi0]
          · by_cases hxk : x = k
            · subst hxk; simp [Finsupp.single_eq_of_ne (Ne.symm hik), hαk0]
            · simp [Finsupp.single_eq_of_ne hxi, Finsupp.single_eq_of_ne hxk]
        have hsub1 : Finsupp.single i 1 + α - α ⊓ β = Finsupp.single i 1 + (α - α ⊓ β) := by
          ext x; by_cases hxi : x = i
          · subst hxi; simp [hβi0]
          · simp [Finsupp.single_eq_of_ne hxi]
        have hsub2 : Finsupp.single k 1 + β - α ⊓ β = Finsupp.single k 1 + (β - α ⊓ β) := by
          ext x; by_cases hxk : x = k
          · subst hxk; simp [hαk0]
          · simp [Finsupp.single_eq_of_ne hxk]
        rw [hinf, hsub1, hsub2, monomialOp_add hcomm, monomialOp_add hcomm,
          monomialOp_single_one, monomialOp_single_one, adjoint_comp, comp_apply, comp_apply,
          comp_apply, comp_apply]
        exact (adjoint_inner_right (T i) _ h₂).symm
  · rintro ⟨hIso, hDC, hmin⟩
    refine ⟨⟨hIso, fun α β hdisj ↦ ?_⟩, hmin⟩
    have hM : IsMinimalIsometricDilation T j V := ⟨hIso, hmin⟩
    rw [monomialOp_comm_adjoint_of_disjoint hDC hdisj]
    ext h
    rw [compression_apply, comp_apply]
    change ((j.toContinuousLinearMap)†) (monomialOp V β (((monomialOp V α)†) (j h))) = _
    rw [IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed hcomm hM α h]
    have hc := congr($(hIso.2.2 β) (((monomialOp T α)†) h))
    rwa [compression_apply] at hc

/-- Any commuting family admitting a minimal $*$-regular isometric dilation satisfies Brehmer
positivity. -/
theorem isBrehmerPositive_of_isMinimalStarRegularDilation {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hV : IsMinimalStarRegularDilation T j V) : IsBrehmerPositive T := by
  have hDC := (isMinimalStarRegularDilation_iff_isMinimalDoublyCommutingDilation hcomm).mp hV
  have hBV : IsBrehmerPositive V :=
    IsBrehmerPositive.of_isDoublyCommuting (fun i ↦ opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, (hDC.1.1 i).norm_map_of_map_zero (map_zero _)]) hDC.2.1
  have hM : IsMinimalIsometricDilation T j V := ⟨hDC.1, hDC.2.2⟩
  intro F
  have hcomp : brehmerDefect T F = (brehmerDefect V F).compression j.toContinuousLinearMap := by
    rw [brehmerDefect_def, brehmerDefect_def]; ext h
    simp only [compression_apply, sum_apply, smul_apply, map_sum, map_smul, comp_apply]
    refine Finset.sum_congr rfl fun G _ ↦ ?_; congr 1
    rw [subsetOp_def, subsetOp_def]
    change monomialOp T _ (((monomialOp T _)†) h) =
      ((j.toContinuousLinearMap)†) (monomialOp V _ (((monomialOp V _)†) (j h)))
    rw [IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed hcomm hM]
    have hc := congr($(hDC.1.2.2 (∑ i ∈ G, Finsupp.single i 1))
      (((monomialOp T (∑ i ∈ G, Finsupp.single i 1))†) h))
    rw [compression_apply] at hc
    exact hc.symm
  rw [hcomp, compression_def, nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp (hBV F)).adjoint_conj j.toContinuousLinearMap

private lemma sum_powerset_neg_one_pow_card {ι : Type*} [DecidableEq ι] (D : Finset ι) :
    ∑ G ∈ D.powerset, ((-1 : 𝕜) ^ G.card) = if D = ∅ then 1 else 0 := by
  induction D using Finset.induction with
  | empty => simp
  | insert a s ha _ =>
    rw [Finset.powerset_insert, Finset.sum_union (disjoint_powerset_image_insert ha),
      Finset.sum_image (insert_injOn_powerset ha)]
    have hneg : ∑ G ∈ s.powerset, ((-1 : 𝕜) ^ (insert a G).card) =
        -(∑ G ∈ s.powerset, ((-1 : 𝕜) ^ G.card)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun G hG ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hG h)),
        pow_succ, mul_neg_one]
    rw [hneg, add_neg_cancel, ite_eq_right (Finset.insert_nonempty a s).ne_empty]

private noncomputable def finsetIndicator {ι : Type*} (G : Finset ι) : ι →₀ ℕ :=
  ∑ i ∈ G, Finsupp.single i 1

private lemma finsetIndicator_apply {ι : Type*} [DecidableEq ι] (G : Finset ι) (x : ι) :
    finsetIndicator G x = if x ∈ G then 1 else 0 := by
  change FunLike.evalAddMonoidHom (ι →₀ ℕ) x (∑ i ∈ G, Finsupp.single i 1) = _
  rw [map_sum]; split_ifs with hx
  · exact Finset.sum_eq_single x (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
      (fun h ↦ absurd hx h) |>.trans Finsupp.single_eq_same
  · exact Finset.sum_eq_zero fun _ hb ↦ Finsupp.single_eq_of_ne (fun h ↦ hx (h ▸ hb))

private lemma sum_filter_powerset_swap {ι α : Type*} (F : Finset ι) (B : Finset α)
    (P : α → Prop) [DecidablePred P] (Q : α → ι → Prop) [∀ a, DecidablePred (Q a)]
    (f : α → Finset ι → 𝕜) :
    ∑ γ ∈ B.filter P, ∑ G ∈ (F.filter (Q γ)).powerset, f γ G =
      ∑ G ∈ F.powerset, ∑ γ ∈ B.filter (fun γ ↦ P γ ∧ ∀ i ∈ G, Q γ i), f γ G := by
  classical
  have h1 : ∀ γ, ∑ G ∈ (F.filter (Q γ)).powerset, f γ G =
      ∑ G ∈ F.powerset, if ∀ i ∈ G, Q γ i then f γ G else 0 := fun γ ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext G; simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h hi).1, fun i hi ↦ (h hi).2⟩,
      fun ⟨ha, hb⟩ i hi ↦ ⟨ha hi, hb i hi⟩⟩
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  by_cases hP : P γ <;> by_cases hQ : ∀ i ∈ G, Q γ i <;> simp [hP, hQ]

private lemma finset_box_mobius {ι : Type*} (F : Finset ι) (N : ℕ)
    (B : Finset (ι →₀ ℕ)) (hmemB : ∀ γ, γ ∈ B ↔ γ.support ⊆ F ∧ ∀ i ∈ F, γ i ≤ N)
    {α β : ι →₀ ℕ} (hα : α ∈ B) (hβ : β ∈ B) (φ : (ι →₀ ℕ) → 𝕜) :
    ∑ γ ∈ B.filter (fun γ ↦ α ⊔ β ≤ γ),
      ∑ G ∈ (F.filter fun i ↦ γ i < N).powerset,
        ((-1 : 𝕜) ^ G.card) * φ (γ + finsetIndicator G) = φ (α ⊔ β) := by
  classical
  have hsupB : α ⊔ β ∈ B := by
    have hαm := (hmemB α).mp hα; have hβm := (hmemB β).mp hβ
    refine (hmemB _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ max_le (hαm.2 x hx) (hβm.2 x hx)⟩
    rw [Finsupp.mem_support_iff, Finsupp.sup_apply] at hx
    rcases max_choice (α x) (β x) with h | h <;> rw [h] at hx
    · exact hαm.1 (Finsupp.mem_support_iff.mpr hx)
    · exact hβm.1 (Finsupp.mem_support_iff.mpr hx)
  rw [sum_filter_powerset_swap]
  have hshift : ∀ G ∈ F.powerset,
      ∑ γ ∈ B.filter (fun γ ↦ α ⊔ β ≤ γ ∧ ∀ i ∈ G, γ i < N),
        ((-1 : 𝕜) ^ G.card) * φ (γ + finsetIndicator G) =
      ∑ δ ∈ B.filter (fun δ ↦ α ⊔ β ≤ δ ∧ ∀ i ∈ G, (α ⊔ β) i < δ i),
        ((-1 : 𝕜) ^ G.card) * φ δ := fun G hGF ↦ by
    have hGF' := Finset.mem_powerset.mp hGF
    refine Finset.sum_bij (fun γ _ ↦ γ + finsetIndicator G) ?_ (fun _ _ _ _ h ↦ add_right_cancel h)
      ?_ (fun _ _ ↦ rfl)
    · intro γ hγ; rcases Finset.mem_filter.mp hγ with ⟨hγB, hle, hlt⟩
      have hγm := (hmemB γ).mp hγB
      refine Finset.mem_filter.mpr ⟨(hmemB _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩,
        hle.trans le_self_add, fun x hxG ↦ ?_⟩
      · rw [Finsupp.mem_support_iff, add_apply, finsetIndicator_apply] at hx
        by_cases hxG : x ∈ G
        · exact hGF' hxG
        · simp only [hxG, ↓reduceIte, add_zero] at hx
          exact hγm.1 (Finsupp.mem_support_iff.mpr hx)
      · rw [add_apply, finsetIndicator_apply]
        by_cases hxG : x ∈ G <;> simp only [hxG, ↓reduceIte, add_zero]
        · exact hlt x hxG
        · exact hγm.2 x hx
      · rw [add_apply, finsetIndicator_apply]; simp only [hxG, ↓reduceIte]
        exact Nat.lt_succ_of_le (hle x)
    · intro δ hδ; rcases Finset.mem_filter.mp hδ with ⟨hδB, hle, hlt⟩
      have hδm := (hmemB δ).mp hδB
      refine ⟨δ - finsetIndicator G, Finset.mem_filter.mpr
        ⟨(hmemB _).mpr ⟨fun x hx ↦ ?_, fun x hx ↦ (Nat.sub_le _ _).trans (hδm.2 x hx)⟩,
          fun x ↦ ?_, fun x hxG ↦ ?_⟩, ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hx
        exact hδm.1 (Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, Nat.zero_sub]))
      · rw [Finsupp.tsub_apply, finsetIndicator_apply]
        by_cases hxG : x ∈ G <;> simp only [hxG, ↓reduceIte, Nat.sub_zero]
        · exact Nat.le_sub_of_add_le (hlt x hxG)
        · exact hle x
      · rw [Finsupp.tsub_apply, finsetIndicator_apply]; simp only [hxG, ↓reduceIte]
        exact (Nat.sub_lt_of_pos_le Nat.zero_lt_one (Nat.one_le_of_lt (hlt x hxG))).trans_le
          (hδm.2 x (hGF' hxG))
      · ext x; rw [add_apply, Finsupp.tsub_apply, finsetIndicator_apply]
        by_cases hxG : x ∈ G <;> simp only [hxG, ↓reduceIte, Nat.sub_zero, add_zero]
        exact Nat.sub_add_cancel (Nat.one_le_of_lt (hlt x hxG))
  rw [Finset.sum_congr rfl hshift, ← sum_filter_powerset_swap, Finset.sum_eq_single (α ⊔ β)]
  · simp
  · intro δ hδ hne; have hδm := Finset.mem_filter.mp hδ
    have hDne : (F.filter fun i ↦ (α ⊔ β) i < δ i) ≠ ∅ := by
      intro hD0; apply hne; ext x
      by_cases hxF : x ∈ F
      · have hxnot : x ∉ F.filter fun i ↦ (α ⊔ β) i < δ i := by rw [hD0]; simp
        simp only [Finset.mem_filter, hxF, true_and, not_lt] at hxnot
        exact le_antisymm hxnot (hδm.2 x)
      · rw [Finsupp.notMem_support_iff.mp (fun h ↦ hxF (((hmemB δ).mp hδm.1).1 h)),
          Finsupp.notMem_support_iff.mp (fun h ↦ hxF (((hmemB (α ⊔ β)).mp hsupB).1 h))]
    rw [← Finset.sum_mul, sum_powerset_neg_one_pow_card, ite_eq_right_iff.mpr fun h ↦ absurd h hDne,
      zero_mul]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hsupB, le_rfl⟩) hnot

private lemma brehmerKernel_sum_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {ι : Type*} {T : ι → H →L[𝕜] H}
    (hcomm : ∀ i₁ i₂, T i₁ ∘L T i₂ = T i₂ ∘L T i₁) (hB : IsBrehmerPositive T)
    (f : (ι →₀ ℕ) →₀ H) :
    0 ≤ RCLike.re (∑ α ∈ f.support, ∑ β ∈ f.support, ⟪brehmerKernel T α β (f α), f β⟫_𝕜) := by
  classical
  let F : Finset ι := f.support.biUnion Finsupp.support
  let N : ℕ := f.support.sup fun α ↦ α.support.sup α
  let boxMap : (F → ℕ) → (ι →₀ ℕ) := fun g ↦ ∑ i ∈ F.attach, Finsupp.single i.val (g i)
  let B : Finset (ι →₀ ℕ) := (Fintype.piFinset fun _ : F ↦ Finset.range (N + 1)).image boxMap
  have hboxVal : ∀ (g : F → ℕ) (x : ι), boxMap g x = if hx : x ∈ F then g ⟨x, hx⟩ else 0 := by
    intro g x
    change FunLike.evalAddMonoidHom (ι →₀ ℕ) x (∑ i ∈ F.attach, Finsupp.single i.val (g i)) = _
    rw [map_sum]; split_ifs with hx
    · rw [Finset.sum_eq_single (⟨x, hx⟩ : F)]
      · exact Finsupp.single_eq_same
      · intro b _ hne; exact Finsupp.single_eq_of_ne (fun h ↦ hne (Subtype.ext h.symm))
      · intro h; exact absurd (Finset.mem_attach _ _) h
    · exact Finset.sum_eq_zero fun b _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hx (h ▸ b.property))
  have hmemB : ∀ γ : ι →₀ ℕ, γ ∈ B ↔ γ.support ⊆ F ∧ ∀ i ∈ F, γ i ≤ N := fun γ ↦ by
    constructor
    · intro hγ; rcases Finset.mem_image.mp hγ with ⟨g, hg, rfl⟩
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · by_contra hxF; exact (Finsupp.mem_support_iff.mp hx) (by rw [hboxVal g x]; simp [hxF])
      · rw [hboxVal g x]; simp only [hx, ↓reduceDIte]
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hg ⟨x, hx⟩))
    · rintro ⟨hsupp, hle⟩
      refine Finset.mem_image.mpr ⟨fun i : F ↦ γ i.val, Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i.val i.property)), ?_⟩
      ext x; rw [hboxVal]; split_ifs with hx
      · rfl
      · exact (Finsupp.notMem_support_iff.mp fun h ↦ hx (hsupp h)).symm
  have hfB : f.support ⊆ B := fun α hα ↦ (hmemB α).mpr
    ⟨fun i hi ↦ Finset.mem_biUnion.mpr ⟨α, hα, hi⟩, fun i _ ↦ by
      by_cases hi : i ∈ α.support
      · exact (Finset.le_sup (f := α) hi).trans
          (Finset.le_sup (f := fun β : ι →₀ ℕ ↦ β.support.sup β) hα)
      · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le N⟩
  let E : (ι →₀ ℕ) → Finset ι := fun γ ↦ F.filter fun i ↦ γ i < N
  let u : (ι →₀ ℕ) → H := fun γ ↦ ∑ α ∈ B.filter (· ≤ γ), ((monomialOp T (γ - α))†) (f α)
  have hstep1 : ∀ γ ∈ B, ⟪brehmerDefect T (E γ) (u γ), u γ⟫_𝕜 =
      ∑ α ∈ B, ∑ β ∈ B, if α ⊔ β ≤ γ then
        ∑ G ∈ (E γ).powerset, ((-1 : 𝕜) ^ G.card) *
          ⟪((monomialOp T (γ + finsetIndicator G - α))†) (f α),
            ((monomialOp T (γ + finsetIndicator G - β))†) (f β)⟫_𝕜 else 0 := fun γ _ ↦ by
    have hexp : ⟪brehmerDefect T (E γ) (u γ), u γ⟫_𝕜 =
        ∑ G ∈ (E γ).powerset, ∑ α ∈ B, ∑ β ∈ B, if α ⊔ β ≤ γ then
          ((-1 : 𝕜) ^ G.card) *
            ⟪((monomialOp T (γ + finsetIndicator G - α))†) (f α),
              ((monomialOp T (γ + finsetIndicator G - β))†) (f β)⟫_𝕜 else 0 := by
      rw [brehmerDefect_def, sum_apply, sum_inner]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      have hstar : starRingEnd 𝕜 ((-1 : 𝕜) ^ G.card) = (-1 : 𝕜) ^ G.card := by
        rw [map_pow, map_neg, map_one]
      rw [smul_apply, inner_smul_left, hstar, comp_apply, ← adjoint_inner_right (subsetOp T G)]
      have happly : ((subsetOp T G)†) (u γ) =
          ∑ α ∈ B.filter (· ≤ γ), ((monomialOp T (γ + finsetIndicator G - α))†) (f α) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hadd : γ - α + finsetIndicator G = γ + finsetIndicator G - α := by
          ext x; have := (Finset.mem_filter.mp hα).2 x; simp only [add_apply,
            Finsupp.tsub_apply]; omega
        rw [subsetOp_def, ← comp_apply, ← adjoint_comp, ← monomialOp_add hcomm]
        change ((monomialOp T (γ - α + finsetIndicator G))†) (f α) = _; rw [hadd]
      rw [happly, sum_inner, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      split_ifs with hα
      · rw [inner_sum, Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun β _ ↦ by simp [sup_le_iff, hα]
      · exact (Finset.sum_eq_zero fun β _ ↦ by simp [sup_le_iff, hα]).symm
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> simp
  have hident : ∑ γ ∈ B, ⟪brehmerDefect T (E γ) (u γ), u γ⟫_𝕜 =
      ∑ α ∈ B, ∑ β ∈ B, ⟪brehmerKernel T α β (f α), f β⟫_𝕜 := by
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [← Finset.sum_filter, finset_box_mobius F N B hmemB hα hβ
      (fun δ ↦ ⟪((monomialOp T (δ - α))†) (f α), ((monomialOp T (δ - β))†) (f β)⟫_𝕜)]
    have h1 : α ⊔ β - α = β - α ⊓ β := by ext x; simp; omega
    have h2 : α ⊔ β - β = α - α ⊓ β := by ext x; simp; omega
    rw [h1, h2, ← adjoint_inner_left, adjoint_adjoint, ← comp_apply, brehmerKernel_def]
  have hsupp_eq : ∑ α ∈ f.support, ∑ β ∈ f.support, ⟪brehmerKernel T α β (f α), f β⟫_𝕜 =
      ∑ α ∈ B, ∑ β ∈ B, ⟪brehmerKernel T α β (f α), f β⟫_𝕜 :=
    Finset.sum_subset hfB (fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
      simp [Finsupp.notMem_support_iff.mp hα]) |>.trans (Finset.sum_congr rfl fun α _ ↦
        Finset.sum_subset hfB fun β _ hβ ↦ by simp [Finsupp.notMem_support_iff.mp hβ])
  rw [hsupp_eq, ← hident, map_sum]
  exact Finset.sum_nonneg fun γ _ ↦
    (nonneg_iff_isPositive.mp (hB (E γ))).re_inner_nonneg_left (u γ)

/-- **Existence of a minimal $*$-regular isometric dilation (Sz.-Nagy–Brehmer–Halperin–Solel).**
Every commuting family of contractions satisfying Brehmer positivity admits a minimal $*$-regular
isometric dilation. -/
theorem exists_isMinimalStarRegularDilation_of_isBrehmerPositive {ι : Type v} {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) (hB : IsBrehmerPositive T) :
    ∃ (K : Type max u v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
      (_ : CompleteSpace K) (j : H →ₗᵢ[𝕜] K) (V : ι → K →L[𝕜] K),
      IsMinimalStarRegularDilation T j V := by
  classical
  let F := (ι →₀ ℕ) →₀ H
  let ip : F → F → 𝕜 := fun f g ↦
    ∑ α ∈ f.support, ∑ β ∈ g.support, ⟪brehmerKernel T α β (f α), g β⟫_𝕜
  have hip_sum : ∀ (f g : F) (s t : Finset (ι →₀ ℕ)), f.support ⊆ s → g.support ⊆ t →
      ip f g = ∑ α ∈ s, ∑ β ∈ t, ⟪brehmerKernel T α β (f α), g β⟫_𝕜 := fun f g s t hs ht ↦
    (Finset.sum_subset hs fun α _ hα ↦ Finset.sum_eq_zero fun β _ ↦ by
      simp [Finsupp.notMem_support_iff.mp hα]).trans (Finset.sum_congr rfl fun α _ ↦
        Finset.sum_subset ht fun β _ hβ ↦ by simp [Finsupp.notMem_support_iff.mp hβ])
  let core : PreInnerProductSpace.Core 𝕜 F :=
    { inner := ip
      conj_inner_symm := fun f g ↦ by
        dsimp only [ip]; rw [map_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ (map_sum _ _ _).trans
          (Finset.sum_congr rfl fun β _ ↦ by
            rw [inner_conj_symm, ← adjoint_inner_left, adjoint_brehmerKernel])
      re_inner_nonneg := brehmerKernel_sum_nonneg hT.2 hB
      add_left := fun f₁ f₂ g ↦ by
        let s := f₁.support ∪ f₂.support
        rw [hip_sum (f₁ + f₂) g s g.support Finsupp.support_add Finset.Subset.rfl,
          hip_sum f₁ g s g.support Finset.subset_union_left Finset.Subset.rfl,
          hip_sum f₂ g s g.support Finset.subset_union_right Finset.Subset.rfl,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun α _ ↦ (Finset.sum_add_distrib.symm.trans
          (Finset.sum_congr rfl fun β _ ↦ by rw [add_apply, map_add, inner_add_left])).symm
      smul_left := fun f g c ↦ by
        rw [hip_sum (c • f) g f.support g.support Finsupp.support_smul Finset.Subset.rfl]
        dsimp only [ip]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_apply, map_smul, inner_smul_left] }
  let _ : SeminormedAddCommGroup F := InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ : InnerProductSpace 𝕜 F := InnerProductSpace.ofCore core
  let K : Type max u v := UniformSpace.Completion F
  have hip_single : ∀ (α β : ι →₀ ℕ) (h₁ h₂ : H),
      ⟪Finsupp.single α h₁, Finsupp.single β h₂⟫_𝕜 = ⟪brehmerKernel T α β h₁, h₂⟫_𝕜 :=
    fun α β h₁ h₂ ↦ by
      change ip (Finsupp.single α h₁) (Finsupp.single β h₂) = _
      rw [hip_sum _ _ {α} {β} Finsupp.support_single_subset Finsupp.support_single_subset,
        Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.single_eq_same]
  let j : H →ₗᵢ[𝕜] K :=
    { toLinearMap := (UniformSpace.Completion.toComplL (S := 𝕜) (α := F)).toLinearMap.comp
        (Finsupp.lsingle (0 : ι →₀ ℕ))
      norm_map' := fun h ↦ by
        change ‖((Finsupp.single (0 : ι →₀ ℕ) h : F) : K)‖ = ‖h‖
        rw [UniformSpace.Completion.norm_coe]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 F,
            @InnerProductSpace.norm_sq_eq_re_inner 𝕜 H,
            hip_single, brehmerKernel_zero_zero, one_apply_eq_self]) }
  let shiftLin : ι → F →ₗ[𝕜] F := fun i ↦
    Finsupp.lmapDomain H 𝕜 (fun α : ι →₀ ℕ ↦ α + Finsupp.single i 1)
  have hshift_single : ∀ i α h, shiftLin i (Finsupp.single α h) =
      Finsupp.single (α + Finsupp.single i 1) h := fun _ _ _ ↦ Finsupp.mapDomain_single
  have hshift_val : ∀ i f γ, shiftLin i f (γ + Finsupp.single i 1) = f γ := fun i f γ ↦ by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, zero_apply, zero_apply]
    | add f₁ f₂ ih₁ ih₂ =>
      rw [map_add (shiftLin i), add_apply, add_apply, ih₁, ih₂]
    | single α h =>
      rw [hshift_single, Finsupp.single_apply, Finsupp.single_apply]
      simp
  have hshift_norm : ∀ i f, ‖shiftLin i f‖ = ‖f‖ := fun i f ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 F, @InnerProductSpace.norm_sq_eq_re_inner 𝕜 F]
      congr 1; change ip (shiftLin i f) (shiftLin i f) = ip f f
      have hsupp : (shiftLin i f).support ⊆ f.support.image (· + Finsupp.single i 1) :=
        Finsupp.mapDomain_support
      rw [hip_sum _ _ _ _ hsupp hsupp, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      exact Finset.sum_congr rfl fun α _ ↦
        (Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)).trans
          (Finset.sum_congr rfl fun β _ ↦ by rw [hshift_val, hshift_val, brehmerKernel_add_right]))
  let V : ι → K →L[𝕜] K := fun i ↦
    ((shiftLin i).mkContinuous 1 fun f ↦ by rw [one_mul, hshift_norm]).completion
  have hV_coe : ∀ i (f : F), V i (f : K) = ((shiftLin i f : F) : K) := fun i f ↦
    ContinuousLinearMap.completion_apply_coe _ f
  have hV_iso : ∀ i, Isometry (V i) := fun i ↦ AddMonoidHomClass.isometry_of_norm (V i) fun x ↦
    UniformSpace.Completion.induction_on x (isClosed_eq (V i).continuous.norm continuous_norm)
      fun f ↦ by rw [hV_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        hshift_norm]
  have hV_comm : ∀ i₁ i₂, V i₁ ∘L V i₂ = V i₂ ∘L V i₁ := fun i₁ i₂ ↦ ContinuousLinearMap.ext fun x ↦
    UniformSpace.Completion.induction_on x
      (isClosed_eq (V i₁ ∘L V i₂).continuous (V i₂ ∘L V i₁).continuous) fun f ↦ by
        simp only [comp_apply, hV_coe]; congr 1
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f₁ f₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | single α h => simp only [hshift_single, add_assoc, add_comm (Finsupp.single i₁ 1)]
  have hV_monomial : ∀ (α : ι →₀ ℕ) (h : H),
      monomialOp V α (j h) = ((Finsupp.single α h : F) : K) := fun α h ↦ by
    induction α using Finsupp.induction with
    | zero => rw [monomialOp_zero, one_apply_eq_self]; rfl
    | single_add i n α _ _ ih =>
      rw [monomialOp_add hV_comm, monomialOp_single, comp_apply, ih]
      have hpow : ∀ m γ, (V i ^ m) ((Finsupp.single γ h : F) : K) =
          ((Finsupp.single (γ + Finsupp.single i m) h : F) : K) := fun m ↦ by
        induction m with
        | zero => intro γ; simp
        | succ k ihk =>
          intro γ; rw [pow_succ_apply, ihk, hV_coe, hshift_single, add_assoc, ← Finsupp.single_add,
            Nat.add_comm k 1]
      rw [hpow n α, add_comm]
  have hSR : IsStarRegularDilation T j V := by
    have hinner_SR : ∀ α β h₁ h₂, α ⊓ β = 0 →
        ⟪((monomialOp V α)† ∘L monomialOp V β).compression j.toContinuousLinearMap h₁, h₂⟫_𝕜 =
          ⟪(monomialOp T β ∘L (monomialOp T α)†) h₁, h₂⟫_𝕜 := fun α β h₁ h₂ hdisj ↦ by
      rw [compression_apply, adjoint_inner_left, comp_apply, adjoint_inner_left]
      change ⟪monomialOp V β (j h₁), monomialOp V α (j h₂)⟫_𝕜 = _
      rw [hV_monomial, hV_monomial, UniformSpace.Completion.inner_coe, hip_single,
        brehmerKernel_def, inf_comm β α, hdisj, tsub_zero, tsub_zero]
    refine ⟨⟨hV_iso, hV_comm, fun α ↦ ?_⟩, fun α β hdisj ↦ ?_⟩
    · ext h₁; refine ext_inner_right 𝕜 fun h₂ ↦ ?_
      simpa only [monomialOp_zero, adjoint_one_eq, one_comp_eq, comp_one_eq] using
        hinner_SR 0 α h₁ h₂ (by simp)
    · ext h₁; exact ext_inner_right 𝕜 fun h₂ ↦ hinner_SR α β h₁ h₂ hdisj
  have hmin : IsMinimalDilation j V := by
    rw [IsMinimalDilation, eq_top_iff]; intro x _
    refine UniformSpace.Completion.induction_on x (Submodule.isClosed_topologicalClosure _) fun f ↦
      Submodule.le_topologicalClosure _ ?_
    induction f using Finsupp.induction_linear with
    | zero => rw [UniformSpace.Completion.coe_zero]; exact Submodule.zero_mem _
    | add f₁ f₂ ih₁ ih₂ => rw [UniformSpace.Completion.coe_add]; exact Submodule.add_mem _ ih₁ ih₂
    | single α h => exact Submodule.subset_span ⟨α, h, hV_monomial α h⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, j, V, hSR, hmin⟩

/-- **Sz.-Nagy–Brehmer–Halperin–Solel dilation theorem (`TFAE`).** For any commuting family of
contractions `T` on `H`, Brehmer positivity, existence of a minimal $*$-regular isometric dilation,
and existence of a minimal doubly commuting isometric dilation are equivalent. -/
theorem brehmer_dilation_tfae {ι : Type v} {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : ι → H →L[𝕜] H}
    (hT : IsCommutingContraction T) :
    List.TFAE
      [IsBrehmerPositive T,
       ∃ (K : Type max u v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
         (_ : CompleteSpace K) (j : H →ₗᵢ[𝕜] K) (V : ι → K →L[𝕜] K),
         IsMinimalStarRegularDilation T j V,
       ∃ (K : Type max u v) (_ : NormedAddCommGroup K) (_ : InnerProductSpace 𝕜 K)
         (_ : CompleteSpace K) (j : H →ₗᵢ[𝕜] K) (V : ι → K →L[𝕜] K),
         IsMinimalDoublyCommutingDilation T j V] := by
  tfae_have 1 → 2 := exists_isMinimalStarRegularDilation_of_isBrehmerPositive hT
  tfae_have 2 → 3 := fun ⟨K, i₁, i₂, i₃, j, V, hV⟩ ↦
    ⟨K, i₁, i₂, i₃, j, V,
      (isMinimalStarRegularDilation_iff_isMinimalDoublyCommutingDilation hT.2).mp hV⟩
  tfae_have 3 → 1 := fun ⟨K, i₁, i₂, i₃, j, V, hV⟩ ↦
    isBrehmerPositive_of_isMinimalStarRegularDilation hT.2
      ((isMinimalStarRegularDilation_iff_isMinimalDoublyCommutingDilation hT.2).mpr hV)
  tfae_finish

private lemma denseRange_dilationEval {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] {ι : Type*} (j : H →ₗᵢ[𝕜] K)
    (V : ι → K →L[𝕜] K) (hmin : IsMinimalDilation j V) :
    DenseRange (Finsupp.lsum 𝕜
      fun α : ι →₀ ℕ ↦ (monomialOp V α).toLinearMap.comp j.toLinearMap) := by
  have hrange : LinearMap.range
      (Finsupp.lsum 𝕜 fun α : ι →₀ ℕ ↦ (monomialOp V α).toLinearMap.comp j.toLinearMap) =
      Submodule.span 𝕜 {k : K | ∃ (α : ι →₀ ℕ) (h : H), monomialOp V α (j h) = k} :=
    le_antisymm (by
      rintro _ ⟨f, rfl⟩; induction f using Finsupp.induction_linear with
      | zero => simp
      | add f₁ f₂ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
      | single α h => rw [Finsupp.lsum_single]; exact Submodule.subset_span ⟨α, h, rfl⟩)
      (Submodule.span_le.mpr fun _ ⟨α, h, hr⟩ ↦
        hr ▸ ⟨Finsupp.single α h, Finsupp.lsum_single _ _ _ _⟩)
  rw [DenseRange, ← LinearMap.coe_range, hrange]
  intro x; change x ∈ (Submodule.span 𝕜 _).topologicalClosure; rw [hmin]; trivial

private lemma inner_dilationEval_eq {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {ι : Type*} {T : ι → H →L[𝕜] H} {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K}
    (hSR : IsStarRegularDilation T j V) (f : (ι →₀ ℕ) →₀ H) :
    ⟪Finsupp.lsum 𝕜 (fun α ↦ (monomialOp V α).toLinearMap.comp j.toLinearMap) f,
      Finsupp.lsum 𝕜 (fun α ↦ (monomialOp V α).toLinearMap.comp j.toLinearMap) f⟫_𝕜 =
    ∑ α ∈ f.support, ∑ β ∈ f.support, ⟪brehmerKernel T α β (f α), f β⟫_𝕜 := by
  have hf : Finsupp.lsum 𝕜 (fun α ↦ (monomialOp V α).toLinearMap.comp j.toLinearMap) f =
      ∑ α ∈ f.support, monomialOp V α (j (f α)) := by simp [Finsupp.lsum_apply, Finsupp.sum]
  rw [hf, sum_inner]
  exact Finset.sum_congr rfl fun α _ ↦ (inner_sum _ _ _).trans
    (Finset.sum_congr rfl fun β _ ↦ inner_monomialOp_eq_brehmerKernel hSR α β (f α) (f β))

/-- **Uniqueness of minimal $*$-regular isometric dilations.** Any two minimal $*$-regular
isometric dilations `(K₁, j₁, V₁)` and `(K₂, j₂, V₂)` of `T` are intertwined by a unique linear
isometric equivalence `U : K₁ ≃ₗᵢ[𝕜] K₂` fixing `H`. -/
theorem existsUnique_unitary_between_minimalStarRegularDilations
    {H : Type u} {K₁ : Type w₁} {K₂ : Type w₂} {ι : Type v}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace 𝕜 K₂] [CompleteSpace K₂]
    {T : ι → H →L[𝕜] H} {j₁ : H →ₗᵢ[𝕜] K₁} {V₁ : ι → K₁ →L[𝕜] K₁}
    {j₂ : H →ₗᵢ[𝕜] K₂} {V₂ : ι → K₂ →L[𝕜] K₂}
    (hV₁ : IsMinimalStarRegularDilation T j₁ V₁)
    (hV₂ : IsMinimalStarRegularDilation T j₂ V₂) :
    ∃! U : K₁ ≃ₗᵢ[𝕜] K₂,
      (∀ h, U (j₁ h) = j₂ h) ∧ ∀ i k, U (V₁ i k) = V₂ i (U k) := by
  classical
  let E := (ι →₀ ℕ) →₀ H
  let e₁ : E →ₗ[𝕜] K₁ := Finsupp.lsum 𝕜 fun α ↦ (monomialOp V₁ α).toLinearMap.comp j₁.toLinearMap
  let e₂ : E →ₗ[𝕜] K₂ := Finsupp.lsum 𝕜 fun α ↦ (monomialOp V₂ α).toLinearMap.comp j₂.toLinearMap
  have hnorm : ∀ f : E, ‖e₂ f‖ = ‖e₁ f‖ := fun f ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
        inner_dilationEval_eq hV₂.1 f, inner_dilationEval_eq hV₁.1 f])
  let U : K₁ ≃ₗᵢ[𝕜] K₂ := (LinearEquiv.refl 𝕜 E).extendOfIsometry e₁ e₂
    (denseRange_dilationEval j₁ V₁ hV₁.2) (denseRange_dilationEval j₂ V₂ hV₂.2) hnorm
  have hU_single : ∀ α h, U (monomialOp V₁ α (j₁ h)) = monomialOp V₂ α (j₂ h) := fun α h ↦ by
    have h0 := LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl 𝕜 E) e₁ e₂
      (denseRange_dilationEval j₁ V₁ hV₁.2) (denseRange_dilationEval j₂ V₂ hV₂.2) hnorm
      (Finsupp.single α h)
    have h1 : e₁ (Finsupp.single α h) = monomialOp V₁ α (j₁ h) := Finsupp.lsum_single _ _ _ _
    have h2 : e₂ (Finsupp.single α h) = monomialOp V₂ α (j₂ h) := Finsupp.lsum_single _ _ _ _
    simpa only [LinearEquiv.refl_apply, h1, h2] using h0
  refine ⟨U, ⟨fun h ↦ by simpa only [monomialOp_zero, one_apply_eq_self] using hU_single 0 h,
    fun i k ↦ congr($(clm_eq_of_minimal hV₁.2 (A := (U : K₁ →L[𝕜] K₂) ∘L V₁ i)
      (B := V₂ i ∘L (U : K₁ →L[𝕜] K₂)) fun α h ↦ by
        change U (V₁ i (monomialOp V₁ α (j₁ h))) = V₂ i (U (monomialOp V₁ α (j₁ h)))
        rw [← comp_apply, ← monomialOp_single_one V₁ i, ← monomialOp_add hV₁.1.1.2.1, hU_single,
          hU_single, monomialOp_add hV₂.1.1.2.1, monomialOp_single_one, comp_apply]) k)⟩,
    fun W ⟨hWj, hWV⟩ ↦ ?_⟩
  have hW_mon : ∀ α h, W (monomialOp V₁ α (j₁ h)) = monomialOp V₂ α (j₂ h) := fun α h ↦ by
    induction α using Finsupp.induction with
    | zero => simp [hWj]
    | single_add i n α _ _ ih =>
      rw [monomialOp_add hV₁.1.1.2.1, monomialOp_add hV₂.1.1.2.1, monomialOp_single,
        monomialOp_single, comp_apply, comp_apply]
      have hpow : ∀ (m : ℕ) (x : K₁), W ((V₁ i ^ m) x) = (V₂ i ^ m) (W x) := fun m ↦ by
        induction m with
        | zero => intro x; simp
        | succ r ihr => intro x; rw [pow_succ_apply, pow_succ_apply, hWV, ihr]
      rw [hpow, ih]
  ext x
  exact congr($(clm_eq_of_minimal hV₁.2 (A := (W : K₁ →L[𝕜] K₂)) (B := (U : K₁ →L[𝕜] K₂))
    fun α h ↦ by change W _ = U _; rw [hW_mon, hU_single]) x)

/-- A minimal doubly commuting (equivalently, minimal $*$-regular) isometric dilation of a
commuting contraction family `T` is pure if and only if `T` is pure. -/
theorem isPure_minimalDoublyCommutingDilation_iff {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace 𝕜 K]
    [CompleteSpace K] {ι : Type*} {T : ι → H →L[𝕜] H} (hT : IsCommutingContraction T)
    {j : H →ₗᵢ[𝕜] K} {V : ι → K →L[𝕜] K} (hV : IsMinimalDoublyCommutingDilation T j V) :
    IsPure V ↔ IsPure T := by
  have hM : IsMinimalIsometricDilation T j V := ⟨hV.1, hV.2.2⟩
  constructor
  · intro hVp i h
    have hlim := hVp i (j h)
    have heq : (fun n ↦ ((V i)† ^ n) (j h)) = fun n ↦ j (((T i)† ^ n) h) := by
      ext n; simpa only [monomialOp_single, adjoint_pow_eq] using
        IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed hT.2 hM (Finsupp.single i n) h
    rw [heq, Metric.tendsto_atTop] at hlim; rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := hlim ε hε
    exact ⟨N, fun n hn ↦ by simpa only [dist_zero_right, LinearIsometry.norm_map] using hN n hn⟩
  · intro hTp i x
    have hVi_norm : ‖(V i)†‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact opNorm_le_bound _ zero_le_one fun y ↦ by
        rw [one_mul, (hV.1.1 i).norm_map_of_map_zero (map_zero _)]
    have hVi : (V i)† ∘L V i = 1 := (isometry_iff_adjoint_comp_self _).mp (hV.1.1 i)
    have hcancel : ∀ k : ℕ, ((V i)† ^ k) ∘L (V i ^ k) = 1 := fun k ↦ by
      induction k with
      | zero => rw [pow_zero, pow_zero, one_comp_eq]
      | succ r ihr =>
        rw [pow_succ, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          comp_assoc, ← comp_assoc ((V i)†) (V i), hVi, one_comp_eq, ihr]
    have hgen : ∀ (α : ι →₀ ℕ) (h : H),
        Tendsto (fun n ↦ ((V i)† ^ n) (monomialOp V α (j h))) atTop (𝓝 0) := fun α h ↦ by
      let α' : ι →₀ ℕ := α - Finsupp.single i (α i)
      have hα_split : α = Finsupp.single i (α i) + α' := by
        ext r; by_cases hri : r = i <;> [subst hri; skip] <;> simp [α']
      have hdisj : ∀ m : ℕ, Finsupp.single i m ⊓ α' = 0 := fun m ↦ by
        ext r; by_cases hri : r = i
        · subst hri; simp [α']
        · simp [Finsupp.single_eq_of_ne hri]
      have hev : ∀ᶠ n in atTop,
          ((V i)† ^ n) (monomialOp V α (j h)) = monomialOp V α' (j (((T i)† ^ (n - α i)) h)) := by
        filter_upwards [Filter.eventually_ge_atTop (α i)] with n hn
        set k := α i
        calc ((V i)† ^ n) (monomialOp V α (j h))
            = (((V i)† ^ (n - k)) ∘L ((V i)† ^ k) ∘L (V i ^ k) ∘L monomialOp V α') (j h) := by
                conv_lhs => rw [← Nat.sub_add_cancel hn, pow_add, hα_split,
                  monomialOp_add hV.1.2.1, monomialOp_single]
                simp only [comp_apply]; rfl
          _ = (((V i)† ^ (n - k)) ∘L monomialOp V α') (j h) := by
                rw [← comp_assoc ((V i)† ^ k), hcancel k, one_comp_eq]
          _ = (monomialOp V α' ∘L ((V i)† ^ (n - k))) (j h) := by
                have hc := monomialOp_comm_adjoint_of_disjoint hV.2.1 (hdisj (n - k))
                simp only [monomialOp_single, adjoint_pow_eq] at hc; rw [hc]
          _ = monomialOp V α' (j (((T i)† ^ (n - k)) h)) := by
                rw [comp_apply]; congr 1
                simpa only [monomialOp_single, adjoint_pow_eq] using
                  IsMinimalIsometricDilation.monomialOp_adjoint_apply_embed hT.2 hM
                    (Finsupp.single i (n - k)) h
      exact (show Tendsto (fun n ↦ monomialOp V α' (j (((T i)† ^ (n - α i)) h))) atTop (𝓝 0) from
        by simpa only [Function.comp_def, map_zero] using
          (((monomialOp V α').continuous.comp j.continuous).tendsto 0).comp
            ((hTp i h).comp (tendsto_sub_atTop_nat (α i)))).congr' (hev.mono fun _ h ↦ h.symm)
    have hspan : ∀ y ∈ Submodule.span 𝕜
        {z : K | ∃ (α : ι →₀ ℕ) (h : H), monomialOp V α (j h) = z},
        Tendsto (fun n ↦ ((V i)† ^ n) y) atTop (𝓝 0) := fun y hy ↦
      Submodule.span_induction (by rintro _ ⟨α, h, rfl⟩; exact hgen α h) (by simp)
        (fun _ _ _ _ hu hv ↦ by simpa only [map_add, add_zero] using hu.add hv)
        (fun c _ _ hu ↦ by simpa only [map_smul, smul_zero] using hu.const_smul c) hy
    rw [Metric.tendsto_atTop]; intro ε hε
    have hxcl : x ∈ closure (Submodule.span 𝕜
        {z : K | ∃ (α : ι →₀ ℕ) (h : H), monomialOp V α (j h) = z} : Set K) := by
      change x ∈ (Submodule.span 𝕜 _).topologicalClosure; rw [hV.2.2]; trivial
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxcl (ε / 2) (by positivity)
    rw [dist_eq_norm] at hxy
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan y hy) (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_zero_right]
    have hny : ‖((V i)† ^ n) y‖ < ε / 2 := by simpa only [dist_zero_right] using hN n hn
    calc ‖((V i)† ^ n) x‖
        = ‖((V i)† ^ n) (x - y) + ((V i)† ^ n) y‖ := by rw [map_sub, sub_add_cancel]
      _ ≤ ‖((V i)† ^ n) (x - y)‖ + ‖((V i)† ^ n) y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖((V i)† ^ n) y‖ := by
            gcongr; simpa only [one_mul] using
              ((V i)† ^ n).le_of_opNorm_le (norm_pow_le_one hVi_norm n) (x - y)
      _ < ε / 2 + ε / 2 := add_lt_add hxy hny
      _ = ε := add_halves ε

/-- Non-vacuity witness: there exists a Brehmer-positive commuting contraction pair on
`EuclideanSpace 𝕜 (Fin 2)`. -/
theorem exists_isBrehmerPositive_witness :
    ∃ T : Fin 2 → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      IsCommutingContraction T ∧ IsBrehmerPositive T :=
  ⟨fun _ ↦ 0, ⟨fun _ ↦ by simp, fun _ _ ↦ rfl⟩,
    IsBrehmerPositive.of_isDoublyCommuting (fun _ ↦ by simp) ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩⟩

/-- Non-vacuity witness: Brehmer positivity is nontrivial on `EuclideanSpace 𝕜 (Fin 2)`
(for instance, `(2 : 𝕜) • 1` violates the singleton Brehmer defect inequality). -/
theorem exists_not_isBrehmerPositive_witness :
    ∃ T : Fin 2 → EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2),
      ¬ IsBrehmerPositive T := by
  refine ⟨fun _ ↦ (2 : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)),
    fun hB ↦ ?_⟩
  have hpos := (nonneg_iff_isPositive.mp (hB {0})).re_inner_nonneg_left
    (EuclideanSpace.single (0 : Fin 2) (1 : 𝕜))
  have hadj : ((2 : 𝕜) • (1 : EuclideanSpace 𝕜 (Fin 2) →L[𝕜] EuclideanSpace 𝕜 (Fin 2)))† =
      (2 : 𝕜) • 1 := by
    rw [map_smulₛₗ, adjoint_one_eq, map_ofNat]
  rw [brehmerDefect_singleton, hadj] at hpos
  simp [inner_sub_left, inner_smul_left] at hpos
  linarith

end BrehmerTheorem

end OperatorDilation
