/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.PositivelyHomogeneousGauge
public import Mathlib.Analysis.Normed.Group.Quotient

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.Lattice

/-!
# The Tropical Projective Torus, Canonical Coordinates, and Tropical $L^p$ Gauges

This module develops the linear, topological, Euclidean, and gauge-geometric foundations of the
tropical projective torus $\mathbb{T}(\iota) = \mathbb{R}^\iota / \mathbb{R}\mathbf{1}$:

1. **Constant line and tropical projective torus**: `PaperLib.Tropical.constLine`,
   `PaperLib.Tropical.ProjTorus`, and the quotient linear projection
   `PaperLib.Tropical.projTorusMk`, together with closedness of `constLine` (yielding `T2Space`
   and, for finite index types, `NormedAddCommGroup` and `NormedSpace ℝ` on `ProjTorus ι`), open
   quotient map properties, and `Subsingleton` / `Nontrivial` instances.
2. **Orthant boundary, canonical coordinates, and zero-sum hyperplane**:
   `PaperLib.Tropical.orthantNonneg`, `PaperLib.Tropical.orthantBoundary`, the canonical
   coordinate map `PaperLib.Tropical.canonCoord` and its homeomorphism
   `PaperLib.Tropical.canonCoordHomeomorph : ProjTorus ι ≃ₜ orthantBoundary ι`, sublinearity of
   canonical coordinates, and the continuous linear isomorphism
   `PaperLib.Tropical.projTorusZeroSumEquiv : ProjTorus ι ≃L[ℝ] zeroSumSubmodule ι` onto the
   Euclidean zero-sum hyperplane `PaperLib.Tropical.zeroSumSubmodule`.
3. **Simplex gauges, asymmetric tropical distance, and tropical $L^p$ gauges**:
   `PaperLib.Tropical.simplexGauge`, `PaperLib.Tropical.asymDist`,
   `PaperLib.Tropical.lpGauge`, and `PaperLib.Tropical.symmDist`, establishing gauge axioms
   (`Convex.IsGauge`), positive definiteness, directed and symmetric triangle inequalities, symmetry
   of `lpGauge ⊤`, exponent antitonicity `lpGauge_antitone`, and strict gauge convexity
   (`Convex.IsStrictGauge`) for `1 < p < ⊤`.
4. **Concrete witnesses on `ProjTorus (Fin 3)`**: concrete examples demonstrating asymmetry of
   `asymDist`, symmetry of `symmDist`, strict gauge convexity of `lpGauge 2`, and failure of
   strict gauge convexity at the endpoints `p = 1` and `p = ⊤`.

## Main declarations

* `PaperLib.Tropical.constLine`, `PaperLib.Tropical.constLine_def`,
  `PaperLib.Tropical.mem_constLine_iff`, `PaperLib.Tropical.instIsClosedConstLine`,
  `PaperLib.Tropical.ProjTorus`, `PaperLib.Tropical.instSubsingletonProjTorus`,
  `PaperLib.Tropical.instNontrivialProjTorus`, `PaperLib.Tropical.projTorusMk`,
  `PaperLib.Tropical.projTorusMk_def`, `PaperLib.Tropical.projTorusMk_surjective`,
  `PaperLib.Tropical.continuous_projTorusMk`, `PaperLib.Tropical.isOpenMap_projTorusMk`,
  `PaperLib.Tropical.projTorusMk_eq_iff`, `PaperLib.Tropical.projTorusMk_eq_zero_iff`,
  `PaperLib.Tropical.projTorusMk_add_smul_one`, `PaperLib.Tropical.projTorusMk_sub_smul_one`,
  `PaperLib.Tropical.projTorusMk_smul_one`, `PaperLib.Tropical.projTorusMk_one`.
* `PaperLib.Tropical.orthantNonneg`, `PaperLib.Tropical.orthantNonneg_def`,
  `PaperLib.Tropical.mem_orthantNonneg_iff`, `PaperLib.Tropical.orthantBoundary`,
  `PaperLib.Tropical.orthantBoundary_def`, `PaperLib.Tropical.mem_orthantBoundary_iff`,
  `PaperLib.Tropical.orthantBoundary_subset_orthantNonneg`.
* `PaperLib.Tropical.canonCoord`, `PaperLib.Tropical.canonCoord_projTorusMk`,
  `PaperLib.Tropical.canonCoord_zero`, `PaperLib.Tropical.canonCoord_nonneg`,
  `PaperLib.Tropical.exists_canonCoord_eq_zero`, `PaperLib.Tropical.inf'_canonCoord`,
  `PaperLib.Tropical.canonCoord_mem_orthantBoundary`,
  `PaperLib.Tropical.canonCoord_mem_orthantNonneg`, `PaperLib.Tropical.projTorusMk_canonCoord`,
  `PaperLib.Tropical.canonCoord_injective`, `PaperLib.Tropical.canonCoord_eq_zero_iff`,
  `PaperLib.Tropical.canonCoord_projTorusMk_eq_self`, `PaperLib.Tropical.canonCoord_smul`,
  `PaperLib.Tropical.canonCoord_add_le`, `PaperLib.Tropical.canonCoord_combo_le`,
  `PaperLib.Tropical.continuous_canonCoord`, `PaperLib.Tropical.canonCoordHomeomorph`,
  `PaperLib.Tropical.canonCoordHomeomorph_apply`,
  `PaperLib.Tropical.canonCoordHomeomorph_symm_apply`.
* `PaperLib.Tropical.zeroSumSubmodule`, `PaperLib.Tropical.zeroSumSubmodule_def`,
  `PaperLib.Tropical.mem_zeroSumSubmodule_iff`, `PaperLib.Tropical.projTorusZeroSumEquiv`,
  `PaperLib.Tropical.projTorusZeroSumEquiv_apply`,
  `PaperLib.Tropical.projTorusZeroSumEquiv_symm_apply`.
* `PaperLib.Tropical.simplexGauge`, `PaperLib.Tropical.simplexGauge_def`,
  `PaperLib.Tropical.simplexGauge_projTorusMk`, `PaperLib.Tropical.simplexGauge_zero`,
  `PaperLib.Tropical.simplexGauge_nonneg`, `PaperLib.Tropical.isGauge_simplexGauge`,
  `PaperLib.Tropical.simplexGauge_eq_zero_iff`, `PaperLib.Tropical.simplexGauge_pos_of_ne_zero`,
  `PaperLib.Tropical.continuous_simplexGauge`.
* `PaperLib.Tropical.asymDist`, `PaperLib.Tropical.asymDist_def`,
  `PaperLib.Tropical.asymDist_projTorusMk`, `PaperLib.Tropical.asymDist_self`,
  `PaperLib.Tropical.asymDist_nonneg`, `PaperLib.Tropical.asymDist_eq_zero_iff`,
  `PaperLib.Tropical.asymDist_pos_of_ne`, `PaperLib.Tropical.asymDist_triangle`,
  `PaperLib.Tropical.asymDist_add_right`, `PaperLib.Tropical.asymDist_add_left`,
  `PaperLib.Tropical.continuous_asymDist`.
* `PaperLib.Tropical.lpGauge`, `PaperLib.Tropical.lpGauge_def`,
  `PaperLib.Tropical.lpGauge_zero`, `PaperLib.Tropical.lpGauge_nonneg`,
  `PaperLib.Tropical.lpGauge_of_lt_top`, `PaperLib.Tropical.lpGauge_top_eq_sup'`,
  `PaperLib.Tropical.lpGauge_top_projTorusMk`, `PaperLib.Tropical.lpGauge_one_eq_asymDist`,
  `PaperLib.Tropical.asymDist_eq_lpGauge_one`, `PaperLib.Tropical.isGauge_lpGauge`,
  `PaperLib.Tropical.lpGauge_eq_zero_iff`, `PaperLib.Tropical.lpGauge_pos_of_ne_zero`,
  `PaperLib.Tropical.lpGauge_top_neg`, `PaperLib.Tropical.isStrictGauge_lpGauge`,
  `PaperLib.Tropical.lpGauge_combo_lt_one`, `PaperLib.Tropical.lpGauge_antitone`,
  `PaperLib.Tropical.continuous_lpGauge`.
* `PaperLib.Tropical.symmDist`, `PaperLib.Tropical.symmDist_def`,
  `PaperLib.Tropical.symmDist_projTorusMk`, `PaperLib.Tropical.symmDist_self`,
  `PaperLib.Tropical.symmDist_comm`, `PaperLib.Tropical.symmDist_nonneg`,
  `PaperLib.Tropical.symmDist_eq_zero_iff`, `PaperLib.Tropical.symmDist_pos_of_ne`,
  `PaperLib.Tropical.symmDist_triangle`, `PaperLib.Tropical.symmDist_add_right`,
  `PaperLib.Tropical.symmDist_add_left`, `PaperLib.Tropical.continuous_symmDist`.

## References

* Andrei Comăneci, *Tropical convexity in location problems*, arXiv:2307.04465 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Tropical

open scoped ENNReal NNReal

/-! ### 1. Constant Line and Tropical Projective Torus -/

section ConstLineAndProjTorus

/-- The constant line `ℝ • 1` inside the function space `ι → ℝ`. -/
def constLine (ι : Type*) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ {(1 : ι → ℝ)}

/-- Definitional expansion of `PaperLib.Tropical.constLine`. -/
theorem constLine_def (ι : Type*) : constLine ι = Submodule.span ℝ {(1 : ι → ℝ)} := by rfl

@[grind =]
theorem mem_constLine_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ constLine ι ↔ ∃ c : ℝ, x = c • (1 : ι → ℝ) := by
  exact Submodule.mem_span_singleton.trans (exists_congr fun _ ↦ eq_comm)

/-- The constant line `constLine ι` is closed in `ι → ℝ` with respect to the product topology. -/
instance instIsClosedConstLine (ι : Type*) : IsClosed (constLine ι : Set (ι → ℝ)) := by
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · convert isClosed_univ
    ext x
    exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ mem_constLine_iff.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  · have hEq : (constLine ι : Set (ι → ℝ)) = ⋂ (i : ι) (j : ι), {x : ι → ℝ | x i = x j} := by
      ext x
      simp only [SetLike.mem_coe, mem_constLine_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨?_, fun h ↦ ⟨x i₀, funext fun i ↦ by simp [h i i₀]⟩⟩
      rintro ⟨c, rfl⟩ i _
      rfl
    rw [hEq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_apply i) (continuous_apply j)

/-- The tropical projective torus `(ι → ℝ) ⧸ constLine ι`, defined as an `abbrev` so module,
topological, and quotient-norm instances synthesize directly. -/
abbrev ProjTorus (ι : Type*) : Type _ :=
  (ι → ℝ) ⧸ constLine ι

/-- The quotient `ℝ`-linear projection `(ι → ℝ) →ₗ[ℝ] ProjTorus ι`. -/
def projTorusMk {ι : Type*} : (ι → ℝ) →ₗ[ℝ] ProjTorus ι :=
  (constLine ι).mkQ

/-- Definitional expansion of `PaperLib.Tropical.projTorusMk`. -/
theorem projTorusMk_def (ι : Type*) : projTorusMk (ι := ι) = (constLine ι).mkQ := by rfl

/-- The quotient projection `projTorusMk` is surjective. -/
theorem projTorusMk_surjective {ι : Type*} : Function.Surjective (projTorusMk (ι := ι)) :=
  (constLine ι).mkQ_surjective

/-- Continuity of the quotient projection `projTorusMk`. -/
@[continuity, fun_prop]
theorem continuous_projTorusMk {ι : Type*} : Continuous (projTorusMk (ι := ι)) :=
  (constLine ι).continuous_mkQ

/-- The quotient projection `projTorusMk` is an open map. -/
theorem isOpenMap_projTorusMk {ι : Type*} : IsOpenMap (projTorusMk (ι := ι)) :=
  (constLine ι).isOpenMap_mkQ

/-- Two vectors in `ι → ℝ` project to the same element of `ProjTorus ι` if and only if they differ
by a scalar multiple of `1`. -/
theorem projTorusMk_eq_iff {ι : Type*} {x y : ι → ℝ} :
    projTorusMk x = projTorusMk y ↔ ∃ c : ℝ, x = y + c • (1 : ι → ℝ) := by
  rw [projTorusMk_def, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_constLine_iff]
  exact exists_congr fun c ↦ sub_eq_iff_eq_add.trans (by rw [add_comm])

/-- A vector in `ι → ℝ` projects to `0` in `ProjTorus ι` if and only if it is a scalar multiple of
`1`. -/
theorem projTorusMk_eq_zero_iff {ι : Type*} {x : ι → ℝ} :
    projTorusMk x = 0 ↔ ∃ c : ℝ, x = c • (1 : ι → ℝ) := by
  rw [← map_zero projTorusMk, projTorusMk_eq_iff]
  simp

@[simp]
theorem projTorusMk_add_smul_one {ι : Type*} (x : ι → ℝ) (c : ℝ) :
    projTorusMk (x + c • (1 : ι → ℝ)) = projTorusMk x :=
  projTorusMk_eq_iff.mpr ⟨c, rfl⟩

@[simp]
theorem projTorusMk_sub_smul_one {ι : Type*} (x : ι → ℝ) (c : ℝ) :
    projTorusMk (x - c • (1 : ι → ℝ)) = projTorusMk x := by
  rw [sub_eq_add_neg, ← neg_smul, projTorusMk_add_smul_one]

/-- Every scalar multiple of `1` lies in the kernel of `projTorusMk`. -/
theorem projTorusMk_smul_one {ι : Type*} (c : ℝ) :
    projTorusMk (c • (1 : ι → ℝ)) = 0 :=
  projTorusMk_eq_zero_iff.mpr ⟨c, rfl⟩

@[simp]
theorem projTorusMk_one {ι : Type*} :
    projTorusMk (1 : ι → ℝ) = 0 := by
  simpa using projTorusMk_smul_one (ι := ι) 1

/-- When `ι` has at most one element, `ProjTorus ι` is a subsingleton. -/
instance instSubsingletonProjTorus (ι : Type*) [Subsingleton ι] : Subsingleton (ProjTorus ι) := by
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  obtain ⟨y, rfl⟩ := projTorusMk_surjective v
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · exact congrArg projTorusMk (Subsingleton.elim x y)
  · refine projTorusMk_eq_iff.mpr ⟨x i₀ - y i₀, funext fun i ↦ ?_⟩
    rw [Subsingleton.elim i i₀]
    simp

/-- When `ι` has at least two distinct elements, `ProjTorus ι` is nontrivial. -/
instance instNontrivialProjTorus (ι : Type*) [Nontrivial ι] : Nontrivial (ProjTorus ι) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine ⟨⟨projTorusMk (fun k ↦ if k = i then 1 else 0), 0, fun h ↦ ?_⟩⟩
  obtain ⟨c, hc⟩ := projTorusMk_eq_zero_iff.mp h
  have hi : (1 : ℝ) = c := by simpa using congrFun hc i
  have hj : (0 : ℝ) = c := by simpa [hij.symm] using congrFun hc j
  linarith

end ConstLineAndProjTorus

/-! ### 2. Orthant Boundary, Canonical Coordinates, and Zero-Sum Hyperplane -/

section OrthantSets

/-- The closed nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def orthantNonneg (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Definitional expansion of `PaperLib.Tropical.orthantNonneg`. -/
theorem orthantNonneg_def (ι : Type*) : orthantNonneg ι = {x | ∀ i, 0 ≤ x i} := by rfl

@[grind =]
theorem mem_orthantNonneg_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ orthantNonneg ι ↔ ∀ i, 0 ≤ x i := by rfl

/-- The boundary `{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}` of the nonnegative orthant. -/
def orthantBoundary (ι : Type*) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0}

/-- Definitional expansion of `PaperLib.Tropical.orthantBoundary`. -/
theorem orthantBoundary_def (ι : Type*) :
    orthantBoundary ι = {x | (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0} := by rfl

@[grind =]
theorem mem_orthantBoundary_iff {ι : Type*} {x : ι → ℝ} :
    x ∈ orthantBoundary ι ↔ (∀ i, 0 ≤ x i) ∧ ∃ i, x i = 0 := by rfl

/-- Every point of `orthantBoundary ι` belongs to `orthantNonneg ι`. -/
theorem orthantBoundary_subset_orthantNonneg (ι : Type*) :
    orthantBoundary ι ⊆ orthantNonneg ι :=
  fun _ h ↦ h.1

end OrthantSets

section CanonCoord

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private noncomputable def rawCanonCoord (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ x i - Finset.univ.inf' Finset.univ_nonempty x

private lemma inf'_add_smul_one (x : ι → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (x + c • (1 : ι → ℝ)) =
      Finset.univ.inf' Finset.univ_nonempty x + c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    exact (Finset.inf'_le (x + c • (1 : ι → ℝ)) (Finset.mem_univ i₀)).trans_eq (by simp [hi₀])
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    gcongr
    exact Finset.inf'_le x (Finset.mem_univ i)

private lemma rawCanonCoord_add_smul_one (x : ι → ℝ) (c : ℝ) :
    rawCanonCoord (x + c • (1 : ι → ℝ)) = rawCanonCoord x := by
  ext i
  rw [rawCanonCoord, rawCanonCoord, inf'_add_smul_one]
  simp

/-- The canonical coordinate representative `canonCoord u : ι → ℝ` of `u : ProjTorus ι` on the
boundary of the nonnegative orthant, given on `projTorusMk x` by subtracting the minimum coordinate
`Finset.univ.inf' Finset.univ_nonempty x`. -/
noncomputable def canonCoord (u : ProjTorus ι) : ι → ℝ :=
  Quotient.liftOn' u rawCanonCoord fun x y hxy ↦ by
    obtain ⟨c, hc⟩ := mem_constLine_iff.mp ((constLine ι).quotientRel_def.mp hxy)
    rw [sub_eq_iff_eq_add, add_comm] at hc
    rw [hc, rawCanonCoord_add_smul_one]

@[simp, grind =]
theorem canonCoord_projTorusMk (x : ι → ℝ) (i : ι) :
    canonCoord (projTorusMk x) i = x i - Finset.univ.inf' Finset.univ_nonempty x := by rfl

@[simp]
theorem canonCoord_zero : canonCoord (0 : ProjTorus ι) = 0 := by
  ext i
  rw [← map_zero projTorusMk, canonCoord_projTorusMk]
  simp

/-- Every canonical coordinate is nonnegative. -/
theorem canonCoord_nonneg (u : ProjTorus ι) (i : ι) : 0 ≤ canonCoord u i := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  rw [canonCoord_projTorusMk]
  exact sub_nonneg.mpr (Finset.inf'_le x (Finset.mem_univ i))

/-- Every element of `ProjTorus ι` has at least one vanishing canonical coordinate. -/
theorem exists_canonCoord_eq_zero (u : ProjTorus ι) : ∃ i : ι, canonCoord u i = 0 := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
  exact ⟨i, by simp [hi]⟩

@[simp]
theorem inf'_canonCoord (u : ProjTorus ι) :
    Finset.univ.inf' Finset.univ_nonempty (canonCoord u) = 0 := by
  refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ canonCoord_nonneg u i)
  obtain ⟨i, hi⟩ := exists_canonCoord_eq_zero u
  exact (Finset.inf'_le (canonCoord u) (Finset.mem_univ i)).trans_eq hi

/-- The canonical coordinate vector `canonCoord u` lies on `orthantBoundary ι`. -/
theorem canonCoord_mem_orthantBoundary (u : ProjTorus ι) :
    canonCoord u ∈ orthantBoundary ι :=
  ⟨canonCoord_nonneg u, exists_canonCoord_eq_zero u⟩

/-- The canonical coordinate vector `canonCoord u` lies in `orthantNonneg ι`. -/
theorem canonCoord_mem_orthantNonneg (u : ProjTorus ι) :
    canonCoord u ∈ orthantNonneg ι :=
  canonCoord_nonneg u

@[simp]
theorem projTorusMk_canonCoord (u : ProjTorus ι) :
    projTorusMk (canonCoord u) = u := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  have hEq : canonCoord (projTorusMk x) =
      x - (Finset.univ.inf' Finset.univ_nonempty x) • (1 : ι → ℝ) := by
    ext i
    simp [canonCoord_projTorusMk]
  rw [hEq, projTorusMk_sub_smul_one]

/-- The canonical coordinate map `canonCoord` is injective. -/
theorem canonCoord_injective : Function.Injective (canonCoord (ι := ι)) :=
  Function.LeftInverse.injective projTorusMk_canonCoord

@[simp]
theorem canonCoord_eq_zero_iff {u : ProjTorus ι} :
    canonCoord u = 0 ↔ u = 0 :=
  ⟨fun h ↦ canonCoord_injective (h.trans canonCoord_zero.symm), fun h ↦ h ▸ canonCoord_zero⟩

/-- Any vector already lying in `orthantBoundary ι` is fixed by `canonCoord ∘ projTorusMk`. -/
theorem canonCoord_projTorusMk_eq_self {x : ι → ℝ} (hx : x ∈ orthantBoundary ι) :
    canonCoord (projTorusMk x) = x := by
  obtain ⟨hnonneg, i₀, hi₀⟩ := hx
  have hinf : Finset.univ.inf' Finset.univ_nonempty x = 0 :=
    le_antisymm ((Finset.inf'_le x (Finset.mem_univ i₀)).trans_eq hi₀)
      (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ hnonneg i)
  ext i
  simp [canonCoord_projTorusMk, hinf]

/-- Nonnegative scalar homogeneity of `canonCoord`. -/
theorem canonCoord_smul (t : ℝ) (ht : 0 ≤ t) (u : ProjTorus ι) :
    canonCoord (t • u) = t • canonCoord u := by
  have hmem : t • canonCoord u ∈ orthantBoundary ι := by
    obtain ⟨i₀, hi₀⟩ := exists_canonCoord_eq_zero u
    exact ⟨fun i ↦ mul_nonneg ht (canonCoord_nonneg u i), i₀, by simp [hi₀]⟩
  calc
    canonCoord (t • u) = canonCoord (t • projTorusMk (canonCoord u)) := by
      rw [projTorusMk_canonCoord]
    _ = canonCoord (projTorusMk (t • canonCoord u)) := by rw [map_smul]
    _ = t • canonCoord u := canonCoord_projTorusMk_eq_self hmem

/-- Pointwise subadditivity of `canonCoord`. -/
theorem canonCoord_add_le (u v : ProjTorus ι) :
    canonCoord (u + v) ≤ canonCoord u + canonCoord v := by
  set z : ι → ℝ := canonCoord u + canonCoord v
  have hz : projTorusMk z = u + v := by
    simp [z, map_add]
  have hinf : 0 ≤ Finset.univ.inf' Finset.univ_nonempty z :=
    Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦
      add_nonneg (canonCoord_nonneg u i) (canonCoord_nonneg v i)
  intro i
  rw [← hz, canonCoord_projTorusMk]
  exact sub_le_self (z i) hinf

/-- Pointwise conic convexity inequality for `canonCoord` under nonnegative weights. -/
theorem canonCoord_combo_le {u v : ProjTorus ι} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    canonCoord (a • u + b • v) ≤ a • canonCoord u + b • canonCoord v :=
  (canonCoord_add_le (a • u) (b • v)).trans_eq
    (by rw [canonCoord_smul a ha u, canonCoord_smul b hb v])

/-- Continuity of the canonical coordinate map `canonCoord`. -/
@[continuity, fun_prop]
theorem continuous_canonCoord : Continuous (canonCoord (ι := ι)) := by
  rw [(constLine ι).isQuotientMap_mkQ.continuous_iff]
  have hinf : Continuous (fun x : ι → ℝ ↦ Finset.univ.inf' Finset.univ_nonempty x) :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ continuous_apply i
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : ι → ℝ ↦ canonCoord (projTorusMk x) i
  simp_rw [canonCoord_projTorusMk]
  exact (continuous_apply i).sub hinf

/-- The canonical homeomorphism between `ProjTorus ι` and the orthant boundary
`orthantBoundary ι`. -/
noncomputable def canonCoordHomeomorph : ProjTorus ι ≃ₜ orthantBoundary ι where
  toFun u := ⟨canonCoord u, canonCoord_mem_orthantBoundary u⟩
  invFun x := projTorusMk x.val
  left_inv := projTorusMk_canonCoord
  right_inv x := Subtype.ext (canonCoord_projTorusMk_eq_self x.property)
  continuous_toFun := continuous_canonCoord.subtype_mk _
  continuous_invFun := continuous_projTorusMk.comp continuous_subtypeVal

@[simp]
theorem canonCoordHomeomorph_apply (u : ProjTorus ι) :
    canonCoordHomeomorph u = ⟨canonCoord u, canonCoord_mem_orthantBoundary u⟩ := by rfl

@[simp]
theorem canonCoordHomeomorph_symm_apply (x : orthantBoundary ι) :
    canonCoordHomeomorph.symm x = projTorusMk (x : ι → ℝ) := by rfl

end CanonCoord

section ZeroSumHyperplane

/-- The zero-sum Euclidean hyperplane `{x : EuclideanSpace ℝ ι | ∑ i, x i = 0}`. -/
def zeroSumSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    have hx' : ∑ i, x i = 0 := hx
    have hy' : ∑ i, y i = 0 := hy
    change ∑ i, (x + y) i = 0
    simp [Finset.sum_add_distrib, hx', hy']
  smul_mem' c {x} hx := by
    have hx' : ∑ i, x i = 0 := hx
    change ∑ i, (c • x) i = 0
    simp [← Finset.mul_sum, hx']

/-- Carrier characterization of `PaperLib.Tropical.zeroSumSubmodule`. -/
theorem zeroSumSubmodule_def (ι : Type*) [Fintype ι] :
    (zeroSumSubmodule ι : Set (EuclideanSpace ℝ ι)) = {x | ∑ i, x i = 0} := by rfl

@[simp, grind =]
theorem mem_zeroSumSubmodule_iff {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} :
    x ∈ zeroSumSubmodule ι ↔ ∑ i, x i = 0 := by rfl

section Nonempty

variable {ι : Type*} [Fintype ι] [Nonempty ι]

private noncomputable def rawZeroSumLinear : (ι → ℝ) →ₗ[ℝ] zeroSumSubmodule ι where
  toFun x := ⟨WithLp.toLp 2 fun i ↦ x i - (∑ j, x j) / (Fintype.card ι : ℝ), by
    have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_sub_distrib, mul_div_cancel₀ _ hcard]⟩
  map_add' x y := by
    ext i
    simp only [Submodule.coe_add, PiLp.add_apply, Pi.add_apply, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, SetLike.val_smul, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    ring

private noncomputable def projTorusZeroSumLinearEquiv :
    ProjTorus ι ≃ₗ[ℝ] zeroSumSubmodule ι :=
  LinearEquiv.ofLinearMap
    ((constLine ι).liftQ rawZeroSumLinear (by
      intro x hx
      obtain ⟨c, rfl⟩ := mem_constLine_iff.mp hx
      have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      ext i
      simp [rawZeroSumLinear, hcard]))
    (projTorusMk.comp ((WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap.comp
      (zeroSumSubmodule ι).subtype))
    (by
      ext ⟨y, hy⟩ i
      have hsum : ∑ j, y j = 0 := mem_zeroSumSubmodule_iff.mp hy
      simp [projTorusMk_def, rawZeroSumLinear, hsum])
    (LinearMap.ext fun u ↦ by
      obtain ⟨x, rfl⟩ := projTorusMk_surjective u
      have hEq : (fun i ↦ x i - (∑ j, x j) / (Fintype.card ι : ℝ)) =
          x - ((∑ j, x j) / (Fintype.card ι : ℝ)) • (1 : ι → ℝ) := by
        ext i
        simp
      change projTorusMk (fun i ↦ x i - (∑ j, x j) / (Fintype.card ι : ℝ)) = projTorusMk x
      rw [hEq, projTorusMk_sub_smul_one])

/-- The continuous linear equivalence identifying `ProjTorus ι` with the Euclidean zero-sum
hyperplane `zeroSumSubmodule ι` via coordinate centering. -/
noncomputable def projTorusZeroSumEquiv : ProjTorus ι ≃L[ℝ] zeroSumSubmodule ι :=
  projTorusZeroSumLinearEquiv.toContinuousLinearEquiv

@[simp]
theorem projTorusZeroSumEquiv_apply (x : ι → ℝ) :
    (projTorusZeroSumEquiv (projTorusMk x) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 fun i ↦ x i - (∑ j, x j) / (Fintype.card ι : ℝ) := by
  simp [projTorusZeroSumEquiv, projTorusZeroSumLinearEquiv, projTorusMk_def, rawZeroSumLinear]

@[simp]
theorem projTorusZeroSumEquiv_symm_apply (y : zeroSumSubmodule ι) :
    projTorusZeroSumEquiv.symm y = projTorusMk (WithLp.ofLp (y : EuclideanSpace ℝ ι)) := by
  simp [projTorusZeroSumEquiv, projTorusZeroSumLinearEquiv]

end Nonempty

end ZeroSumHyperplane

/-! ### 3. Simplex Gauges, Asymmetric Tropical Distance, and Tropical $L^p$ Gauges -/

private lemma finset_rpow_sum_antitone {ι : Type*} (s : Finset ι) (a : ι → ℝ≥0) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∑ i ∈ s, a i ^ q) ^ (1 / q) ≤ (∑ i ∈ s, a i ^ p) ^ (1 / p) := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  induction s using Finset.induction_on with
  | empty => simp [hp.ne', hq.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    set Aq : ℝ≥0 := (∑ j ∈ s, a j ^ q) ^ (1 / q)
    set Ap : ℝ≥0 := (∑ j ∈ s, a j ^ p) ^ (1 / p)
    have hAq : Aq ^ q = ∑ j ∈ s, a j ^ q := by
      rw [← NNReal.rpow_mul, one_div_mul_cancel hq.ne', NNReal.rpow_one]
    have hAp : Ap ^ p = ∑ j ∈ s, a j ^ p := by
      rw [← NNReal.rpow_mul, one_div_mul_cancel hp.ne', NNReal.rpow_one]
    rw [← hAq, ← hAp]
    refine (NNReal.rpow_add_rpow_le (a i) Aq hp hpq).trans ?_
    gcongr

private lemma norm_toLp_mono {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) :
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_eq_ciSup, PiLp.norm_eq_ciSup]
    refine ciSup_mono (Finite.bddAbove_range _) fun i ↦ ?_
    rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i),
      Real.norm_of_nonneg ((hx i).trans (hxy i))]
    exact hxy i
  · have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp0, PiLp.norm_eq_sum hp0]
    refine Real.rpow_le_rpow
      (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le) (by positivity)
    rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.norm_of_nonneg (hx i),
      Real.norm_of_nonneg ((hx i).trans (hxy i))]
    exact hxy i

private lemma strictConvexSpace_piLp {ι : Type*} [Fintype ι] {p : ℝ≥0∞}
    (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
    StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ ℝ)) := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  have hr : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono hpt hp1
  have hr0 : 0 < p.toReal := zero_lt_one.trans hr
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne hxy ↦ hne ?_
  have hsum_one : ∀ z : PiLp p (fun _ : ι ↦ ℝ), ‖z‖ = 1 → ∑ i, |z i| ^ p.toReal = 1 := by
    intro z hz
    rw [PiLp.norm_eq_sum hr0] at hz
    have hs0 : 0 ≤ ∑ i, |z i| ^ p.toReal :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := congrArg (fun t : ℝ ↦ t ^ p.toReal) hz
    simpa [Real.norm_eq_abs, ← Real.rpow_mul hs0, inv_mul_cancel₀ hr0.ne'] using hpow
  have hx1 := hsum_one x hx
  have hy1 := hsum_one y hy
  have hm_norm : ‖(2⁻¹ : ℝ) • (x + y)‖ = 1 := by
    rw [norm_smul, hxy]
    norm_num
  have hm1 := hsum_one ((2⁻¹ : ℝ) • (x + y)) hm_norm
  have hterm_le : ∀ i : ι,
      |((2⁻¹ : ℝ) • (x + y)) i| ^ p.toReal ≤
        2⁻¹ * |x i| ^ p.toReal + 2⁻¹ * |y i| ^ p.toReal := by
    intro i
    have habs : |((2⁻¹ : ℝ) • (x + y)) i| ≤ 2⁻¹ * |x i| + 2⁻¹ * |y i| := by
      simpa [PiLp.smul_apply, PiLp.add_apply, mul_add, abs_mul] using
        abs_add_le (2⁻¹ * x i) (2⁻¹ * y i)
    have hpow : |((2⁻¹ : ℝ) • (x + y)) i| ^ p.toReal ≤ (2⁻¹ * |x i| + 2⁻¹ * |y i|) ^ p.toReal :=
      Real.rpow_le_rpow (abs_nonneg _) habs hr0.le
    have hconv := (convexOn_rpow hr.le).2 (abs_nonneg (x i)) (abs_nonneg (y i))
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    exact hpow.trans (by simpa [smul_eq_mul] using hconv)
  have hsum_eq : ∑ i, |((2⁻¹ : ℝ) • (x + y)) i| ^ p.toReal =
      ∑ i, (2⁻¹ * |x i| ^ p.toReal + 2⁻¹ * |y i| ^ p.toReal) := by
    rw [hm1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx1, hy1]
    norm_num
  have hall := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm_le i).mp hsum_eq
  ext i
  have hi := hall i (Finset.mem_univ i)
  have habs_le : |((2⁻¹ : ℝ) • (x + y)) i| ≤ 2⁻¹ * |x i| + 2⁻¹ * |y i| := by
    simpa [PiLp.smul_apply, PiLp.add_apply, mul_add, abs_mul] using
      abs_add_le (2⁻¹ * x i) (2⁻¹ * y i)
  have hpow_le : |((2⁻¹ : ℝ) • (x + y)) i| ^ p.toReal ≤
      (2⁻¹ * |x i| + 2⁻¹ * |y i|) ^ p.toReal :=
    Real.rpow_le_rpow (abs_nonneg _) habs_le hr0.le
  have habs_eq : |x i| = |y i| := by
    by_contra hne_abs
    have hstrict := (strictConvexOn_rpow hr).2 (abs_nonneg (x i)) (abs_nonneg (y i)) hne_abs
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    linarith
  have hmid_pow : |((2⁻¹ : ℝ) • (x + y)) i| ^ p.toReal = |x i| ^ p.toReal := by
    have hrhs : 2⁻¹ * |x i| ^ p.toReal + 2⁻¹ * |y i| ^ p.toReal = |x i| ^ p.toReal := by
      rw [habs_eq]
      ring
    exact hi.trans hrhs
  have hmid_abs : |((2⁻¹ : ℝ) • (x + y)) i| = |x i| := by
    have h1 := congrArg (fun t : ℝ ↦ t ^ (1 / p.toReal)) hmid_pow
    simpa [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hr0.ne'] using h1
  have hsum_abs : |x i + y i| = 2 * |x i| := by
    have h2 : |2⁻¹ * (x i + y i)| = |x i| := by
      simpa [PiLp.smul_apply, PiLp.add_apply, ← mul_add] using hmid_abs
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h2
    linarith
  rcases abs_eq_abs.mp habs_eq with hEq | hNeg
  · exact hEq
  · rw [hNeg, neg_add_cancel, abs_zero, abs_neg] at hsum_abs
    have hy0 : y i = 0 := abs_eq_zero.mp (by linarith)
    simp [hNeg, hy0]

section GaugesAndDistances

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The weighted simplex gauge `∑ i, w i * canonCoord u i` on `ProjTorus ι`. -/
noncomputable def simplexGauge (w : ι → ℝ) (u : ProjTorus ι) : ℝ :=
  ∑ i, w i * canonCoord u i

/-- Definitional expansion of `PaperLib.Tropical.simplexGauge`. -/
theorem simplexGauge_def (w : ι → ℝ) (u : ProjTorus ι) :
    simplexGauge w u = ∑ i, w i * canonCoord u i := by rfl

/-- Evaluation of `simplexGauge w` on a representative `projTorusMk x`. -/
theorem simplexGauge_projTorusMk (w x : ι → ℝ) :
    simplexGauge w (projTorusMk x) =
      ∑ i, w i * x i - (∑ i, w i) * Finset.univ.inf' Finset.univ_nonempty x := by
  simp only [simplexGauge_def, canonCoord_projTorusMk, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]

@[simp]
theorem simplexGauge_zero (w : ι → ℝ) : simplexGauge w (0 : ProjTorus ι) = 0 := by
  simp [simplexGauge_def]

/-- Nonnegativity of `simplexGauge w` for nonnegative weights `w`. -/
theorem simplexGauge_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (u : ProjTorus ι) :
    0 ≤ simplexGauge w u :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (canonCoord_nonneg u i)

/-- For every nonnegative weight vector `w`, `simplexGauge w` is a convex gauge on `ProjTorus ι`. -/
theorem isGauge_simplexGauge {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Convex.IsGauge (simplexGauge w) := by
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩, simplexGauge_nonneg hw, fun u t ht ↦ ?_⟩
  · have hle := canonCoord_combo_le (u := u) (v := v) ha hb
    calc
      simplexGauge w (a • u + b • v)
          ≤ ∑ i, w i * (a * canonCoord u i + b * canonCoord v i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw i)
      _ = a • simplexGauge w u + b • simplexGauge w v := by
            simp only [simplexGauge_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
  · simp only [simplexGauge_def, canonCoord_smul t ht u, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- When all weights `w i` are strictly positive, `simplexGauge w` is positive-definite. -/
theorem simplexGauge_eq_zero_iff {w : ι → ℝ} (hw : ∀ i, 0 < w i) {u : ProjTorus ι} :
    simplexGauge w u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ simplexGauge_zero w⟩
  have hall : ∀ i ∈ Finset.univ, w i * canonCoord u i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hw i).le (canonCoord_nonneg u i)).mp h
  exact canonCoord_eq_zero_iff.mp (funext fun i ↦
    (mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hw i).ne')

/-- Strict positivity of `simplexGauge w` off `0` for strictly positive weights `w`. -/
theorem simplexGauge_pos_of_ne_zero {w : ι → ℝ} (hw : ∀ i, 0 < w i) {u : ProjTorus ι}
    (hu : u ≠ 0) : 0 < simplexGauge w u :=
  (simplexGauge_nonneg (fun i ↦ (hw i).le) u).lt_of_ne' (mt (simplexGauge_eq_zero_iff hw).mp hu)

/-- Continuity of `simplexGauge w`. -/
@[continuity, fun_prop]
theorem continuous_simplexGauge (w : ι → ℝ) : Continuous (simplexGauge w) :=
  continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp continuous_canonCoord)

/-- The asymmetric tropical distance `d_△(a, b) = simplexGauge 1 (b - a)` on `ProjTorus ι`. -/
noncomputable def asymDist (a b : ProjTorus ι) : ℝ :=
  simplexGauge 1 (b - a)

/-- Definitional expansion of `PaperLib.Tropical.asymDist`. -/
theorem asymDist_def (a b : ProjTorus ι) : asymDist a b = simplexGauge 1 (b - a) := by rfl

/-- Explicit representative formula for `asymDist (projTorusMk x) (projTorusMk y)`. -/
theorem asymDist_projTorusMk (x y : ι → ℝ) :
    asymDist (projTorusMk x) (projTorusMk y) =
      ∑ i, (y i - x i) - (Fintype.card ι : ℝ) * Finset.univ.inf' Finset.univ_nonempty (y - x) := by
  rw [asymDist_def, ← map_sub, simplexGauge_projTorusMk]
  simp

@[simp]
theorem asymDist_self (a : ProjTorus ι) : asymDist a a = 0 := by
  simp [asymDist_def]

/-- Nonnegativity of `asymDist`. -/
theorem asymDist_nonneg (a b : ProjTorus ι) : 0 ≤ asymDist a b :=
  simplexGauge_nonneg (fun _ ↦ zero_le_one) (b - a)

@[simp]
theorem asymDist_eq_zero_iff {a b : ProjTorus ι} :
    asymDist a b = 0 ↔ a = b := by
  rw [asymDist_def, simplexGauge_eq_zero_iff (w := 1) (fun _ ↦ zero_lt_one), sub_eq_zero, eq_comm]

/-- Strict positivity of `asymDist a b` when `a ≠ b`. -/
theorem asymDist_pos_of_ne {a b : ProjTorus ι} (hab : a ≠ b) : 0 < asymDist a b :=
  simplexGauge_pos_of_ne_zero (w := 1) (fun _ ↦ zero_lt_one) (sub_ne_zero.mpr hab.symm)

/-- Directed triangle inequality for `asymDist`. -/
theorem asymDist_triangle (a b c : ProjTorus ι) :
    asymDist a c ≤ asymDist a b + asymDist b c := by
  have hsub : c - a = (b - a) + (c - b) := by abel
  rw [asymDist_def, hsub]
  exact (isGauge_simplexGauge (w := 1) (fun _ ↦ zero_le_one)).add_le (b - a) (c - b)

@[simp]
theorem asymDist_add_right (a b c : ProjTorus ι) :
    asymDist (a + c) (b + c) = asymDist a b := by
  simp [asymDist_def, add_sub_add_right_eq_sub]

@[simp]
theorem asymDist_add_left (c a b : ProjTorus ι) :
    asymDist (c + a) (c + b) = asymDist a b := by
  simp [asymDist_def, add_sub_add_left_eq_sub]

/-- Joint continuity of `asymDist`. -/
@[continuity]
theorem continuous_asymDist :
    Continuous fun p : ProjTorus ι × ProjTorus ι ↦ asymDist p.1 p.2 :=
  (continuous_simplexGauge 1).comp (continuous_snd.sub continuous_fst)

/-- The tropical `L^p` gauge `‖WithLp.toLp p (canonCoord u)‖` on `ProjTorus ι`. -/
noncomputable def lpGauge (p : ℝ≥0∞) (u : ProjTorus ι) : ℝ :=
  ‖WithLp.toLp p (canonCoord u)‖

/-- Definitional expansion of `PaperLib.Tropical.lpGauge`. -/
theorem lpGauge_def (p : ℝ≥0∞) (u : ProjTorus ι) :
    lpGauge p u = ‖WithLp.toLp p (canonCoord u)‖ := by rfl

@[simp]
theorem lpGauge_zero (p : ℝ≥0∞) : lpGauge p (0 : ProjTorus ι) = 0 := by
  rw [lpGauge_def, canonCoord_zero]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [PiLp.norm_eq_card]
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · simp
    · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
      simp [PiLp.norm_eq_sum hp, hp.ne']

/-- Nonnegativity of `lpGauge p u` for all `p : ℝ≥0∞`. -/
theorem lpGauge_nonneg (p : ℝ≥0∞) (u : ProjTorus ι) : 0 ≤ lpGauge p u := by
  rw [lpGauge_def]
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rcases eq_or_ne p ⊤ with rfl | hpt
    · rw [PiLp.norm_eq_ciSup]
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact (norm_nonneg _).trans
        (le_ciSup (f := fun i ↦ ‖(WithLp.toLp ⊤ (canonCoord u)) i‖) (Finite.bddAbove_range _) i₀)
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Explicit `ℓ^p` sum formula for `lpGauge p u` when `0 < p < ⊤`. -/
theorem lpGauge_of_lt_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (u : ProjTorus ι) :
    lpGauge p u = (∑ i, canonCoord u i ^ p.toReal) ^ (1 / p.toReal) := by
  rw [lpGauge_def, PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hpt)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_of_nonneg (canonCoord_nonneg u i)]

/-- For `p = ⊤`, `lpGauge ⊤ u` equals the maximum canonical coordinate of `u`. -/
theorem lpGauge_top_eq_sup' (u : ProjTorus ι) :
    lpGauge ⊤ u = Finset.univ.sup' Finset.univ_nonempty (canonCoord u) := by
  rw [lpGauge_def, PiLp.norm_eq_ciSup]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ ?_
    rw [PiLp.toLp_apply, Real.norm_of_nonneg (canonCoord_nonneg u i)]
    exact Finset.le_sup' (canonCoord u) (Finset.mem_univ i)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    have hnorm : canonCoord u i = ‖(WithLp.toLp ⊤ (canonCoord u)) i‖ :=
      (Real.norm_of_nonneg (canonCoord_nonneg u i)).symm
    exact hnorm.trans_le
      (le_ciSup (f := fun j ↦ ‖(WithLp.toLp ⊤ (canonCoord u)) j‖) (Finite.bddAbove_range _) i)

/-- Oscillation formula `max x - min x` for `lpGauge ⊤ (projTorusMk x)`. -/
theorem lpGauge_top_projTorusMk (x : ι → ℝ) :
    lpGauge ⊤ (projTorusMk x) =
      Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x := by
  rw [lpGauge_top_eq_sup']
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [canonCoord_projTorusMk]
    exact sub_le_sub_right (Finset.le_sup' x (Finset.mem_univ i)) _
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    rw [hi₀]
    exact Finset.le_sup' (f := canonCoord (projTorusMk x)) (Finset.mem_univ i₀)

/-- Identification of `lpGauge 1 u` with `asymDist 0 u`. -/
theorem lpGauge_one_eq_asymDist (u : ProjTorus ι) :
    lpGauge 1 u = asymDist 0 u := by
  rw [lpGauge_def, PiLp.norm_eq_of_L1, asymDist_def, sub_zero, simplexGauge_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_of_nonneg (canonCoord_nonneg u i), Pi.one_apply, one_mul]

/-- Identification of `asymDist a b` with `lpGauge 1 (b - a)`. -/
theorem asymDist_eq_lpGauge_one (a b : ProjTorus ι) :
    asymDist a b = lpGauge 1 (b - a) := by
  rw [lpGauge_one_eq_asymDist, asymDist_def, asymDist_def, sub_zero]

/-- For every `1 ≤ p`, `lpGauge p` is a convex gauge on `ProjTorus ι`. -/
theorem isGauge_lpGauge {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Convex.IsGauge (lpGauge (ι := ι) p) := by
  refine ⟨⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩, lpGauge_nonneg p, fun u t ht ↦ ?_⟩
  · have hmono := norm_toLp_mono (p := p) (canonCoord_nonneg (a • u + b • v))
      (canonCoord_combo_le (u := u) (v := v) ha hb)
    calc
      lpGauge p (a • u + b • v)
          ≤ ‖WithLp.toLp p (a • canonCoord u + b • canonCoord v)‖ := hmono
      _ = ‖a • WithLp.toLp p (canonCoord u) + b • WithLp.toLp p (canonCoord v)‖ := by
            rw [WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
      _ ≤ ‖a • WithLp.toLp p (canonCoord u)‖ + ‖b • WithLp.toLp p (canonCoord v)‖ :=
            norm_add_le _ _
      _ = a • lpGauge p u + b • lpGauge p v := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
              smul_eq_mul, smul_eq_mul, lpGauge_def, lpGauge_def]
  · rw [lpGauge_def, canonCoord_smul t ht u, WithLp.toLp_smul, norm_smul,
      Real.norm_of_nonneg ht, lpGauge_def]

/-- Positive definiteness of `lpGauge p` for all `p ≠ 0`. -/
theorem lpGauge_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) {u : ProjTorus ι} :
    lpGauge p u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ lpGauge_zero p⟩
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [lpGauge_top_eq_sup'] at h
    refine canonCoord_eq_zero_iff.mp (funext fun i ↦ le_antisymm ?_ (canonCoord_nonneg u i))
    exact (Finset.le_sup' (canonCoord u) (Finset.mem_univ i)).trans_eq h
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos hp hpt
    rw [lpGauge_of_lt_top hp hpt] at h
    have hsum_nonneg : 0 ≤ ∑ i, canonCoord u i ^ p.toReal :=
      Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (canonCoord_nonneg u i) _
    have hsum : ∑ i, canonCoord u i ^ p.toReal = 0 := by
      have hr := congrArg (fun z : ℝ ↦ z ^ p.toReal) h
      simpa [← Real.rpow_mul hsum_nonneg, inv_mul_cancel₀ hp0.ne', hp0.ne'] using hr
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Real.rpow_nonneg (canonCoord_nonneg u i) _).mp hsum
    refine canonCoord_eq_zero_iff.mp (funext fun i ↦ ?_)
    have hi := hall i (Finset.mem_univ i)
    exact (Real.rpow_eq_zero (canonCoord_nonneg u i) hp0.ne').mp hi

/-- Strict positivity of `lpGauge p u` off `0` for all `p ≠ 0`. -/
theorem lpGauge_pos_of_ne_zero {p : ℝ≥0∞} (hp : p ≠ 0) {u : ProjTorus ι} (hu : u ≠ 0) :
    0 < lpGauge p u :=
  (lpGauge_nonneg p u).lt_of_ne' (mt (lpGauge_eq_zero_iff hp).mp hu)

@[simp]
theorem lpGauge_top_neg (u : ProjTorus ι) :
    lpGauge ⊤ (-u) = lpGauge ⊤ u := by
  obtain ⟨x, rfl⟩ := projTorusMk_surjective u
  rw [← map_neg, lpGauge_top_projTorusMk, lpGauge_top_projTorusMk]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (-x) =
      -Finset.univ.inf' Finset.univ_nonempty x := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      exact neg_le_neg (Finset.inf'_le x (Finset.mem_univ i))
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
      rw [hi₀]
      exact Finset.le_sup' (f := -x) (Finset.mem_univ i₀)
  have hinf : Finset.univ.inf' Finset.univ_nonempty (-x) =
      -Finset.univ.sup' Finset.univ_nonempty x := by
    refine le_antisymm ?_ ?_
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
      rw [hi₀]
      exact Finset.inf'_le (-x) (Finset.mem_univ i₀)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
      exact neg_le_neg (Finset.le_sup' x (Finset.mem_univ i))
  rw [hsup, hinf]
  ring

/-- For `1 < p < ⊤`, `lpGauge p` is a strict gauge on `ProjTorus ι`. -/
theorem isStrictGauge_lpGauge {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤) :
    Convex.IsStrictGauge (lpGauge (ι := ι) p) := by
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  let _ : StrictConvexSpace ℝ (PiLp p (fun _ : ι ↦ ℝ)) := strictConvexSpace_piLp hp1 hpt
  refine ⟨isGauge_lpGauge, fun u v hu hv huv ↦ ?_⟩
  set x : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (canonCoord u)
  set y : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p (canonCoord v)
  have hx : x ≠ 0 := fun h ↦ hu (canonCoord_eq_zero_iff.mp ((WithLp.toLp_eq_zero p).mp h))
  have hy : y ≠ 0 := fun h ↦ hv (canonCoord_eq_zero_iff.mp ((WithLp.toLp_eq_zero p).mp h))
  have hnot_ray : ¬SameRay ℝ x y := fun hray ↦ by
    obtain ⟨r, hr, hxy⟩ := hray.exists_pos_right hx hy
    have hcoord : canonCoord u = r • canonCoord v := by
      simpa [x, y, ← WithLp.toLp_smul] using congrArg WithLp.ofLp hxy
    refine huv (Convex.mem_ray_singleton_iff.mpr ⟨r, hr.le, ?_⟩)
    rw [← projTorusMk_canonCoord u, hcoord, map_smul, projTorusMk_canonCoord]
  have hmono : lpGauge p (u + v) ≤ ‖x + y‖ := by
    simpa [lpGauge_def, x, y, WithLp.toLp_add] using
      norm_toLp_mono (p := p) (canonCoord_nonneg (u + v)) (canonCoord_add_le u v)
  exact hmono.trans_lt (norm_add_lt_of_not_sameRay hnot_ray)

/-- Strict convexity of the unit `lpGauge p`-sphere for `1 < p < ⊤`: any nontrivial open convex
combination of distinct unit-gauge vectors has `lpGauge p` strictly less than `1`. -/
theorem lpGauge_combo_lt_one {p : ℝ≥0∞} (hp1 : 1 < p) (hpt : p ≠ ⊤)
    {u v : ProjTorus ι} (huv : u ≠ v) (hu : lpGauge p u = 1) (hv : lpGauge p v = 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    lpGauge p (t • u + (1 - t) • v) < 1 := by
  have hstrict := isStrictGauge_lpGauge (ι := ι) hp1 hpt
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have htu : t • u ≠ 0 := fun h ↦ by
    have := congrArg (lpGauge p) h
    rw [hstrict.isGauge.posHom u ht0.le, hu, lpGauge_zero] at this
    linarith
  have htv : (1 - t) • v ≠ 0 := fun h ↦ by
    have := congrArg (lpGauge p) h
    rw [hstrict.isGauge.posHom v ht1'.le, hv, lpGauge_zero] at this
    linarith
  have hray : t • u ∉ Convex.ray ({(1 - t) • v} : Set (ProjTorus ι)) := fun hmem ↦ by
    obtain ⟨s, hs, hEq⟩ := Convex.mem_ray_singleton_iff.mp hmem
    have hnorm := congrArg (lpGauge p) hEq
    rw [hstrict.isGauge.posHom u ht0.le, smul_smul,
      hstrict.isGauge.posHom v (mul_nonneg hs ht1'.le), hu, hv, mul_one, mul_one] at hnorm
    rw [smul_smul, ← hnorm] at hEq
    exact huv (smul_right_injective (ProjTorus ι) ht0.ne' hEq)
  calc
    lpGauge p (t • u + (1 - t) • v)
        < lpGauge p (t • u) + lpGauge p ((1 - t) • v) := hstrict.add_lt htu htv hray
    _ = 1 := by
        rw [hstrict.isGauge.posHom u ht0.le, hstrict.isGauge.posHom v ht1'.le, hu, hv]
        ring

/-- Monotonicity of tropical `L^p` gauges in the exponent: `lpGauge q u ≤ lpGauge p u` whenever
`1 ≤ p ≤ q`. -/
theorem lpGauge_antitone {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (u : ProjTorus ι) :
    lpGauge q u ≤ lpGauge p u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ⊤ with rfl | hpt
  · obtain rfl : q = ⊤ := top_unique hpq
    exact le_rfl
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    rcases eq_or_ne q ⊤ with rfl | hqt
    · rw [lpGauge_top_eq_sup', lpGauge_of_lt_top hp0 hpt]
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (canonCoord u)
      rw [hi₀]
      have hsingle : canonCoord u i₀ ^ p.toReal ≤ ∑ i, canonCoord u i ^ p.toReal :=
        Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (canonCoord_nonneg u i) _)
          (Finset.mem_univ i₀)
      calc
        canonCoord u i₀
            = (canonCoord u i₀ ^ p.toReal) ^ (1 / p.toReal) := by
              rw [← Real.rpow_mul (canonCoord_nonneg u i₀), mul_one_div_cancel hp_pos.ne',
                Real.rpow_one]
        _ ≤ (∑ i, canonCoord u i ^ p.toReal) ^ (1 / p.toReal) :=
              Real.rpow_le_rpow (Real.rpow_nonneg (canonCoord_nonneg u i₀) _) hsingle
                (by positivity)
    · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
      have hpq_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqt hpq
      rw [lpGauge_of_lt_top hq0 hqt, lpGauge_of_lt_top hp0 hpt]
      let a : ι → ℝ≥0 := fun i ↦ ⟨canonCoord u i, canonCoord_nonneg u i⟩
      have hnn :=
        NNReal.coe_le_coe.mpr (finset_rpow_sum_antitone Finset.univ a hp_pos hpq_real)
      push_cast [a] at hnn
      exact hnn

/-- Continuity of `lpGauge p` for `1 ≤ p`. -/
@[continuity, fun_prop]
theorem continuous_lpGauge {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (lpGauge (ι := ι) p) :=
  (isGauge_lpGauge (p := p)).continuous_of_finiteDimensional

/-- The symmetric tropical oscillation metric `symmDist a b = lpGauge ⊤ (b - a)` on
`ProjTorus ι`. -/
noncomputable def symmDist (a b : ProjTorus ι) : ℝ :=
  lpGauge ⊤ (b - a)

/-- Definitional expansion of `PaperLib.Tropical.symmDist`. -/
theorem symmDist_def (a b : ProjTorus ι) : symmDist a b = lpGauge ⊤ (b - a) := by rfl

/-- Explicit oscillation formula for `symmDist (projTorusMk x) (projTorusMk y)`. -/
theorem symmDist_projTorusMk (x y : ι → ℝ) :
    symmDist (projTorusMk x) (projTorusMk y) =
      Finset.univ.sup' Finset.univ_nonempty (y - x) -
        Finset.univ.inf' Finset.univ_nonempty (y - x) := by
  rw [symmDist_def, ← map_sub, lpGauge_top_projTorusMk]

@[simp]
theorem symmDist_self (a : ProjTorus ι) : symmDist a a = 0 := by
  simp [symmDist_def]

/-- Symmetry of `symmDist`. -/
theorem symmDist_comm (a b : ProjTorus ι) : symmDist a b = symmDist b a := by
  rw [symmDist_def, symmDist_def, ← neg_sub b a, lpGauge_top_neg]

/-- Nonnegativity of `symmDist`. -/
theorem symmDist_nonneg (a b : ProjTorus ι) : 0 ≤ symmDist a b :=
  lpGauge_nonneg ⊤ (b - a)

@[simp]
theorem symmDist_eq_zero_iff {a b : ProjTorus ι} :
    symmDist a b = 0 ↔ a = b := by
  rw [symmDist_def, lpGauge_eq_zero_iff ENNReal.top_ne_zero, sub_eq_zero, eq_comm]

/-- Strict positivity of `symmDist a b` when `a ≠ b`. -/
theorem symmDist_pos_of_ne {a b : ProjTorus ι} (hab : a ≠ b) : 0 < symmDist a b :=
  lpGauge_pos_of_ne_zero ENNReal.top_ne_zero (sub_ne_zero.mpr hab.symm)

/-- Triangle inequality for `symmDist`. -/
theorem symmDist_triangle (a b c : ProjTorus ι) :
    symmDist a c ≤ symmDist a b + symmDist b c := by
  have hsub : c - a = (b - a) + (c - b) := by abel
  rw [symmDist_def, hsub]
  exact (isGauge_lpGauge (p := ⊤)).add_le (b - a) (c - b)

@[simp]
theorem symmDist_add_right (a b c : ProjTorus ι) :
    symmDist (a + c) (b + c) = symmDist a b := by
  simp [symmDist_def, add_sub_add_right_eq_sub]

@[simp]
theorem symmDist_add_left (c a b : ProjTorus ι) :
    symmDist (c + a) (c + b) = symmDist a b := by
  simp [symmDist_def, add_sub_add_left_eq_sub]

/-- Joint continuity of `symmDist`. -/
@[continuity]
theorem continuous_symmDist :
    Continuous fun p : ProjTorus ι × ProjTorus ι ↦ symmDist p.1 p.2 :=
  (continuous_lpGauge (p := ⊤)).comp (continuous_snd.sub continuous_fst)

end GaugesAndDistances

/-! ### 4. Concrete Intended-Domain Witnesses on `ProjTorus (Fin 3)` -/

section Witnesses

/-- Concrete witnesses on `ProjTorus (Fin 3)` demonstrating asymmetry of `asymDist`, symmetry of
`symmDist`, strict gauge convexity of `lpGauge 2` with strict midpoint contraction on the unit
sphere, and failure of strict gauge convexity at the endpoints `p = 1` and `p = ⊤`. -/
private theorem exists_projTorus_fin_three_witnesses :
    (∃ a b : ProjTorus (Fin 3), asymDist a b = 2 ∧ asymDist b a = 1 ∧ asymDist a b ≠ asymDist b a ∧
      symmDist a b = 1 ∧ symmDist b a = 1) ∧
    (∀ a b : ProjTorus (Fin 3), symmDist a b = symmDist b a) ∧
    Convex.IsStrictGauge (lpGauge (ι := Fin 3) 2) ∧
    (∃ u v : ProjTorus (Fin 3), u ≠ v ∧ lpGauge 2 u = 1 ∧ lpGauge 2 v = 1 ∧
      lpGauge 2 ((2⁻¹ : ℝ) • u + (2⁻¹ : ℝ) • v) < 1) ∧
    ¬Convex.IsStrictGauge (lpGauge (ι := Fin 3) 1) ∧
    ¬Convex.IsStrictGauge (lpGauge (ι := Fin 3) ⊤) := by
  set e₁ : ProjTorus (Fin 3) := projTorusMk ![0, 1, 0]
  set e₂ : ProjTorus (Fin 3) := projTorusMk ![0, 0, 1]
  set w : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  have he₁_coord : canonCoord e₁ = ![0, 1, 0] :=
    canonCoord_projTorusMk_eq_self ⟨fun i ↦ by fin_cases i <;> norm_num, 0, rfl⟩
  have he₂_coord : canonCoord e₂ = ![0, 0, 1] :=
    canonCoord_projTorusMk_eq_self ⟨fun i ↦ by fin_cases i <;> norm_num, 0, rfl⟩
  have hw_coord : canonCoord w = ![0, 1, 1] :=
    canonCoord_projTorusMk_eq_self ⟨fun i ↦ by fin_cases i <;> norm_num, 0, rfl⟩
  have hneg_w_coord : canonCoord (-w) = ![1, 0, 0] := by
    have hEq : -w = projTorusMk ![1, 0, 0] := by
      rw [← map_neg]
      exact projTorusMk_eq_iff.mpr ⟨-1, by ext i; fin_cases i <;> norm_num⟩
    rw [hEq]
    exact canonCoord_projTorusMk_eq_self ⟨fun i ↦ by fin_cases i <;> norm_num, 1, rfl⟩
  have he₁₂_ne : e₁ ≠ e₂ := fun h ↦ by
    have h1 := congrFun (congrArg canonCoord h) 1
    simp [he₁_coord, he₂_coord] at h1
  have he₁_l2 : lpGauge 2 e₁ = 1 := by
    rw [lpGauge_of_lt_top (by norm_num) (by simp), he₁_coord, Fin.sum_univ_three]
    norm_num
  have he₂_l2 : lpGauge 2 e₂ = 1 := by
    rw [lpGauge_of_lt_top (by norm_num) (by simp), he₂_coord, Fin.sum_univ_three]
    norm_num
  have he₁0 : e₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrArg canonCoord h) 1
    simp [he₁_coord] at this
  have hw_top : lpGauge ⊤ w = 1 := by
    rw [lpGauge_top_eq_sup', hw_coord]
    refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      (Finset.le_sup' (f := (![0, 1, 1] : Fin 3 → ℝ)) (Finset.mem_univ 1))
    fin_cases i <;> norm_num
  have hsymm0w : symmDist 0 w = 1 := by
    rw [symmDist_def, sub_zero, hw_top]
  refine ⟨⟨0, w, ?_, ?_, ?_, hsymm0w, (symmDist_comm w 0).trans hsymm0w⟩, symmDist_comm,
    isStrictGauge_lpGauge (by norm_num) (by simp),
    ⟨e₁, e₂, he₁₂_ne, he₁_l2, he₂_l2, ?_⟩, ?_, ?_⟩
  · simp only [asymDist_def, sub_zero, simplexGauge_def, Pi.one_apply, one_mul, hw_coord,
      Fin.sum_univ_three]
    norm_num
  · simp [asymDist_def, simplexGauge_def, hneg_w_coord, Fin.sum_univ_three]
  · simp only [asymDist_def, sub_zero, zero_sub, simplexGauge_def, Pi.one_apply, one_mul, hw_coord,
      hneg_w_coord, Fin.sum_univ_three]
    norm_num
  · have hmid := lpGauge_combo_lt_one (p := 2) (by norm_num) (by simp) he₁₂_ne he₁_l2 he₂_l2
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
    simpa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hmid
  · intro hstrict
    have he₂0 : e₂ ≠ 0 := fun h ↦ by
      have := congrFun (congrArg canonCoord h) 2
      simp [he₂_coord] at this
    have hray : e₁ ∉ Convex.ray ({e₂} : Set (ProjTorus (Fin 3))) := fun hmem ↦ by
      obtain ⟨t, ht, hEq⟩ := Convex.mem_ray_singleton_iff.mp hmem
      have h1 := congrFun (congrArg canonCoord hEq) 1
      rw [canonCoord_smul t ht, he₁_coord, he₂_coord] at h1
      simp at h1
    have hlt := hstrict.add_lt he₁0 he₂0 hray
    have hsum : e₁ + e₂ = w := by
      rw [← map_add]
      congr 1
      ext i
      fin_cases i <;> norm_num
    rw [hsum, lpGauge_one_eq_asymDist, lpGauge_one_eq_asymDist, lpGauge_one_eq_asymDist] at hlt
    simp only [asymDist_def, sub_zero, simplexGauge_def, Pi.one_apply, one_mul, hw_coord,
      he₁_coord, he₂_coord, Fin.sum_univ_three] at hlt
    norm_num at hlt
  · intro hstrict
    have hw0 : w ≠ 0 := fun h ↦ by
      have := congrFun (congrArg canonCoord h) 1
      simp [hw_coord] at this
    have hray : e₁ ∉ Convex.ray ({w} : Set (ProjTorus (Fin 3))) := fun hmem ↦ by
      obtain ⟨t, ht, hEq⟩ := Convex.mem_ray_singleton_iff.mp hmem
      have h1 := congrFun (congrArg canonCoord hEq) 1
      have h2 := congrFun (congrArg canonCoord hEq) 2
      rw [canonCoord_smul t ht, he₁_coord, hw_coord] at h1 h2
      simp at h1 h2
      linarith
    have hlt := hstrict.add_lt he₁0 hw0 hray
    have hsum_coord : canonCoord (e₁ + w) = ![0, 2, 1] := by
      have hEq : e₁ + w = projTorusMk ![0, 2, 1] := by
        rw [← map_add]
        congr 1
        ext i
        fin_cases i <;> norm_num
      rw [hEq]
      exact canonCoord_projTorusMk_eq_self ⟨fun i ↦ by fin_cases i <;> norm_num, 0, rfl⟩
    have hlhs : lpGauge ⊤ (e₁ + w) = 2 := by
      rw [lpGauge_top_eq_sup', hsum_coord]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
        (Finset.le_sup' (f := (![0, 2, 1] : Fin 3 → ℝ)) (Finset.mem_univ 1))
      fin_cases i <;> norm_num
    have he₁_top : lpGauge ⊤ e₁ = 1 := by
      rw [lpGauge_top_eq_sup', he₁_coord]
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
        (Finset.le_sup' (f := (![0, 1, 0] : Fin 3 → ℝ)) (Finset.mem_univ 1))
      fin_cases i <;> norm_num
    linarith

end Witnesses

end PaperLib.Tropical
