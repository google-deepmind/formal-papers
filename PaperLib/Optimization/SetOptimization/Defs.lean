module

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Multiobjective.Basic

/-!
# Set Optimization: Epsilon-Weak Efficiency, Set Order Relations, and External Stability

Foundational theory for multiobjective `ε`-weak and strong Pareto efficiency, lower/upper set
order relations, set-valued weak efficiency, Pareto minimal sets, and compact external stability,
with bridges to `EuclideanSpace ℝ ι` via `WithLp.equiv 2 (ι → ℝ)` and `ProperCone.nonnegOrthant`.

## Main declarations

- `Multiobjective.IsEpsWeaklyEfficient`, `Multiobjective.isEpsWeaklyEfficient_zero_iff`,
  `Multiobjective.IsEpsWeaklyEfficient.mono`,
  `Multiobjective.IsWeaklyEfficient.isEpsWeaklyEfficient`,
  `Multiobjective.isEpsWeaklyEfficient_iff_exists_le`,
  `Multiobjective.isEpsWeaklyEfficient_of_isMinOn_coord`, `Multiobjective.IsStronglyEfficient`,
  `Multiobjective.IsStronglyEfficient.isEfficient`.
- `SetOptimization.nonnegCone`, `SetOptimization.posCone`,
  `SetOptimization.interior_nonnegCone_eq_posCone`, `SetOptimization.SetLowerLe`,
  `SetOptimization.SetLowerLt`, `SetOptimization.SetUpperLe`, `SetOptimization.SetUpperLt`,
  `SetOptimization.IsSetLowerWeaklyEfficient`, `SetOptimization.IsSetUpperWeaklyEfficient`,
  `SetOptimization.wargminLower`, `SetOptimization.wargminUpper`,
  `SetOptimization.paretoMinimalSet`, `SetOptimization.exists_mem_paretoMinimalSet_le_of_isCompact`,
  `SetOptimization.paretoMinimalSet_nonempty_of_isCompact`.
- `SetOptimization.euclidSetLowerLe`, `SetOptimization.euclidSetLowerLt`,
  `SetOptimization.euclidSetUpperLe`, `SetOptimization.euclidSetUpperLt`,
  `SetOptimization.IsEuclidSetLowerWeaklyEfficient`,
  `SetOptimization.IsEuclidSetUpperWeaklyEfficient`, `SetOptimization.euclidWargminLower`,
  `SetOptimization.euclidWargminUpper`, `SetOptimization.euclidParetoMinimalSet`,
  `SetOptimization.euclidParetoMinimalSet_ncard_eq`,
  `SetOptimization.exists_mem_euclidParetoMinimalSet_le_of_isCompact`,
  `SetOptimization.euclidParetoMinimalSet_nonempty_of_isCompact`.

## References

* Gabriele Eichfelder, Ernest Quintana, *Set-based Robust Optimization of Uncertain
  Multiobjective Problems via Epigraphical Reformulations*, arXiv:2212.14018 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Multiobjective

/-! ### Epsilon-weak Pareto efficiency -/

section EpsWeaklyEfficient

variable {U ι : Type*}

/-- `uStar` is `ε`-weakly Pareto efficient on `S` for `J` if `uStar ∈ S` and no `u ∈ S` strongly
dominates `fun i ↦ J uStar i - ε`. -/
def IsEpsWeaklyEfficient (ε : ℝ) (S : Set U) (J : U → ι → ℝ) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (fun i ↦ J uStar i - ε)

theorem isEpsWeaklyEfficient_def (ε : ℝ) (S : Set U) (J : U → ι → ℝ) (uStar : U) :
    IsEpsWeaklyEfficient ε S J uStar =
      (uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (fun i ↦ J uStar i - ε)) := rfl

@[simp, grind =]
theorem isEpsWeaklyEfficient_iff {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsEpsWeaklyEfficient ε S J uStar ↔
      uStar ∈ S ∧ ∀ u ∈ S, ¬ StronglyDominates (J u) (fun i ↦ J uStar i - ε) := Iff.rfl

theorem IsEpsWeaklyEfficient.mem {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsEpsWeaklyEfficient ε S J uStar) : uStar ∈ S := h.1

theorem IsEpsWeaklyEfficient.not_stronglyDominates {ε : ℝ} {S : Set U} {J : U → ι → ℝ}
    {uStar u : U} (h : IsEpsWeaklyEfficient ε S J uStar) (hu : u ∈ S) :
    ¬ StronglyDominates (J u) (fun i ↦ J uStar i - ε) := h.2 u hu

/-- `0`-weak Pareto efficiency coincides with `IsWeaklyEfficient`. -/
theorem isEpsWeaklyEfficient_zero_iff {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsEpsWeaklyEfficient 0 S J uStar ↔ IsWeaklyEfficient S J uStar := by
  simp only [isEpsWeaklyEfficient_iff, sub_zero, isWeaklyEfficient_iff]

/-- Monotonicity of `IsEpsWeaklyEfficient` in the tolerance `ε`. -/
theorem IsEpsWeaklyEfficient.mono {ε₁ ε₂ : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsEpsWeaklyEfficient ε₁ S J uStar) (hε : ε₁ ≤ ε₂) :
    IsEpsWeaklyEfficient ε₂ S J uStar :=
  ⟨h.mem, fun u hu hdom ↦ h.not_stronglyDominates hu fun i ↦ lt_of_lt_of_le (hdom i) (by linarith)⟩

/-- Every weakly Pareto-efficient decision is `ε`-weakly Pareto efficient for `0 ≤ ε`. -/
theorem IsWeaklyEfficient.isEpsWeaklyEfficient {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (h : IsWeaklyEfficient S J uStar) (hε : 0 ≤ ε) : IsEpsWeaklyEfficient ε S J uStar :=
  (isEpsWeaklyEfficient_zero_iff.mpr h).mono hε

/-- Coordinatewise non-strict inequality characterization of `IsEpsWeaklyEfficient`. -/
theorem isEpsWeaklyEfficient_iff_exists_le {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsEpsWeaklyEfficient ε S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ∃ i, J uStar i - ε ≤ J u i := by
  simp only [isEpsWeaklyEfficient_iff, stronglyDominates_iff, not_forall, not_lt]

/-- Additive-shift form of `isEpsWeaklyEfficient_iff_exists_le`: `J uStar i ≤ J u i + ε`. -/
theorem isEpsWeaklyEfficient_iff_exists_le_add {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U} :
    IsEpsWeaklyEfficient ε S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, ∃ i, J uStar i ≤ J u i + ε := by
  simp only [isEpsWeaklyEfficient_iff_exists_le, sub_le_iff_le_add]

/-- Restriction of `IsEpsWeaklyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsEpsWeaklyEfficient.of_subset {ε : ℝ} {S T : Set U} {J : U → ι → ℝ} {uStar : U}
    (hT : IsEpsWeaklyEfficient ε T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsEpsWeaklyEfficient ε S J uStar := ⟨huStar, fun _ hu ↦ hT.not_stronglyDominates (hST hu)⟩

/-- An `ε`-minimizer of a single coordinate `J · i₀` on `S` is `ε`-weakly Pareto efficient. -/
theorem isEpsWeaklyEfficient_of_sub_le_coord {ε : ℝ} {S : Set U} {J : U → ι → ℝ} {uStar : U}
    (i₀ : ι) (huStar : uStar ∈ S) (hmin : ∀ u ∈ S, J uStar i₀ - ε ≤ J u i₀) :
    IsEpsWeaklyEfficient ε S J uStar :=
  isEpsWeaklyEfficient_iff_exists_le.mpr ⟨huStar, fun u hu ↦ ⟨i₀, hmin u hu⟩⟩

/-- Minimizing a single coordinate `J · i₀` on `S` implies `ε`-weak efficiency for `0 ≤ ε`. -/
theorem isEpsWeaklyEfficient_of_isMinOn_coord {ε : ℝ} (hε : 0 ≤ ε) {S : Set U} {J : U → ι → ℝ}
    {uStar : U} (i₀ : ι) (huStar : uStar ∈ S) (hmin : IsMinOn (fun u ↦ J u i₀) S uStar) :
    IsEpsWeaklyEfficient ε S J uStar :=
  (isWeaklyEfficient_of_isMinOn_coord i₀ huStar hmin).isEpsWeaklyEfficient hε

/-- Pullback of `IsEpsWeaklyEfficient` along a decision-space map `g : V → U`. -/
theorem IsEpsWeaklyEfficient.preimage {V : Type*} (g : V → U) {ε : ℝ} {S : Set U}
    {J : U → ι → ℝ} {vStar : V} (h : IsEpsWeaklyEfficient ε S J (g vStar)) :
    IsEpsWeaklyEfficient ε (g ⁻¹' S) (J ∘ g) vStar := ⟨h.mem, fun _ hv ↦ h.not_stronglyDominates hv⟩

/-- Invariance of `IsEpsWeaklyEfficient` under a criterion index bijection `e : κ ≃ ι`. -/
theorem isEpsWeaklyEfficient_comp_right_equiv {κ : Type*} (e : κ ≃ ι) {ε : ℝ} {S : Set U}
    {J : U → ι → ℝ} {uStar : U} :
    IsEpsWeaklyEfficient ε S (fun u ↦ J u ∘ e) uStar ↔ IsEpsWeaklyEfficient ε S J uStar := by
  simp only [isEpsWeaklyEfficient_iff, stronglyDominates_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ not_congr
    ⟨fun h i ↦ by simpa using h (e.symm i), fun h k ↦ h (e k)⟩

end EpsWeaklyEfficient

/-! ### Strong Pareto efficiency -/

section StronglyEfficient

variable {U ι α : Type*}

/-- `uStar` is strongly Pareto efficient on `S` for `J` if `uStar ∈ S` and `J uStar ≤ J u`
for every `u ∈ S`. -/
def IsStronglyEfficient [LE α] (S : Set U) (J : U → ι → α) (uStar : U) : Prop :=
  uStar ∈ S ∧ ∀ u ∈ S, J uStar ≤ J u

theorem isStronglyEfficient_def [LE α] (S : Set U) (J : U → ι → α) (uStar : U) :
    IsStronglyEfficient S J uStar = (uStar ∈ S ∧ ∀ u ∈ S, J uStar ≤ J u) := rfl

@[simp, grind =]
theorem isStronglyEfficient_iff [LE α] {S : Set U} {J : U → ι → α} {uStar : U} :
    IsStronglyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ u ∈ S, J uStar ≤ J u := Iff.rfl

theorem IsStronglyEfficient.mem [LE α] {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStronglyEfficient S J uStar) : uStar ∈ S := h.1

theorem IsStronglyEfficient.le [LE α] {S : Set U} {J : U → ι → α} {uStar u : U}
    (h : IsStronglyEfficient S J uStar) (hu : u ∈ S) : J uStar ≤ J u := h.2 u hu

/-- Every strongly Pareto-efficient decision is Pareto efficient. -/
theorem IsStronglyEfficient.isEfficient [Preorder α] {S : Set U} {J : U → ι → α} {uStar : U}
    (h : IsStronglyEfficient S J uStar) : IsEfficient S J uStar :=
  ⟨h.mem, fun _ hu hlt ↦ not_lt_of_ge (h.le hu) hlt⟩

/-- On `[Nonempty ι]`, strong Pareto efficiency implies weak Pareto efficiency. -/
theorem IsStronglyEfficient.isWeaklyEfficient [Preorder α] [Nonempty ι] {S : Set U}
    {J : U → ι → α} {uStar : U} (h : IsStronglyEfficient S J uStar) :
    IsWeaklyEfficient S J uStar := h.isEfficient.isWeaklyEfficient

/-- Restriction of `IsStronglyEfficient` to a subset `S ⊆ T` containing `uStar`. -/
theorem IsStronglyEfficient.of_subset [LE α] {S T : Set U} {J : U → ι → α} {uStar : U}
    (hT : IsStronglyEfficient T J uStar) (hST : S ⊆ T) (huStar : uStar ∈ S) :
    IsStronglyEfficient S J uStar := ⟨huStar, fun _ hu ↦ hT.le (hST hu)⟩

/-- Strong Pareto efficiency is equivalent to feasibility and coordinatewise minimization. -/
theorem isStronglyEfficient_iff_forall_isMinOn [Preorder α] {S : Set U} {J : U → ι → α}
    {uStar : U} :
    IsStronglyEfficient S J uStar ↔ uStar ∈ S ∧ ∀ i, IsMinOn (fun u ↦ J u i) S uStar := by
  simp only [isStronglyEfficient_iff, isMinOn_iff, Pi.le_def]
  exact and_congr_right fun _ ↦ ⟨fun h i u hu ↦ h u hu i, fun h u hu i ↦ h i u hu⟩

end StronglyEfficient

end Multiobjective

namespace SetOptimization

open scoped Pointwise

private lemma forall_sub_mem_iff_subset_add {E : Type*} [AddCommGroup E] {A B K : Set E} :
    (∀ b ∈ B, ∃ a ∈ A, b - a ∈ K) ↔ B ⊆ A + K :=
  ⟨fun h _ hb ↦ let ⟨a, ha, hba⟩ := h _ hb; ⟨a, ha, _, hba, add_sub_cancel a _⟩,
   fun h _ hb ↦ let ⟨a, ha, k, hk, hEq⟩ := h hb; ⟨a, ha, hEq ▸ (add_sub_cancel_left a k).symm ▸ hk⟩⟩

private lemma forall_sub_mem_iff_subset_sub {E : Type*} [AddCommGroup E] {A B K : Set E} :
    (∀ a ∈ A, ∃ b ∈ B, b - a ∈ K) ↔ A ⊆ B - K :=
  ⟨fun h _ ha ↦ let ⟨b, hb, hba⟩ := h _ ha; ⟨b, hb, _, hba, sub_sub_cancel b _⟩,
   fun h _ ha ↦ let ⟨b, hb, k, hk, hEq⟩ := h ha; ⟨b, hb, by rwa [← hEq, sub_sub_cancel]⟩⟩

/-! ### Nonnegative and strictly positive order cones in `ι → ℝ` -/

section OrderCones

/-- The nonnegative orthant cone `{y : ι → ℝ | ∀ i, 0 ≤ y i}`. -/
def nonnegCone (ι : Type*) : Set (ι → ℝ) := {y | ∀ i, 0 ≤ y i}

theorem nonnegCone_def (ι : Type*) : nonnegCone ι = {y | ∀ i, 0 ≤ y i} := rfl

@[simp, grind =]
theorem mem_nonnegCone_iff {ι : Type*} {y : ι → ℝ} : y ∈ nonnegCone ι ↔ ∀ i, 0 ≤ y i := Iff.rfl

/-- The strictly positive orthant cone `{y : ι → ℝ | ∀ i, 0 < y i}`. -/
def posCone (ι : Type*) : Set (ι → ℝ) := {y | ∀ i, 0 < y i}

theorem posCone_def (ι : Type*) : posCone ι = {y | ∀ i, 0 < y i} := rfl

@[simp, grind =]
theorem mem_posCone_iff {ι : Type*} {y : ι → ℝ} : y ∈ posCone ι ↔ ∀ i, 0 < y i := Iff.rfl

/-- Inclusion of `posCone ι` in `nonnegCone ι`. -/
theorem posCone_subset_nonnegCone (ι : Type*) : posCone ι ⊆ nonnegCone ι := fun _ hy i ↦ (hy i).le

/-- For finite `ι`, the topological interior of `nonnegCone ι` equals `posCone ι`. -/
theorem interior_nonnegCone_eq_posCone {ι : Type*} [Finite ι] :
    interior (nonnegCone ι) = posCone ι := by
  have hpi : nonnegCone ι = Set.univ.pi fun _ : ι ↦ Set.Ici (0 : ℝ) := by
    ext y; simp only [mem_nonnegCone_iff, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ici]
  rw [hpi, interior_pi_set Set.finite_univ]
  ext y; simp

end OrderCones

/-! ### Lower and upper set order relations on `Set (ι → ℝ)` -/

section SetOrderRelations

variable {ι : Type*}

/-- Lower set less order `A ⪯_l B`: every `b ∈ B` is bounded below by some `a ∈ A`. -/
def SetLowerLe (A B : Set (ι → ℝ)) : Prop := ∀ b ∈ B, ∃ a ∈ A, a ≤ b

theorem setLowerLe_def (A B : Set (ι → ℝ)) : SetLowerLe A B = (∀ b ∈ B, ∃ a ∈ A, a ≤ b) := rfl

@[simp, grind =]
theorem setLowerLe_iff {A B : Set (ι → ℝ)} : SetLowerLe A B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b := Iff.rfl

/-- Strict lower set order `A ≺_l B`: every `b ∈ B` is strongly dominated by some `a ∈ A`. -/
def SetLowerLt (A B : Set (ι → ℝ)) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a b

theorem setLowerLt_def (A B : Set (ι → ℝ)) :
    SetLowerLt A B = (∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a b) := rfl

@[simp, grind =]
theorem setLowerLt_iff {A B : Set (ι → ℝ)} :
    SetLowerLt A B ↔ ∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a b := Iff.rfl

/-- Upper set less order `A ⪯_u B`: every `a ∈ A` is bounded above by some `b ∈ B`. -/
def SetUpperLe (A B : Set (ι → ℝ)) : Prop := ∀ a ∈ A, ∃ b ∈ B, a ≤ b

theorem setUpperLe_def (A B : Set (ι → ℝ)) : SetUpperLe A B = (∀ a ∈ A, ∃ b ∈ B, a ≤ b) := rfl

@[simp, grind =]
theorem setUpperLe_iff {A B : Set (ι → ℝ)} : SetUpperLe A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Strict upper set order `A ≺_u B`: every `a ∈ A` strongly dominates some `b ∈ B`. -/
def SetUpperLt (A B : Set (ι → ℝ)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a b

theorem setUpperLt_def (A B : Set (ι → ℝ)) :
    SetUpperLt A B = (∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a b) := rfl

@[simp, grind =]
theorem setUpperLt_iff {A B : Set (ι → ℝ)} :
    SetUpperLt A B ↔ ∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a b := Iff.rfl

/-- Minkowski-sum characterization of `SetLowerLe`: `SetLowerLe A B ↔ B ⊆ A + nonnegCone ι`. -/
theorem setLowerLe_iff_subset_add {A B : Set (ι → ℝ)} :
    SetLowerLe A B ↔ B ⊆ A + nonnegCone ι := by
  simpa only [setLowerLe_iff, Pi.le_def, mem_nonnegCone_iff, Pi.sub_apply, sub_nonneg] using
    (forall_sub_mem_iff_subset_add (A := A) (B := B) (K := nonnegCone ι))

/-- Minkowski-sum characterization of `SetLowerLt` via `posCone ι`. -/
theorem setLowerLt_iff_subset_add_posCone {A B : Set (ι → ℝ)} :
    SetLowerLt A B ↔ B ⊆ A + posCone ι := by
  simpa only [setLowerLt_iff, Multiobjective.stronglyDominates_iff, mem_posCone_iff,
    Pi.sub_apply, sub_pos] using (forall_sub_mem_iff_subset_add (A := A) (B := B) (K := posCone ι))

/-- For finite `ι`, Minkowski-sum characterization of `SetLowerLt` via `interior (nonnegCone ι)`. -/
theorem setLowerLt_iff_subset_add_interior [Finite ι] {A B : Set (ι → ℝ)} :
    SetLowerLt A B ↔ B ⊆ A + interior (nonnegCone ι) := by
  rw [interior_nonnegCone_eq_posCone, setLowerLt_iff_subset_add_posCone]

/-- Minkowski-difference characterization of `SetUpperLe`: `SetUpperLe A B ↔ A ⊆ B - nonnegCone ι`.
-/
theorem setUpperLe_iff_subset_sub {A B : Set (ι → ℝ)} :
    SetUpperLe A B ↔ A ⊆ B - nonnegCone ι := by
  simpa only [setUpperLe_iff, Pi.le_def, mem_nonnegCone_iff, Pi.sub_apply, sub_nonneg] using
    (forall_sub_mem_iff_subset_sub (A := A) (B := B) (K := nonnegCone ι))

/-- Minkowski-difference characterization of `SetUpperLt` via `posCone ι`. -/
theorem setUpperLt_iff_subset_sub_posCone {A B : Set (ι → ℝ)} :
    SetUpperLt A B ↔ A ⊆ B - posCone ι := by
  simpa only [setUpperLt_iff, Multiobjective.stronglyDominates_iff, mem_posCone_iff,
    Pi.sub_apply, sub_pos] using (forall_sub_mem_iff_subset_sub (A := A) (B := B) (K := posCone ι))

/-- For finite `ι`, Minkowski-difference characterization of `SetUpperLt` via
`interior (nonnegCone ι)`. -/
theorem setUpperLt_iff_subset_sub_interior [Finite ι] {A B : Set (ι → ℝ)} :
    SetUpperLt A B ↔ A ⊆ B - interior (nonnegCone ι) := by
  rw [interior_nonnegCone_eq_posCone, setUpperLt_iff_subset_sub_posCone]

theorem setLowerLe_singleton_iff {y z : ι → ℝ} : SetLowerLe {y} {z} ↔ y ≤ z := by simp

theorem setLowerLt_singleton_iff {y z : ι → ℝ} :
    SetLowerLt {y} {z} ↔ Multiobjective.StronglyDominates y z := by simp

theorem setUpperLe_singleton_iff {y z : ι → ℝ} : SetUpperLe {y} {z} ↔ y ≤ z := by simp

theorem setUpperLt_singleton_iff {y z : ι → ℝ} :
    SetUpperLt {y} {z} ↔ Multiobjective.StronglyDominates y z := by simp

/-- Reflexivity of `SetLowerLe`. -/
theorem SetLowerLe.refl (A : Set (ι → ℝ)) : SetLowerLe A A := fun b hb ↦ ⟨b, hb, le_rfl⟩

/-- Transitivity of `SetLowerLe`. -/
theorem SetLowerLe.trans {A B C : Set (ι → ℝ)} (hAB : SetLowerLe A B) (hBC : SetLowerLe B C) :
    SetLowerLe A C := fun c hc ↦
  let ⟨b, hb, hbc⟩ := hBC c hc; let ⟨a, ha, hab⟩ := hAB b hb; ⟨a, ha, hab.trans hbc⟩

/-- Reflexivity of `SetUpperLe`. -/
theorem SetUpperLe.refl (A : Set (ι → ℝ)) : SetUpperLe A A := fun a ha ↦ ⟨a, ha, le_rfl⟩

/-- Transitivity of `SetUpperLe`. -/
theorem SetUpperLe.trans {A B C : Set (ι → ℝ)} (hAB : SetUpperLe A B) (hBC : SetUpperLe B C) :
    SetUpperLe A C := fun a ha ↦
  let ⟨b, hb, hab⟩ := hAB a ha; let ⟨c, hc, hbc⟩ := hBC b hb; ⟨c, hc, hab.trans hbc⟩

/-- Strict lower set dominance implies non-strict lower set dominance. -/
theorem SetLowerLt.le {A B : Set (ι → ℝ)} (h : SetLowerLt A B) : SetLowerLe A B :=
  fun b hb ↦ let ⟨a, ha, hab⟩ := h b hb; ⟨a, ha, hab.le⟩

/-- Transitivity of `SetLowerLt`. -/
theorem SetLowerLt.trans {A B C : Set (ι → ℝ)} (hAB : SetLowerLt A B) (hBC : SetLowerLt B C) :
    SetLowerLt A C := fun c hc ↦
  let ⟨b, hb, hbc⟩ := hBC c hc; let ⟨a, ha, hab⟩ := hAB b hb; ⟨a, ha, hab.trans hbc⟩

/-- Mixed transitivity: `SetLowerLt A B` and `SetLowerLe B C` imply `SetLowerLt A C`. -/
theorem SetLowerLt.trans_le {A B C : Set (ι → ℝ)} (hAB : SetLowerLt A B)
    (hBC : SetLowerLe B C) : SetLowerLt A C := fun c hc ↦
  let ⟨b, hb, hbc⟩ := hBC c hc; let ⟨a, ha, hab⟩ := hAB b hb
  ⟨a, ha, fun i ↦ lt_of_lt_of_le (hab i) (hbc i)⟩

/-- Mixed transitivity: `SetLowerLe A B` and `SetLowerLt B C` imply `SetLowerLt A C`. -/
theorem SetLowerLt.le_trans {A B C : Set (ι → ℝ)} (hAB : SetLowerLe A B)
    (hBC : SetLowerLt B C) : SetLowerLt A C := fun c hc ↦
  let ⟨b, hb, hbc⟩ := hBC c hc; let ⟨a, ha, hab⟩ := hAB b hb
  ⟨a, ha, fun i ↦ lt_of_le_of_lt (hab i) (hbc i)⟩

/-- Strict upper set dominance implies non-strict upper set dominance. -/
theorem SetUpperLt.le {A B : Set (ι → ℝ)} (h : SetUpperLt A B) : SetUpperLe A B :=
  fun a ha ↦ let ⟨b, hb, hab⟩ := h a ha; ⟨b, hb, hab.le⟩

/-- Transitivity of `SetUpperLt`. -/
theorem SetUpperLt.trans {A B C : Set (ι → ℝ)} (hAB : SetUpperLt A B) (hBC : SetUpperLt B C) :
    SetUpperLt A C := fun a ha ↦
  let ⟨b, hb, hab⟩ := hAB a ha; let ⟨c, hc, hbc⟩ := hBC b hb; ⟨c, hc, hab.trans hbc⟩

/-- Mixed transitivity: `SetUpperLt A B` and `SetUpperLe B C` imply `SetUpperLt A C`. -/
theorem SetUpperLt.trans_le {A B C : Set (ι → ℝ)} (hAB : SetUpperLt A B)
    (hBC : SetUpperLe B C) : SetUpperLt A C := fun a ha ↦
  let ⟨b, hb, hab⟩ := hAB a ha; let ⟨c, hc, hbc⟩ := hBC b hb
  ⟨c, hc, fun i ↦ lt_of_lt_of_le (hab i) (hbc i)⟩

/-- Mixed transitivity: `SetUpperLe A B` and `SetUpperLt B C` imply `SetUpperLt A C`. -/
theorem SetUpperLt.le_trans {A B C : Set (ι → ℝ)} (hAB : SetUpperLe A B)
    (hBC : SetUpperLt B C) : SetUpperLt A C := fun a ha ↦
  let ⟨b, hb, hab⟩ := hAB a ha; let ⟨c, hc, hbc⟩ := hBC b hb
  ⟨c, hc, fun i ↦ lt_of_le_of_lt (hab i) (hbc i)⟩

/-- Asymmetry of `SetLowerLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem SetLowerLt.asymm [Nonempty ι] {A B : Set (ι → ℝ)} (hc : IsCompact A)
    (hne : A.Nonempty) (hAB : SetLowerLt A B) : ¬ SetLowerLt B A := by
  intro hBA
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨a₀, ha₀, hmin⟩ := hc.exists_isMinOn hne (continuous_apply i₀).continuousOn
  obtain ⟨b, hb, hba₀⟩ := hBA a₀ ha₀
  obtain ⟨a₁, ha₁, ha₁b⟩ := hAB b hb
  exact absurd ((ha₁b i₀).trans (hba₀ i₀)) (not_lt_of_ge (hmin ha₁))

/-- Symmetric form of `SetLowerLt.asymm` when `B` is compact and nonempty. -/
theorem SetLowerLt.asymm_right [Nonempty ι] {A B : Set (ι → ℝ)} (hc : IsCompact B)
    (hne : B.Nonempty) (hAB : SetLowerLt A B) : ¬ SetLowerLt B A := fun hBA ↦ hBA.asymm hc hne hAB

/-- Irreflexivity of `SetLowerLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem SetLowerLt.irrefl [Nonempty ι] {A : Set (ι → ℝ)} (hc : IsCompact A)
    (hne : A.Nonempty) : ¬ SetLowerLt A A := fun h ↦ h.asymm hc hne h

/-- Asymmetry of `SetUpperLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem SetUpperLt.asymm [Nonempty ι] {A B : Set (ι → ℝ)} (hc : IsCompact A)
    (hne : A.Nonempty) (hAB : SetUpperLt A B) : ¬ SetUpperLt B A := by
  intro hBA
  let i₀ : ι := Classical.arbitrary ι
  obtain ⟨a₀, ha₀, hmax⟩ := hc.exists_isMaxOn hne (continuous_apply i₀).continuousOn
  obtain ⟨b, hb, ha₀b⟩ := hAB a₀ ha₀
  obtain ⟨a₁, ha₁, hba₁⟩ := hBA b hb
  exact absurd ((ha₀b i₀).trans (hba₁ i₀)) (not_lt_of_ge (hmax ha₁))

/-- Symmetric form of `SetUpperLt.asymm` when `B` is compact and nonempty. -/
theorem SetUpperLt.asymm_right [Nonempty ι] {A B : Set (ι → ℝ)} (hc : IsCompact B)
    (hne : B.Nonempty) (hAB : SetUpperLt A B) : ¬ SetUpperLt B A := fun hBA ↦ hBA.asymm hc hne hAB

/-- Irreflexivity of `SetUpperLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem SetUpperLt.irrefl [Nonempty ι] {A : Set (ι → ℝ)} (hc : IsCompact A)
    (hne : A.Nonempty) : ¬ SetUpperLt A A := fun h ↦ h.asymm hc hne h

end SetOrderRelations

/-! ### Weak efficiency in set optimization -/

section SetWeakEfficiency

variable {X ι : Type*}

/-- `xBar` is `l`-weakly efficient for `F : X → Set (ι → ℝ)` on `Ω` if `xBar ∈ Ω` and no `x ∈ Ω`
satisfies `SetLowerLt (F x) (F xBar)`. -/
def IsSetLowerWeaklyEfficient (Ω : Set X) (F : X → Set (ι → ℝ)) (xBar : X) : Prop :=
  xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetLowerLt (F x) (F xBar)

theorem isSetLowerWeaklyEfficient_def (Ω : Set X) (F : X → Set (ι → ℝ)) (xBar : X) :
    IsSetLowerWeaklyEfficient Ω F xBar = (xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetLowerLt (F x) (F xBar)) :=
  rfl

@[simp, grind =]
theorem isSetLowerWeaklyEfficient_iff {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar : X} :
    IsSetLowerWeaklyEfficient Ω F xBar ↔ xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetLowerLt (F x) (F xBar) :=
  Iff.rfl

theorem IsSetLowerWeaklyEfficient.mem {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar : X}
    (h : IsSetLowerWeaklyEfficient Ω F xBar) : xBar ∈ Ω := h.1

theorem IsSetLowerWeaklyEfficient.not_setLowerLt {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar x : X}
    (h : IsSetLowerWeaklyEfficient Ω F xBar) (hx : x ∈ Ω) : ¬ SetLowerLt (F x) (F xBar) :=
  h.2 x hx

/-- Restriction of `IsSetLowerWeaklyEfficient` to a subset `Ω₁ ⊆ Ω₂` containing `xBar`. -/
theorem IsSetLowerWeaklyEfficient.of_subset {Ω₁ Ω₂ : Set X} {F : X → Set (ι → ℝ)} {xBar : X}
    (h : IsSetLowerWeaklyEfficient Ω₂ F xBar) (hsub : Ω₁ ⊆ Ω₂) (hx : xBar ∈ Ω₁) :
    IsSetLowerWeaklyEfficient Ω₁ F xBar := ⟨hx, fun _ hx₁ ↦ h.not_setLowerLt (hsub hx₁)⟩

/-- `xBar` is `u`-weakly efficient for `F : X → Set (ι → ℝ)` on `Ω` if `xBar ∈ Ω` and no `x ∈ Ω`
satisfies `SetUpperLt (F x) (F xBar)`. -/
def IsSetUpperWeaklyEfficient (Ω : Set X) (F : X → Set (ι → ℝ)) (xBar : X) : Prop :=
  xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetUpperLt (F x) (F xBar)

theorem isSetUpperWeaklyEfficient_def (Ω : Set X) (F : X → Set (ι → ℝ)) (xBar : X) :
    IsSetUpperWeaklyEfficient Ω F xBar = (xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetUpperLt (F x) (F xBar)) :=
  rfl

@[simp, grind =]
theorem isSetUpperWeaklyEfficient_iff {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar : X} :
    IsSetUpperWeaklyEfficient Ω F xBar ↔ xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ SetUpperLt (F x) (F xBar) :=
  Iff.rfl

theorem IsSetUpperWeaklyEfficient.mem {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar : X}
    (h : IsSetUpperWeaklyEfficient Ω F xBar) : xBar ∈ Ω := h.1

theorem IsSetUpperWeaklyEfficient.not_setUpperLt {Ω : Set X} {F : X → Set (ι → ℝ)} {xBar x : X}
    (h : IsSetUpperWeaklyEfficient Ω F xBar) (hx : x ∈ Ω) : ¬ SetUpperLt (F x) (F xBar) :=
  h.2 x hx

/-- Restriction of `IsSetUpperWeaklyEfficient` to a subset `Ω₁ ⊆ Ω₂` containing `xBar`. -/
theorem IsSetUpperWeaklyEfficient.of_subset {Ω₁ Ω₂ : Set X} {F : X → Set (ι → ℝ)} {xBar : X}
    (h : IsSetUpperWeaklyEfficient Ω₂ F xBar) (hsub : Ω₁ ⊆ Ω₂) (hx : xBar ∈ Ω₁) :
    IsSetUpperWeaklyEfficient Ω₁ F xBar := ⟨hx, fun _ hx₁ ↦ h.not_setUpperLt (hsub hx₁)⟩

/-- Set of all `l`-weakly efficient solutions of `F` on `Ω`. -/
def wargminLower (Ω : Set X) (F : X → Set (ι → ℝ)) : Set X :=
  {x | IsSetLowerWeaklyEfficient Ω F x}

theorem wargminLower_def (Ω : Set X) (F : X → Set (ι → ℝ)) :
    wargminLower Ω F = {x | IsSetLowerWeaklyEfficient Ω F x} := rfl

@[simp, grind =]
theorem mem_wargminLower_iff {Ω : Set X} {F : X → Set (ι → ℝ)} {x : X} :
    x ∈ wargminLower Ω F ↔ IsSetLowerWeaklyEfficient Ω F x := Iff.rfl

theorem wargminLower_subset (Ω : Set X) (F : X → Set (ι → ℝ)) : wargminLower Ω F ⊆ Ω :=
  fun _ hx ↦ hx.mem

/-- Set of all `u`-weakly efficient solutions of `F` on `Ω`. -/
def wargminUpper (Ω : Set X) (F : X → Set (ι → ℝ)) : Set X :=
  {x | IsSetUpperWeaklyEfficient Ω F x}

theorem wargminUpper_def (Ω : Set X) (F : X → Set (ι → ℝ)) :
    wargminUpper Ω F = {x | IsSetUpperWeaklyEfficient Ω F x} := rfl

@[simp, grind =]
theorem mem_wargminUpper_iff {Ω : Set X} {F : X → Set (ι → ℝ)} {x : X} :
    x ∈ wargminUpper Ω F ↔ IsSetUpperWeaklyEfficient Ω F x := Iff.rfl

theorem wargminUpper_subset (Ω : Set X) (F : X → Set (ι → ℝ)) : wargminUpper Ω F ⊆ Ω :=
  fun _ hx ↦ hx.mem

/-- Singleton-valued set optimization under `SetLowerLt` coincides with vector weak efficiency. -/
theorem isSetLowerWeaklyEfficient_singleton_iff {Ω : Set X} {J : X → ι → ℝ} {xBar : X} :
    IsSetLowerWeaklyEfficient Ω (fun x ↦ {J x}) xBar ↔ Multiobjective.IsWeaklyEfficient Ω J xBar :=
  by simp only [isSetLowerWeaklyEfficient_iff, setLowerLt_singleton_iff,
    Multiobjective.isWeaklyEfficient_iff]

/-- Singleton-valued set optimization under `SetUpperLt` coincides with vector weak efficiency. -/
theorem isSetUpperWeaklyEfficient_singleton_iff {Ω : Set X} {J : X → ι → ℝ} {xBar : X} :
    IsSetUpperWeaklyEfficient Ω (fun x ↦ {J x}) xBar ↔ Multiobjective.IsWeaklyEfficient Ω J xBar :=
  by simp only [isSetUpperWeaklyEfficient_iff, setUpperLt_singleton_iff,
    Multiobjective.isWeaklyEfficient_iff]

end SetWeakEfficiency

/-! ### Pareto minimal sets and compact external stability -/

section ParetoMinimalAndExternalStability

/-- The Pareto minimal subset `{y ∈ A | ∀ z ∈ A, z ≤ y → z = y}` of `A : Set (ι → ℝ)`. -/
def paretoMinimalSet {ι : Type*} (A : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {y ∈ A | ∀ z ∈ A, z ≤ y → z = y}

theorem paretoMinimalSet_def {ι : Type*} (A : Set (ι → ℝ)) :
    paretoMinimalSet A = {y ∈ A | ∀ z ∈ A, z ≤ y → z = y} := rfl

@[simp, grind =]
theorem mem_paretoMinimalSet_iff {ι : Type*} {A : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ paretoMinimalSet A ↔ y ∈ A ∧ ∀ z ∈ A, z ≤ y → z = y := Iff.rfl

theorem paretoMinimalSet_subset {ι : Type*} (A : Set (ι → ℝ)) : paretoMinimalSet A ⊆ A :=
  fun _ hy ↦ hy.1

/-- Membership in `paretoMinimalSet A` coincides with `Multiobjective.IsEfficient A id`. -/
theorem mem_paretoMinimalSet_iff_isEfficient {ι : Type*} {A : Set (ι → ℝ)} {y : ι → ℝ} :
    y ∈ paretoMinimalSet A ↔ Multiobjective.IsEfficient A id y :=
  (Multiobjective.isEfficient_iff_eq_of_le (S := A) (J := id) (uStar := y)).symm

/-- **Compact external stability**: for finite `ι` and compact `A : Set (ι → ℝ)`, every `y ∈ A`
is bounded below by some Pareto minimal element `z ∈ paretoMinimalSet A`. -/
theorem exists_mem_paretoMinimalSet_le_of_isCompact {ι : Type*} [Finite ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) {y : ι → ℝ} (hy : y ∈ A) :
    ∃ z ∈ paretoMinimalSet A, z ≤ y := by
  classical
  let _ := Fintype.ofFinite ι
  let C : Set (ι → ℝ) := A ∩ {w | w ≤ y}
  have hle_closed : IsClosed {w : ι → ℝ | w ≤ y} := by
    have heq : {w : ι → ℝ | w ≤ y} = ⋂ i : ι, (fun w : ι → ℝ ↦ w i) ⁻¹' Set.Iic (y i) := by
      ext w; simp [Pi.le_def]
    rw [heq]; exact isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i)
  have hC_compact : IsCompact C := hA.inter_right hle_closed
  have hC_ne : C.Nonempty := ⟨y, ⟨hy, Set.mem_ofPred_eq.mpr le_rfl⟩⟩
  have hcont : Continuous (fun w : ι → ℝ ↦ ∑ i, w i) :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
  obtain ⟨z, hzC, hmin⟩ := hC_compact.exists_isMinOn hC_ne hcont.continuousOn
  refine ⟨z, ⟨hzC.1, fun w hwA hwz ↦ funext fun i ↦ ?_⟩, hzC.2⟩
  have hsum : ∑ j, z j ≤ ∑ j, w j := hmin ⟨hwA, hwz.trans hzC.2⟩
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ z j - w j :=
    fun j _ ↦ sub_nonneg.mpr (hwz j)
  have hsum_zero : ∑ j, (z j - w j) = 0 :=
    le_antisymm (by rw [Finset.sum_sub_distrib, sub_nonpos]; exact hsum) (Finset.sum_nonneg hnonneg)
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp hi).symm

/-- For finite `ι`, any nonempty compact set `A : Set (ι → ℝ)` has nonempty `paretoMinimalSet A`. -/
theorem paretoMinimalSet_nonempty_of_isCompact {ι : Type*} [Finite ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) (hne : A.Nonempty) : (paretoMinimalSet A).Nonempty :=
  let ⟨_, hy⟩ := hne; let ⟨z, hz, _⟩ := exists_mem_paretoMinimalSet_le_of_isCompact hA hy; ⟨z, hz⟩

/-- For finite `ι` and compact `A`, `paretoMinimalSet A` satisfies
`SetLowerLe (paretoMinimalSet A) A`. -/
theorem setLowerLe_paretoMinimalSet_of_isCompact {ι : Type*} [Finite ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) : SetLowerLe (paretoMinimalSet A) A :=
  fun _ hy ↦ exists_mem_paretoMinimalSet_le_of_isCompact hA hy

/-- External stability inclusion for compact `A`: `A ⊆ paretoMinimalSet A + nonnegCone ι`. -/
theorem subset_paretoMinimalSet_add_nonnegCone_of_isCompact {ι : Type*} [Finite ι] {A : Set (ι → ℝ)}
    (hA : IsCompact A) : A ⊆ paretoMinimalSet A + nonnegCone ι :=
  setLowerLe_iff_subset_add.mp (setLowerLe_paretoMinimalSet_of_isCompact hA)

/-- For finite `ι` and compact `A`, lower set dominance from `paretoMinimalSet A` is equivalent
to lower set dominance from `A`. -/
theorem setLowerLe_paretoMinimalSet_iff_of_isCompact {ι : Type*} [Finite ι] {A B : Set (ι → ℝ)}
    (hA : IsCompact A) : SetLowerLe (paretoMinimalSet A) B ↔ SetLowerLe A B :=
  ⟨fun h b hb ↦ let ⟨z, hz, hzb⟩ := h b hb; ⟨z, paretoMinimalSet_subset A hz, hzb⟩,
    fun h ↦ (setLowerLe_paretoMinimalSet_of_isCompact hA).trans h⟩

end ParetoMinimalAndExternalStability

/-! ### Bridges to `EuclideanSpace ℝ ι` and `ProperCone.nonnegOrthant` -/

section EuclideanBridges

private lemma euclid_le_iff_forall {ι : Type*} {a b : EuclideanSpace ℝ ι} :
    a ≤ b ↔ ∀ i, a.ofLp i ≤ b.ofLp i := Iff.rfl

private lemma euclid_image_forall_exists_iff {ι : Type*} {R : (ι → ℝ) → (ι → ℝ) → Prop}
    {A B : Set (EuclideanSpace ℝ ι)} :
    (∀ b ∈ B, ∃ a ∈ A, R a.ofLp b.ofLp) ↔
      (∀ v ∈ (WithLp.equiv 2 (ι → ℝ)) '' B, ∃ u ∈ (WithLp.equiv 2 (ι → ℝ)) '' A, R u v) := by
  refine ⟨fun h v hv ↦ ?_, fun h b hb ↦ ?_⟩
  · obtain ⟨b, hb, rfl⟩ := hv; obtain ⟨a, ha, hab⟩ := h b hb; exact ⟨a.ofLp, ⟨a, ha, rfl⟩, hab⟩
  · obtain ⟨u, ⟨a, ha, rfl⟩, hab⟩ := h b.ofLp ⟨b, hb, rfl⟩; exact ⟨a, ha, hab⟩

/-- Lower set less order on `Set (EuclideanSpace ℝ ι)`. -/
def euclidSetLowerLe {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, a ≤ b

theorem euclidSetLowerLe_def {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) :
    euclidSetLowerLe A B = (∀ b ∈ B, ∃ a ∈ A, a ≤ b) := rfl

@[simp, grind =]
theorem euclidSetLowerLe_iff {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLe A B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b := Iff.rfl

/-- Strict lower set order on `Set (EuclideanSpace ℝ ι)`. -/
def euclidSetLowerLt {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a.ofLp b.ofLp

theorem euclidSetLowerLt_def {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) :
    euclidSetLowerLt A B =
      (∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a.ofLp b.ofLp) := rfl

@[simp, grind =]
theorem euclidSetLowerLt_iff {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLt A B ↔
      ∀ b ∈ B, ∃ a ∈ A, Multiobjective.StronglyDominates a.ofLp b.ofLp := Iff.rfl

/-- Upper set less order on `Set (EuclideanSpace ℝ ι)`. -/
def euclidSetUpperLe {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, a ≤ b

theorem euclidSetUpperLe_def {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) :
    euclidSetUpperLe A B = (∀ a ∈ A, ∃ b ∈ B, a ≤ b) := rfl

@[simp, grind =]
theorem euclidSetUpperLe_iff {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLe A B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Strict upper set order on `Set (EuclideanSpace ℝ ι)`. -/
def euclidSetUpperLt {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) : Prop :=
  ∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a.ofLp b.ofLp

theorem euclidSetUpperLt_def {ι : Type*} (A B : Set (EuclideanSpace ℝ ι)) :
    euclidSetUpperLt A B =
      (∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a.ofLp b.ofLp) := rfl

@[simp, grind =]
theorem euclidSetUpperLt_iff {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLt A B ↔
      ∀ a ∈ A, ∃ b ∈ B, Multiobjective.StronglyDominates a.ofLp b.ofLp := Iff.rfl

/-- Minkowski-sum characterization of `euclidSetLowerLe` via `ProperCone.nonnegOrthant ι`. -/
theorem euclidSetLowerLe_iff_subset_add {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLe A B ↔ B ⊆ A + (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  simpa only [euclidSetLowerLe_iff, euclid_le_iff_forall, SetLike.mem_coe,
    ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] using
    (forall_sub_mem_iff_subset_add (A := A) (B := B)
      (K := (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))))

/-- For finite `ι`, Minkowski-sum characterization of `euclidSetLowerLt` via
`interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))`. -/
theorem euclidSetLowerLt_iff_subset_add_interior {ι : Type*} [Finite ι]
    {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLt A B ↔
      B ⊆ A + interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  simpa only [euclidSetLowerLt_iff, Multiobjective.stronglyDominates_iff,
    ProperCone.mem_interior_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, sub_pos] using
    (forall_sub_mem_iff_subset_add (A := A) (B := B)
      (K := interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))))

/-- Minkowski-difference characterization of `euclidSetUpperLe` via `ProperCone.nonnegOrthant ι`. -/
theorem euclidSetUpperLe_iff_subset_sub {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLe A B ↔ A ⊆ B - (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  simpa only [euclidSetUpperLe_iff, euclid_le_iff_forall, SetLike.mem_coe,
    ProperCone.mem_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, sub_nonneg] using
    (forall_sub_mem_iff_subset_sub (A := A) (B := B)
      (K := (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))))

/-- For finite `ι`, Minkowski-difference characterization of `euclidSetUpperLt` via
`interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))`. -/
theorem euclidSetUpperLt_iff_subset_sub_interior {ι : Type*} [Finite ι]
    {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLt A B ↔
      A ⊆ B - interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  simpa only [euclidSetUpperLt_iff, Multiobjective.stronglyDominates_iff,
    ProperCone.mem_interior_nonnegOrthant_iff, WithLp.ofLp_sub, Pi.sub_apply, sub_pos] using
    (forall_sub_mem_iff_subset_sub (A := A) (B := B)
      (K := interior (ProperCone.nonnegOrthant ι : Set (EuclideanSpace ℝ ι))))

/-- Bridge relating `euclidSetLowerLe` to `SetLowerLe` via `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidSetLowerLe_iff_setLowerLe_image {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLe A B ↔
      SetLowerLe ((WithLp.equiv 2 (ι → ℝ)) '' A) ((WithLp.equiv 2 (ι → ℝ)) '' B) :=
  euclid_image_forall_exists_iff (R := (· ≤ ·))

/-- Bridge relating `euclidSetLowerLt` to `SetLowerLt` via `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidSetLowerLt_iff_setLowerLt_image {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetLowerLt A B ↔
      SetLowerLt ((WithLp.equiv 2 (ι → ℝ)) '' A) ((WithLp.equiv 2 (ι → ℝ)) '' B) :=
  euclid_image_forall_exists_iff (R := Multiobjective.StronglyDominates)

/-- Bridge relating `euclidSetUpperLe` to `SetUpperLe` via `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidSetUpperLe_iff_setUpperLe_image {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLe A B ↔
      SetUpperLe ((WithLp.equiv 2 (ι → ℝ)) '' A) ((WithLp.equiv 2 (ι → ℝ)) '' B) :=
  euclid_image_forall_exists_iff (R := fun b a ↦ a ≤ b)

/-- Bridge relating `euclidSetUpperLt` to `SetUpperLt` via `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidSetUpperLt_iff_setUpperLt_image {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)} :
    euclidSetUpperLt A B ↔
      SetUpperLt ((WithLp.equiv 2 (ι → ℝ)) '' A) ((WithLp.equiv 2 (ι → ℝ)) '' B) :=
  euclid_image_forall_exists_iff (R := fun b a ↦ Multiobjective.StronglyDominates a b)

/-- Reflexivity of `euclidSetLowerLe`. -/
theorem euclidSetLowerLe.refl {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    euclidSetLowerLe A A := euclidSetLowerLe_iff_setLowerLe_image.mpr (SetLowerLe.refl _)

/-- Transitivity of `euclidSetLowerLe`. -/
theorem euclidSetLowerLe.trans {ι : Type*} {A B C : Set (EuclideanSpace ℝ ι)}
    (hAB : euclidSetLowerLe A B) (hBC : euclidSetLowerLe B C) : euclidSetLowerLe A C :=
  euclidSetLowerLe_iff_setLowerLe_image.mpr
    ((euclidSetLowerLe_iff_setLowerLe_image.mp hAB).trans
      (euclidSetLowerLe_iff_setLowerLe_image.mp hBC))

/-- Reflexivity of `euclidSetUpperLe`. -/
theorem euclidSetUpperLe.refl {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    euclidSetUpperLe A A := euclidSetUpperLe_iff_setUpperLe_image.mpr (SetUpperLe.refl _)

/-- Transitivity of `euclidSetUpperLe`. -/
theorem euclidSetUpperLe.trans {ι : Type*} {A B C : Set (EuclideanSpace ℝ ι)}
    (hAB : euclidSetUpperLe A B) (hBC : euclidSetUpperLe B C) : euclidSetUpperLe A C :=
  euclidSetUpperLe_iff_setUpperLe_image.mpr
    ((euclidSetUpperLe_iff_setUpperLe_image.mp hAB).trans
      (euclidSetUpperLe_iff_setUpperLe_image.mp hBC))

/-- Strict Euclidean lower set dominance implies non-strict Euclidean lower set dominance. -/
theorem euclidSetLowerLt.le {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)}
    (h : euclidSetLowerLt A B) : euclidSetLowerLe A B :=
  euclidSetLowerLe_iff_setLowerLe_image.mpr (euclidSetLowerLt_iff_setLowerLt_image.mp h).le

/-- Transitivity of `euclidSetLowerLt`. -/
theorem euclidSetLowerLt.trans {ι : Type*} {A B C : Set (EuclideanSpace ℝ ι)}
    (hAB : euclidSetLowerLt A B) (hBC : euclidSetLowerLt B C) : euclidSetLowerLt A C :=
  euclidSetLowerLt_iff_setLowerLt_image.mpr
    ((euclidSetLowerLt_iff_setLowerLt_image.mp hAB).trans
      (euclidSetLowerLt_iff_setLowerLt_image.mp hBC))

/-- Strict Euclidean upper set dominance implies non-strict Euclidean upper set dominance. -/
theorem euclidSetUpperLt.le {ι : Type*} {A B : Set (EuclideanSpace ℝ ι)}
    (h : euclidSetUpperLt A B) : euclidSetUpperLe A B :=
  euclidSetUpperLe_iff_setUpperLe_image.mpr (euclidSetUpperLt_iff_setUpperLt_image.mp h).le

/-- Transitivity of `euclidSetUpperLt`. -/
theorem euclidSetUpperLt.trans {ι : Type*} {A B C : Set (EuclideanSpace ℝ ι)}
    (hAB : euclidSetUpperLt A B) (hBC : euclidSetUpperLt B C) : euclidSetUpperLt A C :=
  euclidSetUpperLt_iff_setUpperLt_image.mpr
    ((euclidSetUpperLt_iff_setUpperLt_image.mp hAB).trans
      (euclidSetUpperLt_iff_setUpperLt_image.mp hBC))

/-- Asymmetry of `euclidSetLowerLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem euclidSetLowerLt.asymm {ι : Type*} [Nonempty ι] {A B : Set (EuclideanSpace ℝ ι)}
    (hc : IsCompact A) (hne : A.Nonempty) (hAB : euclidSetLowerLt A B) :
    ¬ euclidSetLowerLt B A := by
  rw [euclidSetLowerLt_iff_setLowerLt_image] at hAB ⊢
  exact hAB.asymm (hc.image (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).continuous) (hne.image _)

/-- Irreflexivity of `euclidSetLowerLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem euclidSetLowerLt.irrefl {ι : Type*} [Nonempty ι] {A : Set (EuclideanSpace ℝ ι)}
    (hc : IsCompact A) (hne : A.Nonempty) : ¬ euclidSetLowerLt A A := fun h ↦ h.asymm hc hne h

/-- Asymmetry of `euclidSetUpperLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem euclidSetUpperLt.asymm {ι : Type*} [Nonempty ι] {A B : Set (EuclideanSpace ℝ ι)}
    (hc : IsCompact A) (hne : A.Nonempty) (hAB : euclidSetUpperLt A B) :
    ¬ euclidSetUpperLt B A := by
  rw [euclidSetUpperLt_iff_setUpperLt_image] at hAB ⊢
  exact hAB.asymm (hc.image (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).continuous) (hne.image _)

/-- Irreflexivity of `euclidSetUpperLt` for `[Nonempty ι]` and compact nonempty `A`. -/
theorem euclidSetUpperLt.irrefl {ι : Type*} [Nonempty ι] {A : Set (EuclideanSpace ℝ ι)}
    (hc : IsCompact A) (hne : A.Nonempty) : ¬ euclidSetUpperLt A A := fun h ↦ h.asymm hc hne h

section EuclidWeakEfficiency

variable {X ι : Type*}

/-- `xBar` is `l`-weakly efficient for `F : X → Set (EuclideanSpace ℝ ι)` on `Ω`. -/
def IsEuclidSetLowerWeaklyEfficient (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) (xBar : X) :
    Prop := xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetLowerLt (F x) (F xBar)

theorem isEuclidSetLowerWeaklyEfficient_def (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι))
    (xBar : X) :
    IsEuclidSetLowerWeaklyEfficient Ω F xBar =
      (xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetLowerLt (F x) (F xBar)) := rfl

@[simp, grind =]
theorem isEuclidSetLowerWeaklyEfficient_iff {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
    {xBar : X} :
    IsEuclidSetLowerWeaklyEfficient Ω F xBar ↔
      xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetLowerLt (F x) (F xBar) := Iff.rfl

theorem IsEuclidSetLowerWeaklyEfficient.mem {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
    {xBar : X} (h : IsEuclidSetLowerWeaklyEfficient Ω F xBar) : xBar ∈ Ω := h.1

theorem IsEuclidSetLowerWeaklyEfficient.not_euclidSetLowerLt {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar x : X}
    (h : IsEuclidSetLowerWeaklyEfficient Ω F xBar) (hx : x ∈ Ω) :
    ¬ euclidSetLowerLt (F x) (F xBar) := h.2 x hx

/-- Restriction of `IsEuclidSetLowerWeaklyEfficient` to a subset `Ω₁ ⊆ Ω₂` containing `xBar`. -/
theorem IsEuclidSetLowerWeaklyEfficient.of_subset {Ω₁ Ω₂ : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar : X}
    (h : IsEuclidSetLowerWeaklyEfficient Ω₂ F xBar) (hsub : Ω₁ ⊆ Ω₂) (hx : xBar ∈ Ω₁) :
    IsEuclidSetLowerWeaklyEfficient Ω₁ F xBar :=
  ⟨hx, fun _ hx₁ ↦ h.not_euclidSetLowerLt (hsub hx₁)⟩

/-- Bridge between `IsEuclidSetLowerWeaklyEfficient` and `IsSetLowerWeaklyEfficient`. -/
theorem isEuclidSetLowerWeaklyEfficient_iff_isSetLowerWeaklyEfficient {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar : X} :
    IsEuclidSetLowerWeaklyEfficient Ω F xBar ↔
      IsSetLowerWeaklyEfficient Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) xBar := by
  simp only [isEuclidSetLowerWeaklyEfficient_iff, isSetLowerWeaklyEfficient_iff,
    euclidSetLowerLt_iff_setLowerLt_image]

/-- `xBar` is `u`-weakly efficient for `F : X → Set (EuclideanSpace ℝ ι)` on `Ω`. -/
def IsEuclidSetUpperWeaklyEfficient (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) (xBar : X) :
    Prop := xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetUpperLt (F x) (F xBar)

theorem isEuclidSetUpperWeaklyEfficient_def (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι))
    (xBar : X) :
    IsEuclidSetUpperWeaklyEfficient Ω F xBar =
      (xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetUpperLt (F x) (F xBar)) := rfl

@[simp, grind =]
theorem isEuclidSetUpperWeaklyEfficient_iff {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
    {xBar : X} :
    IsEuclidSetUpperWeaklyEfficient Ω F xBar ↔
      xBar ∈ Ω ∧ ∀ x ∈ Ω, ¬ euclidSetUpperLt (F x) (F xBar) := Iff.rfl

theorem IsEuclidSetUpperWeaklyEfficient.mem {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)}
    {xBar : X} (h : IsEuclidSetUpperWeaklyEfficient Ω F xBar) : xBar ∈ Ω := h.1

theorem IsEuclidSetUpperWeaklyEfficient.not_euclidSetUpperLt {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar x : X}
    (h : IsEuclidSetUpperWeaklyEfficient Ω F xBar) (hx : x ∈ Ω) :
    ¬ euclidSetUpperLt (F x) (F xBar) := h.2 x hx

/-- Restriction of `IsEuclidSetUpperWeaklyEfficient` to a subset `Ω₁ ⊆ Ω₂` containing `xBar`. -/
theorem IsEuclidSetUpperWeaklyEfficient.of_subset {Ω₁ Ω₂ : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar : X}
    (h : IsEuclidSetUpperWeaklyEfficient Ω₂ F xBar) (hsub : Ω₁ ⊆ Ω₂) (hx : xBar ∈ Ω₁) :
    IsEuclidSetUpperWeaklyEfficient Ω₁ F xBar :=
  ⟨hx, fun _ hx₁ ↦ h.not_euclidSetUpperLt (hsub hx₁)⟩

/-- Bridge between `IsEuclidSetUpperWeaklyEfficient` and `IsSetUpperWeaklyEfficient`. -/
theorem isEuclidSetUpperWeaklyEfficient_iff_isSetUpperWeaklyEfficient {Ω : Set X}
    {F : X → Set (EuclideanSpace ℝ ι)} {xBar : X} :
    IsEuclidSetUpperWeaklyEfficient Ω F xBar ↔
      IsSetUpperWeaklyEfficient Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) xBar := by
  simp only [isEuclidSetUpperWeaklyEfficient_iff, isSetUpperWeaklyEfficient_iff,
    euclidSetUpperLt_iff_setUpperLt_image]

/-- Set of all `l`-weakly efficient solutions of `F : X → Set (EuclideanSpace ℝ ι)` on `Ω`. -/
def euclidWargminLower (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) : Set X :=
  {x | IsEuclidSetLowerWeaklyEfficient Ω F x}

theorem euclidWargminLower_def (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminLower Ω F = {x | IsEuclidSetLowerWeaklyEfficient Ω F x} := rfl

@[simp, grind =]
theorem mem_euclidWargminLower_iff {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)} {x : X} :
    x ∈ euclidWargminLower Ω F ↔ IsEuclidSetLowerWeaklyEfficient Ω F x := Iff.rfl

theorem euclidWargminLower_subset (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminLower Ω F ⊆ Ω := fun _ hx ↦ hx.mem

/-- Bridge identifying `euclidWargminLower` with `wargminLower` under `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidWargminLower_eq_wargminLower (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminLower Ω F = wargminLower Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) := by
  ext x; exact isEuclidSetLowerWeaklyEfficient_iff_isSetLowerWeaklyEfficient

/-- Set of all `u`-weakly efficient solutions of `F : X → Set (EuclideanSpace ℝ ι)` on `Ω`. -/
def euclidWargminUpper (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) : Set X :=
  {x | IsEuclidSetUpperWeaklyEfficient Ω F x}

theorem euclidWargminUpper_def (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminUpper Ω F = {x | IsEuclidSetUpperWeaklyEfficient Ω F x} := rfl

@[simp, grind =]
theorem mem_euclidWargminUpper_iff {Ω : Set X} {F : X → Set (EuclideanSpace ℝ ι)} {x : X} :
    x ∈ euclidWargminUpper Ω F ↔ IsEuclidSetUpperWeaklyEfficient Ω F x := Iff.rfl

theorem euclidWargminUpper_subset (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminUpper Ω F ⊆ Ω := fun _ hx ↦ hx.mem

/-- Bridge identifying `euclidWargminUpper` with `wargminUpper` under `WithLp.equiv 2 (ι → ℝ)`. -/
theorem euclidWargminUpper_eq_wargminUpper (Ω : Set X) (F : X → Set (EuclideanSpace ℝ ι)) :
    euclidWargminUpper Ω F = wargminUpper Ω (fun x ↦ (WithLp.equiv 2 (ι → ℝ)) '' F x) := by
  ext x; exact isEuclidSetUpperWeaklyEfficient_iff_isSetUpperWeaklyEfficient

end EuclidWeakEfficiency

/-- The Pareto minimal subset `{y ∈ A | ∀ z ∈ A, z ≤ y → z = y}` of
`A : Set (EuclideanSpace ℝ ι)`. -/
def euclidParetoMinimalSet {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    Set (EuclideanSpace ℝ ι) :=
  {y ∈ A | ∀ z ∈ A, z ≤ y → z = y}

theorem euclidParetoMinimalSet_def {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    euclidParetoMinimalSet A = {y ∈ A | ∀ z ∈ A, z ≤ y → z = y} := rfl

@[simp, grind =]
theorem mem_euclidParetoMinimalSet_iff {ι : Type*} {A : Set (EuclideanSpace ℝ ι)}
    {y : EuclideanSpace ℝ ι} :
    y ∈ euclidParetoMinimalSet A ↔ y ∈ A ∧ ∀ z ∈ A, z ≤ y → z = y := Iff.rfl

theorem euclidParetoMinimalSet_subset {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    euclidParetoMinimalSet A ⊆ A := fun _ hy ↦ hy.1

/-- Bridge identifying the `WithLp.equiv 2 (ι → ℝ)` image of `euclidParetoMinimalSet A` with
`paretoMinimalSet ((WithLp.equiv 2 (ι → ℝ)) '' A)`. -/
theorem image_euclidParetoMinimalSet {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    (WithLp.equiv 2 (ι → ℝ)) '' euclidParetoMinimalSet A =
      paretoMinimalSet ((WithLp.equiv 2 (ι → ℝ)) '' A) := by
  ext v
  simp only [Set.mem_image, mem_euclidParetoMinimalSet_iff, mem_paretoMinimalSet_iff,
    WithLp.equiv_apply]
  constructor
  · rintro ⟨y, ⟨hyA, hymin⟩, rfl⟩
    refine ⟨⟨y, hyA, rfl⟩, ?_⟩
    rintro _ ⟨z, hzA, rfl⟩ hzy; exact congrArg WithLp.ofLp (hymin z hzA hzy)
  · rintro ⟨⟨y, hyA, rfl⟩, hymin⟩
    refine ⟨y, ⟨hyA, fun z hzA hzy ↦ ?_⟩, rfl⟩
    exact (WithLp.equiv 2 (ι → ℝ)).injective (hymin z.ofLp ⟨z, hzA, rfl⟩ hzy)

/-- `Set.ncard` preservation between `euclidParetoMinimalSet A` and `paretoMinimalSet`. -/
theorem euclidParetoMinimalSet_ncard_eq {ι : Type*} (A : Set (EuclideanSpace ℝ ι)) :
    (euclidParetoMinimalSet A).ncard =
      (paretoMinimalSet ((WithLp.equiv 2 (ι → ℝ)) '' A)).ncard := by
  rw [← image_euclidParetoMinimalSet,
    Set.ncard_image_of_injective _ (WithLp.equiv 2 (ι → ℝ)).injective]

/-- **Euclidean compact external stability**: for finite `ι` and compact
`A : Set (EuclideanSpace ℝ ι)`, every `y ∈ A` lies above some `z ∈ euclidParetoMinimalSet A`. -/
theorem exists_mem_euclidParetoMinimalSet_le_of_isCompact {ι : Type*} [Finite ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA : IsCompact A) {y : EuclideanSpace ℝ ι} (hy : y ∈ A) :
    ∃ z ∈ euclidParetoMinimalSet A, z ≤ y := by
  have hA' : IsCompact ((WithLp.equiv 2 (ι → ℝ)) '' A) :=
    hA.image (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).continuous
  obtain ⟨w, hw, hwy⟩ := exists_mem_paretoMinimalSet_le_of_isCompact hA' ⟨y, hy, rfl⟩
  rw [← image_euclidParetoMinimalSet] at hw
  obtain ⟨z, hz, rfl⟩ := hw; exact ⟨z, hz, hwy⟩

/-- For finite `ι`, any nonempty compact `A : Set (EuclideanSpace ℝ ι)` has a nonempty
`euclidParetoMinimalSet A`. -/
theorem euclidParetoMinimalSet_nonempty_of_isCompact {ι : Type*} [Finite ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA : IsCompact A) (hne : A.Nonempty) :
    (euclidParetoMinimalSet A).Nonempty :=
  let ⟨_, hy⟩ := hne; let ⟨z, hz, _⟩ := exists_mem_euclidParetoMinimalSet_le_of_isCompact hA hy
  ⟨z, hz⟩

/-- For finite `ι` and compact `A`, `euclidParetoMinimalSet A` satisfies
`euclidSetLowerLe (euclidParetoMinimalSet A) A`. -/
theorem euclidSetLowerLe_euclidParetoMinimalSet_of_isCompact {ι : Type*} [Finite ι]
    {A : Set (EuclideanSpace ℝ ι)} (hA : IsCompact A) :
    euclidSetLowerLe (euclidParetoMinimalSet A) A :=
  fun _ hy ↦ exists_mem_euclidParetoMinimalSet_le_of_isCompact hA hy

end EuclideanBridges

/-! ### Nontrivial `Fin 2` separation and compactness-sharpness witnesses -/

section SeparationWitnesses

/-- Positive separation witness: `SetLowerLt A B` holds while `SetUpperLt A B` fails. -/
theorem exists_setLowerLt_not_setUpperLt :
    ∃ A B : Set (Fin 2 → ℝ), SetLowerLt A B ∧ ¬ SetUpperLt A B := by
  refine ⟨{![0, 0], ![5, 5]}, {![1, 1]}, fun b hb ↦ ?_, fun h ↦ ?_⟩
  · rcases hb with rfl; exact ⟨![0, 0], by simp, fun i ↦ by fin_cases i <;> norm_num⟩
  · obtain ⟨b, hb, hdom⟩ := h ![5, 5] (by simp)
    rcases hb with rfl; have h0 := hdom 0; norm_num at h0

/-- Reverse separation witness: `SetUpperLt A B` holds while `SetLowerLt A B` fails. -/
theorem exists_setUpperLt_not_setLowerLt :
    ∃ A B : Set (Fin 2 → ℝ), SetUpperLt A B ∧ ¬ SetLowerLt A B := by
  refine ⟨{![1, 1]}, {![0, 0], ![2, 2]}, fun a ha ↦ ?_, fun h ↦ ?_⟩
  · rcases ha with rfl; exact ⟨![2, 2], by simp, fun i ↦ by fin_cases i <;> norm_num⟩
  · obtain ⟨a, ha, hdom⟩ := h ![0, 0] (by simp)
    rcases ha with rfl; have h0 := hdom 0; norm_num at h0

/-- Separation of set weak efficiency: `0` is `u`-weakly efficient yet not `l`-weakly efficient. -/
theorem exists_isSetUpperWeaklyEfficient_not_lower :
    ∃ (Ω : Set (Fin 2)) (F : Fin 2 → Set (Fin 2 → ℝ)) (xBar : Fin 2),
      IsSetUpperWeaklyEfficient Ω F xBar ∧ ¬ IsSetLowerWeaklyEfficient Ω F xBar := by
  let F : Fin 2 → Set (Fin 2 → ℝ) := fun x ↦ if x = 0 then {![1, 1]} else {![0, 0], ![2, 2]}
  refine ⟨Set.univ, F, 0, ⟨trivial, fun x _ hx ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases x
    · exact SetUpperLt.irrefl (Set.finite_singleton _).isCompact ⟨![1, 1], by simp⟩ hx
    · obtain ⟨b, hb, hdom⟩ := hx ![2, 2] (by dsimp [F]; simp)
      change b ∈ ({![1, 1]} : Set (Fin 2 → ℝ)) at hb
      rcases hb with rfl; have h0 := hdom 0; norm_num at h0
  · refine h.not_setLowerLt (x := 1) trivial fun b hb ↦ ?_
    change b ∈ ({![1, 1]} : Set (Fin 2 → ℝ)) at hb
    rcases hb with rfl; exact ⟨![0, 0], by dsimp [F]; simp, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Reverse separation: `0` is `l`-weakly efficient yet not `u`-weakly efficient. -/
theorem exists_isSetLowerWeaklyEfficient_not_upper :
    ∃ (Ω : Set (Fin 2)) (F : Fin 2 → Set (Fin 2 → ℝ)) (xBar : Fin 2),
      IsSetLowerWeaklyEfficient Ω F xBar ∧ ¬ IsSetUpperWeaklyEfficient Ω F xBar := by
  let F : Fin 2 → Set (Fin 2 → ℝ) := fun x ↦ if x = 0 then {![0, 0], ![2, 2]} else {![1, 1]}
  refine ⟨Set.univ, F, 0, ⟨trivial, fun x _ hx ↦ ?_⟩, fun h ↦ ?_⟩
  · fin_cases x
    · exact SetLowerLt.irrefl ((Set.finite_singleton _).insert _).isCompact
        ⟨![0, 0], by dsimp [F]; simp⟩ hx
    · obtain ⟨a, ha, hdom⟩ := hx ![0, 0] (by dsimp [F]; simp)
      change a ∈ ({![1, 1]} : Set (Fin 2 → ℝ)) at ha
      rcases ha with rfl; have h0 := hdom 0; norm_num at h0
  · refine h.not_setUpperLt (x := 1) trivial fun a ha ↦ ?_
    change a ∈ ({![1, 1]} : Set (Fin 2 → ℝ)) at ha
    rcases ha with rfl; exact ⟨![2, 2], by dsimp [F]; simp, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Sharpness of `IsCompact` in `SetLowerLt.irrefl`: a nonempty bounded-below open orthant
satisfies `SetLowerLt A A`. -/
theorem exists_setLowerLt_self_nonempty : ∃ A : Set (Fin 2 → ℝ), A.Nonempty ∧ SetLowerLt A A := by
  refine ⟨{y | 0 < y 0 ∧ 0 < y 1}, ⟨![1, 1], by simp⟩, fun b hb ↦ ?_⟩
  exact ⟨fun i ↦ b i / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩,
    fun i ↦ by fin_cases i <;> dsimp <;> linarith [hb.1, hb.2]⟩

/-- Sharpness of `IsCompact` in `SetUpperLt.irrefl`: a nonempty bounded-above open orthant
satisfies `SetUpperLt A A`. -/
theorem exists_setUpperLt_self_nonempty : ∃ A : Set (Fin 2 → ℝ), A.Nonempty ∧ SetUpperLt A A := by
  refine ⟨{y | y 0 < 0 ∧ y 1 < 0}, ⟨![-1, -1], by simp⟩, fun a ha ↦ ?_⟩
  exact ⟨fun i ↦ a i / 2, ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    fun i ↦ by fin_cases i <;> dsimp <;> linarith [ha.1, ha.2]⟩

/-- Strict separation of `Multiobjective.IsEpsWeaklyEfficient` from `IsWeaklyEfficient` and
strict monotonicity in `ε` on `{v : Fin 2 → ℝ | 1 ≤ v 0 ∧ 1 ≤ v 1}`. -/
theorem exists_isEpsWeaklyEfficient_not_isWeaklyEfficient :
    ∃ (S : Set (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Fin 2 → ℝ) (uStar : Fin 2 → ℝ),
      Multiobjective.IsEpsWeaklyEfficient 1 S J uStar ∧
        ¬ Multiobjective.IsEpsWeaklyEfficient (1 / 2) S J uStar ∧
        ¬ Multiobjective.IsWeaklyEfficient S J uStar := by
  let S : Set (Fin 2 → ℝ) := {v | 1 ≤ v 0 ∧ 1 ≤ v 1}
  refine ⟨S, id, ![2, 2], ?_, ?_, Multiobjective.not_isWeaklyEfficient_boxGeOne_witness⟩
  · refine Multiobjective.isEpsWeaklyEfficient_of_sub_le_coord (i₀ := 0)
      ⟨by norm_num, by norm_num⟩ fun v hv ↦ ?_
    have hv0 : 1 ≤ v 0 := hv.1; simp only [id_eq, Matrix.cons_val_zero]; linarith
  · exact fun h ↦ h.not_stronglyDominates (u := ![1, 1]) ⟨by norm_num, by norm_num⟩
      fun i ↦ by fin_cases i <;> norm_num

/-- Explicit characterization of `paretoMinimalSet` on the nonconvex compact L-shaped subset
`Set.Icc ![1, 0] ![2, 2] ∪ Set.Icc ![0, 1] ![2, 2] ⊆ Fin 2 → ℝ`. -/
theorem exists_nonconvex_isCompact_paretoMinimalSet_eq :
    ∃ L : Set (Fin 2 → ℝ),
      IsCompact L ∧ ¬ Convex ℝ L ∧ paretoMinimalSet L = {![1, 0], ![0, 1]} ∧
        ∃ y ∈ L, y ∉ paretoMinimalSet L := by
  let L : Set (Fin 2 → ℝ) :=
    Set.Icc (![1, 0] : Fin 2 → ℝ) ![2, 2] ∪ Set.Icc (![0, 1] : Fin 2 → ℝ) ![2, 2]
  have hIcc_compact : ∀ a b : Fin 2 → ℝ, IsCompact (Set.Icc a b) := fun a b ↦ by
    have heq : Set.Icc a b = Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by ext v; simp [Pi.le_def]
    rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ L :=
    Or.inl ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ L :=
    Or.inr ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩
  have hL_not_convex : ¬ Convex ℝ L := fun hconv ↦ by
    rcases hconv h10 h01 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) with ⟨hlo, _⟩ | ⟨hlo, _⟩ <;>
      [have h := hlo 0; have h := hlo 1] <;> norm_num at h
  have hmin_eq : paretoMinimalSet L = {![1, 0], ![0, 1]} := by
    ext v
    simp only [mem_paretoMinimalSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨(⟨hvlo, _⟩ | ⟨hvlo, _⟩), hvmin⟩
      · exact Or.inl (hvmin ![1, 0] h10 hvlo).symm
      · exact Or.inr (hvmin ![0, 1] h01 hvlo).symm
    · rintro (rfl | rfl) <;> [refine ⟨h10, fun z hz hle ↦ funext fun i ↦ ?_⟩;
        refine ⟨h01, fun z hz hle ↦ funext fun i ↦ ?_⟩] <;>
      · rcases hz with ⟨hzlo, _⟩ | ⟨hzlo, _⟩ <;>
          [have h0 := hzlo 0; have h0 := hzlo 0] <;> [have h1 := hzlo 1; have h1 := hzlo 1] <;>
          have l0 := hle 0 <;> have l1 := hle 1 <;> fin_cases i <;> dsimp at * <;> linarith
  refine ⟨L, (hIcc_compact _ _).union (hIcc_compact _ _), hL_not_convex, hmin_eq, ![2, 2],
    Or.inl ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩, ?_⟩
  rw [hmin_eq]
  rintro (h | h) <;> [have h0 := congr_fun h 0; have h0 := congr_fun h 0] <;> norm_num at h0

end SeparationWitnesses

end SetOptimization
