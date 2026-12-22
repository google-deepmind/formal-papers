module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation
public import Mathlib.Topology.Baire.CompleteMetrizable

import PaperLib.MeasureTheory.VectorMeasure.ControlMeasure
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff

/-!
# The Fréchet–Nikodym Symmetric-Difference Space and the Vitali–Hahn–Saks Theorem

This module constructs the Fréchet–Nikodym symmetric-difference space on measurable subsets and
deduces the Vitali–Hahn–Saks equicontinuity theorem for setwise Cauchy sequences of vector
measures without assuming finite total variation:

1. **Fréchet–Nikodym space (`MeasureTheory.FrechetNikodym`)**: measurable subsets $A \in \Sigma$
   form a `BooleanAlgebra` and, when `[IsFiniteMeasure ν]`, carry $d_\nu(A, B) = \nu(A \triangle B)$
   with isometric $L^1(\nu; \mathbb{R})$ indicator embedding (`MeasureTheory.FrechetNikodym.toLp`)
   onto the closed $\{0, 1\}$-valued subset, yielding `CompleteSpace` and `BaireSpace` properties,
   $2$-Lipschitz joint and $1$-Lipschitz coordinatewise Boolean operations, and uniform continuity
   of $\nu$-absolutely continuous vector measures.
2. **Vitali–Hahn–Saks theorem (`MeasureTheory.VectorMeasure.vitali_hahn_saks`)**: for an arbitrary
   (not necessarily finite or $\sigma$-finite) measure $\nu$, any setwise Cauchy sequence of
   $\nu$-absolutely continuous vector measures into a normed group $E$ is uniformly
   $\varepsilon$-$\delta$ continuous with respect to $\nu$ in norm (and in semivariation over
   $\mathbb{R}$).

## Main declarations

- `MeasureTheory.FrechetNikodym`
- `MeasureTheory.FrechetNikodym.toLp`
- `MeasureTheory.FrechetNikodym.isometry_toLp`
- `MeasureTheory.FrechetNikodym.range_toLp_eq`
- `MeasureTheory.FrechetNikodym.isClosed_range_toLp`
- `MeasureTheory.FrechetNikodym.completeSpace`
- `MeasureTheory.FrechetNikodym.baireSpace`
- `MeasureTheory.FrechetNikodym.uniformContinuous_eval_vectorMeasure`
- `MeasureTheory.VectorMeasure.vitali_hahn_saks`
- `MeasureTheory.VectorMeasure.vitali_hahn_saks_of_tendsto`
- `MeasureTheory.VectorMeasure.vitali_hahn_saks_semivariation`

## Source correspondence

- Subsection:
  - Definition: `MeasureTheory.FrechetNikodym`,
    `MeasureTheory.FrechetNikodym.empty`, `MeasureTheory.FrechetNikodym.empty_def`,
    `MeasureTheory.FrechetNikodym.empty_set`, `MeasureTheory.FrechetNikodym.univ`,
    `MeasureTheory.FrechetNikodym.univ_def`, `MeasureTheory.FrechetNikodym.univ_set`,
    `MeasureTheory.FrechetNikodym.compl`, `MeasureTheory.FrechetNikodym.compl_def`,
    `MeasureTheory.FrechetNikodym.sup`, `MeasureTheory.FrechetNikodym.sup_def`,
    `MeasureTheory.FrechetNikodym.inf`, `MeasureTheory.FrechetNikodym.inf_def`,
    `MeasureTheory.FrechetNikodym.sdiff`, `MeasureTheory.FrechetNikodym.sdiff_def`,
    `MeasureTheory.FrechetNikodym.symmDiff`, `MeasureTheory.FrechetNikodym.symmDiff_def`,
    `MeasureTheory.FrechetNikodym.instBooleanAlgebra`,
    `MeasureTheory.FrechetNikodym.instInhabited`, `MeasureTheory.FrechetNikodym.bot_set`,
    `MeasureTheory.FrechetNikodym.top_set`, `MeasureTheory.FrechetNikodym.compl_set`,
    `MeasureTheory.FrechetNikodym.sup_set`, `MeasureTheory.FrechetNikodym.inf_set`,
    `MeasureTheory.FrechetNikodym.sdiff_set`, `MeasureTheory.FrechetNikodym.symmDiff_set`,
    `MeasureTheory.FrechetNikodym.le_iff_subset`,
    `MeasureTheory.FrechetNikodym.empty_eq_bot`, `MeasureTheory.FrechetNikodym.univ_eq_top`,
    `MeasureTheory.FrechetNikodym.compl_eq_compl`, `MeasureTheory.FrechetNikodym.sup_eq_sup`,
    `MeasureTheory.FrechetNikodym.inf_eq_inf`, `MeasureTheory.FrechetNikodym.sdiff_eq_sdiff`,
    `MeasureTheory.FrechetNikodym.symmDiff_eq_symmDiff`,
    `MeasureTheory.FrechetNikodym.instNontrivial`,
    `MeasureTheory.FrechetNikodym.instPseudoMetricSpace`,
    `MeasureTheory.FrechetNikodym.dist_eq`, `MeasureTheory.FrechetNikodym.edist_eq`,
    `MeasureTheory.FrechetNikodym.dist_bot_right`, `MeasureTheory.FrechetNikodym.dist_bot_left`,
    `MeasureTheory.FrechetNikodym.edist_bot_right`, `MeasureTheory.FrechetNikodym.edist_bot_left`,
    `MeasureTheory.FrechetNikodym.toLp`, `MeasureTheory.FrechetNikodym.toLp_def`,
    `MeasureTheory.FrechetNikodym.coeFn_toLp`, `MeasureTheory.FrechetNikodym.toLp_bot`,
    `MeasureTheory.FrechetNikodym.dist_bot_top_dirac`,
    `MeasureTheory.FrechetNikodym.dist_bot_top_dirac_bool`
  - Theorem:
    `MeasureTheory.FrechetNikodym.dist_toLp`, `MeasureTheory.FrechetNikodym.isometry_toLp`,
    `MeasureTheory.FrechetNikodym.range_toLp_eq`,
    `MeasureTheory.FrechetNikodym.isClosed_range_toLp`,
    `MeasureTheory.FrechetNikodym.completeSpace`, `MeasureTheory.FrechetNikodym.baireSpace`,
    `MeasureTheory.FrechetNikodym.isometry_compl`, `MeasureTheory.FrechetNikodym.lipschitzWith_sup`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_inf`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_sdiff`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_symmDiff`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_sup_left`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_sup_right`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_inf_left`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_inf_right`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_sdiff_left`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_sdiff_right`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_symmDiff_left`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_symmDiff_right`,
    `MeasureTheory.FrechetNikodym.continuous_compl`, `MeasureTheory.FrechetNikodym.continuous_sup`,
    `MeasureTheory.FrechetNikodym.continuous_inf`, `MeasureTheory.FrechetNikodym.continuous_sdiff`,
    `MeasureTheory.FrechetNikodym.continuous_symmDiff`,
    `MeasureTheory.FrechetNikodym.lipschitzWith_measureReal`,
    `MeasureTheory.FrechetNikodym.uniformContinuous_eval_vectorMeasure`,
    `MeasureTheory.FrechetNikodym.continuous_eval_vectorMeasure`
  - Theorem: `MeasureTheory.VectorMeasure.vitali_hahn_saks`,
    `MeasureTheory.VectorMeasure.vitali_hahn_saks_ennreal`,
    `MeasureTheory.VectorMeasure.vitali_hahn_saks_of_tendsto`,
    `MeasureTheory.VectorMeasure.vitali_hahn_saks_semivariation`,
    `MeasureTheory.VectorMeasure.vitali_hahn_saks_semivariation_ennreal`
-/

public section

open scoped ENNReal symmDiff Topology NNReal Function
open Set Filter

namespace MeasureTheory

/-- The Fréchet–Nikodym carrier $\Sigma_\nu$ of measurable subsets of $X$ associated with a
measure $\nu$ on $X$. -/
@[ext]
structure FrechetNikodym {X : Type*} [MeasurableSpace X] (ν : Measure X) where
  /-- The underlying subset of $X$. -/
  set : Set X
  /-- Measurability of the underlying subset. -/
  measurableSet : MeasurableSet set

namespace FrechetNikodym

section BooleanAlgebra
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- The empty measurable set $\emptyset \in \Sigma_\nu$. -/
@[expose] def empty : FrechetNikodym ν := ⟨∅, MeasurableSet.empty⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.empty`. -/
lemma empty_def : (empty : FrechetNikodym ν) = ⟨∅, MeasurableSet.empty⟩ := by rfl

/-- The underlying set of `MeasureTheory.FrechetNikodym.empty` is $\emptyset$. -/
@[grind =] lemma empty_set : (empty : FrechetNikodym ν).set = ∅ := by rfl

/-- The full measurable set $X \in \Sigma_\nu$. -/
@[expose] def univ : FrechetNikodym ν := ⟨Set.univ, MeasurableSet.univ⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.univ`. -/
lemma univ_def : (univ : FrechetNikodym ν) = ⟨Set.univ, MeasurableSet.univ⟩ := by rfl

/-- The underlying set of `MeasureTheory.FrechetNikodym.univ` is $X$. -/
@[grind =] lemma univ_set : (univ : FrechetNikodym ν).set = Set.univ := by rfl

/-- Complement $A^c \in \Sigma_\nu$ of a measurable set. -/
@[expose] def compl (A : FrechetNikodym ν) : FrechetNikodym ν := ⟨A.setᶜ, A.measurableSet.compl⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.compl`. -/
lemma compl_def (A : FrechetNikodym ν) : A.compl = ⟨A.setᶜ, A.measurableSet.compl⟩ := by rfl

/-- Union $A \cup B \in \Sigma_\nu$ of two measurable sets. -/
@[expose] def sup (A B : FrechetNikodym ν) : FrechetNikodym ν :=
  ⟨A.set ∪ B.set, A.measurableSet.union B.measurableSet⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.sup`. -/
lemma sup_def (A B : FrechetNikodym ν) :
    A.sup B = ⟨A.set ∪ B.set, A.measurableSet.union B.measurableSet⟩ := by rfl

/-- Intersection $A \cap B \in \Sigma_\nu$ of two measurable sets. -/
@[expose] def inf (A B : FrechetNikodym ν) : FrechetNikodym ν :=
  ⟨A.set ∩ B.set, A.measurableSet.inter B.measurableSet⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.inf`. -/
lemma inf_def (A B : FrechetNikodym ν) :
    A.inf B = ⟨A.set ∩ B.set, A.measurableSet.inter B.measurableSet⟩ := by rfl

/-- Set difference $A \setminus B \in \Sigma_\nu$ of two measurable sets. -/
@[expose] def sdiff (A B : FrechetNikodym ν) : FrechetNikodym ν :=
  ⟨A.set \ B.set, A.measurableSet.diff B.measurableSet⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.sdiff`. -/
lemma sdiff_def (A B : FrechetNikodym ν) :
    A.sdiff B = ⟨A.set \ B.set, A.measurableSet.diff B.measurableSet⟩ := by rfl

/-- Symmetric difference $A \triangle B \in \Sigma_\nu$ of two measurable sets. -/
@[expose] def symmDiff (A B : FrechetNikodym ν) : FrechetNikodym ν :=
  ⟨A.set ∆ B.set, A.measurableSet.symmDiff B.measurableSet⟩

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.symmDiff`. -/
lemma symmDiff_def (A B : FrechetNikodym ν) :
    A.symmDiff B = ⟨A.set ∆ B.set, A.measurableSet.symmDiff B.measurableSet⟩ := by rfl

/-- `MeasureTheory.FrechetNikodym ν` forms a Boolean algebra ordered by set inclusion. -/
instance instBooleanAlgebra : BooleanAlgebra (FrechetNikodym ν) where
  sup := sup
  inf := inf
  le A B := A.set ⊆ B.set
  le_refl _ := Subset.rfl
  le_trans _ _ _ := Subset.trans
  le_antisymm _ _ h₁ h₂ := FrechetNikodym.ext (Subset.antisymm h₁ h₂)
  le_sup_left _ _ := subset_union_left
  le_sup_right _ _ := subset_union_right
  sup_le _ _ _ := union_subset
  inf_le_left _ _ := inter_subset_left
  inf_le_right _ _ := inter_subset_right
  le_inf _ _ _ := subset_inter
  le_sup_inf A B C := (union_inter_distrib_left A.set B.set C.set).ge
  top := univ
  bot := empty
  le_top _ := subset_univ _
  bot_le _ := empty_subset _
  compl := compl
  sdiff := sdiff
  inf_compl_le_bot A := (inter_compl_self A.set).le
  top_le_sup_compl A := (union_compl_self A.set).ge
  sdiff_eq _ _ := rfl

/-- `MeasureTheory.FrechetNikodym ν` is inhabited by $\bot = \emptyset$. -/
instance instInhabited : Inhabited (FrechetNikodym ν) := ⟨⊥⟩

/-- The underlying set of $\bot \in \Sigma_\nu$ is $\emptyset$. -/
@[simp, grind =] lemma bot_set : (⊥ : FrechetNikodym ν).set = ∅ := by rfl

/-- The underlying set of $\top \in \Sigma_\nu$ is $X$. -/
@[simp, grind =] lemma top_set : (⊤ : FrechetNikodym ν).set = Set.univ := by rfl

/-- The underlying set of $A^c \in \Sigma_\nu$ is the complement of $A$. -/
@[simp, grind =] lemma compl_set (A : FrechetNikodym ν) : (Aᶜ).set = A.setᶜ := by rfl

/-- The underlying set of $A \sqcup B \in \Sigma_\nu$ is $A \cup B$. -/
@[simp, grind =] lemma sup_set (A B : FrechetNikodym ν) : (A ⊔ B).set = A.set ∪ B.set := by rfl

/-- The underlying set of $A \sqcap B \in \Sigma_\nu$ is $A \cap B$. -/
@[simp, grind =] lemma inf_set (A B : FrechetNikodym ν) : (A ⊓ B).set = A.set ∩ B.set := by rfl

/-- The underlying set of $A \setminus B \in \Sigma_\nu$ is the set difference of $A$ and $B$. -/
@[simp, grind =] lemma sdiff_set (A B : FrechetNikodym ν) : (A \ B).set = A.set \ B.set := by rfl

/-- The underlying set of $A \triangle B \in \Sigma_\nu$ is the symmetric difference of $A$ and
$B$. -/
@[simp, grind =] lemma symmDiff_set (A B : FrechetNikodym ν) : (A ∆ B).set = A.set ∆ B.set := by rfl

/-- The partial order on `MeasureTheory.FrechetNikodym ν` is inclusion of underlying sets. -/
@[grind =] lemma le_iff_subset {A B : FrechetNikodym ν} : A ≤ B ↔ A.set ⊆ B.set := by rfl

/-- `MeasureTheory.FrechetNikodym.empty` coincides with the Boolean bottom element $\bot$. -/
@[simp, grind =] lemma empty_eq_bot : (empty : FrechetNikodym ν) = ⊥ := rfl

/-- `MeasureTheory.FrechetNikodym.univ` coincides with the Boolean top element $\top$. -/
@[simp, grind =] lemma univ_eq_top : (univ : FrechetNikodym ν) = ⊤ := rfl

/-- `MeasureTheory.FrechetNikodym.compl` coincides with Boolean complementation. -/
@[simp, grind =] lemma compl_eq_compl (A : FrechetNikodym ν) : A.compl = Aᶜ := by rfl

/-- `MeasureTheory.FrechetNikodym.sup` coincides with the Boolean join. -/
@[simp, grind =] lemma sup_eq_sup (A B : FrechetNikodym ν) : A.sup B = A ⊔ B := by rfl

/-- `MeasureTheory.FrechetNikodym.inf` coincides with the Boolean meet. -/
@[simp, grind =] lemma inf_eq_inf (A B : FrechetNikodym ν) : A.inf B = A ⊓ B := by rfl

/-- `MeasureTheory.FrechetNikodym.sdiff` coincides with Boolean set difference. -/
@[simp, grind =] lemma sdiff_eq_sdiff (A B : FrechetNikodym ν) : A.sdiff B = A \ B := by rfl

/-- `MeasureTheory.FrechetNikodym.symmDiff` coincides with Boolean symmetric difference. -/
@[simp, grind =] lemma symmDiff_eq_symmDiff (A B : FrechetNikodym ν) : A.symmDiff B = A ∆ B :=
  by rfl

/-- When $X$ is nonempty, $\bot = \emptyset$ and $\top = X$ are distinct. -/
instance instNontrivial [Nonempty X] : Nontrivial (FrechetNikodym ν) :=
  ⟨⟨⊥, ⊤, fun h ↦ ‹Nonempty X›.elim fun x ↦ by
    have hx : x ∈ (⊤ : FrechetNikodym ν).set := trivial
    rw [← h, bot_set] at hx; exact hx⟩⟩

end BooleanAlgebra

section MetricAndBaire
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

/-- For a finite measure $\nu$, `MeasureTheory.FrechetNikodym ν` carries the symmetric-difference
pseudometric $d_\nu(A, B) = \nu(A \triangle B)$. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (FrechetNikodym ν) where
  dist A B := ν.real (A.set ∆ B.set)
  edist A B := ν (A.set ∆ B.set)
  dist_self A := by simp
  dist_comm A B := by rw [symmDiff_comm]
  dist_triangle A B C := (measureReal_mono (symmDiff_triangle A.set B.set C.set)).trans
    (measureReal_union_le _ _)
  edist_dist A B := (ofReal_measureReal (measure_ne_top ν _)).symm

/-- Distance in `MeasureTheory.FrechetNikodym ν` equals $\nu(A \triangle B)$ in $\mathbb{R}$. -/
lemma dist_eq (A B : FrechetNikodym ν) : dist A B = ν.real (A.set ∆ B.set) := by rfl

/-- Extended distance in `MeasureTheory.FrechetNikodym ν` equals $\nu(A \triangle B)$. -/
lemma edist_eq (A B : FrechetNikodym ν) : edist A B = ν (A.set ∆ B.set) := by rfl

/-- Distance from $A$ to $\bot = \emptyset$ in `MeasureTheory.FrechetNikodym ν` equals $\nu(A)$
in $\mathbb{R}$. -/
@[simp, grind =] lemma dist_bot_right (A : FrechetNikodym ν) : dist A ⊥ = ν.real A.set :=
  congrArg ν.real (symmDiff_bot A.set)

/-- Distance from $\bot = \emptyset$ to $A$ in `MeasureTheory.FrechetNikodym ν` equals $\nu(A)$
in $\mathbb{R}$. -/
@[simp, grind =] lemma dist_bot_left (A : FrechetNikodym ν) : dist ⊥ A = ν.real A.set := by
  rw [dist_comm, dist_bot_right]

/-- Extended distance from $A$ to $\bot = \emptyset$ in `MeasureTheory.FrechetNikodym ν` equals
$\nu(A)$. -/
@[simp, grind =] lemma edist_bot_right (A : FrechetNikodym ν) : edist A ⊥ = ν A.set :=
  congrArg ν (symmDiff_bot A.set)

/-- Extended distance from $\bot = \emptyset$ to $A$ in `MeasureTheory.FrechetNikodym ν` equals
$\nu(A)$. -/
@[simp, grind =] lemma edist_bot_left (A : FrechetNikodym ν) : edist ⊥ A = ν A.set := by
  rw [edist_comm, edist_bot_right]

/-- The canonical indicator map $\iota_\nu : \Sigma_\nu \to L^1(\nu; \mathbb{R})$ sending $A$ to
$[\mathbf{1}_A]$. -/
noncomputable def toLp (A : FrechetNikodym ν) : Lp ℝ 1 ν :=
  indicatorConstLp 1 A.measurableSet (measure_ne_top ν A.set) 1

/-- Definitional characterization of `MeasureTheory.FrechetNikodym.toLp`. -/
lemma toLp_def (A : FrechetNikodym ν) :
    A.toLp = indicatorConstLp 1 A.measurableSet (measure_ne_top ν A.set) 1 := by rfl

/-- Almost-everywhere evaluation of `MeasureTheory.FrechetNikodym.toLp` as $\mathbf{1}_A$. -/
lemma coeFn_toLp (A : FrechetNikodym ν) : ⇑A.toLp =ᵐ[ν] A.set.indicator (fun _ ↦ (1 : ℝ)) :=
  indicatorConstLp_coeFn

/-- The indicator map `MeasureTheory.FrechetNikodym.toLp` sends $\bot = \emptyset$ to $0$. -/
@[simp, grind =] lemma toLp_bot : (⊥ : FrechetNikodym ν).toLp = 0 := by simp [toLp_def]

/-- Distance between indicator classes in $L^1(\nu; \mathbb{R})$ equals $d_\nu(A, B)$. -/
@[simp, grind =] lemma dist_toLp (A B : FrechetNikodym ν) : dist A.toLp B.toLp = dist A B := by
  rw [toLp_def, toLp_def, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]; simp [dist_eq]

/-- The indicator map $\iota_\nu : \Sigma_\nu \to L^1(\nu; \mathbb{R})$ is an isometry. -/
theorem isometry_toLp : Isometry (FrechetNikodym.toLp (ν := ν)) := Isometry.of_dist_eq dist_toLp

/-- The range of $\iota_\nu : \Sigma_\nu \to L^1(\nu; \mathbb{R})$ consists precisely of those
classes in $L^1(\nu; \mathbb{R})$ that take values in $\{0, 1\}$ $\nu$-almost everywhere. -/
theorem range_toLp_eq :
    Set.range (FrechetNikodym.toLp (ν := ν)) = {f : Lp ℝ 1 ν | ∀ᵐ x ∂ν, f x = 0 ∨ f x = 1} := by
  ext f; simp only [Set.mem_range, mem_ofPred_eq]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨A, rfl⟩
    filter_upwards [A.coeFn_toLp] with x hx
    rw [hx]; by_cases hxA : x ∈ A.set <;> simp [hxA]
  · have hfm : AEMeasurable f ν := (Lp.aestronglyMeasurable f).aemeasurable
    let g := hfm.mk f
    let A : FrechetNikodym ν := ⟨g ⁻¹' {1}, hfm.measurable_mk (measurableSet_singleton 1)⟩
    refine ⟨A, Lp.ext ?_⟩
    filter_upwards [A.coeFn_toLp, hfm.ae_eq_mk, hf] with x hA hx h01
    rw [hA]
    rcases h01 with h0 | h1
    · have hg0 : g x = 0 := hx.symm.trans h0
      have hxnot : x ∉ A.set := by simp [A, hg0]
      simp [hxnot, h0]
    · have hg1 : g x = 1 := hx.symm.trans h1
      have hxmem : x ∈ A.set := by simp [A, hg1]
      simp [hxmem, h1]

/-- The range of $\iota_\nu : \Sigma_\nu \to L^1(\nu; \mathbb{R})$ is closed in
$L^1(\nu; \mathbb{R})$. -/
theorem isClosed_range_toLp : IsClosed (Set.range (FrechetNikodym.toLp (ν := ν))) := by
  rw [range_toLp_eq]
  refine IsSeqClosed.isClosed fun u f hu h_tendsto ↦ ?_
  simp only [mem_ofPred_eq] at hu ⊢
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  have hclosed : IsClosed ({0, 1} : Set ℝ) := (Set.finite_singleton 1 |>.insert 0).isClosed
  filter_upwards [ae_all_iff.2 fun k ↦ hu (φ k), hφ] with x hx hlim
  simpa using hclosed.mem_of_tendsto hlim (Eventually.of_forall hx)

/-- The Fréchet–Nikodym space $(\Sigma_\nu, d_\nu)$ of a finite measure is complete. -/
instance completeSpace : CompleteSpace (FrechetNikodym ν) :=
  isometry_toLp.isUniformInducing.completeSpace isClosed_range_toLp.isComplete

/-- By the Baire category theorem for complete pseudometric spaces,
`MeasureTheory.FrechetNikodym ν` is a Baire space. -/
theorem baireSpace : BaireSpace (FrechetNikodym ν) := inferInstance

/-- Complementation $A \mapsto A^c$ on `MeasureTheory.FrechetNikodym ν` is an isometry. -/
theorem isometry_compl : Isometry (fun A : FrechetNikodym ν ↦ Aᶜ) :=
  Isometry.of_dist_eq fun A B ↦ by simp [dist_eq]

/-- Complementation $A \mapsto A^c$ is continuous on `MeasureTheory.FrechetNikodym ν`. -/
theorem continuous_compl : Continuous (fun A : FrechetNikodym ν ↦ Aᶜ) := isometry_compl.continuous

private lemma dist_pair_le_two_mul_dist {p q : FrechetNikodym ν × FrechetNikodym ν} {S : Set X}
    (hsub : S ⊆ (p.1.set ∆ q.1.set) ∪ (p.2.set ∆ q.2.set)) :
    ν.real S ≤ (2 : ℝ≥0) * dist p q := by
  have h1 : ν.real S ≤ dist p.1 q.1 + dist p.2 q.2 :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  rw [Prod.dist_eq, NNReal.coe_ofNat]
  linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]

/-- Binary union $(A, B) \mapsto A \cup B$ is $2$-Lipschitz on
`MeasureTheory.FrechetNikodym ν × MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sup :
    LipschitzWith 2 (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ⊔ p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦
    dist_pair_le_two_mul_dist (ν := ν) union_symmDiff_union_subset

/-- Binary intersection $(A, B) \mapsto A \cap B$ is $2$-Lipschitz on
`MeasureTheory.FrechetNikodym ν × MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_inf :
    LipschitzWith 2 (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ⊓ p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ dist_pair_le_two_mul_dist (ν := ν) fun _ hx ↦ by
    simp only [inf_set, Set.mem_symmDiff, mem_inter_iff, mem_union] at hx ⊢; tauto

/-- Set difference $(A, B) \mapsto A \setminus B$ is $2$-Lipschitz on
`MeasureTheory.FrechetNikodym ν × MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sdiff :
    LipschitzWith 2 (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 \ p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ dist_pair_le_two_mul_dist (ν := ν) fun _ hx ↦ by
    simp only [sdiff_set, Set.mem_symmDiff, Set.mem_sdiff, mem_union] at hx ⊢; tauto

/-- Symmetric difference $(A, B) \mapsto A \triangle B$ is $2$-Lipschitz on
`MeasureTheory.FrechetNikodym ν × MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_symmDiff :
    LipschitzWith 2 (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ∆ p.2) :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ dist_pair_le_two_mul_dist (ν := ν) <| by
    simp only [symmDiff_set]; rw [symmDiff_symmDiff_symmDiff_comm]; exact symmDiff_subset_union

/-- Left union $A \mapsto A \cup B$ is $1$-Lipschitz on `MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sup_left (B : FrechetNikodym ν) :
    LipschitzWith 1 (fun A : FrechetNikodym ν ↦ A ⊔ B) :=
  LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    exact measureReal_mono fun x hx ↦ by
      simp only [sup_set, Set.mem_symmDiff, mem_union] at hx ⊢; tauto

/-- Right union $B \mapsto A \cup B$ is $1$-Lipschitz on `MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sup_right (A : FrechetNikodym ν) :
    LipschitzWith 1 (fun B : FrechetNikodym ν ↦ A ⊔ B) := by
  simpa only [sup_comm A] using lipschitzWith_sup_left (ν := ν) A

/-- Left intersection $A \mapsto A \cap B$ is $1$-Lipschitz on `MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_inf_left (B : FrechetNikodym ν) :
    LipschitzWith 1 (fun A : FrechetNikodym ν ↦ A ⊓ B) :=
  LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    exact measureReal_mono fun x hx ↦ by
      simp only [inf_set, Set.mem_symmDiff, mem_inter_iff] at hx ⊢; tauto

/-- Right intersection $B \mapsto A \cap B$ is $1$-Lipschitz on `MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_inf_right (A : FrechetNikodym ν) :
    LipschitzWith 1 (fun B : FrechetNikodym ν ↦ A ⊓ B) := by
  simpa only [inf_comm A] using lipschitzWith_inf_left (ν := ν) A

/-- Left set difference $A \mapsto A \setminus B$ is $1$-Lipschitz on
`MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sdiff_left (B : FrechetNikodym ν) :
    LipschitzWith 1 (fun A : FrechetNikodym ν ↦ A \ B) :=
  LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    exact measureReal_mono fun x hx ↦ by
      simp only [sdiff_set, Set.mem_symmDiff, Set.mem_sdiff] at hx ⊢; tauto

/-- Right set difference $B \mapsto A \setminus B$ is $1$-Lipschitz on
`MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_sdiff_right (A : FrechetNikodym ν) :
    LipschitzWith 1 (fun B : FrechetNikodym ν ↦ A \ B) :=
  LipschitzWith.of_dist_le_mul fun B₁ B₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    exact measureReal_mono fun x hx ↦ by
      simp only [sdiff_set, Set.mem_symmDiff, Set.mem_sdiff] at hx ⊢; tauto

/-- Left symmetric difference $A \mapsto A \triangle B$ is $1$-Lipschitz on
`MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_symmDiff_left (B : FrechetNikodym ν) :
    LipschitzWith 1 (fun A : FrechetNikodym ν ↦ A ∆ B) :=
  LipschitzWith.of_dist_le_mul fun A₁ A₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq]
    exact measureReal_mono fun x hx ↦ by
      simp only [symmDiff_set, Set.mem_symmDiff] at hx ⊢; tauto

/-- Right symmetric difference $B \mapsto A \triangle B$ is $1$-Lipschitz on
`MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_symmDiff_right (A : FrechetNikodym ν) :
    LipschitzWith 1 (fun B : FrechetNikodym ν ↦ A ∆ B) := by
  simpa only [symmDiff_comm A] using lipschitzWith_symmDiff_left (ν := ν) A

/-- Union is continuous on `MeasureTheory.FrechetNikodym ν`. -/
theorem continuous_sup : Continuous (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ⊔ p.2) :=
  lipschitzWith_sup.continuous

/-- Intersection is continuous on `MeasureTheory.FrechetNikodym ν`. -/
theorem continuous_inf : Continuous (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ⊓ p.2) :=
  lipschitzWith_inf.continuous

/-- Set difference is continuous on `MeasureTheory.FrechetNikodym ν`. -/
theorem continuous_sdiff : Continuous (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 \ p.2) :=
  lipschitzWith_sdiff.continuous

/-- Symmetric difference is continuous on `MeasureTheory.FrechetNikodym ν`. -/
theorem continuous_symmDiff :
    Continuous (fun p : FrechetNikodym ν × FrechetNikodym ν ↦ p.1 ∆ p.2) :=
  lipschitzWith_symmDiff.continuous

/-- The mass map $A \mapsto \nu(A)$ (in $\mathbb{R}$) is $1$-Lipschitz on
`MeasureTheory.FrechetNikodym ν`. -/
theorem lipschitzWith_measureReal :
    LipschitzWith 1 (fun A : FrechetNikodym ν ↦ ν.real A.set) :=
  LipschitzWith.of_dist_le_mul fun A B ↦ by
    simpa [Real.dist_eq, dist_eq, measureReal_def] using
      TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff
        (measure_ne_top ν A.set) (measure_ne_top ν B.set)

/-- For any vector measure $\mu : \Sigma \to E$ into a normed additive commutative group $E$ with
$\mu \ll \nu$, the evaluation map $A \mapsto \mu(A)$ on `MeasureTheory.FrechetNikodym ν` is
uniformly continuous. -/
theorem uniformContinuous_eval_vectorMeasure {E : Type*} [NormedAddCommGroup E]
    {μ : VectorMeasure X E} (hμν : μ ≪ᵥ ν.toENNRealVectorMeasure) :
    UniformContinuous (fun A : FrechetNikodym ν ↦ μ A.set) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (VectorMeasure.isEpsDeltaContinuous_iff_ennreal.mp hμν.isEpsDeltaContinuous) _ (half_pos hε)
  let r : ℝ := (min δ 1).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos (lt_min hδ_pos zero_lt_one).ne' (by simp)
  refine ⟨r, hr_pos, fun {A B} hAB ↦ ?_⟩
  have h_edist : ν (A.set ∆ B.set) < δ := by
    have h1 : ENNReal.ofReal (dist A B) < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hAB
    rw [dist_eq, ofReal_measureReal (measure_ne_top ν _),
      ENNReal.ofReal_toReal (by simp : min δ 1 ≠ ∞)] at h1
    exact h1.trans_le (min_le_left _ _)
  have h_sub_eq : μ A.set - μ B.set = μ (A.set \ B.set) - μ (B.set \ A.set) := by
    have hA : μ A.set = μ (A.set ∩ B.set) + μ (A.set \ B.set) := by
      rw [← VectorMeasure.of_union disjoint_inf_sdiff
        (A.measurableSet.inter B.measurableSet) (A.measurableSet.diff B.measurableSet),
        inter_union_sdiff]
    have hB : μ B.set = μ (A.set ∩ B.set) + μ (B.set \ A.set) := by
      rw [inter_comm, ← VectorMeasure.of_union disjoint_inf_sdiff
        (B.measurableSet.inter A.measurableSet) (B.measurableSet.diff A.measurableSet),
        inter_union_sdiff]
    rw [hA, hB]; abel
  rw [dist_eq_norm, h_sub_eq]
  exact (norm_sub_le _ _).trans_lt <| (add_lt_add
    (hδ (A.measurableSet.diff B.measurableSet) ((measure_mono subset_union_left).trans_lt h_edist))
    (hδ (B.measurableSet.diff A.measurableSet) ((measure_mono subset_union_right).trans_lt
      h_edist))).trans_eq (add_halves ε)

/-- For any vector measure $\mu : \Sigma \to E$ with $\mu \ll \nu$, the evaluation map
$A \mapsto \mu(A)$ on `MeasureTheory.FrechetNikodym ν` is continuous. -/
theorem continuous_eval_vectorMeasure {E : Type*} [NormedAddCommGroup E]
    {μ : VectorMeasure X E} (hμν : μ ≪ᵥ ν.toENNRealVectorMeasure) :
    Continuous (fun A : FrechetNikodym ν ↦ μ A.set) :=
  (uniformContinuous_eval_vectorMeasure hμν).continuous

/-- Non-degeneracy witness: on any measurable space equipped with a Dirac measure $\delta_x$, the
Fréchet–Nikodym distance between $\bot = \emptyset$ and $\top = X$ equals $1 > 0$. -/
theorem dist_bot_top_dirac (x : X) :
    dist (⊥ : FrechetNikodym (Measure.dirac x)) ⊤ = 1 := by
  rw [dist_bot_left, top_set]; simp [Measure.real]

/-- Non-degeneracy witness: on `Bool` equipped with $\delta_{\mathrm{true}}$, the Fréchet–Nikodym
distance between $\bot = \emptyset$ and $\top = \mathrm{Bool}$ equals $1 > 0$. -/
theorem dist_bot_top_dirac_bool :
    dist (⊥ : FrechetNikodym (Measure.dirac true : Measure Bool)) ⊤ = 1 :=
  dist_bot_top_dirac true

end MetricAndBaire
end FrechetNikodym

namespace VectorMeasure

section VitaliHahnSaks

private lemma vitali_hahn_saks_of_isFiniteMeasure
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {ν : Measure X} [IsFiniteMeasure ν]
    {μ : ℕ → VectorMeasure X E} (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (n : ℕ) ⦃s : Set X⦄, MeasurableSet s → ν s < δ → ‖μ n s‖ < ε := by
  have hε3 : 0 < ε / 3 := by linarith
  let F : ℕ → Set (FrechetNikodym ν) := fun m ↦
    ⋂ i ≥ m, ⋂ j ≥ m, {A : FrechetNikodym ν | ‖μ i A.set - μ j A.set‖ ≤ ε / 3}
  have hF_closed (m : ℕ) : IsClosed (F m) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun _ ↦ isClosed_Iic.preimage
        (((FrechetNikodym.continuous_eval_vectorMeasure (h_ac i)).sub
          (FrechetNikodym.continuous_eval_vectorMeasure (h_ac j))).norm)
  have hF_cover : (⋃ m, F m) = Set.univ := Set.eq_univ_of_forall fun A ↦ by
    rcases Metric.cauchySeq_iff.mp (h_cauchy A.set A.measurableSet) (ε / 3) hε3 with ⟨M, hM⟩
    exact mem_iUnion.mpr ⟨M, mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mpr fun j hj ↦ by
      simpa [dist_eq_norm] using (hM i hi j hj).le⟩
  obtain ⟨M, A₀, hA₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hA₀)
  choose δ_fn hδ_pos hδ_spec using fun k : Fin (M + 1) ↦
    (isEpsDeltaContinuous_iff_ennreal.mp (h_ac k).isEpsDeltaContinuous) (ε / 3) hε3
  let δ : ℝ≥0∞ := min (ENNReal.ofReal r) (Finset.univ.inf δ_fn)
  refine ⟨δ, lt_min (ENNReal.ofReal_pos.mpr hr_pos)
    ((Finset.lt_inf_iff ENNReal.zero_lt_top).mpr fun k _ ↦ hδ_pos k), fun n s hs hνs ↦ ?_⟩
  have hνs_fin : ∀ k : Fin (M + 1), ‖μ k s‖ < ε / 3 := fun k ↦
    hδ_spec k hs (hνs.trans_le ((min_le_right _ _).trans (Finset.inf_le (Finset.mem_univ k))))
  by_cases hn : n ≤ M
  · linarith [hνs_fin ⟨n, Nat.lt_succ_of_le hn⟩]
  · have hnM : M ≤ n := by omega
    let S_fn : FrechetNikodym ν := ⟨s, hs⟩
    let B_pos : FrechetNikodym ν := A₀ ⊔ S_fn
    let B_neg : FrechetNikodym ν := A₀ \ S_fn
    have hνs_real : ν.real s < r := (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp <|
      (ofReal_measureReal (measure_ne_top ν s)).symm ▸ hνs.trans_le (min_le_left _ _)
    have hB_pos_mem : B_pos ∈ F M := hr_ball <| Metric.mem_ball.mpr <|
      (measureReal_mono fun x hx ↦ by
        simp only [B_pos, S_fn, FrechetNikodym.sup_set, Set.mem_symmDiff, mem_union] at hx
        tauto).trans_lt hνs_real
    have hB_neg_mem : B_neg ∈ F M := hr_ball <| Metric.mem_ball.mpr <|
      (measureReal_mono fun x hx ↦ by
        simp only [B_neg, S_fn, FrechetNikodym.sdiff_set, Set.mem_symmDiff, Set.mem_sdiff] at hx
        tauto).trans_lt hνs_real
    simp only [F, mem_iInter, mem_ofPred_eq] at hB_pos_mem hB_neg_mem
    have h_decomp (k : ℕ) : μ k s = μ k B_pos.set - μ k B_neg.set := by
      have h_add : μ k B_pos.set = μ k B_neg.set + μ k s := by
        have h_u : B_pos.set = B_neg.set ∪ s := by simp [B_neg, B_pos, S_fn]
        exact h_u ▸ VectorMeasure.of_union disjoint_sdiff_left B_neg.measurableSet hs
      rw [h_add]; abel
    have h_ident : μ n s =
        (μ n B_pos.set - μ M B_pos.set) - (μ n B_neg.set - μ M B_neg.set) + μ M s := by
      rw [h_decomp n, h_decomp M]; abel
    rw [h_ident]
    have h_tri := (norm_add_le ((μ n B_pos.set - μ M B_pos.set) - (μ n B_neg.set - μ M B_neg.set))
      (μ M s)).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith [hB_pos_mem n hnM M le_rfl, hB_neg_mem n hnM M le_rfl,
      hνs_fin ⟨M, Nat.lt_succ_self M⟩]

/-- Extended-real threshold formulation of the Vitali–Hahn–Saks theorem for an arbitrary
nonnegative measure $\nu$. -/
theorem vitali_hahn_saks_ennreal {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {μ : ℕ → VectorMeasure X E}
    (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (n : ℕ) ⦃s : Set X⦄, MeasurableSet s → ν s < δ → ‖μ n s‖ < ε := by
  by_contra! H
  choose n_seq S hS_meas hS_lt hS_ge using
    fun k : ℕ ↦ H ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) (ENNReal.pow_pos (by simp) (k + 1))
  let U : Set X := ⋃ k, S k
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hS_meas
  have hνU_lt : ν U < ∞ := (measure_iUnion_le S).trans_lt <|
    (tsum_le_tsum fun k ↦ (hS_lt k).le).trans_lt <| by
      simp only [pow_succ']
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top (by simp) (by simp)
  let ν' : Measure X := ν.restrict U
  have hν'_fin : IsFiniteMeasure ν' := ⟨by simpa [ν', Measure.restrict_apply_univ] using hνU_lt⟩
  let μ' : ℕ → VectorMeasure X E := fun n ↦ (μ n).restrict U
  have h_ac' (n : ℕ) : μ' n ≪ᵥ ν'.toENNRealVectorMeasure :=
    AbsolutelyContinuous.mk fun s hs h0 ↦ by
      rw [Measure.toENNRealVectorMeasure_apply_measurable hs, Measure.restrict_apply hs] at h0
      rw [restrict_apply (μ n) hU_meas hs]
      exact h_ac n ((Measure.toENNRealVectorMeasure_apply_measurable (hs.inter hU_meas)).trans h0)
  have h_cauchy' (s : Set X) (hs : MeasurableSet s) : CauchySeq (fun n ↦ μ' n s) := by
    simp_rw [μ', restrict_apply _ hU_meas hs]; exact h_cauchy (s ∩ U) (hs.inter hU_meas)
  obtain ⟨δ', hδ'_pos, hδ'⟩ := vitali_hahn_saks_of_isFiniteMeasure h_ac' h_cauchy' hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) < δ' :=
    (((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
      (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds hδ'_pos)).exists
  have hSk_sub : S k ⊆ U := subset_iUnion S k
  have hν'_Sk : ν' (S k) < δ' := by
    rw [Measure.restrict_apply (hS_meas k), inter_eq_left.mpr hSk_sub]; exact (hS_lt k).trans hk
  have hμ'_Sk : ‖μ' (n_seq k) (S k)‖ < ε := hδ' (n_seq k) (hS_meas k) hν'_Sk
  rw [restrict_eq_self (μ (n_seq k)) hU_meas (hS_meas k) hSk_sub] at hμ'_Sk
  linarith [hS_ge k]

/-- **The Vitali–Hahn–Saks Theorem**: Let $\nu$ be an arbitrary (not necessarily finite or
$\sigma$-finite) nonnegative measure on $(X, \Sigma)$, and let $(\mu_n)_{n \in \mathbb{N}}$ be a
sequence of $E$-valued vector measures with $\mu_n \ll \nu$ for all $n$ such that $(\mu_n(S))$ is
Cauchy in $E$ for every $S \in \Sigma$. Then $(\mu_n)$ is uniformly $\varepsilon$-$\delta$
continuous with respect to $\nu$ (with a positive real threshold $\delta > 0$). -/
theorem vitali_hahn_saks {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {μ : ℕ → VectorMeasure X E}
    (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) ⦃s : Set X⦄, MeasurableSet s → ν s < ENNReal.ofReal δ → ‖μ n s‖ < ε := by
  obtain ⟨δ₀, hδ₀, hμ⟩ := vitali_hahn_saks_ennreal h_ac h_cauchy hε
  let m : ℝ≥0∞ := min 1 δ₀
  have hm_top : m ≠ ∞ := ((min_le_left 1 δ₀).trans_lt ENNReal.one_lt_top).ne
  refine ⟨m.toReal, ENNReal.toReal_pos (lt_min zero_lt_one hδ₀).ne' hm_top, fun n s hs hνs ↦ ?_⟩
  exact hμ n hs (hνs.trans_le ((ENNReal.ofReal_toReal hm_top).trans_le (min_le_right 1 δ₀)))

/-- Specialization of `MeasureTheory.VectorMeasure.vitali_hahn_saks` when $(\mu_n(S))$ converges
setwise on $\Sigma$. -/
theorem vitali_hahn_saks_of_tendsto {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {ν : Measure X} {μ : ℕ → VectorMeasure X E} {μ₀ : Set X → E}
    (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_tendsto : ∀ s, MeasurableSet s → Tendsto (fun n ↦ μ n s) atTop (𝓝 (μ₀ s)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) ⦃s : Set X⦄, MeasurableSet s → ν s < ENNReal.ofReal δ → ‖μ n s‖ < ε :=
  vitali_hahn_saks h_ac (fun s hs ↦ (h_tendsto s hs).cauchySeq) hε

/-- Semivariation form of the Vitali–Hahn–Saks theorem over a real normed space $E$ with real
thresholds $\varepsilon, \delta > 0$. -/
theorem vitali_hahn_saks_semivariation {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X} {μ : ℕ → VectorMeasure X E}
    (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) ⦃s : Set X⦄,
      MeasurableSet s → ν s < ENNReal.ofReal δ → (μ n).semivariation s ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := vitali_hahn_saks h_ac h_cauchy (half_pos hε)
  refine ⟨δ, hδ_pos, fun n s hs hνs ↦ ?_⟩
  by_contra! h_gt
  obtain ⟨t, hts, ht_meas, ht_gt⟩ := exists_subset_lt_eNorm_apply_of_lt_semivariation hs h_gt
  have h_norm : ‖μ n t‖ < ε / 2 := hδ n ht_meas ((measure_mono hts).trans_lt hνs)
  have h_enorm : 2 * ‖μ n t‖ₑ ≤ ENNReal.ofReal ε := by
    rw [← ofReal_norm]
    calc 2 * ENNReal.ofReal ‖μ n t‖
      _ ≤ 2 * ENNReal.ofReal (ε / 2) := by gcongr
      _ = ENNReal.ofReal (2 * (ε / 2)) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = ENNReal.ofReal ε := by rw [mul_div_cancel₀ _ two_ne_zero]
  exact (ht_gt.trans_le h_enorm).false

/-- Extended-real semivariation formulation of the Vitali–Hahn–Saks theorem over a real normed
space $E$. -/
theorem vitali_hahn_saks_semivariation_ennreal {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure X} {μ : ℕ → VectorMeasure X E}
    (h_ac : ∀ n, μ n ≪ᵥ ν.toENNRealVectorMeasure)
    (h_cauchy : ∀ s, MeasurableSet s → CauchySeq (fun n ↦ μ n s))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (n : ℕ) ⦃s : Set X⦄,
      MeasurableSet s → ν s < δ → (μ n).semivariation s ≤ ε := by
  by_cases hε_top : ε = ∞
  · exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ hε_top ▸ le_top⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    vitali_hahn_saks_semivariation h_ac h_cauchy (ENNReal.toReal_pos hε.ne' hε_top)
  refine ⟨ENNReal.ofReal δ, ENNReal.ofReal_pos.mpr hδ_pos, fun n s hs hνs ↦ ?_⟩
  simpa [ENNReal.ofReal_toReal hε_top] using hδ n hs hνs

end VitaliHahnSaks
end VectorMeasure

end MeasureTheory
