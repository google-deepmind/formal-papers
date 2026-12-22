module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import Mathlib.Analysis.Normed.Group.Seminorm
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.Matrix

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Group Pseudo-Norms, Struble's Proper Metrization, and the Kakutani–Kodaira–Struble Theorem

A continuous **group pseudo-norm** (`TopologicalGroup.GroupPseudoNorm G`) on a group `G` equipped
with a topology is a continuous function `p : G → ℝ` satisfying `p 1 = 0`, `p g⁻¹ = p g`, and
`p (g * h) ≤ p g + p h`. Every group pseudo-norm induces a right-invariant pseudometric
`p.rightDist g h = p (g * h⁻¹)`, open and closed balls `p.openBall r` and `p.closedBall r`, and a
closed subgroup kernel `p.ker : ClosedSubgroup G`.

This module develops continuous group pseudo-norms—properness (`p.IsProper`), definiteness
(`p.IsNorm`), topological compatibility (`p.IsCompatible`), normality (`p.IsNormal`), and pullbacks
along continuous homomorphisms (`p.comap`)—and proves three foundational structure theorems for
locally compact groups:

1. **Open σ-compact subgroups** (`TopologicalGroup.exists_openSubgroup_sigmaCompact`): every weakly
   locally compact (in particular, locally compact) topological group admits an open subgroup that
   is σ-compact in the subspace topology.
2. **Struble's proper metrization theorem (1974)**
   (`TopologicalGroup.exists_compatible_proper_groupPseudoNorm` and
   `TopologicalGroup.exists_compatible_proper_groupPseudoNorm_iff`): a topological group `G` admits
   a compatible and proper group pseudo-norm if and only if `G` is locally compact, Hausdorff,
   σ-compact, and first-countable, proved under standard Lean axioms via Birkhoff–Kakutani
   right-invariant
   metrization, a multiplicatively graded exhaustion `V i * V j ⊆ V (i + j)`, and a prefix-peeling
   strong induction on chain infima.
3. **Kakutani–Kodaira–Struble theorem**
   (`TopologicalGroup.exists_proper_normal_groupPseudoNorm_subset` and
   `TopologicalGroup.exists_proper_normal_groupPseudoNorm_subset_of_isOpen`): in any σ-compact
   locally compact Hausdorff topological group `G`, for every identity neighborhood `V ∈ 𝓝 1`
   there exist a proper, normal group pseudo-norm `p` on `G` and `r > 0` with `p.openBall r ⊆ V`.

## Main declarations

- `TopologicalGroup.GroupPseudoNorm`: bundled continuous group pseudo-norms with `FunLike`,
  `ContinuousMapClass`, and `GroupSeminormClass` instances, algebraic inequalities, `openBall`,
  `closedBall`, `rightDist`, and `ker`.
- `TopologicalGroup.GroupPseudoNorm.IsProper`, `TopologicalGroup.GroupPseudoNorm.IsNorm`,
  `TopologicalGroup.GroupPseudoNorm.IsCompatible`, `TopologicalGroup.GroupPseudoNorm.IsNormal`:
  predicates with `_def` and `@[simp, grind =]` `_iff` characterizations, `isNormal_iff_conj`,
  `IsNormal.normal_ker`, `IsCompatible.isNormal`, `comap`, and `isProper_comap_quotientGroupMk'`.
- `OpenSubgroup.indGroupPseudoNorm`: `{0, 1}`-valued continuous indicator pseudo-norm of an open
  subgroup, with normality equivalent to subgroup normality (`isNormal_indGroupPseudoNorm_iff`).
- `TopologicalGroup.exists_openSubgroup_sigmaCompact`: open σ-compact subgroup of any weakly
  locally compact topological group.
- `TopologicalGroup.exists_compatible_proper_groupPseudoNorm`,
  `TopologicalGroup.compatibleProperGroupPseudoNorm`,
  `TopologicalGroup.exists_compatible_proper_groupPseudoNorm_iff`: Struble's proper metrization
  theorem and full topological characterization.
- `TopologicalGroup.exists_proper_normal_groupPseudoNorm_subset`,
  `TopologicalGroup.exists_proper_normal_groupPseudoNorm_subset_of_isOpen`: the
  Kakutani–Kodaira–Struble theorem.
- Concrete separating witnesses on `Multiplicative ℝ`, `Multiplicative (ZMod 2)`, and
  `Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)`.

## References

* Adrien Le Boudec, Todor Tsankov, *Continuity of the stabilizer map and irreducible
  extensions*, arXiv:2302.03083 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped Pointwise

namespace TopologicalGroup

/-! ### Continuous Group Pseudo-Norms, Balls, and Right-Invariant Pseudometrics -/

/-- A continuous **group pseudo-norm** on a group `G` equipped with a topology is a continuous map
`p : G → ℝ` sending `1` to `0` that is inversion-symmetric and submultiplicative. -/
structure GroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The underlying real-valued function of the group pseudo-norm. -/
  toFun : G → ℝ
  /-- Continuity of `toFun` on `G`. -/
  continuous' : Continuous toFun
  /-- Vanishing at the group identity `1`. -/
  map_one' : toFun 1 = 0
  /-- Symmetry under group inversion: `toFun g⁻¹ = toFun g`. -/
  map_inv' : ∀ g, toFun g⁻¹ = toFun g
  /-- Submultiplicativity: `toFun (g * h) ≤ toFun g + toFun h`. -/
  mul_le' : ∀ g h, toFun (g * h) ≤ toFun g + toFun h

namespace GroupPseudoNorm

section Basic

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Coercion of a `GroupPseudoNorm G` to a function `G → ℝ`. -/
instance instFunLike : FunLike (GroupPseudoNorm G) G ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Every `GroupPseudoNorm G` is continuous via `ContinuousMapClass`. -/
instance instContinuousMapClass : ContinuousMapClass (GroupPseudoNorm G) G ℝ where
  map_continuous f := f.continuous'

/-- Every `GroupPseudoNorm G` is a `GroupSeminormClass` morphism. -/
instance instGroupSeminormClass : GroupSeminormClass (GroupPseudoNorm G) G ℝ where
  map_one_eq_zero f := f.map_one'
  map_mul_le_add f := f.mul_le'
  map_inv_eq_map f := f.map_inv'

@[simp] theorem toFun_eq_coe (p : GroupPseudoNorm G) : p.toFun = p := rfl

@[simp, grind =]
theorem coe_mk (f : G → ℝ) (hf : Continuous f) (h1 : f 1 = 0) (hinv : ∀ g, f g⁻¹ = f g)
    (hmul : ∀ g h, f (g * h) ≤ f g + f h) : ⇑(mk f hf h1 hinv hmul) = f := rfl

/-- Two group pseudo-norms are equal iff they take the same value at every group element. -/
@[ext] theorem ext {p q : GroupPseudoNorm G} (h : ∀ g, p g = q g) : p = q := DFunLike.ext p q h

/-- The identically zero group pseudo-norm on `G`. -/
instance instZero : Zero (GroupPseudoNorm G) :=
  ⟨⟨0, continuous_const, rfl, fun _ ↦ rfl, fun _ _ ↦ by simp⟩⟩

/-- Applying the zero `GroupPseudoNorm` evaluates to `0` everywhere. -/
instance instIsZeroApply : IsZeroApply (GroupPseudoNorm G) where

/-- `GroupPseudoNorm G` is inhabited by the identically zero group pseudo-norm. -/
instance instInhabited : Inhabited (GroupPseudoNorm G) := ⟨0⟩

/-- Pointwise sum of two continuous group pseudo-norms. -/
instance instAdd : Add (GroupPseudoNorm G) where
  add p q :=
    { toFun := fun g ↦ p g + q g
      continuous' := p.continuous'.add q.continuous'
      map_one' := by simp
      map_inv' := fun _ ↦ by simp
      mul_le' := fun g h ↦
        (add_le_add (p.mul_le' g h) (q.mul_le' g h)).trans_eq (add_add_add_comm _ _ _ _) }

@[simp, grind =]
theorem add_apply (p q : GroupPseudoNorm G) (g : G) : (p + q) g = p g + q g := rfl

/-- Continuity of a group pseudo-norm `p : GroupPseudoNorm G`. -/
theorem continuous (p : GroupPseudoNorm G) : Continuous p := p.continuous'

/-- A group pseudo-norm vanishes at `1`. -/
theorem map_one (p : GroupPseudoNorm G) : p 1 = 0 := p.map_one'

/-- A group pseudo-norm is invariant under inversion. -/
theorem map_inv (p : GroupPseudoNorm G) (g : G) : p g⁻¹ = p g := p.map_inv' g

/-- Submultiplicativity `p (g * h) ≤ p g + p h` of a group pseudo-norm. -/
theorem mul_le (p : GroupPseudoNorm G) (g h : G) : p (g * h) ≤ p g + p h := p.mul_le' g h

/-- Every group pseudo-norm takes nonnegative values. -/
theorem nonneg (p : GroupPseudoNorm G) (g : G) : 0 ≤ p g := apply_nonneg p g

/-- Symmetry of `p (g * h⁻¹)` in `g` and `h`. -/
theorem mul_inv_comm (p : GroupPseudoNorm G) (g h : G) : p (g * h⁻¹) = p (h * g⁻¹) := by
  simpa only [mul_inv_rev, inv_inv] using (p.map_inv (g * h⁻¹)).symm

/-- Upper bound `p g ≤ p (g * h) + p h` obtained from `g = (g * h) * h⁻¹`. -/
theorem le_add_of_mul (p : GroupPseudoNorm G) (g h : G) : p g ≤ p (g * h) + p h := by
  simpa only [mul_inv_cancel_right, p.map_inv] using p.mul_le (g * h) h⁻¹

/-- Reverse triangle inequality `|p g - p h| ≤ p (g * h⁻¹)` for a group pseudo-norm. -/
theorem abs_sub_le (p : GroupPseudoNorm G) (g h : G) : |p g - p h| ≤ p (g * h⁻¹) := by
  simpa only [div_eq_mul_inv] using abs_sub_map_le_div p g h

/-- Submultiplicativity over finite lists: `p l.prod ≤ (l.map p).sum`. -/
theorem list_prod_le (p : GroupPseudoNorm G) : ∀ l : List G, p l.prod ≤ (l.map p).sum
  | [] => by simp
  | g :: l => by
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      exact (p.mul_le g l.prod).trans (add_le_add le_rfl (p.list_prod_le l))

/-! #### Open and Closed Balls -/

/-- The open ball `{g : G | p g < r}` of radius `r` around `1` for `p : GroupPseudoNorm G`. -/
def openBall (p : GroupPseudoNorm G) (r : ℝ) : Set G := {g | p g < r}

lemma openBall_def (p : GroupPseudoNorm G) (r : ℝ) : p.openBall r = {g | p g < r} := rfl

@[simp, grind =]
theorem mem_openBall_iff {p : GroupPseudoNorm G} {r : ℝ} {g : G} :
    g ∈ p.openBall r ↔ p g < r := Iff.rfl

/-- Every open ball `p.openBall r` is an open subset of `G`. -/
theorem isOpen_openBall (p : GroupPseudoNorm G) (r : ℝ) : IsOpen (p.openBall r) :=
  isOpen_Iio.preimage p.continuous

@[grind =]
theorem one_mem_openBall_iff {p : GroupPseudoNorm G} {r : ℝ} :
    (1 : G) ∈ p.openBall r ↔ 0 < r := by simp

/-- The identity `1` belongs to `p.openBall r` whenever `0 < r`. -/
theorem one_mem_openBall (p : GroupPseudoNorm G) {r : ℝ} (hr : 0 < r) :
    (1 : G) ∈ p.openBall r := p.one_mem_openBall_iff.mpr hr

/-- For `0 < r`, `p.openBall r` belongs to the identity neighborhood filter `𝓝 1`. -/
theorem openBall_mem_nhds_one (p : GroupPseudoNorm G) {r : ℝ} (hr : 0 < r) :
    p.openBall r ∈ 𝓝 (1 : G) :=
  (p.isOpen_openBall r).mem_nhds (p.one_mem_openBall hr)

@[simp, grind =]
theorem inv_openBall (p : GroupPseudoNorm G) (r : ℝ) : (p.openBall r)⁻¹ = p.openBall r := by
  ext g; simp

/-- Open balls of a group pseudo-norm are monotone in the radius. -/
theorem openBall_mono (p : GroupPseudoNorm G) {r s : ℝ} (hrs : r ≤ s) :
    p.openBall r ⊆ p.openBall s :=
  fun _ hg ↦ mem_openBall_iff.mpr (lt_of_lt_of_le (mem_openBall_iff.mp hg) hrs)

/-- Pointwise product inclusion `p.openBall r * p.openBall s ⊆ p.openBall (r + s)`. -/
theorem openBall_mul_openBall_subset (p : GroupPseudoNorm G) (r s : ℝ) :
    p.openBall r * p.openBall s ⊆ p.openBall (r + s) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mem_openBall_iff.mpr ((p.mul_le a b).trans_lt (add_lt_add ha hb))

/-- The closed ball `{g : G | p g ≤ r}` of radius `r` around `1` for `p : GroupPseudoNorm G`. -/
def closedBall (p : GroupPseudoNorm G) (r : ℝ) : Set G := {g | p g ≤ r}

lemma closedBall_def (p : GroupPseudoNorm G) (r : ℝ) : p.closedBall r = {g | p g ≤ r} := rfl

@[simp, grind =]
theorem mem_closedBall_iff {p : GroupPseudoNorm G} {r : ℝ} {g : G} :
    g ∈ p.closedBall r ↔ p g ≤ r := Iff.rfl

/-- Every closed ball `p.closedBall r` is a closed subset of `G`. -/
theorem isClosed_closedBall (p : GroupPseudoNorm G) (r : ℝ) : IsClosed (p.closedBall r) :=
  isClosed_Iic.preimage p.continuous

@[grind =]
theorem one_mem_closedBall_iff {p : GroupPseudoNorm G} {r : ℝ} :
    (1 : G) ∈ p.closedBall r ↔ 0 ≤ r := by simp

/-- The identity `1` belongs to `p.closedBall r` whenever `0 ≤ r`. -/
theorem one_mem_closedBall (p : GroupPseudoNorm G) {r : ℝ} (hr : 0 ≤ r) :
    (1 : G) ∈ p.closedBall r := p.one_mem_closedBall_iff.mpr hr

@[simp, grind =]
theorem inv_closedBall (p : GroupPseudoNorm G) (r : ℝ) : (p.closedBall r)⁻¹ = p.closedBall r := by
  ext g; simp

/-- Every open ball `p.openBall r` is contained in `p.closedBall r`. -/
theorem openBall_subset_closedBall (p : GroupPseudoNorm G) (r : ℝ) :
    p.openBall r ⊆ p.closedBall r :=
  fun _ hg ↦ mem_closedBall_iff.mpr (le_of_lt (mem_openBall_iff.mp hg))

/-- Every closed ball `p.closedBall r` is contained in `p.openBall s` whenever `r < s`. -/
theorem closedBall_subset_openBall (p : GroupPseudoNorm G) {r s : ℝ} (hrs : r < s) :
    p.closedBall r ⊆ p.openBall s :=
  fun _ hg ↦ mem_openBall_iff.mpr (lt_of_le_of_lt (mem_closedBall_iff.mp hg) hrs)

/-- Closed balls of a group pseudo-norm are monotone in the radius. -/
theorem closedBall_mono (p : GroupPseudoNorm G) {r s : ℝ} (hrs : r ≤ s) :
    p.closedBall r ⊆ p.closedBall s :=
  fun _ hg ↦ mem_closedBall_iff.mpr (le_trans (mem_closedBall_iff.mp hg) hrs)

/-- Pointwise product inclusion `p.closedBall r * p.closedBall s ⊆ p.closedBall (r + s)`. -/
theorem closedBall_mul_closedBall_subset (p : GroupPseudoNorm G) (r s : ℝ) :
    p.closedBall r * p.closedBall s ⊆ p.closedBall (r + s) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact mem_closedBall_iff.mpr ((p.mul_le a b).trans (add_le_add ha hb))

/-- The countable family of integer-radius closed balls covers `G`. -/
theorem iUnion_closedBall_nat (p : GroupPseudoNorm G) : (⋃ n : ℕ, p.closedBall n) = Set.univ :=
  Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr (exists_nat_ge (p g))

/-! #### Induced Right-Invariant Pseudometric -/

/-- The right-invariant pseudometric `p.rightDist g h = p (g * h⁻¹)` induced by `p`. -/
def rightDist (p : GroupPseudoNorm G) (g h : G) : ℝ := p (g * h⁻¹)

lemma rightDist_def (p : GroupPseudoNorm G) (g h : G) : p.rightDist g h = p (g * h⁻¹) := rfl

/-- `p.rightDist` is always nonnegative. -/
theorem rightDist_nonneg (p : GroupPseudoNorm G) (g h : G) : 0 ≤ p.rightDist g h :=
  p.nonneg (g * h⁻¹)

@[simp, grind =]
theorem rightDist_self (p : GroupPseudoNorm G) (g : G) : p.rightDist g g = 0 := by
  simp [rightDist_def]

@[simp, grind =]
theorem rightDist_one_right (p : GroupPseudoNorm G) (g : G) : p.rightDist g 1 = p g := by
  simp [rightDist_def]

@[simp, grind =]
theorem rightDist_one_left (p : GroupPseudoNorm G) (g : G) : p.rightDist 1 g = p g := by
  simp [rightDist_def]

/-- Symmetry of `p.rightDist`. -/
theorem rightDist_symm (p : GroupPseudoNorm G) (g h : G) : p.rightDist g h = p.rightDist h g :=
  p.mul_inv_comm g h

/-- Triangle inequality for `p.rightDist`. -/
theorem rightDist_triangle (p : GroupPseudoNorm G) (a b c : G) :
    p.rightDist a c ≤ p.rightDist a b + p.rightDist b c := by
  have heq : a * c⁻¹ = (a * b⁻¹) * (b * c⁻¹) := by simp [mul_assoc]
  simpa only [rightDist_def, heq] using p.mul_le (a * b⁻¹) (b * c⁻¹)

/-- Right-translation invariance `p.rightDist (g * k) (h * k) = p.rightDist g h`. -/
@[simp, grind =]
theorem rightDist_mul_right (p : GroupPseudoNorm G) (g h k : G) :
    p.rightDist (g * k) (h * k) = p.rightDist g h := by
  simp [rightDist_def, mul_inv_rev, mul_assoc]

/-- `p.rightDist` satisfies `TopologicalGroup.IsRightInvariantDist`. -/
theorem isRightInvariantDist_rightDist (p : GroupPseudoNorm G) :
    IsRightInvariantDist p.rightDist := p.rightDist_mul_right

/-! #### Properness, Norms, Compatibility, Normality, and Kernel -/

/-- A group pseudo-norm `p` is **proper** if every closed ball `p.closedBall r` is compact. -/
def IsProper (p : GroupPseudoNorm G) : Prop := ∀ r : ℝ, IsCompact (p.closedBall r)

lemma isProper_def (p : GroupPseudoNorm G) : p.IsProper ↔ ∀ r : ℝ, IsCompact (p.closedBall r) :=
  Iff.rfl

@[simp, grind =]
theorem isProper_iff {p : GroupPseudoNorm G} : p.IsProper ↔ ∀ r : ℝ, IsCompact (p.closedBall r) :=
  Iff.rfl

/-- Properness of `p` is equivalent to compactness of `p.closedBall n` for all `n : ℕ`. -/
theorem isProper_iff_nat {p : GroupPseudoNorm G} :
    p.IsProper ↔ ∀ n : ℕ, IsCompact (p.closedBall n) := by
  refine ⟨fun hp n ↦ hp n, fun hn r ↦ ?_⟩
  obtain ⟨n, hrn⟩ := exists_nat_ge r
  exact (hn n).of_isClosed_subset (p.isClosed_closedBall r) (p.closedBall_mono hrn)

/-- Any group admitting a proper group pseudo-norm is σ-compact (`G = ⋃ n : ℕ, p.closedBall n`). -/
theorem IsProper.sigmaCompactSpace {p : GroupPseudoNorm G} (hp : p.IsProper) :
    SigmaCompactSpace G :=
  ⟨⟨fun n : ℕ ↦ p.closedBall n, fun n ↦ hp n, p.iUnion_closedBall_nat⟩⟩

/-- A group pseudo-norm `p` is a **norm** if `p g = 0` implies `g = 1`. -/
def IsNorm (p : GroupPseudoNorm G) : Prop := ∀ g : G, p g = 0 → g = 1

lemma isNorm_def (p : GroupPseudoNorm G) : p.IsNorm ↔ ∀ g : G, p g = 0 → g = 1 := Iff.rfl

@[simp, grind =]
theorem isNorm_iff {p : GroupPseudoNorm G} : p.IsNorm ↔ ∀ g : G, p g = 0 → g = 1 := Iff.rfl

theorem IsNorm.map_eq_zero_iff {p : GroupPseudoNorm G} (hp : p.IsNorm) {g : G} :
    p g = 0 ↔ g = 1 := ⟨hp g, fun h ↦ h ▸ p.map_one⟩

theorem IsNorm.pos_iff {p : GroupPseudoNorm G} (hp : p.IsNorm) {g : G} :
    0 < p g ↔ g ≠ 1 :=
  ⟨fun h h1 ↦ (h1 ▸ p.map_one ▸ h).false,
   fun hne ↦ lt_of_le_of_ne (p.nonneg g) (Ne.symm (mt hp.map_eq_zero_iff.mp hne))⟩

theorem IsNorm.rightDist_eq_zero_iff {p : GroupPseudoNorm G} (hp : p.IsNorm) {g h : G} :
    p.rightDist g h = 0 ↔ g = h := by
  rw [rightDist_def, hp.map_eq_zero_iff, mul_inv_eq_one]

/-- A group pseudo-norm `p` is **compatible** if it is a norm and its open balls around `1` form a
neighborhood basis of `𝓝 1`. -/
def IsCompatible (p : GroupPseudoNorm G) : Prop :=
  p.IsNorm ∧ ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, p.openBall r ⊆ U

lemma isCompatible_def (p : GroupPseudoNorm G) :
    p.IsCompatible ↔ p.IsNorm ∧ ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, p.openBall r ⊆ U := Iff.rfl

@[simp, grind =]
theorem isCompatible_iff {p : GroupPseudoNorm G} :
    p.IsCompatible ↔ p.IsNorm ∧ ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, p.openBall r ⊆ U := Iff.rfl

/-- Every compatible group pseudo-norm is a group norm. -/
theorem IsCompatible.isNorm {p : GroupPseudoNorm G} (hp : p.IsCompatible) : p.IsNorm := hp.1

/-- Every neighborhood `U ∈ 𝓝 1` contains `p.openBall r` for some `r > 0` when `p` is compatible. -/
theorem IsCompatible.exists_openBall_subset {p : GroupPseudoNorm G} (hp : p.IsCompatible)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) : ∃ r > 0, p.openBall r ⊆ U := hp.2 U hU

/-- If `p` is compatible, then `{p.openBall r | r > 0}` is a filter basis of `𝓝 1`. -/
theorem IsCompatible.hasBasis_nhds_one {p : GroupPseudoNorm G} (hp : p.IsCompatible) :
    (𝓝 (1 : G)).HasBasis (0 < ·) p.openBall :=
  hasBasis_iff.mpr fun _ ↦
    ⟨fun hU ↦ hp.exists_openBall_subset hU,
     fun ⟨_, hr, hrU⟩ ↦ mem_of_superset (p.openBall_mem_nhds_one hr) hrU⟩

/-- A group pseudo-norm `p` is **normal** if for every `g : G`, conjugation `x ↦ g * x * g⁻¹` is
uniformly continuous with respect to `p.rightDist`. -/
def IsNormal (p : GroupPseudoNorm G) : Prop :=
  ∀ g : G, ∀ ε > 0, ∃ δ > 0, ∀ a b : G,
    p.rightDist a b < δ → p.rightDist (g * a * g⁻¹) (g * b * g⁻¹) < ε

lemma isNormal_def (p : GroupPseudoNorm G) :
    p.IsNormal ↔ ∀ g : G, ∀ ε > 0, ∃ δ > 0, ∀ a b : G,
      p.rightDist a b < δ → p.rightDist (g * a * g⁻¹) (g * b * g⁻¹) < ε := Iff.rfl

@[simp, grind =]
theorem isNormal_iff {p : GroupPseudoNorm G} :
    p.IsNormal ↔ ∀ g : G, ∀ ε > 0, ∃ δ > 0, ∀ a b : G,
      p.rightDist a b < δ → p.rightDist (g * a * g⁻¹) (g * b * g⁻¹) < ε := Iff.rfl

/-- Simplified identity-conjugation characterization of `p.IsNormal`: `p` is normal if and only if
for every `g : G` and `ε > 0` there exists `δ > 0` such that `p h < δ → p (g * h * g⁻¹) < ε`. -/
theorem isNormal_iff_conj {p : GroupPseudoNorm G} :
    p.IsNormal ↔ ∀ g : G, ∀ ε > 0, ∃ δ > 0, ∀ h : G, p h < δ → p (g * h * g⁻¹) < ε := by
  have hconj_dist (g a b : G) :
      p.rightDist (g * a * g⁻¹) (g * b * g⁻¹) = p (g * (a * b⁻¹) * g⁻¹) := by
    rw [rightDist_def]; congr 1; group
  refine ⟨fun hp g ε hε ↦ ?_, fun hconj g ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, H⟩ := hp g ε hε
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    have h1 := H h 1 (by simpa using hh)
    rwa [hconj_dist, inv_one, mul_one] at h1
  · obtain ⟨δ, hδ, H⟩ := hconj g ε hε
    exact ⟨δ, hδ, fun a b hab ↦ (hconj_dist g a b).symm ▸ H (a * b⁻¹) hab⟩

/-- The kernel `{g : G | p g = 0}` of a group pseudo-norm as a `ClosedSubgroup G`. -/
def ker (p : GroupPseudoNorm G) : ClosedSubgroup G where
  carrier := {g : G | p g = 0}
  mul_mem' {a b} ha hb :=
    le_antisymm ((p.mul_le a b).trans_eq (by rw [ha, hb, add_zero])) (p.nonneg (a * b))
  one_mem' := p.map_one
  inv_mem' {a} ha := (p.map_inv a).trans ha
  isClosed' := isClosed_singleton.preimage p.continuous

lemma ker_def (p : GroupPseudoNorm G) : (p.ker : Set G) = {g : G | p g = 0} := rfl

@[simp, grind =]
theorem mem_ker_iff {p : GroupPseudoNorm G} {g : G} : g ∈ p.ker ↔ p g = 0 := Iff.rfl

/-- `p.ker` is trivial if and only if `p` is a group norm. -/
theorem ker_eq_bot_iff {p : GroupPseudoNorm G} : (p.ker : Subgroup G) = ⊥ ↔ p.IsNorm := by
  rw [eq_bot_iff]
  exact ⟨fun h g hg ↦ Subgroup.mem_bot.mp (h hg), fun hp g hg ↦ Subgroup.mem_bot.mpr (hp g hg)⟩

/-- The kernel of a normal group pseudo-norm is a normal subgroup of `G`. -/
theorem IsNormal.normal_ker {p : GroupPseudoNorm G} (hp : p.IsNormal) :
    (p.ker : Subgroup G).Normal := by
  refine ⟨fun h hh g ↦ le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_) (p.nonneg _)⟩
  obtain ⟨δ, hδ, H⟩ := p.isNormal_iff_conj.mp hp g ε hε
  have hh0 : p h < δ := by rwa [mem_ker_iff.mp hh]
  simpa only [zero_add] using H h hh0

end Basic

section TopologicalGroupCompatibility

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every compatible group pseudo-norm on a topological group is normal. -/
theorem IsCompatible.isNormal {p : GroupPseudoNorm G} (hp : p.IsCompatible) : p.IsNormal := by
  rw [isNormal_iff_conj]
  intro g ε hε
  have hcont : Continuous (fun h : G ↦ g * h * g⁻¹) :=
    (continuous_const_mul g).mul continuous_const
  have hpre : (fun h : G ↦ g * h * g⁻¹) ⁻¹' p.openBall ε ∈ 𝓝 (1 : G) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using p.openBall_mem_nhds_one hε)
  obtain ⟨δ, hδ, hsub⟩ := hp.exists_openBall_subset hpre
  exact ⟨δ, hδ, fun h hh ↦ hsub hh⟩

/-- If `G` admits a compatible group pseudo-norm, then `G` is first-countable. -/
theorem IsCompatible.firstCountableTopology {p : GroupPseudoNorm G} (hp : p.IsCompatible) :
    FirstCountableTopology G := by
  have hbasis_nat : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ p.openBall (1 / ((n : ℝ) + 1))) := by
    refine hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨n, _, hnU⟩ ↦ ?_⟩
    · obtain ⟨r, hr, hrU⟩ := hp.exists_openBall_subset hU
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
      exact ⟨n, trivial, (p.openBall_mono (le_of_lt hn)).trans hrU⟩
    · exact mem_of_superset (p.openBall_mem_nhds_one (one_div_pos.mpr (Nat.cast_add_one_pos n))) hnU
  have hcg : (𝓝 (1 : G)).IsCountablyGenerated :=
    (HasCountableBasis.mk hbasis_nat Set.countable_univ).isCountablyGenerated
  refine ⟨fun x ↦ ?_⟩
  rw [← map_mul_left_nhds_one x]
  exact Filter.map.isCountablyGenerated _ _

/-- If `G` admits a compatible group pseudo-norm, then `G` is Hausdorff (`T2Space`). -/
theorem IsCompatible.t2Space {p : GroupPseudoNorm G} (hp : p.IsCompatible) : T2Space G := by
  have hclosed : IsClosed ({(1 : G)} : Set G) := by
    have heq : ({(1 : G)} : Set G) = (p.ker : Set G) := by ext g; simp [hp.isNorm.map_eq_zero_iff]
    exact heq ▸ p.ker.isClosed'
  have : T1Space G := IsTopologicalGroup.t1Space G hclosed
  exact inferInstance

/-- If `G` admits a group pseudo-norm that is both compatible and proper, then `G` is locally
compact. -/
theorem IsCompatible.locallyCompactSpace {p : GroupPseudoNorm G} (hp : p.IsCompatible)
    (hprop : p.IsProper) : LocallyCompactSpace G := by
  refine ⟨fun x U hU ↦ ?_⟩
  have hpre : (x * ·) ⁻¹' U ∈ 𝓝 (1 : G) :=
    (continuous_const_mul x).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hrU⟩ := hp.exists_openBall_subset hpre
  have hmem1 : p.closedBall (r / 2) ∈ 𝓝 (1 : G) :=
    mem_of_superset (p.openBall_mem_nhds_one (half_pos hr)) (p.openBall_subset_closedBall (r / 2))
  have hnhds : (x * ·) '' p.closedBall (r / 2) ∈ 𝓝 x := by
    simpa using (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds hmem1
  refine ⟨(x * ·) '' p.closedBall (r / 2), hnhds, ?_,
    (hprop (r / 2)).image (continuous_const_mul x)⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hrU (p.closedBall_subset_openBall (half_lt_self hr) hg)

end TopologicalGroupCompatibility

section Pullback

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Pullback of a continuous group pseudo-norm `p : GroupPseudoNorm H` along a continuous group
homomorphism `φ : G →* H`. -/
def comap (p : GroupPseudoNorm H) (φ : G →* H) (hφ : Continuous φ) : GroupPseudoNorm G where
  toFun := p ∘ φ
  continuous' := p.continuous.comp hφ
  map_one' := by simp
  map_inv' g := by simp
  mul_le' g h := by simpa using p.mul_le (φ g) (φ h)

lemma comap_def (p : GroupPseudoNorm H) (φ : G →* H) (hφ : Continuous φ) :
    ⇑(p.comap φ hφ) = p ∘ φ := rfl

@[simp, grind =]
theorem comap_apply (p : GroupPseudoNorm H) (φ : G →* H) (hφ : Continuous φ) (g : G) :
    p.comap φ hφ g = p (φ g) := rfl

@[simp, grind =]
theorem openBall_comap (p : GroupPseudoNorm H) (φ : G →* H) (hφ : Continuous φ) (r : ℝ) :
    (p.comap φ hφ).openBall r = φ ⁻¹' p.openBall r := rfl

@[simp, grind =]
theorem closedBall_comap (p : GroupPseudoNorm H) (φ : G →* H) (hφ : Continuous φ) (r : ℝ) :
    (p.comap φ hφ).closedBall r = φ ⁻¹' p.closedBall r := rfl

/-- Pulling back a normal group pseudo-norm along a continuous group homomorphism preserves
normality. -/
theorem IsNormal.comap {p : GroupPseudoNorm H} (hp : p.IsNormal) (φ : G →* H)
    (hφ : Continuous φ) : (p.comap φ hφ).IsNormal := by
  rw [isNormal_iff_conj]
  intro g ε hε
  obtain ⟨δ, hδ, H⟩ := p.isNormal_iff_conj.mp hp (φ g) ε hε
  refine ⟨δ, hδ, fun h hh ↦ ?_⟩
  simp only [comap_apply, map_mul, _root_.map_inv]
  exact H (φ h) hh

end Pullback

end GroupPseudoNorm

end TopologicalGroup

/-! ### Properness of Compact-Subgroup Quotient Maps and Pullbacks -/

/-- If `K` is a compact subgroup of a group `G` with jointly continuous multiplication, then the
preimage under `QuotientGroup.mk : G → G ⧸ K` of any compact set `C ⊆ G ⧸ K` is compact in `G`. -/
theorem IsCompact.preimage_quotientGroup_mk {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {K : Subgroup G} [CompactSpace K] {C : Set (G ⧸ K)} (hC : IsCompact C) :
    IsCompact ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' C) := by
  let π : G → G ⧸ K := QuotientGroup.mk
  have hK_set : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr ‹CompactSpace K›
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hU_open hcov ↦ ?_
  have hpt : ∀ q : C, ∃ (F : Finset ι) (W : Set G),
      IsOpen W ∧ q.val ∈ π '' W ∧ W * (K : Set G) ⊆ ⋃ i ∈ F, U i := fun q ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.val
    have hcoset_sub : (g * ·) '' (K : Set G) ⊆ ⋃ i, U i := by
      rintro _ ⟨k, hk, rfl⟩
      refine hcov ?_
      change π (g * k) ∈ C
      have hk' : (g * k)⁻¹ * g ∈ K := by
        rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact K.inv_mem hk
      have heq : π (g * k) = q.val := (QuotientGroup.eq.mpr hk').trans hg
      exact heq ▸ q.property
    obtain ⟨F, hF⟩ :=
      (hK_set.image (continuous_const_mul g)).elim_finite_subcover U hU_open hcoset_sub
    let V : Set G := ⋃ i ∈ F, U i
    have hV_open : IsOpen V := isOpen_biUnion fun i _ ↦ hU_open i
    obtain ⟨W₁, _, hW₁_open, _, hgW₁, hKW₂, hmul⟩ :=
      generalized_tube_lemma isCompact_singleton hK_set (hV_open.preimage continuous_mul)
        (by rintro ⟨a, b⟩ ⟨rfl, hb⟩; exact hF ⟨b, hb, rfl⟩)
    refine ⟨F, W₁, hW₁_open, ⟨g, hgW₁ rfl, hg⟩, ?_⟩
    rintro _ ⟨w, hw, k, hk, rfl⟩
    exact hmul (Set.mk_mem_prod hw (hKW₂ hk))
  choose F W hW_open hqW hWK using hpt
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun q : C ↦ π '' W q)
    (fun q ↦ QuotientGroup.isOpenMap_coe (W q) (hW_open q))
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hqW ⟨y, hy⟩⟩)
  classical
  refine ⟨s.biUnion F, fun x hx ↦ ?_⟩
  obtain ⟨q, hqs, w, hwW, hwx⟩ := Set.mem_iUnion₂.mp (hs hx)
  have hx_mem : x ∈ W q * (K : Set G) := ⟨w, hwW, w⁻¹ * x, QuotientGroup.eq.mp hwx, by simp⟩
  obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hWK q hx_mem)
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨q, hqs, hiF⟩, hxi⟩

namespace TopologicalGroup.GroupPseudoNorm

/-- Pulling back a group pseudo-norm `p` on `G ⧸ K` along `QuotientGroup.mk' K` for a compact normal
subgroup `K` yields a proper group pseudo-norm on `G` if and only if `p` is proper on `G ⧸ K`. -/
theorem isProper_comap_quotientGroupMk' {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {K : Subgroup G} [K.Normal] [CompactSpace K] (p : GroupPseudoNorm (G ⧸ K)) :
    (p.comap (QuotientGroup.mk' K) QuotientGroup.continuous_mk).IsProper ↔ p.IsProper := by
  refine ⟨fun hprop r ↦ ?_, fun hp r ↦ (hp r).preimage_quotientGroup_mk⟩
  have himg : p.closedBall r =
      (QuotientGroup.mk : G → G ⧸ K) ''
        (p.comap (QuotientGroup.mk' K) QuotientGroup.continuous_mk).closedBall r := by
    ext q
    constructor
    · intro hq
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, hq, rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact hg
  exact himg ▸ (hprop r).image QuotientGroup.continuous_mk

/-- Forward direction of `isProper_comap_quotientGroupMk'`. -/
theorem IsProper.comap_quotientGroupMk' {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {K : Subgroup G} [K.Normal] [CompactSpace K] {p : GroupPseudoNorm (G ⧸ K)}
    (hp : p.IsProper) :
    (p.comap (QuotientGroup.mk' K) QuotientGroup.continuous_mk).IsProper :=
  (isProper_comap_quotientGroupMk' p).mpr hp

end TopologicalGroup.GroupPseudoNorm

/-! ### Open-Subgroup Indicator Group Pseudo-Norms -/

namespace OpenSubgroup

section IndicatorPseudoNorm

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The `{0, 1}`-valued continuous indicator group pseudo-norm associated to an open subgroup
`U : OpenSubgroup G`, assigning `0` on `U` and `1` on `Uᶜ`. -/
def indGroupPseudoNorm (U : OpenSubgroup G) : TopologicalGroup.GroupPseudoNorm G where
  toFun := ((U : Set G)ᶜ).indicator 1
  continuous' := continuous_def.mpr fun s hs ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ by
    by_cases hxU : x ∈ (U : Set G)
    · have h0 : (0 : ℝ) ∈ s := by
        simpa [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxU)] using hx
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      change ((U : Set G)ᶜ).indicator 1 y ∈ s
      rwa [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy)]
    · have h1 : (1 : ℝ) ∈ s := by
        simpa [Set.indicator_of_mem (Set.mem_compl hxU)] using hx
      filter_upwards [U.isClosed.isOpen_compl.mem_nhds hxU] with y hy
      change ((U : Set G)ᶜ).indicator 1 y ∈ s
      rwa [Set.indicator_of_mem hy, Pi.one_apply]
  map_one' := Set.indicator_of_notMem (Set.notMem_compl_iff.mpr U.one_mem) 1
  map_inv' g := by
    by_cases hg : g ∈ (U : Set G)
    · have hg' : g⁻¹ ∈ (U : Set G) := U.inv_mem hg
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg'),
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hg)]
    · have hg' : g⁻¹ ∉ (U : Set G) := fun h ↦ hg (inv_inv g ▸ U.inv_mem h)
      rw [Set.indicator_of_mem (Set.mem_compl hg'), Set.indicator_of_mem (Set.mem_compl hg)]
      rfl
  mul_le' g h := by
    have hnn (x : G) : 0 ≤ ((U : Set G)ᶜ).indicator (1 : G → ℝ) x :=
      Set.indicator_apply_nonneg fun _ ↦ zero_le_one
    by_cases hgh : g * h ∈ (U : Set G)
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hgh)]
      exact add_nonneg (hnn g) (hnn h)
    · rw [Set.indicator_of_mem (Set.mem_compl hgh), Pi.one_apply]
      by_cases hg : g ∈ (U : Set G)
      · have hh : h ∉ (U : Set G) := fun hh ↦ hgh (U.mul_mem hg hh)
        rw [Set.indicator_of_mem (Set.mem_compl hh), Pi.one_apply]
        linarith [hnn g]
      · rw [Set.indicator_of_mem (Set.mem_compl hg), Pi.one_apply]
        linarith [hnn h]

lemma indGroupPseudoNorm_def (U : OpenSubgroup G) (g : G) :
    U.indGroupPseudoNorm g = ((U : Set G)ᶜ).indicator 1 g := rfl

@[simp]
theorem indGroupPseudoNorm_eq_zero_iff (U : OpenSubgroup G) {g : G} :
    U.indGroupPseudoNorm g = 0 ↔ g ∈ U := by
  rw [indGroupPseudoNorm_def, Set.indicator_apply_eq_zero]; simp

/-- The kernel of `U.indGroupPseudoNorm` has underlying subgroup equal to `U`. -/
@[simp]
theorem ker_indGroupPseudoNorm (U : OpenSubgroup G) :
    (U.indGroupPseudoNorm.ker : Subgroup G) = (U : Subgroup G) := by
  ext g; exact U.indGroupPseudoNorm_eq_zero_iff

/-- `U.indGroupPseudoNorm` is a normal group pseudo-norm iff `U` is a normal subgroup of `G`. -/
theorem isNormal_indGroupPseudoNorm_iff (U : OpenSubgroup G) :
    U.indGroupPseudoNorm.IsNormal ↔ (U : Subgroup G).Normal := by
  refine ⟨fun hN ↦ U.ker_indGroupPseudoNorm ▸ hN.normal_ker, fun hN ↦ ?_⟩
  rw [TopologicalGroup.GroupPseudoNorm.isNormal_iff_conj]
  refine fun g ε hε ↦ ⟨1 / 2, by norm_num, fun h hh ↦ ?_⟩
  have hhU : h ∈ U := by
    by_contra hnot
    linarith [show U.indGroupPseudoNorm h = 1 from Set.indicator_of_mem (Set.mem_compl hnot) 1]
  rwa [U.indGroupPseudoNorm_eq_zero_iff.mpr (hN.conj_mem h hhU g)]

end IndicatorPseudoNorm

end OpenSubgroup

namespace TopologicalGroup

/-! ### Open σ-Compact Subgroups of Locally Compact Groups -/

/-- Every weakly locally compact (in particular, locally compact) topological group `G` admits an
open subgroup `L : OpenSubgroup G` that is σ-compact in the subspace topology. -/
@[to_additive TopologicalAddGroup.exists_openAddSubgroup_sigmaCompact
  /-- Every weakly locally compact (in particular, locally compact) topological additive group `G`
  admits an open additive subgroup `L : OpenAddSubgroup G` that is σ-compact in the subspace
  topology. -/]
theorem exists_openSubgroup_sigmaCompact (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] :
    ∃ L : OpenSubgroup G, SigmaCompactSpace L := by
  obtain ⟨L, -, hL⟩ := (isSigmaCompact_empty (X := G)).exists_openSubgroup
  exact ⟨L, isSigmaCompact_iff_sigmaCompactSpace.mp hL⟩

/-! ### Struble's Proper Metrization Theorem (1974) -/

section StrubleConstruction

private structure ExhaustionStage (G : Type*) [Group G] [TopologicalSpace G] where
  sets : ℕ → Set G
  isCompact_closure : ∀ k, IsCompact (closure (sets k))
  one_mem : ∀ k, (1 : G) ∈ sets k
  symm : ∀ k, (sets k)⁻¹ = sets k

private def exhaustionNext {G : Type*} [Group G] [TopologicalSpace G] [SigmaCompactSpace G]
    (m : ℕ) (f : ℕ → Set G) : Set G :=
  let U_prev : Set G := ⋃ k ∈ Finset.range (m + 1), closure (f k)
  let U_prod : Set G := ⋃ i ∈ Finset.Icc 1 m, closure (f i) * closure (f (m + 1 - i))
  let C : Set G := U_prev ∪ compactCovering G m ∪ U_prod
  C ∪ C⁻¹

private lemma isCompact_exhaustionNext {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] (m : ℕ)
    (st : ExhaustionStage G) : IsCompact (exhaustionNext m st.sets) := by
  have h1 : IsCompact (⋃ k ∈ Finset.range (m + 1), closure (st.sets k)) :=
    (Finset.range (m + 1)).isCompact_biUnion fun k _ ↦ st.isCompact_closure k
  have h2 : IsCompact (⋃ i ∈ Finset.Icc 1 m,
      closure (st.sets i) * closure (st.sets (m + 1 - i))) :=
    (Finset.Icc 1 m).isCompact_biUnion fun i _ ↦
      (st.isCompact_closure i).mul (st.isCompact_closure (m + 1 - i))
  have hC := (h1.union (isCompact_compactCovering G m)).union h2
  exact hC.union hC.inv

private lemma symm_exhaustionNext {G : Type*} [Group G] [TopologicalSpace G]
    [SigmaCompactSpace G] (m : ℕ) (f : ℕ → Set G) :
    (exhaustionNext m f)⁻¹ = exhaustionNext m f := by
  dsimp only [exhaustionNext]; rw [Set.union_inv, inv_inv, Set.union_comm]

private def exhaustionStep {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] (m : ℕ)
    (st : ExhaustionStage G) : Set G :=
  let M := (exists_compact_superset (isCompact_exhaustionNext m st)).choose
  interior M ∩ (interior M)⁻¹

private lemma exhaustionStep_props {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] (m : ℕ)
    (st : ExhaustionStage G) :
    IsOpen (exhaustionStep m st) ∧ IsCompact (closure (exhaustionStep m st)) ∧
      exhaustionNext m st.sets ⊆ exhaustionStep m st ∧ (1 : G) ∈ exhaustionStep m st ∧
      (exhaustionStep m st)⁻¹ = exhaustionStep m st := by
  have hM := (exists_compact_superset (isCompact_exhaustionNext m st)).choose_spec
  have hsub : exhaustionNext m st.sets ⊆ exhaustionStep m st := fun x hx ↦
    ⟨hM.2 hx, Set.mem_inv.mpr (hM.2 ((symm_exhaustionNext m st.sets) ▸ Set.inv_mem_inv.mpr hx))⟩
  have h1 : (1 : G) ∈ exhaustionNext m st.sets := Or.inl <| Or.inl <| Or.inl <|
    Set.mem_biUnion (Finset.mem_range.mpr (Nat.zero_lt_succ m)) (subset_closure (st.one_mem 0))
  refine ⟨isOpen_interior.inter isOpen_interior.inv,
    hM.1.of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans interior_subset) hM.1.isClosed),
    hsub, hsub h1, ?_⟩
  ext x; simp [exhaustionStep, and_comm]

private def exhaustionSeq (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] : ℕ → ExhaustionStage G
  | 0 => ⟨fun _ ↦ {1}, fun _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ by simp⟩
  | m + 1 =>
      let prev := exhaustionSeq G m
      let hp := exhaustionStep_props m prev
      { sets := Function.update prev.sets (m + 1) (exhaustionStep m prev)
        isCompact_closure := fun k ↦ by
          classical
          rcases eq_or_ne k (m + 1) with rfl | hne
          · simpa using hp.2.1
          · simpa [Function.update_of_ne hne] using prev.isCompact_closure k
        one_mem := fun k ↦ by
          classical
          rcases eq_or_ne k (m + 1) with rfl | hne
          · simpa using hp.2.2.2.1
          · simpa [Function.update_of_ne hne] using prev.one_mem k
        symm := fun k ↦ by
          classical
          rcases eq_or_ne k (m + 1) with rfl | hne
          · simpa using hp.2.2.2.2
          · simpa [Function.update_of_ne hne] using prev.symm k }

/-- Every σ-compact locally compact Hausdorff topological group `G` admits a multiplicatively graded
sequence `V : ℕ → Set G` covering `G` with `V 0 = {1}`, `IsOpen (V 1)`, `(V n)⁻¹ = V n`,
`IsCompact (closure (V n))`, `Monotone V`, and `V i * V j ⊆ V (i + j)`. -/
theorem exists_struble_graded_exhaustion (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] :
    ∃ V : ℕ → Set G,
      V 0 = {1} ∧ IsOpen (V 1) ∧ Monotone V ∧ (∀ n, (1 : G) ∈ V n) ∧ (∀ n, (V n)⁻¹ = V n) ∧
        (∀ n, IsCompact (closure (V n))) ∧ (∀ i j, V i * V j ⊆ V (i + j)) ∧
        (∀ g : G, ∃ n ≥ 2, g ∈ V n) := by
  classical
  let seq := exhaustionSeq G
  let V : ℕ → Set G := fun n ↦ (seq n).sets n
  have hstable : ∀ (n k : ℕ), k ≤ n → (seq n).sets k = V k := by
    intro n; induction n with
    | zero => intro k hk; rw [Nat.le_zero.mp hk]
    | succ m ih =>
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rfl
        · change Function.update (seq m).sets (m + 1) _ k = V k
          rw [Function.update_of_ne (ne_of_lt hlt), ih k (Nat.lt_succ_iff.mp hlt)]
  have hV_succ (m : ℕ) : V (m + 1) = exhaustionStep m (seq m) := by
    change Function.update (seq m).sets (m + 1) (exhaustionStep m (seq m)) (m + 1) = _
    exact Function.update_self (m + 1) _ _
  have hnext_sub (m : ℕ) : exhaustionNext m (seq m).sets ⊆ V (m + 1) :=
    hV_succ m ▸ (exhaustionStep_props m (seq m)).2.2.1
  have hV0 : V 0 = {1} := rfl
  have hV_mono : Monotone V := monotone_nat_of_le_succ fun m x hx ↦ hnext_sub m <|
    Or.inl <| Or.inl <| Or.inl <|
      Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_self m)) (subset_closure hx)
  have hV_mul (i j : ℕ) : V i * V j ⊆ V (i + j) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi; · simp [hV0]
    rcases Nat.eq_zero_or_pos j with rfl | hj; · simp [hV0]
    let m := i + j - 1
    have hm : m + 1 = i + j := Nat.sub_add_cancel (by omega)
    rw [← hm]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    refine hnext_sub m (Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hi, by omega⟩) ?_)))
    rw [hstable m i (by omega), show m + 1 - i = j by omega, hstable m j (by omega)]
    exact Set.mul_mem_mul (subset_closure ha) (subset_closure hb)
  have hV_cov (g : G) : ∃ n ≥ 2, g ∈ V n := by
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (iUnion_compactCovering G ▸ Set.mem_univ g)
    exact ⟨m + 2, by omega,
      hV_mono (Nat.le_succ (m + 1)) (hnext_sub m (Or.inl (Or.inl (Or.inr hm))))⟩
  exact ⟨V, hV0, hV_succ 0 ▸ (exhaustionStep_props 0 (seq 0)).1, hV_mono,
    fun n ↦ (seq n).one_mem n, fun n ↦ (seq n).symm n, fun n ↦ (seq n).isCompact_closure n,
    hV_mul, hV_cov⟩

private lemma list_prod_inv_reverse {G : Type*} [Group G] :
    ∀ l : List G, (l.reverse.map (·⁻¹)).prod = l.prod⁻¹
  | [] => by simp
  | a :: t => by
      rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, list_prod_inv_reverse t, List.prod_cons, mul_inv_rev]

private lemma sum_map_nonneg {α : Type*} {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) (l : List α) :
    0 ≤ (l.map w).sum :=
  List.sum_nonneg fun _ hy ↦ let ⟨x, _, hx⟩ := List.mem_map.mp hy; hx ▸ hw x

private lemma exists_append_cons_of_le_sum {G : Type*} {w : G → ℝ} :
    ∀ (l : List G) {B : ℝ}, 0 < B → B ≤ (l.map w).sum →
      ∃ (l₁ : List G) (x : G) (l₂ : List G),
        l = l₁ ++ x :: l₂ ∧ (l₁.map w).sum < B ∧ B ≤ (l₁.map w).sum + w x
  | [], _, hB, hle => by simp only [List.map_nil, List.sum_nil] at hle; linarith
  | a :: t, B, hB, hle => by
      simp only [List.map_cons, List.sum_cons] at hle
      by_cases ha : B ≤ w a
      · exact ⟨[], a, t, rfl, by simpa using hB, by simpa using ha⟩
      · push Not at ha
        obtain ⟨l₁', x, l₂, rfl, hlt', hge'⟩ :=
          exists_append_cons_of_le_sum t (sub_pos.mpr ha) (by linarith)
        exact ⟨a :: l₁', x, l₂, rfl, by simp only [List.map_cons, List.sum_cons]; linarith,
          by simp only [List.map_cons, List.sum_cons]; linarith⟩

private lemma struble_chain_mem {G : Type*} [Group G] {V : ℕ → Set G} (hV_mono : Monotone V)
    (hV_mul : ∀ i j, V i * V j ⊆ V (i + j)) {w : G → ℝ} (hw_nonneg : ∀ g, 0 ≤ w g)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le_one : ε ≤ 1)
    (hε_sum_mem : ∀ l : List G, (l.map w).sum < ε → l.prod ∈ V 1)
    (hw_large : ∀ x : G, x ∉ V 1 → ∃ k ≥ 2, x ∈ V k ∧ w x = (k : ℝ)) :
    ∀ l : List G, l.prod ∈ V (⌊(2 / ε) * (l.map w).sum⌋₊ + 1) := by
  let C : ℝ := 2 / ε
  have hC_pos : 0 < C := div_pos zero_lt_two hε_pos
  have hC_ge_two : 2 ≤ C := (le_div_iff₀ hε_pos).mpr (by nlinarith)
  suffices hlen : ∀ n : ℕ, ∀ l : List G, l.length = n → l.prod ∈ V (⌊C * (l.map w).sum⌋₊ + 1) from
    fun l ↦ hlen l.length l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro l hlen
      by_cases hlt : (l.map w).sum < ε
      · exact hV_mono (Nat.le_add_left 1 _) (hε_sum_mem l hlt)
      · push Not at hlt
        obtain ⟨l₁, x, l₂, rfl, hl₁_lt, hl₁_ge⟩ := exists_append_cons_of_le_sum l hε_pos hlt
        have hl₁_v1 : l₁.prod ∈ V 1 := hε_sum_mem l₁ hl₁_lt
        have hl₂_mem : l₂.prod ∈ V (⌊C * (l₂.map w).sum⌋₊ + 1) :=
          ih l₂.length (by rw [← hlen, List.length_append, List.length_cons]; omega) l₂ rfl
        have hsum_eq : ((l₁ ++ x :: l₂).map w).sum = (l₁.map w).sum + w x + (l₂.map w).sum := by
          simp [List.map_append, List.sum_append, add_assoc]
        have hsum₂_nn : 0 ≤ (l₂.map w).sum := sum_map_nonneg hw_nonneg l₂
        rw [show (l₁ ++ x :: l₂).prod = (l₁.prod * x) * l₂.prod by simp [mul_assoc]]
        by_cases hx : x ∈ V 1
        · refine hV_mono ?_ (hV_mul 2 (⌊C * (l₂.map w).sum⌋₊ + 1)
            (Set.mul_mem_mul (hV_mul 1 1 (Set.mul_mem_mul hl₁_v1 hx)) hl₂_mem))
          have hCε : C * ε = 2 := div_mul_cancel₀ 2 (ne_of_gt hε_pos)
          have hineq : C * (l₂.map w).sum + ((2 : ℕ) : ℝ) ≤ C * ((l₁ ++ x :: l₂).map w).sum := by
            rw [hsum_eq]; push_cast
            have := mul_le_mul_of_nonneg_left (show ε + (l₂.map w).sum ≤
              (l₁.map w).sum + w x + (l₂.map w).sum by linarith) (le_of_lt hC_pos)
            linarith
          have hfl : ⌊C * (l₂.map w).sum⌋₊ + 2 ≤ ⌊C * ((l₁ ++ x :: l₂).map w).sum⌋₊ := by
            rw [← Nat.floor_add_natCast (mul_nonneg (le_of_lt hC_pos) hsum₂_nn) 2]
            exact Nat.floor_mono hineq
          omega
        · obtain ⟨k, hk_ge, hxk, hwx⟩ := hw_large x hx
          refine hV_mono ?_ (hV_mul (1 + k) (⌊C * (l₂.map w).sum⌋₊ + 1)
            (Set.mul_mem_mul (hV_mul 1 k (Set.mul_mem_mul hl₁_v1 hxk)) hl₂_mem))
          have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          have hsum₁_nn : 0 ≤ (l₁.map w).sum := sum_map_nonneg hw_nonneg l₁
          have hineq :
              C * (l₂.map w).sum + ((k + 1 : ℕ) : ℝ) ≤ C * ((l₁ ++ x :: l₂).map w).sum := by
            rw [hsum_eq, hwx]; push_cast; nlinarith
          have hfl : ⌊C * (l₂.map w).sum⌋₊ + (k + 1) ≤ ⌊C * ((l₁ ++ x :: l₂).map w).sum⌋₊ := by
            rw [← Nat.floor_add_natCast (mul_nonneg (le_of_lt hC_pos) hsum₂_nn) (k + 1)]
            exact Nat.floor_mono hineq
          omega

private def chainInfFun {G : Type*} [Group G] (w : G → ℝ) (g : G) : ℝ :=
  sInf {s : ℝ | ∃ l : List G, l.prod = g ∧ s = (l.map w).sum}

private lemma chainInfFun_props {G : Type*} [Group G] {w : G → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_one : w 1 = 0) (hw_inv : ∀ x, w x⁻¹ = w x) :
    (∀ g, chainInfFun w g ≤ w g) ∧ chainInfFun w 1 = 0 ∧
      (∀ g, chainInfFun w g⁻¹ = chainInfFun w g) ∧
      (∀ g h, chainInfFun w (g * h) ≤ chainInfFun w g + chainInfFun w h) ∧
      (∀ g, ∃ l : List G, l.prod = g ∧ (l.map w).sum < chainInfFun w g + 1) := by
  let cs : G → Set ℝ := fun g ↦ {s : ℝ | ∃ l : List G, l.prod = g ∧ s = (l.map w).sum}
  have hne (g : G) : (cs g).Nonempty := ⟨w g, [g], by simp, by simp⟩
  have hbdd (g : G) : BddBelow (cs g) :=
    ⟨0, by rintro _ ⟨l, -, rfl⟩; exact sum_map_nonneg hw_nonneg l⟩
  have hle_w (g : G) : chainInfFun w g ≤ w g := csInf_le (hbdd g) ⟨[g], by simp, by simp⟩
  have hnonneg (g : G) : 0 ≤ chainInfFun w g :=
    le_csInf (hne g) (by rintro _ ⟨l, -, rfl⟩; exact sum_map_nonneg hw_nonneg l)
  have hone : chainInfFun w 1 = 0 := le_antisymm ((hle_w 1).trans_eq hw_one) (hnonneg 1)
  have hinv_le (g : G) : chainInfFun w g⁻¹ ≤ chainInfFun w g := by
    refine le_csInf (hne g) ?_
    rintro _ ⟨l, rfl, rfl⟩
    refine csInf_le (hbdd l.prod⁻¹) ⟨l.reverse.map (·⁻¹), list_prod_inv_reverse l, ?_⟩
    rw [List.map_map, show w ∘ (·⁻¹) = w from funext hw_inv, List.map_reverse, List.sum_reverse]
  have hinv (g : G) : chainInfFun w g⁻¹ = chainInfFun w g :=
    le_antisymm (hinv_le g) (by simpa using hinv_le g⁻¹)
  have hmul (g h : G) : chainInfFun w (g * h) ≤ chainInfFun w g + chainInfFun w h := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨_, ⟨l₁, rfl, rfl⟩, hl₁⟩ :=
      (csInf_lt_iff (hbdd g) (hne g)).mp (lt_add_of_pos_right _ (half_pos hδ))
    obtain ⟨_, ⟨l₂, rfl, rfl⟩, hl₂⟩ :=
      (csInf_lt_iff (hbdd h) (hne h)).mp (lt_add_of_pos_right _ (half_pos hδ))
    change (l₁.map w).sum < chainInfFun w l₁.prod + δ / 2 at hl₁
    change (l₂.map w).sum < chainInfFun w l₂.prod + δ / 2 at hl₂
    have hle : chainInfFun w (l₁.prod * l₂.prod) ≤ ((l₁ ++ l₂).map w).sum :=
      csInf_le (hbdd _) ⟨l₁ ++ l₂, List.prod_append, rfl⟩
    rw [List.map_append, List.sum_append] at hle
    linarith
  have hex (g : G) : ∃ l : List G, l.prod = g ∧ (l.map w).sum < chainInfFun w g + 1 := by
    obtain ⟨_, ⟨l, rfl, rfl⟩, hl⟩ :=
      (csInf_lt_iff (hbdd g) (hne g)).mp (lt_add_one (chainInfFun w g))
    exact ⟨l, rfl, hl⟩
  exact ⟨hle_w, hone, hinv, hmul, hex⟩

/-- **Struble's proper metrization theorem (1974)**: every locally compact, Hausdorff, σ-compact,
first-countable topological group `G` admits a continuous group pseudo-norm `p` that is both
compatible and proper (and hence also a normal group norm). -/
theorem exists_compatible_proper_groupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] :
    ∃ p : GroupPseudoNorm G, p.IsCompatible ∧ p.IsProper := by
  classical
  obtain ⟨m, hm_top, hm_inv⟩ := exists_rightInvariant_metricSpace_toTopologicalSpace (G := G)
  let d₀ : G → G → ℝ := @dist G m.toDist
  let d₁ : G → G → ℝ := fun x y ↦ min (d₀ x y) 1
  have hd₀_nonneg (x y : G) : 0 ≤ d₀ x y := @dist_nonneg G m.toPseudoMetricSpace x y
  have hd₀_self (x : G) : d₀ x x = 0 := @dist_self G m.toPseudoMetricSpace x
  have hd₀_comm (x y : G) : d₀ x y = d₀ y x := @dist_comm G m.toPseudoMetricSpace x y
  have hd₀_tri (x y z : G) : d₀ x z ≤ d₀ x y + d₀ y z :=
    @dist_triangle G m.toPseudoMetricSpace x y z
  have hd₁_nonneg (x y : G) : 0 ≤ d₁ x y := le_min (hd₀_nonneg x y) zero_le_one
  have hd₁_le_one (x y : G) : d₁ x y ≤ 1 := min_le_right _ _
  have hd₁_self (x : G) : d₁ x x = 0 := by simp [d₁, hd₀_self x]
  have hd₁_tri (x y z : G) : d₁ x z ≤ d₁ x y + d₁ y z := by
    by_cases hxy : 1 ≤ d₀ x y
    · linarith [show d₁ x y = 1 from min_eq_right hxy, hd₁_le_one x z, hd₁_nonneg y z]
    · by_cases hyz : 1 ≤ d₀ y z
      · linarith [show d₁ y z = 1 from min_eq_right hyz, hd₁_le_one x z, hd₁_nonneg x y]
      · push Not at hxy hyz
        rw [show d₁ x y = d₀ x y from min_eq_left (le_of_lt hxy),
          show d₁ y z = d₀ y z from min_eq_left (le_of_lt hyz)]
        exact (min_le_left _ _).trans (hd₀_tri x y z)
  have hd₁_basis : ∀ U ∈ 𝓝 (1 : G), ∃ r > 0, r ≤ 1 ∧ ∀ g : G, d₁ g 1 < r → g ∈ U := fun U hU ↦ by
    obtain ⟨r₀, hr₀, hr₀U⟩ := (@Metric.mem_nhds_iff G m.toPseudoMetricSpace 1 U).mp (hm_top ▸ hU)
    refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, min_le_right _ _, fun g hg ↦ hr₀U ?_⟩
    change d₀ g 1 < r₀
    rcases min_lt_iff.mp hg with hlt | hlt
    · exact lt_of_lt_of_le hlt (min_le_left r₀ 1)
    · linarith [min_le_right r₀ 1]
  obtain ⟨V, _, hV1_open, hV_mono, h1V, hV_symm, hV_comp, hV_mul, hV_cov⟩ :=
    exists_struble_graded_exhaustion G
  obtain ⟨ε, hε_pos, hε_le_one, hε_sub⟩ := hd₁_basis (V 1) (hV1_open.mem_nhds (h1V 1))
  let w : G → ℝ := fun g ↦ if g ∈ V 1 then d₁ g 1 else (Nat.find (hV_cov g) : ℝ)
  have hw_nonneg (g : G) : 0 ≤ w g := by
    dsimp only [w]; split_ifs with hg; exacts [hd₁_nonneg g 1, Nat.cast_nonneg _]
  have hw_one : w 1 = 0 := by simp [w, h1V 1, hd₁_self 1]
  have hw_inv (g : G) : w g⁻¹ = w g := by
    have hmem (n : ℕ) : g⁻¹ ∈ V n ↔ g ∈ V n := by nth_rw 1 [← hV_symm n]; rw [Set.mem_inv, inv_inv]
    have hd₀_sym : d₀ g⁻¹ 1 = d₀ g 1 := by
      have h1 : d₀ (g⁻¹ * g) (1 * g) = d₀ g⁻¹ 1 := hm_inv g⁻¹ 1 g
      rw [inv_mul_cancel, one_mul, hd₀_comm 1 g] at h1
      exact h1.symm
    have hd₁_sym : d₁ g⁻¹ 1 = d₁ g 1 := congrArg (min · 1) hd₀_sym
    dsimp only [w]
    by_cases hg : g ∈ V 1
    · simp [hg, (hmem 1).mpr hg, hd₁_sym]
    · simp only [hg, mt (hmem 1).mp hg, ↓reduceIte, Nat.cast_inj]
      exact Nat.find_congr' fun {_} ↦ and_congr_right fun _ ↦ hmem _
  have hd₁_prod_le_sum : ∀ l : List G, d₁ l.prod 1 ≤ (l.map w).sum := by
    have hd₁_le_w (g : G) : d₁ g 1 ≤ w g := by
      dsimp only [w]; split_ifs with hg; · exact le_rfl
      have h2r : (2 : ℝ) ≤ (Nat.find (hV_cov g) : ℝ) := by
        exact_mod_cast (Nat.find_spec (hV_cov g)).1
      linarith [hd₁_le_one g 1]
    intro l; induction l with
    | nil => simp [hd₁_self 1]
    | cons a l ih =>
        simp only [List.prod_cons, List.map_cons, List.sum_cons]
        have hstep : d₁ (a * l.prod) l.prod = d₁ a 1 :=
          congrArg (min · 1) (by simpa only [one_mul] using hm_inv a 1 l.prod)
        exact (hd₁_tri _ l.prod 1).trans (hstep ▸ add_le_add (hd₁_le_w a) ih)
  obtain ⟨hp_le_w, hp_one, hp_inv, hp_mul, hp_ex⟩ := chainInfFun_props hw_nonneg hw_one hw_inv
  have hd₁_le_p (g : G) : d₁ g 1 ≤ chainInfFun w g :=
    le_csInf ⟨w g, [g], by simp, by simp⟩ (by rintro _ ⟨l, rfl, rfl⟩; exact hd₁_prod_le_sum l)
  have hp_cont : Continuous (chainInfFun w) := by
    refine continuous_iff_continuousAt.mpr fun y ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    have hball : {z : G | d₀ z 1 < min ε δ} ∈ 𝓝 (1 : G) :=
      hm_top ▸ @Metric.ball_mem_nhds G m.toPseudoMetricSpace 1 (min ε δ) (lt_min hε_pos hδ)
    have hpre : (fun x : G ↦ x * y⁻¹) ⁻¹' {z : G | d₀ z 1 < min ε δ} ∈ 𝓝 y := by
      refine (continuous_mul_const y⁻¹).continuousAt.preimage_mem_nhds ?_
      rwa [mul_inv_cancel]
    filter_upwards [hpre] with x hx
    change d₀ (x * y⁻¹) 1 < min ε δ at hx
    have hxd₁_ε : d₁ (x * y⁻¹) 1 < ε :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hx (min_le_left ε δ))
    have hxd₁_δ : d₁ (x * y⁻¹) 1 < δ :=
      lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hx (min_le_right ε δ))
    have hw_xy : w (x * y⁻¹) = d₁ (x * y⁻¹) 1 := by simp [w, hε_sub _ hxd₁_ε]
    have hxy : chainInfFun w (x * y⁻¹) < δ := (hp_le_w (x * y⁻¹)).trans_lt (hw_xy ▸ hxd₁_δ)
    have h1 : chainInfFun w x ≤ chainInfFun w (x * y⁻¹) + chainInfFun w y := by
      simpa [mul_assoc] using hp_mul (x * y⁻¹) y
    have h2 : chainInfFun w y ≤ chainInfFun w (x * y⁻¹) + chainInfFun w x := by
      have hsym : chainInfFun w (y * x⁻¹) = chainInfFun w (x * y⁻¹) := by
        simpa only [mul_inv_rev, inv_inv] using hp_inv (x * y⁻¹)
      simpa [mul_assoc, hsym] using hp_mul (y * x⁻¹) x
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  let p : GroupPseudoNorm G := ⟨chainInfFun w, hp_cont, hp_one, hp_inv, hp_mul⟩
  have hp_compat : p.IsCompatible := ⟨fun g hg ↦ by
      have hd0_zero : d₀ g 1 = 0 := by
        by_contra hne
        have hpos1 : 0 < d₁ g 1 :=
          lt_min (lt_of_le_of_ne (hd₀_nonneg g 1) (Ne.symm hne)) zero_lt_one
        linarith [hd₁_le_p g, show chainInfFun w g = 0 from hg]
      exact @eq_of_dist_eq_zero G m g 1 hd0_zero,
    fun U hU ↦ let ⟨r, hr_pos, _, hrU⟩ := hd₁_basis U hU
      ⟨r, hr_pos, fun g hg ↦ hrU g (lt_of_le_of_lt (hd₁_le_p g) hg)⟩⟩
  have hchain := struble_chain_mem hV_mono hV_mul hw_nonneg hε_pos hε_le_one
    (fun l hl ↦ hε_sub l.prod (lt_of_le_of_lt (hd₁_prod_le_sum l) hl))
    (fun x hx ↦ ⟨Nat.find (hV_cov x), (Nat.find_spec (hV_cov x)).1,
      (Nat.find_spec (hV_cov x)).2, by simp [w, hx]⟩)
  have hC_pos : 0 < 2 / ε := div_pos zero_lt_two hε_pos
  have hp_proper : p.IsProper := GroupPseudoNorm.isProper_iff_nat.mpr fun N ↦
    (hV_comp (⌊(2 / ε) * ((N : ℝ) + 1)⌋₊ + 1)).of_isClosed_subset (p.isClosed_closedBall N)
      fun g hg ↦ by
        obtain ⟨l, rfl, hl⟩ := hp_ex g
        have hlN : (l.map w).sum ≤ (N : ℝ) + 1 := by
          change chainInfFun w l.prod ≤ N at hg; linarith
        exact subset_closure (hV_mono
          (Nat.add_le_add_right (Nat.floor_mono (mul_le_mul_of_nonneg_left hlN hC_pos.le)) 1)
          (hchain l))
  exact ⟨p, hp_compat, hp_proper⟩

/-- Distinguished compatible and proper `GroupPseudoNorm G` provided by Struble's theorem. -/
def compatibleProperGroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] : GroupPseudoNorm G :=
  (exists_compatible_proper_groupPseudoNorm G).choose

/-- `compatibleProperGroupPseudoNorm G` is compatible with the topology of `G`. -/
theorem isCompatible_compatibleProperGroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] : (compatibleProperGroupPseudoNorm G).IsCompatible :=
  (exists_compatible_proper_groupPseudoNorm G).choose_spec.1

/-- `compatibleProperGroupPseudoNorm G` is proper on `G`. -/
theorem isProper_compatibleProperGroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] : (compatibleProperGroupPseudoNorm G).IsProper :=
  (exists_compatible_proper_groupPseudoNorm G).choose_spec.2

/-- `compatibleProperGroupPseudoNorm G` is a group norm on `G`. -/
theorem isNorm_compatibleProperGroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] : (compatibleProperGroupPseudoNorm G).IsNorm :=
  (isCompatible_compatibleProperGroupPseudoNorm G).isNorm

/-- `compatibleProperGroupPseudoNorm G` is normal on `G`. -/
theorem isNormal_compatibleProperGroupPseudoNorm (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    [FirstCountableTopology G] : (compatibleProperGroupPseudoNorm G).IsNormal :=
  (isCompatible_compatibleProperGroupPseudoNorm G).isNormal

/-- **Topological characterization of compatible proper group pseudo-norms**: a topological group
`G` admits a compatible and proper group pseudo-norm if and only if `G` is locally compact,
Hausdorff, σ-compact, and first-countable. -/
theorem exists_compatible_proper_groupPseudoNorm_iff (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    (∃ p : GroupPseudoNorm G, p.IsCompatible ∧ p.IsProper) ↔
      LocallyCompactSpace G ∧ T2Space G ∧ SigmaCompactSpace G ∧ FirstCountableTopology G :=
  ⟨fun ⟨_, hp_compat, hp_prop⟩ ↦
    ⟨hp_compat.locallyCompactSpace hp_prop, hp_compat.t2Space, hp_prop.sigmaCompactSpace,
     hp_compat.firstCountableTopology⟩,
   fun ⟨hlc, ht2, hsc, hfc⟩ ↦ @exists_compatible_proper_groupPseudoNorm G _ _ _ hlc ht2 hsc hfc⟩

end StrubleConstruction

/-! ### The Kakutani–Kodaira–Struble Theorem -/

section KakutaniKodairaStruble

/-- **Kakutani–Kodaira–Struble theorem**: for every σ-compact locally compact Hausdorff topological
group `G` and every identity neighborhood `V ∈ 𝓝 1`, there exist a proper, normal group
pseudo-norm `p` on `G` and a radius `r > 0` such that `p.openBall r ⊆ V`. -/
theorem exists_proper_normal_groupPseudoNorm_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    {V : Set G} (hV : V ∈ 𝓝 (1 : G)) :
    ∃ p : GroupPseudoNorm G, ∃ r > 0, p.IsProper ∧ p.IsNormal ∧ p.openBall r ⊆ V := by
  obtain ⟨W, hW_nhds, hW_mul⟩ := exists_nhds_one_split hV
  obtain ⟨K, hK_comp, hK_norm, hKW, _, hQ_sc, hQ_lc, hQ_t2⟩ :=
    exists_compact_normal_metrizable_quotient hW_nhds
  have : CompactSpace K := hK_comp
  have : K.Normal := hK_norm
  have : SecondCountableTopology (G ⧸ K) := hQ_sc
  have : LocallyCompactSpace (G ⧸ K) := hQ_lc
  have : T2Space (G ⧸ K) := hQ_t2
  obtain ⟨q, hq_compat, hq_prop⟩ := exists_compatible_proper_groupPseudoNorm (G ⧸ K)
  have hπW_nhds : (QuotientGroup.mk : G → G ⧸ K) '' W ∈ 𝓝 (1 : G ⧸ K) := by
    rw [← QuotientGroup.mk_one]
    exact QuotientGroup.isOpenMap_coe.image_mem_nhds hW_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := hq_compat.exists_openBall_subset hπW_nhds
  refine ⟨q.comap (QuotientGroup.mk' K) QuotientGroup.continuous_mk, r, hr_pos,
    hq_prop.comap_quotientGroupMk',
    hq_compat.isNormal.comap (QuotientGroup.mk' K) QuotientGroup.continuous_mk, fun g hg ↦ ?_⟩
  obtain ⟨w, hwW, hwg⟩ := hr_sub hg
  exact (show g = w * (w⁻¹ * g) by simp) ▸ hW_mul w hwW (w⁻¹ * g) (hKW (QuotientGroup.eq.mp hwg))

/-- Open-neighborhood formulation of the **Kakutani–Kodaira–Struble theorem**: if `V ⊆ G` is open
with `1 ∈ V` in a σ-compact locally compact Hausdorff topological group `G`, there exist a proper,
normal group pseudo-norm `p` on `G` and `r > 0` such that `p.openBall r ⊆ V`. -/
theorem exists_proper_normal_groupPseudoNorm_subset_of_isOpen {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SigmaCompactSpace G] {V : Set G} (hV : IsOpen V) (h1V : (1 : G) ∈ V) :
    ∃ p : GroupPseudoNorm G, ∃ r > 0, p.IsProper ∧ p.IsNormal ∧ p.openBall r ⊆ V :=
  exists_proper_normal_groupPseudoNorm_subset (hV.mem_nhds h1V)

end KakutaniKodairaStruble

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma not_isCompact_univ_multiplicative_real :
    ¬ IsCompact (Set.univ : Set (Multiplicative ℝ)) := fun hc ↦ by
  have hcomp_real : IsCompact (Set.univ : Set ℝ) := by
    simpa [Set.image_univ, Multiplicative.toAdd.surjective.range_eq] using hc.image continuous_toAdd
  obtain ⟨C, hC⟩ := hcomp_real.exists_bound_of_continuousOn continuousOn_id
  have hle := hC (|C| + 1) (Set.mem_univ _)
  rw [id_eq, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_abs_self C]

/-- Canonical Euclidean absolute-value `GroupPseudoNorm` on `Multiplicative ℝ`, given by
`x ↦ |Multiplicative.toAdd x|`. -/
def absMultiplicativeRealGroupPseudoNorm : GroupPseudoNorm (Multiplicative ℝ) where
  toFun x := |Multiplicative.toAdd x|
  continuous' := continuous_abs.comp continuous_toAdd
  map_one' := by simp
  map_inv' x := by simp [toAdd_inv]
  mul_le' x y := by
    simpa [toAdd_mul] using abs_add_le (Multiplicative.toAdd x) (Multiplicative.toAdd y)

lemma absMultiplicativeRealGroupPseudoNorm_def (x : Multiplicative ℝ) :
    absMultiplicativeRealGroupPseudoNorm x = |Multiplicative.toAdd x| := rfl

@[simp, grind =]
theorem absMultiplicativeRealGroupPseudoNorm_ofAdd (a : ℝ) :
    absMultiplicativeRealGroupPseudoNorm (Multiplicative.ofAdd a) = |a| := rfl

/-- `absMultiplicativeRealGroupPseudoNorm` is compatible with the topology of `Multiplicative ℝ`. -/
theorem isCompatible_absMultiplicativeRealGroupPseudoNorm :
    absMultiplicativeRealGroupPseudoNorm.IsCompatible := by
  refine ⟨fun x hx ↦ Multiplicative.toAdd.injective (abs_eq_zero.mp hx), fun U hU ↦ ?_⟩
  have hpre : Multiplicative.ofAdd ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    continuous_ofAdd.continuousAt.preimage_mem_nhds (by rw [ofAdd_zero]; exact hU)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  have hx' : Multiplicative.toAdd x ∈ Metric.ball (0 : ℝ) r := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero]
  simpa using hrU hx'

/-- `absMultiplicativeRealGroupPseudoNorm` is proper on `Multiplicative ℝ`. -/
theorem isProper_absMultiplicativeRealGroupPseudoNorm :
    absMultiplicativeRealGroupPseudoNorm.IsProper := fun r ↦ by
  have heq : absMultiplicativeRealGroupPseudoNorm.closedBall r =
      Multiplicative.ofAdd '' Set.Icc (-r) r := by
    ext x
    simp only [GroupPseudoNorm.mem_closedBall_iff, absMultiplicativeRealGroupPseudoNorm_def,
      abs_le, Set.mem_image, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨Multiplicative.toAdd x, hx, ofAdd_toAdd x⟩,
      by rintro ⟨a, ha, rfl⟩; simpa using ha⟩
  exact heq ▸ isCompact_Icc.image continuous_ofAdd

/-- `absMultiplicativeRealGroupPseudoNorm` is normal on `Multiplicative ℝ`. -/
theorem isNormal_absMultiplicativeRealGroupPseudoNorm :
    absMultiplicativeRealGroupPseudoNorm.IsNormal :=
  isCompatible_absMultiplicativeRealGroupPseudoNorm.isNormal

/-- Bounded compatible `GroupPseudoNorm` on `Multiplicative ℝ`, given by
`x ↦ min |Multiplicative.toAdd x| 1`. -/
def bddMultiplicativeRealGroupPseudoNorm : GroupPseudoNorm (Multiplicative ℝ) where
  toFun x := min |Multiplicative.toAdd x| 1
  continuous' := (continuous_abs.comp continuous_toAdd).min continuous_const
  map_one' := by simp
  map_inv' x := by simp [toAdd_inv]
  mul_le' x y := by
    change min |Multiplicative.toAdd x + Multiplicative.toAdd y| 1 ≤
      min |Multiplicative.toAdd x| 1 + min |Multiplicative.toAdd y| 1
    by_cases hx : 1 ≤ |Multiplicative.toAdd x|
    · linarith [min_eq_right hx, le_min (abs_nonneg (Multiplicative.toAdd y)) zero_le_one,
        min_le_right |Multiplicative.toAdd x + Multiplicative.toAdd y| 1]
    · by_cases hy : 1 ≤ |Multiplicative.toAdd y|
      · linarith [min_eq_right hy, le_min (abs_nonneg (Multiplicative.toAdd x)) zero_le_one,
          min_le_right |Multiplicative.toAdd x + Multiplicative.toAdd y| 1]
      · push Not at hx hy
        rw [min_eq_left (le_of_lt hx), min_eq_left (le_of_lt hy)]
        exact (min_le_left _ _).trans (abs_add_le _ _)

lemma bddMultiplicativeRealGroupPseudoNorm_def (x : Multiplicative ℝ) :
    bddMultiplicativeRealGroupPseudoNorm x = min |Multiplicative.toAdd x| 1 := rfl

@[simp, grind =]
theorem bddMultiplicativeRealGroupPseudoNorm_ofAdd (a : ℝ) :
    bddMultiplicativeRealGroupPseudoNorm (Multiplicative.ofAdd a) = min |a| 1 := rfl

/-- `bddMultiplicativeRealGroupPseudoNorm` is compatible (and hence a normal norm) on
`Multiplicative ℝ`. -/
theorem isCompatible_bddMultiplicativeRealGroupPseudoNorm :
    bddMultiplicativeRealGroupPseudoNorm.IsCompatible := by
  refine ⟨fun x hx ↦ ?_, fun U hU ↦ ?_⟩
  · have h0 : |Multiplicative.toAdd x| = 0 := by
      by_contra hne
      exact (ne_of_gt (lt_min (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)) zero_lt_one)) hx
    exact Multiplicative.toAdd.injective (abs_eq_zero.mp h0)
  · obtain ⟨r₀, hr₀, hr₀U⟩ :=
      isCompatible_absMultiplicativeRealGroupPseudoNorm.exists_openBall_subset hU
    refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, fun x hx ↦ hr₀U ?_⟩
    change |Multiplicative.toAdd x| < r₀
    rcases min_lt_iff.mp (GroupPseudoNorm.mem_openBall_iff.mp hx) with hlt | hlt
    · exact lt_of_lt_of_le hlt (min_le_left r₀ 1)
    · linarith [min_le_right r₀ 1]

/-- `bddMultiplicativeRealGroupPseudoNorm` is normal on `Multiplicative ℝ`. -/
theorem isNormal_bddMultiplicativeRealGroupPseudoNorm :
    bddMultiplicativeRealGroupPseudoNorm.IsNormal :=
  isCompatible_bddMultiplicativeRealGroupPseudoNorm.isNormal

/-- `bddMultiplicativeRealGroupPseudoNorm` is **not** proper on `Multiplicative ℝ`. -/
theorem not_isProper_bddMultiplicativeRealGroupPseudoNorm :
    ¬ bddMultiplicativeRealGroupPseudoNorm.IsProper := fun hprop ↦ by
  have huniv : bddMultiplicativeRealGroupPseudoNorm.closedBall 1 = Set.univ := by
    ext x; simp [bddMultiplicativeRealGroupPseudoNorm_def]
  exact not_isCompact_univ_multiplicative_real (huniv ▸ hprop 1)

/-- On `Multiplicative ℝ`, the zero pseudo-norm is normal, yet fails to be a norm, compatible, or
proper. -/
theorem not_isNorm_zero_multiplicative_real :
    Nontrivial (Multiplicative ℝ) ∧
      (0 : GroupPseudoNorm (Multiplicative ℝ)).IsNormal ∧
      ¬ (0 : GroupPseudoNorm (Multiplicative ℝ)).IsNorm ∧
      ¬ (0 : GroupPseudoNorm (Multiplicative ℝ)).IsCompatible ∧
      ¬ (0 : GroupPseudoNorm (Multiplicative ℝ)).IsProper := by
  have hnorm : (0 : GroupPseudoNorm (Multiplicative ℝ)).IsNormal :=
    GroupPseudoNorm.isNormal_iff_conj.mpr fun _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩
  have hnot_norm : ¬ (0 : GroupPseudoNorm (Multiplicative ℝ)).IsNorm := fun h ↦
    one_ne_zero (Multiplicative.ofAdd.injective (h (Multiplicative.ofAdd 1) rfl))
  have hnot_prop : ¬ (0 : GroupPseudoNorm (Multiplicative ℝ)).IsProper := fun hp ↦ by
    have huniv : (0 : GroupPseudoNorm (Multiplicative ℝ)).closedBall 0 = Set.univ := by ext x; simp
    exact not_isCompact_univ_multiplicative_real (huniv ▸ hp 0)
  exact ⟨inferInstance, hnorm, hnot_norm, fun h ↦ hnot_norm h.isNorm, hnot_prop⟩

/-- On the nontrivial finite group `Multiplicative (ZMod 2)`, the zero pseudo-norm is both proper
and normal, yet is not a group norm. -/
theorem isProper_zero_multiplicative_zmod_two :
    Nontrivial (Multiplicative (ZMod 2)) ∧
      (0 : GroupPseudoNorm (Multiplicative (ZMod 2))).IsProper ∧
      (0 : GroupPseudoNorm (Multiplicative (ZMod 2))).IsNormal ∧
      ¬ (0 : GroupPseudoNorm (Multiplicative (ZMod 2))).IsNorm :=
  ⟨inferInstance, fun _ ↦ (Set.toFinite _).isCompact,
    GroupPseudoNorm.isNormal_iff_conj.mpr fun _ ε hε ↦
      ⟨1, zero_lt_one, fun _ _ ↦ by simpa using hε⟩,
    fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective
      (h (Multiplicative.ofAdd (1 : ZMod 2)) rfl))⟩

/-- The upper-triangular open subgroup `{g ∈ GL₂(𝔽₂) | g₁₀ = 0}` of
`Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)`. -/
def upperTriangularGL2ZMod2 : OpenSubgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change ((a : Matrix (Fin 2) (Fin 2) (ZMod 2)) * (b : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  one_mem' := rfl
  inv_mem' {a} ha := by
    let A : Matrix (Fin 2) (Fin 2) (ZMod 2) := a
    let B : Matrix (Fin 2) (Fin 2) (ZMod 2) := (a⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))
    have hmul : (A * B) 1 0 = 0 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦
        (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0) (mul_inv_cancel a)
    have hcol : (A * B) 1 1 = 1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦
        (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 1) (mul_inv_cancel a)
    rw [Matrix.mul_apply, Fin.sum_univ_two, show A 1 0 = 0 from ha, zero_mul, zero_add] at hmul hcol
    calc B 1 0 = B 1 1 * (A 1 1 * B 1 0) := by
          rw [← mul_assoc, mul_comm (B 1 1) (A 1 1), hcol, one_mul]
      _ = 0 := by rw [hmul, mul_zero]
  isOpen' := isOpen_discrete _

/-- Nontrivial negative witness for `IsNormal`: the indicator pseudo-norm of
`upperTriangularGL2ZMod2` on `Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)` is proper, yet is not
normal because `upperTriangularGL2ZMod2` is not a normal subgroup. -/
theorem not_isNormal_indGroupPseudoNorm_upperTriangularGL2ZMod2 :
    Nontrivial (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ∧
      upperTriangularGL2ZMod2.indGroupPseudoNorm.IsProper ∧
      ¬ upperTriangularGL2ZMod2.indGroupPseudoNorm.IsNormal := by
  let uMat : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 1 then 1 else 0
  let sMat : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    Matrix.of fun i j ↦ if i = j then 0 else 1
  have hu_sq : uMat * uMat = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [uMat]
    rfl
  have hs_sq : sMat * sMat = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [sMat]
  let u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨uMat, uMat, hu_sq, hu_sq⟩
  let sUnit : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) := ⟨sMat, sMat, hs_sq, hs_sq⟩
  have hu_ne_one : u ≠ 1 := fun h ↦ by
    have h01 : uMat 0 1 = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) 0 1 :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ↦ g.val 0 1) h
    simp [uMat] at h01
  refine ⟨⟨⟨u, 1, hu_ne_one⟩⟩, fun _ ↦ (Set.toFinite _).isCompact, fun hnorm ↦ ?_⟩
  have hsub_norm := upperTriangularGL2ZMod2.isNormal_indGroupPseudoNorm_iff.mp hnorm
  have hu_mem : u ∈ (upperTriangularGL2ZMod2 : Subgroup _) := rfl
  have hconj_mem : ((sUnit * u * sUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0 := hsub_norm.conj_mem u hu_mem sUnit
  have hs_inv : sUnit⁻¹ = sUnit := Units.ext rfl
  have hconj_val : ((sUnit * u * sUnit⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 1 := by
    rw [hs_inv]
    change ((sMat * uMat) * sMat) 1 0 = 1
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [sMat, uMat]
  exact one_ne_zero (hconj_val.symm.trans hconj_mem)

end Witnesses

end TopologicalGroup
