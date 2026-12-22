module

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Independence.InfinitePi

/-!
# Oriented Percolation on the Even Space-Time Lattice: Sites, Boxes, and Time-Layer Defects

Foundational definitions and basic structural properties for two-dimensional oriented site and
bond percolation on the rotated even space-time half-plane
$\widetilde{\mathbb{Z}}^2_+ = \{(x, n) \in \mathbb{Z} \times \mathbb{N} \mid x + n \text{ even}\}$:

1. **Even space-time lattice and symmetries**: `ProbabilityTheory.EvenLatticeSite`, the space-time
   origin `ProbabilityTheory.originEvenSite`, spatial reflection `ProbabilityTheory.reflectEvenSite`
   (`ProbabilityTheory.reflectEvenSiteEquiv`), parity-preserving space-time shifts
   `ProbabilityTheory.shiftEvenSite`, and unit oriented steps `ProbabilityTheory.EvenOrientedStep`.
2. **Oriented site paths, clusters, and critical probability**: inductive open site paths
   `ProbabilityTheory.HasOrientedSitePath` and box-restricted open site paths
   `ProbabilityTheory.HasOrientedSitePathIn` (following the standard convention that the starting
   site need not be open while every strictly subsequent visited site is open), forward clusters
   `ProbabilityTheory.orientedSiteCluster`, homogeneous survival probability
   `ProbabilityTheory.orientedSiteHomTheta`, and critical probability
   `ProbabilityTheory.orientedSiteCritProb`.
3. **Parallelogram boxes and crossing events**: half-open real-parametrized boxes
   `ProbabilityTheory.parallelogramBox`, extremal slice boundaries
   `ProbabilityTheory.bottomBoundary`, `ProbabilityTheory.topBoundary`,
   `ProbabilityTheory.leftBoundary`, `ProbabilityTheory.rightBoundary`, and crossing events
   `ProbabilityTheory.boxCrossEvent`, `ProbabilityTheory.vertCrossEvent`,
   `ProbabilityTheory.rightCrossEvent`, `ProbabilityTheory.leftCrossEvent`.
4. **Oriented bond percolation with geometric time-layer defects**: directed step targets
   `ProbabilityTheory.stepTarget`, infinite open bond rays
   `ProbabilityTheory.HasInfiniteOrientedBondRay`, geometric defect law
   `ProbabilityTheory.geometricDefectPMF` and i.i.d. environment measure
   `ProbabilityTheory.geometricDefectMeasure`, and quenched defect bond law
   `ProbabilityTheory.quenchedDefectBondMeasure`.

## Main declarations

- `ProbabilityTheory.EvenLatticeSite`, `ProbabilityTheory.originEvenSite`,
  `ProbabilityTheory.reflectEvenSite`, `ProbabilityTheory.reflectEvenSiteEquiv`,
  `ProbabilityTheory.shiftEvenSite`, `ProbabilityTheory.EvenOrientedStep`.
- `ProbabilityTheory.HasOrientedSitePath`, `ProbabilityTheory.HasOrientedSitePathIn`,
  `ProbabilityTheory.orientedSiteCluster`, `ProbabilityTheory.orientedSiteHomTheta`,
  `ProbabilityTheory.orientedSiteCritProb`.
- `ProbabilityTheory.parallelogramBox`, `ProbabilityTheory.bottomBoundary`,
  `ProbabilityTheory.topBoundary`, `ProbabilityTheory.leftBoundary`,
  `ProbabilityTheory.rightBoundary`, `ProbabilityTheory.boxCrossEvent`,
  `ProbabilityTheory.vertCrossEvent`, `ProbabilityTheory.rightCrossEvent`,
  `ProbabilityTheory.leftCrossEvent`.
- `ProbabilityTheory.stepTarget`, `ProbabilityTheory.HasInfiniteOrientedBondRay`,
  `ProbabilityTheory.geometricDefectPMF`, `ProbabilityTheory.geometricDefectMeasure`,
  `ProbabilityTheory.quenchedDefectBondMeasure`.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory
open scoped ENNReal

/-! ### Section 1: Even Space-Time Lattice and Lattice Symmetries -/

section EvenLattice

/-- Rotated two-dimensional even space-time lattice
$\widetilde{\mathbb{Z}}^2_+ = \{(x, n) \in \mathbb{Z} \times \mathbb{N} \mid x + n \text{ even}\}$.
-/
def EvenLatticeSite : Type :=
  {z : ℤ × ℕ // Even (z.1 + (z.2 : ℤ))}

/-- Decidable equality on `EvenLatticeSite`. -/
instance instDecidableEqEvenLatticeSite : DecidableEq EvenLatticeSite :=
  inferInstanceAs (DecidableEq {z : ℤ × ℕ // Even (z.1 + (z.2 : ℤ))})

/-- Countability of `EvenLatticeSite`. -/
instance instCountableEvenLatticeSite : Countable EvenLatticeSite :=
  inferInstanceAs (Countable {z : ℤ × ℕ // Even (z.1 + (z.2 : ℤ))})

/-- Coordinate extensionality for `EvenLatticeSite`. -/
@[ext]
theorem EvenLatticeSite.ext {z w : EvenLatticeSite} (h1 : z.val.1 = w.val.1) (h2 : z.val.2 =
    w.val.2) :
    z = w :=
  Subtype.ext (Prod.ext h1 h2)

/-- Parity certificate `Even (z.1.1 + z.1.2)` of an `EvenLatticeSite`. -/
theorem EvenLatticeSite.even_add (z : EvenLatticeSite) : Even (z.val.1 + (z.val.2 : ℤ)) :=
  z.property

/-- Space-time origin $(0, 0) \in \widetilde{\mathbb{Z}}^2_+$. -/
def originEvenSite : EvenLatticeSite :=
  ⟨(0, 0), Even.zero⟩

/-- Definitional expansion of `originEvenSite`. -/
theorem originEvenSite_def : originEvenSite = ⟨(0, 0), Even.zero⟩ := rfl

/-- Underlying pair of `originEvenSite`. -/
@[simp, grind =]
theorem originEvenSite_val : originEvenSite.val = (0, 0) := rfl

/-- Spatial coordinate of `originEvenSite`. -/
@[simp, grind =]
theorem originEvenSite_fst : originEvenSite.val.1 = 0 := rfl

/-- Time coordinate of `originEvenSite`. -/
@[simp, grind =]
theorem originEvenSite_snd : originEvenSite.val.2 = 0 := rfl

/-- Spatial reflection $(x, n) \mapsto (-x, n)$ on $\widetilde{\mathbb{Z}}^2_+$. -/
def reflectEvenSite (z : EvenLatticeSite) : EvenLatticeSite :=
  ⟨(-z.val.1, z.val.2), by
    obtain ⟨k, hk⟩ := z.property
    exact ⟨k - z.val.1, by omega⟩⟩

/-- Definitional underlying pair of `reflectEvenSite`. -/
@[simp, grind =]
theorem reflectEvenSite_val (z : EvenLatticeSite) :
    (reflectEvenSite z).val = (-z.val.1, z.val.2) := rfl

/-- Spatial coordinate of `reflectEvenSite z`. -/
@[simp, grind =]
theorem reflectEvenSite_fst (z : EvenLatticeSite) :
    (reflectEvenSite z).val.1 = -z.val.1 := rfl

/-- Time coordinate of `reflectEvenSite z`. -/
@[simp, grind =]
theorem reflectEvenSite_snd (z : EvenLatticeSite) :
    (reflectEvenSite z).val.2 = z.val.2 := rfl

/-- `reflectEvenSite` is an involution on `EvenLatticeSite`. -/
@[simp, grind =]
theorem reflectEvenSite_reflectEvenSite (z : EvenLatticeSite) :
    reflectEvenSite (reflectEvenSite z) = z := by
  ext <;> simp

/-- `Function.Involutive` form of `reflectEvenSite_reflectEvenSite`. -/
theorem reflectEvenSite_involutive : Function.Involutive reflectEvenSite :=
  reflectEvenSite_reflectEvenSite

/-- `reflectEvenSite` fixes `originEvenSite`. -/
@[simp, grind =]
theorem reflectEvenSite_origin : reflectEvenSite originEvenSite = originEvenSite := by
  ext <;> simp

/-- Spatial reflection as an involutive self-equivalence of `EvenLatticeSite`. -/
def reflectEvenSiteEquiv : EvenLatticeSite ≃ EvenLatticeSite where
  toFun := reflectEvenSite
  invFun := reflectEvenSite
  left_inv := reflectEvenSite_involutive
  right_inv := reflectEvenSite_involutive

/-- Evaluation of `reflectEvenSiteEquiv`. -/
@[simp, grind =]
theorem reflectEvenSiteEquiv_apply (z : EvenLatticeSite) :
    reflectEvenSiteEquiv z = reflectEvenSite z := rfl

/-- Symmetry of `reflectEvenSiteEquiv`. -/
@[simp, grind =]
theorem reflectEvenSiteEquiv_symm :
    reflectEvenSiteEquiv.symm = reflectEvenSiteEquiv := rfl

/-- Space-time translation $(x, n) \mapsto (x + b, n + m)$ on $\widetilde{\mathbb{Z}}^2_+$ for
any shift $(b, m) \in \mathbb{Z} \times \mathbb{N}$ of even sum. -/
def shiftEvenSite (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) (z : EvenLatticeSite) :
    EvenLatticeSite :=
  ⟨(z.val.1 + b, z.val.2 + m), by
    obtain ⟨k₁, hk₁⟩ := z.property
    obtain ⟨k₂, hk₂⟩ := hb
    exact ⟨k₁ + k₂, by push_cast; omega⟩⟩

/-- Underlying pair of `shiftEvenSite`. -/
@[simp, grind =]
theorem shiftEvenSite_val (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) (z : EvenLatticeSite) :
    (shiftEvenSite b m hb z).val = (z.val.1 + b, z.val.2 + m) := rfl

/-- Spatial coordinate of `shiftEvenSite`. -/
@[simp, grind =]
theorem shiftEvenSite_fst (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) (z : EvenLatticeSite) :
    (shiftEvenSite b m hb z).val.1 = z.val.1 + b := rfl

/-- Time coordinate of `shiftEvenSite`. -/
@[simp, grind =]
theorem shiftEvenSite_snd (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) (z : EvenLatticeSite) :
    (shiftEvenSite b m hb z).val.2 = z.val.2 + m := rfl

/-- Shifting `originEvenSite` by `(b, m)` produces `⟨(b, m), hb⟩`. -/
@[simp]
theorem shiftEvenSite_origin (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) :
    shiftEvenSite b m hb originEvenSite = ⟨(b, m), hb⟩ := by
  ext <;> simp

/-- Every space-time shift `shiftEvenSite b m hb` is injective. -/
theorem shiftEvenSite_injective (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ))) :
    Function.Injective (shiftEvenSite b m hb) := by
  intro z w h
  have h1 := congrArg (fun u : EvenLatticeSite ↦ u.val.1) h
  have h2 := congrArg (fun u : EvenLatticeSite ↦ u.val.2) h
  dsimp at h1 h2
  exact EvenLatticeSite.ext (by omega) (by omega)

/-- Single oriented step $(x, n) \to (x \pm 1, n + 1)$ on $\widetilde{\mathbb{Z}}^2_+$. -/
def EvenOrientedStep (z w : EvenLatticeSite) : Prop :=
  w.val.2 = z.val.2 + 1 ∧ (w.val.1 = z.val.1 + 1 ∨ w.val.1 = z.val.1 - 1)

/-- Definitional characterization of `EvenOrientedStep`. -/
@[simp, grind =]
theorem evenOrientedStep_iff {z w : EvenLatticeSite} :
    EvenOrientedStep z w ↔
      w.val.2 = z.val.2 + 1 ∧ (w.val.1 = z.val.1 + 1 ∨ w.val.1 = z.val.1 - 1) :=
  Iff.rfl

/-- Decidability of `EvenOrientedStep`. -/
instance instDecidableRelEvenOrientedStep : DecidableRel EvenOrientedStep :=
  fun z w ↦ inferInstanceAs
    (Decidable (w.val.2 = z.val.2 + 1 ∧ (w.val.1 = z.val.1 + 1 ∨ w.val.1 = z.val.1 - 1)))

/-- Every oriented step increases the time coordinate by $1$. -/
theorem EvenOrientedStep.snd_eq {z w : EvenLatticeSite} (h : EvenOrientedStep z w) :
    w.val.2 = z.val.2 + 1 :=
  h.1

/-- Spatial reflection preserves `EvenOrientedStep`. -/
theorem evenOrientedStep_reflectEvenSite_iff {z w : EvenLatticeSite} :
    EvenOrientedStep (reflectEvenSite z) (reflectEvenSite w) ↔ EvenOrientedStep z w := by
  simp only [evenOrientedStep_iff, reflectEvenSite_snd, reflectEvenSite_fst]
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Space-time shifts preserve `EvenOrientedStep`. -/
theorem evenOrientedStep_shiftEvenSite_iff (b : ℤ) (m : ℕ) (hb : Even (b + (m : ℤ)))
    {z w : EvenLatticeSite} :
    EvenOrientedStep (shiftEvenSite b m hb z) (shiftEvenSite b m hb w) ↔
      EvenOrientedStep z w := by
  simp only [evenOrientedStep_iff, shiftEvenSite_snd, shiftEvenSite_fst]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩

end EvenLattice

/-! ### Section 2: Oriented Site Paths, Clusters, and Critical Probability -/

section OrientedSitePaths

/-- Oriented site path on $\widetilde{\mathbb{Z}}^2_+$ in configuration $\eta$, where the initial
site $z$ is not required to be open and every strictly subsequent site along the path is open. -/
inductive HasOrientedSitePath (η : EvenLatticeSite → Bool) :
    EvenLatticeSite → EvenLatticeSite → Prop
  /-- Zero-step oriented site path at any site `z` (without requiring `η z = true`). -/
  | refl (z : EvenLatticeSite) : HasOrientedSitePath η z z
  /-- Single oriented step from `z` to an open site `u`, followed by an oriented site path from
  `u` to `w`. -/
  | step {z u w : EvenLatticeSite} (hs : EvenOrientedStep z u) (hu : η u = true)
      (hr : HasOrientedSitePath η u w) : HasOrientedSitePath η z w

/-- Unconditional transitivity of `HasOrientedSitePath`. -/
theorem HasOrientedSitePath.trans {η : EvenLatticeSite → Bool} {z u w : EvenLatticeSite} :
    HasOrientedSitePath η z u → HasOrientedSitePath η u w → HasOrientedSitePath η z w
  | .refl _, h₂ => h₂
  | .step hs hu hr, h₂ => .step hs hu (hr.trans h₂)

/-- Appending a single open oriented step at the end of an oriented site path. -/
theorem HasOrientedSitePath.snoc {η : EvenLatticeSite → Bool} {z u w : EvenLatticeSite}
    (h : HasOrientedSitePath η z u) (hs : EvenOrientedStep u w) (hw : η w = true) :
    HasOrientedSitePath η z w :=
  h.trans (.step hs hw (.refl w))

/-- Monotonicity of `HasOrientedSitePath` with respect to the configuration $\eta$. -/
theorem HasOrientedSitePath.mono {η η' : EvenLatticeSite → Bool} (hle : η ≤ η')
    {z w : EvenLatticeSite} :
    HasOrientedSitePath η z w → HasOrientedSitePath η' z w
  | .refl z => .refl z
  | .step hs hu hr => .step hs (Bool.le_iff_imp.mp (hle _) hu) (hr.mono hle)

/-- Every oriented site path is nondecreasing in the time coordinate. -/
theorem HasOrientedSitePath.snd_le {η : EvenLatticeSite → Bool} {z w : EvenLatticeSite}
    (h : HasOrientedSitePath η z w) : z.val.2 ≤ w.val.2 := by
  induction h with
  | refl _ => exact le_rfl
  | step hs _ _ ih => have := hs.snd_eq; omega

/-- Forward-cone Lipschitz bound $|w_1 - z_1| \le w_2 - z_2$ along any oriented site path. -/
theorem HasOrientedSitePath.abs_sub_fst_le {η : EvenLatticeSite → Bool} {z w : EvenLatticeSite}
    (h : HasOrientedSitePath η z w) : |w.val.1 - z.val.1| ≤ (w.val.2 : ℤ) - (z.val.2 : ℤ) := by
  induction h with
  | refl _ => simp
  | step hs _ _ ih =>
    rcases hs with ⟨h2, h1 | h1⟩ <;> rw [abs_le] at ih ⊢ <;> omega

/-- Every nontrivial oriented site path (`z ≠ w`) ends at an open site `η w = true`. -/
theorem HasOrientedSitePath.end_true_of_ne {η : EvenLatticeSite → Bool} {z w : EvenLatticeSite}
    (h : HasOrientedSitePath η z w) (hne : z ≠ w) : η w = true := by
  induction h with
  | refl _ => exact False.elim (hne rfl)
  | @step _ u w _ hu _ ih =>
    by_cases huw : u = w
    · exact huw ▸ hu
    · exact ih huw

/-- Oriented site path restricted to a subset $B \subseteq \widetilde{\mathbb{Z}}^2_+$, requiring
all visited sites (including endpoints) to lie in $B$ and all sites strictly after the starting
site to be open. -/
inductive HasOrientedSitePathIn (η : EvenLatticeSite → Bool) (B : Set EvenLatticeSite) :
    EvenLatticeSite → EvenLatticeSite → Prop
  /-- Zero-step path inside `B` at any `z ∈ B`. -/
  | refl {z : EvenLatticeSite} (hz : z ∈ B) : HasOrientedSitePathIn η B z z
  /-- Single oriented step from `z ∈ B` to an open site `u`, followed by a path in `B` from `u`
  to `w`. -/
  | step {z u w : EvenLatticeSite} (hz : z ∈ B) (hs : EvenOrientedStep z u) (hu : η u = true)
      (hr : HasOrientedSitePathIn η B u w) : HasOrientedSitePathIn η B z w

/-- The starting site of `HasOrientedSitePathIn η B z w` belongs to `B`. -/
theorem HasOrientedSitePathIn.start_mem {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite}
    {z w : EvenLatticeSite} (h : HasOrientedSitePathIn η B z w) : z ∈ B := by
  cases h <;> assumption

/-- The ending site of `HasOrientedSitePathIn η B z w` belongs to `B`. -/
theorem HasOrientedSitePathIn.end_mem {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite}
    {z w : EvenLatticeSite} (h : HasOrientedSitePathIn η B z w) : w ∈ B := by
  induction h with
  | refl hz => exact hz
  | step _ _ _ _ ih => exact ih

/-- Forgetting the ambient set restriction turns `HasOrientedSitePathIn` into
`HasOrientedSitePath`. -/
theorem HasOrientedSitePathIn.toHasOrientedSitePath {η : EvenLatticeSite → Bool}
    {B : Set EvenLatticeSite} {z w : EvenLatticeSite} :
    HasOrientedSitePathIn η B z w → HasOrientedSitePath η z w
  | .refl _ => .refl _
  | .step _ hs hu hr => .step hs hu hr.toHasOrientedSitePath

/-- Unconditional transitivity of `HasOrientedSitePathIn`. -/
theorem HasOrientedSitePathIn.trans {η : EvenLatticeSite → Bool} {B : Set EvenLatticeSite}
    {z u w : EvenLatticeSite} :
    HasOrientedSitePathIn η B z u → HasOrientedSitePathIn η B u w →
      HasOrientedSitePathIn η B z w
  | .refl _, h₂ => h₂
  | .step hz hs hu hr, h₂ => .step hz hs hu (hr.trans h₂)

/-- Monotonicity of `HasOrientedSitePathIn` in the configuration $\eta$. -/
theorem HasOrientedSitePathIn.mono_config {η η' : EvenLatticeSite → Bool} (hle : η ≤ η')
    {B : Set EvenLatticeSite} {z w : EvenLatticeSite} :
    HasOrientedSitePathIn η B z w → HasOrientedSitePathIn η' B z w
  | .refl hz => .refl hz
  | .step hz hs hu hr => .step hz hs (Bool.le_iff_imp.mp (hle _) hu) (hr.mono_config hle)

/-- Monotonicity of `HasOrientedSitePathIn` in the ambient set $B$. -/
theorem HasOrientedSitePathIn.mono_set {η : EvenLatticeSite → Bool} {B B' : Set EvenLatticeSite}
    (hBB' : B ⊆ B') {z w : EvenLatticeSite} :
    HasOrientedSitePathIn η B z w → HasOrientedSitePathIn η B' z w
  | .refl hz => .refl (hBB' hz)
  | .step hz hs hu hr => .step (hBB' hz) hs hu (hr.mono_set hBB')

/-- Over `Set.univ`, `HasOrientedSitePathIn` coincides with `HasOrientedSitePath`. -/
@[simp]
theorem hasOrientedSitePathIn_univ_iff {η : EvenLatticeSite → Bool} {z w : EvenLatticeSite} :
    HasOrientedSitePathIn η Set.univ z w ↔ HasOrientedSitePath η z w := by
  refine ⟨HasOrientedSitePathIn.toHasOrientedSitePath, fun h ↦ ?_⟩
  induction h with
  | refl z => exact .refl (Set.mem_univ z)
  | step hs hu _ ih => exact .step (Set.mem_univ _) hs hu ih

/-- Forward oriented site cluster $\{w \in \widetilde{\mathbb{Z}}^2_+ \mid z \to_\eta w\}$ of a
site $z$. -/
def orientedSiteCluster (η : EvenLatticeSite → Bool) (z : EvenLatticeSite) :
    Set EvenLatticeSite :=
  {w | HasOrientedSitePath η z w}

/-- Definitional expansion of `orientedSiteCluster`. -/
theorem orientedSiteCluster_def (η : EvenLatticeSite → Bool) (z : EvenLatticeSite) :
    orientedSiteCluster η z = {w | HasOrientedSitePath η z w} := rfl

/-- Membership characterization for `orientedSiteCluster`. -/
@[simp, grind =]
theorem mem_orientedSiteCluster_iff {η : EvenLatticeSite → Bool} {z w : EvenLatticeSite} :
    w ∈ orientedSiteCluster η z ↔ HasOrientedSitePath η z w := Iff.rfl

/-- Every site belongs to its own `orientedSiteCluster` (even when closed). -/
theorem self_mem_orientedSiteCluster (η : EvenLatticeSite → Bool) (z : EvenLatticeSite) :
    z ∈ orientedSiteCluster η z :=
  .refl z

/-- Homogeneous oriented site survival probability
$\widetilde{\theta}_{\mathrm{site}}(p) = \mathbb{P}_p(|C(0, 0)| = \infty)$ on
$\widetilde{\mathbb{Z}}^2_+$. -/
noncomputable def orientedSiteHomTheta (p : unitInterval) : ℝ :=
  (bernoulliHomMeasure EvenLatticeSite p).real {η | (orientedSiteCluster η originEvenSite).Infinite}

/-- Definitional expansion of `orientedSiteHomTheta`. -/
theorem orientedSiteHomTheta_def (p : unitInterval) :
    orientedSiteHomTheta p =
      (bernoulliHomMeasure EvenLatticeSite p).real
        {η | (orientedSiteCluster η originEvenSite).Infinite} := rfl

/-- Critical probability $\widetilde{p}_c^{\mathrm{site}} = \sup\{p \in [0, 1] \mid
\widetilde{\theta}_{\mathrm{site}}(p) = 0\}$ for homogeneous oriented site percolation on
$\widetilde{\mathbb{Z}}^2_+$. -/
noncomputable def orientedSiteCritProb : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedSiteHomTheta p = 0})

/-- Definitional expansion of `orientedSiteCritProb`. -/
theorem orientedSiteCritProb_def :
    orientedSiteCritProb =
      sSup ((Subtype.val : unitInterval → ℝ) '' {p : unitInterval | orientedSiteHomTheta p = 0}) :=
  rfl

end OrientedSitePaths

/-! ### Section 3: Parallelogram Boxes and Oriented Crossing Events -/

section ParallelogramBoxes

/-- Discrete horizontal-base parallelogram box in $\widetilde{\mathbb{Z}}^2_+$ anchored at
$z \in \mathbb{R}^2$ with horizontal spanning width $u_1$ (the second coordinate $u_2$ is unused)
and inclined spanning vector $v \in \mathbb{R}^2$:
$R(z, u, v) = \{w \in \widetilde{\mathbb{Z}}^2_+ \mid \exists s, t \in [0, 1),\;
w_1 = z_1 + s u_1 + t v_1 \wedge w_2 = z_2 + t v_2\}$. -/
def parallelogramBox (z u v : ℝ × ℝ) : Set EvenLatticeSite :=
  {w : EvenLatticeSite | ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1,
    (w.val.1 : ℝ) = z.1 + s * u.1 + t * v.1 ∧ ((w.val.2 : ℕ) : ℝ) = z.2 + t * v.2}

/-- Definitional expansion of `parallelogramBox`. -/
theorem parallelogramBox_def (z u v : ℝ × ℝ) :
    parallelogramBox z u v =
      {w : EvenLatticeSite | ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1,
        (w.val.1 : ℝ) = z.1 + s * u.1 + t * v.1 ∧ ((w.val.2 : ℕ) : ℝ) = z.2 + t * v.2} := rfl

/-- Membership characterization for `parallelogramBox`. -/
theorem mem_parallelogramBox_iff {z u v : ℝ × ℝ} {w : EvenLatticeSite} :
    w ∈ parallelogramBox z u v ↔
      ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1,
        (w.val.1 : ℝ) = z.1 + s * u.1 + t * v.1 ∧ ((w.val.2 : ℕ) : ℝ) = z.2 + t * v.2 := Iff.rfl

/-- Bottom boundary $\partial_{\mathrm{bot}} R$: sites in $R$ of minimal time coordinate. -/
def bottomBoundary (R : Set EvenLatticeSite) : Set EvenLatticeSite :=
  {w ∈ R | ∀ w' ∈ R, w.val.2 ≤ w'.val.2}

/-- Definitional expansion of `bottomBoundary`. -/
theorem bottomBoundary_def (R : Set EvenLatticeSite) :
    bottomBoundary R = {w ∈ R | ∀ w' ∈ R, w.val.2 ≤ w'.val.2} := rfl

/-- Membership characterization for `bottomBoundary`. -/
theorem mem_bottomBoundary_iff {R : Set EvenLatticeSite} {w : EvenLatticeSite} :
    w ∈ bottomBoundary R ↔ w ∈ R ∧ ∀ w' ∈ R, w.val.2 ≤ w'.val.2 := Iff.rfl

/-- `bottomBoundary R` is a subset of `R`. -/
theorem bottomBoundary_subset (R : Set EvenLatticeSite) : bottomBoundary R ⊆ R :=
  fun _ h ↦ h.1

/-- Top boundary $\partial_{\mathrm{top}} R$: sites in $R$ of maximal time coordinate. -/
def topBoundary (R : Set EvenLatticeSite) : Set EvenLatticeSite :=
  {w ∈ R | ∀ w' ∈ R, w'.val.2 ≤ w.val.2}

/-- Definitional expansion of `topBoundary`. -/
theorem topBoundary_def (R : Set EvenLatticeSite) :
    topBoundary R = {w ∈ R | ∀ w' ∈ R, w'.val.2 ≤ w.val.2} := rfl

/-- Membership characterization for `topBoundary`. -/
theorem mem_topBoundary_iff {R : Set EvenLatticeSite} {w : EvenLatticeSite} :
    w ∈ topBoundary R ↔ w ∈ R ∧ ∀ w' ∈ R, w'.val.2 ≤ w.val.2 := Iff.rfl

/-- `topBoundary R` is a subset of `R`. -/
theorem topBoundary_subset (R : Set EvenLatticeSite) : topBoundary R ⊆ R :=
  fun _ h ↦ h.1

/-- Left boundary $\partial_{\mathrm{left}} R$: sites in $R$ of minimal spatial coordinate within
their time layer. -/
def leftBoundary (R : Set EvenLatticeSite) : Set EvenLatticeSite :=
  {w ∈ R | ∀ w' ∈ R, w'.val.2 = w.val.2 → w.val.1 ≤ w'.val.1}

/-- Definitional expansion of `leftBoundary`. -/
theorem leftBoundary_def (R : Set EvenLatticeSite) :
    leftBoundary R = {w ∈ R | ∀ w' ∈ R, w'.val.2 = w.val.2 → w.val.1 ≤ w'.val.1} := rfl

/-- Membership characterization for `leftBoundary`. -/
theorem mem_leftBoundary_iff {R : Set EvenLatticeSite} {w : EvenLatticeSite} :
    w ∈ leftBoundary R ↔ w ∈ R ∧ ∀ w' ∈ R, w'.val.2 = w.val.2 → w.val.1 ≤ w'.val.1 := Iff.rfl

/-- `leftBoundary R` is a subset of `R`. -/
theorem leftBoundary_subset (R : Set EvenLatticeSite) : leftBoundary R ⊆ R :=
  fun _ h ↦ h.1

/-- Right boundary $\partial_{\mathrm{right}} R$: sites in $R$ of maximal spatial coordinate within
their time layer. -/
def rightBoundary (R : Set EvenLatticeSite) : Set EvenLatticeSite :=
  {w ∈ R | ∀ w' ∈ R, w'.val.2 = w.val.2 → w'.val.1 ≤ w.val.1}

/-- Definitional expansion of `rightBoundary`. -/
theorem rightBoundary_def (R : Set EvenLatticeSite) :
    rightBoundary R = {w ∈ R | ∀ w' ∈ R, w'.val.2 = w.val.2 → w'.val.1 ≤ w.val.1} := rfl

/-- Membership characterization for `rightBoundary`. -/
theorem mem_rightBoundary_iff {R : Set EvenLatticeSite} {w : EvenLatticeSite} :
    w ∈ rightBoundary R ↔ w ∈ R ∧ ∀ w' ∈ R, w'.val.2 = w.val.2 → w'.val.1 ≤ w.val.1 := Iff.rfl

/-- `rightBoundary R` is a subset of `R`. -/
theorem rightBoundary_subset (R : Set EvenLatticeSite) : rightBoundary R ⊆ R :=
  fun _ h ↦ h.1

/-- General crossing event $\{A \xrightarrow{B} C\}$ of configurations admitting an oriented site
path inside $B$ from some $a \in A$ to some $c \in C$. -/
def boxCrossEvent (A B C : Set EvenLatticeSite) : Set (EvenLatticeSite → Bool) :=
  {η | ∃ a ∈ A, ∃ c ∈ C, HasOrientedSitePathIn η B a c}

/-- Definitional expansion of `boxCrossEvent`. -/
theorem boxCrossEvent_def (A B C : Set EvenLatticeSite) :
    boxCrossEvent A B C = {η | ∃ a ∈ A, ∃ c ∈ C, HasOrientedSitePathIn η B a c} := rfl

/-- Membership characterization for `boxCrossEvent`. -/
theorem mem_boxCrossEvent_iff {A B C : Set EvenLatticeSite} {η : EvenLatticeSite → Bool} :
    η ∈ boxCrossEvent A B C ↔ ∃ a ∈ A, ∃ c ∈ C, HasOrientedSitePathIn η B a c := Iff.rfl

/-- Vertical crossing event $\mathcal{C}_v(R)$ from `bottomBoundary R` to `topBoundary R` in $R$.
-/
def vertCrossEvent (R : Set EvenLatticeSite) : Set (EvenLatticeSite → Bool) :=
  boxCrossEvent (bottomBoundary R) R (topBoundary R)

/-- Definitional expansion of `vertCrossEvent`. -/
theorem vertCrossEvent_def (R : Set EvenLatticeSite) :
    vertCrossEvent R = boxCrossEvent (bottomBoundary R) R (topBoundary R) := rfl

/-- Membership characterization for `vertCrossEvent`. -/
theorem mem_vertCrossEvent_iff {R : Set EvenLatticeSite} {η : EvenLatticeSite → Bool} :
    η ∈ vertCrossEvent R ↔
      ∃ a ∈ bottomBoundary R, ∃ c ∈ topBoundary R, HasOrientedSitePathIn η R a c := Iff.rfl

/-- Rightward horizontal crossing event $\mathcal{C}_h^+(R)$ from `leftBoundary R` to
`rightBoundary R` in $R$. -/
def rightCrossEvent (R : Set EvenLatticeSite) : Set (EvenLatticeSite → Bool) :=
  boxCrossEvent (leftBoundary R) R (rightBoundary R)

/-- Definitional expansion of `rightCrossEvent`. -/
theorem rightCrossEvent_def (R : Set EvenLatticeSite) :
    rightCrossEvent R = boxCrossEvent (leftBoundary R) R (rightBoundary R) := rfl

/-- Membership characterization for `rightCrossEvent`. -/
theorem mem_rightCrossEvent_iff {R : Set EvenLatticeSite} {η : EvenLatticeSite → Bool} :
    η ∈ rightCrossEvent R ↔
      ∃ a ∈ leftBoundary R, ∃ c ∈ rightBoundary R, HasOrientedSitePathIn η R a c := Iff.rfl

/-- Leftward horizontal crossing event $\mathcal{C}_h^-(R)$ from `rightBoundary R` to
`leftBoundary R` in $R$. -/
def leftCrossEvent (R : Set EvenLatticeSite) : Set (EvenLatticeSite → Bool) :=
  boxCrossEvent (rightBoundary R) R (leftBoundary R)

/-- Definitional expansion of `leftCrossEvent`. -/
theorem leftCrossEvent_def (R : Set EvenLatticeSite) :
    leftCrossEvent R = boxCrossEvent (rightBoundary R) R (leftBoundary R) := rfl

/-- Membership characterization for `leftCrossEvent`. -/
theorem mem_leftCrossEvent_iff {R : Set EvenLatticeSite} {η : EvenLatticeSite → Bool} :
    η ∈ leftCrossEvent R ↔
      ∃ a ∈ rightBoundary R, ∃ c ∈ leftBoundary R, HasOrientedSitePathIn η R a c := Iff.rfl

end ParallelogramBoxes

/-! ### Section 4: Oriented Bond Percolation with Geometric Time-Layer Defects -/

section BondGeometricDefects

/-- Target site in $\widetilde{\mathbb{Z}}^2_+$ of the directed bond $(z, d)$ from
$z = (x, n)$, sending `true` to $(x + 1, n + 1)$ and `false` to $(x - 1, n + 1)$. -/
def stepTarget (z : EvenLatticeSite) (d : Bool) : EvenLatticeSite :=
  if d then
    ⟨(z.val.1 + 1, z.val.2 + 1), by
      obtain ⟨k, hk⟩ := z.property
      exact ⟨k + 1, by push_cast; omega⟩⟩
  else
    ⟨(z.val.1 - 1, z.val.2 + 1), by
      obtain ⟨k, hk⟩ := z.property
      exact ⟨k, by push_cast; omega⟩⟩

/-- Evaluation of `stepTarget` in the rightward (`true`) direction. -/
@[simp, grind =]
theorem stepTarget_true_val (z : EvenLatticeSite) :
    (stepTarget z true).val = (z.val.1 + 1, z.val.2 + 1) := rfl

/-- Evaluation of `stepTarget` in the leftward (`false`) direction. -/
@[simp, grind =]
theorem stepTarget_false_val (z : EvenLatticeSite) :
    (stepTarget z false).val = (z.val.1 - 1, z.val.2 + 1) := rfl

/-- Time coordinate of `stepTarget z d`. -/
@[simp, grind =]
theorem stepTarget_snd (z : EvenLatticeSite) (d : Bool) :
    (stepTarget z d).val.2 = z.val.2 + 1 := by
  cases d <;> rfl

/-- Every directed bond target `stepTarget z d` forms an `EvenOrientedStep` from `z`. -/
theorem evenOrientedStep_stepTarget (z : EvenLatticeSite) (d : Bool) :
    EvenOrientedStep z (stepTarget z d) := by
  cases d <;> simp [EvenOrientedStep]

/-- Characterization of `EvenOrientedStep` via the two directed bond targets `stepTarget z d`. -/
theorem evenOrientedStep_iff_exists_stepTarget {z w : EvenLatticeSite} :
    EvenOrientedStep z w ↔ ∃ d : Bool, w = stepTarget z d := by
  refine ⟨fun ⟨h2, h1⟩ ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ evenOrientedStep_stepTarget z d⟩
  rcases h1 with h1 | h1
  · exact ⟨true, EvenLatticeSite.ext h1 h2⟩
  · exact ⟨false, EvenLatticeSite.ext h1 h2⟩

/-- Existence of an infinite open oriented bond ray starting at $z_0 \in \widetilde{\mathbb{Z}}^2_+$
in bond configuration $\omega : \widetilde{\mathbb{Z}}^2_+ \times \mathrm{Bool} \to \mathrm{Bool}$.
-/
def HasInfiniteOrientedBondRay (ω : EvenLatticeSite × Bool → Bool) (z₀ : EvenLatticeSite) : Prop :=
  ∃ γ : ℕ → EvenLatticeSite,
    γ 0 = z₀ ∧ ∀ n : ℕ, ∃ d : Bool, γ (n + 1) = stepTarget (γ n) d ∧ ω (γ n, d) = true

/-- Definitional expansion of `HasInfiniteOrientedBondRay`. -/
theorem hasInfiniteOrientedBondRay_def (ω : EvenLatticeSite × Bool → Bool) (z₀ : EvenLatticeSite) :
    HasInfiniteOrientedBondRay ω z₀ ↔
      ∃ γ : ℕ → EvenLatticeSite,
        γ 0 = z₀ ∧ ∀ n : ℕ, ∃ d : Bool, γ (n + 1) = stepTarget (γ n) d ∧ ω (γ n, d) = true :=
  Iff.rfl

/-- Monotonicity of `HasInfiniteOrientedBondRay` in the bond configuration $\omega$. -/
theorem HasInfiniteOrientedBondRay.mono {ω ω' : EvenLatticeSite × Bool → Bool} (hle : ω ≤ ω')
    {z₀ : EvenLatticeSite} :
    HasInfiniteOrientedBondRay ω z₀ → HasInfiniteOrientedBondRay ω' z₀
  | ⟨γ, h0, hstep⟩ =>
    ⟨γ, h0, fun n ↦
      let ⟨d, hd, hopen⟩ := hstep n
      ⟨d, hd, Bool.le_iff_imp.mp (hle _) hopen⟩⟩

/-- Single-layer geometric defect probability mass function on $\mathbb{N}$ with tail parameter
$\theta \in [0, 1)$, assigning mass $(1 - \theta)\theta^k$ to $k \in \mathbb{N}$. -/
noncomputable def geometricDefectPMF (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) : PMF ℕ :=
  ⟨fun k ↦ ENNReal.ofReal ((1 - θ) * θ ^ k), by
    rw [CompleteLattice.summable.hasSum_iff,
      ← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (sub_nonneg.mpr hθ₁.le) (pow_nonneg hθ₀ k))
        ((summable_geometric_of_lt_one hθ₀ hθ₁).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one hθ₀ hθ₁,
      mul_inv_cancel₀ (sub_ne_zero.mpr hθ₁.ne'), ENNReal.ofReal_one]⟩

/-- Mass assigned to $k \in \mathbb{N}$ by `geometricDefectPMF θ hθ₀ hθ₁`. -/
@[simp, grind =]
theorem geometricDefectPMF_apply (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    geometricDefectPMF θ hθ₀ hθ₁ k = ENNReal.ofReal ((1 - θ) * θ ^ k) := rfl

/-- Singleton mass of `(geometricDefectPMF θ hθ₀ hθ₁).toMeasure` on $\mathbb{N}$. -/
@[simp]
theorem geometricDefectPMF_toMeasure_singleton (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (k : ℕ) :
    (geometricDefectPMF θ hθ₀ hθ₁).toMeasure {k} = ENNReal.ofReal ((1 - θ) * θ ^ k) :=
  (geometricDefectPMF θ hθ₀ hθ₁).toMeasure_apply_singleton k (measurableSet_singleton k)

/-- Product distribution on $\mathbb{N} \to \mathbb{N}$ of i.i.d. $\mathrm{Geom}(1 - \theta)$
time-layer defects for $\theta \in [0, 1)$ (totalized as the Dirac mass at $0$ outside $[0, 1)$ so
`IsProbabilityMeasure` holds unconditionally). -/
noncomputable def geometricDefectMeasure (θ : ℝ) : Measure (ℕ → ℕ) :=
  if h : 0 ≤ θ ∧ θ < 1 then
    Measure.infinitePi (fun _ : ℕ ↦ (geometricDefectPMF θ h.1 h.2).toMeasure)
  else
    Measure.dirac (fun _ ↦ 0)

/-- Definitional expansion of `geometricDefectMeasure`. -/
theorem geometricDefectMeasure_def (θ : ℝ) :
    geometricDefectMeasure θ =
      if h : 0 ≤ θ ∧ θ < 1 then
        Measure.infinitePi (fun _ : ℕ ↦ (geometricDefectPMF θ h.1 h.2).toMeasure)
      else
        Measure.dirac (fun _ ↦ 0) := rfl

/-- Explicit product-measure expansion of `geometricDefectMeasure θ` for $\theta \in [0, 1)$. -/
theorem geometricDefectMeasure_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    geometricDefectMeasure θ =
      Measure.infinitePi (fun _ : ℕ ↦ (geometricDefectPMF θ hθ.1 hθ.2).toMeasure) := by
  simp [geometricDefectMeasure_def, hθ.1, hθ.2]

/-- Explicit product-measure expansion of `geometricDefectMeasure θ` under $0 \le \theta < 1$. -/
theorem geometricDefectMeasure_eq_of_bounds {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    geometricDefectMeasure θ =
      Measure.infinitePi (fun _ : ℕ ↦ (geometricDefectPMF θ hθ₀ hθ₁).toMeasure) := by
  simp [geometricDefectMeasure_def, hθ₀, hθ₁]

/-- Fallback expansion of `geometricDefectMeasure θ` outside $[0, 1)$. -/
theorem geometricDefectMeasure_of_notMem_Ico {θ : ℝ} (hθ : θ ∉ Set.Ico (0 : ℝ) 1) :
    geometricDefectMeasure θ = Measure.dirac (fun _ ↦ 0) := by
  have hnot : ¬ (0 ≤ θ ∧ θ < 1) := by simpa [Set.mem_Ico] using hθ
  simp [geometricDefectMeasure_def, hnot]

/-- `geometricDefectMeasure θ` is a probability measure for every $\theta \in \mathbb{R}$. -/
instance instIsProbabilityMeasureGeometricDefectMeasure (θ : ℝ) :
    IsProbabilityMeasure (geometricDefectMeasure θ) := by
  rw [geometricDefectMeasure_def]
  split_ifs <;> infer_instance

/-- Mutual independence of the layer defect coordinates $\zeta \mapsto \zeta_n$ under
`geometricDefectMeasure θ` for $0 \le \theta < 1$. -/
theorem iIndepFun_eval_geometricDefectMeasure {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) :
    iIndepFun (fun (n : ℕ) (ζ : ℕ → ℕ) ↦ ζ n) (geometricDefectMeasure θ) := by
  rw [geometricDefectMeasure_eq_of_bounds hθ₀ hθ₁]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _

/-- `Set.Ico` form of coordinate mutual independence under `geometricDefectMeasure θ`. -/
theorem iIndepFun_eval_geometricDefectMeasure_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    iIndepFun (fun (n : ℕ) (ζ : ℕ → ℕ) ↦ ζ n) (geometricDefectMeasure θ) :=
  iIndepFun_eval_geometricDefectMeasure hθ.1 hθ.2

/-- Single-coordinate marginal pushforward of `geometricDefectMeasure θ` for $\theta \in [0, 1)$.
-/
@[simp]
theorem map_eval_geometricDefectMeasure_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    (geometricDefectMeasure θ).map (fun ζ ↦ ζ n) = (geometricDefectPMF θ hθ.1 hθ.2).toMeasure := by
  rw [geometricDefectMeasure_of_mem_Ico hθ]
  exact Measure.infinitePi_map_eval _ n

/-- `ℝ≥0∞`-valued single-coordinate marginal mass `(1 - θ) * θ ^ k` under
`geometricDefectMeasure θ` for $0 \le \theta < 1$. -/
@[simp]
theorem geometricDefectMeasure_eval_eq {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (n k : ℕ) :
    geometricDefectMeasure θ {ζ | ζ n = k} = ENNReal.ofReal ((1 - θ) * θ ^ k) := by
  have hpre : {ζ : ℕ → ℕ | ζ n = k} = (fun ζ ↦ ζ n) ⁻¹' ({k} : Set ℕ) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton k),
    map_eval_geometricDefectMeasure_of_mem_Ico ⟨hθ₀, hθ₁⟩,
    geometricDefectPMF_toMeasure_singleton]

/-- `Set.Ico` form of `geometricDefectMeasure_eval_eq`. -/
theorem geometricDefectMeasure_eval_eq_of_mem_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (n k : ℕ) :
    geometricDefectMeasure θ {ζ | ζ n = k} = ENNReal.ofReal ((1 - θ) * θ ^ k) :=
  geometricDefectMeasure_eval_eq hθ.1 hθ.2 n k

/-- Real-valued single-coordinate marginal probability `(1 - θ) * θ ^ k` under
`geometricDefectMeasure θ` for $0 \le \theta < 1$. -/
@[simp]
theorem geometricDefectMeasure_real_eval_eq {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ < 1) (n k : ℕ) :
    (geometricDefectMeasure θ).real {ζ | ζ n = k} = (1 - θ) * θ ^ k := by
  rw [measureReal_def, geometricDefectMeasure_eval_eq hθ₀ hθ₁,
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hθ₁.le) (pow_nonneg hθ₀ k))]

/-- Quenched Bernoulli bond percolation law on $\widetilde{\mathbb{Z}}^2_+ \times \mathrm{Bool}$
in defect environment $\zeta : \mathbb{N} \to \mathbb{N}$, where each bond outgoing from time layer
$n$ is open independently with probability $p^{1 + \zeta_n}$. -/
noncomputable def quenchedDefectBondMeasure (p : unitInterval) (ζ : ℕ → ℕ) :
    Measure (EvenLatticeSite × Bool → Bool) :=
  bernoulliProdMeasure fun e ↦
    ⟨(p : ℝ) ^ (1 + ζ e.1.val.2), pow_nonneg p.property.1 _, pow_le_one₀ p.property.1 p.property.2⟩

/-- Definitional expansion of `quenchedDefectBondMeasure`. -/
theorem quenchedDefectBondMeasure_def (p : unitInterval) (ζ : ℕ → ℕ) :
    quenchedDefectBondMeasure p ζ =
      bernoulliProdMeasure fun e ↦
        ⟨(p : ℝ) ^ (1 +
          ζ e.1.val.2), pow_nonneg p.property.1 _, pow_le_one₀ p.property.1 p.property.2⟩ := rfl

/-- `quenchedDefectBondMeasure p ζ` is a probability measure for every $p \in [0, 1]$ and
$\zeta : \mathbb{N} \to \mathbb{N}$. -/
instance instIsProbabilityMeasureQuenchedDefectBondMeasure (p : unitInterval) (ζ : ℕ → ℕ) :
    IsProbabilityMeasure (quenchedDefectBondMeasure p ζ) := by
  rw [quenchedDefectBondMeasure_def]; infer_instance

/-- Real-valued marginal probability that directed bond $e$ is open under
`quenchedDefectBondMeasure p ζ`. -/
@[simp]
theorem quenchedDefectBondMeasure_real_eval_true (p : unitInterval) (ζ : ℕ → ℕ)
    (e : EvenLatticeSite × Bool) :
    (quenchedDefectBondMeasure p ζ).real {ω | ω e = true} = (p : ℝ) ^ (1 + ζ e.1.val.2) := by
  rw [quenchedDefectBondMeasure_def, bernoulliProdMeasure_real_eval_true]

/-- In the zero-defect environment $\zeta \equiv 0$, `quenchedDefectBondMeasure p (fun _ ↦ 0)`
reduces to homogeneous Bernoulli bond percolation `bernoulliHomMeasure (EvenLatticeSite × Bool) p`.
-/
@[simp]
theorem quenchedDefectBondMeasure_zero_defect (p : unitInterval) :
    quenchedDefectBondMeasure p (fun _ ↦ 0) = bernoulliHomMeasure (EvenLatticeSite × Bool) p := by
  rw [quenchedDefectBondMeasure_def, bernoulliHomMeasure_def]
  congr 1
  ext e : 1
  apply Subtype.ext
  simp

end BondGeometricDefects

end ProbabilityTheory
