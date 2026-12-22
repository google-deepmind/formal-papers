module

public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Right Moving Frames, Orbit Normalization, and Regularity

This module introduces algebraic and smooth local right moving frames for Lie group actions,
orbit normalization, invariantization, and the forward direction of the Fels–Olver criterion:

1. **Algebraic moving frames and invariantization**: `MovingFrame.IsRightMovingFrame`,
   `MovingFrame.IsRightMovingFrameOn`, `MovingFrame.IsFreeActionOn`,
   `MovingFrame.orbitNormalize`, `MovingFrame.invariantization`, triviality of stabilizers,
   uniqueness on cross-sections, `G`-invariance of orbit normalization and invariantization, and
   idempotence (`ι ∘ ι = ι`).
2. **Smooth moving frames and regularity**: `MovingFrame.IsSmoothRightMovingFrameOn`,
   `MovingFrame.ExistsSmoothMovingFrameNear`, `MovingFrame.IsFreeActionNear`,
   `MovingFrame.IsRegularActionAt`, and `MovingFrame.IsRegularActionNear`.
3. **Forward Fels–Olver direction**: any smooth local right moving frame near `x₀` forces the
   action to be free near `x₀` and regular at every point of its open domain.

## Main declarations

* `MovingFrame.IsRightMovingFrame`, `MovingFrame.IsRightMovingFrameOn`
* `MovingFrame.orbitNormalize`, `MovingFrame.invariantization`
* `MovingFrame.IsSmoothRightMovingFrameOn`, `MovingFrame.ExistsSmoothMovingFrameNear`
* `MovingFrame.IsFreeActionOn`, `MovingFrame.IsFreeActionNear`
* `MovingFrame.IsRegularActionAt`, `MovingFrame.IsRegularActionNear`
* `MovingFrame.IsSmoothRightMovingFrameOn.isFreeActionOn`,
  `MovingFrame.IsSmoothRightMovingFrameOn.isFreeActionNear`,
  `MovingFrame.IsSmoothRightMovingFrameOn.isRegularActionAt`,
  `MovingFrame.IsSmoothRightMovingFrameOn.isRegularActionNear`

## References

* M. Fels and P. J. Olver, *Moving coframes. II. Regularization and theoretical foundations*,
  Acta Appl. Math. 55 (1999), 127–208. DOI: `10.1023/a:1006195823000`.
* M. Fels and P. J. Olver, *Moving coframes. I. A Practical Algorithm*,
  Acta Appl. Math. 51 (1998), 161–213. DOI: `10.1023/a:1005878210297`.
* P. J. Olver, *Equivalence, Invariants, and Symmetry*, Cambridge Univ. Press (1995).
  DOI: `10.1017/cbo9780511609565`.
* Leonid Bedratyuk, *Relative Invariants from Moving Frames on an Extended Manifold*,
  arXiv:2601.06660 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace MovingFrame

/-! ### 1. Algebraic Moving Frames, Orbit Normalization, and Invariantization -/

section Algebraic

/-- A global right moving frame for the action of `G` on `M` is a map `ρ : M → G` satisfying
`ρ (g • x) = ρ x * g⁻¹` for all `g : G` and `x : M`. -/
@[expose] def IsRightMovingFrame (G : Type*) {M : Type*} [Group G] [MulAction G M] (ρ : M → G) :
    Prop :=
  ∀ g : G, ∀ x : M, ρ (g • x) = ρ x * g⁻¹

/-- A local right moving frame for the action of `G` on `M` on `U : Set M` is a map `ρ : M → G`
satisfying `ρ (g • x) = ρ x * g⁻¹` whenever `x ∈ U` and `g • x ∈ U`. -/
@[expose] def IsRightMovingFrameOn (G : Type*) {M : Type*} [Group G] [MulAction G M]
    (U : Set M) (ρ : M → G) : Prop :=
  ∀ g : G, ∀ x ∈ U, g • x ∈ U → ρ (g • x) = ρ x * g⁻¹

/-- An action of `G` on `M` is free on `U : Set M` if the stabilizer of every `x ∈ U` is
trivial. -/
@[expose] def IsFreeActionOn (G : Type*) {M : Type*} [Group G] [MulAction G M] (U : Set M) :
    Prop :=
  ∀ x ∈ U, MulAction.stabilizer G x = ⊥

@[simp]
theorem isRightMovingFrame_iff {G M : Type*} [Group G] [MulAction G M] {ρ : M → G} :
    IsRightMovingFrame G ρ ↔ ∀ g : G, ∀ x : M, ρ (g • x) = ρ x * g⁻¹ := by
  rfl

@[simp]
theorem isRightMovingFrameOn_iff {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} :
    IsRightMovingFrameOn G U ρ ↔ ∀ g : G, ∀ x ∈ U, g • x ∈ U → ρ (g • x) = ρ x * g⁻¹ := by
  rfl

@[simp]
theorem isFreeActionOn_iff {G M : Type*} [Group G] [MulAction G M] {U : Set M} :
    IsFreeActionOn G U ↔ ∀ x ∈ U, MulAction.stabilizer G x = ⊥ := by
  rfl

theorem isRightMovingFrameOn_univ {G M : Type*} [Group G] [MulAction G M] {ρ : M → G} :
    IsRightMovingFrameOn G Set.univ ρ ↔ IsRightMovingFrame G ρ := by
  simp [IsRightMovingFrameOn, IsRightMovingFrame]

/-- Restricting a global right moving frame to any subset `U` gives a local right moving frame
on `U`. -/
theorem IsRightMovingFrame.isRightMovingFrameOn {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (U : Set M) :
    IsRightMovingFrameOn G U ρ :=
  fun g x _ _ ↦ hρ g x

/-- A local right moving frame restricts to any smaller subset `V ⊆ U`. -/
theorem IsRightMovingFrameOn.mono {G M : Type*} [Group G] [MulAction G M]
    {U V : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) (hVU : V ⊆ U) :
    IsRightMovingFrameOn G V ρ :=
  fun g x hx hgx ↦ hρ g x (hVU hx) (hVU hgx)

/-- Left multiplication by any constant `c : G` preserves local right equivariance. -/
theorem IsRightMovingFrameOn.smul_left {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) (c : G) :
    IsRightMovingFrameOn G U (fun x ↦ c * ρ x) := by
  intro g x hx hgx
  dsimp only
  rw [hρ g x hx hgx, mul_assoc]

/-- Left multiplication by a constant preserves global right equivariance. -/
theorem IsRightMovingFrame.smul_left {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (c : G) :
    IsRightMovingFrame G (fun x ↦ c * ρ x) := by
  intro g x
  dsimp only
  rw [hρ g x, mul_assoc]

/-- Existence of a right moving frame on `U` forces the stabilizer of every `x ∈ U` to be
trivial. -/
theorem IsRightMovingFrameOn.stabilizer_eq_bot {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) {x : M} (hx : x ∈ U) :
    MulAction.stabilizer G x = ⊥ := by
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
  refine ⟨fun hg ↦ ?_, fun hg ↦ by rw [hg, one_smul]⟩
  have hgx : g • x ∈ U := hg.symm ▸ hx
  have heq := hρ g x hx hgx
  rw [hg] at heq
  have hinv : g⁻¹ = 1 := mul_left_cancel (a := ρ x) (by simpa using heq.symm)
  exact inv_eq_one.mp hinv

/-- Every local right moving frame on `U` implies freeness on `U`. -/
theorem IsRightMovingFrameOn.isFreeActionOn {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) :
    IsFreeActionOn G U :=
  fun _ hx ↦ hρ.stabilizer_eq_bot hx

/-- On a local moving-frame domain `U`, if `g • x ∈ U` satisfies `ρ (g • x) = 1`, then
`g = ρ x`. -/
theorem IsRightMovingFrameOn.eq_of_eq_one {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) {x : M} {g : G}
    (hx : x ∈ U) (hgx : g • x ∈ U) (h1 : ρ (g • x) = 1) :
    g = ρ x := by
  have heq := hρ g x hx hgx
  rw [h1] at heq
  calc
    g = 1 * g := (one_mul g).symm
    _ = (ρ x * g⁻¹) * g := by rw [← heq]
    _ = ρ x := by rw [mul_assoc, inv_mul_cancel, mul_one]

/-- A local right moving frame `ρ₂` taking the value `1` on `U ∩ K` agrees with any map `ρ₁`
whose orbit normalization `ρ₁ x • x` lands in `U ∩ K`. -/
theorem IsRightMovingFrameOn.unique_of_section {G M : Type*} [Group G] [MulAction G M]
    {U K : Set M} {ρ₁ ρ₂ : M → G}
    (h₂ : IsRightMovingFrameOn G U ρ₂)
    (hK₂ : ∀ y ∈ U ∩ K, ρ₂ y = 1)
    {x : M} (hx : x ∈ U) (hnorm₁ : ρ₁ x • x ∈ U ∩ K) :
    ρ₁ x = ρ₂ x :=
  h₂.eq_of_eq_one hx hnorm₁.1 (hK₂ _ hnorm₁)

/-- Orbit normalization `x ↦ ρ x • x` associated with a moving frame `ρ : M → G`. -/
@[expose] def orbitNormalize {G M : Type*} [SMul G M] (ρ : M → G) (x : M) : M :=
  ρ x • x

/-- The invariantization `ι(f)(x) = f(ρ x • x)` of a function `f : M → α` with respect to
a moving frame `ρ : M → G`. -/
@[expose] def invariantization {G M α : Type*} [SMul G M] (ρ : M → G) (f : M → α) (x : M) : α :=
  f (ρ x • x)

theorem orbitNormalize_def {G M : Type*} [SMul G M] (ρ : M → G) (x : M) :
    orbitNormalize ρ x = ρ x • x := by
  rfl

@[simp]
theorem invariantization_apply {G M α : Type*} [SMul G M] (ρ : M → G) (f : M → α) (x : M) :
    invariantization ρ f x = f (ρ x • x) := by
  rfl

/-- At the normalized point `ρ x • x`, a right moving frame evaluates to the identity `1`
whenever both `x` and `ρ x • x` belong to `U`. -/
theorem IsRightMovingFrameOn.orbitNormalize_eq_one {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) {x : M}
    (hx : x ∈ U) (hnx : orbitNormalize ρ x ∈ U) :
    ρ (orbitNormalize ρ x) = 1 := by
  rw [orbitNormalize_def, hρ (ρ x) x hx hnx, mul_inv_cancel]

/-- Locally, orbit normalization is constant along orbits inside `U`. -/
theorem IsRightMovingFrameOn.orbitNormalize_smul {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) {g : G} {x : M}
    (hx : x ∈ U) (hgx : g • x ∈ U) :
    orbitNormalize ρ (g • x) = orbitNormalize ρ x := by
  simp only [orbitNormalize_def, hρ g x hx hgx, mul_smul, inv_smul_smul]

/-- Globally, orbit normalization of a right moving frame is `G`-invariant. -/
theorem IsRightMovingFrame.orbitNormalize_smul {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (g : G) (x : M) :
    orbitNormalize ρ (g • x) = orbitNormalize ρ x :=
  (hρ.isRightMovingFrameOn Set.univ).orbitNormalize_smul (Set.mem_univ _) (Set.mem_univ _)

/-- Locally, `orbitNormalize` is idempotent whenever `x` and `ρ x • x` lie in `U`. -/
theorem IsRightMovingFrameOn.orbitNormalize_idemp {G M : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) {x : M}
    (hx : x ∈ U) (hnx : orbitNormalize ρ x ∈ U) :
    orbitNormalize ρ (orbitNormalize ρ x) = orbitNormalize ρ x := by
  rw [orbitNormalize_def, hρ.orbitNormalize_eq_one hx hnx, one_smul]

/-- Globally, `orbitNormalize` is idempotent. -/
theorem IsRightMovingFrame.orbitNormalize_idemp {G M : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (x : M) :
    orbitNormalize ρ (orbitNormalize ρ x) = orbitNormalize ρ x :=
  (hρ.isRightMovingFrameOn Set.univ).orbitNormalize_idemp (Set.mem_univ _) (Set.mem_univ _)

/-- Locally, `invariantization ρ f` is invariant under group elements keeping `x` in `U`. -/
theorem IsRightMovingFrameOn.invariantization_smul {G M α : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) (f : M → α) {g : G} {x : M}
    (hx : x ∈ U) (hgx : g • x ∈ U) :
    invariantization ρ f (g • x) = invariantization ρ f x := by
  simpa only [invariantization, orbitNormalize_def] using
    congrArg f (hρ.orbitNormalize_smul hx hgx)

/-- Globally, `invariantization ρ f` is an absolute `G`-invariant. -/
theorem IsRightMovingFrame.invariantization_smul {G M α : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (f : M → α) (g : G) (x : M) :
    invariantization ρ f (g • x) = invariantization ρ f x :=
  (hρ.isRightMovingFrameOn Set.univ).invariantization_smul f (Set.mem_univ _) (Set.mem_univ _)

/-- Locally, invariantization is idempotent (`ι(ι(f))(x) = ι(f)(x)`) whenever `x` and
`ρ x • x` lie in `U`. -/
theorem IsRightMovingFrameOn.invariantization_idemp {G M α : Type*} [Group G] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsRightMovingFrameOn G U ρ) (f : M → α) {x : M}
    (hx : x ∈ U) (hnx : orbitNormalize ρ x ∈ U) :
    invariantization ρ (invariantization ρ f) x = invariantization ρ f x := by
  change f (ρ (ρ x • x) • (ρ x • x)) = f (ρ x • x)
  have h1 : ρ (ρ x • x) = 1 := hρ.orbitNormalize_eq_one hx hnx
  rw [h1, one_smul]

/-- Globally, invariantization is a projector (`ι ∘ ι = ι`). -/
theorem IsRightMovingFrame.invariantization_idemp {G M α : Type*} [Group G] [MulAction G M]
    {ρ : M → G} (hρ : IsRightMovingFrame G ρ) (f : M → α) :
    invariantization ρ (invariantization ρ f) = invariantization ρ f :=
  funext fun x ↦
    (hρ.isRightMovingFrameOn Set.univ).invariantization_idemp f (Set.mem_univ x) (Set.mem_univ _)

/-- Every globally `G`-invariant function is fixed by invariantization along any `ρ : M → G`. -/
theorem invariantization_eq_self_of_invariant {G M α : Type*} [SMul G M]
    (ρ : M → G) {f : M → α} (hf : ∀ g : G, ∀ x : M, f (g • x) = f x) (x : M) :
    invariantization ρ f x = f x :=
  hf (ρ x) x

/-- Every `G`-invariant function factors through `orbitNormalize ρ`. -/
theorem factors_through_orbitNormalize {G M α : Type*} [SMul G M]
    (ρ : M → G) {f : M → α} (hf : ∀ g : G, ∀ x : M, f (g • x) = f x) :
    f = f ∘ orbitNormalize ρ :=
  funext fun x ↦ (invariantization_eq_self_of_invariant ρ hf x).symm

end Algebraic

/-! ### 2. Smooth Moving Frames, Regularity, and Forward Fels–Olver Direction -/

section SmoothDefs

/-- A smooth (`C^∞`) local right moving frame for the action of `G` on `M` on `U : Set M`:
`U` is open, `ρ : M → G` is `C^∞` on `U`, and `ρ (g • x) = ρ x * g⁻¹` whenever `x, g • x ∈ U`. -/
def IsSmoothRightMovingFrameOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    (U : Set M) (ρ : M → G) : Prop :=
  IsOpen U ∧ ContMDiffOn J I ∞ ρ U ∧ IsRightMovingFrameOn G U ρ

/-- Existence of a smooth local right moving frame in a neighborhood of `x₀ : M`. -/
def ExistsSmoothMovingFrameNear {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 F H')
    (G M : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    (x₀ : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ρ : M → G, IsSmoothRightMovingFrameOn I J U ρ

/-- An action is free in a neighborhood of `x₀ : M` if it is free on some open neighborhood
`U ∋ x₀`. -/
def IsFreeActionNear (G : Type*) {M : Type*} [TopologicalSpace M] [Group G] [MulAction G M]
    (x₀ : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ IsFreeActionOn G U

/-- An action is regular at `x₀ : M` if `x₀` has arbitrarily small open neighborhoods whose
intersection with every `G`-orbit is connected (empty or connected). -/
def IsRegularActionAt (G : Type*) {M : Type*} [TopologicalSpace M] [Monoid G] [MulAction G M]
    (x₀ : M) : Prop :=
  ∀ N ∈ 𝓝 x₀, ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ N ∧
    ∀ z : M, IsPreconnected (V ∩ MulAction.orbit G z)

/-- An action is regular in a neighborhood of `x₀ : M` if every point in some open
neighborhood `U ∋ x₀` satisfies `IsRegularActionAt G`. -/
def IsRegularActionNear (G : Type*) {M : Type*} [TopologicalSpace M] [Monoid G] [MulAction G M]
    (x₀ : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, IsRegularActionAt G x

@[simp]
theorem isSmoothRightMovingFrameOn_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} :
    IsSmoothRightMovingFrameOn I J U ρ ↔
      IsOpen U ∧ ContMDiffOn J I ∞ ρ U ∧ IsRightMovingFrameOn G U ρ := by
  rfl

@[simp]
theorem existsSmoothMovingFrameNear_iff {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] {x₀ : M} :
    ExistsSmoothMovingFrameNear I J G M x₀ ↔
      ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∃ ρ : M → G, IsSmoothRightMovingFrameOn I J U ρ := by
  rfl

@[simp]
theorem isFreeActionNear_iff {G M : Type*} [TopologicalSpace M] [Group G] [MulAction G M]
    {x₀ : M} :
    IsFreeActionNear G x₀ ↔ ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ IsFreeActionOn G U := by
  rfl

@[simp]
theorem isRegularActionAt_iff {G M : Type*} [TopologicalSpace M] [Monoid G] [MulAction G M]
    {x₀ : M} :
    IsRegularActionAt G x₀ ↔
      ∀ N ∈ 𝓝 x₀, ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ N ∧
        ∀ z : M, IsPreconnected (V ∩ MulAction.orbit G z) := by
  rfl

@[simp]
theorem isRegularActionNear_iff {G M : Type*} [TopologicalSpace M] [Monoid G] [MulAction G M]
    {x₀ : M} :
    IsRegularActionNear G x₀ ↔
      ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, IsRegularActionAt G x := by
  rfl

/-- Regularity in a neighborhood of `x₀` implies regularity at `x₀`. -/
theorem IsRegularActionNear.isRegularActionAt {G M : Type*} [TopologicalSpace M]
    [Monoid G] [MulAction G M] {x₀ : M} (h : IsRegularActionNear G x₀) :
    IsRegularActionAt G x₀ := by
  rcases h with ⟨U, _, hx₀, hU⟩
  exact hU x₀ hx₀

/-- The open domain of a smooth local right moving frame. -/
theorem IsSmoothRightMovingFrameOn.isOpen {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ) :
    IsOpen U :=
  hρ.1

/-- Smoothness of a smooth local right moving frame on its domain. -/
theorem IsSmoothRightMovingFrameOn.contMDiffOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ) :
    ContMDiffOn J I ∞ ρ U :=
  hρ.2.1

/-- Underlying algebraic local right moving-frame property of a smooth moving frame. -/
theorem IsSmoothRightMovingFrameOn.isRightMovingFrameOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ) :
    IsRightMovingFrameOn G U ρ :=
  hρ.2.2

/-- Restricting a smooth local right moving frame to an open subset `V ⊆ U`. -/
theorem IsSmoothRightMovingFrameOn.mono {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U V : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ)
    (hV : IsOpen V) (hVU : V ⊆ U) :
    IsSmoothRightMovingFrameOn I J V ρ :=
  ⟨hV, hρ.contMDiffOn.mono hVU, hρ.isRightMovingFrameOn.mono hVU⟩

/-- Left multiplication by a constant `c : G` preserves smoothness and local right equivariance. -/
theorem IsSmoothRightMovingFrameOn.smul_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ) (c : G) :
    IsSmoothRightMovingFrameOn I J U (fun x ↦ c * ρ x) := by
  refine ⟨hρ.isOpen, ?_, hρ.isRightMovingFrameOn.smul_left c⟩
  have hmul : ContMDiff I I ∞ (fun g : G ↦ c * g) :=
    (contMDiff_mul (I := I) (n := ∞) (G := G)).comp (contMDiff_const.prodMk contMDiff_id)
  exact hmul.comp_contMDiffOn hρ.contMDiffOn

end SmoothDefs

section ForwardFelsOlver

/-- In a boundaryless real manifold, every neighborhood of a point contains an open connected
neighborhood. -/
private lemma exists_open_isConnected_subset_of_boundaryless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [BoundarylessManifold I X]
    {x₀ : X} {N : Set X} (hN : N ∈ 𝓝 x₀) :
    ∃ B : Set X, IsOpen B ∧ x₀ ∈ B ∧ B ⊆ N ∧ IsConnected B := by
  let c := extChartAt I x₀
  have htarget : c.target ∈ 𝓝 (c x₀) :=
    mem_interior_iff_mem_nhds.mp
      (I.isInteriorPoint_iff.mp (BoundarylessManifold.isInteriorPoint (I := I) (x := x₀)))
  have hpre : c.symm ⁻¹' N ∈ 𝓝 (c x₀) :=
    (continuousAt_extChartAt_symm x₀).preimage_mem_nhds
      (by simpa [c.left_inv (mem_extChartAt_source x₀)] using hN)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem htarget hpre)
  have hball_target : Metric.ball (c x₀) r ⊆ c.target := hr_sub.trans Set.inter_subset_left
  have hball_N : Metric.ball (c x₀) r ⊆ c.symm ⁻¹' N := hr_sub.trans Set.inter_subset_right
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x₀) r,
    isOpen_extChartAt_preimage' x₀ Metric.isOpen_ball,
    ⟨mem_extChartAt_source x₀, Metric.mem_ball_self hr_pos⟩, ?_, ?_⟩
  · intro y ⟨hy_src, hy_ball⟩
    have hyN : c.symm (c y) ∈ N := hball_N hy_ball
    rwa [c.left_inv hy_src] at hyN
  · have himg : c.source ∩ c ⁻¹' Metric.ball (c x₀) r = c.symm '' Metric.ball (c x₀) r := by
      ext y
      constructor
      · intro ⟨hy_src, hy_ball⟩
        exact ⟨c y, hy_ball, c.left_inv hy_src⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨c.map_target (hball_target hw), ?_⟩
        simp only [Set.mem_preimage]
        rwa [c.right_inv (hball_target hw)]
    rw [himg]
    exact ((convex_ball (c x₀) r).isConnected (Metric.nonempty_ball.mpr hr_pos)).image
      c.symm ((continuousOn_extChartAt_symm x₀).mono hball_target)

/-- Every smooth local right moving frame forces the action to be free on its domain. -/
theorem IsSmoothRightMovingFrameOn.isFreeActionOn {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ) :
    IsFreeActionOn G U :=
  hρ.isRightMovingFrameOn.isFreeActionOn

/-- Every smooth local right moving frame near `x₀` forces freeness near `x₀`. -/
theorem IsSmoothRightMovingFrameOn.isFreeActionNear {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H']
    {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    IsFreeActionNear G x₀ :=
  ⟨U, hρ.isOpen, hx₀, hρ.isFreeActionOn⟩

/-- Forward direction of the Fels–Olver theorem at a point: if a smooth local right moving
frame exists on an open set `U`, then the action is regular at every `x₁ ∈ U`. -/
theorem IsSmoothRightMovingFrameOn.isRegularActionAt
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [BoundarylessManifold I G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ)
    {x₁ : M} (hx₁ : x₁ ∈ U) :
    IsRegularActionAt G x₁ := by
  have : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := J) ∞
  have : ContinuousInv G := ⟨(contMDiff_inv (I := I) (n := ∞) (G := G)).continuous⟩
  let ρ₁ : M → G := fun y ↦ (ρ x₁)⁻¹ * ρ y
  have hρ₁ : IsSmoothRightMovingFrameOn I J U ρ₁ := hρ.smul_left (ρ x₁)⁻¹
  have hρ₁_x₁ : ρ₁ x₁ = 1 := inv_mul_cancel (ρ x₁)
  have hρ₁_cont : ContinuousOn ρ₁ U := hρ₁.contMDiffOn.continuousOn
  have hnorm_cont : ContinuousOn (fun y ↦ ρ₁ y • y) U :=
    continuous_smul.comp_continuousOn (hρ₁_cont.prodMk continuousOn_id)
  let V₀ : Set M := U ∩ (fun y ↦ ρ₁ y • y) ⁻¹' U
  have hV₀_open : IsOpen V₀ := hnorm_cont.isOpen_inter_preimage hρ.isOpen hρ.isOpen
  have hx₁V₀ : x₁ ∈ V₀ := ⟨hx₁, by simpa [ρ₁, hρ₁_x₁] using hx₁⟩
  intro N hN
  have hNV₀ : N ∩ V₀ ∈ 𝓝 x₁ := Filter.inter_mem hN (hV₀_open.mem_nhds hx₁V₀)
  have hact_cont : ContinuousAt (fun p : G × M ↦ p.1 • p.2) (1, x₁) :=
    continuous_smul.continuousAt
  obtain ⟨B₀, hB₀, S₀, hS₀, hprod⟩ :=
    mem_nhds_prod_iff.mp (hact_cont.preimage_mem_nhds (by simpa only [one_smul] using hNV₀))
  obtain ⟨B, hB_open, h1B, hBB₀, hB_conn⟩ :=
    exists_open_isConnected_subset_of_boundaryless I hB₀
  obtain ⟨S_raw, hS_sub, hS_open, hx₁S⟩ := mem_nhds_iff.mp hS₀
  let S : Set M := S_raw ∩ U
  have hS_open' : IsOpen S := hS_open.inter hρ.isOpen
  have hx₁S' : x₁ ∈ S := ⟨hx₁S, hx₁⟩
  have hBS_sub : ∀ g ∈ B, ∀ s ∈ S, g • s ∈ N ∩ V₀ := fun g hg s hs ↦
    hprod (Set.mk_mem_prod (hBB₀ hg) (hS_sub hs.1))
  let V : Set M := {y ∈ V₀ | (ρ₁ y)⁻¹ ∈ B ∧ ρ₁ y • y ∈ S}
  have hV_open : IsOpen V := by
    have hinv_cont : ContinuousOn (fun y ↦ (ρ₁ y)⁻¹) V₀ :=
      continuous_inv.comp_continuousOn (hρ₁_cont.mono Set.inter_subset_left)
    have h1 : IsOpen (V₀ ∩ (fun y ↦ (ρ₁ y)⁻¹) ⁻¹' B) :=
      hinv_cont.isOpen_inter_preimage hV₀_open hB_open
    have h2 : IsOpen (V₀ ∩ (fun y ↦ ρ₁ y • y) ⁻¹' S) :=
      (hnorm_cont.mono Set.inter_subset_left).isOpen_inter_preimage hV₀_open hS_open'
    convert h1.inter h2 using 1
    ext y
    simp only [V, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    tauto
  have hx₁V : x₁ ∈ V := ⟨hx₁V₀, by simp [hρ₁_x₁, h1B], by simp [hρ₁_x₁, hx₁S']⟩
  have hVN : V ⊆ N := fun y hy ↦ by
    have hmem := hBS_sub (ρ₁ y)⁻¹ hy.2.1 (ρ₁ y • y) hy.2.2
    simpa [inv_smul_smul] using hmem.1
  refine ⟨V, hV_open, hx₁V, hVN, fun z ↦ ?_⟩
  by_cases hne : (V ∩ MulAction.orbit G z).Nonempty
  · rcases hne with ⟨y, hyV, hyorb⟩
    let k : M := ρ₁ y • y
    have hkS : k ∈ S := hyV.2.2
    have hkU : k ∈ U := hyV.1.2
    have hk_eq : ρ₁ k = 1 :=
      hρ₁.isRightMovingFrameOn.orbitNormalize_eq_one hyV.1.1 hyV.1.2
    have hkorb : MulAction.orbit G k = MulAction.orbit G z := by
      rw [← MulAction.orbit_eq_iff.mpr hyorb]
      exact MulAction.orbit_eq_iff.mpr ⟨ρ₁ y, rfl⟩
    have himg : V ∩ MulAction.orbit G z = (fun g : G ↦ g • k) '' B := by
      ext w
      constructor
      · rintro ⟨hwV, hworb⟩
        rw [← hkorb] at hworb
        rcases hworb with ⟨g, rfl⟩
        have hg_eq : (ρ₁ (g • k))⁻¹ = g := by
          have heq := hρ₁.isRightMovingFrameOn g k hkU hwV.1.1
          rw [hk_eq, one_mul] at heq
          rw [heq, inv_inv]
        refine ⟨(ρ₁ (g • k))⁻¹, hwV.2.1, ?_⟩
        dsimp only
        rw [hg_eq]
      · rintro ⟨g, hgB, rfl⟩
        have hgV₀ : g • k ∈ V₀ := (hBS_sub g hgB k hkS).2
        have hρgk : ρ₁ (g • k) = g⁻¹ := by
          rw [hρ₁.isRightMovingFrameOn g k hkU hgV₀.1, hk_eq, one_mul]
        refine ⟨⟨hgV₀, ?_, ?_⟩, ?_⟩
        · simpa [hρgk] using hgB
        · simpa [hρgk] using hkS
        · rw [← hkorb]
          exact ⟨g, rfl⟩
    rw [himg]
    exact (hB_conn.isPreconnected.image (fun g : G ↦ g • k)
      (continuous_smul.comp (continuous_id.prodMk continuous_const)).continuousOn)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty

/-- Forward direction of the Fels–Olver theorem: a smooth local right moving frame on `U`
implies that the action is regular near every `x₀ ∈ U`. -/
theorem IsSmoothRightMovingFrameOn.isRegularActionNear
    {E H F H' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {G M : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [BoundarylessManifold I G]
    [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M] [ContMDiffSMul I J ∞ G M]
    {U : Set M} {ρ : M → G} (hρ : IsSmoothRightMovingFrameOn I J U ρ)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    IsRegularActionNear G x₀ :=
  ⟨U, hρ.isOpen, hx₀, fun _ hx ↦ hρ.isRegularActionAt hx⟩

end ForwardFelsOlver

end MovingFrame
