module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.Topology.Hyperspace.Vietoris
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Total Minimality, Almost One-to-One Factors, Open Factors, and Characteristic Factors

This module develops total minimality for homeomorphisms and $\mathbb{Z}$-actions, almost
one-to-one extensions, the Vietoris continuity characterization of open factor maps between compact
Hausdorff spaces, saturated sets, and $d$-step topological characteristic factors:

1. **Homeomorphism Minimality & Total Minimality**: `Homeomorph.IsMinimal` via the induced
   $\mathbb{Z}$-flow, orbit-density and closure characterizations, factor descent along surjective
   semiconjugacies, `Homeomorph.IsTotallyMinimal`, `AddAction.IsTotallyMinimal`, and their exact
   bridge (`Homeomorph.isTotallyMinimal_iff_addAction`).
2. **Almost One-to-One Maps**: `Topology.IsAlmostOneToOne` (continuous surjection injective on a
   dense $G_\delta$ set), preimage open-neighborhood lifting
   (`Topology.IsAlmostOneToOne.exists_nonempty_open_preimage_subset`), and two-way transfer of
   total minimality (`Homeomorph.isTotallyMinimal_iff_of_isAlmostOneToOne`).
3. **Vietoris Fiber Continuity vs. Open Maps**: the fiber map
   `Topology.nonemptyCompactFiberMap` into `TopologicalSpace.NonemptyCompacts X` and the
   equivalence between its continuity and openness of $\pi$
   (`Topology.continuous_nonemptyCompactFiberMap_iff_isOpenMap`).
4. **Saturated Sets & $d$-Step Topological Characteristic Factors**: `Set.IsSaturated`, the
   skew-step product homeomorphism `Homeomorph.skewTupleHomeomorph`,
   `Homeomorph.IsStepTopologicalCharFactor`, and lifting multiple open-set intersections through
   open $d$-step topological characteristic factors
   (`Homeomorph.IsStepTopologicalCharFactor.exists_nonempty_iInter_of_isOpenMap`).
5. **Concrete Positive & Negative Witnesses**: total minimality of irrational circle rotations
   (`Dynamics.isTotallyMinimal_circleRotHomeomorph`), trivial identity characteristic and almost
   one-to-one witnesses, minimal non-totally-minimal translation on `ZMod 2`
   (`Dynamics.not_isTotallyMinimal_zmodTwoAddRight`), failure of `ZMod 2` translation to be a
   $2$-step topological characteristic factor over a point
   (`Dynamics.not_isStepTopologicalCharFactor_zmodTwoAddRight`), and the clamping map on
   `unitInterval` exhibiting a continuous surjection that is neither almost one-to-one nor open
   (`Topology.not_isAlmostOneToOne_clampHalf`, `Topology.not_isOpenMap_clampHalf`,
   `Topology.not_continuous_nonemptyCompactFiberMap_clampHalf`).

## Main declarations

- `Homeomorph.semiconj_zpow`, `Homeomorph.IsMinimal`,
  `Homeomorph.isMinimal_iff_forall_dense_orbit`,
  `Homeomorph.isMinimal_iff_forall_closure_orbit_eq_univ`,
  `Homeomorph.IsMinimal.of_surjective_semiconj`, `Homeomorph.IsTotallyMinimal`,
  `Homeomorph.IsTotallyMinimal.isMinimal`, `Homeomorph.IsTotallyMinimal.of_surjective_semiconj`,
  `AddAction.IsTotallyMinimal`, `Homeomorph.isTotallyMinimal_iff_addAction`.
- `Topology.IsAlmostOneToOne`, `Topology.IsAlmostOneToOne.exists_nonempty_open_preimage_subset`,
  `Homeomorph.isTotallyMinimal_iff_of_isAlmostOneToOne`.
- `Topology.nonemptyCompactFiberMap`, `Topology.continuous_nonemptyCompactFiberMap_iff_isOpenMap`.
- `Set.IsSaturated`, `Set.isSaturated_iff_preimage_image_eq`, `Set.IsSaturated.preimage_eq`,
  `Homeomorph.skewTupleHomeomorph`, `Homeomorph.IsStepTopologicalCharFactor`,
  `Homeomorph.isStepTopologicalCharFactor_zero`,
  `Homeomorph.IsMinimal.isStepTopologicalCharFactor_one`,
  `Homeomorph.IsStepTopologicalCharFactor.exists_nonempty_iInter_of_isOpenMap`.
- `Dynamics.isTotallyMinimal_circleRotHomeomorph`, `Dynamics.isStepTopologicalCharFactor_id`,
  `Dynamics.isStepTopologicalCharFactor_id_circleRot`, `Topology.isAlmostOneToOne_id`,
  `Topology.isAlmostOneToOne_id_unitAddCircle`, `Dynamics.isMinimal_zmodTwoAddRight`,
  `Dynamics.not_isTotallyMinimal_zmodTwoAddRight`,
  `Dynamics.not_isStepTopologicalCharFactor_zmodTwoAddRight`, `Topology.clampHalf`,
  `Topology.not_isAlmostOneToOne_clampHalf`, `Topology.not_isOpenMap_clampHalf`,
  `Topology.not_continuous_nonemptyCompactFiberMap_clampHalf`.

## References

* Jiahao Qiu, *Polynomial orbits in totally minimal systems*, arXiv:2202.08782 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Topology Pointwise

/-! ### Section 1: Homeomorphism Minimality and Total Minimality -/

section HomeomorphMinimality

namespace Homeomorph

/-- A semiconjugacy $\pi \circ T_X = T_Y \circ \pi$ between homeomorphisms intertwines all
integer powers $T_X^n$ and $T_Y^n$. -/
theorem semiconj_zpow {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} (hsemi : Function.Semiconj π T_X T_Y)
    (n : ℤ) (x : X) : π ((T_X ^ n) x) = (T_Y ^ n) (π x) := by
  have hinv : Function.Semiconj π T_X.symm T_Y.symm := fun z ↦ by
    apply T_Y.injective
    rw [T_Y.apply_symm_apply, ← hsemi (T_X.symm z), T_X.apply_symm_apply]
  induction n using Int.induction_on generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [add_comm (m : ℤ) 1]
    simp_rw [zpow_add, zpow_one, Homeomorph.mul_apply]
    exact (hsemi ((T_X ^ (m : ℤ)) x)).trans (congrArg T_Y (ih x))
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1)]
    simp_rw [zpow_add, zpow_neg_one, Homeomorph.mul_apply]
    exact (hinv ((T_X ^ (-(m : ℤ))) x)).trans (congrArg T_Y.symm (ih x))

section Minimality

variable {X : Type*} [TopologicalSpace X]

/-- A homeomorphism $T : X \simeq_t X$ is *minimal* if its induced $\mathbb{Z}$-flow acts
minimally on $X$. -/
def IsMinimal (T : X ≃ₜ X) : Prop :=
  @AddAction.IsMinimal ℤ X _ _ T.flow.toAddAction

/-- Definitional unfolding of `Homeomorph.IsMinimal`. -/
lemma isMinimal_def (T : X ≃ₜ X) :
    T.IsMinimal = @AddAction.IsMinimal ℤ X _ _ T.flow.toAddAction :=
  rfl

/-- Characterization of `Homeomorph.IsMinimal`. -/
@[simp, grind =]
lemma isMinimal_iff {T : X ≃ₜ X} :
    T.IsMinimal ↔ @AddAction.IsMinimal ℤ X _ _ T.flow.toAddAction :=
  Iff.rfl

/-- A homeomorphism $T : X \simeq_t X$ is minimal if and only if every point $x \in X$ has a
dense $\mathbb{Z}$-orbit $\{T^n(x) \mid n \in \mathbb{Z}\}$. -/
theorem isMinimal_iff_forall_dense_orbit {T : X ≃ₜ X} :
    T.IsMinimal ↔ ∀ x : X, Dense (_root_.Set.range fun n : ℤ ↦ (T ^ n) x) := by
  let _ : AddAction ℤ X := T.flow.toAddAction
  refine ⟨fun h x ↦ h.dense_orbit x, fun h ↦ ⟨fun x ↦ h x⟩⟩

/-- A homeomorphism $T : X \simeq_t X$ is minimal if and only if every $\mathbb{Z}$-orbit closure
equals `Set.univ`. -/
theorem isMinimal_iff_forall_closure_orbit_eq_univ {T : X ≃ₜ X} :
    T.IsMinimal ↔ ∀ x : X, closure (_root_.Set.range fun n : ℤ ↦ (T ^ n) x) = _root_.Set.univ := by
  simp_rw [isMinimal_iff_forall_dense_orbit, dense_iff_closure_eq]

/-- Factor descent of homeomorphism minimality along a continuous surjective semiconjugacy. -/
theorem IsMinimal.of_surjective_semiconj {Y : Type*} [TopologicalSpace Y]
    {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} (hT : T_X.IsMinimal)
    (hπc : Continuous π) (hπs : Function.Surjective π)
    (hsemi : Function.Semiconj π T_X T_Y) : T_Y.IsMinimal := by
  let _ : AddAction ℤ X := T_X.flow.toAddAction
  let _ : AddAction ℤ Y := T_Y.flow.toAddAction
  have _ : AddAction.IsMinimal ℤ X := hT
  exact @AddAction.IsMinimal.of_surjective_equivariant ℤ ℤ X Y _ _ _ _ _ _ hT id π hπc hπs
    fun n x ↦ semiconj_zpow hsemi n x

/-- A homeomorphism $T : X \simeq_t X$ is *totally minimal* if every positive power $T^k$
($k \ge 1$) is minimal. -/
def IsTotallyMinimal (T : X ≃ₜ X) : Prop :=
  ∀ k : ℕ, 0 < k → (T ^ k).IsMinimal

/-- Definitional unfolding of `Homeomorph.IsTotallyMinimal`. -/
lemma isTotallyMinimal_def (T : X ≃ₜ X) :
    T.IsTotallyMinimal = (∀ k : ℕ, 0 < k → (T ^ k).IsMinimal) :=
  rfl

/-- Characterization of `Homeomorph.IsTotallyMinimal`. -/
@[simp, grind =]
lemma isTotallyMinimal_iff {T : X ≃ₜ X} :
    T.IsTotallyMinimal ↔ ∀ k : ℕ, 0 < k → (T ^ k).IsMinimal :=
  Iff.rfl

/-- Every totally minimal homeomorphism is minimal. -/
theorem IsTotallyMinimal.isMinimal {T : X ≃ₜ X} (hT : T.IsTotallyMinimal) : T.IsMinimal := by
  simpa using hT 1 Nat.one_pos

/-- Factor descent of total minimality along a continuous surjective semiconjugacy. -/
theorem IsTotallyMinimal.of_surjective_semiconj {Y : Type*} [TopologicalSpace Y]
    {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} (hT : T_X.IsTotallyMinimal)
    (hπc : Continuous π) (hπs : Function.Surjective π)
    (hsemi : Function.Semiconj π T_X T_Y) : T_Y.IsTotallyMinimal := by
  intro k hk
  exact (hT k hk).of_surjective_semiconj hπc hπs fun x ↦ by
    simpa [zpow_natCast] using semiconj_zpow hsemi (k : ℤ) x

end Minimality

end Homeomorph

namespace AddAction

/-- An additive $\mathbb{Z}$-action on a topological space $X$ is *totally minimal* if every
nonzero finite-index subgroup $k\mathbb{Z}$ ($k \ge 1$) acts minimally on $X$. -/
def IsTotallyMinimal (X : Type*) [TopologicalSpace X] [AddAction ℤ X] : Prop :=
  ∀ k : ℕ, 0 < k → @AddAction.IsMinimal (AddSubgroup.zmultiples (k : ℤ)) X _ _ inferInstance

/-- Definitional unfolding of `AddAction.IsTotallyMinimal`. -/
lemma isTotallyMinimal_def (X : Type*) [TopologicalSpace X] [AddAction ℤ X] :
    IsTotallyMinimal X =
      (∀ k : ℕ, 0 < k →
        @AddAction.IsMinimal (AddSubgroup.zmultiples (k : ℤ)) X _ _ inferInstance) :=
  rfl

/-- Characterization of `AddAction.IsTotallyMinimal`. -/
@[simp, grind =]
lemma isTotallyMinimal_iff (X : Type*) [TopologicalSpace X] [AddAction ℤ X] :
    IsTotallyMinimal X ↔
      ∀ k : ℕ, 0 < k → @AddAction.IsMinimal (AddSubgroup.zmultiples (k : ℤ)) X _ _ inferInstance :=
  Iff.rfl

end AddAction

namespace Homeomorph

/-- Bridge between total minimality of a homeomorphism $T : X \simeq_t X$ and total minimality of
its induced $\mathbb{Z}$-action `T.flow.toAddAction`. -/
theorem isTotallyMinimal_iff_addAction {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    T.IsTotallyMinimal ↔ @AddAction.IsTotallyMinimal X _ T.flow.toAddAction := by
  refine forall₂_congr fun k _ ↦ ?_
  rw [isMinimal_iff_forall_dense_orbit]
  let instSub : AddAction (AddSubgroup.zmultiples (k : ℤ)) X :=
    @AddSubmonoid.addAction ℤ X _ T.flow.toAddAction
      (AddSubgroup.zmultiples (k : ℤ)).toAddSubmonoid
  have horb : ∀ x : X,
      @AddAction.orbit (AddSubgroup.zmultiples (k : ℤ)) X instSub.toVAdd x =
        _root_.Set.range (fun m : ℤ ↦ ((T ^ k) ^ m) x) := by
    intro x
    ext y
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      rcases Int.mem_zmultiples_iff.mp hg with ⟨m, rfl⟩
      refine ⟨m, ?_⟩
      change ((T ^ k) ^ m) x = (T ^ ((k : ℤ) * m)) x
      rw [zpow_mul, zpow_natCast]
    · rintro ⟨m, rfl⟩
      refine ⟨⟨(k : ℤ) * m, Int.mem_zmultiples_iff.mpr ⟨m, rfl⟩⟩, ?_⟩
      change (T ^ ((k : ℤ) * m)) x = ((T ^ k) ^ m) x
      rw [zpow_mul, zpow_natCast]
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun h x ↦ ?_⟩
  · rw [horb x]
    exact h x
  · rw [← horb x]
    exact @AddAction.dense_orbit (AddSubgroup.zmultiples (k : ℤ)) X _ _ instSub h x

end Homeomorph

end HomeomorphMinimality

/-! ### Section 2: Almost One-to-One Maps and Total-Minimality Transfer -/

section AlmostOneToOne

namespace Topology

/-- A map $\pi : X \to Y$ is *almost one-to-one* if it is continuous and surjective, and there
exists a dense $G_\delta$ subset $\Omega \subseteq X$ of singleton fibers
$\pi^{-1}(\{\pi(x)\}) = \{x\}$. -/
def IsAlmostOneToOne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) : Prop :=
  Continuous π ∧ Function.Surjective π ∧
    ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧ ∀ x ∈ Ω, π ⁻¹' {π x} = {x}

/-- Definitional unfolding of `Topology.IsAlmostOneToOne`. -/
lemma isAlmostOneToOne_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsAlmostOneToOne π =
      (Continuous π ∧ Function.Surjective π ∧
        ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧ ∀ x ∈ Ω, π ⁻¹' {π x} = {x}) :=
  rfl

/-- Characterization of `Topology.IsAlmostOneToOne`. -/
@[simp, grind =]
lemma isAlmostOneToOne_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π : X → Y) :
    IsAlmostOneToOne π ↔
      Continuous π ∧ Function.Surjective π ∧
        ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧ ∀ x ∈ Ω, π ⁻¹' {π x} = {x} :=
  Iff.rfl

/-- An almost one-to-one map is continuous. -/
theorem IsAlmostOneToOne.continuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) : Continuous π :=
  hπ.1

/-- An almost one-to-one map is surjective. -/
theorem IsAlmostOneToOne.surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) : Function.Surjective π :=
  hπ.2.1

/-- For an almost one-to-one map $\pi : X \to Y$ from a compact space $X$ to a Hausdorff space $Y$,
every nonempty open set $U \subseteq X$ contains the preimage $\pi^{-1}(W)$ of some nonempty open
set $W \subseteq Y$. -/
theorem IsAlmostOneToOne.exists_nonempty_open_preimage_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {π : X → Y} (hπ : IsAlmostOneToOne π) {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ W : Set Y, IsOpen W ∧ W.Nonempty ∧ π ⁻¹' W ⊆ U := by
  rcases hπ.2.2 with ⟨Ω, hΩ_dense, _, hΩ_fib⟩
  obtain ⟨x, hxU, hxΩ⟩ := hΩ_dense.inter_open_nonempty U hUo hUne
  refine ⟨(π '' Uᶜ)ᶜ, (hπ.continuous.isClosedMap _ hUo.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · refine ⟨π x, fun hmem ↦ ?_⟩
    rcases hmem with ⟨z, hzUc, hzx⟩
    have hz_fib : z ∈ π ⁻¹' {π x} := hzx
    rw [hΩ_fib x hxΩ, Set.mem_singleton_iff] at hz_fib
    exact hzUc (hz_fib ▸ hxU)
  · intro z hz
    by_contra hzUc
    exact hz ⟨z, hzUc, rfl⟩

end Topology

namespace Homeomorph

/-- Total minimality transfers in both directions across any almost one-to-one semiconjugacy from
a compact space $X$ to a Hausdorff space $Y$. -/
theorem isTotallyMinimal_iff_of_isAlmostOneToOne
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]
    {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} (hsemi : Function.Semiconj π T_X T_Y)
    (hπ : Topology.IsAlmostOneToOne π) :
    T_X.IsTotallyMinimal ↔ T_Y.IsTotallyMinimal := by
  refine ⟨fun hX ↦ hX.of_surjective_semiconj hπ.continuous hπ.surjective hsemi, fun hY k hk ↦ ?_⟩
  rw [isMinimal_iff_forall_dense_orbit]
  intro x
  rw [dense_iff_inter_open]
  intro U hUo hUne
  obtain ⟨W, hWo, hWne, hWsub⟩ := hπ.exists_nonempty_open_preimage_subset hUo hUne
  have hYk : (T_Y ^ k).IsMinimal := hY k hk
  rw [isMinimal_iff_forall_dense_orbit] at hYk
  obtain ⟨y, hyW, ⟨n, hny⟩⟩ := (hYk (π x)).inter_open_nonempty W hWo hWne
  refine ⟨((T_X ^ k) ^ n) x, hWsub ?_, ⟨n, rfl⟩⟩
  dsimp only at hny
  rw [Set.mem_preimage, ← zpow_natCast T_X, ← zpow_mul,
    semiconj_zpow hsemi ((k : ℤ) * n), zpow_mul, zpow_natCast, hny]
  exact hyW

end Homeomorph

end AlmostOneToOne

/-! ### Section 3: Vietoris Continuity of the Fiber Map vs. Open Maps -/

section VietorisOpenMap

namespace Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

/-- The fiber map $y \mapsto \pi^{-1}(\{y\})$ from $Y$ into the hyperspace
`TopologicalSpace.NonemptyCompacts X` for a continuous surjection $\pi : X \to Y$ with $X$ compact
and $Y$ Hausdorff. -/
def nonemptyCompactFiberMap (π : X → Y) (hcont : Continuous π) (hsurj : Function.Surjective π) :
    Y → NonemptyCompacts X := fun y ↦
  ⟨⟨π ⁻¹' {y}, (isClosed_singleton.preimage hcont).isCompact⟩, by
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, rfl⟩⟩

/-- Coercion of `Topology.nonemptyCompactFiberMap` to `Set X` equals the point fiber
$\pi^{-1}(\{y\})$. -/
@[simp, norm_cast, grind =]
lemma coe_nonemptyCompactFiberMap (π : X → Y) (hcont : Continuous π)
    (hsurj : Function.Surjective π) (y : Y) :
    (nonemptyCompactFiberMap π hcont hsurj y : Set X) = π ⁻¹' {y} :=
  rfl

/-- Membership characterization for `Topology.nonemptyCompactFiberMap`. -/
@[simp, grind =]
lemma mem_nonemptyCompactFiberMap_iff (π : X → Y) (hcont : Continuous π)
    (hsurj : Function.Surjective π) (x : X) (y : Y) :
    x ∈ nonemptyCompactFiberMap π hcont hsurj y ↔ π x = y :=
  Iff.rfl

/-- **Vietoris Fiber Continuity Criterion**: for a continuous surjection $\pi : X \to Y$ from a
compact space $X$ to a Hausdorff space $Y$, the fiber map $y \mapsto \pi^{-1}(\{y\})$ is continuous
for the Vietoris topology on `TopologicalSpace.NonemptyCompacts X` if and only if $\pi$ is an open
map. -/
theorem continuous_nonemptyCompactFiberMap_iff_isOpenMap
    (π : X → Y) (hcont : Continuous π) (hsurj : Function.Surjective π) :
    Continuous (nonemptyCompactFiberMap π hcont hsurj) ↔ IsOpenMap π := by
  let F := nonemptyCompactFiberMap π hcont hsurj
  constructor
  · intro hF U hU
    have heq : π '' U = F ⁻¹' NonemptyCompacts.vietorisLower U := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, NonemptyCompacts.mem_vietorisLower_iff,
        Set.Nonempty, Set.mem_inter_iff]
      exact ⟨fun ⟨x, hxU, hxy⟩ ↦ ⟨x, hxy, hxU⟩, fun ⟨x, hxy, hxU⟩ ↦ ⟨x, hxU, hxy⟩⟩
    rw [heq]
    exact (NonemptyCompacts.isOpen_vietorisLower hU).preimage hF
  · intro hopen
    rw [NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis.continuous_iff]
    rintro B ⟨k, _, U, hU, rfl⟩
    have hpre : F ⁻¹' NonemptyCompacts.vietorisBasic U =
        (π '' (⋃ i, U i)ᶜ)ᶜ ∩ ⋂ i, π '' U i := by
      ext y
      simp only [Set.mem_preimage, NonemptyCompacts.mem_vietorisBasic_iff, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_image, Set.mem_iInter, not_exists, not_and]
      constructor
      · rintro ⟨hsub, hhit⟩
        refine ⟨fun x hxUc hxy ↦ hxUc (hsub hxy), fun i ↦ ?_⟩
        obtain ⟨x, hx_fib, hxUi⟩ := hhit i
        exact ⟨x, hxUi, hx_fib⟩
      · rintro ⟨hupper, hlower⟩
        refine ⟨fun x hxy ↦ ?_, fun i ↦ ?_⟩
        · by_contra hxUc
          exact hupper x hxUc hxy
        · obtain ⟨x, hxUi, hxy⟩ := hlower i
          exact ⟨x, hxy, hxUi⟩
    rw [hpre]
    have hcl_upper : IsClosed (π '' (⋃ i, U i)ᶜ) :=
      hcont.isClosedMap _ (isOpen_iUnion hU).isClosed_compl
    exact hcl_upper.isOpen_compl.inter (isOpen_iInter_of_finite fun i ↦ hopen _ (hU i))

end Topology

end VietorisOpenMap

/-! ### Section 4: Saturated Sets and $d$-Step Topological Characteristic Factors -/

section CharacteristicFactors

namespace Set

/-- A subset $L \subseteq X$ is *saturated* with respect to $\pi : X \to Y$ if every fiber
$\pi^{-1}(\{\pi(x)\})$ of a point $x \in L$ is contained in $L$. -/
def IsSaturated {X Y : Type*} (π : X → Y) (L : Set X) : Prop :=
  ∀ x ∈ L, π ⁻¹' {π x} ⊆ L

/-- Definitional unfolding of `Set.IsSaturated`. -/
lemma isSaturated_def {X Y : Type*} (π : X → Y) (L : Set X) :
    IsSaturated π L = (∀ x ∈ L, π ⁻¹' {π x} ⊆ L) :=
  rfl

/-- Characterization of `Set.IsSaturated`. -/
@[simp, grind =]
lemma isSaturated_iff {X Y : Type*} {π : X → Y} {L : Set X} :
    IsSaturated π L ↔ ∀ x ∈ L, π ⁻¹' {π x} ⊆ L :=
  Iff.rfl

/-- A $\pi$-saturated set equals the preimage of its $\pi$-image: $\pi^{-1}(\pi(L)) = L$. -/
theorem IsSaturated.preimage_eq {X Y : Type*} {π : X → Y} {L : Set X} (hL : IsSaturated π L) :
    π ⁻¹' (π '' L) = L := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.subset_preimage_image π L)
  rcases hy with ⟨x, hxL, hxy⟩
  exact hL x hxL hxy.symm

/-- A set $L \subseteq X$ is $\pi$-saturated if and only if $\pi^{-1}(\pi(L)) = L$. -/
theorem isSaturated_iff_preimage_image_eq {X Y : Type*} {π : X → Y} {L : Set X} :
    IsSaturated π L ↔ π ⁻¹' (π '' L) = L :=
  ⟨IsSaturated.preimage_eq, fun h x hxL y hy ↦ by
    rw [← h]
    exact ⟨x, hxL, hy.symm⟩⟩

end Set

namespace Homeomorph

section SkewTuple

variable {X : Type*} [TopologicalSpace X]

/-- The $d$-step diagonal skew homeomorphism on $X^{\mathrm{Fin}\,d}$ mapping
$(v_0, \dots, v_{d-1})$ to $(T(v_0), T^2(v_1), \dots, T^d(v_{d-1}))$. -/
def skewTupleHomeomorph (T : X ≃ₜ X) (d : ℕ) : (Fin d → X) ≃ₜ (Fin d → X) where
  toFun v i := (T ^ (i.val + 1)) (v i)
  invFun v i := ((T ^ (i.val + 1)).symm) (v i)
  left_inv v := funext fun i ↦ (T ^ (i.val + 1)).symm_apply_apply (v i)
  right_inv v := funext fun i ↦ (T ^ (i.val + 1)).apply_symm_apply (v i)
  continuous_toFun := continuous_pi fun i ↦ (T ^ (i.val + 1)).continuous.comp (continuous_apply i)
  continuous_invFun :=
    continuous_pi fun i ↦ (T ^ (i.val + 1)).symm.continuous.comp (continuous_apply i)

/-- Coordinate evaluation of `Homeomorph.skewTupleHomeomorph`. -/
@[simp, grind =]
lemma skewTupleHomeomorph_apply (T : X ≃ₜ X) (d : ℕ) (v : Fin d → X) (i : Fin d) :
    T.skewTupleHomeomorph d v i = (T ^ (i.val + 1)) (v i) :=
  rfl

/-- Coordinate evaluation of integer powers of `Homeomorph.skewTupleHomeomorph`:
$((T_{\mathrm{skew}})^n v)_i = T^{n(i+1)}(v_i)$. -/
@[simp, grind =]
lemma skewTupleHomeomorph_zpow_apply (T : X ≃ₜ X) (d : ℕ) (n : ℤ) (v : Fin d → X) (i : Fin d) :
    ((T.skewTupleHomeomorph d) ^ n) v i = (T ^ (n * (i.val + 1))) (v i) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Homeomorph.mul_apply, skewTupleHomeomorph_apply,
      ih, ← zpow_natCast T, ← Homeomorph.mul_apply, ← zpow_add]
    congr 2
    push_cast
    ring
  | pred m ih =>
    have hstep : ((T.skewTupleHomeomorph d) ^ (-(m : ℤ) - 1)) v i =
        ((T ^ (i.val + 1)).symm) (((T.skewTupleHomeomorph d) ^ (-(m : ℤ))) v i) := by
      rw [sub_eq_add_neg, add_comm (-(m : ℤ)) (-1), zpow_add, zpow_neg_one, Homeomorph.mul_apply]
      rfl
    rw [hstep, ih]
    change ((T ^ (i.val + 1))⁻¹) ((T ^ (-(m : ℤ) * (i.val + 1))) (v i)) = _
    rw [← zpow_natCast T, ← zpow_neg, ← Homeomorph.mul_apply, ← zpow_add]
    congr 2
    push_cast
    ring

end SkewTuple

section CharFactor

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous surjection $\pi : X \to Y$ semiconjugating $T_X$ to $T_Y$ is a *$d$-step
topological characteristic factor* if there is a dense $G_\delta$ set $\Omega \subseteq X$ such
that for every $x \in \Omega$, the orbit closure of $(x, \dots, x)$ under
`T_X.skewTupleHomeomorph d` is $\pi^{\mathrm{Fin}\,d}$-saturated in $X^{\mathrm{Fin}\,d}$. -/
def IsStepTopologicalCharFactor (T_X : X ≃ₜ X) (T_Y : Y ≃ₜ Y) (π : X → Y) (d : ℕ) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T_X T_Y ∧
    ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧
      ∀ x ∈ Ω, Set.IsSaturated (fun (v : Fin d → X) i ↦ π (v i))
        (closure (Set.range fun n : ℤ ↦ ((T_X.skewTupleHomeomorph d) ^ n) (fun _ ↦ x)))

/-- Definitional unfolding of `Homeomorph.IsStepTopologicalCharFactor`. -/
lemma isStepTopologicalCharFactor_def (T_X : X ≃ₜ X) (T_Y : Y ≃ₜ Y) (π : X → Y) (d : ℕ) :
    IsStepTopologicalCharFactor T_X T_Y π d =
      (Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T_X T_Y ∧
        ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧
          ∀ x ∈ Ω, Set.IsSaturated (fun (v : Fin d → X) i ↦ π (v i))
            (closure (Set.range fun n : ℤ ↦ ((T_X.skewTupleHomeomorph d) ^ n) (fun _ ↦ x)))) :=
  rfl

/-- Characterization of `Homeomorph.IsStepTopologicalCharFactor`. -/
@[simp, grind =]
lemma isStepTopologicalCharFactor_iff {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} {d : ℕ} :
    IsStepTopologicalCharFactor T_X T_Y π d ↔
      Continuous π ∧ Function.Surjective π ∧ Function.Semiconj π T_X T_Y ∧
        ∃ Ω : Set X, Dense Ω ∧ IsGδ Ω ∧
          ∀ x ∈ Ω, Set.IsSaturated (fun (v : Fin d → X) i ↦ π (v i))
            (closure (Set.range fun n : ℤ ↦ ((T_X.skewTupleHomeomorph d) ^ n) (fun _ ↦ x))) :=
  Iff.rfl

/-- Every factor map $\pi : (X, T_X) \to (Y, T_Y)$ is trivially a $0$-step topological
characteristic factor because $X^{\mathrm{Fin}\,0}$ is a subsingleton. -/
theorem isStepTopologicalCharFactor_zero {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y}
    (hcont : Continuous π) (hsurj : Function.Surjective π) (hsemi : Function.Semiconj π T_X T_Y) :
    IsStepTopologicalCharFactor T_X T_Y π 0 :=
  ⟨hcont, hsurj, hsemi, _root_.Set.univ, dense_univ, IsGδ.univ,
    fun _ _ v hv w _ ↦ Subsingleton.elim v w ▸ hv⟩

/-- Every factor map $\pi : (X, T_X) \to (Y, T_Y)$ out of a minimal system is a $1$-step
topological characteristic factor because $L_x^1(X) = X^{\mathrm{Fin}\,1}$ for all $x \in X$. -/
theorem IsMinimal.isStepTopologicalCharFactor_one {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y}
    (hmin : T_X.IsMinimal) (hcont : Continuous π) (hsurj : Function.Surjective π)
    (hsemi : Function.Semiconj π T_X T_Y) :
    IsStepTopologicalCharFactor T_X T_Y π 1 := by
  refine ⟨hcont, hsurj, hsemi, _root_.Set.univ, dense_univ, IsGδ.univ, fun x _ _ _ w _ ↦ ?_⟩
  refine mem_closure_iff.mpr fun O hO hwO ↦ ?_
  let ev : X → Fin 1 → X := fun z _ ↦ z
  have hev_cont : Continuous ev := continuous_pi fun _ ↦ continuous_id
  have hw_eq : ev (w 0) = w := funext fun i ↦ by fin_cases i; rfl
  obtain ⟨_, hnO, ⟨n, rfl⟩⟩ := (isMinimal_iff_forall_dense_orbit.mp hmin x).inter_open_nonempty
    (ev ⁻¹' O) (hO.preimage hev_cont) ⟨w 0, hw_eq.symm ▸ hwO⟩
  have hskew : ((T_X.skewTupleHomeomorph 1) ^ n) (fun _ ↦ x) = ev ((T_X ^ n) x) := by
    ext i; fin_cases i; simp [ev]
  exact ⟨((T_X.skewTupleHomeomorph 1) ^ n) (fun _ ↦ x), hskew ▸ hnO, ⟨n, rfl⟩⟩

/-- Lifting multiple open-set intersections along an open $d$-step topological characteristic
factor: if $\pi$ is open and $(\pi(V_0) \cap \bigcap_i \pi(V_i)) \neq \emptyset$, then there
exists $n \in \mathbb{Z}$ such that $V_0 \cap \bigcap_i T_X^{-n(i+1)}(V_i)$ is nonempty. -/
theorem IsStepTopologicalCharFactor.exists_nonempty_iInter_of_isOpenMap
    {T_X : X ≃ₜ X} {T_Y : Y ≃ₜ Y} {π : X → Y} {d : ℕ}
    (hopen : IsOpenMap π) (hchar : IsStepTopologicalCharFactor T_X T_Y π d)
    {V₀ : Set X} (hV₀ : IsOpen V₀) {V : Fin d → Set X} (hV : ∀ i, IsOpen (V i))
    (hne : (π '' V₀ ∩ ⋂ i, π '' V i).Nonempty) :
    ∃ n : ℤ, (V₀ ∩ ⋂ i, (T_X ^ (n * (i.val + 1))) ⁻¹' V i).Nonempty := by
  rcases hchar with ⟨hcont, _, _, Ω, hΩ_dense, _, hΩ_sat⟩
  let U : Set X := V₀ ∩ π ⁻¹' (⋂ i, π '' V i)
  have hUo : IsOpen U :=
    hV₀.inter ((isOpen_iInter_of_finite fun i ↦ hopen _ (hV i)).preimage hcont)
  have hUne : U.Nonempty := by
    rcases hne with ⟨y, ⟨x₀, hx₀V₀, rfl⟩, hy_inter⟩
    exact ⟨x₀, hx₀V₀, hy_inter⟩
  obtain ⟨x, hxU, hxΩ⟩ := hΩ_dense.inter_open_nonempty U hUo hUne
  rcases hxU with ⟨hxV₀, hx_inter⟩
  have hz_ex : ∀ i : Fin d, ∃ z ∈ V i, π z = π x := by
    intro i
    exact Set.mem_iInter.mp hx_inter i
  choose z hzV hzπ using hz_ex
  have hdiag_mem : (fun _ : Fin d ↦ x) ∈
      closure (Set.range fun n : ℤ ↦ ((T_X.skewTupleHomeomorph d) ^ n) (fun _ ↦ x)) := by
    refine subset_closure ⟨0, ?_⟩
    simp
  have hz_mem_closure : z ∈
      closure (Set.range fun n : ℤ ↦ ((T_X.skewTupleHomeomorph d) ^ n) (fun _ ↦ x)) :=
    hΩ_sat x hxΩ _ hdiag_mem (funext hzπ)
  have hW_open : IsOpen (_root_.Set.univ.pi V) :=
    isOpen_set_pi _root_.Set.finite_univ fun i _ ↦ hV i
  have hz_in_W : z ∈ _root_.Set.univ.pi V := fun i _ ↦ hzV i
  obtain ⟨w, hwW, ⟨n, rfl⟩⟩ :=
    mem_closure_iff.mp hz_mem_closure (_root_.Set.univ.pi V) hW_open hz_in_W
  refine ⟨n, x, hxV₀, _root_.Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hwi := hwW i trivial
  dsimp only at hwi
  rw [skewTupleHomeomorph_zpow_apply] at hwi
  exact hwi

end CharFactor

end Homeomorph

end CharacteristicFactors

/-! ### Section 5: Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

namespace Dynamics

/-- For every irrational $\alpha \in \mathbb{R}$, the circle rotation `Dynamics.circleRotHomeomorph`
by $[\alpha] \in \mathrm{UnitAddCircle}$ is totally minimal. -/
theorem isTotallyMinimal_circleRotHomeomorph {α : ℝ} (hα : Irrational α) :
    (circleRotHomeomorph (α : UnitAddCircle)).IsTotallyMinimal := by
  intro k hk
  have hkα : Irrational ((k : ℝ) * α) := hα.natCast_mul hk.ne'
  have hpow : circleRotHomeomorph (α : UnitAddCircle) ^ k =
      circleRotHomeomorph (((k : ℝ) * α : ℝ) : UnitAddCircle) := by
    ext x
    change (circleRotHomeomorph (α : UnitAddCircle) ^ (k : ℤ)) x = _
    rw [circleRotHomeomorph_zpow_apply, circleRotHomeomorph_apply]
    congr 1
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, Int.cast_natCast]
  rw [hpow]
  exact isMinimal_circleRotAddAction hkα

/-- The identity map is a $d$-step topological characteristic factor from any homeomorphism to
itself. -/
theorem isStepTopologicalCharFactor_id {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (d : ℕ) :
    Homeomorph.IsStepTopologicalCharFactor T T id d :=
  ⟨continuous_id, Function.surjective_id, Function.Semiconj.id_left, Set.univ, dense_univ,
    IsGδ.univ, fun _ _ v hv w (hw : w = v) ↦ hw ▸ hv⟩

/-- Concrete nontrivial witness: the identity map on `UnitAddCircle` is a $d$-step topological
characteristic factor from any circle rotation `Dynamics.circleRotHomeomorph α` to itself. -/
theorem isStepTopologicalCharFactor_id_circleRot (α : UnitAddCircle) (d : ℕ) :
    Homeomorph.IsStepTopologicalCharFactor (circleRotHomeomorph α) (circleRotHomeomorph α) id d :=
  isStepTopologicalCharFactor_id (circleRotHomeomorph α) d

/-- Translation by $1$ on `ZMod 2` (`Homeomorph.addRight (1 : ZMod 2)`) is minimal. -/
theorem isMinimal_zmodTwoAddRight : (Homeomorph.addRight (1 : ZMod 2)).IsMinimal := by
  rw [Homeomorph.isMinimal_iff_forall_dense_orbit]
  intro x
  have hrange : (Set.range fun n : ℤ ↦ (Homeomorph.addRight (1 : ZMod 2) ^ n) x) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    have hcases : y = x ∨ y = x + 1 := by
      revert x y
      decide
    rcases hcases with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  rw [hrange]
  exact dense_univ

/-- Translation by $1$ on `ZMod 2` (`Homeomorph.addRight (1 : ZMod 2)`) is minimal yet **not**
totally minimal, because its square $(x \mapsto x + 1)^2 = \mathrm{id}$ fixes $0$ and $1$. -/
theorem not_isTotallyMinimal_zmodTwoAddRight :
    ¬ (Homeomorph.addRight (1 : ZMod 2)).IsTotallyMinimal := by
  intro htot
  have hsq : Homeomorph.addRight (1 : ZMod 2) ^ 2 = 1 := by
    ext x
    change (x + 1) + 1 = x
    revert x
    decide
  have hmin2 := htot 2 (by decide)
  rw [hsq, Homeomorph.isMinimal_iff_forall_closure_orbit_eq_univ] at hmin2
  have h0 : (Set.range fun n : ℤ ↦ ((1 : ZMod 2 ≃ₜ ZMod 2) ^ n) 0) = {0} := by
    ext y
    simp
  have hcl : closure ({(0 : ZMod 2)} : Set (ZMod 2)) = Set.univ := by
    simpa [h0] using hmin2 0
  rw [(isClosed_discrete ({(0 : ZMod 2)} : Set (ZMod 2))).closure_eq] at hcl
  have h1 : (1 : ZMod 2) ∈ ({(0 : ZMod 2)} : Set (ZMod 2)) := hcl.symm ▸ Set.mem_univ 1
  revert h1
  decide

/-- Translation by $1$ on `ZMod 2` (`Homeomorph.addRight (1 : ZMod 2)`) is **not** a $2$-step
topological characteristic factor over the one-point system `(Unit, id)`, because its $2$-step skew
map fixes the second coordinate. -/
theorem not_isStepTopologicalCharFactor_zmodTwoAddRight :
    ¬ Homeomorph.IsStepTopologicalCharFactor (Homeomorph.addRight (1 : ZMod 2))
      (Homeomorph.refl Unit) (fun _ ↦ ()) 2 := by
  rintro ⟨_, _, _, Ω, hΩ_dense, _, hΩ_sat⟩
  obtain ⟨x, hxΩ⟩ := hΩ_dense.nonempty
  let T : ZMod 2 ≃ₜ ZMod 2 := Homeomorph.addRight (1 : ZMod 2)
  let S : Set (Fin 2 → ZMod 2) :=
    Set.range fun n : ℤ ↦ ((T.skewTupleHomeomorph 2) ^ n) (fun _ ↦ x)
  have hdiag : (fun _ : Fin 2 ↦ x) ∈ closure S :=
    subset_closure ⟨0, by simp⟩
  let w : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then x else x + 1
  have hw_mem : w ∈ closure S :=
    hΩ_sat x hxΩ _ hdiag rfl
  rw [(isClosed_discrete S).closure_eq] at hw_mem
  rcases hw_mem with ⟨n, hn⟩
  have h1 := congrFun hn 1
  dsimp only at h1
  rw [Homeomorph.skewTupleHomeomorph_zpow_apply] at h1
  have hsq : T ^ (2 : ℤ) = 1 := by
    ext y
    change (y + 1) + 1 = y
    revert y
    decide
  have hpow : T ^ (n * (((1 : Fin 2).val : ℤ) + 1)) = 1 := by
    rw [show (((1 : Fin 2).val : ℤ) + 1) = 2 by decide, mul_comm, zpow_mul, hsq, one_zpow]
  have hfix : (T ^ (n * (((1 : Fin 2).val : ℤ) + 1))) x = x := by
    simpa using congrArg (fun f : ZMod 2 ≃ₜ ZMod 2 ↦ f x) hpow
  have hw1 : w 1 = x + 1 := by simp [w]
  exact (by decide : ∀ y : ZMod 2, y ≠ y + 1) x (hfix.symm.trans (h1.trans hw1))

end Dynamics

namespace Topology

/-- Clamping `unitInterval` ($[0, 1]$) onto $[0, 1/2]$ via $x \mapsto \min(x, 1/2)$. -/
noncomputable def clampHalf (x : unitInterval) : Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨min (x : ℝ) (1 / 2), le_min x.property.1 (by norm_num), min_le_right _ _⟩

/-- Underlying real value of `Topology.clampHalf`. -/
@[simp, norm_cast, grind =]
lemma coe_clampHalf (x : unitInterval) : (clampHalf x : ℝ) = min (x : ℝ) (1 / 2) :=
  rfl

/-- `Topology.clampHalf` is continuous. -/
theorem continuous_clampHalf : Continuous clampHalf :=
  (continuous_subtypeVal.min continuous_const).subtype_mk _

/-- `Topology.clampHalf` is surjective onto $[0, 1/2]$. -/
theorem surjective_clampHalf : Function.Surjective clampHalf := by
  intro y
  exact ⟨⟨y.val, y.property.1, y.property.2.trans (by norm_num)⟩, Subtype.ext
      (min_eq_left y.property.2)⟩

/-- The identity map on any topological space is almost one-to-one. -/
theorem isAlmostOneToOne_id {X : Type*} [TopologicalSpace X] : IsAlmostOneToOne (id : X → X) :=
  ⟨continuous_id, Function.surjective_id, Set.univ, dense_univ, IsGδ.univ,
    fun _ _ ↦ Set.preimage_id⟩

/-- Concrete nontrivial witness: the identity map on `UnitAddCircle` is almost one-to-one. -/
theorem isAlmostOneToOne_id_unitAddCircle :
    IsAlmostOneToOne (id : UnitAddCircle → UnitAddCircle) :=
  isAlmostOneToOne_id

/-- Clamping $[0, 1] \to [0, 1/2]$ (`Topology.clampHalf`) is **not** almost one-to-one, because
every dense subset intersects the open set $(1/2, 1]$ on which `clampHalf` is constant. -/
theorem not_isAlmostOneToOne_clampHalf : ¬ IsAlmostOneToOne clampHalf := by
  rintro ⟨_, _, Ω, hΩ_dense, _, hΩ_fib⟩
  let U : Set unitInterval := {x : unitInterval | (1 / 2 : ℝ) < (x : ℝ)}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_subtypeVal
  have hUne : U.Nonempty := ⟨1, show (1 / 2 : ℝ) < (1 : ℝ) by norm_num⟩
  obtain ⟨x, hxU, hxΩ⟩ := hΩ_dense.inter_open_nonempty U hUo hUne
  have hx_val : clampHalf x = ⟨1 / 2, by norm_num, le_rfl⟩ :=
    Subtype.ext (min_eq_right (le_of_lt hxU))
  let p : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  have hp_mem : p ∈ clampHalf ⁻¹' {clampHalf x} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, hx_val]
    exact Subtype.ext (by norm_num [p])
  have h1_mem : (1 : unitInterval) ∈ clampHalf ⁻¹' {clampHalf x} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff, hx_val]
    exact Subtype.ext (by norm_num)
  rw [hΩ_fib x hxΩ, Set.mem_singleton_iff] at hp_mem h1_mem
  have hval : ((p : unitInterval) : ℝ) = ((1 : unitInterval) : ℝ) :=
    congrArg Subtype.val (hp_mem.trans h1_mem.symm)
  change (3 / 4 : ℝ) = (1 : ℝ) at hval
  norm_num at hval

/-- Clamping $[0, 1] \to [0, 1/2]$ (`Topology.clampHalf`) is continuous and surjective between
compact Hausdorff spaces, yet is **not** an open map (since $(1/2, 1]$ maps to the non-open
singleton $\{1/2\}$). -/
theorem not_isOpenMap_clampHalf : ¬ IsOpenMap clampHalf := by
  intro hopen
  let U : Set unitInterval := {x : unitInterval | (1 / 2 : ℝ) < (x : ℝ)}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_subtypeVal
  have himg : clampHalf '' U = {⟨(1 / 2 : ℝ), by norm_num, le_rfl⟩} := by
    ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      exact Subtype.ext (min_eq_right (le_of_lt hxU))
    · rintro rfl
      refine ⟨1, ?_, Subtype.ext (by norm_num)⟩
      change (1 / 2 : ℝ) < (1 : ℝ)
      norm_num
  have hopen_sing : IsOpen ({⟨(1 / 2 : ℝ), by norm_num, le_rfl⟩} : Set (Set.Icc (0 : ℝ) (1 / 2))) :=
    himg ▸ hopen U hUo
  rw [Metric.isOpen_iff] at hopen_sing
  obtain ⟨r, hr_pos, hr_sub⟩ := hopen_sing ⟨(1 / 2 : ℝ), by norm_num, le_rfl⟩ rfl
  let t : ℝ := max 0 (1 / 2 - min r (1 / 2) / 2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht_lt : t < 1 / 2 := by
    refine max_lt (by norm_num) ?_
    linarith [lt_min hr_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have ht_ball : dist (⟨t, ht0, ht_lt.le⟩ : Set.Icc (0 : ℝ) (1 / 2))
      ⟨(1 / 2 : ℝ), by norm_num, le_rfl⟩ < r := by
    change |t - 1 / 2| < r
    rw [abs_of_neg (sub_neg.mpr ht_lt), neg_sub]
    have hge : 1 / 2 - min r (1 / 2) / 2 ≤ t := le_max_right _ _
    have hmin_le : min r (1 / 2) ≤ r := min_le_left _ _
    linarith
  have ht_eq :
      (⟨t, ht0, ht_lt.le⟩ : Set.Icc (0 : ℝ) (1 / 2)) = ⟨(1 / 2 : ℝ), by norm_num, le_rfl⟩ :=
    hr_sub ht_ball
  exact ht_lt.ne (congrArg Subtype.val ht_eq)

/-- By `Topology.continuous_nonemptyCompactFiberMap_iff_isOpenMap`, the Vietoris fiber map of
`Topology.clampHalf` is **not** continuous. -/
theorem not_continuous_nonemptyCompactFiberMap_clampHalf :
    ¬ Continuous (nonemptyCompactFiberMap clampHalf continuous_clampHalf surjective_clampHalf) := by
  rw [continuous_nonemptyCompactFiberMap_iff_isOpenMap]
  exact not_isOpenMap_clampHalf

end Topology

end ConcreteWitnesses

end
