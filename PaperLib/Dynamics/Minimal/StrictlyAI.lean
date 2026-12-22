module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.Minimal.ProximalDistal
public import Mathlib.Combinatorics.Hindman
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.Algebra.Semigroup
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Orbit-Distal Points, Point-Distal Flows, and Strictly Almost-Isometric Towers

This module develops orbit-distal points, point-distal flows, factor extensions, and transfinite
strictly almost-isometric (`AI`) inverse-system towers on compact uniform and metrizable spaces,
under standard Lean axioms:
1. **Orbit-distal points and point-distal flows**: almost periodicity, Ellis idempotent and
   Hindman finite-product characterizations, and equivariant continuous persistence.
2. **Factor maps and semi-openness**: nonempty interior of images of closed neighborhoods and
   preimage preservation of dense subsets on minimal compact Hausdorff group actions.
3. **Almost one-to-one and isometric extensions**: distal lifting, residual dense $G_\delta$
   singleton-fiber loci, and fiberwise metric topology compatibility.
4. **Strictly almost-isometric towers**: ordinal inverse systems and residual distality.

## Main declarations

- `MulAction.IsOrbitDistalPt`, `MulAction.IsPointDistal`, `MulAction.IsFactorMap`,
  `MulAction.IsAlmostOneToOneFactor`, `MulAction.IsIsometricFactor`,
  `MulAction.StrictlyAITower`, `MulAction.IsStrictlyAI`.
- `MulAction.isOrbitDistalPt_iff_forall_isIdempotentElem_ellisSemigroup`,
  `MulAction.isOrbitDistalPt_iff_forall_nhds_hindman_fp`,
  `MulAction.IsOrbitDistalPt.map_of_continuous`, `MulAction.IsFactorMap.dense_preimage`,
  `MulAction.IsAlmostOneToOneFactor.isGδ_unique_fiber`,
  `MulAction.IsDistalPt.of_isIsometricFactor`,
  `MulAction.IsStrictlyAI.exists_dense_isGδ_isDistalPt`, `MulAction.IsStrictlyAI.isPointDistal`.

## Source correspondence

- Literature: J. de Vries, *Elements of Topological Dynamics*, Kluwer, 1993 (Remarks IV.6.1.2,
  V.5.20.2, VI.4.17.2; Corollaries IV.3.25.2, V.5.19; Theorem VI.6.4.6); H. Furstenberg,
  *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton Univ. Press, 1981
  (Theorem 9.11); R. Ellis, *Trans. Amer. Math. Soc.* 186 (1973), 203–218.

## References

* Su Gao, Hanfeng Li, Ruiwen Li, *On the denseness of distal points*, arXiv:2607.26446 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set TopologicalSpace
open scoped Pointwise Topology Uniformity

universe u v

namespace MulAction

/-! ### 1. Orbit-Distal Points and Point-Distal Actions -/

section OrbitDistalDefs

variable (M : Type*) {X : Type*} [UniformSpace X] [SMul M X]

/-- A point $x \in X$ is *orbit-distal* under $M$ if no point $y \neq x$ in the orbit closure
$\overline{\mathcal{O}_M(x)}$ is proximal to $x$. -/
def IsOrbitDistalPt (x : X) : Prop :=
  ∀ y ∈ closure (MulAction.orbit M x), MulAction.Proximal M x y → y = x

theorem isOrbitDistalPt_def (x : X) :
    IsOrbitDistalPt M x =
      ∀ y ∈ closure (MulAction.orbit M x), MulAction.Proximal M x y → y = x := by rfl

variable {M}

@[simp, grind =]
theorem isOrbitDistalPt_iff {x : X} :
    IsOrbitDistalPt M x ↔
      ∀ y ∈ closure (MulAction.orbit M x), MulAction.Proximal M x y → y = x := by rfl

/-- Every globally distal point is orbit-distal. -/
theorem IsDistalPt.isOrbitDistalPt {x : X} (hx : IsDistalPt M x) : IsOrbitDistalPt M x :=
  fun y _ hprox ↦ (isDistalPt_iff.mp hx y hprox).symm

end OrbitDistalDefs

/-- In a minimal action, a point is orbit-distal if and only if it is globally distal. -/
theorem isOrbitDistalPt_iff_isDistalPt {M : Type*} [Monoid M] {X : Type*} [UniformSpace X]
    [MulAction M X] [MulAction.IsMinimal M X] {x : X} :
    IsOrbitDistalPt M x ↔ IsDistalPt M x :=
  ⟨fun hx ↦ isDistalPt_iff.mpr fun y hp ↦
    (hx y ((MulAction.dense_orbit M x).closure_eq.symm ▸ Set.mem_univ y) hp).symm,
    IsDistalPt.isOrbitDistalPt⟩

section PointDistalDefs

variable (M X : Type*) [UniformSpace X] [SMul M X]

/-- A topological action of $M$ on a uniform space $X$ is *point-distal* if there exists an
orbit-distal point with dense $M$-orbit in $X$. -/
def IsPointDistal : Prop := ∃ x : X, Dense (MulAction.orbit M x) ∧ IsOrbitDistalPt M x

theorem isPointDistal_def :
    IsPointDistal M X = ∃ x : X, Dense (MulAction.orbit M x) ∧ IsOrbitDistalPt M x := by rfl

variable {M X}

@[simp, grind =]
theorem isPointDistal_iff :
    IsPointDistal M X ↔ ∃ x : X, Dense (MulAction.orbit M x) ∧ IsOrbitDistalPt M x := by rfl

/-- Every point-distal space is nonempty. -/
theorem IsPointDistal.nonempty (h : IsPointDistal M X) : Nonempty X :=
  let ⟨x, _, _⟩ := isPointDistal_iff.mp h; ⟨x⟩

end PointDistalDefs

section OrbitDistalGroup

variable {G X : Type*} [Group G] [UniformSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Orbit-distality is preserved under translation by elements of an acting group. -/
theorem IsOrbitDistalPt.smul (g : G) {x : X} (hx : IsOrbitDistalPt G x) :
    IsOrbitDistalPt G (g • x) := by
  rw [isOrbitDistalPt_iff] at hx ⊢
  intro y hy hprox
  have himg : (g⁻¹ • ·) '' MulAction.orbit G (g • x) ⊆ MulAction.orbit G x := by
    rintro _ ⟨z, ⟨h, rfl⟩, rfl⟩; exact ⟨g⁻¹ * h * g, by simp [mul_smul]⟩
  have hy' : g⁻¹ • y ∈ closure (MulAction.orbit G x) :=
    closure_minimal (Set.image_subset_iff.mp (himg.trans subset_closure))
      (isClosed_closure.preimage (continuous_const_smul g⁻¹)) hy
  simpa [smul_inv_smul] using
    congrArg (g • ·) (hx (g⁻¹ • y) hy' (by simpa [inv_smul_smul] using hprox.smul g⁻¹))

end OrbitDistalGroup

section OrbitDistalCompact

variable {M X : Type*} [Monoid M] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [ContinuousConstSMul M X]

/-- Every orbit-distal point in a compact Hausdorff uniform dynamical system is almost periodic. -/
theorem IsOrbitDistalPt.isAlmostPeriodicPt {x : X} (hx : IsOrbitDistalPt M x) :
    IsAlmostPeriodicPt M x := by
  obtain ⟨y, hy_mem, hy_ap, hy_prox⟩ := auslander_ellis (M := M) x
  rwa [isOrbitDistalPt_iff.mp hx y hy_mem hy_prox] at hy_ap

/-- The orbit closure of an orbit-distal point in a compact Hausdorff uniform dynamical system is a
minimal $M$-invariant closed set. -/
theorem IsOrbitDistalPt.isMinimalSet_closure_orbit {x : X} (hx : IsOrbitDistalPt M x) :
    IsMinimalSet M (closure (MulAction.orbit M x)) :=
  hx.isAlmostPeriodicPt.isMinimalSet_closure_orbit

/-- Every point-distal monoid action on a compact Hausdorff uniform space is minimal. -/
theorem IsPointDistal.isMinimal (h : IsPointDistal M X) : MulAction.IsMinimal M X := by
  obtain ⟨x, hdense, hx⟩ := isPointDistal_iff.mp h
  have hmin : IsMinimalSet M (Set.univ : Set X) := by
    simpa [hdense.closure_eq] using hx.isMinimalSet_closure_orbit
  exact (isMinimalSet_univ_iff.mp hmin).2

/-- On a compact Hausdorff uniform space, a monoid action is point-distal if and only if it is
minimal and admits at least one distal point. -/
theorem isPointDistal_iff_isMinimal_and_exists_isDistalPt :
    IsPointDistal M X ↔ MulAction.IsMinimal M X ∧ ∃ x : X, IsDistalPt M x := by
  refine ⟨fun h ↦ ?_, fun ⟨hmin, x, hx⟩ ↦ ?_⟩
  · have hmin : MulAction.IsMinimal M X := h.isMinimal
    obtain ⟨x, _, hx⟩ := isPointDistal_iff.mp h
    exact ⟨hmin, x, isOrbitDistalPt_iff_isDistalPt.mp hx⟩
  · exact isPointDistal_iff.mpr ⟨x, MulAction.dense_orbit M x, hx.isOrbitDistalPt⟩

/-- **Ellis Idempotent Characterization of Orbit-Distality**: in a pointwise continuous monoid
action on a compact Hausdorff uniform space $X$, a point $x \in X$ is orbit-distal if and only if
every idempotent element $u \in E(X)$ of the Ellis enveloping semigroup fixes $x$. -/
theorem isOrbitDistalPt_iff_forall_isIdempotentElem_ellisSemigroup {x : X} :
    IsOrbitDistalPt M x ↔ ∀ u : EllisSemigroup M X, IsIdempotentElem u → u x = x := by
  rw [isOrbitDistalPt_iff]
  refine ⟨fun hx u hu ↦ hx (u x)
    ((closure_orbit_eq_range_ellisSemigroup (M := M) x).symm ▸ ⟨u, rfl⟩)
    (proximal_iff_exists_ellisSemigroup_eq.mpr
      ⟨u, (congrArg (fun p : EllisSemigroup M X ↦ p x) hu.eq).symm⟩), fun h y hy hprox ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := EllisSemigroup.exists_isMinimalLeftIdeal (M := M) (X := X)
  obtain ⟨u₀, hu₀L, hu₀, -⟩ := EllisSemigroup.exists_isIdempotentElem_and_right_id hL₀
  have hmin_orb : IsMinimalSet M (closure (MulAction.orbit M x)) := by
    have hminL₀ := EllisSemigroup.isMinimalSet_eval hL₀ x
    rwa [hminL₀.closure_orbit_eq ⟨u₀, hu₀L, h u₀ hu₀⟩]
  obtain ⟨L, hL, hL_eq⟩ := proximal_iff_exists_isMinimalLeftIdeal_forall_eq.mp hprox
  have himg := EllisSemigroup.eval_image_eq_of_isMinimalSet hL hmin_orb
    (subset_closure (MulAction.mem_orbit_self x))
  obtain ⟨p, hpL, hpx⟩ : ∃ p ∈ L, p x = y := by rwa [← himg] at hy
  have hLp_ideal : Semigroup.IsLeftIdeal (EllisSemigroup M X) ((· * p) '' L) := by
    refine Semigroup.isLeftIdeal_iff.mpr ⟨let ⟨r₀, hr₀⟩ := hL.nonempty; ⟨r₀ * p, r₀, hr₀, rfl⟩, ?_⟩
    rintro s _ ⟨r, hr, rfl⟩; exact ⟨s * r, hL.mul_mem s hr, mul_assoc s r p⟩
  have hLp_eq : (· * p) '' L = L :=
    hL.eq_of_subset (by rintro _ ⟨r, -, rfl⟩; exact hL.mul_mem r hpL) hLp_ideal
  let S : Set (EllisSemigroup M X) := {r | r ∈ L ∧ r * p = p}
  have hSne : S.Nonempty := by
    have hpLp : p ∈ (· * p) '' L := by rwa [hLp_eq]
    obtain ⟨r, hrL, hrp⟩ := hpLp; exact ⟨r, hrL, hrp⟩
  have hScpt : IsCompact S := ((EllisSemigroup.isClosed_of_isMinimalLeftIdeal hL).inter
    (isClosed_eq (EllisSemigroup.continuous_mul_right p) continuous_const)).isCompact
  obtain ⟨u, ⟨huL, hup⟩, huidem⟩ :=
    EllisSemigroup.exists_isIdempotentElem_of_isCompact_subsemigroup hSne hScpt
      fun r₁ hr₁ r₂ hr₂ ↦ ⟨hL.mul_mem r₁ hr₂.1, by rw [mul_assoc, hr₂.2, hr₁.2]⟩
  calc y = p x := hpx.symm
    _ = (u * p) x := by rw [hup]
    _ = u y := by rw [EllisSemigroup.mul_apply, hpx]
    _ = u x := (hL_eq u huL).symm
    _ = x := h u huidem

omit [ContinuousConstSMul M X] in
private theorem ultrafilter_extend_toEllisSemigroup_surjective :
    Surjective (Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X))) := by
  let toE := EllisSemigroup.toEllisSemigroup (M := M) (X := X)
  let Φ := Ultrafilter.extend toE
  have hcl : IsClosed (Set.range Φ) :=
    (isCompact_range (continuous_ultrafilter_extend toE)).isClosed
  have hsub : Set.range toE ⊆ Set.range Φ := by
    rintro _ ⟨m, rfl⟩
    exact ⟨pure m, ultrafilter_extend_pure toE m⟩
  have hcl_sub : closure (Set.range toE) ⊆ Set.range Φ := closure_minimal hsub hcl
  rw [(EllisSemigroup.denseRange_toEllisSemigroup (M := M) (X := X)).closure_eq] at hcl_sub
  exact Set.range_eq_univ.mp (subset_antisymm (Set.subset_univ _) hcl_sub)

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup in
private theorem ultrafilter_extend_toEllisSemigroup_mul (U V : Ultrafilter M) :
    Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) (U * V) =
      Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) U *
        Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) V := by
  let toE := EllisSemigroup.toEllisSemigroup (M := M) (X := X)
  let Φ := Ultrafilter.extend toE
  have hpure : ∀ m : M, Φ (pure m * V) = toE m * Φ V := fun m ↦ by
    rw [ultrafilter_extend_eq_iff]
    have hV : ↑(V.map toE) ≤ 𝓝 (Φ V) := ultrafilter_extend_eq_iff.mp rfl
    have hmap : ((pure m * V).map toE : Filter (EllisSemigroup M X)) =
        Filter.map (toE m * ·) ↑(V.map toE) := by
      refine Filter.ext fun s ↦ ?_
      change (∀ᶠ k in ↑(pure m * V), toE k ∈ s) ↔ ∀ᶠ k in V, toE m * toE k ∈ s
      rw [Ultrafilter.eventually_mul, Ultrafilter.coe_pure, Filter.eventually_pure]
      exact Filter.eventually_congr (Filter.Eventually.of_forall fun k ↦ by
        dsimp only [toE]; rw [EllisSemigroup.toEllisSemigroup_mul])
    rw [hmap]
    exact (Filter.map_mono hV).trans ((EllisSemigroup.continuous_toEllisSemigroup_mul m).tendsto _)
  have hcont₁ : Continuous (fun W : Ultrafilter M ↦ Φ (W * V)) :=
    (continuous_ultrafilter_extend toE).comp (Ultrafilter.continuous_mul_left V)
  have hcont₂ : Continuous (fun W : Ultrafilter M ↦ Φ W * Φ V) :=
    (EllisSemigroup.continuous_mul_right (Φ V)).comp (continuous_ultrafilter_extend toE)
  have heq : (fun W : Ultrafilter M ↦ Φ (W * V)) = fun W ↦ Φ W * Φ V :=
    denseRange_pure.equalizer hcont₁ hcont₂ (funext fun m ↦ by simp [Φ, hpure m])
  exact congrFun heq U

omit [ContinuousConstSMul M X] in
private theorem ultrafilter_map_smul_le_nhds (U : Ultrafilter M) (x : X) :
    Filter.map (fun m : M ↦ m • x) (U : Filter M) ≤
      𝓝 (Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) U x) := by
  let toE := EllisSemigroup.toEllisSemigroup (M := M) (X := X)
  have hU : ↑(U.map toE) ≤ 𝓝 (Ultrafilter.extend toE U) := ultrafilter_extend_eq_iff.mp rfl
  have hcomp : Filter.map (fun m : M ↦ m • x) (U : Filter M) =
      Filter.map (fun p : EllisSemigroup M X ↦ p x) ↑(U.map toE) := by
    rw [Ultrafilter.coe_map, Filter.map_map]
    congr 1
  rw [hcomp]
  exact (Filter.map_mono hU).trans ((EllisSemigroup.continuous_eval x).tendsto _)

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup in
/-- **Furstenberg–Hindman Finite-Product (`IP*`) Characterization of Orbit-Distality**: in a
pointwise continuous monoid action on a compact Hausdorff uniform space $X$, a point $x \in X$ is
orbit-distal if and only if for every neighborhood $W \in \mathcal{N}(x)$ and every infinite
sequence $a : \mathbb{N} \to M$, some finite subproduct $m \in \mathrm{FP}(a)$ satisfies
$m \cdot x \in W$. -/
theorem isOrbitDistalPt_iff_forall_nhds_hindman_fp {x : X} :
    IsOrbitDistalPt M x ↔
      ∀ W ∈ 𝓝 x, ∀ a : Stream' M, ∃ m : M, Hindman.FP a m ∧ m • x ∈ W := by
  rw [isOrbitDistalPt_iff_forall_isIdempotentElem_ellisSemigroup]
  constructor
  · intro hx W hW a
    obtain ⟨U, hU_idem, hU_fp⟩ := Hindman.exists_idempotent_ultrafilter_le_FP a
    have hΦ_idem : IsIdempotentElem
        (Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) U) := by
      rw [IsIdempotentElem, ← ultrafilter_extend_toEllisSemigroup_mul, hU_idem]
    have hΦx : Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X)) U x = x :=
      hx _ hΦ_idem
    have hW_mem : {m : M | m • x ∈ W} ∈ (U : Filter M) :=
      ultrafilter_map_smul_le_nhds U x (hΦx.symm ▸ hW)
    obtain ⟨m, hm_fp, hm_W⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU_fp hW_mem)
    exact ⟨m, hm_fp, hm_W⟩
  · intro h u hu
    let Φ := Ultrafilter.extend (EllisSemigroup.toEllisSemigroup (M := M) (X := X))
    let K : Set (Ultrafilter M) := Φ ⁻¹' {u}
    have hKne : K.Nonempty := by
      obtain ⟨U₀, hU₀⟩ := ultrafilter_extend_toEllisSemigroup_surjective (M := M) (X := X) u
      exact ⟨U₀, hU₀⟩
    have hKcpt : IsCompact K :=
      (isClosed_singleton.preimage (continuous_ultrafilter_extend _)).isCompact
    have hKmul : ∀ U ∈ K, ∀ V ∈ K, U * V ∈ K := fun U hU V hV ↦ by
      have hUV : Φ (U * V) = Φ U * Φ V := ultrafilter_extend_toEllisSemigroup_mul U V
      have hU' : Φ U = u := hU
      have hV' : Φ V = u := hV
      exact hUV.trans ((congrArg₂ (· * ·) hU' hV').trans hu.eq)
    obtain ⟨U, hUK, hU_idem⟩ :=
      exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left K hKne hKcpt hKmul
    have hlim_x : Filter.map (fun m : M ↦ m • x) (U : Filter M) ≤ 𝓝 x := by
      intro W hW
      by_contra hnot
      have hcompl : {m : M | m • x ∈ W}ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
      obtain ⟨a, ha⟩ := Hindman.exists_FP_of_large U hU_idem _ hcompl
      obtain ⟨m, hm_fp, hm_W⟩ := h W hW a
      exact ha m hm_fp hm_W
    have hlim_ux : Filter.map (fun m : M ↦ m • x) (U : Filter M) ≤ 𝓝 (u x) := by
      have hΦU : Φ U = u := hUK
      simpa [Φ, hΦU] using ultrafilter_map_smul_le_nhds U x
    exact tendsto_nhds_unique hlim_ux hlim_x

/-- Orbit-distality is preserved under any continuous $M$-equivariant map between compact Hausdorff
uniform spaces. -/
theorem IsOrbitDistalPt.map_of_continuous {Y : Type*} [UniformSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction M Y] [ContinuousConstSMul M Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ m : M, ∀ z : X, π (m • z) = m • π z) {x : X} (hx : IsOrbitDistalPt M x) :
    IsOrbitDistalPt M (π x) := by
  rw [isOrbitDistalPt_iff_forall_nhds_hindman_fp] at hx ⊢
  intro V hV a
  obtain ⟨m, hm_fp, hm_mem⟩ := hx (π ⁻¹' V) (hπc.continuousAt.preimage_mem_nhds hV) a
  exact ⟨m, hm_fp, by simpa [heq] using hm_mem⟩

end OrbitDistalCompact

/-! ### 2. Factor Maps and Semi-Openness -/

section FactorMap

variable (M : Type*) {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [SMul M X] [SMul M Y] [SMul M Z]

/-- A map $\pi : X \to Y$ between topological $M$-spaces is a *factor map* (homomorphism onto) if
it is continuous, surjective, and $M$-equivariant. -/
def IsFactorMap (π : X → Y) : Prop :=
  Continuous π ∧ Surjective π ∧ ∀ m : M, ∀ x : X, π (m • x) = m • π x

theorem isFactorMap_def (π : X → Y) :
    IsFactorMap M π = (Continuous π ∧ Surjective π ∧ ∀ m : M, ∀ x : X, π (m • x) = m • π x) := by
  rfl

variable {M}

@[simp, grind =]
theorem isFactorMap_iff {π : X → Y} :
    IsFactorMap M π ↔ Continuous π ∧ Surjective π ∧ ∀ m : M, ∀ x : X, π (m • x) = m • π x := by
  rfl

theorem IsFactorMap.continuous {π : X → Y} (hπ : IsFactorMap M π) : Continuous π :=
  (isFactorMap_iff.mp hπ).1

theorem IsFactorMap.surjective {π : X → Y} (hπ : IsFactorMap M π) : Surjective π :=
  (isFactorMap_iff.mp hπ).2.1

theorem IsFactorMap.map_smul {π : X → Y} (hπ : IsFactorMap M π) (m : M) (x : X) :
    π (m • x) = m • π x := (isFactorMap_iff.mp hπ).2.2 m x

/-- The identity map on a topological $M$-space is a factor map. -/
theorem IsFactorMap.id : IsFactorMap M (fun x : X ↦ x) :=
  isFactorMap_iff.mpr ⟨continuous_id, surjective_id, fun _ _ ↦ rfl⟩

/-- The composition of two $M$-factor maps is an $M$-factor map. -/
theorem IsFactorMap.comp {ρ : Y → Z} {π : X → Y} (hρ : IsFactorMap M ρ) (hπ : IsFactorMap M π) :
    IsFactorMap M (ρ ∘ π) :=
  isFactorMap_iff.mpr ⟨hρ.continuous.comp hπ.continuous, hρ.surjective.comp hπ.surjective,
    fun m x ↦ by simp [hπ.map_smul, hρ.map_smul]⟩

/-- Any factor map from a compact space onto a Hausdorff space is a topological quotient map. -/
theorem IsFactorMap.isQuotientMap [CompactSpace X] [T2Space Y] {π : X → Y}
    (hπ : IsFactorMap M π) : Topology.IsQuotientMap π :=
  hπ.continuous.isClosedMap.isQuotientMap hπ.continuous hπ.surjective

end FactorMap

/-- Minimality descends along any factor map of monoid actions. -/
theorem IsFactorMap.isMinimal {M X Y : Type*} [Monoid M] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction M X] [MulAction M Y] [MulAction.IsMinimal M X] {π : X → Y} (hπ : IsFactorMap M π) :
    MulAction.IsMinimal M Y :=
  MulAction.IsMinimal.of_surjective_equivariant (M := M) (N := M) (φ := fun m ↦ m)
    hπ.continuous hπ.surjective hπ.map_smul

section SemiOpen

variable {G X Y : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
  [MulAction G Y] [ContinuousConstSMul G Y]

/-- **Semi-Openness of Minimal Factor Maps**: for any factor map $\pi : X \to Y$ from a minimal
compact Hausdorff $G$-action onto a compact Hausdorff $G$-space and any nonempty open subset
$W \subseteq X$, there exists a closed subset $K \subseteq W$ whose image $\pi(K)$ has nonempty
interior in $Y$. -/
theorem IsFactorMap.interior_image_nonempty {π : X → Y} (hπ : IsFactorMap G π)
    {W : Set X} (hWo : IsOpen W) (hWne : W.Nonempty) :
    ∃ K ⊆ W, IsClosed K ∧ (interior (π '' K)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hWne
  obtain ⟨K, hK_nhds, hKcl, hKW⟩ := exists_mem_nhds_isClosed_subset (hWo.mem_nhds hx₀)
  refine ⟨K, hKW, hKcl, ?_⟩
  have hIntK_ne : (interior K).Nonempty := ⟨x₀, mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hcovX : (⋃ g : G, g • interior K) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨_, hmem, ⟨h, rfl⟩⟩ :=
      (MulAction.dense_orbit G x).inter_open_nonempty (interior K) isOpen_interior hIntK_ne
    exact Set.mem_iUnion.mpr ⟨h⁻¹, h • x, hmem, inv_smul_smul h x⟩
  obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ g • interior K)
    (fun g ↦ (Homeomorph.smul g).isOpenMap _ isOpen_interior) (hcovX.symm ▸ Subset.rfl)
  have hcovY : (⋃ g ∈ (F : Set G), g • (π '' K)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hπ.surjective y
    obtain ⟨g, hgF, hxg⟩ := Set.mem_iUnion₂.mp (hFcov (Set.mem_univ x))
    rcases hxg with ⟨z, hz, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨g, hgF, π z, ⟨z, interior_subset hz, rfl⟩, (hπ.map_smul g z).symm⟩
  have hπKcpt : IsCompact (π '' K) := hKcl.isCompact.image hπ.continuous
  by_contra! hEmpty
  have hnd : ∀ g ∈ (F : Set G), IsNowhereDense (g • (π '' K)) := fun g _ ↦ by
    have hcl_g : IsClosed (g • (π '' K)) := (hπKcpt.image (continuous_const_smul g)).isClosed
    rw [hcl_g.isNowhereDense_iff]
    have himg : g • (π '' K) = (Homeomorph.smul g : Y ≃ₜ Y) '' (π '' K) := rfl
    rw [himg, ← Homeomorph.image_interior, hEmpty, Set.image_empty]
  have hint_empty : interior (⋃ g ∈ (F : Set G), g • (π '' K)) = ∅ :=
    interior_biUnion_of_isClosed
      (fun g _ ↦ (hπKcpt.image (continuous_const_smul g)).isClosed) F.countable_toSet hnd
  rw [hcovY, interior_univ] at hint_empty
  exact Set.notMem_empty (π x₀) (hint_empty ▸ Set.mem_univ (π x₀))

/-- Under a factor map $\pi : X \to Y$ from a minimal compact Hausdorff $G$-action onto a compact
Hausdorff $G$-space, the preimage of every dense subset of $Y$ is dense in $X$. -/
theorem IsFactorMap.dense_preimage {π : X → Y} (hπ : IsFactorMap G π) {D : Set Y}
    (hDd : Dense D) : Dense (π ⁻¹' D) := by
  rw [dense_iff_inter_open]
  intro W hWo hWne
  obtain ⟨K, hKW, -, hIntNe⟩ := hπ.interior_image_nonempty hWo hWne
  obtain ⟨y, hyInt, hyD⟩ := hDd.inter_open_nonempty (interior (π '' K)) isOpen_interior hIntNe
  obtain ⟨x, hxK, rfl⟩ := interior_subset hyInt
  exact ⟨x, hKW hxK, hyD⟩

end SemiOpen

/-! ### 3. Almost One-to-One Factor Extensions -/

section AlmostOneToOne

/-- A factor map $\pi : X \to Y$ of $M$-spaces is an *almost one-to-one extension* if there exists
at least one point $y \in Y$ whose fiber $\pi^{-1}(y)$ is a singleton. -/
def IsAlmostOneToOneFactor (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) : Prop :=
  IsFactorMap M π ∧ ∃ y : Y, ∃! x : X, π x = y

theorem isAlmostOneToOneFactor_def (M : Type*) {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SMul M X] [SMul M Y] (π : X → Y) :
    IsAlmostOneToOneFactor M π = (IsFactorMap M π ∧ ∃ y : Y, ∃! x : X, π x = y) := by rfl

@[simp, grind =]
theorem isAlmostOneToOneFactor_iff {M X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] {π : X → Y} :
    IsAlmostOneToOneFactor M π ↔ IsFactorMap M π ∧ ∃ y : Y, ∃! x : X, π x = y := by rfl

/-- If $x \in X$ is the unique point in its fiber under a continuous $M$-equivariant map $\pi$ out
of a compact uniform space, and $\pi(x)$ is orbit-distal, then $x$ is orbit-distal. -/
theorem IsOrbitDistalPt.of_singleton_fiber {M X Y : Type*} [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] [SMul M X] [SMul M Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ m : M, ∀ z : X, π (m • z) = m • π z) {x : X}
    (huniq : ∀ z : X, π z = π x → z = x) (hy : IsOrbitDistalPt M (π x)) : IsOrbitDistalPt M x := by
  rw [isOrbitDistalPt_iff] at hy ⊢
  intro z hz hprox
  have himg : π '' MulAction.orbit M x ⊆ MulAction.orbit M (π x) := by
    rintro _ ⟨w, ⟨m, rfl⟩, rfl⟩; exact ⟨m, (heq m x).symm⟩
  exact huniq z (hy (π z) (closure_mono himg (image_closure_subset_closure_image hπc ⟨z, hz, rfl⟩))
    (hprox.map_of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hπc) heq))

/-- If $x \in X$ is the unique point in its fiber under a continuous $M$-equivariant map $\pi$ out
of a compact uniform space, and $\pi(x)$ is a distal point, then $x$ is a distal point. -/
theorem IsDistalPt.of_singleton_fiber {M X Y : Type*} [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] [SMul M X] [SMul M Y] {π : X → Y} (hπc : Continuous π)
    (heq : ∀ m : M, ∀ z : X, π (m • z) = m • π z) {x : X}
    (huniq : ∀ z : X, π z = π x → z = x) (hy : IsDistalPt M (π x)) : IsDistalPt M x :=
  isDistalPt_iff.mpr fun z hprox ↦ (huniq z (isDistalPt_iff.mp hy (π z)
    (hprox.map_of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hπc) heq)).symm
      |>.symm)

/-- For any almost one-to-one factor map $\pi : X \to Y$ from a compact metrizable space onto a
Hausdorff space, $\{y \in Y \mid \exists! x \in X,\ \pi(x) = y\}$ is a $G_\delta$ subset of $Y$. -/
theorem IsAlmostOneToOneFactor.isGδ_unique_fiber {M X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [T2Space Y] [SMul M X] [SMul M Y]
    {π : X → Y} (hπ : IsAlmostOneToOneFactor M π) : IsGδ {y : Y | ∃! x : X, π x = y} := by
  obtain ⟨hfac, -⟩ := isAlmostOneToOneFactor_iff.mp hπ
  let ms : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let K : ℕ → Set (X × X) := fun n ↦
    {p : X × X | (1 : ℝ) / (n + 1 : ℝ) ≤ @dist X ms.toDist p.1 p.2 ∧ π p.1 = π p.2}
  have hKcl : ∀ n : ℕ, IsClosed (K n) := fun n ↦
    (isClosed_le continuous_const (@continuous_dist X ms.toPseudoMetricSpace)).inter
      (isClosed_eq (hfac.continuous.comp continuous_fst) (hfac.continuous.comp continuous_snd))
  let U : ℕ → Set Y := fun n ↦ ((fun p : X × X ↦ π p.1) '' K n)ᶜ
  have hUo : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    (((hKcl n).isCompact.image (hfac.continuous.comp continuous_fst)).isClosed).isOpen_compl
  have heq_set : {y : Y | ∃! x : X, π x = y} = ⋂ n : ℕ, U n := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, U, K, Set.mem_compl_iff, Set.mem_image,
      Prod.exists]
    refine ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨x₀, rfl, huniq⟩ n ⟨x₁, x₂, ⟨hle, hπ₁₂⟩, hπ₁₀⟩
      have hd0 : @dist X ms.toDist x₁ x₂ = 0 := by
        rw [huniq x₁ hπ₁₀, huniq x₂ (hπ₁₂.symm.trans hπ₁₀), @dist_self X ms.toPseudoMetricSpace x₀]
      have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith
    · obtain ⟨x₀, rfl⟩ := hfac.surjective y
      refine ⟨x₀, rfl, fun x₁ hx₁ ↦ by_contra fun hne ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((@dist_pos X ms x₁ x₀).mpr hne)
      exact h n ⟨x₁, x₀, ⟨hn.le, hx₁⟩, hx₁⟩
  exact heq_set ▸ IsGδ.iInter_of_isOpen hUo

/-- On a minimal group action, the singleton-fiber locus of an almost one-to-one factor map is
dense in the codomain. -/
theorem IsAlmostOneToOneFactor.dense_unique_fiber {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction.IsMinimal G X] [MulAction G Y]
    {π : X → Y} (hπ : IsAlmostOneToOneFactor G π) : Dense {y : Y | ∃! x : X, π x = y} := by
  obtain ⟨hfac, _, x₀, rfl, huniq₀⟩ := isAlmostOneToOneFactor_iff.mp hπ
  have hminY : MulAction.IsMinimal G Y := hfac.isMinimal
  refine (MulAction.dense_orbit G (π x₀)).mono ?_
  rintro _ ⟨g, rfl⟩
  refine ⟨g • x₀, hfac.map_smul g x₀, fun z (hz : π z = g • π x₀) ↦ ?_⟩
  have hgz : π (g⁻¹ • z) = π x₀ := by rw [hfac.map_smul, hz, inv_smul_smul]
  simpa [smul_inv_smul] using congrArg (g • ·) (huniq₀ (g⁻¹ • z) hgz)

private theorem preimage_unique_fiber_eq {X Y : Type*} (π : X → Y) :
    {x : X | ∀ x' : X, π x' = π x → x' = x} = π ⁻¹' {y : Y | ∃! x : X, π x = y} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun hx ↦ ⟨x, rfl, hx⟩, ?_⟩
  rintro ⟨x₀, -, huniq⟩ x' hx'
  exact (huniq x' hx').trans (huniq x rfl).symm

/-- For an almost one-to-one factor map $\pi : X \to Y$ from a compact metrizable space onto a
Hausdorff space, $\{x \in X \mid \forall x' \in X,\ \pi(x') = \pi(x) \to x' = x\}$ is $G_\delta$. -/
theorem IsAlmostOneToOneFactor.isGδ_singleton_fiber_dom {M X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace Y] [T2Space Y] [SMul M X] [SMul M Y]
    {π : X → Y} (hπ : IsAlmostOneToOneFactor M π) :
    IsGδ {x : X | ∀ x' : X, π x' = π x → x' = x} :=
  preimage_unique_fiber_eq π ▸
    hπ.isGδ_unique_fiber.preimage (isAlmostOneToOneFactor_iff.mp hπ).1.continuous

/-- For an almost one-to-one factor map $\pi : X \to Y$ between minimal compact metrizable and
compact Hausdorff group actions, the domain singleton-fiber locus is dense in $X$. -/
theorem IsAlmostOneToOneFactor.dense_singleton_fiber_dom {G X Y : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    [MulAction G Y] [ContinuousConstSMul G Y]
    {π : X → Y} (hπ : IsAlmostOneToOneFactor G π) :
    Dense {x : X | ∀ x' : X, π x' = π x → x' = x} :=
  preimage_unique_fiber_eq π ▸
    (isAlmostOneToOneFactor_iff.mp hπ).1.dense_preimage hπ.dense_unique_fiber

end AlmostOneToOne

/-! ### 4. Isometric Factor Extensions -/

section IsometricFactor

/-- A factor map $\pi : X \to Y$ of $M$-spaces is an *isometric extension* if the fibered product
$X \times_Y X = \{(x_1, x_2) \in X \times X \mid \pi(x_1) = \pi(x_2)\}$ admits a continuous,
$M$-invariant function $d : X \times_Y X \to \mathbb{R}$ restricting to a metric on each fiber. -/
def IsIsometricFactor (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) : Prop :=
  IsFactorMap M π ∧ ∃ d : {p : X × X // π p.1 = π p.2} → ℝ,
    Continuous d ∧ (∀ p, 0 ≤ d p) ∧ (∀ x : X, d ⟨(x, x), rfl⟩ = 0) ∧
    (∀ p, d p = 0 → p.val.1 = p.val.2) ∧ (∀ p, d ⟨(p.val.2, p.val.1), p.property.symm⟩ = d p) ∧
    (∀ x₁ x₂ x₃ (h₁₂ : π x₁ = π x₂) (h₂₃ : π x₂ = π x₃),
      d ⟨(x₁, x₃), h₁₂.trans h₂₃⟩ ≤ d ⟨(x₁, x₂), h₁₂⟩ + d ⟨(x₂, x₃), h₂₃⟩) ∧
    (∀ (m : M) (x₁ x₂ : X) (h : π x₁ = π x₂) (hm : π (m • x₁) = π (m • x₂)),
      d ⟨(m • x₁, m • x₂), hm⟩ = d ⟨(x₁, x₂), h⟩)

theorem isIsometricFactor_def (M : Type*) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] (π : X → Y) :
    IsIsometricFactor M π = (IsFactorMap M π ∧ ∃ d : {p : X × X // π p.1 = π p.2} → ℝ,
      Continuous d ∧ (∀ p, 0 ≤ d p) ∧ (∀ x : X, d ⟨(x, x), rfl⟩ = 0) ∧
      (∀ p, d p = 0 → p.val.1 = p.val.2) ∧ (∀ p, d ⟨(p.val.2, p.val.1), p.property.symm⟩ = d p) ∧
      (∀ x₁ x₂ x₃ (h₁₂ : π x₁ = π x₂) (h₂₃ : π x₂ = π x₃),
        d ⟨(x₁, x₃), h₁₂.trans h₂₃⟩ ≤ d ⟨(x₁, x₂), h₁₂⟩ + d ⟨(x₂, x₃), h₂₃⟩) ∧
      (∀ (m : M) (x₁ x₂ : X) (h : π x₁ = π x₂) (hm : π (m • x₁) = π (m • x₂)),
        d ⟨(m • x₁, m • x₂), hm⟩ = d ⟨(x₁, x₂), h⟩)) := by rfl

@[simp, grind =]
theorem isIsometricFactor_iff {M X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SMul M X] [SMul M Y] {π : X → Y} :
    IsIsometricFactor M π ↔ IsFactorMap M π ∧ ∃ d : {p : X × X // π p.1 = π p.2} → ℝ,
      Continuous d ∧ (∀ p, 0 ≤ d p) ∧ (∀ x : X, d ⟨(x, x), rfl⟩ = 0) ∧
      (∀ p, d p = 0 → p.val.1 = p.val.2) ∧ (∀ p, d ⟨(p.val.2, p.val.1), p.property.symm⟩ = d p) ∧
      (∀ x₁ x₂ x₃ (h₁₂ : π x₁ = π x₂) (h₂₃ : π x₂ = π x₃),
        d ⟨(x₁, x₃), h₁₂.trans h₂₃⟩ ≤ d ⟨(x₁, x₂), h₁₂⟩ + d ⟨(x₂, x₃), h₂₃⟩) ∧
      (∀ (m : M) (x₁ x₂ : X) (h : π x₁ = π x₂) (hm : π (m • x₁) = π (m • x₂)),
        d ⟨(m • x₁, m • x₂), hm⟩ = d ⟨(x₁, x₂), h⟩) := by rfl

private structure FiberCopy {X Y : Type*} (π : X → Y) (y : Y) where
  val : {x : X // π x = y}

/-- **Fiberwise Metric Topology Compatibility**: on any compact space $X$ mapped continuously into a
Hausdorff space $Y$, any continuous fiberwise metric $d$ on $X \times_Y X$ induces the exact
subspace topology on every fiber $\pi^{-1}(y)$. -/
theorem isOpen_subtype_fiber_iff_of_fiberMetric {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] {π : X → Y} (hπc : Continuous π)
    {d : {p : X × X // π p.1 = π p.2} → ℝ} (hd_cont : Continuous d)
    (hd_refl : ∀ x : X, d ⟨(x, x), rfl⟩ = 0) (hd_eq : ∀ p, d p = 0 → p.val.1 = p.val.2)
    (hd_symm : ∀ p, d ⟨(p.val.2, p.val.1), p.property.symm⟩ = d p)
    (hd_tri : ∀ x₁ x₂ x₃ (h₁₂ : π x₁ = π x₂) (h₂₃ : π x₂ = π x₃),
      d ⟨(x₁, x₃), h₁₂.trans h₂₃⟩ ≤ d ⟨(x₁, x₂), h₁₂⟩ + d ⟨(x₂, x₃), h₂₃⟩)
    (y : Y) (s : Set {x : X // π x = y}) :
    IsOpen s ↔ ∀ x ∈ s, ∃ r > 0, ∀ z : {x : X // π x = y},
      d ⟨(z.val, x.val), z.property.trans x.property.symm⟩ < r → z ∈ s := by
  have hfib_cpt : CompactSpace {x : X // π x = y} :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπc).isCompact
  let ms : MetricSpace (FiberCopy π y) :=
    { dist a b := d ⟨(a.val.val, b.val.val), a.val.property.trans b.val.property.symm⟩
      dist_self a := hd_refl a.val.val
      dist_comm a b := by simpa using (hd_symm ⟨(a.val.val, b.val.val), _⟩).symm
      dist_triangle a b c := hd_tri a.val.val b.val.val c.val.val _ _
      eq_of_dist_eq_zero {a b} h := by
        cases a; cases b; exact congrArg FiberCopy.mk (Subtype.ext (hd_eq _ h)) }
  let e : {x : X // π x = y} ≃ FiberCopy π y :=
    ⟨FiberCopy.mk, FiberCopy.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he_cont : Continuous e := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmap_cont : Continuous (fun z : {x : X // π x = y} ↦
        (⟨(z.val, x₀.val), z.property.trans x₀.property.symm⟩ : {p : X × X // π p.1 = π p.2})) :=
      Continuous.subtype_mk (continuous_subtypeVal.prodMk continuous_const) _
    have hd₀ : d ⟨(x₀.val, x₀.val), x₀.property.trans x₀.property.symm⟩ < ε := by
        simpa [hd_refl x₀.val] using hε
    exact ((hd_cont.comp hmap_cont).isOpen_preimage (Set.Iio ε) isOpen_Iio).mem_nhds hd₀
  let homeo : {x : X // π x = y} ≃ₜ FiberCopy π y := he_cont.homeoOfEquivCompactToT2
  rw [← homeo.isOpen_image, @Metric.isOpen_iff (FiberCopy π y) ms.toPseudoMetricSpace]
  refine ⟨fun h x hx ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hball⟩ := h (homeo x) ⟨x, hx, rfl⟩
    exact ⟨r, hr, fun z hz ↦ homeo.injective.mem_set_image.mp (hball hz)⟩
  · rintro h ⟨x⟩ ⟨x', hx', hxeq⟩
    obtain rfl : x' = x := congrArg FiberCopy.val hxeq
    obtain ⟨r, hr, hball⟩ := h x' hx'
    exact ⟨r, hr, fun ⟨z⟩ hz ↦ ⟨z, hball z hz, rfl⟩⟩

/-- Every isometric factor map $\pi : X \to Y$ from a compact space onto a Hausdorff space admits a
continuous $M$-invariant fiberwise metric inducing the subspace topology on every fiber. -/
theorem IsIsometricFactor.exists_fiberMetric_isOpen_iff {M X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [SMul M X] [SMul M Y] {π : X → Y}
    (hπ : IsIsometricFactor M π) :
    ∃ d : {p : X × X // π p.1 = π p.2} → ℝ, Continuous d ∧
      (∀ (m : M) (x₁ x₂ : X) (h : π x₁ = π x₂) (hm : π (m • x₁) = π (m • x₂)),
        d ⟨(m • x₁, m • x₂), hm⟩ = d ⟨(x₁, x₂), h⟩) ∧
      ∀ (y : Y) (s : Set {x : X // π x = y}), IsOpen s ↔ ∀ x ∈ s, ∃ r > 0,
        ∀ z : {x : X // π x = y}, d ⟨(z.val, x.val), z.property.trans x.property.symm⟩ < r →
            z ∈ s := by
  obtain ⟨hfac, d, hd_cont, -, hd_refl, hd_eq, hd_symm, hd_tri, hd_inv⟩ :=
    isIsometricFactor_iff.mp hπ
  exact ⟨d, hd_cont, hd_inv,
    isOpen_subtype_fiber_iff_of_fiberMetric hfac.continuous hd_cont hd_refl hd_eq hd_symm hd_tri⟩

/-- **Lifting of Distal Points across Isometric Extensions**: if $\pi : X \to Y$ is an isometric
factor map of monoid actions from a compact uniform space into a Hausdorff uniform space, and
$\pi(x)$ is a distal point in $Y$, then $x$ is a distal point in $X$. -/
theorem IsDistalPt.of_isIsometricFactor {M X Y : Type*} [Monoid M] [UniformSpace X] [CompactSpace X]
    [UniformSpace Y] [T2Space Y] [MulAction M X] [MulAction M Y] {π : X → Y}
    (hπ : IsIsometricFactor M π) {x : X} (hy : IsDistalPt M (π x)) : IsDistalPt M x := by
  obtain ⟨hfac, d, hd_cont, -, hd_refl, hd_eq, -, -, hd_inv⟩ := isIsometricFactor_iff.mp hπ
  rw [isDistalPt_iff] at hy ⊢
  intro x' hprox
  have hfib : π x = π x' := hy (π x') (hprox.map_of_uniformContinuous
    (CompactSpace.uniformContinuous_of_continuous hfac.continuous) hfac.map_smul)
  obtain ⟨z, hz⟩ := proximal_iff_exists_mem_closure_orbit_diagonal.mp hprox
  let F : Set (X × X) := {p : X × X | π p.1 = π p.2}
  have hFcl : IsClosed F :=
    isClosed_eq (hfac.continuous.comp continuous_fst) (hfac.continuous.comp continuous_snd)
  let c : ℝ := d ⟨(x, x'), hfib⟩
  have hCcl : IsClosed (Subtype.val '' {q : F | d q = c}) :=
    hFcl.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_eq hd_cont continuous_const)
  have horb_sub : MulAction.orbit M (x, x') ⊆ Subtype.val '' {q : F | d q = c} := by
    rintro _ ⟨m, rfl⟩
    have hm : π (m • x) = π (m • x') := by rw [hfac.map_smul, hfac.map_smul, hfib]
    exact ⟨⟨(m • x, m • x'), hm⟩, hd_inv m x x' hfib hm, rfl⟩
  obtain ⟨⟨_, hzz⟩, hdz, hval⟩ := closure_minimal horb_sub hCcl hz
  cases hval
  exact hd_eq ⟨(x, x'), hfib⟩ (by simpa [hd_refl z] using hdz.symm)

end IsometricFactor

/-! ### 5. Transfinite Strictly Almost-Isometric Towers -/

/-- A transfinite *strictly almost-isometric (`AI`) tower* for a minimal action of a group $G$ on a
uniform space $X$ is an ordinal-indexed inverse system $(X_\beta)_{\beta \le \alpha}$ of compact
metrizable minimal $G$-spaces starting at a one-point space $X_0$, with almost one-to-one or
isometric successor steps, inverse-limit bijectivity at limit ordinals, and top stage $X_\alpha$
$G$-equivariantly homeomorphic to $X$. -/
structure StrictlyAITower (G : Type*) (X : Type u) [Group G] [UniformSpace X] [MulAction G X] where
  /-- Ordinal height of the inverse tower. -/
  α : Ordinal.{0}
  /-- Underlying carrier space at each ordinal stage $i \le \alpha$. -/
  space : Set.Iic α → Type u
  /-- Uniform structure on each stage space. -/
  instUniform : ∀ i, UniformSpace (space i)
  /-- Compactness of each stage space. -/
  instCompact : ∀ i, CompactSpace (space i)
  /-- Metrizability of each stage space. -/
  instMetrizable : ∀ i, MetrizableSpace (space i)
  /-- Group action of $G$ on each stage space. -/
  instAction : ∀ i, MulAction G (space i)
  /-- Continuity of each group element translation on each stage space. -/
  instContSMul : ∀ i, ContinuousConstSMul G (space i)
  /-- Minimality of the $G$-action on each stage space. -/
  instMinimal : ∀ i, MulAction.IsMinimal G (space i)
  /-- Bonding factor maps $X_j \to X_i$ for $i \le j \le \alpha$. -/
  proj : ∀ ⦃i j : Set.Iic α⦄, i ≤ j → space j → space i
  /-- Every bonding map is a $G$-factor map. -/
  isFactorMap_proj : ∀ ⦃i j : Set.Iic α⦄ (hij : i ≤ j), IsFactorMap G (proj hij)
  /-- Reflexivity of bonding maps. -/
  proj_refl : ∀ (i : Set.Iic α) (x : space i), proj (le_refl i) x = x
  /-- Functoriality of bonding maps under composition. -/
  proj_comp : ∀ ⦃i j k : Set.Iic α⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : space k),
    proj hij (proj hjk x) = proj (hij.trans hjk) x
  /-- Dichotomy at successor stages: every step $X_{\beta+1} \to X_\beta$ is almost one-to-one or
  isometric. -/
  step : ∀ (β : Ordinal.{0}) (hβ : β < α),
    IsAlmostOneToOneFactor G (proj (show (⟨β, hβ.le⟩ : Set.Iic α) ≤
      ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β)) ∨
    IsIsometricFactor G (proj (show (⟨β, hβ.le⟩ : Set.Iic α) ≤
      ⟨Order.succ β, Order.succ_le_of_lt hβ⟩ from Order.le_succ β))
  /-- Inverse-limit bijectivity at limit ordinals $\beta \le \alpha$. -/
  limit_bijective : ∀ (β : Ordinal.{0}) (hβ : β ≤ α), Order.IsSuccLimit β →
    Bijective (fun (x : space ⟨β, hβ⟩) ↦
      (⟨fun (γ : Set.Iio β) ↦
          proj (show (⟨γ.val, γ.property.le.trans hβ⟩ : Set.Iic α) ≤ ⟨β, hβ⟩ from γ.property.le) x,
        fun ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂) ↦ proj_comp
          (show (⟨γ₁.val, γ₁.property.le.trans hβ⟩ : Set.Iic α) ≤
              ⟨γ₂.val, γ₂.property.le.trans hβ⟩ from h₁₂)
          (show (⟨γ₂.val, γ₂.property.le.trans hβ⟩ : Set.Iic α) ≤ ⟨β, hβ⟩ from γ₂.property.le) x⟩ :
        {f : ∀ γ : Set.Iio β, space ⟨γ.val, γ.property.le.trans hβ⟩ //
          ∀ ⦃γ₁ γ₂ : Set.Iio β⦄ (h₁₂ : γ₁ ≤ γ₂),
            proj (show (⟨γ₁.val, γ₁.property.le.trans hβ⟩ : Set.Iic α) ≤
              ⟨γ₂.val, γ₂.property.le.trans hβ⟩ from h₁₂) (f γ₂) = f γ₁}))
  /-- Base stage $X_0$ is nonempty. -/
  nonempty_zero : Nonempty (space ⟨0, Set.mem_Iic.mpr zero_le⟩)
  /-- Base stage $X_0$ is a subsingleton (hence a single point). -/
  subsingleton_zero : Subsingleton (space ⟨0, Set.mem_Iic.mpr zero_le⟩)
  /-- Homeomorphism from the top stage $X_\alpha$ onto $X$. -/
  topHomeomorph : space ⟨α, Set.mem_Iic.mpr le_rfl⟩ ≃ₜ X
  /-- $G$-equivariance of the top-stage homeomorphism. -/
  topHomeomorph_smul : ∀ (g : G) (z : space ⟨α, Set.mem_Iic.mpr le_rfl⟩),
    topHomeomorph (g • z) = g • topHomeomorph z

section TowerInstances

variable {G : Type*} {X : Type u} [Group G] [UniformSpace X] [MulAction G X]
  (T : StrictlyAITower G X) (i : Set.Iic T.α)

/-- Uniform space instance on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instUniformSpaceStage : UniformSpace (T.space i) := T.instUniform i

/-- Compact space instance on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instCompactSpaceStage : CompactSpace (T.space i) := T.instCompact i

/-- Metrizability instance on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instMetrizableSpaceStage : MetrizableSpace (T.space i) :=
  T.instMetrizable i

/-- Group action instance on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instMulActionStage : MulAction G (T.space i) := T.instAction i

/-- Continuous constant scalar multiplication on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instContinuousConstSMulStage : ContinuousConstSMul G (T.space i) :=
  T.instContSMul i

/-- Minimality instance on each stage of a `StrictlyAITower`. -/
instance StrictlyAITower.instIsMinimalStage : MulAction.IsMinimal G (T.space i) := T.instMinimal i

end TowerInstances

/-- A group action of $G$ on a uniform space $X$ is *strictly almost-isometric (`AI`)* if it admits
a transfinite `StrictlyAITower`. -/
def IsStrictlyAI (G : Type*) (X : Type u) [Group G] [UniformSpace X] [MulAction G X] : Prop :=
  Nonempty (StrictlyAITower G X)

theorem isStrictlyAI_def (G : Type*) (X : Type u) [Group G] [UniformSpace X] [MulAction G X] :
    IsStrictlyAI G X = Nonempty (StrictlyAITower G X) := by rfl

@[simp, grind =]
theorem isStrictlyAI_iff {G : Type*} {X : Type u} [Group G] [UniformSpace X] [MulAction G X] :
    IsStrictlyAI G X ↔ Nonempty (StrictlyAITower G X) := by rfl

private theorem StrictlyAITower.exists_dense_isGδ_stage {G : Type*} {X : Type u} [Group G]
    [UniformSpace X] [MulAction G X] (T : StrictlyAITower G X) (β : Ordinal.{0}) :
    ∀ hβ : β ≤ T.α, ∃ D : Set (T.space ⟨β, hβ⟩),
      IsGδ D ∧ Dense D ∧ ∀ z ∈ D, IsDistalPt G z := by
  refine SuccOrder.limitRecOn β ?_ ?_ ?_
  · intro β₀ hmin hβ
    have hbot : β₀ = 0 := by simpa using IsMin.eq_bot hmin
    subst hbot
    have hsub : Subsingleton (T.space ⟨0, hβ⟩) := T.subsingleton_zero
    exact ⟨Set.univ, IsGδ.univ, dense_univ, fun z _ ↦ isDistalPt_iff.mpr fun w _ ↦
      Subsingleton.elim z w⟩
  · intro γ _ ih hsucc
    have hγ_lt : γ < T.α := (Order.lt_succ γ).trans_le hsucc
    obtain ⟨Dγ, hDγ_Gδ, hDγ_dense, hDγ_dist⟩ := ih hγ_lt.le
    let p := T.proj
      (show (⟨γ, hγ_lt.le⟩ : Set.Iic T.α) ≤ ⟨Order.succ γ, hsucc⟩ from Order.le_succ γ)
    have hp : IsFactorMap G p := T.isFactorMap_proj _
    have hpre_Gδ : IsGδ (p ⁻¹' Dγ) := hDγ_Gδ.preimage hp.continuous
    have hpre_dense : Dense (p ⁻¹' Dγ) := hp.dense_preimage hDγ_dense
    rcases T.step γ hγ_lt with halm | hiso
    · let S : Set (T.space ⟨Order.succ γ, hsucc⟩) := {z | ∀ z', p z' = p z → z' = z}
      have hSGδ : IsGδ S := halm.isGδ_singleton_fiber_dom
      have hSdense : Dense S := halm.dense_singleton_fiber_dom
      refine ⟨p ⁻¹' Dγ ∩ S, hpre_Gδ.inter hSGδ,
        hpre_dense.inter_of_Gδ hpre_Gδ hSGδ hSdense, fun z ⟨hzD, hzS⟩ ↦ ?_⟩
      exact IsDistalPt.of_singleton_fiber hp.continuous hp.map_smul hzS (hDγ_dist (p z) hzD)
    · exact ⟨p ⁻¹' Dγ, hpre_Gδ, hpre_dense,
        fun z hzD ↦ IsDistalPt.of_isIsometricFactor hiso (hDγ_dist (p z) hzD)⟩
  · intro δ hlim ih hδ
    let Z := T.space ⟨δ, hδ⟩
    let O : Set (Z × Z) := (Set.diagonal Z)ᶜ
    have hO_lindelof : IsLindelof O := HereditarilyLindelofSpace.isLindelof O
    let p : ∀ γ : Set.Iio δ, Z → T.space ⟨γ.val, γ.property.le.trans hδ⟩ := fun γ ↦
      T.proj (show (⟨γ.val, γ.property.le.trans hδ⟩ : Set.Iic T.α) ≤ ⟨δ, hδ⟩ from γ.property.le)
    let U : Set.Iio δ → Set (Z × Z) := fun γ ↦ {q : Z × Z | p γ q.1 ≠ p γ q.2}
    have hUo : ∀ γ : Set.Iio δ, IsOpen (U γ) := fun γ ↦
      isOpen_ne_fun ((T.isFactorMap_proj _).continuous.comp continuous_fst)
        ((T.isFactorMap_proj _).continuous.comp continuous_snd)
    have hO_cov : O ⊆ ⋃ γ : Set.Iio δ, U γ := by
      rintro ⟨z₁, z₂⟩ hz
      by_contra hnot
      simp only [Set.mem_iUnion, U, Set.mem_ofPred_eq, not_exists, Classical.not_not] at hnot
      exact hz ((T.limit_bijective δ hδ hlim).injective (Subtype.ext (funext fun γ ↦ hnot γ)))
    obtain ⟨C, hC_count, hC_cov⟩ := hO_lindelof.elim_countable_subcover U hUo hO_cov
    choose D_fn hD_Gδ hD_dense hD_dist using fun γ : Set.Iio δ ↦ ih γ.val γ.property
        (γ.property.le.trans hδ)
    let D : Set Z := ⋂ γ ∈ C, (p γ) ⁻¹' D_fn γ
    have hpre_Gδ : ∀ γ : Set.Iio δ, IsGδ ((p γ) ⁻¹' D_fn γ) := fun γ ↦
      (hD_Gδ γ).preimage (T.isFactorMap_proj _).continuous
    have hpre_dense : ∀ γ : Set.Iio δ, Dense ((p γ) ⁻¹' D_fn γ) := fun γ ↦
      (T.isFactorMap_proj _).dense_preimage (hD_dense γ)
    have hD_isGδ : IsGδ D := IsGδ.biInter hC_count fun γ _ ↦ hpre_Gδ γ
    have hD_isDense : Dense D :=
      dense_biInter_of_Gδ (fun γ _ ↦ hpre_Gδ γ) hC_count (fun γ _ ↦ hpre_dense γ)
    refine ⟨D, hD_isGδ, hD_isDense, fun z hz ↦ isDistalPt_iff.mpr fun w hprox ↦ ?_⟩
    by_contra hzw
    obtain ⟨γ, hγC, hγ_ne⟩ := Set.mem_iUnion₂.mp (hC_cov (show (z, w) ∈ O from hzw))
    have hz_γ : p γ z ∈ D_fn γ := Set.mem_iInter₂.mp hz γ hγC
    have hpγ : IsFactorMap G (p γ) := T.isFactorMap_proj _
    have hprox_γ : Proximal G (p γ z) (p γ w) :=
      hprox.map_of_uniformContinuous (CompactSpace.uniformContinuous_of_continuous hpγ.continuous)
        hpγ.map_smul
    exact hγ_ne (isDistalPt_iff.mp (hD_dist γ (p γ z) hz_γ) (p γ w) hprox_γ)

/-- **Ellis Residual Distality Theorem**: for any strictly almost-isometric group action of $G$ on
a uniform space $X$, the distal locus $\{x \in X \mid \mathrm{IsDistalPt}\, G\, x\}$ contains a
dense $G_\delta$ subset of $X$. -/
theorem IsStrictlyAI.exists_dense_isGδ_isDistalPt {G : Type*} {X : Type u} [Group G]
    [UniformSpace X] [MulAction G X] (h : IsStrictlyAI G X) :
    ∃ D : Set X, IsGδ D ∧ Dense D ∧ ∀ x ∈ D, IsDistalPt G x := by
  obtain ⟨T⟩ := isStrictlyAI_iff.mp h
  obtain ⟨D₀, hD₀_Gδ, hD₀_dense, hD₀_dist⟩ := T.exists_dense_isGδ_stage T.α le_rfl
  let e := T.topHomeomorph
  have hXcpt : CompactSpace X := e.compactSpace
  have he_symm_smul : ∀ (g : G) (x : X), e.symm (g • x) = g • e.symm x := fun g x ↦
    e.injective (by
      rw [e.apply_symm_apply]
      exact (T.topHomeomorph_smul g (e.symm x)).trans (congrArg (g • ·) (e.apply_symm_apply x))
        |>.symm)
  refine ⟨e.symm ⁻¹' D₀, hD₀_Gδ.preimage e.symm.continuous,
    hD₀_dense.preimage e.symm.isOpenMap, fun x hx ↦ ?_⟩
  rw [isDistalPt_iff]
  intro y hprox
  have hprox₀ : Proximal G (e.symm x) (e.symm y) :=
    hprox.map_of_uniformContinuous
      (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) he_symm_smul
  exact e.symm.injective (isDistalPt_iff.mp (hD₀_dist (e.symm x) hx) (e.symm y) hprox₀)

/-- Every strictly almost-isometric group action possesses at least one distal point. -/
theorem IsStrictlyAI.exists_isDistalPt {G : Type*} {X : Type u} [Group G] [UniformSpace X]
    [MulAction G X] (h : IsStrictlyAI G X) :
    ∃ x : X, IsDistalPt G x := by
  obtain ⟨T⟩ := isStrictlyAI_iff.mp h
  obtain ⟨z₀⟩ := T.nonempty_zero
  obtain ⟨z_top, -⟩ :=
    (T.isFactorMap_proj (Subtype.mk_le_mk.mpr (zero_le (a := T.α)))).surjective z₀
  have hneX : Nonempty X := ⟨T.topHomeomorph z_top⟩
  obtain ⟨D, -, hD_dense, hD_dist⟩ := h.exists_dense_isGδ_isDistalPt
  obtain ⟨x, hx⟩ := hD_dense.nonempty
  exact ⟨x, hD_dist x hx⟩

/-- Every strictly almost-isometric group action is minimal and point-distal. -/
theorem IsStrictlyAI.isPointDistal {G : Type*} {X : Type u} [Group G] [UniformSpace X]
    [MulAction G X] (h : IsStrictlyAI G X) :
    IsPointDistal G X := by
  obtain ⟨x, hx⟩ := h.exists_isDistalPt
  obtain ⟨T⟩ := isStrictlyAI_iff.mp h
  have hminX : MulAction.IsMinimal G X :=
    MulAction.IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := fun g ↦ g)
      T.topHomeomorph.continuous T.topHomeomorph.surjective T.topHomeomorph_smul
  exact isPointDistal_iff.mpr ⟨x, MulAction.dense_orbit G x, hx.isOrbitDistalPt⟩

end MulAction
