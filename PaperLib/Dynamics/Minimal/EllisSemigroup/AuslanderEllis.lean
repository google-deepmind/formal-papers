module

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Dynamics.Minimal.Gottschalk
public import PaperLib.Dynamics.Minimal.ProximalDistal

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unique Minimal Sets for Proximal Actions, Auslander–Ellis, and Distal Partition

This module builds on `PaperLib.Dynamics.Minimal.EllisSemigroup.Basic`, `Gottschalk`, and
`ProximalDistal` to establish:
1. Minimal-set characterizations and uniqueness for proximal compact Hausdorff actions, including
   the diagonal characterization of minimal subsets of $X \times X$.
2. Minimal sets as evaluation images $L(x)$ of minimal left ideals $L \subseteq E(M, X)$,
   enveloping criteria for proximality (element and minimal-left-ideal forms), the Auslander–Ellis
   theorem (`MulAction.auslander_ellis`, `AddAction.auslander_ellis`), and Ellis's distal
   idempotent rigidity and minimal-set partition theorem
   (`MulAction.isMinimalSet_closure_orbit_of_isDistal`,
   `MulAction.sUnion_isMinimalSet_eq_univ_of_isDistal`).
3. Concrete idempotent and minimal-left-ideal separation witnesses via $x \mapsto x^2$ on
   $[0, 1/2] \subseteq \mathbb{R}$, together with `[Nontrivial]` existential witnesses.

## Main declarations

- `MulAction.proximal_iff_exists_isMinimalSet_diagonal`,
  `MulAction.isProximalAction_iff_forall_isMinimalSet_prod_subset_diagonal`,
  `MulAction.eq_of_isMinimalSet_of_isProximalAction`,
  `MulAction.existsUnique_isMinimalSet_of_isProximalAction`,
  `MulAction.isMinimalSet_prod_iff_eq_diagonal`: minimal-set criteria and uniqueness for proximal
  compact Hausdorff actions.
- `MulAction.EllisSemigroup.isMinimalSet_eval`,
  `MulAction.EllisSemigroup.eval_image_eq_of_isMinimalSet`,
  `MulAction.EllisSemigroup.exists_isIdempotentElem_eval_eq_self_of_isMinimalSet`,
  `MulAction.proximal_iff_exists_ellisSemigroup_eq`,
  `MulAction.proximal_iff_exists_isMinimalLeftIdeal_forall_eq`,
  `MulAction.EllisSemigroup.exists_isIdempotentElem_isAlmostPeriodicPt_and_proximal`,
  `MulAction.auslander_ellis`, `AddAction.auslander_ellis`: minimal-set evaluation, enveloping
  proximality criteria, and the Auslander–Ellis theorem.
- `MulAction.EllisSemigroup.eq_one_of_isIdempotentElem_of_isDistal`,
  `MulAction.EllisSemigroup.isMinimalLeftIdeal_iff_eq_univ_of_isDistal`,
  `MulAction.isMinimalSet_closure_orbit_of_isDistal`,
  `MulAction.isAlmostPeriodicPt_of_isDistal`,
  `MulAction.sUnion_isMinimalSet_eq_univ_of_isDistal`,
  `MulAction.isMinimal_iff_exists_dense_orbit_of_isDistal`: Ellis's distal idempotent rigidity and
  minimal-set partition theorem.
- `Dynamics.zeroConstEllisSqIccHalf`, `Dynamics.isIdempotentElem_zeroConstEllisSqIccHalf`,
  `Dynamics.zeroConstEllisSqIccHalf_ne_one`,
  `Dynamics.isMinimalLeftIdeal_singleton_zeroConstEllisSqIccHalf`,
  `Semigroup.exists_nontrivial_isMinimalLeftIdeal`,
  `Semigroup.exists_nontrivial_not_isMinimalLeftIdeal`,
  `MulAction.EllisSemigroup.exists_nontrivial_isIdempotentElem_ne_one`: concrete and `[Nontrivial]`
  separation witnesses.
-/

@[expose] public section

open Filter Function Set Topology UniformSpace
open scoped Pointwise Topology Uniformity

/-! ### Section 1: Minimal-Set Characterizations and Uniqueness for Proximal Actions -/

namespace MulAction

section ProximalDiagonalMinimalSet

variable {M X : Type*} [Monoid M] [UniformSpace X] [CompactSpace X] [MulAction M X]
  [ContinuousConstSMul M X]

/-- On a compact uniform space $X$ with a pointwise continuous monoid action of $M$, two points
$x, y \in X$ are proximal under $M$ if and only if there exist a minimal $M$-set $K \subseteq X$
and $z \in K$ such that $(z, z) \in \overline{\mathcal{O}_M(x, y)}$. -/
@[to_additive
  /-- On a compact uniform space $X$ with a pointwise continuous additive monoid action of $M$, two
  points $x, y \in X$ are proximal under $M$ if and only if there exist a minimal $M$-set
  $K \subseteq X$ and $z \in K$ such that $(z, z) \in \overline{\mathcal{O}_M(x, y)}$. -/]
theorem proximal_iff_exists_isMinimalSet_diagonal {x y : X} :
    Proximal M x y ↔
      ∃ K : Set X, IsMinimalSet M K ∧ ∃ z ∈ K, (z, z) ∈ closure (orbit M (x, y)) := by
  rw [proximal_iff_exists_mem_closure_orbit_diagonal]
  refine ⟨fun ⟨z₀, hz₀⟩ ↦ ?_, fun ⟨_, _, z, _, hz⟩ ↦ ⟨z, hz⟩⟩
  let C : Set X := {w : X | (w, w) ∈ closure (orbit M (x, y))}
  have hCcl : IsClosed C := isClosed_closure.preimage (continuous_id.prodMk continuous_id)
  have hCinv : ∀ m : M, m • C ⊆ C := by
    rintro m _ ⟨w, hw, rfl⟩; exact smul_closure_orbit_subset m (x, y) ⟨(w, w), hw, rfl⟩
  obtain ⟨K, hKC, hK⟩ :=
    exists_isMinimalSet_of_isCompact_isClosed ⟨z₀, hz₀⟩ hCcl.isCompact hCcl hCinv
  obtain ⟨z, hzK⟩ := hK.nonempty
  exact ⟨K, hK, z, hzK, hKC hzK⟩

end ProximalDiagonalMinimalSet

section DiagonalMinimalSet

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [T2Space X] [MulAction M X]

/-- On any nonempty Hausdorff space $X$ carrying a minimal action of a monoid $M$, the diagonal
$\Delta_X \subseteq X \times X$ is a minimal $M$-set under the diagonal action. -/
@[to_additive
  /-- On any nonempty Hausdorff space $X$ carrying a minimal additive action of an additive monoid
  $M$, the diagonal $\Delta_X \subseteq X \times X$ is a minimal $M$-set under the diagonal
  action. -/]
theorem isMinimalSet_diagonal_of_isMinimal [Nonempty X] [MulAction.IsMinimal M X] :
    IsMinimalSet M (Set.diagonal X) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine isMinimalSet_of_forall_closure_orbit_eq ⟨(x₀, x₀), rfl⟩ isClosed_diagonal ?_ ?_
  · rintro m _ ⟨⟨x, y⟩, hxy, rfl⟩; have heq : x = y := hxy; exact heq ▸ rfl
  · rintro ⟨x, y⟩ hxy; have heq : x = y := hxy; subst heq
    refine Subset.antisymm (closure_minimal (by rintro _ ⟨m, rfl⟩; rfl) isClosed_diagonal) ?_
    rintro ⟨z, w⟩ hzw; have hzw_eq : z = w := hzw; subst hzw_eq
    have himg : (z, z) ∈ closure ((fun a : X ↦ (a, a)) '' orbit M x) :=
      image_closure_subset_closure_image (continuous_id.prodMk continuous_id)
        ⟨z, (MulAction.dense_orbit M x) z, rfl⟩
    have heq_orb : (fun a : X ↦ (a, a)) '' orbit M x = orbit M (x, x) := by
      ext p; simp only [mem_image, mem_orbit_iff]
      exact ⟨fun ⟨_, ⟨m, hm⟩, hp⟩ ↦ ⟨m, by rw [Prod.smul_mk, hm, hp]⟩,
        fun ⟨m, hp⟩ ↦ ⟨m • x, ⟨m, rfl⟩, by rw [← hp, Prod.smul_mk]⟩⟩
    rwa [heq_orb] at himg

end DiagonalMinimalSet

section UniqueMinimalSetOfProximal

variable {M X : Type*} [Monoid M] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [ContinuousConstSMul M X]

/-- On a compact Hausdorff uniform space $X$ with a pointwise continuous monoid action of $M$, the
action of $M$ on $X$ is proximal if and only if every minimal $M$-set $N \subseteq X \times X$
under the diagonal action is contained in the diagonal $\Delta_X$. -/
@[to_additive AddAction.isProximalAction_iff_forall_isMinimalSet_prod_subset_diagonal
  /-- On a compact Hausdorff uniform space $X$ with a pointwise continuous additive monoid action
  of $M$, the action of $M$ on $X$ is proximal if and only if every minimal $M$-set
  $N \subseteq X \times X$ under the diagonal action is contained in the diagonal $\Delta_X$. -/]
theorem isProximalAction_iff_forall_isMinimalSet_prod_subset_diagonal :
    IsProximalAction M X ↔ ∀ ⦃N : Set (X × X)⦄, IsMinimalSet M N → N ⊆ Set.diagonal X := by
  rw [isProximalAction_iff]
  constructor
  · intro hprox N hN
    obtain ⟨⟨x, y⟩, hxy⟩ := hN.nonempty
    have horb : closure (orbit M (x, y)) ⊆ N := by rw [hN.closure_orbit_eq hxy]
    obtain ⟨z, hz⟩ := proximal_iff_exists_mem_closure_orbit_diagonal.mp (hprox x y)
    let D : Set (X × X) := N ∩ Set.diagonal X
    have hDinv : ∀ m : M, m • D ⊆ D := by
      rintro m _ ⟨⟨a, b⟩, ⟨habN, habD⟩, rfl⟩
      have hab : a = b := habD; subst hab; exact ⟨hN.smul_mem m habN, rfl⟩
    have hDeq : D = N := hN.eq_of_subset Set.inter_subset_left ⟨(z, z), horb hz, rfl⟩
      (hN.isClosed.inter isClosed_diagonal) hDinv
    exact hDeq ▸ Set.inter_subset_right
  · intro hsub x y
    obtain ⟨N, hNsub, hN⟩ := exists_isMinimalSet_of_isCompact_isClosed (M := M)
      (nonempty_orbit (x, y)).closure isClosed_closure.isCompact isClosed_closure
      (fun m ↦ smul_closure_orbit_subset m (x, y))
    obtain ⟨⟨z, w⟩, hzw⟩ := hN.nonempty
    have hdiag : z = w := hsub hN hzw
    exact proximal_of_mem_closure_orbit_diagonal (hdiag ▸ hNsub hzw)

/-- Any two minimal $M$-sets of a proximal pointwise continuous monoid action on a compact
Hausdorff uniform space coincide. -/
@[to_additive
  /-- Any two minimal $M$-sets of a proximal pointwise continuous additive monoid action on a
  compact Hausdorff uniform space coincide. -/]
theorem eq_of_isMinimalSet_of_isProximalAction [IsProximalAction M X] {K₁ K₂ : Set X}
    (hK₁ : IsMinimalSet M K₁) (hK₂ : IsMinimalSet M K₂) : K₁ = K₂ := by
  let P : Set (X × X) := K₁ ×ˢ K₂
  have hPcl : IsClosed P := hK₁.isClosed.prod hK₂.isClosed
  have hPinv : ∀ m : M, m • P ⊆ P := by
    rintro m _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨hK₁.smul_mem m ha, hK₂.smul_mem m hb⟩
  obtain ⟨N, hNP, hN⟩ := exists_isMinimalSet_of_isCompact_isClosed (M := M)
    (hK₁.nonempty.prod hK₂.nonempty) hPcl.isCompact hPcl hPinv
  obtain ⟨⟨z, w⟩, hzw⟩ := hN.nonempty
  have hdiag : z = w :=
    isProximalAction_iff_forall_isMinimalSet_prod_subset_diagonal.mp ‹_› hN hzw
  subst hdiag; obtain ⟨hz₁, hz₂⟩ := hNP hzw
  exact (hK₁.eq_or_disjoint hK₂).resolve_right (Set.not_disjoint_iff.mpr ⟨z, hz₁, hz₂⟩)

/-- Every nonempty compact Hausdorff uniform space carrying a proximal pointwise continuous monoid
action possesses a unique minimal $M$-set. -/
@[to_additive
  /-- Every nonempty compact Hausdorff uniform space carrying a proximal pointwise continuous
  additive monoid action possesses a unique minimal $M$-set. -/]
theorem existsUnique_isMinimalSet_of_isProximalAction [Nonempty X] [IsProximalAction M X] :
    ∃! K : Set X, IsMinimalSet M K := by
  obtain ⟨K, hK⟩ := exists_isMinimalSet_univ M X
  exact ⟨K, hK, fun L hL ↦ eq_of_isMinimalSet_of_isProximalAction hL hK⟩

/-- When a nonempty compact Hausdorff uniform space carries a pointwise continuous monoid action
that is simultaneously minimal and proximal, $\Delta_X$ is the unique minimal $M$-subset of
$X \times X$. -/
@[to_additive AddAction.isMinimalSet_prod_iff_eq_diagonal
  /-- When a nonempty compact Hausdorff uniform space carries a pointwise continuous additive
  monoid action that is simultaneously minimal and proximal, $\Delta_X$ is the unique minimal
  $M$-subset of $X \times X$. -/]
theorem isMinimalSet_prod_iff_eq_diagonal [Nonempty X] [MulAction.IsMinimal M X]
    [IsProximalAction M X] {N : Set (X × X)} :
    IsMinimalSet M N ↔ N = Set.diagonal X :=
  ⟨fun hN ↦ isMinimalSet_diagonal_of_isMinimal.eq_of_subset
      (isProximalAction_iff_forall_isMinimalSet_prod_subset_diagonal.mp ‹_› hN)
      hN.nonempty hN.isClosed hN.smul_subset,
    fun h ↦ h ▸ isMinimalSet_diagonal_of_isMinimal⟩

end UniqueMinimalSetOfProximal

/-! ### Section 2: Minimal Sets via Minimal Left Ideals, Auslander–Ellis & Distal Partition -/

namespace EllisSemigroup

section MinimalSetEvaluation

variable {M X : Type*} [Monoid M] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [ContinuousConstSMul M X]

/-- For every minimal left ideal $L \subseteq E(M, X)$ and every point $x \in X$, the evaluation
image $L(x) = \{p(x) \mid p \in L\}$ is a minimal $M$-set in $X$. -/
theorem isMinimalSet_eval {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) (x : X) :
    IsMinimalSet M ((fun p : EllisSemigroup M X ↦ p x) '' L) := by
  have hcpt : IsCompact ((fun p : EllisSemigroup M X ↦ p x) '' L) :=
    (isCompact_of_isMinimalLeftIdeal hL).image (continuous_eval x)
  have hinv : ∀ m : M, m • ((fun p : EllisSemigroup M X ↦ p x) '' L) ⊆
      (fun p : EllisSemigroup M X ↦ p x) '' L := by
    rintro m _ ⟨_, ⟨p, hpL, rfl⟩, rfl⟩
    exact ⟨toEllisSemigroup m * p, hL.mul_mem (toEllisSemigroup m) hpL, rfl⟩
  refine isMinimalSet_of_forall_closure_orbit_eq (hL.nonempty.image _) hcpt.isClosed hinv ?_
  rintro _ ⟨p, hpL, rfl⟩
  rw [closure_orbit_eq_range (M := M) (p x), ← principal_eq_of_isMinimalLeftIdeal hL hpL]
  ext z; simp only [mem_range, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q * p, ⟨q, rfl⟩, hq⟩, fun ⟨_, ⟨q, rfl⟩, hq⟩ ↦ ⟨q, hq⟩⟩

/-- Conversely, if $K \subseteq X$ is a minimal $M$-set and $L \subseteq E(M, X)$ is any minimal
left ideal, then $L(x) = K$ for every $x \in K$. -/
theorem eval_image_eq_of_isMinimalSet {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) {K : Set X}
    (hK : IsMinimalSet M K) {x : X} (hx : x ∈ K) :
    (fun p : EllisSemigroup M X ↦ p x) '' L = K := by
  have hmin : IsMinimalSet M ((fun p : EllisSemigroup M X ↦ p x) '' L) := isMinimalSet_eval hL x
  have hsub : (fun p : EllisSemigroup M X ↦ p x) '' L ⊆ K :=
    hK.closure_orbit_eq hx ▸ eval_image_subset_closure_orbit L x
  exact hK.eq_of_subset hsub hmin.nonempty hmin.isClosed hmin.smul_subset

/-- For every minimal $M$-set $K \subseteq X$, every point $x \in K$, and every minimal left ideal
$L \subseteq E(M, X)$, there exists an idempotent $u \in L$ fixing $x$ ($u(x) = x$). -/
theorem exists_isIdempotentElem_eval_eq_self_of_isMinimalSet {L : Set (EllisSemigroup M X)}
    (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L) {K : Set X}
    (hK : IsMinimalSet M K) {x : X} (hx : x ∈ K) :
    ∃ u ∈ L, IsIdempotentElem u ∧ u x = x := by
  let S : Set (EllisSemigroup M X) := L ∩ {p : EllisSemigroup M X | p x = x}
  have hx_mem : x ∈ (fun p : EllisSemigroup M X ↦ p x) '' L :=
    eval_image_eq_of_isMinimalSet hL hK hx ▸ hx
  rcases hx_mem with ⟨p₀, hp₀L, hp₀x⟩
  have hSne : S.Nonempty := ⟨p₀, ⟨hp₀L, hp₀x⟩⟩
  have hScl : IsClosed S :=
    (isClosed_of_isMinimalLeftIdeal hL).inter (isClosed_singleton.preimage (continuous_eval x))
  have hSmul : ∀ p ∈ S, ∀ q ∈ S, p * q ∈ S := by
    rintro p ⟨_, hpx⟩ q ⟨hqL, hqx⟩
    refine ⟨hL.mul_mem p hqL, ?_⟩; simp only [Set.mem_ofPred_eq, mul_apply]; rw [hqx, hpx]
  obtain ⟨u, ⟨huL, hux⟩, huidem⟩ :=
    exists_isIdempotentElem_of_isCompact_subsemigroup hSne hScl.isCompact hSmul
  exact ⟨u, huL, huidem, hux⟩

end MinimalSetEvaluation

end EllisSemigroup

section EnvelopingProximalitySMul

variable {M X : Type*} [UniformSpace X] [CompactSpace X] [T2Space X] [SMul M X]

/-- **Enveloping criterion for proximality (element form)**: on a compact Hausdorff uniform space,
two points $x, y \in X$ are proximal under $M$ if and only if there exists $p \in E(M, X)$ such
that $p(x) = p(y)$. -/
theorem proximal_iff_exists_ellisSemigroup_eq {x y : X} :
    Proximal M x y ↔ ∃ p : EllisSemigroup M X, p x = p y := by
  rw [proximal_iff_exists_mem_closure_orbit_diagonal,
    EllisSemigroup.closure_orbit_prod_eq_range x y]
  exact ⟨fun ⟨_, p, hp⟩ ↦ ⟨p, (Prod.mk.inj hp).1.trans (Prod.mk.inj hp).2.symm⟩,
    fun ⟨p, hpxy⟩ ↦ ⟨p x, p, Prod.ext rfl hpxy.symm⟩⟩

end EnvelopingProximalitySMul

section AuslanderEllisAndDistal

variable {M X : Type*} [Monoid M] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [ContinuousConstSMul M X]

/-- **Enveloping criterion for proximality (minimal-left-ideal form)**: on a compact Hausdorff
uniform space, two points $x, y \in X$ are proximal under $M$ if and only if there exists a minimal
left ideal $L \subseteq E(M, X)$ on which every element equalizes $x$ and $y$
($\forall p \in L,\; p(x) = p(y)$). -/
theorem proximal_iff_exists_isMinimalLeftIdeal_forall_eq {x y : X} :
    Proximal M x y ↔
      ∃ L : Set (EllisSemigroup M X),
        Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L ∧ ∀ p ∈ L, p x = p y := by
  rw [proximal_iff_exists_ellisSemigroup_eq]
  constructor
  · rintro ⟨p₀, hp₀⟩
    obtain ⟨L, hLsub, hL⟩ := EllisSemigroup.exists_isMinimalLeftIdeal_subset_of_isClosed
      (EllisSemigroup.principal_isLeftIdeal p₀) (EllisSemigroup.principal_isClosed p₀)
    refine ⟨L, hL, fun p hp ↦ ?_⟩
    rcases hLsub hp with ⟨q, -, rfl⟩; simp only [EllisSemigroup.mul_apply, hp₀]
  · rintro ⟨L, hL, hLeq⟩; obtain ⟨p, hpL⟩ := hL.nonempty; exact ⟨p, hLeq p hpL⟩

/-- **Auslander–Ellis Theorem (minimal-left-ideal form)**: for every point $x \in X$ and every
minimal left ideal $L \subseteq E(M, X)$, there exists an idempotent $u \in L$ such that $u(x)$ is
almost periodic under $M$, $\overline{\mathcal{O}_M(u(x))} = L(x)$ is a minimal $M$-set, and
$(x, u(x)) \in P_M(X)$. -/
theorem EllisSemigroup.exists_isIdempotentElem_isAlmostPeriodicPt_and_proximal
    {L : Set (EllisSemigroup M X)} (hL : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L)
    (x : X) :
    ∃ u ∈ L, IsIdempotentElem u ∧ IsAlmostPeriodicPt M (u x) ∧
      closure (MulAction.orbit M (u x)) = (fun p : EllisSemigroup M X ↦ p x) '' L ∧
      IsMinimalSet M (closure (MulAction.orbit M (u x))) ∧ Proximal M x (u x) := by
  obtain ⟨u, huL, huidem, -⟩ := EllisSemigroup.exists_isIdempotentElem_and_right_id hL
  have hminL : IsMinimalSet M ((fun p : EllisSemigroup M X ↦ p x) '' L) :=
    EllisSemigroup.isMinimalSet_eval hL x
  have horb_eq : closure (MulAction.orbit M (u x)) = (fun p : EllisSemigroup M X ↦ p x) '' L :=
    hminL.closure_orbit_eq ⟨u, huL, rfl⟩
  have hmin_orb : IsMinimalSet M (closure (MulAction.orbit M (u x))) := horb_eq.symm ▸ hminL
  have hap : IsAlmostPeriodicPt M (u x) :=
    hmin_orb.isAlmostPeriodicPt_of_isCompact isClosed_closure.isCompact
      (subset_closure (MulAction.mem_orbit_self (u x)))
  have hprox : Proximal M x (u x) := proximal_iff_exists_ellisSemigroup_eq.mpr
    ⟨u, (congrArg (fun p : EllisSemigroup M X ↦ p x) huidem.eq).symm⟩
  exact ⟨u, huL, huidem, hap, horb_eq, hmin_orb, hprox⟩

/-- **Auslander–Ellis Theorem**: in any pointwise continuous monoid action on a compact Hausdorff
uniform space $X$, every point $x \in X$ is proximal to an almost periodic point
$y \in \overline{\mathcal{O}_M(x)}$. -/
theorem auslander_ellis (x : X) :
    ∃ y ∈ closure (MulAction.orbit M x), IsAlmostPeriodicPt M y ∧ Proximal M x y := by
  obtain ⟨L, hL⟩ := EllisSemigroup.exists_isMinimalLeftIdeal (M := M) (X := X)
  obtain ⟨u, huL, -, hap, -, -, hprox⟩ :=
    EllisSemigroup.exists_isIdempotentElem_isAlmostPeriodicPt_and_proximal hL x
  exact ⟨u x, EllisSemigroup.eval_image_subset_closure_orbit L x ⟨u, huL, rfl⟩, hap, hprox⟩

/-- **Ellis's Distal Idempotent Rigidity**: if the action of $M$ on a compact Hausdorff uniform
space $X$ is distal, then $1 = \mathrm{id}_X$ is the unique idempotent in `EllisSemigroup M X`. -/
theorem EllisSemigroup.eq_one_of_isIdempotentElem_of_isDistal [IsDistal M X]
    {u : EllisSemigroup M X} (hu : IsIdempotentElem u) : u = 1 := by
  ext x
  exact (IsDistal.eq_of_proximal (proximal_iff_exists_ellisSemigroup_eq.mpr
    ⟨u, (congrArg (fun p : EllisSemigroup M X ↦ p x) hu.eq).symm⟩)).symm

/-- In a distal compact Hausdorff dynamical system, `Set.univ` is the unique minimal left ideal of
`EllisSemigroup M X`. -/
theorem EllisSemigroup.isMinimalLeftIdeal_iff_eq_univ_of_isDistal [IsDistal M X]
    {L : Set (EllisSemigroup M X)} :
    Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) L ↔ L = Set.univ := by
  have heq : ∀ {K : Set (EllisSemigroup M X)},
      Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) K → K = Set.univ := fun hK ↦ by
    obtain ⟨u, huK, huidem, -⟩ := EllisSemigroup.exists_isIdempotentElem_and_right_id hK
    have hu1 : u = 1 := EllisSemigroup.eq_one_of_isIdempotentElem_of_isDistal huidem
    subst hu1
    exact Set.eq_univ_of_forall fun p ↦ by simpa only [mul_one] using hK.mul_mem p huK
  refine ⟨heq, fun hL ↦ ?_⟩
  obtain ⟨K, hK⟩ := EllisSemigroup.exists_isMinimalLeftIdeal (M := M) (X := X)
  rwa [hL, ← heq hK]

/-- **Ellis's Distal Orbit-Closure Theorem**: if $M$ acts pointwise continuously and distally on a
compact Hausdorff uniform space $X$, then every orbit closure $\overline{\mathcal{O}_M(x)}$ is a
minimal $M$-set. -/
theorem isMinimalSet_closure_orbit_of_isDistal [IsDistal M X] (x : X) :
    IsMinimalSet M (closure (MulAction.orbit M x)) := by
  have huniv : Semigroup.IsMinimalLeftIdeal (EllisSemigroup M X) Set.univ :=
    EllisSemigroup.isMinimalLeftIdeal_iff_eq_univ_of_isDistal.mpr rfl
  have heq : (fun p : EllisSemigroup M X ↦ p x) '' Set.univ = closure (MulAction.orbit M x) := by
    rw [EllisSemigroup.closure_orbit_eq_range, Set.image_univ]
  exact heq ▸ EllisSemigroup.isMinimalSet_eval huniv x

/-- In a distal pointwise continuous monoid action on a compact Hausdorff uniform space $X$, every
point $x \in X$ is almost periodic under $M$. -/
theorem isAlmostPeriodicPt_of_isDistal [IsDistal M X] (x : X) :
    IsAlmostPeriodicPt M x :=
  (isMinimalSet_closure_orbit_of_isDistal (M := M) x).isAlmostPeriodicPt_of_isCompact
    isClosed_closure.isCompact (subset_closure (MulAction.mem_orbit_self x))

/-- In a distal pointwise continuous monoid action on a compact Hausdorff uniform space $X$, the
almost periodic locus equals all of $X$. -/
theorem almostPeriodicSet_eq_univ_of_isDistal [IsDistal M X] :
    almostPeriodicSet M X = Set.univ :=
  Set.eq_univ_of_forall (isAlmostPeriodicPt_of_isDistal (M := M))

/-- **Ellis's Distal Partition Theorem**: if $M$ acts pointwise continuously and distally on a
compact Hausdorff uniform space $X$, then the minimal $M$-sets partition $X$ (their union is
`Set.univ`, and any two distinct minimal $M$-sets are disjoint by
`MulAction.IsMinimalSet.eq_or_disjoint`). -/
theorem sUnion_isMinimalSet_eq_univ_of_isDistal [IsDistal M X] :
    ⋃₀ {K : Set X | IsMinimalSet M K} = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    ⟨closure (MulAction.orbit M x), isMinimalSet_closure_orbit_of_isDistal x,
      subset_closure (MulAction.mem_orbit_self x)⟩

/-- On a nonempty compact Hausdorff uniform space $X$, a distal pointwise continuous monoid action
is minimal if and only if there exists a single point $x_0 \in X$ with dense $M$-orbit. -/
theorem isMinimal_iff_exists_dense_orbit_of_isDistal [Nonempty X] [IsDistal M X] :
    MulAction.IsMinimal M X ↔ ∃ x₀ : X, Dense (MulAction.orbit M x₀) := by
  refine ⟨fun _ ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, MulAction.dense_orbit M x₀⟩, ?_⟩
  rintro ⟨x₀, hdense⟩
  have huniv : IsMinimalSet M (Set.univ : Set X) :=
    hdense.closure_eq ▸ isMinimalSet_closure_orbit_of_isDistal (M := M) x₀
  exact (isMinimalSet_univ_iff.mp huniv).2

end AuslanderEllisAndDistal

end MulAction

namespace AddAction

section MultiplicativeBridges

private lemma proximal_multiplicative_iff {M X : Type*} [UniformSpace X] [VAdd M X] {x y : X} :
    MulAction.Proximal (Multiplicative M) x y ↔ AddAction.Proximal M x y := by
  rw [MulAction.proximal_iff, AddAction.proximal_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun ⟨m, hm⟩ ↦ ⟨Multiplicative.toAdd m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨Multiplicative.ofAdd m, hm⟩⟩

private lemma isDistal_multiplicative {M X : Type*} [UniformSpace X] [VAdd M X]
    [AddAction.IsDistal M X] : MulAction.IsDistal (Multiplicative M) X where
  eq_of_proximal _ _ hp := AddAction.IsDistal.eq_of_proximal (proximal_multiplicative_iff.mp hp)

variable {M X : Type*} [AddMonoid M] [UniformSpace X] [CompactSpace X] [T2Space X]
  [AddAction M X] [ContinuousConstVAdd M X]

/-- **Auslander–Ellis Theorem** (additive form): in any pointwise continuous additive monoid action
on a compact Hausdorff uniform space $X$, every point $x \in X$ is proximal to an almost periodic
point $y \in \overline{\mathcal{O}_M(x)}$. -/
theorem auslander_ellis (x : X) :
    ∃ y ∈ closure (AddAction.orbit M x), AddAction.IsAlmostPeriodicPt M y ∧
      AddAction.Proximal M x y := by
  obtain ⟨y, hy_cl, hap, hprox⟩ := MulAction.auslander_ellis (M := Multiplicative M) x
  rw [Multiplicative.mulAction_orbit] at hy_cl
  exact ⟨y, hy_cl, MulAction.isAlmostPeriodicPt_multiplicative_iff.mp hap,
    proximal_multiplicative_iff.mp hprox⟩

/-- **Ellis's Distal Orbit-Closure Theorem** (additive form): if an additive monoid $M$ acts
pointwise continuously and distally on a compact Hausdorff uniform space $X$, then every orbit
closure $\overline{\mathcal{O}_M(x)}$ is a minimal $M$-set. -/
theorem isMinimalSet_closure_orbit_of_isDistal [AddAction.IsDistal M X] (x : X) :
    AddAction.IsMinimalSet M (closure (AddAction.orbit M x)) := by
  have : MulAction.IsDistal (Multiplicative M) X := isDistal_multiplicative
  have hmin := MulAction.isMinimalSet_closure_orbit_of_isDistal (M := Multiplicative M) x
  rwa [Multiplicative.mulAction_orbit, MulAction.isMinimalSet_multiplicative_iff] at hmin

/-- In a distal pointwise continuous additive monoid action on a compact Hausdorff uniform space
$X$, every point $x \in X$ is almost periodic under $M$. -/
theorem isAlmostPeriodicPt_of_isDistal [AddAction.IsDistal M X] (x : X) :
    AddAction.IsAlmostPeriodicPt M x := by
  have : MulAction.IsDistal (Multiplicative M) X := isDistal_multiplicative
  exact MulAction.isAlmostPeriodicPt_multiplicative_iff.mp
    (MulAction.isAlmostPeriodicPt_of_isDistal (M := Multiplicative M) x)

/-- In a distal pointwise continuous additive monoid action on a compact Hausdorff uniform space
$X$, the almost periodic locus equals all of $X$. -/
theorem almostPeriodicSet_eq_univ_of_isDistal [AddAction.IsDistal M X] :
    AddAction.almostPeriodicSet M X = Set.univ :=
  Set.eq_univ_of_forall (isAlmostPeriodicPt_of_isDistal (M := M))

/-- **Ellis's Distal Partition Theorem** (additive form): if an additive monoid $M$ acts
pointwise continuously and distally on a compact Hausdorff uniform space $X$, then the minimal
$M$-sets partition $X$. -/
theorem sUnion_isMinimalSet_eq_univ_of_isDistal [AddAction.IsDistal M X] :
    ⋃₀ {K : Set X | AddAction.IsMinimalSet M K} = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    ⟨closure (AddAction.orbit M x), isMinimalSet_closure_orbit_of_isDistal x,
      subset_closure (AddAction.mem_orbit_self x)⟩

/-- On a nonempty compact Hausdorff uniform space $X$, a distal pointwise continuous additive
monoid action is minimal if and only if there exists a single point $x_0 \in X$ with dense
$M$-orbit. -/
theorem isMinimal_iff_exists_dense_orbit_of_isDistal [Nonempty X] [AddAction.IsDistal M X] :
    AddAction.IsMinimal M X ↔ ∃ x₀ : X, Dense (AddAction.orbit M x₀) := by
  refine ⟨fun _ ↦ let ⟨x₀⟩ := ‹Nonempty X›; ⟨x₀, AddAction.dense_orbit M x₀⟩, ?_⟩
  rintro ⟨x₀, hdense⟩
  have huniv : AddAction.IsMinimalSet M (Set.univ : Set X) :=
    hdense.closure_eq ▸ isMinimalSet_closure_orbit_of_isDistal (M := M) x₀
  exact (AddAction.isMinimalSet_univ_iff.mp huniv).2

end MultiplicativeBridges

end AddAction

/-! ### Section 3: Concrete Idempotent and Minimal-Left-Ideal Separation Witnesses -/

namespace Dynamics

open scoped Dynamics

/-- Under $x \mapsto x^2$ on $[0, 1/2]$, the constant-zero map belongs to the Ellis enveloping
semigroup `AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))`. -/
theorem zeroConst_mem_ellisSemigroupSet_sqIccHalf :
    (fun _ : Set.Icc (0 : ℝ) (1 / 2) ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) (1 / 2))) ∈
      MulAction.ellisSemigroupSet (Multiplicative ℕ) (Set.Icc (0 : ℝ) (1 / 2)) := by
  have htend : Tendsto
      (fun n : ℕ ↦ (Multiplicative.ofAdd n • · :
        Set.Icc (0 : ℝ) (1 / 2) → Set.Icc (0 : ℝ) (1 / 2)))
      atTop (𝓝 (fun _ ↦ ⟨0, by norm_num⟩)) := by
    rw [tendsto_pi_nhds]; intro x
    refine Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr ?_
    have hx : Tendsto (fun n : ℕ ↦ x.val ^ (2 ^ n)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one x.property.1 (by linarith [x.property.2])).comp
        (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
    convert hx using 1; ext n; exact coe_iterate_sqIccHalf n x
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ ⟨Multiplicative.ofAdd n, rfl⟩)

/-- The constant-zero element $u_0(x) = 0$ in the Ellis enveloping semigroup of $x \mapsto x^2$ on
$[0, 1/2]$. -/
def zeroConstEllisSqIccHalf : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)) :=
  ⟨fun _ ↦ ⟨0, by norm_num⟩, zeroConst_mem_ellisSemigroupSet_sqIccHalf⟩

/-- Pointwise evaluation of `Dynamics.zeroConstEllisSqIccHalf`. -/
@[simp, grind =]
theorem zeroConstEllisSqIccHalf_apply (x : Set.Icc (0 : ℝ) (1 / 2)) :
    zeroConstEllisSqIccHalf x = ⟨0, by norm_num⟩ := rfl

/-- `Dynamics.zeroConstEllisSqIccHalf` is an idempotent in
`AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))`. -/
theorem isIdempotentElem_zeroConstEllisSqIccHalf :
    IsIdempotentElem zeroConstEllisSqIccHalf := by ext x; rfl

/-- `Dynamics.zeroConstEllisSqIccHalf` is strictly distinct from the identity element $1$ in
`AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))`. -/
theorem zeroConstEllisSqIccHalf_ne_one :
    zeroConstEllisSqIccHalf ≠ 1 := by
  intro heq
  have hval := congrArg (fun p : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)) ↦
    (p ⟨1 / 2, by norm_num⟩ : ℝ)) heq
  simp only [zeroConstEllisSqIccHalf_apply, MulAction.EllisSemigroup.coe_one, id_eq] at hval
  norm_num at hval

/-- `AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))` is nontrivial ($u_0 \ne 1$). -/
scoped instance instNontrivialEllisSemigroupSqIccHalf :
    Nontrivial (AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) :=
  ⟨zeroConstEllisSqIccHalf, 1, zeroConstEllisSqIccHalf_ne_one⟩

/-- For every $s \in E(\mathbb{N}, [0, 1/2])$, $s \cdot u_0 = u_0$ because every orbit fixes $0$. -/
theorem mul_zeroConstEllisSqIccHalf
    (s : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) :
    s * zeroConstEllisSqIccHalf = zeroConstEllisSqIccHalf := by
  let z0 : Set.Icc (0 : ℝ) (1 / 2) := ⟨0, by norm_num⟩
  have hs0 : s z0 = z0 := by
    have hcl : IsClosed
        {p : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)) | p z0 = z0} :=
      isClosed_singleton.preimage (MulAction.EllisSemigroup.continuous_eval z0)
    have hrng : Set.range (MulAction.EllisSemigroup.toEllisSemigroup :
        Multiplicative ℕ → AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) ⊆
        {p | p z0 = z0} := by
      rintro _ ⟨m, rfl⟩; apply Subtype.ext
      change (sqIccHalf^[Multiplicative.toAdd m] z0 : ℝ) = 0
      rw [coe_iterate_sqIccHalf]; exact zero_pow (pow_ne_zero _ two_ne_zero)
    exact closure_minimal hrng hcl (MulAction.EllisSemigroup.denseRange_toEllisSemigroup s)
  apply MulAction.EllisSemigroup.ext; intro x
  simp only [MulAction.EllisSemigroup.mul_apply, zeroConstEllisSqIccHalf_apply]; exact hs0

/-- The singleton $\{u_0\}$ is a proper minimal left ideal of
`AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))`. -/
theorem isMinimalLeftIdeal_singleton_zeroConstEllisSqIccHalf :
    Semigroup.IsMinimalLeftIdeal
      (AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) {zeroConstEllisSqIccHalf} := by
  refine ⟨⟨Set.singleton_nonempty _, fun s p hp ↦ ?_⟩, fun J hJ hJideal ↦ ?_⟩
  · rw [mem_singleton_iff.mp hp, mul_zeroConstEllisSqIccHalf]; exact mem_singleton _
  · obtain ⟨q, hqJ⟩ := hJideal.nonempty
    refine Subset.antisymm hJ ?_; rintro _ rfl; rwa [← mem_singleton_iff.mp (hJ hqJ)]

/-- `Set.univ` is a left ideal of `AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))` that is
not minimal because $\{u_0\}$ is a proper left ideal. -/
theorem not_isMinimalLeftIdeal_univ_sqIccHalf :
    ¬ Semigroup.IsMinimalLeftIdeal
      (AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) Set.univ := by
  intro hmin
  have heq : ({zeroConstEllisSqIccHalf} :
      Set (AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)))) = Set.univ :=
    hmin.eq_of_subset (Set.subset_univ _)
      isMinimalLeftIdeal_singleton_zeroConstEllisSqIccHalf.isLeftIdeal
  have hmem : (1 : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) ∈
      ({zeroConstEllisSqIccHalf} : Set _) := heq.symm ▸ Set.mem_univ 1
  exact zeroConstEllisSqIccHalf_ne_one (mem_singleton_iff.mp hmem).symm

end Dynamics

section ExistentialWitnesses

open scoped Dynamics

/-- Positive `[Nontrivial]` non-vacuity witness for `Semigroup.IsMinimalLeftIdeal` via a proper
minimal left ideal in a nontrivial compact right-topological monoid. -/
theorem Semigroup.exists_nontrivial_isMinimalLeftIdeal :
    ∃ (S : Type) (_ : Monoid S) (_ : Nontrivial S) (L : Set S),
      L ≠ Set.univ ∧ Semigroup.IsMinimalLeftIdeal S L := by
  refine ⟨AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)), inferInstance, inferInstance,
    {Dynamics.zeroConstEllisSqIccHalf}, fun heq ↦ ?_,
    Dynamics.isMinimalLeftIdeal_singleton_zeroConstEllisSqIccHalf⟩
  have hmem : (1 : AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2))) ∈
      ({Dynamics.zeroConstEllisSqIccHalf} : Set _) := heq.symm ▸ Set.mem_univ 1
  exact Dynamics.zeroConstEllisSqIccHalf_ne_one (mem_singleton_iff.mp hmem).symm

/-- Negative `[Nontrivial]` non-tautology witness for `Semigroup.IsMinimalLeftIdeal`: a left ideal
(`Set.univ`) in a nontrivial monoid that fails to be minimal. -/
theorem Semigroup.exists_nontrivial_not_isMinimalLeftIdeal :
    ∃ (S : Type) (_ : Monoid S) (_ : Nontrivial S) (L : Set S),
      Semigroup.IsLeftIdeal S L ∧ ¬ Semigroup.IsMinimalLeftIdeal S L :=
  ⟨AddAction.EllisSemigroup ℕ (Set.Icc (0 : ℝ) (1 / 2)), inferInstance, inferInstance, Set.univ,
    Semigroup.isLeftIdeal_univ, Dynamics.not_isMinimalLeftIdeal_univ_sqIccHalf⟩

/-- Positive `[Nontrivial]` non-vacuity witness for non-identity Ellis–Numakura idempotents in
`MulAction.EllisSemigroup`. -/
theorem MulAction.EllisSemigroup.exists_nontrivial_isIdempotentElem_ne_one :
    ∃ (M X : Type) (_ : Monoid M) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (_ : Nontrivial X) (_ : MulAction M X) (_ : ContinuousConstSMul M X)
      (u : MulAction.EllisSemigroup M X), IsIdempotentElem u ∧ u ≠ 1 :=
  ⟨Multiplicative ℕ, Set.Icc (0 : ℝ) (1 / 2), inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    Dynamics.zeroConstEllisSqIccHalf, Dynamics.isIdempotentElem_zeroConstEllisSqIccHalf,
    Dynamics.zeroConstEllisSqIccHalf_ne_one⟩

end ExistentialWitnesses

end
