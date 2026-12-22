module

public import PaperLib.Topology.Homeomorph.Support
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.Homotopy.Isotopy.Push

import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Topological Homogeneity, Multi-Transitivity, and Normed Affine Pushes

This module develops topological homogeneity, ordered $n$-tuple transitivity of subgroups of
$\mathrm{Homeo}(X)$, connected open-orbit homogeneity criteria, dimension-one obstructions on
$[0, 1]$ and $\mathbb{R}$, ball-supported affine radial pushes in real normed spaces via
`TauCeti.AmbientIsotopy.push`, and arbitrary finite-tuple transitivity on connected open domains of
real normed spaces of dimension at least $2$.

## Main declarations

* `TopologicalSpace.IsTopologicallyHomogeneous`: mixin asserting `X ≃ₜ X` acts transitively on `X`,
  with `TopologicalSpace.isTopologicallyHomogeneous_iff` and `MulAction.IsPretransitive` bridge
  `TopologicalSpace.isTopologicallyHomogeneous_iff_isPretransitive`.
* `Homeomorph.IsTupleTransitive`, `TopologicalSpace.IsNHomogeneous`: ordered $n$-tuple transitivity
  of `G ≤ Homeo(X)` and $n$-homogeneity of `X`, with `_iff` characterizations and
  `TopologicalSpace.isNHomogeneous_iff_isTupleTransitive_top`.
* Permanence and open orbits: `Homeomorph.isTopologicallyHomogeneous_iff`,
  `Homeomorph.isNHomogeneous_iff`, `Homeomorph.isTupleTransitive_map_homeoCongr_iff`, products,
  discrete spaces, topological groups, additive torsors, `TopologicalSpace.isNHomogeneous_zero`,
  `TopologicalSpace.isNHomogeneous_one_iff_isTopologicallyHomogeneous`,
  `Homeomorph.IsTupleTransitive.of_succ`, `TopologicalSpace.IsNHomogeneous.of_succ`, and
  `Homeomorph.exists_mem_apply_eq_of_isOpen_orbit`.
* Dimension-one obstructions: `TopologicalSpace.not_isTopologicallyHomogeneous_Icc_zero_one`,
  `TopologicalSpace.not_exists_homeomorph_Icc_zero_one_apply_zero_eq_half`,
  `TopologicalSpace.isNHomogeneous_real_two`, `TopologicalSpace.not_isNHomogeneous_real_three`, and
  `TopologicalSpace.not_exists_homeomorph_real_zero_one_two`.
* `Homeomorph.normedBallPush`, `Homeomorph.normedBallPushIsotopy`,
  `Homeomorph.normedBallPushSubgroup`: radial push via `TauCeti.AmbientIsotopy.push`, support
  bounds (`Homeomorph.normedBallPush_mem_compactSupportSubgroup`,
  `Homeomorph.normedBallPushSubgroup_le_rigidStabilizer`), `IsOpen.isConnected_sdiff_of_finite`,
  and rigid-stabilizer and compact-support $n$-transitivity on connected open domains
  (`Homeomorph.exists_mem_normedBallPushSubgroup_apply_eq_of_injective`,
  `Homeomorph.isTupleTransitive_rigidStabilizerRestrictMonoidHom_range`,
  `Homeomorph.isTupleTransitive_compactSupportSubgroup_subtype`,
  `TopologicalSpace.isNHomogeneous_subtype_of_isOpen_of_isConnected`).

## References

* A. Karassev, E. Shchepin, V. Valov, *On homogeneity of $\mathbb N^\tau$*, arXiv:2205.07105
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Metric Topology

/-! ### Topological Homogeneity and Ordered $n$-Tuple Transitivity -/

namespace TopologicalSpace

/-- A topological space `X` is **topologically homogeneous** if for every pair of points
`x, y : X`, there exists a self-homeomorphism `h : X ≃ₜ X` sending `x` to `y`. -/
class IsTopologicallyHomogeneous (X : Type*) [TopologicalSpace X] : Prop where
  /-- Any point of `X` can be carried to any other point by a self-homeomorphism of `X`. -/
  exists_homeomorph_apply_eq : ∀ x y : X, ∃ h : X ≃ₜ X, h x = y
section BasicHomogeneous
variable {X : Type*} [TopologicalSpace X]

/-- Logical characterization of `TopologicalSpace.IsTopologicallyHomogeneous`. -/
@[grind =] theorem isTopologicallyHomogeneous_iff :
    IsTopologicallyHomogeneous X ↔ ∀ x y : X, ∃ h : X ≃ₜ X, h x = y :=
  ⟨fun h ↦ h.exists_homeomorph_apply_eq, fun h ↦ ⟨h⟩⟩

/-- `X` is topologically homogeneous iff the action of `X ≃ₜ X` on `X` is pretransitive. -/
theorem isTopologicallyHomogeneous_iff_isPretransitive :
    IsTopologicallyHomogeneous X ↔ MulAction.IsPretransitive (X ≃ₜ X) X :=
  ⟨fun h ↦ ⟨h.exists_homeomorph_apply_eq⟩, fun h ↦ ⟨h.exists_smul_eq⟩⟩

namespace IsTopologicallyHomogeneous

/-- On a topologically homogeneous space `X`, `X ≃ₜ X` acts pretransitively on `X`. -/
instance instIsPretransitive [IsTopologicallyHomogeneous X] :
    MulAction.IsPretransitive (X ≃ₜ X) X :=
  isTopologicallyHomogeneous_iff_isPretransitive.mp ‹_›

/-- Pretransitivity of `X ≃ₜ X` on `X` implies `IsTopologicallyHomogeneous X`. -/
theorem of_isPretransitive
    [MulAction.IsPretransitive (X ≃ₜ X) X] : IsTopologicallyHomogeneous X :=
  isTopologicallyHomogeneous_iff_isPretransitive.mpr ‹_›

end IsTopologicallyHomogeneous

end BasicHomogeneous
end TopologicalSpace

namespace Homeomorph
section TupleTransitive
variable {X : Type*} [TopologicalSpace X]

/-- A subgroup `G : Subgroup (X ≃ₜ X)` acts **$n$-transitively** (`IsTupleTransitive G n`) on `X`
if for all injective $n$-tuples `u, v : Fin n → X`, there exists `h ∈ G` sending `u i` to `v i`
for every `i : Fin n`. -/
def IsTupleTransitive (G : Subgroup (X ≃ₜ X)) (n : ℕ) : Prop :=
  ∀ ⦃u v : Fin n → X⦄, Function.Injective u → Function.Injective v →
    ∃ h ∈ G, ∀ i : Fin n, h (u i) = v i

/-- Logical characterization of `Homeomorph.IsTupleTransitive`. -/
@[grind =] theorem isTupleTransitive_iff {G : Subgroup (X ≃ₜ X)} {n : ℕ} :
    IsTupleTransitive G n ↔ ∀ ⦃u v : Fin n → X⦄, Function.Injective u → Function.Injective v →
      ∃ h ∈ G, ∀ i : Fin n, h (u i) = v i := Iff.rfl

private theorem isTupleTransitive_iff_isMultiplyPretransitive {G : Subgroup (X ≃ₜ X)} {n : ℕ} :
    IsTupleTransitive G n ↔ MulAction.IsMultiplyPretransitive G X n := by
  rw [MulAction.isMultiplyPretransitive_iff]
  refine ⟨fun hG u v ↦ ?_, fun hG u v hu hv ↦ ?_⟩
  · obtain ⟨h, hhG, hh⟩ := hG u.injective v.injective
    exact ⟨⟨h, hhG⟩, DFunLike.ext _ _ hh⟩
  · obtain ⟨⟨h, hhG⟩, hh⟩ := hG ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨h, hhG, fun i ↦ DFunLike.congr_fun hh i⟩

/-- Monotonicity of `Homeomorph.IsTupleTransitive` in the acting subgroup. -/
theorem IsTupleTransitive.mono {G H : Subgroup (X ≃ₜ X)} {n : ℕ}
    (hG : IsTupleTransitive G n) (hGH : G ≤ H) : IsTupleTransitive H n :=
  fun _ _ hu hv ↦ let ⟨h, hhG, hh⟩ := hG hu hv; ⟨h, hGH hhG, hh⟩

/-- Every subgroup `G : Subgroup (X ≃ₜ X)` acts $0$-transitively on `X`. -/
theorem IsTupleTransitive.zero (G : Subgroup (X ≃ₜ X)) : IsTupleTransitive G 0 :=
  fun _ _ _ _ ↦ ⟨1, G.one_mem, fun i ↦ Fin.elim0 i⟩

/-- `G` acts $1$-transitively on `X` if and only if it acts transitively on points of `X`. -/
theorem isTupleTransitive_one_iff {G : Subgroup (X ≃ₜ X)} :
    IsTupleTransitive G 1 ↔ ∀ x y : X, ∃ h ∈ G, h x = y := by
  rw [isTupleTransitive_iff_isMultiplyPretransitive, MulAction.is_one_pretransitive_iff,
    MulAction.isPretransitive_iff]
  simp

end TupleTransitive
end Homeomorph

namespace TopologicalSpace
section NHomogeneous
variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A topological space `X` is **$n$-homogeneous** (`IsNHomogeneous X n`) if its full
self-homeomorphism group `⊤ : Subgroup (X ≃ₜ X)` acts $n$-transitively on `X`. -/
def IsNHomogeneous (n : ℕ) : Prop :=
  Homeomorph.IsTupleTransitive (⊤ : Subgroup (X ≃ₜ X)) n

/-- `IsNHomogeneous X n` is equivalent to `Homeomorph.IsTupleTransitive ⊤ n`. -/
theorem isNHomogeneous_iff_isTupleTransitive_top {n : ℕ} :
    IsNHomogeneous X n ↔ Homeomorph.IsTupleTransitive (⊤ : Subgroup (X ≃ₜ X)) n := Iff.rfl

/-- Logical characterization of `TopologicalSpace.IsNHomogeneous` via injective $n$-tuples. -/
@[grind =] theorem isNHomogeneous_iff {n : ℕ} :
    IsNHomogeneous X n ↔ ∀ ⦃u v : Fin n → X⦄, Function.Injective u → Function.Injective v →
      ∃ h : X ≃ₜ X, ∀ i : Fin n, h (u i) = v i := by
  simp [isNHomogeneous_iff_isTupleTransitive_top, Homeomorph.isTupleTransitive_iff]

end NHomogeneous
end TopologicalSpace

namespace Homeomorph

/-- If some subgroup `G ≤ Homeo(X)` acts $n$-transitively on `X`, then `X` is $n$-homogeneous. -/
theorem IsTupleTransitive.isNHomogeneous {X : Type*} [TopologicalSpace X]
    {G : Subgroup (X ≃ₜ X)} {n : ℕ} (hG : IsTupleTransitive G n) :
    TopologicalSpace.IsNHomogeneous X n :=
  TopologicalSpace.isNHomogeneous_iff_isTupleTransitive_top.mpr (hG.mono le_top)

/-! ### Permanence Properties, Degree Monotonicity, and Connected Open-Orbit Criterion -/

section Transfer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugating `G : Subgroup (X ≃ₜ X)` along `e : X ≃ₜ Y` via `e.homeoCongr` preserves and
reflects $n$-tuple transitivity. -/
theorem isTupleTransitive_map_homeoCongr_iff (e : X ≃ₜ Y) {G : Subgroup (X ≃ₜ X)} {n : ℕ} :
    IsTupleTransitive (G.map e.homeoCongr.toMonoidHom) n ↔ IsTupleTransitive G n := by
  refine ⟨fun hY u v hu hv ↦ ?_, fun hX u v hu hv ↦ ?_⟩
  · obtain ⟨h', hh', heq⟩ := hY (e.injective.comp hu) (e.injective.comp hv)
    rcases Subgroup.mem_map.mp hh' with ⟨h, hhG, rfl⟩
    exact ⟨h, hhG, fun i ↦ e.injective (by simpa [homeoCongr_apply_apply] using heq i)⟩
  · obtain ⟨h, hhG, heq⟩ := hX (u := fun i ↦ e.symm (u i)) (v := fun i ↦ e.symm (v i))
      (e.symm.injective.comp hu) (e.symm.injective.comp hv)
    refine ⟨e.homeoCongr h, Subgroup.mem_map_of_mem _ hhG, fun i ↦ ?_⟩
    rw [homeoCongr_apply_apply, heq i, e.apply_symm_apply]

/-- Homeomorphic spaces have identical $n$-homogeneity for every `n : ℕ`. -/
theorem isNHomogeneous_iff (e : X ≃ₜ Y) {n : ℕ} :
    TopologicalSpace.IsNHomogeneous X n ↔ TopologicalSpace.IsNHomogeneous Y n := by
  rw [TopologicalSpace.isNHomogeneous_iff_isTupleTransitive_top,
    TopologicalSpace.isNHomogeneous_iff_isTupleTransitive_top,
    ← e.isTupleTransitive_map_homeoCongr_iff]
  have htop : (⊤ : Subgroup (X ≃ₜ X)).map e.homeoCongr.toMonoidHom = ⊤ :=
    eq_top_iff.mpr fun g _ ↦ ⟨e.homeoCongr.symm g, trivial, e.homeoCongr.apply_symm_apply g⟩
  rw [htop]

/-- Transport of `TopologicalSpace.IsTopologicallyHomogeneous` along `e : X ≃ₜ Y`. -/
theorem isTopologicallyHomogeneous (e : X ≃ₜ Y) [TopologicalSpace.IsTopologicallyHomogeneous X] :
    TopologicalSpace.IsTopologicallyHomogeneous Y where
  exists_homeomorph_apply_eq y₁ y₂ := by
    obtain ⟨h, hh⟩ :=
      TopologicalSpace.IsTopologicallyHomogeneous.exists_homeomorph_apply_eq (e.symm y₁) (e.symm y₂)
    exact ⟨e.homeoCongr h, by simp [homeoCongr_apply_apply, hh]⟩

/-- Homeomorphic spaces are topologically homogeneous together. -/
theorem isTopologicallyHomogeneous_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsTopologicallyHomogeneous X ↔
      TopologicalSpace.IsTopologicallyHomogeneous Y :=
  ⟨fun _ ↦ e.isTopologicallyHomogeneous, fun _ ↦ e.symm.isTopologicallyHomogeneous⟩

end Transfer
section SuccAndOpenOrbits
variable {X : Type*} [TopologicalSpace X]

/-- If `G : Subgroup (X ≃ₜ X)` acts $(n + 1)$-transitively on `X` and `(n + 1 : ℕ∞) ≤ ENat.card X`,
then `G` acts $n$-transitively on `X`. -/
theorem IsTupleTransitive.of_succ {G : Subgroup (X ≃ₜ X)} {n : ℕ}
    (hG : IsTupleTransitive G (n + 1)) (hcard : (n + 1 : ℕ∞) ≤ ENat.card X) :
    IsTupleTransitive G n := by
  have := isTupleTransitive_iff_isMultiplyPretransitive.mp hG
  exact isTupleTransitive_iff_isMultiplyPretransitive.mpr <|
    MulAction.isMultiplyPretransitive_of_le' (Nat.le_succ n) (by exact_mod_cast hcard)

/-- Finite-subset witness form of `Homeomorph.IsTupleTransitive.of_succ`. -/
theorem IsTupleTransitive.of_succ_of_exists_finset_card_eq {G : Subgroup (X ≃ₜ X)} {n : ℕ}
    (hG : IsTupleTransitive G (n + 1)) (hs : ∃ s : Finset X, s.card = n + 1) :
    IsTupleTransitive G n := by
  rcases hs with ⟨s, hs⟩
  have hle : ENat.card ↥s ≤ ENat.card X := ENat.card_le_card_of_injective Subtype.val_injective
  exact hG.of_succ (by simpa [hs] using hle)

/-- On an infinite space `X`, $(n + 1)$-tuple transitivity of `G` implies $n$-tuple transitivity. -/
theorem IsTupleTransitive.of_succ_of_infinite [Infinite X] {G : Subgroup (X ≃ₜ X)} {n : ℕ}
    (hG : IsTupleTransitive G (n + 1)) : IsTupleTransitive G n :=
  hG.of_succ (by simp [ENat.card_eq_top_of_infinite])

/-- On an infinite space `X`, `IsTupleTransitive G` is downward monotone in the tuple size. -/
theorem IsTupleTransitive.of_le_of_infinite [Infinite X] {G : Subgroup (X ≃ₜ X)} {m n : ℕ}
    (hG : IsTupleTransitive G n) (hmn : m ≤ n) : IsTupleTransitive G m := by
  have := isTupleTransitive_iff_isMultiplyPretransitive.mp hG
  exact isTupleTransitive_iff_isMultiplyPretransitive.mpr <|
    MulAction.isMultiplyPretransitive_of_le' hmn (by simp [ENat.card_eq_top_of_infinite])

/-- **Connected open-orbit criterion**: if `X` is preconnected (in particular, connected) and every
orbit `{y : X | ∃ h ∈ G, h x = y}` of `G : Subgroup (X ≃ₜ X)` is open in `X`, then `G` acts
transitively on `X`. -/
theorem exists_mem_apply_eq_of_isOpen_orbit [PreconnectedSpace X] (G : Subgroup (X ≃ₜ X))
    (hopen : ∀ x : X, IsOpen {y : X | ∃ h ∈ G, h x = y}) (x y : X) : ∃ h ∈ G, h x = y := by
  set O : Set X := {z : X | ∃ h ∈ G, h x = z}
  have hO_compl_open : IsOpen Oᶜ := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    refine Filter.mem_of_superset ((hopen z).mem_nhds ⟨1, G.one_mem, rfl⟩) ?_
    rintro w ⟨g, hgG, rfl⟩ ⟨h, hhG, hhx⟩
    exact hz ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hgG) hhG, by change g.symm (h x) = z; simp [hhx]⟩
  have huniv : O = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hO_compl_open, hopen x⟩ ⟨x, 1, G.one_mem, rfl⟩
  exact (huniv ▸ mem_univ y : y ∈ O)

end SuccAndOpenOrbits
end Homeomorph

namespace TopologicalSpace

section Permanence
/-- Every subsingleton space (empty or one-point) is topologically homogeneous. -/
instance instIsTopologicallyHomogeneousOfSubsingleton (X : Type*) [TopologicalSpace X]
    [Subsingleton X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := ⟨Homeomorph.refl X, Subsingleton.elim x y⟩

/-- Binary Cartesian products preserve `IsTopologicallyHomogeneous`. -/
instance instIsTopologicallyHomogeneousProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicallyHomogeneous X] [IsTopologicallyHomogeneous Y] :
    IsTopologicallyHomogeneous (X × Y) where
  exists_homeomorph_apply_eq p q := by
    obtain ⟨hx, hhx⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq p.1 q.1
    obtain ⟨hy, hhy⟩ := IsTopologicallyHomogeneous.exists_homeomorph_apply_eq p.2 q.2
    exact ⟨hx.prodCongr hy, Prod.ext hhx hhy⟩

/-- Arbitrary indexed products preserve `IsTopologicallyHomogeneous`. -/
instance instIsTopologicallyHomogeneousPi {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, IsTopologicallyHomogeneous (X i)] :
    IsTopologicallyHomogeneous (∀ i, X i) where
  exists_homeomorph_apply_eq x y := by
    choose h hh using fun i ↦ IsTopologicallyHomogeneous.exists_homeomorph_apply_eq (x i) (y i)
    exact ⟨Homeomorph.piCongrRight h, funext hh⟩

/-- Every discrete topological space is $n$-homogeneous for every `n : ℕ`. -/
theorem isNHomogeneous_of_discreteTopology (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    (n : ℕ) : IsNHomogeneous X n := by
  classical
  induction n with
  | zero => exact (Homeomorph.IsTupleTransitive.zero ⊤).isNHomogeneous
  | succ n ih =>
    rw [isNHomogeneous_iff] at ih ⊢
    intro u v hu hv
    obtain ⟨h₁, hh₁⟩ := ih (u := fun i ↦ u i.castSucc) (v := fun i ↦ v i.castSucc)
      (hu.comp (Fin.castSucc_injective n)) (hv.comp (Fin.castSucc_injective n))
    let τ : X ≃ₜ X := Homeomorph.ofDiscrete (Equiv.swap (h₁ (u (Fin.last n))) (v (Fin.last n)))
    refine ⟨h₁.trans τ, fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => exact Equiv.swap_apply_left _ _
    | cast j =>
      have hne₁ : v j.castSucc ≠ h₁ (u (Fin.last n)) := by
        rw [← hh₁ j]; exact fun heq ↦ Fin.castSucc_ne_last j (hu (h₁.injective heq))
      have hne₂ : v j.castSucc ≠ v (Fin.last n) := fun heq ↦ Fin.castSucc_ne_last j (hv heq)
      change Equiv.swap (h₁ (u (Fin.last n))) (v (Fin.last n)) (h₁ (u j.castSucc)) = v j.castSucc
      rw [hh₁ j, Equiv.swap_apply_of_ne_of_ne hne₁ hne₂]

/-- Every discrete topological space is topologically homogeneous. -/
instance instIsTopologicallyHomogeneousOfDiscreteTopology (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := by
    classical exact ⟨Homeomorph.ofDiscrete (Equiv.swap x y), Equiv.swap_apply_left x y⟩

/-- Any space admitting a continuous pretransitive group action is topologically homogeneous. -/
theorem IsTopologicallyHomogeneous.of_isPretransitive_smul (G : Type*) {X : Type*}
    [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
    [MulAction.IsPretransitive G X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y :=
    let ⟨g, hg⟩ := MulAction.exists_smul_eq G x y; ⟨Homeomorph.smul g, hg⟩

/-- Any space admitting a continuous pretransitive additive group action is topologically
homogeneous. -/
theorem IsTopologicallyHomogeneous.of_isPretransitive_vadd (G : Type*) {X : Type*}
    [TopologicalSpace X] [AddGroup G] [AddAction G X] [ContinuousConstVAdd G X]
    [AddAction.IsPretransitive G X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y :=
    let ⟨g, hg⟩ := AddAction.exists_vadd_eq G x y; ⟨Homeomorph.vadd g, hg⟩

/-- Every topological group is topologically homogeneous via right translations. -/
instance (priority := 100) instIsTopologicallyHomogeneousOfIsTopologicalGroup (X : Type*)
    [TopologicalSpace X] [Group X] [IsTopologicalGroup X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := ⟨Homeomorph.mulRight (x⁻¹ * y), mul_inv_cancel_left x y⟩

/-- Every additive topological group is topologically homogeneous via right translations. -/
instance (priority := 100) instIsTopologicallyHomogeneousOfIsTopologicalAddGroup (X : Type*)
    [TopologicalSpace X] [AddGroup X] [IsTopologicalAddGroup X] : IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y := ⟨Homeomorph.addRight (-x + y), add_neg_cancel_left x y⟩

/-- Every continuous additive torsor over an additive group is topologically homogeneous. -/
instance (priority := 100) instIsTopologicallyHomogeneousOfAddTorsor {V : Type*} (P : Type*)
    [AddGroup V] [TopologicalSpace P] [AddTorsor V P] [ContinuousConstVAdd V P] :
    IsTopologicallyHomogeneous P where
  exists_homeomorph_apply_eq x y := ⟨Homeomorph.vadd (y -ᵥ x), vsub_vadd y x⟩

/-- Every topological space is $0$-homogeneous. -/
theorem isNHomogeneous_zero (X : Type*) [TopologicalSpace X] : IsNHomogeneous X 0 :=
  (Homeomorph.IsTupleTransitive.zero ⊤).isNHomogeneous

/-- $1$-homogeneity is equivalent to topological homogeneity. -/
theorem isNHomogeneous_one_iff_isTopologicallyHomogeneous {X : Type*} [TopologicalSpace X] :
    IsNHomogeneous X 1 ↔ IsTopologicallyHomogeneous X := by
  rw [isNHomogeneous_iff_isTupleTransitive_top, Homeomorph.isTupleTransitive_one_iff,
    isTopologicallyHomogeneous_iff]; simp

/-- If `X` is $(n + 1)$-homogeneous and `(n + 1 : ℕ∞) ≤ ENat.card X`, then `X` is
$n$-homogeneous. -/
theorem IsNHomogeneous.of_succ {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : IsNHomogeneous X (n + 1)) (hcard : (n + 1 : ℕ∞) ≤ ENat.card X) : IsNHomogeneous X n :=
  isNHomogeneous_iff_isTupleTransitive_top.mpr
    ((isNHomogeneous_iff_isTupleTransitive_top.mp h).of_succ hcard)

/-- Finite-subset witness form of `TopologicalSpace.IsNHomogeneous.of_succ`. -/
theorem IsNHomogeneous.of_succ_of_exists_finset_card_eq {X : Type*} [TopologicalSpace X] {n : ℕ}
    (h : IsNHomogeneous X (n + 1)) (hs : ∃ s : Finset X, s.card = n + 1) : IsNHomogeneous X n :=
  isNHomogeneous_iff_isTupleTransitive_top.mpr
    ((isNHomogeneous_iff_isTupleTransitive_top.mp h).of_succ_of_exists_finset_card_eq hs)

/-- On an infinite space `X`, $(n + 1)$-homogeneity implies $n$-homogeneity. -/
theorem IsNHomogeneous.of_succ_of_infinite {X : Type*} [TopologicalSpace X] [Infinite X] {n : ℕ}
    (h : IsNHomogeneous X (n + 1)) : IsNHomogeneous X n :=
  isNHomogeneous_iff_isTupleTransitive_top.mpr
    (isNHomogeneous_iff_isTupleTransitive_top.mp h).of_succ_of_infinite

/-- On an infinite space `X`, `IsNHomogeneous X` is downward monotone in the degree. -/
theorem IsNHomogeneous.of_le_of_infinite {X : Type*} [TopologicalSpace X] [Infinite X] {m n : ℕ}
    (h : IsNHomogeneous X n) (hmn : m ≤ n) : IsNHomogeneous X m :=
  isNHomogeneous_iff_isTupleTransitive_top.mpr
    ((isNHomogeneous_iff_isTupleTransitive_top.mp h).of_le_of_infinite hmn)

/-- **Connected open-orbit criterion for topological homogeneity**: if `X` is preconnected and
every orbit of `G : Subgroup (X ≃ₜ X)` is open in `X`, then `X` is topologically homogeneous. -/
theorem IsTopologicallyHomogeneous.of_isOpen_orbit {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (G : Subgroup (X ≃ₜ X))
    (hopen : ∀ x : X, IsOpen {y : X | ∃ h ∈ G, h x = y}) :
    IsTopologicallyHomogeneous X where
  exists_homeomorph_apply_eq x y :=
    let ⟨h, _, hh⟩ := Homeomorph.exists_mem_apply_eq_of_isOpen_orbit G hopen x y; ⟨h, hh⟩

end Permanence
/-! ### Dimension-One Obstructions and Separating Witnesses -/

section DimensionOneObstructions
/-- No self-homeomorphism of `Set.Icc (0 : ℝ) 1` sends the endpoint `0` to `1 / 2`. -/
theorem not_exists_homeomorph_Icc_zero_one_apply_zero_eq_half :
    ¬ ∃ h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1, h ⟨0, by norm_num⟩ = ⟨1 / 2, by norm_num⟩ := by
  rintro ⟨h, hh0⟩
  let x₀ : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩; let x₁ : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let xh : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  let inc : Ioc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t ↦ ⟨t.val, Ioc_subset_Icc_self t.property⟩
  have hrange_inc : range inc = ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) := by
    ext y
    exact ⟨fun ⟨t, ht⟩ h0 ↦ t.property.1.ne' (congrArg Subtype.val (ht.trans h0)), fun hy0 ↦
      ⟨⟨y.val, lt_of_le_of_ne y.property.1 fun h0 ↦ hy0 (Subtype.ext h0.symm), y.property.2⟩, rfl⟩⟩
  have : PreconnectedSpace (Ioc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioc
  have hS_pre : IsPreconnected ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    hrange_inc ▸ isPreconnected_range (continuous_subtypeVal.subtype_mk _)
  have himg : h '' ({x₀}ᶜ : Set (Icc (0 : ℝ) 1)) = {xh}ᶜ := by
    ext z
    refine ⟨fun ⟨y, hy0, hyz⟩ hzh ↦ hy0 (h.injective (hyz.trans (hzh.trans hh0.symm))), fun hzh ↦
      ⟨h.symm z, fun hy0 ↦ hzh ?_, h.apply_symm_apply z⟩⟩
    have hz := congrArg h hy0; rwa [h.apply_symm_apply, hh0] at hz
  have hT_pre : IsPreconnected (Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1))) :=
    himg ▸ (hS_pre.image h h.continuous.continuousOn).image Subtype.val
      continuous_subtypeVal.continuousOn
  have h0_mem : (0 : ℝ) ∈ Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    ⟨x₀, fun h0 ↦ by have := congrArg Subtype.val h0; norm_num [x₀, xh] at this, rfl⟩
  have h1_mem : (1 : ℝ) ∈ Subtype.val '' ({xh}ᶜ : Set (Icc (0 : ℝ) 1)) :=
    ⟨x₁, fun h1 ↦ by have := congrArg Subtype.val h1; norm_num [x₁, xh] at this, rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rcases hT_pre.Icc_subset h0_mem h1_mem hhalf with ⟨y, hy_ne, hy_val⟩
  exact hy_ne (Subtype.ext hy_val)

/-- The compact unit interval `Set.Icc (0 : ℝ) 1` is connected and compact Hausdorff, yet is not
topologically homogeneous. -/
theorem not_isTopologicallyHomogeneous_Icc_zero_one :
    ¬ IsTopologicallyHomogeneous (Icc (0 : ℝ) 1) :=
  fun h ↦ not_exists_homeomorph_Icc_zero_one_apply_zero_eq_half
    (h.exists_homeomorph_apply_eq ⟨0, by norm_num⟩ ⟨1 / 2, by norm_num⟩)

/-- The real line `ℝ` is $2$-homogeneous via affine transformations. -/
theorem isNHomogeneous_real_two : IsNHomogeneous ℝ 2 := by
  rw [isNHomogeneous_iff]
  intro u v hu hv
  have hu01 : u 1 - u 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hu h) (by decide)
  have hv01 : v 1 - v 0 ≠ 0 := sub_ne_zero.mpr fun h ↦ absurd (hv h) (by decide)
  let a : ℝ := (v 1 - v 0) / (u 1 - u 0); have ha : a ≠ 0 := div_ne_zero hv01 hu01
  refine ⟨((Homeomorph.addRight (-u 0)).trans (Homeomorph.mulLeft₀ a ha)).trans
    (Homeomorph.addRight (v 0)), fun i ↦ ?_⟩
  fin_cases i
  · simp
  · simp [a, ← sub_eq_add_neg, div_mul_cancel₀ _ hu01]

/-- No self-homeomorphism of `ℝ` maps `(0, 1, 2)` to `(0, 2, 1)`. -/
theorem not_exists_homeomorph_real_zero_one_two :
    ¬ ∃ h : ℝ ≃ₜ ℝ, ∀ i : Fin 3, h (![0, 1, 2] i) = ![0, 2, 1] i := by
  rintro ⟨h, hh⟩
  have h01 : (1 : ℝ) ∈ Icc (h 0) (h 1) := by
    rw [show h 0 = 0 from hh 0, show h 1 = 2 from hh 1]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨t, ht, hht⟩ := intermediate_value_Icc (zero_le_one' ℝ) h.continuous.continuousOn h01
  have ht2 : t = 2 := h.injective (hht.trans (hh 2).symm)
  linarith [ht.2]

/-- The real line `ℝ` is not $3$-homogeneous. -/
theorem not_isNHomogeneous_real_three : ¬ IsNHomogeneous ℝ 3 := by
  intro h3; rw [isNHomogeneous_iff] at h3
  have hu : Function.Injective (![(0 : ℝ), 1, 2]) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  have hv : Function.Injective (![(0 : ℝ), 2, 1]) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
  exact not_exists_homeomorph_real_zero_one_two (h3 hu hv)

/-- The real line `ℝ` fails $n$-homogeneity for every `n ≥ 3`. -/
theorem not_isNHomogeneous_real_of_three_le {n : ℕ} (hn : 3 ≤ n) : ¬ IsNHomogeneous ℝ n :=
  fun h ↦ not_isNHomogeneous_real_three (h.of_le_of_infinite hn)

end DimensionOneObstructions
end TopologicalSpace

namespace Homeomorph

/-- Non-tautology witness: the trivial subgroup `⊥` of `ℝ ≃ₜ ℝ` is not $1$-tuple transitive. -/
theorem not_isTupleTransitive_bot_real_one :
    ¬ IsTupleTransitive (⊥ : Subgroup (ℝ ≃ₜ ℝ)) 1 := by
  rw [isTupleTransitive_one_iff]; rintro h
  obtain ⟨g, hg, hg01⟩ := h 0 1; rw [Subgroup.mem_bot] at hg; subst hg; norm_num at hg01

/-! ### Ball-Supported Normed Radial Pushes and Multi-Transitivity on Connected Normed Domains -/

section NormedBallPush
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Growth bound showing that `w ↦ ‖w‖ / R` grows strictly more slowly than unit speed along any
displacement vector `v : V` satisfying `‖v‖ < R`. -/
theorem norm_add_smul_div_lt {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) (w : V) {r : ℝ}
    (hr : 0 < r) : ‖w + r • v‖ / R < ‖w‖ / R + r := by
  have h1 : ‖w + r • v‖ ≤ ‖w‖ + r * ‖v‖ := by
    refine (norm_add_le w (r • v)).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h2 : ‖w‖ + r * ‖v‖ < ‖w‖ + r * R := by linarith [mul_lt_mul_of_pos_left hv hr]
  have h3 : (‖w‖ + r * R) / R = ‖w‖ / R + r := by rw [add_div, mul_div_cancel_right₀ r hR.ne']
  exact h3 ▸ div_lt_div_of_pos_right (h1.trans_lt h2) hR

/-- Ambient isotopy of `V` given by the ball-supported radial push centered at `c : V` of radius
`R > 0` along `v : V` (`‖v‖ < R`), constructed via `TauCeti.AmbientIsotopy.push`. -/
noncomputable def normedBallPushIsotopy (c : V) {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    TauCeti.AmbientIsotopy V :=
  TauCeti.AmbientIsotopy.push (fun w : V ↦ ‖w‖ / R) c v (continuous_norm.div_const R)
    (fun w ↦ div_nonneg (norm_nonneg w) hR.le) (fun w _ hr ↦ norm_add_smul_div_lt hR hv w hr)

/-- Definitional unfolding of `Homeomorph.normedBallPushIsotopy`. -/
theorem normedBallPushIsotopy_def (c : V) {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    normedBallPushIsotopy c hR hv =
      TauCeti.AmbientIsotopy.push (fun w : V ↦ ‖w‖ / R) c v (continuous_norm.div_const R)
        (fun w ↦ div_nonneg (norm_nonneg w) hR.le)
        (fun w _ hr ↦ norm_add_smul_div_lt hR hv w hr) := rfl

/-- Pointwise formula for `Homeomorph.normedBallPushIsotopy` at `(t, x) : unitInterval × V`. -/
@[simp, grind =] theorem normedBallPushIsotopy_apply (c : V) {R : ℝ} (hR : 0 < R) {v : V}
    (hv : ‖v‖ < R) (q : unitInterval × V) :
    (normedBallPushIsotopy c hR hv).toContinuousMap q =
      q.2 + ((q.1 : ℝ) * max (1 - ‖q.2 - c‖ / R) 0) • v := by
  rw [normedBallPushIsotopy_def, TauCeti.AmbientIsotopy.push_apply, vsub_eq_sub, vadd_eq_add,
    add_comm]

/-- **Ball-supported radial push homeomorphism**: for `c : V`, `R > 0`, and `v : V` with `‖v‖ < R`,
the time-$1$ homeomorphism of `Homeomorph.normedBallPushIsotopy c hR hv`. -/
noncomputable def normedBallPush (c : V) {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) : V ≃ₜ V :=
  (normedBallPushIsotopy c hR hv).finalHomeomorph

/-- `Homeomorph.normedBallPush` is the `finalHomeomorph` of `Homeomorph.normedBallPushIsotopy`. -/
@[simp] theorem normedBallPushIsotopy_finalHomeomorph (c : V) {R : ℝ} (hR : 0 < R) {v : V}
    (hv : ‖v‖ < R) : (normedBallPushIsotopy c hR hv).finalHomeomorph = normedBallPush c hR hv := rfl

/-- Explicit pointwise formula for `Homeomorph.normedBallPush`. -/
@[simp, grind =] theorem normedBallPush_apply (c : V) {R : ℝ} (hR : 0 < R) {v : V}
    (hv : ‖v‖ < R) (x : V) :
    normedBallPush c hR hv x = x + max (1 - ‖x - c‖ / R) 0 • v := by
  rw [← normedBallPushIsotopy_finalHomeomorph, normedBallPushIsotopy_def,
    TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.push_final_apply,
    vsub_eq_sub, vadd_eq_add, add_comm]

/-- `Homeomorph.normedBallPush` translates the ball center `c` to `c + v`. -/
@[simp 1100] theorem normedBallPush_center (c : V) {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    normedBallPush c hR hv c = c + v := by simp [normedBallPush_apply]

/-- `Homeomorph.normedBallPush` fixes every point `x : V` at distance at least `R` from `c`. -/
theorem normedBallPush_of_le_dist {c x : V} {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R)
    (hx : R ≤ dist x c) : normedBallPush c hR hv x = x := by
  rw [normedBallPush_apply]; rw [dist_eq_norm] at hx
  rw [max_eq_right (sub_nonpos.mpr ((one_le_div hR).mpr hx)), zero_smul, add_zero]

/-- The moved-point set `(normedBallPush c hR hv).movedPts` lies inside `Metric.ball c R`. -/
theorem movedPts_normedBallPush_subset_ball (c : V) {R : ℝ} (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    (normedBallPush c hR hv).movedPts ⊆ ball c R := by
  intro x hx; rw [mem_ball]; by_contra! hge
  exact (mem_movedPts_iff.mp hx) (normedBallPush_of_le_dist hR hv hge)

/-- The topological support `(normedBallPush c hR hv).topologicalSupport` lies inside
`Metric.closedBall c R`. -/
theorem topologicalSupport_normedBallPush_subset_closedBall (c : V) {R : ℝ} (hR : 0 < R) {v : V}
    (hv : ‖v‖ < R) : (normedBallPush c hR hv).topologicalSupport ⊆ closedBall c R := by
  rw [topologicalSupport_def]
  exact (closure_mono (movedPts_normedBallPush_subset_ball c hR hv)).trans
    closure_ball_subset_closedBall

/-- In finite dimensions, `Homeomorph.normedBallPush c hR hv` has compact topological support. -/
theorem hasCompactTopologicalSupport_normedBallPush [FiniteDimensional ℝ V] (c : V) {R : ℝ}
    (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    (normedBallPush c hR hv).HasCompactTopologicalSupport :=
  hasCompactTopologicalSupport_iff.mpr <|
    (isCompact_closedBall c R).of_isClosed_subset
      (normedBallPush c hR hv).isClosed_topologicalSupport
      (topologicalSupport_normedBallPush_subset_closedBall c hR hv)

/-- In finite dimensions, `Homeomorph.normedBallPush c hR hv` belongs to
`Homeomorph.compactSupportSubgroup V`. -/
theorem normedBallPush_mem_compactSupportSubgroup [FiniteDimensional ℝ V] (c : V) {R : ℝ}
    (hR : 0 < R) {v : V} (hv : ‖v‖ < R) :
    normedBallPush c hR hv ∈ compactSupportSubgroup V :=
  mem_compactSupportSubgroup_iff.mpr (hasCompactTopologicalSupport_normedBallPush c hR hv)

/-! ### Subgroup of Ball Pushes Inside an Open Domain -/

/-- Subgroup of `V ≃ₜ V` generated by all ball-supported radial pushes `normedBallPush c hR hv`
whose closed ball `Metric.closedBall c R` is contained in `U`. -/
def normedBallPushSubgroup (U : Set V) : Subgroup (V ≃ₜ V) :=
  Subgroup.closure {ψ : V ≃ₜ V | ∃ (c : V) (R : ℝ) (hR : 0 < R) (v : V) (hv : ‖v‖ < R),
    closedBall c R ⊆ U ∧ ψ = normedBallPush c hR hv}

/-- Definitional unfolding of `Homeomorph.normedBallPushSubgroup`. -/
theorem normedBallPushSubgroup_def (U : Set V) :
    normedBallPushSubgroup U = Subgroup.closure {ψ : V ≃ₜ V |
      ∃ (c : V) (R : ℝ) (hR : 0 < R) (v : V) (hv : ‖v‖ < R),
        closedBall c R ⊆ U ∧ ψ = normedBallPush c hR hv} := rfl

/-- Any ball push `normedBallPush c hR hv` with `closedBall c R ⊆ U` belongs to
`normedBallPushSubgroup U`. -/
theorem normedBallPush_mem_normedBallPushSubgroup {U : Set V} {c : V} {R : ℝ} (hR : 0 < R)
    {v : V} (hv : ‖v‖ < R) (hball : closedBall c R ⊆ U) :
    normedBallPush c hR hv ∈ normedBallPushSubgroup U :=
  Subgroup.subset_closure ⟨c, R, hR, v, hv, hball, rfl⟩

/-- Monotonicity of `Homeomorph.normedBallPushSubgroup` with respect to domain inclusion. -/
theorem normedBallPushSubgroup_mono {U₁ U₂ : Set V} (hU : U₁ ⊆ U₂) :
    normedBallPushSubgroup U₁ ≤ normedBallPushSubgroup U₂ :=
  Subgroup.closure_mono fun _ ⟨c, R, hR, v, hv, hball, hψ⟩ ↦ ⟨c, R, hR, v, hv, hball.trans hU, hψ⟩

private lemma topologicalSupport_subset_and_isBounded_of_mem {U : Set V} {h : V ≃ₜ V}
    (hh : h ∈ normedBallPushSubgroup U) :
    h.topologicalSupport ⊆ U ∧ Bornology.IsBounded h.topologicalSupport := by
  induction hh using Subgroup.closure_induction with
  | mem ψ hψ =>
    rcases hψ with ⟨c, R, hR, v, hv, hball, rfl⟩
    have hsub := topologicalSupport_normedBallPush_subset_closedBall c hR hv
    exact ⟨hsub.trans hball, (isBounded_closedBall (x := c) (r := R)).subset hsub⟩
  | one => rw [topologicalSupport_one]; exact ⟨empty_subset U, Bornology.isBounded_empty⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    have hcl := topologicalSupport_mul_subset g₁ g₂
    exact ⟨hcl.trans (union_subset ih₁.1 ih₂.1), (ih₁.2.union ih₂.2).subset hcl⟩
  | inv g _ ih => rwa [topologicalSupport_inv]

/-- Every `h ∈ normedBallPushSubgroup U` has `h.topologicalSupport ⊆ U`. -/
theorem topologicalSupport_subset_of_mem_normedBallPushSubgroup {U : Set V} {h : V ≃ₜ V}
    (hh : h ∈ normedBallPushSubgroup U) : h.topologicalSupport ⊆ U :=
  (topologicalSupport_subset_and_isBounded_of_mem hh).1

/-- Every `h ∈ normedBallPushSubgroup U` has bounded topological support in `V`. -/
theorem isBounded_topologicalSupport_of_mem_normedBallPushSubgroup {U : Set V} {h : V ≃ₜ V}
    (hh : h ∈ normedBallPushSubgroup U) : Bornology.IsBounded h.topologicalSupport :=
  (topologicalSupport_subset_and_isBounded_of_mem hh).2

/-- `normedBallPushSubgroup U` is a subgroup of `rigidStabilizer U`. -/
theorem normedBallPushSubgroup_le_rigidStabilizer (U : Set V) :
    normedBallPushSubgroup U ≤ rigidStabilizer U := fun h hh ↦
  mem_rigidStabilizer_iff_movedPts_subset.mpr
    ((h.subset_topologicalSupport).trans
      (topologicalSupport_subset_of_mem_normedBallPushSubgroup hh))

/-- Every `h ∈ normedBallPushSubgroup U` fixes `Uᶜ` pointwise. -/
theorem apply_eq_self_of_mem_normedBallPushSubgroup {U : Set V} {h : V ≃ₜ V}
    (hh : h ∈ normedBallPushSubgroup U) {z : V} (hz : z ∉ U) : h z = z :=
  mem_rigidStabilizer_iff.mp (normedBallPushSubgroup_le_rigidStabilizer U hh) z hz

/-- Every `h ∈ normedBallPushSubgroup U` stabilizes `U` setwise (`h z ∈ U ↔ z ∈ U`). -/
theorem mem_iff_of_mem_normedBallPushSubgroup {U : Set V} {h : V ≃ₜ V}
    (hh : h ∈ normedBallPushSubgroup U) {z : V} : h z ∈ U ↔ z ∈ U := by
  have himg := image_eq_self_of_mem_rigidStabilizer (normedBallPushSubgroup_le_rigidStabilizer U hh)
  exact ⟨fun hhz ↦ by
    by_contra hz; exact hz (apply_eq_self_of_mem_normedBallPushSubgroup hh hz ▸ hhz),
    fun hz ↦ himg ▸ mem_image_of_mem h hz⟩

/-- In finite dimensions, `normedBallPushSubgroup U` is contained in `compactSupportSubgroup V`. -/
theorem normedBallPushSubgroup_le_compactSupportSubgroup [FiniteDimensional ℝ V] (U : Set V) :
    normedBallPushSubgroup U ≤ compactSupportSubgroup V := fun h hh ↦
  mem_compactSupportSubgroup_iff.mpr <| hasCompactTopologicalSupport_iff.mpr <|
    Metric.isCompact_of_isClosed_isBounded h.isClosed_topologicalSupport
      (isBounded_topologicalSupport_of_mem_normedBallPushSubgroup hh)

/-- Restriction group homomorphism from `normedBallPushSubgroup U` to `U ≃ₜ U`, factoring through
`Homeomorph.rigidStabilizerRestrictMonoidHom U`. -/
def normedBallPushRestrictHom (U : Set V) : normedBallPushSubgroup U →* (U ≃ₜ U) :=
  (rigidStabilizerRestrictMonoidHom U).comp
    (Subgroup.inclusion (normedBallPushSubgroup_le_rigidStabilizer U))

/-- Underlying coercion formula for `Homeomorph.normedBallPushRestrictHom`. -/
@[simp, grind =] theorem coe_normedBallPushRestrictHom_apply {U : Set V}
    (h : normedBallPushSubgroup U) (z : U) :
    (normedBallPushRestrictHom U h z : V) = (h : V ≃ₜ V) z := by
  simp [normedBallPushRestrictHom]

/-- Inverse coercion formula for `Homeomorph.normedBallPushRestrictHom`. -/
@[simp, grind =] theorem coe_normedBallPushRestrictHom_symm_apply {U : Set V}
    (h : normedBallPushSubgroup U) (z : U) :
    ((normedBallPushRestrictHom U h).symm z : V) = (h : V ≃ₜ V).symm z := by
  simp [normedBallPushRestrictHom]

/-- `(normedBallPushRestrictHom U).range ≤ (rigidStabilizerRestrictMonoidHom U).range`. -/
theorem normedBallPushRestrictHom_range_le_rigidStabilizerRestrictMonoidHom_range (U : Set V) :
    (normedBallPushRestrictHom U).range ≤ (rigidStabilizerRestrictMonoidHom U).range := by
  rintro _ ⟨h, rfl⟩; exact ⟨⟨h.val, normedBallPushSubgroup_le_rigidStabilizer U h.property⟩, rfl⟩

/-- In finite dimensions, every restricted ball-push element on `U` belongs to
`Homeomorph.compactSupportSubgroup U`. -/
theorem normedBallPushRestrictHom_mem_compactSupportSubgroup [FiniteDimensional ℝ V] {U : Set V}
    (h : normedBallPushSubgroup U) :
    normedBallPushRestrictHom U h ∈ compactSupportSubgroup U := by
  let K : Set V := h.val.topologicalSupport
  have hKU : K ⊆ U := topologicalSupport_subset_of_mem_normedBallPushSubgroup h.property
  have hKU_compact : IsCompact (Subtype.val ⁻¹' K : Set U) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hKU]
    exact hasCompactTopologicalSupport_iff.mp
      (mem_compactSupportSubgroup_iff.mp
          (normedBallPushSubgroup_le_compactSupportSubgroup U h.property))
  rw [mem_compactSupportSubgroup_iff, hasCompactTopologicalSupport_iff_hasCompactFixedSupport]
  refine Function.HasCompactFixedSupport_iff'.mpr
    ⟨Subtype.val ⁻¹' K, h.val.isClosed_topologicalSupport.preimage continuous_subtypeVal,
      hKU_compact, fun z hz ↦ h.val.subset_topologicalSupport
          (mem_movedPts_iff.mpr fun heq ↦ hz ?_)⟩
  exact Subtype.ext ((coe_normedBallPushRestrictHom_apply h z).trans heq)

/-- In finite dimensions, `(normedBallPushRestrictHom U).range ≤ compactSupportSubgroup U`. -/
theorem normedBallPushRestrictHom_range_le_compactSupportSubgroup [FiniteDimensional ℝ V]
    (U : Set V) : (normedBallPushRestrictHom U).range ≤ compactSupportSubgroup U := by
  rintro _ ⟨h, rfl⟩; exact normedBallPushRestrictHom_mem_compactSupportSubgroup h

/-! ### Transitivity on Connected Open Normed Domains -/

/-- **Transitivity of ball pushes on connected open subsets**: for any connected open `U ⊆ V` and
any `x ∈ U`, `y ∈ U`, there exists `h ∈ normedBallPushSubgroup U` sending `x` to `y`. -/
theorem exists_mem_normedBallPushSubgroup_apply_eq {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ h ∈ normedBallPushSubgroup U, h x = y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hUc.isPreconnected
  let G' : Subgroup (U ≃ₜ U) := (normedBallPushRestrictHom U).range
  have hopen : ∀ p : U, IsOpen {q : U | ∃ g ∈ G', g p = q} := by
    intro p; rw [isOpen_iff_mem_nhds]; rintro q₀ ⟨g₀, ⟨h₀, rfl⟩, rfl⟩
    let c : V := normedBallPushRestrictHom U h₀ p
    obtain ⟨ε, hε, hballε⟩ := Metric.isOpen_iff.mp hUo c (normedBallPushRestrictHom U h₀ p).property
    have hR : 0 < ε / 2 := half_pos hε
    have hcball : closedBall c (ε / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hε)).trans hballε
    refine Filter.mem_of_superset ((isOpen_ball.preimage continuous_subtypeVal).mem_nhds
      (mem_ball_self hR)) fun q hq ↦ ?_
    have hv : ‖(q : V) - c‖ < ε / 2 := by simpa only [mem_preimage, mem_ball, dist_eq_norm] using hq
    let ψ : normedBallPushSubgroup U :=
      ⟨normedBallPush c hR hv, normedBallPush_mem_normedBallPushSubgroup hR hv hcball⟩
    refine ⟨normedBallPushRestrictHom U (ψ * h₀), ⟨ψ * h₀, rfl⟩, Subtype.ext ?_⟩
    rw [coe_normedBallPushRestrictHom_apply, Subgroup.coe_mul, mul_apply,
      ← coe_normedBallPushRestrictHom_apply h₀ p]
    change normedBallPush c hR hv c = q.val; rw [normedBallPush_center, add_sub_cancel]
  obtain ⟨g, ⟨h, rfl⟩, hxy⟩ := exists_mem_apply_eq_of_isOpen_orbit G' hopen ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨h.val, h.property, (coe_normedBallPushRestrictHom_apply h ⟨x, hx⟩).symm.trans
    (congrArg Subtype.val hxy)⟩

/-- On any connected open subset `U ⊆ V`, any `x ∈ U` can be sent to any `y ∈ U` by
`h ∈ rigidStabilizer U` with `h.topologicalSupport ⊆ U`. -/
theorem exists_homeomorph_compl_fixed_apply_eq {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ h ∈ rigidStabilizer U, h.topologicalSupport ⊆ U ∧ h x = y := by
  obtain ⟨h, hh, hxy⟩ := exists_mem_normedBallPushSubgroup_apply_eq hUo hUc hx hy
  exact ⟨h, normedBallPushSubgroup_le_rigidStabilizer U hh,
    topologicalSupport_subset_of_mem_normedBallPushSubgroup hh, hxy⟩

/-- In finite dimensions, on any connected open `U ⊆ V`, any `x ∈ U` can be sent to `y ∈ U` by
`h ∈ rigidStabilizer U` with `h.topologicalSupport ⊆ U` and `h ∈ compactSupportSubgroup V`
(restricting to `compactSupportSubgroup U`). -/
theorem exists_compactSupport_homeomorph_apply_eq_of_isConnected [FiniteDimensional ℝ V]
    {U : Set V} (hUo : IsOpen U) (hUc : IsConnected U) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ (h : V ≃ₜ V) (hh : h ∈ rigidStabilizer U), h.topologicalSupport ⊆ U ∧
      h ∈ compactSupportSubgroup V ∧
      rigidStabilizerRestrictMonoidHom U ⟨h, hh⟩ ∈ compactSupportSubgroup U ∧ h x = y := by
  obtain ⟨h, hh, hxy⟩ := exists_mem_normedBallPushSubgroup_apply_eq hUo hUc hx hy
  exact ⟨h, normedBallPushSubgroup_le_rigidStabilizer U hh,
    topologicalSupport_subset_of_mem_normedBallPushSubgroup hh,
    normedBallPushSubgroup_le_compactSupportSubgroup U hh,
    normedBallPushRestrictHom_mem_compactSupportSubgroup ⟨h, hh⟩, hxy⟩

/-! ### Punctured Normed Domains and Arbitrary $n$-Transitivity in Dimension at Least $2$ -/

private lemma one_lt_rank_of_exists_linearIndependent_pair
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) : 1 < Module.rank ℝ V := by
  rcases hlind with ⟨e₁, e₂, he⟩
  have hle := he.cardinal_lift_le_rank
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_uzero] at hle
  exact lt_of_lt_of_le (by norm_cast : (1 : Cardinal) < (2 : ℕ)) (by simpa using hle)

private lemma isConnected_sdiff_singleton_of_one_lt_rank (hrank : 1 < Module.rank ℝ V)
    {U : Set V} (hUo : IsOpen U) (hUc : IsConnected U) (p : V) : IsConnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo p hp
    have hB_conn : IsConnected (ball p r \ {p}) :=
      TauCeti.isConnected_ball_sdiff_singleton hrank p hr
    have hB_sub : ball p r \ {p} ⊆ U \ {p} := sdiff_subset_sdiff_left hball
    refine ⟨hB_conn.nonempty.mono hB_sub, fun A B hA hB hcov hUA hUB ↦ ?_⟩
    by_contra hAB_not
    have hAB : U \ {p} ∩ (A ∩ B) = ∅ := not_nonempty_iff_eq_empty.mp hAB_not
    let A₀ : Set V := A \ {p}; let B₀ : Set V := B \ {p}
    have hA₀ : IsOpen A₀ := hA.sdiff isClosed_singleton
    have hB₀ : IsOpen B₀ := hB.sdiff isClosed_singleton
    have hcov₀ : U \ {p} ⊆ A₀ ∪ B₀ := fun z hz ↦
      (hcov hz).imp (fun h ↦ ⟨h, hz.2⟩) (fun h ↦ ⟨h, hz.2⟩)
    have hB_cov : ball p r \ {p} ⊆ A₀ ∪ B₀ := hB_sub.trans hcov₀
    have extend_side : ∀ (X₀ Y₀ : Set V), IsOpen X₀ → IsOpen Y₀ → p ∉ Y₀ →
        U \ {p} ⊆ X₀ ∪ Y₀ → U \ {p} ∩ (X₀ ∩ Y₀) = ∅ →
        ball p r \ {p} ⊆ X₀ → ¬ (U ∩ Y₀).Nonempty := by
      intro X₀ Y₀ hX₀ hY₀ hpY hXY hdisj hBX hUY
      have hUcov : U ⊆ (X₀ ∪ ball p r) ∪ Y₀ := fun z hz ↦ (em (z = p)).elim
        (fun hzp ↦ Or.inl (Or.inr (hzp ▸ mem_ball_self hr)))
        fun hzp ↦ (hXY ⟨hz, hzp⟩).imp Or.inl id
      obtain ⟨z, hzU, hzX, hzY⟩ := hUc.isPreconnected (X₀ ∪ ball p r) Y₀
        (hX₀.union isOpen_ball) hY₀ hUcov ⟨p, hp, Or.inr (mem_ball_self hr)⟩ hUY
      have hzp : z ≠ p := fun h ↦ hpY (h ▸ hzY)
      exact Set.notMem_empty z (hdisj ▸ ⟨⟨hzU, hzp⟩, hzX.elim id fun hb ↦ hBX ⟨hb, hzp⟩, hzY⟩)
    have hdisj₀ : U \ {p} ∩ (A₀ ∩ B₀) = ∅ := subset_empty_iff.mp
      ((inter_subset_inter_right _ (inter_subset_inter sdiff_subset sdiff_subset)).trans hAB.subset)
    have hUA₀ : (U ∩ A₀).Nonempty := let ⟨z, hz, hzA⟩ := hUA; ⟨z, hz.1, hzA, hz.2⟩
    have hUB₀ : (U ∩ B₀).Nonempty := let ⟨z, hz, hzB⟩ := hUB; ⟨z, hz.1, hzB, hz.2⟩
    by_cases hBA₀ : (ball p r \ {p} ∩ A₀).Nonempty
    · have hBX : ball p r \ {p} ⊆ A₀ := fun z hz ↦ (hB_cov hz).elim id fun hzB ↦ False.elim <| by
        obtain ⟨w, hwB, hwA₀, hwB₀⟩ :=
          hB_conn.isPreconnected A₀ B₀ hA₀ hB₀ hB_cov hBA₀ ⟨z, hz, hzB⟩
        exact Set.notMem_empty w (hdisj₀ ▸ ⟨hB_sub hwB, hwA₀, hwB₀⟩)
      exact extend_side A₀ B₀ hA₀ hB₀ (fun h ↦ h.2 rfl) hcov₀ hdisj₀ hBX hUB₀
    · have hBY : ball p r \ {p} ⊆ B₀ := fun z hz ↦
        (hB_cov hz).elim (fun hzA ↦ False.elim (hBA₀ ⟨z, hz, hzA⟩)) id
      rw [union_comm] at hcov₀; rw [inter_comm A₀ B₀] at hdisj₀
      exact extend_side B₀ A₀ hB₀ hA₀ (fun h ↦ h.2 rfl) hcov₀ hdisj₀ hBY hUA₀
  · rwa [sdiff_eq_left.mpr (disjoint_singleton_right.mpr hp)]

/-- In a real normed vector space `V` containing two `ℝ`-linearly independent vectors, removing
any finite set `F ⊆ V` from a connected open set `U ⊆ V` leaves an open and connected set
`U \ F`. -/
theorem _root_.IsOpen.isConnected_sdiff_of_finite {U F : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂])
    (hF : F.Finite) : IsOpen (U \ F) ∧ IsConnected (U \ F) := by
  have hrank := one_lt_rank_of_exists_linearIndependent_pair hlind
  refine ⟨hUo.sdiff hF.isClosed, ?_⟩
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hUc
  | @insert p S _ hSfin ih =>
    have hdiff : U \ insert p S = (U \ S) \ {p} := by
      ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]; tauto
    rw [hdiff]
    exact isConnected_sdiff_singleton_of_one_lt_rank hrank (hUo.sdiff hSfin.isClosed) ih p

/-- **$n$-transitivity of ball pushes on connected open normed domains**: if `V` contains two
`ℝ`-linearly independent vectors and `U ⊆ V` is connected and open, then for every `n : ℕ` and
all injective `u, v : Fin n → V` valued in `U`, there exists `h ∈ normedBallPushSubgroup U` with
`h (u i) = v i` for all `i : Fin n`. -/
theorem exists_mem_normedBallPushSubgroup_apply_eq_of_injective
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) {n : ℕ} {u v : Fin n → V} (hu : Function.Injective u)
    (hv : Function.Injective v) (huU : ∀ i, u i ∈ U) (hvU : ∀ i, v i ∈ U) :
    ∃ h ∈ normedBallPushSubgroup U, ∀ i : Fin n, h (u i) = v i := by
  induction n with
  | zero => exact ⟨1, (normedBallPushSubgroup U).one_mem, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨h₁, hh₁, heq₁⟩ := ih (u := fun i ↦ u i.castSucc) (v := fun i ↦ v i.castSucc)
      (hu.comp (Fin.castSucc_injective n)) (hv.comp (Fin.castSucc_injective n))
      (fun i ↦ huU i.castSucc) (fun i ↦ hvU i.castSucc)
    let F : Set V := range fun i : Fin n ↦ v i.castSucc
    obtain ⟨hUF_open, hUF_conn⟩ :=
      hUo.isConnected_sdiff_of_finite hUc hlind (finite_range fun i : Fin n ↦ v i.castSucc)
    have hx_mem : h₁ (u (Fin.last n)) ∈ U \ F := by
      refine ⟨(mem_iff_of_mem_normedBallPushSubgroup hh₁).mpr (huU (Fin.last n)), ?_⟩
      rintro ⟨j, hj⟩; dsimp only at hj; rw [← heq₁ j] at hj
      exact Fin.castSucc_ne_last j (hu (h₁.injective hj))
    have hy_mem : v (Fin.last n) ∈ U \ F :=
      ⟨hvU (Fin.last n), fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (hv hj)⟩
    obtain ⟨h₂, hh₂, heq₂⟩ :=
      exists_mem_normedBallPushSubgroup_apply_eq hUF_open hUF_conn hx_mem hy_mem
    have hh₂U : h₂ ∈ normedBallPushSubgroup U := normedBallPushSubgroup_mono sdiff_subset hh₂
    refine ⟨h₂ * h₁, (normedBallPushSubgroup U).mul_mem hh₂U hh₁, fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => exact heq₂
    | cast j =>
      change h₂ (h₁ (u j.castSucc)) = v j.castSucc; rw [heq₁ j]
      exact apply_eq_self_of_mem_normedBallPushSubgroup hh₂ fun hmem ↦ hmem.2 ⟨j, rfl⟩

/-- Rigid-stabilizer $n$-transitivity on connected open subsets `U ⊆ V` when `V` has two
`ℝ`-linearly independent vectors. -/
theorem exists_homeomorph_compl_fixed_apply_eq_of_injective
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) {n : ℕ} {u v : Fin n → V} (hu : Function.Injective u)
    (hv : Function.Injective v) (huU : ∀ i, u i ∈ U) (hvU : ∀ i, v i ∈ U) :
    ∃ h ∈ rigidStabilizer U, h.topologicalSupport ⊆ U ∧ ∀ i : Fin n, h (u i) = v i := by
  obtain ⟨h, hh, heq⟩ :=
    exists_mem_normedBallPushSubgroup_apply_eq_of_injective hlind hUo hUc hu hv huU hvU
  exact ⟨h, normedBallPushSubgroup_le_rigidStabilizer U hh,
    topologicalSupport_subset_of_mem_normedBallPushSubgroup hh, heq⟩

/-- Finite-dimensional compactly supported $n$-transitivity on connected open subsets `U ⊆ V` of
dimension at least $2$. -/
theorem exists_compactSupport_homeomorph_apply_eq_of_injective [FiniteDimensional ℝ V]
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) {n : ℕ} {u v : Fin n → V} (hu : Function.Injective u)
    (hv : Function.Injective v) (huU : ∀ i, u i ∈ U) (hvU : ∀ i, v i ∈ U) :
    ∃ h ∈ rigidStabilizer U, h.topologicalSupport ⊆ U ∧ h ∈ compactSupportSubgroup V ∧
      ∀ i : Fin n, h (u i) = v i := by
  obtain ⟨h, hh, heq⟩ :=
    exists_mem_normedBallPushSubgroup_apply_eq_of_injective hlind hUo hUc hu hv huU hvU
  exact ⟨h, normedBallPushSubgroup_le_rigidStabilizer U hh,
    topologicalSupport_subset_of_mem_normedBallPushSubgroup hh,
    normedBallPushSubgroup_le_compactSupportSubgroup U hh, heq⟩

/-- The restriction of `normedBallPushSubgroup U` to `U ≃ₜ U` acts $n$-transitively on `U` for
every `n : ℕ` whenever `U` is connected and open and `V` has two `ℝ`-linearly independent
vectors. -/
theorem isTupleTransitive_normedBallPushRestrictHom_range
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) (n : ℕ) :
    IsTupleTransitive (normedBallPushRestrictHom U).range n := by
  intro u v hu hv
  obtain ⟨h, hh, heq⟩ := exists_mem_normedBallPushSubgroup_apply_eq_of_injective hlind hUo hUc
    (Subtype.val_injective.comp hu) (Subtype.val_injective.comp hv)
    (fun i ↦ (u i).property) (fun i ↦ (v i).property)
  exact ⟨normedBallPushRestrictHom U ⟨h, hh⟩, ⟨⟨h, hh⟩, rfl⟩, fun i ↦
    Subtype.ext ((coe_normedBallPushRestrictHom_apply ⟨h, hh⟩ (u i)).trans (heq i))⟩

/-- On any connected open subset `U ⊆ V` of a real normed space `V` containing two `ℝ`-linearly
independent vectors, the rigid stabilizer `rigidStabilizer U` (restricted to `U ≃ₜ U`) acts
$n$-transitively on `U` for every `n : ℕ`. -/
theorem isTupleTransitive_rigidStabilizerRestrictMonoidHom_range
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) (n : ℕ) :
    IsTupleTransitive (rigidStabilizerRestrictMonoidHom U).range n :=
  (isTupleTransitive_normedBallPushRestrictHom_range hlind hUo hUc n).mono
    (normedBallPushRestrictHom_range_le_rigidStabilizerRestrictMonoidHom_range U)

/-- In a finite-dimensional real normed space `V` containing two `ℝ`-linearly independent vectors,
for every connected open subset `U ⊆ V` and `n : ℕ`, `Homeomorph.compactSupportSubgroup U` acts
$n$-transitively on `U`. -/
theorem isTupleTransitive_compactSupportSubgroup_subtype [FiniteDimensional ℝ V]
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) (n : ℕ) :
    IsTupleTransitive (compactSupportSubgroup U) n :=
  (isTupleTransitive_normedBallPushRestrictHom_range hlind hUo hUc n).mono
    (normedBallPushRestrictHom_range_le_compactSupportSubgroup U)

end NormedBallPush

end Homeomorph

namespace TopologicalSpace
section NormedNHomogeneous
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Every connected open subset `U` of a real normed vector space `V` containing two `ℝ`-linearly
independent vectors is $n$-homogeneous for every `n : ℕ`. -/
theorem isNHomogeneous_subtype_of_isOpen_of_isConnected
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) {U : Set V} (hUo : IsOpen U)
    (hUc : IsConnected U) (n : ℕ) : IsNHomogeneous U n :=
  (Homeomorph.isTupleTransitive_normedBallPushRestrictHom_range hlind hUo hUc n).isNHomogeneous

/-- Every real normed vector space `V` containing two `ℝ`-linearly independent vectors is
$n$-homogeneous for every `n : ℕ`. -/
theorem isNHomogeneous_of_exists_linearIndependent_pair
    (hlind : ∃ e₁ e₂ : V, LinearIndependent ℝ ![e₁, e₂]) (n : ℕ) : IsNHomogeneous V n :=
  (Homeomorph.Set.univ V).isNHomogeneous_iff.mp
    (isNHomogeneous_subtype_of_isOpen_of_isConnected hlind isOpen_univ isConnected_univ n)

/-- Positive `[Nontrivial]` multi-homogeneity witness: `EuclideanSpace ℝ (Fin 2)` is
$n$-homogeneous for every `n : ℕ` (in particular for `n = 3`, separating dimension $2$ from `ℝ`). -/
theorem isNHomogeneous_euclideanSpace_fin_two (n : ℕ) :
    IsNHomogeneous (EuclideanSpace ℝ (Fin 2)) n := by
  refine isNHomogeneous_of_exists_linearIndependent_pair ⟨.single 0 1, .single 1 1, ?_⟩ n
  have heq : ![(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)), .single 1 1] =
      fun i : Fin 2 ↦ EuclideanSpace.single i 1 := by ext i j; fin_cases i <;> rfl
  exact heq ▸ (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℝ)).linearIndependent

/-- Combined `[Nontrivial]` positive and negative witnesses for `IsTopologicallyHomogeneous`,
`Homeomorph.IsTupleTransitive`, and `IsNHomogeneous`. -/
theorem exists_nontrivial_homogeneity_and_not_witnesses :
    ((∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X),
        IsTopologicallyHomogeneous X) ∧
      (∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X),
        ¬ IsTopologicallyHomogeneous X)) ∧
    ((∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X)
        (G : Subgroup (X ≃ₜ X)) (n : ℕ), n ≥ 3 ∧ Homeomorph.IsTupleTransitive G n) ∧
      (∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X)
        (G : Subgroup (X ≃ₜ X)), ¬ Homeomorph.IsTupleTransitive G 1)) ∧
    ((∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X), IsNHomogeneous X 3) ∧
      (∃ (X : Type) (_ : Nontrivial X) (_ : TopologicalSpace X), ¬ IsNHomogeneous X 3)) :=
  ⟨⟨⟨ℝ, inferInstance, inferInstance, inferInstance⟩,
      ⟨Icc (0 : ℝ) 1, ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩,
          fun h ↦ zero_ne_one (congrArg Subtype.val h)⟩,
        inferInstance, not_isTopologicallyHomogeneous_Icc_zero_one⟩⟩,
    ⟨⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, ⊤, 3, le_rfl,
        isNHomogeneous_iff_isTupleTransitive_top.mp (isNHomogeneous_euclideanSpace_fin_two 3)⟩,
      ⟨ℝ, inferInstance, inferInstance, ⊥, Homeomorph.not_isTupleTransitive_bot_real_one⟩⟩,
    ⟨⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance,
        isNHomogeneous_euclideanSpace_fin_two 3⟩,
      ⟨ℝ, inferInstance, inferInstance, not_isNHomogeneous_real_three⟩⟩⟩

end NormedNHomogeneous
end TopologicalSpace
