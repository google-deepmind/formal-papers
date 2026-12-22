module

public import PaperLib.Combinatorics.Quiver.MinimalImage
public import PaperLib.Combinatorics.Quiver.ResolvingMorphism

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Trahtman's Road Colouring Theorem

This module proves Trahtman's Road Colouring Theorem (solving the Adler–Goodwyn–Weiss
conjecture) for arbitrary universe-polymorphic finite quivers under standard Lean axioms:

1. **Road colourings and local star labellings** (`Prefunctor.IsRoadColouring`,
   `Prefunctor.roadColouringOfStar`, `Prefunctor.starOfRoadColouring`,
   `Prefunctor.roadColouringEquiv`): equivalence between right-resolving morphisms into
   `SingleObj (Fin k)` and vertexwise bijections `Star u ≃ Fin k`.
2. **Degree lower bounds for aperiodic strongly connected quivers**
   (`Quiver.pos_outDegree_of_isAperiodic`,
   `Quiver.two_le_outDegree_of_isStronglyConnected_isAperiodic`).
3. **Trahtman's Core Lemma** (`Quiver.exists_roadColouring_stabilityRel`): every finite
   strongly connected aperiodic quiver of constant out-degree `k` with `1 < Nat.card V` admits
   a road colouring with a nontrivial stable pair `I₁ ≠ I₂`, `StabilityRel hφ I₁ I₂`.
4. **Trahtman's Road Colouring Theorem** (`Quiver.exists_synchronizing_roadColouring`,
   `Quiver.isSynchronizingFactor_singleObj_of_isAperiodic`): every finite strongly connected
   aperiodic quiver of constant out-degree `k` admits a synchronizing road colouring into
   `SingleObj (Fin k)`, illustrated on `Quiver.TwoResetVertex`.

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁

namespace Prefunctor

open Quiver

section RoadColouring

/-- A prefunctor `φ : V ⥤q SingleObj (Fin k)` is a *road colouring* if it is right-resolving.
-/
def IsRoadColouring {V : Type u} [Quiver.{v} V] {k : ℕ} (φ : V ⥤q SingleObj (Fin k)) : Prop :=
  φ.IsRightResolver

lemma isRoadColouring_def {V : Type u} [Quiver.{v} V] {k : ℕ} (φ : V ⥤q SingleObj (Fin k)) :
    IsRoadColouring φ = φ.IsRightResolver := by rfl

@[simp, grind =] theorem isRoadColouring_iff {V : Type u} [Quiver.{v} V] {k : ℕ}
    (φ : V ⥤q SingleObj (Fin k)) : IsRoadColouring φ ↔ φ.IsRightResolver := Iff.rfl

/-- Construct the prefunctor `V ⥤q SingleObj (Fin k)` induced by a family of outgoing-star
labellings `c : (u : V) → Quiver.Star u ≃ Fin k`. -/
def roadColouringOfStar {V : Type u} [Quiver.{v} V] {k : ℕ}
    (c : (u : V) → Quiver.Star u ≃ Fin k) : V ⥤q SingleObj (Fin k) where
  obj _ := SingleObj.star (Fin k)
  map {u v} f := SingleObj.toHom (c u ⟨v, f⟩)

@[simp] theorem roadColouringOfStar_obj {V : Type u} [Quiver.{v} V] {k : ℕ}
    (c : (u : V) → Quiver.Star u ≃ Fin k) (u : V) :
    (roadColouringOfStar c).obj u = SingleObj.star (Fin k) := rfl

@[simp] theorem roadColouringOfStar_map {V : Type u} [Quiver.{v} V] {k : ℕ}
    (c : (u : V) → Quiver.Star u ≃ Fin k) {u v : V} (f : u ⟶ v) :
    (roadColouringOfStar c).map f = SingleObj.toHom (c u ⟨v, f⟩) := by rfl

/-- Any family of bijections `c : (u : V) → Quiver.Star u ≃ Fin k` on a nonempty quiver `V`
induces a right-resolving road colouring `roadColouringOfStar c`. -/
theorem roadColouringOfStar_isRightResolver {V : Type u} [Quiver.{v} V] [Nonempty V] {k : ℕ}
    (c : (u : V) → Quiver.Star u ≃ Fin k) : (roadColouringOfStar c).IsRightResolver := by
  rw [isRightResolver_iff]
  refine ⟨fun _ ↦ ⟨Classical.arbitrary V, SingleObj.ext⟩, fun u ↦ ?_⟩
  have heq : (roadColouringOfStar c).star u =
      (SingleObj.starEquiv (Fin k) (SingleObj.star (Fin k))).symm ∘ c u :=
    funext fun ⟨v, f⟩ ↦ by
      simp [star_apply, roadColouringOfStar_map, SingleObj.starEquiv_symm_apply]
  rw [heq]
  exact ((SingleObj.starEquiv (Fin k) (SingleObj.star (Fin k))).symm.bijective).comp
    (c u).bijective

theorem roadColouringOfStar_isRoadColouring {V : Type u} [Quiver.{v} V] [Nonempty V]
    {k : ℕ} (c : (u : V) → Quiver.Star u ≃ Fin k) :
    IsRoadColouring (roadColouringOfStar c) :=
  (isRoadColouring_iff _).mpr (roadColouringOfStar_isRightResolver c)

/-- Extract the outgoing-star bijection `Quiver.Star u ≃ Fin k` at `u : V` from a right
resolver `φ : V ⥤q SingleObj (Fin k)`. -/
noncomputable def starOfRoadColouring {V : Type u} [Quiver.{v} V] {k : ℕ}
    {φ : V ⥤q SingleObj (Fin k)} (hφ : φ.IsRightResolver) (u : V) : Quiver.Star u ≃ Fin k :=
  (_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).trans
    (SingleObj.starEquiv (Fin k) (φ.obj u))

@[simp] theorem starOfRoadColouring_apply {V : Type u} [Quiver.{v} V] {k : ℕ}
    {φ : V ⥤q SingleObj (Fin k)} (hφ : φ.IsRightResolver) (u : V) (s : Quiver.Star u) :
    starOfRoadColouring hφ u s = SingleObj.toHom.symm (φ.map s.2) := by
  simp [starOfRoadColouring, SingleObj.starEquiv_apply]

@[simp] theorem starOfRoadColouring_roadColouringOfStar {V : Type u} [Quiver.{v} V] [Nonempty V]
    {k : ℕ} (c : (u : V) → Quiver.Star u ≃ Fin k) :
    starOfRoadColouring (roadColouringOfStar_isRightResolver c) = c := by
  funext u; ext ⟨v, f⟩; simp [starOfRoadColouring_apply, roadColouringOfStar_map]

@[simp] theorem roadColouringOfStar_starOfRoadColouring {V : Type u} [Quiver.{v} V] {k : ℕ}
    {φ : V ⥤q SingleObj (Fin k)} (hφ : φ.IsRightResolver) :
    roadColouringOfStar (starOfRoadColouring hφ) = φ := by
  refine Prefunctor.ext (fun _ ↦ SingleObj.ext) (fun _ _ f ↦ ?_)
  simp [roadColouringOfStar_map, starOfRoadColouring_apply]

/-- Equivalence between road colourings `φ : V ⥤q SingleObj (Fin k)` and vertexwise outgoing
star labellings `(u : V) → Quiver.Star u ≃ Fin k` on a nonempty quiver `V`. -/
noncomputable def roadColouringEquiv (V : Type u) [Quiver.{v} V] [Nonempty V] (k : ℕ) :
    {φ : V ⥤q SingleObj (Fin k) // φ.IsRightResolver} ≃ ((u : V) → Quiver.Star u ≃ Fin k) where
  toFun φ := starOfRoadColouring φ.property
  invFun c := ⟨roadColouringOfStar c, roadColouringOfStar_isRightResolver c⟩
  left_inv φ := Subtype.ext (roadColouringOfStar_starOfRoadColouring φ.property)
  right_inv c := starOfRoadColouring_roadColouringOfStar c

@[simp] theorem roadColouringEquiv_apply {V : Type u} [Quiver.{v} V] [Nonempty V] {k : ℕ}
    (φ : {φ : V ⥤q SingleObj (Fin k) // φ.IsRightResolver}) :
    roadColouringEquiv V k φ = starOfRoadColouring φ.property := by rfl

@[simp] theorem roadColouringEquiv_symm_apply {V : Type u} [Quiver.{v} V] [Nonempty V] {k : ℕ}
    (c : (u : V) → Quiver.Star u ≃ Fin k) :
    (roadColouringEquiv V k).symm c =
      ⟨roadColouringOfStar c, roadColouringOfStar_isRightResolver c⟩ := by rfl

private noncomputable def extendOutMapEquiv {V : Type u} [Quiver.{v} V] {k : ℕ} (hk : 0 < k)
    (hDeg : HasConstantOutDegree V k) (f : (v : V) → Quiver.Star v) (v : V) :
    Quiver.Star v ≃ Fin k :=
  let _ : Finite (Quiver.Star v) := hDeg.finite_star hk v
  let e : Quiver.Star v ≃ Fin k :=
    Finite.equivFinOfCardEq ((hasConstantOutDegree_iff V k).mp hDeg v)
  e.trans (_root_.Equiv.swap (e (f v)) ⟨0, hk⟩)

private noncomputable def constWord {k : ℕ} (hk : 0 < k) :
    ℕ → Path (SingleObj.star (Fin k)) (SingleObj.star (Fin k))
  | 0 => Path.nil
  | n + 1 => (constWord hk n).cons (SingleObj.toHom ⟨0, hk⟩)

private lemma liftEnd_extendOutMap {V : Type u} [Quiver.{v} V] [Nonempty V] {k : ℕ}
    (hk : 0 < k) (hDeg : HasConstantOutDegree V k) (f : (v : V) → Quiver.Star v)
    (v : V) (n : ℕ) :
    liftEnd (roadColouringOfStar_isRightResolver (extendOutMapEquiv hk hDeg f)) v
      (constWord hk n) = (fun x ↦ (f x).1)^[n] v := by
  let c := extendOutMapEquiv hk hDeg f; let hφ := roadColouringOfStar_isRightResolver c
  induction n with
  | zero => simp [constWord]
  | succ n ih =>
    rw [constWord, liftEnd_cons, ih, Function.iterate_succ_apply']
    refine liftEnd_eq_of_mapPath hφ (p := (f _).2.toPath) rfl ?_
    simp [c, roadColouringOfStar_map, extendOutMapEquiv]

private lemma path_first_arrow_split {α : Type*} :
    ∀ {x y : SingleObj α} (p : Path x y), 0 < p.length →
      ∃ (e : x ⟶ SingleObj.star α) (p' : Path (SingleObj.star α) y), p = e.toPath.comp p'
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | x, y, .cons .nil e, _ => by
    obtain rfl : x = SingleObj.star α := SingleObj.ext
    obtain rfl : y = SingleObj.star α := SingleObj.ext; exact ⟨e, Path.nil, rfl⟩
  | _, _, .cons (.cons q' e') e, _ =>
    let ⟨e₀, p', hq⟩ := path_first_arrow_split (q'.cons e') (by simp)
    ⟨e₀, p'.cons e, by rw [hq, Path.comp_cons]⟩

end RoadColouring

end Prefunctor

namespace Quiver

section FunctionalGraph

private def isPeriodic {V : Type u} (g : V → V) (v : V) : Prop := ∃ m : ℕ, 0 < m ∧ g^[m] v = v

private def perSet {V : Type u} (g : V → V) : Set V := {v : V | isPeriodic g v}

private lemma iterate_mul_eq_self {V : Type u} {g : V → V} {v : V} {m : ℕ}
    (hm : g^[m] v = v) : ∀ k : ℕ, g^[k * m] v = v
  | 0 => by simp
  | k + 1 => by rw [Nat.succ_mul, Function.iterate_add_apply, hm, iterate_mul_eq_self hm k]

private lemma isPeriodic_iterate {V : Type u} {g : V → V} {v : V} (hv : isPeriodic g v) (n : ℕ) :
    isPeriodic g (g^[n] v) := let ⟨m, hm, hmv⟩ := hv
  ⟨m, hm, by rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmv]⟩

private lemma perSet_inj {V : Type u} {g : V → V} {v w : V} (hv : isPeriodic g v)
    (hw : isPeriodic g w) (hvw : g v = g w) : v = w := by
  obtain ⟨m₁, hm₁, hv₁⟩ := hv; obtain ⟨m₂, hm₂, hw₂⟩ := hw
  have hstep : g^[m₁ * m₂ - 1 + 1] v = g^[m₁ * m₂ - 1 + 1] w := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hvw]
  rw [Nat.sub_add_cancel (Nat.mul_pos hm₁ hm₂), iterate_mul_eq_self hw₂ m₁, Nat.mul_comm] at hstep
  rwa [iterate_mul_eq_self hv₁ m₂] at hstep

private lemma exists_isPeriodic_iterate {V : Type u} [Finite V] (g : V → V) (v : V) :
    ∃ d : ℕ, isPeriodic g (g^[d] v) := by
  have hnot : ¬ Function.Injective (fun n : ℕ ↦ g^[n] v) :=
    fun h ↦ let _ := Finite.of_injective _ h; not_finite ℕ
  rw [Function.Injective] at hnot; push Not at hnot; obtain ⟨i, j, hij, hne⟩ := hnot
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j - i, by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hij]⟩
  · exact ⟨j, i - j, by omega,
      by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hij.symm]⟩

private noncomputable def tailLen {V : Type u} [Finite V] (g : V → V) (v : V) : ℕ := by
  classical exact Nat.find (exists_isPeriodic_iterate g v)

private noncomputable def root {V : Type u} [Finite V] (g : V → V) (v : V) : V :=
  g^[tailLen g v] v

private lemma isPeriodic_root {V : Type u} [Finite V] (g : V → V) (v : V) :
    isPeriodic g (root g v) := by classical exact Nat.find_spec (exists_isPeriodic_iterate g v)

private lemma tailLen_le_iff {V : Type u} [Finite V] {g : V → V} {v : V} {d : ℕ} :
    tailLen g v ≤ d ↔ isPeriodic g (g^[d] v) := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Nat.find_min' (exists_isPeriodic_iterate g v) h⟩
  rw [show d = (d - tailLen g v) + tailLen g v by omega, Function.iterate_add_apply]
  exact isPeriodic_iterate (isPeriodic_root g v) (d - tailLen g v)

private lemma lt_tailLen_iff {V : Type u} [Finite V] {g : V → V} {v : V} {d : ℕ} :
    d < tailLen g v ↔ ¬ isPeriodic g (g^[d] v) := by rw [← not_le, tailLen_le_iff]

private lemma tailLen_eq_zero_iff {V : Type u} [Finite V] {g : V → V} {v : V} :
    tailLen g v = 0 ↔ isPeriodic g v := by
  rw [← Nat.le_zero, tailLen_le_iff, Function.iterate_zero_apply]

private lemma tailLen_eq_of_steps {V : Type u} [Finite V] {g : V → V} {v : V} {d : ℕ}
    (hpre : ∀ i < d, ¬ isPeriodic g (g^[i] v)) (hper : isPeriodic g (g^[d] v)) :
    tailLen g v = d :=
  le_antisymm (tailLen_le_iff.mpr hper) (not_lt.mp fun h ↦ hpre _ h (isPeriodic_root g v))

private lemma tailLen_iterate_le {V : Type u} [Finite V] {g : V → V} {v : V} {d : ℕ}
    (hd : d ≤ tailLen g v) : tailLen g (g^[d] v) = tailLen g v - d := by
  refine tailLen_eq_of_steps (fun i hi ↦ ?_) ?_
  · rw [← Function.iterate_add_apply]; exact lt_tailLen_iff.mp (by omega)
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hd]; exact isPeriodic_root g v

private lemma root_iterate_le {V : Type u} [Finite V] {g : V → V} {v : V} {d : ℕ}
    (hd : d ≤ tailLen g v) : root g (g^[d] v) = root g v := by
  rw [root, tailLen_iterate_le hd, ← Function.iterate_add_apply, Nat.sub_add_cancel hd, root]

private def cycSet {V : Type u} (g : V → V) (r : V) : Set V := {c : V | ∃ m : ℕ, g^[m] r = c}

private lemma mem_cycSet_self {V : Type u} (g : V → V) (r : V) : r ∈ cycSet g r := ⟨0, rfl⟩

private lemma cycSet_subset_perSet {V : Type u} {g : V → V} {r : V} (hr : isPeriodic g r) :
    cycSet g r ⊆ perSet g := fun _ ⟨m, hm⟩ ↦ hm ▸ isPeriodic_iterate hr m

private lemma map_mem_cycSet {V : Type u} {g : V → V} {r w : V} (hw : w ∈ cycSet g r) :
    g w ∈ cycSet g r := let ⟨m, hm⟩ := hw; ⟨m + 1, hm ▸ Function.iterate_succ_apply' g m r⟩

private lemma cycSet_eq_of_mem {V : Type u} {g : V → V} {r w : V} (hr : isPeriodic g r)
    (hw : w ∈ cycSet g r) : cycSet g w = cycSet g r := by
  obtain ⟨m, rfl⟩ := hw; obtain ⟨q, hq_pos, hq_eq⟩ := hr
  have hle : m ≤ (m + 1) * q := le_trans (Nat.le_add_right m 1) (Nat.le_mul_of_pos_right _ hq_pos)
  have hmem : r ∈ cycSet g (g^[m] r) := ⟨(m + 1) * q - m, by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]; exact iterate_mul_eq_self hq_eq _⟩
  ext z; refine ⟨fun ⟨n, h⟩ ↦ ⟨n + m, by rw [Function.iterate_add_apply, h]⟩, fun ⟨n, h⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := hmem; exact ⟨n + k, by rw [Function.iterate_add_apply, hk, h]⟩

private noncomputable def cycLen {V : Type u} (g : V → V) (r : V) (hr : isPeriodic g r) : ℕ := by
  classical exact Nat.find hr

private lemma cycLen_pos {V : Type u} {g : V → V} {r : V} (hr : isPeriodic g r) :
    0 < cycLen g r hr := by classical exact (Nat.find_spec hr).1

private lemma iterate_cycLen {V : Type u} {g : V → V} {r : V} (hr : isPeriodic g r) :
    g^[cycLen g r hr] r = r := by classical exact (Nat.find_spec hr).2

private lemma iterate_mod_cycLen {V : Type u} {g : V → V} {r : V} (hr : isPeriodic g r)
    (m : ℕ) : g^[m] r = g^[m % cycLen g r hr] r := by
  conv_lhs => rw [← Nat.mod_add_div m (cycLen g r hr), Function.iterate_add_apply,
    Nat.mul_comm, iterate_mul_eq_self (iterate_cycLen hr) (m / _)]

private lemma cycLen_inj {V : Type u} {g : V → V} {r : V} (hr : isPeriodic g r)
    {i j : ℕ} (hi : i < cycLen g r hr) (hj : j < cycLen g r hr)
    (hij : g^[i] r = g^[j] r) : i = j := by
  classical
  by_contra hne
  have hdiff : ∀ {a b : ℕ}, a < b → b < cycLen g r hr → g^[a] r = g^[b] r → False := by
    intro a b hab hbd heq
    have hcy : g^[cycLen g r hr - (b - a)] r = r := by
      rw [show cycLen g r hr - (b - a) = cycLen g r hr - b + a by omega,
        Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
        show cycLen g r hr - b + b = cycLen g r hr by omega, iterate_cycLen hr]
    exact Nat.find_min hr (Nat.sub_lt (cycLen_pos hr) (Nat.sub_pos_of_lt hab))
      ⟨Nat.sub_pos_of_lt ((Nat.sub_le b a).trans_lt hbd), hcy⟩
  rcases lt_or_gt_of_ne hne with h | h
  exacts [hdiff h hj hij, hdiff h hi hij.symm]

private lemma cycLen_le_card {V : Type u} [Finite V] {g : V → V} {r : V} (hr : isPeriodic g r) :
    cycLen g r hr ≤ Nat.card V := by
  let _ := Fintype.ofFinite V; rw [Nat.card_eq_fintype_card]
  simpa using Fintype.card_le_of_injective (fun i : Fin (cycLen g r hr) ↦ g^[i.val] r)
    (fun i j hij ↦ Fin.ext (cycLen_inj hr i.isLt j.isLt hij))

private lemma iterate_card_factorial_of_isPeriodic {V : Type u} [Finite V] {g : V → V} {r : V}
    (hr : isPeriodic g r) : g^[Nat.factorial (Nat.card V)] r = r := by
  rw [iterate_mod_cycLen hr, Nat.mod_eq_zero_of_dvd
    (Nat.dvd_factorial (cycLen_pos hr) (cycLen_le_card hr)), Function.iterate_zero_apply]

private lemma mem_cycSet_iff_exists_lt {V : Type u} {g : V → V} {r w : V} (hr : isPeriodic g r) :
    w ∈ cycSet g r ↔ ∃ i : ℕ, i < cycLen g r hr ∧ g^[i] r = w :=
  ⟨fun ⟨m, hm⟩ ↦ ⟨m % cycLen g r hr, Nat.mod_lt _ (cycLen_pos hr),
    by rw [← iterate_mod_cycLen hr m, hm]⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

private noncomputable def maxTailLen {V : Type u} [Finite V] (g : V → V) : ℕ := by
  classical let _ := Fintype.ofFinite V; exact Finset.univ.sup (tailLen g)

private noncomputable def maxTailSet {V : Type u} [Finite V] (g : V → V) : Set V :=
  {v : V | tailLen g v = maxTailLen g}

private noncomputable def maxRoots {V : Type u} [Finite V] (g : V → V) : Set V :=
  root g '' maxTailSet g

private lemma tailLen_le_maxTailLen {V : Type u} [Finite V] (g : V → V) (v : V) :
    tailLen g v ≤ maxTailLen g := by
  classical let _ := Fintype.ofFinite V; exact Finset.le_sup (Finset.mem_univ v)

private lemma exists_tailLen_eq_maxTailLen {V : Type u} [Finite V] [Nonempty V] (g : V → V) :
    ∃ x : V, tailLen g x = maxTailLen g := by
  classical let _ := Fintype.ofFinite V
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (tailLen g)
  exact ⟨x, hx.symm⟩

private lemma maxTailLen_eq_zero_iff {V : Type u} [Finite V] [Nonempty V] (g : V → V) :
    maxTailLen g = 0 ↔ ∀ v : V, isPeriodic g v :=
  ⟨fun h v ↦ tailLen_eq_zero_iff.mp (Nat.le_zero.mp (h ▸ tailLen_le_maxTailLen g v)),
    fun h ↦ let ⟨x, hx⟩ := exists_tailLen_eq_maxTailLen g
      hx.symm ▸ tailLen_eq_zero_iff.mpr (h x)⟩

private noncomputable def score {V : Type u} [Finite V] (g : V → V) :
    ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (maxTailLen g, toLex (Nat.card V - (maxRoots g).ncard,
    toLex (Nat.card V - (maxTailSet g).ncard, (perSet g).ncard)))

private lemma ncard_le_card_univ {V : Type u} [Finite V] (S : Set V) : S.ncard ≤ Nat.card V :=
  let _ := Fintype.ofFinite V
  (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans_eq (Set.ncard_univ V)

private lemma not_lt_score_of_maxTailLen_gt {V : Type u} [Finite V] {g g' : V → V}
    (hle : score g' ≤ score g) (hlt : maxTailLen g < maxTailLen g') : False := by
  have h1 := Prod.Lex.monotone_fst _ _ hle; simp only [score, ofLex_toLex] at h1; omega

private lemma not_lt_score_of_le {V : Type u} [Finite V] {g g' : V → V}
    (hle : score g' ≤ score g) (hL : maxTailLen g ≤ maxTailLen g')
    (hmr : (maxRoots g').ncard ≤ (maxRoots g).ncard)
    (hrest : toLex (Nat.card V - (maxTailSet g).ncard, (perSet g).ncard) <
      toLex (Nat.card V - (maxTailSet g').ncard, (perSet g').ncard)) : False := by
  have h1 := Prod.Lex.monotone_fst _ _ hle; simp only [score, ofLex_toLex] at h1
  have := ncard_le_card_univ (maxRoots g)
  refine absurd hle (not_le.mpr (Prod.Lex.toLex_lt_toLex.mpr
    (Or.inr ⟨by omega, Prod.Lex.toLex_lt_toLex.mpr ?_⟩)))
  rcases lt_or_eq_of_le hmr with h | h
  exacts [Or.inl (by omega), Or.inr ⟨by rw [h], hrest⟩]

private lemma iterate_eq_of_avoid {V : Type u} {g g' : V → V} {v : V} {d : ℕ}
    (h : ∀ i < d, g' (g^[i] v) = g (g^[i] v)) : ∀ i ≤ d, g'^[i] v = g^[i] v
  | 0, _ => rfl
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_eq_of_avoid h i (by omega), h i (by omega)]

private lemma iterate_mem_of_mem {V : Type u} {g' : V → V} {S : Set V}
    (hinv : ∀ w ∈ S, g' w ∈ S) {u : V} (hu : u ∈ S) : ∀ n : ℕ, g'^[n] u ∈ S
  | 0 => hu
  | n + 1 => by rw [Function.iterate_succ_apply']; exact hinv _ (iterate_mem_of_mem hinv hu n)

private lemma isPeriodic_of_avoid_cycSet {V : Type u} {g g' : V → V} {r : V} (hr : isPeriodic g r)
    (hagree : ∀ w ∈ cycSet g r, g' w = g w) : isPeriodic g' r :=
  let ⟨m, hm, hmr⟩ := hr
  ⟨m, hm, (iterate_eq_of_avoid (fun n _ ↦ hagree _ ⟨n, rfl⟩) m le_rfl).trans hmr⟩

private lemma notMem_cycSet_of_notMem {V : Type u} {g : V → V} {r₀ r : V}
    (hr₀ : isPeriodic g r₀) (hr : isPeriodic g r) (hn : r ∉ cycSet g r₀) :
    ∀ w ∈ cycSet g r, w ∉ cycSet g r₀ := fun _ hw hmem ↦
  hn (cycSet_eq_of_mem hr₀ hmem ▸ cycSet_eq_of_mem hr hw ▸ mem_cycSet_self g r)

private lemma isPeriodic_update_of_notMem_cycSet {V : Type u} [DecidableEq V] {g : V → V}
    {u t r : V} (hr : isPeriodic g r) (hu : u ∉ cycSet g r) :
    isPeriodic (Function.update g u t) r :=
  isPeriodic_of_avoid_cycSet hr fun _ hw ↦ Function.update_of_ne (by rintro rfl; exact hu hw) t g

private lemma isPeriodic_update_of_not_isPeriodic {V : Type u} [DecidableEq V] {g : V → V}
    {u t r : V} (hr : isPeriodic g r) (hu : ¬ isPeriodic g u) :
    isPeriodic (Function.update g u t) r :=
  isPeriodic_update_of_notMem_cycSet hr fun h ↦ hu (cycSet_subset_perSet hr h)

private lemma perSet_sub_of_invariant {V : Type u} [Finite V] {g g' : V → V} (B : Set V)
    {S : Set V} {r₀ : V} (hagree : ∀ z ∉ B, g' z = g z) (hBS : B ⊆ S)
    (hinv : ∀ w ∈ S, g' w ∈ S) (hS : ∀ w ∈ S, isPeriodic g w ∨ root g w = r₀)
    (w : V) (hw : isPeriodic g' w) : isPeriodic g w ∨ root g w = r₀ := by
  classical
  obtain ⟨p, hp, hpw⟩ := hw
  by_cases hhit : ∃ i < p, g'^[i] w ∈ B
  · obtain ⟨i, hi, hiu⟩ := hhit
    exact (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi.le, hpw] :
      g'^[p - i] (g'^[i] w) = w) ▸ hS _ (iterate_mem_of_mem hinv (hBS hiu) (p - i))
  · exact Or.inl ⟨p, hp, (iterate_eq_of_avoid (g := g') (g' := g)
      (fun i hi ↦ (hagree _ fun h ↦ hhit ⟨i, hi, h⟩).symm) p le_rfl).trans hpw⟩

private lemma tailLen_lt_of_hit {V : Type u} [Finite V] {g g' : V → V}
    {u v : V} (hu_per : isPeriodic g' u) (hhit : ∃ i < tailLen g v, g^[i] v = u)
    (hupd : ∀ z, ¬ isPeriodic g z → z ≠ u → g' z = g z) : tailLen g' v < maxTailLen g := by
  classical
  let i₁ := Nat.find hhit; have hi₁ : i₁ < tailLen g v := (Nat.find_spec hhit).1
  have hreach : g'^[i₁] v = u := (iterate_eq_of_avoid (fun j hj ↦ hupd _
    (lt_tailLen_iff.mp (hj.trans hi₁)) fun h ↦ Nat.find_min hhit hj ⟨hj.trans hi₁, h⟩)
    i₁ le_rfl).trans (Nat.find_spec hhit).2
  exact (tailLen_le_iff.mpr (hreach ▸ hu_per)).trans_lt (hi₁.trans_le (tailLen_le_maxTailLen g v))

private lemma preserve_max_tail_of_root_ne {V : Type u} [Finite V] {g g' : V → V}
    {x₁ r₀ : V} (hx₁ : tailLen g x₁ = maxTailLen g) (hr₁ : root g x₁ ≠ r₀)
    (hr₁_per : isPeriodic g' (root g x₁))
    (havoid : ∀ i < maxTailLen g, g' (g^[i] x₁) = g (g^[i] x₁))
    (hper_sub : ∀ w : V, isPeriodic g' w → isPeriodic g w ∨ root g w = r₀) :
    maxTailLen g ≤ maxTailLen g' := by
  have hit := iterate_eq_of_avoid havoid
  have hlen : tailLen g' x₁ = maxTailLen g := by
    refine tailLen_eq_of_steps (fun i hi ↦ ?_)
      (by rw [hit (maxTailLen g) le_rfl, ← hx₁]; exact hr₁_per)
    rw [hit i hi.le]; intro hper; rcases hper_sub _ hper with hpg | hrw
    · exact absurd hpg (lt_tailLen_iff.mp (hx₁.symm ▸ hi))
    · exact hr₁ ((root_iterate_le (g := g) (v := x₁) (d := i) (by omega)).symm.trans hrw)
  exact hlen ▸ tailLen_le_maxTailLen g' x₁

end FunctionalGraph

section DegreeAndConnectivity

private lemma nonempty_star_of_hasConstantOutDegree {V : Type u} [Quiver.{v} V] {k : ℕ}
    (hk : 0 < k) (hDeg : HasConstantOutDegree V k) (v : V) : Nonempty (Star v) := by
  have _ : Finite (Star v) := hDeg.finite_star hk v
  exact (Nat.card_pos_iff.mp (by rw [(hasConstantOutDegree_iff V k).mp hDeg v]; exact hk)).1

private lemma finite_hom_of_hasConstantOutDegree {V : Type u} [Quiver.{v} V] {k : ℕ} (hk : 0 < k)
    (hDeg : HasConstantOutDegree V k) (a b : V) : Finite (a ⟶ b) := by
  let _ := hDeg.finite_star hk a
  exact Finite.of_injective (fun f : a ⟶ b ↦ (⟨b, f⟩ : Star a)) (fun _ _ h ↦ by cases h; rfl)

private lemma path_first_step_nonempty {V : Type u} [Quiver.{v} V] :
    ∀ {a b : V} (p : Path a b), 0 < p.length → Nonempty (Star a)
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .cons .nil e, _ => ⟨⟨_, e⟩⟩
  | _, _, .cons (.cons q' e') _, _ => path_first_step_nonempty (q'.cons e') (by simp)

/-- Every finite aperiodic quiver of constant out-degree `k` satisfies `0 < k`. -/
theorem pos_outDegree_of_isAperiodic {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) : 0 < k := by
  obtain ⟨n, hn⟩ := hAp.cycleLengths_nonempty
  obtain ⟨hn_pos, i, c, hc⟩ := (mem_cycleLengths_iff V n).mp hn
  have _ : Nonempty (Star i) := path_first_step_nonempty c (hc ▸ hn_pos)
  rw [← (hasConstantOutDegree_iff V k).mp hDeg i]; exact Nat.card_pos

private lemma endofun_single_cycle_period {V : Type u} [Finite V] (hCard : 1 < Nat.card V)
    (g : V → V) (v₀ : V) (hreach : ∀ w : V, ∃ a : ℕ, g^[a] v₀ = w)
    (hret : isPeriodic g v₀) :
    ∃ d : ℕ, 1 < d ∧ ∀ {i : V} {n : ℕ}, 0 < n → g^[n] i = i → d ∣ n := by
  let d := cycLen g v₀ hret; have hd_pos : 0 < d := cycLen_pos hret
  have hd_gt : 1 < d := by
    by_contra hd_le; have hd1 : d = 1 := by omega
    have hgd : g v₀ = v₀ := by simpa [d, hd1] using iterate_cycLen hret
    have hsub : Subsingleton V := ⟨fun x y ↦ by
      obtain ⟨a, rfl⟩ := hreach x; obtain ⟨b, rfl⟩ := hreach y
      rw [Function.iterate_fixed hgd, Function.iterate_fixed hgd]⟩
    exact absurd hCard (Nat.not_lt_of_ge (Finite.card_le_one_iff_subsingleton.mpr hsub))
  refine ⟨d, hd_gt, fun {i n} _ hni ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hreach i
  have heq : g^[n + a] v₀ = g^[a] v₀ := by rw [Function.iterate_add_apply, hni]
  rw [iterate_mod_cycLen hret (n + a), iterate_mod_cycLen hret a] at heq
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' a (by
    simpa [Nat.ModEq] using cycLen_inj hret (Nat.mod_lt _ hd_pos) (Nat.mod_lt _ hd_pos) heq))

private lemma iterate_eq_of_all_hom_eq {V : Type u} [Quiver.{v} V] (g : V → V)
    (hg : ∀ u : V, ∀ e : Star u, e.1 = g u) : ∀ {a b : V} (p : Path a b), b = g^[p.length] a
  | _, _, .nil => rfl
  | _, _, @Path.cons _ _ _ c b q e => by
    rw [Path.length_cons, Function.iterate_succ_apply', ← iterate_eq_of_all_hom_eq g hg q]
    exact hg c ⟨b, e⟩

/-- Every finite strongly connected aperiodic quiver of constant out-degree `k` with at least
two vertices satisfies `2 ≤ k`. -/
theorem two_le_outDegree_of_isStronglyConnected_isAperiodic {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) (hCard : 1 < Nat.card V) : 2 ≤ k := by
  have hk_pos : 0 < k := pos_outDegree_of_isAperiodic hAp hDeg
  by_contra hk_lt; have hk1 : k = 1 := by omega
  have hsub : ∀ x : V, Subsingleton (Star x) := fun x ↦
    Finite.card_le_one_iff_subsingleton.mp (by rw [(hasConstantOutDegree_iff V k).mp hDeg x, hk1])
  let f : ∀ x : V, Star x := fun x ↦
    Classical.choice (nonempty_star_of_hasConstantOutDegree hk_pos hDeg x)
  let g : V → V := fun x ↦ (f x).1
  have hg : ∀ x : V, ∀ e : Star x, e.1 = g x :=
    fun x e ↦ congrArg Sigma.fst ((hsub x).elim e (f x))
  obtain ⟨v₀⟩ := hAp.nonempty
  have hreach : ∀ w : V, ∃ a : ℕ, g^[a] v₀ = w := fun w ↦
    let ⟨p⟩ := hSC v₀ w; ⟨p.length, (iterate_eq_of_all_hom_eq g hg p).symm⟩
  have hret : isPeriodic g v₀ := let ⟨q⟩ := hSC (g v₀) v₀
    ⟨q.length + 1, Nat.succ_pos _, by
      rw [Function.iterate_succ_apply]; exact (iterate_eq_of_all_hom_eq g hg q).symm⟩
  obtain ⟨d, hd_gt, hd_dvd⟩ := endofun_single_cycle_period hCard g v₀ hreach hret
  have hd_period : d ∣ period V := dvd_period_iff.mpr fun n hn ↦ by
    obtain ⟨hn_pos, i, c, rfl⟩ := (mem_cycleLengths_iff V n).mp hn
    exact hd_dvd hn_pos (iterate_eq_of_all_hom_eq g hg c).symm
  rw [(isAperiodic_iff V).mp hAp] at hd_period
  have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd_period; omega

private lemma exists_hom_ne_of_path {V : Type u} [Quiver.{v} V] {w x : V} (hw : w ≠ x) :
    Path w x → ∃ u : V, u ≠ x ∧ Nonempty (u ⟶ x)
  | .nil => absurd rfl hw
  | @Path.cons _ _ _ u _ q e => by
    classical exact if hu : u = x then exists_hom_ne_of_path hw (hu ▸ q) else ⟨u, hu, ⟨e⟩⟩

private lemma exists_hom_ne_of_isStronglyConnected {V : Type u} [Quiver.{v} V] [Finite V]
    (hSC : IsStronglyConnected V) (hCard : 1 < Nat.card V) (x : V) :
    ∃ u : V, u ≠ x ∧ Nonempty (u ⟶ x) :=
  let _ : Nontrivial V := not_subsingleton_iff_nontrivial.mp
    fun h ↦ absurd hCard (Nat.not_lt_of_ge (Finite.card_le_one_iff_subsingleton.mpr h))
  let ⟨w, hw⟩ := exists_ne x; exists_hom_ne_of_path hw (Classical.choice (hSC w x))

end DegreeAndConnectivity

section TrahtmanCoreLemma

open Prefunctor

private lemma fst_update {V : Type u} [Quiver.{v} V] [DecidableEq V]
    (f : (v : V) → Star v) (u : V) (e : Star u) :
    (fun v ↦ (Function.update f u e v).1) = Function.update (fun v ↦ (f v).1) u e.1 :=
  funext fun v ↦ by simp only [Function.update]; split_ifs with h <;> [subst h; skip] <;> rfl

private lemma contra_tail_gt {V : Type u} [Finite V] {g g' : V → V}
    (hle : score g' ≤ score g) {S : Set V} (hinv : ∀ w ∈ S, g' w ∈ S)
    {w : V} {d : ℕ} (hd : maxTailLen g < d) (hmiss : ∀ i < d, g'^[i] w ∉ S)
    (hreach : g'^[d] w ∈ S) : False := by
  have hd_le : d ≤ tailLen g' w := by
    by_contra hlt; have hi : tailLen g' w < d := not_le.mp hlt
    obtain ⟨p, hp, hpw⟩ := isPeriodic_root g' w
    have hreach' : g'^[d - tailLen g' w] (root g' w) ∈ S := by
      rw [root, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]; exact hreach
    have hin : g'^[(d - tailLen g' w) * p] (root g' w) ∈ S := by
      rw [← Nat.sub_add_cancel (Nat.le_mul_of_pos_right (d - tailLen g' w) hp),
        Function.iterate_add_apply]
      exact iterate_mem_of_mem hinv hreach' _
    rw [iterate_mul_eq_self hpw _] at hin; exact hmiss _ hi hin
  exact not_lt_score_of_maxTailLen_gt hle (hd.trans_le (hd_le.trans (tailLen_le_maxTailLen g' w)))

private lemma maxTailSet_maxRoots_subset_of_drop {V : Type u} [Finite V]
    {g g' : V → V} (hL : maxTailLen g ≤ maxTailLen g')
    (hdrop : ∀ v : V, tailLen g' v ≤ maxTailLen g ∧
      (tailLen g' v = maxTailLen g → tailLen g v = maxTailLen g ∧ root g' v = root g v)) :
    maxTailLen g' = maxTailLen g ∧ maxTailSet g' ⊆ maxTailSet g ∧ maxRoots g' ⊆ maxRoots g := by
  have hL_eq : maxTailLen g' = maxTailLen g := le_antisymm
    (by classical let _ := Fintype.ofFinite V; exact Finset.sup_le fun v _ ↦ (hdrop v).1) hL
  exact ⟨hL_eq, fun v (hv : tailLen g' v = maxTailLen g') ↦ ((hdrop v).2 (hL_eq ▸ hv)).1,
    fun r ⟨v, (hv : tailLen g' v = maxTailLen g'), hr⟩ ↦
      let ⟨hvM, hrv⟩ := (hdrop v).2 (hL_eq ▸ hv); ⟨v, hvM, hr ▸ hrv.symm⟩⟩

private lemma contra_of_nL_drop {V : Type u} [Finite V] {g g' : V → V}
    (hle : score g' ≤ score g) (hL : maxTailLen g ≤ maxTailLen g')
    (hdrop : ∀ v : V, tailLen g' v ≤ maxTailLen g ∧
      (tailLen g' v = maxTailLen g → tailLen g v = maxTailLen g ∧ root g' v = root g v))
    {x : V} (hx_mem : tailLen g x = maxTailLen g) (hx_lt : tailLen g' x < maxTailLen g) :
    False := by
  obtain ⟨_, hM, hR⟩ := maxTailSet_maxRoots_subset_of_drop hL hdrop
  have hx' : x ∉ maxTailSet g' := fun h ↦ by change tailLen g' x = maxTailLen g' at h; omega
  have hlt : (maxTailSet g').ncard < (maxTailSet g).ncard :=
    (Set.ncard_le_ncard (Set.subset_sdiff_singleton hM hx') (Set.toFinite _)).trans_lt
      (Set.ncard_sdiff_singleton_lt_of_mem hx_mem (Set.toFinite _))
  have := ncard_le_card_univ (maxTailSet g)
  exact not_lt_score_of_le hle hL (Set.ncard_le_ncard hR (Set.toFinite _))
    (Prod.Lex.toLex_lt_toLex.mpr (Or.inl (by omega)))

private lemma tailLen_le_of_avoid_tail {V : Type u} [Finite V] {g g' : V → V}
    {v : V} (hv_le : tailLen g v ≤ maxTailLen g) (hper : isPeriodic g' (root g v))
    (havoid : ∀ i < tailLen g v, g' (g^[i] v) = g (g^[i] v)) :
    tailLen g' v ≤ maxTailLen g ∧
      (tailLen g' v = maxTailLen g → tailLen g v = maxTailLen g ∧ root g' v = root g v) := by
  have hit : g'^[tailLen g v] v = root g v := iterate_eq_of_avoid havoid (tailLen g v) le_rfl
  have hle : tailLen g' v ≤ tailLen g v := tailLen_le_iff.mpr (hit ▸ hper)
  refine ⟨hle.trans hv_le, fun heq ↦ ?_⟩
  have hvg : tailLen g v = maxTailLen g := by omega
  exact ⟨hvg, by rw [root, heq, ← hvg, hit]⟩

private lemma tailLen_le_of_hit_or_avoid {V : Type u} [Finite V] {g g' : V → V}
    {u : V} (hu_per : isPeriodic g' u) (hupd : ∀ z, z ≠ u → g' z = g z) (v : V)
    (hrv : isPeriodic g' (root g v)) :
    tailLen g' v ≤ maxTailLen g ∧
      (tailLen g' v = maxTailLen g → tailLen g v = maxTailLen g ∧ root g' v = root g v) := by
  classical
  by_cases hhit : ∃ i < tailLen g v, g^[i] v = u
  · have hlt := tailLen_lt_of_hit hu_per hhit fun z _ ↦ hupd z
    exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
  · push Not at hhit
    exact tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v) hrv fun i hi ↦ hupd _ (hhit i hi)

private lemma exists_edge_to_cycSet {V : Type u} [Quiver.{v} V] {S : Set V} :
    ∀ {a b : V}, Path a b → a ∉ S → b ∈ S → ∃ u w : V, u ∉ S ∧ w ∈ S ∧ Nonempty (u ⟶ w)
  | _, _, .nil, ha, hb => absurd hb ha
  | _, b, @Path.cons _ _ _ c _ q e, ha, hb => by
    classical exact if hc : c ∈ S then exists_edge_to_cycSet q ha hc else ⟨c, b, hc, hb, ⟨e⟩⟩

private lemma core_case_one {V : Type u} [Quiver.{v} V] [Finite V] [Nonempty V]
    (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hCard : 1 < Nat.card V) (f : (v : V) → Star v)
    (hmax : ∀ f' : (v : V) → Star v, score (fun v ↦ (f' v).1) ≤ score (fun v ↦ (f v).1))
    (hL0 : maxTailLen (fun v ↦ (f v).1) = 0) : False := by
  classical
  let g : V → V := fun v ↦ (f v).1
  have hper_all : ∀ v : V, isPeriodic g v := (maxTailLen_eq_zero_iff g).mp hL0
  let v₀ : V := Classical.arbitrary V
  by_cases hmult : ∃ v₁ : V, v₁ ∉ cycSet g v₀
  · obtain ⟨v₁, hv₁⟩ := hmult
    obtain ⟨u, w, hu, hw, ⟨e⟩⟩ :=
      exists_edge_to_cycSet (Classical.choice (hSC v₁ v₀)) hv₁ (mem_cycSet_self g v₀)
    let g' := Function.update g u w
    have hle : score g' ≤ score g := by
      simpa [g', g, fst_update] using hmax (Function.update f u ⟨w, e⟩)
    have hinv : ∀ z ∈ cycSet g v₀, g' z ∈ cycSet g v₀ := fun z hz ↦ by
      rw [show g' z = g z from Function.update_of_ne (by rintro rfl; exact hu hz) w g]
      exact map_mem_cycSet hz
    exact contra_tail_gt hle hinv (w := u) (d := 1) (hL0 ▸ Nat.one_pos)
      (fun i hi ↦ by rw [show i = 0 by omega]; exact hu) (by simpa [g'] using hw)
  · push Not at hmult
    obtain ⟨d, hd_gt, hd_dvd⟩ := endofun_single_cycle_period hCard g v₀ hmult (hper_all v₀)
    have hex : ∃ u : V, ∃ e : Star u, e.1 ≠ g u := by
      by_contra hnone; push Not at hnone
      have hd_per : d ∣ period V := dvd_period_iff.mpr fun n hn ↦ by
        obtain ⟨hn_pos, i, c, rfl⟩ := (mem_cycleLengths_iff V n).mp hn
        exact hd_dvd hn_pos (iterate_eq_of_all_hom_eq g hnone c).symm
      rw [(isAperiodic_iff V).mp hAp] at hd_per
      have hd1 : d = 1 := Nat.eq_one_of_dvd_one hd_per; omega
    obtain ⟨u, e, he⟩ := hex; let g' := Function.update g u e.1
    have hle : score g' ≤ score g := by
      simpa [g', g, fst_update] using hmax (Function.update f u e)
    have hno_pre : ∀ z : V, g' z ≠ g u := fun z hgz ↦
      if hzu : z = u then he (by simpa [g', hzu] using hgz)
      else hzu (perSet_inj (hper_all z) (hper_all u)
        ((Function.update_of_ne hzu e.1 g).symm.trans hgz))
    have hnot : ¬ isPeriodic g' (g u) := fun ⟨m, hm, hmg⟩ ↦ hno_pre _
      (by rwa [← show m - 1 + 1 = m by omega, Function.iterate_succ_apply'] at hmg)
    exact not_lt_score_of_maxTailLen_gt hle (hL0 ▸ lt_of_lt_of_le
      (Nat.pos_of_ne_zero (tailLen_eq_zero_iff.not.mpr hnot)) (tailLen_le_maxTailLen g' (g u)))

private lemma mem_imageSet_constWord_iff {V : Type u} [Quiver.{v} V] [Nonempty V]
    {k : ℕ} (hk : 0 < k)
    (hDeg : HasConstantOutDegree V k) (f : (v : V) → Star v) (n : ℕ) (S : Set V) (u : V) :
    u ∈ imageSet (roadColouringOfStar_isRightResolver (extendOutMapEquiv hk hDeg f))
        (constWord hk n) S ↔ ∃ v ∈ S, (fun x ↦ (f x).1)^[n] v = u := by
  rw [mem_imageSet_iff]
  exact ⟨fun ⟨v, hvS, _, h⟩ ↦ ⟨v, hvS, by simpa [liftEnd_extendOutMap] using h⟩,
    fun ⟨v, hvS, h⟩ ↦ ⟨v, hvS, roadColouringOfStar_obj _ v,
      by simpa [liftEnd_extendOutMap] using h⟩⟩

private lemma core_case_two {V : Type u} [Quiver.{v} V] [Finite V] [Nonempty V] {k : ℕ}
    (hk : 0 < k) (hSC : IsStronglyConnected V)
    (hDeg : HasConstantOutDegree V k) (f : (v : V) → Star v)
    (hL_pos : 0 < maxTailLen (fun v ↦ (f v).1))
    (hmr1 : (maxRoots (fun v ↦ (f v).1)).ncard = 1) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver),
      ∃ I₁ I₂ : V, I₁ ≠ I₂ ∧ StabilityRel hφ I₁ I₂ := by
  let g : V → V := fun v ↦ (f v).1; let L := maxTailLen g
  obtain ⟨x, hx⟩ := exists_tailLen_eq_maxTailLen g; let r₀ := root g x
  have hmr_eq : maxRoots g = {r₀} := by
    obtain ⟨r', hr'⟩ := Set.ncard_eq_one.mp (show (maxRoots g).ncard = 1 from hmr1)
    have hmem : r₀ ∈ maxRoots g := ⟨x, hx, rfl⟩
    rw [hr'] at hmem ⊢; rw [Set.mem_singleton_iff.mp hmem]
  have hroot_eq : ∀ v : V, tailLen g v = L → root g v = r₀ := fun v hv ↦
    Set.mem_singleton_iff.mp (hmr_eq ▸ ⟨v, hv, rfl⟩)
  let c := extendOutMapEquiv hk hDeg f; let φ := roadColouringOfStar c
  let hφ := roadColouringOfStar_isRightResolver c
  obtain ⟨U, hU, hxU⟩ := exists_isMinimalImage_mem hφ hSC x
  have hsubU : U ⊆ φ.obj ⁻¹' {SingleObj.star (Fin k)} := fun _ _ ↦ roadColouringOfStar_obj c _
  have hU_lt : ∀ v ∈ U, v ≠ x → tailLen g v ≤ L - 1 := fun v hvU hvx ↦ by
    by_contra hnot; have hvL : tailLen g v = L := by have := tailLen_le_maxTailLen g v; omega
    have hgm : g^[L] v = g^[L] x := by
      have hrv : root g v = root g x := hroot_eq v hvL; rwa [root, root, hvL, hx] at hrv
    exact hvx (hU.liftEnd_inj hsubU (constWord hk L) hvU hxU (roadColouringOfStar_obj c v)
      (roadColouringOfStar_obj c x) (by simpa [liftEnd_extendOutMap] using hgm))
  let U₁ := imageSet hφ (constWord hk (L - 1)) U
  have hU₁ : IsMinimalImage hφ U₁ := hU.imageSet hsubU (constWord hk (L - 1))
  have hsub₁ : U₁ ⊆ φ.obj ⁻¹' {SingleObj.star (Fin k)} := imageSet_subset_fiber hφ _ _
  let S : Set V := (fun v ↦ g^[L - 1] v) '' (U \ {x}); let t : V := g^[L - 1] x
  have hU₁_eq : U₁ = insert t S := by
    ext u; rw [mem_imageSet_constWord_iff hk hDeg f (L - 1) U u, Set.mem_insert_iff]
    refine ⟨fun ⟨v, hvU, h⟩ ↦ (Classical.em (v = x)).elim
      (fun hvx ↦ Or.inl (by subst hvx h; rfl)) fun hvx ↦ Or.inr ⟨v, ⟨hvU, hvx⟩, h⟩, ?_⟩
    rintro (rfl | ⟨v, ⟨hvU, _⟩, rfl⟩); exacts [⟨x, hxU, rfl⟩, ⟨v, hvU, rfl⟩]
  have hS_per : ∀ z ∈ S, isPeriodic g z := fun _ ⟨v, ⟨hvU, hvx⟩, hz⟩ ↦
    hz ▸ tailLen_le_iff.mp (hU_lt v hvU hvx)
  have ht_nper : ¬ isPeriodic g t :=
    lt_tailLen_iff.mp (by rw [hx]; exact Nat.sub_lt hL_pos Nat.one_pos)
  have htS : t ∉ S := fun ht ↦ ht_nper (hS_per t ht)
  let m := Nat.factorial (Nat.card V); let c' := g^[m] t
  let U₂ := imageSet hφ (constWord hk m) U₁
  have hU₂ : IsMinimalImage hφ U₂ := hU₁.imageSet hsub₁ (constWord hk m)
  have hsub₂ : U₂ ⊆ φ.obj ⁻¹' {SingleObj.star (Fin k)} := imageSet_subset_fiber hφ _ _
  have hU₂_eq : U₂ = insert c' S := by
    ext u; rw [mem_imageSet_constWord_iff hk hDeg f m U₁ u, hU₁_eq, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨v, rfl | hvS, rfl⟩
      exacts [Or.inl rfl,
        Or.inr ((iterate_card_factorial_of_isPeriodic (hS_per v hvS)).symm ▸ hvS)]
    · rintro (rfl | huS)
      exacts [⟨t, Or.inl rfl, rfl⟩,
        ⟨u, Or.inr huS, iterate_card_factorial_of_isPeriodic (hS_per u huS)⟩]
  have hc'_per : isPeriodic g c' := by
    have hm_ge : 1 ≤ m := Nat.factorial_pos (Nat.card V)
    simpa only [c', t, ← Function.iterate_add_apply] using
      tailLen_le_iff.mp (by omega : tailLen g x ≤ _)
  have hct : c' ≠ t := fun h ↦ ht_nper (h ▸ hc'_per)
  have hc'S : c' ∉ S := fun hcS ↦ by
    have hcard : U₂.ncard = U₁.ncard := hU₁.ncard_imageSet hsub₁ (constWord hk m)
    rw [hU₂_eq, Set.insert_eq_of_mem hcS, hU₁_eq,
      Set.ncard_insert_of_notMem htS (Set.toFinite S)] at hcard; omega
  have hsym : symmDiff U₁ U₂ = ({t, c'} : Set V) := by
    rw [hU₁_eq, hU₂_eq]; ext z; simp only [Set.mem_symmDiff, Set.mem_insert_iff,
      Set.mem_singleton_iff]; by_cases hzt : z = t <;> by_cases hzc : z = c' <;> simp_all
  exact ⟨φ, hφ, t, c', hct.symm,
    stabilityRel_of_symmDiff_isMinimalImage hSC hsub₁ hsub₂ hU₁ hU₂ hsym⟩

private lemma iterate_cyc_avoid {V : Type u} {g g' : V → V} (r₀ : V) (j d : ℕ)
    (h : ∀ t < d, g' (g^[j + t] r₀) = g (g^[j + t] r₀)) :
    ∀ t ≤ d, g'^[t] (g^[j] r₀) = g^[j + t] r₀
  | 0, _ => rfl
  | t + 1, ht => by
    rw [Function.iterate_succ_apply', iterate_cyc_avoid r₀ j d h t (by omega), h t (by omega),
      show j + (t + 1) = (j + t) + 1 by omega, Function.iterate_succ_apply']

private lemma contra_update_backedge {V : Type u} [DecidableEq V] [Finite V]
    {g : V → V} {p q x x₁ : V} {d : ℕ}
    (hle : score (Function.update g p q) ≤ score g) (hp_nper : ¬ isPeriodic g p)
    (hp_root : root g p = root g x) (hx : tailLen g x = maxTailLen g)
    (hx₁ : tailLen g x₁ = maxTailLen g) (hr₁ : root g x₁ ≠ root g x)
    (hd_lt : d < tailLen g q) (hd_min : ∀ j < d, g^[j] q ≠ p) (hd_eq : g^[d] q = p)
    (hx_drop : tailLen (Function.update g p q) x < maxTailLen g) : False := by
  let g' := Function.update g p q
  have hg'_self : g' p = q := Function.update_self p q g
  have hav : ∀ j < d, g' (g^[j] q) = g (g^[j] q) :=
    fun j hj ↦ Function.update_of_ne (hd_min j hj) q g
  have hgq : g'^[d] q = p := (iterate_eq_of_avoid hav d le_rfl).trans hd_eq
  have hp_per : isPeriodic g' p := ⟨d + 1, Nat.succ_pos _, by
    rw [Function.iterate_succ_apply, hg'_self, hgq]⟩
  let S : Set V := {w : V | ∃ j ≤ d, g^[j] q = w}
  have hS_inv : ∀ w ∈ S, g' w ∈ S := by
    rintro w ⟨j, hj, rfl⟩; rcases lt_or_eq_of_le hj with hlt | rfl
    · rw [hav j hlt]; exact ⟨j + 1, hlt, Function.iterate_succ_apply' g j q⟩
    · rw [hd_eq, hg'_self]; exact ⟨0, Nat.zero_le _, rfl⟩
  have hL_le : maxTailLen g ≤ maxTailLen g' := preserve_max_tail_of_root_ne hx₁ hr₁
    (isPeriodic_update_of_not_isPeriodic (isPeriodic_root g x₁) hp_nper)
    (fun i hi ↦ Function.update_of_ne (fun h ↦
      hr₁ ((root_iterate_le (by rw [hx₁]; omega)).symm.trans (h ▸ hp_root))) q g)
    (perSet_sub_of_invariant {p} (fun _ h ↦ Function.update_of_ne (by simpa using h) q g)
      (by rintro _ rfl; exact ⟨d, le_rfl, hd_eq⟩) hS_inv
      fun _ ⟨j, hj, h⟩ ↦ Or.inr (h ▸ (root_iterate_le (hj.trans hd_lt.le)).trans
        ((root_iterate_le hd_lt.le).symm.trans (hd_eq ▸ hp_root))))
  exact contra_of_nL_drop hle hL_le
    (fun v ↦ tailLen_le_of_hit_or_avoid hp_per (fun _ h ↦ Function.update_of_ne h q g) v
      (isPeriodic_update_of_not_isPeriodic (isPeriodic_root g v) hp_nper))
    hx hx_drop

private lemma core_case_three_u_flip {V : Type u} [Quiver.{v} V] [Finite V]
    (f : (v : V) → Star v) {g : V → V} (hg : g = fun v ↦ (f v).1)
    (hmax : ∀ f' : (v : V) → Star v, score (fun v ↦ (f' v).1) ≤ score g)
    (hL_pos : 0 < maxTailLen g) {x x₁ u : V}
    (hx : tailLen g x = maxTailLen g) (hx₁ : tailLen g x₁ = maxTailLen g)
    (hr₁ : root g x₁ ≠ root g x) (e₀ : u ⟶ x) (hr₀ : isPeriodic g (root g x)) :
    2 ≤ cycLen g (root g x) hr₀ ∧
      ∃ s < cycLen g (root g x) hr₀, g^[s] (root g x) = u ∧
        (∀ v j, s < j → j < cycLen g (root g x) hr₀ → root g v = g^[j] (root g x) →
          tailLen g v + (cycLen g (root g x) hr₀ - j) ≤ maxTailLen g) ∧
        ∃ v' j', s < j' ∧ j' < cycLen g (root g x) hr₀ ∧
          root g v' = g^[j'] (root g x) ∧
          tailLen g v' + (cycLen g (root g x) hr₀ - j') = maxTailLen g := by
  classical
  set L := maxTailLen g; set r₀ := root g x; set q := cycLen g r₀ hr₀
  let g' := Function.update g u x
  have hg'_self : g' u = x := Function.update_self u x g
  have hg'_ne : ∀ {z}, z ≠ u → g' z = g z := fun h ↦ Function.update_of_ne h x g
  have hle : score g' ≤ score g := by
    simpa [g', hg, fst_update] using hmax (Function.update f u ⟨x, e₀⟩)
  by_cases hPx : ∃ i < L, g^[i] x = u
  · exfalso; obtain ⟨i₀, hi₀, hi₀u⟩ := hPx
    have hmin : ∀ j < i₀, g^[j] x ≠ u := fun j hj heq ↦ by
      have h1 := tailLen_iterate_le (g := g) (v := x) (d := j) (by rw [hx]; omega)
      have h2 := tailLen_iterate_le (g := g) (v := x) (d := i₀) (by rw [hx]; omega)
      rw [heq] at h1; rw [hi₀u] at h2; omega
    have hx_per : isPeriodic (Function.update g u x) x := ⟨i₀ + 1, Nat.succ_pos _, by
      rw [Function.iterate_succ_apply',
        iterate_eq_of_avoid (fun j hj ↦ hg'_ne (hmin j hj)) i₀ le_rfl, hi₀u]; exact hg'_self⟩
    exact contra_update_backedge hle (hi₀u ▸ lt_tailLen_iff.mp (by rw [hx]; omega))
      (hi₀u ▸ root_iterate_le (by rw [hx]; omega)) hx hx₁ hr₁ (hx ▸ hi₀) hmin hi₀u
      (by rw [tailLen_eq_zero_iff.mpr hx_per]; exact hL_pos)
  · push Not at hPx
    have hav_x : ∀ i < L, g' (g^[i] x) = g (g^[i] x) := fun i hi ↦ hg'_ne (hPx i hi)
    have hgx_L : g'^[L] x = r₀ := by rw [iterate_eq_of_avoid hav_x L le_rfl, ← hx]; rfl
    by_cases huC : u ∈ cycSet g r₀
    · obtain ⟨s, hs, hsu⟩ := (mem_cycSet_iff_exists_lt hr₀).mp huC; change s < q at hs
      have hcyc_ne : ∀ t < q, t ≠ s → g^[t] r₀ ≠ u := fun t ht hts h ↦
        hts (cycLen_inj hr₀ ht hs (h.trans hsu.symm))
      let S : Set V := {w : V | ∃ i < L, g^[i] x = w} ∪ {w : V | ∃ t ≤ s, g^[t] r₀ = w}
      have hS_inv : ∀ w ∈ S, g' w ∈ S := by
        rintro w (⟨i, hi, rfl⟩ | ⟨t, ht, rfl⟩)
        · rw [hav_x i hi]; by_cases hi1 : i + 1 < L
          exacts [Or.inl ⟨i + 1, hi1, Function.iterate_succ_apply' g i x⟩,
            Or.inr ⟨0, Nat.zero_le _, by
              rw [← Function.iterate_succ_apply' g i x, show i.succ = L by omega, ← hx]; rfl⟩]
        · rcases lt_or_eq_of_le ht with hlt | rfl
          · rw [hg'_ne (hcyc_ne t (hlt.trans hs) hlt.ne)]
            exact Or.inr ⟨t + 1, hlt, Function.iterate_succ_apply' g t r₀⟩
          · rw [hsu, hg'_self]; exact Or.inl ⟨0, hL_pos, rfl⟩
      have hc_t : ∀ t ≤ s, g'^[t] r₀ = g^[t] r₀ :=
        iterate_eq_of_avoid fun t ht ↦ hg'_ne (hcyc_ne t (ht.trans hs) ht.ne)
      have hr₀_per : isPeriodic g' r₀ := ⟨s + 1 + L, by omega, by
        rw [show s + 1 + L = L + (s + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply', hc_t s le_rfl, hsu, hg'_self, hgx_L]⟩
      have hx_per : isPeriodic g' x := (by
        rw [Function.iterate_succ_apply', hc_t s le_rfl, hsu, hg'_self] :
        g'^[s + 1] r₀ = x) ▸ isPeriodic_iterate hr₀_per (s + 1)
      have hL_le_of : isPeriodic g' (root g x₁) → L ≤ maxTailLen g' := fun hr₁_per ↦
        preserve_max_tail_of_root_ne hx₁ hr₁ hr₁_per
          (fun i hi ↦ hg'_ne fun h ↦ lt_tailLen_iff.mp (hx₁ ▸ hi)
            (h ▸ cycSet_subset_perSet hr₀ huC))
          (perSet_sub_of_invariant {u} (fun _ h ↦ hg'_ne (by simpa using h))
            (by rintro _ rfl; exact Or.inr ⟨s, le_rfl, hsu⟩) hS_inv
            (by rintro _ (⟨i, hi, rfl⟩ | ⟨t, _, rfl⟩)
                exacts [Or.inr (root_iterate_le (by rw [hx]; omega)),
                  Or.inl (cycSet_subset_perSet hr₀ ⟨t, rfl⟩)]))
      have hper_avoid : ∀ r, isPeriodic g r → r ∉ cycSet g r₀ → isPeriodic g' r :=
        fun r hr hrC ↦ isPeriodic_update_of_notMem_cycSet hr
          fun h ↦ notMem_cycSet_of_notMem hr₀ hr hrC u h huC
      by_cases hq1 : q = 1
      · exfalso; have hs0 : s = 0 := by omega
        have hur : u = r₀ := by simpa [hs0] using hsu.symm
        have hper_r : ∀ r, isPeriodic g r → isPeriodic g' r := fun r hr ↦
          if hrC : r ∈ cycSet g r₀ then
            let ⟨m, hm, hmr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hrC
            (by rw [show m = 0 by omega] at hmr; exact hmr.symm) ▸ hr₀_per
          else hper_avoid r hr hrC
        refine contra_of_nL_drop hle (hL_le_of (hper_r _ (isPeriodic_root g x₁)))
          (fun v ↦ tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
            (hper_r _ (isPeriodic_root g v))
            fun i hi ↦ hg'_ne fun h ↦ lt_tailLen_iff.mp hi (h ▸ hur ▸ hr₀))
          hx (by rw [tailLen_eq_zero_iff.mpr hx_per]; exact hL_pos)
      · have hq2 : 2 ≤ q := by have := cycLen_pos hr₀; omega
        have hstep : ∀ {j}, s < j → j < q → ∀ t ≤ q - j, g'^[t] (g^[j] r₀) = g^[j + t] r₀ :=
          fun {j} _ _ ↦ iterate_cyc_avoid r₀ j (q - j) fun t ht ↦
            hg'_ne (hcyc_ne (j + t) (by omega) (by omega))
        have hav_tail : ∀ v, ∀ i < tailLen g v, g' (g^[i] v) = g (g^[i] v) := fun v i hi ↦
          hg'_ne fun h ↦ lt_tailLen_iff.mp hi (h ▸ cycSet_subset_perSet hr₀ huC)
        by_cases hHigh :
            ∃ v j, s < j ∧ j < q ∧ root g v = g^[j] r₀ ∧ L + 1 ≤ tailLen g v + (q - j)
        · exfalso; obtain ⟨v, j, hj_gt, hj_lt, hvj, hbd⟩ := hHigh
          have hgv_t := iterate_eq_of_avoid (hav_tail v)
          refine contra_tail_gt hle hS_inv (w := v) (d := tailLen g v + (q - j)) (by omega)
            (fun i hi ↦ ?_) (by
              rw [Nat.add_comm, Function.iterate_add_apply, hgv_t _ le_rfl]
              change g'^[q - j] (root g v) ∈ S
              rw [hvj, hstep hj_gt hj_lt _ le_rfl, Nat.add_sub_cancel' hj_lt.le,
                iterate_cycLen hr₀]
              exact Or.inr ⟨0, Nat.zero_le _, rfl⟩)
          rcases lt_or_ge i (tailLen g v) with hiv | hiv
          · rw [hgv_t i hiv.le]; rintro (⟨a, ha, ha_eq⟩ | ⟨t, _, ht_eq⟩)
            · have hrt := congrArg (root g) ha_eq.symm
              rw [root_iterate_le hiv.le, root_iterate_le (by rw [hx]; omega), hvj] at hrt
              exact absurd (cycLen_inj hr₀ hj_lt (cycLen_pos hr₀) hrt) (by omega)
            · exact lt_tailLen_iff.mp hiv (ht_eq ▸ cycSet_subset_perSet hr₀ ⟨t, rfl⟩)
          · rw [show i = (i - tailLen g v) + tailLen g v by omega, Function.iterate_add_apply,
              hgv_t _ le_rfl]
            change g'^[i - tailLen g v] (root g v) ∉ S; rw [hvj, hstep hj_gt hj_lt _ (by omega)]
            rintro (⟨a, ha, ha_eq⟩ | ⟨t, ht, ht_eq⟩)
            · exact lt_tailLen_iff.mp (hx ▸ ha) (ha_eq ▸ isPeriodic_iterate hr₀ _)
            · exact absurd (cycLen_inj hr₀ (by omega) (ht.trans_lt hs) ht_eq.symm) (by omega)
        · push Not at hHigh
          by_cases hLow : ∀ v j, s < j → j < q → root g v = g^[j] r₀ →
              tailLen g v + (q - j) ≤ L - 1
          · exfalso
            have hc_per : ∀ j ≤ s, isPeriodic g' (g^[j] r₀) :=
              fun j hj ↦ hc_t j hj ▸ isPeriodic_iterate hr₀_per j
            have hr₁_per : isPeriodic g' (root g x₁) :=
              if hr₁C : root g x₁ ∈ cycSet g r₀ then
                let ⟨t, ht, htr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hr₁C
                if hts : t ≤ s then htr ▸ hc_per t hts
                else absurd (hLow x₁ t (by omega) ht htr.symm) (by omega)
              else hper_avoid _ (isPeriodic_root g x₁) hr₁C
            refine contra_of_nL_drop hle (hL_le_of hr₁_per) (fun v ↦ ?_) hx
              (by rw [tailLen_eq_zero_iff.mpr hx_per]; exact hL_pos)
            by_cases hrvC : root g v ∈ cycSet g r₀
            · obtain ⟨j, hj, hjr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hrvC
              by_cases hjs : j ≤ s
              · exact tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
                  (hjr ▸ hc_per j hjs) (hav_tail v)
              · have hreach : g'^[tailLen g v + (q - j)] v = r₀ := by
                  rw [Nat.add_comm, Function.iterate_add_apply,
                    iterate_eq_of_avoid (hav_tail v) _ le_rfl]
                  change g'^[q - j] (root g v) = r₀
                  rw [← hjr, hstep (by omega) hj _ le_rfl, Nat.add_sub_cancel' hj.le,
                    iterate_cycLen hr₀]
                have hlt : tailLen g' v < L := (tailLen_le_iff.mpr (hreach ▸ hr₀_per)).trans_lt
                  (Nat.lt_of_le_of_lt (hLow v j (by omega) hj hjr.symm) (by omega))
                exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
            · exact tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
                (hper_avoid _ (isPeriodic_root g v) hrvC) (hav_tail v)
          · push Not at hLow; obtain ⟨v', j', hj'_gt, hj'_lt, hv'j, hv'_gt⟩ := hLow
            have hv'_le := hHigh v' j' hj'_gt hj'_lt hv'j
            exact ⟨hq2, s, hs, hsu, fun v j h1 h2 h3 ↦ Nat.lt_succ_iff.mp (hHigh v j h1 h2 h3),
              v', j', hj'_gt, hj'_lt, hv'j, by omega⟩
    · exfalso; refine contra_tail_gt hle (fun w hw ↦ by
        rw [hg'_ne (fun h ↦ huC (h ▸ hw))]; exact map_mem_cycSet hw) (w := u) (d := L + 1)
        (by omega) (fun i hi ↦ ?_)
        (by rw [Function.iterate_succ_apply, hg'_self, hgx_L]; exact mem_cycSet_self g r₀)
      rcases i with _ | j
      · exact huC
      · rw [Function.iterate_succ_apply, hg'_self, iterate_eq_of_avoid hav_x j (by omega)]
        exact fun hmem ↦ lt_tailLen_iff.mp (by rw [hx]; omega) (cycSet_subset_perSet hr₀ hmem)

private lemma core_case_three_A {V : Type u} [Quiver.{v} V] [Finite V] (f : (v : V) → Star v)
    {g : V → V} (hg : g = fun v ↦ (f v).1)
    (hmax : ∀ f' : (v : V) → Star v, score (fun v ↦ (f' v).1) ≤ score g)
    {x x₁ : V} (hx : tailLen g x = maxTailLen g) (hx₁ : tailLen g x₁ = maxTailLen g)
    (hr₁ : root g x₁ ≠ root g x) (hr₀ : isPeriodic g (root g x))
    (hq2 : 2 ≤ cycLen g (root g x) hr₀)
    {a_L : V} (ha_L : a_L = g^[cycLen g (root g x) hr₀ - 1] (root g x))
    (e₁ : Star a_L) (hw : e₁.1 ≠ root g x) : False := by
  classical
  set L := maxTailLen g; set r₀ := root g x; set q := cycLen g r₀ hr₀
  let w := e₁.1; let g' := Function.update g a_L w
  have hg'_self : g' a_L = w := Function.update_self a_L w g
  have hg'_ne : ∀ {z}, z ≠ a_L → g' z = g z := fun h ↦ Function.update_of_ne h w g
  have ha_mem : a_L ∈ cycSet g r₀ := ⟨q - 1, ha_L.symm⟩
  have hle : score g' ≤ score g := by
    simpa [g', hg, fst_update] using hmax (Function.update f a_L e₁)
  have hav_tail : ∀ v, ∀ i < tailLen g v, g' (g^[i] v) = g (g^[i] v) := fun v i hi ↦
    hg'_ne fun h ↦ lt_tailLen_iff.mp hi (h ▸ cycSet_subset_perSet hr₀ ha_mem)
  have hav_x : ∀ i < L, g' (g^[i] x) = g (g^[i] x) :=
    fun i hi ↦ hav_tail x i (by rw [hx]; exact hi)
  have hgx_L : g'^[L] x = r₀ := by rw [iterate_eq_of_avoid hav_x L le_rfl, ← hx]; rfl
  have hcyc_ne : ∀ t < q - 1, g^[t] r₀ ≠ a_L := fun t ht h ↦
    absurd (cycLen_inj hr₀ (by omega) (by omega) (h.trans ha_L)) (by omega)
  have hgc_t : ∀ t ≤ q - 1, g'^[t] r₀ = g^[t] r₀ :=
    iterate_eq_of_avoid fun t ht ↦ hg'_ne (hcyc_ne t ht)
  by_cases hwC : root g w ∈ cycSet g r₀
  · obtain ⟨j, hj, hjr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hwC; change j < q at hj
    by_cases hj0 : j = 0
    · have hw_root : root g w = r₀ := by simpa [hj0] using hjr.symm
      have hw_pos : 0 < tailLen g w := Nat.pos_of_ne_zero fun hz ↦
        hw (by rw [← hw_root, root, hz, Function.iterate_zero_apply])
      have hgw_r : g'^[tailLen g w] w = r₀ := by
        rw [iterate_eq_of_avoid (hav_tail w) _ le_rfl, ← hw_root]; rfl
      have hw_per : isPeriodic g' w := ⟨tailLen g w + q, by omega, by
        rw [Nat.add_comm, Function.iterate_add_apply, hgw_r, show q = (q - 1) + 1 by omega,
          Function.iterate_succ_apply', hgc_t _ le_rfl, ← ha_L, hg'_self]⟩
      have hper_sub : perSet g ⊆ perSet g' := fun v hv ↦ by
        by_cases hvC : v ∈ cycSet g r₀
        · obtain ⟨t, ht, rfl⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hvC
          exact (by rw [Function.iterate_add_apply, hgw_r, hgc_t t (by omega)] :
            g'^[t + tailLen g w] w = g^[t] r₀) ▸ isPeriodic_iterate hw_per (t + tailLen g w)
        · exact isPeriodic_update_of_notMem_cycSet hv
            fun h ↦ notMem_cycSet_of_notMem hr₀ hv hvC a_L h ha_mem
      let S : Set V := {z : V | ∃ i < tailLen g w, g^[i] w = z} ∪ cycSet g r₀
      have hS_inv : ∀ z ∈ S, g' z ∈ S := by
        rintro z (⟨i, hi, rfl⟩ | hzC)
        · rw [hav_tail w i hi]; by_cases hi1 : i + 1 < tailLen g w
          exacts [Or.inl ⟨i + 1, hi1, Function.iterate_succ_apply' g i w⟩, Or.inr (by
            rw [← Function.iterate_succ_apply' g i w, show i.succ = tailLen g w by omega]
            exact hw_root ▸ mem_cycSet_self g r₀)]
        · obtain ⟨t, ht, rfl⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hzC
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt ht) with hlt | rfl
          · rw [hg'_ne (hcyc_ne t hlt)]; exact Or.inr ⟨t + 1, Function.iterate_succ_apply' g t r₀⟩
          · rw [← ha_L, hg'_self]; exact Or.inl ⟨0, hw_pos, rfl⟩
      have hL_le : L ≤ maxTailLen g' := preserve_max_tail_of_root_ne hx₁ hr₁
        (hper_sub (isPeriodic_root g x₁)) (fun i hi ↦ hav_tail x₁ i (by rw [hx₁]; exact hi))
        (perSet_sub_of_invariant {a_L} (fun _ h ↦ hg'_ne (by simpa using h))
          (by rintro _ rfl; exact Or.inr ha_mem) hS_inv
          (by rintro _ (⟨i, hi, rfl⟩ | hzC)
              exacts [Or.inr ((root_iterate_le hi.le).trans hw_root),
                Or.inl (cycSet_subset_perSet hr₀ hzC)]))
      obtain ⟨_, hM, hR⟩ := maxTailSet_maxRoots_subset_of_drop hL_le fun v ↦
        tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
          (hper_sub (isPeriodic_root g v)) (hav_tail v)
      have hcyc_lt : (perSet g).ncard < (perSet g').ncard :=
        (Set.ncard_le_ncard (Set.subset_sdiff_singleton hper_sub
          (tailLen_eq_zero_iff.not.mp (by omega))) (Set.toFinite _)).trans_lt
          (Set.ncard_sdiff_singleton_lt_of_mem hw_per (Set.toFinite _))
      have := ncard_le_card_univ (maxTailSet g)
      refine not_lt_score_of_le hle hL_le (Set.ncard_le_ncard hR (Set.toFinite _))
        (Prod.Lex.toLex_lt_toLex.mpr ?_)
      rcases lt_or_eq_of_le (Set.ncard_le_ncard hM (Set.toFinite _)) with h2 | h2
      exacts [Or.inl (by omega), Or.inr ⟨by rw [h2], hcyc_lt⟩]
    · have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
      let S : Set V := {z : V | ∃ t, j ≤ t ∧ t < q ∧ g^[t] r₀ = z} ∪
        {z : V | ∃ i < tailLen g w, g^[i] w = z}
      have hS_inv : ∀ z ∈ S, g' z ∈ S := by
        rintro z (⟨t, hjt, htq, rfl⟩ | ⟨i, hi, rfl⟩)
        · rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt htq) with hlt | rfl
          · rw [hg'_ne (hcyc_ne t hlt)]
            exact Or.inl ⟨t + 1, by omega, by omega, Function.iterate_succ_apply' g t r₀⟩
          · rw [← ha_L, hg'_self]
            exact if hw0 : tailLen g w = 0 then
              Or.inl ⟨j, le_rfl, hj, by rw [hjr, root, hw0, Function.iterate_zero_apply]⟩
            else Or.inr ⟨0, Nat.pos_of_ne_zero hw0, rfl⟩
        · rw [hav_tail w i hi]; by_cases hi1 : i + 1 < tailLen g w
          exacts [Or.inr ⟨i + 1, hi1, Function.iterate_succ_apply' g i w⟩,
            Or.inl ⟨j, le_rfl, hj, by
              rw [← Function.iterate_succ_apply' g i w, show i.succ = tailLen g w by omega]
              exact hjr⟩]
      refine contra_tail_gt hle hS_inv (w := x) (d := L + j) (by omega) (fun i hi ↦ ?_) (by
        rw [Nat.add_comm, Function.iterate_add_apply, hgx_L, hgc_t j (by omega)]
        exact Or.inl ⟨j, le_rfl, hj, rfl⟩)
      rcases lt_or_ge i L with hiL | hiL
      · rw [iterate_eq_of_avoid hav_x i hiL.le]; rintro (⟨t, _, _, ht_eq⟩ | ⟨a, ha, ha_eq⟩)
        · exact lt_tailLen_iff.mp (hx ▸ hiL) (ht_eq ▸ isPeriodic_iterate hr₀ t)
        · have hrt := congrArg (root g) ha_eq
          rw [root_iterate_le ha.le, root_iterate_le (by rw [hx]; omega), ← hjr] at hrt
          exact absurd (cycLen_inj hr₀ hj (cycLen_pos hr₀) hrt) (by omega)
      · rw [show i = (i - L) + L by omega, Function.iterate_add_apply, hgx_L,
          hgc_t (i - L) (by omega)]
        rintro (⟨t, hjt, htq, ht_eq⟩ | ⟨a, ha, ha_eq⟩)
        · exact absurd (cycLen_inj hr₀ htq (by omega) ht_eq) (by omega)
        · exact lt_tailLen_iff.mp ha (ha_eq ▸ isPeriodic_iterate hr₀ _)
  · let S : Set V := cycSet g (root g w)
    have hdisj : ∀ z ∈ S, z ∉ cycSet g r₀ := notMem_cycSet_of_notMem hr₀ (isPeriodic_root g w) hwC
    have hS_inv : ∀ z ∈ S, g' z ∈ S := fun z hz ↦ by
      rw [hg'_ne (by rintro rfl; exact hdisj z hz ha_mem)]; exact map_mem_cycSet hz
    have hgw_L : g'^[L + q] x = w := by
      rw [show L + q = (q - 1 + 1) + L by omega, Function.iterate_add_apply, hgx_L,
        Function.iterate_succ_apply', hgc_t _ le_rfl, ← ha_L, hg'_self]
    refine contra_tail_gt hle hS_inv (w := x) (d := L + q + tailLen g w) (by omega)
      (fun i hi hzS ↦ ?_) (by
        rw [Nat.add_comm, Function.iterate_add_apply, hgw_L,
          iterate_eq_of_avoid (hav_tail w) _ le_rfl]
        exact mem_cycSet_self g (root g w))
    rcases lt_or_ge i L with hiL | hiL
    · rw [iterate_eq_of_avoid hav_x i hiL.le] at hzS
      exact lt_tailLen_iff.mp (hx ▸ hiL) (cycSet_subset_perSet (isPeriodic_root g w) hzS)
    · rcases lt_or_ge i (L + q) with hiq | hiq
      · rw [show i = (i - L) + L by omega, Function.iterate_add_apply, hgx_L,
          hgc_t (i - L) (by omega)] at hzS; exact hdisj _ hzS ⟨i - L, rfl⟩
      · rw [show i = (i - (L + q)) + (L + q) by omega, Function.iterate_add_apply, hgw_L,
          iterate_eq_of_avoid (hav_tail w) _ (by omega)] at hzS
        exact lt_tailLen_iff.mp (by omega) (cycSet_subset_perSet (isPeriodic_root g w) hzS)

private lemma core_case_three_B1 {V : Type u} [Quiver.{v} V] [Finite V] [Nonempty V]
    {k : ℕ} (hk : 0 < k) (hDeg : HasConstantOutDegree V k) (f : (v : V) → Star v) {g : V → V}
    (hL_pos : 0 < maxTailLen g) {x : V} (hx : tailLen g x = maxTailLen g)
    (hr₀ : isPeriodic g (root g x)) {a_L y : V}
    (ha_L : a_L = g^[cycLen g (root g x) hr₀ - 1] (root g x)) (hy : y = g^[maxTailLen g - 1] x)
    (hA : ∀ e : Star a_L, e.1 = root g x) (hB : ∀ e : Star y, e.1 = root g x) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver),
      ∃ I₁ I₂ : V, I₁ ≠ I₂ ∧ StabilityRel hφ I₁ I₂ := by
  have hne : y ≠ a_L := fun h ↦
    (hy ▸ lt_tailLen_iff.mp (by rw [hx]; exact Nat.sub_lt hL_pos Nat.one_pos))
      (h ▸ ha_L ▸ isPeriodic_iterate hr₀ _)
  let φ := roadColouringOfStar (extendOutMapEquiv hk hDeg f)
  let hφ := roadColouringOfStar_isRightResolver (extendOutMapEquiv hk hDeg f)
  refine ⟨φ, hφ, y, a_L, hne, (stabilityRel_iff hφ y a_L).mpr ⟨rfl, fun {w} u ↦ ?_⟩⟩
  let e : w ⟶ SingleObj.star (Fin k) := SingleObj.toHom ⟨0, hk⟩
  refine ⟨SingleObj.star (Fin k), e.toPath, ?_⟩
  obtain ⟨e₀, p', hp⟩ := path_first_arrow_split (u.comp e.toPath) (by simp)
  simp only [Path.cast_rfl_rfl, hp, liftEnd_comp]; rw [liftEnd_hom, hB _, liftEnd_hom, hA _]

private lemma core_case_three_B2 {V : Type u} [Quiver.{v} V] [Finite V] (f : (v : V) → Star v)
    {g : V → V} (hg : g = fun v ↦ (f v).1)
    (hmax : ∀ f' : (v : V) → Star v, score (fun v ↦ (f' v).1) ≤ score g)
    (hL_pos : 0 < maxTailLen g) {x x₁ u : V}
    (hx : tailLen g x = maxTailLen g) (hx₁ : tailLen g x₁ = maxTailLen g)
    (hr₁ : root g x₁ ≠ root g x) (e₀ : u ⟶ x) (hr₀ : isPeriodic g (root g x))
    {s : ℕ} (hs : s < cycLen g (root g x) hr₀) (hsu : g^[s] (root g x) = u)
    (hMA : ∀ v j, s < j → j < cycLen g (root g x) hr₀ → root g v = g^[j] (root g x) →
      tailLen g v + (cycLen g (root g x) hr₀ - j) ≤ maxTailLen g)
    {v' : V} {j' : ℕ} (hj'_gt : s < j') (hj'_lt : j' < cycLen g (root g x) hr₀)
    (hv'j : root g v' = g^[j'] (root g x))
    (hv'_len : tailLen g v' + (cycLen g (root g x) hr₀ - j') = maxTailLen g)
    {y : V} (hy : y = g^[maxTailLen g - 1] x) (e₂ : Star y) (hz : e₂.1 ≠ root g x) :
    False := by
  classical
  set L := maxTailLen g; set r₀ := root g x; set q := cycLen g r₀ hr₀; let z := e₂.1
  have hy_nper : ¬ isPeriodic g y :=
    hy ▸ lt_tailLen_iff.mp (by rw [hx]; exact Nat.sub_lt hL_pos Nat.one_pos)
  have hy_root : root g y = r₀ := hy ▸ root_iterate_le (by rw [hx]; omega)
  have hy_tail : tailLen g y = 1 := by rw [hy, tailLen_iterate_le (by rw [hx]; omega), hx]; omega
  have hu_mem : u ∈ cycSet g r₀ := ⟨s, hsu⟩
  have hyu : y ≠ u := fun h ↦ hy_nper (h ▸ cycSet_subset_perSet hr₀ hu_mem)
  have hx_ne_y : ∀ i < L - 1, g^[i] x ≠ y := fun i hi h ↦ by
    have h1 := tailLen_iterate_le (g := g) (v := x) (d := i) (by rw [hx]; omega)
    rw [h, hy_tail, hx] at h1; omega
  by_cases hz_per : isPeriodic g z
  · let g₂ := Function.update (Function.update g y z) u x
    have hg₂_u : g₂ u = x := Function.update_self u x (Function.update g y z)
    have hg₂_y : g₂ y = z := by simp [g₂, hyu]
    have hg₂_ne : ∀ {w}, w ≠ u → w ≠ y → g₂ w = g w := fun h1 h2 ↦ by simp [g₂, h1, h2]
    have hle₂ : score g₂ ≤ score g := by
      simpa [g₂, hg, fst_update] using
        hmax (Function.update (Function.update f y e₂) u ⟨x, e₀⟩)
    have hcyc_g₂ : ∀ t < q, t ≠ s → g₂ (g^[t] r₀) = g (g^[t] r₀) := fun t ht hts ↦ hg₂_ne
      (fun h ↦ hts (cycLen_inj hr₀ ht hs (h.trans hsu.symm)))
      (fun h ↦ hy_nper (h ▸ cycSet_subset_perSet hr₀ ⟨t, rfl⟩))
    have hav_g₂ : ∀ v {d}, d ≤ tailLen g v → (∀ i < d, g^[i] v ≠ y) →
        ∀ i < d, g₂ (g^[i] v) = g (g^[i] v) := fun v _ hd hv i hi ↦ hg₂_ne
      (fun h ↦ lt_tailLen_iff.mp (hi.trans_le hd) (h ▸ cycSet_subset_perSet hr₀ hu_mem))
      (hv i hi)
    have hav_x : ∀ i < L - 1, g₂ (g^[i] x) = g (g^[i] x) := hav_g₂ x (by rw [hx]; omega) hx_ne_y
    have hgx_y : g₂^[L - 1] x = y := (iterate_eq_of_avoid hav_x (L - 1) le_rfl).trans hy.symm
    have hgx_z : g₂^[L] x = z := by
      rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply', hgx_y, hg₂_y]
    have hc_s : ∀ t ≤ s, g₂^[t] r₀ = g^[t] r₀ :=
      iterate_eq_of_avoid fun t ht ↦ hcyc_g₂ t (ht.trans hs) ht.ne
    have hstep : ∀ {j}, s < j → j < q → ∀ t ≤ q - j, g₂^[t] (g^[j] r₀) = g^[j + t] r₀ :=
      fun {j} _ _ ↦ iterate_cyc_avoid r₀ j (q - j) fun t ht ↦
        hcyc_g₂ (j + t) (by omega) (by omega)
    have hr₀_z : g₂^[s + 1 + L] r₀ = z := by
      rw [show s + 1 + L = L + (s + 1) by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply', hc_s s le_rfl, hsu, hg₂_u, hgx_z]
    by_cases hzC : z ∈ cycSet g r₀
    · obtain ⟨k, hk_lt, hkr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hzC; change k < q at hk_lt
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hz (by simpa [hk0] using hkr.symm)
      by_cases hsk : s < k
      · have hr₀_per : isPeriodic g₂ r₀ := ⟨(s + 1 + L) + (q - k), by omega, by
          rw [Nat.add_comm, Function.iterate_add_apply, hr₀_z, ← hkr, hstep hsk hk_lt _ le_rfl,
            show k + (q - k) = q by omega, iterate_cycLen hr₀]⟩
        have hx_per : isPeriodic g₂ x := (by
          rw [Function.iterate_succ_apply', hc_s s le_rfl, hsu, hg₂_u] :
          g₂^[s + 1] r₀ = x) ▸ isPeriodic_iterate hr₀_per (s + 1)
        have hy_per : isPeriodic g₂ y := hgx_y ▸ isPeriodic_iterate hx_per (L - 1)
        have hz₂_per : isPeriodic g₂ z := hgx_z ▸ isPeriodic_iterate hx_per L
        let S : Set V := {w : V | ∃ a < L, g^[a] x = w} ∪ cycSet g r₀
        have hS_inv : ∀ w ∈ S, g₂ w ∈ S := by
          rintro w (⟨a, ha, rfl⟩ | hwC)
          · by_cases ha1 : a < L - 1
            · rw [hav_x a ha1]; exact Or.inl ⟨a + 1, by omega, Function.iterate_succ_apply' g a x⟩
            · rw [show a = L - 1 by omega, ← hy, hg₂_y]; exact Or.inr ⟨k, hkr⟩
          · by_cases hwu : w = u
            · rw [hwu, hg₂_u]; exact Or.inl ⟨0, hL_pos, rfl⟩
            · rw [hg₂_ne hwu (fun h ↦ hy_nper (h ▸ cycSet_subset_perSet hr₀ hwC))]
              exact Or.inr (map_mem_cycSet hwC)
        have hper_cyc : ∀ m < q, (m ≤ s ∨ k ≤ m) → isPeriodic g₂ (g^[m] r₀) := by
          rintro m hm (hms | hmk)
          · exact hc_s m hms ▸ isPeriodic_iterate hr₀_per m
          · exact (by rw [← hkr, hstep hsk hk_lt (m - k) (by omega),
              show k + (m - k) = m by omega] :
              g₂^[m - k] z = g^[m] r₀) ▸ isPeriodic_iterate hz₂_per (m - k)
        have hper_avoid : ∀ r, isPeriodic g r → r ∉ cycSet g r₀ → isPeriodic g₂ r :=
          fun r hr hrC ↦ isPeriodic_of_avoid_cycSet hr fun w hw ↦ hg₂_ne
            (fun h ↦ notMem_cycSet_of_notMem hr₀ hr hrC w hw (h ▸ hu_mem))
            (fun h ↦ hy_nper (h ▸ cycSet_subset_perSet hr hw))
        have hr₁_per : isPeriodic g₂ (root g x₁) :=
          if hr₁C : root g x₁ ∈ cycSet g r₀ then
            let ⟨m, hm, hmr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hr₁C
            if hmk : m ≤ s ∨ k ≤ m then hmr ▸ hper_cyc m hm hmk
            else absurd (hMA x₁ m (by omega) hm hmr.symm) (by rw [hx₁]; omega)
          else hper_avoid _ (isPeriodic_root g x₁) hr₁C
        have hL_le : L ≤ maxTailLen g₂ := preserve_max_tail_of_root_ne hx₁ hr₁ hr₁_per
          (hav_g₂ x₁ (by rw [hx₁]) fun i hi h ↦
            hr₁ ((root_iterate_le (by rw [hx₁]; omega)).symm.trans (h ▸ hy_root)))
          (perSet_sub_of_invariant {u, y}
            (fun _ hw ↦ hg₂_ne (fun h ↦ hw (Or.inl h)) (fun h ↦ hw (Or.inr h)))
            (by rintro _ (rfl | rfl)
                exacts [Or.inr hu_mem, Or.inl ⟨L - 1, Nat.sub_lt hL_pos Nat.one_pos, hy.symm⟩])
            hS_inv (by rintro _ (⟨a, ha, rfl⟩ | hwC)
                       exacts [Or.inr (root_iterate_le (by rw [hx]; omega)),
                         Or.inl (cycSet_subset_perSet hr₀ hwC)]))
        refine contra_of_nL_drop hle₂ hL_le (fun v ↦ ?_) hx
          (by rw [tailLen_eq_zero_iff.mpr hx_per]; exact hL_pos)
        by_cases hhit_y : ∃ i < tailLen g v, g^[i] v = y
        · have hlt := tailLen_lt_of_hit hy_per hhit_y
            fun w hw hwy ↦ hg₂_ne (fun h ↦ hw (h ▸ cycSet_subset_perSet hr₀ hu_mem)) hwy
          exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
        · push Not at hhit_y; have hav_v := hav_g₂ v le_rfl hhit_y
          by_cases hrvC : root g v ∈ cycSet g r₀
          · obtain ⟨m, hm, hmr⟩ := (mem_cycSet_iff_exists_lt hr₀).mp hrvC
            by_cases hmk : m ≤ s ∨ k ≤ m
            · exact tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
                (hmr ▸ hper_cyc m hm hmk) hav_v
            · have hle_bd := hMA v m (by omega) hm hmr.symm
              have hreach : g₂^[tailLen g v + (k - m)] v = z := by
                rw [Nat.add_comm, Function.iterate_add_apply, iterate_eq_of_avoid hav_v _ le_rfl]
                change g₂^[k - m] (root g v) = z
                rw [← hmr, hstep (by omega) hm (k - m) (by omega),
                  show m + (k - m) = k by omega, hkr]
              have hlt : tailLen g₂ v < L :=
                (tailLen_le_iff.mpr (hreach ▸ hz₂_per)).trans_lt (by omega)
              exact ⟨hlt.le, fun heq ↦ absurd heq hlt.ne⟩
          · exact tailLen_le_of_avoid_tail (tailLen_le_maxTailLen g v)
              (hper_avoid _ (isPeriodic_root g v) hrvC) hav_v
      · let S : Set V := {w : V | ∃ t, k ≤ t ∧ t ≤ s ∧ g^[t] r₀ = w} ∪
          {w : V | ∃ a < L, g^[a] x = w}
        have hS_inv : ∀ w ∈ S, g₂ w ∈ S := by
          rintro w (⟨t, hkt, hts, rfl⟩ | ⟨a, ha, rfl⟩)
          · rcases lt_or_eq_of_le hts with hlt | rfl
            · rw [hcyc_g₂ t (hlt.trans hs) hlt.ne]
              exact Or.inl ⟨t + 1, by omega, hlt, Function.iterate_succ_apply' g t r₀⟩
            · rw [hsu, hg₂_u]; exact Or.inr ⟨0, hL_pos, rfl⟩
          · by_cases ha1 : a < L - 1
            · rw [hav_x a ha1]; exact Or.inr ⟨a + 1, by omega, Function.iterate_succ_apply' g a x⟩
            · rw [show a = L - 1 by omega, ← hy, hg₂_y]; exact Or.inl ⟨k, le_rfl, by omega, hkr⟩
        have hav_v' : ∀ i < tailLen g v', g₂ (g^[i] v') = g (g^[i] v') :=
          hav_g₂ v' le_rfl fun i hi h ↦ by
            have hrt := congrArg (root g) h; rw [root_iterate_le hi.le, hy_root, hv'j] at hrt
            exact absurd (cycLen_inj hr₀ (cycLen_pos hr₀) hj'_lt hrt.symm) (by omega)
        have hv'_r : g₂^[tailLen g v'] v' = g^[j'] r₀ :=
          (iterate_eq_of_avoid hav_v' _ le_rfl).trans hv'j
        have hv'_L : g₂^[L] v' = r₀ := by
          rw [← hv'_len, Nat.add_comm, Function.iterate_add_apply, hv'_r,
            hstep hj'_gt hj'_lt _ le_rfl, show j' + (q - j') = q by omega, iterate_cycLen hr₀]
        have hcyc_notS : ∀ m < q, (s < m ∨ m < k) → g^[m] r₀ ∉ S := by
          rintro m hm _ (⟨t, hkt, hts, ht_eq⟩ | ⟨a, ha, ha_eq⟩)
          · have := cycLen_inj hr₀ hm (hts.trans_lt hs) ht_eq.symm; omega
          · exact lt_tailLen_iff.mp (hx ▸ ha) (ha_eq ▸ isPeriodic_iterate hr₀ m)
        refine contra_tail_gt hle₂ hS_inv (w := v') (d := L + k) (by omega) (fun i hi ↦ ?_) (by
          rw [Nat.add_comm, Function.iterate_add_apply, hv'_L, hc_s k (by omega)]
          exact Or.inl ⟨k, le_rfl, by omega, rfl⟩)
        rcases lt_or_ge i (tailLen g v') with hiv | hiv
        · rw [iterate_eq_of_avoid hav_v' i hiv.le]
          rintro (⟨t, _, _, ht_eq⟩ | ⟨a, ha, ha_eq⟩)
          · exact lt_tailLen_iff.mp hiv (ht_eq ▸ isPeriodic_iterate hr₀ t)
          · have hrt := congrArg (root g) ha_eq
            rw [root_iterate_le (by rw [hx]; omega), root_iterate_le hiv.le, hv'j] at hrt
            exact absurd (cycLen_inj hr₀ (cycLen_pos hr₀) hj'_lt hrt) (by omega)
        · rcases lt_or_ge i L with hiL | hiL
          · rw [show i = (i - tailLen g v') + tailLen g v' by omega, Function.iterate_add_apply,
              hv'_r, hstep hj'_gt hj'_lt _ (by omega)]
            exact hcyc_notS _ (by omega) (Or.inl (by omega))
          · rw [show i = (i - L) + L by omega, Function.iterate_add_apply, hv'_L,
              hc_s _ (by omega)]
            exact hcyc_notS _ (by omega) (Or.inr (by omega))
    · have hdisj : ∀ w ∈ cycSet g z, w ∉ cycSet g r₀ := notMem_cycSet_of_notMem hr₀ hz_per hzC
      refine contra_tail_gt hle₂ (S := cycSet g z) (fun w hw ↦ by
        rw [hg₂_ne (by rintro rfl; exact hdisj w hw hu_mem)
          (fun h ↦ hy_nper (h ▸ cycSet_subset_perSet hz_per hw))]
        exact map_mem_cycSet hw) (w := r₀) (d := L + s + 1) (by omega) (fun i hi hwS ↦ ?_)
        (by rw [show L + s + 1 = s + 1 + L by omega, hr₀_z]; exact mem_cycSet_self g z)
      rcases le_or_gt i s with his | his
      · rw [hc_s i his] at hwS; exact hdisj _ hwS ⟨i, rfl⟩
      · rw [show i = (i - (s + 1)) + (s + 1) by omega, Function.iterate_add_apply,
          Function.iterate_succ_apply', hc_s s le_rfl, hsu, hg₂_u,
          iterate_eq_of_avoid hav_x _ (by omega)] at hwS
        exact lt_tailLen_iff.mp (by rw [hx]; omega) (cycSet_subset_perSet hz_per hwS)
  · let g₁ := Function.update g y z
    have hg₁_self : g₁ y = z := Function.update_self y z g
    have hg₁_ne : ∀ {w}, w ≠ y → g₁ w = g w := fun h ↦ Function.update_of_ne h z g
    have hle₁ : score g₁ ≤ score g := by
      simpa [g₁, hg, fst_update] using hmax (Function.update f y e₂)
    have hav_x : ∀ i < L - 1, g₁ (g^[i] x) = g (g^[i] x) := fun i hi ↦ hg₁_ne (hx_ne_y i hi)
    have hgx_y : g₁^[L - 1] x = y := (iterate_eq_of_avoid hav_x (L - 1) le_rfl).trans hy.symm
    have hgx_z : g₁^[L] x = z := by
      rw [show L = (L - 1) + 1 by omega, Function.iterate_succ_apply', hgx_y, hg₁_self]
    by_cases hhit : ∃ a < tailLen g z, g^[a] z = y
    · let a₀ := Nat.find hhit; have ha₀ := Nat.find_spec hhit
      have hmin : ∀ b < a₀, g^[b] z ≠ y := fun b hb h ↦ Nat.find_min hhit hb ⟨hb.trans ha₀.1, h⟩
      have hy_per : isPeriodic g₁ y := ⟨a₀ + 1, Nat.succ_pos _, by
        rw [Function.iterate_succ_apply, hg₁_self,
          iterate_eq_of_avoid (fun b hb ↦ hg₁_ne (hmin b hb)) a₀ le_rfl, ha₀.2]⟩
      exact contra_update_backedge hle₁ hy_nper hy_root hx hx₁ hr₁ ha₀.1 hmin ha₀.2
        ((tailLen_le_iff.mpr (by rw [hgx_y]; exact hy_per)).trans_lt
          (Nat.sub_lt hL_pos Nat.one_pos))
    · push Not at hhit
      have hz_pos : 0 < tailLen g z := Nat.pos_of_ne_zero (tailLen_eq_zero_iff.not.mpr hz_per)
      have hav_z : ∀ a < tailLen g z, g₁ (g^[a] z) = g (g^[a] z) := fun a ha ↦ hg₁_ne (hhit a ha)
      refine contra_tail_gt hle₁ (S := cycSet g (root g z)) (fun w hw ↦ by
        rw [hg₁_ne fun h ↦ hy_nper (h ▸ cycSet_subset_perSet (isPeriodic_root g z) hw)]
        exact map_mem_cycSet hw) (w := x) (d := L + tailLen g z) (by omega)
        (fun i hi hwS ↦ ?_) (by
          rw [Nat.add_comm, Function.iterate_add_apply, hgx_z, iterate_eq_of_avoid hav_z _ le_rfl]
          exact mem_cycSet_self g (root g z))
      rcases lt_or_ge i (L - 1) with hiL1 | hiL1
      · rw [iterate_eq_of_avoid hav_x i hiL1.le] at hwS
        exact lt_tailLen_iff.mp (by rw [hx]; omega)
          (cycSet_subset_perSet (isPeriodic_root g z) hwS)
      · rcases eq_or_lt_of_le hiL1 with rfl | hiL
        · rw [hgx_y] at hwS; exact hy_nper (cycSet_subset_perSet (isPeriodic_root g z) hwS)
        · rw [show i = (i - L) + L by omega, Function.iterate_add_apply, hgx_z,
            iterate_eq_of_avoid hav_z _ (by omega)] at hwS
          exact lt_tailLen_iff.mp (by omega) (cycSet_subset_perSet (isPeriodic_root g z) hwS)

/-- **Trahtman's Core Lemma**: every finite strongly connected aperiodic quiver of constant
out-degree `k` with `1 < Nat.card V` admits a road colouring having a nontrivial stable pair of
distinct vertices. -/
theorem exists_roadColouring_stabilityRel {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) (hCard : 1 < Nat.card V) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver),
      ∃ I₁ I₂ : V, I₁ ≠ I₂ ∧ StabilityRel hφ I₁ I₂ := by
  classical
  have hk : 0 < k := pos_outDegree_of_isAperiodic hAp hDeg
  let _ := hAp.nonempty; have _ := nonempty_star_of_hasConstantOutDegree hk hDeg
  have _ : ∀ v : V, Finite (Star v) := fun v ↦ hDeg.finite_star hk v
  let _ := Fintype.ofFinite ((v : V) → Star v)
  obtain ⟨f, _, hf_max⟩ := Finset.exists_max_image (Finset.univ : Finset ((v : V) → Star v))
    (fun f' ↦ score (fun v ↦ (f' v).1)) Finset.univ_nonempty
  have hmax : ∀ f' : (v : V) → Star v, score (fun v ↦ (f' v).1) ≤ score (fun v ↦ (f v).1) :=
    fun f' ↦ hf_max f' (Finset.mem_univ f')
  let g : V → V := fun v ↦ (f v).1
  by_cases hL0 : maxTailLen g = 0
  · exact absurd hL0 (core_case_one hSC hAp hCard f hmax)
  · have hL_pos : 0 < maxTailLen g := Nat.pos_of_ne_zero hL0
    obtain ⟨x, hx⟩ := exists_tailLen_eq_maxTailLen g
    by_cases hmr1 : (maxRoots g).ncard = 1
    · exact core_case_two hk hSC hDeg f hL_pos hmr1
    · have hmr_pos : 0 < (maxRoots g).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr ⟨_, x, hx, rfl⟩
      obtain ⟨rₐ, hrₐ, rᵦ, hrᵦ, hab⟩ :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (by omega : 1 < (maxRoots g).ncard)
      obtain ⟨r₁, hr₁_mem, hr₁_ne⟩ : ∃ r₁ ∈ maxRoots g, r₁ ≠ root g x :=
        if h : rₐ = root g x then ⟨rᵦ, hrᵦ, fun h' ↦ hab (h.trans h'.symm)⟩ else ⟨rₐ, hrₐ, h⟩
      obtain ⟨x₁, hx₁, rfl⟩ := hr₁_mem
      obtain ⟨u, _, ⟨e₀⟩⟩ := exists_hom_ne_of_isStronglyConnected hSC hCard x
      have hr₀ : isPeriodic g (root g x) := isPeriodic_root g x
      obtain ⟨hq2, s, hs, hsu, hMA, v', j', hj'_gt, hj'_lt, hv'j, hv'_len⟩ :=
        core_case_three_u_flip f rfl hmax hL_pos hx hx₁ hr₁_ne e₀ hr₀
      by_cases hA : ∀ e₁ : Star (g^[cycLen g (root g x) hr₀ - 1] (root g x)), e₁.1 = root g x
      · by_cases hB : ∀ e₂ : Star (g^[maxTailLen g - 1] x), e₂.1 = root g x
        · exact core_case_three_B1 hk hDeg f hL_pos hx hr₀ rfl rfl hA hB
        · push Not at hB; obtain ⟨e₂, he₂⟩ := hB
          exact absurd he₂ (core_case_three_B2 f rfl hmax hL_pos hx hx₁ hr₁_ne e₀ hr₀ hs
            hsu hMA hj'_gt hj'_lt hv'j hv'_len rfl e₂)
      · push Not at hA; obtain ⟨e₁, he₁⟩ := hA
        exact absurd he₁ (core_case_three_A f rfl hmax hx hx₁ hr₁_ne hr₀ hq2 rfl e₁)

end TrahtmanCoreLemma

section RoadColouringTheorem

open Prefunctor

private lemma stabilityRel_of_prefunctor_eq {V : Type u} [Quiver.{v} V] {W : Type u₁}
    [Quiver.{v₁} W] {φ₁ φ₂ : V ⥤q W} (h : φ₁ = φ₂) (h₁ : φ₁.IsRightResolver)
    (h₂ : φ₂.IsRightResolver) {I₁ I₂ : V} (hr : StabilityRel h₁ I₁ I₂) :
    StabilityRel h₂ I₁ I₂ := by subst h; exact hr

private lemma stabilityQuotientMap_obj_eq_of_stabilityRel {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver) {I₁ I₂ : V}
    (hrel : StabilityRel hφ I₁ I₂) :
    (stabilityQuotientMap hφ).obj I₁ = (stabilityQuotientMap hφ).obj I₂ := by
  let hπ := stabilityQuotientMap_isRightResolver hφ
  let hΔ := stabilityQuotientFactor_isRightResolver hφ
  have hcomp := stabilityQuotientFactor_comp hφ
  refine (stabilityQuotient_eq_stabilityRel_trivial hφ hΔ hcomp _ _).mp ?_
  obtain ⟨hobj, hpath⟩ := (stabilityRel_iff (hπ.comp hΔ) I₁ I₂).mp
    (stabilityRel_of_prefunctor_eq hcomp.symm hφ (hπ.comp hΔ) hrel)
  have hobj' : (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₁) =
      (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₂) := hobj
  refine (stabilityRel_iff hΔ _ _).mpr ⟨hobj', fun {y} u ↦ ?_⟩
  obtain ⟨z, v, hv⟩ := hpath u; refine ⟨z, v, ?_⟩
  have h1 := map_obj_liftEnd_comp hπ hΔ I₁ (u.comp v)
  have h2 := map_obj_liftEnd_comp hπ hΔ I₂ ((u.cast hobj' rfl).comp v)
  rw [← h1, ← h2]; exact congrArg (stabilityQuotientMap hφ).obj hv

private lemma exists_synchronizing_roadColouring_subsingleton {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {k : ℕ}
    (hAp : IsAperiodic V) (hDeg : HasConstantOutDegree V k) (hCard : Nat.card V ≤ 1) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver), IsSynchronizing hφ := by
  classical
  have hk : 0 < k := pos_outDegree_of_isAperiodic hAp hDeg
  let _ := hAp.nonempty; have _ := Finite.card_le_one_iff_subsingleton.mp hCard
  let hφ := roadColouringOfStar_isRightResolver (extendOutMapEquiv hk hDeg fun v ↦
    Classical.choice (nonempty_star_of_hasConstantOutDegree hk hDeg v))
  exact ⟨_, hφ, (isSynchronizing_iff hφ).mpr fun I₁ I₂ _ ↦
    Subsingleton.elim I₁ I₂ ▸ StabilityRel.refl hφ I₁⟩

private lemma stabilityQuotient_step {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) (hCard : 1 < Nat.card V)
    (ih : ∀ (Q : Type u) [Quiver.{0} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)],
      Nat.card Q < Nat.card V → IsStronglyConnected Q → IsAperiodic Q →
      HasConstantOutDegree Q k →
      ∃ (ψ : Q ⥤q SingleObj (Fin k)) (hψ : ψ.IsRightResolver), IsSynchronizing hψ) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver), IsSynchronizing hφ := by
  have hk : 0 < k := pos_outDegree_of_isAperiodic hAp hDeg
  obtain ⟨φ₀, hφ₀, I₁, I₂, hI_ne, hrel⟩ := exists_roadColouring_stabilityRel hSC hAp hDeg hCard
  let Q := StabilityQuotient hφ₀; let π := stabilityQuotientMap hφ₀
  have hπ := stabilityQuotientMap_isRightResolver hφ₀
  have _ : Finite Q := Finite.of_surjective π.obj hπ.obj_surjective
  have hDegQ : HasConstantOutDegree Q k := (hπ.hasConstantOutDegree_iff k).mp hDeg
  have _ : ∀ a b : Q, Finite (a ⟶ b) := finite_hom_of_hasConstantOutDegree hk hDegQ
  have hcardQ : Nat.card Q < Nat.card V := by
    change Nat.card (StabilityQuotient hφ₀) < Nat.card V
    let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite (StabilityQuotient hφ₀)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hle := Fintype.card_le_of_surjective π.obj hπ.obj_surjective; by_contra hge
    exact hI_ne (((Fintype.bijective_iff_surjective_and_card π.obj).mpr
      ⟨hπ.obj_surjective, by omega⟩).1 (stabilityQuotientMap_obj_eq_of_stabilityRel hφ₀ hrel))
  obtain ⟨ψ, hψ, hsyncψ⟩ := ih Q hcardQ (hπ.isStronglyConnected hSC)
    (hAp.of_cycleLengths_subset fun n hn ↦ by
      obtain ⟨hn_pos, i, c, rfl⟩ := (mem_cycleLengths_iff V n).mp hn
      exact (mem_cycleLengths_iff Q _).mpr ⟨hn_pos, π.obj i, π.mapPath c, by simp⟩) hDegQ
  exact ⟨π ⋙q ψ, hπ.comp hψ,
    (isSynchronizing_comp_iff hπ hψ).mpr ⟨stabilityQuotientMap_isSynchronizing hφ₀, hsyncψ⟩⟩

private lemma exists_synchronizing_roadColouring_quiverZero (n : ℕ) :
    ∀ (V : Type u) [Quiver.{0} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {k : ℕ},
      Nat.card V = n → IsStronglyConnected V → IsAperiodic V → HasConstantOutDegree V k →
      ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver), IsSynchronizing hφ := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ k hm hSC hAp hDeg; subst hm
    by_cases hCard : Nat.card V ≤ 1
    · exact exists_synchronizing_roadColouring_subsingleton hAp hDeg hCard
    · exact stabilityQuotient_step hSC hAp hDeg (by omega)
        fun Q _ _ _ hcardQ ↦ ih (Nat.card Q) hcardQ Q rfl

/-- **Trahtman's Road Colouring Theorem**: every finite strongly connected aperiodic quiver of
constant out-degree `k` admits a synchronizing road colouring into `SingleObj (Fin k)`. -/
theorem exists_synchronizing_roadColouring {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver), IsSynchronizing hφ := by
  by_cases hCard : Nat.card V ≤ 1
  · exact exists_synchronizing_roadColouring_subsingleton hAp hDeg hCard
  · exact stabilityQuotient_step hSC hAp hDeg (by omega)
      fun Q _ _ _ _ ↦ exists_synchronizing_roadColouring_quiverZero (Nat.card Q) Q rfl

/-- Equivalent factor formulation of Trahtman's Road Colouring Theorem: `SingleObj (Fin k)` is
a synchronizing factor of every finite strongly connected aperiodic quiver of constant out-degree
`k`. -/
theorem isSynchronizingFactor_singleObj_of_isAperiodic {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hSC : IsStronglyConnected V) (hAp : IsAperiodic V)
    (hDeg : HasConstantOutDegree V k) : IsSynchronizingFactor (SingleObj (Fin k)) V :=
  (isSynchronizingFactor_iff _ _).mpr (exists_synchronizing_roadColouring hSC hAp hDeg)

/-- Illustration of `isSynchronizingFactor_singleObj_of_isAperiodic` on `TwoResetVertex`. -/
theorem isSynchronizingFactor_singleObj_twoResetVertex :
    IsSynchronizingFactor (SingleObj (Fin 2)) TwoResetVertex :=
  let _ := finite_hom_of_hasConstantOutDegree (by omega) hasConstantOutDegree_twoResetVertex
  isSynchronizingFactor_singleObj_of_isAperiodic isStronglyConnected_twoResetVertex
    isAperiodic_twoResetVertex hasConstantOutDegree_twoResetVertex

end RoadColouringTheorem

end Quiver
