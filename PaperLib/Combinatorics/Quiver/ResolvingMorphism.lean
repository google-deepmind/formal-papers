module

public import PaperLib.Combinatorics.Quiver.MultigraphJoin
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Combinatorics.Quiver.SingleObj
public import Mathlib.Combinatorics.Quiver.Subquiver
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Quiver.Prefunctor

import Mathlib.Data.Nat.GCD.Basic

/-!
# Right-Resolving Morphisms, Path Lifting, Synchronizing Resolvers, and Stability Quotients

This module develops right-resolving, left-resolving, and bi-resolving quiver morphisms, period
and aperiodicity invariants, unique path lifting with pullback/image-set dynamics, and
MacDonald's stability-quotient and composition theorems for synchronizing resolvers over arbitrary
universe-polymorphic quivers:

1. **Quiver isomorphism API and cycle/degree invariants** (`Quiver.Equiv.trans_toPrefunctor`,
   `Prefunctor.IsIso`, `Quiver.followerSet`, `Quiver.cycleLengths`, `Quiver.period`,
   `Quiver.IsAperiodic`, `Quiver.HasConstantOutDegree`, `Quiver.IsConstantOutDegree`, and
   `Quiver.SingleObj (Fin k)` lemmas).
2. **Resolvers and factor preorders** (`Prefunctor.IsRightResolver`, `Prefunctor.IsLeftResolver`,
   `Prefunctor.IsBiResolver`, `Quiver.IsRightResolvingFactor`): composition closure, arrow
   surjectivity, strong connectivity preservation, finite-quiver antisymmetry, and equivalence
   between bi-resolvers and surjective `Prefunctor.IsCovering` morphisms.
3. **Path lifting and set dynamics** (`Prefunctor.pathStarEquiv`, `Prefunctor.liftPath`,
   `Prefunctor.liftEnd`, `Prefunctor.preimageFiber`, `Prefunctor.preimageSet`,
   `Prefunctor.imageSet`).
4. **Stability relation, synchronizing resolvers, and MacDonald's theorems**
   (`Prefunctor.StabilityRel`, `Prefunctor.stabilitySetoid`, `Prefunctor.IsSynchronizing`,
   `Quiver.IsSynchronizingFactor`, `Quiver.StabilityQuotient`, `Prefunctor.stabilityQuotientMap`,
   `Prefunctor.stabilityQuotientFactor`, `Prefunctor.stabilityQuotient_eq_stabilityRel_trivial`,
   `Prefunctor.isSynchronizing_comp_iff`).
5. **Concrete finite examples** (`Quiver.TwoResetVertex`, `Quiver.twoResetPrefunctor`,
   `Quiver.TwoCycleVertex`, `Quiver.twoCyclePrefunctor`).

## References

* Theo Morrison, *A note on conjectures generalizing the road colouring theorem*,
  arXiv:2209.06304 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace Quiver

namespace Equiv

variable {U : Type u₁} [Quiver.{v₁} U] {V : Type u₂} [Quiver.{v₂} V]
  {W : Type u₃} [Quiver.{v₃} W]

/-- The underlying prefunctor of a composite quiver isomorphism equals the composite of the
underlying prefunctors. -/
@[simp] theorem trans_toPrefunctor (e₁ : Quiver.Equiv U V) (e₂ : Quiver.Equiv V W) :
    (e₁.trans e₂).toPrefunctor = e₁.toPrefunctor ⋙q e₂.toPrefunctor := rfl

/-- The underlying prefunctor of a quiver isomorphism is bijective on vertices and arrows. -/
theorem toPrefunctor_bijective (e : Quiver.Equiv V W) :
    Function.Bijective e.toPrefunctor.obj ∧
      ∀ a b : V, Function.Bijective (fun f : a ⟶ b ↦ e.toPrefunctor.map f) :=
  ⟨e.objEquiv.bijective, fun _ _ ↦ e.homEquiv.bijective⟩

end Equiv

section Invariants

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

/-- The *follower set* of `I : V`: all vertices `J : V` reachable by a single arrow `I ⟶ J`. -/
def followerSet (I : V) : Set V := {J | Nonempty (I ⟶ J)}
lemma followerSet_def (I : V) : followerSet I = {J | Nonempty (I ⟶ J)} := by rfl
@[simp, grind =] theorem mem_followerSet_iff (I J : V) :
    J ∈ followerSet I ↔ Nonempty (I ⟶ J) := Iff.rfl

/-- The set of lengths of positive-length closed directed paths (cycles) in `V`. -/
def cycleLengths (V : Type u) [Quiver.{v} V] : Set ℕ :=
  {n | 0 < n ∧ ∃ i : V, ∃ c : Path i i, c.length = n}
lemma cycleLengths_def (V : Type u) [Quiver.{v} V] :
    cycleLengths V = {n | 0 < n ∧ ∃ i : V, ∃ c : Path i i, c.length = n} := by rfl
@[simp, grind =] theorem mem_cycleLengths_iff (V : Type u) [Quiver.{v} V] (n : ℕ) :
    n ∈ cycleLengths V ↔ 0 < n ∧ ∃ i : V, ∃ c : Path i i, c.length = n := Iff.rfl

/-- The *period* of `V`: the gcd of all positive closed-path lengths in `V`, or `0` if none. -/
noncomputable def period (V : Type u) [Quiver.{v} V] : ℕ :=
  sSup {d : ℕ | ∀ n ∈ cycleLengths V, d ∣ n}
lemma period_def (V : Type u) [Quiver.{v} V] :
    period V = sSup {d : ℕ | ∀ n ∈ cycleLengths V, d ∣ n} := by rfl

/-- `d ∣ period V` iff `d` divides every positive cycle length of `V`. -/
theorem dvd_period_iff {V : Type u} [Quiver.{v} V] {d : ℕ} :
    d ∣ period V ↔ ∀ n ∈ cycleLengths V, d ∣ n := by
  rw [period_def]
  let D : Set ℕ := {k : ℕ | ∀ n ∈ cycleLengths V, k ∣ n}
  change d ∣ sSup D ↔ d ∈ D
  rcases (cycleLengths V).eq_empty_or_nonempty with hempty | ⟨m, hm⟩
  · have hD : D = Set.univ := Set.eq_univ_of_forall fun _ _ hn ↦ (hempty ▸ hn).elim
    have hnot : ¬ BddAbove D := fun ⟨B, hB⟩ ↦
      Nat.not_succ_le_self B (hB (hD.symm ▸ Set.mem_univ (B + 1)))
    rw [Nat.sSup_of_not_bddAbove hnot, hD]; simp
  · have hbdd : BddAbove D := ⟨m, fun _ hk ↦ Nat.le_of_dvd hm.1 (hk m hm)⟩
    have hmem : sSup D ∈ D := Nat.sSup_mem ⟨1, fun _ _ ↦ one_dvd _⟩ hbdd
    have hsup_pos : 0 < sSup D := Nat.pos_of_dvd_of_pos (hmem m hm) hm.1
    refine ⟨fun hd n hn ↦ dvd_trans hd (hmem n hn), fun hd ↦ ?_⟩
    have hd0 : d ≠ 0 := fun h0 ↦ hm.1.ne' (zero_dvd_iff.mp (h0 ▸ hd m hm))
    have hlcm_mem : Nat.lcm d (sSup D) ∈ D := fun n hn ↦ Nat.lcm_dvd (hd n hn) (hmem n hn)
    have hlcm_pos : 0 < Nat.lcm d (sSup D) := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 hsup_pos.ne')
    have hlcm_eq : Nat.lcm d (sSup D) = sSup D :=
      le_antisymm (le_csSup hbdd hlcm_mem) (Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right d _))
    exact hlcm_eq ▸ Nat.dvd_lcm_left d (sSup D)

theorem period_dvd {V : Type u} [Quiver.{v} V] {n : ℕ} (hn : n ∈ cycleLengths V) :
    period V ∣ n := dvd_period_iff.mp dvd_rfl n hn

theorem period_pos_iff (V : Type u) [Quiver.{v} V] :
    0 < period V ↔ (cycleLengths V).Nonempty := by
  refine ⟨fun hp ↦ ?_, fun ⟨m, hm⟩ ↦ Nat.pos_of_dvd_of_pos (period_dvd hm) hm.1⟩
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  exact hp.ne' (zero_dvd_iff.mp (dvd_period_iff.mpr fun _ hn ↦ (h ▸ hn).elim))

theorem period_eq_zero_iff (V : Type u) [Quiver.{v} V] : period V = 0 ↔ cycleLengths V = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← period_pos_iff, Nat.pos_iff_ne_zero, not_not]

theorem period_dvd_of_cycleLengths_subset {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] (h : cycleLengths V ⊆ cycleLengths W) :
    period W ∣ period V := dvd_period_iff.mpr fun _ hn ↦ period_dvd (h hn)

/-- A quiver `V` is *aperiodic* if its period equals `1`. -/
def IsAperiodic (V : Type u) [Quiver.{v} V] : Prop := period V = 1
lemma isAperiodic_def (V : Type u) [Quiver.{v} V] : IsAperiodic V = (period V = 1) := by rfl
@[simp, grind =] theorem isAperiodic_iff (V : Type u) [Quiver.{v} V] :
    IsAperiodic V ↔ period V = 1 := Iff.rfl

theorem IsAperiodic.cycleLengths_nonempty {V : Type u} [Quiver.{v} V] (h : IsAperiodic V) :
    (cycleLengths V).Nonempty :=
  (period_pos_iff V).mp (by rw [(isAperiodic_iff V).mp h]; exact Nat.one_pos)
theorem IsAperiodic.nonempty {V : Type u} [Quiver.{v} V] (h : IsAperiodic V) : Nonempty V := by
  obtain ⟨_, _, i, _, _⟩ := h.cycleLengths_nonempty; exact ⟨i⟩
theorem isAperiodic_of_one_mem_cycleLengths {V : Type u} [Quiver.{v} V]
    (h : 1 ∈ cycleLengths V) : IsAperiodic V := Nat.eq_one_of_dvd_one (period_dvd h)
theorem IsAperiodic.of_cycleLengths_subset {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] (h : cycleLengths V ⊆ cycleLengths W) (hV : IsAperiodic V) :
    IsAperiodic W :=
  Nat.eq_one_of_dvd_one ((isAperiodic_iff V).mp hV ▸ period_dvd_of_cycleLengths_subset h)

/-- `V` has *constant out-degree `k`* if `Nat.card (Star i) = k` for every `i : V`. -/
def HasConstantOutDegree (V : Type u) [Quiver.{v} V] (k : ℕ) : Prop :=
  ∀ i : V, Nat.card (Star i) = k
lemma hasConstantOutDegree_def (V : Type u) [Quiver.{v} V] (k : ℕ) :
    HasConstantOutDegree V k = ∀ i : V, Nat.card (Star i) = k := by rfl
@[simp, grind =] theorem hasConstantOutDegree_iff (V : Type u) [Quiver.{v} V] (k : ℕ) :
    HasConstantOutDegree V k ↔ ∀ i : V, Nat.card (Star i) = k := Iff.rfl
theorem HasConstantOutDegree.finite_star {V : Type u} [Quiver.{v} V] {k : ℕ}
    (hk : 0 < k) (hdeg : HasConstantOutDegree V k) (i : V) : Finite (Star i) :=
  Nat.finite_of_card_ne_zero (by rw [(hasConstantOutDegree_iff V k).mp hdeg i]; exact hk.ne')

/-- `V` has *constant out-degree* if there exists `k : ℕ` with `HasConstantOutDegree V k`. -/
def IsConstantOutDegree (V : Type u) [Quiver.{v} V] : Prop := ∃ k : ℕ, HasConstantOutDegree V k
lemma isConstantOutDegree_def (V : Type u) [Quiver.{v} V] :
    IsConstantOutDegree V = ∃ k : ℕ, HasConstantOutDegree V k := by rfl
@[simp, grind =] theorem isConstantOutDegree_iff (V : Type u) [Quiver.{v} V] :
    IsConstantOutDegree V ↔ ∃ k : ℕ, HasConstantOutDegree V k := Iff.rfl
theorem HasConstantOutDegree.isConstantOutDegree {V : Type u} [Quiver.{v} V] {k : ℕ}
    (h : HasConstantOutDegree V k) : IsConstantOutDegree V := ⟨k, h⟩

end Invariants

namespace Equiv

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

private lemma map_cycleLengths_subset (e : Quiver.Equiv V W) : cycleLengths V ⊆ cycleLengths W := by
  rintro n ⟨hn, i, c, rfl⟩
  exact ⟨hn, e.objEquiv i, e.toPrefunctor.mapPath c, Prefunctor.length_mapPath _ _⟩

theorem cycleLengths_eq (e : Quiver.Equiv V W) : cycleLengths V = cycleLengths W :=
  Set.Subset.antisymm (map_cycleLengths_subset e) (map_cycleLengths_subset e.symm)
theorem period_eq (e : Quiver.Equiv V W) : period V = period W := by
  rw [period_def, period_def, e.cycleLengths_eq]
theorem isAperiodic_iff (e : Quiver.Equiv V W) : IsAperiodic V ↔ IsAperiodic W := by
  rw [Quiver.isAperiodic_def, Quiver.isAperiodic_def, e.period_eq]

theorem isStronglyConnected_iff (e : Quiver.Equiv V W) :
    IsStronglyConnected V ↔ IsStronglyConnected W := by
  refine ⟨fun h x y ↦ ?_, fun h i j ↦ ?_⟩
  · obtain ⟨p⟩ := h (e.objEquiv.symm x) (e.objEquiv.symm y)
    exact ⟨(e.toPrefunctor.mapPath p).cast (e.objEquiv.apply_symm_apply x)
      (e.objEquiv.apply_symm_apply y)⟩
  · obtain ⟨p⟩ := h (e.objEquiv i) (e.objEquiv j)
    exact ⟨(e.symm.toPrefunctor.mapPath p).cast (e.objEquiv.symm_apply_apply i)
      (e.objEquiv.symm_apply_apply j)⟩

theorem hasConstantOutDegree_iff (e : Quiver.Equiv V W) (k : ℕ) :
    HasConstantOutDegree V k ↔ HasConstantOutDegree W k := by
  refine ⟨fun h x ↦ ?_, fun h i ↦ ?_⟩
  · rw [Nat.card_congr (e.symm.starEquiv x)]; exact h (e.symm.objEquiv x)
  · rw [Nat.card_congr (e.starEquiv i)]; exact h (e.objEquiv i)

theorem isConstantOutDegree_iff (e : Quiver.Equiv V W) :
    IsConstantOutDegree V ↔ IsConstantOutDegree W :=
  exists_congr fun k ↦ e.hasConstantOutDegree_iff k

end Equiv

section SingleObj

/-- Outgoing arrows at any vertex of `SingleObj α` are canonically equivalent to `α`. -/
def SingleObj.starEquiv (α : Type*) (x : SingleObj α) : Star x ≃ α where
  toFun s := s.2
  invFun a := ⟨SingleObj.star α, a⟩
  left_inv s := by rcases s with ⟨y, f⟩; obtain rfl : y = SingleObj.star α := SingleObj.ext; rfl
  right_inv _ := rfl

@[simp, grind =] theorem SingleObj.starEquiv_apply (α : Type*) (x : SingleObj α)
    (s : Star x) : SingleObj.starEquiv α x s = s.2 := by rfl
@[simp, grind =] theorem SingleObj.starEquiv_symm_apply (α : Type*) (x : SingleObj α) (a : α) :
    (SingleObj.starEquiv α x).symm a = ⟨SingleObj.star α, a⟩ := by rfl

theorem hasConstantOutDegree_singleObj_fin (k : ℕ) :
    HasConstantOutDegree (SingleObj (Fin k)) k := fun x ↦ by
  rw [Nat.card_congr (SingleObj.starEquiv (Fin k) x), Nat.card_fin]
theorem isConstantOutDegree_singleObj_fin (k : ℕ) : IsConstantOutDegree (SingleObj (Fin k)) :=
  (hasConstantOutDegree_singleObj_fin k).isConstantOutDegree
theorem isStronglyConnected_singleObj (α : Type*) : IsStronglyConnected (SingleObj α) :=
  fun x y ↦ by obtain rfl : x = y := SingleObj.ext; exact ⟨Path.nil⟩
theorem isStronglyConnected_singleObj_fin {k : ℕ} (_ : 0 < k) :
    IsStronglyConnected (SingleObj (Fin k)) := isStronglyConnected_singleObj (Fin k)
theorem isSStronglyConnected_singleObj_fin {k : ℕ} (hk : 0 < k) :
    IsSStronglyConnected (SingleObj (Fin k)) :=
  (isStronglyConnected_singleObj (Fin k)).isSStronglyConnected_of_hom
    (SingleObj.toHom (⟨0, hk⟩ : Fin k))
theorem isAperiodic_singleObj_fin {k : ℕ} (hk : 0 < k) : IsAperiodic (SingleObj (Fin k)) :=
  isAperiodic_of_one_mem_cycleLengths
    ⟨Nat.one_pos, SingleObj.star (Fin k), (SingleObj.toHom (⟨0, hk⟩ : Fin k)).toPath, rfl⟩

end SingleObj

end Quiver

namespace Prefunctor

open Quiver

section IsIso

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

/-- A prefunctor `φ : V ⥤q W` is a quiver isomorphism if `φ.obj` and arrow maps are bijective. -/
def IsIso (φ : V ⥤q W) : Prop :=
  Function.Bijective φ.obj ∧ ∀ a b : V, Function.Bijective (fun f : a ⟶ b ↦ φ.map f)
lemma isIso_def (φ : V ⥤q W) : IsIso φ =
    (Function.Bijective φ.obj ∧ ∀ a b : V, Function.Bijective (fun f : a ⟶ b ↦ φ.map f)) := by rfl
@[simp, grind =] theorem isIso_iff (φ : V ⥤q W) : IsIso φ ↔
    Function.Bijective φ.obj ∧ ∀ a b : V, Function.Bijective (fun f : a ⟶ b ↦ φ.map f) := Iff.rfl

theorem IsIso.id (V : Type u) [Quiver.{v} V] : (𝟭q V).IsIso :=
  ⟨Function.bijective_id, fun _ _ ↦ Function.bijective_id⟩
theorem IsIso.comp {φ : U ⥤q V} {ψ : V ⥤q W} (hφ : φ.IsIso) (hψ : ψ.IsIso) : (φ ⋙q ψ).IsIso :=
  ⟨hψ.1.comp hφ.1, fun a b ↦ (hψ.2 (φ.obj a) (φ.obj b)).comp (hφ.2 a b)⟩

/-- Construct a `Quiver.Equiv V W` from `φ.IsIso`. -/
noncomputable def IsIso.equiv {φ : V ⥤q W} (hφ : φ.IsIso) : Quiver.Equiv V W where
  objEquiv := _root_.Equiv.ofBijective φ.obj hφ.1
  homEquiv {a b} := _root_.Equiv.ofBijective (fun f : a ⟶ b ↦ φ.map f) (hφ.2 a b)

@[simp] theorem IsIso.equiv_toPrefunctor {φ : V ⥤q W} (hφ : φ.IsIso) :
    hφ.equiv.toPrefunctor = φ := by rfl
theorem isIso_iff_exists_equiv (φ : V ⥤q W) :
    φ.IsIso ↔ ∃ e : Quiver.Equiv V W, e.toPrefunctor = φ :=
  ⟨fun h ↦ ⟨h.equiv, IsIso.equiv_toPrefunctor h⟩,
    fun ⟨e, he⟩ ↦ he ▸ (isIso_iff e.toPrefunctor).mpr e.toPrefunctor_bijective⟩

end IsIso

section CycleTransfer

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

theorem cycleLengths_subset (φ : V ⥤q W) : cycleLengths V ⊆ cycleLengths W := by
  rintro n ⟨hn, i, c, rfl⟩; exact ⟨hn, φ.obj i, φ.mapPath c, φ.length_mapPath c⟩
theorem period_dvd (φ : V ⥤q W) : period W ∣ period V :=
  period_dvd_of_cycleLengths_subset (cycleLengths_subset φ)
theorem isAperiodic_codomain (φ : V ⥤q W) (hV : IsAperiodic V) : IsAperiodic W :=
  hV.of_cycleLengths_subset (cycleLengths_subset φ)
theorem period_eq_of_lift_cycles (φ : V ⥤q W) (h : ∀ n ∈ cycleLengths W, n ∈ cycleLengths V) :
    period V = period W := Nat.dvd_antisymm (period_dvd_of_cycleLengths_subset h) (period_dvd φ)

end CycleTransfer

section Resolvers

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

/-- A prefunctor `φ : V ⥤q W` is *right-resolving* if `φ.obj` is surjective and `φ.star u` is
bijective at every `u : V`. -/
def IsRightResolver (φ : V ⥤q W) : Prop :=
  Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.star u)
lemma isRightResolver_def (φ : V ⥤q W) : IsRightResolver φ =
    (Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.star u)) := by rfl
@[simp, grind =] theorem isRightResolver_iff (φ : V ⥤q W) : IsRightResolver φ ↔
    Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.star u) := Iff.rfl

theorem IsRightResolver.obj_surjective {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    Function.Surjective φ.obj := hφ.1
theorem IsRightResolver.star_bijective {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) :
    Function.Bijective (φ.star u) := hφ.2 u
theorem IsRightResolver.map_injective {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u v : V} :
    Function.Injective (fun f : u ⟶ v ↦ φ.map f) := fun f g hfg ↦ by
  have hmk := (hφ.star_bijective u).1 (show φ.star u ⟨v, f⟩ = φ.star u ⟨v, g⟩ by simp [hfg])
  injection hmk with _ heq
theorem IsRightResolver.id (V : Type u) [Quiver.{v} V] : (𝟭q V).IsRightResolver :=
  ⟨Function.surjective_id, fun _ ↦ Function.bijective_id⟩
theorem IsRightResolver.comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) : (φ ⋙q ψ).IsRightResolver :=
  ⟨hψ.1.comp hφ.1, fun u ↦ (hψ.2 (φ.obj u)).comp (hφ.2 u)⟩

theorem IsRightResolver.of_comp_left {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hφψ : (φ ⋙q ψ).IsRightResolver) : ψ.IsRightResolver := by
  refine ⟨fun w ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hφψ.1 w; exact ⟨φ.obj u, hu⟩
  · obtain ⟨u, rfl⟩ := hφ.1 v; exact (Function.Bijective.of_comp_iff _ (hφ.2 u)).mp (hφψ.2 u)

theorem IsRightResolver.map_surjective {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    Function.Surjective φ.mapTotal := by
  rintro ⟨x, y, g⟩; obtain ⟨u, rfl⟩ := hφ.1 x
  obtain ⟨⟨v, f⟩, hstar⟩ := (hφ.2 u).2 ⟨y, g⟩
  simp only [star_apply, Sigma.mk.inj_iff] at hstar
  obtain ⟨rfl, hfg⟩ := hstar; refine ⟨⟨u, v, f⟩, ?_⟩
  simp only [mapTotal_mk]; cases eq_of_heq hfg; rfl

theorem isStronglyConnected_of_surjective {φ : V ⥤q W} (hsurj : Function.Surjective φ.obj)
    (hV : IsStronglyConnected V) : IsStronglyConnected W := fun x y ↦ by
  obtain ⟨u, rfl⟩ := hsurj x; obtain ⟨v, rfl⟩ := hsurj y; obtain ⟨p⟩ := hV u v; exact ⟨φ.mapPath p⟩

theorem IsRightResolver.isStronglyConnected {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hV : IsStronglyConnected V) : IsStronglyConnected W :=
  isStronglyConnected_of_surjective hφ.1 hV

theorem IsRightResolver.isIso_of_obj_bijective {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hobj : Function.Bijective φ.obj) : φ.IsIso := by
  refine ⟨hobj, fun a b ↦ ⟨hφ.map_injective, fun g ↦ ?_⟩⟩
  obtain ⟨⟨b', f⟩, hstar⟩ := (hφ.2 a).2 ⟨φ.obj b, g⟩
  simp only [star_apply, Sigma.mk.inj_iff] at hstar
  obtain rfl : b' = b := hobj.1 hstar.1; exact ⟨f, eq_of_heq hstar.2⟩

theorem IsRightResolver.card_le [Finite V] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    Nat.card W ≤ Nat.card V := Nat.card_le_card_of_surjective φ.obj hφ.1

theorem IsRightResolver.isIso_of_isRightResolver {φ : V ⥤q W} {ψ : W ⥤q V}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) [Finite V] [Finite W] : φ.IsIso :=
  hφ.isIso_of_obj_bijective <| hφ.1.bijective_of_nat_card_le hψ.card_le

theorem IsRightResolver.hasConstantOutDegree_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) (k : ℕ) :
    HasConstantOutDegree V k ↔ HasConstantOutDegree W k := by
  refine ⟨fun h x ↦ ?_, fun h u ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hφ.1 x
    rw [← Nat.card_congr (_root_.Equiv.ofBijective (φ.star u) (hφ.2 u))]; exact h u
  · rw [Nat.card_congr (_root_.Equiv.ofBijective (φ.star u) (hφ.2 u))]; exact h (φ.obj u)

/-- A prefunctor `φ : V ⥤q W` is *left-resolving* if `φ.obj` is surjective and `φ.costar u` is
bijective at every `u : V`. -/
def IsLeftResolver (φ : V ⥤q W) : Prop :=
  Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.costar u)
lemma isLeftResolver_def (φ : V ⥤q W) : IsLeftResolver φ =
    (Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.costar u)) := by rfl
@[simp, grind =] theorem isLeftResolver_iff (φ : V ⥤q W) : IsLeftResolver φ ↔
    Function.Surjective φ.obj ∧ ∀ u : V, Function.Bijective (φ.costar u) := Iff.rfl

theorem IsLeftResolver.obj_surjective {φ : V ⥤q W} (hφ : φ.IsLeftResolver) :
    Function.Surjective φ.obj := hφ.1
theorem IsLeftResolver.costar_bijective {φ : V ⥤q W} (hφ : φ.IsLeftResolver) (u : V) :
    Function.Bijective (φ.costar u) := hφ.2 u
theorem IsLeftResolver.map_injective {φ : V ⥤q W} (hφ : φ.IsLeftResolver) {u v : V} :
    Function.Injective (fun f : u ⟶ v ↦ φ.map f) := fun f g hfg ↦ by
  have hmk := (hφ.costar_bijective v).1 (show φ.costar v ⟨u, f⟩ = φ.costar v ⟨u, g⟩ by simp [hfg])
  injection hmk with _ heq
theorem IsLeftResolver.id (V : Type u) [Quiver.{v} V] : (𝟭q V).IsLeftResolver :=
  ⟨Function.surjective_id, fun _ ↦ Function.bijective_id⟩
theorem IsLeftResolver.comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsLeftResolver) (hψ : ψ.IsLeftResolver) : (φ ⋙q ψ).IsLeftResolver :=
  ⟨hψ.1.comp hφ.1, fun u ↦ (hψ.2 (φ.obj u)).comp (hφ.2 u)⟩

/-- A prefunctor `φ : V ⥤q W` is *bi-resolving* if it is both right- and left-resolving. -/
def IsBiResolver (φ : V ⥤q W) : Prop := φ.IsRightResolver ∧ φ.IsLeftResolver
lemma isBiResolver_def (φ : V ⥤q W) :
    IsBiResolver φ = (φ.IsRightResolver ∧ φ.IsLeftResolver) := by rfl
@[simp, grind =] theorem isBiResolver_iff (φ : V ⥤q W) :
    IsBiResolver φ ↔ φ.IsRightResolver ∧ φ.IsLeftResolver := Iff.rfl

theorem IsBiResolver.isRightResolver {φ : V ⥤q W} (hφ : φ.IsBiResolver) : φ.IsRightResolver := hφ.1
theorem IsBiResolver.isLeftResolver {φ : V ⥤q W} (hφ : φ.IsBiResolver) : φ.IsLeftResolver := hφ.2
theorem IsBiResolver.id (V : Type u) [Quiver.{v} V] : (𝟭q V).IsBiResolver :=
  ⟨IsRightResolver.id V, IsLeftResolver.id V⟩
theorem IsBiResolver.comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsBiResolver) (hψ : ψ.IsBiResolver) : (φ ⋙q ψ).IsBiResolver :=
  ⟨hφ.1.comp hψ.1, hφ.2.comp hψ.2⟩

theorem isBiResolver_iff_surjective_isCovering (φ : V ⥤q W) :
    φ.IsBiResolver ↔ Function.Surjective φ.obj ∧ φ.IsCovering :=
  ⟨fun ⟨⟨hs, hst⟩, ⟨_, hco⟩⟩ ↦ ⟨hs, ⟨hst, hco⟩⟩, fun ⟨hs, ⟨hst, hco⟩⟩ ↦ ⟨⟨hs, hst⟩, ⟨hs, hco⟩⟩⟩

theorem IsIso.isRightResolver {φ : V ⥤q W} (hφ : φ.IsIso) : φ.IsRightResolver := by
  refine ⟨hφ.1.2, fun u ↦ ⟨fun ⟨v₁, f₁⟩ ⟨v₂, f₂⟩ heq ↦ ?_, fun ⟨y, g⟩ ↦ ?_⟩⟩
  · simp only [star_apply, Sigma.mk.inj_iff] at heq
    obtain rfl : v₁ = v₂ := hφ.1.1 heq.1; congr 1; exact (hφ.2 u v₁).1 (eq_of_heq heq.2)
  · obtain ⟨v, hv⟩ := hφ.1.2 y; subst hv; obtain ⟨f, rfl⟩ := (hφ.2 u v).2 g; exact ⟨⟨v, f⟩, rfl⟩

theorem IsIso.isLeftResolver {φ : V ⥤q W} (hφ : φ.IsIso) : φ.IsLeftResolver := by
  refine ⟨hφ.1.2, fun v ↦ ⟨fun ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ heq ↦ ?_, fun ⟨x, g⟩ ↦ ?_⟩⟩
  · simp only [costar_apply, Sigma.mk.inj_iff] at heq
    obtain rfl : u₁ = u₂ := hφ.1.1 heq.1; congr 1; exact (hφ.2 u₁ v).1 (eq_of_heq heq.2)
  · obtain ⟨u, hu⟩ := hφ.1.2 x; subst hu; obtain ⟨f, rfl⟩ := (hφ.2 u v).2 g; exact ⟨⟨u, f⟩, rfl⟩

theorem IsIso.isBiResolver {φ : V ⥤q W} (hφ : φ.IsIso) : φ.IsBiResolver :=
  ⟨hφ.isRightResolver, hφ.isLeftResolver⟩

end Resolvers

end Prefunctor

namespace Quiver

theorem Equiv.toPrefunctor_isIso {V : Type u₁} [Quiver.{v₁} V] {W : Type u₂} [Quiver.{v₂} W]
    (e : Quiver.Equiv V W) : e.toPrefunctor.IsIso :=
  (Prefunctor.isIso_iff e.toPrefunctor).mpr e.toPrefunctor_bijective

section RightResolvingFactor

/-- `IsRightResolvingFactor W V` holds when there is a right-resolving `φ : V ⥤q W`. -/
def IsRightResolvingFactor (W : Type u₁) [Quiver.{v₁} W] (V : Type u₂) [Quiver.{v₂} V] : Prop :=
  Nonempty {φ : V ⥤q W // φ.IsRightResolver}
lemma isRightResolvingFactor_def (W : Type u₁) [Quiver.{v₁} W] (V : Type u₂) [Quiver.{v₂} V] :
    IsRightResolvingFactor W V = Nonempty {φ : V ⥤q W // φ.IsRightResolver} := by rfl
@[simp, grind =] theorem isRightResolvingFactor_iff (W : Type u₁) [Quiver.{v₁} W]
    (V : Type u₂) [Quiver.{v₂} V] :
    IsRightResolvingFactor W V ↔ ∃ φ : V ⥤q W, φ.IsRightResolver :=
  ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, hφ⟩, fun ⟨φ, hφ⟩ ↦ ⟨⟨φ, hφ⟩⟩⟩

theorem IsRightResolvingFactor.refl (V : Type u) [Quiver.{v} V] : IsRightResolvingFactor V V :=
  ⟨⟨𝟭q V, Prefunctor.IsRightResolver.id V⟩⟩
theorem IsRightResolvingFactor.trans {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] {W : Type u₃} [Quiver.{v₃} W]
    (hUV : IsRightResolvingFactor U V) (hVW : IsRightResolvingFactor V W) :
    IsRightResolvingFactor U W := by
  obtain ⟨φ, hφ⟩ := hUV; obtain ⟨ψ, hψ⟩ := hVW; exact ⟨⟨ψ ⋙q φ, hψ.comp hφ⟩⟩
theorem IsRightResolvingFactor.antisymm {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] [Finite V] [Finite W]
    (h₁ : IsRightResolvingFactor W V) (h₂ : IsRightResolvingFactor V W) :
    Nonempty (Quiver.Equiv V W) := by
  obtain ⟨φ, hφ⟩ := h₁; obtain ⟨ψ, hψ⟩ := h₂; exact ⟨(hφ.isIso_of_isRightResolver hψ).equiv⟩
theorem Equiv.isRightResolvingFactor {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] (e : Quiver.Equiv V W) : IsRightResolvingFactor W V :=
  ⟨⟨e.toPrefunctor, e.toPrefunctor_isIso.isRightResolver⟩⟩
theorem IsRightResolvingFactor.congr_left {W : Type u₁} [Quiver.{v₁} W]
    {W' : Type u₂} [Quiver.{v₂} W'] {V : Type u₃} [Quiver.{v₃} V] (e : Quiver.Equiv W W') :
    IsRightResolvingFactor W V ↔ IsRightResolvingFactor W' V :=
  ⟨fun h ↦ e.isRightResolvingFactor.trans h, fun h ↦ e.symm.isRightResolvingFactor.trans h⟩
theorem IsRightResolvingFactor.congr_right {W : Type u₁} [Quiver.{v₁} W]
    {V : Type u₂} [Quiver.{v₂} V] {V' : Type u₃} [Quiver.{v₃} V'] (e : Quiver.Equiv V V') :
    IsRightResolvingFactor W V ↔ IsRightResolvingFactor W V' :=
  ⟨fun h ↦ h.trans e.symm.isRightResolvingFactor, fun h ↦ h.trans e.isRightResolvingFactor⟩

end RightResolvingFactor

end Quiver

namespace Prefunctor

open Quiver

section PathLifting

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

private lemma cast_comp_of_cast {W' : Type*} [Quiver W'] {a b b' c c' : W'}
    (p : Path a b) (q : Path b c) (hb : b = b') (hc : c = c') (p' : Path a b') (q' : Path b' c')
    (hp : p.cast rfl hb = p') (hq : q.cast rfl hc = q'.cast hb.symm rfl) :
    (p.comp q).cast rfl hc = p'.comp q' := by
  subst hb hc hp; simp only [Path.cast_rfl_rfl] at hq; subst hq; rfl
private lemma cast_comp_left {W' : Type*} [Quiver W'] {a a' b c : W'}
    (ha : a' = a) (p : Path a' b) (q : Path b c) :
    (p.comp q).cast ha rfl = (p.cast ha rfl).comp q := by subst ha; rfl
private lemma comp_cast_assoc {W' : Type*} [Quiver W'] {a₁ a₂ a₃ y z z₂ : W'}
    (h₁ : a₁ = a₂) (h₂ : a₂ = a₃) (u : Path a₁ y) (v₁ : Path y z) (v₂ : Path z z₂) :
    (u.cast (h₁.trans h₂) rfl).comp (v₁.comp v₂) =
      (((u.cast h₁ rfl).comp v₁).cast h₂ rfl).comp v₂ := by subst h₁ h₂; simp [Path.comp_assoc]
private lemma nil_cast_comp {W' : Type*} [Quiver W'] {a a' b : W'} (h : a = a') (p : Path a b) :
    ((Path.nil : Path a a).cast h rfl).comp p = p.cast h rfl := by subst h; simp
private lemma comp_heq_of_heq_left {W' : Type*} [Quiver W'] {a₁ a₂ b c : W'} (ha : a₁ = a₂)
    {p₁ : Path a₁ b} {p₂ : Path a₂ b} (hp : HEq p₁ p₂) (q : Path b c) :
    HEq (p₁.comp q) (p₂.comp q) := by subst ha; cases eq_of_heq hp; rfl
private lemma mapPath_cast_right_heq {φ : V ⥤q W} {a b b' : V} (hb : b = b') (p : Path a b) :
    HEq (φ.mapPath (p.cast rfl hb)) (φ.mapPath p) := by subst hb; rfl
private lemma mapPath_cast_left {φ : V ⥤q W} {a₁ a₂ b : V} (ha : a₁ = a₂) (p : Path a₁ b) :
    φ.mapPath (p.cast ha rfl) = (φ.mapPath p).cast (congrArg φ.obj ha) rfl := by subst ha; rfl
private lemma toPath_heq_of_heq {W' : Type*} [Quiver W'] {a b b' : W'} (hb : b = b')
    (e₁ : a ⟶ b) (e₂ : a ⟶ b') (he : HEq e₁ e₂) : HEq e₁.toPath e₂.toPath := by
  subst hb; cases eq_of_heq he; rfl

/-- Equivalence `PathStar u ≃ PathStar (φ.obj u)` induced by a right-resolving prefunctor. -/
noncomputable def pathStarEquiv {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) :
    PathStar u ≃ PathStar (φ.obj u) :=
  _root_.Equiv.ofBijective (φ.pathStar u) (φ.pathStar_bijective hφ.star_bijective u)
@[simp, grind =] theorem pathStarEquiv_apply {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V)
    (p : PathStar u) : pathStarEquiv hφ u p = φ.pathStar u p := by rfl
@[simp] theorem pathStarEquiv_symm_apply_pathStar {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V)
    (p : PathStar u) : (pathStarEquiv hφ u).symm (φ.pathStar u p) = p :=
  (pathStarEquiv hφ u).left_inv p
@[simp] theorem pathStar_pathStarEquiv_symm {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V)
    (q : PathStar (φ.obj u)) : φ.pathStar u ((pathStarEquiv hφ u).symm q) = q :=
  (pathStarEquiv hφ u).right_inv q

/-- The unique lifted path starting at `u : V` covering `w : Path (φ.obj u) y`. -/
noncomputable def liftPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : PathStar u := (pathStarEquiv hφ u).symm ⟨y, w⟩
lemma liftPath_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : liftPath hφ u w = (pathStarEquiv hφ u).symm ⟨y, w⟩ := by rfl

/-- The terminal vertex `u ·_φ w` of the unique lift of `w : Path (φ.obj u) y` from `u : V`. -/
noncomputable def liftEnd {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : V := (liftPath hφ u w).1
lemma liftEnd_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : liftEnd hφ u w = (liftPath hφ u w).1 := by rfl

@[simp] theorem pathStar_liftPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : φ.pathStar u (liftPath hφ u w) = ⟨y, w⟩ := by
  rw [liftPath_def]; exact pathStar_pathStarEquiv_symm hφ u ⟨y, w⟩
@[simp, grind =] theorem obj_liftEnd {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) : φ.obj (liftEnd hφ u w) = y := by
  rw [liftEnd_def]; exact congrArg Sigma.fst (pathStar_liftPath hφ u w)
theorem mapPath_liftPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W}
    (w : Path (φ.obj u) y) :
    (φ.mapPath (liftPath hφ u w).2).cast rfl (by rw [← liftEnd_def, obj_liftEnd]) = w := by
  rw [Path.cast_eq_iff_heq]; exact (Sigma.mk.inj_iff.mp (pathStar_liftPath hφ u w)).2

theorem liftPath_eq_mk_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u v : V) {y : W}
    (w : Path (φ.obj u) y) (p : Path u v) :
    liftPath hφ u w = ⟨v, p⟩ ↔ ∃ hv : φ.obj v = y, (φ.mapPath p).cast rfl hv = w := by
  rw [liftPath_def, _root_.Equiv.symm_apply_eq, pathStarEquiv_apply, pathStar_apply]
  change (⟨y, w⟩ : PathStar (φ.obj u)) = ⟨φ.obj v, φ.mapPath p⟩ ↔ _
  constructor
  · intro h; obtain ⟨hy, hheq⟩ := Sigma.mk.inj h
    exact ⟨hy.symm, (Path.cast_eq_iff_heq rfl hy.symm _ _).mpr hheq.symm⟩
  · rintro ⟨rfl, hp⟩; simp only [Path.cast_rfl_rfl] at hp; rw [hp]

theorem liftEnd_eq_of_mapPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u v : V} {y : W}
    {w : Path (φ.obj u) y} {p : Path u v} (hv : φ.obj v = y)
    (hp : (φ.mapPath p).cast rfl hv = w) : liftEnd hφ u w = v := by
  rw [liftEnd_def]; exact congrArg Sigma.fst ((liftPath_eq_mk_iff hφ u v w p).mpr ⟨hv, hp⟩)

@[simp, grind =] theorem liftPath_mapPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u v : V}
    (p : Path u v) : liftPath hφ u (φ.mapPath p) = ⟨v, p⟩ :=
  (liftPath_eq_mk_iff hφ u v (φ.mapPath p) p).mpr ⟨rfl, rfl⟩
@[simp, grind =] theorem liftEnd_mapPath {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u v : V}
    (p : Path u v) : liftEnd hφ u (φ.mapPath p) = v := by rw [liftEnd_def, liftPath_mapPath]
@[simp, grind =] theorem liftPath_nil {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) :
    liftPath hφ u Path.nil = ⟨u, Path.nil⟩ := by
  simpa using liftPath_mapPath hφ (Path.nil : Path u u)
@[simp, grind =] theorem liftEnd_nil {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) :
    liftEnd hφ u Path.nil = u := by rw [liftEnd_def, liftPath_nil]
theorem liftPath_cast {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y y' : W}
    (w : Path (φ.obj u) y) (hy : y = y') :
    liftPath hφ u (w.cast rfl hy) = liftPath hφ u w := by subst hy; rfl
theorem liftEnd_cast {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y y' : W}
    (w : Path (φ.obj u) y) (hy : y = y') :
    liftEnd hφ u (w.cast rfl hy) = liftEnd hφ u w := by subst hy; rfl
theorem liftEnd_congr {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y₁ y₂ : W}
    {w₁ : Path (φ.obj u) y₁} {w₂ : Path (φ.obj u) y₂} (hy : y₁ = y₂)
    (hw : w₁.cast rfl hy = w₂) : liftEnd hφ u w₁ = liftEnd hφ u w₂ := by subst hy hw; rfl
private lemma liftEnd_eq_of_heq {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y₁ y₂ : W}
    {w₁ : Path (φ.obj u) y₁} {w₂ : Path (φ.obj u) y₂} (hy : y₁ = y₂) (hw : HEq w₁ w₂) :
    liftEnd hφ u w₁ = liftEnd hφ u w₂ := by subst hy; cases eq_of_heq hw; rfl

theorem liftPath_hom {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W} (g : φ.obj u ⟶ y) :
    liftPath hφ u g.toPath =
      ⟨((_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).symm ⟨y, g⟩).1,
        ((_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).symm ⟨y, g⟩).2.toPath⟩ := by
  let s := (_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).symm ⟨y, g⟩
  obtain ⟨hy, hg⟩ := Sigma.mk.inj
    ((_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).right_inv ⟨y, g⟩)
  refine (liftPath_eq_mk_iff hφ u s.1 g.toPath s.2.toPath).mpr ⟨hy, ?_⟩
  rw [Path.cast_eq_iff_heq]; exact toPath_heq_of_heq hy (φ.map s.2) g hg

theorem liftEnd_hom {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y : W} (g : φ.obj u ⟶ y) :
    liftEnd hφ u g.toPath =
      ((_root_.Equiv.ofBijective (φ.star u) (hφ.star_bijective u)).symm ⟨y, g⟩).1 := by
  rw [liftEnd_def, liftPath_hom]

theorem liftPath_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y z : W}
    (w₁ : Path (φ.obj u) y) (w₂ : Path y z) :
    liftPath hφ u (w₁.comp w₂) =
      ⟨(liftPath hφ (liftEnd hφ u w₁) (w₂.cast (obj_liftEnd hφ u w₁).symm rfl)).1,
        ((liftPath hφ u w₁).2.cast rfl (liftEnd_def hφ u w₁).symm).comp
          (liftPath hφ (liftEnd hφ u w₁) (w₂.cast (obj_liftEnd hφ u w₁).symm rfl)).2⟩ := by
  have hobj : φ.obj (liftPath hφ (liftEnd hφ u w₁) (w₂.cast (obj_liftEnd hφ u w₁).symm rfl)).1 =
      z := by rw [← liftEnd_def, obj_liftEnd]
  refine (liftPath_eq_mk_iff hφ u _ (w₁.comp w₂) _).mpr ⟨hobj, ?_⟩
  rw [Prefunctor.mapPath_comp]
  refine cast_comp_of_cast _ _ (obj_liftEnd hφ u w₁) hobj w₁ w₂ ?_ ?_
  · rw [Path.cast_eq_iff_heq]
    exact (mapPath_cast_right_heq (liftEnd_def hφ u w₁).symm (liftPath hφ u w₁).2).trans
      ((Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hφ u w₁))
  · exact (Path.cast_eq_iff_heq _ _ _ _).mpr
      ((Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hφ _ _))

theorem liftEnd_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y z : W}
    (w₁ : Path (φ.obj u) y) (w₂ : Path y z) :
    liftEnd hφ u (w₁.comp w₂) =
      liftEnd hφ (liftEnd hφ u w₁) (w₂.cast (obj_liftEnd hφ u w₁).symm rfl) := by
  rw [liftEnd_def, liftPath_comp]; exact (liftEnd_def hφ _ _).symm

theorem liftEnd_cons {φ : V ⥤q W} (hφ : φ.IsRightResolver) (u : V) {y z : W}
    (w : Path (φ.obj u) y) (e : y ⟶ z) :
    liftEnd hφ u (w.cons e) =
      liftEnd hφ (liftEnd hφ u w) ((e.cast (obj_liftEnd hφ u w).symm rfl).toPath) := by
  rw [← Path.comp_toPath_eq_cons, liftEnd_comp hφ u w e.toPath]
  refine liftEnd_congr hφ (liftEnd hφ u w) rfl ?_
  have hcast : ∀ {a b a' : W} (ha : a = a') (f : a ⟶ b),
      (f.toPath).cast ha rfl = (f.cast ha rfl).toPath := fun ha _ ↦ by subst ha; rfl
  rw [Path.cast_rfl_rfl, hcast]

private lemma mapPath_heq_of_heq {φ : V ⥤q W} {a b₁ b₂ : V} (hb : b₁ = b₂)
    {p₁ : Path a b₁} {p₂ : Path a b₂} (hp : HEq p₁ p₂) :
    HEq (φ.mapPath p₁) (φ.mapPath p₂) := by subst hb; cases eq_of_heq hp; rfl

theorem liftPath_comp_prefunctor {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) (u : U) {z : W}
    (w : Path ((φ ⋙q ψ).obj u) z) :
    liftPath (hφ.comp hψ) u w = liftPath hφ u (liftPath hψ (φ.obj u) w).2 := by
  have hz : (φ ⋙q ψ).obj (liftPath hφ u (liftPath hψ (φ.obj u) w).2).1 = z := by
    change ψ.obj (φ.obj (liftEnd hφ u (liftPath hψ (φ.obj u) w).2)) = z
    rw [obj_liftEnd]; exact obj_liftEnd hψ (φ.obj u) w
  refine (liftPath_eq_mk_iff (hφ.comp hψ) u _ w _).mpr ⟨hz, (Path.cast_eq_iff_heq _ _ _ _).mpr ?_⟩
  refine (heq_of_eq (Prefunctor.mapPath_comp_apply φ ψ _)).trans ?_
  have h1 : HEq (φ.mapPath (liftPath hφ u (liftPath hψ (φ.obj u) w).2).2)
      (liftPath hψ (φ.obj u) w).2 :=
    (Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hφ u (liftPath hψ (φ.obj u) w).2)
  have hps := obj_liftEnd hφ u (liftPath hψ (φ.obj u) w).2; rw [liftEnd_def] at hps
  exact (mapPath_heq_of_heq (φ := ψ) hps h1).trans
    ((Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hψ (φ.obj u) w))

theorem liftEnd_comp_prefunctor {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) (u : U) {z : W}
    (w : Path ((φ ⋙q ψ).obj u) z) :
    liftEnd (hφ.comp hψ) u w = liftEnd hφ u (liftPath hψ (φ.obj u) w).2 := by
  rw [liftEnd_def, liftEnd_def, liftPath_comp_prefunctor]

theorem map_obj_liftEnd_comp {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) (u : U) {z : W}
    (w : Path ((φ ⋙q ψ).obj u) z) :
    φ.obj (liftEnd (hφ.comp hψ) u w) = liftEnd hψ (φ.obj u) w := by
  rw [liftEnd_comp_prefunctor hφ hψ u w, obj_liftEnd]; exact (liftEnd_def hψ (φ.obj u) w).symm

private lemma liftEnd_eq_of_prefunctor_eq {φ ψ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hψ : ψ.IsRightResolver) (heq : φ = ψ) (u : V) {y : W} (w : Path (φ.obj u) y) :
    liftEnd hφ u w =
      liftEnd hψ u (w.cast (congrArg (fun f : V ⥤q W ↦ f.obj u) heq) rfl) := by subst heq; rfl

private lemma comp_heq_of_heq_right {W' : Type*} [Quiver W'] {a b c₁ c₂ : W'}
    (hc : c₁ = c₂) (p : Path a b) {q₁ : Path b c₁} {q₂ : Path b c₂} (hq : HEq q₁ q₂) :
    HEq (p.comp q₁) (p.comp q₂) := by subst hc; cases eq_of_heq hq; rfl

private lemma liftEnd_comp_liftPath_heq {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) (u : U) {y : V} {z : W}
    (u' : Path (φ.obj u) y) (vW : Path (ψ.obj y) z) :
    liftEnd hφ u (u'.comp (liftPath hψ y vW).2) =
      liftEnd (hφ.comp hψ) u ((ψ.mapPath u').comp vW) := by
  have hz : (φ ⋙q ψ).obj (liftPath hφ u (u'.comp (liftPath hψ y vW).2)).1 = z := by
    change ψ.obj (φ.obj (liftEnd hφ u _)) = z
    rw [obj_liftEnd hφ]; exact obj_liftEnd hψ y vW
  have hp := (liftPath_eq_mk_iff (hφ.comp hψ) u _ ((ψ.mapPath u').comp vW)
    (liftPath hφ u (u'.comp (liftPath hψ y vW).2)).2).mpr ⟨hz,
      (Path.cast_eq_iff_heq _ _ _ _).mpr <| by
        refine (heq_of_eq (Prefunctor.mapPath_comp_apply φ ψ _)).trans ?_
        have h1 : HEq (φ.mapPath (liftPath hφ u (u'.comp (liftPath hψ y vW).2)).2)
            (u'.comp (liftPath hψ y vW).2) :=
          (Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hφ u _)
        have hps := obj_liftEnd hφ u (u'.comp (liftPath hψ y vW).2); rw [liftEnd_def] at hps
        have h2 := mapPath_heq_of_heq (φ := ψ) hps h1
        have hmv := (Path.cast_eq_iff_heq _ _ _ _).mp (mapPath_liftPath hψ y vW)
        have h4 := obj_liftEnd hψ y vW; rw [liftEnd_def] at h4
        have h3 := (heq_of_eq (Prefunctor.mapPath_comp ψ u' (liftPath hψ y vW).2)).trans
          (comp_heq_of_heq_right (W' := W) h4 (ψ.mapPath u') hmv)
        exact h2.trans h3⟩
  exact (liftEnd_def _ _ _).trans ((congrArg Sigma.fst hp).symm.trans (liftEnd_def _ _ _).symm)

/-- Pullback fiber `w ·_φ u` of vertices `v : V` over `x` whose `w`-lift ends at `u`. -/
def preimageFiber {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (u : V) :
    Set V := {v | ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u}
lemma preimageFiber_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (u : V) :
    preimageFiber hφ w u = {v | ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u} := by
  rfl
@[simp, grind =] theorem mem_preimageFiber_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (u v : V) :
    v ∈ preimageFiber hφ w u ↔ ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u :=
  Iff.rfl

/-- Pullback preimage `w ·_φ S` of `S : Set V` under lifting along `w : Path x y`. -/
def preimageSet {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (S : Set V) :
    Set V := {v | ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) ∈ S}
lemma preimageSet_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (S : Set V) :
    preimageSet hφ w S = {v | ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) ∈ S} := by
  rfl
@[simp, grind =] theorem mem_preimageSet_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) (v : V) :
    v ∈ preimageSet hφ w S ↔ ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) ∈ S := Iff.rfl

/-- Forward image `S ·_φ w` of `S : Set V` under lifting along `w : Path x y`. -/
def imageSet {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (S : Set V) :
    Set V := {u | ∃ v ∈ S, ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u}
lemma imageSet_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y) (S : Set V) :
    imageSet hφ w S =
      {u | ∃ v ∈ S, ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u} := by rfl
@[simp, grind =] theorem mem_imageSet_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) (u : V) :
    u ∈ imageSet hφ w S ↔ ∃ v ∈ S, ∃ hv : φ.obj v = x, liftEnd hφ v (w.cast hv.symm rfl) = u :=
  Iff.rfl

theorem preimageSet_singleton {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y)
    (u : V) : preimageSet hφ w {u} = preimageFiber hφ w u := by rfl
theorem preimageFiber_subset_fiber {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (u : V) : preimageFiber hφ w u ⊆ φ.obj ⁻¹' {x} :=
  fun _ h ↦ ((mem_preimageFiber_iff hφ w u _).mp h).1
theorem preimageSet_subset_fiber {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) : preimageSet hφ w S ⊆ φ.obj ⁻¹' {x} :=
  fun _ h ↦ ((mem_preimageSet_iff hφ w S _).mp h).1
theorem imageSet_subset_fiber {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) : imageSet hφ w S ⊆ φ.obj ⁻¹' {y} := by
  rintro u h; obtain ⟨v, _, hv, rfl⟩ := (mem_imageSet_iff hφ w S u).mp h; exact obj_liftEnd hφ v _
theorem preimageFiber_disjoint {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) {u₁ u₂ : V} (hne : u₁ ≠ u₂) :
    Disjoint (preimageFiber hφ w u₁) (preimageFiber hφ w u₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨_, rfl⟩ := (mem_preimageFiber_iff hφ w u₁ _).mp h₁
    exact hne ((mem_preimageFiber_iff hφ w u₂ _).mp h₂).2

@[simp] theorem preimageSet_nil {φ : V ⥤q W} (hφ : φ.IsRightResolver) (x : W) (S : Set V) :
    preimageSet hφ (Path.nil : Path x x) S = S ∩ φ.obj ⁻¹' {x} := by
  ext v; simp only [mem_preimageSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv, hm⟩ ↦ ?_, fun ⟨hm, hv⟩ ↦ ⟨hv, ?_⟩⟩
  · have hx : φ.obj v = x := hv; subst hx; simp_all
  · have hx : φ.obj v = x := hv; subst hx; simpa using hm
@[simp] theorem imageSet_nil {φ : V ⥤q W} (hφ : φ.IsRightResolver) (x : W) (S : Set V) :
    imageSet hφ (Path.nil : Path x x) S = S ∩ φ.obj ⁻¹' {x} := by
  ext u; simp only [mem_imageSet_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hvS, hv, h⟩; have hx : φ.obj v = x := hv; subst hx
    simp only [Path.cast_rfl_rfl, liftEnd_nil] at h; subst h; exact ⟨hvS, rfl⟩
  · rintro ⟨huS, hu⟩; refine ⟨u, huS, hu, ?_⟩; have hx : φ.obj u = x := hu; subst hx; simp
@[simp] theorem preimageSet_empty {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) : preimageSet hφ w ∅ = ∅ := by ext; simp
@[simp] theorem imageSet_empty {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) : imageSet hφ w ∅ = ∅ := by ext; simp
theorem preimageSet_mono {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y)
    {S T : Set V} (h : S ⊆ T) : preimageSet hφ w S ⊆ preimageSet hφ w T :=
  fun _ hm ↦ by obtain ⟨hv, hS⟩ := (mem_preimageSet_iff hφ w S _).mp hm; exact ⟨hv, h hS⟩
theorem imageSet_mono {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (w : Path x y)
    {S T : Set V} (h : S ⊆ T) : imageSet hφ w S ⊆ imageSet hφ w T := fun _ hm ↦ by
  obtain ⟨v, hvS, hv, eq⟩ := (mem_imageSet_iff hφ w S _).mp hm; exact ⟨v, h hvS, hv, eq⟩

theorem preimageSet_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y z : W}
    (w₁ : Path x y) (w₂ : Path y z) (S : Set V) :
    preimageSet hφ (w₁.comp w₂) S = preimageSet hφ w₁ (preimageSet hφ w₂ S) := by
  ext v; simp only [mem_preimageSet_iff]
  refine ⟨fun ⟨hv, hm⟩ ↦ ⟨hv, obj_liftEnd hφ v _, ?_⟩, fun ⟨hv, _, hm⟩ ↦ ⟨hv, ?_⟩⟩
  · rw [cast_comp_left hv.symm w₁ w₂, liftEnd_comp] at hm; exact hm
  · rw [cast_comp_left hv.symm w₁ w₂, liftEnd_comp]; exact hm
theorem imageSet_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y z : W}
    (w₁ : Path x y) (w₂ : Path y z) (S : Set V) :
    imageSet hφ (w₁.comp w₂) S = imageSet hφ w₂ (imageSet hφ w₁ S) := by
  ext u; simp only [mem_imageSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hvS, hv, rfl⟩
    exact ⟨liftEnd hφ v (w₁.cast hv.symm rfl), ⟨v, hvS, hv, rfl⟩, obj_liftEnd hφ v _,
      (by rw [cast_comp_left hv.symm w₁ w₂, liftEnd_comp])⟩
  · rintro ⟨_, ⟨v, hvS, hv, rfl⟩, _, rfl⟩
    exact ⟨v, hvS, hv, (by rw [cast_comp_left hv.symm w₁ w₂, liftEnd_comp])⟩

private lemma imageSet_eq_image {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) (S : Set V) : ∃ f : V → V, imageSet hφ w S = f '' (S ∩ φ.obj ⁻¹' {x}) := by
  classical
  refine ⟨fun v ↦ if hv : φ.obj v = x then liftEnd hφ v (w.cast hv.symm rfl) else v, ?_⟩
  ext u; simp only [mem_imageSet_iff, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨v, hvS, hv, h⟩ ↦ ⟨v, ⟨hvS, hv⟩, by simp [hv, h]⟩,
    fun ⟨v, ⟨hvS, hv⟩, h⟩ ↦ ⟨v, hvS, hv, by simpa [hv] using h⟩⟩

theorem ncard_imageSet_le {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) {S : Set V} (hS : S.Finite) : (imageSet hφ w S).ncard ≤ S.ncard := by
  obtain ⟨f, hf⟩ := imageSet_eq_image hφ w S; rw [hf]
  exact (Set.ncard_image_le (hS.subset Set.inter_subset_left)).trans
    (Set.ncard_inter_le_ncard_left S _ hS)

theorem imageSet_preimage_nonempty {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W}
    (w : Path x y) : (imageSet hφ w (φ.obj ⁻¹' {x})).Nonempty := by
  obtain ⟨v, hv⟩ := hφ.obj_surjective x
  exact ⟨liftEnd hφ v (w.cast hv.symm rfl), (mem_imageSet_iff hφ w _ _).mpr ⟨v, hv, hv, rfl⟩⟩

end PathLifting

section StabilityRelation

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

/-- Two vertices `I₁, I₂ : V` are *stably equivalent* (`I₁ ~_φ I₂`) w.r.t. a right resolver
`φ : V ⥤q W` if `φ.obj I₁ = φ.obj I₂` and every `W`-path `u` from `φ.obj I₁` admits a
continuation `v` merging their lifted endpoints. -/
def StabilityRel {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I₁ I₂ : V) : Prop :=
  ∃ h : φ.obj I₁ = φ.obj I₂,
    ∀ {y : W} (u : Path (φ.obj I₁) y),
      ∃ (z : W) (v : Path y z),
        liftEnd hφ I₁ (u.comp v) = liftEnd hφ I₂ ((u.cast h rfl).comp v)
lemma stabilityRel_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I₁ I₂ : V) :
    StabilityRel hφ I₁ I₂ =
      (∃ h : φ.obj I₁ = φ.obj I₂, ∀ {y : W} (u : Path (φ.obj I₁) y),
        ∃ (z : W) (v : Path y z),
          liftEnd hφ I₁ (u.comp v) = liftEnd hφ I₂ ((u.cast h rfl).comp v)) := by rfl
@[simp, grind =] theorem stabilityRel_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I₁ I₂ : V) :
    StabilityRel hφ I₁ I₂ ↔
      ∃ h : φ.obj I₁ = φ.obj I₂, ∀ {y : W} (u : Path (φ.obj I₁) y),
        ∃ (z : W) (v : Path y z),
          liftEnd hφ I₁ (u.comp v) = liftEnd hφ I₂ ((u.cast h rfl).comp v) := Iff.rfl

theorem StabilityRel.obj_eq {φ : V ⥤q W} {hφ : φ.IsRightResolver} {I₁ I₂ : V}
    (h : StabilityRel hφ I₁ I₂) : φ.obj I₁ = φ.obj I₂ := ((stabilityRel_iff hφ I₁ I₂).mp h).1
@[refl] theorem StabilityRel.refl {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I : V) :
    StabilityRel hφ I I := (stabilityRel_iff hφ I I).mpr ⟨rfl, fun u ↦ ⟨_, Path.nil, by simp⟩⟩
@[symm] theorem StabilityRel.symm {φ : V ⥤q W} {hφ : φ.IsRightResolver} {I₁ I₂ : V}
    (h : StabilityRel hφ I₁ I₂) : StabilityRel hφ I₂ I₁ := by
  obtain ⟨hobj, hpath⟩ := (stabilityRel_iff hφ I₁ I₂).mp h
  refine (stabilityRel_iff hφ I₂ I₁).mpr ⟨hobj.symm, fun {y} u ↦ ?_⟩
  obtain ⟨z, v, hv⟩ := hpath (u.cast hobj.symm rfl)
  refine ⟨z, v, ?_⟩; simp only [Path.cast_cast, Path.cast_rfl_rfl] at hv; exact hv.symm

private lemma liftEnd_heq_congr {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u₁ u₂ : V}
    (hu : u₁ = u₂) {y₁ y₂ : W} (hy : y₁ = y₂) {w₁ : Path (φ.obj u₁) y₁}
    {w₂ : Path (φ.obj u₂) y₂} (hw : HEq w₁ w₂) :
    liftEnd hφ u₁ w₁ = liftEnd hφ u₂ w₂ := by subst hu hy; cases eq_of_heq hw; rfl

@[trans] theorem StabilityRel.trans {φ : V ⥤q W} {hφ : φ.IsRightResolver} {I₁ I₂ I₃ : V}
    (h₁₂ : StabilityRel hφ I₁ I₂) (h₂₃ : StabilityRel hφ I₂ I₃) : StabilityRel hφ I₁ I₃ := by
  obtain ⟨hobj₁₂, hpath₁₂⟩ := (stabilityRel_iff hφ I₁ I₂).mp h₁₂
  obtain ⟨hobj₂₃, hpath₂₃⟩ := (stabilityRel_iff hφ I₂ I₃).mp h₂₃
  refine (stabilityRel_iff hφ I₁ I₃).mpr ⟨hobj₁₂.trans hobj₂₃, fun {y} u ↦ ?_⟩
  obtain ⟨z₁, v₁, hv₁⟩ := hpath₁₂ u
  obtain ⟨z₂, v₂, hv₂⟩ := hpath₂₃ ((u.cast hobj₁₂ rfl).comp v₁)
  refine ⟨z₂, v₁.comp v₂, ?_⟩
  rw [← Path.comp_assoc, liftEnd_comp, comp_cast_assoc hobj₁₂ hobj₂₃ u v₁ v₂, ← hv₂,
    liftEnd_comp hφ I₂ ((u.cast hobj₁₂ rfl).comp v₁) v₂]
  exact liftEnd_heq_congr hφ hv₁ rfl ((Path.cast_heq _ rfl v₂).trans (Path.cast_heq _ rfl v₂).symm)

/-- The stability equivalence relation `StabilityRel hφ` packaged as a `Setoid V`. -/
def stabilitySetoid {φ : V ⥤q W} (hφ : φ.IsRightResolver) : Setoid V where
  r := StabilityRel hφ
  iseqv := ⟨StabilityRel.refl hφ, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem StabilityRel.liftEnd {φ : V ⥤q W} {hφ : φ.IsRightResolver} {I₁ I₂ : V}
    (h : StabilityRel hφ I₁ I₂) {y : W} (w : Path (φ.obj I₁) y) :
    StabilityRel hφ (Prefunctor.liftEnd hφ I₁ w)
      (Prefunctor.liftEnd hφ I₂ (w.cast h.obj_eq rfl)) := by
  obtain ⟨hobj, hpath⟩ := (stabilityRel_iff hφ I₁ I₂).mp h
  have hy : φ.obj (Prefunctor.liftEnd hφ I₁ w) =
      φ.obj (Prefunctor.liftEnd hφ I₂ (w.cast hobj rfl)) :=
    (obj_liftEnd hφ I₁ w).trans (obj_liftEnd hφ I₂ (w.cast hobj rfl)).symm
  refine (stabilityRel_iff hφ _ _).mpr ⟨hy, fun {y'} u' ↦ ?_⟩
  let u : Path y y' := u'.cast (obj_liftEnd hφ I₁ w) rfl
  obtain ⟨z, v, hv⟩ := hpath (w.comp u)
  refine ⟨z, v, ?_⟩
  have h1 : Prefunctor.liftEnd hφ (Prefunctor.liftEnd hφ I₁ w) (u'.comp v) =
      Prefunctor.liftEnd hφ I₁ ((w.comp u).comp v) := by
    rw [Path.comp_assoc, liftEnd_comp hφ I₁ w (u.comp v)]
    refine liftEnd_eq_of_heq hφ _ rfl ?_
    exact (comp_heq_of_heq_left (obj_liftEnd hφ I₁ w) (Path.cast_heq _ rfl u').symm v).trans
      (Path.cast_heq _ rfl (u.comp v)).symm
  have h2 : Prefunctor.liftEnd hφ (Prefunctor.liftEnd hφ I₂ (w.cast hobj rfl))
        ((u'.cast hy rfl).comp v) =
      Prefunctor.liftEnd hφ I₂ (((w.comp u).cast hobj rfl).comp v) := by
    rw [cast_comp_left hobj w u, Path.comp_assoc, liftEnd_comp hφ I₂ (w.cast hobj rfl) (u.comp v)]
    refine liftEnd_eq_of_heq hφ _ rfl ?_
    have hu : HEq (u'.cast hy rfl) u := (Path.cast_heq hy rfl u').trans
      (Path.cast_heq (obj_liftEnd hφ I₁ w) rfl u').symm
    exact (comp_heq_of_heq_left (obj_liftEnd hφ I₂ (w.cast hobj rfl)) hu v).trans
      (Path.cast_heq _ rfl (u.comp v)).symm
  exact (h1.trans hv).trans h2.symm

end StabilityRelation

section Synchronizing

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

/-- A right-resolving morphism `φ : V ⥤q W` is *synchronizing* if every pair of vertices in the
same `φ.obj`-fiber is stably equivalent (`StabilityRel hφ I₁ I₂`). -/
def IsSynchronizing {φ : V ⥤q W} (hφ : φ.IsRightResolver) : Prop :=
  ∀ I₁ I₂ : V, φ.obj I₁ = φ.obj I₂ → StabilityRel hφ I₁ I₂
lemma isSynchronizing_def {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ = ∀ I₁ I₂ : V, φ.obj I₁ = φ.obj I₂ → StabilityRel hφ I₁ I₂ := by rfl
@[simp, grind =] theorem isSynchronizing_iff {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔ ∀ I₁ I₂ : V, φ.obj I₁ = φ.obj I₂ → StabilityRel hφ I₁ I₂ := Iff.rfl

theorem IsSynchronizing.of_obj_injective {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hinj : Function.Injective φ.obj) : IsSynchronizing hφ :=
  (isSynchronizing_iff hφ).mpr fun _ _ h ↦ hinj h ▸ StabilityRel.refl hφ _
theorem IsSynchronizing.id (V : Type u) [Quiver.{v} V] :
    IsSynchronizing (IsRightResolver.id V) :=
  IsSynchronizing.of_obj_injective _ Function.injective_id
theorem IsSynchronizing.of_isIso {φ : V ⥤q W} (hiso : φ.IsIso) :
    IsSynchronizing hiso.isRightResolver :=
  IsSynchronizing.of_obj_injective _ hiso.1.1

/-- On a finite quiver `V`, a right resolver `φ : V ⥤q W` is synchronizing iff every nonempty
fiber `φ.obj ⁻¹' {x}` maps into a subsingleton under some path `w : Path x y`. -/
theorem isSynchronizing_iff_exists_singleton_imageSet [Finite V] {φ : V ⥤q W}
    (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔
      ∀ x : W, (φ.obj ⁻¹' {x}).Nonempty →
        ∃ (y : W) (w : Path x y), (imageSet hφ w (φ.obj ⁻¹' {x})).Subsingleton := by
  classical
  rw [isSynchronizing_iff]
  constructor
  · intro hsync x _
    let F : Set V := φ.obj ⁻¹' {x}
    let N : Set ℕ := {n : ℕ | ∃ (y : W) (w : Path x y), (imageSet hφ w F).ncard = n}
    obtain ⟨y, w, hw⟩ := Nat.sInf_mem (⟨F.ncard, x, Path.nil, by simp [F]⟩ : N.Nonempty)
    refine ⟨y, w, fun J₁ hJ₁ J₂ hJ₂ ↦ ?_⟩
    by_contra hne
    have hobj₁ : φ.obj J₁ = y := imageSet_subset_fiber hφ w F hJ₁
    have hobj₂ : φ.obj J₂ = y := imageSet_subset_fiber hφ w F hJ₂
    obtain ⟨z, v, hv⟩ :=
      ((stabilityRel_iff hφ J₁ J₂).mp (hsync J₁ J₂ (hobj₁.trans hobj₂.symm))).2 Path.nil
    let v' : Path y z := v.cast hobj₁ rfl
    let S : Set V := imageSet hφ w F
    have hSfin : S.Finite := Set.toFinite S
    let step (J : V) : V := if hJ : φ.obj J = y then liftEnd hφ J (v'.cast hJ.symm rfl) else J
    have hmerge : step J₁ = step J₂ := by
      have hs₁ : step J₁ = liftEnd hφ J₁ (v'.cast hobj₁.symm rfl) := by simp [step, hobj₁]
      have hs₂ : step J₂ = liftEnd hφ J₂ (v'.cast hobj₂.symm rfl) := by simp [step, hobj₂]
      have hl1 : liftEnd hφ J₁ (v'.cast hobj₁.symm rfl) = liftEnd hφ J₁ (Path.nil.comp v) :=
        liftEnd_eq_of_heq hφ J₁ rfl ((Path.cast_heq hobj₁.symm rfl v').trans
          ((Path.cast_heq hobj₁ rfl v).trans (heq_of_eq (Path.nil_comp v).symm)))
      have hl2 : liftEnd hφ J₂ (v'.cast hobj₂.symm rfl) =
          liftEnd hφ J₂ ((Path.nil.cast (hobj₁.trans hobj₂.symm) rfl).comp v) := by
        rw [nil_cast_comp]
        exact liftEnd_eq_of_heq hφ J₂ rfl ((Path.cast_heq hobj₂.symm rfl v').trans
          ((Path.cast_heq hobj₁ rfl v).trans (Path.cast_heq (hobj₁.trans hobj₂.symm) rfl v).symm))
      rw [hs₁, hs₂, hl1, hl2, hv]
    have himg : imageSet hφ (w.comp v') F = step '' (S \ {J₁}) := by
      rw [imageSet_comp]; ext u
      simp only [mem_imageSet_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨J, hJS, hJy, rfl⟩
        by_cases hJJ₁ : J = J₁
        · rcases hJJ₁ with rfl; refine ⟨J₂, ⟨hJ₂, Ne.symm hne⟩, ?_⟩
          have hs₁ : step J = liftEnd hφ J (v'.cast hJy.symm rfl) := by simp [step, hJy]
          rw [← hs₁, hmerge]
        · exact ⟨J, ⟨hJS, hJJ₁⟩, by simp [step, hJy]⟩
      · rintro ⟨J, ⟨hJS, _⟩, rfl⟩
        have hJy : φ.obj J = y := imageSet_subset_fiber hφ w F hJS
        exact ⟨J, hJS, hJy, by simp [step, hJy]⟩
    have hlt : (imageSet hφ (w.comp v') F).ncard < sInf N := by
      rw [← hw, himg]
      exact (Set.ncard_image_le (hSfin.subset Set.sdiff_subset)).trans_lt
        (Set.ncard_sdiff_singleton_lt_of_mem hJ₁ hSfin)
    exact hlt.not_ge (Nat.sInf_le ⟨z, w.comp v', rfl⟩)
  · intro hword I₁ I₂ hobj
    refine (stabilityRel_iff hφ I₁ I₂).mpr ⟨hobj, fun {y} u ↦ ?_⟩
    let J₁ := liftEnd hφ I₁ u; let J₂ := liftEnd hφ I₂ (u.cast hobj rfl)
    have hJ₁ : J₁ ∈ φ.obj ⁻¹' {y} := obj_liftEnd hφ I₁ u
    have hJ₂ : J₂ ∈ φ.obj ⁻¹' {y} := obj_liftEnd hφ I₂ (u.cast hobj rfl)
    obtain ⟨z, v, hsub⟩ := hword y ⟨J₁, hJ₁⟩
    refine ⟨z, v, ?_⟩; rw [liftEnd_comp, liftEnd_comp]
    exact hsub ((mem_imageSet_iff hφ v _ _).mpr ⟨J₁, hJ₁, hJ₁, rfl⟩)
      ((mem_imageSet_iff hφ v _ _).mpr ⟨J₂, hJ₂, hJ₂, rfl⟩)

theorem isSynchronizing_iff_forall_exists_singleton_imageSet [Finite V] {φ : V ⥤q W}
    (hφ : φ.IsRightResolver) :
    IsSynchronizing hφ ↔
      ∀ x : W, ∃ (y : W) (w : Path x y), (imageSet hφ w (φ.obj ⁻¹' {x})).Subsingleton := by
  rw [isSynchronizing_iff_exists_singleton_imageSet hφ]
  exact ⟨fun h x ↦ let ⟨u, hu⟩ := hφ.obj_surjective x; h x ⟨u, hu⟩, fun h x _ ↦ h x⟩

end Synchronizing

end Prefunctor

namespace Quiver

section StabilityQuotient

variable {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]

/-- The *stability quotient* of a right resolver `φ : V ⥤q W`: `V` modulo `StabilityRel hφ`. -/
@[expose] def StabilityQuotient {φ : V ⥤q W} (hφ : φ.IsRightResolver) : Type u :=
  Quotient (Prefunctor.stabilitySetoid hφ)

/-- Underlying vertex projection `StabilityQuotient hφ → W`. -/
def stabilityQuotientObj {φ : V ⥤q W} (hφ : φ.IsRightResolver) : StabilityQuotient hφ → W :=
  Quotient.lift φ.obj (fun _ _ h ↦ Prefunctor.StabilityRel.obj_eq h)
@[simp] theorem stabilityQuotientObj_mk {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I : V) :
    stabilityQuotientObj hφ (Quotient.mk (Prefunctor.stabilitySetoid hφ) I) = φ.obj I := by rfl

/-- Quiver structure on `StabilityQuotient hφ`. -/
instance instQuiverStabilityQuotient {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    Quiver.{v₁} (StabilityQuotient hφ) where
  Hom x₁ x₂ :=
    {e : stabilityQuotientObj hφ x₁ ⟶ stabilityQuotientObj hφ x₂ //
      ∀ I : V, (hI : Quotient.mk (Prefunctor.stabilitySetoid hφ) I = x₁) →
        Quotient.mk (Prefunctor.stabilitySetoid hφ)
          (Prefunctor.liftEnd hφ I
            (e.toPath.cast ((congrArg (stabilityQuotientObj hφ) hI.symm).trans
              (stabilityQuotientObj_mk hφ I)) rfl)) = x₂}

end StabilityQuotient

end Quiver

namespace Prefunctor

open Quiver

section MacDonald

variable {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
  {W : Type u₂} [Quiver.{v₂} W]

/-- The canonical quotient prefunctor `V ⥤q StabilityQuotient hφ`. -/
def stabilityQuotientMap {φ : V ⥤q W} (hφ : φ.IsRightResolver) : V ⥤q StabilityQuotient hφ where
  obj I := Quotient.mk (stabilitySetoid hφ) I
  map {I J} f := ⟨φ.map f, fun I' hI' ↦ by
    apply Quotient.sound
    have hrel : StabilityRel hφ I' I := Quotient.exact hI'
    let w : Path (φ.obj I') (φ.obj J) :=
      (φ.map f).toPath.cast ((congrArg (stabilityQuotientObj hφ) hI'.symm).trans
        (stabilityQuotientObj_mk hφ I')) rfl
    have hl := hrel.liftEnd w
    have h_eq : liftEnd hφ I (w.cast hrel.obj_eq rfl) = J := by
      refine liftEnd_eq_of_mapPath hφ (p := f.toPath) rfl ?_
      rw [Path.cast_eq_iff_heq]
      exact (Path.cast_heq _ rfl (φ.map f).toPath).symm.trans (Path.cast_heq hrel.obj_eq rfl w).symm
    change StabilityRel hφ (liftEnd hφ I' w) J
    conv_rhs => rw [← h_eq]
    exact hl⟩

/-- The induced factor prefunctor `StabilityQuotient hφ ⥤q W`. -/
def stabilityQuotientFactor {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    StabilityQuotient hφ ⥤q W where
  obj := stabilityQuotientObj hφ
  map e := e.val

@[simp] theorem stabilityQuotientMap_obj {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I : V) :
    (stabilityQuotientMap hφ).obj I = Quotient.mk (stabilitySetoid hφ) I := by rfl
@[simp] theorem stabilityQuotientFactor_obj {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (x : StabilityQuotient hφ) :
    (stabilityQuotientFactor hφ).obj x = stabilityQuotientObj hφ x := by rfl

/-- Factorization identity: `stabilityQuotientMap hφ ⋙q stabilityQuotientFactor hφ = φ`. -/
theorem stabilityQuotientFactor_comp {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    stabilityQuotientMap hφ ⋙q stabilityQuotientFactor hφ = φ :=
  Prefunctor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

theorem stabilityQuotientMap_isRightResolver {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    (stabilityQuotientMap hφ).IsRightResolver := by
  rw [isRightResolver_iff]
  refine ⟨fun x ↦ Quotient.exists_rep x, fun I ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨J₁, f₁⟩ ⟨J₂, f₂⟩ hstar
    simp only [star_apply, Sigma.mk.inj_iff] at hstar
    have hsub : ∀ {x₁ x₂ : StabilityQuotient hφ} (hx : x₁ = x₂)
        (g₁ : (stabilityQuotientMap hφ).obj I ⟶ x₁) (g₂ : (stabilityQuotientMap hφ).obj I ⟶ x₂),
        HEq g₁ g₂ → HEq g₁.val g₂.val := by
      rintro _ _ rfl _ _ h; cases eq_of_heq h; rfl
    have hobj : φ.obj J₁ = φ.obj J₂ := by simpa using congrArg (stabilityQuotientObj hφ) hstar.1
    exact (hφ.star_bijective I).1 (by
      simp only [star_apply, Sigma.mk.inj_iff]; exact ⟨hobj, hsub hstar.1 _ _ hstar.2⟩)
  · rintro ⟨x₂, e⟩
    obtain ⟨⟨J, f⟩, hstar⟩ := (hφ.star_bijective I).2 ⟨stabilityQuotientObj hφ x₂, e.val⟩
    rw [star_apply] at hstar; obtain ⟨hJ, hfg⟩ := Sigma.mk.inj hstar
    have hx₂ : (stabilityQuotientMap hφ).obj J = x₂ := by
      have hlift : liftEnd hφ I (e.val.toPath.cast rfl rfl) = J := by
        refine liftEnd_eq_of_mapPath hφ (p := f.toPath) hJ ?_
        rw [Path.cast_eq_iff_heq]; exact toPath_heq_of_heq hJ (φ.map f) e.val hfg
      rw [← hlift]; exact e.property I rfl
    have hmk : ∀ {y₁ y₂ : StabilityQuotient hφ} (hy : y₁ = y₂)
        (g₁ : (stabilityQuotientMap hφ).obj I ⟶ y₁) (g₂ : (stabilityQuotientMap hφ).obj I ⟶ y₂),
        HEq g₁.val g₂.val → (⟨y₁, g₁⟩ : Star ((stabilityQuotientMap hφ).obj I)) = ⟨y₂, g₂⟩ := by
      rintro _ _ rfl ⟨_, _⟩ ⟨_, _⟩ hg; cases eq_of_heq hg; rfl
    refine ⟨⟨J, f⟩, ?_⟩; simp only [star_apply]; exact hmk hx₂ _ _ hfg

theorem stabilityQuotientFactor_isRightResolver {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    (stabilityQuotientFactor hφ).IsRightResolver :=
  (stabilityQuotientMap_isRightResolver hφ).of_comp_left
    (by rw [stabilityQuotientFactor_comp hφ]; exact hφ)

theorem stabilityQuotientMap_isSynchronizing {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsSynchronizing (stabilityQuotientMap_isRightResolver hφ) := by
  let π := stabilityQuotientMap hφ; let hπ := stabilityQuotientMap_isRightResolver hφ
  let Δ := stabilityQuotientFactor hφ; let hΔ := stabilityQuotientFactor_isRightResolver hφ
  have hcomp : π ⋙q Δ = φ := stabilityQuotientFactor_comp hφ
  rw [isSynchronizing_iff]; intro I₁ I₂ hobj
  have hrel : StabilityRel hφ I₁ I₂ := Quotient.exact hobj
  refine (stabilityRel_iff hπ I₁ I₂).mpr ⟨hobj, fun {y} u ↦ ?_⟩
  let uW : Path (φ.obj I₁) (Δ.obj y) := (Δ.mapPath u).cast (stabilityQuotientObj_mk hφ I₁) rfl
  obtain ⟨z, vW, hvW⟩ := ((stabilityRel_iff hφ I₁ I₂).mp hrel).2 uW
  refine ⟨(liftPath hΔ y vW).1, (liftPath hΔ y vW).2, ?_⟩
  rw [liftEnd_comp_liftPath_heq hπ hΔ I₁ u vW,
    liftEnd_comp_liftPath_heq hπ hΔ I₂ (u.cast hobj rfl) vW]
  have he1 : liftEnd (hπ.comp hΔ) I₁ ((Δ.mapPath u).comp vW) = liftEnd hφ I₁ (uW.comp vW) :=
    (liftEnd_eq_of_prefunctor_eq (hπ.comp hΔ) hφ hcomp I₁ ((Δ.mapPath u).comp vW)).trans
      (liftEnd_eq_of_heq hφ I₁ rfl ((Path.cast_heq _ rfl _).trans
        (comp_heq_of_heq_left (stabilityQuotientObj_mk hφ I₁) (Path.cast_heq _ rfl _).symm vW)))
  have he2 : liftEnd (hπ.comp hΔ) I₂ ((Δ.mapPath (u.cast hobj rfl)).comp vW) =
      liftEnd hφ I₂ ((uW.cast hrel.obj_eq rfl).comp vW) :=
    (liftEnd_eq_of_prefunctor_eq (hπ.comp hΔ) hφ hcomp I₂ _).trans
      (liftEnd_eq_of_heq hφ I₂ rfl ((Path.cast_heq _ rfl _).trans
        (comp_heq_of_heq_left (stabilityQuotientObj_mk hφ I₂)
          ((heq_of_eq (mapPath_cast_left hobj u)).trans
            ((Path.cast_heq (congrArg Δ.obj hobj) rfl (Δ.mapPath u)).trans
              ((Path.cast_heq (stabilityQuotientObj_mk hφ I₁) rfl (Δ.mapPath u)).symm.trans
                (Path.cast_heq hrel.obj_eq rfl uW).symm))) vW)))
  rw [he1, he2]; exact hvW

/-- Minimality of `StabilityQuotient hφ`: for any right resolver `Δ : StabilityQuotient hφ ⥤q W`
factoring `φ` (`stabilityQuotientMap hφ ⋙q Δ = φ`), `StabilityRel hΔ` is equality. -/
theorem stabilityQuotient_eq_stabilityRel_trivial {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {Δ : StabilityQuotient hφ ⥤q W} (hΔ : Δ.IsRightResolver)
    (hcomp : stabilityQuotientMap hφ ⋙q Δ = φ) (x₁ x₂ : StabilityQuotient hφ) :
    StabilityRel hΔ x₁ x₂ ↔ x₁ = x₂ := by
  let π := stabilityQuotientMap hφ; let hπ := stabilityQuotientMap_isRightResolver hφ
  refine ⟨fun hrel ↦ ?_, fun heq ↦ heq ▸ StabilityRel.refl hΔ x₂⟩
  obtain ⟨I₁, rfl⟩ := Quotient.exists_rep x₁; obtain ⟨I₂, rfl⟩ := Quotient.exists_rep x₂
  apply Quotient.sound
  have ha₁ : φ.obj I₁ = Δ.obj (π.obj I₁) := congrArg (fun f : V ⥤q W ↦ f.obj I₁) hcomp.symm
  have ha₂ : φ.obj I₂ = Δ.obj (π.obj I₂) := congrArg (fun f : V ⥤q W ↦ f.obj I₂) hcomp.symm
  have hobj : φ.obj I₁ = φ.obj I₂ := ha₁.trans ((StabilityRel.obj_eq hrel).trans ha₂.symm)
  refine (stabilityRel_iff hφ I₁ I₂).mpr ⟨hobj, fun {y} u ↦ ?_⟩
  let u' : Path (Δ.obj (π.obj I₁)) y := u.cast ha₁ rfl
  obtain ⟨z, v, hv⟩ := ((stabilityRel_iff hΔ (π.obj I₁) (π.obj I₂)).mp hrel).2 u'
  let J₁ := liftEnd hφ I₁ (u.comp v); let J₂ := liftEnd hφ I₂ ((u.cast hobj rfl).comp v)
  have hπJ : π.obj J₁ = π.obj J₂ := by
    have hJ₁ : π.obj J₁ = liftEnd hΔ (π.obj I₁) (u'.comp v) := by
      dsimp [J₁]; rw [liftEnd_eq_of_prefunctor_eq hφ (hπ.comp hΔ) hcomp.symm I₁ (u.comp v),
        map_obj_liftEnd_comp hπ hΔ]
      exact liftEnd_eq_of_heq hΔ (π.obj I₁) rfl ((Path.cast_heq ha₁ rfl (u.comp v)).trans
        (comp_heq_of_heq_left ha₁ (Path.cast_heq ha₁ rfl u).symm v))
    have hJ₂ : π.obj J₂ =
        liftEnd hΔ (π.obj I₂) ((u'.cast (StabilityRel.obj_eq hrel) rfl).comp v) := by
      dsimp [J₂]; rw [liftEnd_eq_of_prefunctor_eq hφ (hπ.comp hΔ) hcomp.symm I₂ _,
        map_obj_liftEnd_comp hπ hΔ]
      exact liftEnd_eq_of_heq hΔ (π.obj I₂) rfl
        ((Path.cast_heq ha₂ rfl ((u.cast hobj rfl).comp v)).trans
          (comp_heq_of_heq_left ha₂ ((Path.cast_heq hobj rfl u).trans
            ((Path.cast_heq ha₁ rfl u).symm.trans
              (Path.cast_heq (StabilityRel.obj_eq hrel) rfl u').symm)) v))
    exact (hJ₁.trans hv).trans hJ₂.symm
  have hrelJ : StabilityRel hφ J₁ J₂ := Quotient.exact hπJ
  obtain ⟨z₂, v₂, hv₂⟩ := ((stabilityRel_iff hφ J₁ J₂).mp hrelJ).2 Path.nil
  have hz₁ : φ.obj (liftEnd hφ I₁ (u.comp v)) = z := obj_liftEnd hφ I₁ (u.comp v)
  have hz₂ : φ.obj (liftEnd hφ I₂ ((u.cast hobj rfl).comp v)) = z :=
    obj_liftEnd hφ I₂ ((u.cast hobj rfl).comp v)
  let v₂' : Path z z₂ := v₂.cast hz₁ rfl
  refine ⟨z₂, v.comp v₂', ?_⟩
  have hL : liftEnd hφ I₁ (u.comp (v.comp v₂')) = liftEnd hφ J₁ (Path.nil.comp v₂) := by
    rw [← Path.comp_assoc, liftEnd_comp]
    exact liftEnd_eq_of_heq hφ J₁ rfl ((Path.cast_heq hz₁.symm rfl v₂').trans
      ((Path.cast_heq hz₁ rfl v₂).trans (heq_of_eq (Path.nil_comp v₂).symm)))
  have hR : liftEnd hφ I₂ ((u.cast hobj rfl).comp (v.comp v₂')) =
      liftEnd hφ J₂ ((Path.nil.cast hrelJ.obj_eq rfl).comp v₂) := by
    rw [← Path.comp_assoc, liftEnd_comp, nil_cast_comp]
    exact liftEnd_eq_of_heq hφ J₂ rfl ((Path.cast_heq hz₂.symm rfl v₂').trans
      ((Path.cast_heq hz₁ rfl v₂).trans (Path.cast_heq hrelJ.obj_eq rfl v₂).symm))
  rw [hL, hR, hv₂]

/-- **MacDonald's `degMult` theorem**: a composition `φ ⋙q ψ` of right resolvers is
synchronizing iff both `φ` and `ψ` are synchronizing. -/
theorem isSynchronizing_comp_iff {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : φ.IsRightResolver) (hψ : ψ.IsRightResolver) :
    IsSynchronizing (hφ.comp hψ) ↔ IsSynchronizing hφ ∧ IsSynchronizing hψ := by
  constructor
  · intro hsync; rw [isSynchronizing_iff] at hsync
    refine ⟨(isSynchronizing_iff hφ).mpr fun I₁ I₂ hobj ↦ ?_,
        (isSynchronizing_iff hψ).mpr fun J₁ J₂ hobj ↦ ?_⟩
    · refine (stabilityRel_iff hφ I₁ I₂).mpr ⟨hobj, fun {y} u ↦ ?_⟩
      obtain ⟨z, vW, hvW⟩ :=
        ((stabilityRel_iff (hφ.comp hψ) I₁ I₂).mp (hsync I₁ I₂ (congrArg ψ.obj hobj))).2
          (ψ.mapPath u)
      refine ⟨(liftPath hψ y vW).1, (liftPath hψ y vW).2, ?_⟩
      have h_eq : liftEnd (hφ.comp hψ) I₁ ((ψ.mapPath u).comp vW) =
          liftEnd (hφ.comp hψ) I₂ (((ψ.mapPath u).cast (congrArg ψ.obj hobj) rfl).comp vW) := hvW
      rw [liftEnd_comp_liftPath_heq hφ hψ I₁ u vW,
        liftEnd_comp_liftPath_heq hφ hψ I₂ (u.cast hobj rfl) vW, mapPath_cast_left hobj u]
      exact h_eq
    · obtain ⟨I₁, rfl⟩ := hφ.obj_surjective J₁; obtain ⟨I₂, rfl⟩ := hφ.obj_surjective J₂
      refine (stabilityRel_iff hψ (φ.obj I₁) (φ.obj I₂)).mpr ⟨hobj, fun {z} u ↦ ?_⟩
      obtain ⟨z', v, hv⟩ := ((stabilityRel_iff (hφ.comp hψ) I₁ I₂).mp (hsync I₁ I₂ hobj)).2 u
      refine ⟨z', v, ?_⟩
      have hφ_eq := congrArg φ.obj hv
      rw [map_obj_liftEnd_comp hφ hψ, map_obj_liftEnd_comp hφ hψ] at hφ_eq; exact hφ_eq
  · rintro ⟨hsφ, hsψ⟩; rw [isSynchronizing_iff] at hsφ hsψ ⊢
    intro I₁ I₂ hobj
    refine (stabilityRel_iff (hφ.comp hψ) I₁ I₂).mpr ⟨hobj, fun {y} u ↦ ?_⟩
    obtain ⟨z₁, v₁, hv₁⟩ :=
      ((stabilityRel_iff hψ (φ.obj I₁) (φ.obj I₂)).mp (hsψ (φ.obj I₁) (φ.obj I₂) hobj)).2 u
    let J₁ := liftEnd (hφ.comp hψ) I₁ (u.comp v₁)
    let J₂ := liftEnd (hφ.comp hψ) I₂ ((u.cast hobj rfl).comp v₁)
    have hφJ : φ.obj J₁ = φ.obj J₂ := by
      dsimp [J₁, J₂]; rw [map_obj_liftEnd_comp hφ hψ, map_obj_liftEnd_comp hφ hψ]; exact hv₁
    obtain ⟨z₂, q, hq⟩ := ((stabilityRel_iff hφ J₁ J₂).mp (hsφ J₁ J₂ hφJ)).2 Path.nil
    have hz₁ : ψ.obj (φ.obj J₁) = z₁ := obj_liftEnd (hφ.comp hψ) I₁ (u.comp v₁)
    let v₂ : Path z₁ (ψ.obj z₂) := (ψ.mapPath q).cast hz₁ rfl
    refine ⟨ψ.obj z₂, v₁.comp v₂, ?_⟩
    have h1 : liftEnd (hφ.comp hψ) I₁ (u.comp (v₁.comp v₂)) = liftEnd hφ J₁ q := by
      rw [← Path.comp_assoc, liftEnd_comp, liftEnd_comp_prefunctor hφ hψ]
      change liftEnd hφ J₁ (liftPath hψ (φ.obj J₁) (v₂.cast hz₁.symm rfl)).2 = liftEnd hφ J₁ q
      have hcast : v₂.cast hz₁.symm rfl = ψ.mapPath q := by
        rw [Path.cast_eq_iff_heq]; exact Path.cast_heq hz₁ rfl (ψ.mapPath q)
      rw [hcast, liftPath_mapPath]
    have h2 : liftEnd (hφ.comp hψ) I₂ ((u.cast hobj rfl).comp (v₁.comp v₂)) =
        liftEnd hφ J₂ (q.cast hφJ rfl) := by
      rw [← Path.comp_assoc, liftEnd_comp, liftEnd_comp_prefunctor hφ hψ]
      have hz₂ : ψ.obj (φ.obj J₂) = z₁ :=
        obj_liftEnd (hφ.comp hψ) I₂ ((u.cast hobj rfl).comp v₁)
      change liftEnd hφ J₂ (liftPath hψ (φ.obj J₂) (v₂.cast hz₂.symm rfl)).2 =
        liftEnd hφ J₂ (q.cast hφJ rfl)
      have hcast : v₂.cast hz₂.symm rfl = ψ.mapPath (q.cast hφJ rfl) := by
        rw [Path.cast_eq_iff_heq, mapPath_cast_left]
        exact (Path.cast_heq hz₁ rfl (ψ.mapPath q)).trans
          (Path.cast_heq (congrArg ψ.obj hφJ) rfl (ψ.mapPath q)).symm
      rw [hcast, liftPath_mapPath]
    rw [h1, h2]; simpa [nil_cast_comp] using hq

end MacDonald

end Prefunctor

namespace Quiver

section SynchronizingFactor

/-- `IsSynchronizingFactor W V` holds when there is a synchronizing right-resolving `φ : V ⥤q W`.
-/
def IsSynchronizingFactor (W : Type u₁) [Quiver.{v₁} W] (V : Type u₂) [Quiver.{v₂} V] : Prop :=
  Nonempty {φ : V ⥤q W // ∃ hφ : φ.IsRightResolver, Prefunctor.IsSynchronizing hφ}
lemma isSynchronizingFactor_def (W : Type u₁) [Quiver.{v₁} W] (V : Type u₂) [Quiver.{v₂} V] :
    IsSynchronizingFactor W V =
      Nonempty {φ : V ⥤q W // ∃ hφ : φ.IsRightResolver, Prefunctor.IsSynchronizing hφ} :=
  by rfl
@[simp, grind =] theorem isSynchronizingFactor_iff (W : Type u₁) [Quiver.{v₁} W]
    (V : Type u₂) [Quiver.{v₂} V] :
    IsSynchronizingFactor W V ↔
      ∃ (φ : V ⥤q W) (hφ : φ.IsRightResolver), Prefunctor.IsSynchronizing hφ :=
  ⟨fun ⟨φ, hφ, hs⟩ ↦ ⟨φ, hφ, hs⟩, fun ⟨φ, hφ, hs⟩ ↦ ⟨⟨φ, hφ, hs⟩⟩⟩

theorem IsSynchronizingFactor.isRightResolvingFactor {W : Type u₁} [Quiver.{v₁} W]
    {V : Type u₂} [Quiver.{v₂} V] (h : IsSynchronizingFactor W V) :
    IsRightResolvingFactor W V := by obtain ⟨φ, hφ, _⟩ := h; exact ⟨⟨φ, hφ⟩⟩
theorem IsSynchronizingFactor.refl (V : Type u) [Quiver.{v} V] : IsSynchronizingFactor V V :=
  ⟨⟨𝟭q V, Prefunctor.IsRightResolver.id V, Prefunctor.IsSynchronizing.id V⟩⟩
theorem IsSynchronizingFactor.trans {U : Type u₁} [Quiver.{v₁} U]
    {V : Type u₂} [Quiver.{v₂} V] {W : Type u₃} [Quiver.{v₃} W]
    (hUV : IsSynchronizingFactor U V) (hVW : IsSynchronizingFactor V W) :
    IsSynchronizingFactor U W := by
  obtain ⟨φ, hφ, hsφ⟩ := hUV; obtain ⟨ψ, hψ, hsψ⟩ := hVW
  exact ⟨⟨ψ ⋙q φ, hψ.comp hφ, (Prefunctor.isSynchronizing_comp_iff hψ hφ).mpr ⟨hsψ, hsφ⟩⟩⟩
theorem IsSynchronizingFactor.antisymm {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] [Finite V] [Finite W]
    (h₁ : IsSynchronizingFactor W V) (h₂ : IsSynchronizingFactor V W) :
    Nonempty (Quiver.Equiv V W) := h₁.isRightResolvingFactor.antisymm h₂.isRightResolvingFactor
theorem Equiv.isSynchronizingFactor {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] (e : Quiver.Equiv V W) : IsSynchronizingFactor W V :=
  ⟨⟨e.toPrefunctor, e.toPrefunctor_isIso.isRightResolver,
    Prefunctor.IsSynchronizing.of_isIso e.toPrefunctor_isIso⟩⟩
theorem IsSynchronizingFactor.congr_left {W : Type u₁} [Quiver.{v₁} W]
    {W' : Type u₂} [Quiver.{v₂} W'] {V : Type u₃} [Quiver.{v₃} V] (e : Quiver.Equiv W W') :
    IsSynchronizingFactor W V ↔ IsSynchronizingFactor W' V :=
  ⟨fun h ↦ e.isSynchronizingFactor.trans h, fun h ↦ e.symm.isSynchronizingFactor.trans h⟩
theorem IsSynchronizingFactor.congr_right {W : Type u₁} [Quiver.{v₁} W]
    {V : Type u₂} [Quiver.{v₂} V] {V' : Type u₃} [Quiver.{v₃} V'] (e : Quiver.Equiv V V') :
    IsSynchronizingFactor W V ↔ IsSynchronizingFactor W V' :=
  ⟨fun h ↦ h.trans e.symm.isSynchronizingFactor, fun h ↦ h.trans e.isSynchronizingFactor⟩

end SynchronizingFactor

section Examples

/-- Two-vertex complete directed quiver modeling a two-state reset automaton over `Fin 2`. -/
inductive TwoResetVertex : Type | zero | one deriving DecidableEq
instance instQuiverTwoResetVertex : Quiver.{0} TwoResetVertex where Hom _ _ := Unit
instance instFiniteTwoResetVertex : Finite TwoResetVertex :=
  Finite.of_equiv Bool ⟨fun b ↦ if b then .one else .zero,
    fun | .zero => false | .one => true,
    fun b ↦ by cases b <;> rfl, fun v ↦ by cases v <;> rfl⟩

/-- Canonical synchronizing right-resolving morphism `TwoResetVertex ⥤q SingleObj (Fin 2)`. -/
def twoResetPrefunctor : TwoResetVertex ⥤q SingleObj (Fin 2) where
  obj _ := SingleObj.star (Fin 2)
  map {_ y} _ := SingleObj.toHom (match y with | .zero => 0 | .one => 1)
@[simp] theorem twoResetPrefunctor_obj (u : TwoResetVertex) :
    twoResetPrefunctor.obj u = SingleObj.star (Fin 2) := rfl
@[simp] theorem twoResetPrefunctor_map {u v : TwoResetVertex} (f : u ⟶ v) :
    twoResetPrefunctor.map f = SingleObj.toHom (match v with | .zero => 0 | .one => 1) := by rfl

theorem twoResetPrefunctor_isRightResolver : twoResetPrefunctor.IsRightResolver := by
  rw [Prefunctor.isRightResolver_iff]
  refine ⟨fun _ ↦ ⟨.zero, SingleObj.ext⟩, fun u ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨y₁, ⟨⟩⟩ ⟨y₂, ⟨⟩⟩ hstar
    simp only [Prefunctor.star_apply, Sigma.mk.inj_iff, twoResetPrefunctor_map] at hstar
    have h2 := eq_of_heq hstar.2
    cases y₁ <;> cases y₂ <;> first
      | rfl
      | (have h01 : (0 : Fin 2) = 1 := h2; exact absurd h01 Fin.zero_ne_one)
      | (have h10 : (1 : Fin 2) = 0 := h2; exact absurd h10.symm Fin.zero_ne_one)
  · rintro ⟨x, ⟨n, hn⟩⟩; obtain rfl : x = SingleObj.star (Fin 2) := SingleObj.ext
    rcases n with _ | m
    · exact ⟨⟨.zero, ()⟩, rfl⟩
    · have hm : m = 0 := by omega
      subst hm; exact ⟨⟨.one, ()⟩, rfl⟩

theorem twoResetPrefunctor_isSynchronizing :
    Prefunctor.IsSynchronizing twoResetPrefunctor_isRightResolver := by
  rw [Prefunctor.isSynchronizing_iff]; intro I₁ I₂ hobj
  refine (Prefunctor.stabilityRel_iff twoResetPrefunctor_isRightResolver I₁ I₂).mpr
    ⟨hobj, fun {y} u ↦ ?_⟩
  obtain rfl : y = SingleObj.star (Fin 2) := SingleObj.ext
  let e : SingleObj.star (Fin 2) ⟶ SingleObj.star (Fin 2) := SingleObj.toHom (0 : Fin 2)
  refine ⟨SingleObj.star (Fin 2), e.toPath, ?_⟩
  rw [Prefunctor.liftEnd_comp, Prefunctor.liftEnd_comp]
  have hzero : ∀ J : TwoResetVertex,
      Prefunctor.liftEnd twoResetPrefunctor_isRightResolver J
        (e.toPath.cast (by simp) rfl) = .zero := fun J ↦
    Prefunctor.liftEnd_eq_of_mapPath twoResetPrefunctor_isRightResolver
      (p := Quiver.Hom.toPath (V := TwoResetVertex) (a := J) (b := .zero) ()) SingleObj.ext
      (by rw [Prefunctor.mapPath_toPath]; simp [e])
  simpa using (hzero _).trans (hzero _).symm

theorem twoResetPrefunctor_not_isLeftResolver : ¬ twoResetPrefunctor.IsLeftResolver := by
  intro hleft
  have hc : twoResetPrefunctor.costar TwoResetVertex.zero
      ⟨TwoResetVertex.zero, (() : TwoResetVertex.zero ⟶ .zero)⟩ =
      twoResetPrefunctor.costar TwoResetVertex.zero
        ⟨TwoResetVertex.one, (() : TwoResetVertex.one ⟶ .zero)⟩ := by
    simp [Prefunctor.costar_apply]
  exact absurd (congrArg Sigma.fst ((hleft.costar_bijective TwoResetVertex.zero).1 hc)) (by decide)

theorem isStronglyConnected_twoResetVertex : IsStronglyConnected TwoResetVertex :=
  fun u v ↦ ⟨Quiver.Hom.toPath (V := TwoResetVertex) (a := u) (b := v) ()⟩
theorem hasConstantOutDegree_twoResetVertex : HasConstantOutDegree TwoResetVertex 2 :=
  (twoResetPrefunctor_isRightResolver.hasConstantOutDegree_iff 2).mpr
    (hasConstantOutDegree_singleObj_fin 2)
theorem isAperiodic_twoResetVertex : IsAperiodic TwoResetVertex :=
  isAperiodic_of_one_mem_cycleLengths ⟨Nat.one_pos, TwoResetVertex.zero,
    Quiver.Hom.toPath (V := TwoResetVertex) (a := TwoResetVertex.zero)
      (b := TwoResetVertex.zero) (), rfl⟩

/-- Two-vertex directed 2-cycle quiver, a bi-resolving double cover of `SingleObj (Fin 1)` of
period `2`. -/
inductive TwoCycleVertex : Type | zero | one deriving DecidableEq
/-- Arrow type family of `TwoCycleVertex`: unique arrows between `.zero` and `.one`. -/
@[expose] def TwoCycleHom : TwoCycleVertex → TwoCycleVertex → Type
  | .zero, .one => Unit
  | .one, .zero => Unit
  | _, _ => _root_.Empty
instance instQuiverTwoCycleVertex : Quiver.{0} TwoCycleVertex where Hom := TwoCycleHom
instance instFiniteTwoCycleVertex : Finite TwoCycleVertex :=
  Finite.of_equiv Bool ⟨fun b ↦ if b then .one else .zero,
    fun | .zero => false | .one => true,
    fun b ↦ by cases b <;> rfl, fun v ↦ by cases v <;> rfl⟩

/-- Double cover prefunctor `TwoCycleVertex ⥤q SingleObj (Fin 1)`. -/
def twoCyclePrefunctor : TwoCycleVertex ⥤q SingleObj (Fin 1) where
  obj _ := SingleObj.star (Fin 1)
  map _ := SingleObj.toHom 0
@[simp] theorem twoCyclePrefunctor_obj (u : TwoCycleVertex) :
    twoCyclePrefunctor.obj u = SingleObj.star (Fin 1) := rfl
@[simp] theorem twoCyclePrefunctor_map {u v : TwoCycleVertex} (f : u ⟶ v) :
    twoCyclePrefunctor.map f = SingleObj.toHom 0 := by rfl

theorem twoCyclePrefunctor_isBiResolver : twoCyclePrefunctor.IsBiResolver := by
  rw [Prefunctor.isBiResolver_iff, Prefunctor.isRightResolver_iff, Prefunctor.isLeftResolver_iff]
  have hsurj : Function.Surjective twoCyclePrefunctor.obj := fun _ ↦ ⟨.zero, SingleObj.ext⟩
  refine ⟨⟨hsurj, fun u ↦ ⟨?_, ?_⟩⟩, ⟨hsurj, fun v ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨y₁, f₁⟩ ⟨y₂, f₂⟩ _
    cases u <;> cases y₁ <;> cases y₂ <;> first | exact f₁.elim | exact f₂.elim | rfl
  · rintro ⟨x, g⟩; obtain rfl : x = SingleObj.star (Fin 1) := SingleObj.ext
    have hg : g = SingleObj.toHom 0 := Subsingleton.elim (α := Fin 1) g 0; subst hg
    cases u <;> [exact ⟨⟨.one, ()⟩, rfl⟩; exact ⟨⟨.zero, ()⟩, rfl⟩]
  · rintro ⟨x₁, f₁⟩ ⟨x₂, f₂⟩ _
    cases v <;> cases x₁ <;> cases x₂ <;> first | exact f₁.elim | exact f₂.elim | rfl
  · rintro ⟨x, g⟩; obtain rfl : x = SingleObj.star (Fin 1) := SingleObj.ext
    have hg : g = SingleObj.toHom 0 := Subsingleton.elim (α := Fin 1) g 0; subst hg
    cases v <;> [exact ⟨⟨.one, ()⟩, rfl⟩; exact ⟨⟨.zero, ()⟩, rfl⟩]

private lemma twoCycle_step (u : TwoCycleVertex) {y : SingleObj (Fin 1)}
    (e : twoCyclePrefunctor.obj u ⟶ y) :
    Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver u e.toPath =
      match u with | .zero => .one | .one => .zero := by
  obtain rfl : y = SingleObj.star (Fin 1) := SingleObj.ext
  have he : e = SingleObj.toHom 0 := Subsingleton.elim (α := Fin 1) e 0; subst he; cases u
  · exact Prefunctor.liftEnd_eq_of_mapPath _
      (p := Quiver.Hom.toPath (V := TwoCycleVertex) (a := .zero) (b := .one)
        (() : TwoCycleVertex.zero ⟶ .one)) rfl rfl
  · exact Prefunctor.liftEnd_eq_of_mapPath _
      (p := Quiver.Hom.toPath (V := TwoCycleVertex) (a := .one) (b := .zero)
        (() : TwoCycleVertex.one ⟶ .zero)) rfl rfl

private lemma twoCycle_liftEnd_ne :
    ∀ {y : SingleObj (Fin 1)} (v : Path (SingleObj.star (Fin 1)) y),
      Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver .zero v ≠
        Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver .one v
  | _, .nil => by simp
  | _, .cons v e => by
    have ih := twoCycle_liftEnd_ne v
    rw [Prefunctor.liftEnd_cons, Prefunctor.liftEnd_cons, twoCycle_step, twoCycle_step]
    cases ha : Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver .zero v <;>
      cases hb : Prefunctor.liftEnd twoCyclePrefunctor_isBiResolver.isRightResolver .one v <;>
      simp_all

theorem twoCyclePrefunctor_not_isSynchronizing :
    ¬ Prefunctor.IsSynchronizing twoCyclePrefunctor_isBiResolver.isRightResolver := by
  intro hsync
  obtain ⟨z, v, hv⟩ := ((Prefunctor.stabilityRel_iff _
      TwoCycleVertex.zero TwoCycleVertex.one).mp
    ((Prefunctor.isSynchronizing_iff _).mp hsync .zero .one rfl)).2 Path.nil
  simp only [Path.nil_comp, Path.cast_rfl_rfl] at hv; exact twoCycle_liftEnd_ne v hv

theorem isStronglyConnected_twoCycleVertex : IsStronglyConnected TwoCycleVertex := fun u v ↦ by
  cases u <;> cases v
  · exact ⟨Path.nil⟩
  · exact ⟨Quiver.Hom.toPath (V := TwoCycleVertex) (a := .zero) (b := .one) ()⟩
  · exact ⟨Quiver.Hom.toPath (V := TwoCycleVertex) (a := .one) (b := .zero) ()⟩
  · exact ⟨Path.nil⟩
theorem hasConstantOutDegree_twoCycleVertex : HasConstantOutDegree TwoCycleVertex 1 :=
  (twoCyclePrefunctor_isBiResolver.isRightResolver.hasConstantOutDegree_iff 1).mpr
    (hasConstantOutDegree_singleObj_fin 1)

private lemma twoCycle_path_length_mod_two :
    ∀ {a b : TwoCycleVertex} (p : Path a b), p.length % 2 = if a = b then 0 else 1
  | _, _, .nil => by simp
  | a, c, .cons (b := b) p e => by
    have ih := twoCycle_path_length_mod_two p
    cases a <;> cases b <;> cases c <;> first | exact e.elim | (simp at ih ⊢; omega)

theorem period_twoCycleVertex : period TwoCycleVertex = 2 := by
  let c : Path TwoCycleVertex.zero TwoCycleVertex.zero :=
    (Quiver.Hom.toPath (V := TwoCycleVertex) (a := .zero) (b := .one) ()).cons
      (() : TwoCycleVertex.one ⟶ .zero)
  refine Nat.dvd_antisymm (period_dvd ⟨by decide, TwoCycleVertex.zero, c, rfl⟩)
    (dvd_period_iff.mpr fun _ ⟨_, _, p, hp⟩ ↦ by
      have hmod := twoCycle_path_length_mod_two p; simp only [↓reduceIte] at hmod
      exact hp ▸ Nat.dvd_of_mod_eq_zero hmod)

end Examples

end Quiver
