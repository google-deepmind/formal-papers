/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import PaperLib.Computability.Automata.GreensRelations

import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Tactic.FinCases

/-!
# Varieties of Finite Semigroups and Monoids, Local Varieties, and Hierarchy

Under standard Lean axioms, this module formalizes pseudovarieties ("varieties") of finite
non-empty semigroups and finite monoids, the local semigroup variety operator `LV`, and the strict
inclusion chain `I < J < DA < A < M` (Eilenberg, 1976; Pin, 1986; Tilson, 1987):

1. **Complete lattices of varieties (`PaperLib.SemigroupVariety`, `PaperLib.MonoidVariety`)**:
   isomorphism-invariant classes of finite non-empty semigroups and finite monoids closed under
   division and finite direct products, with universe-polymorphic membership `Contains`.
2. **Standard equational varieties (`MonoidVariety.trivial`, `comm`, `jTrivial`, `da`, `aperiodic`,
   `all`)**: closed under `MonoidDivides` and finite products, forming the strict hierarchy
   `trivial < jTrivial < da < aperiodic < all`.
3. **Local semigroup variety (`MonoidVariety.localSemigroupVariety`)**: for any monoid variety `V`,
   the class `LV` of finite non-empty semigroups `S` whose local monoids `e S e` lie in `V` is a
   variety of finite semigroups.

## Main definitions

* `PaperLib.FinCarrier`: algebra-free finite carrier of cardinality `n`.
* `PaperLib.SemigroupVariety`, `PaperLib.MonoidVariety`: varieties of finite non-empty semigroups
  and finite monoids, equipped with `CompleteLattice` instances and `Contains`.
* `PaperLib.MonoidVariety.trivial`, `PaperLib.MonoidVariety.comm`,
  `PaperLib.MonoidVariety.jTrivial`, `PaperLib.MonoidVariety.da`,
  `PaperLib.MonoidVariety.aperiodic`, `PaperLib.MonoidVariety.all`: standard varieties of finite
  monoids.
* `PaperLib.MonoidVariety.IsLocally`, `PaperLib.MonoidVariety.localSemigroupVariety`: the local
  semigroup variety `LV`.

## Main results

* `PaperLib.MonoidVariety.contains_pi`: closure of `V.Contains` under arbitrary finite indexed
  products.
* `PaperLib.MonoidVariety.contains_localSemigroupVariety_iff`: `S ∈ LV` iff `e S e ∈ V` for every
  idempotent `e : S`.
* `PaperLib.MonoidVariety.trivial_lt_jTrivial`, `PaperLib.MonoidVariety.jTrivial_lt_da`,
  `PaperLib.MonoidVariety.da_lt_aperiodic`, `PaperLib.MonoidVariety.aperiodic_lt_all`: strict
  inclusions `I < J < DA < A < M`.

## References

* S. Eilenberg, *Automata, Languages, and Machines*, Vol. B, Academic Press, 1976.
* J.-É. Pin, *Varieties of Formal Languages*, Plenum Press, 1986, ISBN 978-0-306-42294-2.
* B. Tilson, *Categories as algebra: an essential ingredient in the theory of monoids*, Journal of
  Pure and Applied Algebra **48** (1987), 83–198, `doi:10.1016/0022-4049(87)90108-3`.
* Nathan Grosshans, Pierre McKenzie, Luc Segoufin, *Tameness and the power of programs over
  monoids in DA*, arXiv:2101.07495 (2022) (source licensed under CC BY 4.0).

## Tags

semigroup variety, monoid variety, local variety, pseudovariety, aperiodic monoid, DA
-/

public section

namespace PaperLib

/-! ### 1. Algebra-Free Finite Carrier and Semigroup Varieties -/

/-- Algebra-free finite carrier of cardinality `n`, used to index isomorphism classes of finite
semigroups and monoids without colliding with `Fin.instMul`. -/
@[ext]
structure FinCarrier (n : ℕ) where
  /-- Underlying `Fin n` index. -/
  val : Fin n
  deriving DecidableEq

namespace FinCarrier

/-- Canonical bijection `FinCarrier n ≃ Fin n`. -/
@[expose]
def equivFin (n : ℕ) : FinCarrier n ≃ Fin n where
  toFun := FinCarrier.val
  invFun := FinCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFinite (n : ℕ) : Finite (FinCarrier n) :=
  Finite.of_equiv (Fin n) (equivFin n).symm

instance instFintype (n : ℕ) : Fintype (FinCarrier n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

instance instUniqueOne : Unique (FinCarrier 1) where
  default := ⟨0⟩
  uniq x := FinCarrier.ext (Subsingleton.elim x.val 0)

instance instNonemptySucc (n : ℕ) : Nonempty (FinCarrier (n + 1)) :=
  ⟨⟨0⟩⟩

end FinCarrier

/-- A **variety of finite semigroups** (pseudovariety): a non-empty isomorphism-invariant class of
finite non-empty semigroups closed under semigroup division and binary Cartesian products. -/
@[ext]
structure SemigroupVariety where
  /-- Underlying set of finite non-empty semigroups carried on `FinCarrier (n + 1)`. -/
  carrier : Set (Σ n : ℕ, Semigroup (FinCarrier (n + 1)))
  /-- Every variety is non-empty, hence contains the 1-element semigroup on `FinCarrier 1`. -/
  unit_mem : ∀ (inst : Semigroup (FinCarrier 1)), ⟨0, inst⟩ ∈ carrier
  /-- Closure under semigroup division. -/
  div_closed :
    ∀ {m n : ℕ} (instM : Semigroup (FinCarrier (m + 1))) (instN : Semigroup (FinCarrier (n + 1))),
      ⟨n, instN⟩ ∈ carrier →
        @SemigroupDivides (FinCarrier (m + 1)) (FinCarrier (n + 1)) instM instN →
        ⟨m, instM⟩ ∈ carrier
  /-- Closure under binary direct products (and division). -/
  prod_closed :
    ∀ {m n p : ℕ} (instM : Semigroup (FinCarrier (m + 1)))
      (instN : Semigroup (FinCarrier (n + 1))) (instP : Semigroup (FinCarrier (p + 1))),
      ⟨m, instM⟩ ∈ carrier → ⟨n, instN⟩ ∈ carrier →
        @SemigroupDivides (FinCarrier (p + 1)) (FinCarrier (m + 1) × FinCarrier (n + 1)) instP
          (@Prod.instSemigroup _ _ instM instN) → ⟨p, instP⟩ ∈ carrier

namespace SemigroupVariety

/-- Membership predicate on `FinCarrier (n + 1)`. -/
@[expose]
def memFin (V : SemigroupVariety) (n : ℕ) (inst : Semigroup (FinCarrier (n + 1))) : Prop :=
  ⟨n, inst⟩ ∈ V.carrier

/-- Universe-polymorphic membership `S ∈ V` for any finite non-empty semigroup `S`. -/
@[expose]
def Contains (V : SemigroupVariety) (S : Type*) [Semigroup S] : Prop :=
  ∃ (n : ℕ) (inst : Semigroup (FinCarrier (n + 1))),
    V.memFin n inst ∧ @SemigroupDivides S (FinCarrier (n + 1)) _ inst

/-- On `FinCarrier (n + 1)`, `V.Contains` agrees with `V.memFin`. -/
theorem contains_fin_iff (V : SemigroupVariety) (n : ℕ) (inst : Semigroup (FinCarrier (n + 1))) :
    @Contains V (FinCarrier (n + 1)) inst ↔ V.memFin n inst :=
  ⟨fun ⟨_, inst', hmem, hdiv⟩ ↦ V.div_closed inst inst' hmem hdiv,
    fun h ↦ ⟨n, inst, h, @SemigroupDivides.refl (FinCarrier (n + 1)) inst⟩⟩

/-- `V.Contains` is closed under `SemigroupDivides`. -/
theorem contains_of_divides (V : SemigroupVariety) {S T : Type*} [Semigroup S] [Semigroup T]
    (hT : V.Contains T) (hdiv : SemigroupDivides S T) : V.Contains S := by
  rcases hT with ⟨n, inst, hmem, hTn⟩
  exact ⟨n, inst, hmem, @SemigroupDivides.trans S T (FinCarrier (n + 1)) _ _ inst hdiv hTn⟩

/-- `V.Contains` is closed under binary products of semigroups. -/
theorem contains_prod (V : SemigroupVariety) {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : V.Contains S) (hT : V.Contains T) : V.Contains (S × T) := by
  classical
  rcases hS with ⟨m, instM, hm, hSm⟩
  rcases hT with ⟨n, instN, hn, hTn⟩
  let _ : Semigroup (FinCarrier (m + 1)) := instM
  let _ : Semigroup (FinCarrier (n + 1)) := instN
  let p := Fintype.card (FinCarrier (m + 1) × FinCarrier (n + 1)) - 1
  have hpos : 0 < Fintype.card (FinCarrier (m + 1) × FinCarrier (n + 1)) := Fintype.card_pos
  have hp : p + 1 = Fintype.card (FinCarrier (m + 1) × FinCarrier (n + 1)) :=
    Nat.sub_add_cancel hpos
  let e : FinCarrier (p + 1) ≃ FinCarrier (m + 1) × FinCarrier (n + 1) :=
    ((FinCarrier.equivFin (p + 1)).trans (finCongr hp)).trans
      (Fintype.equivFin (FinCarrier (m + 1) × FinCarrier (n + 1))).symm
  let instP : Semigroup (FinCarrier (p + 1)) := e.semigroup
  let _ : Semigroup (FinCarrier (p + 1)) := instP
  let hequiv : FinCarrier (p + 1) ≃* FinCarrier (m + 1) × FinCarrier (n + 1) :=
    { e with map_mul' := fun _ _ ↦ e.apply_symm_apply _ }
  have hmemP : V.memFin p instP :=
    V.prod_closed instM instN instP hm hn (SemigroupDivides.of_mulEquiv hequiv)
  exact ⟨p, instP, hmemP,
    SemigroupDivides.trans (SemigroupDivides.prodMap hSm hTn)
      (SemigroupDivides.of_mulEquiv hequiv.symm)⟩

instance instPartialOrder : PartialOrder SemigroupVariety where
  le V W := V.carrier ⊆ W.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := SemigroupVariety.ext (Set.Subset.antisymm h₁ h₂)

instance instInfSet : InfSet SemigroupVariety where
  sInf S :=
    { carrier := {x | ∀ V ∈ S, x ∈ V.carrier}
      unit_mem := fun inst V _ ↦ V.unit_mem inst
      div_closed := fun instM instN h hdiv V hV ↦ V.div_closed instM instN (h V hV) hdiv
      prod_closed := fun instM instN instP hm hn hdiv V hV ↦
        V.prod_closed instM instN instP (hm V hV) (hn V hV) hdiv }

/-- The variety of all finite non-empty semigroups. -/
def all : SemigroupVariety where
  carrier := Set.univ
  unit_mem _ := trivial
  div_closed _ _ _ _ := trivial
  prod_closed _ _ _ _ _ _ := trivial

instance instCompleteLattice : CompleteLattice SemigroupVariety :=
  completeLatticeOfInf SemigroupVariety fun _ ↦
    ⟨fun _ hV _ h ↦ h _ hV, fun _ hW _ h _ hV ↦ hW hV h⟩

end SemigroupVariety

/-! ### 2. Varieties of Finite Monoids -/

/-- A **variety of finite monoids** (pseudovariety): a non-empty isomorphism-invariant class of
finite monoids closed under monoid division and binary Cartesian products. -/
@[ext]
structure MonoidVariety where
  /-- Underlying set of finite monoids carried on `FinCarrier n`. -/
  carrier : Set (Σ n : ℕ, Monoid (FinCarrier n))
  /-- Every variety is non-empty, hence contains the trivial 1-element monoid on `FinCarrier 1`. -/
  unit_mem : ∀ (inst : Monoid (FinCarrier 1)), ⟨1, inst⟩ ∈ carrier
  /-- Closure under monoid division. -/
  div_closed : ∀ {m n : ℕ} (instM : Monoid (FinCarrier m)) (instN : Monoid (FinCarrier n)),
    ⟨n, instN⟩ ∈ carrier → @MonoidDivides (FinCarrier m) (FinCarrier n) instM instN →
      ⟨m, instM⟩ ∈ carrier
  /-- Closure under binary direct products (and division). -/
  prod_closed : ∀ {m n p : ℕ} (instM : Monoid (FinCarrier m)) (instN : Monoid (FinCarrier n))
    (instP : Monoid (FinCarrier p)),
    ⟨m, instM⟩ ∈ carrier → ⟨n, instN⟩ ∈ carrier →
      @MonoidDivides (FinCarrier p) (FinCarrier m × FinCarrier n) instP
        (@Prod.instMonoid _ _ instM instN) → ⟨p, instP⟩ ∈ carrier

namespace MonoidVariety

/-- Membership predicate on `FinCarrier n`. -/
@[expose]
def memFin (V : MonoidVariety) (n : ℕ) (inst : Monoid (FinCarrier n)) : Prop :=
  ⟨n, inst⟩ ∈ V.carrier

/-- Universe-polymorphic membership `M ∈ V` for any finite monoid `M`. -/
def Contains (V : MonoidVariety) (M : Type*) [Monoid M] : Prop :=
  ∃ (n : ℕ) (inst : Monoid (FinCarrier n)),
    V.memFin n inst ∧ @MonoidDivides M (FinCarrier n) _ inst

/-- On `FinCarrier n`, `V.Contains` agrees with `V.memFin`. -/
theorem contains_fin_iff (V : MonoidVariety) (n : ℕ) (inst : Monoid (FinCarrier n)) :
    @Contains V (FinCarrier n) inst ↔ V.memFin n inst :=
  ⟨fun ⟨_, inst', hmem, hdiv⟩ ↦ V.div_closed inst inst' hmem hdiv,
    fun h ↦ ⟨n, inst, h, @MonoidDivides.refl (FinCarrier n) inst⟩⟩

/-- Any finite monoid `M` is isomorphic to `(FinCarrier n, inst)` for a transported `Monoid`
instance. -/
theorem exists_fin_mulEquiv (M : Type*) [Monoid M] [Finite M] :
    ∃ (n : ℕ) (inst : Monoid (FinCarrier n)),
      Nonempty (@MulEquiv (FinCarrier n) M inst.toMul _) := by
  classical
  let _ : Fintype M := Fintype.ofFinite M
  let n := Fintype.card M
  let e : FinCarrier n ≃ M := (FinCarrier.equivFin n).trans (Fintype.equivFin M).symm
  let inst : Monoid (FinCarrier n) := e.monoid
  let _ : Monoid (FinCarrier n) := inst
  let hequiv : FinCarrier n ≃* M := { e with map_mul' := fun _ _ ↦ e.apply_symm_apply _ }
  exact ⟨n, inst, ⟨hequiv⟩⟩

@[instance_reducible]
private def trivialOneMonoid : Monoid (FinCarrier 1) where
  mul _ _ := ⟨0⟩
  one := ⟨0⟩
  mul_assoc _ _ _ := rfl
  one_mul x := Subsingleton.elim _ x
  mul_one x := Subsingleton.elim _ x

/-- Every variety of finite monoids contains every subsingleton monoid. -/
theorem contains_of_subsingleton (V : MonoidVariety) (M : Type*) [Monoid M] [Subsingleton M] :
    V.Contains M := by
  let _ : Monoid (FinCarrier 1) := trivialOneMonoid
  exact ⟨1, trivialOneMonoid, V.unit_mem trivialOneMonoid,
    MonoidDivides.of_subsingleton (FinCarrier 1)⟩

/-- `V.Contains` is closed under `MonoidDivides`. -/
theorem contains_of_divides (V : MonoidVariety) {M N : Type*} [Monoid M] [Monoid N]
    (hN : V.Contains N) (hdiv : MonoidDivides M N) : V.Contains M := by
  rcases hN with ⟨n, inst, hmem, hNn⟩
  exact ⟨n, inst, hmem, @MonoidDivides.trans M N (FinCarrier n) _ _ inst hdiv hNn⟩

/-- `V.Contains` is closed under binary direct products `M × N`. -/
theorem contains_prod (V : MonoidVariety) {M N : Type*} [Monoid M] [Monoid N]
    (hM : V.Contains M) (hN : V.Contains N) : V.Contains (M × N) := by
  classical
  rcases hM with ⟨m, instM, hm, hMm⟩
  rcases hN with ⟨n, instN, hn, hNn⟩
  let _ : Monoid (FinCarrier m) := instM
  let _ : Monoid (FinCarrier n) := instN
  let p := Fintype.card (FinCarrier m × FinCarrier n)
  let e : FinCarrier p ≃ FinCarrier m × FinCarrier n :=
    (FinCarrier.equivFin p).trans (Fintype.equivFin (FinCarrier m × FinCarrier n)).symm
  let instP : Monoid (FinCarrier p) := e.monoid
  let _ : Monoid (FinCarrier p) := instP
  let hequiv : FinCarrier p ≃* FinCarrier m × FinCarrier n :=
    { e with map_mul' := fun _ _ ↦ e.apply_symm_apply _ }
  have hmemP : V.memFin p instP :=
    V.prod_closed instM instN instP hm hn (MonoidDivides.of_mulEquiv hequiv)
  exact ⟨p, instP, hmemP,
    MonoidDivides.trans (MonoidDivides.prodMap hMm hNn) (MonoidDivides.of_mulEquiv hequiv.symm)⟩

/-- `V.Contains` is closed under arbitrary finite indexed products `∀ i : ι, M i`. -/
theorem contains_pi (V : MonoidVariety) {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, Monoid (M i)] (h : ∀ i, V.Contains (M i)) : V.Contains (∀ i, M i) := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, V.Contains (∀ i : s, M i.val) by
    have huniv := this Finset.univ
    let e : (∀ i : (Finset.univ : Finset ι), M i.val) ≃* ∀ i : ι, M i :=
      { toFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
        invFun := fun f i ↦ f i.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact V.contains_of_divides huniv (MonoidDivides.of_mulEquiv e.symm)
  intro s
  induction s using Finset.induction_on with
  | empty => exact V.contains_of_subsingleton _
  | @insert a s ha ih =>
    have hprod : V.Contains (M a × ∀ i : ↥s, M i.val) := V.contains_prod (h a) ih
    let e : (∀ i : ↥(insert a s), M i.val) ≃* M a × ∀ i : ↥s, M i.val :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ f ⟨i.val, Finset.mem_insert_of_mem i.property⟩)
        invFun := fun p i ↦
          if hia : i.val = a then cast (congrArg M hia.symm) p.1
          else p.2 ⟨i.val, (Finset.mem_insert.mp i.property).resolve_left hia⟩
        left_inv := fun f ↦ funext fun ⟨val, hmem⟩ ↦ by
          dsimp only
          split_ifs with hia
          · subst hia; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦ Prod.ext
          (by simp)
          (funext fun i ↦ by
            have hne : i.val ≠ a := fun hEq ↦ ha (hEq ▸ i.property)
            simp [hne])
        map_mul' := fun _ _ ↦ rfl }
    exact V.contains_of_divides hprod (MonoidDivides.of_mulEquiv e)

instance instPartialOrder : PartialOrder MonoidVariety where
  le V W := V.carrier ⊆ W.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h₁ h₂ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := MonoidVariety.ext (Set.Subset.antisymm h₁ h₂)

/-- Monotonicity of `Contains` with respect to variety inclusion `V ≤ W`. -/
theorem contains_mono {V W : MonoidVariety} (h : V ≤ W) {M : Type*} [Monoid M]
    (hM : V.Contains M) : W.Contains M := by
  rcases hM with ⟨n, inst, hmem, hdiv⟩
  exact ⟨n, inst, h hmem, hdiv⟩

/-- Criterion for `V ≤ W` via `Contains` on `Type 0` finite monoids. -/
theorem le_of_contains {V W : MonoidVariety}
    (h : ∀ (M : Type) [Monoid M] [Finite M], V.Contains M → W.Contains M) : V ≤ W := by
  rintro ⟨n, inst⟩ hmem
  exact (W.contains_fin_iff n inst).mp
    (@h (FinCarrier n) inst inferInstance ((V.contains_fin_iff n inst).mpr hmem))

instance instInfSet : InfSet MonoidVariety where
  sInf S :=
    { carrier := {x | ∀ V ∈ S, x ∈ V.carrier}
      unit_mem := fun inst V _ ↦ V.unit_mem inst
      div_closed := fun instM instN h hdiv V hV ↦ V.div_closed instM instN (h V hV) hdiv
      prod_closed := fun instM instN instP hm hn hdiv V hV ↦
        V.prod_closed instM instN instP (hm V hV) (hn V hV) hdiv }

instance instCompleteLattice : CompleteLattice MonoidVariety :=
  completeLatticeOfInf MonoidVariety fun _ ↦
    ⟨fun _ hV _ h ↦ h _ hV, fun _ hW _ h _ hV ↦ hW hV h⟩

@[simp]
theorem memFin_sInf (S : Set MonoidVariety) (n : ℕ) (inst : Monoid (FinCarrier n)) :
    (sInf S).memFin n inst ↔ ∀ V ∈ S, V.memFin n inst :=
  Iff.rfl

/-- Constructor for a variety of finite monoids from an isomorphism/division/product-closed
predicate `P : ∀ (M : Type) [Monoid M] [Finite M], Prop`. -/
def ofPred (P : ∀ (M : Type) [Monoid M] [Finite M], Prop)
    (hunit : P Unit)
    (hdiv : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N],
      P N → MonoidDivides M N → P M)
    (hprod : ∀ {M N : Type} [Monoid M] [Finite M] [Monoid N] [Finite N],
      P M → P N → P (M × N)) : MonoidVariety where
  carrier := {x | @P (FinCarrier x.1) x.2 inferInstance}
  unit_mem inst := by
    let _ : Monoid (FinCarrier 1) := inst
    exact hdiv hunit (MonoidDivides.of_subsingleton Unit)
  div_closed instM instN hN hMN :=
    @hdiv (FinCarrier _) (FinCarrier _) instM inferInstance instN inferInstance hN hMN
  prod_closed {m n p} instM instN instP hM hN hP := by
    let _ : Monoid (FinCarrier m) := instM
    let _ : Monoid (FinCarrier n) := instN
    let _ : Monoid (FinCarrier p) := instP
    exact hdiv (hprod hM hN) hP

/-- On `Type 0`, `(ofPred P ...).Contains M` recovers `P M`. -/
theorem contains_ofPred_iff {P : ∀ (M : Type) [Monoid M] [Finite M], Prop}
    {hunit} {hdiv} {hprod} (M : Type) [Monoid M] [Finite M] :
    (ofPred P hunit hdiv hprod).Contains M ↔ P M := by
  refine ⟨fun ⟨n, inst, hmem, hMN⟩ ↦ @hdiv M (FinCarrier n) _ _ inst inferInstance hmem hMN,
    fun hM ↦ ?_⟩
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  refine ⟨n, inst, ?_, MonoidDivides.of_mulEquiv e'.symm⟩
  exact @hdiv (FinCarrier n) M inst inferInstance _ _ hM (MonoidDivides.of_mulEquiv e')

private lemma idempotentPower_divides {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    {U : Submonoid N} (f : U →* M) (u : U) :
    (f u) ^ Semigroup.idempotentPower M = f (u ^ Semigroup.idempotentPower N) := by
  let ωN := Semigroup.idempotentPower N
  have hωN : 0 < ωN := Semigroup.idempotentPower_pos N
  have huN : IsIdempotentElem ((u : N) ^ ωN) := Monoid.isIdempotentElem_pow_idempotentPower (u : N)
  have huU : IsIdempotentElem (u ^ ωN) := by
    change u ^ ωN * u ^ ωN = u ^ ωN
    ext
    exact huN
  have hfu : IsIdempotentElem ((f u) ^ ωN) := by
    change (f u) ^ ωN * (f u) ^ ωN = (f u) ^ ωN
    rw [← map_pow, ← map_mul, huU]
  rw [← Monoid.pow_eq_pow_idempotentPower hωN (f u) hfu, map_pow]

private lemma idempotentPower_prod {M N : Type*} [Monoid M] [Finite M] [Monoid N] [Finite N]
    (x : M) (y : N) :
    (x, y) ^ Semigroup.idempotentPower (M × N) =
      (x ^ Semigroup.idempotentPower M, y ^ Semigroup.idempotentPower N) := by
  let ωM := Semigroup.idempotentPower M
  let ωN := Semigroup.idempotentPower N
  have hωM : 0 < ωM := Semigroup.idempotentPower_pos M
  have hωN : 0 < ωN := Semigroup.idempotentPower_pos N
  have hpos : 0 < ωM * ωN := Nat.mul_pos hωM hωN
  have hx : (x ^ ωM) ^ ωN = x ^ ωM :=
    Monoid.pow_eq_self_of_isIdempotentElem (Monoid.isIdempotentElem_pow_idempotentPower x) hωN
  have hy : (y ^ ωN) ^ ωM = y ^ ωN :=
    Monoid.pow_eq_self_of_isIdempotentElem (Monoid.isIdempotentElem_pow_idempotentPower y) hωM
  have hpair : (x, y) ^ (ωM * ωN) = (x ^ ωM, y ^ ωN) := by
    ext
    · change x ^ (ωM * ωN) = x ^ ωM
      rw [pow_mul, hx]
    · change y ^ (ωM * ωN) = y ^ ωN
      rw [mul_comm, pow_mul, hy]
  have hidem : IsIdempotentElem ((x, y) ^ (ωM * ωN)) := by
    rw [hpair]
    change (x ^ ωM * x ^ ωM, y ^ ωN * y ^ ωN) = (x ^ ωM, y ^ ωN)
    rw [Monoid.isIdempotentElem_pow_idempotentPower x,
      Monoid.isIdempotentElem_pow_idempotentPower y]
  rw [← Monoid.pow_eq_pow_idempotentPower hpos (x, y) hidem, hpair]

/-- The **trivial variety** `I` of 1-element monoids (`⊥` in `MonoidVariety`). -/
def trivial : MonoidVariety :=
  ofPred (fun M _ _ ↦ Subsingleton M) inferInstance
    (fun {M N} _ _ _ _ hN ⟨U, _, hf⟩ ↦ by
      have _ : Subsingleton N := hN
      have _ : Subsingleton U := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
      exact Function.Surjective.subsingleton hf)
    (fun {M N} _ _ _ _ hM hN ↦ by
      have _ : Subsingleton M := hM
      have _ : Subsingleton N := hN
      exact inferInstance)

/-- The variety **`Com`** of finite commutative monoids. -/
def comm : MonoidVariety :=
  ofPred (fun M _ _ ↦ ∀ x y : M, x * y = y * x) (fun _ _ ↦ rfl)
    (fun {M N} instM _ instN _ hN ⟨_, f, hf⟩ x y ↦ by
      let _ := instM; let _ := instN
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      rw [← map_mul, ← map_mul]
      congr 1
      ext
      exact hN a.val b.val)
    (fun {M N} instM _ instN _ hM hN ↦ by
      let _ := instM; let _ := instN
      intro (a : M × N) (b : M × N)
      exact Prod.ext (hM a.1 b.1) (hN a.2 b.2))

/-- The variety **`J`** of finite `J`-trivial monoids. -/
def jTrivial : MonoidVariety :=
  ofPred (fun M _ _ ↦ Monoid.IsJTrivial M)
    (fun _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩)
    (fun {M N} instM finM instN finN hN ⟨_, f, hf⟩ x y ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      have hpow : (f a * f b) ^ Semigroup.idempotentPower M =
          f ((a * b) ^ Semigroup.idempotentPower N) := by
        rw [← map_mul, idempotentPower_divides f (a * b)]
      rw [hpow]
      refine ⟨?_, ?_⟩
      · rw [← map_mul]; congr 1; ext; exact (hN a.val b.val).1
      · rw [← map_mul]; congr 1; ext; exact (hN a.val b.val).2)
    (fun {M N} instM finM instN finN hM hN ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      change (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N) =
          (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N) * (a₁, a₂) ∧
        (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N) =
          (b₁, b₂) * (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N)
      rw [idempotentPower_prod (a₁ * b₁) (a₂ * b₂)]
      exact ⟨Prod.ext (hM a₁ b₁).1 (hN a₂ b₂).1, Prod.ext (hM a₁ b₁).2 (hN a₂ b₂).2⟩)

/-- The variety **`DA`** of finite monoids defined by
`(x * y) ^ ω = (x * y) ^ ω * x * (x * y) ^ ω`. -/
def da : MonoidVariety :=
  ofPred (fun M _ _ ↦ Monoid.IsDA M) (fun _ _ ↦ Subsingleton.elim _ _)
    (fun {M N} instM finM instN finN hN ⟨_, f, hf⟩ x y ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      obtain ⟨a, rfl⟩ := hf x
      obtain ⟨b, rfl⟩ := hf y
      have hpow : (f a * f b) ^ Semigroup.idempotentPower M =
          f ((a * b) ^ Semigroup.idempotentPower N) := by
        rw [← map_mul, idempotentPower_divides f (a * b)]
      rw [hpow, ← map_mul, ← map_mul]
      congr 1
      ext
      exact hN a.val b.val)
    (fun {M N} instM finM instN finN hM hN ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      change (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N) =
        (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N) * (a₁, a₂) *
          (a₁ * b₁, a₂ * b₂) ^ Semigroup.idempotentPower (M × N)
      rw [idempotentPower_prod (a₁ * b₁) (a₂ * b₂)]
      exact Prod.ext (hM a₁ b₁) (hN a₂ b₂))

/-- The variety **`A`** of finite aperiodic (group-free) monoids. -/
def aperiodic : MonoidVariety :=
  ofPred (fun M _ _ ↦ Monoid.IsAperiodic M) (fun _ ↦ Subsingleton.elim _ _)
    (fun {M N} instM finM instN finN hN ⟨_, f, hf⟩ x ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      obtain ⟨a, rfl⟩ := hf x
      rw [pow_succ, idempotentPower_divides f a, ← map_mul]
      congr 1
      ext
      exact (hN a.val).trans (pow_succ a.val _))
    (fun {M N} instM finM instN finN hM hN ↦ by
      let _ := instM; let _ := finM; let _ := instN; let _ := finN
      intro (a : M × N)
      change (a.1, a.2) ^ Semigroup.idempotentPower (M × N) =
        (a.1, a.2) ^ (Semigroup.idempotentPower (M × N) + 1)
      rw [pow_succ, idempotentPower_prod a.1 a.2]
      exact Prod.ext ((hM a.1).trans (pow_succ a.1 _)) ((hN a.2).trans (pow_succ a.2 _)))

/-- The variety of **all** finite monoids (`⊤` in `MonoidVariety`). -/
def all : MonoidVariety :=
  ofPred (fun _ _ _ ↦ True) _root_.trivial (fun _ _ ↦ _root_.trivial) (fun _ _ ↦ _root_.trivial)

/-- `M ∈ trivial` iff `Subsingleton M`. -/
theorem contains_trivial_iff (M : Type*) [Monoid M] [Finite M] :
    trivial.Contains M ↔ Subsingleton M := by
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  have h1 : trivial.Contains M ↔ @Contains trivial (FinCarrier n) inst :=
    ⟨fun h ↦ trivial.contains_of_divides h (MonoidDivides.of_mulEquiv e'),
      fun h ↦ trivial.contains_of_divides h (MonoidDivides.of_mulEquiv e'.symm)⟩
  rw [h1]
  unfold trivial
  rw [@contains_ofPred_iff _ _ _ _ (FinCarrier n) inst inferInstance]
  exact ⟨fun _ ↦ e'.symm.subsingleton, fun _ ↦ e'.subsingleton⟩

/-- `M ∈ comm` iff `M` is commutative. -/
theorem contains_comm_iff (M : Type*) [Monoid M] [Finite M] :
    comm.Contains M ↔ ∀ x y : M, x * y = y * x := by
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  have h1 : comm.Contains M ↔ @Contains comm (FinCarrier n) inst :=
    ⟨fun h ↦ comm.contains_of_divides h (MonoidDivides.of_mulEquiv e'),
      fun h ↦ comm.contains_of_divides h (MonoidDivides.of_mulEquiv e'.symm)⟩
  rw [h1]
  unfold comm
  rw [@contains_ofPred_iff _ _ _ _ (FinCarrier n) inst inferInstance]
  exact ⟨fun h x y ↦ by
      simpa [map_mul] using congrArg e' (h (e'.symm x) (e'.symm y)),
    fun h a b ↦ e'.injective (by simpa [map_mul] using h (e' a) (e' b))⟩

/-- `M ∈ jTrivial` iff `M` is `J`-trivial. -/
theorem contains_jTrivial_iff (M : Type*) [Monoid M] [Finite M] :
    jTrivial.Contains M ↔ Monoid.IsJTrivial M := by
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  have h1 : jTrivial.Contains M ↔ @Contains jTrivial (FinCarrier n) inst :=
    ⟨fun h ↦ jTrivial.contains_of_divides h (MonoidDivides.of_mulEquiv e'),
      fun h ↦ jTrivial.contains_of_divides h (MonoidDivides.of_mulEquiv e'.symm)⟩
  have h2 : @Contains jTrivial (FinCarrier n) inst ↔ Monoid.IsJTrivial (FinCarrier n) :=
    @contains_ofPred_iff (fun N _ _ ↦ Monoid.IsJTrivial N) _ _ _ (FinCarrier n) inst inferInstance
  refine h1.trans (h2.trans ?_)
  rw [Monoid.isJTrivial_iff_eq_of_eqJ, Monoid.isJTrivial_iff_eq_of_eqJ]
  refine ⟨fun h u v ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ ↦ ?_,
    fun h u v ⟨⟨a, b, hab⟩, ⟨c, d, hcd⟩⟩ ↦ e'.injective (h (e' u) (e' v)
      ⟨⟨e' a, e' b, by simpa [map_mul] using congrArg e' hab⟩,
        ⟨e' c, e' d, by simpa [map_mul] using congrArg e' hcd⟩⟩)⟩
  have hEq := h (e'.symm u) (e'.symm v)
    ⟨⟨e'.symm a, e'.symm b, by simpa [map_mul] using congrArg e'.symm hab⟩,
      ⟨e'.symm c, e'.symm d, by simpa [map_mul] using congrArg e'.symm hcd⟩⟩
  simpa using congrArg e' hEq

private lemma idempotentPower_eq_of_mulEquiv {M N : Type*} [Monoid M] [Finite M]
    [Monoid N] [Finite N] (e : M ≃* N) :
    Semigroup.idempotentPower M = Semigroup.idempotentPower N := by
  apply le_antisymm
  · refine Semigroup.idempotentPower_le M (Semigroup.idempotentPower_pos N) fun z ↦ ?_
    change Semigroup.powSucc z _ * Semigroup.powSucc z _ = Semigroup.powSucc z _
    apply e.injective
    simp only [map_mul, Semigroup.map_powSucc]
    exact Semigroup.isIdempotentElem_powSucc_idempotentPower N (e z)
  · refine Semigroup.idempotentPower_le N (Semigroup.idempotentPower_pos M) fun z ↦ ?_
    change Semigroup.powSucc z _ * Semigroup.powSucc z _ = Semigroup.powSucc z _
    apply e.symm.injective
    simp only [map_mul, Semigroup.map_powSucc]
    exact Semigroup.isIdempotentElem_powSucc_idempotentPower M (e.symm z)

/-- `M ∈ da` iff `M` satisfies `Monoid.IsDA`. -/
theorem contains_da_iff (M : Type*) [Monoid M] [Finite M] :
    da.Contains M ↔ Monoid.IsDA M := by
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  have h1 : da.Contains M ↔ @Contains da (FinCarrier n) inst :=
    ⟨fun h ↦ da.contains_of_divides h (MonoidDivides.of_mulEquiv e'),
      fun h ↦ da.contains_of_divides h (MonoidDivides.of_mulEquiv e'.symm)⟩
  have h2 : @Contains da (FinCarrier n) inst ↔ Monoid.IsDA (FinCarrier n) :=
    @contains_ofPred_iff (fun N _ _ ↦ Monoid.IsDA N) _ _ _ (FinCarrier n) inst inferInstance
  have hω : Semigroup.idempotentPower (FinCarrier n) = Semigroup.idempotentPower M :=
    idempotentPower_eq_of_mulEquiv e'
  refine h1.trans (h2.trans ⟨fun h x y ↦ ?_, fun h a b ↦ ?_⟩)
  · have hxy := congrArg e' (h (e'.symm x) (e'.symm y))
    simpa [hω, map_mul, map_pow] using hxy
  · apply e'.injective
    simpa [hω, map_mul, map_pow] using h (e' a) (e' b)

/-- `M ∈ aperiodic` iff `M` satisfies `Monoid.IsAperiodic`. -/
theorem contains_aperiodic_iff (M : Type*) [Monoid M] [Finite M] :
    aperiodic.Contains M ↔ Monoid.IsAperiodic M := by
  obtain ⟨n, inst, ⟨e⟩⟩ := exists_fin_mulEquiv M
  let _ : Monoid (FinCarrier n) := inst
  let e' : FinCarrier n ≃* M := e
  have h1 : aperiodic.Contains M ↔ @Contains aperiodic (FinCarrier n) inst :=
    ⟨fun h ↦ aperiodic.contains_of_divides h (MonoidDivides.of_mulEquiv e'),
      fun h ↦ aperiodic.contains_of_divides h (MonoidDivides.of_mulEquiv e'.symm)⟩
  have h2 : @Contains aperiodic (FinCarrier n) inst ↔ Monoid.IsAperiodic (FinCarrier n) :=
    @contains_ofPred_iff (fun N _ _ ↦ Monoid.IsAperiodic N) _ _ _ (FinCarrier n) inst inferInstance
  refine h1.trans (h2.trans ?_)
  rw [Monoid.isAperiodic_iff_exists_pow_eq_pow_succ, Monoid.isAperiodic_iff_exists_pow_eq_pow_succ]
  refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h (e'.symm x)
    exact ⟨k, by simpa [map_pow] using congrArg e' hk⟩
  · obtain ⟨k, hk⟩ := h (e' a)
    exact ⟨k, e'.injective (by simpa [map_pow] using hk)⟩

/-- Inclusion chain `trivial ≤ jTrivial`. -/
theorem trivial_le_jTrivial : trivial ≤ jTrivial :=
  le_of_contains fun M _ _ h ↦ by
    have : Subsingleton M := (contains_trivial_iff M).mp h
    rw [contains_jTrivial_iff]
    exact fun _ _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- Inclusion chain `jTrivial ≤ da`. -/
theorem jTrivial_le_da : jTrivial ≤ da :=
  le_of_contains fun M _ _ h ↦
    (contains_da_iff M).mpr ((contains_jTrivial_iff M).mp h).isDA

/-- Inclusion chain `da ≤ aperiodic`. -/
theorem da_le_aperiodic : da ≤ aperiodic :=
  le_of_contains fun M _ _ h ↦
    (contains_aperiodic_iff M).mpr ((contains_da_iff M).mp h).isAperiodic

/-- Inclusion chain `aperiodic ≤ all`. -/
theorem aperiodic_le_all : aperiodic ≤ all := fun _ _ ↦ _root_.trivial

/-! ### 3. Local Semigroup Variety `LV` -/

/-- A finite semigroup `S` is **locally `V`** (`S ∈ LV`) if `e S e ∈ V` for every idempotent
`e : S`. -/
@[expose]
def IsLocally (V : MonoidVariety) (S : Type*) [Semigroup S] : Prop :=
  ∀ (e : S) (he : IsIdempotentElem e), V.Contains (Semigroup.Corner e he)

/-- `IsLocally V` is closed under `SemigroupDivides`. -/
theorem isLocally_of_divides (V : MonoidVariety) {S T : Type*} [Semigroup S] [Semigroup T]
    [Finite T] (hT : V.IsLocally T) (hdiv : SemigroupDivides S T) : V.IsLocally S := by
  intro e he
  rcases hdiv with ⟨U, f, hf⟩
  obtain ⟨u, hfu⟩ := hf e
  let ωU := Semigroup.idempotentPower U
  let f₀ : U := Semigroup.powSucc u (ωU - 1)
  have hf₀_idemU : IsIdempotentElem f₀ :=
    Semigroup.isIdempotentElem_powSucc_idempotentPower U u
  have hf₀_idem : IsIdempotentElem (f₀ : T) := congrArg Subtype.val hf₀_idemU
  have hff₀ : f f₀ = e := by
    dsimp [f₀]
    rw [Semigroup.map_powSucc, hfu]
    exact Semigroup.powSucc_eq_self_of_isIdempotentElem he (ωU - 1)
  let W : Submonoid (Semigroup.Corner (f₀ : T) hf₀_idem) :=
    { carrier := {c | c.val ∈ U}
      one_mem' := f₀.property
      mul_mem' := fun ha hb ↦ U.mul_mem ha hb }
  let g : W →* Semigroup.Corner e he :=
    { toFun := fun c ↦
        ⟨f ⟨c.val.val, c.property⟩,
          by
            have h1 : f (f₀ * ⟨c.val.val, c.property⟩) = f ⟨c.val.val, c.property⟩ := by
              congr 1; ext; exact c.val.mul_left
            rwa [map_mul, hff₀] at h1,
          by
            have h2 : f (⟨c.val.val, c.property⟩ * f₀) = f ⟨c.val.val, c.property⟩ := by
              congr 1; ext; exact c.val.mul_right
            rwa [map_mul, hff₀] at h2⟩
      map_one' := by ext; exact hff₀
      map_mul' := fun a b ↦ by ext; exact map_mul f ⟨a.val.val, a.property⟩ ⟨b.val.val,
          b.property⟩ }
  refine V.contains_of_divides (hT (f₀ : T) hf₀_idem) ⟨W, g, fun c ↦ ?_⟩
  obtain ⟨w, hfw⟩ := hf c.val
  let x : Semigroup.Corner (f₀ : T) hf₀_idem := Semigroup.Corner.compress hf₀_idem w.val
  have hxU : x.val ∈ U := U.mul_mem (U.mul_mem f₀.property w.property) f₀.property
  refine ⟨⟨x, hxU⟩, ?_⟩
  ext
  change f (f₀ * w * f₀) = c.val
  rw [map_mul, map_mul, hff₀, hfw, c.mul_left, c.mul_right]

/-- `IsLocally V` is closed under binary products of semigroups. -/
theorem isLocally_prod (V : MonoidVariety) {S T : Type*} [Semigroup S] [Semigroup T]
    (hS : V.IsLocally S) (hT : V.IsLocally T) : V.IsLocally (S × T) := by
  intro e he
  have he₁ : IsIdempotentElem e.1 := congrArg Prod.fst he
  have he₂ : IsIdempotentElem e.2 := congrArg Prod.snd he
  let φ : Semigroup.Corner e he ≃* Semigroup.Corner e.1 he₁ × Semigroup.Corner e.2 he₂ :=
    { toFun := fun c ↦
        (⟨c.val.1, congrArg Prod.fst c.mul_left, congrArg Prod.fst c.mul_right⟩,
         ⟨c.val.2, congrArg Prod.snd c.mul_left, congrArg Prod.snd c.mul_right⟩)
      invFun := fun p ↦
        ⟨(p.1.val, p.2.val), Prod.ext p.1.mul_left p.2.mul_left,
          Prod.ext p.1.mul_right p.2.mul_right⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact V.contains_of_divides (V.contains_prod (hS e.1 he₁) (hT e.2 he₂))
    (MonoidDivides.of_mulEquiv φ)

/-- The **local semigroup variety** `LV` consisting of all finite non-empty semigroups `S` whose
local monoids `e S e` lie in `V`. -/
def localSemigroupVariety (V : MonoidVariety) : SemigroupVariety where
  carrier := {x | @IsLocally V (FinCarrier (x.1 + 1)) x.2}
  unit_mem inst := by
    change @IsLocally V (FinCarrier 1) inst
    let _ : Semigroup (FinCarrier 1) := inst
    intro e he
    have : Subsingleton (Semigroup.Corner e he) :=
      ⟨fun a b ↦ Semigroup.Corner.ext (Subsingleton.elim _ _)⟩
    exact V.contains_of_subsingleton _
  div_closed instM instN hN hdiv :=
    @isLocally_of_divides V (FinCarrier (_ + 1)) (FinCarrier (_ + 1)) instM instN inferInstance hN
      hdiv
  prod_closed instM instN instP hM hN hdiv :=
    @isLocally_of_divides V (FinCarrier (_ + 1)) (FinCarrier (_ + 1) × FinCarrier (_ + 1)) instP
      (@Prod.instSemigroup _ _ instM instN) inferInstance
      (@isLocally_prod V (FinCarrier (_ + 1)) (FinCarrier (_ + 1)) instM instN hM hN) hdiv

/-- `S ∈ V.localSemigroupVariety` iff `V.IsLocally S` for any finite non-empty semigroup `S`. -/
theorem contains_localSemigroupVariety_iff (V : MonoidVariety) (S : Type*) [Semigroup S]
    [Nonempty S] [Finite S] : V.localSemigroupVariety.Contains S ↔ V.IsLocally S := by
  classical
  refine ⟨fun ⟨n, inst, hmem, hdiv⟩ ↦
    @isLocally_of_divides V S (FinCarrier (n + 1)) _ inst inferInstance hmem hdiv, fun hS ↦ ?_⟩
  let _ : Fintype S := Fintype.ofFinite S
  have hcard_pos : 0 < Fintype.card S := Fintype.card_pos
  let n := Fintype.card S - 1
  have hn : n + 1 = Fintype.card S := Nat.sub_add_cancel hcard_pos
  let e : FinCarrier (n + 1) ≃ S :=
    ((FinCarrier.equivFin (n + 1)).trans (finCongr hn)).trans (Fintype.equivFin S).symm
  let inst : Semigroup (FinCarrier (n + 1)) := e.semigroup
  let _ : Semigroup (FinCarrier (n + 1)) := inst
  let hequiv : FinCarrier (n + 1) ≃* S := { e with map_mul' := fun _ _ ↦ e.apply_symm_apply _ }
  refine ⟨n, inst, ?_, SemigroupDivides.of_mulEquiv hequiv.symm⟩
  exact isLocally_of_divides V hS (SemigroupDivides.of_mulEquiv hequiv)

/-! ### 4. Concrete Separation Monoids and Strict Variety Inclusions -/

@[instance_reducible]
private def twoResetMonoid : Monoid (FinCarrier 2) where
  mul a b := if a.val = 1 ∧ b.val = 1 then ⟨1⟩ else ⟨0⟩
  one := ⟨1⟩
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  one_mul a := by cases a with | mk a => fin_cases a <;> decide
  mul_one a := by cases a with | mk a => fin_cases a <;> decide

@[instance_reducible]
private def leftZeroWithOneMonoid : Monoid (FinCarrier 3) where
  mul a b := if a.val = 0 then b else a
  one := ⟨0⟩
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  one_mul a := by cases a with | mk a => fin_cases a <;> decide
  mul_one a := by cases a with | mk a => fin_cases a <;> decide

private def brandtTwoMulFin : Fin 6 → Fin 6 → Fin 6
  | 0, y => y
  | x, 0 => x
  | 1, _ => 1
  | _, 1 => 1
  | 2, 2 => 2
  | 2, 3 => 3
  | 3, 4 => 2
  | 3, 5 => 3
  | 4, 2 => 4
  | 4, 3 => 5
  | 5, 4 => 4
  | 5, 5 => 5
  | _, _ => 1

@[instance_reducible]
private def brandtTwoMonoid : Monoid (FinCarrier 6) where
  mul a b := ⟨brandtTwoMulFin a.val b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  one_mul a := by cases a with | mk a => fin_cases a <;> decide
  mul_one a := by cases a with | mk a => fin_cases a <;> decide

@[instance_reducible]
private def cycTwoMonoid : Monoid (FinCarrier 2) where
  mul a b := ⟨⟨(a.val.val + b.val.val) % 2, Nat.mod_lt _ (by decide)⟩⟩
  one := ⟨0⟩
  mul_assoc a b c := by
    cases a with | mk a => cases b with | mk b => cases c with | mk c =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  one_mul a := by cases a with | mk a => fin_cases a <;> decide
  mul_one a := by cases a with | mk a => fin_cases a <;> decide

/-- Strict inclusion `trivial < jTrivial` (`I < J`), witnessed by `U₁`. -/
theorem trivial_lt_jTrivial : trivial < jTrivial := by
  refine lt_of_le_of_ne trivial_le_jTrivial fun hEq ↦ ?_
  let _ : Monoid (FinCarrier 2) := twoResetMonoid
  have hω : Semigroup.idempotentPower (FinCarrier 2) = 1 :=
    le_antisymm
      (Semigroup.idempotentPower_le (FinCarrier 2) Nat.one_pos fun s ↦ by
        rw [IsIdempotentElem]
        cases s with | mk s => fin_cases s <;> decide)
      (Semigroup.idempotentPower_pos (FinCarrier 2))
  have hJ : jTrivial.memFin 2 twoResetMonoid := by
    rw [← contains_fin_iff, contains_jTrivial_iff]
    intro x y
    rw [hω, pow_one]
    cases x with | mk x => cases y with | mk y => fin_cases x <;> fin_cases y <;> decide
  have hI : trivial.memFin 2 twoResetMonoid := hEq ▸ hJ
  have hsub : Subsingleton (FinCarrier 2) :=
    (contains_trivial_iff (FinCarrier 2)).mp
      ((contains_fin_iff trivial 2 twoResetMonoid).mpr hI)
  exact absurd (Subsingleton.elim (⟨0⟩ : FinCarrier 2) ⟨1⟩) (by decide)

/-- Strict inclusion `jTrivial < da` (`J < DA`), witnessed by `L₂¹`. -/
theorem jTrivial_lt_da : jTrivial < da := by
  refine lt_of_le_of_ne jTrivial_le_da fun hEq ↦ ?_
  let _ : Monoid (FinCarrier 3) := leftZeroWithOneMonoid
  have hω : Semigroup.idempotentPower (FinCarrier 3) = 1 :=
    le_antisymm
      (Semigroup.idempotentPower_le (FinCarrier 3) Nat.one_pos fun s ↦ by
        rw [IsIdempotentElem]
        cases s with | mk s => fin_cases s <;> decide)
      (Semigroup.idempotentPower_pos (FinCarrier 3))
  have hDA : da.memFin 3 leftZeroWithOneMonoid := by
    rw [← contains_fin_iff, contains_da_iff]
    intro x y
    rw [hω, pow_one]
    cases x with | mk x => cases y with | mk y => fin_cases x <;> fin_cases y <;> decide
  have hJ : Monoid.IsJTrivial (FinCarrier 3) :=
    (contains_jTrivial_iff (FinCarrier 3)).mp
      ((contains_fin_iff jTrivial 3 leftZeroWithOneMonoid).mpr (hEq ▸ hDA))
  have hbad := (hJ ⟨1⟩ ⟨2⟩).2
  rw [hω, pow_one] at hbad
  exact absurd hbad (by decide)

/-- Strict inclusion `da < aperiodic` (`DA < A`), witnessed by the 6-element Brandt monoid `BA₂`. -/
theorem da_lt_aperiodic : da < aperiodic := by
  refine lt_of_le_of_ne da_le_aperiodic fun hEq ↦ ?_
  let _ : Monoid (FinCarrier 6) := brandtTwoMonoid
  have hω : Semigroup.idempotentPower (FinCarrier 6) = 2 := by
    apply le_antisymm
    · exact Semigroup.idempotentPower_le (FinCarrier 6) (by decide) fun s ↦ by
        rw [IsIdempotentElem]
        cases s with | mk s => fin_cases s <;> decide
    · by_contra hlt
      have h1 : Semigroup.idempotentPower (FinCarrier 6) = 1 := by
        have := Semigroup.idempotentPower_pos (FinCarrier 6); omega
      have hidem := Semigroup.isIdempotentElem_powSucc_idempotentPower (FinCarrier 6) ⟨3⟩
      rw [h1, IsIdempotentElem] at hidem
      exact absurd hidem (by decide)
  have hA : aperiodic.memFin 6 brandtTwoMonoid := by
    rw [← contains_fin_iff, contains_aperiodic_iff]
    intro x
    rw [hω]
    cases x with | mk x => fin_cases x <;> decide
  have hDA : Monoid.IsDA (FinCarrier 6) :=
    (contains_da_iff (FinCarrier 6)).mp
      ((contains_fin_iff da 6 brandtTwoMonoid).mpr (hEq ▸ hA))
  have hbad := hDA ⟨3⟩ ⟨4⟩
  rw [hω] at hbad
  exact absurd hbad (by decide)

/-- Strict inclusion `aperiodic < all` (`A < M`), witnessed by the cyclic group `ℤ/2ℤ`. -/
theorem aperiodic_lt_all : aperiodic < all := by
  refine lt_of_le_of_ne aperiodic_le_all fun hEq ↦ ?_
  let _ : Monoid (FinCarrier 2) := cycTwoMonoid
  have hall : all.memFin 2 cycTwoMonoid := _root_.trivial
  have hA : Monoid.IsAperiodic (FinCarrier 2) :=
    (contains_aperiodic_iff (FinCarrier 2)).mp
      ((contains_fin_iff aperiodic 2 cycTwoMonoid).mpr (hEq ▸ hall))
  obtain ⟨n, hn⟩ := (Monoid.isAperiodic_iff_exists_pow_eq_pow_succ.mp hA) ⟨1⟩
  have hne : ∀ k : ℕ, (⟨1⟩ : FinCarrier 2) ^ k ≠ (⟨1⟩ : FinCarrier 2) ^ (k + 1) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have hsq : (⟨1⟩ : FinCarrier 2) * ⟨1⟩ = 1 := by decide
      have h2 : (⟨1⟩ : FinCarrier 2) ^ (k + 2) = (⟨1⟩ : FinCarrier 2) ^ k := by
        rw [pow_succ, pow_succ, mul_assoc, hsq, mul_one]
      rw [h2]
      exact ih.symm
  exact hne n hn

end MonoidVariety

end PaperLib
