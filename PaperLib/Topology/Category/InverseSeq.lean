module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.CategoryTheory.Pro.Basic

/-!
# Countable Inverse Sequences, Iterated Bonding Maps, and Cofiltered Pro-Objects

This module formalizes countable inverse sequences (towers) $C = (C_n, f_n)_{n \in \mathbb{N}}$ of
types and topological spaces, iterated multi-step bonding maps $f_{n,m} \colon C_m \to C_n$ for
$n \le m$, constant, truncated, and telescoped inverse sequences, and canonical bridges to
Mathlib's `InverseSystem` over $(\mathbb{N}, \le)$, cofiltered diagrams in `Type u` and
`TopCat.{u}` indexed by $\mathbb{N}^{\mathrm{op}}$ and `AsSmall.{u} ℕᵒᵖ`, and pro-objects in
`TauCeti.Pro (Type u)` and `TauCeti.Pro TopCat.{u}`.

## Main declarations

* `Topology.InverseSeq`: countable inverse sequences $(C_n, f_n)_{n \in \mathbb{N}}$ of `Type u`
  objects with single-step bonding maps, together with `Topology.InverseSeq.const` and
  `Topology.InverseSeq.instNontrivial`.
* `Topology.InverseSeq.bondingMap`: iterated multi-step bonding maps $f_{n,m} \colon C_m \to C_n$
  for $n \le m$, satisfying `Topology.InverseSeq.bondingMap_self`,
  `Topology.InverseSeq.bondingMap_succ_right`, `Topology.InverseSeq.bondingMap_succ`,
  `Topology.InverseSeq.bondingMap_comp`, `Topology.InverseSeq.bondingMap_succ_left`, and
  `Topology.InverseSeq.const_bondingMap`.
* `Topology.InverseSeq.instInverseSystem`: every `Topology.InverseSeq` forms a Mathlib
  `InverseSystem` over $(\mathbb{N}, \le)$ via `Topology.InverseSeq.bondingMap`.
* `Topology.InverseSeq.continuous_bondingMap` and `Topology.InverseSeq.continuousBondingMap`:
  continuity and bundled `ContinuousMap` multi-step bonding maps when all single-step bonding maps
  are continuous.
* `Topology.InverseSeq.typeDiagram`, `Topology.InverseSeq.smallTypeDiagram`, and
  `Topology.InverseSeq.toProType`: cofiltered diagrams
  $\mathbb{N}^{\mathrm{op}} \to \mathsf{Type}_u$
  and $\mathrm{AsSmall}_u(\mathbb{N}^{\mathrm{op}}) \to \mathsf{Type}_u$ and the associated
  pro-object in `TauCeti.Pro (Type u)`.
* `Topology.InverseSeq.topDiagram`, `Topology.InverseSeq.smallTopDiagram`, and
  `Topology.InverseSeq.toProTop`: cofiltered diagrams
  $\mathbb{N}^{\mathrm{op}} \to \mathsf{Top}_u$
  and $\mathrm{AsSmall}_u(\mathbb{N}^{\mathrm{op}}) \to \mathsf{Top}_u$ and the associated
  pro-object in `TauCeti.Pro TopCat.{u}`.
* `Topology.InverseSeq.truncate` and `Topology.InverseSeq.telescope`: index-shifted truncation and
  strictly monotone telescoping of inverse sequences, together with multi-step bonding map formulas
  and continuity preservation.

## References

* Szymon Głąb, Michał Pawlikowski, *An inverse Fraïssé limit for finite posets and duality for
  posets and lattices*, arXiv:2201.10302 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CategoryTheory Opposite

namespace Topology

universe u

/-- A countable inverse sequence $C = (C_n, f_n)_{n \in \mathbb{N}}$ of types in `Type u`,
consisting of level types $C_n$ and single-step bonding maps $f_n \colon C_{n+1} \to C_n$. -/
structure InverseSeq : Type (u + 1) where
  /-- The level type $C_n$ at index $n \in \mathbb{N}$. -/
  obj : ℕ → Type u
  /-- The single-step bonding map $f_n \colon C_{n+1} \to C_n$. -/
  bond : ∀ n : ℕ, obj (n + 1) → obj n

namespace InverseSeq

section Basic

/-- The constant inverse sequence $(X, \mathrm{id}_X)_{n \in \mathbb{N}}$ associated to `X`. -/
abbrev const (X : Type u) : InverseSeq.{u} where
  obj _ := X
  bond _ := id

/-- `Topology.InverseSeq` is nontrivial in every universe `u`, witnessed by the identity and
boolean-negation towers on `ULift.{u} Bool`. -/
instance instNontrivial : Nontrivial InverseSeq.{u} := by
  refine ⟨⟨fun _ ↦ ULift.{u} Bool, fun _ ↦ id⟩,
    ⟨fun _ ↦ ULift.{u} Bool, fun _ x ↦ ⟨!x.down⟩⟩, fun h ↦ ?_⟩
  have hbond : HEq (InverseSeq.mk (fun _ ↦ ULift.{u} Bool) fun _ ↦ id).bond
      (InverseSeq.mk (fun _ ↦ ULift.{u} Bool) fun _ x ↦ ⟨!x.down⟩).bond := h ▸ HEq.rfl
  have hval := congrArg ULift.down (congrFun (congrFun (eq_of_heq hbond) 0) ⟨true⟩)
  exact Bool.noConfusion hval

/-- The iterated multi-step bonding map $f_{n,m} \colon C_m \to C_n$ for $n \le m$, defined by
composing single-step bonding maps from level $m$ down to level $n$. -/
def bondingMap (C : InverseSeq.{u}) (n m : ℕ) (h : n ≤ m) : C.obj m → C.obj n :=
  Nat.leRecOn h (fun {k} ih x ↦ ih (C.bond k x)) id

/-- Definitional unfolding of `Topology.InverseSeq.bondingMap`. -/
lemma bondingMap_def (C : InverseSeq.{u}) (n m : ℕ) (h : n ≤ m) :
    C.bondingMap n m h = Nat.leRecOn h (fun {k} ih x ↦ ih (C.bond k x)) id := rfl

/-- At equal indices $n = m$, the multi-step bonding map $f_{n,n}$ is the identity map. -/
@[simp, grind =]
lemma bondingMap_self (C : InverseSeq.{u}) (n : ℕ) :
    C.bondingMap n n (le_refl n) = id :=
  Nat.leRecOn_self (motive := fun k ↦ C.obj k → C.obj n) id

/-- Right-step recurrence $f_{n,m+1}(x) = f_{n,m}(f_m(x))$ for $n \le m$. -/
@[simp, grind =]
lemma bondingMap_succ_right (C : InverseSeq.{u}) {n m : ℕ} (h : n ≤ m) (x : C.obj (m + 1)) :
    C.bondingMap n (m + 1) (Nat.le_succ_of_le h) x = C.bondingMap n m h (C.bond m x) := by
  unfold bondingMap
  rw [Nat.leRecOn_succ h]

/-- Single-step specialization $f_{n,n+1}(x) = f_n(x)$. -/
lemma bondingMap_succ (C : InverseSeq.{u}) (n : ℕ) (x : C.obj (n + 1)) :
    C.bondingMap n (n + 1) (Nat.le_succ n) x = C.bond n x := by
  rw [C.bondingMap_succ_right (le_refl n) x, C.bondingMap_self, id_eq]

/-- Contravariant composition law $f_{n,k}(f_{k,m}(x)) = f_{n,m}(x)$ for $n \le k \le m$. -/
@[simp, grind =]
lemma bondingMap_comp (C : InverseSeq.{u}) {n k m : ℕ} (h₁ : n ≤ k) (h₂ : k ≤ m)
    (x : C.obj m) :
    C.bondingMap n k h₁ (C.bondingMap k m h₂ x) = C.bondingMap n m (le_trans h₁ h₂) x := by
  induction h₂ with
  | refl => simp
  | @step l hkl ih =>
    rw [C.bondingMap_succ_right hkl, ih, ← C.bondingMap_succ_right (le_trans h₁ hkl)]

/-- Left-step recurrence $f_n(f_{n+1,m}(x)) = f_{n,m}(x)$ for $n + 1 \le m$. -/
lemma bondingMap_succ_left (C : InverseSeq.{u}) {n m : ℕ} (h : n + 1 ≤ m) (x : C.obj m) :
    C.bond n (C.bondingMap (n + 1) m h x) = C.bondingMap n m (Nat.le_of_succ_le h) x := by
  rw [← C.bondingMap_succ n, C.bondingMap_comp (Nat.le_succ n) h]

/-- Every multi-step bonding map of a constant inverse sequence `InverseSeq.const X` is the
identity on `X`. -/
lemma const_bondingMap (X : Type u) {n m : ℕ} (h : n ≤ m) (x : X) :
    (InverseSeq.const X).bondingMap n m h x = x := by
  induction h with
  | refl => simp
  | @step k hnk ih =>
    rw [(InverseSeq.const X).bondingMap_succ_right hnk]
    exact ih

/-- The iterated bonding maps of an inverse sequence form a Mathlib `InverseSystem` indexed by
$(\mathbb{N}, \le)$. -/
instance instInverseSystem (C : InverseSeq.{u}) :
    _root_.InverseSystem (fun ⦃n m : ℕ⦄ (h : n ≤ m) ↦ C.bondingMap n m h) where
  map_self _ x := congrFun (C.bondingMap_self _) x
  map_map _ _ _ h₁ h₂ x := C.bondingMap_comp h₁ h₂ x

end Basic

section Continuous

/-- If every single-step bonding map of `C` is continuous, then every multi-step bonding map
$f_{n,m}$ ($n \le m$) is continuous. -/
lemma continuous_bondingMap (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {n m : ℕ} (h : n ≤ m) :
    Continuous (C.bondingMap n m h) := by
  induction h with
  | refl =>
    rw [C.bondingMap_self]
    exact continuous_id
  | @step k hnk ih =>
    have heq : C.bondingMap n (k + 1) (Nat.le_succ_of_le hnk) =
        C.bondingMap n k hnk ∘ C.bond k := by
      ext x
      exact C.bondingMap_succ_right hnk x
    rw [heq]
    exact ih.comp (hC k)

/-- The bundled continuous multi-step bonding map $C(C_m, C_n)$ ($n \le m$) of a continuous
inverse sequence. -/
def continuousBondingMap (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {n m : ℕ} (h : n ≤ m) : C(C.obj m, C.obj n) :=
  ⟨C.bondingMap n m h, C.continuous_bondingMap hC h⟩

/-- Definitional unfolding of `Topology.InverseSeq.continuousBondingMap`. -/
lemma continuousBondingMap_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {n m : ℕ} (h : n ≤ m) :
    C.continuousBondingMap hC h = ⟨C.bondingMap n m h, C.continuous_bondingMap hC h⟩ := rfl

@[simp, grind =]
lemma continuousBondingMap_apply (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {n m : ℕ} (h : n ≤ m) (x : C.obj m) :
    C.continuousBondingMap hC h x = C.bondingMap n m h x := rfl

end Continuous

section Diagrams

/-- The cofiltered diagram `ℕᵒᵖ ⥤ Type u` associated to an inverse sequence `C`, sending `op n`
to `C.obj n` and the opposite of $n \le m$ to `C.bondingMap n m`. -/
def typeDiagram (C : InverseSeq.{u}) : ℕᵒᵖ ⥤ Type u where
  obj k := C.obj (Opposite.unop k)
  map {i j} φ := TypeCat.ofHom (C.bondingMap j.unop i.unop (leOfHom φ.unop))
  map_id i := by
    ext x
    exact congrFun (C.bondingMap_self i.unop) x
  map_comp φ ψ := by
    ext x
    exact (C.bondingMap_comp (leOfHom ψ.unop) (leOfHom φ.unop) x).symm

/-- Definitional unfolding of `Topology.InverseSeq.typeDiagram`. -/
lemma typeDiagram_def (C : InverseSeq.{u}) :
    C.typeDiagram =
      { obj := fun k ↦ C.obj (Opposite.unop k)
        map := fun {i j} φ ↦ TypeCat.ofHom (C.bondingMap j.unop i.unop (leOfHom φ.unop))
        map_id := fun i ↦ by
          ext x
          exact congrFun (C.bondingMap_self i.unop) x
        map_comp := fun φ ψ ↦ by
          ext x
          exact (C.bondingMap_comp (leOfHom ψ.unop) (leOfHom φ.unop) x).symm } := rfl

@[simp, grind =]
lemma typeDiagram_obj (C : InverseSeq.{u}) (k : ℕᵒᵖ) :
    C.typeDiagram.obj k = C.obj (Opposite.unop k) := rfl

@[simp, grind =]
lemma typeDiagram_map (C : InverseSeq.{u}) {i j : ℕᵒᵖ} (φ : i ⟶ j) :
    C.typeDiagram.map φ = TypeCat.ofHom (C.bondingMap j.unop i.unop (leOfHom φ.unop)) := rfl

/-- The universe-rescaled cofiltered diagram `AsSmall.{u} ℕᵒᵖ ⥤ Type u` associated to `C`. -/
def smallTypeDiagram (C : InverseSeq.{u}) : AsSmall.{u} ℕᵒᵖ ⥤ Type u :=
  AsSmall.down ⋙ C.typeDiagram

/-- Definitional unfolding of `Topology.InverseSeq.smallTypeDiagram`. -/
lemma smallTypeDiagram_def (C : InverseSeq.{u}) :
    C.smallTypeDiagram = AsSmall.down ⋙ C.typeDiagram := rfl

@[simp, grind =]
lemma smallTypeDiagram_obj (C : InverseSeq.{u}) (k : AsSmall.{u} ℕᵒᵖ) :
    C.smallTypeDiagram.obj k = C.obj (Opposite.unop (AsSmall.down.obj k)) := rfl

@[simp, grind =]
lemma smallTypeDiagram_map (C : InverseSeq.{u}) {i j : AsSmall.{u} ℕᵒᵖ} (φ : i ⟶ j) :
    C.smallTypeDiagram.map φ =
      TypeCat.ofHom (C.bondingMap (AsSmall.down.obj j).unop (AsSmall.down.obj i).unop
        (leOfHom (AsSmall.down.map φ).unop)) := rfl

/-- The pro-set in `TauCeti.Pro (Type u)` presented by an inverse sequence `C`. -/
noncomputable abbrev toProType (C : InverseSeq.{u}) : TauCeti.Pro (Type u) :=
  TauCeti.Pro.mk C.smallTypeDiagram

/-- Definitional unfolding of `Topology.InverseSeq.toProType`. -/
lemma toProType_def (C : InverseSeq.{u}) :
    C.toProType = TauCeti.Pro.mk C.smallTypeDiagram := rfl

/-- The cofiltered diagram `ℕᵒᵖ ⥤ TopCat.{u}` associated to an inverse sequence `C` of
topological spaces with continuous bonding maps. -/
def topDiagram (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : ℕᵒᵖ ⥤ TopCat.{u} where
  obj k := TopCat.of (C.obj k.unop)
  map {i j} φ := TopCat.ofHom (C.continuousBondingMap hC (leOfHom φ.unop))
  map_id i := by
    ext x
    exact congrFun (C.bondingMap_self i.unop) x
  map_comp φ ψ := by
    ext x
    exact (C.bondingMap_comp (leOfHom ψ.unop) (leOfHom φ.unop) x).symm

/-- Definitional unfolding of `Topology.InverseSeq.topDiagram`. -/
lemma topDiagram_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) :
    C.topDiagram hC =
      { obj := fun k ↦ TopCat.of (C.obj k.unop)
        map := fun {i j} φ ↦ TopCat.ofHom (C.continuousBondingMap hC (leOfHom φ.unop))
        map_id := fun i ↦ by
          ext x
          exact congrFun (C.bondingMap_self i.unop) x
        map_comp := fun φ ψ ↦ by
          ext x
          exact (C.bondingMap_comp (leOfHom ψ.unop) (leOfHom φ.unop) x).symm } := rfl

@[simp, grind =]
lemma topDiagram_obj (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (k : ℕᵒᵖ) :
    (C.topDiagram hC).obj k = TopCat.of (C.obj k.unop) := rfl

@[simp, grind =]
lemma topDiagram_map (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {i j : ℕᵒᵖ} (φ : i ⟶ j) :
    (C.topDiagram hC).map φ = TopCat.ofHom (C.continuousBondingMap hC (leOfHom φ.unop)) := rfl

/-- The universe-rescaled cofiltered diagram `AsSmall.{u} ℕᵒᵖ ⥤ TopCat.{u}` associated to a
continuous inverse sequence `C`. -/
def smallTopDiagram (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : AsSmall.{u} ℕᵒᵖ ⥤ TopCat.{u} :=
  AsSmall.down ⋙ C.topDiagram hC

/-- Definitional unfolding of `Topology.InverseSeq.smallTopDiagram`. -/
lemma smallTopDiagram_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) :
    C.smallTopDiagram hC = AsSmall.down ⋙ C.topDiagram hC := rfl

@[simp, grind =]
lemma smallTopDiagram_obj (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (k : AsSmall.{u} ℕᵒᵖ) :
    (C.smallTopDiagram hC).obj k = TopCat.of (C.obj (AsSmall.down.obj k).unop) := rfl

@[simp, grind =]
lemma smallTopDiagram_map (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) {i j : AsSmall.{u} ℕᵒᵖ} (φ : i ⟶ j) :
    (C.smallTopDiagram hC).map φ =
      TopCat.ofHom (C.continuousBondingMap hC (leOfHom (AsSmall.down.map φ).unop)) := rfl

/-- The pro-space in `TauCeti.Pro TopCat.{u}` presented by a continuous inverse sequence `C`. -/
noncomputable abbrev toProTop (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) : TauCeti.Pro TopCat.{u} :=
  TauCeti.Pro.mk (C.smallTopDiagram hC)

/-- Definitional unfolding of `Topology.InverseSeq.toProTop`. -/
lemma toProTop_def (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) :
    C.toProTop hC = TauCeti.Pro.mk (C.smallTopDiagram hC) := rfl

end Diagrams

section TruncateAndTelescope

/-- Truncation of an inverse sequence `C` by shifting indices by $p \in \mathbb{N}$, yielding
$(C_{p+k}, f_{p+k})_{k \in \mathbb{N}}$. -/
abbrev truncate (C : InverseSeq.{u}) (p : ℕ) : InverseSeq.{u} where
  obj k := C.obj (p + k)
  bond k := C.bond (p + k)

/-- Multi-step bonding maps of a truncated sequence `C.truncate p` agree with the bonding maps of
`C` at shifted indices. -/
lemma truncate_bondingMap (C : InverseSeq.{u}) (p : ℕ) {j k : ℕ} (h : j ≤ k)
    (x : C.obj (p + k)) :
    (C.truncate p).bondingMap j k h x =
      C.bondingMap (p + j) (p + k) (Nat.add_le_add_left h p) x := by
  induction h with
  | refl => simp
  | @step l hjl ih =>
    rw [(C.truncate p).bondingMap_succ_right hjl, ih]
    exact (C.bondingMap_succ_right (Nat.add_le_add_left hjl p) x).symm

/-- Truncating a continuous inverse sequence preserves continuity of single-step bonding maps. -/
lemma continuous_truncate_bond (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (p : ℕ) (k : ℕ) :
    Continuous ((C.truncate p).bond k) :=
  hC (p + k)

/-- Telescoping of an inverse sequence `C` along a strictly increasing index map
$m \colon \mathbb{N} \to \mathbb{N}$, with level types $C_{m(k)}$ and single-step bonding maps
$f_{m(k), m(k+1)}$. -/
abbrev telescope (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) : InverseSeq.{u} where
  obj k := C.obj (m k)
  bond k := C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k)))

/-- Definitional unfolding of `Topology.InverseSeq.telescope`. -/
lemma telescope_def (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) :
    C.telescope m hm =
      { obj := fun k ↦ C.obj (m k)
        bond := fun k ↦
          C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k))) } := rfl

/-- At stage `k`, the level type of `C.telescope m hm` is `C.obj (m k)`. -/
lemma telescope_obj (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ) :
    (C.telescope m hm).obj k = C.obj (m k) := rfl

/-- At stage `k`, the single-step bonding map of `C.telescope m hm` is the multi-step bonding map
$f_{m(k), m(k+1)}$ of `C`. -/
lemma telescope_bond (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ)
    (x : C.obj (m (k + 1))) :
    (C.telescope m hm).bond k x =
      C.bondingMap (m k) (m (k + 1)) (le_of_lt (hm (Nat.lt_succ_self k))) x := rfl

/-- Multi-step bonding maps of a telescoped sequence `C.telescope m hm` agree with the bonding
maps of `C` at the telescoped indices. -/
lemma telescope_bondingMap (C : InverseSeq.{u}) (m : ℕ → ℕ) (hm : StrictMono m) {j k : ℕ}
    (h : j ≤ k) (x : C.obj (m k)) :
    (C.telescope m hm).bondingMap j k h x =
      C.bondingMap (m j) (m k) (hm.monotone h) x := by
  induction h with
  | refl => simp
  | @step l hjl ih =>
    rw [(C.telescope m hm).bondingMap_succ_right hjl, C.telescope_bond, ih, C.bondingMap_comp]

/-- Telescoping a continuous inverse sequence preserves continuity of single-step bonding maps. -/
lemma continuous_telescope_bond (C : InverseSeq.{u}) [∀ n, TopologicalSpace (C.obj n)]
    (hC : ∀ n, Continuous (C.bond n)) (m : ℕ → ℕ) (hm : StrictMono m) (k : ℕ) :
    Continuous ((C.telescope m hm).bond k) :=
  C.continuous_bondingMap hC (le_of_lt (hm (Nat.lt_succ_self k)))

end TruncateAndTelescope

end InverseSeq

end Topology
