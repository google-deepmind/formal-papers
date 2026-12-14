/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.HoleIndices
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.PathThroughConnectedSet
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.CompleteEdgeParity
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Wheel.ParityFunction
import Mathlib.Tactic.TypeStar
import Cslib.Tactic.Membership

/-!
# The attachment path configuration

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`.
Minimality of `F` gives that each `Xᵢ` either has all vertices of one wheel parity or is at most a
single rim edge. This file sets up this configuration and states the four facts that finish the
proof as properties of `G`: `X₁` and `X₂` are not both mixed, `X₁` is not mixed, some end of the
path has one rim neighbour, and the last configuration cannot occur. It then shows that together
they rule out a minimal `F` with at least two vertices. The symmetric cases come from reversing the
path.

## Main definitions

* `MixedAttachments`: the hypotheses on `F`
* `rimAttachments`: the attachments of a set on the rim
* `HasOppositeParityPair`: two vertices of opposite wheel parity
* `HasNonadjacentPair`: two nonadjacent vertices
* `AttachmentPathConfig`: the path configuration
* `AttachmentSetsNotBothMixed`: the first fact
* `FirstAttachmentsSameParity`: the second fact
* `SingleNeighbourEnd`: the third fact
* `NoSingleRimNeighbourEnd`: the fourth fact

## Main results

* `false_of_minimal_mixed_attachments`: the four facts rule out a large minimal set

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*}

/-! ### Hypotheses on the connected set -/

/-- The hypotheses of the attachment theorem on `F`: `F` is off `C` and `Y`, connected, has no
`Y`-complete vertex, and its rim attachments include two vertices of opposite wheel parity and two
distinct nonadjacent vertices. -/
@[expose] def MixedAttachments (G : SimpleGraph V) (C : List V) (Y : Set V) (F : Set V) : Prop :=
  (∀ f ∈ F, f ∉ C) ∧ (∀ f ∈ F, f ∉ Y) ∧ ConnectedSet G F ∧
    (∀ f ∈ F, ¬ VertexComplete G f Y) ∧
    (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
      OppositeWheelParity G C Y a b) ∧
    (∃ a ∈ attachments G F {u : V | u ∈ C}, ∃ b ∈ attachments G F {u : V | u ∈ C},
      a ≠ b ∧ ¬ G.Adj a b)

/-! ### Path from minimality -/

/-- A minimal set satisfying `MixedAttachments` is the interior of an induced path between two
nonadjacent rim attachments of opposite wheel parity. -/
private theorem exists_min_path {G : SimpleGraph V} {C : List V} {Y : Set V}
    {F : Set V} (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ MixedAttachments G C Y F')
    {x₁ x₂ : V}
    (hx₁ : x₁ ∈ attachments G F {u : V | u ∈ C})
    (hx₂ : x₂ ∈ attachments G F {u : V | u ∈ C})
    (hopp : OppositeWheelParity G C Y x₁ x₂) (hnadj : ¬ G.Adj x₁ x₂) :
    ∃ P : List V, IsPathFrom G P x₁ x₂ ∧ 3 ≤ P.length ∧
      F = {z : V | z ∈ interior P} := by
  classical
  obtain ⟨hx₁C, hx₁nb⟩ := hx₁
  obtain ⟨hx₂C, hx₂nb⟩ := hx₂
  have hx₁F : x₁ ∉ F := fun hmem => hFC x₁ hmem hx₁C
  have hx₂F : x₂ ∉ F := fun hmem => hFC x₂ hmem hx₂C
  obtain ⟨P, hP, h3, hint, hconn, ⟨d₁, hd₁, hadj₁⟩, ⟨d₂, hd₂, hadj₂⟩⟩ :=
    exists_path_interior_attached hFconn hopp.ne hnadj
      hx₁nb hx₂nb
  refine ⟨P, hP, h3, ?_⟩
  by_contra hne
  refine hmin {z : V | z ∈ interior P} hint (fun he => hne he.symm) ?_
  have hx₁att : x₁ ∈ attachments G {z : V | z ∈ interior P} {u : V | u ∈ C} :=
    ⟨hx₁C, ⟨d₁, hd₁, hadj₁⟩⟩
  have hx₂att : x₂ ∈ attachments G {z : V | z ∈ interior P} {u : V | u ∈ C} :=
    ⟨hx₂C, ⟨d₂, hd₂, hadj₂⟩⟩
  exact ⟨fun f hf => hFC f (hint f hf), fun f hf => hFY f (hint f hf), hconn,
    fun f hf => hFnc f (hint f hf),
    ⟨x₁, hx₁att, x₂, hx₂att, hopp⟩, ⟨x₁, hx₁att, x₂, hx₂att, hopp.ne, hnadj⟩⟩

/-! ### Subpaths obtained by dropping an interior endpoint -/

/-- The interior of a duplicate-free list has no duplicates. -/
private theorem interior_nodup {P : List V} (hnd : P.Nodup) : (interior P).Nodup :=
  List.Nodup.sublist ((List.dropLast_sublist P.tail).trans (List.tail_sublist P)) hnd

/-- The cardinality of the interior of a duplicate-free list is its length minus two. -/
private theorem ncard_interior {P : List V} (hnd : P.Nodup) :
    {z : V | z ∈ interior P}.ncard = P.length - 2 := by
  classical
  rw [← List.coe_toFinset, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (interior_nodup hnd), length_interior]

/-- Dropping the last interior vertex of `P` leaves the interior of the prefix ending there. -/
private theorem sdiff_last_eq {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    {z : V | z ∈ interior P} \ {P[P.length - 2]'(by omega)}
      = {z : V | z ∈ interior ((P.drop 0).take (P.length - 2 - 0 + 1))} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    mem_interior_slice_iff hP (show (0 : ℕ) < P.length - 2 by omega)
      (show P.length - 2 < P.length by omega)]
  constructor
  · rintro ⟨hzin, hzne⟩
    obtain ⟨k, hk, h1, h2, rfl⟩ := exists_getElem_of_mem_interior hP hzin
    refine ⟨k, hk, by omega, ?_, rfl⟩
    by_contra hcon
    have hke : k = P.length - 2 := by omega
    exact hzne ((List.Nodup.getElem_inj_iff hP.nodup).mpr hke)
  · rintro ⟨k, hk, h1, h2, rfl⟩
    refine ⟨getElem_mem_interior hP hk (by omega) (by omega), ?_⟩
    intro hcon
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp hcon
    omega

/-- Dropping the first interior vertex of `P` leaves the interior of the suffix starting there. -/
private theorem sdiff_first_eq {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    {z : V | z ∈ interior P} \ {P[1]'(by omega)}
      = {z : V | z ∈ interior ((P.drop 1).take (P.length - 1 - 1 + 1))} := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    mem_interior_slice_iff hP (show (1 : ℕ) < P.length - 1 by omega)
      (show P.length - 1 < P.length by omega)]
  constructor
  · rintro ⟨hzin, hzne⟩
    obtain ⟨k, hk, h1, h2, rfl⟩ := exists_getElem_of_mem_interior hP hzin
    refine ⟨k, hk, ?_, by omega, rfl⟩
    by_contra hcon
    have hke : k = 1 := by omega
    exact hzne ((List.Nodup.getElem_inj_iff hP.nodup).mpr hke)
  · rintro ⟨k, hk, h1, h2, rfl⟩
    refine ⟨getElem_mem_interior hP hk (by omega) (by omega), ?_⟩
    intro hcon
    have := (List.Nodup.getElem_inj_iff hP.nodup).mp hcon
    omega

/-- `F \ {f_k}` is connected: it is the interior of the path `p₁-f₁-⋯-f_k`. -/
private theorem connectedSet_sdiff_last {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    ConnectedSet G ({z : V | z ∈ interior P} \ {P[P.length - 2]'(by omega)}) := by
  rw [sdiff_last_eq hP h4]
  exact connectedSet_interior
    (isPathFrom_slice hP (show (0 : ℕ) < P.length - 2 by omega)
      (show P.length - 2 < P.length by omega))

/-- For a path `P` with at least four vertices, the interior of `P` without its first interior
vertex is connected. -/
theorem connectedSet_sdiff_first {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    ConnectedSet G ({z : V | z ∈ interior P} \ {P[1]'(by omega)}) := by
  rw [sdiff_first_eq hP h4]
  exact connectedSet_interior
    (isPathFrom_slice hP (show (1 : ℕ) < P.length - 1 by omega)
      (show P.length - 1 < P.length by omega))

/-! ### Attachment dichotomy from minimality -/

/-- A proper connected subset of a minimal `MixedAttachments` set cannot have both an
opposite-parity pair and a nonadjacent pair of rim attachments. -/
private theorem dichotomy_of_min {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V}
    (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ MixedAttachments G C Y F')
    {F' : Set V} (hsub : F' ⊆ F) (hne : F' ≠ F) (hconn : ConnectedSet G F') :
    ¬ ((∃ a ∈ attachments G F' {u : V | u ∈ C}, ∃ b ∈ attachments G F' {u : V | u ∈ C},
          OppositeWheelParity G C Y a b) ∧
       (∃ a ∈ attachments G F' {u : V | u ∈ C}, ∃ b ∈ attachments G F' {u : V | u ∈ C},
          a ≠ b ∧ ¬ G.Adj a b)) := by
  rintro ⟨h1, h2⟩
  exact hmin F' hsub hne ⟨fun f hf => hFC f (hsub hf), fun f hf => hFY f (hsub hf), hconn,
    fun f hf => hFnc f (hsub hf), h1, h2⟩

/-- When `P` has at least four vertices, the rim attachments of its interior are the union of those
of its interior without the first or last interior vertex. -/
private theorem attachments_union {G : SimpleGraph V} {C : List V} {P : List V}
    (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    attachments G {z : V | z ∈ interior P} {u : V | u ∈ C}
      = attachments G ({z : V | z ∈ interior P} \ {P[P.length - 2]'(by omega)})
            {u : V | u ∈ C}
        ∪ attachments G ({z : V | z ∈ interior P} \ {P[1]'(by omega)})
            {u : V | u ∈ C} := by
  have hnd := hP.nodup
  ext u
  constructor
  · rintro ⟨huC, f, hf, hadj⟩
    obtain ⟨k, hk, h1, h2, rfl⟩ := exists_getElem_of_mem_interior hP hf
    by_cases hkl : k = P.length - 2
    · refine Or.inr ⟨huC, _, ⟨getElem_mem_interior hP hk h1 h2, ?_⟩, hadj⟩
      intro hcon
      have := (List.Nodup.getElem_inj_iff hnd).mp hcon
      omega
    · refine Or.inl ⟨huC, _, ⟨getElem_mem_interior hP hk h1 h2, ?_⟩, hadj⟩
      intro hcon
      exact hkl ((List.Nodup.getElem_inj_iff hnd).mp hcon)
  · rintro (⟨huC, f, hf, hadj⟩ | ⟨huC, f, hf, hadj⟩)
    · exact ⟨huC, f, hf.1, hadj⟩
    · exact ⟨huC, f, hf.1, hadj⟩

/-- `f_k ∈ F`, so `F \ {f_k}` is a proper subset of `F`. -/
private theorem sdiff_last_ne {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    ({z : V | z ∈ interior P} \ {P[P.length - 2]'(by omega)})
      ≠ {z : V | z ∈ interior P} := by
  intro he
  have hmem : (P[P.length - 2]'(by omega)) ∈ {z : V | z ∈ interior P} :=
    getElem_mem_interior hP (by omega) (by omega) (by omega)
  rw [← he] at hmem
  exact hmem.2 rfl

/-- `f₁ ∈ F`, so `F \ {f₁}` is a proper subset of `F`. -/
private theorem sdiff_first_ne {G : SimpleGraph V} {P : List V} (hP : IsPathList G P)
    (h4 : 4 ≤ P.length) :
    ({z : V | z ∈ interior P} \ {P[1]'(by omega)})
      ≠ {z : V | z ∈ interior P} := by
  intro he
  have hmem : (P[1]'(by omega)) ∈ {z : V | z ∈ interior P} :=
    getElem_mem_interior hP (by omega) (by omega) (by omega)
  rw [← he] at hmem
  exact hmem.2 rfl

/-! ### Rim attachments and parity conditions -/

/-- The set of rim vertices with a neighbour in `Z`. -/
abbrev rimAttachments (G : SimpleGraph V) (C : List V) (Z : Set V) : Set V :=
  attachments G Z {u : V | u ∈ C}

/-- Some two vertices of `Z` have opposite wheel parity. -/
@[expose] def HasOppositeParityPair (G : SimpleGraph V) (C : List V) (Y : Set V) (Z : Set V) :
    Prop :=
  ∃ a ∈ Z, ∃ b ∈ Z, OppositeWheelParity G C Y a b

/-- Some two distinct vertices of `Z` are nonadjacent. -/
@[expose] def HasNonadjacentPair (G : SimpleGraph V) (Z : Set V) : Prop :=
  ∃ a ∈ Z, ∃ b ∈ Z, a ≠ b ∧ ¬ G.Adj a b

/-- The attachment path configuration. `G` is in `F₆`, `(C, Y)` is a wheel, `F` is off `C` and `Y`
with no `Y`-complete vertex, and `F` is the interior of a path `P` from `x₁` to `x₂` with at least
four vertices, whose second vertex is `f₁` and second to last is `f_k`. The rim vertices `x₁` and
`x₂` are attachments of `F`, nonadjacent, of opposite wheel parity. Each of `X₁` and `X₂` is not
both mixed and with a nonadjacent pair, and together they make up all attachments of `F`. -/
structure AttachmentPathConfig (G : SimpleGraph V) (C : List V) (Y : Set V) (F : Set V) (P : List V)
    (x₁ x₂ f₁ fk : V) : Prop where
  /-- `G` is in `F₆`. -/
  inF6 : InF6 G
  /-- `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- `F` is off the rim. -/
  notMem_C : ∀ f ∈ F, f ∉ C
  /-- `F` is off the hub. -/
  notMem_Y : ∀ f ∈ F, f ∉ Y
  /-- No vertex of `F` is `Y`-complete. -/
  not_vertexComplete : ∀ f ∈ F, ¬ VertexComplete G f Y
  /-- `P` is a path from `x₁` to `x₂`. -/
  isPathFrom : IsPathFrom G P x₁ x₂
  /-- `P` has at least four vertices. -/
  four_le_length : 4 ≤ P.length
  /-- `F` is the interior of `P`. -/
  eq_interior : F = {z : V | z ∈ interior P}
  /-- The second vertex of `P` is `f₁`. -/
  getElem?_one : P[1]? = some f₁
  /-- The second to last vertex of `P` is `f_k`. -/
  getElem?_length_sub_two : P[P.length - 2]? = some fk
  /-- `X₁` does not both have two vertices of opposite parity and two nonadjacent vertices. -/
  not_hasOppositeParityPair_and_hasNonadjacentPair₁ :
    ¬ (HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk})) ∧
      HasNonadjacentPair G (rimAttachments G C (F \ {fk})))
  /-- `X₂` does not both have two vertices of opposite parity and two nonadjacent vertices. -/
  not_hasOppositeParityPair_and_hasNonadjacentPair₂ :
    ¬ (HasOppositeParityPair G C Y (rimAttachments G C (F \ {f₁})) ∧
      HasNonadjacentPair G (rimAttachments G C (F \ {f₁})))
  /-- The attachments of `F` are those of `F \ {f_k}` and those of `F \ {f₁}`. -/
  rimAttachments_eq_union :
    rimAttachments G C F = rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁})
  /-- `x₁` is an attachment of `F`. -/
  x₁_mem_rimAttachments : x₁ ∈ rimAttachments G C F
  /-- `x₂` is an attachment of `F`. -/
  x₂_mem_rimAttachments : x₂ ∈ rimAttachments G C F
  /-- `x₁` and `x₂` have opposite wheel parity. -/
  oppositeWheelParity : OppositeWheelParity G C Y x₁ x₂
  /-- `x₁` and `x₂` are not adjacent. -/
  not_adj : ¬ G.Adj x₁ x₂

/-- In every attachment path configuration of `G`, the sets `X₁` and `X₂` do not both contain two
vertices of opposite wheel parity. -/
@[expose] def AttachmentSetsNotBothMixed (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V) (F : Set V) (P : List V) (x₁ x₂ f₁ fk : V),
    AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk →
    ¬ (HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk})) ∧ HasOppositeParityPair G C Y
        (rimAttachments G C (F \ {f₁})))

/-- In every attachment path configuration of `G`, if `AttachmentSetsNotBothMixed G` holds, then
`X₁` has no two vertices of opposite wheel parity. -/
@[expose] def FirstAttachmentsSameParity (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V) (F : Set V) (P : List V) (x₁ x₂ f₁ fk : V),
    AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk → AttachmentSetsNotBothMixed G →
    ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk}))

/-- In every attachment path configuration of `G` where `X₁` is the set of rim neighbours of `f₁`,
`X₂` is that of `f_k`, and every vertex of `X₁` has parity opposite to every vertex of `X₂`, one of
`f₁` and `f_k` has exactly one rim neighbour. -/
@[expose] def SingleNeighbourEnd (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V) (F : Set V) (P : List V) (x₁ x₂ f₁ fk : V),
    AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk →
    rimAttachments G C (F \ {fk}) = {u : V | u ∈ C ∧ G.Adj f₁ u} →
    rimAttachments G C (F \ {f₁}) = {u : V | u ∈ C ∧ G.Adj fk u} →
    (∀ a ∈ rimAttachments G C (F \ {fk}), ∀ b ∈ rimAttachments G C (F \ {f₁}), OppositeWheelParity
        G C Y a b) →
    {u : V | u ∈ C ∧ G.Adj f₁ u}.ncard = 1 ∨ {u : V | u ∈ C ∧ G.Adj fk u}.ncard = 1

/-- Build an attachment path configuration from a minimal connected set of size at least two. -/
private theorem exists_config {G : SimpleGraph V} (hG : InF6 G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    {F : Set V} (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hFcard : 2 ≤ F.ncard)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ MixedAttachments G C Y F')
    {x₁ x₂ : V} (hx₁ : x₁ ∈ rimAttachments G C F) (hx₂ : x₂ ∈ rimAttachments G C F)
    (hopp : OppositeWheelParity G C Y x₁ x₂) (hnadj : ¬ G.Adj x₁ x₂) :
    ∃ (P : List V) (f₁ fk : V), AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk := by
  classical
  obtain ⟨P, hP, h3, hFP⟩ :=
    exists_min_path hFC hFY hFconn hFnc hmin hx₁ hx₂ hopp hnadj
  have hnd : P.Nodup := hP.1.nodup
  have hcard : F.ncard = P.length - 2 := by rw [hFP]; exact ncard_interior hnd
  have h4 : 4 ≤ P.length := by omega
  refine ⟨P, P[1]'(by omega), P[P.length - 2]'(by omega), ?_⟩
  refine ⟨hG, hw, hFC, hFY, hFnc, hP, h4, hFP,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    ?_, ?_, ?_, hx₁, hx₂, hopp, hnadj⟩
  · refine dichotomy_of_min hFC hFY hFnc hmin Set.sdiff_subset ?_ ?_
    · rw [hFP]; exact sdiff_last_ne hP.1 h4
    · rw [hFP]; exact connectedSet_sdiff_last hP.1 h4
  · refine dichotomy_of_min hFC hFY hFnc hmin Set.sdiff_subset ?_ ?_
    · rw [hFP]; exact sdiff_first_ne hP.1 h4
    · rw [hFP]; exact connectedSet_sdiff_first hP.1 h4
  · rw [hFP]; exact attachments_union hP.1 h4

/-- Reversing the path of an attachment path configuration yields another configuration. -/
private theorem config_reverse {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V} {P : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) :
    AttachmentPathConfig G C Y F P.reverse x₂ x₁ fk f₁ := by
  have hL : 4 ≤ P.length := h.four_le_length
  have hlen : P.reverse.length = P.length := List.length_reverse
  have hint : {z : V | z ∈ interior P.reverse} = {z : V | z ∈ interior P} := by
    ext z; exact mem_interior_reverse
  refine ⟨h.inF6, h.isWheel, h.notMem_C, h.notMem_Y, h.not_vertexComplete,
    isPathFrom_reverse h.isPathFrom, by omega, by rw [hint]; exact h.eq_interior,
    ?_, ?_, h.not_hasOppositeParityPair_and_hasNonadjacentPair₂,
    h.not_hasOppositeParityPair_and_hasNonadjacentPair₁,
    by rw [h.rimAttachments_eq_union, Set.union_comm], h.x₂_mem_rimAttachments,
    h.x₁_mem_rimAttachments, ?_,
    fun hadj => h.not_adj hadj.symm⟩
  · have h1 : P.reverse[1]? = P[P.length - 2]? := by
      rw [List.getElem?_eq_getElem (show 1 < P.reverse.length by omega),
        List.getElem?_eq_getElem (show P.length - 2 < P.length by have := h.four_le_length; omega)]
      have := h.four_le_length
      exact congrArg some (by
        simp only [List.getElem_reverse]
        exact getElem_congr_idx P _ _ (by omega))
    rw [h1]; exact h.getElem?_length_sub_two
  · have h1 : P.reverse[P.reverse.length - 2]? = P[1]? := by
      rw [List.getElem?_eq_getElem (show P.reverse.length - 2 < P.reverse.length by
          have := h.four_le_length; omega),
        List.getElem?_eq_getElem (show 1 < P.length by have := h.four_le_length; omega)]
      have := h.four_le_length
      exact congrArg some (by
        simp only [List.getElem_reverse]
        exact getElem_congr_idx P _ _ (by omega))
    rw [h1]; exact h.getElem?_one
  · have ho := h.oppositeWheelParity
    exact ⟨ho.ne.symm, ho.right_mem, ho.left_mem, fun hs => ho.not_same (sameWheelParity_symm hs)⟩

/-! ### `f₁` and `f_k` as members of `F` -/

/-- In an attachment path configuration, `f₁` is the second vertex of `P`. -/
theorem AttachmentPathConfig.getElem_one {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V}
    {P : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) :
    (P[1]'(by have := h.four_le_length; omega)) = f₁ :=
  Option.some_injective _
    ((List.getElem?_eq_getElem (show 1 < P.length by have := h.four_le_length; omega)).symm.trans
      h.getElem?_one)

/-- In an attachment path configuration, `f_k` is the second to last vertex of `P`. -/
theorem AttachmentPathConfig.getElem_length_sub_two {G : SimpleGraph V} {C : List V} {Y : Set V} {F
    : Set V} {P : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) :
    (P[P.length - 2]'(by have := h.four_le_length; omega)) = fk :=
  Option.some_injective _
    ((List.getElem?_eq_getElem
      (show P.length - 2 < P.length by have := h.four_le_length; omega)).symm.trans
      h.getElem?_length_sub_two)

/-- In an attachment path configuration, `f₁` lies in `F`. -/
theorem AttachmentPathConfig.first_mem {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V} {P
    : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) : f₁ ∈ F := by
  have hl := h.four_le_length
  rw [h.eq_interior, ← AttachmentPathConfig.getElem_one h]
  exact getElem_mem_interior h.isPathFrom.1 (by omega) (by omega) (by omega)

/-- In an attachment path configuration, `f_k` lies in `F`. -/
theorem AttachmentPathConfig.last_mem {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V} {P :
    List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) : fk ∈ F := by
  have hl := h.four_le_length
  rw [h.eq_interior, ← AttachmentPathConfig.getElem_length_sub_two h]
  exact getElem_mem_interior h.isPathFrom.1 (by omega) (by omega) (by omega)

/-- In an attachment path configuration, `f₁ ≠ f_k`, since `F` has at least two vertices. -/
theorem AttachmentPathConfig.first_ne_last {G : SimpleGraph V} {C : List V} {Y : Set V} {F : Set V}
    {P : List V}
    {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk) : f₁ ≠ fk := by
  have hl := h.four_le_length
  intro he
  have e1 := AttachmentPathConfig.getElem_one h
  have e2 := AttachmentPathConfig.getElem_length_sub_two h
  have hidx : (P[1]'(by omega)) = (P[P.length - 2]'(by omega)) := by rw [e1, e2]; exact he
  have := (List.Nodup.getElem_inj_iff h.isPathFrom.1.nodup).mp hidx
  omega

/-! ### Separated parity classes -/

/-- When neither `X₁` nor `X₂` has mixed parity, every vertex of `X₁` has parity opposite to every
vertex of `X₂`, and the two sets are the rim neighbours of `f₁` and `f_k`. -/
private theorem cross_parity [Finite V] {G : SimpleGraph V} {C : List V} {Y : Set V}
    {F : Set V} {P : List V} {x₁ x₂ f₁ fk : V} (h : AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk)
    (h1 : ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk}))) (h2 :
        ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {f₁}))) :
    (∀ a ∈ rimAttachments G C (F \ {fk}), ∀ b ∈ rimAttachments G C (F \ {f₁}), OppositeWheelParity
        G C Y a b) ∧
      rimAttachments G C (F \ {fk}) = {u : V | u ∈ C ∧ G.Adj f₁ u} ∧
      rimAttachments G C (F \ {f₁}) = {u : V | u ∈ C ∧ G.Adj fk u} := by
  classical
  have hC : IsHoleList G C := h.isWheel.isHoleList
  have ⟨⟨⟨⟨hBerge, _⟩, _⟩, _⟩, _⟩ := h.inF6
  have heven : Even (cycCount G Y C C.length) :=
    even_cycCount_of_wheel hBerge h.isWheel
  obtain ⟨π, hπ2, hπ⟩ := exists_parity_function hC heven
  -- a mono-parity class has a single `π`-value
  have hmono : ∀ Z : Set V, ¬ HasOppositeParityPair G C Y Z → (∀ z ∈ Z, z ∈ C) →
      ∀ a ∈ Z, ∀ b ∈ Z, π a = π b := by
    intro Z hZ hZC a ha b hb
    by_cases hab : a = b
    · rw [hab]
    · have hnopp : ¬ OppositeWheelParity G C Y a b := fun hcon => hZ ⟨a, ha, b, hb, hcon⟩
      have hsame : SameWheelParity G C Y a b := by
        by_contra hcon
        exact hnopp ⟨hab, hZC a ha, hZC b hb, hcon⟩
      exact (hπ a b (hZC a ha) (hZC b hb) hab).mp hsame
  have hC₁ : ∀ z ∈ rimAttachments G C (F \ {fk}), z ∈ C := fun z hz => hz.1
  have hC₂ : ∀ z ∈ rimAttachments G C (F \ {f₁}), z ∈ C := fun z hz => hz.1
  have hm₁ := hmono _ h1 hC₁
  have hm₂ := hmono _ h2 hC₂
  -- `x₁` and `x₂` cannot lie in the same class
  have hx₁' : x₁ ∈ rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁}) :=
    h.rimAttachments_eq_union ▸ h.x₁_mem_rimAttachments
  have hx₂' : x₂ ∈ rimAttachments G C (F \ {fk}) ∪ rimAttachments G C (F \ {f₁}) :=
    h.rimAttachments_eq_union ▸ h.x₂_mem_rimAttachments
  have ho := h.oppositeWheelParity
  have hπx : π x₁ ≠ π x₂ := fun he =>
    ho.not_same ((hπ x₁ x₂ ho.left_mem ho.right_mem ho.ne).mpr he)
  -- so there are `u ∈ X₁` and `v ∈ X₂` of different `π`-value
  obtain ⟨u, hu, v, hv, huv⟩ :
      ∃ u ∈ rimAttachments G C (F \ {fk}), ∃ v ∈ rimAttachments G C (F \ {f₁}), π u ≠ π v := by
    rcases hx₁' with hA | hA <;> rcases hx₂' with hB | hB
    · exact absurd (hm₁ _ hA _ hB) hπx
    · exact ⟨x₁, hA, x₂, hB, hπx⟩
    · exact ⟨x₂, hB, x₁, hA, fun he => hπx he.symm⟩
    · exact absurd (hm₂ _ hA _ hB) hπx
  -- every cross pair is therefore of opposite wheel-parity
  have hcross : ∀ a ∈ rimAttachments G C (F \ {fk}), ∀ b ∈ rimAttachments G C (F \ {f₁}),
      OppositeWheelParity G C Y a b := by
    intro a ha b hb
    have hne : π a ≠ π b := by
      have e1 := hm₁ _ ha _ hu
      have e2 := hm₂ _ hv _ hb
      rw [e1, ← e2]; exact huv
    refine ⟨fun he => hne (by rw [he]), hC₁ a ha, hC₂ b hb, ?_⟩
    intro hs
    exact hne ((hπ a b (hC₁ a ha) (hC₂ b hb) (fun he => hne (by rw [he]))).mp hs)
  -- hence `X₁ ∩ X₂ = ∅`
  have hdisj : ∀ z, z ∈ rimAttachments G C (F \ {fk}) → z ∈ rimAttachments G C (F \ {f₁}) →
      False := by
    intro z hz₁ hz₂
    exact (hcross z hz₁ z hz₂).1 rfl
  have hf₁mem : f₁ ∈ F \ {fk} := ⟨AttachmentPathConfig.first_mem h, fun hc =>
      AttachmentPathConfig.first_ne_last h hc⟩
  have hfkmem : fk ∈ F \ {f₁} := ⟨AttachmentPathConfig.last_mem h, fun hc =>
      AttachmentPathConfig.first_ne_last h hc.symm⟩
  refine ⟨hcross, ?_, ?_⟩
  · ext w
    constructor
    · rintro hw
      obtain ⟨hwC, g, hg, hadj⟩ := hw
      refine ⟨hwC, ?_⟩
      by_cases hgf : g = f₁
      · rw [← hgf]; exact hadj.symm
      · exact absurd (hdisj w ⟨hwC, g, hg, hadj⟩ ⟨hwC, g, ⟨hg.1, hgf⟩, hadj⟩) not_false
    · rintro ⟨hwC, hadj⟩
      exact ⟨hwC, f₁, hf₁mem, hadj.symm⟩
  · ext w
    constructor
    · rintro hw
      obtain ⟨hwC, g, hg, hadj⟩ := hw
      refine ⟨hwC, ?_⟩
      by_cases hgf : g = fk
      · rw [← hgf]; exact hadj.symm
      · exact absurd (hdisj w ⟨hwC, g, ⟨hg.1, hgf⟩, hadj⟩ ⟨hwC, g, hg, hadj⟩) not_false
    · rintro ⟨hwC, hadj⟩
      exact ⟨hwC, fk, hfkmem, hadj.symm⟩

/-- Opposite wheel parity is symmetric. -/
private theorem oppositeWheelParity_symm {G : SimpleGraph V} {C : List V} {Y : Set V} {a b : V}
    (h : OppositeWheelParity G C Y a b) : OppositeWheelParity G C Y b a :=
  ⟨h.ne.symm, h.right_mem, h.left_mem, fun hs => h.not_same (sameWheelParity_symm hs)⟩

/-! ### The endgame -/

/-- In every attachment path configuration of `G` where `X₁` is the set of rim neighbours of `f₁`,
`X₂` is that of `f_k`, every vertex of `X₁` has parity opposite to every vertex of `X₂`, and `f₁`
has exactly one rim neighbour, we get a contradiction. -/
@[expose] def NoSingleRimNeighbourEnd (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V) (F : Set V) (P : List V) (x₁ x₂ f₁ fk : V),
    AttachmentPathConfig G C Y F P x₁ x₂ f₁ fk →
    rimAttachments G C (F \ {fk}) = {u : V | u ∈ C ∧ G.Adj f₁ u} →
    rimAttachments G C (F \ {f₁}) = {u : V | u ∈ C ∧ G.Adj fk u} →
    (∀ a ∈ rimAttachments G C (F \ {fk}), ∀ b ∈ rimAttachments G C (F \ {f₁}), OppositeWheelParity
        G C Y a b) →
    {u : V | u ∈ C ∧ G.Adj f₁ u}.ncard = 1 →
    False

/-- Let `G` be in `F₆` and suppose the four facts `AttachmentSetsNotBothMixed`,
`FirstAttachmentsSameParity`, `SingleNeighbourEnd` and `NoSingleRimNeighbourEnd` hold for `G`. Let
`(C, Y)` be a wheel and `F` a connected set off `C` and `Y` with no `Y`-complete vertex and at least
two vertices, such that no proper subset of `F` satisfies `MixedAttachments`. Then `F` has no two
nonadjacent attachments of opposite wheel parity. -/
theorem false_of_minimal_mixed_attachments [Finite V] {G : SimpleGraph V} (hG : InF6 G)
    (hc2 : AttachmentSetsNotBothMixed G) (hc3 : FirstAttachmentsSameParity G) (hc4 :
        SingleNeighbourEnd G) (hend : NoSingleRimNeighbourEnd G)
    {C : List V} {Y : Set V} (hw : IsWheel G C Y)
    {F : Set V} (hFC : ∀ f ∈ F, f ∉ C) (hFY : ∀ f ∈ F, f ∉ Y)
    (hFconn : ConnectedSet G F) (hFnc : ∀ f ∈ F, ¬ VertexComplete G f Y)
    (hFcard : 2 ≤ F.ncard)
    (hmin : ∀ F' : Set V, F' ⊆ F → F' ≠ F → ¬ MixedAttachments G C Y F')
    {x₁ x₂ : V}
    (hx₁ : x₁ ∈ attachments G F {u : V | u ∈ C})
    (hx₂ : x₂ ∈ attachments G F {u : V | u ∈ C})
    (hopp : OppositeWheelParity G C Y x₁ x₂) (hnadj : ¬ G.Adj x₁ x₂) :
    False := by
  classical
  obtain ⟨P, f₁, fk, hcfg⟩ :=
    exists_config hG hw hFC hFY hFconn hFnc hFcard hmin hx₁ hx₂ hopp hnadj
  have h3 : ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {fk})) :=
      hc3 C Y F P x₁ x₂ f₁ fk hcfg hc2
  have h3' : ¬ HasOppositeParityPair G C Y (rimAttachments G C (F \ {f₁})) :=
    hc3 C Y F P.reverse x₂ x₁ fk f₁ (config_reverse hcfg) hc2
  obtain ⟨hcross, hX₁, hX₂⟩ := cross_parity hcfg h3 h3'
  have hcross' : ∀ a ∈ rimAttachments G C (F \ {f₁}), ∀ b ∈ rimAttachments G C (F \ {fk}),
      OppositeWheelParity G C Y a b :=
    fun a ha b hb => oppositeWheelParity_symm (hcross b hb a ha)
  rcases hc4 C Y F P x₁ x₂ f₁ fk hcfg hX₁ hX₂ hcross with hone | hone
  · exact hend C Y F P x₁ x₂ f₁ fk hcfg hX₁ hX₂ hcross hone
  · exact hend C Y F P.reverse x₂ x₁ fk f₁ (config_reverse hcfg) hX₂ hX₁ hcross' hone

end PaperLib.PerfectGraph
