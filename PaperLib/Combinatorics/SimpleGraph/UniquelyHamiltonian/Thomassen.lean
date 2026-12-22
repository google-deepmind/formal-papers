module

public import PaperLib.Combinatorics.SimpleGraph.UniquelyHamiltonian.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Thomassen's Red-Green Lemma (Cycle and Path Forms)

This module formalizes Thomassen's red-green parity lemma for Hamiltonian cycles and Hamiltonian
paths in finite simple graphs. Given a red edge set `R` (the edges of a reference Hamiltonian cycle
or path) and a nonempty vertex subset `X` that is red-independent and weakly green-dominating,
the Pósa-rotation parity graph forces a second Hamiltonian cycle (respectively, a second Hamiltonian
path when `X` avoids both endpoints).

## Main declarations

* `SimpleGraph.IsRedIndependent`, `SimpleGraph.IsWeaklyGreenDominating`: red-independence and weak
  green-domination of a vertex set `X` relative to a red edge set `R`, with `_def` and `_iff`
  characterizations.
* `SimpleGraph.exists_isHamiltonianCycle_ne_edges_of_redGreen`,
  `SimpleGraph.two_le_hamCycleCount_of_redGreen`,
  `SimpleGraph.not_isUniquelyHamiltonian_of_redGreen`: cycle form of Thomassen's red-green lemma,
  showing `2 ≤ G.hamCycleCount` and `¬ G.IsUniquelyHamiltonian`.
* `SimpleGraph.exists_isHamiltonian_ne_of_redGreen`,
  `SimpleGraph.two_le_hamPathCount_of_redGreen`: path form of Thomassen's red-green lemma via apex
  augmentation, showing `2 ≤ G.hamPathCount a b` when `X` avoids `a` and `b`.
* Concrete witnesses on `Fin 1`, `Fin 4`, `Fin 5`, and `Fin 6` verifying non-vacuity and
  hypothesis sharpness.

## References

* Jorik Jooken, Carol T. Zamfirescu, *Counting Hamiltonian paths between prescribed vertices in
  traceable graphs with a forbidden induced subgraph*, arXiv:2606.02279 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace SimpleGraph

section RedGreenDefs

variable {V : Type*}

/-- A vertex subset `X` is **red-independent** in `G` with respect to a red edge set `R` if no
edge of `G` joining two vertices of `X` belongs to `R`. -/
def IsRedIndependent (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → G.Adj x y → s(x, y) ∉ R

/-- Definitional expansion of `SimpleGraph.IsRedIndependent`. -/
theorem isRedIndependent_def (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) :
    G.IsRedIndependent R X = (∀ ⦃x y : V⦄, x ∈ X → y ∈ X → G.Adj x y → s(x, y) ∉ R) := rfl

/-- Logical characterization of `SimpleGraph.IsRedIndependent`. -/
@[simp, grind =]
theorem isRedIndependent_iff (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) :
    G.IsRedIndependent R X ↔ ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → G.Adj x y → s(x, y) ∉ R :=
  Iff.rfl

/-- When `R ⊆ G.edgeSet`, red-independence of `X` is equivalent to no pair in `X` forming an edge
in `R`. -/
theorem isRedIndependent_iff_notMem_of_subset {G : SimpleGraph V} {R : Set (Sym2 V)} {X : Set V}
    (hR : R ⊆ G.edgeSet) :
    G.IsRedIndependent R X ↔ ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → s(x, y) ∉ R :=
  ⟨fun h _ _ hx hy hxy ↦ h hx hy (G.mem_edgeSet.mp (hR hxy)) hxy,
    fun h _ _ hx hy _ ↦ h hx hy⟩

/-- A vertex subset `X` is **weakly green-dominating** in `G` with respect to a red edge set `R`
if every neighbor `y` of a vertex `x ∈ X` along a red edge `s(x, y) ∈ R` has at least one green
neighbor `w ∈ X` (meaning `G.Adj y w` and `s(y, w) ∉ R`). -/
def IsWeaklyGreenDominating (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ X → G.Adj x y → s(x, y) ∈ R → ∃ w ∈ X, G.Adj y w ∧ s(y, w) ∉ R

/-- Definitional expansion of `SimpleGraph.IsWeaklyGreenDominating`. -/
theorem isWeaklyGreenDominating_def (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) :
    G.IsWeaklyGreenDominating R X =
      (∀ ⦃x y : V⦄, x ∈ X → G.Adj x y → s(x, y) ∈ R → ∃ w ∈ X, G.Adj y w ∧ s(y, w) ∉ R) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsWeaklyGreenDominating`. -/
@[simp, grind =]
theorem isWeaklyGreenDominating_iff (G : SimpleGraph V) (R : Set (Sym2 V)) (X : Set V) :
    G.IsWeaklyGreenDominating R X ↔
      ∀ ⦃x y : V⦄, x ∈ X → G.Adj x y → s(x, y) ∈ R → ∃ w ∈ X, G.Adj y w ∧ s(y, w) ∉ R :=
  Iff.rfl

end RedGreenDefs

section CycleThomassenHelpers

private def incFinset {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter fun w ↦ s(v, w) ∈ S

private lemma mem_incFinset {V : Type*} [Fintype V] [DecidableEq V]
    {S : Finset (Sym2 V)} {v w : V} : w ∈ incFinset S v ↔ s(v, w) ∈ S := by
  simp [incFinset]

private lemma incFinset_subset_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {S₁ S₂ : Finset (Sym2 V)} (h : S₁ ⊆ S₂) (v : V) : incFinset S₁ v ⊆ incFinset S₂ v :=
  fun _ hw ↦ mem_incFinset.mpr (h (mem_incFinset.mp hw))

private lemma incFinset_union {V : Type*} [Fintype V] [DecidableEq V]
    (S₁ S₂ : Finset (Sym2 V)) (v : V) :
    incFinset (S₁ ∪ S₂) v = incFinset S₁ v ∪ incFinset S₂ v := by
  ext w
  simp [incFinset]

private lemma incFinset_cycle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    incFinset c.edges.toFinset v = {c.snd, c.penultimate} ∧
      (incFinset c.edges.toFinset v).card = 2 := by
  have hset : incFinset c.edges.toFinset v = {c.snd, c.penultimate} := by
    ext w
    rw [mem_incFinset, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hc.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges
    · rintro (rfl | rfl)
      · exact c.mk_start_snd_mem_edges hc.not_nil
      · rw [Sym2.eq_swap]; exact c.mk_penultimate_end_mem_edges hc.not_nil
  exact ⟨hset, hset ▸ Finset.card_pair hc.snd_ne_penultimate⟩

private lemma incFinset_card_of_isHamiltonianCycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {r : V} {c : G.Walk r r} (hc : c.IsHamiltonianCycle) (v : V) :
    (incFinset c.edges.toFinset v).card = 2 := by
  have hv := hc.mem_support v
  let cv := c.rotate v hv
  have hcv : cv.IsHamiltonianCycle := hc.rotate hv
  have hedges : c.edges.toFinset = cv.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset, cv]
    exact (c.rotate_edges v hv).mem_iff.symm
  rw [hedges]
  exact (incFinset_cycle hcv.isCycle).2

private lemma incFinset_path_start {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) :
    incFinset p.edges.toFinset a = {p.snd} ∧ (incFinset p.edges.toFinset a).card = 1 := by
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hab
  have hset : incFinset p.edges.toFinset a = {p.snd} := by
    ext w
    rw [mem_incFinset, List.mem_toFinset, hp.mk_start_mem_edges_iff, Finset.mem_singleton]
    exact and_iff_left hnil
  exact ⟨hset, hset ▸ Finset.card_singleton p.snd⟩

private lemma incFinset_path_end {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b : V} {p : G.Walk a b} (hp : p.IsPath) (hab : a ≠ b) :
    incFinset p.edges.toFinset b = {p.penultimate} ∧ (incFinset p.edges.toFinset b).card = 1 := by
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hab
  have hset : incFinset p.edges.toFinset b = {p.penultimate} := by
    ext w
    rw [mem_incFinset, List.mem_toFinset, hp.mk_end_mem_edges_iff, Finset.mem_singleton]
    exact and_iff_left hnil
  exact ⟨hset, hset ▸ Finset.card_singleton p.penultimate⟩

private lemma incFinset_path_internal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a b v : V} {p : G.Walk a b} (hp : p.IsPath) (hv : v ∈ p.support)
    (hva : v ≠ a) (hvb : v ≠ b) :
    (incFinset p.edges.toFinset v).card = 2 := by
  let q := p.takeUntil v hv
  let r := p.dropUntil v hv
  have hp_eq : p = q.append r := (p.take_spec hv).symm
  have hq_nil : ¬ q.Nil := Walk.not_nil_of_ne hva.symm
  have hr_nil : ¬ r.Nil := Walk.not_nil_of_ne hvb
  have hq_path : q.IsPath := hp.takeUntil hv
  have hr_path : r.IsPath := hp.dropUntil hv
  have hne : q.penultimate ≠ r.snd := by
    have hdisj := (hp_eq ▸ hp : (q.append r).IsPath).disjoint_support_of_append hr_nil
    have h1 : q.penultimate ∈ q.support := Walk.getVert_mem_support q _
    have h2 : r.snd ∈ r.tail.support := by
      rw [Walk.support_tail_of_not_nil r hr_nil]
      exact Walk.snd_mem_tail_support hr_nil
    exact fun h ↦ hdisj (h ▸ h1) h2
  have hset : incFinset p.edges.toFinset v = {q.penultimate, r.snd} := by
    ext w
    rw [mem_incFinset, List.mem_toFinset, hp_eq, Walk.edges_append, List.mem_append,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (hw | hw)
      · exact .inl (hq_path.eq_penultimate_of_mem_edges hw)
      · exact .inr (hr_path.eq_snd_of_mem_edges hw)
    · rintro (rfl | rfl)
      · exact .inl (Sym2.eq_swap ▸ q.mk_penultimate_end_mem_edges hq_nil)
      · exact .inr (r.mk_start_snd_mem_edges hr_nil)
  rw [hset, Finset.card_pair hne]

private lemma eq_end_and_walk_of_edges_eq {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {x₀ z₁ z₂ : V} {p₁ : G.Walk x₀ z₁} {p₂ : G.Walk x₀ z₂}
    (hp₁ : p₁.IsHamiltonian) (hp₂ : p₂.IsHamiltonian) (hz₁ : z₁ ≠ x₀) (hz₂ : z₂ ≠ x₀)
    (heq : ∀ e, e ∈ p₁.edges ↔ e ∈ p₂.edges) :
    ∃ hz : z₁ = z₂, p₁ = p₂.copy rfl hz.symm := by
  have hfin : Finite V := hp₁.finite
  have hft : Fintype V := Fintype.ofFinite V
  have hset : p₁.edges.toFinset = p₂.edges.toFinset := by
    ext e
    simpa [List.mem_toFinset] using heq e
  have hz_eq : z₁ = z₂ := by
    by_contra hne
    have h1 := (incFinset_path_end hp₁.isPath hz₁.symm).2
    have h2 := incFinset_path_internal hp₂.isPath (hp₂.mem_support z₁) hz₁ hne
    rw [hset] at h1
    omega
  subst hz_eq
  exact ⟨rfl, hp₁.isPath.eq_of_mem_edges_iff hp₂.isPath heq⟩

private lemma walk_append_left_cancel {V : Type*} {G : SimpleGraph V} {u v w : V}
    (q : G.Walk u v) {r₁ r₂ : G.Walk v w} (h : q.append r₁ = q.append r₂) : r₁ = r₂ := by
  apply Walk.ext_support
  have hs := congrArg Walk.support h
  rw [Walk.support_append, Walk.support_append] at hs
  have htail := List.append_cancel_left hs
  cases r₁ with
  | nil =>
    cases r₂ with
    | nil => rfl
    | cons _ p₂ => exact absurd htail.symm (Walk.support_ne_nil p₂)
  | cons _ p₁ =>
    cases r₂ with
    | nil => exact absurd htail (Walk.support_ne_nil p₁)
    | cons _ p₂ => exact congrArg (v :: ·) htail

private lemma takeUntil_end_self {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {q : G.Walk u v} (hq : q.IsPath) :
    q.takeUntil v q.end_mem_support = q := by
  have hdrop_nil : (q.dropUntil v q.end_mem_support).Nil :=
    Walk.isPath_iff_nil.mp (hq.dropUntil q.end_mem_support)
  have hspec := q.take_spec q.end_mem_support
  cases hdrop : q.dropUntil v q.end_mem_support with
  | nil => simpa [hdrop] using hspec
  | cons _ _ =>
    exfalso
    rw [hdrop] at hdrop_nil
    exact Walk.not_nil_cons hdrop_nil

private noncomputable def posaVerts {V : Type*} [Fintype V] [DecidableEq V]
    (X : Set V) (R E' : Finset (Sym2 V)) (NR : Finset V) (G : SimpleGraph V) (x₀ y₁ : V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact E'.powerset.filter fun S ↦
    s(x₀, y₁) ∈ S ∧
    (∀ e ∈ R, (∀ v ∈ e, v ∉ X) → e ∈ S) ∧
    ∃ z ∈ NR, ∃ p : G.Walk x₀ z, p.IsHamiltonian ∧ ∀ e, e ∈ S ↔ e ∈ p.edges

private lemma mem_posaVerts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    {S : Finset (Sym2 V)} :
    S ∈ posaVerts X R E' NR G x₀ y₁ ↔
      S ⊆ E' ∧ s(x₀, y₁) ∈ S ∧
      (∀ e ∈ R, (∀ v ∈ e, v ∉ X) → e ∈ S) ∧
      ∃ z ∈ NR, ∃ p : G.Walk x₀ z, p.IsHamiltonian ∧ ∀ e, e ∈ S ↔ e ∈ p.edges := by
  classical
  rw [posaVerts, Finset.mem_filter, Finset.mem_powerset]

private noncomputable def posaEnd {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) : V :=
  Classical.choose (mem_posaVerts_iff.mp S.property).2.2.2

private lemma posaEnd_mem_NR {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) : posaEnd S ∈ NR :=
  (Classical.choose_spec (mem_posaVerts_iff.mp S.property).2.2.2).1

private noncomputable def posaPath {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) : G.Walk x₀ (posaEnd S) :=
  Classical.choose (Classical.choose_spec (mem_posaVerts_iff.mp S.property).2.2.2).2

private lemma posaPath_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) : (posaPath S).IsHamiltonian :=
  (Classical.choose_spec (Classical.choose_spec (mem_posaVerts_iff.mp S.property).2.2.2).2).1

private lemma mem_iff_mem_posaPath_edges {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) (e : Sym2 V) :
    e ∈ S.val ↔ e ∈ (posaPath S).edges :=
  (Classical.choose_spec (Classical.choose_spec (mem_posaVerts_iff.mp S.property).2.2.2).2).2 e

private lemma posaEnd_eq_of {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hx₀ : x₀ ∈ X) (hNR_disj : ∀ y ∈ NR, y ∉ X)
    (S : posaVerts X R E' NR G x₀ y₁) {z : V} (hz : z ∈ NR) (p : G.Walk x₀ z)
    (hp : p.IsHamiltonian) (hSp : ∀ e, e ∈ S.val ↔ e ∈ p.edges) :
    ∃ h : posaEnd S = z, posaPath S = p.copy rfl h.symm :=
  eq_end_and_walk_of_edges_eq (posaPath_isHamiltonian S) hp
    (fun h ↦ hNR_disj _ (posaEnd_mem_NR S) (h.symm ▸ hx₀))
    (fun h ↦ hNR_disj _ hz (h.symm ▸ hx₀))
    fun e ↦ (mem_iff_mem_posaPath_edges S e).symm.trans (hSp e)

private noncomputable def posaCand {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦
    u ∈ X ∧ u ≠ x₀ ∧ s(posaEnd S, u) ∈ E' ∧ s(posaEnd S, u) ∉ S.val

private lemma mem_posaCand_iff {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    {S : posaVerts X R E' NR G x₀ y₁} {u : V} :
    u ∈ posaCand S ↔ u ∈ X ∧ u ≠ x₀ ∧ s(posaEnd S, u) ∈ E' ∧ s(posaEnd S, u) ∉ S.val := by
  classical
  simp [posaCand]

private noncomputable def posaNextEnd {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) (u : V) (hu : u ∈ (posaPath S).support) : V :=
  ((posaPath S).dropUntil u hu).snd

private noncomputable def posaStepFinset {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (S : posaVerts X R E' NR G x₀ y₁) (u : V) (hu : u ∈ (posaPath S).support) : Finset (Sym2 V) :=
  insert s(posaEnd S, u) (S.val.erase s(u, posaNextEnd S u hu))

private lemma posaStep_spec {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hNR_disj : ∀ y ∈ NR, y ∉ X) (hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet)
    (hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR)
    (S : posaVerts X R E' NR G x₀ y₁) {u : V} (hu_cand : u ∈ posaCand S) :
    let hu_supp := (posaPath_isHamiltonian S).mem_support u
    let p' := (posaPath S).takeUntil u hu_supp |>.append
      (Walk.cons (G.mem_edgeSet.mp (hE'_sub _ (mem_posaCand_iff.mp hu_cand).2.2.1)).symm
        ((posaPath S).dropUntil u hu_supp).tail.reverse)
    posaStepFinset S u hu_supp ∈ posaVerts X R E' NR G x₀ y₁ ∧
      posaNextEnd S u hu_supp ∈ NR ∧
      p'.IsHamiltonian ∧
      (∀ e, e ∈ posaStepFinset S u hu_supp ↔ e ∈ p'.edges) ∧
      ((posaStepFinset S u hu_supp) \ S.val = {s(posaEnd S, u)}) := by
  classical
  obtain ⟨huX, hux₀, hzuE', hzuS⟩ := mem_posaCand_iff.mp hu_cand
  have hS := mem_posaVerts_iff.mp S.property
  have hp := posaPath_isHamiltonian S
  have hu_supp : u ∈ (posaPath S).support := hp.mem_support u
  let p := posaPath S
  let z := posaEnd S
  let q := p.takeUntil u hu_supp
  let r := p.dropUntil u hu_supp
  have hp_eq : p = q.append r := (p.take_spec hu_supp).symm
  have hz_NR : z ∈ NR := posaEnd_mem_NR S
  have huz_ne : u ≠ z := fun h ↦ hNR_disj z hz_NR (h ▸ huX)
  have hr_nil : ¬ r.Nil := Walk.not_nil_of_ne huz_ne
  have hr_eq : r = Walk.cons (r.adj_snd hr_nil) r.tail := (r.cons_tail_eq hr_nil).symm
  have hzu_adj : G.Adj z u := G.mem_edgeSet.mp (hE'_sub _ hzuE')
  let p' : G.Walk x₀ r.snd := q.append (Walk.cons hzu_adj.symm r.tail.reverse)
  have hp'_perm : p'.support.Perm p.support := by
    have hpsupp : p.support = q.support ++ r.tail.support := by
      conv_lhs => rw [hp_eq, hr_eq]
      simp [Walk.support_append]
    have hp'supp : p'.support = q.support ++ r.tail.support.reverse := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, Walk.support_reverse]
    rw [hpsupp, hp'supp]
    exact (List.reverse_perm r.tail.support).append_left q.support
  have hp'_ham : p'.IsHamiltonian := fun v ↦ by
    rw [hp'_perm.count_eq]
    exact hp v
  have hnodup_edges : p.edges.Nodup := hp.isPath.isTrail.edges_nodup
  have hpedges : p.edges = q.edges ++ s(u, r.snd) :: r.tail.edges := by
    conv_lhs => rw [hp_eq, hr_eq]
    simp [Walk.edges_append]
  have hqr_disj : q.edges.Disjoint (s(u, r.snd) :: r.tail.edges) := by
    rw [hpedges] at hnodup_edges
    exact List.disjoint_of_nodup_append hnodup_edges
  have hnot_q : s(u, r.snd) ∉ q.edges := fun h ↦ hqr_disj h List.mem_cons_self
  have hnot_rt : s(u, r.snd) ∉ r.tail.edges := by
    rw [hpedges] at hnodup_edges
    exact (List.nodup_cons.mp hnodup_edges.of_append_right).1
  have hnext_def : posaNextEnd S u hu_supp = r.snd := rfl
  have hp'_edges : ∀ e, e ∈ posaStepFinset S u hu_supp ↔ e ∈ p'.edges := fun e ↦ by
    rw [posaStepFinset, hnext_def]
    change e ∈ insert s(z, u) (S.val.erase s(u, r.snd)) ↔ e ∈ p'.edges
    rw [Finset.mem_insert, Finset.mem_erase, mem_iff_mem_posaPath_edges]
    have hp'_ed : p'.edges = q.edges ++ s(z, u) :: r.tail.edges.reverse := by
      dsimp only [p']
      rw [Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, Sym2.eq_swap (a := u) (b := z)]
    rw [hp'_ed, List.mem_append, List.mem_cons, List.mem_reverse]
    have hmem_p : e ∈ p.edges ↔ e ∈ q.edges ∨ e = s(u, r.snd) ∨ e ∈ r.tail.edges := by
      rw [hpedges, List.mem_append, List.mem_cons]
    rw [hmem_p]
    by_cases he : e = s(z, u)
    · subst he; simp
    · simp only [he, false_or]
      constructor
      · rintro ⟨hne_u, hq | rfl | hr⟩
        · exact .inl hq
        · exact absurd rfl hne_u
        · exact .inr hr
      · rintro (hq | hr)
        · exact ⟨fun h ↦ hnot_q (h ▸ hq), .inl hq⟩
        · exact ⟨fun h ↦ hnot_rt (h ▸ hr), .inr (.inr hr)⟩
  have huNext_ne_x₀ : r.snd ≠ x₀ := by
    have hdisj := (hp_eq ▸ hp.isPath : (q.append r).IsPath).disjoint_support_of_append hr_nil
    have h1 : x₀ ∈ q.support := q.start_mem_support
    have h2 : r.snd ∈ r.tail.support := by
      rw [Walk.support_tail_of_not_nil r hr_nil]
      exact Walk.snd_mem_tail_support hr_nil
    exact fun h ↦ hdisj (h.symm ▸ h1) h2
  have hxy₁_ne : s(x₀, y₁) ≠ s(u, r.snd) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact hux₀ hx.symm
    · exact huNext_ne_x₀ hx.symm
  have hsnd_mem_E' : s(u, r.snd) ∈ E' := by
    apply hS.1
    rw [mem_iff_mem_posaPath_edges, hpedges]
    simp
  have huNext_NR : r.snd ∈ NR := hE'_NR huX hsnd_mem_E'
  have hmem_P : posaStepFinset S u hu_supp ∈ posaVerts X R E' NR G x₀ y₁ := by
    rw [mem_posaVerts_iff]
    refine ⟨?_, ?_, ?_, r.snd, huNext_NR, p', hp'_ham, hp'_edges⟩
    · intro e he
      rw [posaStepFinset, hnext_def, Finset.mem_insert, Finset.mem_erase] at he
      rcases he with rfl | ⟨_, heS⟩
      · exact hzuE'
      · exact hS.1 heS
    · rw [posaStepFinset, hnext_def, Finset.mem_insert, Finset.mem_erase]
      exact .inr ⟨hxy₁_ne, hS.2.1⟩
    · intro e heR heX
      rw [posaStepFinset, hnext_def, Finset.mem_insert, Finset.mem_erase]
      refine .inr ⟨?_, hS.2.2.1 e heR heX⟩
      intro heq
      rw [heq] at heX
      exact heX u (Sym2.mem_mk_left u r.snd) huX
  have hsdiff : (posaStepFinset S u hu_supp) \ S.val = {s(z, u)} := by
    ext e
    simp only [posaStepFinset, hnext_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨_, heS⟩, henot⟩
      · rfl
      · exact absurd heS henot
    · rintro rfl
      exact ⟨.inl rfl, hzuS⟩
  exact ⟨hmem_P, huNext_NR, hp'_ham, hp'_edges, hsdiff⟩

private noncomputable def posaStep {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hNR_disj : ∀ y ∈ NR, y ∉ X) (hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet)
    (hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR)
    (S : posaVerts X R E' NR G x₀ y₁) (u : V) (hu_cand : u ∈ posaCand S) :
    posaVerts X R E' NR G x₀ y₁ :=
  ⟨posaStepFinset S u ((posaPath_isHamiltonian S).mem_support u),
    (posaStep_spec hNR_disj hE'_sub hE'_NR S hu_cand).1⟩

private lemma posaStep_ne_self {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hNR_disj : ∀ y ∈ NR, y ∉ X) (hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet)
    (hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR)
    (S : posaVerts X R E' NR G x₀ y₁) (u : V) (hu_cand : u ∈ posaCand S) :
    posaStep hNR_disj hE'_sub hE'_NR S u hu_cand ≠ S := by
  intro heq
  have hmem : s(posaEnd S, u) ∈ (posaStep hNR_disj hE'_sub hE'_NR S u hu_cand).val := by
    simp [posaStep, posaStepFinset]
  rw [heq] at hmem
  exact (mem_posaCand_iff.mp hu_cand).2.2.2 hmem

private lemma posaStep_inj {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hNR_disj : ∀ y ∈ NR, y ∉ X) (hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet)
    (hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR)
    (S : posaVerts X R E' NR G x₀ y₁) {u₁ u₂ : V}
    (h₁ : u₁ ∈ posaCand S) (h₂ : u₂ ∈ posaCand S)
    (heq : posaStep hNR_disj hE'_sub hE'_NR S u₁ h₁ =
      posaStep hNR_disj hE'_sub hE'_NR S u₂ h₂) : u₁ = u₂ := by
  have hs1 := (posaStep_spec hNR_disj hE'_sub hE'_NR S h₁).2.2.2.2
  have hs2 := (posaStep_spec hNR_disj hE'_sub hE'_NR S h₂).2.2.2.2
  have hval : (posaStep hNR_disj hE'_sub hE'_NR S u₁ h₁).val =
      (posaStep hNR_disj hE'_sub hE'_NR S u₂ h₂).val := congrArg Subtype.val heq
  change posaStepFinset S u₁ _ = posaStepFinset S u₂ _ at hval
  have hsing : ({s(posaEnd S, u₁)} : Finset (Sym2 V)) = {s(posaEnd S, u₂)} := by
    rw [← hs1, ← hs2, hval]
  have hsym := Finset.singleton_injective hsing
  rcases Sym2.eq_iff.mp hsym with ⟨_, hu⟩ | ⟨hzu, _⟩
  · exact hu
  · exact absurd (hzu ▸ (mem_posaCand_iff.mp h₂).1) (hNR_disj _ (posaEnd_mem_NR S))

private lemma posaStep_invol {V : Type*} [Fintype V] [DecidableEq V]
    {X : Set V} {R E' : Finset (Sym2 V)} {NR : Finset V} {G : SimpleGraph V} {x₀ y₁ : V}
    (hx₀ : x₀ ∈ X) (hNR_disj : ∀ y ∈ NR, y ∉ X) (hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet)
    (hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR)
    (S : posaVerts X R E' NR G x₀ y₁) (u : V) (hu_cand : u ∈ posaCand S) :
    let S' := posaStep hNR_disj hE'_sub hE'_NR S u hu_cand
    ∃ hu' : u ∈ posaCand S', posaStep hNR_disj hE'_sub hE'_NR S' u hu' = S := by
  classical
  have hspec := posaStep_spec hNR_disj hE'_sub hE'_NR S hu_cand
  obtain ⟨huX, hux₀, hzuE', _⟩ := mem_posaCand_iff.mp hu_cand
  let p := posaPath S
  let z := posaEnd S
  have hu_supp : u ∈ p.support := (posaPath_isHamiltonian S).mem_support u
  let q := p.takeUntil u hu_supp
  let r := p.dropUntil u hu_supp
  let uNext := r.snd
  have hzu_adj : G.Adj z u := G.mem_edgeSet.mp (hE'_sub _ hzuE')
  let t : G.Walk u uNext := Walk.cons hzu_adj.symm r.tail.reverse
  let p' : G.Walk x₀ uNext := q.append t
  let S' := posaStep hNR_disj hE'_sub hE'_NR S u hu_cand
  have huNext_NR : uNext ∈ NR := hspec.2.1
  have hp'_ham : p'.IsHamiltonian := hspec.2.2.1
  have hp'_edges : ∀ e, e ∈ S'.val ↔ e ∈ p'.edges := hspec.2.2.2.1
  obtain ⟨hz', hp'copy⟩ := posaEnd_eq_of hx₀ hNR_disj S' huNext_NR p' hp'_ham hp'_edges
  have hmem_uNext : s(u, uNext) ∈ S.val := by
    have hr_nil : ¬ r.Nil := Walk.not_nil_of_ne fun h ↦
      hNR_disj z (posaEnd_mem_NR S) (by change posaEnd S ∈ X; rw [← h]; exact huX)
    rw [mem_iff_mem_posaPath_edges]
    change s(u, uNext) ∈ p.edges
    rw [← p.take_spec hu_supp, Walk.edges_append, List.mem_append]
    exact .inr (r.mk_start_snd_mem_edges hr_nil)
  have hmem_uNext_E' : s(uNext, u) ∈ E' := by
    rw [Sym2.eq_swap]; exact (mem_posaVerts_iff.mp S.property).1 hmem_uNext
  have hnotmem_S' : s(uNext, u) ∉ S'.val := by
    rw [hp'_edges]
    have hnodup : p.edges.Nodup := (posaPath_isHamiltonian S).isPath.isTrail.edges_nodup
    have hr_nil : ¬ r.Nil := Walk.not_nil_of_ne fun h ↦
      hNR_disj z (posaEnd_mem_NR S) (by change posaEnd S ∈ X; rw [← h]; exact huX)
    have hpedges : p.edges = q.edges ++ s(u, uNext) :: r.tail.edges := by
      have hp_eq : p = q.append (Walk.cons (r.adj_snd hr_nil) r.tail) := by
        rw [r.cons_tail_eq hr_nil, p.take_spec hu_supp]
      conv_lhs => rw [hp_eq]
      change (q.append (Walk.cons (r.adj_snd hr_nil) r.tail)).edges =
        q.edges ++ s(u, r.snd) :: r.tail.edges
      simp [Walk.edges_append]
    rw [hpedges] at hnodup
    have hnot_q : s(uNext, u) ∉ q.edges := by
      rw [Sym2.eq_swap]
      exact fun h ↦ List.disjoint_of_nodup_append hnodup h List.mem_cons_self
    have hnot_rt : s(uNext, u) ∉ r.tail.edges := by
      rw [Sym2.eq_swap]
      exact (List.nodup_cons.mp hnodup.of_append_right).1
    have hne_zu : s(uNext, u) ≠ s(u, z) := by
      intro heq
      rw [Sym2.eq_swap, heq, Sym2.eq_swap] at hmem_uNext
      exact (mem_posaCand_iff.mp hu_cand).2.2.2 hmem_uNext
    simp only [p', t, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse, List.mem_append,
      List.mem_cons, List.mem_reverse]
    rintro (h | h | h)
    · exact hnot_q h
    · exact hne_zu h
    · exact hnot_rt h
  have hu' : u ∈ posaCand S' := by
    rw [mem_posaCand_iff, hz']
    exact ⟨huX, hux₀, hmem_uNext_E', hnotmem_S'⟩
  refine ⟨hu', Subtype.ext ?_⟩
  have hu_supp' : u ∈ (posaPath S').support := (posaPath_isHamiltonian S').mem_support u
  have hdrop_eq : ((posaPath S').dropUntil u hu_supp').snd = z := by
    have hq_path : q.IsPath := (posaPath_isHamiltonian S).isPath.takeUntil hu_supp
    have hp'_take : p'.takeUntil u (hp'_ham.mem_support u) = q := by
      rw [Walk.takeUntil_append_of_mem_left _ _ q.end_mem_support]
      exact takeUntil_end_self hq_path
    have hp'_drop : p'.dropUntil u (hp'_ham.mem_support u) = t := by
      apply walk_append_left_cancel q
      conv_lhs => rw [← hp'_take, p'.take_spec (hp'_ham.mem_support u)]
    have hcopy_drop : (p'.copy rfl hz'.symm).dropUntil u
        (by rw [← hp'copy]; exact hu_supp') =
        (p'.dropUntil u (hp'_ham.mem_support u)).copy rfl hz'.symm :=
      Walk.dropUntil_copy p' rfl hz'.symm _
    have hsnd_copy : ∀ {a b b' : V} (w : G.Walk a b) (hb : b = b'),
        (w.copy rfl hb).snd = w.snd := by
      intro _ _ _ w hb; subst hb; rfl
    have h1 : (posaPath S').dropUntil u hu_supp' =
        (p'.copy rfl hz'.symm).dropUntil u (by rw [← hp'copy]; exact hu_supp') := by
      simp only [hp'copy]
    rw [h1, hcopy_drop, hsnd_copy, hp'_drop]
    dsimp only [t]
    rw [Walk.snd_cons]
  change posaStepFinset S' u hu_supp' = S.val
  rw [posaStepFinset, posaNextEnd, hdrop_eq, hz']
  have hS'_eq : S'.val = insert s(z, u) (S.val.erase s(u, uNext)) := rfl
  have hnot_er : s(u, z) ∉ S.val.erase s(u, uNext) := fun h ↦
    (mem_posaCand_iff.mp hu_cand).2.2.2 (Sym2.eq_swap ▸ Finset.mem_of_mem_erase h)
  rw [hS'_eq, Sym2.eq_swap (a := z) (b := u), Finset.erase_insert hnot_er,
    Sym2.eq_swap (a := uNext) (b := u), Finset.insert_erase hmem_uNext]

end CycleThomassenHelpers

section CycleTheorem

/-- **Thomassen's Red-Green Lemma (Cycle Form)**: if `c` is a Hamiltonian cycle in `G` and `X` is a
nonempty vertex subset that is red-independent and weakly green-dominating with respect to
`c.edges`, then `G` has a second Hamiltonian cycle with a distinct edge set. -/
theorem exists_isHamiltonianCycle_ne_edges_of_redGreen {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {r : V} {c : G.Walk r r} (hc : c.IsHamiltonianCycle)
    {X : Set V} (hXne : X.Nonempty)
    (hred : G.IsRedIndependent {e | e ∈ c.edges} X)
    (hgreen : G.IsWeaklyGreenDominating {e | e ∈ c.edges} X) :
    ∃ c' : G.Walk r r, c'.IsHamiltonianCycle ∧ c'.edges.toFinset ≠ c.edges.toFinset := by
  classical
  have hfin : Finite V := hc.finite
  have hft : Fintype V := Fintype.ofFinite V
  by_contra! huniq
  obtain ⟨x₀, hx₀⟩ := hXne
  let c₀ := c.rotate x₀ (hc.mem_support x₀)
  have hc₀ : c₀.IsHamiltonianCycle := hc.rotate (hc.mem_support x₀)
  have hc₀_edges : c₀.edges.toFinset = c.edges.toFinset := by
    ext e
    simp only [List.mem_toFinset, c₀]
    exact (c.rotate_edges x₀ (hc.mem_support x₀)).mem_iff
  let R : Finset (Sym2 V) := c₀.edges.toFinset
  have hR_mem : ∀ e, e ∈ R ↔ e ∈ c.edges := fun e ↦ by
    rw [show R = c₀.edges.toFinset from rfl, hc₀_edges, List.mem_toFinset]
  have hR_sub : (R : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    c.edges_subset_edgeSet ((hR_mem e).mp (Finset.mem_coe.mp he))
  have hredR : ∀ ⦃x y : V⦄, x ∈ X → y ∈ X → s(x, y) ∉ R := fun x y hx hy hmem ↦
    hred hx hy (G.mem_edgeSet.mp (hR_sub (Finset.mem_coe.mpr hmem)))
      ((hR_mem _).mp hmem)
  have hgreenR : ∀ ⦃x y : V⦄, x ∈ X → s(x, y) ∈ R → ∃ w ∈ X, G.Adj y w ∧ s(y, w) ∉ R :=
    fun x y hx hmem ↦ by
      have hadj : G.Adj x y := G.mem_edgeSet.mp (hR_sub (Finset.mem_coe.mpr hmem))
      obtain ⟨w, hwX, hwy, hnot⟩ := hgreen hx hadj ((hR_mem _).mp hmem)
      exact ⟨w, hwX, hwy, fun h ↦ hnot ((hR_mem _).mp h)⟩
  let NR : Finset V := Finset.univ.filter fun y ↦ ∃ x ∈ X, s(x, y) ∈ R
  have hmem_NR : ∀ {y}, y ∈ NR ↔ ∃ x ∈ X, s(x, y) ∈ R := fun {y} ↦ by simp [NR]
  have hNR_disj : ∀ y ∈ NR, y ∉ X := fun y hy hyX ↦ by
    obtain ⟨x, hxX, hxy⟩ := hmem_NR.mp hy
    exact hredR hxX hyX hxy
  let g : V → V := fun y ↦
    if hy : y ∈ NR then
      Classical.choose (hgreenR (Classical.choose_spec (hmem_NR.mp hy)).1
        (Classical.choose_spec (hmem_NR.mp hy)).2)
    else x₀
  have hg_spec : ∀ {y}, y ∈ NR → g y ∈ X ∧ G.Adj y (g y) ∧ s(y, g y) ∉ R := fun {y} hy ↦ by
    simp only [g, hy, dite_true]
    exact Classical.choose_spec (hgreenR (Classical.choose_spec (hmem_NR.mp hy)).1
      (Classical.choose_spec (hmem_NR.mp hy)).2)
  let E_green : Finset (Sym2 V) := NR.image fun y ↦ s(y, g y)
  let E' : Finset (Sym2 V) := R ∪ E_green
  have hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet := by
    intro e he
    rw [Finset.mem_union] at he
    rcases he with heR | heG
    · exact hR_sub heR
    · obtain ⟨y, hyNR, rfl⟩ := Finset.mem_image.mp heG
      exact (hg_spec hyNR).2.1
  have hE'_NR : ∀ {u v : V}, u ∈ X → s(u, v) ∈ E' → v ∈ NR := by
    intro u v huX huv
    rw [Finset.mem_union] at huv
    rcases huv with huvR | huvG
    · exact hmem_NR.mpr ⟨u, huX, huvR⟩
    · obtain ⟨y, hyNR, hsym⟩ := Finset.mem_image.mp huvG
      rcases Sym2.eq_iff.mp hsym with ⟨hyu, _⟩ | ⟨hyv, _⟩
      · exact absurd (hyu ▸ huX) (hNR_disj y hyNR)
      · exact hyv ▸ hyNR
  let y₁ := c₀.snd
  let y₀ := c₀.penultimate
  let PType := posaVerts X R E' NR G x₀ y₁
  let S₀_val : Finset (Sym2 V) := R.erase s(x₀, y₀)
  have hy₁_ne_y₀ : y₁ ≠ y₀ := hc₀.isCycle.snd_ne_penultimate
  have hy₁_ne_x₀ : y₁ ≠ x₀ := (c₀.adj_snd hc₀.not_nil).ne.symm
  have hy₀_ne_x₀ : y₀ ≠ x₀ := (c₀.adj_penultimate hc₀.not_nil).ne
  have hy₀_mem_R : s(x₀, y₀) ∈ R := by
    rw [Sym2.eq_swap]; exact List.mem_toFinset.mpr (c₀.mk_penultimate_end_mem_edges hc₀.not_nil)
  have hy₁_mem_R : s(x₀, y₁) ∈ R :=
    List.mem_toFinset.mpr (c₀.mk_start_snd_mem_edges hc₀.not_nil)
  have hy₀_NR : y₀ ∈ NR := hmem_NR.mpr ⟨x₀, hx₀, hy₀_mem_R⟩
  have hS₀_edges : ∀ e, e ∈ S₀_val ↔ e ∈ c₀.dropLast.edges := fun e ↦ by
    have hconcat : c₀.dropLast.concat (c₀.adj_penultimate hc₀.not_nil) = c₀ :=
      c₀.concat_dropLast (c₀.adj_penultimate hc₀.not_nil)
    have hnodup := hc₀.isCycle.edges_nodup
    rw [← hconcat, Walk.edges_concat, List.nodup_concat] at hnodup
    have hcd : c₀.edges = c₀.dropLast.edges ++ [s(y₀, x₀)] := by
      conv_lhs => rw [← hconcat, Walk.edges_concat, List.concat_eq_append]
    simp only [S₀_val, Finset.mem_erase, List.mem_toFinset, R, hcd, List.mem_append,
      List.mem_singleton]
    rw [Sym2.eq_swap (a := x₀) (b := y₀)]
    constructor
    · rintro ⟨hne, hmem | heq⟩
      · exact hmem
      · exact absurd heq hne
    · intro hmem
      exact ⟨fun h ↦ hnodup.1 (h ▸ hmem), .inl hmem⟩
  have hS₀_mem : S₀_val ∈ posaVerts X R E' NR G x₀ y₁ := by
    rw [mem_posaVerts_iff]
    refine ⟨(Finset.erase_subset _ _).trans Finset.subset_union_left, ?_, ?_, y₀, hy₀_NR,
      c₀.dropLast, hc₀.isHamiltonian_dropLast, hS₀_edges⟩
    · rw [Finset.mem_erase]
      refine ⟨?_, hy₁_mem_R⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
      · exact hy₁_ne_y₀ h
      · exact hy₀_ne_x₀ h.symm
    · intro e heR heX
      rw [Finset.mem_erase]
      refine ⟨?_, heR⟩
      intro heq
      rw [heq] at heX
      exact heX x₀ (Sym2.mem_mk_left x₀ y₀) hx₀
  let S₀ : PType := ⟨S₀_val, hS₀_mem⟩
  have hcard_cand : ∀ S : PType,
      (posaCand S).card = if S = S₀ then 1 else 2 := by
    intro S
    let z := posaEnd S
    have hz_NR : z ∈ NR := posaEnd_mem_NR S
    have hE'z_card : (incFinset E' z).card = 3 := by
      have hincG : incFinset E_green z = {g z} := by
        ext w
        rw [mem_incFinset, Finset.mem_singleton]
        constructor
        · intro hmem
          obtain ⟨y, hyNR, hsym⟩ := Finset.mem_image.mp hmem
          rcases Sym2.eq_iff.mp hsym with ⟨hyz, hgw⟩ | ⟨_, hgz⟩
          · rw [← hgw, hyz]
          · exact absurd (hgz ▸ (hg_spec hyNR).1) (hNR_disj z hz_NR)
        · rintro rfl
          exact Finset.mem_image.mpr ⟨z, hz_NR, rfl⟩
      have hdisj_g : g z ∉ incFinset R z := fun hmem ↦
        (hg_spec hz_NR).2.2 (mem_incFinset.mp hmem)
      rw [show E' = R ∪ E_green from rfl, incFinset_union, hincG, Finset.union_comm,
        Finset.singleton_union, Finset.card_insert_of_notMem hdisj_g]
      have hRz := incFinset_card_of_isHamiltonianCycle hc₀ z
      rw [show R = c₀.edges.toFinset from rfl]
      omega
    have hSz_card : (incFinset S.val z).card = 1 := by
      have hset : S.val = (posaPath S).edges.toFinset := by
        ext e; rw [List.mem_toFinset]; exact mem_iff_mem_posaPath_edges S e
      rw [hset]
      exact (incFinset_path_end (posaPath_isHamiltonian S).isPath
        (fun h ↦ hNR_disj z hz_NR (by change posaEnd S ∈ X; rw [← h]; exact hx₀))).2
    let Next : Finset V := incFinset E' z \ incFinset S.val z
    have hNext_card : Next.card = 2 := by
      have hsub := incFinset_subset_of_subset (mem_posaVerts_iff.mp S.property).1 z
      rw [Finset.card_sdiff_of_subset hsub, hE'z_card, hSz_card]
    have hNext_sub_X : ∀ w ∈ Next, w ∈ X := fun w hw ↦ by
      rw [Finset.mem_sdiff, mem_incFinset, mem_incFinset] at hw
      rcases Finset.mem_union.mp hw.1 with hwR | hwG
      · by_contra hwX
        exact hw.2 ((mem_posaVerts_iff.mp S.property).2.2.1 s(z, w) hwR (fun v hv ↦ by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hNR_disj z hz_NR
          · exact hwX))
      · obtain ⟨y, hyNR, hsym⟩ := Finset.mem_image.mp hwG
        rcases Sym2.eq_iff.mp hsym with ⟨_, hgw⟩ | ⟨_, hgz⟩
        · exact hgw ▸ (hg_spec hyNR).1
        · exact absurd (hgz ▸ (hg_spec hyNR).1) (hNR_disj z hz_NR)
    have hcand_eq : posaCand S = Next.erase x₀ := by
      ext w
      rw [mem_posaCand_iff, Finset.mem_erase, Finset.mem_sdiff, mem_incFinset, mem_incFinset]
      constructor
      · rintro ⟨_, hwne, hwE', hwS⟩
        exact ⟨hwne, hwE', hwS⟩
      · rintro ⟨hwne, hwE', hwS⟩
        exact ⟨hNext_sub_X w (Finset.mem_sdiff.mpr ⟨mem_incFinset.mpr hwE',
          fun h ↦ hwS (mem_incFinset.mp h)⟩), hwne, hwE', hwS⟩
    have hx₀_mem_iff : x₀ ∈ Next ↔ S = S₀ := by
      rw [Finset.mem_sdiff, mem_incFinset, mem_incFinset]
      constructor
      · rintro ⟨hx₀E', hx₀S⟩
        have hzx₀_adj : G.Adj z x₀ := G.mem_edgeSet.mp (hE'_sub _ hx₀E')
        have h3 : 3 ≤ Fintype.card V := by
          rw [← hc₀.length_eq]; exact hc₀.isCycle.three_le_length
        let cyc := Walk.cons hzx₀_adj (posaPath S)
        have hcyc : cyc.IsHamiltonianCycle :=
          (posaPath_isHamiltonian S).cons_of_adj h3 hzx₀_adj
        have hcyc_R : cyc.edges.toFinset = R := by
          let cyc_r := cyc.rotate r (hcyc.mem_support r)
          have hcyc_r : cyc_r.IsHamiltonianCycle := hcyc.rotate (hcyc.mem_support r)
          have heq1 : cyc.edges.toFinset = cyc_r.edges.toFinset := by
            ext e; simp only [List.mem_toFinset, cyc_r]
            exact (cyc.rotate_edges r (hcyc.mem_support r)).mem_iff.symm
          rw [heq1, huniq cyc_r hcyc_r]
          exact hc₀_edges.symm
        have h_ins : insert s(z, x₀) S.val = R := by
          rw [← hcyc_R]
          ext e
          simp only [cyc, Walk.edges_cons, List.toFinset_cons, Finset.mem_insert,
            List.mem_toFinset, mem_iff_mem_posaPath_edges]
        have hS_erase : S.val = R.erase s(z, x₀) := by
          rw [← h_ins, Finset.erase_insert hx₀S]
        have hz_inc : z ∈ incFinset R x₀ := by
          rw [mem_incFinset, Sym2.eq_swap, ← h_ins]
          exact Finset.mem_insert_self _ _
        have hz_pair : z = y₁ ∨ z = y₀ := by
          have := (incFinset_cycle hc₀.isCycle).1
          rw [show c₀.edges.toFinset = R from rfl] at this
          rw [this, Finset.mem_insert, Finset.mem_singleton] at hz_inc
          exact hz_inc
        have hz_ne_y₁ : z ≠ y₁ := fun heq ↦ by
          rw [heq, Sym2.eq_swap] at hx₀S
          exact hx₀S (mem_posaVerts_iff.mp S.property).2.1
        have hz_eq : z = y₀ := hz_pair.resolve_left hz_ne_y₁
        apply Subtype.ext
        rw [hS_erase, hz_eq, Sym2.eq_swap]
      · rintro rfl
        have hz_eq : posaEnd S₀ = y₀ :=
          (posaEnd_eq_of hx₀ hNR_disj S₀ hy₀_NR c₀.dropLast hc₀.isHamiltonian_dropLast
            hS₀_edges).1
        change s(posaEnd S₀, x₀) ∈ E' ∧ s(posaEnd S₀, x₀) ∉ S₀_val
        rw [hz_eq, Sym2.eq_swap]
        exact ⟨Finset.mem_union_left _ hy₀_mem_R, Finset.notMem_erase _ _⟩
    rw [hcand_eq]
    split_ifs with hS₀
    · rw [Finset.card_erase_of_mem (hx₀_mem_iff.mpr hS₀), hNext_card]
    · rw [Finset.erase_eq_of_notMem (mt hx₀_mem_iff.mp hS₀), hNext_card]
  let Λ : SimpleGraph PType :=
    { Adj := fun S₁ S₂ ↦ ∃ (u : V) (hu : u ∈ posaCand S₁),
        posaStep hNR_disj hE'_sub hE'_NR S₁ u hu = S₂
      symm := ⟨fun _ _ ⟨u, hu, heq⟩ ↦ by
        obtain ⟨hu', heq'⟩ := posaStep_invol hx₀ hNR_disj hE'_sub hE'_NR _ u hu
        exact ⟨u, heq ▸ hu', by subst heq; exact heq'⟩⟩
      loopless := ⟨fun S ⟨u, hu, heq⟩ ↦ posaStep_ne_self hNR_disj hE'_sub hE'_NR S u hu heq⟩ }
  have hdeg : ∀ S : PType, Λ.degree S = (posaCand S).card := fun S ↦ by
    rw [← card_neighborFinset_eq_degree]
    symm
    refine Finset.card_bij (fun u hu ↦ posaStep hNR_disj hE'_sub hE'_NR S u hu)
      (fun u hu ↦ by rw [mem_neighborFinset]; exact ⟨u, hu, rfl⟩)
      (fun _ h₁ _ h₂ heq ↦ posaStep_inj hNR_disj hE'_sub hE'_NR S h₁ h₂ heq) ?_
    intro S' hS'
    rw [mem_neighborFinset] at hS'
    obtain ⟨u, hu, heq⟩ := hS'
    exact ⟨u, hu, heq⟩
  have hhand := Λ.sum_degrees_eq_twice_card_edges
  have hsum : ∑ S : PType, Λ.degree S =
      Λ.degree S₀ + ∑ S ∈ Finset.univ.erase S₀, Λ.degree S :=
    (Finset.add_sum_erase Finset.univ (fun S ↦ Λ.degree S) (Finset.mem_univ S₀)).symm
  have hdeg0 : Λ.degree S₀ = 1 := by
    rw [hdeg, hcard_cand]
    simp
  have hdeg_other : ∑ S ∈ Finset.univ.erase S₀, Λ.degree S =
      2 * (Finset.univ.erase S₀).card := by
    have hconst : ∀ S ∈ Finset.univ.erase S₀, Λ.degree S = 2 := fun S hS ↦ by
      rw [hdeg, hcard_cand]
      split_ifs with heq
      · exact absurd heq (Finset.ne_of_mem_erase hS)
      · rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hdeg0, hdeg_other] at hsum
  omega

/-- Cycle-count corollary of Thomassen's red-green lemma: a graph admitting a Hamiltonian cycle `c`
and a nonempty red-independent, weakly green-dominating subset `X` has `2 ≤ G.hamCycleCount`. -/
theorem two_le_hamCycleCount_of_redGreen {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V} {c : G.Walk r r} (hc : c.IsCycle)
    (hsupp : ∀ v, v ∈ c.support) {X : Set V} (hXne : X.Nonempty)
    (hred : G.IsRedIndependent {e | e ∈ c.edges} X)
    (hgreen : G.IsWeaklyGreenDominating {e | e ∈ c.edges} X) :
    2 ≤ G.hamCycleCount := by
  classical
  have hhc : c.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hc, hsupp⟩
  obtain ⟨c', hc', hne⟩ := exists_isHamiltonianCycle_ne_edges_of_redGreen hhc hXne hred hgreen
  have hmem1 : c.edges.toFinset ∈ G.hamCycleEdgeSets :=
    mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨r, c, hhc, fun _ ↦ List.mem_toFinset⟩
  have hmem2 : c'.edges.toFinset ∈ G.hamCycleEdgeSets :=
    mem_hamCycleEdgeSets_iff_isHamiltonianCycle.mpr ⟨r, c', hc', fun _ ↦ List.mem_toFinset⟩
  rw [hamCycleCount_def]
  exact Finset.one_lt_card.mpr ⟨_, hmem2, _, hmem1, hne⟩

/-- Unique-Hamiltonicity obstruction from Thomassen's red-green lemma: a graph admitting a
Hamiltonian cycle `c` and a nonempty red-independent, weakly green-dominating subset `X` is not
uniquely Hamiltonian. -/
theorem not_isUniquelyHamiltonian_of_redGreen {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : V} {c : G.Walk r r} (hc : c.IsCycle)
    (hsupp : ∀ v, v ∈ c.support) {X : Set V} (hXne : X.Nonempty)
    (hred : G.IsRedIndependent {e | e ∈ c.edges} X)
    (hgreen : G.IsWeaklyGreenDominating {e | e ∈ c.edges} X) :
    ¬ G.IsUniquelyHamiltonian := by
  rw [isUniquelyHamiltonian_def, ← hamCycleCount_def]
  have h2 := two_le_hamCycleCount_of_redGreen hc hsupp hXne hred hgreen
  omega

end CycleTheorem

section PathTheorem

private def apexPathGraph {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph (Option V) where
  Adj u v := match u, v with
    | some x, some y => G.Adj x y
    | none, some y => y = a ∨ y = b
    | some x, none => x = a ∨ x = b
    | none, none => False
  symm.symm u v := by
    cases u <;> cases v <;> simp [adj_comm]
  loopless.irrefl u := by
    cases u <;> simp

private def someApexHom {V : Type*} (G : SimpleGraph V) (a b : V) :
    G →g apexPathGraph G a b where
  toFun := Option.some
  map_rel' h := h

private def ofApexWalk {V : Type*} {G : SimpleGraph V} {a b : V} :
    ∀ {u v : V} (q : (apexPathGraph G a b).Walk (some u) (some v)),
      none ∉ q.support → G.Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := some _) hadj q, hnone =>
    .cons hadj (ofApexWalk q fun h ↦ hnone (by simp [h]))
  | _, _, .cons (v := none) _ _, hnone =>
    absurd (by simp) hnone

private lemma support_ofApexWalk {V : Type*} {G : SimpleGraph V} {a b : V} :
    ∀ {u v : V} (q : (apexPathGraph G a b).Walk (some u) (some v)) (hnone : none ∉ q.support),
      (ofApexWalk q hnone).support.map Option.some = q.support
  | _, _, .nil, _ => by simp [ofApexWalk]
  | u, _, .cons (v := some _) _ q', hnone => by
    have ih := support_ofApexWalk q' fun h ↦ hnone (by simp [h])
    simp only [ofApexWalk]
    exact congrArg (some u :: ·) ih
  | _, _, .cons (v := none) _ _, hnone => absurd (by simp) hnone

private lemma edges_ofApexWalk {V : Type*} {G : SimpleGraph V} {a b : V} :
    ∀ {u v : V} (q : (apexPathGraph G a b).Walk (some u) (some v)) (hnone : none ∉ q.support),
      (ofApexWalk q hnone).edges.map (Sym2.map Option.some) = q.edges
  | _, _, .nil, _ => by simp [ofApexWalk]
  | u, _, .cons (v := some w) _ q', hnone => by
    have ih := edges_ofApexWalk q' fun h ↦ hnone (by simp [h])
    simp only [ofApexWalk]
    exact congrArg (s(some u, some w) :: ·) ih
  | _, _, .cons (v := none) _ _, hnone => absurd (by simp) hnone

/-- **Thomassen's Red-Green Lemma (Path Form)**: if `p` is a Hamiltonian `a`-`b` path in `G` and
`X ⊆ V \ {a, b}` is nonempty, red-independent, and weakly green-dominating with respect to
`p.edges`, then `G` contains a second Hamiltonian `a`-`b` path `p' ≠ p`. -/
theorem exists_isHamiltonian_ne_of_redGreen {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsHamiltonian)
    {X : Set V} (hXne : X.Nonempty) (haX : a ∉ X) (hbX : b ∉ X)
    (hred : G.IsRedIndependent {e | e ∈ p.edges} X)
    (hgreen : G.IsWeaklyGreenDominating {e | e ∈ p.edges} X) :
    ∃ p' : G.Walk a b, p'.IsHamiltonian ∧ p' ≠ p := by
  have hab : a ≠ b := by
    rintro rfl
    have hnil : p.Nil := Walk.isPath_iff_nil.mp hp.isPath
    obtain ⟨x, hx⟩ := hXne
    have hx_supp := hp.mem_support x
    rw [Walk.nil_iff_support_eq.mp hnil, List.mem_singleton] at hx_supp
    exact haX (hx_supp ▸ hx)
  let GApex := apexPathGraph G a b
  let ι := someApexHom G a b
  let pApex : GApex.Walk (some a) (some b) := p.map ι
  have hpApex_path : pApex.IsPath := hp.isPath.map (Option.some_injective V)
  have hnone_pApex : none ∉ pApex.support := by
    simp [pApex, ι, someApexHom]
  have hadj_na : GApex.Adj none (some a) := Or.inl rfl
  have hadj_bn : GApex.Adj (some b) none := Or.inr rfl
  let c : GApex.Walk none none := Walk.cons hadj_na (pApex.concat hadj_bn)
  have hpApex_edges : pApex.edges = p.edges.map (Sym2.map Option.some) := Walk.edges_map ι p
  have hc_edges : c.edges =
      s(none, some a) :: (p.edges.map (Sym2.map Option.some) ++ [s(some b, none)]) := by
    simp [c, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, hpApex_edges]
  have hc_edges_iff : ∀ u v : V, s(some u, some v) ∈ c.edges ↔ s(u, v) ∈ p.edges := fun u v ↦ by
    have h1 : s(some u, some v) ≠ s(none, some a) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
    have h2 : s(some u, some v) ≠ s(some b, none) := fun h ↦ by
      rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
    rw [hc_edges, List.mem_cons, List.mem_append, List.mem_singleton]
    simp only [h1, h2, false_or, or_false, List.mem_map]
    constructor
    · rintro ⟨e, he, heq⟩
      induction e using Sym2.ind with
      | _ x y =>
        change s(some x, some y) = s(some u, some v) at heq
        rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy; exact he
        · obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy
          rwa [Sym2.eq_swap]
    · intro he
      exact ⟨s(u, v), he, rfl⟩
  have hc_cyc : c.IsHamiltonianCycle := by
    have htail_path : (pApex.concat hadj_bn).IsPath := hpApex_path.concat hnone_pApex hadj_bn
    have hnotmem : s(none, some a) ∉ (pApex.concat hadj_bn).edges := by
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton,
        hpApex_edges, List.mem_map]
      rintro (⟨e, _, heq⟩ | h)
      · induction e using Sym2.ind with
        | _ x y =>
          change s(some x, some y) = s(none, some a) at heq
          rcases Sym2.eq_iff.mp heq with ⟨h', _⟩ | ⟨_, h'⟩ <;> cases h'
      · rcases Sym2.eq_iff.mp h with ⟨h', _⟩ | ⟨_, h'⟩
        · cases h'
        · exact hab (Option.some.inj h')
    have hcyc : c.IsCycle := (Walk.cons_isCycle_iff _ _).mpr ⟨htail_path, hnotmem⟩
    refine Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hcyc, fun w ↦ ?_⟩
    cases w with
    | none => exact c.start_mem_support
    | some v =>
      simp only [c, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
      refine .inr (.inl ?_)
      simp only [pApex, Walk.support_map, List.mem_map, ι, someApexHom]
      exact ⟨v, hp.mem_support v, rfl⟩
  let XApex : Set (Option V) := Option.some '' X
  have hXApex_ne : XApex.Nonempty := hXne.image Option.some
  have hredApex : GApex.IsRedIndependent {e | e ∈ c.edges} XApex := by
    rintro uA vA ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hadj hmem
    exact hred hu hv hadj ((hc_edges_iff u v).mp hmem)
  have hgreenApex : GApex.IsWeaklyGreenDominating {e | e ∈ c.edges} XApex := by
    rintro xA yA ⟨x, hx, rfl⟩ hadj hmem
    cases yA with
    | none =>
      change s(some x, none) ∈ c.edges at hmem
      rw [hc_edges, List.mem_cons, List.mem_append, List.mem_singleton, List.mem_map] at hmem
      rcases hmem with h1 | ⟨e, _, heq⟩ | h1
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
        · cases h'
        · exact absurd (Option.some.inj h' ▸ hx) haX
      · induction e using Sym2.ind with
        | _ u v =>
          change s(some u, some v) = s(some x, none) at heq
          rcases Sym2.eq_iff.mp heq with ⟨_, h'⟩ | ⟨h', _⟩ <;> cases h'
      · rcases Sym2.eq_iff.mp h1 with ⟨h', _⟩ | ⟨h', _⟩
        · exact absurd (Option.some.inj h' ▸ hx) hbX
        · cases h'
    | some y =>
      have hadj' : G.Adj x y := hadj
      obtain ⟨w, hwX, hwy, hnot⟩ := hgreen hx hadj' ((hc_edges_iff x y).mp hmem)
      exact ⟨some w, ⟨w, hwX, rfl⟩, hwy, fun h ↦ hnot ((hc_edges_iff y w).mp h)⟩
  obtain ⟨c₁, hc₁, hc₁_ne⟩ :=
    exists_isHamiltonianCycle_ne_edges_of_redGreen hc_cyc hXApex_ne hredApex hgreenApex
  have hnb_none : ∀ w, GApex.Adj none w → w = some a ∨ w = some b := fun w hw ↦ by
    cases w with
    | none => exact False.elim hw
    | some v => exact hw.elim (fun h ↦ .inl (congrArg some h)) (fun h ↦ .inr (congrArg some h))
  have hsnd_c₁ : c₁.snd = some a ∨ c₁.snd = some b := hnb_none _ (c₁.adj_snd hc₁.not_nil)
  have hpen_c₁ : c₁.penultimate = some a ∨ c₁.penultimate = some b :=
    hnb_none _ (c₁.adj_penultimate hc₁.not_nil).symm
  have hne_c₁ := hc₁.isCycle.snd_ne_penultimate
  obtain ⟨c₂, hc₂, hc₂_ne, hsnd_c₂, hpen_c₂⟩ :
      ∃ c₂ : GApex.Walk none none, c₂.IsHamiltonianCycle ∧
        c₂.edges.toFinset ≠ c.edges.toFinset ∧ c₂.snd = some a ∧ c₂.penultimate = some b := by
    rcases hsnd_c₁ with hs | hs <;> rcases hpen_c₁ with hp' | hp'
    · exact absurd (hs.trans hp'.symm) hne_c₁
    · exact ⟨c₁, hc₁, hc₁_ne, hs, hp'⟩
    · refine ⟨c₁.reverse, hc₁.reverse, ?_, ?_, ?_⟩
      · simpa using hc₁_ne
      · simpa using hp'
      · simpa using hs
    · exact absurd (hs.trans hp'.symm) hne_c₁
  have htail_nil : ¬ c₂.tail.Nil := by
    intro hnil
    have heq := hnil.eq
    rw [hsnd_c₂] at heq
    cases heq
  have hpen_tail : c₂.tail.penultimate = some b := by
    have hcons := c₂.cons_tail_eq hc₂.not_nil
    rw [← hcons, Walk.penultimate_cons_of_not_nil _ _ htail_nil] at hpen_c₂
    exact hpen_c₂
  let qApex : GApex.Walk (some a) (some b) := c₂.tail.dropLast.copy hsnd_c₂ hpen_tail
  have hnone_qApex : none ∉ qApex.support := by
    intro hmem
    rw [Walk.support_copy] at hmem
    have hnd := hc₂.isHamiltonian_tail.isPath.support_nodup
    rw [← c₂.tail.support_dropLast_concat htail_nil, List.nodup_append'] at hnd
    exact hnd.2.2 hmem List.mem_cons_self
  let p' : G.Walk a b := ofApexWalk qApex hnone_qApex
  have hp'_supp : p'.support.map Option.some = qApex.support :=
    support_ofApexWalk qApex hnone_qApex
  have hp'_path : p'.IsPath := by
    rw [Walk.isPath_def]
    have hq_nd : qApex.support.Nodup := by
      rw [Walk.support_copy]
      exact hc₂.isHamiltonian_tail.isPath.dropLast.support_nodup
    rw [← hp'_supp] at hq_nd
    exact List.Nodup.of_map Option.some hq_nd
  have hp'_ham : p'.IsHamiltonian := by
    refine hp'_path.isHamiltonian_of_mem fun v ↦ ?_
    have hv_tail : some v ∈ c₂.tail.support := hc₂.isHamiltonian_tail.mem_support (some v)
    rw [← c₂.tail.support_dropLast_concat htail_nil, List.mem_append,
      List.mem_singleton] at hv_tail
    have hv_qApex : some v ∈ qApex.support := by
      rw [Walk.support_copy]
      exact hv_tail.resolve_right (by simp)
    rw [← hp'_supp, List.mem_map] at hv_qApex
    obtain ⟨w, hw, hweq⟩ := hv_qApex
    exact Option.some.inj hweq ▸ hw
  have hne_edges : p'.edges.toFinset ≠ p.edges.toFinset := by
    intro heq_edges
    have hqApex_pApex : qApex.edges.toFinset = pApex.edges.toFinset := by
      have hm1 := edges_ofApexWalk qApex hnone_qApex
      ext e
      simp only [List.mem_toFinset, ← hm1, hpApex_edges, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (Finset.ext_iff.mp heq_edges x).mp (List.mem_toFinset.mpr hx) |>
          List.mem_toFinset.mp, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, (Finset.ext_iff.mp heq_edges x).mpr (List.mem_toFinset.mpr hx) |>
          List.mem_toFinset.mp, rfl⟩
    have hc₂_eq_c : c₂.edges.toFinset = c.edges.toFinset := by
      have hc₂_edges : c₂.edges =
          s(none, some a) :: (qApex.edges ++ [s(some b, none)]) := by
        have h1 := c₂.cons_tail_eq hc₂.not_nil
        have h2 := c₂.tail.concat_dropLast (c₂.tail.adj_penultimate htail_nil)
        conv_lhs => rw [← h1, Walk.edges_cons, ← h2, Walk.edges_concat]
        simp [qApex, hsnd_c₂, hpen_tail]
      have hc_edges' : c.edges = s(none, some a) :: (pApex.edges ++ [s(some b, none)]) := by
        simp [c]
      ext e
      simp only [List.mem_toFinset, hc₂_edges, hc_edges', List.mem_cons, List.mem_append]
      have hiff : e ∈ qApex.edges ↔ e ∈ pApex.edges := by
        simpa [List.mem_toFinset] using Finset.ext_iff.mp hqApex_pApex e
      rw [hiff]
    exact hc₂_ne hc₂_eq_c
  refine ⟨p', hp'_ham, fun hpp' ↦ hne_edges (by rw [hpp'])⟩

/-- Path-count corollary of Thomassen's red-green lemma: if `p` is a Hamiltonian `a`-`b` path and
`X ⊆ V \ {a, b}` is nonempty, red-independent, and weakly green-dominating with respect to
`p.edges`, then `2 ≤ G.hamPathCount a b`. -/
theorem two_le_hamPathCount_of_redGreen {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    (hsupp : ∀ v, v ∈ p.support) {X : Set V} (hXne : X.Nonempty)
    (haX : a ∉ X) (hbX : b ∉ X)
    (hred : G.IsRedIndependent {e | e ∈ p.edges} X)
    (hgreen : G.IsWeaklyGreenDominating {e | e ∈ p.edges} X) :
    2 ≤ G.hamPathCount a b := by
  classical
  have hhp : p.IsHamiltonian := hp.isHamiltonian_of_mem hsupp
  obtain ⟨p', hp', hne⟩ := exists_isHamiltonian_ne_of_redGreen hhp hXne haX hbX hred hgreen
  have hmem1 : p.edges.toFinset ∈ G.hamPathEdgeSets a b :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hhp, fun _ ↦ List.mem_toFinset⟩
  have hmem2 : p'.edges.toFinset ∈ G.hamPathEdgeSets a b :=
    mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p', hp', fun _ ↦ List.mem_toFinset⟩
  have hne_set : p'.edges.toFinset ≠ p.edges.toFinset := fun heq ↦
    hne (hp'.isPath.eq_of_mem_edges_iff hp fun e ↦ by
      simpa [List.mem_toFinset] using Finset.ext_iff.mp heq e)
  rw [hamPathCount_def]
  exact Finset.one_lt_card.mpr ⟨_, hmem2, _, hmem1, hne_set⟩

end PathTheorem

section Witnesses

/-- Positive cycle witness on `Fin 6` (minimal order for red-green cycles): in `K₆`, the set
`{0, 3}` is nonempty, red-independent, and weakly green-dominating relative to `0-1-2-3-4-5-0`,
forcing `2 ≤ (⊤ : SimpleGraph (Fin 6)).hamCycleCount`. -/
theorem top_fin_six_redGreen_hamCycleCount :
    let G : SimpleGraph (Fin 6) := ⊤
    let c : G.Walk 0 0 :=
      Walk.cons' 0 1 0 (by decide) <| Walk.cons' 1 2 0 (by decide) <|
      Walk.cons' 2 3 0 (by decide) <| Walk.cons' 3 4 0 (by decide) <|
      Walk.cons' 4 5 0 (by decide) <| Walk.cons' 5 0 0 (by decide) Walk.nil
    let X : Set (Fin 6) := {0, 3}
    X.Nonempty ∧ G.IsRedIndependent {e | e ∈ c.edges} X ∧
      G.IsWeaklyGreenDominating {e | e ∈ c.edges} X ∧ 2 ≤ G.hamCycleCount := by
  let G : SimpleGraph (Fin 6) := ⊤
  let c : G.Walk 0 0 :=
    Walk.cons' 0 1 0 (by decide) <| Walk.cons' 1 2 0 (by decide) <|
    Walk.cons' 2 3 0 (by decide) <| Walk.cons' 3 4 0 (by decide) <|
    Walk.cons' 4 5 0 (by decide) <| Walk.cons' 5 0 0 (by decide) Walk.nil
  let X : Set (Fin 6) := {0, 3}
  have hcyc : c.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    refine ⟨by decide, by decide, by decide⟩
  have hsupp : ∀ v : Fin 6, v ∈ c.support := by decide
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have hred : G.IsRedIndependent {e | e ∈ c.edges} X := by
    intro x y hx hy hadj
    revert x y hx hy hadj
    decide
  have hgreen : G.IsWeaklyGreenDominating {e | e ∈ c.edges} X := by
    intro x y hx hadj hmem
    revert x y hx hadj hmem
    decide
  exact ⟨hXne, hred, hgreen, two_le_hamCycleCount_of_redGreen hcyc hsupp hXne hred hgreen⟩

/-- Positive path witness on `Fin 6`: in `K₆`, the set `{1, 4}` avoids endpoints `0` and `5` and
is nonempty, red-independent, and weakly green-dominating relative to `0-1-2-3-4-5`, forcing
`2 ≤ (⊤ : SimpleGraph (Fin 6)).hamPathCount 0 5`. -/
theorem top_fin_six_redGreen_hamPathCount :
    let G : SimpleGraph (Fin 6) := ⊤
    let p : G.Walk 0 5 :=
      Walk.cons' 0 1 5 (by decide) <| Walk.cons' 1 2 5 (by decide) <|
      Walk.cons' 2 3 5 (by decide) <| Walk.cons' 3 4 5 (by decide) <|
      Walk.cons' 4 5 5 (by decide) Walk.nil
    let X : Set (Fin 6) := {1, 4}
    X.Nonempty ∧ (0 : Fin 6) ∉ X ∧ (5 : Fin 6) ∉ X ∧
      G.IsRedIndependent {e | e ∈ p.edges} X ∧
      G.IsWeaklyGreenDominating {e | e ∈ p.edges} X ∧ 2 ≤ G.hamPathCount 0 5 := by
  let G : SimpleGraph (Fin 6) := ⊤
  let p : G.Walk 0 5 :=
    Walk.cons' 0 1 5 (by decide) <| Walk.cons' 1 2 5 (by decide) <|
    Walk.cons' 2 3 5 (by decide) <| Walk.cons' 3 4 5 (by decide) <|
    Walk.cons' 4 5 5 (by decide) Walk.nil
  let X : Set (Fin 6) := {1, 4}
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    decide
  have hsupp : ∀ v : Fin 6, v ∈ p.support := by decide
  have hXne : X.Nonempty := ⟨1, by simp [X]⟩
  have h0 : (0 : Fin 6) ∉ X := by decide
  have h5 : (5 : Fin 6) ∉ X := by decide
  have hred : G.IsRedIndependent {e | e ∈ p.edges} X := by
    intro x y hx hy hadj
    revert x y hx hy hadj
    decide
  have hgreen : G.IsWeaklyGreenDominating {e | e ∈ p.edges} X := by
    intro x y hx hadj hmem
    revert x y hx hadj hmem
    decide
  exact ⟨hXne, h0, h5, hred, hgreen,
    two_le_hamPathCount_of_redGreen hp hsupp hXne h0 h5 hred hgreen⟩

/-- Sharpness witness on `Fin 4`: `cycleGraph 4` is uniquely Hamiltonian (`hamCycleCount = 1`) and
`{0, 2}` is nonempty and red-independent relative to `0-1-2-3-0`, showing that weak green
domination cannot be dropped. -/
theorem cycleGraph_four_red_indep_not_green :
    let c : (cycleGraph 4).Walk 0 0 :=
      Walk.cons' 0 1 0 (by decide) <| Walk.cons' 1 2 0 (by decide) <|
      Walk.cons' 2 3 0 (by decide) <| Walk.cons' 3 0 0 (by decide) Walk.nil
    let X : Set (Fin 4) := {0, 2}
    X.Nonempty ∧ (cycleGraph 4).IsRedIndependent {e | e ∈ c.edges} X ∧
      ¬ (cycleGraph 4).IsWeaklyGreenDominating {e | e ∈ c.edges} X ∧
      (cycleGraph 4).IsUniquelyHamiltonian ∧ (cycleGraph 4).hamCycleCount = 1 := by
  let c : (cycleGraph 4).Walk 0 0 :=
    Walk.cons' 0 1 0 (by decide) <| Walk.cons' 1 2 0 (by decide) <|
    Walk.cons' 2 3 0 (by decide) <| Walk.cons' 3 0 0 (by decide) Walk.nil
  let X : Set (Fin 4) := {0, 2}
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have hred : (cycleGraph 4).IsRedIndependent {e | e ∈ c.edges} X := by
    intro x y hx hy hadj
    revert x y hx hy hadj
    decide
  have hngreen : ¬ (cycleGraph 4).IsWeaklyGreenDominating {e | e ∈ c.edges} X := by
    intro hgreen
    obtain ⟨w, hwX, hwy, hnot⟩ := @hgreen 0 1 (by simp [X]) (by decide) (by decide)
    revert w hwX hwy hnot
    decide
  have hUH : (cycleGraph 4).IsUniquelyHamiltonian := isUniquelyHamiltonian_cycleGraph (by decide)
  exact ⟨hXne, hred, hngreen, hUH, hUH⟩

/-- Sharpness witness on `Fin 5`: `cycleGraph 5` has a unique Hamiltonian `0`-`4` path
(`hamPathCount 0 4 = 1`) and `{1, 3}` is nonempty, avoids `{0, 4}`, and is red-independent,
showing that weak green domination cannot be dropped in the path form. -/
theorem cycleGraph_five_path_red_indep_not_green :
    let p : (cycleGraph 5).Walk 0 4 :=
      Walk.cons' 0 1 4 (by decide) <| Walk.cons' 1 2 4 (by decide) <|
      Walk.cons' 2 3 4 (by decide) <| Walk.cons' 3 4 4 (by decide) Walk.nil
    let X : Set (Fin 5) := {1, 3}
    X.Nonempty ∧ (0 : Fin 5) ∉ X ∧ (4 : Fin 5) ∉ X ∧
      (cycleGraph 5).IsRedIndependent {e | e ∈ p.edges} X ∧
      ¬ (cycleGraph 5).IsWeaklyGreenDominating {e | e ∈ p.edges} X ∧
      (cycleGraph 5).hamPathCount 0 4 = 1 := by
  let p : (cycleGraph 5).Walk 0 4 :=
    Walk.cons' 0 1 4 (by decide) <| Walk.cons' 1 2 4 (by decide) <|
    Walk.cons' 2 3 4 (by decide) <| Walk.cons' 3 4 4 (by decide) Walk.nil
  let X : Set (Fin 5) := {1, 3}
  have hp : p.IsHamiltonian := by
    rw [Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
    exact ⟨(Walk.isPath_def p).mpr (by decide), by decide⟩
  have hXne : X.Nonempty := ⟨1, by simp [X]⟩
  have h0 : (0 : Fin 5) ∉ X := by decide
  have h4 : (4 : Fin 5) ∉ X := by decide
  have hred : (cycleGraph 5).IsRedIndependent {e | e ∈ p.edges} X := by
    intro x y hx hy hadj
    revert x y hx hy hadj
    decide
  have hngreen : ¬ (cycleGraph 5).IsWeaklyGreenDominating {e | e ∈ p.edges} X := by
    intro hgreen
    obtain ⟨w, hwX, hwy, hnot⟩ := @hgreen 1 0 (by simp [X]) (by decide) (by decide)
    revert w hwX hwy hnot
    decide
  have hcount : (cycleGraph 5).hamPathCount 0 4 = 1 := by
    have hle := hamPathCount_le_hamCycleCount (G := cycleGraph 5) (by decide) (by decide :
      (cycleGraph 5).Adj 0 4)
    have hUH : (cycleGraph 5).hamCycleCount = 1 := isUniquelyHamiltonian_cycleGraph (by decide)
    have hge : 1 ≤ (cycleGraph 5).hamPathCount 0 4 := by
      rw [hamPathCount_def, Finset.one_le_card]
      exact ⟨p.edges.toFinset, mem_hamPathEdgeSets_iff_isHamiltonian.mpr
        ⟨p, hp, fun _ ↦ List.mem_toFinset⟩⟩
    omega
  exact ⟨hXne, h0, h4, hred, hngreen, hcount⟩

/-- Endpoint-disjointness sharpness witness on `Fin 1`: when `a ∈ X` and `b ∈ X` are allowed,
`X = {0}` satisfies `X.Nonempty`, red-independence, and weak green-domination on the trivial
Hamiltonian walk `Walk.nil` of `⊤ : SimpleGraph (Fin 1)`, yet `hamPathCount 0 0 = 1`. -/
theorem top_fin_one_endpoint_in_X_sharpness :
    let G : SimpleGraph (Fin 1) := ⊤
    let p : G.Walk 0 0 := Walk.nil
    let X : Set (Fin 1) := {0}
    p.IsHamiltonian ∧ X.Nonempty ∧ (0 : Fin 1) ∈ X ∧
      G.IsRedIndependent {e | e ∈ p.edges} X ∧
      G.IsWeaklyGreenDominating {e | e ∈ p.edges} X ∧ G.hamPathCount 0 0 = 1 := by
  let G : SimpleGraph (Fin 1) := ⊤
  let p : G.Walk 0 0 := Walk.nil
  let X : Set (Fin 1) := {0}
  have hp : p.IsHamiltonian := Walk.IsHamiltonian.of_subsingleton
  have hXne : X.Nonempty := ⟨0, by simp [X]⟩
  have h0 : (0 : Fin 1) ∈ X := by simp [X]
  have hred : G.IsRedIndependent {e | e ∈ p.edges} X := fun _ _ _ _ h ↦
    absurd (Subsingleton.elim _ _) h
  have hgreen : G.IsWeaklyGreenDominating {e | e ∈ p.edges} X := fun _ _ _ hadj _ ↦
    absurd (Subsingleton.elim _ _) hadj
  have hcount : G.hamPathCount 0 0 = 1 := by
    rw [hamPathCount_def, Finset.card_eq_one]
    refine ⟨p.edges.toFinset, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_hamPathEdgeSets_iff_isHamiltonian.mpr ⟨p, hp, fun _ ↦ List.mem_toFinset⟩,
        fun S hS ↦ ?_⟩⟩
    obtain ⟨q, hq, hSq⟩ := mem_hamPathEdgeSets_iff_isHamiltonian.mp hS
    have hqp : q = p := hq.isPath.eq_of_mem_edges_iff hp.isPath fun e ↦ by
      have hqnil : q.Nil := Walk.isPath_iff_nil.mp hq.isPath
      have hq_empty : q.edges = [] := Walk.edges_eq_nil.mpr hqnil
      simp [p, hq_empty]
    ext e
    simpa [List.mem_toFinset, hqp] using hSq e
  exact ⟨hp, hXne, h0, hred, hgreen, hcount⟩

end Witnesses

end SimpleGraph
