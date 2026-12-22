module

public import PaperLib.Probability.GraphicalModel.BayesianNetwork
public import PaperLib.InformationTheory.Entropy.IMeasure

import PaperLib.Probability.GraphicalModel.ColliderWalk
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Weak Transitivity, Finite Semi-Graphoids, and Recursive Basis Soundness

Pearl's weak transitivity law for d-separation on directed acyclic graphs, finite semi-graphoid
closures, Geiger–Verma–Pearl recursive bases induced by topological orderings, polymatroid
conditional mutual information soundness, and semi-graphoid derivability completeness of
d-separation.

## Main declarations

- `Digraph.IsAcyclic.dSeparated_weak_transitivity`, `Digraph.IsSink.dSeparated_erase_of_dSeparated`
- `ProbabilityTheory.IsFinsetSemiGraphoid`, `ProbabilityTheory.SemiGraphoidClosure`,
  `ProbabilityTheory.SemiGraphoidClosure.mono`,
  `ProbabilityTheory.SemiGraphoidClosure.map_embedding`
- `Digraph.parentFinset`, `Digraph.prefixFinset`, `Digraph.recursiveTriple`,
  `Digraph.recursiveBasis`, `Digraph.dSeparated_of_mem_recursiveBasis`,
  `Digraph.dSeparated_of_semiGraphoidClosure_recursiveBasis`
- `InformationTheory.IsPolymatroidRank.isFinsetSemiGraphoid_condMutualInfo_eq_zero`,
  `InformationTheory.IsPolymatroidRank.condMutualInfo_eq_zero_of_semiGraphoidClosure`
- `ProbabilityTheory.dSeparated_imp_semiGraphoidClosure_recursiveBasis`

## References

* Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*, arXiv:2310.13942
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Relation
open scoped BigOperators

namespace Digraph

section WeakTransitivity

variable {V : Type*}

private lemma toSimpleGraphInclusive_adj_iff' {D : Digraph V} {u v : V} :
    D.toSimpleGraphInclusive.Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) := by
  simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]

private lemma adj_toSimpleGraphInclusive_of_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) : D.toSimpleGraphInclusive.Adj u v :=
  toSimpleGraphInclusive_adj_iff'.mpr ⟨hD.isLoopless.ne_of_adj huv, .inl huv⟩

private lemma getVert_append_of_le {G : SimpleGraph V} {a x b : V} (p : G.Walk a x)
    (q : G.Walk x b) {i : ℕ} (hi : i ≤ p.length) : (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_of_ge {G : SimpleGraph V} {a x b : V} (p : G.Walk a x)
    (q : G.Walk x b) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  simp only [SimpleGraph.Walk.getVert_append, not_lt_of_ge hi, ↓reduceIte]

private lemma length_cons_nil {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (SimpleGraph.Walk.cons h .nil).length = 1 := rfl

/-- **Weak transitivity of d-separation (Pearl 1988)**: in an acyclic digraph `D`, if `X` and `Y`
are d-separated given `Z` and also d-separated given `insert γ Z` for a vertex `γ ∉ X ∪ Y ∪ Z`,
then either `X` and `{γ}` are d-separated given `Z`, or `{γ}` and `Y` are d-separated given `Z`.
-/
theorem IsAcyclic.dSeparated_weak_transitivity {D : Digraph V} (hD : D.IsAcyclic)
    {X Y Z : Set V} {γ : V} (hγX : γ ∉ X) (hγY : γ ∉ Y) (hγZ : γ ∉ Z)
    (h1 : D.DSeparated X Y Z) (h2 : D.DSeparated X Y (insert γ Z)) :
    D.DSeparated X {γ} Z ∨ D.DSeparated {γ} Y Z := by
  by_contra hnot; push Not at hnot; obtain ⟨hn1, hn2⟩ := hnot
  rw [dSeparated_iff] at hn1 hn2; push Not at hn1 hn2
  obtain ⟨x, hx, γ₁, hγ₁, p, hp⟩ := hn1; obtain ⟨γ₂, hγ₂, y, hy, q, hq⟩ := hn2
  rw [Set.mem_singleton_iff] at hγ₁ hγ₂; subst γ₁ γ₂
  have hp_ne : ∀ k, k + 1 < p.length → p.getVert (k + 1) ≠ γ := fun k hk heq ↦ by
    have := hp.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
      (Set.mem_Iic.mpr le_rfl) (heq.trans p.getVert_length.symm); omega
  have hq_ne : ∀ k, k + 1 < q.length → q.getVert (k + 1) ≠ γ := fun k hk heq ↦ by
    have := hq.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
      (by rw [Set.mem_Iic]; exact Nat.zero_le _) (heq.trans q.getVert_zero.symm); omega
  have hint : ∀ {u w} (r : D.toSimpleGraphInclusive.Walk u w), D.IsActiveWalk Z r →
      (∀ k, k + 1 < r.length → r.getVert (k + 1) ≠ γ) →
      ∀ k, k + 1 < r.length →
        (D.Adj (r.getVert k) (r.getVert (k + 1)) ∧ D.Adj (r.getVert (k + 2)) (r.getVert (k + 1)) →
            r.getVert (k + 1) ∈ D.ancestralClosure (insert γ Z)) ∧
          (¬ (D.Adj (r.getVert k) (r.getVert (k + 1)) ∧
              D.Adj (r.getVert (k + 2)) (r.getVert (k + 1))) → r.getVert (k + 1) ∉ insert γ Z) :=
    fun r hr hne k hk ↦
      ⟨fun hc ↦ D.ancestralClosure_mono (Set.subset_insert γ Z) ((hr.2.2 k hk).1 hc),
        fun hnc hmem ↦ (Set.mem_insert_iff.mp hmem).elim (hne k hk) ((hr.2.2 k hk).2 hnc)⟩
  by_cases hcoll : D.Adj (p.getVert (p.length - 1)) γ ∧ D.Adj (q.getVert 1) γ
  · exact hD.dSeparated_iff_forall_not_isActiveWalk.mp h2 hx hy (p.append q)
      (isActiveWalk_append_of_interior (hint p hp.1 hp_ne) (hint q hq.1 hq_ne)
        (fun h ↦ (Set.mem_insert_iff.mp h).elim (fun e ↦ hγX (e ▸ hx)) hp.1.1)
        (fun h ↦ (Set.mem_insert_iff.mp h).elim (fun e ↦ hγY (e ▸ hy)) hq.1.2.1)
        fun _ _ ↦ ⟨fun _ ↦ D.subset_ancestralClosure _ (Set.mem_insert γ Z),
          fun h ↦ (h hcoll).elim⟩)
  · exact hD.dSeparated_iff_forall_not_isActiveWalk.mp h1 hx hy (p.append q)
      (isActiveWalk_append_of_interior hp.1.2.2 hq.1.2.2 hp.1.1 hq.1.2.1
        fun _ _ ↦ ⟨fun hc ↦ (hcoll hc).elim, fun _ ↦ hγZ⟩)

/-- Deleting a sink `s ∉ A ∪ B` from the conditioning set `C` preserves d-separation in any
digraph `D`. -/
theorem IsSink.dSeparated_erase_of_dSeparated {D : Digraph V} {s : V} (hs : D.IsSink s)
    {A B C : Set V} (hsA : s ∉ A) (hsB : s ∉ B) (hsep : D.DSeparated A B C) :
    D.DSeparated A B (C \ {s}) := by
  intro a ha b hb γ hγ; refine hsep ha hb γ ⟨?_, hγ.2⟩; rw [isActiveWalk_iff]
  refine ⟨fun haC ↦ hγ.1.1 ⟨haC, fun e ↦ hsA (e ▸ ha)⟩,
    fun hbC ↦ hγ.1.2.1 ⟨hbC, fun e ↦ hsB (e ▸ hb)⟩, fun k hk ↦ ?_⟩
  obtain ⟨hcol, hnon⟩ := hγ.1.2.2 k hk
  refine ⟨fun hc ↦ ancestralClosure_mono Set.sdiff_subset (hcol hc), fun hnc hvC ↦ ?_⟩
  by_cases hvs : γ.getVert (k + 1) = s
  · have hadj1 := (toSimpleGraphInclusive_adj_iff'.mp (γ.adj_getVert_succ (i := k) (by omega))).2
    have hadj2 := (toSimpleGraphInclusive_adj_iff'.mp (γ.adj_getVert_succ (i := k + 1) hk)).2
    rw [hvs] at hadj1 hadj2 hnc
    exact hnc ⟨hadj1.resolve_right (hs.not_adj (γ.getVert k)),
      hadj2.resolve_left (hs.not_adj (γ.getVert (k + 2)))⟩
  · exact hnon hnc ⟨hvC, hvs⟩

end WeakTransitivity

end Digraph

namespace ProbabilityTheory

section FinsetSemiGraphoid

variable {V : Type*}

/-- A ternary relation `I` on `Finset V` is a *finset semi-graphoid* if it satisfies left
triviality, symmetry, decomposition, weak union, and contraction. -/
def IsFinsetSemiGraphoid [DecidableEq V] (I : Finset V → Finset V → Finset V → Prop) : Prop :=
  (∀ A C, I ∅ A C) ∧
    (∀ ⦃A B C⦄, I A B C → I B A C) ∧
    (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
    (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
    (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C)

/-- Definitional equality for `IsFinsetSemiGraphoid`. -/
lemma isFinsetSemiGraphoid_def [DecidableEq V] (I : Finset V → Finset V → Finset V → Prop) :
    IsFinsetSemiGraphoid I =
      ((∀ A C, I ∅ A C) ∧
        (∀ ⦃A B C⦄, I A B C → I B A C) ∧
        (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
        (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
        (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C)) := rfl

/-- Characterization of `IsFinsetSemiGraphoid I` by the five semi-graphoid axioms. -/
@[simp, grind =] lemma isFinsetSemiGraphoid_iff [DecidableEq V]
    {I : Finset V → Finset V → Finset V → Prop} :
    IsFinsetSemiGraphoid I ↔
      (∀ A C, I ∅ A C) ∧
        (∀ ⦃A B C⦄, I A B C → I B A C) ∧
        (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B C) ∧
        (∀ ⦃A B D C⦄, I A (B ∪ D) C → I A B (C ∪ D)) ∧
        (∀ ⦃A B D C⦄, I A B C → I A D (B ∪ C) → I A (B ∪ D) C) := Iff.rfl

section FinsetSemiGraphoidAPI

variable [DecidableEq V] {I : Finset V → Finset V → Finset V → Prop}

/-- Left triviality `I ∅ A C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.trivial_left (hI : IsFinsetSemiGraphoid I) (A C : Finset V) :
    I ∅ A C := hI.1 A C

/-- Symmetry `I A B C → I B A C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.symm (hI : IsFinsetSemiGraphoid I) {A B C} (h : I A B C) :
    I B A C := hI.2.1 h

/-- Right triviality `I A ∅ C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.trivial_right (hI : IsFinsetSemiGraphoid I) (A C : Finset V) :
    I A ∅ C := hI.symm (hI.trivial_left A C)

/-- Decomposition `I A (B ∪ D) C → I A B C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.decomp (hI : IsFinsetSemiGraphoid I) {A B D C} (h : I A (B ∪ D) C) :
    I A B C := hI.2.2.1 h

/-- Left decomposition `I (A ∪ D) B C → I A B C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.decomp_left (hI : IsFinsetSemiGraphoid I) {A D B C}
    (h : I (A ∪ D) B C) : I A B C := hI.symm (hI.decomp (hI.symm h))

/-- Right subset monotonicity in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.mono_right (hI : IsFinsetSemiGraphoid I) {A B B' C} (hB : B' ⊆ B)
    (h : I A B C) : I A B' C := hI.decomp ((Finset.union_eq_right.mpr hB).symm ▸ h)

/-- Left subset monotonicity in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.mono_left (hI : IsFinsetSemiGraphoid I) {A A' B C} (hA : A' ⊆ A)
    (h : I A B C) : I A' B C := hI.symm (hI.mono_right hA (hI.symm h))

/-- Weak union `I A (B ∪ D) C → I A B (C ∪ D)` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.weak_union (hI : IsFinsetSemiGraphoid I) {A B D C}
    (h : I A (B ∪ D) C) : I A B (C ∪ D) := hI.2.2.2.1 h

/-- Contraction `I A B C → I A D (B ∪ C) → I A (B ∪ D) C` in a finset semi-graphoid. -/
lemma IsFinsetSemiGraphoid.contraction (hI : IsFinsetSemiGraphoid I) {A B D C}
    (h₁ : I A B C) (h₂ : I A D (B ∪ C)) : I A (B ∪ D) C := hI.2.2.2.2 h₁ h₂

end FinsetSemiGraphoidAPI

/-- Inductive semi-graphoid closure of a finite set `S` of conditional-independence triples
`(A, B, C)` on `Finset V`. -/
inductive SemiGraphoidClosure [DecidableEq V]
    (S : Finset (Finset V × Finset V × Finset V)) :
    Finset V × Finset V × Finset V → Prop where
  | mem {t} : t ∈ S → SemiGraphoidClosure S t
  | trivial_left (A C) : SemiGraphoidClosure S (∅, A, C)
  | symm {A B C} : SemiGraphoidClosure S (A, B, C) → SemiGraphoidClosure S (B, A, C)
  | decomp {A B D C} : SemiGraphoidClosure S (A, B ∪ D, C) → SemiGraphoidClosure S (A, B, C)
  | weak_union {A B D C} :
      SemiGraphoidClosure S (A, B ∪ D, C) → SemiGraphoidClosure S (A, B, C ∪ D)
  | contraction {A B D C} :
      SemiGraphoidClosure S (A, B, C) → SemiGraphoidClosure S (A, D, B ∪ C) →
        SemiGraphoidClosure S (A, B ∪ D, C)

section SemiGraphoidClosureAPI

variable [DecidableEq V]

/-- Soundness of `SemiGraphoidClosure S` with respect to any finset semi-graphoid containing `S`.
-/
theorem SemiGraphoidClosure.sound {S : Finset (Finset V × Finset V × Finset V)}
    {I : Finset V → Finset V → Finset V → Prop} (hI : IsFinsetSemiGraphoid I)
    (hS : ∀ t ∈ S, I t.1 t.2.1 t.2.2) {t : Finset V × Finset V × Finset V}
    (ht : SemiGraphoidClosure S t) : I t.1 t.2.1 t.2.2 := by
  induction ht with
  | mem h => exact hS _ h
  | trivial_left A C => exact hI.trivial_left A C
  | symm _ ih => exact hI.symm ih
  | decomp _ ih => exact hI.decomp ih
  | weak_union _ ih => exact hI.weak_union ih
  | contraction _ _ ih₁ ih₂ => exact hI.contraction ih₁ ih₂

/-- `SemiGraphoidClosure S` forms a finset semi-graphoid on `Finset V`. -/
theorem isFinsetSemiGraphoid_semiGraphoidClosure
    (S : Finset (Finset V × Finset V × Finset V)) :
    IsFinsetSemiGraphoid (fun A B C ↦ SemiGraphoidClosure S (A, B, C)) :=
  ⟨fun A C ↦ .trivial_left A C, fun _ _ _ h ↦ .symm h, fun _ _ _ _ h ↦ .decomp h,
    fun _ _ _ _ h ↦ .weak_union h, fun _ _ _ _ h₁ h₂ ↦ .contraction h₁ h₂⟩

/-- Definitional characterization of `SemiGraphoidClosure` as the least finset semi-graphoid
containing `S`. -/
lemma semiGraphoidClosure_def (S : Finset (Finset V × Finset V × Finset V))
    (t : Finset V × Finset V × Finset V) :
    SemiGraphoidClosure S t =
      ∀ (rel : Finset V → Finset V → Finset V → Prop),
        IsFinsetSemiGraphoid rel → (∀ s ∈ S, rel s.1 s.2.1 s.2.2) → rel t.1 t.2.1 t.2.2 :=
  propext ⟨fun ht _ hrel hS ↦ ht.sound hrel hS,
    fun hall ↦ hall (fun A B C ↦ SemiGraphoidClosure S (A, B, C))
      (isFinsetSemiGraphoid_semiGraphoidClosure S) fun _ hs ↦ .mem hs⟩

/-- Least-semi-graphoid equivalence characterization of `SemiGraphoidClosure S t`. -/
@[grind =] theorem semiGraphoidClosure_iff
    {S : Finset (Finset V × Finset V × Finset V)} {t : Finset V × Finset V × Finset V} :
    SemiGraphoidClosure S t ↔
      ∀ (rel : Finset V → Finset V → Finset V → Prop),
        IsFinsetSemiGraphoid rel → (∀ s ∈ S, rel s.1 s.2.1 s.2.2) → rel t.1 t.2.1 t.2.2 := by
  rw [semiGraphoidClosure_def]

/-- Left triviality `(∅, A, C)` in `SemiGraphoidClosure S`. -/
@[simp] theorem semiGraphoidClosure_empty_left
    (S : Finset (Finset V × Finset V × Finset V)) (A C : Finset V) :
    SemiGraphoidClosure S (∅, A, C) :=
  .trivial_left A C

/-- Right triviality `(A, ∅, C)` in `SemiGraphoidClosure S`. -/
@[simp] theorem semiGraphoidClosure_empty_right
    (S : Finset (Finset V × Finset V × Finset V)) (A C : Finset V) :
    SemiGraphoidClosure S (A, ∅, C) :=
  .symm (.trivial_left A C)

/-- Right subset monotonicity in `SemiGraphoidClosure S`. -/
lemma SemiGraphoidClosure.mono_right {S : Finset (Finset V × Finset V × Finset V)}
    {A B B' C : Finset V} (hB : B' ⊆ B) (h : SemiGraphoidClosure S (A, B, C)) :
    SemiGraphoidClosure S (A, B', C) :=
  .decomp ((Finset.union_eq_right.mpr hB).symm ▸ h)

/-- Left subset monotonicity in `SemiGraphoidClosure S`. -/
lemma SemiGraphoidClosure.mono_left {S : Finset (Finset V × Finset V × Finset V)}
    {A A' B C : Finset V} (hA : A' ⊆ A) (h : SemiGraphoidClosure S (A, B, C)) :
    SemiGraphoidClosure S (A', B, C) :=
  .symm (.mono_right hA (.symm h))

/-- Monotonicity of `SemiGraphoidClosure S` with respect to the generating set `S`. -/
theorem SemiGraphoidClosure.mono {S₁ S₂ : Finset (Finset V × Finset V × Finset V)}
    (hS : S₁ ⊆ S₂) {t : Finset V × Finset V × Finset V} (ht : SemiGraphoidClosure S₁ t) :
    SemiGraphoidClosure S₂ t := by
  induction ht with
  | mem h => exact .mem (hS h)
  | trivial_left A C => exact .trivial_left A C
  | symm _ ih => exact .symm ih
  | decomp _ ih => exact .decomp ih
  | weak_union _ ih => exact .weak_union ih
  | contraction _ _ ih₁ ih₂ => exact .contraction ih₁ ih₂

/-- Pushforward of `SemiGraphoidClosure` along an injection `f : V' ↪ V`. -/
theorem SemiGraphoidClosure.map_embedding {V' : Type*} [DecidableEq V'] (f : V' ↪ V)
    {S : Finset (Finset V' × Finset V' × Finset V')}
    {t : Finset V' × Finset V' × Finset V'} (ht : SemiGraphoidClosure S t) :
    SemiGraphoidClosure (S.image fun s ↦ (s.1.map f, s.2.1.map f, s.2.2.map f))
      (t.1.map f, t.2.1.map f, t.2.2.map f) := by
  induction ht with
  | mem h => exact .mem (Finset.mem_image_of_mem _ h)
  | trivial_left A C =>
    rw [Finset.map_empty]
    exact .trivial_left (A.map f) (C.map f)
  | symm _ ih => exact .symm ih
  | decomp _ ih => rw [Finset.map_union] at ih; exact .decomp ih
  | weak_union _ ih => rw [Finset.map_union] at ih; rw [Finset.map_union]; exact .weak_union ih
  | contraction _ _ ih₁ ih₂ =>
    rw [Finset.map_union] at ih₂ ⊢; exact .contraction ih₁ ih₂

end SemiGraphoidClosureAPI

end FinsetSemiGraphoid

end ProbabilityTheory

namespace Digraph

section RecursiveBasisDefs

variable {V : Type*}

/-- The finite set of parents `pa_D(v) = {u ∈ V | D.Adj u v}` of `v` in `D`. -/
def parentFinset [Fintype V] (D : Digraph V) (v : V) : Finset V := by
  classical exact Finset.univ.filter (fun u ↦ D.Adj u v)

/-- Definitional equality for `Digraph.parentFinset`. -/
lemma parentFinset_def [Fintype V] (D : Digraph V) (v : V) :
    D.parentFinset v = by classical exact Finset.univ.filter (fun u ↦ D.Adj u v) := rfl

/-- Membership characterization of `D.parentFinset v`. -/
@[simp, grind =] theorem mem_parentFinset_iff [Fintype V] {D : Digraph V}
    {v u : V} : u ∈ D.parentFinset v ↔ D.Adj u v := by
  classical simp [parentFinset_def]

/-- Coercion of `D.parentFinset v` to `Set V` equals `D.inNeighborSet v`. -/
theorem coe_parentFinset [Fintype V] (D : Digraph V) (v : V) :
    (D.parentFinset v : Set V) = D.inNeighborSet v := by
  ext u; simp [mem_inNeighborSet_iff]

/-- The strict prefix `{v ∈ V | σ.symm v < k}` of a bijection `σ : Fin (Fintype.card V) ≃ V`. -/
def prefixFinset [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V)) : Finset V :=
  Finset.univ.filter (fun v ↦ σ.symm v < k)

/-- Definitional equality for `Digraph.prefixFinset`. -/
lemma prefixFinset_def [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V)) :
    prefixFinset σ k = Finset.univ.filter (fun v ↦ σ.symm v < k) := rfl

/-- Membership characterization of `prefixFinset σ k`. -/
@[simp, grind =] theorem mem_prefixFinset_iff [Fintype V]
    {σ : Fin (Fintype.card V) ≃ V} {k : Fin (Fintype.card V)} {v : V} :
    v ∈ prefixFinset σ k ↔ σ.symm v < k := by
  simp [prefixFinset_def]

/-- Coercion of `prefixFinset σ k` to `Set V` equals `{σ i | i < k}`. -/
theorem coe_prefixFinset [Fintype V] (σ : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V)) :
    (prefixFinset σ k : Set V) = {σ i | i < k} := by
  ext v; simp only [Finset.mem_coe, mem_prefixFinset_iff, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨σ.symm v, h, σ.apply_symm_apply v⟩,
    fun ⟨i, hik, hiv⟩ ↦ hiv ▸ (σ.symm_apply_apply i).symm ▸ hik⟩

/-- The `k`-th recursive basis triple `({σ k}, prefixFinset σ k \ D.parentFinset (σ k),
D.parentFinset (σ k))` along `σ`. -/
def recursiveTriple [Fintype V] [DecidableEq V] (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V)
    (k : Fin (Fintype.card V)) : Finset V × Finset V × Finset V :=
  ({σ k}, prefixFinset σ k \ D.parentFinset (σ k), D.parentFinset (σ k))

/-- Definitional equality for `Digraph.recursiveTriple`. -/
lemma recursiveTriple_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (k : Fin (Fintype.card V)) :
    D.recursiveTriple σ k =
      ({σ k}, prefixFinset σ k \ D.parentFinset (σ k), D.parentFinset (σ k)) := rfl

/-- Component evaluation of `D.recursiveTriple σ k`. -/
@[simp, grind =] lemma recursiveTriple_apply [Fintype V] [DecidableEq V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) (k : Fin (Fintype.card V)) :
    D.recursiveTriple σ k =
      ({σ k}, prefixFinset σ k \ D.parentFinset (σ k), D.parentFinset (σ k)) := rfl

/-- The Geiger–Verma–Pearl *recursive basis* `D.recursiveBasis σ` associated with `D` and `σ`. -/
def recursiveBasis [Fintype V] [DecidableEq V] (D : Digraph V) (σ : Fin (Fintype.card V) ≃ V) :
    Finset (Finset V × Finset V × Finset V) :=
  Finset.univ.image (D.recursiveTriple σ)

/-- Definitional equality for `Digraph.recursiveBasis`. -/
lemma recursiveBasis_def [Fintype V] [DecidableEq V] (D : Digraph V)
    (σ : Fin (Fintype.card V) ≃ V) :
    D.recursiveBasis σ = Finset.univ.image (D.recursiveTriple σ) := rfl

/-- Membership characterization of `D.recursiveBasis σ`. -/
@[simp, grind =] theorem mem_recursiveBasis_iff [Fintype V] [DecidableEq V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {t : Finset V × Finset V × Finset V} :
    t ∈ D.recursiveBasis σ ↔ ∃ k : Fin (Fintype.card V), D.recursiveTriple σ k = t := by
  simp [recursiveBasis_def]

/-- Every triple in `D.recursiveBasis σ` is d-separated in `D` whenever `D` is acyclic and `σ` is
a topological ordering of `D`. -/
theorem dSeparated_of_mem_recursiveBasis [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {t : Finset V × Finset V × Finset V} (ht : t ∈ D.recursiveBasis σ) :
    D.DSeparated (t.1 : Set V) (t.2.1 : Set V) (t.2.2 : Set V) := by
  obtain ⟨k, rfl⟩ := mem_recursiveBasis_iff.mp ht
  simp only [recursiveTriple_apply, Finset.coe_singleton, Finset.coe_sdiff, coe_prefixFinset,
    coe_parentFinset]
  exact (hD.dSeparated_singleton_nonDescendants (σ k)).mono_right
    (Set.sdiff_subset_sdiff_left (hσ.prefix_subset_nonDescendants k))

/-- Soundness of `SemiGraphoidClosure (D.recursiveBasis σ)` for `D.DSeparated`. -/
theorem dSeparated_of_semiGraphoidClosure_recursiveBasis [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (h : ProbabilityTheory.SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C)) :
    D.DSeparated (A : Set V) (B : Set V) (C : Set V) := by
  have hSG : ProbabilityTheory.IsFinsetSemiGraphoid
      (fun X Y Z : Finset V ↦ D.DSeparated (X : Set V) (Y : Set V) (Z : Set V)) := by
    have hd := hD.isSemiGraphoid_dSeparated
    refine ⟨fun X Y ↦ by dsimp only; rw [Finset.coe_empty]; exact hd.trivial_left _ _,
      fun _ _ _ h ↦ hd.symm h,
      fun X Y Z W h ↦ by dsimp only at h ⊢; exact hd.decomp (by rwa [← Finset.coe_union]),
      fun X Y Z W h ↦ by
        dsimp only at h ⊢; rw [Finset.coe_union]; exact hd.weak_union (by rwa [← Finset.coe_union]),
      fun X Y Z W h₁ h₂ ↦ by
        dsimp only at h₁ h₂ ⊢; rw [Finset.coe_union]
        exact hd.contraction h₁ (by rwa [← Finset.coe_union])⟩
  exact h.sound hSG fun _ ht ↦ dSeparated_of_mem_recursiveBasis hD hσ ht

end RecursiveBasisDefs

end Digraph

namespace InformationTheory

section PolymatroidCMI

variable {V : Type*}

/-- For any polymatroid rank function `h`, vanishing of `condMutualInfo h` defines a finset
semi-graphoid on `Finset V`. -/
theorem IsPolymatroidRank.isFinsetSemiGraphoid_condMutualInfo_eq_zero [DecidableEq V]
    {h : Finset V → ℝ} (hh : IsPolymatroidRank h) :
    ProbabilityTheory.IsFinsetSemiGraphoid (fun A B C ↦ condMutualInfo h A B C = 0) := by
  rw [ProbabilityTheory.isFinsetSemiGraphoid_iff]
  refine ⟨fun A C ↦ condMutualInfo_empty_left h A C,
    fun A B C h0 ↦ (condMutualInfo_comm h A B C).symm.trans h0, ?_, ?_, ?_⟩
  · intro A B D C h0
    have := condMutualInfo_union_right h A B D C
    linarith [condMutualInfo_nonneg hh A B C, condMutualInfo_nonneg hh A D (B ∪ C)]
  · intro A B D C h0
    have hcomm : condMutualInfo h A (D ∪ B) C = 0 := by rwa [Finset.union_comm D B]
    have := condMutualInfo_union_right h A D B C
    rw [Finset.union_comm C D]
    linarith [condMutualInfo_nonneg hh A D C, condMutualInfo_nonneg hh A B (D ∪ C)]
  · intro A B D C h1 h2; rw [condMutualInfo_union_right, h1, h2, add_zero]

/-- Soundness of `SemiGraphoidClosure` for polymatroid conditional mutual information: if `h` is a
polymatroid rank function vanishing on `S`, then `condMutualInfo h` vanishes on the entire
semi-graphoid closure of `S`. -/
theorem IsPolymatroidRank.condMutualInfo_eq_zero_of_semiGraphoidClosure [DecidableEq V]
    {h : Finset V → ℝ} (hh : IsPolymatroidRank h)
    {S : Finset (Finset V × Finset V × Finset V)}
    (hS : ∀ t ∈ S, condMutualInfo h t.1 t.2.1 t.2.2 = 0)
    {t : Finset V × Finset V × Finset V}
    (ht : ProbabilityTheory.SemiGraphoidClosure S t) :
    condMutualInfo h t.1 t.2.1 t.2.2 = 0 :=
  ht.sound hh.isFinsetSemiGraphoid_condMutualInfo_eq_zero hS

end PolymatroidCMI

end InformationTheory

namespace ProbabilityTheory

section CompletenessSemiGraphoid

variable {V : Type*}

private lemma isSink_topological_last [Fintype V] {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) {m : ℕ}
    (hm : m < Fintype.card V) (hcard : Fintype.card V = m + 1) :
    D.IsSink (σ ⟨m, hm⟩) := by
  rw [Digraph.isSink_iff]; intro w hadj
  have hle : m ≤ (σ.symm w).val := by
    have h := hσ.symm_le_of_adj hadj; rw [Equiv.symm_apply_apply] at h; exact h
  have hlt := (σ.symm w).isLt
  have hne : (σ.symm w).val ≠ m := fun heq ↦
    hD.isLoopless.ne_of_adj hadj ((Equiv.symm_apply_eq σ).mp (Fin.ext heq)).symm
  omega

private lemma prefixFinset_topological_last [Fintype V] [DecidableEq V]
    {σ : Fin (Fintype.card V) ≃ V} {m : ℕ} (hm : m < Fintype.card V)
    (hcard : Fintype.card V = m + 1) :
    Digraph.prefixFinset σ ⟨m, hm⟩ = Finset.univ.erase (σ ⟨m, hm⟩) := by
  ext u
  simp only [Digraph.mem_prefixFinset_iff, Finset.mem_erase, Finset.mem_univ, and_true,
    Fin.lt_def, ne_eq]
  refine ⟨fun hlt heq ↦ by rw [heq, Equiv.symm_apply_apply] at hlt; exact Nat.lt_irrefl m hlt,
    fun hne ↦ ?_⟩
  have hval : (σ.symm u).val ≠ m := fun h ↦
    hne (σ.symm.injective (by simpa using (Fin.ext h : σ.symm u = ⟨m, hm⟩)))
  have hlt : (σ.symm u).val < m + 1 := hcard ▸ (σ.symm u).isLt; omega

private lemma disjoint_parentFinset_of_dSeparated [Fintype V]
    {D : Digraph V} (hD : D.IsAcyclic) {A B C : Finset V}
    (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) {v : V} (hvB : v ∈ B) :
    Disjoint A (D.parentFinset v) := by
  rw [Finset.disjoint_left]; intro u huA huP
  let w : D.toSimpleGraphInclusive.Walk u v :=
    .cons (Digraph.adj_toSimpleGraphInclusive_of_isAcyclic hD (Digraph.mem_parentFinset_iff.mp huP))
      .nil
  exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep huA hvB w
    (Digraph.isActiveWalk_iff.mpr ⟨Finset.disjoint_left.mp hAC huA, Finset.disjoint_left.mp hBC hvB,
      fun k hk ↦ by dsimp only [w] at hk; rw [Digraph.length_cons_nil] at hk; omega⟩)

private lemma dSeparated_parent_sdiff_of_sink_mem [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {A B C : Finset V}
    (hBC : Disjoint B C) (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V))
    {v : V} (hvB : v ∈ B) :
    D.DSeparated (A : Set V) ((D.parentFinset v \ (B.erase v ∪ C) : Finset V) : Set V)
      (C : Set V) := by
  intro a ha p hp γ hγ
  simp only [Finset.coe_sdiff, Finset.coe_union, Finset.coe_erase, Set.mem_sdiff,
    Finset.mem_coe, Digraph.mem_parentFinset_iff] at hp
  let step : D.toSimpleGraphInclusive.Walk p v :=
    .cons (Digraph.adj_toSimpleGraphInclusive_of_isAcyclic hD hp.1) .nil
  exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep ha hvB (γ.append step)
    (Digraph.isActiveWalk_append_of_interior hγ.1.2.2
      (fun k hk ↦ by dsimp only [step] at hk; rw [Digraph.length_cons_nil] at hk; omega)
      hγ.1.1 (Finset.disjoint_left.mp hBC hvB) fun _ _ ↦
        ⟨fun ⟨_, hvp⟩ ↦ (hD.isOriented.not_adj_symm hp.1 hvp).elim, fun _ ↦ hγ.1.2.1⟩)

private lemma dSeparated_erase_union_parent_sdiff [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {A B C : Finset V}
    (hBC : Disjoint B C) (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V))
    {v : V} (hsink : D.IsSink v) (hvB : v ∈ B) :
    let S := D.parentFinset v \ (B.erase v ∪ C)
    D.DSeparated (A : Set V) ((B.erase v : Finset V) : Set V) ((S ∪ C : Finset V) : Set V) := by
  intro S a ha b hb γ hγ
  have hbB : b ∈ (B : Set V) := (Finset.coe_erase v B ▸ hb).1
  have hvC : v ∉ (C : Set V) := Finset.disjoint_left.mp hBC hvB
  by_cases hcolC : ∀ k, k + 1 < γ.length →
      D.Adj (γ.getVert k) (γ.getVert (k + 1)) ∧ D.Adj (γ.getVert (k + 2)) (γ.getVert (k + 1)) →
        γ.getVert (k + 1) ∈ D.ancestralClosure (C : Set V)
  · exact hsep ha hbB γ ⟨⟨fun haC ↦ hγ.1.1 (by simp [haC]), fun hbC ↦ hγ.1.2.1 (by simp [hbC]),
      fun k hk ↦ ⟨hcolC k hk, fun hnc hmem ↦ (hγ.1.2.2 k hk).2 hnc (by simp [hmem])⟩⟩, hγ.2⟩
  · push Not at hcolC; classical
    let k₀ := Nat.find hcolC
    obtain ⟨hk₀_lt, hk₀_col, hk₀_notC⟩ := Nat.find_spec hcolC
    let r := k₀ + 1
    have hr_sc : γ.getVert r ∈ D.ancestralClosure ((S : Set V) ∪ (C : Set V)) := by
      simpa [Finset.coe_union] using (hγ.1.2.2 k₀ hk₀_lt).1 hk₀_col
    rw [D.ancestralClosure_union] at hr_sc
    obtain ⟨p, hpS, hrp⟩ := hr_sc.resolve_right hk₀_notC
    obtain ⟨δ, hδ_fwd⟩ := hD.exists_isDirWalk_of_reflTransGen
      (hrp.tail (Digraph.mem_parentFinset_iff.mp (Finset.mem_sdiff.mp hpS).1))
    have hδ_notC : ∀ i ≤ δ.length, δ.getVert i ∉ (C : Set V) := fun i hi hiC ↦ by
      have hreach : ReflTransGen D.Adj (γ.getVert r) (δ.getVert i) := by
        clear hiC; induction i with
        | zero => rw [SimpleGraph.Walk.getVert_zero]
        | succ i' ih => exact (ih (by omega)).tail (hδ_fwd i' (by omega))
      exact hk₀_notC ⟨δ.getVert i, hiC, hreach⟩
    have hpref_int : ∀ k, k + 1 < (γ.take r).length →
        (D.Adj ((γ.take r).getVert k) ((γ.take r).getVert (k + 1)) ∧
          D.Adj ((γ.take r).getVert (k + 2)) ((γ.take r).getVert (k + 1)) →
            (γ.take r).getVert (k + 1) ∈ D.ancestralClosure (C : Set V)) ∧
        (¬ (D.Adj ((γ.take r).getVert k) ((γ.take r).getVert (k + 1)) ∧
          D.Adj ((γ.take r).getVert (k + 2)) ((γ.take r).getVert (k + 1))) →
            (γ.take r).getVert (k + 1) ∉ (C : Set V)) := fun k hk ↦ by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (le_of_lt hk₀_lt)] at hk
      simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ r),
        Nat.min_eq_right (by omega : k + 1 ≤ r), Nat.min_eq_right (by omega : k + 2 ≤ r)]
      exact ⟨fun hc ↦ by by_contra hnot; exact Nat.find_min hcolC (by omega) ⟨by omega, hc, hnot⟩,
        fun hnc hmem ↦ (hγ.1.2.2 k (by omega)).2 hnc (by simp [hmem])⟩
    have hδ_pos : 0 < δ.length := by
      by_contra h0
      have hlen0 : δ.length = 0 := by omega
      have heq : γ.getVert (k₀ + 1) = v := by
        simpa [hlen0] using (δ.getVert_zero.symm.trans (hlen0 ▸ δ.getVert_length))
      have hmem := (hγ.1.2.2 k₀ hk₀_lt).1 hk₀_col; rw [heq] at hmem
      obtain ⟨z, hz, hvz⟩ := (by simpa [Finset.coe_union] using hmem :
        v ∈ D.ancestralClosure ((S : Set V) ∪ (C : Set V)))
      rw [hsink.eq_of_reflTransGen hvz] at hz
      rcases hz with hzS | hzC
      · exact hD.isLoopless.not_adj_self v (Digraph.mem_parentFinset_iff.mp
          (Finset.mem_sdiff.mp hzS).1)
      · exact hvC hzC
    exact hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep ha hvB ((γ.take r).append δ)
      (Digraph.isActiveWalk_append_of_interior hpref_int
        (fun k hk ↦ ⟨fun ⟨_, hrev⟩ ↦ (hD.isOriented.not_adj_symm (hδ_fwd (k + 1) hk) hrev).elim,
          fun _ ↦ hδ_notC (k + 1) (le_of_lt hk)⟩)
        (fun haC ↦ hγ.1.1 (by simp [haC])) hvC fun _ _ ↦
          ⟨fun ⟨_, hrev⟩ ↦ (hD.isOriented.not_adj_symm (by simpa using hδ_fwd 0 hδ_pos) hrev).elim,
            fun _ ↦ by simpa using hδ_notC 0 (Nat.zero_le _)⟩)

private lemma semiGraphoidClosure_singleton_of_sink_mem [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    {m : ℕ} (hm : m < Fintype.card V) (hcard : Fintype.card V = m + 1)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) (hvB : σ ⟨m, hm⟩ ∈ B) :
    let v_max := σ ⟨m, hm⟩
    let S := D.parentFinset v_max \ (B.erase v_max ∪ C)
    SemiGraphoidClosure (D.recursiveBasis σ) (A, {v_max}, B.erase v_max ∪ S ∪ C) := by
  intro v_max S
  let P_max := D.parentFinset v_max
  let W := B.erase v_max ∪ S ∪ C
  have hU_sub : A ∪ (W \ P_max) ⊆ Digraph.prefixFinset σ ⟨m, hm⟩ \ P_max := by
    intro u hu
    rw [prefixFinset_topological_last hm hcard]
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
    rcases Finset.mem_union.mp hu with huA | huW
    · exact ⟨fun h ↦ Finset.disjoint_right.mp hAB hvB (h ▸ huA),
        Finset.disjoint_left.mp (disjoint_parentFinset_of_dSeparated hD hAC hBC hsep hvB) huA⟩
    · have hu_sdiff := Finset.mem_sdiff.mp huW
      refine ⟨fun heq ↦ ?_, hu_sdiff.2⟩; subst heq
      rcases Finset.mem_union.mp hu_sdiff.1 with h1 | hC
      · rcases Finset.mem_union.mp h1 with hB | hS
        · exact (Finset.ne_of_mem_erase hB rfl).elim
        · exact hD.isLoopless.not_adj_self _
            (Digraph.mem_parentFinset_iff.mp (Finset.mem_sdiff.mp hS).1)
      · exact Finset.disjoint_left.mp hBC hvB hC
  have hP_sub_W : P_max ⊆ W := fun p hp ↦ by
    simp only [W, S, Finset.mem_union, Finset.mem_sdiff]
    by_cases h : p ∈ B.erase v_max ∪ C
    · exact (Finset.mem_union.mp h).elim (fun h1 ↦ .inl (.inl h1)) (fun h2 ↦ .inr h2)
    · exact .inl (.inr ⟨hp, fun hm ↦ h (Finset.mem_union.mpr hm)⟩)
  have h2 := SemiGraphoidClosure.weak_union (.mono_right hU_sub
    (.mem (Digraph.mem_recursiveBasis_iff.mpr ⟨⟨m, hm⟩, rfl⟩)))
  rw [Finset.union_sdiff_of_subset hP_sub_W] at h2; exact .symm h2

private lemma dSeparated_subtype_ne [DecidableEq V] {D : Digraph V} {s : V}
    {A B C : Finset V} (hsA : s ∉ A) (hsB : s ∉ B) (hsC : s ∉ C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    let V' := {u : V // u ≠ s}
    (D.induce {u : V | u ≠ s}).DSeparated
      ((A.attach.image fun x ↦ ⟨x.val, fun h ↦ hsA (h ▸ x.property)⟩ : Finset V') : Set V')
      ((B.attach.image fun x ↦ ⟨x.val, fun h ↦ hsB (h ▸ x.property)⟩ : Finset V') : Set V')
      ((C.attach.image fun x ↦ ⟨x.val, fun h ↦ hsC (h ▸ x.property)⟩ : Finset V') : Set V') := by
  intro V' a' ha' b' hb' p' hp'
  let hom : (D.induce {u : V | u ≠ s}).toSimpleGraphInclusive →g D.toSimpleGraphInclusive :=
    ⟨Subtype.val, fun hadj ↦ by
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
        Digraph.induce_adj] at hadj ⊢
      exact ⟨fun h ↦ hadj.1 (Subtype.ext h), hadj.2⟩⟩
  have hmem_coe : ∀ {W : Finset V} {hsW : s ∉ W} {u' : V'},
      u' ∈ ((W.attach.image fun x ↦ ⟨x.val, fun h ↦ hsW (h ▸ x.property)⟩ : Finset V') : Set V') ↔
        u'.val ∈ (W : Set V) := fun {W hsW u'} ↦ by
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.property, fun hu ↦ ⟨⟨u'.val, hu⟩, Subtype.ext rfl⟩⟩
  have hlift_reach : ∀ {x y : V'},
      ReflTransGen (D.induce {u : V | u ≠ s}).Adj x y → ReflTransGen D.Adj x.val y.val := by
    intro x y hxy; induction hxy with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (Digraph.induce_adj.mp hadj)
  have hg : ∀ {u w : V'}
      (q : (D.induce {u : V | u ≠ s}).toSimpleGraphInclusive.Walk u w) (i : ℕ),
      (q.map hom).getVert i = (q.getVert i).val := by
    intro u w q; induction q with
    | nil => intro i; rfl
    | cons _ _ ih => intro i; cases i with | zero => rfl | succ i => exact ih i
  refine hsep (hmem_coe.mp ha') (hmem_coe.mp hb') (p'.map hom) ⟨?_, hp'.2.map Subtype.val_injective⟩
  rw [Digraph.isActiveWalk_iff]
  refine ⟨fun h ↦ hp'.1.1 (hmem_coe.mpr h), fun h ↦ hp'.1.2.1 (hmem_coe.mpr h), fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_map] at hk; rw [hg p' k, hg p' (k + 1), hg p' (k + 2)]
  obtain ⟨hcol, hnon⟩ := hp'.1.2.2 k hk
  exact ⟨fun hc ↦ let ⟨c', hc', hr⟩ := hcol ⟨Digraph.induce_adj.mpr hc.1,
      Digraph.induce_adj.mpr hc.2⟩; ⟨c'.val, hmem_coe.mp hc', hlift_reach hr⟩,
    fun hnc hC ↦ hnon (fun hc ↦ hnc ⟨Digraph.induce_adj.mp hc.1, Digraph.induce_adj.mp hc.2⟩)
      (hmem_coe.mpr hC)⟩

private lemma semiGraphoidClosure_recursiveBasis_of_dSeparated_aux (n : ℕ) :
    ∀ {V : Type*} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ {D : Digraph V}, D.IsAcyclic →
      ∀ {σ : Fin (Fintype.card V) ≃ V}, D.IsTopologicalOrdering σ →
      ∀ {A B C : Finset V}, Disjoint A B → Disjoint A C → Disjoint B C →
        D.DSeparated (A : Set V) (B : Set V) (C : Set V) →
        SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C) := by
  induction n with
  | zero =>
    intro V _ _ hcard D _ σ _ A B C _ _ _ _
    have _ : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    rw [Finset.eq_empty_of_isEmpty A]; exact .trivial_left B C
  | succ m ih =>
    intro V _ _ hcard D hD σ hσ A B C hAB hAC hBC hsep
    have hm_lt : m < Fintype.card V := by omega
    let k_last : Fin (Fintype.card V) := ⟨m, hm_lt⟩
    let v_max : V := σ k_last
    have hsink : D.IsSink v_max := isSink_topological_last hD hσ hm_lt hcard
    have hnotMem_step : ∀ {X Y Z : Finset V},
        v_max ∉ X → v_max ∉ Y → v_max ∉ Z →
        Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        D.DSeparated (X : Set V) (Y : Set V) (Z : Set V) →
        SemiGraphoidClosure (D.recursiveBasis σ) (X, Y, Z) := by
      intro X Y Z hvX hvY hvZ hXY hXZ hYZ hsepXYZ
      let V' := {u : V // u ≠ v_max}
      let f : V' ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hcard' : Fintype.card V' = m := by
        rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, hcard]; omega
      let D' : Digraph V' := D.induce {u : V | u ≠ v_max}
      let ι : Fin (Fintype.card V') → Fin (Fintype.card V) := fun i ↦ ⟨i.val, by omega⟩
      have hι_ne : ∀ i : Fin (Fintype.card V'), σ (ι i) ≠ v_max := fun i heq ↦ by
        have := congrArg Fin.val (σ.injective heq); dsimp [ι, k_last] at this; omega
      have hinv_lt : ∀ u : V', (σ.symm u.val).val < Fintype.card V' := fun u ↦ by
        have hne : σ.symm u.val ≠ k_last := fun h ↦
          u.property (by simpa [v_max] using (Equiv.symm_apply_eq σ).mp h)
        have hval : (σ.symm u.val).val ≠ m := fun h ↦ hne (Fin.ext h)
        have hlt := (σ.symm u.val).isLt; omega
      let σ' : Fin (Fintype.card V') ≃ V' :=
        { toFun := fun i ↦ ⟨σ (ι i), hι_ne i⟩, invFun := fun u ↦ ⟨(σ.symm u.val).val, hinv_lt u⟩,
          left_inv := fun i ↦ by ext; simp [ι], right_inv := fun u ↦ by ext; simp [ι] }
      have hσ' : D'.IsTopologicalOrdering σ' := by
        rw [Digraph.isTopologicalOrdering_iff]; intro i j hij hadj
        exact hσ (Fin.lt_def.mpr hij) (Digraph.induce_adj.mp hadj)
      let liftFin : ∀ {W : Finset V}, v_max ∉ W → Finset V' := fun {W} hvW ↦
        W.attach.image fun x ↦ ⟨x.val, fun h ↦ hvW (h ▸ x.property)⟩
      have hlift_map : ∀ {W : Finset V} (hvW : v_max ∉ W), (liftFin hvW).map f = W := by
        intro W hvW; ext u
        simp only [liftFin, f, Finset.mem_map, Finset.mem_image, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨x, hx⟩, hxu⟩ ↦ hxu ▸ hx ▸ x.property,
          fun huW ↦ ⟨⟨u, fun h ↦ hvW (h ▸ huW)⟩, ⟨⟨u, huW⟩, rfl⟩, rfl⟩⟩
      have hdisj_lift : ∀ {U W : Finset V} (hvU : v_max ∉ U) (hvW : v_max ∉ W),
          Disjoint U W → Disjoint (liftFin hvU) (liftFin hvW) := fun hvU hvW hUW ↦ by
        rw [Finset.disjoint_left]; intro u huU huW
        exact Finset.disjoint_left.mp hUW (hlift_map hvU ▸ Finset.mem_map_of_mem f huU)
          (hlift_map hvW ▸ Finset.mem_map_of_mem f huW)
      have hmap := SemiGraphoidClosure.map_embedding f
        (ih hcard' (hD.induce _) hσ' (hdisj_lift hvX hvY hXY) (hdisj_lift hvX hvZ hXZ)
          (hdisj_lift hvY hvZ hYZ) (dSeparated_subtype_ne hvX hvY hvZ hsepXYZ))
      rw [hlift_map hvX, hlift_map hvY, hlift_map hvZ] at hmap
      refine SemiGraphoidClosure.mono (fun t ht ↦ ?_) hmap
      simp only [Finset.mem_image, Digraph.mem_recursiveBasis_iff] at ht
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := ht
      refine Digraph.mem_recursiveBasis_iff.mpr ⟨ι i, ?_⟩
      have hpa : (D'.parentFinset (σ' i)).map f = D.parentFinset (σ (ι i)) := by
        ext u
        simp only [f, Finset.mem_map, Digraph.mem_parentFinset_iff, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u', hu', heq⟩ ↦ heq ▸ Digraph.induce_adj.mp hu',
          fun hu ↦ ⟨⟨u, fun h ↦ hsink.not_adj _ (h ▸ hu)⟩, Digraph.induce_adj.mpr hu, rfl⟩⟩
      have hpr : (Digraph.prefixFinset σ' i).map f = Digraph.prefixFinset σ (ι i) := by
        ext u
        simp only [f, Finset.mem_map, Digraph.mem_prefixFinset_iff, Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨u', hu', heq⟩ ↦ by subst heq; rw [Fin.lt_def] at hu' ⊢; exact hu', fun hu ↦ ?_⟩
        have hne : u ≠ v_max := fun h ↦ by
          subst h; rw [Equiv.symm_apply_apply, Fin.lt_def] at hu; dsimp [k_last, ι] at hu; omega
        refine ⟨⟨u, hne⟩, ?_, rfl⟩; rw [Fin.lt_def] at hu ⊢; exact hu
      simp only [Digraph.recursiveTriple_apply, ← hpr, ← hpa, Finset.map_sdiff]; congr 1
    have hv_second : ∀ {X Y Z : Finset V},
        Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        D.DSeparated (X : Set V) (Y : Set V) (Z : Set V) → v_max ∈ Y →
        SemiGraphoidClosure (D.recursiveBasis σ) (X, Y, Z) := by
      intro X Y Z hXY hXZ hYZ hsepXYZ hvY
      let Y' := Y.erase v_max
      let S := D.parentFinset v_max \ (Y' ∪ Z)
      have hvX : v_max ∉ X := Finset.disjoint_right.mp hXY hvY
      have hvZ : v_max ∉ Z := Finset.disjoint_left.mp hYZ hvY
      have hvY' : v_max ∉ Y' := Finset.notMem_erase v_max Y
      have hvS : v_max ∉ S := fun h ↦
        hD.isLoopless.not_adj_self v_max (Digraph.mem_parentFinset_iff.mp (Finset.mem_sdiff.mp h).1)
      have hXS : Disjoint X S :=
        (disjoint_parentFinset_of_dSeparated hD hXZ hYZ hsepXYZ hvY).mono_right Finset.sdiff_subset
      have hSZ : Disjoint S Z := Finset.disjoint_left.mpr fun _ huS huZ ↦
        (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_right _ huZ)
      have hXY' : Disjoint X Y' := hXY.mono_right (Finset.erase_subset v_max Y)
      have hY'SZ : Disjoint Y' (S ∪ Z) := Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_left.mpr fun _ huY' huS ↦
          (Finset.mem_sdiff.mp huS).2 (Finset.mem_union_left _ huY'),
        hYZ.mono_left (Finset.erase_subset v_max Y)⟩
      have hcl1 := hnotMem_step hvX hvS hvZ hXS hXZ hSZ
        (dSeparated_parent_sdiff_of_sink_mem hD hYZ hsepXYZ hvY)
      have hcl2 := hnotMem_step hvX hvY' (Finset.notMem_union.mpr ⟨hvS, hvZ⟩) hXY'
        (Finset.disjoint_union_right.mpr ⟨hXS, hXZ⟩) hY'SZ
        (dSeparated_erase_union_parent_sdiff hD hYZ hsepXYZ hsink hvY)
      have hcl3 : SemiGraphoidClosure (D.recursiveBasis σ) (X, {v_max}, Y' ∪ S ∪ Z) :=
        semiGraphoidClosure_singleton_of_sink_mem hD hm_lt hcard hXY hXZ hYZ hsepXYZ hvY
      rw [Finset.union_comm Y' S] at hcl3
      have hY_sub : Y ⊆ (S ∪ Y') ∪ {v_max} := fun u hu ↦ by
        by_cases huv : u = v_max
        · subst huv; simp
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨huv, hu⟩))
      exact .mono_right hY_sub (.contraction (.contraction hcl1 hcl2) hcl3)
    by_cases hvB : v_max ∈ B
    · exact hv_second hAB hAC hBC hsep hvB
    by_cases hvA : v_max ∈ A
    · exact .symm (hv_second hAB.symm hBC hAC hsep.symm hvA)
    by_cases hvC : v_max ∈ C
    · let C' := C.erase v_max
      have hvC' : v_max ∉ C' := Finset.notMem_erase v_max C
      have hsep_C' : D.DSeparated (A : Set V) (B : Set V) (C' : Set V) := by
        rw [Finset.coe_erase]; exact hsink.dSeparated_erase_of_dSeparated hvA hvB hsep
      have hsep_ins : D.DSeparated (A : Set V) (B : Set V) (insert v_max (C' : Set V)) := by
        rwa [← Finset.coe_insert, Finset.insert_erase hvC]
      have hvC_step : ∀ {X Y : Finset V},
          v_max ∉ X → Disjoint X Y → Disjoint X C' → Disjoint Y C' →
          D.DSeparated (X : Set V) (Y : Set V) (C' : Set V) →
          D.DSeparated (X : Set V) {v_max} (C' : Set V) →
          SemiGraphoidClosure (D.recursiveBasis σ) (X, Y, C) := by
        intro X Y hvX hXY hXC' hYC' hXYC' hXv
        have hcomp : D.DSeparated (X : Set V) ((Y ∪ {v_max} : Finset V) : Set V) (C' : Set V) := by
          rw [Finset.coe_union, Finset.coe_singleton]
          exact hD.isCompositionalGraphoid_dSeparated.composition hXYC' hXv
        have hwu : SemiGraphoidClosure (D.recursiveBasis σ) (X, Y, C' ∪ {v_max}) :=
          .weak_union (hv_second (Finset.disjoint_union_right.mpr
            ⟨hXY, Finset.disjoint_singleton_right.mpr hvX⟩) hXC'
            (Finset.disjoint_union_left.mpr ⟨hYC', Finset.disjoint_singleton_left.mpr hvC'⟩)
            hcomp (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
        rwa [show C' ∪ {v_max} = C by rw [Finset.union_comm, ← Finset.insert_eq,
          Finset.insert_erase hvC]] at hwu
      rcases hD.dSeparated_weak_transitivity hvA hvB hvC' hsep_C' hsep_ins with hAv | hvB'
      · exact hvC_step hvA hAB (hAC.mono_right (Finset.erase_subset v_max C))
          (hBC.mono_right (Finset.erase_subset v_max C)) hsep_C' hAv
      · exact .symm (hvC_step hvB hAB.symm (hBC.mono_right (Finset.erase_subset v_max C))
          (hAC.mono_right (Finset.erase_subset v_max C)) hsep_C'.symm hvB'.symm)
    · exact hnotMem_step hvA hvB hvC hAB hAC hBC hsep

/-- **Geiger–Verma–Pearl derivability completeness**: on any finite acyclic digraph `D` with
topological ordering `σ`, any pairwise disjoint d-separated triple `(A, B, C)` lies in the
semi-graphoid closure of `D.recursiveBasis σ`. -/
theorem dSeparated_imp_semiGraphoidClosure_recursiveBasis [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hsep : D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C) :=
  semiGraphoidClosure_recursiveBasis_of_dSeparated_aux (Fintype.card V) rfl hD hσ hAB hAC hBC hsep

end CompletenessSemiGraphoid

end ProbabilityTheory
