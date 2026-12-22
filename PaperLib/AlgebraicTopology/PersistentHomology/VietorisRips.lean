module

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Vietoris–Rips Filtrations, Diagrams, and Persistent Betti Numbers

This module develops finite-subset Vietoris–Rips filtrations on `PreAbstractSimplicialComplex`,
their persistent homology diagrams over `ZMod 2`, Vietoris–Rips Betti and persistent Betti
numbers with unconditional birth- and death-parameter monotonicity, structural vanishing and
low-dimensional skeleton reductions, and concrete positive and negative witnesses on `ℝ`.

## Main declarations

- `PreAbstractSimplicialComplex.completeOnFinset`: the complete abstract simplicial precomplex on
  a finite vertex subset `S : Finset V`, with finite face collection.
- `PreAbstractSimplicialComplex.vietorisRipsWeight`: the pairwise diameter weight of a finite
  vertex set `σ : Finset V` in a pseudometric space, proved face-monotone on every
  `PreAbstractSimplicialComplex V`.
- `PreAbstractSimplicialComplex.vietorisRipsSubcomplex`: the closed Vietoris–Rips sublevel
  precomplex `(completeOnFinset S).weightSublevel (isFaceMonotone_vietorisRipsWeight _) τ`.
- `PreAbstractSimplicialComplex.vietorisRipsDiagram`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti`,
  `PreAbstractSimplicialComplex.vietorisRipsPersistentBetti`: the degree-`k` Vietoris–Rips
  persistent homology diagram over `ZMod 2`, pointwise Betti numbers, and persistent Betti numbers
  with birth- and death-parameter monotonicity.
- `PreAbstractSimplicialComplex.subsingleton_zmodTwoHomology_of_isEmpty`,
  `PreAbstractSimplicialComplex.finrank_zmodTwoHomology_eq_zero_of_isEmpty`,
  `PreAbstractSimplicialComplex.zmodTwoBoundary_eq_zero_of_isEmpty`,
  `PreAbstractSimplicialComplex.finrank_zmodTwoHomology_succ_eq_finrank_ker`,
  `PreAbstractSimplicialComplex.vietorisRipsSubcomplex_eq_bot_of_lt_zero`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_eq_zero_of_lt_zero`,
  `PreAbstractSimplicialComplex.vietorisRipsPersistentBetti_eq_zero_of_lt_zero`,
  `PreAbstractSimplicialComplex.vietorisRipsPersistentBetti_zero_eq`,
  `PreAbstractSimplicialComplex.isEmpty_simplex_succ_vietorisRipsSubcomplex`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_succ_eq_zero`,
  `PreAbstractSimplicialComplex.isEmpty_simplex_two_vietorisRipsSubcomplex`,
  `PreAbstractSimplicialComplex.zmodTwoBoundary_one_vietorisRipsSubcomplex_eq_zero`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_one_eq_finrank_ker`: structural vanishing,
  degree-`0` persistence surjectivity, and `1`-skeleton homology cycle-kernel reduction.
- `PreAbstractSimplicialComplex.vietorisRipsWeight_pair_zero_one_real`,
  `PreAbstractSimplicialComplex.pair_zero_one_mem_vietorisRipsSubcomplex_real`,
  `PreAbstractSimplicialComplex.triple_zero_one_three_mem_vietorisRipsSubcomplex_real`,
  `PreAbstractSimplicialComplex.pair_zero_one_notMem_vietorisRipsSubcomplex_real`,
  `PreAbstractSimplicialComplex.triple_zero_one_three_notMem_vietorisRipsSubcomplex_real`,
  `PreAbstractSimplicialComplex.not_vietorisRipsWeight_empty_le_neg_one_and_singleton_notMem`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_pair_zero_one_zero_at_neg_one`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_pair_zero_one_at_zero`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_pair_zero_one_at_one_and_persistent`,
  `PreAbstractSimplicialComplex.vietorisRipsBetti_triple_zero_one_three_one_at_one`: concrete
  positive and negative Vietoris–Rips witnesses on `ℝ`.

## References

* Megan Johnson, Jae-Hun Jung, *Instability of the Betti Sequence for Persistent Homology and a
  Stabilized Version of the Betti Sequence*, arXiv:2109.09218 (2021) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

/-! ### Complete precomplex on a finite vertex set -/

section CompleteOnFinset

variable {V : Type u}

/-- The complete abstract simplicial precomplex on a finite vertex set `S : Finset V`, whose
faces are the nonempty subsets `σ ⊆ S`. -/
def completeOnFinset (S : Finset V) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ σ ⊆ S}
  isRelLowerSet_faces := fun {_} ⟨hσ, hS⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hτσ.trans hS⟩⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.completeOnFinset`. -/
lemma completeOnFinset_def (S : Finset V) :
    completeOnFinset S =
      { faces := {σ : Finset V | σ.Nonempty ∧ σ ⊆ S}
        isRelLowerSet_faces := (completeOnFinset S).isRelLowerSet_faces } := rfl

/-- Face collection of `PreAbstractSimplicialComplex.completeOnFinset`. -/
@[simp, grind =] lemma completeOnFinset_faces (S : Finset V) :
    (completeOnFinset S).faces = {σ : Finset V | σ.Nonempty ∧ σ ⊆ S} := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.completeOnFinset`. -/
@[simp, grind =] lemma mem_completeOnFinset_iff {S σ : Finset V} :
    σ ∈ completeOnFinset S ↔ σ.Nonempty ∧ σ ⊆ S := Iff.rfl

/-- Monotonicity of `PreAbstractSimplicialComplex.completeOnFinset` under `S ⊆ T`. -/
theorem completeOnFinset_mono {S T : Finset V} (hST : S ⊆ T) :
    completeOnFinset S ≤ completeOnFinset T :=
  fun _ ⟨hσ, hS⟩ ↦ ⟨hσ, hS.trans hST⟩

/-- The complete precomplex on the empty vertex set `∅` equals `⊥`. -/
@[simp] theorem completeOnFinset_empty (V : Type u) :
    completeOnFinset (∅ : Finset V) = ⊥ := by
  refine le_bot_iff.mp fun σ ⟨hσ, hsub⟩ ↦ ?_
  rcases hσ with ⟨x, hx⟩
  exact Finset.notMem_empty x (hsub hx)

/-- Every complete precomplex `completeOnFinset S` has finitely many faces. -/
theorem finite_faces_completeOnFinset (S : Finset V) :
    (completeOnFinset S).faces.Finite := by
  classical
  refine S.powerset.finite_toSet.subset fun σ hσ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_powerset]
  exact hσ.2

end CompleteOnFinset

/-! ### Vietoris–Rips diameter weight and face monotonicity -/

section VietorisRipsWeight

variable {V : Type u} [PseudoMetricSpace V]

/-- The Vietoris–Rips birth weight `sup_{(x, y) ∈ σ × σ} dist x y` of a finite vertex set
`σ : Finset V` when `σ.Nonempty`, and `0` when `σ = ∅`. -/
noncomputable def vietorisRipsWeight (σ : Finset V) : ℝ :=
  if hσ : σ.Nonempty then (σ ×ˢ σ).sup' (hσ.product hσ) fun p : V × V ↦ dist p.1 p.2 else 0

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRipsWeight`. -/
lemma vietorisRipsWeight_def (σ : Finset V) :
    vietorisRipsWeight σ =
      if hσ : σ.Nonempty then
        (σ ×ˢ σ).sup' (hσ.product hσ) fun p : V × V ↦ dist p.1 p.2
      else 0 := rfl

/-- The Vietoris–Rips weight of the empty finset equals `0`. -/
@[simp] lemma vietorisRipsWeight_empty :
    vietorisRipsWeight (∅ : Finset V) = 0 := by
  simp only [vietorisRipsWeight_def, Finset.not_nonempty_empty, ↓reduceDIte]

/-- Explicit `Finset.sup'` formula for `vietorisRipsWeight σ` when `σ.Nonempty`. -/
lemma vietorisRipsWeight_of_nonempty {σ : Finset V} (hσ : σ.Nonempty) :
    vietorisRipsWeight σ = (σ ×ˢ σ).sup' (hσ.product hσ) fun p : V × V ↦ dist p.1 p.2 := by
  simp only [vietorisRipsWeight_def, hσ, ↓reduceDIte]

/-- The Vietoris–Rips weight `vietorisRipsWeight σ` is always nonnegative. -/
theorem vietorisRipsWeight_nonneg (σ : Finset V) :
    0 ≤ vietorisRipsWeight σ := by
  by_cases hσ : σ.Nonempty
  · rw [vietorisRipsWeight_of_nonempty hσ]
    rcases hσ with ⟨x, hx⟩
    have hmem : (x, x) ∈ σ ×ˢ σ := Finset.mem_product.mpr ⟨hx, hx⟩
    calc
      (0 : ℝ) = dist x x := (dist_self x).symm
      _ ≤ (σ ×ˢ σ).sup' _ fun p : V × V ↦ dist p.1 p.2 :=
        Finset.le_sup' (fun p : V × V ↦ dist p.1 p.2) hmem
  · simp only [vietorisRipsWeight_def, hσ, ↓reduceDIte, le_refl]

/-- Characterization of `vietorisRipsWeight σ ≤ τ` for `0 ≤ τ`: every pair `x, y ∈ σ` has
`dist x y ≤ τ`. -/
theorem vietorisRipsWeight_le_iff {σ : Finset V} {τ : ℝ} (hτ : 0 ≤ τ) :
    vietorisRipsWeight σ ≤ τ ↔ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ τ := by
  by_cases hσ : σ.Nonempty
  · rw [vietorisRipsWeight_of_nonempty hσ, Finset.sup'_le_iff]
    simp only [Finset.mem_product, Prod.forall, and_imp]
    exact ⟨fun h x hx y hy ↦ h x y hx hy, fun h x y hx hy ↦ h x hx y hy⟩
  · simp only [vietorisRipsWeight_def, hσ, ↓reduceDIte]
    exact ⟨fun _ x hx ↦ (hσ ⟨x, hx⟩).elim, fun _ ↦ hτ⟩

/-- Every pairwise distance `dist x y` for `x, y ∈ σ` is bounded above by
`vietorisRipsWeight σ`. -/
theorem dist_le_vietorisRipsWeight {σ : Finset V} {x y : V} (hx : x ∈ σ) (hy : y ∈ σ) :
    dist x y ≤ vietorisRipsWeight σ :=
  (vietorisRipsWeight_le_iff (vietorisRipsWeight_nonneg σ)).mp le_rfl x hx y hy

/-- The Vietoris–Rips weight of any singleton `{x}` equals `0`. -/
@[simp] theorem vietorisRipsWeight_singleton (x : V) :
    vietorisRipsWeight ({x} : Finset V) = 0 := by
  refine le_antisymm ?_ (vietorisRipsWeight_nonneg ({x} : Finset V))
  rw [vietorisRipsWeight_le_iff le_rfl]
  intro a ha b hb
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]

/-- The Vietoris–Rips weight of a two-element set `{x, y}` equals `dist x y`. -/
theorem vietorisRipsWeight_pair [DecidableEq V] (x y : V) :
    vietorisRipsWeight ({x, y} : Finset V) = dist x y := by
  refine le_antisymm ?_ ?_
  · rw [vietorisRipsWeight_le_iff (dist_nonneg (x := x) (y := y))]
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simpa only [dist_self] using dist_nonneg
    · exact le_rfl
    · exact (dist_comm _ _).le
    · simpa only [dist_self] using dist_nonneg
  · exact dist_le_vietorisRipsWeight
      (Finset.mem_insert_self x {y}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))

/-- The Vietoris–Rips weight `vietorisRipsWeight` is face-monotone on every abstract simplicial
precomplex `K : PreAbstractSimplicialComplex V`. -/
theorem isFaceMonotone_vietorisRipsWeight (K : PreAbstractSimplicialComplex V) :
    K.IsFaceMonotone (vietorisRipsWeight (V := V)) := by
  intro σ τ _ _ hτσ
  rw [vietorisRipsWeight_le_iff (vietorisRipsWeight_nonneg σ)]
  intro x hx y hy
  exact dist_le_vietorisRipsWeight (hτσ hx) (hτσ hy)

end VietorisRipsWeight

/-! ### Vietoris–Rips sublevel precomplexes -/

section VietorisRipsSubcomplex

variable {V : Type u} [PseudoMetricSpace V]

/-- Closed Vietoris–Rips subcomplex on a finite vertex set `S : Finset V` at scale `τ : ℝ`,
defined as the weight sublevel precomplex of `completeOnFinset S` under `vietorisRipsWeight`. -/
noncomputable def vietorisRipsSubcomplex (S : Finset V) (τ : ℝ) :
    PreAbstractSimplicialComplex V :=
  (completeOnFinset S).weightSublevel (isFaceMonotone_vietorisRipsWeight _) τ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRipsSubcomplex`. -/
lemma vietorisRipsSubcomplex_def (S : Finset V) (τ : ℝ) :
    vietorisRipsSubcomplex S τ =
      (completeOnFinset S).weightSublevel (isFaceMonotone_vietorisRipsWeight _) τ := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.vietorisRipsSubcomplex`:
`σ ∈ vietorisRipsSubcomplex S τ` iff `σ` is a nonempty subset of `S`, `0 ≤ τ`, and all pairwise
distances in `σ` are at most `τ`. -/
@[simp, grind =] lemma mem_vietorisRipsSubcomplex_iff {S : Finset V} {τ : ℝ} {σ : Finset V} :
    σ ∈ vietorisRipsSubcomplex S τ ↔
      σ.Nonempty ∧ σ ⊆ S ∧ 0 ≤ τ ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ τ := by
  rw [vietorisRipsSubcomplex_def, mem_weightSublevel_iff, mem_completeOnFinset_iff]
  constructor
  · rintro ⟨⟨hσ, hS⟩, hw⟩
    have hτ : 0 ≤ τ := (vietorisRipsWeight_nonneg σ).trans hw
    exact ⟨hσ, hS, hτ, (vietorisRipsWeight_le_iff hτ).mp hw⟩
  · rintro ⟨hσ, hS, hτ, hdist⟩
    exact ⟨⟨hσ, hS⟩, (vietorisRipsWeight_le_iff hτ).mpr hdist⟩

/-- Monotonicity of `PreAbstractSimplicialComplex.vietorisRipsSubcomplex` in the scale parameter:
if `a ≤ b`, then `vietorisRipsSubcomplex S a ≤ vietorisRipsSubcomplex S b`. -/
theorem vietorisRipsSubcomplex_mono (S : Finset V) {a b : ℝ} (hab : a ≤ b) :
    vietorisRipsSubcomplex S a ≤ vietorisRipsSubcomplex S b :=
  (completeOnFinset S).weightSublevel_mono (isFaceMonotone_vietorisRipsWeight _) hab

/-- Monotonicity of `PreAbstractSimplicialComplex.vietorisRipsSubcomplex` in the vertex set
`S ⊆ T`. -/
theorem vietorisRipsSubcomplex_mono_finset {S T : Finset V} (hST : S ⊆ T) (τ : ℝ) :
    vietorisRipsSubcomplex S τ ≤ vietorisRipsSubcomplex T τ := by
  intro σ hσ
  change σ ∈ vietorisRipsSubcomplex S τ at hσ
  change σ ∈ vietorisRipsSubcomplex T τ
  rw [mem_vietorisRipsSubcomplex_iff] at hσ ⊢
  exact ⟨hσ.1, hσ.2.1.trans hST, hσ.2.2.1, hσ.2.2.2⟩

/-- Every Vietoris–Rips subcomplex `vietorisRipsSubcomplex S τ` is a subcomplex of
`completeOnFinset S`. -/
theorem vietorisRipsSubcomplex_le_completeOnFinset (S : Finset V) (τ : ℝ) :
    vietorisRipsSubcomplex S τ ≤ completeOnFinset S :=
  (completeOnFinset S).weightSublevel_le_self (isFaceMonotone_vietorisRipsWeight _) τ

/-- Above the diameter of `S` (`0 ≤ τ` and `∀ x ∈ S, ∀ y ∈ S, dist x y ≤ τ`),
`vietorisRipsSubcomplex S τ` coincides with `completeOnFinset S`. -/
theorem vietorisRipsSubcomplex_eq_completeOnFinset (S : Finset V) {τ : ℝ} (hτ : 0 ≤ τ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ τ) :
    vietorisRipsSubcomplex S τ = completeOnFinset S := by
  refine weightSublevel_eq_self (isFaceMonotone_vietorisRipsWeight (completeOnFinset S)) ?_
  intro σ hσ
  rw [vietorisRipsWeight_le_iff hτ]
  intro x hx y hy
  exact hS x ((mem_completeOnFinset_iff.mp hσ).2 hx) y ((mem_completeOnFinset_iff.mp hσ).2 hy)

/-- Every Vietoris–Rips subcomplex `vietorisRipsSubcomplex S τ` has finitely many faces. -/
theorem finite_faces_vietorisRipsSubcomplex (S : Finset V) (τ : ℝ) :
    (vietorisRipsSubcomplex S τ).faces.Finite :=
  finite_faces_weightSublevel (finite_faces_completeOnFinset S)
    (isFaceMonotone_vietorisRipsWeight _) τ

/-- The Vietoris–Rips subcomplex on the empty vertex set `∅` equals `⊥`. -/
@[simp] theorem vietorisRipsSubcomplex_empty (τ : ℝ) :
    vietorisRipsSubcomplex (∅ : Finset V) τ = ⊥ :=
  le_bot_iff.mp ((vietorisRipsSubcomplex_le_completeOnFinset (∅ : Finset V) τ).trans
    (completeOnFinset_empty V).le)

end VietorisRipsSubcomplex

/-! ### Vietoris–Rips persistent homology diagrams and Betti numbers -/

section VietorisRipsPersistentBetti

variable {V : Type u} [PseudoMetricSpace V]

/-- Degree-`k` Vietoris–Rips persistent homology diagram `τ ↦ H_k(VR(S, τ); ZMod 2)` over `ℝ`
associated to a finite vertex subset `S : Finset V`. -/
noncomputable def vietorisRipsDiagram (S : Finset V) (k : ℕ) :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ (_root_.ModuleCat.{u} (ZMod 2)) :=
  (completeOnFinset S).persistentHomologyDiagram (isFaceMonotone_vietorisRipsWeight _) k

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRipsDiagram`. -/
lemma vietorisRipsDiagram_def (S : Finset V) (k : ℕ) :
    vietorisRipsDiagram S k =
      (completeOnFinset S).persistentHomologyDiagram (isFaceMonotone_vietorisRipsWeight _) k :=
  rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.vietorisRipsDiagram` at scale `τ : ℝ`. -/
@[simp, grind =] lemma vietorisRipsDiagram_obj (S : Finset V) (k : ℕ) (τ : ℝ) :
    (vietorisRipsDiagram S k).obj τ =
      (zmodTwoHomologyFunctor V k).obj (vietorisRipsSubcomplex S τ) := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.vietorisRipsDiagram` on `h : a ⟶ b`. -/
@[simp] lemma vietorisRipsDiagram_map (S : Finset V) (k : ℕ) {a b : ℝ} (h : a ⟶ b) :
    (vietorisRipsDiagram S k).map h =
      (zmodTwoHomologyFunctor V k).map (homOfLE (vietorisRipsSubcomplex_mono S h.le)) := rfl

/-- Degree-`k` Vietoris–Rips Betti number `β_k(VR(S, τ))` over `ZMod 2` at scale `τ : ℝ`. -/
noncomputable def vietorisRipsBetti (S : Finset V) (k : ℕ) (τ : ℝ) : ℕ :=
  Module.finrank (ZMod 2) ((vietorisRipsDiagram S k).obj τ)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRipsBetti`. -/
lemma vietorisRipsBetti_def (S : Finset V) (k : ℕ) (τ : ℝ) :
    vietorisRipsBetti S k τ = Module.finrank (ZMod 2) ((vietorisRipsDiagram S k).obj τ) := rfl

/-- The Vietoris–Rips Betti number of the empty vertex set `∅` vanishes in every degree. -/
@[simp] theorem vietorisRipsBetti_empty (k : ℕ) (τ : ℝ) :
    vietorisRipsBetti (∅ : Finset V) k τ = 0 := by
  rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj, vietorisRipsSubcomplex_empty,
    finrank_zmodTwoHomology_bot]

/-- Degree-`k` Vietoris–Rips persistent Betti number `β_k^{a, b}(S)` over `ZMod 2` for `a ≤ b`
in `ℝ`. -/
noncomputable def vietorisRipsPersistentBetti (S : Finset V) (k : ℕ) {a b : ℝ}
    (hab : a ≤ b) : ℕ :=
  (completeOnFinset S).persistentSimplicialBetti (isFaceMonotone_vietorisRipsWeight _) k hab

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vietorisRipsPersistentBetti`. -/
lemma vietorisRipsPersistentBetti_def (S : Finset V) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k hab =
      (completeOnFinset S).persistentSimplicialBetti (isFaceMonotone_vietorisRipsWeight _) k
        hab := rfl

/-- Characterization of `vietorisRipsPersistentBetti` as the `finrank` of
`CategoryTheory.persistentSubmodule (vietorisRipsDiagram S k) hab`. -/
theorem vietorisRipsPersistentBetti_eq_finrank (S : Finset V) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k hab =
      Module.finrank (ZMod 2)
        (CategoryTheory.persistentSubmodule (vietorisRipsDiagram S k) hab) :=
  rfl

/-- Diagonal specialization:
`vietorisRipsPersistentBetti S k (le_refl τ) = vietorisRipsBetti S k τ`. -/
@[simp] theorem vietorisRipsPersistentBetti_self (S : Finset V) (k : ℕ) (τ : ℝ) :
    vietorisRipsPersistentBetti S k (le_refl τ) = vietorisRipsBetti S k τ := by
  rw [vietorisRipsPersistentBetti_def, persistentSimplicialBetti_self, vietorisRipsBetti_def,
    vietorisRipsDiagram_obj, vietorisRipsSubcomplex_def]

/-- Birth-parameter monotonicity of `vietorisRipsPersistentBetti` for `a' ≤ a ≤ b`. -/
theorem vietorisRipsPersistentBetti_mono_left (S : Finset V) (k : ℕ) {a' a b : ℝ}
    (ha'a : a' ≤ a) (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k (ha'a.trans hab) ≤ vietorisRipsPersistentBetti S k hab :=
  persistentSimplicialBetti_mono_left (finite_faces_completeOnFinset S)
    (isFaceMonotone_vietorisRipsWeight _) k ha'a hab

/-- Death-parameter monotonicity of `vietorisRipsPersistentBetti` for `a ≤ b ≤ b'`. -/
theorem vietorisRipsPersistentBetti_mono_right (S : Finset V) (k : ℕ) {a b b' : ℝ}
    (hab : a ≤ b) (hbb' : b ≤ b') :
    vietorisRipsPersistentBetti S k (hab.trans hbb') ≤ vietorisRipsPersistentBetti S k hab :=
  persistentSimplicialBetti_mono_right (finite_faces_completeOnFinset S)
    (isFaceMonotone_vietorisRipsWeight _) k hab hbb'

/-- Nested-interval monotonicity of `vietorisRipsPersistentBetti` for `a' ≤ a ≤ b ≤ b'`. -/
theorem vietorisRipsPersistentBetti_mono (S : Finset V) (k : ℕ) {a' a b b' : ℝ}
    (ha'a : a' ≤ a) (hab : a ≤ b) (hbb' : b ≤ b') :
    vietorisRipsPersistentBetti S k (ha'a.trans (hab.trans hbb')) ≤
      vietorisRipsPersistentBetti S k hab :=
  persistentSimplicialBetti_mono (finite_faces_completeOnFinset S)
    (isFaceMonotone_vietorisRipsWeight _) k ha'a hab hbb'

/-- Any persistent Betti number `vietorisRipsPersistentBetti S k hab` is bounded above by the birth
Betti number `vietorisRipsBetti S k a`. -/
theorem vietorisRipsPersistentBetti_le_betti_left (S : Finset V) (k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k hab ≤ vietorisRipsBetti S k a := by
  have h := vietorisRipsPersistentBetti_mono_right S k (le_refl a) hab
  rwa [vietorisRipsPersistentBetti_self] at h

/-- Any persistent Betti number `vietorisRipsPersistentBetti S k hab` is bounded above by the death
Betti number `vietorisRipsBetti S k b`. -/
theorem vietorisRipsPersistentBetti_le_betti_right (S : Finset V) (k : ℕ) {a b : ℝ}
    (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k hab ≤ vietorisRipsBetti S k b := by
  have h := vietorisRipsPersistentBetti_mono_left S k hab (le_refl b)
  rwa [vietorisRipsPersistentBetti_self] at h

end VietorisRipsPersistentBetti

/-! ### Structural vanishing and skeleton homology reductions -/

section SimplicialSkeletonHomology

variable {V : Type u}

/-- If a precomplex `K` has no `k`-simplices, then `H_k(K; ZMod 2)` is a subsingleton. -/
theorem subsingleton_zmodTwoHomology_of_isEmpty (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (hk : IsEmpty (K.Simplex k)) :
    Subsingleton ((zmodTwoHomologyFunctor V k).obj K) := by
  rw [zmodTwoHomologyFunctor_obj]
  let S := K.zmodTwoChainComplex.sc k
  have hX2 : Subsingleton S.X₂ := by
    change Subsingleton (K.zmodTwoChainComplex.X k)
    rw [zmodTwoChainComplex_X]
    change Subsingleton (K.ZModTwoChain k)
    infer_instance
  have hH : Subsingleton S.moduleCatLeftHomologyData.H := by
    change Subsingleton (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.toLinearEquiv.toEquiv.subsingleton

/-- If a precomplex `K` has no `k`-simplices, then the `ZMod 2`-dimension of `H_k(K; ZMod 2)`
vanishes. -/
theorem finrank_zmodTwoHomology_eq_zero_of_isEmpty (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (hk : IsEmpty (K.Simplex k)) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V k).obj K) = 0 := by
  have hsub := subsingleton_zmodTwoHomology_of_isEmpty K k hk
  exact Module.finrank_eq_of_rank_eq (by rw [rank_zero_iff.mpr hsub, Nat.cast_zero])

/-- If a precomplex `K` has no `(k + 1)`-simplices, then the boundary map
`K.zmodTwoBoundary k` is identically `0`. -/
theorem zmodTwoBoundary_eq_zero_of_isEmpty (K : PreAbstractSimplicialComplex V) (k : ℕ)
    (hk : IsEmpty (K.Simplex (k + 1))) :
    K.zmodTwoBoundary k = 0 := by
  have hsub : Subsingleton (K.ZModTwoChain (k + 1)) := inferInstance
  exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]

/-- Canonical `ZMod 2`-linear isomorphism between `(zmodTwoHomologyFunctor V (k + 1)).obj K` and
the homology of `ShortComplex.moduleCatMk (K.zmodTwoBoundary (k + 1)) (K.zmodTwoBoundary k) _`. -/
private noncomputable def zmodTwoHomologySuccShortComplexEquiv
    (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    ((zmodTwoHomologyFunctor V (k + 1)).obj K) ≃ₗ[ZMod 2]
      (ShortComplex.moduleCatMk (K.zmodTwoBoundary (k + 1)) (K.zmodTwoBoundary k)
        (K.zmodTwoBoundary_comp_zmodTwoBoundary k)).moduleCatLeftHomologyData.H := by
  have hprev : (ComplexShape.down ℕ).prev (k + 1) = k + 2 :=
    (ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk (k + 2) (k + 1) rfl)
  have hnext : (ComplexShape.down ℕ).next (k + 1) = k :=
    (ComplexShape.down ℕ).next_eq' (ComplexShape.down_mk (k + 1) k rfl)
  let eSc : K.zmodTwoChainComplex.sc (k + 1) ≅
      K.zmodTwoChainComplex.sc' (k + 2) (k + 1) k :=
    K.zmodTwoChainComplex.isoSc' (k + 2) (k + 1) k hprev hnext
  let Smod : ShortComplex (_root_.ModuleCat.{u} (ZMod 2)) :=
    ShortComplex.moduleCatMk (K.zmodTwoBoundary (k + 1)) (K.zmodTwoBoundary k)
      (K.zmodTwoBoundary_comp_zmodTwoBoundary k)
  let eMod : K.zmodTwoChainComplex.sc' (k + 2) (k + 1) k ≅ Smod :=
    ShortComplex.isoMk
      (eqToIso (K.zmodTwoChainComplex_X (k + 2)))
      (eqToIso (K.zmodTwoChainComplex_X (k + 1)))
      (eqToIso (K.zmodTwoChainComplex_X k))
      (by
        change eqToHom (K.zmodTwoChainComplex_X (k + 2)) ≫
            ModuleCat.ofHom (K.zmodTwoBoundary (k + 1)) =
          K.zmodTwoChainComplex.d (k + 2) (k + 1) ≫
            eqToHom (K.zmodTwoChainComplex_X (k + 1))
        rw [K.zmodTwoChainComplex_d (k + 1)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (by
        change eqToHom (K.zmodTwoChainComplex_X (k + 1)) ≫
            ModuleCat.ofHom (K.zmodTwoBoundary k) =
          K.zmodTwoChainComplex.d (k + 1) k ≫
            eqToHom (K.zmodTwoChainComplex_X k)
        rw [K.zmodTwoChainComplex_d k]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  let eH : ((zmodTwoHomologyFunctor V (k + 1)).obj K) ≅ Smod.moduleCatLeftHomologyData.H :=
    (eqToIso (zmodTwoHomologyFunctor_obj K (k + 1))) ≪≫
      ((ShortComplex.homologyFunctor (_root_.ModuleCat.{u} (ZMod 2))).mapIso (eSc ≪≫ eMod)) ≪≫
        Smod.moduleCatHomologyIso
  exact eH.toLinearEquiv

/-- When a precomplex `K` has no `(k + 2)`-simplices, `H_{k + 1}(K; ZMod 2)` is isomorphic to
the cycle kernel `LinearMap.ker (K.zmodTwoBoundary k)`, hence has equal `ZMod 2`-dimension. -/
theorem finrank_zmodTwoHomology_succ_eq_finrank_ker (K : PreAbstractSimplicialComplex V)
    (k : ℕ) (hk : IsEmpty (K.Simplex (k + 2))) :
    Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor V (k + 1)).obj K) =
      Module.finrank (ZMod 2) (LinearMap.ker (K.zmodTwoBoundary k)) := by
  let Smod := ShortComplex.moduleCatMk (K.zmodTwoBoundary (k + 1)) (K.zmodTwoBoundary k)
    (K.zmodTwoBoundary_comp_zmodTwoBoundary k)
  have hsubX1 : Subsingleton Smod.X₁ := by
    change Subsingleton (K.ZModTwoChain (k + 2))
    infer_instance
  have hrange : LinearMap.range Smod.moduleCatToCycles = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  let eQ : Smod.moduleCatLeftHomologyData.H ≃ₗ[ZMod 2] LinearMap.ker (K.zmodTwoBoundary k) :=
    Submodule.quotEquivOfEqBot _ hrange
  exact ((zmodTwoHomologySuccShortComplexEquiv K k).trans eQ).finrank_eq

/-- Canonical `ZMod 2`-linear isomorphism between `(zmodTwoHomologyFunctor V 0).obj K` and
`K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)`. -/
private noncomputable def zmodTwoHomologyZeroEquiv (K : PreAbstractSimplicialComplex V) :
    ((zmodTwoHomologyFunctor V 0).obj K) ≃ₗ[ZMod 2]
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) := by
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 :=
    (ComplexShape.down ℕ).prev_eq' (ComplexShape.down_mk 1 0 rfl)
  have hnext : (ComplexShape.down ℕ).next 0 = 0 :=
    (ComplexShape.down ℕ).next_eq_self' 0 fun m hm ↦ by
      rw [ComplexShape.down_Rel] at hm
      omega
  let Smod : ShortComplex (_root_.ModuleCat.{u} (ZMod 2)) :=
    ShortComplex.moduleCatMk (K.zmodTwoBoundary 0)
      (0 : K.ZModTwoChain 0 →ₗ[ZMod 2] K.ZModTwoChain 0) (LinearMap.zero_comp _)
  let eSc : K.zmodTwoChainComplex.sc 0 ≅ K.zmodTwoChainComplex.sc' 1 0 0 :=
    K.zmodTwoChainComplex.isoSc' 1 0 0 hprev hnext
  let eMod : K.zmodTwoChainComplex.sc' 1 0 0 ≅ Smod :=
    ShortComplex.isoMk
      (eqToIso (K.zmodTwoChainComplex_X 1))
      (eqToIso (K.zmodTwoChainComplex_X 0))
      (eqToIso (K.zmodTwoChainComplex_X 0))
      (by
        change eqToHom (K.zmodTwoChainComplex_X 1) ≫ ModuleCat.ofHom (K.zmodTwoBoundary 0) =
          K.zmodTwoChainComplex.d 1 0 ≫ eqToHom (K.zmodTwoChainComplex_X 0)
        rw [K.zmodTwoChainComplex_d 0]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
      (by
        have hd0 : K.zmodTwoChainComplex.d 0 0 = 0 :=
          K.zmodTwoChainComplex.shape 0 0 (by simp [ComplexShape.down_Rel])
        change eqToHom (K.zmodTwoChainComplex_X 0) ≫ ModuleCat.ofHom 0 =
          K.zmodTwoChainComplex.d 0 0 ≫ eqToHom (K.zmodTwoChainComplex_X 0)
        rw [hd0, Limits.zero_comp]
        have h0 : (ModuleCat.ofHom (0 : K.ZModTwoChain 0 →ₗ[ZMod 2] K.ZModTwoChain 0)) = 0 :=
          rfl
        rw [h0, Limits.comp_zero])
  let eH : ((zmodTwoHomologyFunctor V 0).obj K) ≅ Smod.moduleCatLeftHomologyData.H :=
    (eqToIso (zmodTwoHomologyFunctor_obj K 0)) ≪≫
      ((ShortComplex.homologyFunctor (_root_.ModuleCat.{u} (ZMod 2))).mapIso (eSc ≪≫ eMod)) ≪≫
        Smod.moduleCatHomologyIso
  let eTop : LinearMap.ker Smod.g.hom ≃ₗ[ZMod 2] K.ZModTwoChain 0 :=
    LinearEquiv.ofTop (LinearMap.ker Smod.g.hom) LinearMap.ker_zero
  have heRange :
      Submodule.map (eTop : LinearMap.ker Smod.g.hom →ₗ[ZMod 2] K.ZModTwoChain 0)
          (LinearMap.range Smod.moduleCatToCycles) =
        LinearMap.range (K.zmodTwoBoundary 0) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨Smod.moduleCatToCycles x, ⟨x, rfl⟩, rfl⟩
  let eQuot : Smod.moduleCatLeftHomologyData.H ≃ₗ[ZMod 2]
      (K.ZModTwoChain 0 ⧸ LinearMap.range (K.zmodTwoBoundary 0)) :=
    Submodule.Quotient.equiv _ _ eTop heRange
  exact eH.toLinearEquiv.trans eQuot

end SimplicialSkeletonHomology

section VietorisRipsVanishingAndSkeleton

variable {V : Type u} [PseudoMetricSpace V]

/-- At any negative scale `τ < 0`, `vietorisRipsSubcomplex S τ` is empty (`⊥`). -/
theorem vietorisRipsSubcomplex_eq_bot_of_lt_zero (S : Finset V) {τ : ℝ} (hτ : τ < 0) :
    vietorisRipsSubcomplex S τ = ⊥ := by
  refine le_bot_iff.mp fun σ hσ ↦ ?_
  change σ ∈ vietorisRipsSubcomplex S τ at hσ
  rw [mem_vietorisRipsSubcomplex_iff] at hσ
  exact not_le_of_gt hτ hσ.2.2.1

/-- At any negative scale `τ < 0`, the Vietoris–Rips Betti number `vietorisRipsBetti S k τ`
vanishes in every degree `k : ℕ`. -/
theorem vietorisRipsBetti_eq_zero_of_lt_zero (S : Finset V) (k : ℕ) {τ : ℝ} (hτ : τ < 0) :
    vietorisRipsBetti S k τ = 0 := by
  rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj,
    vietorisRipsSubcomplex_eq_bot_of_lt_zero S hτ, finrank_zmodTwoHomology_bot]

/-- Whenever the birth scale is negative (`a < 0`) and `a ≤ b`, the Vietoris–Rips persistent
Betti number `vietorisRipsPersistentBetti S k hab` vanishes in every degree `k : ℕ`. -/
theorem vietorisRipsPersistentBetti_eq_zero_of_lt_zero (S : Finset V) (k : ℕ) {a b : ℝ}
    (ha : a < 0) (hab : a ≤ b) :
    vietorisRipsPersistentBetti S k hab = 0 := by
  rw [vietorisRipsPersistentBetti_eq_finrank]
  have hbot : CategoryTheory.persistentSubmodule (vietorisRipsDiagram S k) hab = ⊥ := by
    rw [eq_bot_iff]
    rintro y ⟨x, rfl⟩
    have hsub : Subsingleton ((vietorisRipsDiagram S k).obj a) := by
      rw [vietorisRipsDiagram_obj, vietorisRipsSubcomplex_eq_bot_of_lt_zero S ha]
      exact subsingleton_zmodTwoHomology_bot V k
    rw [Subsingleton.elim x 0, map_zero, Submodule.mem_bot]
  rw [hbot, finrank_bot]

/-- For `0 ≤ a ≤ b`, every `0`-simplex of `vietorisRipsSubcomplex S b` already belongs to
`vietorisRipsSubcomplex S a`, so the degree-`0` persistent homology map is surjective and
`vietorisRipsPersistentBetti S 0 hab = vietorisRipsBetti S 0 b`. -/
theorem vietorisRipsPersistentBetti_zero_eq (S : Finset V) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    vietorisRipsPersistentBetti S 0 hab = vietorisRipsBetti S 0 b := by
  let K := vietorisRipsSubcomplex S a
  let L := vietorisRipsSubcomplex S b
  let hKL : K ≤ L := vietorisRipsSubcomplex_mono S hab
  have hsurj0 : Function.Surjective (Simplex.mapOfLE hKL (k := 0)) := by
    intro σ
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.card_eq
    have hσL : σ.val ∈ L := σ.mem
    rw [mem_vietorisRipsSubcomplex_iff] at hσL
    have hxS : x ∈ S := hσL.2.1 (hx ▸ Finset.mem_singleton_self x)
    have hxK : ({x} : Finset V) ∈ K := by
      rw [mem_vietorisRipsSubcomplex_iff]
      refine ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hxS, ha,
        fun u hu v hv ↦ ?_⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, dist_self]
      exact ha
    refine ⟨⟨{x}, hxK, Finset.card_singleton x⟩, Subtype.ext hx.symm⟩
  have hsurjC : Function.Surjective (zmodTwoChainMap hKL 0) := by
    intro y
    refine Finsupp.induction y ⟨0, map_zero _⟩ fun τ c g _ _ ih ↦ ?_
    obtain ⟨σ, rfl⟩ := hsurj0 τ
    obtain ⟨x, rfl⟩ := ih
    refine ⟨Finsupp.single σ c + x, ?_⟩
    rw [map_add, zmodTwoChainMap_single]
  have hepiF : Epi ((zmodTwoChainComplexMap hKL).f 0) := by
    rw [ModuleCat.epi_iff_surjective]
    exact hsurjC
  have hdK : K.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
    K.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
  have hdL : L.zmodTwoChainComplex.d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
    L.zmodTwoChainComplex.shape 0 _ (by simp [ComplexShape.down_Rel])
  let isoK := K.zmodTwoChainComplex.iCyclesIso 0 _ rfl hdK
  let isoL := L.zmodTwoChainComplex.iCyclesIso 0 _ rfl hdL
  have hepiCyc : Epi (HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0) := by
    have hfac1 :
        Epi (HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0 ≫ isoL.hom) := by
      change Epi (HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0 ≫
        L.zmodTwoChainComplex.iCycles 0)
      rw [HomologicalComplex.cyclesMap_i]
      change Epi (isoK.hom ≫ (zmodTwoChainComplexMap hKL).f 0)
      exact epi_comp _ _
    have hfac2 :
        (HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0 ≫ isoL.hom) ≫ isoL.inv =
          HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0 := by
      rw [Category.assoc, isoL.hom_inv_id, Category.comp_id]
    rw [← hfac2]
    exact epi_comp _ _
  have hepiHom : Epi ((vietorisRipsDiagram S 0).map (homOfLE hab)) := by
    change Epi (HomologicalComplex.homologyMap (zmodTwoChainComplexMap hKL) 0)
    have hnat := HomologicalComplex.homologyπ_naturality (zmodTwoChainComplexMap hKL) 0
    have hepiR :
        Epi (HomologicalComplex.cyclesMap (zmodTwoChainComplexMap hKL) 0 ≫
          L.zmodTwoChainComplex.homologyπ 0) := epi_comp _ _
    exact epi_of_epi_fac hnat
  have hsurjHom : Function.Surjective ((vietorisRipsDiagram S 0).map (homOfLE hab)).hom :=
    (ModuleCat.epi_iff_surjective _).mp hepiHom
  have htop : CategoryTheory.persistentSubmodule (vietorisRipsDiagram S 0) hab = ⊤ := by
    rw [CategoryTheory.persistentSubmodule_def, LinearMap.range_eq_top]
    exact hsurjHom
  rw [vietorisRipsPersistentBetti_eq_finrank, htop, finrank_top, vietorisRipsBetti_def]

/-- If all distinct pairs `x ≠ y` in `S` lie at distance strictly greater than `τ`, then
`vietorisRipsSubcomplex S τ` has no `(k + 1)`-simplices for any `k : ℕ`. -/
theorem isEmpty_simplex_succ_vietorisRipsSubcomplex (S : Finset V) (k : ℕ) {τ : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → τ < dist x y) :
    IsEmpty ((vietorisRipsSubcomplex S τ).Simplex (k + 1)) := by
  refine ⟨fun σ ↦ ?_⟩
  have hgt : 1 < σ.val.card := by
    rw [σ.card_eq]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  have hmem := σ.mem
  rw [mem_vietorisRipsSubcomplex_iff] at hmem
  exact not_le_of_gt (hsep x (hmem.2.1 hx) y (hmem.2.1 hy) hxy) (hmem.2.2.2 x hx y hy)

/-- If all distinct pairs `x ≠ y` in `S` lie at distance strictly greater than `τ`, then
`vietorisRipsBetti S (k + 1) τ = 0` for all `k : ℕ`. -/
theorem vietorisRipsBetti_succ_eq_zero (S : Finset V) (k : ℕ) {τ : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → τ < dist x y) :
    vietorisRipsBetti S (k + 1) τ = 0 := by
  rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj]
  exact finrank_zmodTwoHomology_eq_zero_of_isEmpty (vietorisRipsSubcomplex S τ) (k + 1)
    (isEmpty_simplex_succ_vietorisRipsSubcomplex S k hsep)

/-- If every triple of distinct vertices `x, y, z ∈ S` contains a pair at distance strictly
greater than `τ`, then `vietorisRipsSubcomplex S τ` has no `2`-simplices. -/
theorem isEmpty_simplex_two_vietorisRipsSubcomplex (S : Finset V) {τ : ℝ}
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      τ < dist x y ∨ τ < dist x z ∨ τ < dist y z) :
    IsEmpty ((vietorisRipsSubcomplex S τ).Simplex 2) := by
  refine ⟨fun σ ↦ ?_⟩
  have hgt : 2 < σ.val.card := by
    rw [σ.card_eq]
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp hgt
  have hmem := σ.mem
  rw [mem_vietorisRipsSubcomplex_iff] at hmem
  rcases htri x (hmem.2.1 hx) y (hmem.2.1 hy) z (hmem.2.1 hz) hxy hxz hyz with h | h | h
  · exact not_le_of_gt h (hmem.2.2.2 x hx y hy)
  · exact not_le_of_gt h (hmem.2.2.2 x hx z hz)
  · exact not_le_of_gt h (hmem.2.2.2 y hy z hz)

/-- Under the triple-separation hypothesis, the degree-`1` boundary map
`zmodTwoBoundary (vietorisRipsSubcomplex S τ) 1` vanishes identically. -/
theorem zmodTwoBoundary_one_vietorisRipsSubcomplex_eq_zero (S : Finset V) {τ : ℝ}
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      τ < dist x y ∨ τ < dist x z ∨ τ < dist y z) :
    zmodTwoBoundary (vietorisRipsSubcomplex S τ) 1 = 0 :=
  zmodTwoBoundary_eq_zero_of_isEmpty (vietorisRipsSubcomplex S τ) 1
    (isEmpty_simplex_two_vietorisRipsSubcomplex S htri)

/-- Under the triple-separation hypothesis, the first Vietoris–Rips Betti number equals the
`ZMod 2`-dimension of the `1`-cycle kernel `LinearMap.ker (zmodTwoBoundary _ 0)`. -/
theorem vietorisRipsBetti_one_eq_finrank_ker (S : Finset V) {τ : ℝ}
    (htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      τ < dist x y ∨ τ < dist x z ∨ τ < dist y z) :
    vietorisRipsBetti S 1 τ =
      Module.finrank (ZMod 2) (LinearMap.ker (zmodTwoBoundary (vietorisRipsSubcomplex S τ) 0)) := by
  rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj]
  exact finrank_zmodTwoHomology_succ_eq_finrank_ker (vietorisRipsSubcomplex S τ) 0
    (isEmpty_simplex_two_vietorisRipsSubcomplex S htri)

end VietorisRipsVanishingAndSkeleton

/-! ### Concrete positive and negative witnesses on `ℝ` -/

section RealWitnesses

/-- Helper: when every `1`-simplex of `K` equals `e` and `u : K.Simplex 0` satisfies `u.1 ⊆ e.1`,
`K.zmodTwoBoundary 0` is injective and its kernel is `⊥`. -/
private lemma ker_zmodTwoBoundary_zero_eq_bot_of_unique (K : PreAbstractSimplicialComplex ℝ)
    (e : K.Simplex 1) (he : ∀ σ : K.Simplex 1, σ = e) (u : K.Simplex 0) (hu : u.val ⊆ e.val) :
    LinearMap.ker (K.zmodTwoBoundary 0) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hx_eq : x = x e • Finsupp.single e (1 : ZMod 2) := by
    refine Finsupp.ext fun σ ↦ ?_
    rw [he σ, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  rw [hx_eq, map_smul, zmodTwoBoundary_single, one_smul] at hx
  have hval : x e • K.zmodTwoBoundaryCell e u = 0 := by
    have := congrArg (fun f : K.ZModTwoChain 0 ↦ f u) hx
    simpa only [smul_apply, FunLike.coe_zero, Pi.zero_apply] using this
  rw [K.zmodTwoBoundaryCell_apply_of_subset hu, smul_eq_mul, mul_one] at hval
  rw [hx_eq, hval, zero_smul, Submodule.mem_bot]

/-- Helper: any vertex `x ∈ S` forms a face `{x}` of `vietorisRipsSubcomplex S τ` when `0 ≤ τ`. -/
private lemma singleton_mem_vietorisRipsSubcomplex {S : Finset ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    {x : ℝ} (hx : x ∈ S) :
    ({x} : Finset ℝ) ∈ vietorisRipsSubcomplex S τ := by
  rw [mem_vietorisRipsSubcomplex_iff]
  refine ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx, hτ,
    fun a ha b hb ↦ ?_⟩
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb, dist_self]
  exact hτ

/-- Helper: explicit equivalence between `0`-simplices of `vietorisRipsSubcomplex {0, 1} τ`
(for `0 ≤ τ`) and `Fin 2`. -/
private noncomputable def equivPairZeroOneSimplexZero {τ : ℝ} (hτ : 0 ≤ τ) :
    (vietorisRipsSubcomplex ({(0 : ℝ), 1} : Finset ℝ) τ).Simplex 0 ≃ Fin 2 := by
  let S : Finset ℝ := {0, 1}
  have h0K : ({(0 : ℝ)} : Finset ℝ) ∈ vietorisRipsSubcomplex S τ :=
    singleton_mem_vietorisRipsSubcomplex hτ (Finset.mem_insert_self 0 {1})
  have h1K : ({(1 : ℝ)} : Finset ℝ) ∈ vietorisRipsSubcomplex S τ :=
    singleton_mem_vietorisRipsSubcomplex hτ
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  exact
    { toFun := fun σ ↦ if (0 : ℝ) ∈ σ.val then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨{0}, h0K, Finset.card_singleton 0⟩
        else ⟨{1}, h1K, Finset.card_singleton 1⟩
      left_inv := fun σ ↦ by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp σ.card_eq
        have hxS := (mem_vietorisRipsSubcomplex_iff.mp σ.mem).2.1 (hx ▸ Finset.mem_singleton_self x)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · have hmem : (0 : ℝ) ∈ σ.val := hx ▸ Finset.mem_singleton_self 0
          simp only [hmem, ↓reduceIte]
          exact Subtype.ext hx.symm
        · have hmem : (0 : ℝ) ∉ σ.val := by
            rw [hx, Finset.mem_singleton]
            norm_num
          simp only [hmem, ↓reduceIte]
          exact Subtype.ext hx.symm
      right_inv := fun i ↦ by
        fin_cases i <;> simp }

/-- Positive weight witness on `ℝ`: `vietorisRipsWeight ({0, 1} : Finset ℝ) = 1`. -/
theorem vietorisRipsWeight_pair_zero_one_real :
    vietorisRipsWeight ({(0 : ℝ), 1} : Finset ℝ) = 1 := by
  rw [vietorisRipsWeight_pair, Real.dist_eq]
  norm_num

/-- Positive membership witness on `ℝ`: `{0, 1}` is a face of
`vietorisRipsSubcomplex {0, 1, 3} 1`. -/
theorem pair_zero_one_mem_vietorisRipsSubcomplex_real :
    ({(0 : ℝ), 1} : Finset ℝ) ∈ vietorisRipsSubcomplex ({(0 : ℝ), 1, 3} : Finset ℝ) 1 := by
  rw [mem_vietorisRipsSubcomplex_iff]
  refine ⟨Finset.insert_nonempty 0 {1}, ?_, zero_le_one, fun x hx y hy ↦ ?_⟩
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num [Real.dist_eq]

/-- Positive membership witness on `ℝ`: `{0, 1, 3}` is a face of
`vietorisRipsSubcomplex {0, 1, 3} 3`. -/
theorem triple_zero_one_three_mem_vietorisRipsSubcomplex_real :
    ({(0 : ℝ), 1, 3} : Finset ℝ) ∈ vietorisRipsSubcomplex ({(0 : ℝ), 1, 3} : Finset ℝ) 3 := by
  rw [mem_vietorisRipsSubcomplex_iff]
  refine ⟨Finset.insert_nonempty 0 {1, 3}, Finset.Subset.rfl, by norm_num, fun x hx y hy ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num [Real.dist_eq]

/-- Negative membership witness on `ℝ`: `{0, 1}` is not a face of
`vietorisRipsSubcomplex {0, 1, 3} (1 / 2)`. -/
theorem pair_zero_one_notMem_vietorisRipsSubcomplex_real :
    ({(0 : ℝ), 1} : Finset ℝ) ∉
      vietorisRipsSubcomplex ({(0 : ℝ), 1, 3} : Finset ℝ) (1 / 2) := by
  rw [mem_vietorisRipsSubcomplex_iff]
  intro h
  have h01 := h.2.2.2 0 (Finset.mem_insert_self 0 {1}) 1
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
  norm_num [Real.dist_eq] at h01

/-- Negative membership witness on `ℝ`: `{0, 1, 3}` is not a face of
`vietorisRipsSubcomplex {0, 1, 3} 2`. -/
theorem triple_zero_one_three_notMem_vietorisRipsSubcomplex_real :
    ({(0 : ℝ), 1, 3} : Finset ℝ) ∉ vietorisRipsSubcomplex ({(0 : ℝ), 1, 3} : Finset ℝ) 2 := by
  rw [mem_vietorisRipsSubcomplex_iff]
  intro h
  have h03 := h.2.2.2 0 (Finset.mem_insert_self 0 {1, 3}) 3
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)))
  norm_num [Real.dist_eq] at h03

/-- Negative threshold witness on `ℝ`: `{0}` is not a face of
`vietorisRipsSubcomplex {0, 1} (-1)`, and `vietorisRipsWeight ∅ ≤ -1` is false even though
pairwise distances over `∅` hold vacuously. -/
theorem not_vietorisRipsWeight_empty_le_neg_one_and_singleton_notMem :
    ¬ (vietorisRipsWeight (∅ : Finset ℝ) ≤ -1) ∧
      ({(0 : ℝ)} : Finset ℝ) ∉ vietorisRipsSubcomplex ({(0 : ℝ), 1} : Finset ℝ) (-1) := by
  constructor
  · rw [vietorisRipsWeight_empty]
    norm_num
  · rw [vietorisRipsSubcomplex_eq_bot_of_lt_zero ({(0 : ℝ), 1} : Finset ℝ) (by norm_num)]
    exact id

/-- At scale `τ = -1 < 0`, the degree-`0` Vietoris–Rips Betti number of `{0, 1}` vanishes. -/
theorem vietorisRipsBetti_pair_zero_one_zero_at_neg_one :
    vietorisRipsBetti ({(0 : ℝ), 1} : Finset ℝ) 0 (-1) = 0 :=
  vietorisRipsBetti_eq_zero_of_lt_zero ({(0 : ℝ), 1} : Finset ℝ) 0 (by norm_num)

/-- Positive Betti witness on `ℝ`: at scale `τ = 0`, `{0, 1}` has two `0`-simplices and no
`1`-simplices, so `vietorisRipsBetti ({0, 1} : Finset ℝ) 0 0 = 2` while degree `1` vanishes. -/
theorem vietorisRipsBetti_pair_zero_one_at_zero :
    vietorisRipsBetti ({(0 : ℝ), 1} : Finset ℝ) 0 0 = 2 ∧
      vietorisRipsBetti ({(0 : ℝ), 1} : Finset ℝ) 1 0 = 0 := by
  let S : Finset ℝ := {0, 1}
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (0 : ℝ) < dist x y := by
    intro x hx y hy hxy
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · exact (hxy rfl).elim
  have h1 : vietorisRipsBetti S 1 0 = 0 := vietorisRipsBetti_succ_eq_zero S 0 hsep
  let K := vietorisRipsSubcomplex S 0
  have : Finite (K.Simplex 0) :=
    finite_simplex_of_finite (finite_faces_vietorisRipsSubcomplex S 0) 0
  have hempty1 : IsEmpty (K.Simplex 1) := isEmpty_simplex_succ_vietorisRipsSubcomplex S 0 hsep
  have hbd0 : K.zmodTwoBoundary 0 = 0 := zmodTwoBoundary_eq_zero_of_isEmpty K 0 hempty1
  have hrange : LinearMap.range (K.zmodTwoBoundary 0) = ⊥ := by
    rw [hbd0, LinearMap.range_zero]
  let eC0 : K.ZModTwoChain 0 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex 0)).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (equivPairZeroOneSimplexZero le_rfl).symm)
  have h0 : vietorisRipsBetti S 0 0 = 2 := by
    rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj]
    have eTot :=
      ((zmodTwoHomologyZeroEquiv K).trans (Submodule.quotEquivOfEqBot _ hrange)).trans eC0
    rw [eTot.finrank_eq, Module.finrank_fin_fun]
  exact ⟨h0, h1⟩

/-- At scale `τ = 1`, `{0, 1}` spans an edge with no `2`-simplices, so `β₁ = 0`, `β₀ = 1`, and
the degree-`0` persistent Betti number over `[0, 1]` drops from `2` to `1`. -/
theorem vietorisRipsBetti_pair_zero_one_at_one_and_persistent :
    vietorisRipsBetti ({(0 : ℝ), 1} : Finset ℝ) 1 1 = 0 ∧
      vietorisRipsBetti ({(0 : ℝ), 1} : Finset ℝ) 0 1 = 1 ∧
      vietorisRipsPersistentBetti ({(0 : ℝ), 1} : Finset ℝ) 0 (zero_le_one : (0 : ℝ) ≤ 1) = 1 := by
  let S : Finset ℝ := {0, 1}
  let K := vietorisRipsSubcomplex S 1
  have : Finite (K.Simplex 0) :=
    finite_simplex_of_finite (finite_faces_vietorisRipsSubcomplex S 1) 0
  have htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (1 : ℝ) < dist x y ∨ (1 : ℝ) < dist x z ∨ (1 : ℝ) < dist y z := by
    intro x hx y hy z hz hxy hxz hyz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      contradiction
  have h0K : ({(0 : ℝ)} : Finset ℝ) ∈ K :=
    singleton_mem_vietorisRipsSubcomplex zero_le_one (Finset.mem_insert_self 0 {1})
  have h01K : ({(0 : ℝ), 1} : Finset ℝ) ∈ K := by
    rw [mem_vietorisRipsSubcomplex_iff]
    refine ⟨Finset.insert_nonempty 0 {1}, Finset.Subset.rfl, zero_le_one, fun a ha b hb ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [Real.dist_eq]
  have hcard01 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  let e1 : K.Simplex 1 := ⟨{0, 1}, h01K, hcard01⟩
  have he1 : ∀ σ : K.Simplex 1, σ = e1 := fun σ ↦
    Subtype.ext <| Finset.eq_of_subset_of_card_le
      (mem_vietorisRipsSubcomplex_iff.mp σ.mem).2.1 (by rw [σ.card_eq, hcard01])
  have : Unique (K.Simplex 1) := ⟨⟨e1⟩, he1⟩
  have hker : LinearMap.ker (K.zmodTwoBoundary 0) = ⊥ :=
    ker_zmodTwoBoundary_zero_eq_bot_of_unique K e1 he1 ⟨{0}, h0K, Finset.card_singleton 0⟩
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 {1}))
  have hbetti1 : vietorisRipsBetti S 1 1 = 0 := by
    rw [vietorisRipsBetti_one_eq_finrank_ker S htri, hker, finrank_bot]
  let eC0 : K.ZModTwoChain 0 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex 0)).trans
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (equivPairZeroOneSimplexZero zero_le_one).symm)
  let eC1 : K.ZModTwoChain 1 ≃ₗ[ZMod 2] ZMod 2 :=
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (K.Simplex 1)).trans
      (LinearEquiv.funUnique (K.Simplex 1) (ZMod 2) (ZMod 2))
  have hdimC0 : Module.finrank (ZMod 2) (K.ZModTwoChain 0) = 2 := by
    rw [eC0.finrank_eq, Module.finrank_fin_fun]
  have hdimC1 : Module.finrank (ZMod 2) (K.ZModTwoChain 1) = 1 := by
    rw [eC1.finrank_eq, CommSemiring.finrank_self (ZMod 2)]
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (K.zmodTwoBoundary 0)) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (K.zmodTwoBoundary 0)
    rw [hker, finrank_bot, add_zero, hdimC1] at h
    exact h
  have hbetti0 : vietorisRipsBetti S 0 1 = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (K.zmodTwoBoundary 0))
    rw [hrange, hdimC0, ← (zmodTwoHomologyZeroEquiv K).finrank_eq] at hq
    rw [vietorisRipsBetti_def, vietorisRipsDiagram_obj]
    change Module.finrank (ZMod 2) ((zmodTwoHomologyFunctor ℝ 0).obj K) = 1
    omega
  have hpbetti : vietorisRipsPersistentBetti S 0 (zero_le_one : (0 : ℝ) ≤ 1) = 1 := by
    rw [vietorisRipsPersistentBetti_zero_eq S le_rfl zero_le_one, hbetti0]
  exact ⟨hbetti1, hbetti0, hpbetti⟩

/-- Three-point witness on `ℝ`: on `{0, 1, 3}` at scale `τ = 1`, every triple of distinct
vertices has a pair at distance `> 1`, the unique `1`-simplex is `{0, 1}`, and therefore
`vietorisRipsBetti ({0, 1, 3} : Finset ℝ) 1 1 = 0`. -/
theorem vietorisRipsBetti_triple_zero_one_three_one_at_one :
    vietorisRipsBetti ({(0 : ℝ), 1, 3} : Finset ℝ) 1 1 = 0 := by
  let S : Finset ℝ := {0, 1, 3}
  let K := vietorisRipsSubcomplex S 1
  have htri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      (1 : ℝ) < dist x y ∨ (1 : ℝ) < dist x z ∨ (1 : ℝ) < dist y z := by
    intro x hx y hy z hz hxy hxz hyz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      rcases hz with rfl | rfl | rfl <;>
      first | contradiction | norm_num [Real.dist_eq]
  have h0K : ({(0 : ℝ)} : Finset ℝ) ∈ K :=
    singleton_mem_vietorisRipsSubcomplex zero_le_one (Finset.mem_insert_self 0 {1, 3})
  have h01K : ({(0 : ℝ), 1} : Finset ℝ) ∈ K := pair_zero_one_mem_vietorisRipsSubcomplex_real
  have hcard01 : ({(0 : ℝ), 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  let e1 : K.Simplex 1 := ⟨{0, 1}, h01K, hcard01⟩
  have he1 : ∀ σ : K.Simplex 1, σ = e1 := fun σ ↦ by
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [σ.card_eq, hcard01])
    intro x hx
    have hmem := mem_vietorisRipsSubcomplex_iff.mp σ.mem
    have hxS := hmem.2.1 hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hxS
    rcases hxS with rfl | rfl | rfl
    · exact Finset.mem_insert_self 0 {1}
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
    · have hgt1 : 1 < σ.val.card := by rw [σ.card_eq]; omega
      obtain ⟨y, hy, hy3⟩ := Finset.exists_mem_ne hgt1 3
      have hyS := hmem.2.1 hy
      have hdist := hmem.2.2.2 y hy 3 hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hyS
      rcases hyS with rfl | rfl | rfl
      · norm_num [Real.dist_eq] at hdist
      · norm_num [Real.dist_eq] at hdist
      · exact (hy3 rfl).elim
  have hker : LinearMap.ker (K.zmodTwoBoundary 0) = ⊥ :=
    ker_zmodTwoBoundary_zero_eq_bot_of_unique K e1 he1 ⟨{0}, h0K, Finset.card_singleton 0⟩
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 0 {1}))
  rw [vietorisRipsBetti_one_eq_finrank_ker S htri, hker, finrank_bot]

end RealWitnesses

end PreAbstractSimplicialComplex

end
