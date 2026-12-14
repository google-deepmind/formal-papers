/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.DoubleSplit.Defs
import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Basic.Path
import Mathlib.Tactic.TypeStar

/-!
# Striations under complementation

A striation `L` of `G` consists of strips `S₁, …, S_m` of `G` and antistrips `T₁, …, T_n`, which are
strips of the complement. Many arguments about striations say that the same holds by taking
complements. This file supplies that transfer. Exchanging the strips and antistrips turns a
striation of `G` into a striation of the complement, and keeps maximality. A set `X` resolves `L`
exactly when the rest of `V(L)` is local for the exchanged striation in the complement.

## Main results

* `isStriation_compl`: striations
* `maximalStriation_compl`: maximal striations
* `resolves_iff_local_compl`: resolving and local sets

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V : Type*}

/-! ### The two bridging lemmas -/

/-- Two points of disjoint sets are distinct. -/
private theorem ne_of_disjoint {P Q : Set V} (h : Disjoint P Q) {x y : V}
    (hx : x ∈ P) (hy : y ∈ Q) : x ≠ y := by
  rintro rfl
  exact Set.disjoint_left.mp h hx hy

/-- `Gᶜ.IsCompleteBetween P Q` unfolds to `∀ p ∈ P, ∀ q ∈ Q, p ≠ q ∧ ¬ G.Adj p q`, so it is
`G.IsAntiCompleteBetween P Q` **plus** the disequalities; under `Disjoint P Q` the two agree. -/
private theorem complete_compl_iff {G : SimpleGraph V} {P Q : Set V} (h : Disjoint P Q) :
    Gᶜ.IsCompleteBetween P Q ↔ G.IsAntiCompleteBetween P Q := by
  constructor
  · intro hc _ hx _ hy
    exact (hc hx hy).2
  · intro ha _ hx _ hy
    exact ⟨ne_of_disjoint h hx hy, ha hx hy⟩

/-- `Gᶜ.IsAntiCompleteBetween P Q` unfolds to `∀ p ∈ P, ∀ q ∈ Q, p = q ∨ G.Adj p q`, so it is
`G.IsCompleteBetween P Q` **minus** the disequalities; under `Disjoint P Q` the two agree. -/
private theorem anticomplete_compl_iff {G : SimpleGraph V} {P Q : Set V} (h : Disjoint P Q) :
    Gᶜ.IsAntiCompleteBetween P Q ↔ G.IsCompleteBetween P Q := by
  constructor
  · intro ha _ hx _ hy
    by_contra hadj
    exact ha hx hy ⟨ne_of_disjoint h hx hy, hadj⟩
  · intro hc _ hx _ hy hadj
    exact hadj.2 (hc hx hy)

/-! ### Vertex-set bookkeeping -/

/-- Every vertex on a rung of `R` belongs to the vertex set of `R`. -/
private theorem mem_stripVertices_of_isSRung {H : SimpleGraph V} {R : Set V × Set V × Set V}
    {p : List V} (hR : IsSRung H R p) {x : V} (hx : x ∈ p) : x ∈ stripVertices R := by
  obtain ⟨A, C, B⟩ := R
  obtain ⟨a, b, hpath, haA, hbB, -, -, hint⟩ := hR
  dsimp only [stripVertices]
  by_cases hxa : x = a
  · subst hxa
    exact Set.mem_union_left _ (Set.mem_union_left _ haA)
  · by_cases hxb : x = b
    · subst hxb
      exact Set.mem_union_left _ (Set.mem_union_right _ hbB)
    · exact Set.mem_union_right _
        (hint x ((mem_interior_iff_of_pathFrom hpath).mpr ⟨hx, hxa, hxb⟩))

/-- `V(Sᵢ) ⊆ V(L)`. -/
theorem stripVertices_S_subset {m n : ℕ} (S : Fin m → Set V × Set V × Set V)
    (T : Fin n → Set V × Set V × Set V) (i : Fin m) :
    stripVertices (S i) ⊆ striationVertices S T := by
  intro x hx
  exact Set.mem_union_left _ (Set.mem_iUnion_of_mem i hx)

/-- `V(Tⱼ) ⊆ V(L)`. -/
theorem stripVertices_T_subset {m n : ℕ} (S : Fin m → Set V × Set V × Set V)
    (T : Fin n → Set V × Set V × Set V) (j : Fin n) :
    stripVertices (T j) ⊆ striationVertices S T := by
  intro x hx
  exact Set.mem_union_right _ (Set.mem_iUnion_of_mem j hx)

/-- Every vertex of an `Sᵢ`-rung lies in `V(L)`. -/
theorem mem_striationVertices_of_isSRung {H : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {i : Fin m} {p : List V} (hR : IsSRung H (S i) p) {x : V} (hx : x ∈ p) :
    x ∈ striationVertices S T :=
  stripVertices_S_subset S T i (mem_stripVertices_of_isSRung hR hx)

/-- Every vertex of a `Tⱼ`-antirung lies in `V(L)`. -/
theorem mem_striationVertices_of_isSRung' {H : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {j : Fin n} {p : List V} (hR : IsSRung H (T j) p) {x : V} (hx : x ∈ p) :
    x ∈ striationVertices S T :=
  stripVertices_T_subset S T j (mem_stripVertices_of_isSRung hR hx)

/-! ### `V(L)` does not see the strip/antistrip labelling -/

/-- The vertex set of a striation does not depend on the order of the two families. -/
theorem striationVertices_swap {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V) :
    striationVertices T S = striationVertices S T :=
  Set.union_comm _ _

/-! ### Strips and antistrips exchange under complementation -/

/-- A strip of `G` is an antistrip of `Gᶜ`. -/
private theorem isAntistrip_compl {G : SimpleGraph V} {S : Set V × Set V × Set V} :
    IsAntistrip Gᶜ S ↔ IsStrip G S := by
  rw [IsAntistrip, compl_compl]

/-- An antistrip of `G` is a strip of `Gᶜ` by definition. -/
private theorem isStrip_compl {G : SimpleGraph V} {T : Set V × Set V × Set V} :
    IsStrip Gᶜ T ↔ IsAntistrip G T := Iff.rfl

/-! ### Parallel and co-parallel exchange under complementation -/

/-- **Parallel becomes co-parallel under complementation with the roles exchanged.**

`ParallelStripAntistrip Gᶜ T S` puts the antistrip `T` into the *strip* slot of `Gᶜ`; reading off
the four bullets and applying `complete_compl_iff` / `anticomplete_compl_iff` gives exactly
`ParallelStripAntistrip G (A, C, B) (Y, Z, X)`, i.e. `CoParallel G S T`. -/
private theorem parallel_compl {G : SimpleGraph V} {S T : Set V × Set V × Set V}
    (hd : Disjoint (stripVertices S) (stripVertices T)) :
    ParallelStripAntistrip Gᶜ T S ↔ CoParallel G S T := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨X, Z, Y⟩ := T
  have hd' : Disjoint (A ∪ B ∪ C) (X ∪ Y ∪ Z) := hd
  have sA : A ⊆ A ∪ B ∪ C := fun z hz => Or.inl (Or.inl hz)
  have sB : B ⊆ A ∪ B ∪ C := fun z hz => Or.inl (Or.inr hz)
  have sC : C ⊆ A ∪ B ∪ C := fun z hz => Or.inr hz
  have sX : X ⊆ X ∪ Y ∪ Z := fun z hz => Or.inl (Or.inl hz)
  have sY : Y ⊆ X ∪ Y ∪ Z := fun z hz => Or.inl (Or.inr hz)
  have sZ : Z ⊆ X ∪ Y ∪ Z := fun z hz => Or.inr hz
  have dXAC : Disjoint X (A ∪ C) := hd'.symm.mono sX (Set.union_subset sA sC)
  have dYBC : Disjoint Y (B ∪ C) := hd'.symm.mono sY (Set.union_subset sB sC)
  have dAYZ : Disjoint A (Y ∪ Z) := hd'.mono sA (Set.union_subset sY sZ)
  have dBXZ : Disjoint B (X ∪ Z) := hd'.mono sB (Set.union_subset sX sZ)
  simp only [ParallelStripAntistrip, CoParallel, reverseStrip]
  rw [complete_compl_iff dXAC, complete_compl_iff dYBC,
    anticomplete_compl_iff dAYZ, anticomplete_compl_iff dBXZ]
  tauto

/-- **Co-parallel becomes parallel under complementation with the roles exchanged.** -/
private theorem coParallel_compl {G : SimpleGraph V} {S T : Set V × Set V × Set V}
    (hd : Disjoint (stripVertices S) (stripVertices T)) :
    CoParallel Gᶜ T S ↔ ParallelStripAntistrip G S T := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨X, Z, Y⟩ := T
  have hd' : Disjoint (A ∪ B ∪ C) (X ∪ Y ∪ Z) := hd
  have sA : A ⊆ A ∪ B ∪ C := fun z hz => Or.inl (Or.inl hz)
  have sB : B ⊆ A ∪ B ∪ C := fun z hz => Or.inl (Or.inr hz)
  have sC : C ⊆ A ∪ B ∪ C := fun z hz => Or.inr hz
  have sX : X ⊆ X ∪ Y ∪ Z := fun z hz => Or.inl (Or.inl hz)
  have sY : Y ⊆ X ∪ Y ∪ Z := fun z hz => Or.inl (Or.inr hz)
  have sZ : Z ⊆ X ∪ Y ∪ Z := fun z hz => Or.inr hz
  have dXBC : Disjoint X (B ∪ C) := hd'.symm.mono sX (Set.union_subset sB sC)
  have dYAC : Disjoint Y (A ∪ C) := hd'.symm.mono sY (Set.union_subset sA sC)
  have dBYZ : Disjoint B (Y ∪ Z) := hd'.mono sB (Set.union_subset sY sZ)
  have dAXZ : Disjoint A (X ∪ Z) := hd'.mono sA (Set.union_subset sX sZ)
  simp only [ParallelStripAntistrip, CoParallel, reverseStrip]
  rw [complete_compl_iff dXBC, complete_compl_iff dYAC,
    anticomplete_compl_iff dBYZ, anticomplete_compl_iff dAXZ]
  tauto

/-- A strip and an antistrip cannot be both parallel and co-parallel, since their end sets are
nonempty and cannot be both complete and anticomplete. -/
theorem not_parallel_and_coParallel {G : SimpleGraph V} {S T : Set V × Set V × Set V}
    (hS : IsStrip G S) (hT : IsAntistrip G T) :
    ¬ (ParallelStripAntistrip G S T ∧ CoParallel G S T) := by
  obtain ⟨A, C, B⟩ := S
  obtain ⟨X, Z, Y⟩ := T
  rintro ⟨hp, hc⟩
  simp only [ParallelStripAntistrip, CoParallel, reverseStrip] at hp hc
  obtain ⟨-, -, -, ⟨a, ha⟩, -⟩ := hS
  obtain ⟨-, -, -, ⟨x, hx⟩, -⟩ := hT
  have h1 : G.Adj a x := hp.1.1 ha (Set.mem_union_left _ hx)
  have h2 : ¬ G.Adj x a := hc.2.2 hx (Set.mem_union_left _ ha)
  exact h2 h1.symm

/-! ### Twists -/

/-- Pure propositional equivalence for transposing a twist's 2×2 bit matrix. -/
private theorem twist_prop_iff {p11 c11 p12 c12 p21 c21 p22 c22 : Prop} :
    (((c11 ∧ c12 ∨ p11 ∧ p12) ∧ (c21 ∧ p22 ∨ p21 ∧ c22)) ∨
      ((c21 ∧ c22 ∨ p21 ∧ p22) ∧ (c11 ∧ p12 ∨ p11 ∧ c12))) ↔
    (((p11 ∧ p21 ∨ c11 ∧ c21) ∧ (p12 ∧ c22 ∨ c12 ∧ p22)) ∨
      ((p12 ∧ p22 ∨ c12 ∧ c22) ∧ (p11 ∧ c21 ∨ c11 ∧ p21))) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h1 with ⟨hc11, hc12⟩ | ⟨hp11, hp12⟩ <;> rcases h2 with ⟨hc21, hp22⟩ | ⟨hp21, hc22⟩
      · exact Or.inl ⟨Or.inr ⟨hc11, hc21⟩, Or.inr ⟨hc12, hp22⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hc12, hc22⟩, Or.inr ⟨hc11, hp21⟩⟩
      · exact Or.inr ⟨Or.inl ⟨hp12, hp22⟩, Or.inl ⟨hp11, hc21⟩⟩
      · exact Or.inl ⟨Or.inl ⟨hp11, hp21⟩, Or.inl ⟨hp12, hc22⟩⟩
    · rcases h1 with ⟨hc21, hc22⟩ | ⟨hp21, hp22⟩ <;> rcases h2 with ⟨hc11, hp12⟩ | ⟨hp11, hc12⟩
      · exact Or.inl ⟨Or.inr ⟨hc11, hc21⟩, Or.inl ⟨hp12, hc22⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hc12, hc22⟩, Or.inl ⟨hp11, hc21⟩⟩
      · exact Or.inr ⟨Or.inl ⟨hp12, hp22⟩, Or.inr ⟨hc11, hp21⟩⟩
      · exact Or.inl ⟨Or.inl ⟨hp11, hp21⟩, Or.inr ⟨hc12, hp22⟩⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases h1 with ⟨hp11, hp21⟩ | ⟨hc11, hc21⟩ <;> rcases h2 with ⟨hp12, hc22⟩ | ⟨hc12, hp22⟩
      · exact Or.inl ⟨Or.inr ⟨hp11, hp12⟩, Or.inr ⟨hp21, hc22⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hp21, hp22⟩, Or.inr ⟨hp11, hc12⟩⟩
      · exact Or.inr ⟨Or.inl ⟨hc21, hc22⟩, Or.inl ⟨hc11, hp12⟩⟩
      · exact Or.inl ⟨Or.inl ⟨hc11, hc12⟩, Or.inl ⟨hc21, hp22⟩⟩
    · rcases h1 with ⟨hp12, hp22⟩ | ⟨hc12, hc22⟩ <;> rcases h2 with ⟨hp11, hc21⟩ | ⟨hc11, hp21⟩
      · exact Or.inl ⟨Or.inr ⟨hp11, hp12⟩, Or.inl ⟨hc21, hp22⟩⟩
      · exact Or.inr ⟨Or.inr ⟨hp21, hp22⟩, Or.inl ⟨hc11, hp12⟩⟩
      · exact Or.inr ⟨Or.inl ⟨hc21, hc22⟩, Or.inr ⟨hp11, hc12⟩⟩
      · exact Or.inl ⟨Or.inl ⟨hc11, hc12⟩, Or.inr ⟨hp21, hc22⟩⟩

/-- If each of `S₁, S₂` is disjoint from each of `T₁, T₂`, then `(S₁, S₂, T₁, T₂)` is a twist in `G`
exactly when `(T₁, T₂, S₁, S₂)` is a twist in the complement. -/
theorem isTwist_compl {G : SimpleGraph V} {S₁ S₂ T₁ T₂ : Set V × Set V × Set V}
    (hd11 : Disjoint (stripVertices S₁) (stripVertices T₁))
    (hd12 : Disjoint (stripVertices S₁) (stripVertices T₂))
    (hd21 : Disjoint (stripVertices S₂) (stripVertices T₁))
    (hd22 : Disjoint (stripVertices S₂) (stripVertices T₂)) :
    IsTwist Gᶜ T₁ T₂ S₁ S₂ ↔ IsTwist G S₁ S₂ T₁ T₂ := by
  simp only [IsTwist, AgreeOn]
  rw [parallel_compl hd11, parallel_compl hd12, parallel_compl hd21, parallel_compl hd22,
    coParallel_compl hd11, coParallel_compl hd12, coParallel_compl hd21, coParallel_compl hd22]
  exact twist_prop_iff

/-! ### Striations -/

/-- Exchanging the strips and antistrips of a striation of `G` gives a striation of the complement
of `G`. -/
theorem isStriation_compl {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (h : IsStriation G S T) : IsStriation Gᶜ T S := by
  obtain ⟨hS, hT, hSS, hTT, hST, hSrung, hTrung, hm, hn, hSanti, hTcomp, hpc, htw1, htw2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the `Tⱼ` are strips of `Gᶜ`
    exact hT
  · -- the `Sᵢ` are antistrips of `Gᶜ`
    intro i
    unfold IsAntistrip
    rw [compl_compl]
    exact hS i
  · exact hTT
  · exact hSS
  · exact fun j i => (hST i j).symm
  · exact hTrung
  · -- `Sᵢ`-antirungs of `Gᶜ` are exactly `Sᵢ`-rungs of `G`
    intro i p hp
    rw [compl_compl] at hp
    exact hSrung i p hp
  · exact hn
  · exact hm
  · -- `Tⱼ` complete to `Tⱼ'` in `G` becomes anticomplete in `Gᶜ`
    intro j j' hjj'
    exact (anticomplete_compl_iff (hTT j j' (ne_of_lt hjj'))).mpr (hTcomp j j' hjj')
  · -- `Sᵢ` anticomplete to `Sᵢ'` in `G` becomes complete in `Gᶜ`
    intro i i' hii'
    exact (complete_compl_iff (hSS i i' (ne_of_lt hii'))).mpr (hSanti i i' hii')
  · -- parallel and co-parallel exchange
    intro j i
    rcases hpc i j with hp | hcp
    · exact Or.inr ((coParallel_compl (hST i j)).mpr hp)
    · exact Or.inl ((parallel_compl (hST i j)).mpr hcp)
  · -- twists witnessing pairs of strips of `Gᶜ` (= antistrips of `G`)
    intro j j' hjj'
    obtain ⟨i, i', hii', htw⟩ := htw2 j j' hjj'
    exact ⟨i, i', hii',
      (isTwist_compl (hST i j) (hST i j') (hST i' j) (hST i' j')).mpr htw⟩
  · -- twists witnessing pairs of antistrips of `Gᶜ` (= strips of `G`)
    intro i i' hii'
    obtain ⟨j, j', hjj', htw⟩ := htw1 i i' hii'
    exact ⟨j, j', hjj',
      (isTwist_compl (hST i j) (hST i j') (hST i' j) (hST i' j')).mpr htw⟩

/-- **A maximal striation of `G` gives a maximal striation of `Gᶜ`.**

A striation `(S', T')` of `Gᶜ` with `V(L) ⊂ V(L')` gives, by `isStriation_compl` and
`compl_compl`, a striation `(T', S')` of `G` with the same vertex set (`striationVertices_swap`),
contradicting maximality in `G`. -/
theorem maximalStriation_compl {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (h : MaximalStriation G S T) : MaximalStriation Gᶜ T S := by
  refine ⟨isStriation_compl h.1, ?_⟩
  rintro ⟨m', n', S', T', hstr', hlt⟩
  refine h.2 ⟨n', m', T', S', ?_, ?_⟩
  · have hback := isStriation_compl hstr'
    rwa [compl_compl] at hback
  · rw [striationVertices_swap S' T']
    rwa [striationVertices_swap S T] at hlt

/-! ### `resolves` and `local` exchange under complementation -/

/-- For `X ⊆ V(L)`, the set `X` resolves the striation `L` of `G` exactly when `V(L) \ X` is local
for the exchanged striation in the complement. -/
theorem resolves_iff_local_compl {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {X : Set V} :
    ResolvesStriation G S T X ↔
      LocalForStriation Gᶜ T S (striationVertices S T \ X) := by
  obtain ⟨-, -, -, -, hdisj, -⟩ := hL
  have hb1 : ∀ j : Fin n,
      ((striationVertices S T \ X) ∩ stripVertices (T j)).Nonempty ↔
        ¬ (stripVertices (T j) ⊆ X) := by
    intro j
    constructor
    · rintro ⟨v, ⟨-, hvX⟩, hvT⟩ hsub
      exact hvX (hsub hvT)
    · intro hns
      obtain ⟨v, hvT, hvX⟩ := Set.not_subset.mp hns
      exact ⟨v, ⟨stripVertices_T_subset S T j hvT, hvX⟩, hvT⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j j' hj hj'
      exact h1 j j' ((hb1 j).mp hj) ((hb1 j').mp hj')
    · intro i p hp
      rw [compl_compl] at hp
      obtain ⟨v, hvp, hvX⟩ := h2 i p hp
      exact ⟨v, hvp, fun hc => hc.2 hvX⟩
    · intro u hu w hw
      obtain ⟨⟨-, huX⟩, huT⟩ := hu
      obtain ⟨⟨-, hwX⟩, hwS⟩ := hw
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp huT
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hwS
      refine ⟨(ne_of_disjoint (hdisj i j) hi hj).symm, ?_⟩
      intro hadj
      rcases h3 w hwS u huT hadj.symm with hc | hc
      · exact hwX hc
      · exact huX hc
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro j j' hj hj'
      exact h1 j j' ((hb1 j).mpr hj) ((hb1 j').mpr hj')
    · intro i p hp
      have hp' : IsSRung Gᶜᶜ (S i) p := by rwa [compl_compl]
      obtain ⟨v, hvp, hv⟩ := h2 i p hp'
      refine ⟨v, hvp, ?_⟩
      by_contra hvX
      exact hv ⟨mem_striationVertices_of_isSRung (T := T) hp hvp, hvX⟩
    · intro u hu w hw hadj
      by_contra hcon
      push Not at hcon
      obtain ⟨huX, hwX⟩ := hcon
      have huL : u ∈ striationVertices S T := Set.mem_union_left _ hu
      have hwL : w ∈ striationVertices S T := Set.mem_union_right _ hw
      exact (h3 ⟨⟨hwL, hwX⟩, hw⟩ ⟨⟨huL, huX⟩, hu⟩).2 hadj.symm

/-- **The dual of `resolves_iff_local_compl`**: being local for `L` in `G` is resolving the
exchanged striation in `Ḡ`.  Same three clause-by-clause matches, read the other way. -/
theorem local_iff_resolves_compl {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    (hL : IsStriation G S T) {X : Set V} :
    LocalForStriation G S T X ↔
      ResolvesStriation Gᶜ T S (striationVertices S T \ X) := by
  obtain ⟨-, -, -, -, hdisj, -⟩ := hL
  have hb1 : ∀ i : Fin m,
      (X ∩ stripVertices (S i)).Nonempty ↔
        ¬ (stripVertices (S i) ⊆ striationVertices S T \ X) := by
    intro i
    constructor
    · rintro ⟨v, hvX, hvS⟩ hsub
      exact (hsub hvS).2 hvX
    · intro hns
      obtain ⟨v, hvS, hv⟩ := Set.not_subset.mp hns
      refine ⟨v, ?_, hvS⟩
      by_contra hvX
      exact hv ⟨stripVertices_S_subset S T i hvS, hvX⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i i' hi hi'
      exact h1 i i' ((hb1 i).mpr hi) ((hb1 i').mpr hi')
    · intro j p hp
      obtain ⟨v, hvp, hvX⟩ := h2 j p hp
      exact ⟨v, hvp, mem_striationVertices_of_isSRung' (S := S) hp hvp, hvX⟩
    · intro u hu w hw hadj
      by_contra hcon
      push Not at hcon
      obtain ⟨hu', hw'⟩ := hcon
      have huL : u ∈ striationVertices S T := Set.mem_union_right _ hu
      have hwL : w ∈ striationVertices S T := Set.mem_union_left _ hw
      have huX : u ∈ X := by by_contra hc; exact hu' ⟨huL, hc⟩
      have hwX : w ∈ X := by by_contra hc; exact hw' ⟨hwL, hc⟩
      exact hadj.2 (h3 ⟨hwX, hw⟩ ⟨huX, hu⟩).symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i i' hi hi'
      exact h1 i i' ((hb1 i).mp hi) ((hb1 i').mp hi')
    · intro j p hp
      obtain ⟨v, hvp, hv⟩ := h2 j p hp
      exact ⟨v, hvp, hv.2⟩
    · intro u hu w hw
      obtain ⟨huX, huS⟩ := hu
      obtain ⟨hwX, hwT⟩ := hw
      by_contra hadj
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp huS
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwT
      have hcadj : Gᶜ.Adj w u :=
        ⟨(ne_of_disjoint (hdisj i j) hi hj).symm, fun hc => hadj hc.symm⟩
      rcases h3 w hwT u huS hcadj with hc | hc
      · exact hc.2 hwX
      · exact hc.2 huX

/-! ### The neighbourhood bridge -/

/-- **For `v ∉ L`, the `Gᶜ`-neighbours of `v` inside `L` are the complement inside `L` of its
`G`-neighbours there.**  The hypothesis `v ∉ L` is what supplies the disequality that
`Gᶜ.Adj v w` carries over `¬ G.Adj v w`. -/
theorem compl_neighborSet_inter {G : SimpleGraph V} {v : V} {L : Set V} (hv : v ∉ L) :
    Gᶜ.neighborSet v ∩ L = L \ (G.neighborSet v ∩ L) := by
  ext w
  constructor
  · rintro ⟨hadj, hwL⟩
    refine ⟨hwL, ?_⟩
    rintro ⟨hadj', -⟩
    exact hadj.2 hadj'
  · rintro ⟨hwL, hnot⟩
    refine ⟨⟨?_, ?_⟩, hwL⟩
    · rintro rfl
      exact hv hwL
    · intro hadj
      exact hnot ⟨hadj, hwL⟩

end PaperLib.PerfectGraph
