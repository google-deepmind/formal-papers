/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101ClaimOnePart1
public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Prisms
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101Assembly
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.RousselRubio
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismSymmetry
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101LinkOntoTriangle
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101K4Appearance
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_4

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101ClaimOne`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm101ClaimOnePart1`.
-/

@[expose] public section
namespace PaperLib.PerfectGraph.ProofLemmas.Thm101ClaimOne
open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Prisms PaperLib.PerfectGraph.Types.Prisms.SPGT
open PaperLib.PerfectGraph.ProofLemmas
open PaperLib.PerfectGraph.Types.RousselRubio PaperLib.PerfectGraph.Types.RousselRubio.SPGT
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **Case A of claim (1)**: PAPER *"suppose it only meets `R₁` and `R₂`. … So `c₁, d₁` are
adjacent, and similarly so are `c₂, d₂`, but then statement 1 of the theorem holds."* -/
theorem case_two_paths [Finite V] {G : SimpleGraph V} (hG : Berge G) {a b : Fin 3 → V}
    {R : Fin 3 → List V} {K X : Set V} {v : V}
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {x : V | x ∈ R 0} ∪ {x : V | x ∈ R 1} ∪ {x : V | x ∈ R 2})
    (hXdef : ∀ x : V, x ∈ X ↔ (x ∈ K ∧ G.Adj x v))
    (hXloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) X)
    (hvK : ∀ i : Fin 3, v ∉ R i)
    (hmaj : ¬ MajorForPrism G a b v)
    (hmeet0 : ∃ x ∈ R 0, G.Adj v x) (hmeet1 : ∃ x ∈ R 1, G.Adj v x)
    (hno2 : ∀ x ∈ R 2, ¬ G.Adj v x) :
    _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.Concl G a b R K [v] v v := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨hAtri, hBtri, hABne, hp, hedge⟩ := PrismSymmetry.formPrism_family.mp hprism
  have hlen2 := two_le_length hprism
  have hnd0 : (R 0).Nodup := (hp 0).1.2.1
  have hnd1 : (R 1).Nodup := (hp 1).1.2.1
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  -- "since `f₁` is not major, we may assume it has at most one neighbour in `A`"
  have hmajsplit : (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j))) ∨
      (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b i) ∧ G.Adj v (b j))) := by
    rcases not_and_or.mp hmaj with h | h
    · refine Or.inl (fun i j hij hcon => h ?_)
      have hsub : ({a i, a j} : Set V) ⊆ ({a 0, a 1, a 2} : Set V) ∩ G.neighborSet v := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨by rcases fin3_cases i with rfl | rfl | rfl <;> simp, hcon.1⟩
        · exact ⟨by rcases fin3_cases j with rfl | rfl | rfl <;> simp, hcon.2⟩
      calc 2 = ({a i, a j} : Set V).ncard := (Set.ncard_pair (hAtri i j hij).ne).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
    · refine Or.inr (fun i j hij hcon => h ?_)
      have hsub : ({b i, b j} : Set V) ⊆ ({b 0, b 1, b 2} : Set V) ∩ G.neighborSet v := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨by rcases fin3_cases i with rfl | rfl | rfl <;> simp, hcon.1⟩
        · exact ⟨by rcases fin3_cases j with rfl | rfl | rfl <;> simp, hcon.2⟩
      calc 2 = ({b i, b j} : Set V).ncard := (Set.ncard_pair (hBtri i j hij).ne).symm
        _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  -- the swapped labelling, used to run each step on `R 1` as well as on `R 0`
  have hs0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
  have hs1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
  have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hprism' := PrismSymmetry.formPrism_perm hprism (Equiv.swap (0 : Fin 3) 1)
  have hK' : K = {x : V | x ∈ R ((Equiv.swap (0 : Fin 3) 1) 0)} ∪
      {x : V | x ∈ R ((Equiv.swap (0 : Fin 3) 1) 1)} ∪
      {x : V | x ∈ R ((Equiv.swap (0 : Fin 3) 1) 2)} := by
    rw [hK]
    exact (PrismSymmetry.prismVertices_perm R (Equiv.swap (0 : Fin 3) 1)).symm
  have hXloc' : ¬ LocalForPrism (fun i => a ((Equiv.swap (0 : Fin 3) 1) i))
      (fun i => b ((Equiv.swap (0 : Fin 3) 1) i))
      (R ((Equiv.swap (0 : Fin 3) 1) 0)) (R ((Equiv.swap (0 : Fin 3) 1) 1))
      (R ((Equiv.swap (0 : Fin 3) 1) 2)) X :=
    fun h => hXloc ((PrismSymmetry.localForPrism_perm (Equiv.swap (0 : Fin 3) 1)).mp h)
  have hvK' : ∀ i : Fin 3, v ∉ R ((Equiv.swap (0 : Fin 3) 1) i) :=
    fun i => hvK ((Equiv.swap (0 : Fin 3) 1) i)
  -- the paper's `c₁, d₁, c₂, d₂`
  obtain ⟨k0, hk0, hC0path, hc0adj, hC0sub, hC0min, hC0b, hk0min⟩ := first_attach (hp 0) hmeet0
  obtain ⟨k0', hk0', hD0path, hd0adj, hD0sub, hD0min, hD0a, hk0max⟩ := last_attach (hp 0) hmeet0
  obtain ⟨k1, hk1, hC1path, hc1adj, hC1sub, hC1min, hC1b, hk1min⟩ := first_attach (hp 1) hmeet1
  obtain ⟨k1', hk1', hD1path, hd1adj, hD1sub, hD1min, hD1a, hk1max⟩ := last_attach (hp 1) hmeet1
  -- "So `c₁` is different from `d₁`, and similarly `c₂` is different from `d₂`"
  have hk0lt : k0 < k0' := by
    obtain ⟨x, hx, y, hy, hxy, hax, hay⟩ :=
      two_attachments hG hprism hK hXdef hXloc hvK hmeet0 hmeet1 hno2
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
    have h1 := hk0min s hs hax
    have h2 := hk0max s hs hax
    have h3 := hk0min t ht hay
    have h4 := hk0max t ht hay
    rcases Nat.lt_or_ge k0 k0' with h | h
    · exact h
    · exact absurd (hnd0.getElem_inj_iff.mpr (by omega : s = t)) hxy
  have hk1lt : k1 < k1' := by
    obtain ⟨x, hx, y, hy, hxy, hax, hay⟩ :=
      two_attachments hG hprism' hK' hXdef hXloc' hvK'
        (by rw [hs0]; exact hmeet1) (by rw [hs1]; exact hmeet0)
        (by rw [hs2]; exact hno2)
    rw [hs0] at hx hy
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hy
    have h1 := hk1min s hs hax
    have h2 := hk1max s hs hax
    have h3 := hk1min t ht hay
    have h4 := hk1max t ht hay
    rcases Nat.lt_or_ge k1 k1' with h | h
    · exact h
    · exact absurd (hnd1.getElem_inj_iff.mpr (by omega : s = t)) hxy
  -- "So `c₁, d₁` are adjacent, and similarly so are `c₂, d₂`"
  have hk0succ : k0' = k0 + 1 := by
    have := ends_adjacent hG hprism hmajsplit hk0 hk0' hk1 hk1' hc0adj hd0adj hc1adj hd1adj hk1lt
    omega
  have hmajsplit' : (∀ i j : Fin 3, i ≠ j →
        ¬ (G.Adj v ((fun i => a ((Equiv.swap (0 : Fin 3) 1) i)) i) ∧
           G.Adj v ((fun i => a ((Equiv.swap (0 : Fin 3) 1) i)) j))) ∨
      (∀ i j : Fin 3, i ≠ j →
        ¬ (G.Adj v ((fun i => b ((Equiv.swap (0 : Fin 3) 1) i)) i) ∧
           G.Adj v ((fun i => b ((Equiv.swap (0 : Fin 3) 1) i)) j))) := by
    rcases hmajsplit with h | h
    · exact Or.inl fun i j hij => h _ _ fun hc => hij ((Equiv.swap (0 : Fin 3) 1).injective hc)
    · exact Or.inr fun i j hij => h _ _ fun hc => hij ((Equiv.swap (0 : Fin 3) 1).injective hc)
  have hk1succ : k1' = k1 + 1 := by
    have h := ends_adjacent (R := fun i => R ((Equiv.swap (0 : Fin 3) 1) i))
      hG hprism' hmajsplit' hk1 hk1' hk0 hk0'
      hc1adj hd1adj hc0adj hd0adj hk0lt
    omega
  subst hk0succ
  subst hk1succ
  -- "but then statement 1 of the theorem holds"
  have hvnotK : v ∉ K := by
    intro hc
    obtain ⟨i, hi⟩ := hKR v hc
    exact hvK i hi
  have hf : IsPathFrom G [v] v v :=
    ⟨PathBasics.isPathList_singleton G v, by simp, by simp⟩
  have hno : ∀ x ∈ [v], ∀ k ∈ K, G.Adj x k →
      (x = v ∧ (k = (R 0)[k0]'hk0 ∨ k = (R 0)[k0 + 1]'hk0')) ∨
      (x = v ∧ (k = (R 1)[k1]'hk1 ∨ k = (R 1)[k1 + 1]'hk1')) := by
    intro x hx kk hkkK hadj
    have hxv : x = v := by simpa using hx
    subst hxv
    obtain ⟨i, hki⟩ := hKR kk hkkK
    rcases fin3_cases i with rfl | rfl | rfl
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk0min t ht hadj
      have h2 := hk0max t ht hadj
      rcases (by omega : t = k0 ∨ t = k0 + 1) with h | h
      · exact Or.inl ⟨rfl, Or.inl (hnd0.getElem_inj_iff.mpr h)⟩
      · exact Or.inl ⟨rfl, Or.inr (hnd0.getElem_inj_iff.mpr h)⟩
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hki
      have h1 := hk1min t ht hadj
      have h2 := hk1max t ht hadj
      rcases (by omega : t = k1 ∨ t = k1 + 1) with h | h
      · exact Or.inr ⟨rfl, Or.inl (hnd1.getElem_inj_iff.mpr h)⟩
      · exact Or.inr ⟨rfl, Or.inr (hnd1.getElem_inj_iff.mpr h)⟩
    · exact absurd hadj (hno2 kk hki)
  refine ⟨a, b, R, Equiv.refl (Fin 3), rfl, Or.inl ⟨rfl, rfl⟩,
    Or.inl ⟨(R 0)[k0]'hk0, (R 0)[k0 + 1]'hk0', List.getElem_mem _, List.getElem_mem _,
      PathBasics.path_adj_succ (hp 0).1 hk0', hc0adj, hd0adj,
      (R 1)[k1]'hk1, (R 1)[k1 + 1]'hk1', List.getElem_mem _, List.getElem_mem _,
      PathBasics.path_adj_succ (hp 1).1 hk1', hc1adj, hd1adj, hno, ?_⟩⟩
  exact _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101K4Appearance.appears_K4_of_case_one G hG a b
      R K [v] v v
    ((R 0)[k0]'hk0) ((R 0)[k0 + 1]'hk0') ((R 1)[k1]'hk1) ((R 1)[k1 + 1]'hk1')
    hprism hK hf (by
      intro x hx
      have hxv : x = v := by simpa using hx
      subst hxv
      simpa using hvnotK)
    (List.getElem_mem _) (List.getElem_mem _) (PathBasics.path_adj_succ (hp 0).1 hk0')
    hc0adj hd0adj
    (List.getElem_mem _) (List.getElem_mem _) (PathBasics.path_adj_succ (hp 1).1 hk1')
    hc1adj hd1adj hno

/-! ### Claim (1) itself -/

omit [Fintype V] [DecidableEq V] in
/-- *"we may assume it has at most one neighbour in `A`, by exchanging `A` and `B` if
necessary"* — the disjunction the exchange chooses between. -/
theorem maj_split [Finite V] {G : SimpleGraph V} {a b : Fin 3 → V} {v : V}
    (hAtri : ∀ i j : Fin 3, i ≠ j → G.Adj (a i) (a j))
    (hBtri : ∀ i j : Fin 3, i ≠ j → G.Adj (b i) (b j))
    (hmaj : ¬ MajorForPrism G a b v) :
    (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (a i) ∧ G.Adj v (a j))) ∨
    (∀ i j : Fin 3, i ≠ j → ¬ (G.Adj v (b i) ∧ G.Adj v (b j))) := by
  have := Fintype.ofFinite V
  rcases not_and_or.mp hmaj with h | h
  · refine Or.inl (fun i j hij hcon => h ?_)
    have hsub : ({a i, a j} : Set V) ⊆ ({a 0, a 1, a 2} : Set V) ∩ G.neighborSet v := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rcases fin3_cases i with rfl | rfl | rfl <;> simp, hcon.1⟩
      · exact ⟨by rcases fin3_cases j with rfl | rfl | rfl <;> simp, hcon.2⟩
    calc 2 = ({a i, a j} : Set V).ncard := (Set.ncard_pair (hAtri i j hij).ne).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)
  · refine Or.inr (fun i j hij hcon => h ?_)
    have hsub : ({b i, b j} : Set V) ⊆ ({b 0, b 1, b 2} : Set V) ∩ G.neighborSet v := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rcases fin3_cases i with rfl | rfl | rfl <;> simp, hcon.1⟩
      · exact ⟨by rcases fin3_cases j with rfl | rfl | rfl <;> simp, hcon.2⟩
    calc 2 = ({b i, b j} : Set V).ncard := (Set.ncard_pair (hBtri i j hij).ne).symm
      _ ≤ _ := Set.ncard_le_ncard hsub (Set.toFinite _)

omit [Fintype V] [DecidableEq V] in
/-- *"by exchanging `A` and `B` if necessary"*, at the level of the packaged conclusion. -/
theorem concl_swap_rev (G : SimpleGraph V) (a b : Fin 3 → V) (R : Fin 3 → List V)
    (K : Set V) (f : List V) (f₁ fn : V)
    (h : _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.Concl G b a
        (fun i => (R i).reverse) K f f₁ fn) :
    _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.Concl G a b R K f f₁ fn := by
  obtain ⟨a', b', R', σ, hR', hab, hcase⟩ := h
  subst hR'
  exact ⟨a', b', fun i => R (σ i), σ, rfl, hab.symm, by
    simpa only [List.mem_reverse] using hcase⟩

omit [DecidableEq V] [Fintype V] in
/-- **10.1, claim (1)**: *"If `n = 1` then the theorem holds."* -/
theorem claim_one [Finite V] (G : SimpleGraph V) (hG : Berge G) (a b : Fin 3 → V)
    (R : Fin 3 → List V)
    (K F : Set V) (v : V)
    (hprism : FormPrism G a b (R 0) (R 1) (R 2))
    (hK : K = {v : V | v ∈ R 0} ∪ {v : V | v ∈ R 1} ∪ {v : V | v ∈ R 2})
    (hFK : F ⊆ Kᶜ)
    (hFloc : ¬ LocalForPrism a b (R 0) (R 1) (R 2) (attachments G F K))
    (hFmaj : ∀ w ∈ F, ¬ MajorForPrism G a b w)
    (hFsingle : F = {v}) :
    Thm101Assembly.Concl G a b R K [v] v v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hAtri, hBtri, hABne, hp, hedge⟩ := PrismSymmetry.formPrism_family.mp hprism
  have hvF : v ∈ F := by rw [hFsingle]; rfl
  have hmajv : ¬ MajorForPrism G a b v := hFmaj v hvF
  have hvnotK : v ∉ K := hFK hvF
  have hRK : ∀ i : Fin 3, ∀ x : V, x ∈ R i → x ∈ K := by
    intro i x hx
    rw [hK]
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr hx]
  have hKR : ∀ x : V, x ∈ K → ∃ i : Fin 3, x ∈ R i := by
    intro x hx
    rw [hK] at hx
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hx
    rcases hx with (h | h) | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  have hvK : ∀ i : Fin 3, v ∉ R i := fun i hc => hvnotK (hRK i v hc)
  have hXdef : ∀ x : V, x ∈ attachments G F K ↔ (x ∈ K ∧ G.Adj x v) := by
    intro x
    constructor
    · rintro ⟨hxK, w, hw, hadj⟩
      rw [hFsingle] at hw
      exact ⟨hxK, by rwa [show w = v from hw] at hadj⟩
    · rintro ⟨hxK, hadj⟩
      exact ⟨hxK, v, hvF, hadj⟩
  have hmajsplit := maj_split hAtri hBtri hmajv
  -- "Since `X` is not local it meets at least two of the paths"
  have hone : ∀ i : Fin 3, (∀ j : Fin 3, j ≠ i → ∀ x ∈ R j, ¬ G.Adj v x) → False := by
    intro i hj
    apply hFloc
    have hsub : attachments G F K ⊆ {x : V | x ∈ R i} := by
      intro x hx
      obtain ⟨hxK, hadj⟩ := (hXdef x).mp hx
      obtain ⟨q, hq⟩ := hKR x hxK
      rcases eq_or_ne q i with rfl | hne
      · exact hq
      · exact absurd hadj.symm (hj q hne x hq)
    rcases fin3_cases i with rfl | rfl | rfl
    exacts [Or.inl hsub, Or.inr (Or.inl hsub), Or.inr (Or.inr (Or.inl hsub))]
  -- the "exactly two" branch, for any labelling of the three indices
  have hcase2 : ∀ σ : Equiv.Perm (Fin 3),
      (∃ x ∈ R (σ 0), G.Adj v x) → (∃ x ∈ R (σ 1), G.Adj v x) →
      (∀ x ∈ R (σ 2), ¬ G.Adj v x) →
      _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.Concl G a b R K [v] v v := by
    intro σ hm0 hm1 hn2
    refine _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.concl_perm σ ?_
    exact case_two_paths hG (PrismSymmetry.formPrism_perm hprism σ)
      (by rw [hK]; exact (PrismSymmetry.prismVertices_perm R σ).symm)
      hXdef (fun h => hFloc ((PrismSymmetry.localForPrism_perm σ).mp h))
      (fun i => hvK (σ i))
      (fun h => hmajv ((PrismSymmetry.majorForPrism_perm σ).mp h))
      hm0 hm1 hn2
  -- the "all three" branch
  have hcase3 : (∀ i : Fin 3, ∃ x ∈ R i, G.Adj v x) →
      _root_.PaperLib.PerfectGraph.ProofLemmas.Thm101Assembly.Concl G a b R K [v] v v := by
    intro hm
    rcases hmajsplit with hA1 | hB1
    · exact case_all_three hG hprism hK hXdef hFloc hA1 hm
    · refine concl_swap_rev G a b R K [v] v v ?_
      exact case_all_three hG (PrismSymmetry.formPrism_swap hprism)
        (by rw [hK]; exact (PrismSymmetry.prismVertices_reverse (R 0) (R 1) (R 2)).symm)
        hXdef (fun h => hFloc (PrismSymmetry.localForPrism_swap.mp h)) hB1
        (fun i => by
          obtain ⟨x, hx, hadj⟩ := hm i
          exact ⟨x, List.mem_reverse.mpr hx, hadj⟩)
  by_cases h0 : ∃ x ∈ R 0, G.Adj v x
  · by_cases h1 : ∃ x ∈ R 1, G.Adj v x
    · by_cases h2 : ∃ x ∈ R 2, G.Adj v x
      · refine hcase3 (fun i => ?_)
        rcases fin3_cases i with rfl | rfl | rfl
        exacts [h0, h1, h2]
      · refine hcase2 (Equiv.refl (Fin 3)) h0 h1 ?_
        intro x hx hadj
        exact h2 ⟨x, hx, hadj⟩
    · by_cases h2 : ∃ x ∈ R 2, G.Adj v x
      · refine hcase2 (Equiv.swap (1 : Fin 3) 2)
          (by rw [show (Equiv.swap (1 : Fin 3) 2) 0 = 0 from by decide]; exact h0)
          (by rw [show (Equiv.swap (1 : Fin 3) 2) 1 = 2 from by decide]; exact h2) ?_
        rw [show (Equiv.swap (1 : Fin 3) 2) 2 = 1 from by decide]
        intro x hx hadj
        exact h1 ⟨x, hx, hadj⟩
      · exact absurd (fun j hj x hx hadj => by
          rcases fin3_cases j with rfl | rfl | rfl
          · exact hj rfl
          · exact h1 ⟨x, hx, hadj⟩
          · exact h2 ⟨x, hx, hadj⟩) (fun h => hone 0 h)
  · by_cases h1 : ∃ x ∈ R 1, G.Adj v x
    · by_cases h2 : ∃ x ∈ R 2, G.Adj v x
      · refine hcase2 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2)
          (by rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 0 = 1 from by
            decide]; exact h1)
          (by rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 1 = 2 from by
            decide]; exact h2) ?_
        rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) 2 = 0 from by decide]
        intro x hx hadj
        exact h0 ⟨x, hx, hadj⟩
      · exact absurd (fun j hj x hx hadj => by
          rcases fin3_cases j with rfl | rfl | rfl
          · exact h0 ⟨x, hx, hadj⟩
          · exact hj rfl
          · exact h2 ⟨x, hx, hadj⟩) (fun h => hone 1 h)
    · exact absurd (fun j hj x hx hadj => by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact h0 ⟨x, hx, hadj⟩
        · exact h1 ⟨x, hx, hadj⟩
        · exact hj rfl) (fun h => hone 2 h)

end PaperLib.PerfectGraph.ProofLemmas.Thm101ClaimOne
