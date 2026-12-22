module

public import PaperLib.Combinatorics.Words.SquareFreeAvoidance
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Nonrepetitive (Square-Free) Graph Colorings, Walk Rigidity, and Forests

This module develops nonrepetitive (Thue / square-free) vertex colorings of simple graphs
(`SimpleGraph.IsSquareFreeColoring`, `SimpleGraph.HasSquareFreeColoring`), Kündgen and
Pelsmajer's palindrome-free quaternary sequence and walk-rigidity lemma, nonrepetitive `3`- and
`4`-colorings of acyclic graphs, and concrete sharpness witnesses, entirely under standard Lean
axioms:

1. **Square-free colorings and De Bruijn–Erdős compactness (`subsec:nonrep_defs`)**:
   - A vertex coloring `c : V → α` is **square-free** (`SimpleGraph.IsSquareFreeColoring G c`) if
     every simple path `p : G.Walk u v` (`p.IsPath`) maps to a square-free word
     `(p.support.map c).IsSquareFree`.
   - Every square-free coloring yields a proper coloring (`IsSquareFreeColoring.toColoring`),
     is hereditary under subgraphs, copies, induced subgraphs, graph isomorphisms, and injective
     color re-encodings, and satisfies De Bruijn–Erdős compactness
     (`SimpleGraph.hasSquareFreeColoring_of_forall_finite_induce`) via Rado selection.
2. **Palindrome-free quaternary sequence and walk-rigidity (`subsec:nonrep_kp_word`)**:
   - Inserting a fourth symbol `3` at every index `n ≡ 2 (mod 3)` into Thue's ternary square-free
     sequence `List.ternarySquareFreeInf` defines
     `InfiniteWord.kpQuaternary : ℕ → Fin 4`, which is square-free
     (`InfiniteWord.isSquareFreeOneSided_kpQuaternary`) and avoids distance-`2` repetitions
     (`w n ≠ w (n + 2)`).
   - **Walk-rigidity (`InfiniteWord.walk_eq_of_isSquareFreeOneSided_of_ne_add_two`)**: any
     even-length discrete walk `d : ℕ → ℕ` with adjacent step differences in `{-1, 0, 1}` whose
     two halves produce the same word under a distance-`2`-avoiding square-free sequence `w`
     satisfies `d i = d (m + i)` for all `i < m`.
3. **Paths, trees, forests, and sharpness witnesses (`subsec:nonrep_trees`)**:
   - Every acyclic graph with maximum degree at most `2` has a square-free `3`-coloring
     (`SimpleGraph.IsAcyclic.hasSquareFreeColoring_three_of_degree_le_two`).
   - Every forest (`G.IsAcyclic`) on an arbitrary vertex type admits a square-free `4`-coloring
     (`SimpleGraph.IsAcyclic.hasSquareFreeColoring_four`).
   - Sharpness witnesses: `pathGraph 4` has no square-free `2`-coloring yet admits a square-free
     `3`-coloring; `completeGraph (Fin 4)` has no square-free `3`-coloring and admits a
     square-free `4`-coloring.

## Main declarations

* `SimpleGraph.IsSquareFreeColoring`, `SimpleGraph.isSquareFreeColoring_def`,
  `SimpleGraph.isSquareFreeColoring_iff`, `SimpleGraph.HasSquareFreeColoring`,
  `SimpleGraph.hasSquareFreeColoring_def`, `SimpleGraph.hasSquareFreeColoring_iff`.
* `SimpleGraph.IsSquareFreeColoring.toColoring`, `SimpleGraph.HasSquareFreeColoring.colorable`,
  `SimpleGraph.IsSquareFreeColoring.mono`, `SimpleGraph.HasSquareFreeColoring.mono`,
  `SimpleGraph.Copy.hasSquareFreeColoring`, `SimpleGraph.IsContained.hasSquareFreeColoring`,
  `SimpleGraph.IsSquareFreeColoring.induce`, `SimpleGraph.HasSquareFreeColoring.induce`,
  `SimpleGraph.Iso.hasSquareFreeColoring_iff`,
  `SimpleGraph.IsSquareFreeColoring.comp_of_injective`,
  `SimpleGraph.HasSquareFreeColoring.mono_colors`,
  `SimpleGraph.HasSquareFreeColoring.of_forall_connectedComponent`,
  `SimpleGraph.hasSquareFreeColoring_of_forall_finite_induce`.
* `InfiniteWord.kpQuaternary`, `InfiniteWord.kpQuaternary_def`, `InfiniteWord.kpQuaternary_apply`,
  `InfiniteWord.kpQuaternary_ne_add_one`, `InfiniteWord.kpQuaternary_ne_add_two`,
  `InfiniteWord.isSquareFreeOneSided_kpQuaternary`,
  `InfiniteWord.walk_eq_of_isSquareFreeOneSided_of_ne_add_two`.
* `SimpleGraph.IsAcyclic.hasSquareFreeColoring_three_of_degree_le_two`,
  `SimpleGraph.IsAcyclic.hasSquareFreeColoring_four`.
* `SimpleGraph.not_hasSquareFreeColoring_two_pathGraph_four`,
  `SimpleGraph.hasSquareFreeColoring_three_pathGraph`,
  `SimpleGraph.not_hasSquareFreeColoring_three_completeGraph_fin4`,
  `SimpleGraph.hasSquareFreeColoring_four_completeGraph_fin4`.

## Formalization notes

None.

## References

* Michał Dębski, Jarosław Grytczuk, Bartłomiej Pawlik, *Extensions and reductions of squarefree
  words*, arXiv:2209.08507 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section NonrepetitiveDefs

variable {V W α β : Type*}

/-- A vertex coloring `c : V → α` of `G : SimpleGraph V` is **square-free** (nonrepetitive) if
for every simple path `p : G.Walk u v`, the color word `p.support.map c` is square-free. -/
def IsSquareFreeColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → (p.support.map c).IsSquareFree

/-- Definitional expansion of `SimpleGraph.IsSquareFreeColoring`. -/
theorem isSquareFreeColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsSquareFreeColoring c =
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → (p.support.map c).IsSquareFree := by
  rfl

/-- Logical characterization of `SimpleGraph.IsSquareFreeColoring`. -/
@[simp, grind =]
theorem isSquareFreeColoring_iff {G : SimpleGraph V} {c : V → α} :
    G.IsSquareFreeColoring c ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → (p.support.map c).IsSquareFree := by
  rfl

/-- A simple graph `G : SimpleGraph V` **admits a square-free `k`-coloring** (`k`-nonrepetitive)
if there exists `c : V → Fin k` satisfying `G.IsSquareFreeColoring c`. -/
def HasSquareFreeColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsSquareFreeColoring c

/-- Definitional expansion of `SimpleGraph.HasSquareFreeColoring`. -/
theorem hasSquareFreeColoring_def (G : SimpleGraph V) (k : ℕ) :
    G.HasSquareFreeColoring k = ∃ c : V → Fin k, G.IsSquareFreeColoring c := by
  rfl

/-- Logical characterization of `SimpleGraph.HasSquareFreeColoring`. -/
@[simp, grind =]
theorem hasSquareFreeColoring_iff {G : SimpleGraph V} {k : ℕ} :
    G.HasSquareFreeColoring k ↔ ∃ c : V → Fin k, G.IsSquareFreeColoring c := by
  rfl

/-- Every square-free coloring `c : V → α` is a proper vertex coloring of `G`. -/
def IsSquareFreeColoring.toColoring {G : SimpleGraph V} {c : V → α}
    (hc : G.IsSquareFreeColoring c) : G.Coloring α :=
  Coloring.mk c fun {u v} hadj ↦ by
    have hp : (Walk.cons hadj Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
    have hsf := hc (Walk.cons hadj Walk.nil) hp
    simp only [Walk.support_cons, Walk.support_nil, List.map_cons, List.map_nil] at hsf
    exact List.isSquareFree_pair_iff.mp hsf

/-- Every graph with a square-free `k`-coloring is properly `k`-colorable. -/
theorem HasSquareFreeColoring.colorable {G : SimpleGraph V} {k : ℕ}
    (hc : G.HasSquareFreeColoring k) : G.Colorable k :=
  let ⟨_, h⟩ := hc
  ⟨h.toColoring⟩

/-- Square-free colorings restrict to spanning subgraphs `H ≤ G`. -/
theorem IsSquareFreeColoring.mono {H G : SimpleGraph V} (hle : H ≤ G) {c : V → α}
    (hc : G.IsSquareFreeColoring c) : H.IsSquareFreeColoring c := by
  intro u v p hp
  have hp' : (p.mapLe hle).IsPath := (Walk.isPath_mapLe hle).mpr hp
  simpa using hc (p.mapLe hle) hp'

/-- Admitting a square-free `k`-coloring is hereditary under spanning subgraphs `H ≤ G`. -/
theorem HasSquareFreeColoring.mono {H G : SimpleGraph V} (hle : H ≤ G) {k : ℕ}
    (hc : G.HasSquareFreeColoring k) : H.HasSquareFreeColoring k :=
  let ⟨c, h⟩ := hc
  ⟨c, h.mono hle⟩

/-- Pulling back a square-free coloring along an injective graph homomorphism `f : H →g G`
yields a square-free coloring of `H`. -/
theorem IsSquareFreeColoring.comp_of_hom {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G)
    (hf : Function.Injective f) {c : V → α} (hc : G.IsSquareFreeColoring c) :
    H.IsSquareFreeColoring (c ∘ f) := by
  intro u v p hp
  have hp' : (p.map f).IsPath := (Walk.isPath_map_iff_of_injective hf).mpr hp
  have hsf := hc (p.map f) hp'
  rwa [Walk.support_map, List.map_map] at hsf

/-- Subgraph copies inherit `HasSquareFreeColoring`. -/
theorem Copy.hasSquareFreeColoring {H : SimpleGraph W} {G : SimpleGraph V} (f : Copy H G)
    {k : ℕ} (hc : G.HasSquareFreeColoring k) : H.HasSquareFreeColoring k :=
  let ⟨c, h⟩ := hc
  ⟨c ∘ f, h.comp_of_hom f.toHom f.injective⟩

/-- Subgraph containment `H ⊑ G` transfers `HasSquareFreeColoring` from `G` to `H`. -/
theorem IsContained.hasSquareFreeColoring {H : SimpleGraph W} {G : SimpleGraph V} (h : H ⊑ G)
    {k : ℕ} (hc : G.HasSquareFreeColoring k) : H.HasSquareFreeColoring k :=
  let ⟨f⟩ := h
  f.hasSquareFreeColoring hc

/-- Restricting a square-free coloring to an induced subgraph `G.induce s` stays square-free. -/
theorem IsSquareFreeColoring.induce {G : SimpleGraph V} {c : V → α}
    (hc : G.IsSquareFreeColoring c) (s : Set V) :
    (G.induce s).IsSquareFreeColoring (c ∘ Subtype.val) :=
  hc.comp_of_hom (Embedding.induce s).toHom Subtype.coe_injective

/-- Induced subgraphs inherit `HasSquareFreeColoring`. -/
theorem HasSquareFreeColoring.induce {G : SimpleGraph V} {k : ℕ}
    (hc : G.HasSquareFreeColoring k) (s : Set V) :
    (G.induce s).HasSquareFreeColoring k :=
  (Copy.induce G s).hasSquareFreeColoring hc

/-- Graph isomorphisms preserve and reflect `HasSquareFreeColoring`. -/
theorem Iso.hasSquareFreeColoring_iff {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    {k : ℕ} : H.HasSquareFreeColoring k ↔ G.HasSquareFreeColoring k :=
  ⟨e.symm.toCopy.hasSquareFreeColoring, e.toCopy.hasSquareFreeColoring⟩

/-- Post-composing a square-free coloring with an injective color map preserves square-freeness.
-/
theorem IsSquareFreeColoring.comp_of_injective {G : SimpleGraph V} {c : V → α}
    (hc : G.IsSquareFreeColoring c) {f : α → β} (hf : Function.Injective f) :
    G.IsSquareFreeColoring (f ∘ c) := by
  intro u v p hp
  simpa [List.map_map] using (hc p hp).map_of_injective hf

/-- Increasing the color palette preserves `HasSquareFreeColoring`. -/
theorem HasSquareFreeColoring.mono_colors {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (hc : G.HasSquareFreeColoring k₁) : G.HasSquareFreeColoring k₂ :=
  let ⟨c, h⟩ := hc
  ⟨Fin.castLE hle ∘ c, h.comp_of_injective (Fin.castLE_injective hle)⟩

/-- Coloring each connected component of `G` independently with a square-free coloring yields a
square-free coloring of `G`. -/
theorem HasSquareFreeColoring.of_forall_connectedComponent {G : SimpleGraph V} {k : ℕ}
    (h : ∀ C : G.ConnectedComponent, C.toSimpleGraph.HasSquareFreeColoring k) :
    G.HasSquareFreeColoring k := by
  classical
  let cC : ∀ C : G.ConnectedComponent, C → Fin k := fun C ↦ (h C).choose
  refine ⟨fun v ↦ cC (G.connectedComponentMk v) ⟨v, rfl⟩, fun u v p hp ↦ ?_⟩
  let C : G.ConnectedComponent := G.connectedComponentMk u
  have hmem : ∀ x ∈ p.support, x ∈ C.supp := fun x hx ↦
    ConnectedComponent.sound (Walk.reachable_of_mem_support p.start_mem_support hx).symm
  let pC : C.toSimpleGraph.Walk ⟨u, hmem u p.start_mem_support⟩
      ⟨v, hmem v p.end_mem_support⟩ :=
    p.induce C.supp hmem
  have hpC : pC.IsPath := by
    rw [← Walk.isPath_map_iff_of_injective (f := C.toSimpleGraph_hom) Subtype.coe_injective]
    have hmap : pC.map C.toSimpleGraph_hom = p := Walk.map_induce p hmem
    rwa [hmap]
  have hsf := (h C).choose_spec pC hpC
  have hword : p.support.map (fun w ↦ cC (G.connectedComponentMk w) ⟨w, rfl⟩) =
      pC.support.map (cC C) := by
    have hsupp : pC.support.map Subtype.val = p.support := by
      have hm := congrArg Walk.support (Walk.map_induce p hmem)
      rwa [Walk.support_map] at hm
    conv_lhs => rw [← hsupp, List.map_map]
    refine List.map_congr_left fun x _ ↦ ?_
    have hCeq : G.connectedComponentMk x.val = C := x.property
    have hpi : ∀ {C₁ C₂ : G.ConnectedComponent} (h₁ : G.connectedComponentMk x.val = C₁)
        (h₂ : G.connectedComponentMk x.val = C₂), cC C₁ ⟨x.val, h₁⟩ = cC C₂ ⟨x.val, h₂⟩ := by
      intro C₁ C₂ h₁ h₂
      subst h₁ h₂
      rfl
    exact hpi rfl hCeq
  rwa [hword]

/-- **De Bruijn–Erdős / Rado compactness for nonrepetitive coloring**: a simple graph `G` on an
arbitrary vertex type `V` admits a square-free `k`-coloring whenever every finite induced subgraph
`G.induce (S : Set V)` admits one. -/
theorem hasSquareFreeColoring_of_forall_finite_induce {G : SimpleGraph V} {k : ℕ}
    (h : ∀ S : Finset V, (G.induce (S : Set V)).HasSquareFreeColoring k) :
    G.HasSquareFreeColoring k := by
  classical
  cases k with
  | zero =>
    by_cases hv : Nonempty V
    · obtain ⟨v⟩ := hv
      obtain ⟨c, _⟩ := h {v}
      exact Fin.elim0 (c ⟨v, Finset.mem_singleton_self v⟩)
    · exact ⟨fun v ↦ (hv ⟨v⟩).elim, fun u _ p _ ↦ (hv ⟨u⟩).elim⟩
  | succ k =>
    let g : (S : Finset V) → (x : S) → Fin (k + 1) := fun S x ↦ (h S).choose ⟨x.val, x.property⟩
    obtain ⟨χ, hχ⟩ := Finset.rado_selection_subtype (β := fun _ : V ↦ Fin (k + 1)) g
    refine ⟨χ, fun u v p hp ↦ ?_⟩
    let S : Finset V := p.support.toFinset
    obtain ⟨T, hST, hagree⟩ := hχ S
    have hmemT : ∀ x ∈ p.support, x ∈ (T : Set V) := fun x hx ↦
      hST (List.mem_toFinset.mpr hx)
    let pT : (G.induce (T : Set V)).Walk ⟨u, hmemT u p.start_mem_support⟩
        ⟨v, hmemT v p.end_mem_support⟩ :=
      p.induce (T : Set V) hmemT
    have hpT : pT.IsPath := by
      let ι : G.induce (T : Set V) →g G := (Embedding.induce (G := G) (T : Set V)).toHom
      rw [← Walk.isPath_map_iff_of_injective (f := ι) Subtype.coe_injective]
      have hmap : pT.map ι = p := Walk.map_induce p hmemT
      rwa [hmap]
    have hsfT := (h T).choose_spec pT hpT
    have hword : p.support.map χ = pT.support.map ((h T).choose) := by
      have hsupp : pT.support.map Subtype.val = p.support := by
        have hm := congrArg Walk.support (Walk.map_induce p hmemT)
        rwa [Walk.support_map] at hm
      conv_lhs => rw [← hsupp, List.map_map]
      refine List.map_congr_left fun x hx ↦ ?_
      have hxS : x.val ∈ S := by
        rw [List.mem_toFinset, ← hsupp, List.mem_map]
        exact ⟨x, hx, rfl⟩
      exact hagree ⟨x.val, hxS⟩
    rwa [hword]

end NonrepetitiveDefs

end SimpleGraph

namespace InfiniteWord

section QuaternarySequence

/-- **Kündgen–Pelsmajer quaternary sequence** `kpQuaternary : ℕ → Fin 4`, obtained from Thue's
ternary square-free sequence `List.ternarySquareFreeInf : ℕ → Fin 3` by inserting `3` at every
position `n ≡ 2 (mod 3)`. This sequence is square-free and avoids length-`3` palindromes
(`kpQuaternary n ≠ kpQuaternary (n + 2)`). -/
def kpQuaternary (n : ℕ) : Fin 4 :=
  if n % 3 = 2 then 3 else (List.ternarySquareFreeInf (2 * (n / 3) + n % 3)).castSucc

/-- Definitional equation for `InfiniteWord.kpQuaternary`. -/
theorem kpQuaternary_def (n : ℕ) :
    kpQuaternary n =
      if n % 3 = 2 then 3 else (List.ternarySquareFreeInf (2 * (n / 3) + n % 3)).castSucc := by
  rfl

/-- Evaluation formula for `InfiniteWord.kpQuaternary`. -/
@[simp, grind =]
theorem kpQuaternary_apply (n : ℕ) :
    kpQuaternary n =
      if n % 3 = 2 then 3 else (List.ternarySquareFreeInf (2 * (n / 3) + n % 3)).castSucc := by
  rfl

private lemma kpQuaternary_eq_three_iff {n : ℕ} : kpQuaternary n = 3 ↔ n % 3 = 2 := by
  rw [kpQuaternary_def]
  split_ifs with h
  · simp [h]
  · refine ⟨fun heq ↦ ?_, fun h2 ↦ (h h2).elim⟩
    have hval := congrArg Fin.val heq
    have hlt := (List.ternarySquareFreeInf (2 * (n / 3) + n % 3)).isLt
    rw [Fin.val_castSucc] at hval
    change (List.ternarySquareFreeInf (2 * (n / 3) + n % 3)).val = 3 at hval
    omega

/-- Consecutive entries of `InfiniteWord.kpQuaternary` are distinct. -/
theorem kpQuaternary_ne_add_one (n : ℕ) : kpQuaternary n ≠ kpQuaternary (n + 1) := by
  intro heq
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hm1 : (n + 1) % 3 = 1 := by omega
    have hq1 : (n + 1) / 3 = n / 3 := by omega
    rw [kpQuaternary_def, kpQuaternary_def, h0, hm1, hq1] at heq
    simp only [OfNat.zero_ne_ofNat, ↓reduceIte, Nat.add_zero, OfNat.one_ne_ofNat] at heq
    have ht := Fin.castSucc_injective 3 heq
    exact List.isSquareFree_ternarySquareFreeInf.ne_succ (2 * (n / 3)) ht
  · have h3 : kpQuaternary (n + 1) = 3 := kpQuaternary_eq_three_iff.mpr (by omega)
    rw [h3] at heq
    have h2' := kpQuaternary_eq_three_iff.mp heq
    omega
  · have h3 : kpQuaternary n = 3 := kpQuaternary_eq_three_iff.mpr h2
    rw [h3] at heq
    have h2' := kpQuaternary_eq_three_iff.mp heq.symm
    omega

/-- Entries at distance `2` in `InfiniteWord.kpQuaternary` are distinct (`w n ≠ w (n + 2)`). -/
theorem kpQuaternary_ne_add_two (n : ℕ) : kpQuaternary n ≠ kpQuaternary (n + 2) := by
  intro heq
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3 : kpQuaternary (n + 2) = 3 := kpQuaternary_eq_three_iff.mpr (by omega)
    rw [h3] at heq
    have h2' := kpQuaternary_eq_three_iff.mp heq
    omega
  · have hm2 : (n + 2) % 3 = 0 := by omega
    have hq2 : (n + 2) / 3 = n / 3 + 1 := by omega
    rw [kpQuaternary_def, kpQuaternary_def, h1, hm2, hq2] at heq
    simp only [OfNat.one_ne_ofNat, ↓reduceIte, OfNat.zero_ne_ofNat, Nat.add_zero] at heq
    have ht := Fin.castSucc_injective 3 heq
    rw [show 2 * (n / 3 + 1) = 2 * (n / 3) + 1 + 1 by omega] at ht
    exact List.isSquareFree_ternarySquareFreeInf.ne_succ (2 * (n / 3) + 1) ht
  · have h3 : kpQuaternary n = 3 := kpQuaternary_eq_three_iff.mpr h2
    rw [h3] at heq
    have h2' := kpQuaternary_eq_three_iff.mp heq.symm
    omega

/-- `InfiniteWord.kpQuaternary` is a square-free one-sided infinite word over `Fin 4`. -/
theorem isSquareFreeOneSided_kpQuaternary : IsSquareFree kpQuaternary := by
  rw [isSquareFree_iff_forall_ne]
  intro a m hm
  by_contra! hmatch
  rcases Nat.lt_trichotomy m 2 with hm1 | rfl | hm3
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    simpa using kpQuaternary_ne_add_one a (hmatch 0 zero_lt_one)
  · simpa using kpQuaternary_ne_add_two a (hmatch 0 (by decide))
  · have hmod_m : m % 3 = 0 := by
      let j : ℕ := (5 - a % 3) % 3
      have hj : j < m := by omega
      have ha_j : (a + j) % 3 = 2 := by omega
      have h3_left : kpQuaternary (a + j) = 3 := kpQuaternary_eq_three_iff.mpr ha_j
      have h3_right : kpQuaternary (a + m + j) = 3 := hmatch j hj ▸ h3_left
      have ha_mj : (a + m + j) % 3 = 2 := kpQuaternary_eq_three_iff.mp h3_right
      omega
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 3 * r := ⟨m / 3, by omega⟩
    have hr : 1 ≤ r := by omega
    let c : ℕ := if a % 3 = 2 then 2 else a % 3
    have hm_ne : ∀ i < 2 * r,
        List.ternarySquareFreeInf (2 * (a / 3) + c + i) =
          List.ternarySquareFreeInf (2 * (a / 3) + c + 2 * r + i) := by
      have hidx : ∀ q : ℕ, ∃ j : ℕ, (a + j) % 3 ≠ 2 ∧
          2 * ((a + j) / 3) + (a + j) % 3 = 2 * (a / 3) + c + q ∧
          2 * ((a + 3 * r + j) / 3) + (a + 3 * r + j) % 3 = 2 * (a / 3) + c + 2 * r + q ∧
          (q < 2 * r → j < 3 * r) := by
        intro q
        have ha_cases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
        rcases ha_cases with ha0 | ha1 | ha2
        · have hc : c = 0 := by simp [c, ha0]
          refine ⟨3 * (q / 2) + q % 2, ?_, ?_, ?_, fun hq ↦ ?_⟩ <;> omega
        · have hc : c = 1 := by simp [c, ha1]
          refine ⟨3 * ((q + 1) / 2) + (q + 1) % 2 - 1, ?_, ?_, ?_, fun hq ↦ ?_⟩ <;> omega
        · have hc : c = 2 := by simp [c, ha2]
          refine ⟨1 + 3 * (q / 2) + q % 2, ?_, ?_, ?_, fun hq ↦ ?_⟩ <;> omega
      intro i hi
      obtain ⟨j, hmodj, h1, h2, hj_lt⟩ := hidx i
      have heq := hmatch j (hj_lt hi)
      have hmodj' : (a + 3 * r + j) % 3 ≠ 2 := by omega
      simp only [kpQuaternary_def, hmodj, hmodj', ↓reduceIte] at heq
      have ht := Fin.castSucc_injective 3 heq
      rwa [h1, h2] at ht
    obtain ⟨i, hi, hne⟩ :=
      isSquareFree_iff_forall_ne.mp List.isSquareFree_ternarySquareFreeInf
        (2 * (a / 3) + c) (2 * r) (by omega)
    exact hne (hm_ne i hi)

end QuaternarySequence

section WalkRigidity

variable {β : Type*}

/-- Step-distance `≤ 1` condition in `ℕ`: `|a - b| ≤ 1`. -/
private def NatStepAdj (a b : ℕ) : Prop :=
  a = b ∨ a = b + 1 ∨ b = a + 1

private lemma eq_of_natStepAdj_of_ne_add_one {w : ℕ → β}
    (h1 : ∀ n : ℕ, w n ≠ w (n + 1)) {a b : ℕ} (hstep : NatStepAdj a b) (hw : w a = w b) :
    a = b := by
  rcases hstep with rfl | rfl | rfl
  · rfl
  · exact absurd hw (h1 b).symm
  · exact absurd hw (h1 a)

private lemma eq_of_natStepAdj_two_of_ne_add_two {w : ℕ → β}
    (h2 : ∀ n : ℕ, w n ≠ w (n + 2)) {a c b : ℕ}
    (hac : a = c + 1 ∨ c = a + 1) (hcb : c = b + 1 ∨ b = c + 1) (hw : w a = w b) :
    a = b := by
  rcases hac with h | h <;> rcases hcb with h' | h'
  · exact absurd hw (by rw [h, h']; exact (h2 b).symm)
  · omega
  · omega
  · exact absurd hw (by rw [h', h]; exact h2 a)

private lemma walk_eq_of_strict_halves {w : ℕ → β} (hsf : IsSquareFree w)
    (h2 : ∀ n : ℕ, w n ≠ w (n + 2)) {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℕ}
    (hstep : ∀ j, j + 1 < 2 * m → NatStepAdj (d j) (d (j + 1)))
    (hw : ∀ i, i < m → w (d i) = w (d (m + i)))
    (hne1 : ∀ j, j + 1 < m → d j ≠ d (j + 1))
    (hne2 : ∀ j, j + 1 < m → d (m + j) ≠ d (m + j + 1))
    (hnb1 : ∀ j, 1 ≤ j → j + 1 < m → d (j - 1) ≠ d (j + 1))
    (hnb2 : ∀ j, 1 ≤ j → j + 1 < m → d (m + j - 1) ≠ d (m + j + 1)) :
    ∀ i, i < m → d i = d (m + i) := by
  have h1 : ∀ n : ℕ, w n ≠ w (n + 1) := hsf.ne_succ
  rcases eq_or_lt_of_le hm with rfl | hm2
  · intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    exact eq_of_natStepAdj_of_ne_add_one h1 (hstep 0 (by decide)) (hw 0 zero_lt_one)
  · have hmono : ∀ (off : ℕ),
        (∀ j, j + 1 < m → d (off + j) ≠ d (off + j + 1)) →
        (∀ j, 1 ≤ j → j + 1 < m → d (off + j - 1) ≠ d (off + j + 1)) →
        (∀ j, j + 1 < m → NatStepAdj (d (off + j)) (d (off + j + 1))) →
        (∀ i, i < m → d (off + i) = d off + i) ∨
          (m - 1 ≤ d off ∧ ∀ i, i < m → d (off + i) = d off - i) := by
      intro off hne hnb hs
      have hs0 := hs 0 (by omega)
      have hne0 := hne 0 (by omega)
      rcases hs0 with h0 | h0 | h0
      · exact (hne0 h0).elim
      · right
        have hstep_dec : ∀ k, k < m → k ≤ d off ∧ d (off + k) = d off - k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            rcases k with _ | k
            · simp
            · rcases k with _ | k
              · rw [Nat.add_zero] at h0 ⊢
                exact ⟨by omega, by omega⟩
              · obtain ⟨hle, hk_eq⟩ := ih (k + 1) (by omega) (by omega)
                obtain ⟨_, hprev⟩ := ih k (by omega) (by omega)
                have hsk := hs (k + 1) (by omega)
                have hnek := hne (k + 1) (by omega)
                have hnbk := hnb (k + 1) (by omega) (by omega)
                rw [show off + (k + 1) + 1 = off + (k + 2) by omega] at hsk hnek hnbk
                rw [show off + (k + 1) - 1 = off + k by omega] at hnbk
                rcases hsk with h | h | h
                · exact (hnek h).elim
                · rw [show off + (k + 1 + 1) = off + (k + 2) by omega]
                  exact ⟨by omega, by omega⟩
                · exact (hnbk (by omega)).elim
        refine ⟨(hstep_dec (m - 1) (by omega)).1, fun i hi ↦ (hstep_dec i hi).2⟩
      · left
        have hstep_inc : ∀ k, k < m → d (off + k) = d off + k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            rcases k with _ | k
            · simp
            · rcases k with _ | k
              · rw [Nat.add_zero] at h0 ⊢
                omega
              · have hcur := ih (k + 1) (by omega) (by omega)
                have hprev := ih k (by omega) (by omega)
                have hsi := hs (k + 1) (by omega)
                have hnei := hne (k + 1) (by omega)
                have hnbi := hnb (k + 1) (by omega) (by omega)
                rw [show off + (k + 1) + 1 = off + (k + 2) by omega] at hsi hnei hnbi
                rw [show off + (k + 1) - 1 = off + k by omega] at hnbi
                rcases hsi with h | h | h
                · exact (hnei h).elim
                · exact (hnbi (by omega)).elim
                · rw [show off + (k + 1 + 1) = off + (k + 2) by omega]
                  omega
        exact hstep_inc
    have hdiff_contra : ∀ (f g : ℕ → ℕ), (∀ i, i < m → w (f i) = w (g i)) →
        ∀ D : ℕ, D ≤ m → (∀ i, i < m → g i + 2 * i = f i + D) →
        ¬ (D = 0 ∧ m = 2) → False := by
      intro f g hfg D hDm hrel hnot02
      by_cases hD0 : D = 0
      · subst hD0
        have hm3 : 3 ≤ m := by omega
        have hr1 := hrel 1 (by omega)
        have hfg1 := hfg 1 (by omega)
        have hf1 : f 1 = g 1 + 2 := by omega
        exact h2 (g 1) (hf1 ▸ hfg1.symm)
      · rcases Nat.even_or_odd D with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hk1 : 1 ≤ k := by omega
          have hk_lt : k - 1 < m := by omega
          have hr := hrel (k - 1) hk_lt
          have hfgk := hfg (k - 1) hk_lt
          have hfeq : g (k - 1) = f (k - 1) + 2 := by omega
          exact h2 (f (k - 1)) (hfeq ▸ hfgk)
        · have hk_lt : k < m := by omega
          have hr := hrel k hk_lt
          have hfgk := hfg k hk_lt
          have hfeq : g k = f k + 1 := by omega
          exact h1 (f k) (hfeq ▸ hfgk)
    have hstep0 : ∀ j, j + 1 < m → NatStepAdj (d (0 + j)) (d (0 + j + 1)) := fun j hj ↦ by
      simpa using hstep j (by omega)
    have hstepm : ∀ j, j + 1 < m → NatStepAdj (d (m + j)) (d (m + j + 1)) := fun j hj ↦ by
      simpa [Nat.add_assoc] using hstep (m + j) (by omega)
    have hne1' : ∀ j, j + 1 < m → d (0 + j) ≠ d (0 + j + 1) := fun j hj ↦ by
      simpa using hne1 j hj
    have hnb1' : ∀ j, 1 ≤ j → j + 1 < m → d (0 + j - 1) ≠ d (0 + j + 1) := fun j hj1 hj2 ↦ by
      simpa using hnb1 j hj1 hj2
    have hne2' : ∀ j, j + 1 < m → d (m + j) ≠ d (m + j + 1) := hne2
    have hnb2' : ∀ j, 1 ≤ j → j + 1 < m → d (m + j - 1) ≠ d (m + j + 1) := hnb2
    have hseam := hstep (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega] at hseam
    rcases hmono 0 hne1' hnb1' hstep0 with hf1 | ⟨ha1, hf1⟩ <;>
        rcases hmono m hne2' hnb2' hstepm with hf2 | ⟨ha2, hf2⟩
    · have hdm1 : d (m - 1) = d 0 + (m - 1) := by simpa using hf1 (m - 1) (by omega)
      have hrange : d m = d 0 + m ∨ d m = d 0 + (m - 1) ∨ d m + 2 = d 0 + m := by
        rcases hseam with h | h | h <;> omega
      rcases hrange with hb | hb | hb
      · exfalso
        obtain ⟨j, hj, hneq⟩ := isSquareFree_iff_forall_ne.mp hsf (d 0) m hm
        have hf1j : d j = d 0 + j := by simpa using hf1 j hj
        have hf2j : d (m + j) = d 0 + m + j := by rw [hf2 j hj, hb]
        exact hneq (hf1j ▸ hf2j ▸ hw j hj)
      · exfalso
        obtain ⟨j, hj, hneq⟩ := isSquareFree_iff_forall_ne.mp hsf (d 0) (m - 1) (by omega)
        have hf1j : d j = d 0 + j := by simpa using hf1 j (by omega)
        have hf2j : d (m + j) = d 0 + (m - 1) + j := by rw [hf2 j (by omega), hb]
        exact hneq (hf1j ▸ hf2j ▸ hw j (by omega))
      · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
        · intro i hi
          rw [show d i = d 0 + i from by simpa using hf1 i hi, hf2 i hi]
          omega
        · exfalso
          obtain ⟨j, hj, hneq⟩ :=
            isSquareFree_iff_forall_ne.mp hsf (d 0) (m - 2) (by omega)
          have hf1j : d j = d 0 + j := by simpa using hf1 j (by omega)
          have hf2j : d (m + j) = d 0 + (m - 2) + j := by rw [hf2 j (by omega)]; omega
          exact hneq (hf1j ▸ hf2j ▸ hw j (by omega))
    · exfalso
      have hdm1 : d (m - 1) = d 0 + (m - 1) := by simpa using hf1 (m - 1) (by omega)
      have hD_le : d m - d 0 ≤ m := by
        rcases hseam with h | h | h <;> omega
      have ha0 : d 0 ≤ d m := by
        rcases hseam with h | h | h <;> omega
      refine hdiff_contra (fun i ↦ d i) (fun i ↦ d (m + i)) hw (d m - d 0) hD_le
          (fun i hi ↦ ?_) ?_
      · have h1i : d i = d 0 + i := by simpa using hf1 i hi
        have h2i := hf2 i hi
        omega
      · rintro ⟨hD0, rfl⟩
        have hdm_eq : d 2 = d 0 := by omega
        have h11 := hw 1 (by decide)
        have hf1_1 : d 1 = d 0 + 1 := by simpa using hf1 1 (by decide)
        have hf2_1 : d (2 + 1) = d 2 - 1 := hf2 1 (by decide)
        rw [hf1_1, hf2_1, hdm_eq] at h11
        exact h2 (d 0 - 1) (by rw [show d 0 - 1 + 2 = d 0 + 1 by omega]; exact h11.symm)
    · exfalso
      have hdm1 : d (m - 1) = d 0 - (m - 1) := by simpa using hf1 (m - 1) (by omega)
      have hD_le : d 0 - d m ≤ m := by
        rcases hseam with h | h | h <;> omega
      have ha0 : d m ≤ d 0 := by
        rcases hseam with h | h | h <;> omega
      refine hdiff_contra (fun i ↦ d (m + i)) (fun i ↦ d i) (fun i hi ↦ (hw i hi).symm)
          (d 0 - d m) hD_le (fun i hi ↦ ?_) ?_
      · have h1i : d i = d 0 - i := by simpa using hf1 i hi
        have h2i := hf2 i hi
        omega
      · rintro ⟨hD0, rfl⟩
        have hdm_eq : d 2 = d 0 := by omega
        have h11 := hw 1 (by decide)
        have hf1_1 : d 1 = d 0 - 1 := by simpa using hf1 1 (by decide)
        have hf2_1 : d (2 + 1) = d 2 + 1 := hf2 1 (by decide)
        rw [hf1_1, hf2_1, hdm_eq] at h11
        exact h2 (d 0 - 1) (by rw [show d 0 - 1 + 2 = d 0 + 1 by omega]; exact h11)
    · have hdm1 : d (m - 1) = d 0 - (m - 1) := by simpa using hf1 (m - 1) (by omega)
      have hrange : d 0 = d m + m ∨ d 0 = d m + (m - 1) ∨ d 0 = d m + (m - 2) := by
        rcases hseam with h | h | h <;> omega
      rcases hrange with hb | hb | hb
      · exfalso
        obtain ⟨j, hj, hneq⟩ := isSquareFree_iff_forall_ne.mp hsf (d m - (m - 1)) m hm
        have hf1j : d (m - 1 - j) = d m - (m - 1) + m + j := by
          have := hf1 (m - 1 - j) (by omega)
          simp only [Nat.zero_add] at this
          omega
        have hf2j : d (m + (m - 1 - j)) = d m - (m - 1) + j := by
          have := hf2 (m - 1 - j) (by omega)
          omega
        exact hneq (hf2j ▸ hf1j ▸ (hw (m - 1 - j) (by omega)).symm)
      · exfalso
        obtain ⟨j, hj, hneq⟩ :=
          isSquareFree_iff_forall_ne.mp hsf (d m - (m - 1)) (m - 1) (by omega)
        have hf1j : d (m - 1 - j) = d m - (m - 1) + (m - 1) + j := by
          have := hf1 (m - 1 - j) (by omega)
          simp only [Nat.zero_add] at this
          omega
        have hf2j : d (m + (m - 1 - j)) = d m - (m - 1) + j := by
          have := hf2 (m - 1 - j) (by omega)
          omega
        exact hneq (hf2j ▸ hf1j ▸ (hw (m - 1 - j) (by omega)).symm)
      · rcases eq_or_lt_of_le (by omega : 2 ≤ m) with rfl | hm3
        · intro i hi
          rw [show d i = d 0 - i from by simpa using hf1 i hi, hf2 i hi]
          omega
        · exfalso
          obtain ⟨j, hj, hneq⟩ :=
            isSquareFree_iff_forall_ne.mp hsf (d m - (m - 1)) (m - 2) (by omega)
          have hf1j : d (m - 1 - j) = d m - (m - 1) + (m - 2) + j := by
            have := hf1 (m - 1 - j) (by omega)
            simp only [Nat.zero_add] at this
            omega
          have hf2j : d (m + (m - 1 - j)) = d m - (m - 1) + j := by
            have := hf2 (m - 1 - j) (by omega)
            omega
          exact hneq (hf2j ▸ hf1j ▸ (hw (m - 1 - j) (by omega)).symm)

/-- **Kündgen–Pelsmajer walk-rigidity lemma**: if `w : ℕ → β` is a one-sided square-free word
avoiding distance-`2` repetitions (`∀ n, w n ≠ w (n + 2)`), and `d : ℕ → ℕ` is a walk of length
`2 * m` (`m ≥ 1`) with consecutive differences in `{-1, 0, 1}` whose two halves match under `w`
(`∀ i < m, w (d i) = w (d (m + i))`), then `d i = d (m + i)` for all `i < m`. -/
theorem walk_eq_of_isSquareFreeOneSided_of_ne_add_two {w : ℕ → β}
    (hsf : IsSquareFree w) (h2 : ∀ n : ℕ, w n ≠ w (n + 2)) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {d : ℕ → ℕ},
      (∀ j, j + 1 < 2 * m → d j = d (j + 1) ∨ d j = d (j + 1) + 1 ∨ d (j + 1) = d j + 1) →
      (∀ i, i < m → w (d i) = w (d (m + i))) →
      ∀ i, i < m → d i = d (m + i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm d hstep hw
    have h1 : ∀ n : ℕ, w n ≠ w (n + 1) := hsf.ne_succ
    have hstep' : ∀ j, j + 1 < 2 * m → NatStepAdj (d j) (d (j + 1)) := hstep
    by_cases heq1 : ∃ j, j + 1 < m ∧ d j = d (j + 1)
    · obtain ⟨j, hj, hdj⟩ := heq1
      have hdmj : d (m + j) = d (m + j + 1) := by
        apply eq_of_natStepAdj_of_ne_add_one h1
        · simpa [Nat.add_assoc] using hstep' (m + j) (by omega)
        · rw [← hw j (by omega), hdj, hw (j + 1) (by omega), Nat.add_assoc]
      let del : ℕ → ℕ := fun k ↦ if k ≤ j then k else k + 1
      let d' : ℕ → ℕ := fun k ↦
        if k < m - 1 then d (del k) else d (m + del (k - (m - 1)))
      have hdel_le : ∀ k, k < m - 1 → del k < m := fun k hk ↦ by
        dsimp [del]; split_ifs <;> omega
      have hdel_step : ∀ k, k + 1 < m - 1 → NatStepAdj (d (del k)) (d (del (k + 1))) := by
        intro k hk
        dsimp [del]
        split_ifs with h1k h2k
        · exact hstep' k (by omega)
        · have hk_eq : k = j := by omega
          subst hk_eq
          rw [hdj]
          exact hstep' (k + 1) (by omega)
        · omega
        · exact hstep' (k + 1) (by omega)
      have hdel_step2 : ∀ k, k + 1 < m - 1 →
          NatStepAdj (d (m + del k)) (d (m + del (k + 1))) := by
        intro k hk
        dsimp [del]
        split_ifs with h1k h2k
        · simpa [Nat.add_assoc] using hstep' (m + k) (by omega)
        · have hk_eq : k = j := by omega
          subst hk_eq
          rw [hdmj]
          simpa [Nat.add_assoc] using hstep' (m + k + 1) (by omega)
        · omega
        · simpa [Nat.add_assoc] using hstep' (m + k + 1) (by omega)
      have hd'_step : ∀ k, k + 1 < 2 * (m - 1) → NatStepAdj (d' k) (d' (k + 1)) := by
        intro k hk
        dsimp [d']
        split_ifs with hk1 hk2 hk3
        · exact hdel_step k (by omega)
        · have hk_eq : k = m - 2 := by omega
          subst hk_eq
          have hsub1 : m - 2 + 1 - (m - 1) = 0 := by omega
          have hdel0 : del 0 = 0 := by simp [del]
          rw [hsub1, hdel0, Nat.add_zero]
          by_cases hjm : j = m - 2
          · subst hjm
            have hdelm2 : del (m - 2) = m - 2 := by dsimp [del]; split_ifs <;> omega
            rw [hdelm2, hdj, show m - 2 + 1 = m - 1 by omega]
            simpa [show m - 1 + 1 = m by omega] using hstep' (m - 1) (by omega)
          · have hdelm2 : del (m - 2) = m - 1 := by dsimp [del]; split_ifs <;> omega
            rw [hdelm2]
            simpa [show m - 1 + 1 = m by omega] using hstep' (m - 1) (by omega)
        · omega
        · have hsub1 : k + 1 - (m - 1) = k - (m - 1) + 1 := by omega
          rw [hsub1]
          exact hdel_step2 (k - (m - 1)) (by omega)
      have hd'_w : ∀ i, i < m - 1 → w (d' i) = w (d' (m - 1 + i)) := by
        intro i hi
        dsimp [d']
        have hi2 : ¬ (m - 1 + i < m - 1) := by omega
        simp only [hi, ↓reduceIte, hi2, Nat.add_sub_cancel_left]
        exact hw (del i) (hdel_le i hi)
      have hih := ih (m - 1) (by omega) (by omega) hd'_step hd'_w
      intro i hi
      by_cases hij : i = j + 1
      · subst hij
        rw [← hdj, show m + (j + 1) = m + j + 1 by omega, ← hdmj]
        have hihj := hih j (by omega)
        dsimp [d'] at hihj
        have hjm1 : j < m - 1 := by omega
        have hnot : ¬ (m - 1 + j < m - 1) := by omega
        have hdelj : del j = j := by dsimp [del]; split_ifs <;> omega
        simpa [hjm1, hnot, hdelj] using hihj
      · have hex : ∃ k, k < m - 1 ∧ del k = i := by
          by_cases hil : i ≤ j
          · exact ⟨i, by omega, by dsimp [del]; simp [hil]⟩
          · refine ⟨i - 1, by omega, ?_⟩
            dsimp [del]
            have hle : ¬ (i - 1 ≤ j) := by omega
            simp [hle]; omega
        obtain ⟨k, hk, hdk⟩ := hex
        have hihk := hih k hk
        dsimp [d'] at hihk
        have hnot : ¬ (m - 1 + k < m - 1) := by omega
        simp only [hk, ↓reduceIte, hnot, Nat.add_sub_cancel_left, hdk] at hihk
        exact hihk
    · by_cases heq2 : ∃ j, j + 1 < m ∧ d (m + j) = d (m + j + 1)
      · obtain ⟨j, hj, hdmj⟩ := heq2
        exfalso
        apply heq1
        refine ⟨j, hj, eq_of_natStepAdj_of_ne_add_one h1 (hstep' j (by omega)) ?_⟩
        rw [hw j (by omega), hdmj, hw (j + 1) (by omega), Nat.add_assoc]
      · by_cases hb1 : ∃ j, 1 ≤ j ∧ j + 1 < m ∧ d (j - 1) = d (j + 1)
        · obtain ⟨j, hj1, hj2, hdb⟩ := hb1
          have hdmb : d (m + j - 1) = d (m + j + 1) := by
            have hs_l : d (m + j - 1) = d (m + j) + 1 ∨ d (m + j) = d (m + j - 1) + 1 := by
              have hstepL := hstep' (m + j - 1) (by omega)
              rw [show m + j - 1 + 1 = m + j by omega] at hstepL
              rcases hstepL with h | h | h
              · exfalso; apply heq2; refine ⟨j - 1, by omega, ?_⟩
                rw [show m + (j - 1) = m + j - 1 by omega, show m + j - 1 + 1 = m + j by omega]
                exact h
              · exact Or.inl h
              · exact Or.inr h
            have hs_r : d (m + j) = d (m + j + 1) + 1 ∨ d (m + j + 1) = d (m + j) + 1 := by
              have hstepR := hstep' (m + j) (by omega)
              rcases hstepR with h | h | h
              · exact (heq2 ⟨j, hj2, h⟩).elim
              · exact Or.inl h
              · exact Or.inr h
            apply eq_of_natStepAdj_two_of_ne_add_two h2 hs_l hs_r
            have hw1 := hw (j - 1) (by omega)
            have hw2 := hw (j + 1) (by omega)
            rw [show m + (j - 1) = m + j - 1 by omega] at hw1
            rw [show m + (j + 1) = m + j + 1 by omega] at hw2
            rw [← hw1, hdb, hw2]
          let del2 : ℕ → ℕ := fun k ↦ if k < j then k else k + 2
          let d' : ℕ → ℕ := fun k ↦
            if k < m - 2 then d (del2 k) else d (m + del2 (k - (m - 2)))
          have hdel2_lt : ∀ k, k < m - 2 → del2 k < m := fun k hk ↦ by
            dsimp [del2]; split_ifs <;> omega
          have hdel2_step : ∀ k, k + 1 < m - 2 → NatStepAdj (d (del2 k)) (d (del2 (k + 1))) := by
            intro k hk
            dsimp [del2]
            split_ifs with h1k h2k
            · exact hstep' k (by omega)
            · have hk_eq : k = j - 1 := by omega
              rw [hk_eq, show j - 1 + 1 + 2 = j + 2 by omega, hdb]
              simpa [show j + 1 + 1 = j + 2 by omega] using hstep' (j + 1) (by omega)
            · omega
            · simpa [Nat.add_assoc] using hstep' (k + 2) (by omega)
          have hdel2_step2 : ∀ k, k + 1 < m - 2 →
              NatStepAdj (d (m + del2 k)) (d (m + del2 (k + 1))) := by
            intro k hk
            dsimp [del2]
            split_ifs with h1k h2k
            · simpa [Nat.add_assoc] using hstep' (m + k) (by omega)
            · have hk_eq : k = j - 1 := by omega
              rw [hk_eq, show m + (j - 1) = m + j - 1 by omega, hdmb,
                show m + (j - 1 + 1 + 2) = m + j + 2 by omega]
              simpa [Nat.add_assoc] using hstep' (m + j + 1) (by omega)
            · omega
            · simpa [Nat.add_assoc] using hstep' (m + k + 2) (by omega)
          have hd'_step : ∀ k, k + 1 < 2 * (m - 2) → NatStepAdj (d' k) (d' (k + 1)) := by
            intro k hk
            dsimp [d']
            split_ifs with hk1 hk2 hk3
            · exact hdel2_step k (by omega)
            · have hk_eq : k = m - 3 := by omega
              subst hk_eq
              have hsub1 : m - 3 + 1 - (m - 2) = 0 := by omega
              rw [hsub1]
              have hdel0 : del2 0 = 0 := by dsimp [del2]; split_ifs <;> omega
              rw [hdel0, Nat.add_zero]
              by_cases hjm : j + 1 = m - 1
              · have hj_eq : j = m - 2 := by omega
                have hdel : del2 (m - 3) = m - 3 := by dsimp [del2]; split_ifs <;> omega
                rw [hdel, show m - 3 = j - 1 by omega, hdb, show j + 1 = m - 1 by omega]
                simpa [show m - 1 + 1 = m by omega] using hstep' (m - 1) (by omega)
              · have hdel : del2 (m - 3) = m - 1 := by dsimp [del2]; split_ifs <;> omega
                rw [hdel]
                simpa [show m - 1 + 1 = m by omega] using hstep' (m - 1) (by omega)
            · omega
            · have hsub1 : k + 1 - (m - 2) = k - (m - 2) + 1 := by omega
              rw [hsub1]
              exact hdel2_step2 (k - (m - 2)) (by omega)
          have hd'_w : ∀ i, i < m - 2 → w (d' i) = w (d' (m - 2 + i)) := by
            intro i hi
            dsimp [d']
            have hi2 : ¬ (m - 2 + i < m - 2) := by omega
            simp only [hi, ↓reduceIte, hi2, Nat.add_sub_cancel_left]
            exact hw (del2 i) (hdel2_lt i hi)
          have hih := ih (m - 2) (by omega) (by omega) hd'_step hd'_w
          have hmatch_outer : ∀ i, i < m → i ≠ j → i ≠ j + 1 → d i = d (m + i) := by
            intro i hi hij0 hij1
            have hex : ∃ k, k < m - 2 ∧ del2 k = i := by
              by_cases hilt : i < j
              · exact ⟨i, by omega, by dsimp [del2]; simp [hilt]⟩
              · refine ⟨i - 2, by omega, ?_⟩
                dsimp [del2]
                have hlt' : ¬ (i - 2 < j) := by omega
                simp [hlt']; omega
            obtain ⟨k, hk, hdk⟩ := hex
            have hihk := hih k hk
            dsimp [d'] at hihk
            have hnot : ¬ (m - 2 + k < m - 2) := by omega
            simp only [hk, ↓reduceIte, hnot, Nat.add_sub_cancel_left, hdk] at hihk
            exact hihk
          have hd_prev : d (j - 1) = d (m + j - 1) := by
            rw [show m + j - 1 = m + (j - 1) by omega]
            exact hmatch_outer (j - 1) (by omega) (by omega) (by omega)
          intro i hi
          by_cases hij1 : i = j + 1
          · rw [hij1, ← hdb, hd_prev, ← Nat.add_assoc, ← hdmb]
          · by_cases hij0 : i = j
            · rw [hij0]
              have hs_l : d (j - 1) = d j + 1 ∨ d j = d (j - 1) + 1 := by
                have hstepL := hstep' (j - 1) (by omega)
                rw [show j - 1 + 1 = j by omega] at hstepL
                rcases hstepL with h | h | h
                · exact (heq1 ⟨j - 1, by omega,
                    by simpa [show j - 1 + 1 = j by omega] using h⟩).elim
                · exact Or.inl h
                · exact Or.inr h
              have hs_r : d (m + j - 1) = d (m + j) + 1 ∨ d (m + j) = d (m + j - 1) + 1 := by
                have hstepR := hstep' (m + j - 1) (by omega)
                rw [show m + j - 1 + 1 = m + j by omega] at hstepR
                rcases hstepR with h | h | h
                · exfalso; apply heq2; refine ⟨j - 1, by omega, ?_⟩
                  rw [show m + (j - 1) = m + j - 1 by omega, show m + j - 1 + 1 = m + j by omega]
                  exact h
                · exact Or.inl h
                · exact Or.inr h
              rw [← hd_prev] at hs_r
              rcases hs_l with hl | hl <;> rcases hs_r with hr | hr
              · omega
              · exfalso
                have heq_w : w (d j) = w (d (m + j)) := hw j (by omega)
                have h2eq : d (m + j) = d j + 2 := by omega
                exact h2 (d j) (h2eq ▸ heq_w)
              · exfalso
                have heq_w : w (d j) = w (d (m + j)) := hw j (by omega)
                have h2eq : d j = d (m + j) + 2 := by omega
                exact h2 (d (m + j)) (h2eq ▸ heq_w.symm)
              · omega
            · exact hmatch_outer i hi hij0 hij1
        · by_cases hb2 : ∃ j, 1 ≤ j ∧ j + 1 < m ∧ d (m + j - 1) = d (m + j + 1)
          · obtain ⟨j, hj1, hj2, hdmb⟩ := hb2
            exfalso
            apply hb1
            refine ⟨j, hj1, hj2, ?_⟩
            have hs_l : d (j - 1) = d j + 1 ∨ d j = d (j - 1) + 1 := by
              have hstepL := hstep' (j - 1) (by omega)
              rw [show j - 1 + 1 = j by omega] at hstepL
              rcases hstepL with h | h | h
              · exact (heq1 ⟨j - 1, by omega,
                  by simpa [show j - 1 + 1 = j by omega] using h⟩).elim
              · exact Or.inl h
              · exact Or.inr h
            have hs_r : d j = d (j + 1) + 1 ∨ d (j + 1) = d j + 1 := by
              have hstepR := hstep' j (by omega)
              rcases hstepR with h | h | h
              · exact (heq1 ⟨j, hj2, h⟩).elim
              · exact Or.inl h
              · exact Or.inr h
            apply eq_of_natStepAdj_two_of_ne_add_two h2 hs_l hs_r
            have hw1 := hw (j - 1) (by omega)
            have hw2 := hw (j + 1) (by omega)
            rw [show m + (j - 1) = m + j - 1 by omega] at hw1
            rw [show m + (j + 1) = m + j + 1 by omega] at hw2
            rw [hw1, hdmb, hw2]
          · push Not at heq1 heq2 hb1 hb2
            exact walk_eq_of_strict_halves hsf h2 hm hstep' hw heq1 heq2 hb1 hb2

end WalkRigidity

end InfiniteWord

namespace SimpleGraph

section AcyclicAndWitnesses

variable {V : Type*}

private lemma support_getElem_eq_getVert {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {k : ℕ} (hk : k < p.support.length) : p.support[k] = p.getVert k :=
  (Walk.getVert_eq_support_getElem p (by rw [Walk.length_support] at hk; omega)).symm

/-- Along any simple path `p` in a connected acyclic graph `G` with root `r`, the distance
function `k ↦ G.dist r (p.getVert k)` cannot attain its minimum on `[i, j]` at both endpoints
`i < j`: in a tree, the vertex closest to `r` along `p` is unique. -/
private lemma unique_min_dist_on_path_of_isTree {G : SimpleGraph V} (hT : G.IsTree) (r : V)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hi_min : ∀ t, i ≤ t → t ≤ j → G.dist r (p.getVert i) ≤ G.dist r (p.getVert t)) :
    ¬ (∀ t, i ≤ t → t ≤ j → G.dist r (p.getVert j) ≤ G.dist r (p.getVert t)) := by
  classical
  intro hj_min
  have hle_eq : G.dist r (p.getVert i) = G.dist r (p.getVert j) :=
    le_antisymm (hi_min j hij.le le_rfl) (hj_min i le_rfl hij.le)
  let q₁ := p.drop i
  let a := p.getVert i
  let q : G.Walk a (q₁.getVert (j - i)) := q₁.take (j - i)
  have hq_path : q.IsPath :=
    Walk.isPath_of_isSubwalk (Walk.isSubwalk_take q₁ (j - i))
      (Walk.isPath_of_isSubwalk (Walk.isSubwalk_drop p i) hp)
  have hq_len : q.length = j - i := by
    rw [Walk.take_length, Walk.drop_length]
    omega
  have hq_end : q₁.getVert (j - i) = p.getVert j := by
    rw [Walk.drop_getVert, show i + (j - i) = j by omega]
  have hq_get : ∀ t, t ≤ j - i → q.getVert t = p.getVert (i + t) := fun t ht ↦ by
    rw [Walk.take_getVert, min_eq_right ht, Walk.drop_getVert]
  have ha_mem : a ∈ q.support := q.start_mem_support
  obtain ⟨pa, hpa_path, hpa_len⟩ := hT.connected.exists_path_of_dist r a
  let S : Finset ℕ := (Finset.range (pa.length + 1)).filter fun t ↦ pa.getVert t ∈ q.support
  have hS_ne : S.Nonempty := by
    refine ⟨pa.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    rw [pa.getVert_length]
    exact ha_mem
  let t₀ := S.min' hS_ne
  have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hS_ne
  have ht₀_le : t₀ ≤ pa.length := Nat.lt_succ_iff.mp
    (Finset.mem_range.mp (Finset.mem_filter.mp ht₀_mem).1)
  let x := pa.getVert t₀
  have hx_q : x ∈ q.support := (Finset.mem_filter.mp ht₀_mem).2
  have hdist_x_le : G.dist r x ≤ t₀ := by
    have hle := dist_le (pa.take t₀)
    rwa [Walk.take_length, min_eq_left ht₀_le] at hle
  obtain ⟨s₀, hs₀_eq, hs₀_le⟩ := (Walk.mem_support_iff_exists_getVert).mp hx_q
  have hx_p : x = p.getVert (i + s₀) := by
    rw [← hs₀_eq, hq_get s₀ (by omega)]
  have hdist_a_le_x : G.dist r a ≤ G.dist r x := by
    rw [hx_p]
    exact hi_min (i + s₀) (by omega) (by omega)
  have ht₀_eq : t₀ = pa.length := by omega
  have hdisj : ∀ z ∈ pa.support, z ∈ q.support → z = a := by
    intro z hzpa hzq
    obtain ⟨t, ht_eq, ht_le⟩ := (Walk.mem_support_iff_exists_getVert).mp hzpa
    have ht_in : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht_eq ▸ hzq⟩
    have hle_t : t₀ ≤ t := Finset.min'_le S t ht_in
    have heq_t : t = pa.length := by omega
    rw [← ht_eq, heq_t, pa.getVert_length]
  have hap_path : (pa.append q).IsPath := by
    rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append]
    have h1 : pa.support.dropLast.Nodup :=
      hpa_path.support_nodup.sublist (List.dropLast_sublist _)
    have h2 : q.support.Nodup := hq_path.support_nodup
    refine List.nodup_append'.mpr ⟨h1, h2, fun z hzd hzq ↦ ?_⟩
    have hzpa : z ∈ pa.support := (List.dropLast_sublist _).mem hzd
    have hza : z = a := hdisj z hzpa hzq
    subst hza
    have hlen_pa : pa.support.length = pa.length + 1 := Walk.length_support pa
    rw [List.mem_iff_getElem] at hzd
    obtain ⟨k, hk, hkw⟩ := hzd
    have hk' : k < pa.length := by rw [List.length_dropLast, hlen_pa] at hk; omega
    have hk_eq_a : pa.support[k]'(by rw [hlen_pa]; omega) = a := by
      have hdl : pa.support[k]'(by rw [hlen_pa]; omega) = pa.support.dropLast[k]'hk :=
        (List.getElem_dropLast (i := k) (h := hk)).symm
      exact hdl.trans hkw
    have hlast_eq_a : pa.support[pa.length]'(by rw [hlen_pa]; omega) = a := by
      rw [support_getElem_eq_getVert pa (by rw [hlen_pa]; omega), pa.getVert_length]
    exact hk'.ne (by
      have := (List.nodup_iff_injective_getElem.mp hpa_path.support_nodup)
        (a₁ := ⟨k, by rw [hlen_pa]; omega⟩) (a₂ := ⟨pa.length, by rw [hlen_pa]; omega⟩)
        (hk_eq_a.trans hlast_eq_a.symm)
      exact congrArg Fin.val this)
  obtain ⟨pb, hpb_path, hpb_len⟩ := hT.connected.exists_path_of_dist r (q₁.getVert (j - i))
  have hsub : Subsingleton (G.Path r (q₁.getVert (j - i))) := hT.isAcyclic.subsingleton_path _ _
  have hpeq : (⟨pa.append q, hap_path⟩ : G.Path r (q₁.getVert (j - i))) = ⟨pb, hpb_path⟩ :=
    hsub.elim _ _
  have hlen_eq : (pa.append q).length = pb.length := congrArg (fun x ↦ x.val.length) hpeq
  rw [Walk.length_append, hpa_len, hpb_len, hq_len, hq_end] at hlen_eq
  dsimp [a] at hlen_eq
  omega

/-- Every finite connected acyclic graph of maximum degree at most `2` admits a square-free
`3`-coloring using `List.ternarySquareFreeInf ∘ G.dist r`. -/
private lemma hasSquareFreeColoring_three_of_isTree_of_degree_le_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    G.HasSquareFreeColoring 3 := by
  classical
  have hneV : Nonempty V := hT.connected.nonempty
  obtain ⟨r, hr_deg⟩ := hT.isAcyclic.exists_degree_le_one
  refine ⟨fun v ↦ List.ternarySquareFreeInf (G.dist r v), fun u v p hp ↦ ?_⟩
  have hdist_inj : Function.Injective (G.dist r) := by
    have hinj_level : ∀ n : ℕ, ∀ x y : V, G.dist r x = n → G.dist r y = n → x = y := by
      intro n
      induction n with
      | zero =>
        intro x y hx hy
        rw [dist_comm] at hx hy
        rw [(hT.connected.dist_eq_zero_iff).mp hx, (hT.connected.dist_eq_zero_iff).mp hy]
      | succ n ih =>
        intro x y hx hy
        obtain ⟨px, _, hpx_len⟩ := hT.connected.exists_path_of_dist r x
        obtain ⟨py, _, hpy_len⟩ := hT.connected.exists_path_of_dist r y
        let x' := px.getVert n
        let y' := py.getVert n
        have hpx_n : px.getVert (n + 1) = x := by rw [← hx, ← hpx_len, px.getVert_length]
        have hpy_n : py.getVert (n + 1) = y := by rw [← hy, ← hpy_len, py.getVert_length]
        have hadj_x : G.Adj x' x := by rw [← hpx_n]; exact px.adj_getVert_succ (by omega)
        have hadj_y : G.Adj y' y := by rw [← hpy_n]; exact py.adj_getVert_succ (by omega)
        have hdist_x' : G.dist r x' = n := by
          have hlen := length_eq_dist_of_subwalk hpx_len (Walk.isSubwalk_take px n)
          rw [Walk.take_length, min_eq_left (by omega)] at hlen
          exact hlen.symm
        have hdist_y' : G.dist r y' = n := by
          have hlen := length_eq_dist_of_subwalk hpy_len (Walk.isSubwalk_take py n)
          rw [Walk.take_length, min_eq_left (by omega)] at hlen
          exact hlen.symm
        have hxy' : x' = y' := ih x' y' hdist_x' hdist_y'
        have hadj_y' : G.Adj x' y := hxy' ▸ hadj_y
        rcases n with _ | m
        · have hx'_r : x' = r :=
            ((hT.connected.dist_eq_zero_iff).mp (by simpa [dist_comm] using hdist_x')).symm
          rw [hx'_r] at hadj_x hadj_y'
          have hcard : (G.neighborFinset r).card ≤ 1 := hr_deg
          rw [Finset.card_le_one] at hcard
          exact hcard x ((G.mem_neighborFinset r x).mpr hadj_x)
            y ((G.mem_neighborFinset r y).mpr hadj_y')
        · let x'' := px.getVert m
          have hadj_x'' : G.Adj x' x'' := (px.adj_getVert_succ (by omega : m < px.length)).symm
          have hdist_x'' : G.dist r x'' = m := by
            have hlen := length_eq_dist_of_subwalk hpx_len (Walk.isSubwalk_take px m)
            rw [Walk.take_length, min_eq_left (by omega)] at hlen
            exact hlen.symm
          have hne_x : x'' ≠ x := fun h ↦ by
            have hd := congrArg (G.dist r) h
            rw [hdist_x'', hx] at hd
            omega
          have hne_y : x'' ≠ y := fun h ↦ by
            have hd := congrArg (G.dist r) h
            rw [hdist_x'', hy] at hd
            omega
          by_contra hxy_ne
          have hsub3 : ({x'', x, y} : Finset V) ⊆ G.neighborFinset x' := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz_eq | hz_eq | hz_eq
            · rw [hz_eq]; exact (G.mem_neighborFinset x' x'').mpr hadj_x''
            · rw [hz_eq]; exact (G.mem_neighborFinset x' x).mpr hadj_x
            · rw [hz_eq]; exact (G.mem_neighborFinset x' y).mpr hadj_y'
          have hcard3 : ({x'', x, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hxy_ne]
            · simp [hne_x, hne_y]
          have := (Finset.card_le_card hsub3).trans (hdeg x')
          omega
    intro x y hxy
    exact hinj_level (G.dist r x) x y rfl hxy.symm
  let d : ℕ → ℕ := fun k ↦ G.dist r (p.getVert k)
  have hstep : ∀ k, k + 1 ≤ p.length → d k = d (k + 1) + 1 ∨ d (k + 1) = d k + 1 := fun k hk ↦
    hT.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable r (p.adj_getVert_succ hk)
      (hT.connected _ _)
  have hno_turn : ∀ k, k + 2 ≤ p.length → d k ≠ d (k + 2) := fun k hk hdeq ↦ by
    have hveq := hdist_inj hdeq
    have hlen_s : p.support.length = p.length + 1 := Walk.length_support p
    have hget : p.support[k]'(by omega) = p.support[k + 2]'(by omega) := by
      rw [support_getElem_eq_getVert p (by omega), support_getElem_eq_getVert p (by omega)]
      exact hveq
    have hinj := (List.nodup_iff_injective_getElem.mp hp.support_nodup)
      (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 2, by omega⟩) hget
    have hkeq := congrArg Fin.val hinj
    dsimp at hkeq
    omega
  have hmono : (∀ k ≤ p.length, d k = d 0 + k) ∨
      (p.length ≤ d 0 ∧ ∀ k ≤ p.length, d k = d 0 - k) := by
    rcases Nat.eq_zero_or_pos p.length with hp0 | hp_pos
    · left; intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp
    · rcases hstep 0 hp_pos with h0 | h0
      · right
        have hdec : ∀ k ≤ p.length, k ≤ d 0 ∧ d k = d 0 - k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            rcases k with _ | k
            · simp
            · rcases k with _ | k
              · rw [Nat.zero_add] at h0; dsimp [d] at h0 ⊢; omega
              · obtain ⟨hle1, hk_eq⟩ := ih (k + 1) (by omega) (by omega)
                obtain ⟨hle0, hprev⟩ := ih k (by omega) (by omega)
                have hsk := hstep (k + 1) hk
                rw [show k + 1 + 1 = k + 2 by omega] at hsk ⊢
                rcases hsk with hs | hs
                · exact ⟨by omega, by omega⟩
                · exact (hno_turn k hk (by omega)).elim
        exact ⟨(hdec p.length le_rfl).1, fun k hk ↦ (hdec k hk).2⟩
      · left
        have hinc : ∀ k ≤ p.length, d k = d 0 + k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            rcases k with _ | k
            · simp
            · rcases k with _ | k
              · rw [Nat.zero_add] at h0; exact h0
              · have hk_eq := ih (k + 1) (by omega) (by omega)
                have hprev := ih k (by omega) (by omega)
                have hsk := hstep (k + 1) hk
                rw [show k + 1 + 1 = k + 2 by omega] at hsk ⊢
                rcases hsk with hs | hs
                · exact (hno_turn k hk (by omega)).elim
                · omega
        exact hinc
  have hlen_w : (p.support.map (fun v ↦ List.ternarySquareFreeInf (G.dist r v))).length =
      p.length + 1 := by simp [Walk.length_support]
  rcases hmono with hinc | ⟨hle, hdec⟩
  · have heq : p.support.map (fun v ↦ List.ternarySquareFreeInf (G.dist r v)) =
        InfiniteWord.infSlice List.ternarySquareFreeInf (d 0) (p.length + 1) := by
      refine List.ext_getElem (by simp [hlen_w, InfiniteWord.length_infSlice]) fun i hi1 hi2 ↦ ?_
      rw [hlen_w] at hi1
      simp only [List.getElem_map, InfiniteWord.getElem_infSlice]
      rw [support_getElem_eq_getVert p (by rw [Walk.length_support]; omega)]
      change List.ternarySquareFreeInf (d i) = List.ternarySquareFreeInf (d 0 + i)
      rw [hinc i (by omega)]
    rw [heq]
    exact List.isSquareFree_ternarySquareFreeInf.isSquareFree_infSlice _ _
  · have heq : (p.support.map (fun v ↦ List.ternarySquareFreeInf (G.dist r v))).reverse =
        InfiniteWord.infSlice List.ternarySquareFreeInf (d 0 - p.length) (p.length + 1) := by
      refine List.ext_getElem (by simp [hlen_w, InfiniteWord.length_infSlice]) fun i hi1 hi2 ↦ ?_
      rw [List.length_reverse, hlen_w] at hi1
      simp only [List.getElem_reverse, List.getElem_map, InfiniteWord.getElem_infSlice]
      have hidx : (p.support.map (fun v ↦ List.ternarySquareFreeInf (G.dist r v))).length - 1 - i =
          p.length - i := by rw [hlen_w]; omega
      trans List.ternarySquareFreeInf (G.dist r (p.support[p.length - i]'(by
          rw [Walk.length_support]; omega)))
      · congr 2
        simp only [hidx]
      · rw [support_getElem_eq_getVert p (by rw [Walk.length_support]; omega)]
        change List.ternarySquareFreeInf (d (p.length - i)) =
          List.ternarySquareFreeInf (d 0 - p.length + i)
        rw [hdec (p.length - i) (by omega),
          show d 0 - (p.length - i) = d 0 - p.length + i by omega]
    rw [← List.isSquareFree_reverse_iff, heq]
    exact List.isSquareFree_ternarySquareFreeInf.isSquareFree_infSlice _ _

/-- Every acyclic graph (`G.IsAcyclic`) of maximum degree at most `2` admits a square-free
`3`-coloring (`G.HasSquareFreeColoring 3`), on an arbitrary vertex type `V`. -/
theorem IsAcyclic.hasSquareFreeColoring_three_of_degree_le_two {G : SimpleGraph V}
    [∀ v, Fintype (G.neighborSet v)] (hG : G.IsAcyclic) (hdeg : ∀ v : V, G.degree v ≤ 2) :
    G.HasSquareFreeColoring 3 := by
  classical
  refine hasSquareFreeColoring_of_forall_finite_induce fun S ↦ ?_
  refine HasSquareFreeColoring.of_forall_connectedComponent fun C ↦ ?_
  have hT : C.toSimpleGraph.IsTree :=
    (hG.induce (S : Set V)).isTree_connectedComponent C
  refine hasSquareFreeColoring_three_of_isTree_of_degree_le_two hT fun w ↦ ?_
  have hle1 : C.toSimpleGraph.degree w ≤ (G.induce (S : Set V)).degree w.val :=
    (⟨C.toSimpleGraph_hom, Subtype.coe_injective⟩ :
      Copy C.toSimpleGraph (G.induce (S : Set V))).degree_le w
  have hle2 : (G.induce (S : Set V)).degree w.val ≤ G.degree w.val.val :=
    (Copy.induce G (S : Set V)).degree_le w.val
  exact hle1.trans (hle2.trans (hdeg w.val.val))

/-- Every forest (`G.IsAcyclic`) on an arbitrary vertex type `V` admits a square-free `4`-coloring
(`G.HasSquareFreeColoring 4`). -/
theorem IsAcyclic.hasSquareFreeColoring_four {G : SimpleGraph V} (hG : G.IsAcyclic) :
    G.HasSquareFreeColoring 4 := by
  classical
  refine hasSquareFreeColoring_of_forall_finite_induce fun S ↦ ?_
  refine HasSquareFreeColoring.of_forall_connectedComponent fun C ↦ ?_
  have hT : C.toSimpleGraph.IsTree :=
    (hG.induce (S : Set V)).isTree_connectedComponent C
  obtain ⟨r⟩ := hT.connected.nonempty
  refine ⟨fun v ↦ InfiniteWord.kpQuaternary (C.toSimpleGraph.dist r v), fun u v p hp ↦ ?_⟩
  rw [List.isSquareFree_iff_forall_slice]
  intro off m hm hbound heq
  rw [List.length_map, Walk.length_support] at hbound
  let d : ℕ → ℕ := fun k ↦ C.toSimpleGraph.dist r (p.getVert (off + k))
  have hstep : ∀ j, j + 1 < 2 * m →
      d j = d (j + 1) ∨ d j = d (j + 1) + 1 ∨ d (j + 1) = d j + 1 := fun j hj ↦ by
    have hadj : C.toSimpleGraph.Adj (p.getVert (off + j)) (p.getVert (off + (j + 1))) := by
      rw [← Nat.add_assoc]
      exact p.adj_getVert_succ (by omega)
    have h2 := hT.isAcyclic.dist_eq_dist_add_one_of_adj_of_reachable r hadj (hT.connected _ _)
    exact Or.inr h2
  have hw : ∀ i, i < m → InfiniteWord.kpQuaternary (d i) =
      InfiniteWord.kpQuaternary (d (m + i)) := fun i hi ↦ by
    have hidx := congrArg (fun l ↦ l[i]?) heq
    have hi1 : i < ((p.support.map fun x ↦ InfiniteWord.kpQuaternary
        (C.toSimpleGraph.dist r x)).drop off |>.take m).length := by
      simp [Walk.length_support]; omega
    have hi2 : i < ((p.support.map fun x ↦ InfiniteWord.kpQuaternary
        (C.toSimpleGraph.dist r x)).drop (off + m) |>.take m).length := by
      simp [Walk.length_support]; omega
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hidx
    have hidx' := Option.some.inj hidx
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map] at hidx'
    rw [support_getElem_eq_getVert p (by rw [Walk.length_support]; omega),
      support_getElem_eq_getVert p (by rw [Walk.length_support]; omega)] at hidx'
    simpa [d, Nat.add_assoc] using hidx'
  have hd_eq := InfiniteWord.walk_eq_of_isSquareFreeOneSided_of_ne_add_two
    InfiniteWord.isSquareFreeOneSided_kpQuaternary InfiniteWord.kpQuaternary_ne_add_two
    hm hstep hw
  let T : Finset ℕ := Finset.range m
  have hT_ne : T.Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := T.exists_min_image d hT_ne
  have hi₀_lt : i₀ < m := Finset.mem_range.mp hi₀_mem
  have hmin_all : ∀ t, off + i₀ ≤ t → t ≤ off + (m + i₀) →
      C.toSimpleGraph.dist r (p.getVert (off + i₀)) ≤ C.toSimpleGraph.dist r (p.getVert t) := by
    intro t ht1 ht2
    by_cases htm : t < off + m
    · have hle := hi₀_min (t - off) (Finset.mem_range.mpr (by omega))
      dsimp [d] at hle
      rwa [show off + (t - off) = t by omega] at hle
    · have hle := hi₀_min (t - off - m) (Finset.mem_range.mpr (by omega))
      have heq_t := hd_eq (t - off - m) (by omega)
      dsimp [d] at hle heq_t
      rwa [heq_t, show m + (t - off - m) = t - off by omega,
        show off + (t - off) = t by omega] at hle
  refine unique_min_dist_on_path_of_isTree hT r hp (i := off + i₀) (j := off + (m + i₀))
    (by omega) (by omega) hmin_all ?_
  intro t ht1 ht2
  rw [show C.toSimpleGraph.dist r (p.getVert (off + (m + i₀))) =
      C.toSimpleGraph.dist r (p.getVert (off + i₀)) from (hd_eq i₀ hi₀_lt).symm]
  exact hmin_all t ht1 ht2

/-- Sharpness witness: `pathGraph 4` admits no square-free `2`-coloring. -/
theorem not_hasSquareFreeColoring_two_pathGraph_four :
    ¬ (pathGraph 4).HasSquareFreeColoring 2 := by
  rintro ⟨c, hc⟩
  let p : (pathGraph 4).Walk (0 : Fin 4) (3 : Fin 4) :=
    Walk.cons (u := (0 : Fin 4)) (v := (1 : Fin 4)) (w := (3 : Fin 4)) (by decide)
      (Walk.cons (u := (1 : Fin 4)) (v := (2 : Fin 4)) (w := (3 : Fin 4)) (by decide)
        (Walk.cons (u := (2 : Fin 4)) (v := (3 : Fin 4)) (w := (3 : Fin 4)) (by decide)
          Walk.nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    decide
  have hlen := (hc p hp).length_le_three_of_card_le_two (by simp)
  simp [p] at hlen

/-- Every finite or infinite path graph `pathGraph n` admits a square-free `3`-coloring. -/
theorem hasSquareFreeColoring_three_pathGraph (n : ℕ) :
    (pathGraph n).HasSquareFreeColoring 3 := by
  refine ⟨fun i ↦ List.ternarySquareFreeInf i.val, fun u v p hp ↦ ?_⟩
  have hstep : ∀ k, k + 1 ≤ p.length →
      (p.getVert k).val + 1 = (p.getVert (k + 1)).val ∨
        (p.getVert (k + 1)).val + 1 = (p.getVert k).val := fun k hk ↦
    pathGraph_adj.mp (p.adj_getVert_succ hk)
  have hno_turn : ∀ k, k + 2 ≤ p.length →
      (p.getVert k).val ≠ (p.getVert (k + 2)).val := fun k hk heq ↦ by
    have hlen_s : p.support.length = p.length + 1 := Walk.length_support p
    have hget : p.support[k]'(by omega) = p.support[k + 2]'(by omega) := by
      rw [support_getElem_eq_getVert p (by omega), support_getElem_eq_getVert p (by omega)]
      exact Fin.ext heq
    have hinj := (List.nodup_iff_injective_getElem.mp hp.support_nodup)
      (a₁ := ⟨k, by omega⟩) (a₂ := ⟨k + 2, by omega⟩) hget
    have hkeq := congrArg Fin.val hinj
    dsimp at hkeq
    omega
  have hmono : (∀ k ≤ p.length, (p.getVert k).val = u.val + k) ∨
      (p.length ≤ u.val ∧ ∀ k ≤ p.length, (p.getVert k).val = u.val - k) := by
    rcases Nat.eq_zero_or_pos p.length with hp0 | hp_pos
    · left; intro k hk; have hk0 : k = 0 := by omega
      subst hk0; simp
    · rcases hstep 0 hp_pos with h0 | h0
      · left
        intro k
        induction k using Nat.strong_induction_on with
        | _ k ih =>
          intro hk
          rcases k with _ | k
          · simp
          · rcases k with _ | k
            · rw [p.getVert_zero] at h0; omega
            · have hk1 := ih (k + 1) (by omega) (by omega)
              have hprev := ih k (by omega) (by omega)
              have hsk := hstep (k + 1) hk
              rw [show k + 1 + 1 = k + 2 by omega] at hsk ⊢
              rcases hsk with hs | hs
              · omega
              · exact (hno_turn k hk (by omega)).elim
      · right
        have hdec : ∀ k ≤ p.length, k ≤ u.val ∧ (p.getVert k).val = u.val - k := by
          intro k
          induction k using Nat.strong_induction_on with
          | _ k ih =>
            intro hk
            rcases k with _ | k
            · simp
            · rcases k with _ | k
              · rw [p.getVert_zero] at h0; exact ⟨by omega, by omega⟩
              · obtain ⟨_, hk1⟩ := ih (k + 1) (by omega) (by omega)
                obtain ⟨_, hprev⟩ := ih k (by omega) (by omega)
                have hsk := hstep (k + 1) hk
                rw [show k + 1 + 1 = k + 2 by omega] at hsk ⊢
                rcases hsk with hs | hs
                · exact (hno_turn k hk (by omega)).elim
                · exact ⟨by omega, by omega⟩
        exact ⟨(hdec p.length le_rfl).1, fun k hk ↦ (hdec k hk).2⟩
  have hlen_w : (p.support.map (fun i : Fin n ↦ List.ternarySquareFreeInf i.val)).length =
      p.length + 1 := by simp [Walk.length_support]
  rcases hmono with hinc | ⟨hle, hdec⟩
  · have heq : p.support.map (fun i : Fin n ↦ List.ternarySquareFreeInf i.val) =
        InfiniteWord.infSlice List.ternarySquareFreeInf u.val (p.length + 1) := by
      refine List.ext_getElem (by simp [hlen_w, InfiniteWord.length_infSlice]) fun i hi1 hi2 ↦ ?_
      rw [hlen_w] at hi1
      simp only [List.getElem_map, InfiniteWord.getElem_infSlice]
      rw [support_getElem_eq_getVert p (by rw [Walk.length_support]; omega), hinc i (by omega)]
    rw [heq]
    exact List.isSquareFree_ternarySquareFreeInf.isSquareFree_infSlice _ _
  · have heq : (p.support.map (fun i : Fin n ↦ List.ternarySquareFreeInf i.val)).reverse =
        InfiniteWord.infSlice List.ternarySquareFreeInf (u.val - p.length) (p.length + 1) := by
      refine List.ext_getElem (by simp [hlen_w, InfiniteWord.length_infSlice]) fun i hi1 hi2 ↦ ?_
      rw [List.length_reverse, hlen_w] at hi1
      simp only [List.getElem_reverse, List.getElem_map, InfiniteWord.getElem_infSlice]
      have hidx :
          (p.support.map (fun i : Fin n ↦ List.ternarySquareFreeInf i.val)).length - 1 - i =
          p.length - i := by rw [hlen_w]; omega
      trans List.ternarySquareFreeInf
          (p.support[p.length - i]'(by rw [Walk.length_support]; omega)).val
      · congr 2
        simp only [hidx]
      · rw [support_getElem_eq_getVert p (by rw [Walk.length_support]; omega),
          hdec (p.length - i) (by omega),
          show u.val - (p.length - i) = u.val - p.length + i by omega]
    rw [← List.isSquareFree_reverse_iff, heq]
    exact List.isSquareFree_ternarySquareFreeInf.isSquareFree_infSlice _ _

/-- Sharpness witness: `completeGraph (Fin 4)` admits no square-free `3`-coloring. -/
theorem not_hasSquareFreeColoring_three_completeGraph_fin4 :
    ¬ (completeGraph (Fin 4)).HasSquareFreeColoring 3 := by
  intro hc
  have hle := hc.colorable.chromaticNumber_le
  rw [chromaticNumber_top, Fintype.card_fin] at hle
  norm_num at hle

/-- Every complete graph `completeGraph (Fin 4)` admits a square-free `4`-coloring. -/
theorem hasSquareFreeColoring_four_completeGraph_fin4 :
    (completeGraph (Fin 4)).HasSquareFreeColoring 4 := by
  refine ⟨id, fun u v p hp ↦ ?_⟩
  rw [List.isSquareFree_iff_forall_slice]
  intro i m hm hbound heq
  have h0 := congrArg (fun l ↦ l[0]?) heq
  have hl1 : 0 < ((p.support.map id).drop i |>.take m).length := by
    simp only [List.length_take, List.length_drop, List.length_map] at hbound ⊢; omega
  have hl2 : 0 < ((p.support.map id).drop (i + m) |>.take m).length := by
    simp only [List.length_take, List.length_drop, List.length_map] at hbound ⊢; omega
  rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at h0
  have h0' := Option.some.inj h0
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, id_eq, Nat.add_zero] at h0'
  have hi1 : i < p.support.length := by rw [List.length_map] at hbound; omega
  have hi2 : i + m < p.support.length := by rw [List.length_map] at hbound; omega
  have hinj := (List.nodup_iff_injective_getElem.mp hp.support_nodup)
    (a₁ := ⟨i, hi1⟩) (a₂ := ⟨i + m, hi2⟩) h0'
  have hval := congrArg Fin.val hinj
  dsimp at hval
  omega

end AcyclicAndWitnesses

end SimpleGraph
