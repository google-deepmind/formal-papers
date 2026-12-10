/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Overshadowed
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Components
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.ConnectedUnion
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.ConnectedAttachments
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.Striation.StripParts
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleSplit.StriationComplement
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.Loose
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.SkewPartition.NotLoose
import Mathlib.Tactic.TypeStar

/-!
# A resolving vertex with a nonneighbour on a strip

Let `L` be a striation, and let `N` be a set of vertices off `L` whose neighbours resolve `L`. Let
`N₁` be an anticomponent of `N` containing a vertex with a nonneighbour `u` in the strip `Sᵢ`. This
file gives three steps toward a loose skew partition. First, the set `X` of vertices complete to
`N₁` resolves `L`, by the connected set theorem for striations in the complement. Second, let `U` be
the component of `V(G) \ (X ∪ N)` containing `u`. Then `U` meets `L` only inside `Sᵢ`, and the other
strips have no neighbours in `U`. Third, these facts give a loose skew partition, with `N₁` and part
of `X` on one side.

## Main definitions

* `verticesCompleteTo`: the vertices complete to a set

## Main results

* `verticesCompleteTo_resolves`: the complete vertices resolve the striation
* `component_confined_to_strip`: the component stays in one strip
* `admitsLooseSkewPartition_of_confined_component`: a loose skew partition

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open PaperLib.SimpleGraph (IsBerge)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices of `G` that are complete to `N₁`. -/
@[expose] def verticesCompleteTo (G : SimpleGraph V) (N₁ : Set V) : Set V :=
  {v : V | VertexComplete G v N₁}

omit [Fintype V] [DecidableEq V] in
/-- Any vertex of `X` adjacent to a member of a component `F` of `X` lies in `F`. -/
private theorem component_add_adjacent {G : SimpleGraph V} {X F : Set V}
    (hF : IsComponent G X F) {x y : V} (hx : x ∈ F) (hy : y ∈ X)
    (hxy : G.Adj x y) : y ∈ F := by
  have hcon : ConnectedSet G (F ∪ {y}) :=
    connectedSet_union_singleton hF.2.1 ⟨x, hx, hxy.symm⟩
  have heq := hF.2.2 (F ∪ {y}) Set.subset_union_left
    (Set.union_subset hF.1 (Set.singleton_subset_iff.mpr hy)) hcon
  have hy' : y ∈ F ∪ {y} := Or.inr rfl
  rwa [heq] at hy'

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation of `G`. Suppose the complement of `G` is Berge with no appearance of
a `K₄`-enlargement in `G` or its complement and no overshadowed appearance of `K₄` in either, and
`(T, S)` is a maximal striation of the complement. Let `N₁` be an anticomponent of `N` off the
striation, such that each vertex of `N₁` has local neighbours for `(T, S)` in the complement. Then
the vertices complete to `N₁` resolve `(S, T)`. -/
theorem verticesCompleteTo_resolves [Finite V]
    (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (hL : IsStriation G S T)
    (hGc : IsBerge Gᶜ)
    (hnoenlc : ¬ ∃ (k : ℕ) (J' : SimpleGraph (Fin k)),
      IsJEnlargement (⊤ : SimpleGraph (Fin 4)) J' ∧ (Appears Gᶜ J' ∨ Appears Gᶜᶜ J'))
    (hnooverc : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜ.induce K'),
      IsAppearance Gᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧ IsOvershadowedAppearance Gᶜ H K' φ)
    (hnoovercc : ¬ ∃ (k : ℕ) (H : SimpleGraph (Fin k)) (K' : Set V)
      (φ : H.lineGraph ≃g Gᶜᶜ.induce K'),
      IsAppearance Gᶜᶜ (⊤ : SimpleGraph (Fin 4)) H K' ∧
        IsOvershadowedAppearance Gᶜᶜ H K' φ)
    (hmaxc : MaximalStriation Gᶜ T S)
    (N N₁ : Set V) (hN₁ : IsComponent Gᶜ N N₁)
    (hN₁sub : N₁ ⊆ (striationVertices S T)ᶜ)
    (hNlocal : ∀ f ∈ N₁,
      LocalForStriation Gᶜ T S (Gᶜ.neighborSet f ∩ striationVertices T S)) :
    ResolvesStriation G S T (verticesCompleteTo G N₁) := by
  classical
  have := Fintype.ofFinite V
  let X := verticesCompleteTo G N₁
  let L := striationVertices S T
  have hswap : striationVertices T S = L := striationVertices_swap S T
  have hatt : attachments Gᶜ N₁ (striationVertices T S) = L \ X := by
    ext v
    constructor
    · rintro ⟨hvL, f, hf, hvf⟩
      have hvL' : v ∈ L := by rw [← hswap]; exact hvL
      refine ⟨hvL', ?_⟩
      intro hvX
      exact ((SimpleGraph.compl_adj G v f).mp hvf).2 (hvX f hf)
    · rintro ⟨hvL, hvX⟩
      have hncomp : ¬ VertexComplete G v N₁ := hvX
      simp only [VertexComplete] at hncomp
      push Not at hncomp
      obtain ⟨f, hf, hvf⟩ := hncomp
      have hvfne : v ≠ f := by
        intro h
        subst f
        exact (hN₁sub hf) hvL
      refine ⟨?_, f, hf, (SimpleGraph.compl_adj G v f).mpr ⟨hvfne, hvf⟩⟩
      rw [hswap]
      exact hvL
  have hlocal : LocalForStriation Gᶜ T S (L \ X) := by
    rw [← hatt]
    exact localForStriation_attachments_of_connected Gᶜ hGc hnoenlc
      hnooverc hnoovercc n m T S hmaxc N₁
      (by rw [hswap]; exact hN₁sub) hN₁.2.1 hNlocal
  let X₀ : Set V := L ∩ X
  have hX₀sub : X₀ ⊆ L := Set.inter_subset_left
  have hdiff : L \ X₀ = L \ X := by
    ext v
    constructor
    · rintro ⟨hvL, hv⟩
      exact ⟨hvL, fun hvX => hv ⟨hvL, hvX⟩⟩
    · rintro ⟨hvL, hvX⟩
      exact ⟨hvL, fun hv => hvX hv.2⟩
  have hres₀ : ResolvesStriation G S T X₀ :=
    (resolves_iff_local_compl hL).mpr (by
      rw [hdiff]
      exact hlocal)
  refine ⟨?_, ?_, ?_⟩
  · intro j j' hj hj'
    apply hres₀.1 j j'
    · intro hsub
      exact hj (fun v hv => hsub hv |>.2)
    · intro hsub
      exact hj' (fun v hv => hsub hv |>.2)
  · intro i p hp
    obtain ⟨v, hvp, hv⟩ := hres₀.2.1 i p hp
    exact ⟨v, hvp, hv.2⟩
  · intro u hu w hw huw
    rcases hres₀.2.2 u hu w hw huw with huX | hwX
    · exact Or.inl huX.2
    · exact Or.inr hwX.2

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation, let `M ∪ N` be the set of vertices off it, let `X` resolve it, and
suppose every component of `M` has local attachments. Let `u` be a vertex of `Sᵢ` outside `X ∪ N`,
and let `U` be the component of the complement of `X ∪ N` that contains `u`. Then `U` meets the
striation only inside `Sᵢ`, and every other strip is anticomplete to `U`. -/
theorem component_confined_to_strip [Finite V]
    (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (M N X : Set V) (hL : IsStriation G S T)
    (hpart : M ∪ N = (striationVertices S T)ᶜ)
    (hres : ResolvesStriation G S T X)
    (hattLocal : ∀ F : Set V, IsComponent G M F →
      LocalForStriation G S T (attachments G F (striationVertices S T)))
    (i : Fin m) (u : V) (huS : u ∈ stripVertices (S i))
    (U : Set V) (hU : IsComponent G ((X ∪ N)ᶜ) U) (huU : u ∈ U) :
    (U ∩ striationVertices S T ⊆ stripVertices (S i)) ∧
      ∀ k : Fin m, k ≠ i → G.IsAntiCompleteBetween (stripVertices (S k)) U := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨-, -, -, -, -, -, -, -, -, hSanti, -⟩ := hL
  let W : Set V := (X ∪ N)ᶜ
  let Good : V → Prop := fun v =>
    v ∈ stripVertices (S i) ∨
      ∃ F : Set V, IsComponent G M F ∧ v ∈ F ∧
        ∃ a ∈ attachments G F (striationVertices S T),
          a ∈ stripVertices (S i) ∧ a ∉ X
  have memM_of_offL : ∀ {v : V}, v ∈ W → v ∉ striationVertices S T → v ∈ M := by
    intro v hvW hvL
    have hvMN : v ∈ M ∪ N := by rw [hpart]; exact hvL
    rcases hvMN with hvM | hvN
    · exact hvM
    · exact absurd hvN (fun h => hvW (Or.inr h))
  have step : ∀ {x y : V}, x ∈ W → y ∈ W → G.Adj x y → Good x → Good y := by
    intro x y hxW hyW hxy hxGood
    have hxnotX : x ∉ X := fun h => hxW (Or.inl h)
    have hynotX : y ∉ X := fun h => hyW (Or.inl h)
    rcases hxGood with hxS | ⟨F, hF, hxF, a, haatt, haS, hanX⟩
    · by_cases hyL : y ∈ striationVertices S T
      · rcases hyL with hySs | hyTs
        · obtain ⟨k, hySk⟩ := Set.mem_iUnion.mp hySs
          by_cases hki : k = i
          · exact Or.inl (hki ▸ hySk)
          · exfalso
            rcases lt_trichotomy k i with hki' | hki' | hik'
            · exact hSanti k i hki' hySk hxS hxy.symm
            · exact hki hki'
            · exact hSanti i k hik' hxS hySk hxy
        · exfalso
          rcases hres.2.2 x (Set.mem_iUnion.mpr ⟨i, hxS⟩) y hyTs hxy with h | h
          · exact hxnotX h
          · exact hynotX h
      · have hyM := memM_of_offL hyW hyL
        obtain ⟨F, hF, hyF⟩ := exists_isComponent_mem G M hyM
        exact Or.inr ⟨F, hF, hyF, x,
          ⟨Or.inl (Set.mem_iUnion.mpr ⟨i, hxS⟩), y, hyF, hxy⟩, hxS, hxnotX⟩
    · by_cases hyL : y ∈ striationVertices S T
      · have hyatt : y ∈ attachments G F (striationVertices S T) :=
          ⟨hyL, x, hxF, hxy.symm⟩
        rcases hyL with hySs | hyTs
        · obtain ⟨k, hySk⟩ := Set.mem_iUnion.mp hySs
          have hki := (hattLocal F hF).1 i k
            ⟨a, haatt, haS⟩ ⟨y, hyatt, hySk⟩
          exact Or.inl (hki ▸ hySk)
        · exfalso
          have hay : G.Adj a y := (hattLocal F hF).2.2
            ⟨haatt, Set.mem_iUnion.mpr ⟨i, haS⟩⟩ ⟨hyatt, hyTs⟩
          rcases hres.2.2 a (Set.mem_iUnion.mpr ⟨i, haS⟩) y hyTs hay with h | h
          · exact hanX h
          · exact hynotX h
      · have hyM := memM_of_offL hyW hyL
        have hyF := component_add_adjacent hF hxF hyM hxy
        exact Or.inr ⟨F, hF, hyF, a, haatt, haS, hanX⟩
  have preserve : ∀ {x y : ↥U}, (G.induce U).Reachable x y → Good x.1 → Good y.1 := by
    intro x y hr hx
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hx
    | @cons x y z hadj w ih =>
        apply ih
        exact step (hU.1 x.2) (hU.1 y.2) hadj hx
  have hUGood : ∀ v ∈ U, Good v := by
    intro v hvU
    exact preserve (hU.2.1 ⟨u, huU⟩ ⟨v, hvU⟩) (Or.inl huS)
  constructor
  · rintro v ⟨hvU, hvL⟩
    rcases hUGood v hvU with hvS | ⟨F, hF, hvF, a, haatt, haS, hanX⟩
    · exact hvS
    · exact False.elim ((hpart ▸ (Set.mem_union_left N (hF.1 hvF))) hvL)
  · intro k hki y hySk v hvU hyv
    rcases hUGood v hvU with hvS | ⟨F, hF, hvF, a, haatt, haS, hanX⟩
    · rcases lt_trichotomy k i with h | h | h
      · exact hSanti k i h hySk hvS hyv
      · exact hki h
      · exact hSanti i k h hvS hySk hyv.symm
    · have hyatt : y ∈ attachments G F (striationVertices S T) :=
        ⟨Or.inl (Set.mem_iUnion.mpr ⟨k, hySk⟩), v, hvF, hyv⟩
      have hik := (hattLocal F hF).1 i k
        ⟨a, haatt, haS⟩ ⟨y, hyatt, hySk⟩
      exact hki hik.symm

omit [Fintype V] [DecidableEq V] in
/-- A connected set containing a vertex in `A` and a vertex outside `A` has an edge crossing `A`. -/
private theorem connected_crossing_edge {G : SimpleGraph V} {P A : Set V}
    (hP : ConnectedSet G P) {u v : V} (huP : u ∈ P) (huA : u ∈ A)
    (hvP : v ∈ P) (hvA : v ∉ A) :
    ∃ x ∈ P, x ∈ A ∧ ∃ y ∈ P, y ∉ A ∧ G.Adj x y := by
  by_contra hno
  push Not at hno
  have preserve : ∀ {x y : ↥P}, (G.induce P).Reachable x y → x.1 ∈ A → y.1 ∈ A := by
    intro x y hr hxA
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact hxA
    | @cons x y z hadj w ih =>
        apply ih
        by_contra hyA
        exact hno x.1 x.2 hxA y.1 y.2 hyA hadj
  exact hvA (preserve (hP ⟨u, huP⟩ ⟨v, hvP⟩) huA)

omit [DecidableEq V] [Fintype V] in
/-- A vertex `q` in another strip resolved by `X` lies outside `U ∪ N₁ ∪ X'` and belongs to `X`. -/
private theorem exists_witness_in_other_strip {G : SimpleGraph V} {m n : ℕ}
    {S : Fin m → Set V × Set V × Set V} {T : Fin n → Set V × Set V × Set V}
    {N N₁ U : Set V} (hL : IsStriation G S T) (hNsub : N ⊆ (striationVertices S T)ᶜ)
    (hN₁N : N₁ ⊆ N) (hres : ResolvesStriation G S T (verticesCompleteTo G N₁))
    (i : Fin m) (hconf : U ∩ striationVertices S T ⊆ stripVertices (S i))
    (hanti : ∀ k : Fin m, k ≠ i → G.IsAntiCompleteBetween (stripVertices (S k)) U) :
    ∃ q ∈ (U ∪ N₁ ∪ {x : V | x ∈ verticesCompleteTo G N₁ ∧ ∃ y ∈ U, G.Adj x y})ᶜ,
      q ∈ verticesCompleteTo G N₁ := by
  obtain ⟨hSstrip, -, hSdisj, -, -, -, -, hm, -⟩ := hL
  obtain ⟨k, hki⟩ : ∃ k : Fin m, k ≠ i := by
    by_cases hi : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hi]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hi⟩
  obtain ⟨P, hP⟩ := exists_rung_of_isStrip (hSstrip k)
  obtain ⟨q, hqP, hqX⟩ := hres.2.1 k P hP
  have hqSk : q ∈ stripVertices (S k) := (rung_connected_subset hP).2 hqP
  have hqL : q ∈ striationVertices S T := Or.inl (Set.mem_iUnion.mpr ⟨k, hqSk⟩)
  have hqNotU : q ∉ U := fun hqU => Set.disjoint_left.mp (hSdisj k i hki) hqSk (hconf ⟨hqU, hqL⟩)
  have hqNotN₁ : q ∉ N₁ := fun hqN => hNsub (hN₁N hqN) hqL
  have hqNotX' : q ∉ {x : V | x ∈ verticesCompleteTo G N₁ ∧ ∃ y ∈ U, G.Adj x y} :=
    fun ⟨_, y, hyU, hqy⟩ => hanti k hki hqSk hyU hqy
  exact ⟨q, fun h => h.elim (fun h => h.elim hqNotU hqNotN₁) hqNotX', hqX⟩

omit [DecidableEq V] [Fintype V] in
/-- Let `(S, T)` be a striation, let `N` lie off it, and let `N₁` be an anticomponent of `N` whose
complete vertices resolve the striation. Let `u` be a vertex of `Sᵢ` that is not complete to `N₁`,
and let `U` be the component of the complement of the union of `N` and the vertices complete to `N₁`
that contains `u`. If `U` meets the striation only inside `Sᵢ` and every other strip is anticomplete
to `U`, then `G` admits a loose skew partition. -/
theorem admitsLooseSkewPartition_of_confined_component [Finite V]
    (G : SimpleGraph V) {m n : ℕ}
    (S : Fin m → Set V × Set V × Set V) (T : Fin n → Set V × Set V × Set V)
    (N N₁ : Set V) (hL : IsStriation G S T)
    (hNsub : N ⊆ (striationVertices S T)ᶜ)
    (hN₁ : IsComponent Gᶜ N N₁) (f : V) (hfN₁ : f ∈ N₁)
    (hres : ResolvesStriation G S T (verticesCompleteTo G N₁))
    (i : Fin m) (u : V) (huS : u ∈ stripVertices (S i))
    (U : Set V)
    (hU : IsComponent G ((verticesCompleteTo G N₁ ∪ N)ᶜ) U) (huU : u ∈ U)
    (hconf : U ∩ striationVertices S T ⊆ stripVertices (S i))
    (hanti : ∀ k : Fin m, k ≠ i → G.IsAntiCompleteBetween (stripVertices (S k)) U) :
    AdmitsLooseSkewPartition G := by
  classical
  have := Fintype.ofFinite V
  let X := verticesCompleteTo G N₁
  let X' : Set V := {x : V | x ∈ X ∧ ∃ y ∈ U, G.Adj x y}
  let V' : Set V := (U ∪ N₁ ∪ X')ᶜ
  let A : Set V := U ∪ V'
  let B : Set V := N₁ ∪ X'
  have hN₁ne : N₁.Nonempty := ⟨f, hfN₁⟩
  have hN₁N : N₁ ⊆ N := hN₁.1
  have hUsubW : U ⊆ (X ∪ N)ᶜ := hU.1
  have hNcover : N ⊆ N₁ ∪ X := by
    intro x hxN
    by_cases hxN₁ : x ∈ N₁
    · exact Or.inl hxN₁
    · exact Or.inr (vertexComplete_of_notMem_anticomponent hN₁ hxN hxN₁)
  have hX'ne : X'.Nonempty := by
    obtain ⟨P, hP, huP⟩ := exists_rung_mem_of_isStrip (hL.1 i) huS
    obtain ⟨x, hxP, hxX⟩ := hres.2.1 i P hP
    have hPdata := rung_connected_subset hP
    obtain ⟨a, haP, haU, b, hbP, hbNotU, hab⟩ :=
      connected_crossing_edge hPdata.1 huP huU hxP (fun hxU => hUsubW hxU (Or.inl hxX))
    have hbNotN : b ∉ N := fun hbN => hNsub hbN (Or.inl (Set.mem_iUnion.mpr ⟨i, hPdata.2 hbP⟩))
    have hbX : b ∈ X := by
      by_contra hbX
      exact hbNotU (component_add_adjacent hU haU (fun h => h.elim hbX hbNotN) hab)
    exact ⟨b, hbX, a, haU, hab.symm⟩
  obtain ⟨q₀, hq₀V, hq₀X⟩ := exists_witness_in_other_strip hL hNsub hN₁N hres i hconf hanti
  have hAUB : A ∪ B = Set.univ := Set.eq_univ_of_forall fun x => by
    by_cases hxU : x ∈ U
    · exact Or.inl (Or.inl hxU)
    by_cases hxN : x ∈ N₁
    · exact Or.inr (Or.inl hxN)
    by_cases hxX : x ∈ X'
    · exact Or.inr (Or.inr hxX)
    · exact Or.inl (Or.inr fun h => h.elim (fun h => h.elim hxU hxN) hxX)
  have hABdisj : Disjoint A B := Set.disjoint_left.mpr (by
    rintro x (hxU | hxV) (hxN | hxX)
    · exact hUsubW hxU (Or.inr (hN₁N hxN))
    · exact hUsubW hxU (Or.inl hxX.1)
    · exact hxV (Or.inl (Or.inr hxN))
    · exact hxV (Or.inr hxX))
  have hUantiV : G.IsAntiCompleteBetween U V' := by
    intro x hxU y hyV hxy
    by_cases hyW : y ∈ (X ∪ N)ᶜ
    · exact hyV (Or.inl (Or.inl (component_add_adjacent hU hxU hyW hxy)))
    · have hyXN : y ∈ X ∪ N := by_contra fun h => hyW h
      rcases hyXN with hyX | hyN
      · exact hyV (Or.inr ⟨hyX, x, hxU, hxy.symm⟩)
      · rcases hNcover hyN with hyN₁ | hyX
        · exact hyV (Or.inl (Or.inr hyN₁))
        · exact hyV (Or.inr ⟨hyX, x, hxU, hxy.symm⟩)
  have hAncon : ¬ ConnectedSet G A :=
    not_connectedSet_of_anticomplete_split rfl ⟨u, huU⟩ ⟨q₀, hq₀V⟩
      (Set.disjoint_left.mpr fun _ hxU hxV => hxV (Or.inl (Or.inl hxU))) hUantiV
  have hantiC : Gᶜ.IsAntiCompleteBetween N₁ X' := fun x hxN y hyX hxy =>
    ((SimpleGraph.compl_adj G x y).mp hxy).2 (hyX.1 x hxN).symm
  have hBnacon : ¬ AnticonnectedSet G B :=
    not_connectedSet_of_anticomplete_split rfl hN₁ne hX'ne
      (Set.disjoint_left.mpr fun x hxN₁ hxX' => (hxX'.1 x hxN₁).ne rfl) hantiC
  have hskew : IsSkewPartition G A B := ⟨hAUB, hABdisj, hAncon, hBnacon⟩
  have hN₁compB : IsAnticomponent G B N₁ :=
    isComponent_of_split (isComponent_self hN₁.2.1) hN₁ne rfl hantiC
  exact ⟨A, B, hskew, Or.inr ⟨q₀, Or.inr hq₀V, N₁, hN₁compB, hq₀X⟩⟩

end PaperLib.PerfectGraph
