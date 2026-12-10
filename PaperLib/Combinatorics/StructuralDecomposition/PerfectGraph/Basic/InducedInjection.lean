/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.DoubleDiamond.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Wheel.Defs
import Mathlib.Tactic.TypeStar

/-!
# Transport along an induced injection

Each class `F₁, …, F₇` forbids induced subgraphs of certain shapes in the graph or its complement.
To see that these classes pass to induced subgraphs, it is enough that each shape travels along an
injective map that preserves and reflects adjacency. This file collects these transports.

## Main definitions

* `inducedImageIso`: the isomorphism onto the image

## Main results

* `isWheel_map`: wheels transport
* `isLongPrism_map`: long prisms transport

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W} {f : W → V}

section
variable (hf : Function.Injective f) (hadj : ∀ a b : W, G'.Adj a b ↔ G.Adj (f a) (f b))
include hf hadj

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. Then `f`
also preserves and reflects adjacency between the complements. -/
theorem compl_adj_iff_of_induced_injection : ∀ a b : W, G'ᶜ.Adj a b ↔ Gᶜ.Adj (f a) (f b) := by
  intro a b
  simp only [SimpleGraph.compl_adj, ne_eq]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (hf he), fun hc => h ((hadj a b).mpr hc)⟩
  · rintro ⟨hne, h⟩
    exact ⟨fun he => hne (by rw [he]), fun hc => h ((hadj a b).mp hc)⟩

/-! ### Lists -/

private theorem isPathList_map (p : List W) : IsPathList G' p ↔ IsPathList G (p.map f) := by
  constructor
  · rintro ⟨hne, hnd, hp⟩
    refine ⟨by simpa using hne, hnd.map hf, ?_⟩
    intro i j hi hj
    simp only [List.getElem_map]
    rw [← hadj]
    exact hp i j (by simpa using hi) (by simpa using hj)
  · rintro ⟨hne, hnd, hp⟩
    refine ⟨by simpa using hne, hnd.of_map, ?_⟩
    intro i j hi hj
    have hh := hp i j (by simpa using hi) (by simpa using hj)
    simp only [List.getElem_map] at hh
    rw [← hadj] at hh
    exact hh

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A list is a
hole in `G'` if and only if its image is a hole in `G`. -/
theorem isHoleList_map (c : List W) : IsHoleList G' c ↔ IsHoleList G (c.map f) := by
  constructor
  · rintro ⟨h4, hnd, hc⟩
    refine ⟨by simpa using h4, hnd.map hf, ?_⟩
    intro i j hi hj
    simp only [List.getElem_map, List.length_map]
    rw [← hadj]
    exact hc i j (by simpa using hi) (by simpa using hj)
  · rintro ⟨h4, hnd, hc⟩
    refine ⟨by simpa using h4, hnd.of_map, ?_⟩
    intro i j hi hj
    have hh := hc i j (by simpa using hi) (by simpa using hj)
    simp only [List.getElem_map, List.length_map] at hh
    rw [← hadj] at hh
    exact hh

omit hadj in
private theorem head?_map_iff (p : List W) (u : W) :
    p.head? = some u ↔ (p.map f).head? = some (f u) := by
  rw [List.head?_map]
  rcases p with _ | ⟨a, t⟩
  · simp
  · simp only [List.head?_cons, Option.map_some, Option.some.injEq]
    exact ⟨fun h => by rw [h], fun h => hf h⟩

omit hadj in
private theorem getLast?_map_iff (p : List W) (v : W) :
    p.getLast? = some v ↔ (p.map f).getLast? = some (f v) := by
  rw [List.getLast?_map]
  rcases h : p.getLast? with _ | a
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun hh => by rw [hh], fun hh => hf hh⟩

private theorem isPathFrom_map (p : List W) (u v : W) :
    IsPathFrom G' p u v ↔ IsPathFrom G (p.map f) (f u) (f v) :=
  and_congr (isPathList_map hf hadj p)
    (and_congr (head?_map_iff hf p u) (getLast?_map_iff hf p v))

/-! ### Completeness -/

omit hf in
private theorem vertexComplete_map (v : W) (Y : Set W) :
    VertexComplete G' v Y ↔ VertexComplete G (f v) (f '' Y) := by
  constructor
  · rintro h u ⟨w, hw, rfl⟩
    exact (hadj v w).mp (h w hw)
  · intro h w hw
    exact (hadj v w).mpr (h (f w) ⟨w, hw, rfl⟩)

omit hf in
private theorem edgeComplete_map (u v : W) (Y : Set W) :
    EdgeComplete G' Y u v ↔ EdgeComplete G (f '' Y) (f u) (f v) := by
  unfold EdgeComplete
  rw [hadj, vertexComplete_map hadj, vertexComplete_map hadj]

/-! ### Connectedness -/

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. Then `f`
restricts to an isomorphism from `G'` induced on `Y` onto `G` induced on `f '' Y`. -/
@[expose] noncomputable def inducedImageIso (Y : Set W) : G'.induce Y ≃g G.induce (f '' Y) := by
  refine ⟨Equiv.ofBijective (fun w => ⟨f w.1, ⟨w.1, w.2, rfl⟩⟩) ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · rintro ⟨v, w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, rfl⟩
  · intro a b
    exact (hadj a.1 b.1).symm

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A set is
connected in `G'` if and only if its image is connected in `G`. -/
theorem connectedSet_map (Y : Set W) :
    ConnectedSet G' Y ↔ ConnectedSet G (f '' Y) := by
  unfold ConnectedSet
  constructor
  · intro h u v
    obtain ⟨u', rfl⟩ := (inducedImageIso hf hadj Y).surjective u
    obtain ⟨v', rfl⟩ := (inducedImageIso hf hadj Y).surjective v
    exact ((h u' v').map (inducedImageIso hf hadj Y).toHom)
  · intro h u v
    have := h ((inducedImageIso hf hadj Y) u) ((inducedImageIso hf hadj Y) v)
    have h2 := this.map (inducedImageIso hf hadj Y).symm.toHom
    simpa using h2

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. A set is
anticonnected in `G'` if and only if its image is anticonnected in `G`. -/
theorem anticonnectedSet_map (Y : Set W) :
    AnticonnectedSet G' Y ↔ AnticonnectedSet G (f '' Y) :=
  connectedSet_map hf (compl_adj_iff_of_induced_injection hf hadj) Y

/-! ### Wheels -/

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. The image of
a wheel is a wheel. -/
theorem isWheel_map {C : List W} {Y : Set W} (h : IsWheel G' C Y) :
    IsWheel G (C.map f) (f '' Y) := by
  obtain ⟨hhole, hlen, hne, hanti, hdisj, a, b, c, d, ha, hb, hc, hd, hab, hcd,
    hac, had, hbc, hbd⟩ := h
  refine ⟨(isHoleList_map hf hadj C).mp hhole, by simpa [holeLength] using hlen, hne.image f,
    (anticonnectedSet_map hf hadj Y).mp hanti, ?_,
    f a, f b, f c, f d, List.mem_map_of_mem ha, List.mem_map_of_mem hb,
    List.mem_map_of_mem hc, List.mem_map_of_mem hd,
    (edgeComplete_map hadj a b Y).mp hab, (edgeComplete_map hadj c d Y).mp hcd,
    fun h => hac (hf h), fun h => had (hf h), fun h => hbc (hf h), fun h => hbd (hf h)⟩
  rintro v hv ⟨w, hw, hwv⟩
  obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
  exact hdisj v' hv' (by rwa [hf hwv] at hw)

omit hf hadj in
/-- A block of a mapped list is a mapped block. -/
private theorem prefix_map_pull {M : List W} {T : List V} (h : T <+: M.map f) :
    ∃ T' : List W, T'.map f = T ∧ T' <+: M := by
  refine ⟨M.take T.length, ?_, List.take_prefix _ _⟩
  rw [List.map_take, ← List.prefix_iff_eq_take.mp h]

private theorem isSegment_map {C : List W} {Y : Set W} {S : List W} (h : IsSegment G' C Y S) :
    IsSegment G (C.map f) (f '' Y) (S.map f) := by
  obtain ⟨⟨hpath, ⟨k, hk⟩, hmem⟩, hmax⟩ := h
  refine ⟨⟨(isPathList_map hf hadj S).mp hpath, ⟨k, ?_⟩, ?_⟩, ?_⟩
  · rw [← List.map_rotate]
    rcases hk with hk | hk
    · exact Or.inl (hk.map f)
    · exact Or.inr (by rw [← List.map_reverse]; exact hk.map f)
  · intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact ⟨List.mem_map_of_mem (hmem w' hw').1,
      (vertexComplete_map hadj w' Y).mp (hmem w' hw').2⟩
  · intro T hT hTblock hTmem hST
    obtain ⟨k', hk'⟩ := hTblock
    -- pull `T` back along `f`
    obtain ⟨T', hT'eq, hT'pre⟩ : ∃ T' : List W, T'.map f = T ∧
        (T' <+: C.rotate k' ∨ T'.reverse <+: C.rotate k') := by
      rcases hk' with hk' | hk'
      · rw [← List.map_rotate] at hk'
        obtain ⟨T', h1, h2⟩ := prefix_map_pull hk'
        exact ⟨T', h1, Or.inl h2⟩
      · rw [← List.map_rotate] at hk'
        obtain ⟨T', h1, h2⟩ := prefix_map_pull hk'
        refine ⟨T'.reverse, by rw [List.map_reverse, h1, List.reverse_reverse], Or.inr ?_⟩
        rwa [List.reverse_reverse]
    subst hT'eq
    have hT'path : IsPathList G' T' := (isPathList_map hf hadj T').mpr hT
    have hT'mem : ∀ w ∈ T', w ∈ C ∧ VertexComplete G' w Y := by
      intro w hw
      obtain ⟨h1, h2⟩ := hTmem (f w) (List.mem_map_of_mem hw)
      obtain ⟨w', hw', hwe⟩ := List.mem_map.mp h1
      exact ⟨by rwa [hf hwe] at hw', (vertexComplete_map hadj w Y).mpr h2⟩
    have hST' : ∀ w ∈ S, w ∈ T' := by
      intro w hw
      obtain ⟨w', hw', hwe⟩ := List.mem_map.mp (hST (f w) (List.mem_map_of_mem hw))
      rwa [hf hwe] at hw'
    intro w hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    exact List.mem_map_of_mem (hmax T' hT'path ⟨k', hT'pre⟩ hT'mem hST' w' hw')

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. The image of
an odd wheel is an odd wheel. -/
theorem isOddWheel_map {C : List W} {Y : Set W} (h : IsOddWheel G' C Y) :
    IsOddWheel G (C.map f) (f '' Y) := by
  obtain ⟨hw, S, hS, hodd⟩ := h
  exact ⟨isWheel_map hf hadj hw, S.map f, isSegment_map hf hadj hS,
    by simpa [pathLength] using hodd⟩

/-! ### Prisms and the double diamond -/

private theorem formPrism_map {a b : Fin 3 → W} {P₁ P₂ P₃ : List W}
    (h : FormPrism G' a b P₁ P₂ P₃) :
    FormPrism G (fun i => f (a i)) (fun i => f (b i)) (P₁.map f) (P₂.map f) (P₃.map f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun i j hij => (hadj _ _).mp (h1 i j hij),
    fun i j hij => (hadj _ _).mp (h2 i j hij),
    fun i j he => h3 i j (hf he),
    (isPathFrom_map hf hadj _ _ _).mp h4, (isPathFrom_map hf hadj _ _ _).mp h5,
    (isPathFrom_map hf hadj _ _ _).mp h6, ?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    rw [← hadj, h7 u' hu' v' hv']
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨by rw [h], by rw [h']⟩
      · exact Or.inr ⟨by rw [h], by rw [h']⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨hf h, hf h'⟩
      · exact Or.inr ⟨hf h, hf h'⟩
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    rw [← hadj, h8 u' hu' v' hv']
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨by rw [h], by rw [h']⟩
      · exact Or.inr ⟨by rw [h], by rw [h']⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨hf h, hf h'⟩
      · exact Or.inr ⟨hf h, hf h'⟩
  · intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := List.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := List.mem_map.mp hv
    rw [← hadj, h9 u' hu' v' hv']
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨by rw [h], by rw [h']⟩
      · exact Or.inr ⟨by rw [h], by rw [h']⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact Or.inl ⟨hf h, hf h'⟩
      · exact Or.inr ⟨hf h, hf h'⟩

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. The image of
a long prism is a long prism. -/
theorem isLongPrism_map {a b : Fin 3 → W} {P₁ P₂ P₃ : List W}
    (h : IsLongPrism G' a b P₁ P₂ P₃) :
    IsLongPrism G (fun i => f (a i)) (fun i => f (b i))
      (P₁.map f) (P₂.map f) (P₃.map f) := by
  refine ⟨formPrism_map hf hadj h.1, ?_⟩
  simpa [pathLength] using h.2

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. The image of
an even prism is an even prism. -/
theorem isEvenPrism_map {a b : Fin 3 → W} {P₁ P₂ P₃ : List W}
    (h : IsEvenPrism G' a b P₁ P₂ P₃) :
    IsEvenPrism G (fun i => f (a i)) (fun i => f (b i))
      (P₁.map f) (P₂.map f) (P₃.map f) := by
  exact ⟨formPrism_map hf hadj h.formPrism, by simpa [pathLength] using h.even₁,
    by simpa [pathLength] using h.even₂, by simpa [pathLength] using h.even₃⟩

/-- Let `f` be an injective map that preserves and reflects adjacency from `G'` to `G`. The image of
a double diamond is a double diamond. -/
theorem isDoubleDiamond_map {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : W}
    (h : IsDoubleDiamond G' a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) :
    IsDoubleDiamond G (f a₁) (f a₂) (f a₃) (f a₄) (f b₁) (f b₂) (f b₃) (f b₄) := by
  obtain ⟨hnd, hA, hB, hAB, hno⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ([a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄].map f).Nodup := hnd.map hf
    simpa using this
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hA
    exact ⟨(hadj _ _).mp h1, (hadj _ _).mp h2, (hadj _ _).mp h3, (hadj _ _).mp h4,
      (hadj _ _).mp h5, fun hc => h6 ((hadj _ _).mpr hc)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    exact ⟨(hadj _ _).mp h1, (hadj _ _).mp h2, (hadj _ _).mp h3, (hadj _ _).mp h4,
      (hadj _ _).mp h5, fun hc => h6 ((hadj _ _).mpr hc)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hAB
    exact ⟨(hadj _ _).mp h1, (hadj _ _).mp h2, (hadj _ _).mp h3, (hadj _ _).mp h4⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := hno
    exact ⟨fun hc => n1 ((hadj _ _).mpr hc), fun hc => n2 ((hadj _ _).mpr hc),
      fun hc => n3 ((hadj _ _).mpr hc), fun hc => n4 ((hadj _ _).mpr hc),
      fun hc => n5 ((hadj _ _).mpr hc), fun hc => n6 ((hadj _ _).mpr hc),
      fun hc => n7 ((hadj _ _).mpr hc), fun hc => n8 ((hadj _ _).mpr hc),
      fun hc => n9 ((hadj _ _).mpr hc), fun hc => n10 ((hadj _ _).mpr hc),
      fun hc => n11 ((hadj _ _).mpr hc), fun hc => n12 ((hadj _ _).mpr hc)⟩

end

end PaperLib.PerfectGraph
