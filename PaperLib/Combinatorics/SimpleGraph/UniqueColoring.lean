/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Uniquely Colorable Simple Graphs

This module develops the theory of uniquely $k$-colorable and uniquely colorable simple graphs:

1. **Definitions and color-type transfer**: `SimpleGraph.IsUniquelyKColorable` (asserting
   `G.chromaticNumber = k` and uniqueness of `C.colorClasses` over `G.Coloring (Fin k)`),
   `SimpleGraph.IsUniquelyColorable`, full `_def`/`_iff`/dot-notation API, transfer across
   arbitrary finite color types of cardinality `k`, equivalence with uniqueness up to color
   permutations via surjectivity at `G.chromaticNumber = k`, and the empty/edgeless base cases.
2. **Graph isomorphism invariance**: transformation of `C.colorClasses` under precomposition with
   a graph isomorphism `e : G ≃g H` (`SimpleGraph.Iso.colorClasses_comap`), invariance of
   `IsUniquelyKColorable` and `IsUniquelyColorable`, and preservation of individual color classes.
3. **Maximum-independent-set uniqueness criterion**: for a `k`-colorable finite graph on `k * m`
   vertices with independence number bounded by `m` whose `m`-element independent sets all lie in
   the range of `P : Fin k → Set V`, exact determinations `G.chromaticNumber = k` (`1 ≤ m`),
   `G.indepNum = m` (`1 ≤ k`), `C.colorClasses = Set.range P`, and `G.IsUniquelyKColorable k`.
4. **Complete multipartite, equipartite, and complete graphs, and examples**: unique
   colorability of `completeMultipartiteGraph V` (for nonempty, possibly infinite parts),
   chromatic number and unique colorability of `completeEquipartiteGraph r t` (`0 < t`), complete
   graphs `(⊤ : SimpleGraph V)` and complete bipartite graphs `completeBipartiteGraph V W`, and
   concrete examples on `K_3`, `K_{2,2,2}`, and `C_5`.

## Main declarations

* `SimpleGraph.IsUniquelyKColorable`, `SimpleGraph.isUniquelyKColorable_def`,
  `SimpleGraph.isUniquelyKColorable_iff`, `SimpleGraph.IsUniquelyKColorable.chromaticNumber_eq`,
  `SimpleGraph.IsUniquelyKColorable.colorable`,
  `SimpleGraph.IsUniquelyKColorable.colorClasses_eq`, `SimpleGraph.IsUniquelyColorable`,
  `SimpleGraph.isUniquelyColorable_def`, `SimpleGraph.isUniquelyColorable_iff`,
  `SimpleGraph.IsUniquelyKColorable.isUniquelyColorable`,
  `SimpleGraph.IsUniquelyColorable.isUniquelyKColorable_of_chromaticNumber_eq`.
* `SimpleGraph.Coloring.colorClasses_recolorOfEmbedding`,
  `SimpleGraph.Coloring.colorClasses_recolorOfEquiv`,
  `SimpleGraph.IsUniquelyKColorable.colorClasses_eq_of_card_eq`,
  `SimpleGraph.isUniquelyKColorable_iff_card_eq`,
  `SimpleGraph.IsUniquelyKColorable.exists_equiv_comp`,
  `SimpleGraph.IsUniquelyKColorable.exists_equiv_comp_of_card_eq`,
  `SimpleGraph.isUniquelyKColorable_iff_exists_equiv_comp`,
  `SimpleGraph.isUniquelyKColorable_zero_iff`, `SimpleGraph.isUniquelyKColorable_bot`.
* `SimpleGraph.Iso.colorClasses_comap`, `SimpleGraph.Iso.isUniquelyKColorable_iff`,
  `SimpleGraph.Iso.isUniquelyColorable_iff`,
  `SimpleGraph.IsUniquelyKColorable.colorClass_mem_colorClasses`,
  `SimpleGraph.colorClasses_eq_image_of_iso`,
  `SimpleGraph.Iso.colorClass_mem_colorClasses_of_isUniquelyKColorable`.
* `SimpleGraph.chromaticNumber_eq_of_indep_card_le`, `SimpleGraph.indepNum_eq_of_indep_card_le`,
  `SimpleGraph.colorClass_mem_range_of_indep_card_le`,
  `SimpleGraph.colorClasses_eq_range_of_indep_card_le`,
  `SimpleGraph.isUniquelyKColorable_of_indep_card_le`.
* `SimpleGraph.completeMultipartiteGraph.colorClasses_eq`,
  `SimpleGraph.completeMultipartiteGraph.isUniquelyKColorable`,
  `SimpleGraph.completeMultipartiteGraph.isUniquelyColorable`,
  `SimpleGraph.completeEquipartiteGraph.chromaticNumber`,
  `SimpleGraph.completeEquipartiteGraph.colorClasses_eq`,
  `SimpleGraph.completeEquipartiteGraph.isUniquelyKColorable`,
  `SimpleGraph.completeEquipartiteGraph.isUniquelyColorable`,
  `SimpleGraph.isUniquelyKColorable_completeGraph`,
  `SimpleGraph.isUniquelyColorable_completeGraph`,
  `SimpleGraph.isUniquelyKColorable_completeBipartiteGraph`.
* `SimpleGraph.isUniquelyKColorable_completeGraph_three`,
  `SimpleGraph.isUniquelyKColorable_completeEquipartiteGraph_three_two`,
  `SimpleGraph.not_isUniquelyKColorable_cycleGraph_five`,
  `SimpleGraph.not_isUniquelyColorable_cycleGraph_five`.

## References

* Milan Bašić, *On uniquely colorable Cayley graphs*, arXiv:2609.03184 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definitions, Basic API, and Color-Type Transfer -/

section UniqueColorableDefs

variable {V : Type*} (G : SimpleGraph V) (k : ℕ)

/-- A simple graph `G` is *uniquely `k`-colorable* if its chromatic number equals `k` and every
proper `k`-coloring `G.Coloring (Fin k)` induces the exact same partition `colorClasses`. -/
def IsUniquelyKColorable : Prop :=
  G.chromaticNumber = k ∧ ∀ C₁ C₂ : G.Coloring (Fin k), C₁.colorClasses = C₂.colorClasses

/-- Definitional unfolding of `SimpleGraph.IsUniquelyKColorable`. -/
theorem isUniquelyKColorable_def :
    G.IsUniquelyKColorable k =
      (G.chromaticNumber = k ∧ ∀ C₁ C₂ : G.Coloring (Fin k), C₁.colorClasses = C₂.colorClasses) :=
  by rfl

variable {G k} in
/-- Equivalence characterization of `SimpleGraph.IsUniquelyKColorable`. -/
theorem isUniquelyKColorable_iff :
    G.IsUniquelyKColorable k ↔
      G.chromaticNumber = k ∧ ∀ C₁ C₂ : G.Coloring (Fin k), C₁.colorClasses = C₂.colorClasses :=
  Iff.rfl

/-- A simple graph `G` is *uniquely colorable* if it is uniquely `k`-colorable for some
`k : ℕ`. -/
def IsUniquelyColorable : Prop :=
  ∃ k : ℕ, G.IsUniquelyKColorable k

/-- Definitional unfolding of `SimpleGraph.IsUniquelyColorable`. -/
theorem isUniquelyColorable_def :
    G.IsUniquelyColorable = ∃ k : ℕ, G.IsUniquelyKColorable k :=
  by rfl

variable {G} in
/-- Equivalence characterization of `SimpleGraph.IsUniquelyColorable`. -/
theorem isUniquelyColorable_iff :
    G.IsUniquelyColorable ↔ ∃ k : ℕ, G.IsUniquelyKColorable k :=
  Iff.rfl

end UniqueColorableDefs

section BasicTransfer

variable {V α β : Type*} {G : SimpleGraph V} {k : ℕ}

/-- A uniquely `k`-colorable graph has chromatic number `k`. -/
theorem IsUniquelyKColorable.chromaticNumber_eq (h : G.IsUniquelyKColorable k) :
    G.chromaticNumber = k :=
  h.1

/-- A uniquely `k`-colorable graph is `k`-colorable. -/
theorem IsUniquelyKColorable.colorable (h : G.IsUniquelyKColorable k) :
    G.Colorable k :=
  chromaticNumber_le_iff_colorable.mp h.1.le

/-- Any two `Fin k`-colorings of a uniquely `k`-colorable graph have the same color classes. -/
theorem IsUniquelyKColorable.colorClasses_eq (h : G.IsUniquelyKColorable k)
    (C₁ C₂ : G.Coloring (Fin k)) : C₁.colorClasses = C₂.colorClasses :=
  h.2 C₁ C₂

/-- A uniquely `k`-colorable graph is uniquely colorable. -/
theorem IsUniquelyKColorable.isUniquelyColorable (h : G.IsUniquelyKColorable k) :
    G.IsUniquelyColorable :=
  ⟨k, h⟩

/-- A uniquely colorable graph with chromatic number `k` is uniquely `k`-colorable. -/
theorem IsUniquelyColorable.isUniquelyKColorable_of_chromaticNumber_eq
    (h : G.IsUniquelyColorable) (hk : G.chromaticNumber = k) :
    G.IsUniquelyKColorable k := by
  obtain ⟨m, hm⟩ := h
  have hmk : m = k := Nat.cast_injective (hm.1.symm.trans hk)
  exact hmk ▸ hm

/-- Recoloring along an embedding of color types preserves the set of color classes. -/
theorem Coloring.colorClasses_recolorOfEmbedding (f : α ↪ β) (C : G.Coloring α) :
    (G.recolorOfEmbedding f C).colorClasses = C.colorClasses := by
  simp only [Coloring.colorClasses]
  congr 1
  ext u v
  exact f.injective.eq_iff

/-- Recoloring along an equivalence of color types preserves the set of color classes. -/
theorem Coloring.colorClasses_recolorOfEquiv (e : α ≃ β) (C : G.Coloring α) :
    (G.recolorOfEquiv e C).colorClasses = C.colorClasses :=
  Coloring.colorClasses_recolorOfEmbedding e.toEmbedding C

/-- Any two colorings of a uniquely `k`-colorable graph using finite color types of cardinality
`k` induce the same color-class partition. -/
theorem IsUniquelyKColorable.colorClasses_eq_of_card_eq (h : G.IsUniquelyKColorable k)
    [Fintype α] [Fintype β] (hα : Fintype.card α = k) (hβ : Fintype.card β = k)
    (C₁ : G.Coloring α) (C₂ : G.Coloring β) :
    C₁.colorClasses = C₂.colorClasses := by
  have h1 : C₁.colorClasses = (G.recolorOfEquiv (Fintype.equivFinOfCardEq hα) C₁).colorClasses :=
    (Coloring.colorClasses_recolorOfEquiv _ C₁).symm
  have h2 : C₂.colorClasses = (G.recolorOfEquiv (Fintype.equivFinOfCardEq hβ) C₂).colorClasses :=
    (Coloring.colorClasses_recolorOfEquiv _ C₂).symm
  rw [h1, h2]
  exact h.colorClasses_eq _ _

/-- Unique `k`-colorability characterized via colorings into an arbitrary finite type `α` of
cardinality `k`. -/
theorem isUniquelyKColorable_iff_card_eq [Fintype α] (hα : Fintype.card α = k) :
    G.IsUniquelyKColorable k ↔
      G.chromaticNumber = k ∧ ∀ C₁ C₂ : G.Coloring α, C₁.colorClasses = C₂.colorClasses := by
  refine ⟨fun h ↦ ⟨h.1, fun C₁ C₂ ↦ h.colorClasses_eq_of_card_eq hα hα C₁ C₂⟩, ?_⟩
  rintro ⟨hchi, hcls⟩
  refine ⟨hchi, fun C₁ C₂ ↦ ?_⟩
  let e : Fin k ≃ α := (Fintype.equivFinOfCardEq hα).symm
  rw [← Coloring.colorClasses_recolorOfEquiv e C₁, ← Coloring.colorClasses_recolorOfEquiv e C₂]
  exact hcls _ _

/-- Any two colorings of a uniquely `k`-colorable graph using finite color types of cardinality
`k` differ by a bijection between the color types. -/
theorem IsUniquelyKColorable.exists_equiv_comp_of_card_eq (h : G.IsUniquelyKColorable k)
    [Fintype α] [Fintype β] (hα : Fintype.card α = k) (hβ : Fintype.card β = k)
    (C₁ : G.Coloring α) (C₂ : G.Coloring β) :
    ∃ π : β ≃ α, ∀ v : V, C₁ v = π (C₂ v) := by
  classical
  have hcolα : G.Colorable (Fintype.card α) := hα ▸ h.colorable
  have hcolβ : G.Colorable (Fintype.card β) := hβ ▸ h.colorable
  have hsurj₁ : Function.Surjective C₁ :=
    (chromaticNumber_eq_card_iff_forall_surjective hcolα).mp
      (h.chromaticNumber_eq.trans (congrArg Nat.cast hα.symm)) C₁
  have hsurj₂ : Function.Surjective C₂ :=
    (chromaticNumber_eq_card_iff_forall_surjective hcolβ).mp
      (h.chromaticNumber_eq.trans (congrArg Nat.cast hβ.symm)) C₂
  have hker : Setoid.ker C₁ = Setoid.ker C₂ :=
    Setoid.classes_inj.mpr (h.colorClasses_eq_of_card_eq hα hβ C₁ C₂)
  have hker_iff : ∀ u v : V, C₁ u = C₁ v ↔ C₂ u = C₂ v := fun u v ↦
    Setoid.ext_iff.mp hker u v
  refine ⟨⟨fun b ↦ C₁ (hsurj₂ b).choose, fun a ↦ C₂ (hsurj₁ a).choose, fun b ↦ ?_, fun a ↦ ?_⟩,
    fun v ↦ ?_⟩
  · have hv₁ : C₁ (hsurj₁ (C₁ (hsurj₂ b).choose)).choose = C₁ (hsurj₂ b).choose :=
      (hsurj₁ _).choose_spec
    exact ((hker_iff _ _).mp hv₁).trans (hsurj₂ b).choose_spec
  · have hu₂ : C₂ (hsurj₂ (C₂ (hsurj₁ a).choose)).choose = C₂ (hsurj₁ a).choose :=
      (hsurj₂ _).choose_spec
    exact ((hker_iff _ _).mpr hu₂).trans (hsurj₁ a).choose_spec
  · exact ((hker_iff _ v).mpr (hsurj₂ (C₂ v)).choose_spec).symm

/-- Any two `Fin k`-colorings of a uniquely `k`-colorable graph differ by a permutation of
`Fin k`. -/
theorem IsUniquelyKColorable.exists_equiv_comp (h : G.IsUniquelyKColorable k)
    (C₁ C₂ : G.Coloring (Fin k)) : ∃ π : Fin k ≃ Fin k, ∀ v : V, C₁ v = π (C₂ v) :=
  h.exists_equiv_comp_of_card_eq (Fintype.card_fin k) (Fintype.card_fin k) C₁ C₂

/-- A graph `G` is uniquely `k`-colorable iff `G.chromaticNumber = k` and any two
`Fin k`-colorings agree up to a permutation of `Fin k`. -/
theorem isUniquelyKColorable_iff_exists_equiv_comp :
    G.IsUniquelyKColorable k ↔
      G.chromaticNumber = k ∧
        ∀ C₁ C₂ : G.Coloring (Fin k), ∃ π : Fin k ≃ Fin k, ∀ v : V, C₁ v = π (C₂ v) := by
  refine ⟨fun h ↦ ⟨h.1, h.exists_equiv_comp⟩, ?_⟩
  rintro ⟨hchi, hperm⟩
  refine ⟨hchi, fun C₁ C₂ ↦ ?_⟩
  obtain ⟨π, hπ⟩ := hperm C₁ C₂
  have hC₁ : C₁ = G.recolorOfEquiv π C₂ := RelHom.ext fun v ↦ hπ v
  rw [hC₁, Coloring.colorClasses_recolorOfEquiv]

/-- A graph is uniquely `0`-colorable iff its vertex type is empty. -/
theorem isUniquelyKColorable_zero_iff : G.IsUniquelyKColorable 0 ↔ IsEmpty V := by
  refine ⟨fun h ↦ (chromaticNumber_eq_zero_iff (G := G)).mp (by simpa using h.1), fun _ ↦ ?_⟩
  refine ⟨by simp, fun C₁ C₂ ↦ ?_⟩
  have hsub : Subsingleton (G.Coloring (Fin 0)) := ⟨fun A B ↦ RelHom.ext fun v ↦ isEmptyElim v⟩
  rw [Subsingleton.elim C₁ C₂]

/-- Every edgeless graph on a nonempty vertex type is uniquely `1`-colorable. -/
theorem isUniquelyKColorable_bot [Nonempty V] : (⊥ : SimpleGraph V).IsUniquelyKColorable 1 := by
  refine ⟨by simpa using chromaticNumber_bot, fun C₁ C₂ ↦ ?_⟩
  have hsub : Subsingleton ((⊥ : SimpleGraph V).Coloring (Fin 1)) :=
    ⟨fun A B ↦ RelHom.ext fun v ↦ Subsingleton.elim (A v) (B v)⟩
  rw [Subsingleton.elim C₁ C₂]

end BasicTransfer

/-! ### 2. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}

/-- Precomposing a coloring of `H` with a graph isomorphism `e : G ≃g H` pulls back every color
class by `e ⁻¹' ·`. -/
theorem Iso.colorClasses_comap (e : G ≃g H) (C : H.Coloring α) :
    (C.comap e.toHom).colorClasses = (fun s : Set W ↦ e ⁻¹' s) '' C.colorClasses := by
  ext s
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨C.colorClass (C (e v)), C.mem_colorClasses, ?_⟩
    ext u
    rfl
  · rintro ⟨t, ⟨w, rfl⟩, rfl⟩
    refine ⟨e.symm w, ?_⟩
    ext u
    simp [Coloring.comap]

private lemma isUniquelyKColorable_of_iso {A B : Type*} {GA : SimpleGraph A}
    {GB : SimpleGraph B} {k : ℕ} (φ : GA ≃g GB) (hGA : GA.IsUniquelyKColorable k) :
    GB.IsUniquelyKColorable k := by
  refine ⟨(chromaticNumber_congr φ).symm.trans hGA.1, fun C₁ C₂ ↦ ?_⟩
  have hcomap := hGA.colorClasses_eq (C₁.comap φ.toHom) (C₂.comap φ.toHom)
  rw [φ.colorClasses_comap C₁, φ.colorClasses_comap C₂] at hcomap
  exact Set.image_injective.mpr (Set.preimage_injective.mpr φ.toEquiv.surjective) hcomap

/-- Graph isomorphisms preserve unique `k`-colorability. -/
theorem Iso.isUniquelyKColorable_iff (e : G ≃g H) :
    G.IsUniquelyKColorable k ↔ H.IsUniquelyKColorable k :=
  ⟨isUniquelyKColorable_of_iso e, isUniquelyKColorable_of_iso e.symm⟩

/-- Graph isomorphisms preserve unique colorability. -/
theorem Iso.isUniquelyColorable_iff (e : G ≃g H) :
    G.IsUniquelyColorable ↔ H.IsUniquelyColorable :=
  exists_congr fun _ ↦ e.isUniquelyKColorable_iff

/-- In a uniquely `k`-colorable graph, every `Fin k`-color class is nonempty and hence belongs to
`C.colorClasses`. -/
theorem IsUniquelyKColorable.colorClass_mem_colorClasses (h : G.IsUniquelyKColorable k)
    (C : G.Coloring (Fin k)) (c : Fin k) : C.colorClass c ∈ C.colorClasses := by
  have hsurj : Function.Surjective C :=
    (chromaticNumber_eq_iff_forall_surjective h.colorable).mp h.1 C
  obtain ⟨v, rfl⟩ := hsurj c
  exact C.mem_colorClasses

/-- For a graph isomorphism `e : G ≃g H` with `G` uniquely `k`-colorable, the color classes of any
`Fin k`-coloring of `H` are the `e`-images of the color classes of any `Fin k`-coloring of `G`. -/
theorem colorClasses_eq_image_of_iso (e : G ≃g H) (h : G.IsUniquelyKColorable k)
    (C₁ : G.Coloring (Fin k)) (C₂ : H.Coloring (Fin k)) :
    C₂.colorClasses = (fun s : Set V ↦ e '' s) '' C₁.colorClasses := by
  have hcomap : C₁.colorClasses = (C₂.comap e.toHom).colorClasses :=
    h.colorClasses_eq C₁ (C₂.comap e.toHom)
  rw [hcomap, e.colorClasses_comap C₂]
  have hsurj : Function.Surjective e := e.toEquiv.surjective
  ext t
  simp only [Set.mem_image]
  constructor
  · intro ht
    refine ⟨e ⁻¹' t, ⟨t, ht, rfl⟩, Set.image_preimage_eq t hsurj⟩
  · rintro ⟨s, ⟨u, hu, rfl⟩, rfl⟩
    rwa [Set.image_preimage_eq u hsurj]

/-- For a graph isomorphism `e : G ≃g H` with `G` uniquely `k`-colorable, the image under `e` of
every `Fin k`-color class of `G` belongs to the color classes of any `Fin k`-coloring of `H`. -/
theorem Iso.colorClass_mem_colorClasses_of_isUniquelyKColorable (e : G ≃g H)
    (h : G.IsUniquelyKColorable k) (C₁ : G.Coloring (Fin k)) (C₂ : H.Coloring (Fin k))
    (c : Fin k) : (e '' C₁.colorClass c) ∈ C₂.colorClasses := by
  rw [colorClasses_eq_image_of_iso e h C₁ C₂]
  exact ⟨C₁.colorClass c, h.colorClass_mem_colorClasses C₁ c, rfl⟩

end IsoInvariance

/-! ### 3. Maximum-Independent-Set Uniqueness Criterion -/

section IndepCriterion

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {k m : ℕ}

private lemma card_filter_color_eq_of_indep_card_le
    (hcard : Fintype.card V = k * m)
    (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m)
    (C : G.Coloring (Fin k)) (c : Fin k) :
    (Finset.univ.filter (fun v : V ↦ C v = c)).card = m := by
  let f : Fin k → Finset V := fun a ↦ Finset.univ.filter (fun v : V ↦ C v = a)
  have hle : ∀ a ∈ (Finset.univ : Finset (Fin k)), (f a).card ≤ m := by
    intro a _
    refine hindep (f a) ?_
    have hcoe : ((f a : Finset V) : Set V) = C.colorClass a := by
      ext v
      simp [f, Coloring.colorClass]
    rw [hcoe]
    exact C.isIndepSet_colorClass a
  have hsum : ∑ a ∈ (Finset.univ : Finset (Fin k)), (f a).card =
      ∑ _a ∈ (Finset.univ : Finset (Fin k)), m := by
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, ← hcard, ← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum c (Finset.mem_univ c)

/-- If `|V| = k * m` with `1 ≤ m`, `G` is `k`-colorable, and every independent set of `G` has size
at most `m`, then `G.chromaticNumber = k`. -/
theorem chromaticNumber_eq_of_indep_card_le (hm : 1 ≤ m) (hcard : Fintype.card V = k * m)
    (hcol : G.Colorable k) (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m) :
    G.chromaticNumber = k := by
  refine le_antisymm hcol.chromaticNumber_le (le_chromaticNumber_iff_colorable.mpr fun n hn ↦ ?_)
  obtain ⟨C⟩ := hn
  let f : Fin n → Finset V := fun c ↦ Finset.univ.filter (fun v : V ↦ C v = c)
  have hle : ∀ c ∈ (Finset.univ : Finset (Fin n)), (f c).card ≤ m := by
    intro c _
    refine hindep (f c) ?_
    have hcoe : ((f c : Finset V) : Set V) = C.colorClass c := by
      ext v
      simp [f, Coloring.colorClass]
    rw [hcoe]
    exact C.isIndepSet_colorClass c
  have hmul : k * m ≤ n * m := by
    calc
      k * m = Fintype.card V := hcard.symm
      _ = ∑ c ∈ (Finset.univ : Finset (Fin n)), (f c).card := by
        rw [← Finset.card_univ]
        exact Finset.card_eq_sum_card_fiberwise (f := C) (s := Finset.univ)
          (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin n)), m := Finset.sum_le_sum hle
      _ = n * m := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right hmul hm

/-- If `|V| = k * m` with `1 ≤ k`, `G` is `k`-colorable, and every independent set of `G` has size
at most `m`, then `G.indepNum = m`. -/
theorem indepNum_eq_of_indep_card_le (hk : 1 ≤ k) (hcard : Fintype.card V = k * m)
    (hcol : G.Colorable k) (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m) :
    G.indepNum = m := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact hindep s hs.isIndepSet
  · obtain ⟨C⟩ := hcol
    let c₀ : Fin k := ⟨0, hk⟩
    let s₀ : Finset V := Finset.univ.filter (fun v : V ↦ C v = c₀)
    have hs₀_card : s₀.card = m := card_filter_color_eq_of_indep_card_le hcard hindep C c₀
    have hs₀_indep : G.IsIndepSet (s₀ : Set V) := by
      have hcoe : ((s₀ : Finset V) : Set V) = C.colorClass c₀ := by
        ext v
        simp [s₀, Coloring.colorClass]
      rw [hcoe]
      exact C.isIndepSet_colorClass c₀
    simpa [hs₀_card] using hs₀_indep.card_le_indepNum

/-- Under the maximum-independent-set uniqueness hypothesis on `k * m` vertices, every color class
`C.colorClass c` of a `Fin k`-coloring belongs to `Set.range P`. -/
theorem colorClass_mem_range_of_indep_card_le (hcard : Fintype.card V = k * m)
    (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m)
    {P : Fin k → Set V}
    (huniq : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card = m → (s : Set V) ∈ Set.range P)
    (C : G.Coloring (Fin k)) (c : Fin k) :
    C.colorClass c ∈ Set.range P := by
  let s : Finset V := Finset.univ.filter (fun v : V ↦ C v = c)
  have hcoe : (s : Set V) = C.colorClass c := by
    ext v
    simp [s, Coloring.colorClass]
  rw [← hcoe]
  exact huniq s (hcoe ▸ C.isIndepSet_colorClass c)
    (card_filter_color_eq_of_indep_card_le hcard hindep C c)

/-- Under the maximum-independent-set uniqueness hypothesis on `k * m` vertices with `1 ≤ m`,
every `Fin k`-coloring has `C.colorClasses = Set.range P`. -/
theorem colorClasses_eq_range_of_indep_card_le (hm : 1 ≤ m) (hcard : Fintype.card V = k * m)
    (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m)
    {P : Fin k → Set V}
    (huniq : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card = m → (s : Set V) ∈ Set.range P)
    (C : G.Coloring (Fin k)) :
    C.colorClasses = Set.range P := by
  have hnonempty : ∀ c : Fin k, (C.colorClass c).Nonempty := by
    intro c
    have hpos : 0 < (Finset.univ.filter (fun v : V ↦ C v = c)).card := by
      rw [card_filter_color_eq_of_indep_card_le hcard hindep C c]
      exact hm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨v, by simpa [Coloring.colorClass] using (Finset.mem_filter.mp hv).2⟩
  have hinj : Function.Injective (fun c : Fin k ↦ C.colorClass c) := by
    intro c₁ c₂ hc
    dsimp only at hc
    obtain ⟨v, hv⟩ := hnonempty c₁
    have hv1 : C v = c₁ := hv
    have hv2 : v ∈ C.colorClass c₂ := hc ▸ hv
    exact hv1.symm.trans hv2
  classical
  let A : Finset (Set V) := Finset.univ.image (fun c : Fin k ↦ C.colorClass c)
  let B : Finset (Set V) := Finset.univ.image P
  have hAB : A ⊆ B := by
    intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨i, hi⟩ := colorClass_mem_range_of_indep_card_le hcard hindep huniq C c
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hcardBA : B.card ≤ A.card := by
    calc
      B.card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
      _ = A.card := ((Finset.card_image_of_injective Finset.univ hinj).trans
        (Finset.card_fin k)).symm
  have hEq : A = B := Finset.eq_of_subset_of_card_le hAB hcardBA
  have hrange : Set.range (fun c : Fin k ↦ C.colorClass c) = Set.range P := by
    have hcoe := congrArg (fun S : Finset (Set V) ↦ (S : Set (Set V))) hEq
    simpa [A, B, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hcoe
  rw [← hrange]
  ext s
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨C v, rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨v, hv⟩ := hnonempty c
    have hCv : C v = c := hv
    exact hCv ▸ C.mem_colorClasses

/-- Maximum-independent-set uniqueness criterion: if `|V| = k * m` (`1 ≤ m`), `G` is
`k`-colorable, every independent set has size `≤ m`, and every `m`-element independent set lies in
the range of `P : Fin k → Set V`, then `G` is uniquely `k`-colorable. -/
theorem isUniquelyKColorable_of_indep_card_le (hm : 1 ≤ m) (hcard : Fintype.card V = k * m)
    (hcol : G.Colorable k) (hindep : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ m)
    (P : Fin k → Set V)
    (huniq : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card = m → (s : Set V) ∈ Set.range P) :
    G.IsUniquelyKColorable k := by
  refine ⟨chromaticNumber_eq_of_indep_card_le hm hcard hcol hindep, fun C₁ C₂ ↦ ?_⟩
  rw [colorClasses_eq_range_of_indep_card_le hm hcard hindep huniq C₁,
    colorClasses_eq_range_of_indep_card_le hm hcard hindep huniq C₂]

end IndepCriterion

/-! ### 4. Complete Multipartite, Equipartite, and Complete Graphs -/

section MultipartiteAndComplete

namespace completeMultipartiteGraph

/-- Every coloring of `completeMultipartiteGraph V` (with nonempty parts `V i`) using
`Fintype.card ι` colors has the parts `{v | v.1 = i}` as its color classes. -/
theorem colorClasses_eq {ι α : Type*} [Fintype ι] (V : ι → Type*) [∀ i, Nonempty (V i)]
    [Fintype α] (hα : Fintype.card α = Fintype.card ι)
    (C : (completeMultipartiteGraph V).Coloring α) :
    C.colorClasses = Set.range fun i : ι ↦ {v : Σ j, V j | v.1 = i} := by
  classical
  let f : ∀ i : ι, V i := fun i ↦ Classical.arbitrary (V i)
  let g : ι → α := fun i ↦ C ⟨i, f i⟩
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hadj : (completeMultipartiteGraph V).Adj ⟨i, f i⟩ ⟨j, f j⟩ := hne
    exact C.valid hadj hij
  have hgbi : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hα.symm⟩
  have hC : ∀ i (x : V i), C ⟨i, x⟩ = g i := by
    intro i x
    obtain ⟨j, hj⟩ := hgbi.surjective (C ⟨i, x⟩)
    by_cases hij : i = j
    · subst hij
      exact hj.symm
    · have hadj : (completeMultipartiteGraph V).Adj ⟨i, x⟩ ⟨j, f j⟩ := hij
      exact False.elim (C.valid hadj hj.symm)
  have hker : ∀ u v : Σ j, V j, C u = C v ↔ u.1 = v.1 := by
    intro ⟨i, x⟩ ⟨j, y⟩
    rw [hC i x, hC j y]
    exact hginj.eq_iff
  ext s
  constructor
  · rintro ⟨⟨i, x⟩, rfl⟩
    refine ⟨i, ?_⟩
    ext ⟨j, y⟩
    exact (hker ⟨j, y⟩ ⟨i, x⟩).symm
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, f i⟩, ?_⟩
    ext ⟨j, y⟩
    exact (hker ⟨j, y⟩ ⟨i, f i⟩).symm

/-- Every complete multipartite graph on finitely many nonempty parts `V i` is uniquely
`Fintype.card ι`-colorable. -/
theorem isUniquelyKColorable {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, Nonempty (V i)] :
    (completeMultipartiteGraph V).IsUniquelyKColorable (Fintype.card ι) := by
  classical
  refine ⟨chromaticNumber V (fun i ↦ Classical.arbitrary (V i)), fun C₁ C₂ ↦ ?_⟩
  rw [colorClasses_eq V (Fintype.card_fin _) C₁, colorClasses_eq V (Fintype.card_fin _) C₂]

/-- Every complete multipartite graph on finitely many nonempty parts is uniquely colorable. -/
theorem isUniquelyColorable {ι : Type*} [Finite ι] (V : ι → Type*) [∀ i, Nonempty (V i)] :
    (completeMultipartiteGraph V).IsUniquelyColorable := by
  cases nonempty_fintype ι
  exact (isUniquelyKColorable V).isUniquelyColorable

end completeMultipartiteGraph

namespace completeEquipartiteGraph

/-- For `0 < t`, the chromatic number of `completeEquipartiteGraph r t` is `r`. -/
theorem chromaticNumber {r t : ℕ} (ht : 0 < t) :
    (completeEquipartiteGraph r t).chromaticNumber = r := by
  have e := completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t)
  rw [chromaticNumber_congr e]
  simpa using SimpleGraph.completeMultipartiteGraph.chromaticNumber
    (Function.const (Fin r) (Fin t)) (fun (_ : Fin r) ↦ (⟨0, ht⟩ : Fin t))

/-- For `0 < t`, every `α`-coloring of `completeEquipartiteGraph r t` with `Fintype.card α = r`
has the fibers `{v | v.1 = i}` as its color classes. -/
theorem colorClasses_eq {r t : ℕ} {α : Type*} (ht : 0 < t) [Fintype α] (hα : Fintype.card α = r)
    (C : (completeEquipartiteGraph r t).Coloring α) :
    C.colorClasses = Set.range fun i : Fin r ↦ {v : Fin r × Fin t | v.1 = i} := by
  let e := completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t)
  let C' : (SimpleGraph.completeMultipartiteGraph (Function.const (Fin r) (Fin t))).Coloring α :=
    C.comap e.symm.toHom
  have hCC' : C'.comap e.toHom = C := RelHom.ext fun v ↦ congrArg C (e.symm_apply_apply v)
  have hne : ∀ i : Fin r, Nonempty (Function.const (Fin r) (Fin t) i) :=
    fun _ ↦ Fin.pos_iff_nonempty.mp ht
  rw [← hCC', e.colorClasses_comap C',
    @SimpleGraph.completeMultipartiteGraph.colorClasses_eq (Fin r) α _
      (Function.const (Fin r) (Fin t)) hne _ (by simpa using hα) C']
  ext s
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, rfl⟩

/-- For `0 < t`, `completeEquipartiteGraph r t` is uniquely `r`-colorable. -/
theorem isUniquelyKColorable {r t : ℕ} (ht : 0 < t) :
    (completeEquipartiteGraph r t).IsUniquelyKColorable r := by
  have e := completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t)
  rw [e.isUniquelyKColorable_iff]
  have hne : ∀ i : Fin r, Nonempty (Function.const (Fin r) (Fin t) i) :=
    fun _ ↦ Fin.pos_iff_nonempty.mp ht
  simpa using @SimpleGraph.completeMultipartiteGraph.isUniquelyKColorable (Fin r) _
    (Function.const (Fin r) (Fin t)) hne

/-- For `0 < t`, `completeEquipartiteGraph r t` is uniquely colorable. -/
theorem isUniquelyColorable {r t : ℕ} (ht : 0 < t) :
    (completeEquipartiteGraph r t).IsUniquelyColorable :=
  (isUniquelyKColorable ht).isUniquelyColorable

end completeEquipartiteGraph

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is uniquely `Fintype.card V`-colorable. -/
theorem isUniquelyKColorable_completeGraph {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).IsUniquelyKColorable (Fintype.card V) := by
  refine ⟨chromaticNumber_top, fun C₁ C₂ ↦ ?_⟩
  have hker : Setoid.ker C₁ = Setoid.ker C₂ := by
    ext u v
    exact C₁.injective_of_top_hom.eq_iff.trans C₂.injective_of_top_hom.eq_iff.symm
  simp [Coloring.colorClasses, hker]

/-- Every finite complete graph `(⊤ : SimpleGraph V)` is uniquely colorable. -/
theorem isUniquelyColorable_completeGraph {V : Type*} [Finite V] :
    (⊤ : SimpleGraph V).IsUniquelyColorable := by
  cases nonempty_fintype V
  exact isUniquelyKColorable_completeGraph.isUniquelyColorable

/-- Every complete bipartite graph `completeBipartiteGraph V W` on nonempty parts `V` and `W` is
uniquely `2`-colorable. -/
theorem isUniquelyKColorable_completeBipartiteGraph {V W : Type*} [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).IsUniquelyKColorable 2 := by
  have hfin2 : ∀ a b c : Fin 2, a ≠ c → b ≠ c → a = b := by decide
  refine ⟨CompleteBipartiteGraph.chromaticNumber, fun C₁ C₂ ↦ ?_⟩
  have hker : ∀ (C : (completeBipartiteGraph V W).Coloring (Fin 2)) (x y : V ⊕ W),
      C x = C y ↔ (x.isRight ↔ y.isRight) := by
    intro C x y
    have hv₀ := Classical.arbitrary V
    have hw₀ := Classical.arbitrary W
    have hadj0 : C (Sum.inl hv₀) ≠ C (Sum.inr hw₀) := C.valid (by simp)
    have hinl : ∀ v : V, C (Sum.inl v) = C (Sum.inl hv₀) := fun v ↦
      hfin2 _ _ _ (C.valid (by simp)) hadj0
    have hinr : ∀ w : W, C (Sum.inr w) = C (Sum.inr hw₀) := fun w ↦
      hfin2 _ _ _ (C.valid (by simp)).symm hadj0.symm
    cases x <;> cases y
    · simp [hinl]
    · simpa [hinl, hinr] using hadj0
    · simpa [hinl, hinr] using hadj0.symm
    · simp [hinr]
  have hset : Setoid.ker C₁ = Setoid.ker C₂ := by
    ext x y
    exact (hker C₁ x y).trans (hker C₂ x y).symm
  simp [Coloring.colorClasses, hset]

end MultipartiteAndComplete

/-! ### 5. Concrete Examples -/

section Benchmarks

/-- The triangle `K_3` (`⊤ : SimpleGraph (Fin 3)`) is uniquely `3`-colorable. -/
theorem isUniquelyKColorable_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).IsUniquelyKColorable 3 := by
  simpa using isUniquelyKColorable_completeGraph (V := Fin 3)

/-- The octahedron graph `K_{2,2,2}` (`completeEquipartiteGraph 3 2`) is uniquely
`3`-colorable. -/
theorem isUniquelyKColorable_completeEquipartiteGraph_three_two :
    (completeEquipartiteGraph 3 2).IsUniquelyKColorable 3 :=
  completeEquipartiteGraph.isUniquelyKColorable (by decide)

private def cycleFiveColoringA : (cycleGraph 5).Coloring (Fin 3) :=
  Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2)
    (by decide)

private def cycleFiveColoringB : (cycleGraph 5).Coloring (Fin 3) :=
  Coloring.mk (fun v ↦ match v with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1)
    (by decide)

/-- The `5`-cycle `cycleGraph 5` is not uniquely `3`-colorable. -/
theorem not_isUniquelyKColorable_cycleGraph_five :
    ¬ (cycleGraph 5).IsUniquelyKColorable 3 := by
  intro h
  have hker : Setoid.ker cycleFiveColoringA = Setoid.ker cycleFiveColoringB :=
    Setoid.classes_inj.mpr (h.colorClasses_eq cycleFiveColoringA cycleFiveColoringB)
  have heq : cycleFiveColoringA 0 = cycleFiveColoringA 2 ↔
      cycleFiveColoringB 0 = cycleFiveColoringB 2 := Setoid.ext_iff.mp hker 0 2
  have hA : cycleFiveColoringA 0 = cycleFiveColoringA 2 := by decide
  have hB : cycleFiveColoringB 0 ≠ cycleFiveColoringB 2 := by decide
  exact hB (heq.mp hA)

/-- The `5`-cycle `cycleGraph 5` is not uniquely colorable. -/
theorem not_isUniquelyColorable_cycleGraph_five :
    ¬ (cycleGraph 5).IsUniquelyColorable := by
  intro h
  have hchi : (cycleGraph 5).chromaticNumber = (3 : ℕ) :=
    chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)
  exact not_isUniquelyKColorable_cycleGraph_five
    (h.isUniquelyKColorable_of_chromaticNumber_eq hchi)

end Benchmarks

end SimpleGraph
