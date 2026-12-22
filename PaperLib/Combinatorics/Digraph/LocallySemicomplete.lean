module

public import PaperLib.Combinatorics.Digraph.Dichromatic
public import PaperLib.Combinatorics.Digraph.Semicomplete

/-!
# Vertex/Set Domination, Locally Semicomplete Digraphs, and In-Round Orientations

This module develops reusable combinatorics for neighborhood-hereditary digraph families
(Bang-Jensen 1990; Huang 1992; Aboulker–Aubian–Charbit 2022) on canonical `Digraph V` carriers:

1. **Out-domination, in-domination, and strict domination (`Digraph.OutDominates`,
   `Digraph.StrictlyOutDominates`, `Digraph.InDominates`, `Digraph.StrictlyInDominates`,
   `Digraph.SetOutDominates`, `Digraph.SetStrictlyOutDominates`)**:
   neighborhood inclusion characterizations, converse duality (`outDominates_reverse_iff` /
   `inDominates_reverse_iff`), and subset monotonicity.
2. **Locally $\mathcal{P}$ digraph classes (`Digraph.IsLocallyOutSemicomplete`,
   `Digraph.IsLocallyInSemicomplete`, `Digraph.IsLocallySemicomplete`,
   `Digraph.IsLocallyOutTournament`, `Digraph.IsLocallyInTournament`,
   `Digraph.IsLocallyTournament`, `Digraph.IsLocallyOutTransitive`,
   `Digraph.IsLocallyInTransitive`, `Digraph.IsLocallyTransitive`)**:
   induced-subdigraph heredity, converse duality, and Bang-Jensen's strong-component domination
   lemma (`Digraph.IsLocallyOutSemicomplete.inDominates_of_strong`).
3. **Cyclic intervals, round / in-round / out-round digraphs, and $2$-dicoloring**:
   `Digraph.openCyclicInterval` for a vertex bijection `σ : V ≃ Fin n`, `Digraph.IsInRoundWith`,
   `Digraph.IsOutRoundWith`, `Digraph.IsRoundWith`, `Digraph.IsInRound`, `Digraph.IsOutRound`,
   `Digraph.IsRound`, proof that every in-round oriented digraph is locally out-tournament and
   locally in-acyclic (`Digraph.IsInRoundWith.isLocallyOutTournament_and_inAcyclic`), and proof
   that every in-round oriented digraph admits a `2`-acyclic coloring making `{x} ∪ N^+(x)`
   monochromatic for any prescribed vertex `x`
   (`Digraph.IsInRoundWith.exists_isAcyclicColoring_two`, `Digraph.IsInRound.acyclicColorable_two`,
   `Digraph.IsInRound.chromaticNumber_le_two`).

## Main declarations

- `Digraph.OutDominates`, `Digraph.StrictlyOutDominates`, `Digraph.InDominates`,
  `Digraph.StrictlyInDominates`, `Digraph.SetOutDominates`, `Digraph.SetStrictlyOutDominates`
- `Digraph.IsLocallyOutSemicomplete`, `Digraph.IsLocallyInSemicomplete`,
  `Digraph.IsLocallySemicomplete`, `Digraph.IsLocallyOutTournament`,
  `Digraph.IsLocallyInTournament`, `Digraph.IsLocallyTournament`,
  `Digraph.IsLocallyOutTransitive`, `Digraph.IsLocallyInTransitive`,
  `Digraph.IsLocallyTransitive`
- `Digraph.IsLocallyOutSemicomplete.inDominates_of_strong`
- `Digraph.openCyclicInterval`, `Digraph.IsInRoundWith`, `Digraph.IsOutRoundWith`,
  `Digraph.IsRoundWith`, `Digraph.IsInRound`, `Digraph.IsOutRound`, `Digraph.IsRound`,
  `Digraph.IsInRoundWith.isLocallyOutTournament_and_inAcyclic`,
  `Digraph.IsInRoundWith.exists_isAcyclicColoring_two`,
  `Digraph.IsInRound.acyclicColorable_two`, `Digraph.IsInRound.chromaticNumber_le_two`

## References

* Jing Huang, Ying Ying Ye, *Chordality of locally semicomplete and weakly quasi-transitive
  digraphs*, arXiv:2008.03568 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph
section Domination
variable {V : Type*}

/-- Vertex `x` **out-dominates** `X : Set V` in `D` if `X ⊆ D.outNeighborSet x`. -/
def OutDominates (D : Digraph V) (x : V) (X : Set V) : Prop :=
  X ⊆ D.outNeighborSet x

lemma outDominates_def (D : Digraph V) (x : V) (X : Set V) :
    D.OutDominates x X = (X ⊆ D.outNeighborSet x) := rfl

@[simp, grind =]
theorem outDominates_iff {D : Digraph V} {x : V} {X : Set V} :
    D.OutDominates x X ↔ ∀ y ∈ X, D.Adj x y := .rfl

/-- Vertex `x` **strictly out-dominates** `X : Set V` if
`X ⊆ D.outNeighborSet x \ D.inNeighborSet x`. -/
def StrictlyOutDominates (D : Digraph V) (x : V) (X : Set V) : Prop :=
  X ⊆ D.outNeighborSet x \ D.inNeighborSet x

lemma strictlyOutDominates_def (D : Digraph V) (x : V) (X : Set V) :
    D.StrictlyOutDominates x X = (X ⊆ D.outNeighborSet x \ D.inNeighborSet x) := rfl

@[simp, grind =]
theorem strictlyOutDominates_iff {D : Digraph V} {x : V} {X : Set V} :
    D.StrictlyOutDominates x X ↔ ∀ y ∈ X, D.Adj x y ∧ ¬ D.Adj y x := .rfl

/-- Vertex `x` **in-dominates** `X : Set V` in `D` if `X ⊆ D.inNeighborSet x`. -/
def InDominates (D : Digraph V) (x : V) (X : Set V) : Prop :=
  X ⊆ D.inNeighborSet x

lemma inDominates_def (D : Digraph V) (x : V) (X : Set V) :
    D.InDominates x X = (X ⊆ D.inNeighborSet x) := rfl

@[simp, grind =]
theorem inDominates_iff {D : Digraph V} {x : V} {X : Set V} :
    D.InDominates x X ↔ ∀ y ∈ X, D.Adj y x := .rfl

/-- Vertex `x` **strictly in-dominates** `X : Set V` if
`X ⊆ D.inNeighborSet x \ D.outNeighborSet x`. -/
def StrictlyInDominates (D : Digraph V) (x : V) (X : Set V) : Prop :=
  X ⊆ D.inNeighborSet x \ D.outNeighborSet x

lemma strictlyInDominates_def (D : Digraph V) (x : V) (X : Set V) :
    D.StrictlyInDominates x X = (X ⊆ D.inNeighborSet x \ D.outNeighborSet x) := rfl

@[simp, grind =]
theorem strictlyInDominates_iff {D : Digraph V} {x : V} {X : Set V} :
    D.StrictlyInDominates x X ↔ ∀ y ∈ X, D.Adj y x ∧ ¬ D.Adj x y := .rfl

/-- Set `X` **out-dominates** `Y` in `D` if every `x ∈ X` out-dominates `Y`. -/
def SetOutDominates (D : Digraph V) (X Y : Set V) : Prop :=
  ∀ x ∈ X, D.OutDominates x Y

lemma setOutDominates_def (D : Digraph V) (X Y : Set V) :
    D.SetOutDominates X Y = ∀ x ∈ X, D.OutDominates x Y := rfl

/-- Set `X` **strictly out-dominates** `Y` in `D` if every `x ∈ X` strictly out-dominates `Y`. -/
def SetStrictlyOutDominates (D : Digraph V) (X Y : Set V) : Prop :=
  ∀ x ∈ X, D.StrictlyOutDominates x Y

lemma setStrictlyOutDominates_def (D : Digraph V) (X Y : Set V) :
    D.SetStrictlyOutDominates X Y = ∀ x ∈ X, D.StrictlyOutDominates x Y := rfl

theorem outDominates_reverse_iff {D : Digraph V} {x : V} {X : Set V} :
    D.reverse.OutDominates x X ↔ D.InDominates x X := .rfl

theorem strictlyOutDominates_reverse_iff {D : Digraph V} {x : V} {X : Set V} :
    D.reverse.StrictlyOutDominates x X ↔ D.StrictlyInDominates x X := .rfl

end Domination

section LocalClasses
variable {V : Type*}

/-- A digraph `D` is **locally out-semicomplete** if for every vertex `x`, `D.outNeighborSet x`
induces a semicomplete subdigraph. -/
def IsLocallyOutSemicomplete (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.outNeighborSet x)).IsSemicomplete

lemma isLocallyOutSemicomplete_def (D : Digraph V) :
    D.IsLocallyOutSemicomplete = ∀ x : V, (D.induce (D.outNeighborSet x)).IsSemicomplete := rfl

/-- A digraph `D` is **locally in-semicomplete** if for every vertex `x`, `D.inNeighborSet x`
induces a semicomplete subdigraph. -/
def IsLocallyInSemicomplete (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.inNeighborSet x)).IsSemicomplete

lemma isLocallyInSemicomplete_def (D : Digraph V) :
    D.IsLocallyInSemicomplete = ∀ x : V, (D.induce (D.inNeighborSet x)).IsSemicomplete := rfl

/-- A digraph `D` is **locally semicomplete** (Bang-Jensen 1990) if it is both locally
out-semicomplete and locally in-semicomplete. -/
def IsLocallySemicomplete (D : Digraph V) : Prop :=
  D.IsLocallyOutSemicomplete ∧ D.IsLocallyInSemicomplete

lemma isLocallySemicomplete_def (D : Digraph V) :
    D.IsLocallySemicomplete = (D.IsLocallyOutSemicomplete ∧ D.IsLocallyInSemicomplete) := rfl

/-- A digraph `D` is **locally out-tournament** if every out-neighborhood induces a tournament. -/
def IsLocallyOutTournament (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.outNeighborSet x)).IsTournament

lemma isLocallyOutTournament_def (D : Digraph V) :
    D.IsLocallyOutTournament = ∀ x : V, (D.induce (D.outNeighborSet x)).IsTournament := rfl

/-- A digraph `D` is **locally in-tournament** if every in-neighborhood induces a tournament. -/
def IsLocallyInTournament (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.inNeighborSet x)).IsTournament

lemma isLocallyInTournament_def (D : Digraph V) :
    D.IsLocallyInTournament = ∀ x : V, (D.induce (D.inNeighborSet x)).IsTournament := rfl

/-- A digraph `D` is **locally tournament** if every out- and in-neighborhood induces a
tournament. -/
def IsLocallyTournament (D : Digraph V) : Prop :=
  D.IsLocallyOutTournament ∧ D.IsLocallyInTournament

lemma isLocallyTournament_def (D : Digraph V) :
    D.IsLocallyTournament = (D.IsLocallyOutTournament ∧ D.IsLocallyInTournament) := rfl

/-- A digraph `D` is **locally out-transitive** if every out-neighborhood induces an acyclic
tournament. -/
def IsLocallyOutTransitive (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.outNeighborSet x)).IsTournament ∧
    (D.induce (D.outNeighborSet x)).IsAcyclic

lemma isLocallyOutTransitive_def (D : Digraph V) :
    D.IsLocallyOutTransitive = ∀ x : V,
      (D.induce (D.outNeighborSet x)).IsTournament ∧
      (D.induce (D.outNeighborSet x)).IsAcyclic := rfl

/-- A digraph `D` is **locally in-transitive** if every in-neighborhood induces an acyclic
tournament. -/
def IsLocallyInTransitive (D : Digraph V) : Prop :=
  ∀ x : V, (D.induce (D.inNeighborSet x)).IsTournament ∧
    (D.induce (D.inNeighborSet x)).IsAcyclic

lemma isLocallyInTransitive_def (D : Digraph V) :
    D.IsLocallyInTransitive = ∀ x : V,
      (D.induce (D.inNeighborSet x)).IsTournament ∧
      (D.induce (D.inNeighborSet x)).IsAcyclic := rfl

/-- A digraph `D` is **locally transitive** if every out- and in-neighborhood induces an acyclic
tournament. -/
def IsLocallyTransitive (D : Digraph V) : Prop :=
  D.IsLocallyOutTransitive ∧ D.IsLocallyInTransitive

lemma isLocallyTransitive_def (D : Digraph V) :
    D.IsLocallyTransitive = (D.IsLocallyOutTransitive ∧ D.IsLocallyInTransitive) := rfl

/-- Induced subdigraphs of locally out-semicomplete digraphs are locally out-semicomplete. -/
theorem IsLocallyOutSemicomplete.induce {D : Digraph V} (hD : D.IsLocallyOutSemicomplete)
    (S : Set V) : (D.induce S).IsLocallyOutSemicomplete := by
  intro x
  let f : (D.induce S).outNeighborSet x → D.outNeighborSet x.val :=
      fun u ↦ ⟨u.val.val, induce_adj.mp u.property⟩
  have hf_inj : Injective f := by
    intro u v h
    have hval : (f u).val = (f v).val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hval)
  refine ⟨fun u hu ↦ (hD x.val).1 (f u) (by simp only [f, induce_adj] at hu ⊢; exact hu),
    fun u v hne ↦ ?_⟩
  rcases (hD x.val).2 (hf_inj.ne hne) with h1 | h2
  · exact .inl (by simp only [f, induce_adj] at h1 ⊢; exact h1)
  · exact .inr (by simp only [f, induce_adj] at h2 ⊢; exact h2)

/-- Induced subdigraphs of locally out-transitive digraphs are locally out-transitive. -/
theorem IsLocallyOutTransitive.induce {D : Digraph V} (hD : D.IsLocallyOutTransitive)
    (S : Set V) : (D.induce S).IsLocallyOutTransitive := by
  intro x
  let f : (D.induce S).outNeighborSet x → D.outNeighborSet x.val :=
      fun u ↦ ⟨u.val.val, induce_adj.mp u.property⟩
  let hom : ((D.induce S).induce ((D.induce S).outNeighborSet x)).Hom
      (D.induce (D.outNeighborSet x.val)) :=
    ⟨f, fun {a b} hadj ↦ by simp only [f, induce_adj] at hadj ⊢; exact hadj⟩
  have hsemi : IsLocallyOutSemicomplete D := fun y ↦ (hD y).1.isSemicomplete
  refine ⟨isTournament_iff_isSemicomplete_and_isOriented.mpr ⟨hsemi.induce S x, ?_⟩,
    Hom.isAcyclic_of_codomain hom (hD x.val).2⟩
  intro u v huv hvu
  have huv' : (D.induce (D.outNeighborSet x.val)).Adj (f u) (f v) :=
    induce_adj.mpr (by simp only [induce_adj] at huv; exact huv)
  have hvu' : (D.induce (D.outNeighborSet x.val)).Adj (f v) (f u) :=
    induce_adj.mpr (by simp only [induce_adj] at hvu; exact hvu)
  exact (hD x.val).1.isOriented huv' hvu'

/-- **Bang-Jensen's strong-component domination lemma**: if `D` is locally out-semicomplete, `H` is
a vertex subset inducing a strongly connected subdigraph of `D`, and `z ∉ H` sends no arc into `H`
(`∀ h ∈ H, ¬ D.Adj z h`) yet receives at least one arc from `H` (`∃ h₀ ∈ H, D.Adj h₀ z`), then `z`
in-dominates `H` (`∀ h ∈ H, D.Adj h z`). -/
theorem IsLocallyOutSemicomplete.inDominates_of_strong {D : Digraph V}
    (hD : D.IsLocallyOutSemicomplete) {H : Set V} (hH : (D.induce H).IsStronglyConnected)
    {z : V} (hzH : z ∉ H) (hno_out : ∀ h ∈ H, ¬ D.Adj z h) (hin : ∃ h₀ ∈ H, D.Adj h₀ z) :
    D.InDominates z H := by
  obtain ⟨h₀, hh₀H, hh₀z⟩ := hin
  have hstep : ∀ {a b : H}, ReflTransGen (D.induce H).Adj a b → D.Adj a.val z → D.Adj b.val z := by
    intro a b hr haz
    induction hr with
    | refl => exact haz
    | @tail x y _ hxy ih =>
      have hxz : D.Adj x.val z := ih
      have hxyD : D.Adj x.val y.val := induce_adj.mp hxy
      have hyz_ne : y.val ≠ z := fun h ↦ hzH (h ▸ y.property)
      have hne : (⟨y.val, hxyD⟩ : D.outNeighborSet x.val) ≠ ⟨z, hxz⟩ :=
        fun h ↦ hyz_ne (congrArg Subtype.val h)
      rcases (hD x.val).2 hne with hyz | hzy
      · exact induce_adj.mp hyz
      · exact False.elim (hno_out y.val y.property (induce_adj.mp hzy))
  intro h hhH
  exact hstep (hH ⟨h₀, hh₀H⟩ ⟨h, hhH⟩) hh₀z

end LocalClasses

section CyclicAndInRound
variable {V : Type*}

private lemma isAcyclic_of_rank_lt {U : Type*} {H : Digraph U} (rk : U → ℕ)
    (hrk : ∀ ⦃u v : U⦄, H.Adj u v → rk u < rk v) : H.IsAcyclic := by
  intro u hu
  have hlt : ∀ {a b : U}, TransGen H.Adj a b → rk a < rk b := by
    intro a b h; induction h with
    | single hadj => exact hrk hadj
    | tail _ hadj ih => exact lt_trans ih (hrk hadj)
  exact Nat.lt_irrefl _ (hlt hu)

/-- The **open cyclic interval** `]i, j[` in `Fin n`: for `i < j`, indices `k` with `i < k < j`;
for `j < i`, indices `k` with `i < k` or `k < j`; and `∅` for `i = j`. -/
def openCyclicInterval {n : ℕ} (i j : Fin n) : Set (Fin n) :=
  if i < j then {k | i < k ∧ k < j}
  else if j < i then {k | i < k ∨ k < j}
  else ∅

lemma openCyclicInterval_def {n : ℕ} (i j : Fin n) :
    openCyclicInterval i j =
      if i < j then {k | i < k ∧ k < j}
      else if j < i then {k | i < k ∨ k < j}
      else ∅ := rfl

@[simp]
theorem not_left_mem_openCyclicInterval {n : ℕ} (i j : Fin n) :
    i ∉ openCyclicInterval i j := by
  simp only [openCyclicInterval]
  split_ifs with h1 h2 <;> simp [h1]

@[simp]
theorem not_right_mem_openCyclicInterval {n : ℕ} (i j : Fin n) :
    j ∉ openCyclicInterval i j := by
  simp only [openCyclicInterval]
  split_ifs with h1 h2 <;> simp [h1]

private lemma mem_openCyclicInterval_dichotomy {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    k ∈ openCyclicInterval i j ∨ j ∈ openCyclicInterval i k := by
  simp only [openCyclicInterval]
  have hij_v : i.val ≠ j.val := Fin.val_ne_of_ne hij
  have hik_v : i.val ≠ k.val := Fin.val_ne_of_ne hik
  have hjk_v : j.val ≠ k.val := Fin.val_ne_of_ne hjk
  split_ifs <;> simp only [Set.mem_ofPred, Set.mem_empty_iff_false, Fin.lt_def] at * <;> omega

/-- Cyclic distance from `a` to `b` in `Fin n` (`0` when `a = b`, in `1 .. n - 1` when `a ≠ b`). -/
private def cyclicDist {n : ℕ} (a b : Fin n) : ℕ :=
  if a ≤ b then b.val - a.val else b.val + n - a.val

private lemma cyclicDist_eq_zero_iff {n : ℕ} (a b : Fin n) :
    cyclicDist a b = 0 ↔ a = b := by
  dsimp only [cyclicDist]
  split_ifs with h
  · have hle : a.val ≤ b.val := h
    exact ⟨fun h0 ↦ Fin.ext (by omega), fun heq ↦ by subst heq; omega⟩
  · have hgt : b.val < a.val := not_le.mp h
    have ha := a.isLt
    exact ⟨fun h0 ↦ by omega, fun heq ↦ by subst heq; omega⟩

private lemma mem_openCyclicInterval_of_cyclicDist_lt {n : ℕ} {x u v : Fin n}
    (hx_pos : 0 < cyclicDist x v) (hvu : cyclicDist x v < cyclicDist x u) :
    x ∈ openCyclicInterval u v := by
  have hxv : x ≠ v := fun h ↦ by rw [h, (cyclicDist_eq_zero_iff v v).mpr rfl] at hx_pos; omega
  have hxu : x ≠ u := fun h ↦ by rw [h, (cyclicDist_eq_zero_iff u u).mpr rfl] at hvu; omega
  have huv : u ≠ v := fun h ↦ by rw [h] at hvu; exact Nat.lt_irrefl _ hvu
  dsimp only [cyclicDist] at hx_pos hvu
  simp only [openCyclicInterval]
  have hx_lt := x.isLt; have hu_lt := u.isLt; have hv_lt := v.isLt
  by_cases h1 : x ≤ v <;> by_cases h2 : x ≤ u
  · simp only [h1, h2, ↓reduceIte] at hvu
    have hvu_fin : v < u := Fin.lt_def.mpr (by omega)
    have hnlt : ¬ u < v := not_lt_of_gt hvu_fin
    simp only [hnlt, hvu_fin, ↓reduceIte, Set.mem_ofPred]
    exact .inr (lt_of_le_of_ne h1 hxv)
  · simp only [h1, h2, ↓reduceIte] at hvu
    have hux : u < x := not_le.mp h2
    have huv_fin : u < v := lt_of_lt_of_le hux h1
    simp only [huv_fin, ↓reduceIte, Set.mem_ofPred]
    exact ⟨hux, lt_of_le_of_ne h1 hxv⟩
  · simp only [h1, h2, ↓reduceIte] at hvu
    omega
  · simp only [h1, h2, ↓reduceIte] at hvu
    have hvu_fin : v < u := Fin.lt_def.mpr (by omega)
    have hnlt : ¬ u < v := not_lt_of_gt hvu_fin
    simp only [hnlt, hvu_fin, ↓reduceIte, Set.mem_ofPred]
    exact .inl (not_le.mp h2)

private lemma mem_openCyclicInterval_of_cyclicDist_between {n : ℕ} {x y u : Fin n}
    (h0u : 0 < cyclicDist x u) (huy : cyclicDist x u < cyclicDist x y) :
    u ∈ openCyclicInterval x y := by
  have hxu : x ≠ u := fun h ↦ by rw [h, (cyclicDist_eq_zero_iff u u).mpr rfl] at h0u; omega
  have hxy : x ≠ y := fun h ↦ by rw [h, (cyclicDist_eq_zero_iff y y).mpr rfl] at huy; omega
  have huy_ne : u ≠ y := fun h ↦ by rw [h] at huy; exact Nat.lt_irrefl _ huy
  rcases mem_openCyclicInterval_dichotomy hxy hxu huy_ne.symm with huy_mem | hyu_mem
  · exact huy_mem
  · -- If `y ∈ ]x, u[`, then `cyclicDist x y < cyclicDist x u`, contradiction!
    exfalso
    dsimp only [cyclicDist] at h0u huy
    simp only [openCyclicInterval] at hyu_mem
    have hx_lt := x.isLt; have hu_lt := u.isLt; have hy_lt := y.isLt
    by_cases h1 : x < u
    · simp only [h1, ↓reduceIte, Set.mem_ofPred] at hyu_mem
      have hle_xu : x ≤ u := le_of_lt h1
      have hle_xy : x ≤ y := le_of_lt hyu_mem.1
      simp only [hle_xu, hle_xy, ↓reduceIte] at huy
      have := Fin.lt_def.mp hyu_mem.2; omega
    · have hgt : u < x := lt_of_le_of_ne (not_lt.mp h1) hxu.symm
      simp only [h1, hgt, ↓reduceIte, Set.mem_ofPred] at hyu_mem
      have hnle_xu : ¬ x ≤ u := not_le_of_gt hgt
      rcases hyu_mem with hxy_lt | hyu_lt
      · have hle_xy : x ≤ y := le_of_lt hxy_lt
        simp only [hnle_xu, hle_xy, ↓reduceIte] at huy
        omega
      · have hnle_xy : ¬ x ≤ y := not_le_of_gt (lt_trans hyu_lt hgt)
        simp only [hnle_xu, hnle_xy, ↓reduceIte] at huy
        have := Fin.lt_def.mp hyu_lt; omega

/-- An oriented digraph `D` is **in-round with cyclic ordering `σ : V ≃ Fin n`** if `D` is oriented
and whenever `D.Adj x y` and `σ z ∈ openCyclicInterval (σ x) (σ y)`, one has `D.Adj z y`. -/
def IsInRoundWith {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) : Prop :=
  D.IsOriented ∧
    ∀ ⦃x y z : V⦄, D.Adj x y → σ z ∈ openCyclicInterval (σ x) (σ y) → D.Adj z y

lemma isInRoundWith_def {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) :
    D.IsInRoundWith σ = (D.IsOriented ∧
      ∀ ⦃x y z : V⦄, D.Adj x y → σ z ∈ openCyclicInterval (σ x) (σ y) → D.Adj z y) := rfl

/-- An oriented digraph `D` is **out-round with cyclic ordering `σ : V ≃ Fin n`** if `D` is
oriented and whenever `D.Adj x y` and `σ z ∈ openCyclicInterval (σ x) (σ y)`, one has
`D.Adj x z`. -/
def IsOutRoundWith {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) : Prop :=
  D.IsOriented ∧
    ∀ ⦃x y z : V⦄, D.Adj x y → σ z ∈ openCyclicInterval (σ x) (σ y) → D.Adj x z

lemma isOutRoundWith_def {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) :
    D.IsOutRoundWith σ = (D.IsOriented ∧
      ∀ ⦃x y z : V⦄, D.Adj x y → σ z ∈ openCyclicInterval (σ x) (σ y) → D.Adj x z) := rfl

/-- An oriented digraph `D` is **round with cyclic ordering `σ : V ≃ Fin n`** (Huang 1992) if it is
both in-round and out-round with `σ`. -/
def IsRoundWith {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) : Prop :=
  D.IsInRoundWith σ ∧ D.IsOutRoundWith σ

lemma isRoundWith_def {n : ℕ} (D : Digraph V) (σ : V ≃ Fin n) :
    D.IsRoundWith σ = (D.IsInRoundWith σ ∧ D.IsOutRoundWith σ) := rfl

/-- A finite digraph `D` is **in-round** if it admits an in-round cyclic ordering. -/
def IsInRound (D : Digraph V) : Prop :=
  ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsInRoundWith σ

lemma isInRound_def (D : Digraph V) :
    D.IsInRound = ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsInRoundWith σ := rfl

/-- A finite digraph `D` is **out-round** if it admits an out-round cyclic ordering. -/
def IsOutRound (D : Digraph V) : Prop :=
  ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsOutRoundWith σ

lemma isOutRound_def (D : Digraph V) :
    D.IsOutRound = ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsOutRoundWith σ := rfl

/-- A finite digraph `D` is **round** if it admits a round cyclic ordering. -/
def IsRound (D : Digraph V) : Prop :=
  ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsRoundWith σ

lemma isRound_def (D : Digraph V) :
    D.IsRound = ∃ (n : ℕ) (σ : V ≃ Fin n), D.IsRoundWith σ := rfl

/-- Every in-round oriented digraph `(D, σ)` is locally out-tournament and has acyclic
in-neighborhoods (`∀ x, (D.induce (D.inNeighborSet x)).IsAcyclic`). -/
theorem IsInRoundWith.isLocallyOutTournament_and_inAcyclic {n : ℕ} {D : Digraph V}
    {σ : V ≃ Fin n} (hD : D.IsInRoundWith σ) :
    D.IsLocallyOutTournament ∧ ∀ x : V, (D.induce (D.inNeighborSet x)).IsAcyclic := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [isTournament_iff_isLoopless_and_forall_ne]
    refine ⟨(hD.1.induce _).isLoopless, fun y z hne ↦ ?_⟩
    have hyx : σ x ≠ σ y.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj y.property)
    have hzx : σ x ≠ σ z.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj z.property)
    have hyz : σ y.val ≠ σ z.val := σ.injective.ne fun h ↦ hne (Subtype.ext h)
    refine ⟨fun h ↦ (hD.1.induce _).not_adj_symm h, fun hnot ↦ ?_⟩
    rcases mem_openCyclicInterval_dichotomy hyx hzx hyz with hzy | hyz'
    · exact absurd (induce_adj.mpr (hD.2 y.property hzy)) hnot
    · exact induce_adj.mpr (hD.2 z.property hyz')
  · refine isAcyclic_of_rank_lt (fun u : D.inNeighborSet x ↦ cyclicDist (σ x) (σ u.val)) ?_
    intro u v huv
    have huvD : D.Adj u.val v.val := induce_adj.mp huv
    have hux : D.Adj u.val x := u.property
    have hvx : D.Adj v.val x := v.property
    have hne_vx : σ x ≠ σ v.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj hvx).symm
    have hpos_v : 0 < cyclicDist (σ x) (σ v.val) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne_vx ((cyclicDist_eq_zero_iff _ _).mp h0)
    have hne_uv : cyclicDist (σ x) (σ u.val) ≠ cyclicDist (σ x) (σ v.val) := by
      intro heq
      have hne_s : σ u.val ≠ σ v.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj huvD)
      dsimp only [cyclicDist] at heq
      have := (σ x).isLt; have := (σ u.val).isLt; have := (σ v.val).isLt
      split_ifs at heq with h1 h2 h2
      · exact hne_s (Fin.ext (by omega))
      · have : (σ u.val).val < (σ x).val ∨ (σ v.val).val < (σ x).val := .inr (not_le.mp h2); omega
      · have : (σ u.val).val < (σ x).val := not_le.mp h1; omega
      · exact hne_s (Fin.ext (by omega))
    by_contra hge
    have hlt_vu : cyclicDist (σ x) (σ v.val) < cyclicDist (σ x) (σ u.val) :=
      lt_of_le_of_ne (not_lt.mp hge) hne_uv.symm
    have hx_mem := mem_openCyclicInterval_of_cyclicDist_lt hpos_v hlt_vu
    exact hD.1 (hD.2 huvD hx_mem) hvx

/-- **Strengthened two-dicoloring theorem for in-round oriented graphs**
(Aboulker–Aubian–Charbit 2022): for every in-round oriented digraph `(D, σ)` and every vertex `x`,
there exists a `2`-acyclic coloring `c : V → Fin 2` assigning color `0` to
`{x} ∪ D.outNeighborSet x`. -/
theorem IsInRoundWith.exists_isAcyclicColoring_two {n : ℕ} {D : Digraph V} {σ : V ≃ Fin n}
    (hD : D.IsInRoundWith σ) (x : V) :
    ∃ c : V → Fin 2, D.IsAcyclicColoring c ∧ ∀ z : V, (z = x ∨ D.Adj x z) → c z = 0 := by
  classical
  let _ : Fintype V := Fintype.ofEquiv (Fin n) σ.symm
  let N_out : Finset V := Finset.univ.filter (D.Adj x ·)
  by_cases hN : N_out.Nonempty
  · -- Choose `y ∈ x^+` maximizing `cyclicDist (σ x) (σ y)`.
    obtain ⟨y, hyN, hymax⟩ := N_out.exists_max_image (fun z ↦ cyclicDist (σ x) (σ z)) hN
    have hxy : D.Adj x y := (Finset.mem_filter.mp hyN).2
    let c : V → Fin 2 := fun z ↦
      if cyclicDist (σ x) (σ z) ≤ cyclicDist (σ x) (σ y) then 0 else 1
    refine ⟨c, fun i ↦ ?_, fun z hz ↦ ?_⟩
    · fin_cases i
      · -- Color `0`: every vertex `z` with `c z = 0` and `z ≠ y` belongs to `D.inNeighborSet y`!
        have hsub : ∀ z : c ⁻¹' {(0 : Fin 2)}, z.val = y ∨ D.Adj z.val y := by
          intro z
          have hle : cyclicDist (σ x) (σ z.val) ≤ cyclicDist (σ x) (σ y) := by
            have hcz : c z.val = 0 := z.property
            by_contra hgt; simp [c, hgt] at hcz
          by_cases hzx : z.val = x
          · exact .inr (hzx ▸ hxy)
          · by_cases hzy : z.val = y
            · exact .inl hzy
            · have hpos : 0 < cyclicDist (σ x) (σ z.val) :=
                Nat.pos_of_ne_zero fun h0 ↦
                  hzx (σ.injective ((cyclicDist_eq_zero_iff _ _).mp h0).symm)
              have hlt : cyclicDist (σ x) (σ z.val) < cyclicDist (σ x) (σ y) := by
                refine lt_of_le_of_ne hle fun heq ↦ hzy (σ.injective ?_)
                dsimp only [cyclicDist] at heq
                have := (σ x).isLt; have := (σ z.val).isLt; have := (σ y).isLt
                split_ifs at heq <;> exact Fin.ext (by omega)
              exact .inr (hD.2 hxy (mem_openCyclicInterval_of_cyclicDist_between hpos hlt))
        refine isAcyclic_of_rank_lt
          (fun z : c ⁻¹' {(0 : Fin 2)} ↦
            if z.val = y then n + 1 else cyclicDist (σ y) (σ z.val)) ?_
        intro u v huv
        have huvD : D.Adj u.val v.val := induce_adj.mp huv
        rcases hsub u with huy_eq | huy
        · rcases hsub v with hvy_eq | hvy
          · rw [huy_eq, hvy_eq] at huvD
            exact False.elim (hD.1.isLoopless.not_adj_self y huvD)
          · rw [huy_eq] at huvD
            exact False.elim (hD.1 huvD hvy)
        · rcases hsub v with hvy_eq | hvy
          · have hu_ne : u.val ≠ y := hD.1.isLoopless.ne_of_adj huy
            simp only [hu_ne, hvy_eq, ↓reduceIte]
            dsimp only [cyclicDist]
            have := (σ y).isLt; have := (σ u.val).isLt
            split_ifs <;> omega
          · have hu_ne : u.val ≠ y := hD.1.isLoopless.ne_of_adj huy
            have hv_ne : v.val ≠ y := hD.1.isLoopless.ne_of_adj hvy
            simp only [hu_ne, hv_ne, ↓reduceIte]
            have hne_yv : σ y ≠ σ v.val := σ.injective.ne hv_ne.symm
            have hpos_v : 0 < cyclicDist (σ y) (σ v.val) :=
              Nat.pos_of_ne_zero fun h0 ↦ hne_yv ((cyclicDist_eq_zero_iff _ _).mp h0)
            have hne_d : cyclicDist (σ y) (σ u.val) ≠ cyclicDist (σ y) (σ v.val) := by
              intro heq
              have hne_s : σ u.val ≠ σ v.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj huvD)
              dsimp only [cyclicDist] at heq
              have := (σ y).isLt; have := (σ u.val).isLt; have := (σ v.val).isLt
              split_ifs at heq <;> exact hne_s (Fin.ext (by omega))
            by_contra hge
            have hlt_vu := lt_of_le_of_ne (not_lt.mp hge) hne_d.symm
            exact hD.1 (hD.2 huvD (mem_openCyclicInterval_of_cyclicDist_lt hpos_v hlt_vu)) hvy
      · -- Color `1`: vertices `z` with `cyclicDist (σ x) (σ z) > cyclicDist (σ x) (σ y)`.
        refine isAcyclic_of_rank_lt (fun z : c ⁻¹' {(1 : Fin 2)} ↦ cyclicDist (σ x) (σ z.val)) ?_
        intro u v huv
        have huvD : D.Adj u.val v.val := induce_adj.mp huv
        have hv_gt : cyclicDist (σ x) (σ y) < cyclicDist (σ x) (σ v.val) := by
          have hcv : c v.val = 1 := v.property
          by_contra hle; have hle' := not_lt.mp hle; simp [c, hle'] at hcv
        have hpos_v : 0 < cyclicDist (σ x) (σ v.val) := lt_of_le_of_lt (Nat.zero_le _) hv_gt
        have hne_d : cyclicDist (σ x) (σ u.val) ≠ cyclicDist (σ x) (σ v.val) := by
          intro heq
          have hne_s : σ u.val ≠ σ v.val := σ.injective.ne (hD.1.isLoopless.ne_of_adj huvD)
          dsimp only [cyclicDist] at heq
          have := (σ x).isLt; have := (σ u.val).isLt; have := (σ v.val).isLt
          split_ifs at heq <;> exact hne_s (Fin.ext (by omega))
        by_contra hge
        have hlt_vu := lt_of_le_of_ne (not_lt.mp hge) hne_d.symm
        have hxv : D.Adj x v.val :=
          hD.2 huvD (mem_openCyclicInterval_of_cyclicDist_lt hpos_v hlt_vu)
        have hle_max := hymax v.val (Finset.mem_filter.mpr ⟨Finset.mem_univ v.val, hxv⟩)
        exact not_lt_of_ge hle_max hv_gt
    · rcases hz with rfl | hxz
      · have h0 : cyclicDist (σ z) (σ z) = 0 := (cyclicDist_eq_zero_iff _ _).mpr rfl
        simp only [c, h0, Nat.zero_le, ↓reduceIte]
      · have hle := hymax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hxz⟩)
        simp [c, hle]
  · -- When `N_out = ∅` (`x` is a sink), `D` itself is acyclic, so `fun _ ↦ 0` is `2`-acyclic!
    have hno_out : ∀ v : V, ¬ D.Adj x v := fun v hv ↦
      hN ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    have hacyc : D.IsAcyclic := by
      refine isAcyclic_of_rank_lt
        (fun z : V ↦ if z = x then n + 1 else cyclicDist (σ x) (σ z)) ?_
      intro u v huv
      by_cases hux : u = x
      · exact False.elim (hno_out v (hux ▸ huv))
      · by_cases hvx : v = x
        · simp only [hux, hvx, ↓reduceIte]
          dsimp only [cyclicDist]
          have := (σ x).isLt; have := (σ u).isLt
          split_ifs <;> omega
        · simp only [hux, hvx, ↓reduceIte]
          have hne_xv : σ x ≠ σ v := σ.injective.ne fun h ↦ hvx h.symm
          have hpos_v : 0 < cyclicDist (σ x) (σ v) :=
            Nat.pos_of_ne_zero fun h0 ↦ hne_xv ((cyclicDist_eq_zero_iff _ _).mp h0)
          have hne_d : cyclicDist (σ x) (σ u) ≠ cyclicDist (σ x) (σ v) := by
            intro heq
            have hne_s : σ u ≠ σ v := σ.injective.ne (hD.1.isLoopless.ne_of_adj huv)
            dsimp only [cyclicDist] at heq
            have := (σ x).isLt; have := (σ u).isLt; have := (σ v).isLt
            split_ifs at heq <;> exact hne_s (Fin.ext (by omega))
          by_contra hge
          have hlt_vu := lt_of_le_of_ne (not_lt.mp hge) hne_d.symm
          exact hno_out v (hD.2 huv (mem_openCyclicInterval_of_cyclicDist_lt hpos_v hlt_vu))
    exact ⟨fun _ ↦ 0, fun i ↦ hacyc.induce _, fun _ _ ↦ rfl⟩

/-- Every in-round oriented digraph `(D, σ)` is `2`-acyclically colorable. -/
theorem IsInRoundWith.acyclicColorable_two {n : ℕ} {D : Digraph V} {σ : V ≃ Fin n}
    (hD : D.IsInRoundWith σ) : D.AcyclicColorable 2 := by
  by_cases hEmpty : IsEmpty V
  · exact AcyclicColorable.of_isEmpty D 2
  · obtain ⟨x⟩ := not_isEmpty_iff.mp hEmpty
    obtain ⟨c, hc, -⟩ := hD.exists_isAcyclicColoring_two x
    exact ⟨c, hc⟩

/-- Every in-round digraph is `2`-acyclically colorable. -/
theorem IsInRound.acyclicColorable_two {D : Digraph V} (hD : D.IsInRound) :
    D.AcyclicColorable 2 :=
  let ⟨_, _, hσ⟩ := hD; hσ.acyclicColorable_two

/-- Every in-round digraph has dichromatic number at most `2`. -/
theorem IsInRound.chromaticNumber_le_two {D : Digraph V} (hD : D.IsInRound) :
    D.chromaticNumber ≤ 2 := by
  obtain ⟨n, σ, hσ⟩ := hD
  have : Finite V := Finite.of_equiv (Fin n) σ.symm
  exact (chromaticNumber_le_iff_acyclicColorable hσ.1.isLoopless).mpr hσ.acyclicColorable_two

/-- Concrete witness: `cycTournamentFinThree` is round under `Equiv.refl (Fin 3)`. -/
theorem isRound_cycTournamentFinThree : cycTournamentFinThree.IsRound := by
  refine ⟨3, Equiv.refl (Fin 3), ⟨isTournament_cycTournamentFinThree.isOriented, ?_⟩,
    ⟨isTournament_cycTournamentFinThree.isOriented, ?_⟩⟩
  · intro x y z hxy hz
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all [cycTournamentFinThree_adj, openCyclicInterval]
  · intro x y z hxy hz
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp_all [cycTournamentFinThree_adj, openCyclicInterval]

end CyclicAndInRound
end Digraph
