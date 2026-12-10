/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.Connectivity.BranchCycle
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.SmallAttachment.Connectivity.TwoDisjointTracks
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Counting
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Subdivision.Datum.Compose
import Mathlib.Tactic.TypeStar

/-!
# Splitting a vertex and finding two paths

Let `H` have no cut vertex and minimum degree at least two, and let the edges at a vertex `u` be
split into those going to `A` and the others, both nonempty. Split `u` into two adjacent vertices,
one keeping the edges to `A` and the other keeping the rest. Menger's theorem then gives two
disjoint paths from the two halves to two given vertices `v₁` and `v₂`. This file builds the split
graph and reads the two paths back in `H`.

## Main definitions

* `SplitVertexExtra`: the three added vertices

## Main results

* `exists_split_paths`: the two tracks

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- The three vertices added to `H`: the second half of the split vertex, a source and a sink. -/
private inductive SplitVertexExtra
  | uB
  | src
  | snk
  deriving DecidableEq

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The vertices of the divided graph: those of `H` (the vertex `u` itself playing the role of
`u_A`) together with the three added ones. -/
private abbrev SV (W : Type*) : Type _ := W ⊕ SplitVertexExtra

/-- Which vertices of `H` each added vertex is joined to. -/
private def extraAdj (H : SimpleGraph W) (u : W) (A : Set W) (v₁ v₂ : W) : SplitVertexExtra → W
    → Prop
  | SplitVertexExtra.uB, p => p = u ∨ (H.Adj u p ∧ p ∉ A)
  | SplitVertexExtra.src, p => p = u
  | SplitVertexExtra.snk, p => p = v₁ ∨ p = v₂

/-- Adjacency of the divided graph. -/
private def splitAdj (H : SimpleGraph W) (u : W) (A : Set W) (v₁ v₂ : W) : SV W → SV W → Prop
  | Sum.inl p, Sum.inl r => H.Adj p r ∧ (p = u → r ∈ A) ∧ (r = u → p ∈ A)
  | Sum.inl p, Sum.inr k => extraAdj H u A v₁ v₂ k p
  | Sum.inr k, Sum.inl p => extraAdj H u A v₁ v₂ k p
  | Sum.inr k, Sum.inr l =>
      (k = SplitVertexExtra.uB ∧ l = SplitVertexExtra.src) ∨ (k = SplitVertexExtra.src ∧ l =
          SplitVertexExtra.uB)

/-- **The divided graph.**  `H` with `u` divided into `u_A` (the vertex `u` itself, keeping the
edges into `A`) and `u_B` (keeping those into `B`), the two joined by an edge, plus the source
joined to both halves and the sink joined to `v₁` and `v₂`. -/
private def splitGraph (H : SimpleGraph W) (u : W) (A : Set W) (v₁ v₂ : W) : SimpleGraph
    (SV W) where
  Adj := splitAdj H u A v₁ v₂
  symm := by
    refine ⟨?_⟩
    rintro (p | k) (r | l) h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h
    · exact h
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  loopless := by
    constructor
    rintro (p | k) h
    · exact h.1.ne rfl
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact absurd (h1.symm.trans h2) (by decide)

variable {H : SimpleGraph W} {u v₁ v₂ : W} {A : Set W}

omit [Fintype W] [DecidableEq W] in
private theorem adj_inl_inl {p r : W} :
    (splitGraph H u A v₁ v₂).Adj (Sum.inl p) (Sum.inl r) ↔
      (H.Adj p r ∧ (p = u → r ∈ A) ∧ (r = u → p ∈ A)) := Iff.rfl

omit [Fintype W] [DecidableEq W] in
private theorem adj_inl_inr {p : W} {k : SplitVertexExtra} :
    (splitGraph H u A v₁ v₂).Adj (Sum.inl p) (Sum.inr k) ↔
      extraAdj H u A v₁ v₂ k p := Iff.rfl

omit [Fintype W] [DecidableEq W] in
private theorem adj_inr_inl {p : W} {k : SplitVertexExtra} :
    (splitGraph H u A v₁ v₂).Adj (Sum.inr k) (Sum.inl p) ↔
      extraAdj H u A v₁ v₂ k p := Iff.rfl

omit [Fintype W] [DecidableEq W] in
private theorem adj_inr_inr {k l : SplitVertexExtra} :
    (splitGraph H u A v₁ v₂).Adj (Sum.inr k) (Sum.inr l) ↔
      ((k = SplitVertexExtra.uB ∧ l = SplitVertexExtra.src) ∨ (k = SplitVertexExtra.src ∧ l =
          SplitVertexExtra.uB)) := Iff.rfl

omit [Fintype W] [DecidableEq W] in
private theorem extra_ne {k l : SplitVertexExtra} (h : k ≠ l) : (Sum.inr k : SV W) ≠ Sum.inr l := by
  intro hc; exact h (Sum.inr_injective hc)

/-! ### The divided graph has no cutvertex -/

omit [DecidableEq W] [Fintype W] in
/-- Walks of `H` avoiding one vertex lift to the divided graph: an edge at `u` that the
division has moved to `u_B` is replaced by the two-edge detour through `u_B`. -/
private theorem lift_reach
    (hcut : ∀ z : W, ConnectedSet H ({z}ᶜ : Set W))
    {X : Set (SV W)} (w : W)
    (hXinl : ∀ z : W, z ≠ w → (Sum.inl z : SV W) ∈ X)
    (huB : w = u ∨ (Sum.inr SplitVertexExtra.uB : SV W) ∈ X)
    {p r : W} (hp : p ≠ w) (hr : r ≠ w) :
    ReachableIn (splitGraph H u A v₁ v₂) X (Sum.inl p) (Sum.inl r) := by
  classical
  have hne : ∀ z : ↥(({w} : Set W)ᶜ), (z : W) ≠ w := by
    intro z hh
    exact z.2 (Set.mem_singleton_iff.mpr hh)
  have hpm : p ∈ ({w} : Set W)ᶜ := fun hh => hp (Set.mem_singleton_iff.mp hh)
  have hrm : r ∈ ({w} : Set W)ᶜ := fun hh => hr (Set.mem_singleton_iff.mp hh)
  obtain ⟨wk⟩ := hcut w ⟨p, hpm⟩ ⟨r, hrm⟩
  refine reachableIn_of_walk (K := H.induce (({w} : Set W)ᶜ))
    (fun z => (Sum.inl z.val : SV W))
    (fun z => hXinl z.val (hne z)) ?_ wk
  intro z z' hzz'
  have hadj : H.Adj (z : W) (z' : W) := hzz'
  have hzX : (Sum.inl (z : W) : SV W) ∈ X := hXinl _ (hne z)
  have hz'X : (Sum.inl (z' : W) : SV W) ∈ X := hXinl _ (hne z')
  by_cases hzu : (z : W) = u
  · have hz'u : (z' : W) ≠ u := fun hh => hadj.ne (hzu.trans hh.symm)
    by_cases hz'A : (z' : W) ∈ A
    · exact ReachableIn.of_adj hzX hz'X ⟨hadj, fun _ => hz'A, fun hh => absurd hh hz'u⟩
    · have huBX : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X := by
        rcases huB with hwu | hh
        · exact absurd (hzu.trans hwu.symm) (hne z)
        · exact hh
      refine (ReachableIn.of_adj hzX huBX ?_).trans (ReachableIn.of_adj huBX hz'X ?_)
      · exact Or.inl hzu
      · exact Or.inr ⟨hzu ▸ hadj, hz'A⟩
  · by_cases hz'u : (z' : W) = u
    · by_cases hzA : (z : W) ∈ A
      · exact ReachableIn.of_adj hzX hz'X ⟨hadj, fun hh => absurd hh hzu, fun _ => hzA⟩
      · have huBX : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X := by
          rcases huB with hwu | hh
          · exact absurd (hz'u.trans hwu.symm) (hne z')
          · exact hh
        refine (ReachableIn.of_adj hzX huBX ?_).trans (ReachableIn.of_adj huBX hz'X ?_)
        · exact Or.inr ⟨hz'u ▸ hadj.symm, hzA⟩
        · exact Or.inl hz'u
    · exact ReachableIn.of_adj hzX hz'X
        ⟨hadj, fun hh => absurd hh hzu, fun hh => absurd hh hz'u⟩

omit [DecidableEq W] [Fintype W] in
/-- Deleting one of the three added vertices leaves the divided graph connected. -/
private theorem split_nocut_delete_extra [Finite W]
    (hcut : ∀ z : W, ConnectedSet H ({z}ᶜ : Set W))
    (ha : ∃ x, H.Adj u x ∧ x ∈ A) (hb : ∃ x, H.Adj u x ∧ x ∉ A)
    (e : SplitVertexExtra) :
    ∃ α : SV W, ∀ V : SV W, V ≠ Sum.inr e →
      ReachableIn (splitGraph H u A v₁ v₂) ({Sum.inr e}ᶜ : Set (SV W)) V α := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨a₀, ha₀adj, ha₀A⟩ := ha
  obtain ⟨b₀, hb₀adj, hb₀A⟩ := hb
  set Γ := splitGraph H u A v₁ v₂
  set X : Set (SV W) := ({Sum.inr e}ᶜ : Set (SV W))
  have hmemX : ∀ V : SV W, V ≠ Sum.inr e → V ∈ X := fun _ h => h
  have hXinl : ∀ z : W, (Sum.inl z : SV W) ∈ X := fun _ => hmemX _ (by simp)
  have hsrcuB : Γ.Adj (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.uB) :=
    Or.inr ⟨rfl, rfl⟩
  have hsrcu : Γ.Adj (Sum.inr SplitVertexExtra.src) (Sum.inl u) := rfl
  have huuB : Γ.Adj (Sum.inl u) (Sum.inr SplitVertexExtra.uB) := Or.inl rfl
  have hsnk₁ : Γ.Adj (Sum.inr SplitVertexExtra.snk) (Sum.inl v₁) := Or.inl rfl
  have hb₀uB : Γ.Adj (Sum.inl b₀) (Sum.inr SplitVertexExtra.uB) := Or.inr ⟨hb₀adj, hb₀A⟩
  have ha₀u' : Γ.Adj (Sum.inl a₀) (Sum.inl u) :=
    ⟨ha₀adj.symm, fun hh => absurd hh ha₀adj.ne', fun _ => ha₀A⟩
  have step_uB : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X →
      ∀ p : W, ReachableIn Γ X (Sum.inl p) (Sum.inr SplitVertexExtra.uB) := by
    intro huBX p
    by_cases hp : p = u
    · exact hp ▸ ReachableIn.of_adj (hXinl u) huBX huuB
    · exact (lift_reach hcut u (fun z _ => hXinl z) (Or.inl rfl) hp hb₀adj.ne').trans
        (ReachableIn.of_adj (hXinl b₀) huBX hb₀uB)
  match e with
  | SplitVertexExtra.uB =>
    refine ⟨Sum.inl u, ?_⟩
    intro V hV
    have step : ∀ p : W, ReachableIn Γ X (Sum.inl p) (Sum.inl u) := by
      intro p
      by_cases hp : p = u
      · exact hp ▸ ReachableIn.refl (hXinl p)
      · exact (lift_reach hcut u (fun z _ => hXinl z) (Or.inl rfl) hp ha₀adj.ne').trans
          (ReachableIn.of_adj (hXinl a₀) (hXinl u) ha₀u')
    rcases V with p | k
    · exact step p
    · match k with
      | SplitVertexExtra.uB => exact absurd rfl hV
      | SplitVertexExtra.src =>
        exact ReachableIn.of_adj (hmemX _ (extra_ne (by decide))) (hXinl u) hsrcu
      | SplitVertexExtra.snk =>
        exact (ReachableIn.of_adj (hmemX _ (extra_ne (by decide))) (hXinl v₁) hsnk₁).trans
          (step v₁)
  | SplitVertexExtra.src =>
    have huBX : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X := hmemX _ (extra_ne (by decide))
    refine ⟨Sum.inr SplitVertexExtra.uB, ?_⟩
    intro V hV
    rcases V with p | k
    · exact step_uB huBX p
    · match k with
      | SplitVertexExtra.uB => exact ReachableIn.refl huBX
      | SplitVertexExtra.src => exact absurd rfl hV
      | SplitVertexExtra.snk =>
        exact (ReachableIn.of_adj (hmemX _ (extra_ne (by decide))) (hXinl v₁) hsnk₁).trans
          (step_uB huBX v₁)
  | SplitVertexExtra.snk =>
    have huBX : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X := hmemX _ (extra_ne (by decide))
    refine ⟨Sum.inr SplitVertexExtra.uB, ?_⟩
    intro V hV
    rcases V with p | k
    · exact step_uB huBX p
    · match k with
      | SplitVertexExtra.uB => exact ReachableIn.refl huBX
      | SplitVertexExtra.src =>
        exact ReachableIn.of_adj (hmemX _ (extra_ne (by decide))) huBX hsrcuB
      | SplitVertexExtra.snk => exact absurd rfl hV

omit [DecidableEq W] [Fintype W] in
/-- The divided graph has no cutvertex. -/
private theorem split_nocut [Finite W]
    (hcut : ∀ z : W, ConnectedSet H ({z}ᶜ : Set W))
    (hv : v₁ ≠ v₂)
    (ha : ∃ x, H.Adj u x ∧ x ∈ A) (hb : ∃ x, H.Adj u x ∧ x ∉ A) :
    NoCutvertex (splitGraph H u A v₁ v₂) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨b₀, hb₀adj, hb₀A⟩ := hb
  intro Z Pv Rv hPZ hRZ
  set Γ := splitGraph H u A v₁ v₂
  set X : Set (SV W) := ({Z}ᶜ : Set (SV W))
  have hmemX : ∀ V : SV W, V ≠ Z → V ∈ X := fun _ h => h
  suffices hkey : ∃ α : SV W, ∀ V : SV W, V ≠ Z → ReachableIn Γ X V α by
    obtain ⟨α, hk⟩ := hkey
    exact (hk Pv hPZ).trans (hk Rv hRZ).symm
  rcases Z with w | e
  · have hXinl : ∀ z : W, z ≠ w → (Sum.inl z : SV W) ∈ X := fun z hz => hmemX _ (by simpa using hz)
    have huBX : (Sum.inr SplitVertexExtra.uB : SV W) ∈ X := hmemX _ (by simp)
    have hsrcX : (Sum.inr SplitVertexExtra.src : SV W) ∈ X := hmemX _ (by simp)
    have hsrcuB : Γ.Adj (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.uB) :=
      Or.inr ⟨rfl, rfl⟩
    have huuB : Γ.Adj (Sum.inl u) (Sum.inr SplitVertexExtra.uB) := Or.inl rfl
    have hsnk₁ : Γ.Adj (Sum.inr SplitVertexExtra.snk) (Sum.inl v₁) := Or.inl rfl
    have hsnk₂ : Γ.Adj (Sum.inr SplitVertexExtra.snk) (Sum.inl v₂) := Or.inr rfl
    have hb₀uB : Γ.Adj (Sum.inl b₀) (Sum.inr SplitVertexExtra.uB) := Or.inr ⟨hb₀adj, hb₀A⟩
    refine ⟨Sum.inr SplitVertexExtra.uB, ?_⟩
    intro V hV
    have step : ∀ p : W, p ≠ w → ReachableIn Γ X (Sum.inl p) (Sum.inr SplitVertexExtra.uB) := by
      intro p hp
      by_cases hwu : w = u
      · subst hwu
        exact (lift_reach hcut w hXinl (Or.inl rfl) hp hb₀adj.ne').trans
          (ReachableIn.of_adj (hXinl _ hb₀adj.ne') huBX hb₀uB)
      · exact (lift_reach hcut w hXinl (Or.inr huBX) hp (fun hh => hwu hh.symm)).trans
          (ReachableIn.of_adj (hXinl _ (fun hh => hwu hh.symm)) huBX huuB)
    rcases V with p | k
    · exact step p (by simpa using hV)
    · match k with
      | SplitVertexExtra.uB => exact ReachableIn.refl huBX
      | SplitVertexExtra.src => exact ReachableIn.of_adj hsrcX huBX hsrcuB
      | SplitVertexExtra.snk =>
        have hsnkX : (Sum.inr SplitVertexExtra.snk : SV W) ∈ X := hmemX _ (by simp)
        by_cases h1 : v₁ = w
        · have h2 : v₂ ≠ w := fun hh => hv (h1.trans hh.symm)
          exact (ReachableIn.of_adj hsnkX (hXinl _ h2) hsnk₂).trans (step v₂ h2)
        · exact (ReachableIn.of_adj hsnkX (hXinl _ h1) hsnk₁).trans (step v₁ h1)
  · exact split_nocut_delete_extra hcut ha ⟨b₀, hb₀adj, hb₀A⟩ e

/-! ### Every vertex of the divided graph has two distinct neighbours -/

private theorem pick_ne {Y : Type*} {Γ : SimpleGraph Y} {x z₁ z₂ Yv : Y} (hne : z₁ ≠ z₂)
    (h1 : Γ.Adj x z₁) (h2 : Γ.Adj x z₂) : ∃ p, Γ.Adj x p ∧ p ≠ Yv := by
  by_cases hh : z₁ = Yv
  · exact ⟨z₂, h2, fun hc => hne (hh.trans hc.symm)⟩
  · exact ⟨z₁, h1, hh⟩

omit [DecidableEq W] [Fintype W] in
private theorem split_hdeg [Finite W]
    (hdeg2 : ∀ z : W, 2 ≤ (H.neighborSet z).ncard)
    (hv : v₁ ≠ v₂)
    (hb : ∃ x, H.Adj u x ∧ x ∉ A) :
    ∀ Xv Yv : SV W, ∃ p, (splitGraph H u A v₁ v₂).Adj Xv p ∧ p ≠ Yv := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨b₀, hb₀adj, hb₀A⟩ := hb
  have hb₀u : b₀ ≠ u := hb₀adj.ne'
  intro Xv Yv
  rcases Xv with p | k
  · by_cases hp : p = u
    · subst hp
      refine pick_ne (z₁ := (Sum.inr SplitVertexExtra.uB : SV W)) (z₂ :=
          (Sum.inr SplitVertexExtra.src : SV W))
        (extra_ne (by decide)) (Or.inl rfl) rfl
    · -- a vertex of `H` other than the divided one keeps its two neighbours
      have hnt : (H.neighborSet p).Nontrivial :=
        Set.one_lt_ncard_iff_nontrivial.mp (by have := hdeg2 p; omega)
      obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := hnt
      have hnbr : ∀ y : W, H.Adj p y →
          ∃ z : SV W, (splitGraph H u A v₁ v₂).Adj (Sum.inl p) z ∧
            (y ≠ u → z = Sum.inl y) ∧
            (y = u → z = Sum.inl u ∨ z = Sum.inr SplitVertexExtra.uB) := by
        intro y hy
        by_cases hyu : y = u
        · subst hyu
          by_cases hpA : p ∈ A
          · exact ⟨Sum.inl y, ⟨hy, fun hh => absurd hh hp, fun _ => hpA⟩,
              fun hh => absurd rfl hh, fun _ => Or.inl rfl⟩
          · exact ⟨Sum.inr SplitVertexExtra.uB, Or.inr ⟨hy.symm, hpA⟩,
              fun hh => absurd rfl hh, fun _ => Or.inr rfl⟩
        · exact ⟨Sum.inl y, ⟨hy, fun hh => absurd hh hp, fun hh => absurd hh hyu⟩,
            fun _ => rfl, fun hh => absurd hh hyu⟩
      obtain ⟨z₁, hz₁adj, hz₁ne, hz₁u⟩ := hnbr y₁ hy₁
      obtain ⟨z₂, hz₂adj, hz₂ne, hz₂u⟩ := hnbr y₂ hy₂
      refine pick_ne ?_ hz₁adj hz₂adj
      by_cases h1 : y₁ = u
      · have h2 : y₂ ≠ u := fun hh => hyne (h1.trans hh.symm)
        rw [hz₂ne h2]
        rcases hz₁u h1 with hh | hh <;> rw [hh]
        · simpa using fun hc => h2 hc.symm
        · simp
      · rw [hz₁ne h1]
        by_cases h2 : y₂ = u
        · rcases hz₂u h2 with hh | hh <;> rw [hh]
          · simpa using h1
          · simp
        · rw [hz₂ne h2]; simpa using hyne
  · match k with
    | SplitVertexExtra.uB =>
      refine pick_ne (z₁ := (Sum.inl u : SV W)) (z₂ := (Sum.inl b₀ : SV W))
        (by simpa using fun hc => hb₀u hc.symm) (Or.inl rfl) (Or.inr ⟨hb₀adj, hb₀A⟩)
    | SplitVertexExtra.src =>
      refine pick_ne (z₁ := (Sum.inl u : SV W)) (z₂ := (Sum.inr SplitVertexExtra.uB : SV W))
        (by simp) rfl (Or.inr ⟨rfl, rfl⟩)
    | SplitVertexExtra.snk =>
      refine pick_ne (z₁ := (Sum.inl v₁ : SV W)) (z₂ := (Sum.inl v₂ : SV W))
        (by simpa using hv) (Or.inl rfl) (Or.inr rfl)

/-! ### Reading a source-to-sink track back in `H` -/

/-- Undo the division: `u_B` becomes `u` again. -/
private def collapse (u : W) : SV W → W
  | Sum.inl p => p
  | Sum.inr _ => u
/-- Index bookkeeping: the successor form of `getElem`. -/
private theorem succ_get {α : Type*} (l : List α) {i j : ℕ} (h : i + 1 = j)
    (hi : i + 1 < l.length) (hj : j < l.length) : l[i + 1]'hi = l[j]'hj :=
  getElem_eq_of_index_eq l h hi hj

omit [DecidableEq W] [Fintype W] in
private theorem four_le_length [Finite W]
    (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) {Pp : List (SV W)}
    (hP : IsTrackFrom (splitGraph H u A v₁ v₂) Pp
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk)) :
    4 ≤ Pp.length := by
  have := Fintype.ofFinite W
  classical
  have hne : 0 < Pp.length := List.length_pos_of_ne_nil hP.ne_nil
  have hP0 : Pp[0]'hne = Sum.inr SplitVertexExtra.src :=
    track_head hP hne
  have hPl : Pp[Pp.length - 1]'(by omega) = Sum.inr SplitVertexExtra.snk := by
    have h' := hP.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : Pp.length - 1 < Pp.length)] at h'
    exact Option.some_injective _ h'
  have h2 : 2 ≤ Pp.length := by
    by_contra hc
    have h0 : (0 : ℕ) = Pp.length - 1 := by omega
    rw [getElem_eq_of_index_eq Pp h0 hne
      (by omega), hPl] at hP0
    exact absurd hP0 (extra_ne (by decide))
  have h3 : 3 ≤ Pp.length := by
    by_contra hc
    have hh := hP.adj 0 (by omega)
    rw [hP0, succ_get Pp (by omega : 0 + 1 = Pp.length - 1) (by omega) (by omega), hPl] at hh
    rcases hh with ⟨h1', -⟩ | ⟨-, h2'⟩
    · exact absurd h1' (by decide)
    · exact absurd h2' (by decide)
  by_contra hc
  have hlen : Pp.length = 3 := by omega
  have hstart := hP.adj 0 (by omega)
  have hend := hP.adj 1 (by omega)
  rw [hP0, succ_get Pp (by decide : 0 + 1 = 1) (by omega) (by omega)] at hstart
  rw [succ_get Pp (by omega : 1 + 1 = Pp.length - 1) (by omega) (by omega), hPl] at hend
  cases hx : Pp[1]'(by omega) with
  | inl p =>
    rw [hx] at hstart hend
    have hpu : p = u := hstart
    rcases hend with hh | hh
    · exact hu1 (hpu ▸ hh)
    · exact hu2 (hpu ▸ hh)
  | inr k =>
    rw [hx] at hend
    rcases hend with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)

omit [DecidableEq W] [Fintype W] in
/-- The second vertex of a source-to-sink track in the divided graph is one of the two halves of
`u`, and differs from both the source and the sink. -/
private theorem splitTrack_second_vertex [Finite W]
    (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) {Qq : List (SV W)}
    (hQ : IsTrackFrom (splitGraph H u A v₁ v₂) Qq
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk)) :
    ∃ hq : 1 < Qq.length, (Qq[1]'hq = Sum.inl u ∨ Qq[1]'hq = Sum.inr SplitVertexExtra.uB) ∧
      Qq[1]'hq ≠ Sum.inr SplitVertexExtra.src ∧ Qq[1]'hq ≠ Sum.inr SplitVertexExtra.snk := by
  have hlen4 : 4 ≤ Qq.length := four_le_length hu1 hu2 hQ
  have hnd : Qq.Nodup := hQ.nodup
  have hQ0 : Qq[0]'(by omega) = Sum.inr SplitVertexExtra.src := track_head hQ (by omega)
  have hQl : Qq[Qq.length - 1]'(by omega) = Sum.inr SplitVertexExtra.snk := by
    have h' := hQ.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : Qq.length - 1 < Qq.length)] at h'
    exact Option.some_injective _ h'
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have hh := hQ.adj 0 (by omega)
    rw [hQ0, succ_get Qq (by decide : 0 + 1 = 1) (by omega) (by omega)] at hh
    cases hx : Qq[1]'(by omega) with
    | inl p =>
      rw [hx] at hh
      exact Or.inl (congrArg Sum.inl (hh : p = u))
    | inr e =>
      rw [hx] at hh
      rcases hh with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h (by decide)
      · exact Or.inr (congrArg Sum.inr h)
  · intro hc
    have := (hnd.getElem_inj_iff (hi := (by omega : 1 < Qq.length))
      (hj := (by omega : 0 < Qq.length))).mp (by rw [hc, hQ0])
    omega
  · intro hc
    have := (hnd.getElem_inj_iff (hi := (by omega : 1 < Qq.length))
      (hj := (by omega : Qq.length - 1 < Qq.length))).mp (by rw [hc, hQl])
    omega

omit [DecidableEq W] [Fintype W] in
/-- Collapsing the interior of a source-to-sink track that avoids at least one half of `u` gives a
track of `H` from `u` to the penultimate vertex. -/
private theorem collapse_trackInterior_isTrackFrom
    {Pp : List (SV W)} (hP : IsTrackFrom (splitGraph H u A v₁ v₂) Pp
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk))
    (hlen4 : 4 ≤ Pp.length)
    (hmid : ∀ (k : ℕ) (hk : k < Pp.length), 1 ≤ k → k ≤ Pp.length - 2 →
      (∃ p : W, Pp[k]'hk = Sum.inl p) ∨ Pp[k]'hk = Sum.inr SplitVertexExtra.uB)
    (hnotboth : ¬ ((Sum.inl u : SV W) ∈ Pp ∧ (Sum.inr SplitVertexExtra.uB : SV W) ∈ Pp))
    (hP1 : Pp[1]'(by omega) = Sum.inl u ∨ Pp[1]'(by omega) = Sum.inr SplitVertexExtra.uB)
    {vend : W} (hvend : Pp[Pp.length - 2]'(by omega) = Sum.inl vend) :
    IsTrackFrom H ((trackInterior Pp).map (collapse u)) u vend := by
  set t : List W := (trackInterior Pp).map (collapse u) with ht
  have hnd : Pp.Nodup := hP.nodup
  have htlen : t.length = Pp.length - 2 := by rw [ht, List.length_map, trackInterior_length]
  have htget : ∀ (i : ℕ) (hi : i < t.length), t[i]'hi = collapse u (Pp[i + 1]'(by omega)) := by
    intro i hi
    have h1 : i < (trackInterior Pp).length := by rw [trackInterior_length]; omega
    have h2 : ((trackInterior Pp).map (collapse u))[i]'(by simpa using h1) =
        collapse u ((trackInterior Pp)[i]'h1) := List.getElem_map _
    rwa [trackInterior_getElem] at h2
  have htget' : ∀ (i j : ℕ) (hi : i < t.length) (hj : j < Pp.length), i + 1 = j →
      t[i]'hi = collapse u (Pp[j]'hj) := fun i j hi hj hij => by
    rw [htget i hi, succ_get Pp hij (by omega) hj]
  have hmid' : ∀ (i : ℕ) (hi : i < t.length),
      (∃ p : W, Pp[i + 1]'(by omega) = Sum.inl p) ∨
        Pp[i + 1]'(by omega) = Sum.inr SplitVertexExtra.uB :=
    fun i hi => hmid (i + 1) (by omega) (by omega) (by omega)
  have hform : ∀ c ∈ trackInterior Pp,
      (∃ p : W, c = Sum.inl p) ∨ c = Sum.inr SplitVertexExtra.uB := by
    intro c hc
    obtain ⟨j, hj, rfl⟩ := (mem_trackInterior_iff Pp c).mp hc
    exact hmid (j + 1) (by omega) (by omega) (by omega)
  have hintnd : (trackInterior Pp).Nodup :=
    List.Nodup.sublist ((List.dropLast_sublist _).trans (List.tail_sublist _)) hnd
  have htnd : t.Nodup := by
    rw [ht]
    refine List.Nodup.map_on ?_ hintnd
    intro a ha b hb hab
    rcases hform a ha with ⟨p, rfl⟩ | rfl <;> rcases hform b hb with ⟨r, rfl⟩ | rfl
    · exact congrArg Sum.inl hab
    · have hpu : p = u := hab
      exact absurd ⟨hpu ▸ mem_track_of_mem_trackInterior ha,
        mem_track_of_mem_trackInterior hb⟩ hnotboth
    · have hru : r = u := hab.symm
      exact absurd ⟨hru ▸ mem_track_of_mem_trackInterior hb,
        mem_track_of_mem_trackInterior ha⟩ hnotboth
    · rfl
  have htadj : ∀ (i : ℕ) (hi : i + 1 < t.length), H.Adj (t[i]'(by omega)) (t[i + 1]'hi) := by
    intro i hi
    have hh := hP.adj (i + 1) (by omega)
    rw [htget i (by omega), htget (i + 1) hi]
    rcases hmid' i (by omega) with ⟨p, hp⟩ | hp <;>
      rcases hmid' (i + 1) hi with ⟨r, hr⟩ | hr
    · rw [hp, hr] at hh ⊢; exact hh.1
    · rw [hp, hr] at hh ⊢
      have hpu : p ≠ u := fun hc => hnotboth
        ⟨by rw [← hc, ← hp]; exact List.getElem_mem _, by rw [← hr]; exact List.getElem_mem _⟩
      rcases (hh : p = u ∨ (H.Adj u p ∧ p ∉ A)) with hc | hc
      · exact absurd hc hpu
      · exact hc.1.symm
    · rw [hp, hr] at hh ⊢
      have hru : r ≠ u := fun hc => hnotboth
        ⟨by rw [← hc, ← hr]; exact List.getElem_mem _, by rw [← hp]; exact List.getElem_mem _⟩
      rcases (hh : r = u ∨ (H.Adj u r ∧ r ∉ A)) with hc | hc
      · exact absurd hc hru
      · exact hc.1
    · exfalso
      have heq : Pp[i + 1]'(by omega) = Pp[i + 1 + 1]'(by omega) := by rw [hp, hr]
      have := (hnd.getElem_inj_iff (hi := (by omega : i + 1 < Pp.length))
        (hj := (by omega : i + 1 + 1 < Pp.length))).mp heq
      omega
  have ht0 : t[0]'(by omega) = u := by
    rw [htget' 0 1 (by omega) (by omega) (by decide)]
    rcases hP1 with hh | hh <;> rw [hh] <;> rfl
  have htlast : t[t.length - 1]'(by omega) = vend := by
    rw [htget' (t.length - 1) (Pp.length - 2) (by omega) (by omega) (by omega), hvend]; rfl
  refine ⟨⟨List.ne_nil_of_length_pos (by omega), htnd, htadj⟩, ?_, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < t.length), ht0]
  · rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : t.length - 1 < t.length), htlast]

omit [DecidableEq W] [Fintype W] in
/-- A track of the divided graph from the source to the sink that avoids at least one half of `u`
decodes to a track of `H` out of `u`, leaving into `A` or outside `A` according to which half it
uses, and ending at `v₁` or `v₂`. -/
private theorem decode [Finite W]
    (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) {Pp : List (SV W)}
    (hP : IsTrackFrom (splitGraph H u A v₁ v₂) Pp
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk))
    (hmix : (Sum.inl u : SV W) ∉ Pp ∨ (Sum.inr SplitVertexExtra.uB : SV W) ∉ Pp) :
    ∃ (t : List W) (wend x : W),
      IsTrackFrom H t u wend ∧ 2 ≤ t.length ∧ (wend = v₁ ∨ wend = v₂) ∧
      t[1]? = some x ∧ H.Adj u x ∧
      ((Sum.inr SplitVertexExtra.uB : SV W) ∉ Pp → x ∈ A) ∧
      ((Sum.inl u : SV W) ∉ Pp → x ∉ A) ∧
      (∀ z ∈ t, z = u ∨ (Sum.inl z : SV W) ∈ Pp) ∧
      (Sum.inl wend : SV W) ∈ Pp := by
  have := Fintype.ofFinite W
  classical
  have hlen4 : 4 ≤ Pp.length := four_le_length hu1 hu2 hP
  have hnd : Pp.Nodup := hP.nodup
  have hP0 : Pp[0]'(by omega) = Sum.inr SplitVertexExtra.src := track_head hP (by omega)
  have hPl : Pp[Pp.length - 1]'(by omega) = Sum.inr SplitVertexExtra.snk := by
    have h' := hP.getLast?_eq
    rw [List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega : Pp.length - 1 < Pp.length)] at h'
    exact Option.some_injective _ h'
  have hmid : ∀ (k : ℕ) (hk : k < Pp.length), 1 ≤ k → k ≤ Pp.length - 2 →
      (∃ p : W, Pp[k]'hk = Sum.inl p) ∨ Pp[k]'hk = Sum.inr SplitVertexExtra.uB := by
    intro k hk hk1 hk2
    cases hx : Pp[k]'hk with
    | inl p => exact Or.inl ⟨p, rfl⟩
    | inr e =>
      match e with
      | SplitVertexExtra.uB => exact Or.inr rfl
      | SplitVertexExtra.src =>
        have := (hnd.getElem_inj_iff (hi := hk) (hj := (by omega : 0 < Pp.length))).mp
          (by rw [hx, hP0]); omega
      | SplitVertexExtra.snk =>
        have := (hnd.getElem_inj_iff (hi := hk) (hj := (by omega : Pp.length - 1 < Pp.length))).mp
          (by rw [hx, hPl]); omega
  have hnotboth : ¬ ((Sum.inl u : SV W) ∈ Pp ∧ (Sum.inr SplitVertexExtra.uB : SV W) ∈ Pp) :=
    fun ⟨h1, h2⟩ => hmix.elim (· h1) (· h2)
  obtain ⟨_, hP1, -, -⟩ := splitTrack_second_vertex hu1 hu2 hP
  have hPend : ∃ v : W, Pp[Pp.length - 2]'(by omega) = Sum.inl v ∧ (v = v₁ ∨ v = v₂) := by
    have hh := hP.adj (Pp.length - 2) (by omega)
    rw [succ_get Pp (by omega : Pp.length - 2 + 1 = Pp.length - 1) (by omega) (by omega), hPl] at hh
    cases hx : Pp[Pp.length - 2]'(by omega) with
    | inl p => rw [hx] at hh; exact ⟨p, rfl, hh⟩
    | inr e =>
      rw [hx] at hh
      rcases hh with ⟨-, h⟩ | ⟨-, h⟩ <;> exact absurd h (by decide)
  obtain ⟨vend, hvend, hvend'⟩ := hPend
  set t : List W := (trackInterior Pp).map (collapse u) with ht
  have htlen : t.length = Pp.length - 2 := by rw [ht, List.length_map, trackInterior_length]
  have htget : ∀ (i : ℕ) (hi : i < t.length), t[i]'hi = collapse u (Pp[i + 1]'(by omega)) := by
    intro i hi
    have h1 : i < (trackInterior Pp).length := by rw [trackInterior_length]; omega
    have h2 : ((trackInterior Pp).map (collapse u))[i]'(by simpa using h1) =
        collapse u ((trackInterior Pp)[i]'h1) := List.getElem_map _
    rwa [trackInterior_getElem] at h2
  have htrack : IsTrackFrom H t u vend :=
    collapse_trackInterior_isTrackFrom hP hlen4 hmid hnotboth hP1 hvend
  have hPtwo : ∃ x : W, Pp[2]'(by omega) = Sum.inl x := by
    rcases hmid 2 (by omega) (by omega) (by omega) with ⟨p, hp⟩ | hp
    · exact ⟨p, hp⟩
    · rcases hP1 with hh | hh
      · exact absurd ⟨by rw [← hh]; exact List.getElem_mem _,
          by rw [← hp]; exact List.getElem_mem _⟩ hnotboth
      · have := (hnd.getElem_inj_iff (hi := (by omega : 1 < Pp.length))
          (hj := (by omega : 2 < Pp.length))).mp (hh.trans hp.symm); omega
  obtain ⟨x, hx⟩ := hPtwo
  have ht1 : t[1]'(by omega) = x := by
    rw [htget 1 (by omega), succ_get Pp (by decide : 1 + 1 = 2) (by omega) (by omega), hx]; rfl
  have hedge := hP.adj 1 (by omega)
  rw [succ_get Pp (by decide : 1 + 1 = 2) (by omega) (by omega), hx] at hedge
  have hxu : H.Adj u x ∧ ((Sum.inr SplitVertexExtra.uB : SV W) ∉ Pp → x ∈ A) ∧
      ((Sum.inl u : SV W) ∉ Pp → x ∉ A) := by
    rcases hP1 with hh | hh
    · rw [hh] at hedge
      have huP : (Sum.inl u : SV W) ∈ Pp := by rw [← hh]; exact List.getElem_mem _
      exact ⟨(hedge : H.Adj u x ∧ _ ∧ _).1, fun _ => hedge.2.1 rfl, fun hc => absurd huP hc⟩
    · rw [hh] at hedge
      have huBP : (Sum.inr SplitVertexExtra.uB : SV W) ∈ Pp := by
        rw [← hh]; exact List.getElem_mem _
      have hxu' : x ≠ u := fun hc =>
        hnotboth ⟨by rw [← hc, ← hx]; exact List.getElem_mem _, huBP⟩
      rcases (hedge : x = u ∨ (H.Adj u x ∧ x ∉ A)) with hc | hc
      · exact absurd hc hxu'
      · exact ⟨hc.1, fun hcc => absurd huBP hcc, fun _ => hc.2⟩
  refine ⟨t, vend, x, htrack, by omega, hvend', ?_, hxu.1, hxu.2.1, hxu.2.2, ?_, ?_⟩
  · rw [List.getElem?_eq_getElem (by omega : 1 < t.length), ht1]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hz
    rw [htget i hi]
    rcases hmid (i + 1) (by omega) (by omega) (by omega) with ⟨p, hp⟩ | hp
    · rw [hp]; exact Or.inr (hp ▸ List.getElem_mem _)
    · rw [hp]; exact Or.inl rfl
  · rw [← hvend]; exact List.getElem_mem _

/-! ### The two paths -/

omit [DecidableEq W] [Fintype W] in
/-- Decode an ordered pair of internally disjoint source-to-sink tracks, the first avoiding `uB`
and the second avoiding `inl u`, into the desired pair of tracks of `H`. -/
private theorem decode_ordered_pair [Finite W]
    (hu1 : u ≠ v₁) (hu2 : u ≠ v₂) {Q1 Q2 : List (SV W)}
    (hQ1 : IsTrackFrom (splitGraph H u A v₁ v₂) Q1
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk))
    (hQ2 : IsTrackFrom (splitGraph H u A v₁ v₂) Q2
      (Sum.inr SplitVertexExtra.src) (Sum.inr SplitVertexExtra.snk))
    (hd : ∀ x ∈ Q1, x ∈ Q2 → x = Sum.inr SplitVertexExtra.src ∨ x = Sum.inr SplitVertexExtra.snk)
    (h1 : (Sum.inr SplitVertexExtra.uB : SV W) ∉ Q1) (h2 : (Sum.inl u : SV W) ∉ Q2) :
    ∃ (tA tB : List W) (xA xB w₁ w₂ : W),
      IsTrackFrom H tA u w₁ ∧ IsTrackFrom H tB u w₂ ∧
      2 ≤ tA.length ∧ 2 ≤ tB.length ∧
      tA[1]? = some xA ∧ tB[1]? = some xB ∧
      H.Adj u xA ∧ xA ∈ A ∧ H.Adj u xB ∧ xB ∉ A ∧
      (∀ z ∈ tA, z ∈ tB → z = u) ∧
      ((w₁ = v₁ ∧ w₂ = v₂) ∨ (w₁ = v₂ ∧ w₂ = v₁)) := by
  obtain ⟨tA, w₁, xA, htA, hlA, hwA, hxAget, hxAadj, hxAmem, -, hAsub, hAend⟩ :=
    decode hu1 hu2 hQ1 (Or.inr h1)
  obtain ⟨tB, w₂, xB, htB, hlB, hwB, hxBget, hxBadj, -, hxBmem, hBsub, hBend⟩ :=
    decode hu1 hu2 hQ2 (Or.inl h2)
  have hmeet : ∀ z ∈ tA, z ∈ tB → z = u := by
    intro z hz hz'
    by_contra hzu
    rcases hAsub z hz with hh | hh
    · exact hzu hh
    rcases hBsub z hz' with hh' | hh'
    · exact hzu hh'
    rcases hd _ hh hh' with hc | hc <;> exact absurd hc (by simp)
  have hwne : w₁ ≠ w₂ := by
    intro hc
    rcases hd _ hAend (hc ▸ hBend) with hh | hh <;> exact absurd hh (by simp)
  refine ⟨tA, tB, xA, xB, w₁, w₂, htA, htB, hlA, hlB, hxAget, hxBget, hxAadj,
    hxAmem h1, hxBadj, hxBmem h2, hmeet, ?_⟩
  rcases hwA with hh | hh <;> rcases hwB with hh' | hh'
  · exact absurd (hh.trans hh'.symm) hwne
  · exact Or.inl ⟨hh, hh'⟩
  · exact Or.inr ⟨hh, hh'⟩
  · exact absurd (hh.trans hh'.symm) hwne

omit [DecidableEq W] [Fintype W] in
/-- Let `H` have no cut vertex and minimum degree at least two, let `v₁ ≠ v₂` differ from `u`, and
suppose `u` has a neighbour in `A` and a neighbour outside `A`. Then there are two tracks from `u`,
one leaving along an edge into `A` and the other along an edge to a vertex outside `A`, which meet
only at `u` and end at `v₁` and `v₂` in some order. -/
theorem exists_split_paths [Finite W]
    (hcut : ∀ z : W, ConnectedSet H ({z}ᶜ : Set W))
    (hdeg2 : ∀ z : W, 2 ≤ (H.neighborSet z).ncard)
    (hv : v₁ ≠ v₂) (hu1 : u ≠ v₁) (hu2 : u ≠ v₂)
    (ha : ∃ x, H.Adj u x ∧ x ∈ A) (hb : ∃ x, H.Adj u x ∧ x ∉ A) :
    ∃ (tA tB : List W) (xA xB w₁ w₂ : W),
      IsTrackFrom H tA u w₁ ∧ IsTrackFrom H tB u w₂ ∧
      2 ≤ tA.length ∧ 2 ≤ tB.length ∧
      tA[1]? = some xA ∧ tB[1]? = some xB ∧
      H.Adj u xA ∧ xA ∈ A ∧ H.Adj u xB ∧ xB ∉ A ∧
      (∀ z ∈ tA, z ∈ tB → z = u) ∧
      ((w₁ = v₁ ∧ w₂ = v₂) ∨ (w₁ = v₂ ∧ w₂ = v₁)) := by
  have := Fintype.ofFinite W
  classical
  obtain ⟨Pp, Rr, hPt, hRt, hdisj⟩ :=
    exists_two_tracks (split_nocut hcut hv ha hb) (split_hdeg hdeg2 hv hb)
      (u := (Sum.inr SplitVertexExtra.src : SV W)) (v := (Sum.inr SplitVertexExtra.snk : SV W))
      (extra_ne (by decide))
  obtain ⟨hPlen, hPhalf, hPsrc, hPsnk⟩ := splitTrack_second_vertex hu1 hu2 hPt
  obtain ⟨hRlen, hRhalf, -, -⟩ := splitTrack_second_vertex hu1 hu2 hRt
  have hne12 : Pp[1]'hPlen ≠ Rr[1]'hRlen := fun hc =>
    (hdisj _ (List.getElem_mem _) (hc ▸ List.getElem_mem _)).elim hPsrc hPsnk
  have key : ∀ (Q1 Q2 : List (SV W)) (h1 : 1 < Q1.length) (h2 : 1 < Q2.length),
      Q1[1]'h1 = Sum.inl u → Q2[1]'h2 = Sum.inr SplitVertexExtra.uB →
      (∀ x ∈ Q1, x ∈ Q2 → x = Sum.inr SplitVertexExtra.src ∨ x = Sum.inr SplitVertexExtra.snk) →
      (Sum.inr SplitVertexExtra.uB : SV W) ∉ Q1 ∧ (Sum.inl u : SV W) ∉ Q2 := by
    intro Q1 Q2 h1 h2 e1 e2 hd
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · rcases hd _ hc (e2 ▸ List.getElem_mem _) with hh | hh <;> exact extra_ne (by decide) hh
    · rcases hd _ (e1 ▸ List.getElem_mem _) hc with hh | hh <;> exact Sum.inl_ne_inr hh
  rcases hPhalf with hh | hh <;> rcases hRhalf with hh' | hh'
  · exact absurd (hh.trans hh'.symm) hne12
  · obtain ⟨h1, h2⟩ := key Pp Rr hPlen hRlen hh hh' hdisj
    exact decode_ordered_pair hu1 hu2 hPt hRt hdisj h1 h2
  · obtain ⟨h1, h2⟩ := key Rr Pp hRlen hPlen hh' hh (fun x hx hx' => hdisj x hx' hx)
    exact decode_ordered_pair hu1 hu2 hRt hPt (fun x hx hx' => hdisj x hx' hx) h1 h2
  · exact absurd (hh.trans hh'.symm) hne12

end PaperLib.PerfectGraph
