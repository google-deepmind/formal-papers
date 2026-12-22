module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.CoverSeparation
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.EdgeWallspace

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation

/-!
# Relator Translates, Cayley Geodesics, and Minimal Cut Ladders

Builds the group-theoretic and combinatorial scaffolding connecting `Group.osajdaWallspace` to
relator translates in `Cay(Group.OsajdaGroup, Group.OsajdaAlpha)`:

1. `Group.RelatorTranslate`: anchored translates `h · CoverVert (osajdaBaseGraph k)` with their
   equivalence relation `RelatorTranslate.Same` (agreement up to a deck transformation),
   re-anchoring, and the `C'(1/48)` identification criterion `same_of_shared_reduced_walk`.
2. `Group.IsCayleyGeodesic`: shortest words in `OsajdaGroup`, reducedness, subword closure,
   reversal, vertex injectivity, distinctness of undirected edges, and finiteness of Cayley balls.
3. `Group.CutLadder` & `Group.exists_min_cutLadder`: decomposing `osajdaWallMk e₁ = osajdaWallMk e₂`
   into a shortest chain of distinct relator cuts with no consecutive equivalent relators.

## Main declarations

* `Group.RelatorTranslate`, `Group.RelatorTranslate.Same`, `Group.same_of_shared_reduced_walk`:
  relator translates and `C'(1/48)` identification.
* `Group.IsCayleyGeodesic`, `Group.exists_cayleyGeodesic`, `Group.finite_of_bounded_word_length`:
  Cayley geodesics and ball finiteness.
* `Group.flipDirEdge`, `Group.DirEdgeMatches`, `Group.InRelatorCut`, `Group.CutLadder`,
  `Group.exists_min_cutLadder`: minimal cut-wall ladders.
-/

@[expose] public section

namespace Group

section RelatorTranslates

/-- An anchored relator translate `h · CoverVert (osajdaBaseGraph k)` inside `OsajdaGroup`. -/
structure RelatorTranslate where
  /-- Relator index `k : ℕ`. -/
  k : ℕ
  /-- Group translation element `h : OsajdaGroup`. -/
  h : OsajdaGroup
  /-- Base vertex `v₀` of the cover graph mapped to `h`. -/
  v₀ : CoverVert (osajdaBaseGraph k)

namespace RelatorTranslate

/-- Vertex embedding of a relator translate into `OsajdaGroup`. -/
noncomputable def embed (R : RelatorTranslate) (u : CoverVert (osajdaBaseGraph R.k)) :
    OsajdaGroup :=
  R.h * osajdaPresentation.embedVertex R.k R.v₀ u

/-- Definitional unfolding of `RelatorTranslate.embed`. -/
theorem embed_def (R : RelatorTranslate) (u : CoverVert (osajdaBaseGraph R.k)) :
    R.embed u = R.h * osajdaPresentation.embedVertex R.k R.v₀ u := rfl

/-- Canonical wall associated to a base cut `c` of `R`. -/
noncomputable def wall (R : RelatorTranslate) (c : BipartiteEdge (osajdaBaseGraph R.k)) :
    OsajdaWallId :=
  cutWall R.k R.h R.v₀ c

/-- Definitional unfolding of `RelatorTranslate.wall`. -/
theorem wall_def (R : RelatorTranslate) (c : BipartiteEdge (osajdaBaseGraph R.k)) :
    R.wall c = cutWall R.k R.h R.v₀ c := rfl

/-- Re-anchoring `osajdaPresentation.embedVertex` at an intermediate vertex `u`. -/
theorem embedVertex_mul_embedVertex (k : ℕ) (v₀ u v : CoverVert (osajdaBaseGraph k)) :
    osajdaPresentation.embedVertex k v₀ u * osajdaPresentation.embedVertex k u v =
      osajdaPresentation.embedVertex k v₀ v := by
  obtain ⟨L₁, p₁, hp₁, h10, h1L⟩ :=
    exists_walk_of_reflTransGen (coverAdj_connected (osajdaBaseGraph k) v₀ u)
  obtain ⟨L₂, p₂, hp₂, h20, h2L⟩ :=
    exists_walk_of_reflTransGen (coverAdj_connected (osajdaBaseGraph k) u v)
  have hjoin : p₁ (Fin.last L₁) = p₂ 0 := h1L.trans h20.symm
  have h1 : osajdaPresentation.embedVertex k v₀ u =
      osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl k) p₁) :=
    osajdaPresentation.embedVertex_eq_of_walk (r := k) hp₁ h10 h1L
  have h2 : osajdaPresentation.embedVertex k u v =
      osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl k) p₂) :=
    osajdaPresentation.embedVertex_eq_of_walk (r := k) hp₂ h20 h2L
  have h0 : walkAppend p₁ p₂ 0 = v₀ := by
    have h0' : walkAppend p₁ p₂ 0 = p₁ 0 := by
      change (if h : (0 : Fin (L₁ + L₂ + 1)).val ≤ L₁ then p₁ ⟨0, by omega⟩
        else p₂ ⟨0 - L₁, by omega⟩) = p₁ 0
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]
      rfl
    exact h0'.trans h10
  have hlast : walkAppend p₁ p₂ (Fin.last (L₁ + L₂)) = v := by
    have hlast' : walkAppend p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) := by
      change (if h : (Fin.last (L₁ + L₂)).val ≤ L₁ then p₁ ⟨(Fin.last (L₁ + L₂)).val, by omega⟩
        else p₂ ⟨(Fin.last (L₁ + L₂)).val - L₁, by omega⟩) = p₂ (Fin.last L₂)
      by_cases hL₂ : L₂ = 0
      · subst hL₂
        simp only [Nat.add_zero, Fin.val_last, le_refl, ↓reduceDIte]
        have hidx : (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) = Fin.last L₁ := Fin.ext rfl
        have h00 : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
        rw [hidx, h00]; exact hjoin
      · have hnot : ¬ (L₁ + L₂ ≤ L₁) := by omega
        simp only [Fin.val_last, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp [Fin.last])
    exact hlast'.trans h2L
  have h12 : osajdaPresentation.embedVertex k v₀ v =
      osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl k) (walkAppend p₁ p₂)) :=
    osajdaPresentation.embedVertex_eq_of_walk (r := k)
      (isGraphWalk_walkAppend hp₁ hp₂ hjoin) h0 hlast
  rw [h1, h2, h12, walkWord_walkAppend (osajdaCoverLbl k) p₁ p₂ hjoin,
    GraphicalPresentation.evalGroup_def, GraphicalPresentation.evalGroup_def,
    GraphicalPresentation.evalGroup_def, evalWord_append, map_mul]

/-- Step relation for `RelatorTranslate.embed`. -/
theorem embed_step (R : RelatorTranslate) {u v : CoverVert (osajdaBaseGraph R.k)}
    (huv : coverAdj (osajdaBaseGraph R.k) u v) :
    R.embed v = R.embed u * osajdaPresentation.mkQuot (evalLetter (osajdaCoverLbl R.k u v)) := by
  rw [embed_def, embed_def, mul_assoc]
  congr 1
  exact osajdaPresentation.embedVertex_step (r := R.k) R.v₀ huv

/-- Walk evaluation along `RelatorTranslate.embed`. -/
theorem embed_walk (R : RelatorTranslate) {L : ℕ}
    (p : Fin (L + 1) → CoverVert (osajdaBaseGraph R.k))
    (hp : IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) p) :
    R.embed (p (Fin.last L)) =
      R.embed (p 0) * osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl R.k) p) := by
  have hemb : osajdaPresentation.embedVertex R.k (p 0) (p (Fin.last L)) =
      osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl R.k) p) :=
    osajdaPresentation.embedVertex_eq_of_walk (r := R.k) hp rfl rfl
  rw [embed_def, embed_def, mul_assoc, ← hemb, embedVertex_mul_embedVertex]

/-- Two relator translates are the same embedded subgraph if they have the same index and their
embeddings differ by a deck transformation. -/
def Same (R₁ R₂ : RelatorTranslate) : Prop :=
  ∃ (hk : R₁.k = R₂.k) (τ : CoverDeck (osajdaBaseGraph R₁.k)),
    ∀ u : CoverVert (osajdaBaseGraph R₁.k),
      R₁.embed u = R₂.embed (hk ▸ coverAct (osajdaBaseGraph R₁.k) τ u)

/-- Reflexivity of `RelatorTranslate.Same`. -/
theorem Same.refl (R : RelatorTranslate) : R.Same R :=
  ⟨rfl, 1, fun u ↦ by rw [coverAct_one]⟩

/-- Symmetry of `RelatorTranslate.Same`. -/
theorem Same.symm {R₁ R₂ : RelatorTranslate} (h : R₁.Same R₂) : R₂.Same R₁ := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  rcases h with ⟨hk, τ, hτ⟩
  dsimp only at hk τ hτ
  subst hk
  refine ⟨rfl, τ⁻¹, fun u ↦ ?_⟩
  have h1 := hτ (coverAct (osajdaBaseGraph k₁) τ⁻¹ u)
  rw [← coverAct_mul, mul_inv_cancel, coverAct_one] at h1
  exact h1.symm

/-- Transitivity of `RelatorTranslate.Same`. -/
theorem Same.trans {R₁ R₂ R₃ : RelatorTranslate} (h₁₂ : R₁.Same R₂) (h₂₃ : R₂.Same R₃) :
    R₁.Same R₃ := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  rcases R₃ with ⟨k₃, h₃, v₃⟩
  rcases h₁₂ with ⟨hk12, τ12, h12⟩
  rcases h₂₃ with ⟨hk23, τ23, h23⟩
  dsimp only at hk12 τ12 h12 hk23 τ23 h23
  subst hk12; subst hk23
  refine ⟨rfl, τ23 * τ12, fun u ↦ ?_⟩
  rw [h12 u, h23 (coverAct (osajdaBaseGraph k₁) τ12 u), coverAct_mul]

/-- Deck-equivalence at a single vertex propagates to the entire relator translate. -/
theorem same_of_point_deck {R₁ R₂ : RelatorTranslate} (hk : R₁.k = R₂.k)
    (τ : CoverDeck (osajdaBaseGraph R₁.k)) (u₀ : CoverVert (osajdaBaseGraph R₁.k))
    (hpt : R₁.embed u₀ = R₂.embed (hk ▸ coverAct (osajdaBaseGraph R₁.k) τ u₀)) :
    R₁.Same R₂ := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  dsimp only at hk τ u₀ hpt
  subst hk
  refine ⟨rfl, τ, fun u ↦ ?_⟩
  obtain ⟨L, p, hp, h0, hL⟩ :=
    exists_walk_of_reflTransGen (coverAdj_connected (osajdaBaseGraph k₁) u₀ u)
  let q : Fin (L + 1) → CoverVert (osajdaBaseGraph k₁) :=
    fun i ↦ coverAct (osajdaBaseGraph k₁) τ (p i)
  have hq : IsGraphWalk (coverAdj (osajdaBaseGraph k₁)) q :=
    fun i ↦ coverAct_adj (osajdaBaseGraph k₁) τ (hp i)
  have hword : walkWord (osajdaCoverLbl k₁) q = walkWord (osajdaCoverLbl k₁) p := by
    refine List.ext_getElem (by rw [walkWord_length, walkWord_length]) fun i hi1 hi2 ↦ ?_
    have hiL : i < L := by rwa [walkWord_length] at hi1
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, q]
    exact osajdaPresentation.act_lbl k₁ τ _ _ (hp ⟨i, hiL⟩)
  have he1 := RelatorTranslate.embed_walk ⟨k₁, h₁, v₁⟩ p hp
  have he2 := RelatorTranslate.embed_walk ⟨k₁, h₂, v₂⟩ q hq
  rw [h0, hL] at he1
  have hq0 : q 0 = coverAct (osajdaBaseGraph k₁) τ u₀ := by simp [q, h0]
  have hqL : q (Fin.last L) = coverAct (osajdaBaseGraph k₁) τ u := by simp [q, hL]
  rw [hq0, hqL, hword] at he2
  rw [he1, hpt, ← he2]

/-- Equivalent relator translates assign the same wall to corresponding base cuts. -/
theorem Same.wall_eq {R₁ R₂ : RelatorTranslate} (h : R₁.Same R₂)
    (c : BipartiteEdge (osajdaBaseGraph R₁.k)) :
    ∃ hk : R₁.k = R₂.k, R₁.wall c = R₂.wall (hk ▸ c) := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  rcases h with ⟨hk, τ, hτ⟩
  dsimp only at hk τ hτ c
  subst hk
  let R₁ : RelatorTranslate := ⟨k₁, h₁, v₁⟩
  let R₂ : RelatorTranslate := ⟨k₁, h₂, v₂⟩
  refine ⟨rfl, ?_⟩
  obtain ⟨u, v, huv, hedge⟩ := exists_coverEdge_of_bipartiteEdge k₁ c
  have h1 : osajdaWallMk (R₁.embed u, osajdaCoverLbl k₁ u v) = R₁.wall c := by
    rw [embed_def, wall_def, ← hedge]
    exact osajdaWallMk_eq_cutWall k₁ h₁ v₁ huv
  let u' := coverAct (osajdaBaseGraph k₁) τ u
  let v' := coverAct (osajdaBaseGraph k₁) τ v
  have huv' : coverAdj (osajdaBaseGraph k₁) u' v' := coverAct_adj (osajdaBaseGraph k₁) τ huv
  have hedge' : (osajdaBaseGraph k₁).edgeOf u'.val.1 v'.val.1 huv'.1 = c := by
    rw [← hedge, (osajdaBaseGraph k₁).edgeOf_eq_iff]
    exact Or.inl ⟨coverProj_coverAct (osajdaBaseGraph k₁) τ u,
      coverProj_coverAct (osajdaBaseGraph k₁) τ v⟩
  have h2 : osajdaWallMk (R₂.embed u', osajdaCoverLbl k₁ u' v') = R₂.wall c := by
    rw [embed_def, wall_def, ← hedge']
    exact osajdaWallMk_eq_cutWall k₁ h₂ v₂ huv'
  have hlbl : osajdaCoverLbl k₁ u' v' = osajdaCoverLbl k₁ u v :=
    osajdaPresentation.act_lbl k₁ τ u v huv
  rw [← h1, ← h2, hτ u, hlbl]

/-- **`C'(1/48)` Identification Lemma**: if two relator translates share a reduced walk of length
`L` satisfying `48 * L ≥ min (girth R₁.k) (girth R₂.k)` anchored at the same group element, then
they are the same relator translate. -/
theorem same_of_shared_reduced_walk {R₁ R₂ : RelatorTranslate} {L : ℕ}
    {p₁ : Fin (L + 1) → CoverVert (osajdaBaseGraph R₁.k)}
    {p₂ : Fin (L + 1) → CoverVert (osajdaBaseGraph R₂.k)}
    (hp₁ : IsGraphWalk (coverAdj (osajdaBaseGraph R₁.k)) p₁)
    (hp₂ : IsGraphWalk (coverAdj (osajdaBaseGraph R₂.k)) p₂)
    (hred₁ : IsReducedWalk p₁) (hred₂ : IsReducedWalk p₂)
    (hword : walkWord (osajdaCoverLbl R₁.k) p₁ = walkWord (osajdaCoverLbl R₂.k) p₂)
    (hstart : R₁.embed (p₁ 0) = R₂.embed (p₂ 0))
    (hlong : min (osajdaPresentation.girth R₁.k) (osajdaPresentation.girth R₂.k) ≤ 48 * L) :
    R₁.Same R₂ := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  dsimp only at p₁ p₂ hp₁ hp₂ hred₁ hred₂ hword hstart hlong
  have hsc := osajdaPresentation.smallCanc k₁ k₂ L p₁ p₂ hp₁ hp₂ hred₁ hred₂ hword
  rcases hsc with ⟨hk, τ, hτ⟩ | hlt
  · subst hk
    refine same_of_point_deck (R₁ := ⟨k₁, h₁, v₁⟩) (R₂ := ⟨k₁, h₂, v₂⟩) rfl τ (p₁ 0) ?_
    dsimp only at hτ ⊢
    rw [hstart, hτ]
    rfl
  · exfalso
    have hfac : osajdaPresentation.smallCancFactor = 48 := rfl
    rw [hfac] at hlt
    omega

/-- Re-anchoring a relator translate at any of its vertices produces an equivalent translate. -/
theorem same_reanchor (R : RelatorTranslate) (u : CoverVert (osajdaBaseGraph R.k)) :
    R.Same ⟨R.k, R.embed u, u⟩ := by
  refine ⟨rfl, 1, fun v ↦ ?_⟩
  simp only [coverAct_one, embed_def, mul_assoc]
  congr 1
  exact (embedVertex_mul_embedVertex R.k R.v₀ u v).symm

end RelatorTranslate

end RelatorTranslates

section CayleyGeodesics

/-- Reversing an oriented Cayley edge `(g, a)` to its opposite orientation. -/
noncomputable def flipDirEdge (e : CayleyDirEdge) : CayleyDirEdge :=
  (e.1 * osajdaPresentation.mkQuot (evalLetter e.2), flipLetter e.2)

/-- First projection of `flipDirEdge`. -/
@[simp] theorem flipDirEdge_fst (e : CayleyDirEdge) :
    (flipDirEdge e).1 = e.1 * osajdaPresentation.mkQuot (evalLetter e.2) := rfl

/-- Second projection of `flipDirEdge`. -/
@[simp] theorem flipDirEdge_snd (e : CayleyDirEdge) :
    (flipDirEdge e).2 = flipLetter e.2 := rfl

/-- `flipDirEdge` is an involution. -/
@[simp] theorem flipDirEdge_flipDirEdge (e : CayleyDirEdge) :
    flipDirEdge (flipDirEdge e) = e := by
  rcases e with ⟨g, a⟩
  simp only [flipDirEdge, Prod.mk.injEq, flipLetter_flipLetter, and_true]
  rw [mul_assoc, ← map_mul, evalLetter_flipLetter, mul_inv_cancel, map_one, mul_one]

/-- `osajdaWallMk` is invariant under `flipDirEdge`. -/
@[simp] theorem osajdaWallMk_flipDirEdge (e : CayleyDirEdge) :
    osajdaWallMk (flipDirEdge e) = osajdaWallMk e :=
  osajdaWallMk_flip e.1 e.2

/-- Two oriented Cayley edges represent the same undirected Cayley edge. -/
def DirEdgeMatches (e₁ e₂ : CayleyDirEdge) : Prop :=
  e₁ = e₂ ∨ e₁ = flipDirEdge e₂

/-- Reflexivity of `DirEdgeMatches`. -/
@[simp] theorem dirEdgeMatches_refl (e : CayleyDirEdge) : DirEdgeMatches e e := Or.inl rfl

/-- Symmetry of `DirEdgeMatches`. -/
theorem dirEdgeMatches_symm {e₁ e₂ : CayleyDirEdge} (h : DirEdgeMatches e₁ e₂) :
    DirEdgeMatches e₂ e₁ := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (flipDirEdge_flipDirEdge e₂).symm

/-- Transitivity of `DirEdgeMatches`. -/
theorem dirEdgeMatches_trans {e₁ e₂ e₃ : CayleyDirEdge}
    (h₁₂ : DirEdgeMatches e₁ e₂) (h₂₃ : DirEdgeMatches e₂ e₃) :
    DirEdgeMatches e₁ e₃ := by
  rcases h₁₂ with rfl | rfl <;> rcases h₂₃ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl (flipDirEdge_flipDirEdge e₃)

/-- Matching oriented Cayley edges map to the same wall. -/
theorem osajdaWallMk_eq_of_dirEdgeMatches {e₁ e₂ : CayleyDirEdge} (h : DirEdgeMatches e₁ e₂) :
    osajdaWallMk e₁ = osajdaWallMk e₂ := by
  rcases h with rfl | rfl
  · rfl
  · exact osajdaWallMk_flipDirEdge e₂

/-- A word `w` is a Cayley geodesic if no strictly shorter word evaluates to the same element of
`OsajdaGroup`. -/
def IsCayleyGeodesic (w : List (OsajdaAlpha × Bool)) : Prop :=
  ∀ w' : List (OsajdaAlpha × Bool),
    osajdaPresentation.evalGroup w' = osajdaPresentation.evalGroup w → w.length ≤ w'.length

/-- Existence of a Cayley geodesic from `x` to `y` in `OsajdaGroup`. -/
theorem exists_cayleyGeodesic (x y : OsajdaGroup) :
    ∃ w : List (OsajdaAlpha × Bool),
      x * osajdaPresentation.evalGroup w = y ∧ IsCayleyGeodesic w := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List (OsajdaAlpha × Bool),
      w.length = n ∧ x * osajdaPresentation.evalGroup w = y := by
    obtain ⟨w, hw⟩ := osajdaPresentation.exists_word_evalGroup (x⁻¹ * y)
    exact ⟨w.length, w, rfl, by rw [hw, mul_inv_cancel_left]⟩
  let n := Nat.find hex
  obtain ⟨w, hwlen, hwy⟩ := Nat.find_spec hex
  refine ⟨w, hwy, fun w' hw' ↦ ?_⟩
  rw [hwlen]
  exact Nat.find_min' hex ⟨w', rfl, by rw [hw', hwy]⟩

/-- Every Cayley geodesic is a freely reduced word. -/
theorem IsCayleyGeodesic.isReducedWord {w : List (OsajdaAlpha × Bool)} (h : IsCayleyGeodesic w) :
    IsReducedWord w := by
  intro i hi hcancel
  let w' := w.take i ++ w.drop (i + 2)
  have hsplit : w = w.take i ++ [w[i], w[i + 1]] ++ w.drop (i + 2) := by
    have h2 : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    have h3 : w.drop (i + 1) = w[i + 1] :: w.drop (i + 2) := List.drop_eq_getElem_cons (by omega)
    calc w = w.take i ++ w.drop i := (List.take_append_drop i w).symm
      _ = w.take i ++ (w[i] :: w[i + 1] :: w.drop (i + 2)) := by rw [h2, h3]
      _ = w.take i ++ [w[i], w[i + 1]] ++ w.drop (i + 2) := by simp [List.append_assoc]
  have heval : osajdaPresentation.evalGroup w' = osajdaPresentation.evalGroup w := by
    have hpair : evalWord [w[i], w[i + 1]] = 1 := by
      rw [evalWord_def, hcancel, List.map_cons, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_cons, List.prod_nil, mul_one, evalLetter_flipLetter,
        mul_inv_cancel]
    conv_rhs => rw [hsplit]
    rw [GraphicalPresentation.evalGroup_def, GraphicalPresentation.evalGroup_def]
    simp only [w', evalWord_append, hpair, mul_one]
  have hle := h w' heval
  have hlen' : w'.length = w.length - 2 := by
    simp only [w', List.length_append, List.length_take, List.length_drop]
    omega
  omega

/-- Every contiguous subword `(w.drop a).take m` of a Cayley geodesic is a Cayley geodesic. -/
theorem IsCayleyGeodesic.subword {w : List (OsajdaAlpha × Bool)} (h : IsCayleyGeodesic w)
    (a m : ℕ) (hm : a + m ≤ w.length) :
    IsCayleyGeodesic ((w.drop a).take m) := by
  intro w' hw'
  let wFull := w.take a ++ w' ++ w.drop (a + m)
  have hsplit : w = w.take a ++ (w.drop a).take m ++ w.drop (a + m) := by
    rw [← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]
  have heval : osajdaPresentation.evalGroup wFull = osajdaPresentation.evalGroup w := by
    conv_rhs => rw [hsplit]
    simp only [wFull, GraphicalPresentation.evalGroup_def, evalWord_append, map_mul]
    have hw'' : osajdaPresentation.mkQuot (evalWord w') =
        osajdaPresentation.mkQuot (evalWord ((w.drop a).take m)) := hw'
    rw [hw'']
  have hle := h wFull heval
  have hlen1 : wFull.length = a + w'.length + (w.length - (a + m)) := by
    simp only [wFull, List.length_append, List.length_take, List.length_drop]
    omega
  have hlen2 : ((w.drop a).take m).length = m := by
    simp only [List.length_take, List.length_drop]
    omega
  omega

/-- The inverse word `invWord w` of a Cayley geodesic is a Cayley geodesic. -/
theorem IsCayleyGeodesic.invWord {w : List (OsajdaAlpha × Bool)} (h : IsCayleyGeodesic w) :
    IsCayleyGeodesic (Group.invWord w) := by
  intro w' hw'
  have hinv_eval : osajdaPresentation.evalGroup (Group.invWord w') =
      osajdaPresentation.evalGroup w := by
    have h1 : osajdaPresentation.evalGroup (Group.invWord w') =
        (osajdaPresentation.evalGroup w')⁻¹ := by
      simp only [GraphicalPresentation.evalGroup_def, evalWord_invWord, map_inv]
    have h2 : osajdaPresentation.evalGroup (Group.invWord w) =
        (osajdaPresentation.evalGroup w)⁻¹ := by
      simp only [GraphicalPresentation.evalGroup_def, evalWord_invWord, map_inv]
    rw [h1, hw', h2, inv_inv]
  have hle := h (Group.invWord w') hinv_eval
  simp only [Group.invWord_def, List.length_map, List.length_reverse] at hle ⊢
  exact hle

/-- The vertices visited by a Cayley geodesic `w` starting at `x` are pairwise distinct. -/
theorem IsCayleyGeodesic.vertices_injective {w : List (OsajdaAlpha × Bool)}
    (h : IsCayleyGeodesic w) (x : OsajdaGroup) :
    Function.Injective (fun i : Fin (w.length + 1) ↦
      x * osajdaPresentation.evalGroup (w.take i.val)) := by
  intro i j hij
  have heq : osajdaPresentation.evalGroup (w.take i.val) =
      osajdaPresentation.evalGroup (w.take j.val) := mul_left_cancel hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this (i := j) (j := i) hij.symm heq.symm (Ne.symm hne) (by omega)
  let w' := w.take i.val ++ w.drop j.val
  have hsplit : w = w.take j.val ++ w.drop j.val := (List.take_append_drop j.val w).symm
  have heval : osajdaPresentation.evalGroup w' = osajdaPresentation.evalGroup w := by
    conv_rhs => rw [hsplit]
    simp only [w', GraphicalPresentation.evalGroup_def, evalWord_append, map_mul]
    rw [show osajdaPresentation.mkQuot (evalWord (w.take i.val)) =
        osajdaPresentation.mkQuot (evalWord (w.take j.val)) from heq]
  have hle := h w' heval
  have hlen' : w'.length = i.val + (w.length - j.val) := by
    simp only [w', List.length_append, List.length_take, List.length_drop]
    omega
  omega

/-- Oriented Cayley edge traversed at step `i` of word `w` starting at `x`. -/
noncomputable def wordEdge (x : OsajdaGroup) (w : List (OsajdaAlpha × Bool)) (i : Fin w.length) :
    CayleyDirEdge :=
  (x * osajdaPresentation.evalGroup (w.take i.val), w[i.val])

/-- First projection of `wordEdge`. -/
@[simp] theorem wordEdge_fst (x : OsajdaGroup) (w : List (OsajdaAlpha × Bool))
    (i : Fin w.length) :
    (wordEdge x w i).1 = x * osajdaPresentation.evalGroup (w.take i.val) := rfl

/-- Second projection of `wordEdge`. -/
@[simp] theorem wordEdge_snd (x : OsajdaGroup) (w : List (OsajdaAlpha × Bool))
    (i : Fin w.length) :
    (wordEdge x w i).2 = w[i.val] := rfl

/-- Step `0` of `wordEdge x (a :: t)` is `(x, a)`. -/
@[simp] theorem wordEdge_cons_zero (x : OsajdaGroup) (a : OsajdaAlpha × Bool)
    (t : List (OsajdaAlpha × Bool)) :
    wordEdge x (a :: t) 0 = (x, a) := by
  simp [wordEdge]

/-- Shifting step `i + 1` of `wordEdge x (a :: t)` to step `i` of `t`. -/
theorem wordEdge_cons_succ (x : OsajdaGroup) (a : OsajdaAlpha × Bool)
    (t : List (OsajdaAlpha × Bool)) (i : Fin t.length) :
    wordEdge x (a :: t) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
      wordEdge (x * osajdaPresentation.mkQuot (evalLetter a)) t i := by
  refine Prod.ext ?_ rfl
  simp only [wordEdge_fst, List.take_succ_cons, GraphicalPresentation.evalGroup_def,
    evalWord_def, List.map_cons, List.prod_cons, map_mul, mul_assoc]

/-- Target endpoint of `wordEdge x w i` equals the vertex after `i + 1` steps. -/
theorem flipDirEdge_wordEdge_fst (x : OsajdaGroup) (w : List (OsajdaAlpha × Bool))
    (i : Fin w.length) :
    (flipDirEdge (wordEdge x w i)).1 = x * osajdaPresentation.evalGroup (w.take (i.val + 1)) := by
  simp only [flipDirEdge_fst, wordEdge_fst, wordEdge_snd]
  rw [List.take_succ_eq_append_getElem i.isLt, GraphicalPresentation.evalGroup_def,
    GraphicalPresentation.evalGroup_def, evalWord_append, map_mul, mul_assoc]
  congr 1; simp [evalWord_def]

/-- Distinct steps of a Cayley geodesic traverse distinct undirected Cayley edges. -/
theorem IsCayleyGeodesic.not_dirEdgeMatches {w : List (OsajdaAlpha × Bool)}
    (h : IsCayleyGeodesic w) (x : OsajdaGroup) {i j : Fin w.length} (hne : i ≠ j) :
    ¬ DirEdgeMatches (wordEdge x w i) (wordEdge x w j) := by
  intro hmatch
  have hinj := h.vertices_injective x
  rcases hmatch with hEq | hFlip
  · have h1 : x * osajdaPresentation.evalGroup (w.take i.val) =
        x * osajdaPresentation.evalGroup (w.take j.val) := congrArg Prod.fst hEq
    have hfin := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h1
    exact hne (Fin.ext (by simpa using congrArg Fin.val hfin))
  · have hstep : x * osajdaPresentation.evalGroup (w.take (j.val + 1)) =
        x * osajdaPresentation.evalGroup (w.take j.val) *
          osajdaPresentation.mkQuot (evalLetter w[j.val]) := by
      rw [List.take_succ_eq_append_getElem j.isLt, GraphicalPresentation.evalGroup_def,
        GraphicalPresentation.evalGroup_def, evalWord_append, map_mul, mul_assoc]
      congr 1
      simp [evalWord_def]
    have h1 : x * osajdaPresentation.evalGroup (w.take i.val) =
        x * osajdaPresentation.evalGroup (w.take (j.val + 1)) := by
      rw [hstep]
      exact congrArg Prod.fst hFlip
    have hfin1 := congrArg Fin.val (hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val + 1, by omega⟩) h1)
    have hstep_i : x * osajdaPresentation.evalGroup (w.take (i.val + 1)) =
        x * osajdaPresentation.evalGroup (w.take i.val) *
          osajdaPresentation.mkQuot (evalLetter w[i.val]) := by
      rw [List.take_succ_eq_append_getElem i.isLt, GraphicalPresentation.evalGroup_def,
        GraphicalPresentation.evalGroup_def, evalWord_append, map_mul, mul_assoc]
      congr 1
      simp [evalWord_def]
    have h2 : x * osajdaPresentation.evalGroup (w.take (i.val + 1)) =
        x * osajdaPresentation.evalGroup (w.take j.val) := by
      have hflip2 := congrArg flipDirEdge hFlip
      rw [flipDirEdge_flipDirEdge] at hflip2
      rw [hstep_i]
      exact congrArg Prod.fst hflip2
    have hfin2 := congrArg Fin.val (hinj (a₁ := ⟨i.val + 1, by omega⟩) (a₂ := ⟨j.val, by omega⟩) h2)
    dsimp only at hfin1 hfin2
    omega

/-- Every Cayley ball `{g | ∃ w, evalGroup w = g ∧ w.length ≤ B}` in `OsajdaGroup` is finite. -/
theorem finite_of_bounded_word_length (B : ℕ) :
    {g : OsajdaGroup | ∃ w : List (OsajdaAlpha × Bool),
      osajdaPresentation.evalGroup w = g ∧ w.length ≤ B}.Finite := by
  have hfin_len : ∀ k : ℕ,
      {g : OsajdaGroup | ∃ w : List (OsajdaAlpha × Bool),
        osajdaPresentation.evalGroup w = g ∧ w.length = k}.Finite := by
    intro k
    let f : (Fin k → OsajdaAlpha × Bool) → OsajdaGroup :=
      fun v ↦ osajdaPresentation.evalGroup (List.ofFn v)
    refine (Set.finite_range f).subset ?_
    rintro g ⟨w, rfl, hlen⟩
    refine ⟨fun i ↦ w[i.val]'(by omega), ?_⟩
    dsimp only [f]
    congr 1
    exact List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 ↦ by simp)
  have hsub : {g : OsajdaGroup | ∃ w : List (OsajdaAlpha × Bool),
      osajdaPresentation.evalGroup w = g ∧ w.length ≤ B} ⊆
      ⋃ k ∈ Finset.range (B + 1), {g : OsajdaGroup | ∃ w : List (OsajdaAlpha × Bool),
        osajdaPresentation.evalGroup w = g ∧ w.length = k} := by
    rintro g ⟨w, rfl, hlen⟩
    exact Set.mem_biUnion (Finset.mem_range.mpr (by omega)) ⟨w, rfl, rfl⟩
  exact ((Finset.range (B + 1)).finite_toSet.biUnion fun k _ ↦ hfin_len k).subset hsub

end CayleyGeodesics

section MinimalCutLadders

/-- An oriented Cayley edge `e` belongs to cut `c` of relator translate `R`. -/
def InRelatorCut (R : RelatorTranslate) (c : BipartiteEdge (osajdaBaseGraph R.k))
    (e : CayleyDirEdge) : Prop :=
  ∃ (u v : CoverVert (osajdaBaseGraph R.k)) (huv : coverAdj (osajdaBaseGraph R.k) u v),
    (osajdaBaseGraph R.k).edgeOf u.val.1 v.val.1 huv.1 = c ∧
      (R.embed u, osajdaCoverLbl R.k u v) = e

/-- `InRelatorCut` is closed under reversing edge orientation (`flipDirEdge`). -/
theorem InRelatorCut.flip {R : RelatorTranslate} {c : BipartiteEdge (osajdaBaseGraph R.k)}
    {e : CayleyDirEdge} (h : InRelatorCut R c e) :
    InRelatorCut R c (flipDirEdge e) := by
  rcases h with ⟨u, v, huv, hedge, rfl⟩
  refine ⟨v, u, coverAdj_symm (osajdaBaseGraph R.k) huv, ?_, ?_⟩
  · rw [(osajdaBaseGraph R.k).edgeOf_symm huv.1]; exact hedge
  · exact Prod.ext (R.embed_step huv) (osajdaPresentation.lbl_symm R.k u v huv)

/-- `InRelatorCut` is closed under `DirEdgeMatches`. -/
theorem InRelatorCut.of_dirEdgeMatches {R : RelatorTranslate}
    {c : BipartiteEdge (osajdaBaseGraph R.k)} {e₁ e₂ : CayleyDirEdge}
    (h : InRelatorCut R c e₁) (hm : DirEdgeMatches e₂ e₁) :
    InRelatorCut R c e₂ := by
  rcases hm with rfl | rfl
  · exact h
  · exact h.flip

/-- Every edge in `InRelatorCut R c` maps to `R.wall c`. -/
theorem InRelatorCut.wall_eq {R : RelatorTranslate} {c : BipartiteEdge (osajdaBaseGraph R.k)}
    {e : CayleyDirEdge} (h : InRelatorCut R c e) :
    osajdaWallMk e = R.wall c := by
  rcases h with ⟨u, v, huv, hedge, rfl⟩
  rw [RelatorTranslate.embed_def, RelatorTranslate.wall_def, ← hedge]
  exact osajdaWallMk_eq_cutWall R.k R.h R.v₀ huv

/-- Single cut-equivalence step between two oriented Cayley edges. -/
def CutStep (e₁ e₂ : CayleyDirEdge) : Prop :=
  ∃ (R : RelatorTranslate) (c : BipartiteEdge (osajdaBaseGraph R.k)),
    InRelatorCut R c e₁ ∧ InRelatorCut R c e₂

/-- Symmetry of `CutStep`. -/
theorem cutStep_symm {e₁ e₂ : CayleyDirEdge} (h : CutStep e₁ e₂) : CutStep e₂ e₁ := by
  rcases h with ⟨R, c, h1, h2⟩
  exact ⟨R, c, h2, h1⟩

/-- Equivalence of `osajdaWallMk e₁ = osajdaWallMk e₂` with a finite chain of `CutStep`s
up to edge orientation. -/
theorem osajdaWallMk_eq_iff_cutChain (e₁ e₂ : CayleyDirEdge) :
    osajdaWallMk e₁ = osajdaWallMk e₂ ↔
      ∃ (m : ℕ) (f : Fin (m + 1) → CayleyDirEdge),
        DirEdgeMatches (f 0) e₁ ∧ DirEdgeMatches (f (Fin.last m)) e₂ ∧
        ∀ i : Fin m, CutStep (f i.castSucc) (f i.succ) := by
  constructor
  · intro heq
    have heqv : Relation.EqvGen OsajdaCutRel e₁ e₂ := Quot.eq.mp heq
    clear heq
    induction heqv with
    | rel x y hrel =>
      cases hrel with
      | flip g a =>
        exact ⟨0, fun _ ↦ (g, a), Or.inl rfl, Or.inr (flipDirEdge_flipDirEdge _).symm,
          fun i ↦ Fin.elim0 i⟩
      | cut k h v₀ u₁ v₁ u₂ v₂ h₁ h₂ he =>
        let R : RelatorTranslate := ⟨k, h, v₀⟩
        let c := (osajdaBaseGraph k).edgeOf u₁.val.1 v₁.val.1 h₁.1
        refine ⟨1, ![ (R.embed u₁, osajdaCoverLbl k u₁ v₁),
          (R.embed u₂, osajdaCoverLbl k u₂ v₂) ], Or.inl rfl, Or.inl rfl, fun i ↦ ?_⟩
        fin_cases i
        exact ⟨R, c, ⟨u₁, v₁, h₁, rfl, rfl⟩, ⟨u₂, v₂, h₂, he.symm, rfl⟩⟩
    | refl x =>
      exact ⟨0, fun _ ↦ x, Or.inl rfl, Or.inl rfl, fun i ↦ Fin.elim0 i⟩
    | symm x y _ ih =>
      rcases ih with ⟨m, f, h0, hm, hsteps⟩
      refine ⟨m, fun i ↦ f i.rev, by simpa [Fin.rev_zero] using hm,
        by simpa [Fin.rev_last] using h0, fun i ↦ ?_⟩
      dsimp only
      have hstep := hsteps ⟨m - 1 - i.val, by omega⟩
      have h1 : f i.castSucc.rev = f (⟨m - 1 - i.val, by omega⟩ : Fin m).succ := by
        congr 1; exact Fin.ext (by simp [Fin.rev]; omega)
      have h2 : f i.succ.rev = f (⟨m - 1 - i.val, by omega⟩ : Fin m).castSucc := by
        congr 1; exact Fin.ext (by simp [Fin.rev]; omega)
      rw [h1, h2]
      exact cutStep_symm hstep
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, f₁, h10, h1m, hs₁⟩
      rcases ih₂ with ⟨m₂, f₂, h20, h2m, hs₂⟩
      let f : Fin (m₁ + m₂ + 1) → CayleyDirEdge :=
        fun i ↦ if h : i.val ≤ m₁ then f₁ ⟨i.val, by omega⟩ else f₂ ⟨i.val - m₁, by omega⟩
      have hmid : DirEdgeMatches (f₁ (Fin.last m₁)) (f₂ 0) :=
        dirEdgeMatches_trans h1m (dirEdgeMatches_symm h20)
      refine ⟨m₁ + m₂, f, by simpa [f] using h10, ?_, fun i ↦ ?_⟩
      · by_cases hm₂ : m₂ = 0
        · subst hm₂
          have hlast : f (Fin.last (m₁ + 0)) = f₁ (Fin.last m₁) := by
            simp only [Nat.add_zero, f, Fin.val_last, le_refl, ↓reduceDIte]
            rfl
          have h20' : DirEdgeMatches (f₂ 0) z := by
            simpa [show (Fin.last 0 : Fin 1) = 0 from Fin.ext rfl] using h2m
          rw [hlast]
          exact dirEdgeMatches_trans hmid h20'
        · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
          have hlast : f (Fin.last (m₁ + m₂)) = f₂ (Fin.last m₂) := by
            simp only [f, Fin.val_last, hnot, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp [Fin.last])
          rw [hlast]
          exact h2m
      · by_cases hi : i.val < m₁
        · have h1 : i.val ≤ m₁ := by omega
          have h2 : i.val + 1 ≤ m₁ := by omega
          have ha : f i.castSucc = f₁ (⟨i.val, hi⟩ : Fin m₁).castSucc := by simp [f, h1]
          have hb : f i.succ = f₁ (⟨i.val, hi⟩ : Fin m₁).succ := by simp [f, h2]
          rw [ha, hb]; exact hs₁ ⟨i.val, hi⟩
        · by_cases hEq : i.val = m₁
          · have h1 : i.val ≤ m₁ := by omega
            have h2 : ¬ (i.val + 1 ≤ m₁) := by omega
            have ha : f i.castSucc = f₁ (Fin.last m₁) := by
              simp only [f, Fin.val_castSucc, h1, ↓reduceDIte]
              congr 1; exact Fin.ext (by simp [Fin.last, hEq])
            have hb : f i.succ = f₂ (⟨0, by omega⟩ : Fin m₂).succ := by
              simp only [f, Fin.val_succ, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by simp; omega)
            rw [ha, hb]
            rcases hs₂ ⟨0, by omega⟩ with ⟨R, c, hc1, hc2⟩
            exact ⟨R, c, hc1.of_dirEdgeMatches hmid, hc2⟩
          · have h1 : ¬ (i.val ≤ m₁) := by omega
            have h2 : ¬ (i.val + 1 ≤ m₁) := by omega
            have hlt : i.val - m₁ < m₂ := by omega
            have ha : f i.castSucc = f₂ (⟨i.val - m₁, hlt⟩ : Fin m₂).castSucc := by simp [f, h1]
            have hb : f i.succ = f₂ (⟨i.val - m₁, hlt⟩ : Fin m₂).succ := by
              simp only [f, Fin.val_succ, h2, ↓reduceDIte]
              congr 1; exact Fin.ext (by simp; omega)
            rw [ha, hb]; exact hs₂ ⟨i.val - m₁, hlt⟩
  · rintro ⟨m, f, h0, hm, hsteps⟩
    have hchain : ∀ t : ℕ, (ht : t ≤ m) → osajdaWallMk (f 0) = osajdaWallMk (f ⟨t, by omega⟩) := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ s ih =>
        intro hs
        have hstep := hsteps ⟨s, by omega⟩
        rcases hstep with ⟨R, c, h1, h2⟩
        have h1' := h1.wall_eq
        have h2' := h2.wall_eq
        exact (ih (by omega)).trans (h1'.trans h2'.symm)
    have hend := hchain m (le_refl m)
    rw [← osajdaWallMk_eq_of_dirEdgeMatches h0, ← osajdaWallMk_eq_of_dirEdgeMatches hm]
    exact hend

/-- A minimal cut-wall ladder of length `m ≥ 1` connecting oriented edges `f 0` and
`f (Fin.last m)` through pairwise distinct adjacent relator translates. -/
structure CutLadder (m : ℕ) where
  /-- Positive ladder length. -/
  hm : 1 ≤ m
  /-- Junction oriented Cayley edges `f 0, ..., f m`. -/
  f : Fin (m + 1) → CayleyDirEdge
  /-- Relator translate at each step `i : Fin m`. -/
  R : Fin m → RelatorTranslate
  /-- Base cut inside `(R i)` at step `i : Fin m`. -/
  c : ∀ i : Fin m, BipartiteEdge (osajdaBaseGraph (R i).k)
  /-- Entrance edge `f i` belongs to cut `c i` of `R i`. -/
  in_left : ∀ i : Fin m, InRelatorCut (R i) (c i) (f i.castSucc)
  /-- Exit edge `f (i+1)` belongs to cut `c i` of `R i`. -/
  in_right : ∀ i : Fin m, InRelatorCut (R i) (c i) (f i.succ)
  /-- Entrance and exit edges of each step are distinct undirected Cayley edges. -/
  step_ne : ∀ i : Fin m, ¬ DirEdgeMatches (f i.castSucc) (f i.succ)
  /-- Consecutive relator translates are not equivalent. -/
  adj_not_same : ∀ (i : ℕ) (hi : i + 1 < m),
    ¬ (R ⟨i, by omega⟩).Same (R ⟨i + 1, hi⟩)

/-- If two equivalent relator translates share an edge in cuts `c₁` and `c₂` (assuming injective
relator vertex embeddings), then any edge in cut `c₂` of `R₂` also belongs to cut `c₁` of `R₁`. -/
theorem inRelatorCut_of_same_shared_edge
    (hinj : ∀ (k : ℕ) (v₀ : CoverVert (osajdaBaseGraph k)),
      Function.Injective (osajdaPresentation.embedVertex k v₀))
    {R₁ R₂ : RelatorTranslate} (hsame : R₁.Same R₂)
    {c₁ : BipartiteEdge (osajdaBaseGraph R₁.k)} {c₂ : BipartiteEdge (osajdaBaseGraph R₂.k)}
    {e_mid e_out : CayleyDirEdge}
    (h1 : InRelatorCut R₁ c₁ e_mid) (h2 : InRelatorCut R₂ c₂ e_mid)
    (h3 : InRelatorCut R₂ c₂ e_out) :
    InRelatorCut R₁ c₁ e_out := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  rcases hsame with ⟨hk, τ, hτ⟩
  dsimp only at hk τ hτ c₁ c₂ h1 h2 h3
  subst hk
  let R₁ : RelatorTranslate := ⟨k₁, h₁, v₁⟩
  let R₂ : RelatorTranslate := ⟨k₁, h₂, v₂⟩
  rcases h1 with ⟨u₁, v₁', huv₁, hc₁, he1⟩
  rcases h2 with ⟨u₂, v₂', huv₂, hc₂, he2⟩
  rcases h3 with ⟨u₃, v₃, huv₃, hc₃, he3⟩
  have hemb_eq : R₂.embed (coverAct (osajdaBaseGraph k₁) τ u₁) = R₂.embed u₂ := by
    rw [← hτ u₁]
    exact (congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm
  have hu_eq : coverAct (osajdaBaseGraph k₁) τ u₁ = u₂ := by
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def] at hemb_eq
    exact hinj k₁ v₂ (mul_left_cancel hemb_eq)
  have hlbl_act : osajdaCoverLbl k₁ (coverAct (osajdaBaseGraph k₁) τ u₁)
      (coverAct (osajdaBaseGraph k₁) τ v₁') = osajdaCoverLbl k₁ u₁ v₁' :=
    osajdaPresentation.act_lbl k₁ τ u₁ v₁' huv₁
  have hlbl_eq : osajdaCoverLbl k₁ u₂ (coverAct (osajdaBaseGraph k₁) τ v₁') =
      osajdaCoverLbl k₁ u₂ v₂' := by
    calc osajdaCoverLbl k₁ u₂ (coverAct (osajdaBaseGraph k₁) τ v₁')
        = osajdaCoverLbl k₁ (coverAct (osajdaBaseGraph k₁) τ u₁)
            (coverAct (osajdaBaseGraph k₁) τ v₁') := by rw [hu_eq]
      _ = osajdaCoverLbl k₁ u₁ v₁' := hlbl_act
      _ = osajdaCoverLbl k₁ u₂ v₂' := (congrArg Prod.snd he1).trans (congrArg Prod.snd he2).symm
  have hadj_act : coverAdj (osajdaBaseGraph k₁) u₂ (coverAct (osajdaBaseGraph k₁) τ v₁') := by
    rw [← hu_eq]
    exact coverAct_adj (osajdaBaseGraph k₁) τ huv₁
  have hv_eq : coverAct (osajdaBaseGraph k₁) τ v₁' = v₂' :=
    osajdaPresentation.folded k₁ u₂ _ _ hadj_act huv₂ hlbl_eq
  have hc_eq : c₁ = c₂ := by
    rw [← hc₁, ← hc₂, (osajdaBaseGraph k₁).edgeOf_eq_iff]
    refine Or.inl ⟨?_, ?_⟩
    · rw [← hu_eq]; exact (coverProj_coverAct (osajdaBaseGraph k₁) τ u₁).symm
    · rw [← hv_eq]; exact (coverProj_coverAct (osajdaBaseGraph k₁) τ v₁').symm
  let τinv : CoverDeck (osajdaBaseGraph k₁) := τ⁻¹
  let u₃' := coverAct (osajdaBaseGraph k₁) τinv u₃
  let v₃' := coverAct (osajdaBaseGraph k₁) τinv v₃
  have huv₃' : coverAdj (osajdaBaseGraph k₁) u₃' v₃' :=
    coverAct_adj (osajdaBaseGraph k₁) τinv huv₃
  have hlbl3 : osajdaCoverLbl k₁ u₃' v₃' = osajdaCoverLbl k₁ u₃ v₃ :=
    osajdaPresentation.act_lbl k₁ τinv u₃ v₃ huv₃
  refine ⟨u₃', v₃', huv₃', ?_, ?_⟩
  · rw [hc_eq, ← hc₃, (osajdaBaseGraph k₁).edgeOf_eq_iff]
    exact Or.inl ⟨coverProj_coverAct (osajdaBaseGraph k₁) τinv u₃,
      coverProj_coverAct (osajdaBaseGraph k₁) τinv v₃⟩
  · rw [← he3]
    refine Prod.ext ?_ hlbl3
    rw [hτ u₃']
    change R₂.embed (coverAct (osajdaBaseGraph k₁) τ
      (coverAct (osajdaBaseGraph k₁) τ⁻¹ u₃)) = R₂.embed u₃
    rw [← coverAct_mul, mul_inv_cancel, coverAct_one]

/-- Extracting a minimal `CutLadder` from any equality `osajdaWallMk e₁ = osajdaWallMk e₂`
between distinct undirected Cayley edges (assuming injective relator vertex embeddings). -/
theorem exists_min_cutLadder
    (hinj : ∀ (k : ℕ) (v₀ : CoverVert (osajdaBaseGraph k)),
      Function.Injective (osajdaPresentation.embedVertex k v₀))
    {e₁ e₂ : CayleyDirEdge} (heq : osajdaWallMk e₁ = osajdaWallMk e₂)
    (hne : ¬ DirEdgeMatches e₁ e₂) :
    ∃ (m : ℕ) (L : CutLadder m),
      DirEdgeMatches (L.f 0) e₁ ∧ DirEdgeMatches (L.f (Fin.last m)) e₂ := by
  classical
  have hex : ∃ m : ℕ, ∃ f : Fin (m + 1) → CayleyDirEdge,
      DirEdgeMatches (f 0) e₁ ∧ DirEdgeMatches (f (Fin.last m)) e₂ ∧
      ∀ i : Fin m, CutStep (f i.castSucc) (f i.succ) :=
    (osajdaWallMk_eq_iff_cutChain e₁ e₂).mp heq
  let m := Nat.find hex
  obtain ⟨f, h0, hm_end, hsteps⟩ := Nat.find_spec hex
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    have hlast0 : Fin.last m = 0 := Fin.ext (by simp [Fin.last, hm0])
    rw [hlast0] at hm_end
    exact hne (dirEdgeMatches_trans (dirEdgeMatches_symm h0) hm_end)
  let R : Fin m → RelatorTranslate := fun i ↦ (hsteps i).choose
  let c : ∀ i : Fin m, BipartiteEdge (osajdaBaseGraph (R i).k) :=
    fun i ↦ (hsteps i).choose_spec.choose
  have hinL : ∀ i : Fin m, InRelatorCut (R i) (c i) (f i.castSucc) :=
    fun i ↦ (hsteps i).choose_spec.choose_spec.1
  have hinR : ∀ i : Fin m, InRelatorCut (R i) (c i) (f i.succ) :=
    fun i ↦ (hsteps i).choose_spec.choose_spec.2
  have hstep_ne : ∀ i : Fin m, ¬ DirEdgeMatches (f i.castSucc) (f i.succ) := by
    intro i hmatch
    let m' := m - 1
    let f' : Fin (m' + 1) → CayleyDirEdge :=
      fun t ↦ if h : t.val ≤ i.val then f ⟨t.val, by omega⟩ else f ⟨t.val + 1, by omega⟩
    have hmin := Nat.find_min hex (m := m') (by omega)
    apply hmin
    refine ⟨f', ?_, ?_, fun t ↦ ?_⟩
    · have hle0 : 0 ≤ i.val := Nat.zero_le _
      simpa [f', hle0] using h0
    · by_cases hi_last : i.val = m'
      · have hle : m' ≤ i.val := by omega
        have hf'_last : f' (Fin.last m') = f i.castSucc := by
          simp only [f', Fin.val_last, hle, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp [hi_last])
        have hsucc : f i.succ = f (Fin.last m) := by
          congr 1; exact Fin.ext (by simp [Fin.last]; omega)
        rw [hf'_last]
        exact dirEdgeMatches_trans hmatch (hsucc ▸ hm_end)
      · have hnot : ¬ (m' ≤ i.val) := by omega
        have hf'_last : f' (Fin.last m') = f (Fin.last m) := by
          simp only [f', Fin.val_last, hnot, ↓reduceDIte]
          congr 1; exact Fin.ext (by simp [Fin.last]; omega)
        rw [hf'_last]; exact hm_end
    · by_cases ht : t.val < i.val
      · have h1 : t.val ≤ i.val := by omega
        have h2 : t.val + 1 ≤ i.val := by omega
        have ha : f' t.castSucc = f (⟨t.val, by omega⟩ : Fin m).castSucc := by simp [f', h1]
        have hb : f' t.succ = f (⟨t.val, by omega⟩ : Fin m).succ := by simp [f', h2]
        rw [ha, hb]; exact hsteps ⟨t.val, by omega⟩
      · by_cases hEq : t.val = i.val
        · have h1 : t.val ≤ i.val := by omega
          have h2 : ¬ (t.val + 1 ≤ i.val) := by omega
          have ha : f' t.castSucc = f i.castSucc := by
            simp only [f', Fin.val_castSucc, h1, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp [hEq])
          have hb : f' t.succ = f (⟨i.val + 1, by omega⟩ : Fin m).succ := by
            simp only [f', Fin.val_succ, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp; omega)
          rw [ha, hb]
          rcases hsteps ⟨i.val + 1, by omega⟩ with ⟨R', c', hc1, hc2⟩
          have hidx_eq : f i.succ = f (⟨i.val + 1, by omega⟩ : Fin m).castSucc := by
            congr 1
          have hc1' : InRelatorCut R' c' (f i.succ) := hidx_eq.symm ▸ hc1
          exact ⟨R', c', hc1'.of_dirEdgeMatches hmatch, hc2⟩
        · have h1 : ¬ (t.val ≤ i.val) := by omega
          have h2 : ¬ (t.val + 1 ≤ i.val) := by omega
          have ha : f' t.castSucc = f (⟨t.val + 1, by omega⟩ : Fin m).castSucc := by simp [f', h1]
          have hb : f' t.succ = f (⟨t.val + 1, by omega⟩ : Fin m).succ := by
            simp only [f', Fin.val_succ, h2, ↓reduceDIte]
            congr 1
          rw [ha, hb]; exact hsteps ⟨t.val + 1, by omega⟩
  have hadj : ∀ (i : ℕ) (hi : i + 1 < m), ¬ (R ⟨i, by omega⟩).Same (R ⟨i + 1, hi⟩) := by
    intro i hi hsame
    let m' := m - 1
    let f' : Fin (m' + 1) → CayleyDirEdge :=
      fun t ↦ if h : t.val ≤ i then f ⟨t.val, by omega⟩ else f ⟨t.val + 1, by omega⟩
    have hmin := Nat.find_min hex (m := m') (by omega)
    apply hmin
    refine ⟨f', ?_, ?_, fun t ↦ ?_⟩
    · have hle0 : 0 ≤ i := Nat.zero_le _
      simpa [f', hle0] using h0
    · have hnot : ¬ (m' ≤ i) := by omega
      have hf'_last : f' (Fin.last m') = f (Fin.last m) := by
        simp only [f', Fin.val_last, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp [Fin.last]; omega)
      rw [hf'_last]; exact hm_end
    · by_cases ht : t.val < i
      · have h1 : t.val ≤ i := by omega
        have h2 : t.val + 1 ≤ i := by omega
        have ha : f' t.castSucc = f (⟨t.val, by omega⟩ : Fin m).castSucc := by simp [f', h1]
        have hb : f' t.succ = f (⟨t.val, by omega⟩ : Fin m).succ := by simp [f', h2]
        rw [ha, hb]; exact hsteps ⟨t.val, by omega⟩
      · by_cases hEq : t.val = i
        · have h1 : t.val ≤ i := by omega
          have h2 : ¬ (t.val + 1 ≤ i) := by omega
          have ha : f' t.castSucc = f (⟨i, by omega⟩ : Fin m).castSucc := by
            simp only [f', Fin.val_castSucc, h1, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp [hEq])
          have hb : f' t.succ = f (⟨i + 1, hi⟩ : Fin m).succ := by
            simp only [f', Fin.val_succ, h2, ↓reduceDIte]
            congr 1; exact Fin.ext (by simp; omega)
          rw [ha, hb]
          refine ⟨R ⟨i, by omega⟩, c ⟨i, by omega⟩, hinL ⟨i, by omega⟩, ?_⟩
          have hmid_eq : f (⟨i, by omega⟩ : Fin m).succ = f (⟨i + 1, hi⟩ : Fin m).castSucc := by
            congr 1
          exact inRelatorCut_of_same_shared_edge hinj hsame (hinR ⟨i, by omega⟩)
            (hmid_eq ▸ hinL ⟨i + 1, hi⟩) (hinR ⟨i + 1, hi⟩)
        · have h1 : ¬ (t.val ≤ i) := by omega
          have h2 : ¬ (t.val + 1 ≤ i) := by omega
          have ha : f' t.castSucc = f (⟨t.val + 1, by omega⟩ : Fin m).castSucc := by simp [f', h1]
          have hb : f' t.succ = f (⟨t.val + 1, by omega⟩ : Fin m).succ := by
            simp only [f', Fin.val_succ, h2, ↓reduceDIte]
            congr 1
          rw [ha, hb]; exact hsteps ⟨t.val + 1, by omega⟩
  exact ⟨m, ⟨hm1, f, R, c, hinL, hinR, hstep_ne, hadj⟩, h0, hm_end⟩

/-- Given a Cayley geodesic convexity hypothesis on relators, any two vertices in the intersection
of two non-equivalent relator translates `R₁, R₂` lie at graph distance `≤ R₁.k + 2` in `R₁`. -/
theorem relator_inter_withinDist
    (hconv : ∀ (R : RelatorTranslate) (u v : CoverVert (osajdaBaseGraph R.k))
      (w : List (OsajdaAlpha × Bool)),
      IsCayleyGeodesic w → R.embed u * osajdaPresentation.evalGroup w = R.embed v →
      ∃ p : Fin (w.length + 1) → CoverVert (osajdaBaseGraph R.k),
        IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) p ∧
        p 0 = u ∧ p (Fin.last w.length) = v ∧ walkWord (osajdaCoverLbl R.k) p = w)
    {R₁ R₂ : RelatorTranslate} (hnsame : ¬ R₁.Same R₂)
    {u₁ v₁ : CoverVert (osajdaBaseGraph R₁.k)} {u₂ v₂ : CoverVert (osajdaBaseGraph R₂.k)}
    (hu : R₁.embed u₁ = R₂.embed u₂) (hv : R₁.embed v₁ = R₂.embed v₂) :
    WithinDist (osajdaBaseGraph R₁.k) u₁.val.1 v₁.val.1 (R₁.k + 2) := by
  obtain ⟨w, hwy, hgeo⟩ := exists_cayleyGeodesic (R₁.embed u₁) (R₁.embed v₁)
  obtain ⟨p₁, hp₁, h10, h1L, hw1⟩ := hconv R₁ u₁ v₁ w hgeo hwy
  obtain ⟨p₂, hp₂, h20, h2L, hw2⟩ := hconv R₂ u₂ v₂ w hgeo (by rwa [← hu, ← hv])
  have hred_w : IsReducedWord w := hgeo.isReducedWord
  have hred₁ : IsReducedWalk p₁ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₁.k) hp₁).mpr (hw1.symm ▸ hred_w)
  have hred₂ : IsReducedWalk p₂ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₂.k) hp₂).mpr (hw2.symm ▸ hred_w)
  have hlt : 48 * w.length <
      min (osajdaPresentation.girth R₁.k) (osajdaPresentation.girth R₂.k) := by
    by_contra hge; push Not at hge
    exact hnsame (RelatorTranslate.same_of_shared_reduced_walk hp₁ hp₂ hred₁ hred₂
      (hw1.trans hw2.symm) (by rw [h10, h20, hu]) hge)
  have hle : w.length ≤ R₁.k + 2 := by
    have hlt1 : 48 * w.length < osajdaPresentation.girth R₁.k :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    have hg : osajdaPresentation.girth R₁.k = 2 * (24 * (R₁.k + 2)) + 1 := rfl
    rw [hg] at hlt1
    omega
  refine ⟨w.length, fun i ↦ (p₁ i).val.1, hle, fun i ↦ (hp₁ i).1, ?_, ?_⟩
  · simp [h10]
  · simp [h1L]

end MinimalCutLadders

end Group
