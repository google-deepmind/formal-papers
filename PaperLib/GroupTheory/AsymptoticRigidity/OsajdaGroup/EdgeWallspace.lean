module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GraphicalLabeling
public import PaperLib.GroupTheory.AsymptoticRigidity.WallspaceHaagerup

import Mathlib.Algebra.Group.Opposite
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Edge-Equivalence Wallspace on the Osajda Graphical Small-Cancellation Group

Constructs the canonical Arzhantseva–Osajda edge-equivalence wallspace
`Group.osajdaWallspace` on `Group.OsajdaGroup := osajdaPresentation.PGroup`.

Two oriented Cayley edges are identified when they are opposite orientations of the same
undirected edge or when they arise from two edges in the same cut `C_e` of a relator translate
`h · CoverVert (osajdaBaseGraph k)`. Because every closed walk in `CoverVert (osajdaBaseGraph k)`
crosses each cut an even number of times, the mod-2 crossing parity along words factors
unconditionally through `osajdaPresentation.PGroup`, producing genuine two-sided walls,
a wallspace structure `osajdaWallspace_isWallspace`, and an equivariant wallspace action
`osajdaWallspace_isEquivariant`.

## Main declarations

* `Group.OsajdaGroup`: abbreviation for `osajdaPresentation.PGroup`.
* `Group.OsajdaCutRel`, `Group.OsajdaWallId`, `Group.osajdaWallMk`: edge-equivalence relation
  and wall index quotient.
* `Group.cutWall`: canonical wall index associated to a relator cut `e ∈ BipartiteEdge Z_k`.
* `Group.wordCrossParity`, `Group.osajdaWallParity`: mod-2 crossing parity of words and group
  elements across a wall `Λ : OsajdaWallId`.
* `Group.osajdaWallspace`, `Group.osajdaWallspace_isWallspace`,
  `Group.osajdaWallspace_isEquivariant`: the equivariant indexed wallspace on `OsajdaGroup`.
-/

@[expose] public section

namespace Group

section WallQuotient

/-- The graphical `C'(1/48)` group presented by `osajdaPresentation`. -/
abbrev OsajdaGroup : Type := osajdaPresentation.PGroup

/-- Oriented edges of the Cayley graph of `OsajdaGroup` over `OsajdaAlpha`. -/
abbrev CayleyDirEdge : Type := OsajdaGroup × (OsajdaAlpha × Bool)

/-- Classical boolean equality test avoiding `DecidableEq` typeclass arguments. -/
noncomputable def eqBool {α : Type*} (x y : α) : Bool := by
  classical
  exact decide (x = y)

/-- `eqBool x y = true` iff `x = y`. -/
@[simp] theorem eqBool_eq_true {α : Type*} (x y : α) : eqBool x y = true ↔ x = y := by
  classical
  simp [eqBool]

/-- `eqBool x y = false` iff `x ≠ y`. -/
@[simp] theorem eqBool_eq_false {α : Type*} (x y : α) : eqBool x y = false ↔ x ≠ y := by
  classical
  simp [eqBool]

/-- Reflexivity of `eqBool`. -/
@[simp] theorem eqBool_self {α : Type*} (x : α) : eqBool x x = true := by
  simp

/-- Generating relation for edge-equivalence walls on `Cay(OsajdaGroup, OsajdaAlpha)`:
identifies opposite orientations of the same Cayley edge and edges belonging to the same
relator cut `h · C_e` of any relator translate `h · CoverVert (osajdaBaseGraph k)`. -/
inductive OsajdaCutRel : CayleyDirEdge → CayleyDirEdge → Prop
  | flip (g : OsajdaGroup) (a : OsajdaAlpha × Bool) :
      OsajdaCutRel (g, a) (g * osajdaPresentation.mkQuot (evalLetter a), flipLetter a)
  | cut (k : ℕ) (h : OsajdaGroup) (v₀ u₁ v₁ u₂ v₂ : CoverVert (osajdaBaseGraph k))
      (h₁ : coverAdj (osajdaBaseGraph k) u₁ v₁) (h₂ : coverAdj (osajdaBaseGraph k) u₂ v₂)
      (he : (osajdaBaseGraph k).edgeOf u₁.val.1 v₁.val.1 h₁.1 =
        (osajdaBaseGraph k).edgeOf u₂.val.1 v₂.val.1 h₂.1) :
      OsajdaCutRel
        (h * osajdaPresentation.embedVertex k v₀ u₁, osajdaCoverLbl k u₁ v₁)
        (h * osajdaPresentation.embedVertex k v₀ u₂, osajdaCoverLbl k u₂ v₂)

/-- Wall index type: equivalence classes of Cayley edges under `OsajdaCutRel`. -/
def OsajdaWallId : Type := Quot OsajdaCutRel

/-- Quotient map sending an oriented Cayley edge to its wall equivalence class. -/
def osajdaWallMk (e : CayleyDirEdge) : OsajdaWallId := Quot.mk OsajdaCutRel e

/-- Definitional unfolding of `Group.osajdaWallMk`. -/
theorem osajdaWallMk_def (e : CayleyDirEdge) : osajdaWallMk e = Quot.mk OsajdaCutRel e := rfl

/-- Opposite orientations of a Cayley edge represent the same wall. -/
theorem osajdaWallMk_flip (g : OsajdaGroup) (a : OsajdaAlpha × Bool) :
    osajdaWallMk (g * osajdaPresentation.mkQuot (evalLetter a), flipLetter a) =
      osajdaWallMk (g, a) :=
  (Quot.sound (OsajdaCutRel.flip g a)).symm

/-- Two edges in the same cut of a relator translate represent the same wall. -/
theorem osajdaWallMk_cut (k : ℕ) (h : OsajdaGroup)
    (v₀ u₁ v₁ u₂ v₂ : CoverVert (osajdaBaseGraph k))
    (h₁ : coverAdj (osajdaBaseGraph k) u₁ v₁) (h₂ : coverAdj (osajdaBaseGraph k) u₂ v₂)
    (he : (osajdaBaseGraph k).edgeOf u₁.val.1 v₁.val.1 h₁.1 =
      (osajdaBaseGraph k).edgeOf u₂.val.1 v₂.val.1 h₂.1) :
    osajdaWallMk (h * osajdaPresentation.embedVertex k v₀ u₁, osajdaCoverLbl k u₁ v₁) =
      osajdaWallMk (h * osajdaPresentation.embedVertex k v₀ u₂, osajdaCoverLbl k u₂ v₂) :=
  Quot.sound (OsajdaCutRel.cut k h v₀ u₁ v₁ u₂ v₂ h₁ h₂ he)

/-- `OsajdaCutRel` is invariant under left translation by `OsajdaGroup`. -/
theorem osajdaCutRel_mul_left (g : OsajdaGroup) {e₁ e₂ : CayleyDirEdge}
    (hrel : OsajdaCutRel e₁ e₂) :
    OsajdaCutRel (g * e₁.1, e₁.2) (g * e₂.1, e₂.2) := by
  cases hrel with
  | flip x a =>
    simpa [mul_assoc] using OsajdaCutRel.flip (g * x) a
  | cut k h v₀ u₁ v₁ u₂ v₂ h₁ h₂ he =>
    simpa [mul_assoc] using OsajdaCutRel.cut k (g * h) v₀ u₁ v₁ u₂ v₂ h₁ h₂ he

/-- Left translation action of `OsajdaGroup` on `OsajdaWallId`. -/
noncomputable def smulWallId (g : OsajdaGroup) (Λ : OsajdaWallId) : OsajdaWallId :=
  Quot.lift (fun e : CayleyDirEdge ↦ osajdaWallMk (g * e.1, e.2))
    (fun _ _ hrel ↦ Quot.sound (osajdaCutRel_mul_left g hrel)) Λ

noncomputable instance instSMulWallId : SMul OsajdaGroup OsajdaWallId where
  smul := smulWallId

/-- Left translation on `osajdaWallMk`. -/
@[simp] theorem smul_osajdaWallMk (g x : OsajdaGroup) (a : OsajdaAlpha × Bool) :
    g • osajdaWallMk (x, a) = osajdaWallMk (g * x, a) := rfl

noncomputable instance instMulActionWallId : MulAction OsajdaGroup OsajdaWallId where
  one_smul Λ := by
    refine Quot.inductionOn Λ fun ⟨x, a⟩ ↦ ?_
    change osajdaWallMk (1 * x, a) = osajdaWallMk (x, a)
    rw [one_mul]
  mul_smul g₁ g₂ Λ := by
    refine Quot.inductionOn Λ fun ⟨x, a⟩ ↦ ?_
    change osajdaWallMk ((g₁ * g₂) * x, a) = osajdaWallMk (g₁ * (g₂ * x), a)
    rw [mul_assoc]

/-- Surjectivity of `coverProj` onto `Z.V`: every base vertex lifts to `CoverVert Z`. -/
private lemma exists_coverVert_of_base (k : ℕ) (x : (osajdaBaseGraph k).V) :
    ∃ u : CoverVert (osajdaBaseGraph k), u.val.1 = x := by
  let Z := osajdaBaseGraph k
  induction Z.connected (coverBase Z) x with
  | refl => exact ⟨coverBaseVert Z, rfl⟩
  | @tail y z _ hyz ih =>
    rcases ih with ⟨u, hu⟩
    have hadj : Z.adj u.val.1 z := hu.symm ▸ hyz
    exact ⟨⟨(z, xorVec Z u.val.2 (edgeVec Z (Z.edgeOf u.val.1 z hadj))),
      Relation.ReflTransGen.tail u.property ⟨hadj, rfl⟩⟩, rfl⟩

/-- Every base edge `e : BipartiteEdge (osajdaBaseGraph k)` lifts to an edge in
`CoverVert (osajdaBaseGraph k)`. -/
theorem exists_coverEdge_of_bipartiteEdge (k : ℕ) (e : BipartiteEdge (osajdaBaseGraph k)) :
    ∃ (u v : CoverVert (osajdaBaseGraph k)) (h : coverAdj (osajdaBaseGraph k) u v),
      (osajdaBaseGraph k).edgeOf u.val.1 v.val.1 h.1 = e := by
  let Z := osajdaBaseGraph k
  obtain ⟨u, hu1⟩ := exists_coverVert_of_base k e.val.1
  have hadj_uv : Z.adj u.val.1 e.val.2 := hu1.symm ▸ e.property.2.2
  let vAmb : Z.V × (BipartiteEdge Z → Bool) :=
    (e.val.2, xorVec Z u.val.2 (edgeVec Z (Z.edgeOf u.val.1 e.val.2 hadj_uv)))
  have huv_amb : ambientAdj Z u.val vAmb := ⟨hadj_uv, rfl⟩
  let v : CoverVert Z := ⟨vAmb, Relation.ReflTransGen.tail u.property huv_amb⟩
  have huv : coverAdj Z u v := huv_amb
  refine ⟨u, v, huv, ?_⟩
  apply Subtype.ext
  have hval := Z.edgeOf_val huv.1
  rcases hval with h1 | h2
  · rw [h1, hu1]
  · have hside_l : Z.side (Z.edgeOf u.val.1 v.val.1 huv.1).val.1 = false :=
      (Z.edgeOf u.val.1 v.val.1 huv.1).property.1
    rw [h2] at hside_l
    have hv1 : v.val.1 = e.val.2 := rfl
    rw [hv1, e.property.2.1] at hside_l
    exact Bool.noConfusion hside_l

/-- Chosen lift start vertex of a base edge `e` in `CoverVert (osajdaBaseGraph k)`. -/
noncomputable def cutRepU (k : ℕ) (e : BipartiteEdge (osajdaBaseGraph k)) :
    CoverVert (osajdaBaseGraph k) :=
  (exists_coverEdge_of_bipartiteEdge k e).choose

/-- Chosen lift end vertex of a base edge `e` in `CoverVert (osajdaBaseGraph k)`. -/
noncomputable def cutRepV (k : ℕ) (e : BipartiteEdge (osajdaBaseGraph k)) :
    CoverVert (osajdaBaseGraph k) :=
  (exists_coverEdge_of_bipartiteEdge k e).choose_spec.choose

/-- Adjacency of the chosen lift edge `(cutRepU k e, cutRepV k e)`. -/
private lemma cutRep_adj (k : ℕ) (e : BipartiteEdge (osajdaBaseGraph k)) :
    coverAdj (osajdaBaseGraph k) (cutRepU k e) (cutRepV k e) :=
  (exists_coverEdge_of_bipartiteEdge k e).choose_spec.choose_spec.choose

/-- Projection of the chosen lift edge `(cutRepU k e, cutRepV k e)` equals `e`. -/
private lemma cutRep_edgeOf (k : ℕ) (e : BipartiteEdge (osajdaBaseGraph k)) :
    (osajdaBaseGraph k).edgeOf (cutRepU k e).val.1 (cutRepV k e).val.1 (cutRep_adj k e).1 = e :=
  (exists_coverEdge_of_bipartiteEdge k e).choose_spec.choose_spec.choose_spec

/-- Canonical wall index associated to cut `e : BipartiteEdge (osajdaBaseGraph k)` in the
relator translate anchored at `(h, v₀)`. -/
noncomputable def cutWall (k : ℕ) (h : OsajdaGroup) (v₀ : CoverVert (osajdaBaseGraph k))
    (e : BipartiteEdge (osajdaBaseGraph k)) : OsajdaWallId :=
  osajdaWallMk (h * osajdaPresentation.embedVertex k v₀ (cutRepU k e),
    osajdaCoverLbl k (cutRepU k e) (cutRepV k e))

/-- Every edge `(u, v)` of `CoverVert (osajdaBaseGraph k)` projecting to `e` represents
`cutWall k h v₀ e`. -/
theorem osajdaWallMk_eq_cutWall (k : ℕ) (h : OsajdaGroup) (v₀ : CoverVert (osajdaBaseGraph k))
    {u v : CoverVert (osajdaBaseGraph k)} (huv : coverAdj (osajdaBaseGraph k) u v) :
    osajdaWallMk (h * osajdaPresentation.embedVertex k v₀ u, osajdaCoverLbl k u v) =
      cutWall k h v₀ ((osajdaBaseGraph k).edgeOf u.val.1 v.val.1 huv.1) := by
  let e := (osajdaBaseGraph k).edgeOf u.val.1 v.val.1 huv.1
  exact osajdaWallMk_cut k h v₀ u v (cutRepU k e) (cutRepV k e)
    huv (cutRep_adj k e) (cutRep_edgeOf k e).symm

/-- Left translation equivariance of `cutWall`. -/
@[simp] theorem smul_cutWall (g : OsajdaGroup) (k : ℕ) (h : OsajdaGroup)
    (v₀ : CoverVert (osajdaBaseGraph k)) (e : BipartiteEdge (osajdaBaseGraph k)) :
    g • cutWall k h v₀ e = cutWall k (g * h) v₀ e := by
  dsimp only [cutWall]
  rw [smul_osajdaWallMk, mul_assoc]

end WallQuotient

section CrossingParity

/-- Mod-2 crossing parity of a word `w` starting at `g : OsajdaGroup` across wall `Λ`. -/
noncomputable def wordCrossParity (Λ : OsajdaWallId) :
    OsajdaGroup → List (OsajdaAlpha × Bool) → Bool
  | _, [] => false
  | g, a :: t =>
      xor (eqBool (osajdaWallMk (g, a)) Λ)
        (wordCrossParity Λ (g * osajdaPresentation.mkQuot (evalLetter a)) t)

/-- `wordCrossParity` on the empty word is `false`. -/
@[simp] theorem wordCrossParity_nil (Λ : OsajdaWallId) (g : OsajdaGroup) :
    wordCrossParity Λ g [] = false := rfl

/-- `wordCrossParity` on a cons word. -/
@[simp] theorem wordCrossParity_cons (Λ : OsajdaWallId) (g : OsajdaGroup)
    (a : OsajdaAlpha × Bool) (t : List (OsajdaAlpha × Bool)) :
    wordCrossParity Λ g (a :: t) =
      xor (eqBool (osajdaWallMk (g, a)) Λ)
        (wordCrossParity Λ (g * osajdaPresentation.mkQuot (evalLetter a)) t) := rfl

/-- `wordCrossParity` on a single-letter word. -/
theorem wordCrossParity_singleton (Λ : OsajdaWallId) (g : OsajdaGroup)
    (a : OsajdaAlpha × Bool) :
    wordCrossParity Λ g [a] = eqBool (osajdaWallMk (g, a)) Λ := by
  simp [wordCrossParity]

/-- `evalGroup` on a cons word splits off the head letter. -/
private lemma evalGroup_cons (a : OsajdaAlpha × Bool) (t : List (OsajdaAlpha × Bool)) :
    osajdaPresentation.evalGroup (a :: t) =
      osajdaPresentation.mkQuot (evalLetter a) * osajdaPresentation.evalGroup t := by
  rw [GraphicalPresentation.evalGroup_def, GraphicalPresentation.evalGroup_def,
    evalWord_def, evalWord_def, List.map_cons, List.prod_cons, map_mul]

/-- `wordCrossParity` is additive (mod 2) under list concatenation. -/
@[simp] theorem wordCrossParity_append (Λ : OsajdaWallId) (g : OsajdaGroup)
    (w₁ w₂ : List (OsajdaAlpha × Bool)) :
    wordCrossParity Λ g (w₁ ++ w₂) =
      xor (wordCrossParity Λ g w₁)
        (wordCrossParity Λ (g * osajdaPresentation.evalGroup w₁) w₂) := by
  induction w₁ generalizing g with
  | nil => simp [wordCrossParity]
  | cons a t ih =>
    simp only [List.cons_append, wordCrossParity_cons, ih]
    rw [evalGroup_cons, ← mul_assoc, Bool.xor_assoc]

/-- Left translation invariance of `wordCrossParity`. -/
@[simp] theorem wordCrossParity_smul (x : OsajdaGroup) (Λ : OsajdaWallId) (g : OsajdaGroup)
    (w : List (OsajdaAlpha × Bool)) :
    wordCrossParity (x • Λ) (x * g) w = wordCrossParity Λ g w := by
  induction w generalizing g with
  | nil => rfl
  | cons a t ih =>
    simp only [wordCrossParity_cons, mul_assoc]
    have heq : eqBool (osajdaWallMk (x * g, a)) (x • Λ) = eqBool (osajdaWallMk (g, a)) Λ := by
      rw [← smul_osajdaWallMk]
      by_cases h : osajdaWallMk (g, a) = Λ
      · rw [h, eqBool_self, eqBool_self]
      · have h2 : x • osajdaWallMk (g, a) ≠ x • Λ := fun hEq ↦ h <| by
          have := congrArg (x⁻¹ • ·) hEq
          simpa using this
        rw [(eqBool_eq_false _ _).mpr h, (eqBool_eq_false _ _).mpr h2]
    rw [heq, ih]

/-- Parity of the cardinality of a `Finset` when toggling membership of one element. -/
private lemma card_parity_toggle {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    ((if a ∈ s then s.erase a else insert a s).card % 2 == 1) =
      !(s.card % 2 == 1) := by
  have hmod : s.card % 2 = 0 ∨ s.card % 2 = 1 := by omega
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha, Finset.card_erase_of_mem ha]
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
    rcases hmod with h | h
    · have h1 : (s.card - 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (s.card - 1) % 2 = 0 := by omega
      simp [h, h0]
  · rw [ite_eq_right ha, Finset.card_insert_of_notMem ha]
    rcases hmod with h | h
    · have h1 : (s.card + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h0 : (s.card + 1) % 2 = 0 := by omega
      simp [h, h0]

/-- Exact cut-parity formula for `wordCrossParity` along any walk in
`CoverVert (osajdaBaseGraph k)`.
The mod-2 crossing count across wall `Λ` equals the parity of the number of base edges `e` whose
homology coordinate differs between the endpoints of `p` and whose cut maps to `Λ`. -/
theorem wordCrossParity_relatorWalk (k : ℕ) (Λ : OsajdaWallId) (h : OsajdaGroup) :
    ∀ {L : ℕ} (p : Fin (L + 1) → CoverVert (osajdaBaseGraph k)),
      IsGraphWalk (coverAdj (osajdaBaseGraph k)) p →
      wordCrossParity Λ h (walkWord (osajdaCoverLbl k) p) =
        ((Finset.univ.filter (fun e : BipartiteEdge (osajdaBaseGraph k) ↦
          eqBool (cutWall k h (p 0) e) Λ = true ∧
            (p 0).val.2 e ≠ (p (Fin.last L)).val.2 e)).card % 2 == 1) := by
  intro L
  induction L with
  | zero =>
    intro p _
    have hemp : Finset.univ.filter (fun e : BipartiteEdge (osajdaBaseGraph k) ↦
        eqBool (cutWall k h (p 0) e) Λ = true ∧
          (p 0).val.2 e ≠ (p (Fin.last 0)).val.2 e) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.2 rfl
    have hnil : walkWord (osajdaCoverLbl k) p = [] := by
      rw [walkWord_def, List.finRange_zero, List.map_nil]
    rw [hnil, hemp, Finset.card_empty]
    rfl
  | succ L ih =>
    intro p hp
    let Z := osajdaBaseGraph k
    let p' : Fin (L + 1) → CoverVert Z := fun i ↦ p i.castSucc
    have hp' : IsGraphWalk (coverAdj Z) p' := fun i ↦ hp i.castSucc
    have hstep : coverAdj Z (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) := by
      have hlast := hp (Fin.last L)
      simpa [Fin.succ_last] using hlast
    have hword_split : walkWord (osajdaCoverLbl k) p =
        walkWord (osajdaCoverLbl k) p' ++
          [osajdaCoverLbl k (p (Fin.last L).castSucc) (p (Fin.last (L + 1)))] := by
      apply List.ext_getElem
      · rw [List.length_append, walkWord_length, walkWord_length, List.length_singleton]
      · intro i h1 h2
        have hi : i < L + 1 := by rwa [walkWord_length] at h1
        by_cases hlt : i < L
        · rw [List.getElem_append_left (by rw [walkWord_length]; exact hlt)]
          simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
            p', Fin.castSucc_mk, Fin.succ_mk]
        · have heq : i = L := by omega
          rw [List.getElem_append_right (by rw [walkWord_length]; omega)]
          have hsub : i - (walkWord (osajdaCoverLbl k) p').length = 0 := by
            rw [walkWord_length]; omega
          simp only [hsub, List.getElem_cons_zero]
          simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
          have hc1 : (⟨i, hi⟩ : Fin (L + 1)).castSucc = (Fin.last L).castSucc :=
            Fin.ext (by simp [Fin.last, heq])
          have hc2 : (⟨i, hi⟩ : Fin (L + 1)).succ = Fin.last (L + 1) :=
            Fin.ext (by simp [Fin.last, heq])
          rw [hc1, hc2]
    rw [hword_split, wordCrossParity_append, wordCrossParity_singleton]
    have heval : osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl k) p') =
        osajdaPresentation.embedVertex k (p 0) (p (Fin.last L).castSucc) :=
      (osajdaPresentation.embedVertex_eq_of_walk (r := k) hp' rfl rfl).symm
    rw [heval, osajdaWallMk_eq_cutWall k h (p 0) hstep, ih p' hp']
    let e₀ : BipartiteEdge Z := Z.edgeOf (p (Fin.last L).castSucc).val.1
      (p (Fin.last (L + 1))).val.1 hstep.1
    let S' : Finset (BipartiteEdge Z) := Finset.univ.filter fun e ↦
      eqBool (cutWall k h (p 0) e) Λ = true ∧ (p 0).val.2 e ≠ (p (Fin.last L).castSucc).val.2 e
    let S : Finset (BipartiteEdge Z) := Finset.univ.filter fun e ↦
      eqBool (cutWall k h (p 0) e) Λ = true ∧ (p 0).val.2 e ≠ (p (Fin.last (L + 1))).val.2 e
    change xor (S'.card % 2 == 1) (eqBool (cutWall k h (p 0) e₀) Λ) = (S.card % 2 == 1)
    have hflip : ∀ e : BipartiteEdge Z,
        (p (Fin.last (L + 1))).val.2 e =
          xor ((p (Fin.last L).castSucc).val.2 e) (decide (e = e₀)) := fun e ↦
      congrFun hstep.2 e
    by_cases hcut : eqBool (cutWall k h (p 0) e₀) Λ = true
    · rw [hcut, Bool.xor_true]
      have hS_eq : S = if e₀ ∈ S' then S'.erase e₀ else insert e₀ S' := by
        ext e
        by_cases he : e = e₀
        · subst he
          have hfl := hflip e₀
          simp only [decide_true, Bool.xor_true] at hfl
          by_cases hmem : e₀ ∈ S'
          · rw [ite_eq_left hmem]
            have hne : (p 0).val.2 e₀ ≠ (p (Fin.last L).castSucc).val.2 e₀ :=
              (Finset.mem_filter.mp hmem).2.2
            have heq_end : (p 0).val.2 e₀ = (p (Fin.last (L + 1))).val.2 e₀ := by
              rw [hfl]
              cases h0b : (p 0).val.2 e₀ <;> cases hLb : (p (Fin.last L).castSucc).val.2 e₀ <;>
                rw [h0b, hLb] at hne <;> simp at hne ⊢
            simp only [S, Finset.mem_filter, Finset.mem_univ, Finset.mem_erase,
              ne_eq, not_true_eq_false, false_and, heq_end, and_false]
          · rw [ite_eq_right hmem]
            have hsame : (p 0).val.2 e₀ = (p (Fin.last L).castSucc).val.2 e₀ := by
              by_contra hne
              exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut, hne⟩)
            have hne_end : (p 0).val.2 e₀ ≠ (p (Fin.last (L + 1))).val.2 e₀ := by
              rw [hfl, hsame]; cases (p (Fin.last L).castSucc).val.2 e₀ <;> simp
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              true_or, hcut]
            exact ⟨fun _ ↦ trivial, fun _ ↦ hne_end⟩
        · have hfl := hflip e
          simp only [decide_eq_false he, Bool.xor_false] at hfl
          by_cases hmem : e₀ ∈ S'
          · rw [ite_eq_left hmem]
            simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              ne_eq, he, not_false_eq_true, hfl]
          · rw [ite_eq_right hmem]
            simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              he, false_or, hfl]
      rw [hS_eq, card_parity_toggle]
    · have hfalse : eqBool (cutWall k h (p 0) e₀) Λ = false :=
        Bool.eq_false_iff.mpr hcut
      rw [hfalse, Bool.xor_false]
      have hS_eq : S = S' := by
        ext e
        by_cases he : e = e₀
        · subst he
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, hfalse,
            Bool.false_eq_true, false_and]
        · have hfl := hflip e
          simp only [decide_eq_false he, Bool.xor_false] at hfl
          simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, hfl]
      rw [hS_eq]

/-- Every closed walk in `CoverVert (osajdaBaseGraph k)` has `wordCrossParity = false` across
every wall `Λ`. -/
theorem wordCrossParity_closed_relatorWalk (k : ℕ) (Λ : OsajdaWallId) (h : OsajdaGroup)
    {L : ℕ} (p : Fin (L + 1) → CoverVert (osajdaBaseGraph k))
    (hp : IsGraphWalk (coverAdj (osajdaBaseGraph k)) p) (hclosed : p 0 = p (Fin.last L)) :
    wordCrossParity Λ h (walkWord (osajdaCoverLbl k) p) = false := by
  rw [wordCrossParity_relatorWalk k Λ h p hp, hclosed]
  have hemp : Finset.univ.filter (fun e : BipartiteEdge (osajdaBaseGraph k) ↦
      eqBool (cutWall k h (p (Fin.last L)) e) Λ = true ∧
        (p (Fin.last L)).val.2 e ≠ (p (Fin.last L)).val.2 e) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ h.2 rfl
  rw [hemp, Finset.card_empty]
  rfl

/-- Single-generator permutation of `OsajdaGroup × Bool` tracking right multiplication by `s`
together with mod-2 crossing of wall `Λ`. -/
noncomputable def wallStepPerm (Λ : OsajdaWallId) (s : OsajdaAlpha) :
    Equiv.Perm (OsajdaGroup × Bool) where
  toFun p :=
    (p.1 * osajdaPresentation.mkQuot (FreeGroup.of s),
      xor p.2 (eqBool (osajdaWallMk (p.1, (s, true))) Λ))
  invFun p :=
    (p.1 * (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹,
      xor p.2 (eqBool (osajdaWallMk (p.1 * (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹,
        (s, true))) Λ))
  left_inv := by
    rintro ⟨g, b⟩
    apply Prod.ext
    · simp
    · simp
  right_inv := by
    rintro ⟨g, b⟩
    apply Prod.ext
    · simp
    · simp

/-- Free-group homomorphism into `(Equiv.Perm (OsajdaGroup × Bool))ᵐᵒᵖ` tracking wall crossings
across `Λ`. -/
noncomputable def wallFreeHom (Λ : OsajdaWallId) :
    FreeGroup OsajdaAlpha →* (Equiv.Perm (OsajdaGroup × Bool))ᵐᵒᵖ :=
  FreeGroup.lift fun s ↦ MulOpposite.op (wallStepPerm Λ s)

/-- Action of `wallFreeHom Λ` on a signed letter `evalLetter a`. -/
theorem wallFreeHom_evalLetter (Λ : OsajdaWallId) (a : OsajdaAlpha × Bool)
    (g : OsajdaGroup) (b : Bool) :
    (wallFreeHom Λ (evalLetter a)).unop (g, b) =
      (g * osajdaPresentation.mkQuot (evalLetter a),
        xor b (eqBool (osajdaWallMk (g, a)) Λ)) := by
  rcases a with ⟨s, dir⟩
  cases dir with
  | true =>
    have hev : evalLetter (s, true) = FreeGroup.of s := by rw [evalLetter_def]; rfl
    rw [hev]
    simp [wallFreeHom, wallStepPerm]
  | false =>
    have hev : evalLetter (s, false) = (FreeGroup.of s)⁻¹ := by rw [evalLetter_def]; rfl
    rw [hev]
    have hmk : osajdaPresentation.mkQuot (FreeGroup.of s)⁻¹ =
        (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹ := map_inv _ _
    have hflip : osajdaWallMk (g * (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹, (s, true)) =
        osajdaWallMk (g, (s, false)) := by
      have hf := osajdaWallMk_flip g (s, false)
      have hfl : flipLetter (s, false) = (s, true) := by rw [flipLetter_def]; rfl
      rw [hev, hmk, hfl] at hf
      exact hf
    rw [hmk]
    change (g * (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹,
      xor b (eqBool (osajdaWallMk (g * (osajdaPresentation.mkQuot (FreeGroup.of s))⁻¹,
        (s, true))) Λ)) = _
    rw [hflip]

/-- Action of `wallFreeHom Λ` on a word `evalWord w`. -/
theorem wallFreeHom_evalWord (Λ : OsajdaWallId) (w : List (OsajdaAlpha × Bool))
    (g : OsajdaGroup) (b : Bool) :
    (wallFreeHom Λ (evalWord w)).unop (g, b) =
      (g * osajdaPresentation.evalGroup w, xor b (wordCrossParity Λ g w)) := by
  induction w generalizing g b with
  | nil =>
    simp [wordCrossParity]
  | cons a t ih =>
    have hmul : (wallFreeHom Λ (evalWord (a :: t))).unop (g, b) =
        (wallFreeHom Λ (evalWord t)).unop ((wallFreeHom Λ (evalLetter a)).unop (g, b)) := by
      have h1 : evalWord (a :: t) = evalLetter a * evalWord t := by
        rw [evalWord_def, evalWord_def, List.map_cons, List.prod_cons]
      rw [h1, map_mul, MulOpposite.unop_mul]
      rfl
    rw [hmul, wallFreeHom_evalLetter, ih, evalGroup_cons, mul_assoc, Bool.xor_assoc]
    rfl

/-- Every relator word of `osajdaPresentation` lies in the kernel of `wallFreeHom Λ`. -/
theorem wallFreeHom_eq_one_of_mem_relatorWords (Λ : OsajdaWallId)
    {r : FreeGroup OsajdaAlpha} (hr : r ∈ osajdaPresentation.relatorWords) :
    wallFreeHom Λ r = 1 := by
  rcases hr with ⟨k, L, p, hp, hclosed, rfl⟩
  have h1 : osajdaPresentation.evalGroup (walkWord (osajdaPresentation.lbl k) p) = 1 :=
    osajdaPresentation.evalGroup_eq_one_of_closed_walk (r := k) hp hclosed
  have h2 : wordCrossParity Λ = wordCrossParity Λ := rfl
  apply MulOpposite.unop_injective
  ext ⟨g, b⟩
  · change ((wallFreeHom Λ (evalWord (walkWord (osajdaPresentation.lbl k) p))).unop (g, b)).1 = g
    rw [wallFreeHom_evalWord, h1, mul_one]
  · change ((wallFreeHom Λ (evalWord (walkWord (osajdaPresentation.lbl k) p))).unop (g, b)).2 = b
    rw [wallFreeHom_evalWord]
    have hpar : wordCrossParity Λ g (walkWord (osajdaPresentation.lbl k) p) = false :=
      wordCrossParity_closed_relatorWalk k Λ g p hp hclosed
    rw [hpar, Bool.xor_false]

/-- Group homomorphism `OsajdaGroup →* (Equiv.Perm (OsajdaGroup × Bool))ᵐᵒᵖ` induced by
`wallFreeHom Λ`. -/
noncomputable def wallGroupHom (Λ : OsajdaWallId) :
    OsajdaGroup →* (Equiv.Perm (OsajdaGroup × Bool))ᵐᵒᵖ :=
  QuotientGroup.lift (Subgroup.normalClosure osajdaPresentation.relatorWords) (wallFreeHom Λ)
    (by
      intro x hx
      have hsub : Subgroup.normalClosure osajdaPresentation.relatorWords ≤
          (wallFreeHom Λ).ker :=
        Subgroup.normalClosure_le_normal fun r hr ↦ wallFreeHom_eq_one_of_mem_relatorWords Λ hr
      exact hsub hx)

/-- Evaluation of `wallGroupHom Λ` on `osajdaPresentation.evalGroup w`. -/
theorem wallGroupHom_evalGroup (Λ : OsajdaWallId) (w : List (OsajdaAlpha × Bool))
    (g : OsajdaGroup) (b : Bool) :
    (wallGroupHom Λ (osajdaPresentation.evalGroup w)).unop (g, b) =
      (g * osajdaPresentation.evalGroup w, xor b (wordCrossParity Λ g w)) := by
  change (wallFreeHom Λ (evalWord w)).unop (g, b) = _
  exact wallFreeHom_evalWord Λ w g b

/-- Mod-2 crossing parity `osajdaWallParity Λ g : Bool` of a group element `g` across wall `Λ`
relative to `1 : OsajdaGroup`. -/
noncomputable def osajdaWallParity (Λ : OsajdaWallId) (g : OsajdaGroup) : Bool :=
  ((wallGroupHom Λ g).unop (1, false)).2

/-- Definitional unfolding of `Group.osajdaWallParity`. -/
theorem osajdaWallParity_def (Λ : OsajdaWallId) (g : OsajdaGroup) :
    osajdaWallParity Λ g = ((wallGroupHom Λ g).unop (1, false)).2 := rfl

/-- Crossing parity at `1` is `false`. -/
@[simp] theorem osajdaWallParity_one (Λ : OsajdaWallId) : osajdaWallParity Λ 1 = false := by
  simp [osajdaWallParity]

/-- Crossing parity of `evalGroup w` equals `wordCrossParity Λ 1 w`. -/
theorem osajdaWallParity_evalGroup (Λ : OsajdaWallId) (w : List (OsajdaAlpha × Bool)) :
    osajdaWallParity Λ (osajdaPresentation.evalGroup w) = wordCrossParity Λ 1 w := by
  simp [osajdaWallParity, wallGroupHom_evalGroup]

/-- Right multiplication by `evalGroup w` shifts `osajdaWallParity` by `wordCrossParity`. -/
theorem osajdaWallParity_mul_evalGroup (Λ : OsajdaWallId) (g : OsajdaGroup)
    (w : List (OsajdaAlpha × Bool)) :
    osajdaWallParity Λ (g * osajdaPresentation.evalGroup w) =
      xor (osajdaWallParity Λ g) (wordCrossParity Λ g w) := by
  obtain ⟨wg, rfl⟩ := osajdaPresentation.exists_word_evalGroup g
  rw [← osajdaPresentation.evalGroup_append, osajdaWallParity_evalGroup,
    osajdaWallParity_evalGroup, wordCrossParity_append, one_mul]

/-- Right multiplication by a single signed letter flips `osajdaWallParity Λ` iff the step crosses
`Λ`. -/
theorem osajdaWallParity_mul_letter (Λ : OsajdaWallId) (g : OsajdaGroup)
    (a : OsajdaAlpha × Bool) :
    osajdaWallParity Λ (g * osajdaPresentation.mkQuot (evalLetter a)) =
      xor (osajdaWallParity Λ g) (eqBool (osajdaWallMk (g, a)) Λ) := by
  have h := osajdaWallParity_mul_evalGroup Λ g [a]
  rw [GraphicalPresentation.evalGroup_def, evalWord_singleton] at h
  simpa using h

/-- Equivariant cocycle identity for `osajdaWallParity`. -/
theorem osajdaWallParity_smul_mul (Λ : OsajdaWallId) (g x : OsajdaGroup) :
    osajdaWallParity (g • Λ) (g * x) =
      xor (osajdaWallParity (g • Λ) g) (osajdaWallParity Λ x) := by
  obtain ⟨wx, rfl⟩ := osajdaPresentation.exists_word_evalGroup x
  rw [osajdaWallParity_mul_evalGroup, osajdaWallParity_evalGroup]
  have heq : wordCrossParity (g • Λ) g wx = wordCrossParity Λ 1 wx := by
    simpa [mul_one] using wordCrossParity_smul g Λ 1 wx
  rw [heq]

/-- Exact parity formula for moving between two vertices `u, v` of a relator translate
`h · CoverVert (osajdaBaseGraph k)`. -/
theorem osajdaWallParity_embedVertex (k : ℕ) (Λ : OsajdaWallId) (h : OsajdaGroup)
    (u v : CoverVert (osajdaBaseGraph k)) :
    osajdaWallParity Λ (h * osajdaPresentation.embedVertex k u v) =
      xor (osajdaWallParity Λ h)
        ((Finset.univ.filter (fun e : BipartiteEdge (osajdaBaseGraph k) ↦
          eqBool (cutWall k h u e) Λ = true ∧ u.val.2 e ≠ v.val.2 e)).card % 2 == 1) := by
  obtain ⟨L, p, hp, h0, hL⟩ :=
    exists_walk_of_reflTransGen (coverAdj_connected (osajdaBaseGraph k) u v)
  have hemb : osajdaPresentation.embedVertex k u v =
      osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl k) p) :=
    osajdaPresentation.embedVertex_eq_of_walk (r := k) hp h0 hL
  rw [hemb, osajdaWallParity_mul_evalGroup, wordCrossParity_relatorWalk k Λ h p hp, h0, hL]

end CrossingParity

section WallspaceStructure

/-- The Arzhantseva–Osajda edge-equivalence wallspace on `OsajdaGroup`. -/
noncomputable def osajdaWallspace : Wallspace.IndexedWallspace OsajdaGroup OsajdaWallId where
  wall Λ := ⟨{x : OsajdaGroup | osajdaWallParity Λ x = true},
    {x : OsajdaGroup | osajdaWallParity Λ x = false}⟩

/-- Left halfspace of `osajdaWallspace.wall Λ`. -/
@[simp] theorem osajdaWallspace_wall_left (Λ : OsajdaWallId) :
    (osajdaWallspace.wall Λ).left = {x : OsajdaGroup | osajdaWallParity Λ x = true} := rfl

/-- Right halfspace of `osajdaWallspace.wall Λ`. -/
@[simp] theorem osajdaWallspace_wall_right (Λ : OsajdaWallId) :
    (osajdaWallspace.wall Λ).right = {x : OsajdaGroup | osajdaWallParity Λ x = false} := rfl

/-- Every wall of `osajdaWallspace` is a genuine partition (no betwixting). -/
theorem osajdaWallspace_isGenuinePartition (Λ : OsajdaWallId) :
    (osajdaWallspace.wall Λ).IsGenuinePartition := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_union, osajdaWallspace_wall_left, osajdaWallspace_wall_right,
      Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases osajdaWallParity Λ x <;> simp
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    simp only [osajdaWallspace_wall_left, osajdaWallspace_wall_right, Set.mem_ofPred_eq] at hx1 hx2
    rw [hx1] at hx2
    exact Bool.noConfusion hx2

/-- Open halfspace membership characterization for `osajdaWallspace`. -/
theorem mem_wallOpenHalfspace_osajdaWallspace (p : OsajdaWallId × Bool)
    (x : OsajdaGroup) :
    x ∈ Wallspace.wallOpenHalfspace osajdaWallspace p ↔ osajdaWallParity p.1 x = p.2 := by
  rcases p with ⟨Λ, b⟩
  cases b <;>
    simp only [Wallspace.wallOpenHalfspace_apply, Bool.false_eq_true, ↓reduceIte,
      Wallspace.HalfspacePair.mem_openLeft_iff, Wallspace.HalfspacePair.mem_openRight_iff,
      osajdaWallspace_wall_left, osajdaWallspace_wall_right, Set.mem_ofPred_eq] <;>
    cases osajdaWallParity Λ x <;> simp

/-- Separation characterization for `osajdaWallspace`. -/
theorem osajdaWallspace_separatesPoints_iff (Λ : OsajdaWallId) (x y : OsajdaGroup) :
    (osajdaWallspace.wall Λ).SeparatesPoints x y ↔
      osajdaWallParity Λ x ≠ osajdaWallParity Λ y := by
  simp only [Wallspace.HalfspacePair.separatesPoints_iff,
    Wallspace.HalfspacePair.mem_openLeft_iff, Wallspace.HalfspacePair.mem_openRight_iff,
    osajdaWallspace_wall_left, osajdaWallspace_wall_right, Set.mem_ofPred_eq]
  cases osajdaWallParity Λ x <;> cases osajdaWallParity Λ y <;> simp

/-- Every wall crossing along a word `w` from `x` to `y = x * evalGroup w` must appear as one of
the steps of `w`, giving finiteness of separating walls. -/
theorem exists_step_of_wordCrossParity_true (Λ : OsajdaWallId) (g : OsajdaGroup)
    (w : List (OsajdaAlpha × Bool)) (h : wordCrossParity Λ g w = true) :
    ∃ i : Fin w.length,
      osajdaWallMk (g * osajdaPresentation.evalGroup (w.take i.val), w[i.val]) = Λ := by
  induction w generalizing g with
  | nil => simp at h
  | cons a t ih =>
    simp only [wordCrossParity_cons] at h
    by_cases hhead : eqBool (osajdaWallMk (g, a)) Λ = true
    · refine ⟨⟨0, by simp⟩, ?_⟩
      simpa using (eqBool_eq_true _ _).mp hhead
    · have hfalse : eqBool (osajdaWallMk (g, a)) Λ = false := Bool.eq_false_iff.mpr hhead
      rw [hfalse, Bool.false_xor] at h
      obtain ⟨⟨i, hi⟩, hstep⟩ := ih (g * osajdaPresentation.mkQuot (evalLetter a)) h
      refine ⟨⟨i + 1, by simp; omega⟩, ?_⟩
      simpa [evalGroup_cons, mul_assoc] using hstep

/-- `osajdaWallspace` satisfies `Wallspace.IndexedWallspace.IsWallspace`. -/
theorem osajdaWallspace_isWallspace : osajdaWallspace.IsWallspace := by
  refine ⟨fun Λ ↦ (osajdaWallspace_isGenuinePartition Λ).isWall, ?_, ?_⟩
  · intro x y
    obtain ⟨w, hw⟩ := osajdaPresentation.exists_word_evalGroup (x⁻¹ * y)
    have hy : y = x * osajdaPresentation.evalGroup w := by rw [hw, mul_inv_cancel_left]
    let stepWall : Fin w.length → OsajdaWallId :=
      fun i ↦ osajdaWallMk (x * osajdaPresentation.evalGroup (w.take i.val), w[i.val])
    refine (Set.finite_range stepWall).subset fun Λ hΛ ↦ ?_
    rw [Set.mem_ofPred_eq, osajdaWallspace_separatesPoints_iff, hy,
      osajdaWallParity_mul_evalGroup] at hΛ
    have htrue : wordCrossParity Λ x w = true := by
      cases hpar : wordCrossParity Λ x w
      · rw [hpar, Bool.xor_false] at hΛ; exact absurd rfl hΛ
      · rfl
    obtain ⟨i, hi⟩ := exists_step_of_wordCrossParity_true Λ x w htrue
    exact ⟨i, hi⟩
  · intro x
    have hemp : {Λ : OsajdaWallId | (osajdaWallspace.wall Λ).BetwixtsPoint x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun Λ ↦
        (osajdaWallspace_isGenuinePartition Λ).not_betwixtsPoint x
    rw [hemp]
    exact Set.finite_empty

/-- Oriented-wall action of `OsajdaGroup` on `OsajdaWallId × Bool` flipping orientation according
to the parity cocycle `osajdaWallParity (g • Λ) g`. -/
noncomputable instance instSMulOrientedWall : SMul OsajdaGroup (OsajdaWallId × Bool) where
  smul g p := (g • p.1, xor p.2 (osajdaWallParity (g • p.1) g))

/-- Formula for the oriented-wall action on `OsajdaWallId × Bool`. -/
@[simp] theorem smul_orientedWall (g : OsajdaGroup) (p : OsajdaWallId × Bool) :
    g • p = (g • p.1, xor p.2 (osajdaWallParity (g • p.1) g)) := rfl

/-- `MulAction` instance for the oriented-wall action of `OsajdaGroup` on `OsajdaWallId × Bool`. -/
noncomputable instance instMulActionOrientedWall : MulAction OsajdaGroup (OsajdaWallId × Bool) where
  one_smul p := by
    rcases p with ⟨Λ, b⟩
    simp [smul_orientedWall]
  mul_smul g₁ g₂ p := by
    rcases p with ⟨Λ, b⟩
    apply Prod.ext
    · simp [mul_smul]
    · simp only [smul_orientedWall]
      have hcoc : osajdaWallParity ((g₁ * g₂) • Λ) (g₁ * g₂) =
          xor (osajdaWallParity ((g₁ * g₂) • Λ) g₁) (osajdaWallParity (g₂ • Λ) g₂) := by
        simpa [mul_smul] using osajdaWallParity_smul_mul (g₂ • Λ) g₁ g₂
      rw [hcoc, mul_smul, Bool.xor_comm (osajdaWallParity (g₁ • g₂ • Λ) g₁), Bool.xor_assoc]

/-- `osajdaWallspace` is equivariant under the left translation action of `OsajdaGroup` on itself
and `instMulActionOrientedWall` on `OsajdaWallId × Bool`. -/
theorem osajdaWallspace_isEquivariant :
    Wallspace.IsEquivariantWallspaceAction OsajdaGroup osajdaWallspace := by
  rintro g ⟨Λ, b⟩ x
  change g * x ∈ Wallspace.wallOpenHalfspace osajdaWallspace
      (g • Λ, xor b (osajdaWallParity (g • Λ) g)) ↔
    x ∈ Wallspace.wallOpenHalfspace osajdaWallspace (Λ, b)
  rw [mem_wallOpenHalfspace_osajdaWallspace, mem_wallOpenHalfspace_osajdaWallspace,
    osajdaWallParity_smul_mul]
  cases osajdaWallParity (g • Λ) g <;> cases osajdaWallParity Λ x <;> cases b <;> simp

/-- The wall of a Cayley edge separates its two endpoints. -/
theorem osajdaWallspace_separates_step (g : OsajdaGroup) (a : OsajdaAlpha × Bool) :
    (osajdaWallspace.wall (osajdaWallMk (g, a))).SeparatesPoints
      g (g * osajdaPresentation.mkQuot (evalLetter a)) := by
  rw [osajdaWallspace_separatesPoints_iff, osajdaWallParity_mul_letter, eqBool_self, Bool.xor_true]
  cases osajdaWallParity (osajdaWallMk (g, a)) g <;> simp

end WallspaceStructure

end Group
