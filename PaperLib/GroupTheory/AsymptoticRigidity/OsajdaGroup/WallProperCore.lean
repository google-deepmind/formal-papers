module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.WallChain

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Core Wall Isolation and Wallspace Properness for `Group.OsajdaGroup`

Establishes cut-wall injectivity, wallspace properness (`Wallspace.IsWallProperAt`), and the
Haagerup property (`TauCeti.HasHaagerupProperty`) for `Group.OsajdaGroup` conditionally on three
small-cancellation diagram hypotheses discharged in `Greendlinger` and `WallLadders`:

1. `Group.RelatorInjectiveHyp`: injectivity of `osajdaPresentation.embedVertex k v₀`.
2. `Group.RelatorConvexHyp`: Cayley geodesic convexity of relator translates.
3. `Group.LadderGeodesicHyp`: decomposition of any Cayley geodesic between endpoints of a minimal
   `CutLadder` into subwalks of length `≥ 22 * (k + 2)` inside the ladder's relator translates.

## Proof architecture

* **Cut-wall injectivity** (`cutWall_injective_of_hyp`): if two distinct base cuts `c₁ ≠ c₂` of a
  relator translate `R` mapped to the same wall, a minimal `CutLadder` between edges of `c₁` and
  `c₂` would force a Cayley geodesic inside `R` to share length `≥ 22 * (k + 2)` with every ladder
  step, collapsing the ladder to length `1` and forcing `c₁ = c₂`.
* **Light/heavy decomposition of a Cayley geodesic `w`** from `1` to `g`:
  - Every repeated step (whose wall is crossed at least twice along `w`) lies inside a maximal
    *heavy relator interval* `[a_R, b_R]` of length `≥ 22 * (R.k + 2)` covered by a relator `R`.
  - Heavy intervals are uniquely indexed by their left endpoints `a ∈ A_heavy`.
  - For each `a ∈ A_heavy`, `coreCuts` removes the two radius-`(R.k + 2)` metric balls around the
    endpoints `u_a, u_b` from `sepCuts Z u_a u_b`; by `cover_sep_outside_two_balls`, at least
    `18 * (R.k + 2)` core cuts survive.
  - Every core wall is *isolated* to `[a_R, b_R)` (no step outside `[a_R, b_R)` crosses it),
    separates `1` from `g`, and core walls of distinct heavy intervals are pairwise disjoint and
    disjoint from all walls of pure-light steps outside `⋃ [a_R, b_R)`.
  - Summing disjoint separating walls bounds `w.length ≤ N + N * M(N)` from
    `wallSeparationCount osajdaWallspace g 1 ≤ N`, yielding finiteness of wall-balls via
    `finite_of_bounded_word_length`.

## Main declarations

* `Group.RelatorInjectiveHyp`, `Group.RelatorConvexHyp`, `Group.LadderGeodesicHyp`: diagram
  hypotheses.
* `Group.cutWall_injective_of_hyp`: injectivity of `RelatorTranslate.wall`.
* `Group.osajdaWallspace_isWallProperAt_of_hyp`, `Group.osajdaGroup_hasHaagerupProperty_of_hyp`:
  wall-properness at `1` and the Haagerup property for `OsajdaGroup`.
-/

@[expose] public section

namespace Group

section Hypotheses

/-- Hypothesis that every relator vertex embedding `osajdaPresentation.embedVertex k v₀` is
injective. -/
def RelatorInjectiveHyp : Prop :=
  ∀ (k : ℕ) (v₀ : CoverVert (osajdaBaseGraph k)),
    Function.Injective (osajdaPresentation.embedVertex k v₀)

/-- Hypothesis that every Cayley geodesic between two vertices of a relator translate lifts to a
walk inside that relator translate. -/
def RelatorConvexHyp : Prop :=
  ∀ (R : RelatorTranslate) (u v : CoverVert (osajdaBaseGraph R.k))
    (w : List (OsajdaAlpha × Bool)),
    IsCayleyGeodesic w → R.embed u * osajdaPresentation.evalGroup w = R.embed v →
    ∃ p : Fin (w.length + 1) → CoverVert (osajdaBaseGraph R.k),
      IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) p ∧
      p 0 = u ∧ p (Fin.last w.length) = v ∧ walkWord (osajdaCoverLbl R.k) p = w

/-- A group element `x` is an endpoint of an oriented Cayley edge `e` if it equals either its
source `e.1` or its target `(flipDirEdge e).1`. -/
def IsDirEdgeEndpoint (e : CayleyDirEdge) (x : OsajdaGroup) : Prop :=
  x = e.1 ∨ x = (flipDirEdge e).1

/-- Source endpoint belongs to `IsDirEdgeEndpoint`. -/
@[simp] theorem isDirEdgeEndpoint_fst (e : CayleyDirEdge) : IsDirEdgeEndpoint e e.1 :=
  Or.inl rfl

/-- Target endpoint belongs to `IsDirEdgeEndpoint`. -/
theorem isDirEdgeEndpoint_flip_fst (e : CayleyDirEdge) :
    IsDirEdgeEndpoint e (flipDirEdge e).1 :=
  Or.inr rfl

/-- `IsDirEdgeEndpoint` is invariant under `DirEdgeMatches`. -/
theorem IsDirEdgeEndpoint.of_dirEdgeMatches {e₁ e₂ : CayleyDirEdge} {x : OsajdaGroup}
    (hx : IsDirEdgeEndpoint e₁ x) (hm : DirEdgeMatches e₂ e₁) :
    IsDirEdgeEndpoint e₂ x := by
  rcases hm with rfl | rfl
  · exact hx
  · rcases hx with rfl | rfl
    · exact Or.inr (congrArg Prod.fst (flipDirEdge_flipDirEdge e₁)).symm
    · exact Or.inl rfl

/-- **Ladder Geodesic Hypothesis**: any Cayley geodesic `p` connecting an endpoint of `L.f 0` to
an endpoint of `L.f (Fin.last m)` for a minimal `CutLadder m` decomposes into `m` consecutive
subwalks of length `≥ 22 * ((L.R s).k + 2)` lifting into `L.R s`. -/
def LadderGeodesicHyp : Prop :=
  ∀ {m : ℕ} (L : CutLadder m) {x₀ xₘ : OsajdaGroup},
    IsDirEdgeEndpoint (L.f 0) x₀ → IsDirEdgeEndpoint (L.f (Fin.last m)) xₘ →
    ∀ {p : List (OsajdaAlpha × Bool)},
    IsCayleyGeodesic p → x₀ * osajdaPresentation.evalGroup p = xₘ →
    ∃ (t : Fin (m + 1) → ℕ),
      t 0 = 0 ∧ t (Fin.last m) = p.length ∧
      (∀ s : Fin m, t s.castSucc + 22 * ((L.R s).k + 2) ≤ t s.succ) ∧
      ∀ s : Fin m, ∃ (q : Fin ((t s.succ - t s.castSucc) + 1) →
          CoverVert (osajdaBaseGraph (L.R s).k)),
        IsGraphWalk (coverAdj (osajdaBaseGraph (L.R s).k)) q ∧
        (L.R s).embed (q 0) = x₀ * osajdaPresentation.evalGroup (p.take (t s.castSucc)) ∧
        walkWord (osajdaCoverLbl (L.R s).k) q =
          (p.drop (t s.castSucc)).take (t s.succ - t s.castSucc)

end Hypotheses

section WalkSubwordHelpers

/-- Prefix evaluation splits multiplicatively along
`w.take (a + m) = w.take a ++ (w.drop a).take m`. -/
theorem evalGroup_take_add (x : OsajdaGroup) (w : List (OsajdaAlpha × Bool)) (a m : ℕ) :
    x * osajdaPresentation.evalGroup (w.take (a + m)) =
      (x * osajdaPresentation.evalGroup (w.take a)) *
        osajdaPresentation.evalGroup ((w.drop a).take m) := by
  have htake : w.take (a + m) = w.take a ++ (w.drop a).take m := by
    rw [List.take_add]
  rw [htake, GraphicalPresentation.evalGroup_def, GraphicalPresentation.evalGroup_def,
    GraphicalPresentation.evalGroup_def, evalWord_append, map_mul, mul_assoc]

/-- Prefix of a relator walk `q` of length `m` at step `s ≤ m`. -/
private def prefixWalk {V : Type*} {m : ℕ} (q : Fin (m + 1) → V) (s : ℕ) (hs : s ≤ m) :
    Fin (s + 1) → V :=
  fun i ↦ q ⟨i.val, by omega⟩

private theorem isGraphWalk_prefixWalk {V : Type*} {adj : V → V → Prop} {m : ℕ}
    {q : Fin (m + 1) → V} (hq : IsGraphWalk adj q) (s : ℕ) (hs : s ≤ m) :
    IsGraphWalk adj (prefixWalk q s hs) :=
  fun i ↦ hq ⟨i.val, by omega⟩

private theorem walkWord_prefixWalk {V α : Type*} (lbl : V → V → α × Bool) {m : ℕ}
    (q : Fin (m + 1) → V) (s : ℕ) (hs : s ≤ m) :
    walkWord lbl (prefixWalk q s hs) = (walkWord lbl q).take s := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [walkWord_length, List.length_take, walkWord_length]
    omega
  · have his : i < s := by rwa [walkWord_length] at hi1
    simp only [walkWord_def, List.getElem_take, List.getElem_map, List.getElem_finRange,
      prefixWalk]
    rfl

/-- Subwalk of `q : Fin (L + 1) → V` on `[a, a + m]`. -/
private def sliceWalk {V : Type*} {L : ℕ} (q : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L) :
    Fin (m + 1) → V :=
  fun i ↦ q ⟨a + i.val, by omega⟩

private theorem isGraphWalk_sliceWalk {V : Type*} {adj : V → V → Prop} {L : ℕ}
    {q : Fin (L + 1) → V} (hq : IsGraphWalk adj q) (a m : ℕ) (h : a + m ≤ L) :
    IsGraphWalk adj (sliceWalk q a m h) :=
  fun i ↦ hq ⟨a + i.val, by omega⟩

private theorem walkWord_sliceWalk {V α : Type*} (lbl : V → V → α × Bool) {L : ℕ}
    (q : Fin (L + 1) → V) (a m : ℕ) (h : a + m ≤ L) :
    walkWord lbl (sliceWalk q a m h) = ((walkWord lbl q).drop a).take m := by
  refine List.ext_getElem ?_ fun i hi1 hi2 ↦ ?_
  · rw [walkWord_length, List.length_take, List.length_drop, walkWord_length]
    omega
  · have him : i < m := by rwa [walkWord_length] at hi1
    simp only [walkWord_def, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_finRange, sliceWalk]
    rfl

private theorem fin_mono_of_step {m : ℕ} {t : Fin (m + 1) → ℕ}
    (hstep : ∀ s : Fin m, t s.castSucc ≤ t s.succ) :
    ∀ u v : Fin (m + 1), u.val ≤ v.val → t u ≤ t v := by
  intro u v huv
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
  induction d generalizing v with
  | zero =>
    have : u = v := Fin.ext (by omega)
    subst this; exact le_refl _
  | succ d ih =>
    let s : Fin m := ⟨u.val + d, by omega⟩
    have hv_eq : v = s.succ := Fin.ext (by simp [s]; omega)
    have h1 : t u ≤ t s.castSucc := ih s.castSucc (by simp [s]) (by simp [s])
    rw [hv_eq]
    exact h1.trans (hstep s)

/-- Vertices along a relator walk lifting `(w.drop a).take m` match the vertices of `w`. -/
theorem relator_walk_embed_eq {R : RelatorTranslate} {x : OsajdaGroup}
    {w : List (OsajdaAlpha × Bool)} {a m : ℕ} (_hm : a + m ≤ w.length)
    {q : Fin (m + 1) → CoverVert (osajdaBaseGraph R.k)}
    (hq : IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) q)
    (h0 : R.embed (q 0) = x * osajdaPresentation.evalGroup (w.take a))
    (hword : walkWord (osajdaCoverLbl R.k) q = (w.drop a).take m)
    (s : Fin (m + 1)) :
    R.embed (q s) = x * osajdaPresentation.evalGroup (w.take (a + s.val)) := by
  have hs : s.val ≤ m := Nat.le_of_lt_succ s.isLt
  have hemb := R.embed_walk (prefixWalk q s.val hs) (isGraphWalk_prefixWalk hq s.val hs)
  have hlast : prefixWalk q s.val hs (Fin.last s.val) = q s := rfl
  have hp0 : prefixWalk q s.val hs 0 = q 0 := rfl
  have hpw : walkWord (osajdaCoverLbl R.k) (prefixWalk q s.val hs) = (w.drop a).take s.val := by
    rw [walkWord_prefixWalk, hword, List.take_take, Nat.min_eq_left hs]
  rw [hlast, hp0, hpw, h0] at hemb
  rw [hemb, evalGroup_take_add]

/-- Oriented Cayley edges along a relator walk lifting `(w.drop a).take m` match `wordEdge`. -/
theorem relator_walk_edge_eq {R : RelatorTranslate} {x : OsajdaGroup}
    {w : List (OsajdaAlpha × Bool)} {a m : ℕ} (hm : a + m ≤ w.length)
    {q : Fin (m + 1) → CoverVert (osajdaBaseGraph R.k)}
    (hq : IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) q)
    (h0 : R.embed (q 0) = x * osajdaPresentation.evalGroup (w.take a))
    (hword : walkWord (osajdaCoverLbl R.k) q = (w.drop a).take m)
    (s : Fin m) :
    wordEdge x w ⟨a + s.val, by omega⟩ =
      (R.embed (q s.castSucc), osajdaCoverLbl R.k (q s.castSucc) (q s.succ)) := by
  refine Prod.ext (relator_walk_embed_eq hm hq h0 hword s.castSucc).symm ?_
  have hget := congrArg (fun l ↦ l[s.val]?) hword
  have hlen1 : s.val < (walkWord (osajdaCoverLbl R.k) q).length := by
    rw [walkWord_length]; exact s.isLt
  have hlen2 : s.val < ((w.drop a).take m).length := by
    rw [List.length_take, List.length_drop]; omega
  rw [List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2] at hget
  have hval := Option.some.inj hget
  simp only [walkWord_def, List.getElem_map, List.getElem_finRange, List.getElem_take,
    List.getElem_drop] at hval
  exact hval.symm

/-- If two relator translates both cover a geodesic subword `(w.drop a).take m` with
`min (girth R₁.k) (girth R₂.k) ≤ 48 * m`, then they are equivalent. -/
theorem same_of_shared_geodesic_subword {R₁ R₂ : RelatorTranslate} {x : OsajdaGroup}
    {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w) {a m : ℕ} (hm : a + m ≤ w.length)
    {q₁ : Fin (m + 1) → CoverVert (osajdaBaseGraph R₁.k)}
    {q₂ : Fin (m + 1) → CoverVert (osajdaBaseGraph R₂.k)}
    (hq₁ : IsGraphWalk (coverAdj (osajdaBaseGraph R₁.k)) q₁)
    (hq₂ : IsGraphWalk (coverAdj (osajdaBaseGraph R₂.k)) q₂)
    (h10 : R₁.embed (q₁ 0) = x * osajdaPresentation.evalGroup (w.take a))
    (h20 : R₂.embed (q₂ 0) = x * osajdaPresentation.evalGroup (w.take a))
    (hw1 : walkWord (osajdaCoverLbl R₁.k) q₁ = (w.drop a).take m)
    (hw2 : walkWord (osajdaCoverLbl R₂.k) q₂ = (w.drop a).take m)
    (hlong : min (osajdaPresentation.girth R₁.k) (osajdaPresentation.girth R₂.k) ≤ 48 * m) :
    R₁.Same R₂ := by
  have hred_sub : IsReducedWord ((w.drop a).take m) := (hgeo.subword a m hm).isReducedWord
  have hred₁ : IsReducedWalk q₁ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₁.k) hq₁).mpr (hw1.symm ▸ hred_sub)
  have hred₂ : IsReducedWalk q₂ :=
    (osajdaPresentation.isReducedWalk_iff_isReducedWord (r := R₂.k) hq₂).mpr (hw2.symm ▸ hred_sub)
  exact RelatorTranslate.same_of_shared_reduced_walk hq₁ hq₂ hred₁ hred₂
    (hw1.trans hw2.symm) (h10.trans h20.symm) hlong

/-- If a word never crosses wall `Λ`, its `wordCrossParity` for `Λ` is `false`. -/
theorem wordCrossParity_false_of_forall_ne (Λ : OsajdaWallId) :
    ∀ (w : List (OsajdaAlpha × Bool)) (x : OsajdaGroup),
      (∀ i : Fin w.length, osajdaWallMk (wordEdge x w i) ≠ Λ) →
      wordCrossParity Λ x w = false := by
  intro w
  induction w with
  | nil => intro x _; exact wordCrossParity_nil Λ x
  | cons a t ih =>
    intro x hne
    rw [wordCrossParity_cons]
    have h0 : osajdaWallMk (x, a) ≠ Λ := by
      rw [← wordEdge_cons_zero x a t]
      exact hne 0
    have hf : eqBool (osajdaWallMk (x, a)) Λ = false :=
      Bool.eq_false_iff.mpr fun ht ↦ h0 ((eqBool_eq_true _ _).mp ht)
    rw [hf, Bool.false_xor]
    apply ih (x * osajdaPresentation.mkQuot (evalLetter a))
    intro i
    rw [← wordEdge_cons_succ x a t i]
    exact hne ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

/-- If a word crosses wall `Λ` at exactly one step, its `wordCrossParity` for `Λ` is `true`. -/
theorem wordCrossParity_true_of_unique (Λ : OsajdaWallId) :
    ∀ (w : List (OsajdaAlpha × Bool)) (x : OsajdaGroup) (i : Fin w.length),
      osajdaWallMk (wordEdge x w i) = Λ →
      (∀ j : Fin w.length, j ≠ i → osajdaWallMk (wordEdge x w j) ≠ Λ) →
      wordCrossParity Λ x w = true := by
  intro w
  induction w with
  | nil => intro _ i; exact Fin.elim0 i
  | cons a t ih =>
    intro x i hi huniq
    rw [wordCrossParity_cons]
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      have h0 : osajdaWallMk (x, a) = Λ := by
        rw [← wordEdge_cons_zero x a t]; exact hi
      rw [h0, eqBool_self]
      have htail : wordCrossParity Λ (x * osajdaPresentation.mkQuot (evalLetter a)) t = false := by
        apply wordCrossParity_false_of_forall_ne
        intro j
        rw [← wordEdge_cons_succ x a t j]
        exact huniq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (by simp [Fin.ext_iff])
      rw [htail, Bool.true_xor]; rfl
    | succ s =>
      have h0 : osajdaWallMk (x, a) ≠ Λ := by
        rw [← wordEdge_cons_zero x a t]
        exact huniq 0 (by simp [Fin.ext_iff])
      have hf : eqBool (osajdaWallMk (x, a)) Λ = false :=
        Bool.eq_false_iff.mpr fun ht ↦ h0 ((eqBool_eq_true _ _).mp ht)
      rw [hf, Bool.false_xor]
      have hs : s < t.length := by simp at hidx; omega
      refine ih (x * osajdaPresentation.mkQuot (evalLetter a)) ⟨s, hs⟩ ?_ ?_
      · rw [← wordEdge_cons_succ x a t ⟨s, hs⟩]; exact hi
      · intro j hj
        rw [← wordEdge_cons_succ x a t j]
        exact huniq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ fun heq ↦
          hj (Fin.ext (by simpa [Fin.ext_iff] using heq))

end WalkSubwordHelpers

section CutWallInjectivity

/-- Two base cuts of the same relator translate sharing an oriented Cayley edge must be equal
(assuming `RelatorInjectiveHyp`). -/
theorem cut_eq_of_inRelatorCut_both (hinj : RelatorInjectiveHyp) {R : RelatorTranslate}
    {c₁ c₂ : BipartiteEdge (osajdaBaseGraph R.k)} {e : CayleyDirEdge}
    (h1 : InRelatorCut R c₁ e) (h2 : InRelatorCut R c₂ e) : c₁ = c₂ := by
  rcases h1 with ⟨u₁, v₁, huv₁, hc₁, he1⟩
  rcases h2 with ⟨u₂, v₂, huv₂, hc₂, he2⟩
  have hu_emb : R.embed u₁ = R.embed u₂ :=
    (congrArg Prod.fst he1).trans (congrArg Prod.fst he2).symm
  rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def] at hu_emb
  have hu : u₁ = u₂ := hinj R.k R.v₀ (mul_left_cancel hu_emb)
  subst hu
  have hlbl : osajdaCoverLbl R.k u₁ v₁ = osajdaCoverLbl R.k u₁ v₂ :=
    (congrArg Prod.snd he1).trans (congrArg Prod.snd he2).symm
  have hv : v₁ = v₂ := osajdaPresentation.folded R.k u₁ v₁ v₂ huv₁ huv₂ hlbl
  subst hv
  rw [← hc₁, ← hc₂]

/-- **Cut-Wall Injectivity**: distinct base cuts of a relator translate map to distinct walls of
`osajdaWallspace`. -/
theorem cutWall_injective_of_hyp (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) (R : RelatorTranslate) :
    Function.Injective R.wall := by
  intro c₁ c₂ hwall
  by_contra hne
  obtain ⟨u₁, v₁, huv₁, hc₁⟩ := exists_coverEdge_of_bipartiteEdge R.k c₁
  obtain ⟨u₂, v₂, huv₂, hc₂⟩ := exists_coverEdge_of_bipartiteEdge R.k c₂
  let e₁ : CayleyDirEdge := (R.embed u₁, osajdaCoverLbl R.k u₁ v₁)
  let e₂ : CayleyDirEdge := (R.embed u₂, osajdaCoverLbl R.k u₂ v₂)
  have hin1 : InRelatorCut R c₁ e₁ := ⟨u₁, v₁, huv₁, hc₁, rfl⟩
  have hin2 : InRelatorCut R c₂ e₂ := ⟨u₂, v₂, huv₂, hc₂, rfl⟩
  have heq_w : osajdaWallMk e₁ = osajdaWallMk e₂ := by
    rw [hin1.wall_eq, hin2.wall_eq, hwall]
  have hne_e : ¬ DirEdgeMatches e₁ e₂ := fun hm ↦
    hne (cut_eq_of_inRelatorCut_both hinj hin1 (hin2.of_dirEdgeMatches hm))
  obtain ⟨m, L, hL0, hLm⟩ := exists_min_cutLadder hinj heq_w hne_e
  have hx₀ : IsDirEdgeEndpoint (L.f 0) (R.embed u₁) :=
    (isDirEdgeEndpoint_fst e₁).of_dirEdgeMatches hL0
  have hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m)) (R.embed u₂) :=
    (isDirEdgeEndpoint_fst e₂).of_dirEdgeMatches hLm
  obtain ⟨p, hp_eval, hgeo⟩ := exists_cayleyGeodesic (R.embed u₁) (R.embed u₂)
  obtain ⟨qR, hqR, hqR0, _, hqRw⟩ := hconv R u₁ u₂ p hgeo hp_eval
  obtain ⟨t, ht0, htm, htstep, htlift⟩ := hladder L hx₀ hxₘ hgeo hp_eval
  have hle_len : ∀ s : Fin (m + 1), t s ≤ p.length := fun s ↦ by
    rw [← htm]
    exact fin_mono_of_step (fun j ↦ by have := htstep j; omega) s (Fin.last m)
      (Nat.le_of_lt_succ s.isLt)
  have hsame_all : ∀ s : Fin m, R.Same (L.R s) := by
    intro s
    obtain ⟨qs, hqs, hqs0, hqsw⟩ := htlift s
    have hstep := htstep s
    have hbound : t s.castSucc + (t s.succ - t s.castSucc) ≤ p.length := by
      have := hle_len s.succ; omega
    let qRs := sliceWalk qR (t s.castSucc) (t s.succ - t s.castSucc) hbound
    have hqRs : IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) qRs :=
      isGraphWalk_sliceWalk hqR (t s.castSucc) (t s.succ - t s.castSucc) hbound
    have hqR_full : R.embed (qR 0) = R.embed u₁ * osajdaPresentation.evalGroup (p.take 0) := by
      simp [hqR0]
    have hqR_w : walkWord (osajdaCoverLbl R.k) qR = (p.drop 0).take p.length := by
      rw [hqRw, List.drop_zero, List.take_length]
    have hqRs0 : R.embed (qRs 0) =
        R.embed u₁ * osajdaPresentation.evalGroup (p.take (t s.castSucc)) := by
      have hsub := relator_walk_embed_eq (R := R) (x := R.embed u₁) (w := p) (a := 0)
        (m := p.length) (by omega) hqR hqR_full hqR_w ⟨t s.castSucc, by omega⟩
      simpa [qRs, sliceWalk] using hsub
    have hqRsw : walkWord (osajdaCoverLbl R.k) qRs =
        (p.drop (t s.castSucc)).take (t s.succ - t s.castSucc) := by
      rw [walkWord_sliceWalk, hqRw]
    have hlong : min (osajdaPresentation.girth R.k) (osajdaPresentation.girth (L.R s).k) ≤
        48 * (t s.succ - t s.castSucc) := by
      have hmin : min (osajdaPresentation.girth R.k) (osajdaPresentation.girth (L.R s).k) ≤
          osajdaPresentation.girth (L.R s).k := min_le_right _ _
      have hg : osajdaPresentation.girth (L.R s).k = 2 * (24 * ((L.R s).k + 2)) + 1 := rfl
      omega
    exact same_of_shared_geodesic_subword hgeo hbound hqRs hqs hqRs0 hqs0 hqRsw hqsw hlong
  by_cases hm1 : m = 1
  · have h0lt : 0 < m := by omega
    have hsame0 : R.Same (L.R ⟨0, h0lt⟩) := hsame_all ⟨0, h0lt⟩
    have hL_in1 : InRelatorCut (L.R ⟨0, h0lt⟩) (L.c ⟨0, h0lt⟩) e₁ := by
      have h0eq : (⟨0, h0lt⟩ : Fin m).castSucc = 0 := Fin.ext rfl
      exact (h0eq ▸ L.in_left ⟨0, h0lt⟩).of_dirEdgeMatches (dirEdgeMatches_symm hL0)
    have hL_in2 : InRelatorCut (L.R ⟨0, h0lt⟩) (L.c ⟨0, h0lt⟩) e₂ := by
      have h1eq : (⟨0, h0lt⟩ : Fin m).succ = Fin.last m := Fin.ext (by simp [Fin.last, hm1])
      exact (h1eq ▸ L.in_right ⟨0, h0lt⟩).of_dirEdgeMatches (dirEdgeMatches_symm hLm)
    have hin2_c1 : InRelatorCut R c₁ e₂ :=
      inRelatorCut_of_same_shared_edge hinj hsame0 hin1 hL_in1 hL_in2
    exact hne (cut_eq_of_inRelatorCut_both hinj hin2_c1 hin2)
  · have hm2 : 1 < m := by have := L.hm; omega
    have h01 : (L.R ⟨0, by omega⟩).Same (L.R ⟨1, hm2⟩) :=
      (hsame_all ⟨0, by omega⟩).symm.trans (hsame_all ⟨1, hm2⟩)
    exact L.adj_not_same 0 hm2 h01

/-- If `c ∈ sepCuts (osajdaBaseGraph R.k) u v`, then `R.wall c` has opposite parities at
`R.embed u` and `R.embed v`. -/
theorem osajdaWallParity_ne_of_mem_sepCuts (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) (R : RelatorTranslate)
    {u v : CoverVert (osajdaBaseGraph R.k)}
    {c : BipartiteEdge (osajdaBaseGraph R.k)}
    (hc : c ∈ sepCuts (osajdaBaseGraph R.k) u v) :
    osajdaWallParity (R.wall c) (R.embed u) ≠ osajdaWallParity (R.wall c) (R.embed v) := by
  have hdiff : u.val.2 c ≠ v.val.2 c := (mem_sepCuts_iff (osajdaBaseGraph R.k) u v c).mp hc
  have hre : R.embed v = R.embed u * osajdaPresentation.embedVertex R.k u v := by
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def, mul_assoc,
      RelatorTranslate.embedVertex_mul_embedVertex]
  let R' : RelatorTranslate := ⟨R.k, R.embed u, u⟩
  have hsame : R.Same R' := R.same_reanchor u
  have hwall_eq : ∀ e : BipartiteEdge (osajdaBaseGraph R.k),
      cutWall R.k (R.embed u) u e = R.wall e := by
    intro e
    obtain ⟨hk, heq⟩ := hsame.wall_eq e
    have hkrfl : hk = rfl := Subsingleton.elim _ _
    subst hkrfl
    exact heq.symm
  have hwinj := cutWall_injective_of_hyp hinj hconv hladder R
  have hpar := osajdaWallParity_embedVertex R.k (R.wall c) (R.embed u) u v
  rw [← hre] at hpar
  have hfilt : (Finset.univ.filter (fun e : BipartiteEdge (osajdaBaseGraph R.k) ↦
      eqBool (cutWall R.k (R.embed u) u e) (R.wall c) = true ∧ u.val.2 e ≠ v.val.2 e)) = {c} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hwall_eq,
      eqBool_eq_true]
    constructor
    · rintro ⟨he, _⟩; exact hwinj he
    · rintro rfl; exact ⟨rfl, hdiff⟩
  rw [hfilt, Finset.card_singleton] at hpar
  have htrue : (1 % 2 == 1) = true := rfl
  rw [htrue, Bool.xor_true] at hpar
  rw [hpar]
  cases osajdaWallParity (R.wall c) (R.embed u) <;> simp

end CutWallInjectivity

section HeavyIntervalCore

/-- Relator translate `R` covers the subword `(w.drop a).take (b - a)` of `w` anchored at `1`. -/
def CoversGeodesicInterval (w : List (OsajdaAlpha × Bool)) (R : RelatorTranslate) (a b : ℕ) :
    Prop :=
  a ≤ b ∧ b ≤ w.length ∧
  ∃ q : Fin (b - a + 1) → CoverVert (osajdaBaseGraph R.k),
    IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) q ∧
    R.embed (q 0) = osajdaPresentation.evalGroup (w.take a) ∧
    walkWord (osajdaCoverLbl R.k) q = (w.drop a).take (b - a)

/-- `CoversGeodesicInterval` is preserved under `RelatorTranslate.Same`. -/
theorem CoversGeodesicInterval.of_same {w : List (OsajdaAlpha × Bool)} {R₁ R₂ : RelatorTranslate}
    {a b : ℕ} (hcov : CoversGeodesicInterval w R₁ a b) (hsame : R₁.Same R₂) :
    CoversGeodesicInterval w R₂ a b := by
  rcases R₁ with ⟨k₁, h₁, v₁⟩
  rcases R₂ with ⟨k₂, h₂, v₂⟩
  rcases hsame with ⟨hk, τ, hτ⟩
  dsimp only at hk τ hτ hcov ⊢
  subst hk
  rcases hcov with ⟨hab, hbw, q, hq, hq0, hqw⟩
  let q' : Fin (b - a + 1) → CoverVert (osajdaBaseGraph k₁) :=
    fun i ↦ coverAct (osajdaBaseGraph k₁) τ (q i)
  refine ⟨hab, hbw, q', fun i ↦ coverAct_adj (osajdaBaseGraph k₁) τ (hq i), ?_, ?_⟩
  · dsimp only [q']
    rw [← hτ (q 0), hq0]
  · rw [← hqw]
    refine List.ext_getElem (by rw [walkWord_length, walkWord_length]) fun i hi1 hi2 ↦ ?_
    have hiL : i < b - a := by rwa [walkWord_length] at hi1
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, q']
    exact osajdaPresentation.act_lbl k₁ τ _ _ (hq ⟨i, hiL⟩)

/-- By geodesic convexity, if both `evalGroup (w.take a)` and `evalGroup (w.take b)` lie in `R`,
then `R` covers `[a, b]`. -/
theorem coversGeodesicInterval_of_endpoints (hconv : RelatorConvexHyp)
    {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w) {R : RelatorTranslate}
    {a b : ℕ} (hab : a ≤ b) (hbw : b ≤ w.length)
    {ua ub : CoverVert (osajdaBaseGraph R.k)}
    (hua : R.embed ua = osajdaPresentation.evalGroup (w.take a))
    (hub : R.embed ub = osajdaPresentation.evalGroup (w.take b)) :
    CoversGeodesicInterval w R a b := by
  have hm : a + (b - a) ≤ w.length := by omega
  have hsub_geo : IsCayleyGeodesic ((w.drop a).take (b - a)) := hgeo.subword a (b - a) hm
  have hlen : ((w.drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop]; omega
  have heval :
      R.embed ua * osajdaPresentation.evalGroup ((w.drop a).take (b - a)) = R.embed ub := by
    have h1 := evalGroup_take_add 1 w a (b - a)
    simp only [one_mul, Nat.add_sub_of_le hab] at h1
    rw [hua, hub, ← h1]
  obtain ⟨p, hp, hp0, _, hpw⟩ := hconv R ua ub ((w.drop a).take (b - a)) hsub_geo heval
  let q : Fin (b - a + 1) → CoverVert (osajdaBaseGraph R.k) := fun i ↦ p ⟨i.val, by omega⟩
  refine ⟨hab, hbw, q, fun i ↦ hp ⟨i.val, by omega⟩, ?_, ?_⟩
  · change R.embed (p 0) = _
    rw [hp0, hua]
  · rw [← hpw]
    refine List.ext_getElem (by rw [walkWord_length, walkWord_length, hlen]) fun i hi1 hi2 ↦ ?_
    have hiL : i < b - a := by rwa [walkWord_length] at hi1
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange, q]
    rfl

/-- Every vertex `evalGroup (w.take t)` for `a ≤ t ≤ b` lies in `R` when `R` covers `[a, b]`. -/
theorem mem_relator_of_coversGeodesicInterval {w : List (OsajdaAlpha × Bool)} {R : RelatorTranslate}
    {a b t : ℕ} (hcov : CoversGeodesicInterval w R a b) (hat : a ≤ t) (htb : t ≤ b) :
    ∃ u : CoverVert (osajdaBaseGraph R.k),
      R.embed u = osajdaPresentation.evalGroup (w.take t) := by
  rcases hcov with ⟨hab, hbw, q, hq, hq0, hqw⟩
  refine ⟨q ⟨t - a, by omega⟩, ?_⟩
  have h := relator_walk_embed_eq (R := R) (x := 1) (w := w) (a := a) (m := b - a)
    (by omega) hq (by simpa using hq0) hqw ⟨t - a, by omega⟩
  have heq : a + (t - a) = t := by omega
  simpa [heq] using h

/-- Extracting a minimal cut ladder and covered geodesic subintervals between two ordered steps
`i₁.1 < i₂.1` of a Cayley geodesic `w` sharing the same wall. -/
private theorem ladder_subword_covers (hinj : RelatorInjectiveHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {i₁ i₂ : Fin w.length} (hlt : i₁.val < i₂.val)
    (hwall : osajdaWallMk (wordEdge 1 w i₁) = osajdaWallMk (wordEdge 1 w i₂)) :
    ∃ (m : ℕ) (L : CutLadder m) (t : Fin (m + 1) → ℕ),
      DirEdgeMatches (L.f 0) (wordEdge 1 w i₁) ∧
      DirEdgeMatches (L.f (Fin.last m)) (wordEdge 1 w i₂) ∧
      t 0 = 0 ∧ t (Fin.last m) = i₂.val + 1 - i₁.val ∧
      (∀ s : Fin m, t s.castSucc + 22 * ((L.R s).k + 2) ≤ t s.succ) ∧
      (∀ u v : Fin (m + 1), u.val ≤ v.val → t u ≤ t v) ∧
      (∀ s : Fin m,
        CoversGeodesicInterval w (L.R s) (i₁.val + t s.castSucc) (i₁.val + t s.succ)) := by
  have hne : i₁ ≠ i₂ := fun h ↦ by subst h; omega
  have hne_e : ¬ DirEdgeMatches (wordEdge 1 w i₁) (wordEdge 1 w i₂) :=
    hgeo.not_dirEdgeMatches 1 hne
  obtain ⟨m, L, hL0, hLm⟩ := exists_min_cutLadder hinj hwall hne_e
  let p := (w.drop i₁.val).take (i₂.val + 1 - i₁.val)
  have hp_len : p.length = i₂.val + 1 - i₁.val := by
    simp only [p, List.length_take, List.length_drop]; omega
  have hp_geo : IsCayleyGeodesic p := hgeo.subword i₁.val (i₂.val + 1 - i₁.val) (by omega)
  have hx₀ : IsDirEdgeEndpoint (L.f 0) (osajdaPresentation.evalGroup (w.take i₁.val)) := by
    have h1 : (wordEdge 1 w i₁).1 = osajdaPresentation.evalGroup (w.take i₁.val) := by
      rw [wordEdge_fst, one_mul]
    exact (h1 ▸ isDirEdgeEndpoint_fst (wordEdge 1 w i₁)).of_dirEdgeMatches hL0
  have hxₘ : IsDirEdgeEndpoint (L.f (Fin.last m))
      (osajdaPresentation.evalGroup (w.take (i₂.val + 1))) := by
    have h1 : (flipDirEdge (wordEdge 1 w i₂)).1 =
        osajdaPresentation.evalGroup (w.take (i₂.val + 1)) := by
      rw [flipDirEdge_wordEdge_fst, one_mul]
    exact (h1 ▸ isDirEdgeEndpoint_flip_fst (wordEdge 1 w i₂)).of_dirEdgeMatches hLm
  have hp_eval : osajdaPresentation.evalGroup (w.take i₁.val) * osajdaPresentation.evalGroup p =
      osajdaPresentation.evalGroup (w.take (i₂.val + 1)) := by
    have h1 := evalGroup_take_add 1 w i₁.val (i₂.val + 1 - i₁.val)
    simp only [one_mul, show i₁.val + (i₂.val + 1 - i₁.val) = i₂.val + 1 by omega] at h1
    exact h1.symm
  obtain ⟨t, ht0, htm, htstep, htlift⟩ := hladder L hx₀ hxₘ hp_geo hp_eval
  have hmono : ∀ u v : Fin (m + 1), u.val ≤ v.val → t u ≤ t v :=
    fin_mono_of_step fun s ↦ by have := htstep s; omega
  refine ⟨m, L, t, hL0, hLm, ht0, htm.trans hp_len, htstep, hmono, fun s ↦ ?_⟩
  obtain ⟨qs, hqs, hqs0, hqsw⟩ := htlift s
  have hle_s : t s.succ ≤ p.length := by
    rw [← htm]; exact hmono s.succ (Fin.last m) (Nat.le_of_lt_succ s.succ.isLt)
  have hle_c : t s.castSucc ≤ t s.succ := by have := htstep s; omega
  have hdiff : i₁.val + t s.succ - (i₁.val + t s.castSucc) = t s.succ - t s.castSucc := by omega
  refine ⟨by omega, by omega, fun idx ↦ qs ⟨idx.val, by omega⟩, fun idx ↦ hqs ⟨idx.val, by omega⟩,
    ?_, ?_⟩
  · change (L.R s).embed (qs 0) = _
    rw [hqs0]
    have htake_p : p.take (t s.castSucc) = (w.drop i₁.val).take (t s.castSucc) := by
      simp only [p, List.take_take, Nat.min_eq_left (by omega : t s.castSucc ≤ i₂.val + 1 - i₁.val)]
    rw [htake_p]
    have h1 := evalGroup_take_add 1 w i₁.val (t s.castSucc)
    simpa using h1.symm
  · have hsub_take : (p.drop (t s.castSucc)).take (t s.succ - t s.castSucc) =
        (w.drop (i₁.val + t s.castSucc)).take (i₁.val + t s.succ - (i₁.val + t s.castSucc)) := by
      rw [hdiff]
      simp only [p, List.drop_take, List.drop_drop, List.take_take]
      congr 1; omega
    rw [← hsub_take, ← hqsw]
    refine List.ext_getElem (by rw [walkWord_length, walkWord_length, hdiff]) fun r hr1 hr2 ↦ ?_
    have hr : r < t s.succ - t s.castSucc := by rw [walkWord_length] at hr1; omega
    simp only [walkWord_def, List.getElem_map, List.getElem_finRange]
    rfl

/-- Every step of `w` whose wall is repeated along `w` lies in some heavy relator interval of
length `≥ 22 * (R.k + 2)`. -/
theorem exists_heavy_cover_of_repeated_step (hinj : RelatorInjectiveHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {i j : Fin w.length} (hne : i ≠ j)
    (hwall : osajdaWallMk (wordEdge 1 w i) = osajdaWallMk (wordEdge 1 w j)) :
    ∃ (R : RelatorTranslate) (a b : ℕ),
      a ≤ i.val ∧ i.val < b ∧ 22 * (R.k + 2) ≤ b - a ∧ CoversGeodesicInterval w R a b := by
  by_cases hij : i.val < j.val
  · obtain ⟨m, L, t, _, _, ht0, _, htstep, _, hcov⟩ :=
      ladder_subword_covers hinj hladder hgeo hij hwall
    let s0 : Fin m := ⟨0, by have := L.hm; omega⟩
    have ht0' : t s0.castSucc = 0 := ht0
    have hstep0 := htstep s0
    exact ⟨L.R s0, i.val + t s0.castSucc, i.val + t s0.succ, by omega, by omega, by omega, hcov s0⟩
  · have hji : j.val < i.val := by
      have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
      omega
    obtain ⟨m, L, t, _, _, _, htm, htstep, _, hcov⟩ :=
      ladder_subword_covers hinj hladder hgeo hji hwall.symm
    let sl : Fin m := ⟨m - 1, by have := L.hm; omega⟩
    have hsl_succ : sl.succ = Fin.last m := Fin.ext (by simp [sl, Fin.last]; have := L.hm; omega)
    have ht_end : j.val + t sl.succ = i.val + 1 := by rw [hsl_succ, htm]; omega
    have hstep_l := htstep sl
    exact ⟨L.R sl, j.val + t sl.castSucc, j.val + t sl.succ, by omega, by omega, by omega, hcov sl⟩

/-- Maximal span `[a_R, b_R]` of vertices along a Cayley geodesic `w` belonging to a relator
translate `R`. -/
theorem exists_maximal_span (hconv : RelatorConvexHyp) {w : List (OsajdaAlpha × Bool)}
    (hgeo : IsCayleyGeodesic w) {R : RelatorTranslate} {a₀ b₀ : ℕ}
    (hcov : CoversGeodesicInterval w R a₀ b₀) :
    ∃ a b : ℕ, a ≤ a₀ ∧ b₀ ≤ b ∧ CoversGeodesicInterval w R a b ∧
      ∀ t : ℕ, t ≤ w.length →
        ((∃ u : CoverVert (osajdaBaseGraph R.k),
          R.embed u = osajdaPresentation.evalGroup (w.take t)) ↔ a ≤ t ∧ t ≤ b) := by
  classical
  let S : Finset ℕ := (Finset.range (w.length + 1)).filter fun t ↦
    ∃ u : CoverVert (osajdaBaseGraph R.k), R.embed u = osajdaPresentation.evalGroup (w.take t)
  have ha0_mem : a₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcov.1; have := hcov.2.1; omega),
      mem_relator_of_coversGeodesicInterval hcov (le_refl a₀) hcov.1⟩
  have hb0_mem : b₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hcov.2.1; omega),
      mem_relator_of_coversGeodesicInterval hcov hcov.1 (le_refl b₀)⟩
  have hne : S.Nonempty := ⟨a₀, ha0_mem⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha_mem : a ∈ S := Finset.min'_mem S hne
  have hb_mem : b ∈ S := Finset.max'_mem S hne
  have ha_le : a ≤ a₀ := Finset.min'_le S a₀ ha0_mem
  have hb_ge : b₀ ≤ b := Finset.le_max' S b₀ hb0_mem
  have hab : a ≤ b := le_trans (le_trans ha_le hcov.1) hb_ge
  have hbw : b ≤ w.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hb_mem).1)
  obtain ⟨ua, hua⟩ := (Finset.mem_filter.mp ha_mem).2
  obtain ⟨ub, hub⟩ := (Finset.mem_filter.mp hb_mem).2
  have hcov_ab : CoversGeodesicInterval w R a b :=
    coversGeodesicInterval_of_endpoints hconv hgeo hab hbw hua hub
  refine ⟨a, b, ha_le, hb_ge, hcov_ab, fun t ht ↦ ?_⟩
  constructor
  · intro hmem
    have htS : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hmem⟩
    exact ⟨Finset.min'_le S t htS, Finset.le_max' S t htS⟩
  · rintro ⟨hat, htb⟩
    exact mem_relator_of_coversGeodesicInterval hcov_ab hat htb

/-- Two non-equivalent maximal heavy intervals cannot have the same left endpoint and cannot
contain one another; in particular, if `a₁ < a₂` then `b₁ < b₂`. -/
theorem maximal_heavy_span_order {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {R₁ R₂ : RelatorTranslate} {a₁ b₁ a₂ b₂ : ℕ}
    (hnsame : ¬ R₁.Same R₂)
    (hcov₁ : CoversGeodesicInterval w R₁ a₁ b₁) (hcov₂ : CoversGeodesicInterval w R₂ a₂ b₂)
    (hh₁ : 22 * (R₁.k + 2) ≤ b₁ - a₁) (hh₂ : 22 * (R₂.k + 2) ≤ b₂ - a₂) :
    (a₁ < a₂ ∧ b₁ < b₂) ∨ (a₂ < a₁ ∧ b₂ < b₁) := by
  have hoverlap : ∀ c d : ℕ, max a₁ a₂ ≤ c → c ≤ d → d ≤ min b₁ b₂ →
      48 * (d - c) < min (osajdaPresentation.girth R₁.k) (osajdaPresentation.girth R₂.k) := by
    intro c d hca hcd hdb
    by_contra hge; push Not at hge
    rcases hcov₁ with ⟨_, hb1w, q₁, hq₁, hq10, hq1w⟩
    rcases hcov₂ with ⟨_, hb2w, q₂, hq₂, hq20, hq2w⟩
    have hc1 : a₁ ≤ c := le_trans (le_max_left _ _) hca
    have hd1 : d ≤ b₁ := le_trans hdb (min_le_left _ _)
    have hc2 : a₂ ≤ c := le_trans (le_max_right _ _) hca
    have hd2 : d ≤ b₂ := le_trans hdb (min_le_right _ _)
    let s₁ := sliceWalk q₁ (c - a₁) (d - c) (by omega)
    let s₂ := sliceWalk q₂ (c - a₂) (d - c) (by omega)
    have hs₁ : IsGraphWalk (coverAdj (osajdaBaseGraph R₁.k)) s₁ :=
      isGraphWalk_sliceWalk hq₁ (c - a₁) (d - c) (by omega)
    have hs₂ : IsGraphWalk (coverAdj (osajdaBaseGraph R₂.k)) s₂ :=
      isGraphWalk_sliceWalk hq₂ (c - a₂) (d - c) (by omega)
    have hs10 : R₁.embed (s₁ 0) = 1 * osajdaPresentation.evalGroup (w.take c) := by
      have h := relator_walk_embed_eq (R := R₁) (x := 1) (w := w) (a := a₁) (m := b₁ - a₁)
        (by omega) hq₁ (by simpa using hq10) hq1w ⟨c - a₁, by omega⟩
      have heq : a₁ + (c - a₁) = c := by omega
      simpa [s₁, sliceWalk, heq] using h
    have hs20 : R₂.embed (s₂ 0) = 1 * osajdaPresentation.evalGroup (w.take c) := by
      have h := relator_walk_embed_eq (R := R₂) (x := 1) (w := w) (a := a₂) (m := b₂ - a₂)
        (by omega) hq₂ (by simpa using hq20) hq2w ⟨c - a₂, by omega⟩
      have heq : a₂ + (c - a₂) = c := by omega
      simpa [s₂, sliceWalk, heq] using h
    have hs1w : walkWord (osajdaCoverLbl R₁.k) s₁ = (w.drop c).take (d - c) := by
      rw [walkWord_sliceWalk, hq1w, List.drop_take, List.drop_drop, List.take_take]
      have h1 : a₁ + (c - a₁) = c := by omega
      have h2 : min (d - c) (b₁ - a₁ - (c - a₁)) = d - c := by omega
      rw [h1, h2]
    have hs2w : walkWord (osajdaCoverLbl R₂.k) s₂ = (w.drop c).take (d - c) := by
      rw [walkWord_sliceWalk, hq2w, List.drop_take, List.drop_drop, List.take_take]
      have h1 : a₂ + (c - a₂) = c := by omega
      have h2 : min (d - c) (b₂ - a₂ - (c - a₂)) = d - c := by omega
      rw [h1, h2]
    exact hnsame (same_of_shared_geodesic_subword hgeo (by omega) hs₁ hs₂ hs10 hs20 hs1w hs2w hge)
  have hg1 : osajdaPresentation.girth R₁.k = 2 * (24 * (R₁.k + 2)) + 1 := rfl
  have hg2 : osajdaPresentation.girth R₂.k = 2 * (24 * (R₂.k + 2)) + 1 := rfl
  by_cases ha : a₁ < a₂
  · left; refine ⟨ha, ?_⟩
    by_contra hle; push Not at hle
    have hlt := hoverlap a₂ b₂ (by omega) (by omega) (by omega)
    have hlt2 : 48 * (b₂ - a₂) < osajdaPresentation.girth R₂.k :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    rw [hg2] at hlt2; omega
  · by_cases ha' : a₂ < a₁
    · right; refine ⟨ha', ?_⟩
      by_contra hle; push Not at hle
      have hlt := hoverlap a₁ b₁ (by omega) (by omega) (by omega)
      have hlt1 : 48 * (b₁ - a₁) < osajdaPresentation.girth R₁.k :=
        lt_of_lt_of_le hlt (min_le_left _ _)
      rw [hg1] at hlt1; omega
    · exfalso
      have haeq : a₁ = a₂ := by omega
      have hlt := hoverlap a₁ (min b₁ b₂) (by omega) (by omega) (le_refl _)
      have h1 : 48 * (min b₁ b₂ - a₁) < osajdaPresentation.girth R₁.k :=
        lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : 48 * (min b₁ b₂ - a₁) < osajdaPresentation.girth R₂.k :=
        lt_of_lt_of_le hlt (min_le_right _ _)
      rw [hg1] at h1; rw [hg2] at h2
      omega

/-- Core cuts of a relator translate `R` between `ua` and `ub`: separating cuts outside the two
radius-`(R.k + 2)` metric balls around `ua.1.1` and `ub.1.1`. -/
noncomputable def coreCuts (R : RelatorTranslate)
    (ua ub : CoverVert (osajdaBaseGraph R.k)) :
    Finset (BipartiteEdge (osajdaBaseGraph R.k)) :=
  sepCuts (osajdaBaseGraph R.k) ua ub \
    (ballEdges (osajdaBaseGraph R.k) ua.val.1 (R.k + 2) ∪
      ballEdges (osajdaBaseGraph R.k) ub.val.1 (R.k + 2))

/-- Core wall set of a relator translate `R` between `ua` and `ub`. -/
noncomputable def coreWalls (R : RelatorTranslate)
    (ua ub : CoverVert (osajdaBaseGraph R.k)) : Finset OsajdaWallId := by
  classical
  exact (coreCuts R ua ub).image R.wall

/-- Membership characterization for `coreCuts`. -/
@[simp] theorem mem_coreCuts_iff (R : RelatorTranslate)
    (ua ub : CoverVert (osajdaBaseGraph R.k)) (c : BipartiteEdge (osajdaBaseGraph R.k)) :
    c ∈ coreCuts R ua ub ↔
      c ∈ sepCuts (osajdaBaseGraph R.k) ua ub ∧
        c ∉ ballEdges (osajdaBaseGraph R.k) ua.val.1 (R.k + 2) ∧
        c ∉ ballEdges (osajdaBaseGraph R.k) ub.val.1 (R.k + 2) := by
  simp only [coreCuts, Finset.mem_sdiff, Finset.mem_union, not_or]

/-- Membership characterization for `coreWalls`. -/
@[simp] theorem mem_coreWalls_iff (R : RelatorTranslate)
    (ua ub : CoverVert (osajdaBaseGraph R.k)) (Λ : OsajdaWallId) :
    Λ ∈ coreWalls R ua ub ↔ ∃ c ∈ coreCuts R ua ub, R.wall c = Λ := by
  classical
  unfold coreWalls
  exact Finset.mem_image

/-- Every heavy relator interval contributes at least `18 * (R.k + 2)` core walls. -/
theorem card_coreWalls_ge (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {R : RelatorTranslate} {a b : ℕ} (hheavy : 22 * (R.k + 2) ≤ b - a)
    (hbw : b ≤ w.length) {ua ub : CoverVert (osajdaBaseGraph R.k)}
    (hua : R.embed ua = osajdaPresentation.evalGroup (w.take a))
    (hub : R.embed ub = osajdaPresentation.evalGroup (w.take b)) :
    18 * (R.k + 2) ≤ (coreWalls R ua ub).card := by
  classical
  have hcard_eq : (coreWalls R ua ub).card = (coreCuts R ua ub).card :=
    Finset.card_image_of_injective _ (cutWall_injective_of_hyp hinj hconv hladder R)
  rw [hcard_eq]
  have hab : a ≤ b := by omega
  have hsub_geo : IsCayleyGeodesic ((w.drop a).take (b - a)) :=
    hgeo.subword a (b - a) (by omega)
  have hdist : ∀ (L : ℕ) (q : Fin (L + 1) → CoverVert (osajdaBaseGraph R.k)),
      IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) q →
      q 0 = ua → q (Fin.last L) = ub → 22 * (R.k + 2) ≤ L := by
    intro L q hq hq0 hqL
    have hemb := R.embed_walk q hq
    rw [hq0, hqL, hua, hub] at hemb
    have h1 := evalGroup_take_add 1 w a (b - a)
    simp only [one_mul, Nat.add_sub_of_le hab] at h1
    have heval : osajdaPresentation.evalGroup (walkWord (osajdaCoverLbl R.k) q) =
        osajdaPresentation.evalGroup ((w.drop a).take (b - a)) :=
      mul_left_cancel (hemb.symm.trans h1)
    have hle := hsub_geo (walkWord (osajdaCoverLbl R.k) q) heval
    rw [walkWord_length, List.length_take, List.length_drop] at hle
    omega
  have hg : osajdaGirthParam R.k = 24 * (R.k + 2) := osajdaGirthParam_def R.k
  have h12r : 12 * (R.k + 2) < osajdaGirthParam R.k := by omega
  rcases cover_sep_outside_two_balls (osajdaBaseGraph R.k) (L := 22 * (R.k + 2))
      (r := R.k + 2) (a := ua) (b := ub) (u₁ := ua.val.1) (u₂ := ub.val.1) h12r hdist with h1 | h2
  · change osajdaGirthParam R.k ≤ (coreCuts R ua ub).card + 4 * (R.k + 2) at h1
    omega
  · change 22 * (R.k + 2) ≤ (coreCuts R ua ub).card + 4 * (R.k + 2) at h2
    omega

/-- Any cut `c ∈ sepCuts (osajdaBaseGraph R.k) ua ub` is crossed by at least one step `i ∈ [a, b)`
of a covering walk in `R`. -/
theorem exists_step_inRelatorCut_of_sepCuts {w : List (OsajdaAlpha × Bool)} {R : RelatorTranslate}
    {a b : ℕ} (hcov : CoversGeodesicInterval w R a b)
    {ua ub : CoverVert (osajdaBaseGraph R.k)} (hinj : RelatorInjectiveHyp)
    (hua : R.embed ua = osajdaPresentation.evalGroup (w.take a))
    (hub : R.embed ub = osajdaPresentation.evalGroup (w.take b))
    {c : BipartiteEdge (osajdaBaseGraph R.k)}
    (hc : c ∈ sepCuts (osajdaBaseGraph R.k) ua ub) :
    ∃ i : Fin w.length, a ≤ i.val ∧ i.val < b ∧ InRelatorCut R c (wordEdge 1 w i) := by
  rcases hcov with ⟨hab, hbw, q, hq, hq0, hqw⟩
  have hq0_eq : q 0 = ua := by
    have h1 := hq0.trans hua.symm
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def] at h1
    exact hinj R.k R.v₀ (mul_left_cancel h1)
  have hqL_eq : q (Fin.last (b - a)) = ub := by
    have h1 := relator_walk_embed_eq (R := R) (x := 1) (w := w) (a := a) (m := b - a)
      (by omega) hq (by simpa using hq0) hqw (Fin.last (b - a))
    simp only [Fin.val_last, one_mul, Nat.add_sub_of_le hab] at h1
    have h2 := h1.trans hub.symm
    rw [RelatorTranslate.embed_def, RelatorTranslate.embed_def] at h2
    exact hinj R.k R.v₀ (mul_left_cancel h2)
  let Z := osajdaBaseGraph R.k
  let p : Fin (b - a + 1) → Z.V := fun s ↦ (q s).val.1
  have hp : IsGraphWalk Z.adj p := fun s ↦ (hq s).1
  have hpar := ambientWalk_parity Z (fun s ↦ (q s).val) hq
  rw [hq0_eq, hqL_eq] at hpar
  have hdiff : ua.val.2 c ≠ ub.val.2 c := (mem_sepCuts_iff Z ua ub c).mp hc
  have hwt : walkParity Z p hp c = true := by
    have he := congrFun hpar c
    change ub.val.2 c = xor (ua.val.2 c) (walkParity Z p hp c) at he
    cases h1 : ua.val.2 c <;> cases h2 : ub.val.2 c <;> cases h3 : walkParity Z p hp c <;>
      rw [h1, h2] at hdiff <;> rw [h1, h2, h3] at he <;> simp at hdiff he ⊢
  have hmem := mem_baseWalkEdges_of_walkParity_true Z p hp c hwt
  rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
  refine ⟨⟨a + s.val, by omega⟩, by simp, by dsimp; omega, q s.castSucc, q s.succ, hq s, hs, ?_⟩
  exact (relator_walk_edge_eq (R := R) (x := 1) (w := w) (a := a) (m := b - a)
    (by omega) hq (by simpa using hq0) hqw s).symm

/-- Helper: if an edge `e` lies in `InRelatorCut R c` and in `InRelatorCut R' c'`, and `R.embed u`
also belongs to `R'` with `¬ R.Same R'`, then
`c ∈ ballEdges (osajdaBaseGraph R.k) u.1.1 (R.k + 2)`. -/
theorem mem_ballEdges_of_shared_cut_and_vertex (hconv : RelatorConvexHyp)
    {R R' : RelatorTranslate} (hnsame : ¬ R.Same R')
    {c : BipartiteEdge (osajdaBaseGraph R.k)} {c' : BipartiteEdge (osajdaBaseGraph R'.k)}
    {e : CayleyDirEdge} (h1 : InRelatorCut R c e) (h2 : InRelatorCut R' c' e)
    {u : CoverVert (osajdaBaseGraph R.k)} {u' : CoverVert (osajdaBaseGraph R'.k)}
    (hu : R.embed u = R'.embed u') :
    c ∈ ballEdges (osajdaBaseGraph R.k) u.val.1 (R.k + 2) := by
  rcases h1 with ⟨x, y, hxy, hc, rfl⟩
  rcases h2 with ⟨x', y', hx'y', _, he2⟩
  have hx : R.embed x = R'.embed x' := (congrArg Prod.fst he2).symm
  have hsnd : osajdaCoverLbl R.k x y = osajdaCoverLbl R'.k x' y' := (congrArg Prod.snd he2).symm
  have hy : R.embed y = R'.embed y' := by
    rw [R.embed_step hxy, R'.embed_step hx'y', hx, hsnd]
  have hdx := relator_inter_withinDist hconv hnsame hu hx
  have hdy := relator_inter_withinDist hconv hnsame hu hy
  rw [← hc, edgeOf_mem_ballEdges_iff (osajdaBaseGraph R.k) hxy.1]
  exact ⟨hdx, hdy⟩

/-- **Core Wall Isolation**: for a maximal heavy interval `[a, b]` of `R`, NO step `j` of `w`
outside `[a, b)` crosses any wall in `coreWalls R ua ub`. -/
theorem coreWalls_isolated (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {R : RelatorTranslate} {a b : ℕ}
    (hcov : CoversGeodesicInterval w R a b)
    (hmax : ∀ t : ℕ, t ≤ w.length →
      ((∃ u : CoverVert (osajdaBaseGraph R.k),
        R.embed u = osajdaPresentation.evalGroup (w.take t)) ↔ a ≤ t ∧ t ≤ b))
    {ua ub : CoverVert (osajdaBaseGraph R.k)}
    (hua : R.embed ua = osajdaPresentation.evalGroup (w.take a))
    (hub : R.embed ub = osajdaPresentation.evalGroup (w.take b))
    {c : BipartiteEdge (osajdaBaseGraph R.k)} (hc : c ∈ coreCuts R ua ub)
    {j : Fin w.length} (hj : j.val < a ∨ b ≤ j.val) :
    osajdaWallMk (wordEdge 1 w j) ≠ R.wall c := by
  intro hwall_j
  have hc_sep : c ∈ sepCuts (osajdaBaseGraph R.k) ua ub := (mem_coreCuts_iff R ua ub c).mp hc |>.1
  have hc_not_a : c ∉ ballEdges (osajdaBaseGraph R.k) ua.val.1 (R.k + 2) :=
    (mem_coreCuts_iff R ua ub c).mp hc |>.2.1
  have hc_not_b : c ∉ ballEdges (osajdaBaseGraph R.k) ub.val.1 (R.k + 2) :=
    (mem_coreCuts_iff R ua ub c).mp hc |>.2.2
  obtain ⟨i, hai, hib, hi_cut⟩ := exists_step_inRelatorCut_of_sepCuts hcov hinj hua hub hc_sep
  have hne_ij : i ≠ j := fun h ↦ by subst h; omega
  have hwall_ij : osajdaWallMk (wordEdge 1 w i) = osajdaWallMk (wordEdge 1 w j) :=
    hi_cut.wall_eq.trans hwall_j.symm
  have hne_e : ¬ DirEdgeMatches (wordEdge 1 w i) (wordEdge 1 w j) :=
    hgeo.not_dirEdgeMatches 1 hne_ij
  rcases hcov with ⟨hab, hbw, qR, hqR, hqR0, hqRw⟩
  -- Helper showing any interval `[c₁, c₂] ⊆ [a, b]` covered by `R'` with length `≥ 22*(R'.k+2)`
  -- forces `R.Same R'`.
  have hsame_of_sub : ∀ (R' : RelatorTranslate) (c₁ c₂ : ℕ),
      a ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ b → 22 * (R'.k + 2) ≤ c₂ - c₁ →
      CoversGeodesicInterval w R' c₁ c₂ → R.Same R' := by
    intro R' c₁ c₂ ha1 h12 h2b hlen hcov'
    rcases hcov' with ⟨_, _, q', hq', hq'0, hq'w⟩
    let sR := sliceWalk qR (c₁ - a) (c₂ - c₁) (by omega)
    have hsR : IsGraphWalk (coverAdj (osajdaBaseGraph R.k)) sR :=
      isGraphWalk_sliceWalk hqR (c₁ - a) (c₂ - c₁) (by omega)
    have hsR0 : R.embed (sR 0) = 1 * osajdaPresentation.evalGroup (w.take c₁) := by
      have h := relator_walk_embed_eq (R := R) (x := 1) (w := w) (a := a) (m := b - a)
        (by omega) hqR (by simpa using hqR0) hqRw ⟨c₁ - a, by omega⟩
      have heq : a + (c₁ - a) = c₁ := by omega
      simpa [sR, sliceWalk, heq] using h
    have hsRw : walkWord (osajdaCoverLbl R.k) sR = (w.drop c₁).take (c₂ - c₁) := by
      rw [walkWord_sliceWalk, hqRw, List.drop_take, List.drop_drop, List.take_take]
      have h1 : a + (c₁ - a) = c₁ := by omega
      have h2 : min (c₂ - c₁) (b - a - (c₁ - a)) = c₂ - c₁ := by omega
      rw [h1, h2]
    have hlong : min (osajdaPresentation.girth R.k) (osajdaPresentation.girth R'.k) ≤
        48 * (c₂ - c₁) := by
      have hmin : min (osajdaPresentation.girth R.k) (osajdaPresentation.girth R'.k) ≤
          osajdaPresentation.girth R'.k := min_le_right _ _
      have hg : osajdaPresentation.girth R'.k = 2 * (24 * (R'.k + 2)) + 1 := rfl
      omega
    exact same_of_shared_geodesic_subword hgeo (by omega) hsR hq' hsR0 (by simpa using hq'0)
      hsRw hq'w hlong
  rcases hj with hj_lt | hj_ge
  · -- Case `j.1 < a ≤ i.1 < b`: ladder from `wordEdge 1 w j` to `wordEdge 1 w i`
    obtain ⟨m, L, t, _, hLm, ht0, htm, htstep, _, hcov_step⟩ :=
      ladder_subword_covers hinj hladder hgeo (by omega : j.val < i.val) hwall_ij.symm
    have hm1 : 1 ≤ m := L.hm
    let sl : Fin m := ⟨m - 1, by omega⟩
    have hsl_succ : sl.succ = Fin.last m := Fin.ext (by simp [sl, Fin.last]; omega)
    have htsl_end : j.val + t sl.succ = i.val + 1 := by rw [hsl_succ, htm]; omega
    by_cases hcase : a ≤ j.val + t sl.castSucc
    · have hcov_l := hcov_step sl
      have hsame_l : R.Same (L.R sl) :=
        hsame_of_sub (L.R sl) (j.val + t sl.castSucc) (j.val + t sl.succ) hcase
          (by have := htstep sl; omega) (by omega) (by have := htstep sl; omega) hcov_l
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        have h0eq : sl.castSucc = 0 := Fin.ext (by simp [sl, hm_eq])
        rw [h0eq, ht0, Nat.add_zero] at hcase
        omega
      let sp : Fin m := ⟨m - 2, by omega⟩
      have hsp_succ : sp.succ = sl.castSucc := Fin.ext (by simp [sp, sl]; omega)
      have hsl_eq : (⟨m - 2 + 1, by omega⟩ : Fin m) = sl := Fin.ext (by simp [sl]; omega)
      have hnsame_p : ¬ R.Same (L.R sp) := fun hsp ↦
        L.adj_not_same (m - 2) (by omega) (hsp.symm.trans (hsl_eq ▸ hsame_l))
      have hlt_a : j.val + t sp.castSucc < a := by
        by_contra hge; push Not at hge
        have hsp_end : j.val + t sp.succ ≤ b := by
          rw [hsp_succ]; have := htstep sl; omega
        exact hnsame_p (hsame_of_sub (L.R sp) (j.val + t sp.castSucc) (j.val + t sp.succ) hge
          (by have := htstep sp; omega) hsp_end
          (by have := htstep sp; omega) (hcov_step sp))
      obtain ⟨ua', hua'⟩ := mem_relator_of_coversGeodesicInterval (t := a) (hcov_step sp)
        (by omega) (by rw [hsp_succ]; omega)
      have hL_end : InRelatorCut (L.R sl) (L.c sl) (wordEdge 1 w i) :=
        (hsl_succ ▸ L.in_right sl).of_dirEdgeMatches (dirEdgeMatches_symm hLm)
      have hL_mid_R : InRelatorCut R c (L.f sl.castSucc) :=
        inRelatorCut_of_same_shared_edge hinj hsame_l hi_cut hL_end (L.in_left sl)
      have hL_mid_p : InRelatorCut (L.R sp) (L.c sp) (L.f sl.castSucc) :=
        hsp_succ ▸ L.in_right sp
      exact hc_not_a (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame_p hL_mid_R hL_mid_p
        (hua.trans hua'.symm))
    · have hcov_l := hcov_step sl
      have hnsame_l : ¬ R.Same (L.R sl) := by
        intro hsame_l
        have hmem_start := mem_relator_of_coversGeodesicInterval
          (hcov_l.of_same hsame_l.symm) (le_refl _) (by have := htstep sl; omega)
        have hle_w : j.val + t sl.castSucc ≤ w.length := by
          have := htstep sl; omega
        have hge_a := ((hmax (j.val + t sl.castSucc) hle_w).mp hmem_start).1
        omega
      obtain ⟨ua', hua'⟩ := mem_relator_of_coversGeodesicInterval (t := a) hcov_l
        (by omega) (by omega)
      have hL_end : InRelatorCut (L.R sl) (L.c sl) (wordEdge 1 w i) :=
        (hsl_succ ▸ L.in_right sl).of_dirEdgeMatches (dirEdgeMatches_symm hLm)
      exact hc_not_a (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame_l hi_cut hL_end
        (hua.trans hua'.symm))
  · -- Case `a ≤ i.1 < b ≤ j.1`: ladder from `wordEdge 1 w i` to `wordEdge 1 w j`
    obtain ⟨m, L, t, hL0, _, ht0, htm, htstep, hmono, hcov_step⟩ :=
      ladder_subword_covers hinj hladder hgeo (by omega : i.val < j.val) hwall_ij
    have hm1 : 1 ≤ m := L.hm
    let s0 : Fin m := ⟨0, by omega⟩
    have hs0_cast : s0.castSucc = 0 := Fin.ext rfl
    have hts0_start : i.val + t s0.castSucc = i.val := by rw [hs0_cast, ht0, Nat.add_zero]
    by_cases hcase : i.val + t s0.succ ≤ b
    · have hcov_0 := hcov_step s0
      have hsame_0 : R.Same (L.R s0) :=
        hsame_of_sub (L.R s0) (i.val + t s0.castSucc) (i.val + t s0.succ) (by omega)
          (by have := htstep s0; omega) hcase (by have := htstep s0; omega) hcov_0
      have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        have h1eq : s0.succ = Fin.last m := Fin.ext (by simp [s0, Fin.last, hm_eq])
        rw [h1eq, htm] at hcase
        omega
      let s1 : Fin m := ⟨1, by omega⟩
      have hs1_cast : s1.castSucc = s0.succ := Fin.ext (by simp [s0, s1])
      have hnsame_1 : ¬ R.Same (L.R s1) := fun hs1 ↦
        L.adj_not_same 0 (by omega) (hsame_0.symm.trans hs1)
      have hgt_b : b < i.val + t s1.succ := by
        by_contra hle; push Not at hle
        have hs1_start : a ≤ i.val + t s1.castSucc := by
          rw [hs1_cast]; have := htstep s0; omega
        exact hnsame_1 (hsame_of_sub (L.R s1) (i.val + t s1.castSucc) (i.val + t s1.succ)
          hs1_start (by have := htstep s1; omega) hle
          (by have := htstep s1; omega) (hcov_step s1))
      obtain ⟨ub', hub'⟩ := mem_relator_of_coversGeodesicInterval (t := b) (hcov_step s1)
        (by rw [hs1_cast]; omega) (by omega)
      have hL_start : InRelatorCut (L.R s0) (L.c s0) (wordEdge 1 w i) :=
        (hs0_cast ▸ L.in_left s0).of_dirEdgeMatches (dirEdgeMatches_symm hL0)
      have hL_mid_R : InRelatorCut R c (L.f s0.succ) :=
        inRelatorCut_of_same_shared_edge hinj hsame_0 hi_cut hL_start (L.in_right s0)
      have hL_mid_1 : InRelatorCut (L.R s1) (L.c s1) (L.f s0.succ) :=
        hs1_cast ▸ L.in_left s1
      exact hc_not_b (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame_1 hL_mid_R hL_mid_1
        (hub.trans hub'.symm))
    · have hcov_0 := hcov_step s0
      have hnsame_0 : ¬ R.Same (L.R s0) := by
        intro hsame_0
        have hmem_end := mem_relator_of_coversGeodesicInterval
          (hcov_0.of_same hsame_0.symm) (by have := htstep s0; omega) (le_refl _)
        have hle_w : i.val + t s0.succ ≤ w.length := by
          have := hmono s0.succ (Fin.last m) (Nat.le_of_lt_succ s0.succ.isLt)
          rw [htm] at this; omega
        have hle_b := ((hmax (i.val + t s0.succ) hle_w).mp hmem_end).2
        omega
      obtain ⟨ub', hub'⟩ := mem_relator_of_coversGeodesicInterval (t := b) hcov_0
        (by omega) (by omega)
      have hL_start : InRelatorCut (L.R s0) (L.c s0) (wordEdge 1 w i) :=
        (hs0_cast ▸ L.in_left s0).of_dirEdgeMatches (dirEdgeMatches_symm hL0)
      exact hc_not_b (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame_0 hi_cut hL_start
        (hub.trans hub'.symm))

/-- Every wall in `coreWalls R ua ub` separates `1` from `evalGroup w`. -/
theorem coreWalls_separates (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {R : RelatorTranslate} {a b : ℕ}
    (hcov : CoversGeodesicInterval w R a b)
    (hmax : ∀ t : ℕ, t ≤ w.length →
      ((∃ u : CoverVert (osajdaBaseGraph R.k),
        R.embed u = osajdaPresentation.evalGroup (w.take t)) ↔ a ≤ t ∧ t ≤ b))
    {ua ub : CoverVert (osajdaBaseGraph R.k)}
    (hua : R.embed ua = osajdaPresentation.evalGroup (w.take a))
    (hub : R.embed ub = osajdaPresentation.evalGroup (w.take b))
    {Λ : OsajdaWallId} (hΛ : Λ ∈ coreWalls R ua ub) :
    (osajdaWallspace.wall Λ).SeparatesPoints (osajdaPresentation.evalGroup w) 1 := by
  rcases (mem_coreWalls_iff R ua ub Λ).mp hΛ with ⟨c, hc, rfl⟩
  have h1 : osajdaWallParity (R.wall c) (R.embed ua) = osajdaWallParity (R.wall c) 1 := by
    rw [hua, ← one_mul (osajdaPresentation.evalGroup (w.take a)), osajdaWallParity_mul_evalGroup]
    have hfalse : wordCrossParity (R.wall c) 1 (w.take a) = false := by
      apply wordCrossParity_false_of_forall_ne
      intro j
      have hj_lt : j.val < a := by
        have h1 := j.isLt; have h2 := List.length_take (i := a) (l := w); omega
      have hbw : b ≤ w.length := hcov.2.1
      have hab : a ≤ b := hcov.1
      have hedge : wordEdge 1 (w.take a) j = wordEdge 1 w ⟨j.val, by omega⟩ := by
        refine Prod.ext ?_ ?_
        · rw [wordEdge_fst, wordEdge_fst, List.take_take, Nat.min_eq_left (le_of_lt hj_lt)]
        · rw [wordEdge_snd, wordEdge_snd, List.getElem_take]
      rw [hedge]
      exact coreWalls_isolated hinj hconv hladder hgeo hcov hmax hua hub hc (Or.inl hj_lt)
    rw [hfalse, Bool.xor_false]
  have h2 : osajdaWallParity (R.wall c) (osajdaPresentation.evalGroup w) =
      osajdaWallParity (R.wall c) (R.embed ub) := by
    have hsplit : osajdaPresentation.evalGroup w =
        R.embed ub * osajdaPresentation.evalGroup (w.drop b) := by
      rw [hub, GraphicalPresentation.evalGroup_def, GraphicalPresentation.evalGroup_def,
        GraphicalPresentation.evalGroup_def, ← map_mul, ← evalWord_append, List.take_append_drop]
    rw [hsplit, osajdaWallParity_mul_evalGroup]
    have hfalse : wordCrossParity (R.wall c) (R.embed ub) (w.drop b) = false := by
      apply wordCrossParity_false_of_forall_ne
      intro j
      have hjw : b + j.val < w.length := by
        have h1 := j.isLt; have h2 := List.length_drop (i := b) (l := w); omega
      have hedge : wordEdge (R.embed ub) (w.drop b) j = wordEdge 1 w ⟨b + j.val, hjw⟩ := by
        refine Prod.ext ?_ ?_
        · rw [wordEdge_fst, wordEdge_fst, hub, one_mul]
          have hadd := evalGroup_take_add 1 w b j.val
          simpa using hadd.symm
        · rw [wordEdge_snd, wordEdge_snd, List.getElem_drop]
      rw [hedge]
      exact coreWalls_isolated hinj hconv hladder hgeo hcov hmax hua hub hc
        (Or.inr (Nat.le_add_right b j.val))
    rw [hfalse, Bool.xor_false]
  rw [osajdaWallspace_separatesPoints_iff, h2, ← h1]
  exact (osajdaWallParity_ne_of_mem_sepCuts hinj hconv hladder R
    ((mem_coreCuts_iff R ua ub c).mp hc).1).symm

/-- Core wall sets of two non-equivalent maximal heavy intervals are disjoint. -/
theorem coreWalls_disjoint (hinj : RelatorInjectiveHyp) (hconv : RelatorConvexHyp)
    (hladder : LadderGeodesicHyp) {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    {R₁ R₂ : RelatorTranslate} (hnsame : ¬ R₁.Same R₂)
    {a₁ b₁ a₂ b₂ : ℕ}
    (hcov₁ : CoversGeodesicInterval w R₁ a₁ b₁) (hcov₂ : CoversGeodesicInterval w R₂ a₂ b₂)
    (hmax₂ : ∀ t : ℕ, t ≤ w.length →
      ((∃ u : CoverVert (osajdaBaseGraph R₂.k),
        R₂.embed u = osajdaPresentation.evalGroup (w.take t)) ↔ a₂ ≤ t ∧ t ≤ b₂))
    (hh₁ : 22 * (R₁.k + 2) ≤ b₁ - a₁) (hh₂ : 22 * (R₂.k + 2) ≤ b₂ - a₂)
    {ua₁ ub₁ : CoverVert (osajdaBaseGraph R₁.k)} {ua₂ ub₂ : CoverVert (osajdaBaseGraph R₂.k)}
    (hua₁ : R₁.embed ua₁ = osajdaPresentation.evalGroup (w.take a₁))
    (hub₁ : R₁.embed ub₁ = osajdaPresentation.evalGroup (w.take b₁))
    (hua₂ : R₂.embed ua₂ = osajdaPresentation.evalGroup (w.take a₂))
    (hub₂ : R₂.embed ub₂ = osajdaPresentation.evalGroup (w.take b₂)) :
    Disjoint (coreWalls R₁ ua₁ ub₁) (coreWalls R₂ ua₂ ub₂) := by
  rw [Finset.disjoint_left]
  intro Λ hΛ1 hΛ2
  rcases (mem_coreWalls_iff R₁ ua₁ ub₁ Λ).mp hΛ1 with ⟨c₁, hc₁, rfl⟩
  rcases (mem_coreWalls_iff R₂ ua₂ ub₂ (R₁.wall c₁)).mp hΛ2 with ⟨c₂, hc₂, hwall_eq⟩
  have hc₁_sep := ((mem_coreCuts_iff R₁ ua₁ ub₁ c₁).mp hc₁).1
  obtain ⟨i, ha1i, hib1, hi_cut1⟩ :=
    exists_step_inRelatorCut_of_sepCuts hcov₁ hinj hua₁ hub₁ hc₁_sep
  have hi_in2 : a₂ ≤ i.val ∧ i.val < b₂ := by
    by_contra hout
    have hdisj : i.val < a₂ ∨ b₂ ≤ i.val := by omega
    exact coreWalls_isolated hinj hconv hladder hgeo hcov₂ hmax₂ hua₂ hub₂ hc₂ hdisj
      (hi_cut1.wall_eq.trans hwall_eq.symm)
  rcases hcov₂ with ⟨hab2, hb2w, q₂, hq₂, hq20, hq2w⟩
  let s : Fin (b₂ - a₂) := ⟨i.val - a₂, by omega⟩
  have hcov₂_copy : CoversGeodesicInterval w R₂ a₂ b₂ := ⟨hab2, hb2w, q₂, hq₂, hq20, hq2w⟩
  have hi_edge2 : wordEdge 1 w i =
      (R₂.embed (q₂ s.castSucc), osajdaCoverLbl R₂.k (q₂ s.castSucc) (q₂ s.succ)) := by
    have h := relator_walk_edge_eq (R := R₂) (x := 1) (w := w) (a := a₂) (m := b₂ - a₂)
      (by omega) hq₂ (by simpa using hq20) hq2w s
    have hidx : (⟨a₂ + s.val, by omega⟩ : Fin w.length) = i := Fin.ext (by simp [s]; omega)
    rwa [hidx] at h
  let c₂' := (osajdaBaseGraph R₂.k).edgeOf (q₂ s.castSucc).val.1 (q₂ s.succ).val.1 (hq₂ s).1
  have hi_cut2 : InRelatorCut R₂ c₂' (wordEdge 1 w i) :=
    ⟨q₂ s.castSucc, q₂ s.succ, hq₂ s, rfl, hi_edge2.symm⟩
  rcases maximal_heavy_span_order hgeo hnsame hcov₁ hcov₂_copy hh₁ hh₂ with
      ⟨ha12, hb12⟩ | ⟨ha21, hb21⟩
  · -- `a₁ < a₂ ≤ i.1 < b₁ < b₂`: `b₁ ∈ [a₂, b₂]`
    obtain ⟨ub₁', hub₁'⟩ :=
      mem_relator_of_coversGeodesicInterval (t := b₁) hcov₂_copy (by omega) (by omega)
    exact ((mem_coreCuts_iff R₁ ua₁ ub₁ c₁).mp hc₁).2.2
      (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame hi_cut1 hi_cut2 (hub₁.trans hub₁'.symm))
  · -- `a₂ < a₁ ≤ i.1 < b₂ < b₁`: `a₁ ∈ [a₂, b₂]`
    obtain ⟨ua₁', hua₁'⟩ :=
      mem_relator_of_coversGeodesicInterval (t := a₁) hcov₂_copy (by omega) (by omega)
    exact ((mem_coreCuts_iff R₁ ua₁ ub₁ c₁).mp hc₁).2.1
      (mem_ballEdges_of_shared_cut_and_vertex hconv hnsame hi_cut1 hi_cut2 (hua₁.trans hua₁'.symm))

end HeavyIntervalCore

section WallProperness

/-- Explicit word-length bound in terms of the wall separation count `N`. -/
noncomputable def wallProperLengthBound (N : ℕ) : ℕ :=
  N + N * (Finset.range (N + 1)).sup (fun k ↦ Fintype.card (CoverVert (osajdaBaseGraph k)))

/-- Any Cayley geodesic `w` with `wallSeparationCount osajdaWallspace (evalGroup w) 1 ≤ N` has
length bounded by `wallProperLengthBound N`. -/
theorem geodesic_length_le_wallProperLengthBound (hinj : RelatorInjectiveHyp)
    (hconv : RelatorConvexHyp) (hladder : LadderGeodesicHyp) {N : ℕ}
    {w : List (OsajdaAlpha × Bool)} (hgeo : IsCayleyGeodesic w)
    (hsep : Wallspace.wallSeparationCount osajdaWallspace
      (osajdaPresentation.evalGroup w) 1 ≤ N) :
    w.length ≤ wallProperLengthBound N := by
  classical
  let g := osajdaPresentation.evalGroup w
  let IsHeavyLeft (a : ℕ) : Prop :=
    ∃ (R : RelatorTranslate) (b : ℕ),
      22 * (R.k + 2) ≤ b - a ∧ CoversGeodesicInterval w R a b ∧
      ∀ t : ℕ, t ≤ w.length →
        ((∃ u : CoverVert (osajdaBaseGraph R.k),
          R.embed u = osajdaPresentation.evalGroup (w.take t)) ↔ a ≤ t ∧ t ≤ b)
  let A_heavy : Finset ℕ := (Finset.range (w.length + 1)).filter IsHeavyLeft
  let getR : ∀ a ∈ A_heavy, RelatorTranslate := fun a ha ↦ (Finset.mem_filter.mp ha).2.choose
  let getB : ∀ a ∈ A_heavy, ℕ := fun a ha ↦ (Finset.mem_filter.mp ha).2.choose_spec.choose
  have hspec : ∀ (a : ℕ) (ha : a ∈ A_heavy),
      22 * ((getR a ha).k + 2) ≤ getB a ha - a ∧
      CoversGeodesicInterval w (getR a ha) a (getB a ha) ∧
      ∀ t : ℕ, t ≤ w.length →
        ((∃ u : CoverVert (osajdaBaseGraph (getR a ha).k),
          (getR a ha).embed u = osajdaPresentation.evalGroup (w.take t)) ↔
            a ≤ t ∧ t ≤ getB a ha) :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2.choose_spec.choose_spec
  let getUa : ∀ (a : ℕ) (ha : a ∈ A_heavy), CoverVert (osajdaBaseGraph (getR a ha).k) :=
    fun a ha ↦
    (mem_relator_of_coversGeodesicInterval (hspec a ha).2.1 (le_refl a)
      (hspec a ha).2.1.1).choose
  let getUb : ∀ (a : ℕ) (ha : a ∈ A_heavy), CoverVert (osajdaBaseGraph (getR a ha).k) :=
    fun a ha ↦
    (mem_relator_of_coversGeodesicInterval (hspec a ha).2.1 (hspec a ha).2.1.1
      (le_refl (getB a ha))).choose
  have hua_eq : ∀ (a : ℕ) (ha : a ∈ A_heavy),
      (getR a ha).embed (getUa a ha) = osajdaPresentation.evalGroup (w.take a) := fun a ha ↦
    (mem_relator_of_coversGeodesicInterval (hspec a ha).2.1 (le_refl a)
      (hspec a ha).2.1.1).choose_spec
  have hub_eq : ∀ (a : ℕ) (ha : a ∈ A_heavy),
      (getR a ha).embed (getUb a ha) = osajdaPresentation.evalGroup (w.take (getB a ha)) :=
    fun a ha ↦
    (mem_relator_of_coversGeodesicInterval (hspec a ha).2.1 (hspec a ha).2.1.1
      (le_refl (getB a ha))).choose_spec
  have hnsame_distinct : ∀ (a₁ : ℕ) (h₁ : a₁ ∈ A_heavy) (a₂ : ℕ) (h₂ : a₂ ∈ A_heavy),
      a₁ ≠ a₂ → ¬ (getR a₁ h₁).Same (getR a₂ h₂) := by
    intro a₁ h₁ a₂ h₂ hne hsame
    have ha1_le : a₁ ≤ w.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1)
    have ha2_le : a₂ ≤ w.length :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1)
    have hcov12 := (hspec a₁ h₁).2.1.of_same hsame
    have hcov21 := (hspec a₂ h₂).2.1.of_same hsame.symm
    have h1 : a₂ ≤ a₁ := ((hspec a₂ h₂).2.2 a₁ ha1_le).mp
      (mem_relator_of_coversGeodesicInterval hcov12 (le_refl a₁) hcov12.1) |>.1
    have h2 : a₁ ≤ a₂ := ((hspec a₁ h₁).2.2 a₂ ha2_le).mp
      (mem_relator_of_coversGeodesicInterval hcov21 (le_refl a₂) hcov21.1) |>.1
    omega
  -- Extend `getCoreWalls` to all `a : ℕ` using `dite` so `Finset.biUnion` is clean.
  let CW : ℕ → Finset OsajdaWallId := fun a ↦
    if ha : a ∈ A_heavy then coreWalls (getR a ha) (getUa a ha) (getUb a ha) else ∅
  let I_heavy_set : Finset ℕ := A_heavy.biUnion (fun a ↦
    if ha : a ∈ A_heavy then Finset.Ico a (getB a ha) else ∅)
  let I_light : Finset (Fin w.length) := Finset.univ.filter (fun i ↦ i.val ∉ I_heavy_set)
  let W_light : Finset OsajdaWallId := I_light.image (fun i ↦ osajdaWallMk (wordEdge 1 w i))
  let W_heavy : Finset OsajdaWallId := A_heavy.biUnion CW
  -- Step 1: Every `i ∈ I_light` has a unique wall crossing along `w`.
  have hlight_uniq : ∀ i ∈ I_light, ∀ j : Fin w.length, j ≠ i →
      osajdaWallMk (wordEdge 1 w j) ≠ osajdaWallMk (wordEdge 1 w i) := by
    intro i hi j hji hwall
    obtain ⟨R, a₀, b₀, ha0i, hib0, hlen0, hcov0⟩ :=
      exists_heavy_cover_of_repeated_step hinj hladder hgeo (Ne.symm hji) hwall.symm
    obtain ⟨a, b, haa0, hb0b, hcov_ab, hmax_ab⟩ := exists_maximal_span hconv hgeo hcov0
    have ha_mem : a ∈ A_heavy := by
      have ha_lt : a < w.length + 1 := by have := hcov_ab.1; have := hcov_ab.2.1; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, R, b, by omega, hcov_ab, hmax_ab⟩
    -- Notice `getR a ha_mem` MUST be `Same` to `R` (so `getB a ha_mem = b`!)
    have hsame_R : R.Same (getR a ha_mem) := by
      by_contra hns
      rcases maximal_heavy_span_order hgeo hns hcov_ab (hspec a ha_mem).2.1 (by omega)
        (hspec a ha_mem).1 with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> omega
    have hb_eq : getB a ha_mem = b := by
      have hbw1 : b ≤ w.length := hcov_ab.2.1
      have hbw2 : getB a ha_mem ≤ w.length := (hspec a ha_mem).2.1.2.1
      have h1 : b ≤ getB a ha_mem := ((hspec a ha_mem).2.2 b hbw1).mp
        (mem_relator_of_coversGeodesicInterval
          (hcov_ab.of_same hsame_R) hcov_ab.1 (le_refl b)) |>.2
      have h2 : getB a ha_mem ≤ b := (hmax_ab (getB a ha_mem) hbw2).mp
        (mem_relator_of_coversGeodesicInterval ((hspec a ha_mem).2.1.of_same hsame_R.symm)
          (hspec a ha_mem).2.1.1 (le_refl _)) |>.2
      omega
    have hi_in : i.val ∈ I_heavy_set := by
      refine Finset.mem_biUnion.mpr ⟨a, ha_mem, ?_⟩
      simp only [ha_mem, ↓reduceDIte, Finset.mem_Ico]
      omega
    exact (Finset.mem_filter.mp hi).2 hi_in
  -- Step 2: `W_light.card = I_light.card` and every `Λ ∈ W_light` separates `g` from `1`.
  have hlight_card : W_light.card = I_light.card := by
    refine Finset.card_image_of_injOn fun i hi j hj hij ↦ ?_
    by_contra hne
    exact hlight_uniq i hi j (Ne.symm hne) hij.symm
  have hlight_sep : ∀ Λ ∈ W_light, (osajdaWallspace.wall Λ).SeparatesPoints g 1 := by
    intro Λ hΛ
    rcases Finset.mem_image.mp hΛ with ⟨i, hi, rfl⟩
    rw [osajdaWallspace_separatesPoints_iff]
    have hpar : osajdaWallParity (osajdaWallMk (wordEdge 1 w i)) g =
        xor (osajdaWallParity (osajdaWallMk (wordEdge 1 w i)) 1)
          (wordCrossParity (osajdaWallMk (wordEdge 1 w i)) 1 w) := by
      dsimp only [g]
      simpa using osajdaWallParity_mul_evalGroup (osajdaWallMk (wordEdge 1 w i)) 1 w
    have htrue := wordCrossParity_true_of_unique (osajdaWallMk (wordEdge 1 w i)) w 1 i rfl
      (hlight_uniq i hi)
    rw [hpar, htrue, Bool.xor_true]
    cases osajdaWallParity (osajdaWallMk (wordEdge 1 w i)) 1 <;> simp
  -- Step 3: Every `Λ ∈ W_heavy` separates `g` from `1`.
  have hheavy_sep : ∀ Λ ∈ W_heavy, (osajdaWallspace.wall Λ).SeparatesPoints g 1 := by
    intro Λ hΛ
    rcases Finset.mem_biUnion.mp hΛ with ⟨a, ha, hΛa⟩
    simp only [CW, ha, ↓reduceDIte] at hΛa
    exact coreWalls_separates hinj hconv hladder hgeo (hspec a ha).2.1 (hspec a ha).2.2
      (hua_eq a ha) (hub_eq a ha) hΛa
  -- Step 4: Disjointness of `W_light` and `W_heavy`, and pairwise disjointness inside `W_heavy`.
  have hdisj_lh : Disjoint W_light W_heavy := by
    rw [Finset.disjoint_left]
    intro Λ hΛ1 hΛ2
    rcases Finset.mem_image.mp hΛ1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_biUnion.mp hΛ2 with ⟨a, ha, hΛa⟩
    simp only [CW, ha, ↓reduceDIte] at hΛa
    rcases (mem_coreWalls_iff _ _ _ _).mp hΛa with ⟨c, hc, hwall_eq⟩
    have hi_not : i.val ∉ Finset.Ico a (getB a ha) := fun hmem ↦ by
      have hi_in : i.val ∈ I_heavy_set := by
        refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
        simpa [ha] using hmem
      exact (Finset.mem_filter.mp hi).2 hi_in
    have hdisj_i : i.val < a ∨ getB a ha ≤ i.val := by
      rw [Finset.mem_Ico] at hi_not; omega
    exact coreWalls_isolated hinj hconv hladder hgeo (hspec a ha).2.1 (hspec a ha).2.2
      (hua_eq a ha) (hub_eq a ha) hc hdisj_i hwall_eq.symm
  have hpw_heavy : (A_heavy : Set ℕ).PairwiseDisjoint CW := by
    intro a₁ h₁ a₂ h₂ hne
    have ha₁ : a₁ ∈ A_heavy := h₁
    have ha₂ : a₂ ∈ A_heavy := h₂
    simp only [Function.onFun, CW, ha₁, ha₂, ↓reduceDIte]
    exact coreWalls_disjoint hinj hconv hladder hgeo (hnsame_distinct a₁ ha₁ a₂ ha₂ hne)
      (hspec a₁ ha₁).2.1 (hspec a₂ ha₂).2.1 (hspec a₂ ha₂).2.2
      (hspec a₁ ha₁).1 (hspec a₂ ha₂).1 (hua_eq a₁ ha₁) (hub_eq a₁ ha₁)
      (hua_eq a₂ ha₂) (hub_eq a₂ ha₂)
  -- Step 5: Total separating wall count inequality.
  let W_all : Finset OsajdaWallId := W_light ∪ W_heavy
  have hWall_le_N : W_all.card ≤ N := by
    have hsub : (W_all : Set OsajdaWallId) ⊆
        {Λ : OsajdaWallId | (osajdaWallspace.wall Λ).SeparatesPoints g 1} := by
      intro Λ hΛ
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hΛ) with h1 | h2
      · exact hlight_sep Λ h1
      · exact hheavy_sep Λ h2
    have hfin : {Λ : OsajdaWallId | (osajdaWallspace.wall Λ).SeparatesPoints g 1}.Finite :=
      osajdaWallspace_isWallspace.finite_separatesPoints g 1
    calc W_all.card = (W_all : Set OsajdaWallId).ncard := (Set.ncard_coe_finset W_all).symm
      _ ≤ {Λ : OsajdaWallId | (osajdaWallspace.wall Λ).SeparatesPoints g 1}.ncard :=
          Set.ncard_le_ncard hsub hfin
      _ = Wallspace.wallSeparationCount osajdaWallspace g 1 := rfl
      _ ≤ N := hsep
  have hsum_bound : I_light.card +
      ∑ a ∈ A_heavy, (if ha : a ∈ A_heavy then 18 * ((getR a ha).k + 2) else 0) ≤ N := by
    have hcard_all : W_all.card = I_light.card + ∑ a ∈ A_heavy, (CW a).card := by
      rw [Finset.card_union_of_disjoint hdisj_lh, hlight_card, Finset.card_biUnion hpw_heavy]
    have hsum_le : ∑ a ∈ A_heavy, (if ha : a ∈ A_heavy then 18 * ((getR a ha).k + 2) else 0) ≤
        ∑ a ∈ A_heavy, (CW a).card := by
      refine Finset.sum_le_sum fun a ha ↦ ?_
      simp only [CW, ha, ↓reduceDIte]
      exact card_coreWalls_ge hinj hconv hladder hgeo (hspec a ha).1 (hspec a ha).2.1.2.1
        (hua_eq a ha) (hub_eq a ha)
    omega
  have hlight_le_N : I_light.card ≤ N := by omega
  have hA_card_le_N : A_heavy.card ≤ N := by
    have h1 : A_heavy.card ≤
        ∑ a ∈ A_heavy, (if ha : a ∈ A_heavy then 18 * ((getR a ha).k + 2) else 0) := by
      calc A_heavy.card = ∑ _a ∈ A_heavy, 1 := by simp
        _ ≤ ∑ a ∈ A_heavy, (if ha : a ∈ A_heavy then 18 * ((getR a ha).k + 2) else 0) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            simp only [ha, ↓reduceDIte]; omega
    omega
  -- Step 6: Bound each heavy interval length `getB a ha - a ≤ M(N)`.
  let M : ℕ := (Finset.range (N + 1)).sup (fun k ↦ Fintype.card (CoverVert (osajdaBaseGraph k)))
  have hlen_le_M : ∀ (a : ℕ) (ha : a ∈ A_heavy), getB a ha - a ≤ M := by
    intro a ha
    have hk_le_N : (getR a ha).k ≤ N := by
      have hterm : (if h : a ∈ A_heavy then 18 * ((getR a h).k + 2) else 0) ≤
          ∑ x ∈ A_heavy, (if hx : x ∈ A_heavy then 18 * ((getR x hx).k + 2) else 0) :=
        Finset.single_le_sum
          (f := fun x ↦ if hx : x ∈ A_heavy then 18 * ((getR x hx).k + 2) else 0)
          (fun _ _ ↦ Nat.zero_le _) ha
      simp only [ha, ↓reduceDIte] at hterm
      omega
    have hcov_a := (hspec a ha).2.1
    rcases hcov_a with ⟨hab, hbw, q, hq, hq0, hqw⟩
    have hq_inj : Function.Injective q := by
      intro s₁ s₂ hs
      have h1 := relator_walk_embed_eq (R := getR a ha) (x := 1) (w := w) (a := a)
        (m := getB a ha - a) (by omega) hq (by simpa using hq0) hqw s₁
      have h2 := relator_walk_embed_eq (R := getR a ha) (x := 1) (w := w) (a := a)
        (m := getB a ha - a) (by omega) hq (by simpa using hq0) hqw s₂
      rw [hs] at h1
      have hv_eq : 1 * osajdaPresentation.evalGroup (w.take (a + s₁.val)) =
          1 * osajdaPresentation.evalGroup (w.take (a + s₂.val)) := h1.symm.trans h2
      have hfin := congrArg Fin.val (hgeo.vertices_injective 1
        (a₁ := ⟨a + s₁.val, by omega⟩) (a₂ := ⟨a + s₂.val, by omega⟩) hv_eq)
      dsimp only at hfin
      exact Fin.ext (by omega)
    have hcard_le :
        getB a ha - a + 1 ≤ Fintype.card (CoverVert (osajdaBaseGraph (getR a ha).k)) := by
      simpa using Fintype.card_le_of_injective q hq_inj
    have hsup : Fintype.card (CoverVert (osajdaBaseGraph (getR a ha).k)) ≤ M :=
      Finset.le_sup (f := fun k ↦ Fintype.card (CoverVert (osajdaBaseGraph k)))
        (Finset.mem_range.mpr (by omega))
    omega
  -- Step 7: Cover `Fin w.length` by `I_light` and `I_heavy_set`.
  have hI_heavy_card : I_heavy_set.card ≤ N * M := by
    calc I_heavy_set.card
        ≤ ∑ a ∈ A_heavy, (if ha : a ∈ A_heavy then Finset.Ico a (getB a ha) else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _a ∈ A_heavy, M := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          simp only [ha, ↓reduceDIte, Nat.card_Ico]
          exact hlen_le_M a ha
      _ = A_heavy.card * M := by simp
      _ ≤ N * M := Nat.mul_le_mul_right M hA_card_le_N
  have htotal : w.length ≤ I_light.card + I_heavy_set.card := by
    let I_comp : Finset (Fin w.length) := Finset.univ.filter (fun i ↦ i.val ∈ I_heavy_set)
    have hcomp_card : I_comp.card ≤ I_heavy_set.card := by
      have hsub : I_comp.image Fin.val ⊆ I_heavy_set := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
        exact (Finset.mem_filter.mp hi).2
      calc I_comp.card = (I_comp.image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ I_heavy_set.card := Finset.card_le_card hsub
    have hpart : (Finset.univ : Finset (Fin w.length)).card = I_light.card + I_comp.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, I_light, I_comp, Finset.mem_filter, true_and,
          true_iff]
        exact em' (i.val ∈ I_heavy_set)
      · rw [Finset.disjoint_left]
        intro i h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  change w.length ≤ N + N * M
  omega

/-- **Wall-Properness at `1`** for `osajdaWallspace` conditionally on the three
diagram hypotheses. -/
theorem osajdaWallspace_isWallProperAt_of_hyp (hinj : RelatorInjectiveHyp)
    (hconv : RelatorConvexHyp) (hladder : LadderGeodesicHyp) :
    Wallspace.IsWallProperAt OsajdaGroup osajdaWallspace (1 : OsajdaGroup) := by
  rw [Wallspace.isWallProperAt_iff]
  intro N
  refine (finite_of_bounded_word_length (wallProperLengthBound N)).subset fun g hg ↦ ?_
  have hsep : Wallspace.wallSeparationCount osajdaWallspace g 1 ≤ N := by
    simpa [smul_eq_mul, mul_one] using hg
  obtain ⟨w, hw_eval, hgeo⟩ := exists_cayleyGeodesic 1 g
  rw [one_mul] at hw_eval
  refine ⟨w, hw_eval, ?_⟩
  rw [← hw_eval] at hsep
  exact geodesic_length_le_wallProperLengthBound hinj hconv hladder hgeo hsep

/-- **Haagerup Property** for `Group.OsajdaGroup` conditionally on the three diagram hypotheses. -/
theorem osajdaGroup_hasHaagerupProperty_of_hyp (hinj : RelatorInjectiveHyp)
    (hconv : RelatorConvexHyp) (hladder : LadderGeodesicHyp) :
    TauCeti.HasHaagerupProperty OsajdaGroup :=
  Wallspace.hasHaagerupProperty_of_wallProperAt osajdaWallspace_isEquivariant
    osajdaWallspace_isWallspace (osajdaWallspace_isWallProperAt_of_hyp hinj hconv hladder)

end WallProperness

end Group
