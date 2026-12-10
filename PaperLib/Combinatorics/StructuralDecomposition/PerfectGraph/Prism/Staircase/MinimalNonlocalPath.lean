/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.LineGraph.Defs
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Prism.Staircase.Defs
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.Path
import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Basic.PathExtraction
import Mathlib.Tactic.TypeStar

/-!
# A minimal nonlocal set outside a staircase

Let `F` be a connected set outside a staircase whose attachments are not local. This file shrinks
`F` to a minimal such set and shows that it is a path `f₁ - ⋯ - f_k`. Only `f₁` sees `A ∪ C` and
only `f_k` sees `R₀` away from `a₀`, or the same with `B` and `b₀` in place of `A` and `a₀`. It
starts the proof of the result on nonlocal staircase attachments.

## Main results

* `exists_minimal_nonlocal_path`: the minimal path

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

/-- A subset `D` with an attachment in `A ∪ C` and an attachment in `R₀ \ {a₀}` has nonlocal
attachments for the staircase. -/
private theorem nonlocal_of_left_obstruction
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (D : Set V) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hleft : ∃ x ∈ D, ∃ u ∈ A ∪ C, G.Adj x u)
    (hrung : ∃ x ∈ D, ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) :
    ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G D (staircaseVertices A C B R₀)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hxD, u, hu, hxu⟩ := hleft
  obtain ⟨y, hyD, r, hrR, hrne, hyr⟩ := hrung
  have hban := hK.isBanister
  have hRout : ∀ v ∈ R₀, v ∉ A ∪ B ∪ C := hban.notMem
  have huS : u ∈ A ∪ B ∪ C := by
    rcases hu with huA | huC
    · exact Or.inl (Or.inl huA)
    · exact Or.inr huC
  have huR : u ∉ R₀ := by
    intro huR
    exact hRout u huR huS
  have hrS : r ∉ A ∪ B ∪ C := hRout r hrR
  have huB : u ∉ B := by
    rcases hu with huA | huC
    · exact Set.disjoint_left.mp hK.stepConnected.disjoint.1 huA
    · exact fun huB => Set.disjoint_left.mp hK.stepConnected.disjoint.2.2 huB huC
  have hbR : b₀ ∈ R₀ := mem_of_getLast?_eq_some hban.isPathFrom.getLast?_eq
  have hub : u ≠ b₀ := by
    intro hub
    exact hRout b₀ hbR (hub ▸ huS)
  have huatt : u ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inr huS, x, hxD, hxu.symm⟩
  have hratt : r ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inl hrR, y, hyD, hyr.symm⟩
  rintro (hloc | hloc | hloc | hloc)
  · exact hrS (hloc hratt)
  · exact huR (hloc huatt)
  · rcases hloc hratt with hrA | hra
    · exact hrS (Or.inl (Or.inl hrA))
    · exact hrne hra
  · rcases hloc huatt with huB' | hub'
    · exact huB huB'
    · exact hub hub'

/-- A subset `D` with an attachment in `B ∪ C` and an attachment in `R₀ \ {b₀}` has nonlocal
attachments for the staircase. -/
private theorem nonlocal_of_right_obstruction
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (D : Set V) (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hright : ∃ x ∈ D, ∃ u ∈ B ∪ C, G.Adj x u)
    (hrung : ∃ x ∈ D, ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r) :
    ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G D (staircaseVertices A C B R₀)) := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hxD, u, hu, hxu⟩ := hright
  obtain ⟨y, hyD, r, hrR, hrne, hyr⟩ := hrung
  have hban := hK.isBanister
  have hRout : ∀ v ∈ R₀, v ∉ A ∪ B ∪ C := hban.notMem
  have huS : u ∈ A ∪ B ∪ C := by
    rcases hu with huB | huC
    · exact Or.inl (Or.inr huB)
    · exact Or.inr huC
  have huR : u ∉ R₀ := by
    intro huR
    exact hRout u huR huS
  have hrS : r ∉ A ∪ B ∪ C := hRout r hrR
  have huA : u ∉ A := by
    rcases hu with huB | huC
    · exact fun huA => Set.disjoint_left.mp hK.stepConnected.disjoint.1 huA huB
    · exact fun huA => Set.disjoint_left.mp hK.stepConnected.disjoint.2.1 huA huC
  have haR : a₀ ∈ R₀ := mem_of_head?_eq_some hban.isPathFrom.head?_eq
  have hua : u ≠ a₀ := by
    intro hua
    exact hRout a₀ haR (hua ▸ huS)
  have huatt : u ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inr huS, x, hxD, hxu.symm⟩
  have hratt : r ∈ attachments G D (staircaseVertices A C B R₀) :=
    ⟨Or.inl hrR, y, hyD, hyr.symm⟩
  rintro (hloc | hloc | hloc | hloc)
  · exact hrS (hloc hratt)
  · exact huR (hloc huatt)
  · rcases hloc huatt with huA' | hua'
    · exact huA huA'
    · exact hua hua'
  · rcases hloc hratt with hrB | hrb
    · exact hrS (Or.inl (Or.inr hrB))
    · exact hrne hrb

/-- If every connected subset of `F` meeting both `L` and `R` equals `F`, then `F` is the vertex
set of a path `f₁-⋯-fk` in which `f₁` is the unique `L`-vertex and `fk` the unique `R`-vertex. -/
private theorem exists_endpoint_clean_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (F : Set V) (L R : V → Prop)
    (hFconn : ConnectedSet G F)
    (hL : ∃ x ∈ F, L x) (hR : ∃ x ∈ F, R x)
    (hspan : ∀ D : Set V, D ⊆ F → ConnectedSet G D →
      (∃ x ∈ D, L x) → (∃ x ∈ D, R x) → D = F) :
    ∃ (p : List V) (f₁ fk : V),
      F = {v : V | v ∈ p} ∧ IsPathFrom G p f₁ fk ∧
      (∀ x ∈ F, L x → x = f₁) ∧ (∀ x ∈ F, R x → x = fk) := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨l, hlF, hl⟩ := hL
  obtain ⟨r, hrF, hr⟩ := hR
  obtain ⟨p₀, hp₀, hp₀F⟩ :=
    exists_isPathFrom_of_connected (G := G) hFconn hlF hrF
  have hex : ∃ n : ℕ, ∃ f₁ : V, f₁ ∈ F ∧ L f₁ ∧ ∃ fk : V, fk ∈ F ∧ R fk ∧
      ∃ p : List V, IsPathFrom G p f₁ fk ∧ (∀ z ∈ p, z ∈ F) ∧ p.length = n :=
    ⟨p₀.length, l, hlF, hl, r, hrF, hr, p₀, hp₀, hp₀F, rfl⟩
  obtain ⟨f₁, hf₁F, hf₁L, fk, hfkF, hfkR, p, hp, hpF, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ (u v : V) (q : List V), u ∈ F → L u → v ∈ F → R v →
      IsPathFrom G q u v → (∀ z ∈ q, z ∈ F) → p.length ≤ q.length := by
    intro u v q huF huL hvF hvR hq hqF
    rw [hplen]
    exact Nat.find_min' hex ⟨u, huF, huL, v, hvF, hvR, q, hq, hqF, rfl⟩
  have hpSetConn : ConnectedSet G {z : V | z ∈ p} :=
    connectedSet_setOf_mem_of_isPathList hp.isPathList
  have hpSetEq : {z : V | z ∈ p} = F :=
    hspan _ hpF hpSetConn
      ⟨f₁, (isPathFrom_ends_mem hp).1, hf₁L⟩
      ⟨fk, (isPathFrom_ends_mem hp).2, hfkR⟩
  have hpos : 0 < p.length := path_length_pos hp.isPathList
  have hzero : p[0]'hpos = f₁ := getElem_zero_of_head? hp.head?_eq hpos
  have hlast : p[p.length - 1]'(by omega) = fk :=
    getElem_last_of_getLast? hp.getLast?_eq hpos
  have hleftUnique : ∀ x ∈ F, L x → x = f₁ := by
    intro x hxF hxL
    have hxp : x ∈ p := hpSetEq.symm.subset hxF
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxp
    by_cases hi0 : i = 0
    · subst i
      exact hix.symm.trans hzero
    by_cases hilast : i = p.length - 1
    · have hxfk : x = fk := hix.symm.trans (by simpa only [hilast] using hlast)
      have hxR : R x := by simpa only [hxfk] using hfkR
      have hsingle : IsPathFrom G [x] x x := ⟨isPathList_singleton G x, by simp, by simp⟩
      have hle := hmin x x [x] hxF hxL hxF hxR hsingle (by simpa using hxF)
      simp only [List.length_singleton] at hle
      omega
    · have hilast' : i < p.length - 1 := by omega
      let q := (p.drop i).take (p.length - 1 - i + 1)
      have hq : IsPathFrom G q x fk := by
        have hs := isPathFrom_slice hp.isPathList hilast' (by omega)
        simpa only [q, hix, hlast] using hs
      have hqF : ∀ z ∈ q, z ∈ F := fun z hz =>
        hpF z (List.drop_subset i p (List.take_subset _ _ hz))
      have hle := hmin x fk q hxF hxL hfkF hfkR hq hqF
      have hqlen : q.length = p.length - 1 - i + 1 := length_slice p (by omega) (by omega)
      omega
  have hrightUnique : ∀ x ∈ F, R x → x = fk := by
    intro x hxF hxR
    have hxp : x ∈ p := hpSetEq.symm.subset hxF
    obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxp
    by_cases hilast : i = p.length - 1
    · exact hix.symm.trans (by simpa only [hilast] using hlast)
    · have hpre : IsPathFrom G (p.take (i + 1)) f₁ x := by
        refine ⟨isPathList_take hp.isPathList (by omega), ?_, ?_⟩
        · rw [List.head?_take, ite_eq_right (by omega)]
          exact hp.head?_eq
        · rw [List.getLast?_take, ite_eq_right (by omega)]
          simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hi, hix, Option.some_or]
      have hle := hmin f₁ x (p.take (i + 1)) hf₁F hf₁L hxF hxR hpre
        (fun z hz => hpF z (List.take_subset _ _ hz))
      rw [List.length_take] at hle
      omega
  exact ⟨p, f₁, fk, hpSetEq.symm, hp, hleftUnique, hrightUnique⟩

/-- A set `F` with nonlocal staircase attachments either meets both `A ∪ C` and `R₀ \ {a₀}` or
meets both `B ∪ C` and `R₀ \ {b₀}`. -/
private theorem exists_nonlocal_orientation
    {V : Type*} (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V) (F : Set V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hFnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G F (staircaseVertices A C B R₀))) :
    ((∃ x ∈ F, ∃ u ∈ A ∪ C, G.Adj x u) ∧ (∃ x ∈ F, ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r)) ∨
    ((∃ x ∈ F, ∃ u ∈ B ∪ C, G.Adj x u) ∧ (∃ x ∈ F, ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r)) := by
  classical
  have hab : a₀ ≠ b₀ :=
    isPathFrom_ends_ne hK.isBanister.isPathFrom (le_trans (by decide : 1 ≤ 3) hK.three_le_length)
  by_cases hleft : ∃ x ∈ F, ∃ u ∈ A ∪ C, G.Adj x u
  · by_cases hrung : ∃ x ∈ F, ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r
    · exact Or.inl ⟨hleft, hrung⟩
    · right
      obtain ⟨u, ⟨huK, x, hxF, hux⟩, huout⟩ :=
        Set.not_subset.mp (fun hsub => hFnonlocal (Or.inr (Or.inr (Or.inl hsub))))
      have huBC : u ∈ B ∪ C := by
        rcases huK with huR | ((huA | huB) | huC)
        · exact absurd (Or.inr (by_contra fun hne => hrung ⟨x, hxF, u, huR, hne, hux.symm⟩)) huout
        · exact absurd (Or.inl huA) huout
        · exact Or.inl huB
        · exact Or.inr huC
      obtain ⟨r, ⟨hrK, y, hyF, hry⟩, hrout⟩ :=
        Set.not_subset.mp (fun hsub => hFnonlocal (Or.inl hsub))
      rcases hrK with hrR | hrS
      · have hra : r = a₀ := by_contra fun hne => hrung ⟨y, hyF, r, hrR, hne, hry.symm⟩
        exact ⟨⟨x, hxF, u, huBC, hux.symm⟩, ⟨y, hyF, r, hrR, hra ▸ hab, hry.symm⟩⟩
      · exact absurd hrS hrout
  · right
    obtain ⟨u, ⟨huK, x, hxF, hux⟩, huout⟩ :=
      Set.not_subset.mp (fun hsub => hFnonlocal (Or.inr (Or.inl hsub)))
    have huBC : u ∈ B ∪ C := by
      rcases huK with huR | ((huA | huB) | huC)
      · exact absurd huR huout
      · exact absurd ⟨x, hxF, u, Or.inl huA, hux.symm⟩ hleft
      · exact Or.inl huB
      · exact Or.inr huC
    obtain ⟨r, ⟨hrK, y, hyF, hry⟩, hrout⟩ :=
      Set.not_subset.mp (fun hsub => hFnonlocal (Or.inr (Or.inr (Or.inr hsub))))
    rcases hrK with hrR | ((hrA | hrB) | hrC)
    · exact ⟨⟨x, hxF, u, huBC, hux.symm⟩, ⟨y, hyF, r, hrR, fun hrb => hrout (Or.inr hrb), hry.symm⟩⟩
    · exact absurd ⟨y, hyF, r, Or.inl hrA, hry.symm⟩ hleft
    · exact absurd (Or.inl hrB) hrout
    · exact absurd ⟨y, hyF, r, Or.inr hrC, hry.symm⟩ hleft

/-- Let `F₀` be a connected set outside a staircase whose attachments are not local. Then some `F ⊆
F₀` has nonlocal attachments while every proper connected subset has local ones, and `F` is the
vertex set of a path from `f₁` to `f_k`. Moreover, either only `f₁` has a neighbour in `A ∪ C` and
only `f_k` has a neighbour in `R₀` other than `a₀`, or the same holds with `B` and `b₀`. -/
theorem exists_minimal_nonlocal_path
    {V : Type*} [Finite V]
    (G : SimpleGraph V) (A C B : Set V) (a₀ b₀ : V) (R₀ : List V)
    (F_orig : Set V)
    (hK : IsStaircase G A C B a₀ R₀ b₀)
    (hFoutside : F_orig ⊆ (staircaseVertices A C B R₀)ᶜ)
    (hFconn : ConnectedSet G F_orig)
    (hFnonlocal : ¬ LocalForStaircase A C B a₀ R₀ b₀
      (attachments G F_orig (staircaseVertices A C B R₀))) :
    ∃ (F : Set V) (f : List V) (f₁ fk : V),
      F ⊆ F_orig ∧
      F ⊆ (staircaseVertices A C B R₀)ᶜ ∧
      ConnectedSet G F ∧
      ¬ LocalForStaircase A C B a₀ R₀ b₀
        (attachments G F (staircaseVertices A C B R₀)) ∧
      (∀ D : Set V, D ⊂ F → ConnectedSet G D →
        LocalForStaircase A C B a₀ R₀ b₀
          (attachments G D (staircaseVertices A C B R₀))) ∧
      F = {v : V | v ∈ f} ∧
      IsPathFrom G f f₁ fk ∧
      (((∃ u ∈ A ∪ C, G.Adj f₁ u) ∧
          (∀ x ∈ F, (∃ u ∈ A ∪ C, G.Adj x u) → x = f₁) ∧
          (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj fk r) ∧
          (∀ x ∈ F, (∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r) → x = fk)) ∨
        ((∃ u ∈ B ∪ C, G.Adj f₁ u) ∧
          (∀ x ∈ F, (∃ u ∈ B ∪ C, G.Adj x u) → x = f₁) ∧
          (∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj fk r) ∧
          (∀ x ∈ F, (∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r) → x = fk))) := by
  have := Fintype.ofFinite V
  classical
  let Good : Set V → Prop := fun D =>
    D ⊆ F_orig ∧ ConnectedSet G D ∧
      ¬ LocalForStaircase A C B a₀ R₀ b₀ (attachments G D (staircaseVertices A C B R₀))
  obtain ⟨F, ⟨hFsub, hFconn', hFnonlocal'⟩, hFmin⟩ :=
    Set.exists_min_image {D : Set V | Good D} Set.ncard (Set.toFinite _)
      ⟨F_orig, subset_rfl, hFconn, hFnonlocal⟩
  have hproperLocal : ∀ D : Set V, D ⊂ F → ConnectedSet G D →
      LocalForStaircase A C B a₀ R₀ b₀ (attachments G D (staircaseVertices A C B R₀)) := by
    intro D hDF hDconn
    by_contra hDnonlocal
    have heq : D = F := Set.eq_of_subset_of_ncard_le hDF.1
      (hFmin D ⟨hDF.1.trans hFsub, hDconn, hDnonlocal⟩) (Set.toFinite _)
    exact hDF.2 (heq ▸ subset_rfl)
  refine ⟨F, ?_⟩
  rcases exists_nonlocal_orientation G A C B a₀ b₀ R₀ F hK hFnonlocal' with hleft | hright
  · obtain ⟨f, f₁, fk, hFf, hf, huniqL, huniqR⟩ := exists_endpoint_clean_path G F
      (fun x => ∃ u ∈ A ∪ C, G.Adj x u) (fun x => ∃ r ∈ R₀, r ≠ a₀ ∧ G.Adj x r)
      hFconn' hleft.1 hleft.2 fun D hDF hDconn hDL hDR =>
        Set.eq_of_subset_of_ncard_le hDF (hFmin D ⟨hDF.trans hFsub, hDconn,
          nonlocal_of_left_obstruction G A C B a₀ b₀ R₀ D hK hDL hDR⟩) (Set.toFinite _)
    obtain ⟨x₁, hx₁F, hx₁L⟩ := hleft.1
    obtain ⟨x₂, hx₂F, hx₂R⟩ := hleft.2
    exact ⟨f, f₁, fk, hFsub, hFsub.trans hFoutside, hFconn', hFnonlocal', hproperLocal, hFf, hf,
      Or.inl ⟨huniqL x₁ hx₁F hx₁L ▸ hx₁L, huniqL, huniqR x₂ hx₂F hx₂R ▸ hx₂R, huniqR⟩⟩
  · obtain ⟨f, f₁, fk, hFf, hf, huniqL, huniqR⟩ := exists_endpoint_clean_path G F
      (fun x => ∃ u ∈ B ∪ C, G.Adj x u) (fun x => ∃ r ∈ R₀, r ≠ b₀ ∧ G.Adj x r)
      hFconn' hright.1 hright.2 fun D hDF hDconn hDL hDR =>
        Set.eq_of_subset_of_ncard_le hDF (hFmin D ⟨hDF.trans hFsub, hDconn,
          nonlocal_of_right_obstruction G A C B a₀ b₀ R₀ D hK hDL hDR⟩) (Set.toFinite _)
    obtain ⟨x₁, hx₁F, hx₁L⟩ := hright.1
    obtain ⟨x₂, hx₂F, hx₂R⟩ := hright.2
    exact ⟨f, f₁, fk, hFsub, hFsub.trans hFoutside, hFconn', hFnonlocal', hproperLocal, hFf, hf,
      Or.inr ⟨huniqL x₁ hx₁F hx₁L ▸ hx₁L, huniqL, huniqR x₂ hx₂F hx₂R ▸ hx₂R, huniqR⟩⟩

end PaperLib.PerfectGraph
