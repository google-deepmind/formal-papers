/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# Labels along a quiver path

In a network, the arrows of a quiver between vertices are labelled by arcs, and each label has a
tail and a head. A path in the quiver then gives a list of arcs, each ending where the next begins.
This file defines that list, proves its routine properties, and shows that a shortest quiver path
repeats no vertex.

## Main definitions

* `pathLabels`: the labels along a path

## Main results

* `vertices_nodup_of_length_minimal`: a shortest path repeats no vertex

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

open Quiver

universe u v w

variable {V : Type u} {A : Type w} [Quiver.{v} V]

/-- The labels of the arrows of a quiver path, from source to target. -/
@[expose] def pathLabels (lab : Quiver.Labelling V A) {x y : V} : Quiver.Path x y → List A
  | .nil => []
  | .cons p e => pathLabels lab p ++ [lab e]

/-- The empty path has no labels. -/
@[simp]
theorem pathLabels_nil (lab : Quiver.Labelling V A) (x : V) :
    pathLabels lab (Quiver.Path.nil : Quiver.Path x x) = [] := rfl

/-- Adding an arrow at the end of a path adds its label at the end of the list. -/
@[simp]
theorem pathLabels_cons (lab : Quiver.Labelling V A) {x y z : V}
    (p : Quiver.Path x y) (e : y ⟶ z) :
    pathLabels lab (p.cons e) = pathLabels lab p ++ [lab e] := rfl

private theorem labels_comp (lab : Quiver.Labelling V A) {x y z : V}
    (p : Quiver.Path x y) (q : Quiver.Path y z) :
    pathLabels lab (p.comp q) = pathLabels lab p ++ pathLabels lab q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [ih, List.append_assoc]

/-- A path has as many labels as arrows. -/
@[simp]
theorem length_pathLabels (lab : Quiver.Labelling V A) {x y : V}
    (p : Quiver.Path x y) : (pathLabels lab p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- A globally shortest directed path cannot repeat a vertex. -/
theorem vertices_nodup_of_length_minimal {s t : V} (p : Quiver.Path s t)
    (hmin : ∀ q : Quiver.Path s t, p.length ≤ q.length) :
    p.vertices.Nodup := by
  induction p with
  | nil => simp
  | @cons u t p e ih =>
      rw [Quiver.Path.vertices_cons, List.nodup_concat]
      constructor
      · intro ht
        obtain ⟨p₁, p₂, hp⟩ := p.exists_eq_comp_of_mem_vertices ht
        have hshort := hmin p₁
        rw [hp, Quiver.Path.length_cons, Quiver.Path.length_comp] at hshort
        omega
      · apply ih
        intro q
        have h := hmin (q.cons e)
        simpa only [Quiver.Path.length_cons, Nat.add_le_add_iff_right] using h

/-- If each label has the tail of its arrow as tail, then the first label of a nonempty path from
`s` has tail `s`. -/
theorem pathLabels_head {tail : A → V} (lab : Quiver.Labelling V A)
    (hlab : ∀ {x y : V} (e : x ⟶ y), tail (lab e) = x)
    {s t : V} (p : Quiver.Path s t) (hp : pathLabels lab p ≠ []) :
    ∃ a, (pathLabels lab p).head? = some a ∧ tail a = s := by
  have hlen : p.length ≠ 0 := by
    intro hzero
    have : (pathLabels lab p).length = 0 := by simp [hzero]
    exact hp (List.length_eq_zero_iff.mp this)
  obtain ⟨u, e, q, hpq, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hlen
  subst p
  refine ⟨lab e, ?_, hlab e⟩
  simp [labels_comp, Quiver.Hom.toPath, pathLabels]

/-- If each label has the head of its arrow as head, then the last label of a nonempty path to `t`
has head `t`. -/
theorem pathLabels_last {head : A → V} (lab : Quiver.Labelling V A)
    (hlab : ∀ {x y : V} (e : x ⟶ y), head (lab e) = y)
    {s t : V} (p : Quiver.Path s t) (hp : pathLabels lab p ≠ []) :
    ∃ a, (pathLabels lab p).getLast? = some a ∧ head a = t := by
  have hlen : p.length ≠ 0 := by
    intro hzero
    have : (pathLabels lab p).length = 0 := by simp [hzero]
    exact hp (List.length_eq_zero_iff.mp this)
  obtain ⟨u, q, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp hlen
  refine ⟨lab e, ?_, hlab e⟩
  simp

/-- Along a path, the head of each label is the tail of the next. -/
theorem pathLabels_isChain {tail head : A → V} (lab : Quiver.Labelling V A)
    (htail : ∀ {x y : V} (e : x ⟶ y), tail (lab e) = x)
    (hhead : ∀ {x y : V} (e : x ⟶ y), head (lab e) = y)
    {s t : V} (p : Quiver.Path s t) :
    (pathLabels lab p).IsChain (fun a b => head a = tail b) := by
  induction p with
  | nil => exact .nil
  | @cons u t p e ih =>
      by_cases hp : pathLabels lab p = []
      · simp [hp]
      · apply ih.append (List.isChain_singleton (lab e))
        intro a ha b hb
        obtain ⟨a', ha', hha'⟩ := pathLabels_last lab hhead p hp
        simp only [ha', Option.mem_some_iff] at ha
        simp only [List.head?_singleton, Option.mem_some_iff] at hb
        subst a
        subst b
        exact hha'.trans (htail e).symm

/-- If `R` holds between consecutive entries of `l`, then it holds for every pair in `l.zip l.tail`.
-/
theorem forall_zip_tail_of_isChain {R : A → A → Prop} {l : List A}
    (hl : l.IsChain R) : ∀ ab ∈ l.zip l.tail, R ab.1 ab.2 := by
  induction l using List.twoStepInduction with
  | nil => simp
  | singleton a => simp
  | cons_cons a b l ih ih₂ =>
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
      intro ab hab
      rcases hab with rfl | hab
      · exact (List.isChain_cons_cons.mp hl).1
      · exact ih₂ b (List.isChain_cons_cons.mp hl).2 ab hab

/-- The source of a path followed by the heads of its labels is the list of its vertices. -/
theorem cons_map_head_pathLabels_eq_vertices {head : A → V}
    (lab : Quiver.Labelling V A)
    (hhead : ∀ {x y : V} (e : x ⟶ y), head (lab e) = y)
    {s t : V} (p : Quiver.Path s t) :
    s :: (pathLabels lab p).map head = p.vertices := by
  induction p with
  | nil => rfl
  | @cons u t p e ih =>
      simpa only [pathLabels_cons, List.map_append, List.map_singleton, hhead e,
        Quiver.Path.vertices_cons, List.concat_eq_append, List.cons_append] using
        congrArg (fun l : List V => l ++ [t]) ih

/-- If every arrow label satisfies `P`, then every label of a path satisfies `P`. -/
theorem pathLabels_forall {P : A → Prop} (lab : Quiver.Labelling V A)
    (hlab : ∀ {x y : V} (e : x ⟶ y), P (lab e))
    {s t : V} (p : Quiver.Path s t) : ∀ a ∈ pathLabels lab p, P a := by
  induction p with
  | nil => simp
  | cons p e ih =>
      intro a ha
      simp only [pathLabels_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ih a ha
      · exact hlab e

end PaperLib.PerfectGraph
