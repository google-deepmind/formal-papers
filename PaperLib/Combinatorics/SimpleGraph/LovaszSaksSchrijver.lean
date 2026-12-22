module

public import PaperLib.Combinatorics.SimpleGraph.OrthogonalRepresentation

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import PaperLib.Analysis.InnerProductSpace.BilinearOrthogonalSwap

/-!
# Lovász–Saks–Schrijver Orthogonal Representation Theorem

This module proves the **Lovász–Saks–Schrijver theorem** unconditionally under standard Lean
axioms: for `1 ≤ d ≤ Fintype.card V`, a finite simple graph `G` on `V` admits a general-position
orthogonal representation in `ℝ^d` if and only if `G` is `(Fintype.card V - d)`-vertex-connected.

The proof follows the corrected measure-theoretic argument of Lovász, Saks, and Schrijver (2000):
for any vertex ordering `l`, sampling each vertex sequentially in the orthogonal complement of its
earlier non-neighbors (`AEOrthoRep`) yields an orthogonal representation; by induction on
`k = Fintype.card V - d`, adjacent swaps along edges (Fubini's theorem) and along non-edges
(`PaperLib.InnerProductSpace.ae_swap_subspaces`) establish that all vertex orderings share the
same measurable null sets, so every `d`-subset of vertices is linearly independent almost
everywhere.

## Main results

- `PaperLib.SimpleGraph.lovasz_saks_schrijver_orthogonal_rep`: every
  `(Fintype.card V - d)`-vertex-connected finite simple graph (`1 ≤ d ≤ Fintype.card V`) admits
  a general-position orthogonal representation in `ℝ^d`.
- `PaperLib.SimpleGraph.hasGeneralPositionOrthogonalRep_iff_isVertexConnected`: full equivalence
  combining `HasGeneralPositionOrthogonalRep.isVertexConnected` and
  `lovasz_saks_schrijver_orthogonal_rep`.

## References

* L. Lovász, M. Saks, and A. Schrijver, *Orthogonal representations and connectivity of graphs*,
  Linear Algebra Appl. 114/115 (1989), 439–454, Theorem 1.1. doi:10.1016/0024-3795(89)90475-8
* L. Lovász, M. Saks, and A. Schrijver, *A correction: "Orthogonal representations and connectivity
  of graphs"*, Linear Algebra Appl. 313 (2000), 101–105, Theorem 1.
  doi:10.1016/S0024-3795(00)00107-5
* Huanyi Zhou, *Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds*,
  arXiv:2610.34273 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.SimpleGraph

open Matrix MeasureTheory PaperLib.InnerProductSpace
open scoped ENNReal RealInnerProductSpace

section ProofHelpers

private theorem starProjection_congr {d : ℕ} {U V : Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    (h : U = V) (x : EuclideanSpace ℝ (Fin d)) : U.starProjection x = V.starProjection x := by
  subst h; rfl

private theorem orthogonal_sup_eq_inf {d : ℕ}
    (U V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (U ⊔ V)ᗮ = Uᗮ ⊓ Vᗮ := by
  ext z
  simp only [Submodule.mem_inf, Submodule.mem_orthogonal]
  constructor
  · intro hz
    exact ⟨fun u hu ↦ hz u (Submodule.mem_sup_left hu),
      fun v hv ↦ hz v (Submodule.mem_sup_right hv)⟩
  · rintro ⟨hU, hV⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rw [inner_add_left, hU u hu, hV v hv, add_zero]

private theorem finrank_span_list_le {V : Type*} {d : ℕ}
    (done : List V) (u : V → EuclideanSpace ℝ (Fin d)) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun w : {w : V // w ∈ done} ↦ u w.val)) ≤
      done.length := by
  classical
  set F : Finset (EuclideanSpace ℝ (Fin d)) := (done.map u).toFinset
  have hrange : (Set.range fun w : {w : V // w ∈ done} ↦ u w.val) = (F : Set _) := by
    ext y
    simp only [Set.mem_range, Subtype.exists, Finset.mem_coe, F, List.mem_toFinset, List.mem_map]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩,
      by rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩⟩
  rw [hrange]
  have h1 := finrank_span_le_card (R := ℝ) (F : Set (EuclideanSpace ℝ (Fin d)))
  have hto : (F : Set (EuclideanSpace ℝ (Fin d))).toFinset = F := by ext x; simp
  rw [hto] at h1
  exact h1.trans ((List.toFinset_card_le _).trans_eq (List.length_map ..))

/-- Recursive predicate expressing that a property `P` holds almost everywhere when vectors for
vertices in `todo` are drawn sequentially in `(span {u w | w ∈ done, ¬ G.Adj w v})ᗮ`. -/
private noncomputable def AEOrthoRep {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    List V → List V → (V → EuclideanSpace ℝ (Fin d)) →
    ((V → EuclideanSpace ℝ (Fin d)) → Prop) → Prop
  | _, [], u, P => P u
  | done, v :: rest, u, P =>
      ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        let proj := gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w v)).map u) x
        AEOrthoRep G d (v :: done) rest (Function.update u v proj) P

private theorem AEOrthoRep.mono {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {done todo : List V} {u : V → EuclideanSpace ℝ (Fin d)}
    {P Q : (V → EuclideanSpace ℝ (Fin d)) → Prop}
    (h : AEOrthoRep G d done todo u P) (himp : ∀ w, P w → Q w) :
    AEOrthoRep G d done todo u Q := by
  induction todo generalizing done u with
  | nil => exact himp u h
  | cons v rest ih => exact Filter.Eventually.mono h fun _ hx ↦ ih hx

private theorem AEOrthoRep.and {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {done todo : List V} {u : V → EuclideanSpace ℝ (Fin d)}
    {P Q : (V → EuclideanSpace ℝ (Fin d)) → Prop}
    (hP : AEOrthoRep G d done todo u P) (hQ : AEOrthoRep G d done todo u Q) :
    AEOrthoRep G d done todo u (fun w ↦ P w ∧ Q w) := by
  induction todo generalizing done u with
  | nil => exact ⟨hP, hQ⟩
  | cons v rest ih =>
    exact Filter.Eventually.mono (Filter.Eventually.and hP hQ) fun _ ⟨hp, hq⟩ ↦ ih hp hq

private theorem AEOrthoRep.of_forall {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {done todo : List V} {u : V → EuclideanSpace ℝ (Fin d)}
    {P : (V → EuclideanSpace ℝ (Fin d)) → Prop} (h : ∀ w, P w) :
    AEOrthoRep G d done todo u P := by
  induction todo generalizing done u with
  | nil => exact h u
  | cons v rest ih => exact Filter.Eventually.of_forall fun _ ↦ ih

private theorem AEOrthoRep.exists {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {done todo : List V} {u : V → EuclideanSpace ℝ (Fin d)}
    {P : (V → EuclideanSpace ℝ (Fin d)) → Prop} (h : AEOrthoRep G d done todo u P) :
    ∃ w, P w := by
  induction todo generalizing done u with
  | nil => exact ⟨u, h⟩
  | cons v rest ih =>
    have hne : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≠ 0 := by
      intro h0
      have hpos : (0 : ℝ≥0∞) < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Metric.measure_closedBall_pos _ _ zero_lt_one
      rw [h0] at hpos
      simp at hpos
    have : (ae (volume : Measure (EuclideanSpace ℝ (Fin d)))).NeBot := ae_neBot.mpr hne
    obtain ⟨x, hx⟩ := Filter.Eventually.exists h
    exact ih hx

private theorem AEOrthoRep.congr_done {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {done₁ done₂ todo : List V}
    (hd : ∀ w, w ∈ done₁ ↔ w ∈ done₂) (u : V → EuclideanSpace ℝ (Fin d))
    (P : (V → EuclideanSpace ℝ (Fin d)) → Prop) :
    AEOrthoRep G d done₁ todo u P ↔ AEOrthoRep G d done₂ todo u P := by
  induction todo generalizing done₁ done₂ u with
  | nil => rfl
  | cons v rest ih =>
    have hproj : ∀ x : EuclideanSpace ℝ (Fin d),
        gramSchmidtProj ((done₁.filter fun w ↦ !decide (G.Adj w v)).map u) x =
        gramSchmidtProj ((done₂.filter fun w ↦ !decide (G.Adj w v)).map u) x := fun x ↦ by
      rw [gramSchmidtProj_eq_starProjection, gramSchmidtProj_eq_starProjection]
      have hset : {y | y ∈ (done₁.filter fun w ↦ !decide (G.Adj w v)).map u} =
          {y | y ∈ (done₂.filter fun w ↦ !decide (G.Adj w v)).map u} := by
        ext y
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact exists_congr fun w ↦ by rw [hd w]
      rw [hset]
    simp only [AEOrthoRep, hproj]
    refine Filter.eventually_congr (.of_forall fun x ↦ ih (fun w ↦ by simp [hd w]) _)

private theorem AEOrthoRep.append {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (done l₁ l₂ : List V) (u : V → EuclideanSpace ℝ (Fin d))
    (P : (V → EuclideanSpace ℝ (Fin d)) → Prop) :
    AEOrthoRep G d done (l₁ ++ l₂) u P ↔
      AEOrthoRep G d done l₁ u (fun w ↦ AEOrthoRep G d (l₁.reverse ++ done) l₂ w P) := by
  induction l₁ generalizing done u with
  | nil => simp [AEOrthoRep]
  | cons v rest ih =>
    simp only [List.cons_append, AEOrthoRep]
    refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
    rw [ih (v :: done)]
    have heq : rest.reverse ++ v :: done = (v :: rest).reverse ++ done := by
      simp [List.reverse_cons, List.append_assoc]
    rw [heq]

private theorem AEOrthoRep.measurableSet {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (done todo : List V)
    {P : Set (V → EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) :
    MeasurableSet {u : V → EuclideanSpace ℝ (Fin d) | AEOrthoRep G d done todo u (· ∈ P)} := by
  induction todo generalizing done with
  | nil => exact hP
  | cons v rest ih =>
    have hrest := ih (v :: done)
    have hupd : Measurable fun p : (V → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Function.update p.1 v
          (gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w v)).map p.1) p.2) := by
      rw [measurable_pi_iff]
      intro w
      by_cases hwv : w = v
      · subst hwv
        simpa using measurable_gramSchmidtProj_map (done.filter fun z ↦ !decide (G.Adj z w))
          (fun z ↦ (measurable_pi_apply z).comp measurable_fst) measurable_snd
      · simp_rw [Function.update_of_ne hwv]
        exact (measurable_pi_apply w).comp measurable_fst
    exact measurableSet_ae_right (hupd hrest)

private theorem AEOrthoRep.orthogonal_invariant {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {done todo : List V}
    (hdisj : ∀ w ∈ done, w ∉ todo) (hnodup : todo.Nodup)
    {u : V → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ a ∈ done, ∀ b ∈ done, a ≠ b → ¬ G.Adj a b → ⟪u a, u b⟫ = 0) :
    AEOrthoRep G d done todo u fun w ↦
      ∀ a ∈ todo ++ done, ∀ b ∈ todo ++ done, a ≠ b → ¬ G.Adj a b → ⟪w a, w b⟫ = 0 := by
  induction todo generalizing done u with
  | nil => exact hu
  | cons v rest ih =>
    rw [List.nodup_cons] at hnodup
    refine Filter.Eventually.of_forall fun x ↦ ?_
    set vec := gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w v)).map u) x
    have hvec_orth : ∀ w ∈ done, ¬ G.Adj w v → ⟪u w, vec⟫ = 0 := fun w hw hna ↦ by
      have hvec : vec =
          (Submodule.span ℝ
            {y | y ∈ (done.filter fun z ↦ !decide (G.Adj z v)).map u})ᗮ.starProjection x :=
        gramSchmidtProj_eq_starProjection _ x
      rw [hvec]
      have hmem_span : u w ∈ Submodule.span ℝ
          {y | y ∈ (done.filter fun z ↦ !decide (G.Adj z v)).map u} :=
        Submodule.subset_span (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simp [hna]⟩, rfl⟩)
      exact (Submodule.mem_orthogonal _ _).mp (Submodule.starProjection_apply_mem _ x)
        (u w) hmem_span
    have hdisj' : ∀ w ∈ v :: done, w ∉ rest := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hnodup.1
      · exact fun hr ↦ hdisj w hw' (List.mem_cons_of_mem v hr)
    have hu' : ∀ a ∈ v :: done, ∀ b ∈ v :: done, a ≠ b → ¬ G.Adj a b →
        ⟪Function.update u v vec a, Function.update u v vec b⟫ = 0 := by
      intro a ha b hb hab hna
      rcases List.mem_cons.mp ha with ha_eq | ha' <;> rcases List.mem_cons.mp hb with hb_eq | hb'
      · exact absurd (ha_eq.trans hb_eq.symm) hab
      · subst ha_eq
        have hbv : b ≠ a := hab.symm
        rw [Function.update_self, Function.update_of_ne hbv, real_inner_comm]
        exact hvec_orth b hb' (mt G.adj_symm hna)
      · subst hb_eq
        have hav : a ≠ b := hab
        rw [Function.update_self, Function.update_of_ne hav]
        exact hvec_orth a ha' hna
      · have hav : a ≠ v := fun h ↦ hdisj a ha' (h ▸ List.mem_cons_self ..)
        have hbv : b ≠ v := fun h ↦ hdisj b hb' (h ▸ List.mem_cons_self ..)
        rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hu a ha' b hb' hab hna
    refine (ih hdisj' hnodup.2 hu').mono fun w hw a ha b hb hab hna ↦ ?_
    have hmem : ∀ z, z ∈ v :: rest ++ done ↔ z ∈ rest ++ v :: done := fun z ↦ by
      simp [or_left_comm]
    exact hw a ((hmem a).mp ha) b ((hmem b).mp hb) hab hna

private theorem AEOrthoRep.swap_adj {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {done post : List V} {a b : V} (hab : G.Adj a b)
    (u : V → EuclideanSpace ℝ (Fin d)) {P : Set (V → EuclideanSpace ℝ (Fin d))}
    (hP : MeasurableSet P) :
    AEOrthoRep G d done (a :: b :: post) u (· ∈ P) ↔
      AEOrthoRep G d done (b :: a :: post) u (· ∈ P) := by
  have hne : a ≠ b := hab.ne
  have hba : G.Adj b a := hab.symm
  have hWa_eq : ∀ y : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d),
      gramSchmidtProj (((b :: done).filter fun w ↦ !decide (G.Adj w a)).map
        (Function.update u b y)) x =
      gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w a)).map u) x := fun y x ↦ by
    rw [gramSchmidtProj_eq_starProjection, gramSchmidtProj_eq_starProjection]
    have hset : {z | z ∈ ((b :: done).filter fun w ↦ !decide (G.Adj w a)).map
          (Function.update u b y)} =
        {z | z ∈ (done.filter fun w ↦ !decide (G.Adj w a)).map u} := by
      ext z
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.mem_cons,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨w, ⟨rfl | hw, hna⟩, rfl⟩
        · exact absurd hba hna
        · by_cases hwb : w = b
          · subst hwb; exact absurd hba hna
          · exact ⟨w, ⟨hw, hna⟩, (Function.update_of_ne hwb y u).symm⟩
      · rintro ⟨w, ⟨hw, hna⟩, rfl⟩
        have hwb : w ≠ b := fun h ↦ hna (h ▸ hba)
        exact ⟨w, ⟨.inr hw, hna⟩, Function.update_of_ne hwb y u⟩
    rw [hset]
  have hWb_eq : ∀ y : EuclideanSpace ℝ (Fin d), ∀ x : EuclideanSpace ℝ (Fin d),
      gramSchmidtProj (((a :: done).filter fun w ↦ !decide (G.Adj w b)).map
        (Function.update u a y)) x =
      gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w b)).map u) x := fun y x ↦ by
    rw [gramSchmidtProj_eq_starProjection, gramSchmidtProj_eq_starProjection]
    have hset : {z | z ∈ ((a :: done).filter fun w ↦ !decide (G.Adj w b)).map
          (Function.update u a y)} =
        {z | z ∈ (done.filter fun w ↦ !decide (G.Adj w b)).map u} := by
      ext z
      simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.mem_cons,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨w, ⟨rfl | hw, hna⟩, rfl⟩
        · exact absurd hab hna
        · by_cases hwa : w = a
          · subst hwa; exact absurd hab hna
          · exact ⟨w, ⟨hw, hna⟩, (Function.update_of_ne hwa y u).symm⟩
      · rintro ⟨w, ⟨hw, hna⟩, rfl⟩
        have hwa : w ≠ a := fun h ↦ hna (h ▸ hab)
        exact ⟨w, ⟨.inr hw, hna⟩, Function.update_of_ne hwa y u⟩
    rw [hset]
  have hQ_meas : MeasurableSet
      {w : V → EuclideanSpace ℝ (Fin d) | AEOrthoRep G d (b :: a :: done) post w (· ∈ P)} :=
    AEOrthoRep.measurableSet (b :: a :: done) post hP
  let pa (x : EuclideanSpace ℝ (Fin d)) :=
    gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w a)).map u) x
  let pb (x : EuclideanSpace ℝ (Fin d)) :=
    gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w b)).map u) x
  have hpa_m : Measurable pa :=
    measurable_gramSchmidtProj_map (u := fun _ ↦ u) _ (fun _ ↦ measurable_const) measurable_id
  have hpb_m : Measurable pb :=
    measurable_gramSchmidtProj_map (u := fun _ ↦ u) _ (fun _ ↦ measurable_const) measurable_id
  have hpair_meas : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        AEOrthoRep G d (b :: a :: done) post
          (Function.update (Function.update u a (pa p.1)) b (pb p.2)) (· ∈ P)} := by
    have hmap : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Function.update (Function.update u a (pa p.1)) b (pb p.2) := by
      rw [measurable_pi_iff]
      intro w
      by_cases hwb : w = b
      · subst hwb
        simp_rw [Function.update_self]
        exact hpb_m.comp measurable_snd
      · by_cases hwa : w = a
        · subst hwa; simp_rw [Function.update_of_ne hwb, Function.update_self]
          exact hpa_m.comp measurable_fst
        · simp_rw [Function.update_of_ne hwb, Function.update_of_ne hwa]
          exact measurable_const
    exact hmap hQ_meas
  simp only [AEOrthoRep, hWa_eq, hWb_eq]
  have hcomm := Measure.ae_ae_comm (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (p := fun x y ↦ AEOrthoRep G d (b :: a :: done) post
      (Function.update (Function.update u a (pa x)) b (pb y)) (· ∈ P)) hpair_meas
  refine hcomm.trans ?_
  refine Filter.eventually_congr (.of_forall fun y ↦
    Filter.eventually_congr (.of_forall fun x ↦ ?_))
  rw [Function.update_comm hne (pa x) (pb y) u]
  exact AEOrthoRep.congr_done (fun w ↦ by simp [or_left_comm]) _ _

private theorem AEOrthoRep.base_linearIndependent {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {done todo : List V} (hdisj : ∀ w ∈ done, w ∉ todo) (hnodup : todo.Nodup)
    (hlen : done.length + todo.length ≤ d)
    {u : V → EuclideanSpace ℝ (Fin d)}
    (hli_done : LinearIndependent ℝ (fun w : {w : V // w ∈ done} ↦ u w.val)) :
    AEOrthoRep G d done todo u fun w ↦
      LinearIndependent ℝ (fun z : {z : V // z ∈ todo ++ done} ↦ w z.val) := by
  classical
  induction todo generalizing done u with
  | nil => simpa [AEOrthoRep] using hli_done
  | cons v rest ih =>
    rw [List.nodup_cons] at hnodup
    set W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      (Submodule.span ℝ {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w v)).map u})ᗮ
    set S_done : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun w : {w : V // w ∈ done} ↦ u w.val)
    have hnot_le : ¬ W ≤ S_done := by
      intro hle
      have hsub : Submodule.span ℝ
          {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w v)).map u} ≤ S_done := by
        rw [Submodule.span_le]
        intro y hy
        rw [Set.mem_ofPred_eq, List.mem_map] at hy
        rcases hy with ⟨w, hw, rfl⟩
        exact Submodule.subset_span ⟨⟨w, (List.mem_filter.mp hw).1⟩, rfl⟩
      have horth_le : S_doneᗮ ≤ W := Submodule.orthogonal_le hsub
      have hbot : S_doneᗮ = ⊥ :=
        le_antisymm (by
          intro z hz
          have hz1 : z ∈ S_done := hle (horth_le hz)
          have h0 : ⟪z, z⟫ = 0 := hz z hz1
          exact inner_self_eq_zero.mp h0) bot_le
      have htop : S_done = ⊤ := by
        have h := congrArg Submodule.orthogonal hbot
        simpa [Submodule.orthogonal_orthogonal] using h
      have hfr_done : Module.finrank ℝ S_done ≤ done.length := finrank_span_list_le done u
      rw [htop, finrank_top, finrank_euclideanSpace_fin] at hfr_done
      simp only [List.length_cons] at hlen
      omega
    let P_bad : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      S_done.comap W.starProjection.toLinearMap
    have hP_ne_top : P_bad ≠ ⊤ := by
      intro htop
      apply hnot_le
      intro z hz
      have hmem : z ∈ P_bad := htop ▸ Submodule.mem_top
      have hproj : W.starProjection z = z :=
        Submodule.eq_starProjection_of_mem_orthogonal hz (by simp)
      simpa [P_bad, hproj] using hmem
    refine (ae_not_mem_proper_submodule P_bad hP_ne_top).mono fun x hx ↦ ?_
    have hproj_eq : gramSchmidtProj ((done.filter fun w ↦ !decide (G.Adj w v)).map u) x =
        W.starProjection x := gramSchmidtProj_eq_starProjection _ x
    dsimp only [AEOrthoRep]
    rw [hproj_eq]
    have hdisj' : ∀ w ∈ v :: done, w ∉ rest := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hnodup.1
      · exact fun hr ↦ hdisj w hw' (List.mem_cons_of_mem v hr)
    have hli' : LinearIndependent ℝ
        (fun w : {w : V // w ∈ v :: done} ↦ Function.update u v (W.starProjection x) w.val) := by
      rw [linearIndependent_iff']
      intro s g hg z hz
      have hcoeff_v : ∀ z₀ ∈ s, z₀.val = v → g z₀ = 0 := by
        intro z₀ hz₀ hz₀v
        by_contra hg0
        have hsum_in : ∑ y ∈ s.erase z₀,
            g y • Function.update u v (W.starProjection x) y.val ∈ S_done := by
          refine Submodule.sum_mem _ fun y hy ↦ Submodule.smul_mem _ _ ?_
          have hyv : y.val ≠ v := fun h ↦
            (Finset.ne_of_mem_erase hy) (Subtype.ext (h.trans hz₀v.symm))
          have hy_done : y.val ∈ done := (List.mem_cons.mp y.property).resolve_left hyv
          rw [Function.update_of_ne hyv]
          exact Submodule.subset_span ⟨⟨y.val, hy_done⟩, rfl⟩
        have hsplit := Finset.add_sum_erase s
          (fun y ↦ g y • Function.update u v (W.starProjection x) y.val) hz₀
        rw [hg] at hsplit
        have hgz : g z₀ • W.starProjection x ∈ S_done := by
          have heq : g z₀ • W.starProjection x =
              -(∑ y ∈ s.erase z₀, g y • Function.update u v (W.starProjection x) y.val) := by
            have h1 : Function.update u v (W.starProjection x) z₀.val = W.starProjection x := by
              rw [hz₀v, Function.update_self]
            rw [h1] at hsplit
            exact eq_neg_of_add_eq_zero_left hsplit
          rw [heq]; exact Submodule.neg_mem _ hsum_in
        have hw_in : W.starProjection x ∈ S_done := by
          simpa [inv_smul_smul₀ hg0] using Submodule.smul_mem S_done (g z₀)⁻¹ hgz
        exact hx hw_in
      by_cases hzv : z.val = v
      · exact hcoeff_v z hz hzv
      · have hz_done : z.val ∈ done := (List.mem_cons.mp z.property).resolve_left hzv
        let pNe : {w : V // w ∈ v :: done} → Prop := fun y ↦ y.val ≠ v
        let sFilt : Finset {w : V // w ∈ v :: done} := s.filter pNe
        let s' : Finset {w : V // w ∈ done} :=
          sFilt.attach.image fun y ↦
            ⟨y.val.val, (List.mem_cons.mp y.val.property).resolve_left
              ((Finset.mem_filter (s := s) (p := pNe)).mp y.property).2⟩
        let g' : {w : V // w ∈ done} → ℝ := fun w ↦ g ⟨w.val, List.mem_cons_of_mem v w.property⟩
        have hg'_sum : ∑ y ∈ s', g' y • u y.val = 0 := by
          rw [← hg, ← Finset.sum_filter_add_sum_filter_not s pNe]
          have hv0 : ∑ y ∈ s.filter (fun y ↦ ¬ pNe y),
              g y • Function.update u v (W.starProjection x) y.val = 0 :=
            Finset.sum_eq_zero fun y hy ↦ by
              have hyv : y.val = v := not_not.mp (Finset.mem_filter.mp hy).2
              rw [hcoeff_v y (Finset.mem_filter.mp hy).1 hyv, zero_smul]
          rw [hv0, add_zero]
          dsimp only [s']
          rw [Finset.sum_image (by
            rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ heq
            exact Subtype.ext (Subtype.ext (Subtype.mk.inj heq)))]
          change ∑ y ∈ sFilt.attach, _ = ∑ y ∈ sFilt, _
          rw [← Finset.sum_attach sFilt]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hyv : y.val.val ≠ v := ((Finset.mem_filter (s := s) (p := pNe)).mp y.property).2
          rw [Function.update_of_ne hyv]
        have hz_mem : (⟨z.val, hz_done⟩ : {w : V // w ∈ done}) ∈ s' :=
          Finset.mem_image.mpr
            ⟨⟨z, (Finset.mem_filter (s := s) (p := pNe)).mpr ⟨hz, hzv⟩⟩,
              Finset.mem_attach sFilt _, rfl⟩
        exact (linearIndependent_iff'.mp hli_done) s' g' hg'_sum ⟨z.val, hz_done⟩ hz_mem
    refine (ih hdisj' hnodup.2 (by simp only [List.length_cons] at hlen ⊢; omega) hli').mono
      fun w hw ↦ ?_
    let eqv : {z : V // z ∈ v :: rest ++ done} ≃ {z : V // z ∈ rest ++ v :: done} :=
      Equiv.subtypeEquivRight fun z ↦ by simp [or_left_comm]
    exact hw.comp eqv eqv.injective

private theorem AEOrthoRep.swap_nonadj_of_finrank {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {done post : List V} {a b : V} (hab_ne : a ≠ b) (hna : ¬ G.Adj a b)
    (ha_not : a ∉ done) (hb_not : b ∉ done)
    (u : V → EuclideanSpace ℝ (Fin d))
    (hdone_len : done.length + 2 ≤ d)
    {P : Set (V → EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) :
    AEOrthoRep G d done (a :: b :: post) u (· ∈ P) ↔
      AEOrthoRep G d done (b :: a :: post) u (· ∈ P) := by
  let U_a : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (Submodule.span ℝ {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w a)).map u})ᗮ
  let U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
    (Submodule.span ℝ {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w b)).map u})ᗮ
  have hinter : 2 ≤ Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ (EuclideanSpace ℝ (Fin d))) := by
    let S_all : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (Set.range fun w : {w : V // w ∈ done} ↦ u w.val)
    have hle_a : Submodule.span ℝ
        {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w a)).map u} ≤ S_all := by
      rw [Submodule.span_le]
      intro y hy
      rw [Set.mem_ofPred_eq, List.mem_map] at hy
      rcases hy with ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨⟨w, (List.mem_filter.mp hw).1⟩, rfl⟩
    have hle_b : Submodule.span ℝ
        {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w b)).map u} ≤ S_all := by
      rw [Submodule.span_le]
      intro y hy
      rw [Set.mem_ofPred_eq, List.mem_map] at hy
      rcases hy with ⟨w, hw, rfl⟩
      exact Submodule.subset_span ⟨⟨w, (List.mem_filter.mp hw).1⟩, rfl⟩
    have hsub_inf : S_allᗮ ≤ U_a ⊓ U_b :=
      le_inf (Submodule.orthogonal_le hle_a) (Submodule.orthogonal_le hle_b)
    have hfr_S : Module.finrank ℝ S_all ≤ done.length := finrank_span_list_le done u
    have hsum := Submodule.finrank_add_finrank_orthogonal S_all
    rw [finrank_euclideanSpace_fin] at hsum
    have hfr_inf : Module.finrank ℝ S_allᗮ ≤ Module.finrank ℝ (U_a ⊓ U_b : Submodule ℝ _) :=
      Submodule.finrank_mono hsub_inf
    omega
  let Q : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | AEOrthoRep G d (b :: a :: done) post
      (Function.update (Function.update u a p.1) b p.2) (· ∈ P)}
  have hQ_meas : MeasurableSet Q := by
    have hpost := AEOrthoRep.measurableSet (G := G) (b :: a :: done) post hP
    have hupd : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Function.update (Function.update u a p.1) b p.2 := by
      rw [measurable_pi_iff]; intro w
      by_cases hwb : w = b
      · subst hwb; simpa using measurable_snd
      · by_cases hwa : w = a
        · subst hwa
          simp_rw [Function.update_of_ne hwb, Function.update_self]
          exact measurable_fst
        · simp_rw [Function.update_of_ne hwb, Function.update_of_ne hwa]
          exact measurable_const
    exact hupd hpost
  have hWb_a : ∀ z : EuclideanSpace ℝ (Fin d), ∀ x_b : EuclideanSpace ℝ (Fin d),
      gramSchmidtProj (((a :: done).filter fun w ↦ !decide (G.Adj w b)).map
        (Function.update u a z)) x_b =
      (U_b ⊓ (ℝ ∙ z)ᗮ).starProjection x_b := fun z x_b ↦ by
    rw [gramSchmidtProj_eq_starProjection]
    have hspan : Submodule.span ℝ {y | y ∈ ((a :: done).filter fun w ↦ !decide (G.Adj w b)).map
        (Function.update u a z)} =
        Submodule.span ℝ {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w b)).map u} ⊔ (ℝ ∙ z) := by
      have hset : {y | y ∈ ((a :: done).filter fun w ↦ !decide (G.Adj w b)).map
          (Function.update u a z)} =
          {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w b)).map u} ∪ {z} := by
        ext y
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.mem_cons,
          Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, ⟨rfl | hw, hna'⟩, rfl⟩
          · exact .inr (by simp)
          · have hwa : w ≠ a := fun h ↦ ha_not (h ▸ hw)
            exact .inl ⟨w, ⟨hw, hna'⟩, (Function.update_of_ne hwa z u).symm⟩
        · rintro (⟨w, ⟨hw, hna'⟩, rfl⟩ | rfl)
          · have hwa : w ≠ a := fun h ↦ ha_not (h ▸ hw)
            exact ⟨w, ⟨.inr hw, hna'⟩, Function.update_of_ne hwa z u⟩
          · exact ⟨a, ⟨.inl rfl, hna⟩, by simp⟩
      rw [hset, Submodule.span_union]
    exact starProjection_congr (by rw [hspan, orthogonal_sup_eq_inf]) x_b
  have hWa_b : ∀ z : EuclideanSpace ℝ (Fin d), ∀ x_a : EuclideanSpace ℝ (Fin d),
      gramSchmidtProj (((b :: done).filter fun w ↦ !decide (G.Adj w a)).map
        (Function.update u b z)) x_a =
      (U_a ⊓ (ℝ ∙ z)ᗮ).starProjection x_a := fun z x_a ↦ by
    rw [gramSchmidtProj_eq_starProjection]
    have hna' : ¬ G.Adj b a := mt G.adj_symm hna
    have hspan : Submodule.span ℝ {y | y ∈ ((b :: done).filter fun w ↦ !decide (G.Adj w a)).map
        (Function.update u b z)} =
        Submodule.span ℝ {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w a)).map u} ⊔ (ℝ ∙ z) := by
      have hset : {y | y ∈ ((b :: done).filter fun w ↦ !decide (G.Adj w a)).map
          (Function.update u b z)} =
          {y | y ∈ (done.filter fun w ↦ !decide (G.Adj w a)).map u} ∪ {z} := by
        ext y
        simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.mem_cons,
          Bool.not_eq_true', decide_eq_false_iff_not, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨w, ⟨rfl | hw, hna''⟩, rfl⟩
          · exact .inr (by simp)
          · have hwb : w ≠ b := fun h ↦ hb_not (h ▸ hw)
            exact .inl ⟨w, ⟨hw, hna''⟩, (Function.update_of_ne hwb z u).symm⟩
        · rintro (⟨w, ⟨hw, hna''⟩, rfl⟩ | rfl)
          · have hwb : w ≠ b := fun h ↦ hb_not (h ▸ hw)
            exact ⟨w, ⟨.inr hw, hna''⟩, Function.update_of_ne hwb z u⟩
          · exact ⟨b, ⟨.inl rfl, hna'⟩, by simp⟩
      rw [hset, Submodule.span_union]
    exact starProjection_congr (by rw [hspan, orthogonal_sup_eq_inf]) x_a
  simp only [AEOrthoRep, hWb_a, hWa_b, gramSchmidtProj_eq_starProjection]
  refine (ae_swap_subspaces U_a U_b hinter hQ_meas).trans ?_
  refine Filter.eventually_congr (.of_forall fun x_b ↦
    Filter.eventually_congr (.of_forall fun x_a ↦ ?_))
  change AEOrthoRep G d (b :: a :: done) post _ _ ↔ AEOrthoRep G d (a :: b :: done) post _ _
  rw [Function.update_comm hab_ne _ _ u]
  exact AEOrthoRep.congr_done (fun w ↦ by simp [or_left_comm]) _ _

private theorem AEOrthoRep.perm_base {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    {l₁ l₂ : List V} (hperm : l₁.Perm l₂) (hnodup : l₁.Nodup) (hlen : l₁.length ≤ d)
    {P : Set (V → EuclideanSpace ℝ (Fin d))} (hP : MeasurableSet P) :
    AEOrthoRep G d [] l₁ 0 (· ∈ P) ↔ AEOrthoRep G d [] l₂ 0 (· ∈ P) := by
  suffices hgen : ∀ (done l₁ l₂ : List V) (u : V → EuclideanSpace ℝ (Fin d)),
      l₁.Perm l₂ → l₁.Nodup → (∀ w ∈ done, w ∉ l₁) → done.length + l₁.length ≤ d →
      (AEOrthoRep G d done l₁ u (· ∈ P) ↔ AEOrthoRep G d done l₂ u (· ∈ P)) by
    exact hgen [] l₁ l₂ 0 hperm hnodup (fun _ h ↦ by cases h) (by simpa using hlen)
  intro done l₁ l₂ u hperm
  induction hperm generalizing done u with
  | nil => intro _ _ _; rfl
  | @cons v l₁ l₂ hp ih =>
    intro hnd hdisj hlen'
    rw [List.nodup_cons] at hnd
    simp only [AEOrthoRep]
    refine Filter.eventually_congr (.of_forall fun x ↦ ih (v :: done) _ hnd.2 ?_ ?_)
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hnd.1
      · exact fun hl ↦ hdisj w hw' (List.mem_cons_of_mem v hl)
    · simp only [List.length_cons] at hlen' ⊢; omega
  | @swap b a post =>
    intro hnd hdisj hlen'
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hab_ne : a ≠ b := fun h ↦ hnd.1 (h ▸ List.mem_cons_self ..)
    have ha_not : a ∉ done := fun ha ↦ hdisj a ha (List.mem_cons_self ..)
    have hb_not : b ∉ done := fun hb ↦ hdisj b hb (List.mem_cons_of_mem a (List.mem_cons_self ..))
    by_cases hadj : G.Adj a b
    · exact AEOrthoRep.swap_adj hadj u hP
    · exact AEOrthoRep.swap_nonadj_of_finrank hab_ne hadj ha_not hb_not u
        (by simp only [List.length_cons] at hlen'; omega) hP
  | @trans l₁ l₂ l₃ hp1 hp2 ih1 ih2 =>
    intro hnd hdisj hlen'
    have hnd2 : l₂.Nodup := hp1.nodup_iff.mp hnd
    have hdisj2 : ∀ w ∈ done, w ∉ l₂ := fun w hw hl ↦ hdisj w hw (hp1.mem_iff.mpr hl)
    have hlen2 : done.length + l₂.length ≤ d := by rwa [← hp1.length_eq]
    exact (ih1 done u hnd hdisj hlen').trans (ih2 done u hnd2 hdisj2 hlen2)

private theorem isOpen_linearIndependent_fin {V : Type*} {d : ℕ}
    (T : Finset V) (hT : T.card = d) :
    IsOpen {u : V → EuclideanSpace ℝ (Fin d) |
      LinearIndependent ℝ (fun v : T ↦ fun j : Fin d ↦ u v.val j)} := by
  let e : T ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])
  let detFn : (V → EuclideanSpace ℝ (Fin d)) → ℝ := fun u ↦
    (Matrix.of fun r s : Fin d ↦ u (e.symm r).val s).det
  have hcont : Continuous detFn := by
    have hsum : ∀ (s : Finset (Equiv.Perm (Fin d))),
        Continuous fun u : V → EuclideanSpace ℝ (Fin d) ↦
          ∑ σ ∈ s, (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, u (e.symm (σ i)).val i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert σ s hσ ih =>
        simp_rw [Finset.sum_insert hσ]
        have hprod : ∀ (t : Finset (Fin d)),
            Continuous fun u : V → EuclideanSpace ℝ (Fin d) ↦
              ∏ i ∈ t, u (e.symm (σ i)).val i := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using continuous_const
          | @insert i t hi iht =>
            simp_rw [Finset.prod_insert hi]
            have hcoord : Continuous fun u : V → EuclideanSpace ℝ (Fin d) ↦
                u (e.symm (σ i)).val i :=
              (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
                (continuous_apply (e.symm (σ i)).val)
            exact hcoord.mul iht
        exact (continuous_const.mul (hprod Finset.univ)).add ih
    simpa only [detFn, Matrix.det_apply', Matrix.of_apply, zsmul_eq_mul] using hsum Finset.univ
  have heq : {u : V → EuclideanSpace ℝ (Fin d) |
      LinearIndependent ℝ (fun v : T ↦ fun j : Fin d ↦ u v.val j)} = detFn ⁻¹' {0}ᶜ := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s : Fin d ↦ u (e.symm r).val s
    change LinearIndependent ℝ (fun v : T ↦ fun j : Fin d ↦ u v.val j) ↔ M.det ≠ 0
    rw [← Matrix.det_transpose M]
    constructor
    · intro hli hdet0
      obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hlin0 : ∑ r : Fin d, w r • (fun j : Fin d ↦ u (e.symm r).val j) = 0 := by
        funext j
        have hj := congrFun hw0 j
        simpa [Matrix.mulVec, dotProduct, M, mul_comm] using hj
      have hli_d : LinearIndependent ℝ (fun r : Fin d ↦ fun j : Fin d ↦ u (e.symm r).val j) :=
        hli.comp e.symm e.symm.injective
      have hw_all := (linearIndependent_iff'.mp hli_d) Finset.univ w hlin0
      exact hw_ne (funext fun r ↦ hw_all r (Finset.mem_univ r))
    · intro hdet_ne
      have hli_d : LinearIndependent ℝ (fun r : Fin d ↦ fun j : Fin d ↦ u (e.symm r).val j) := by
        rw [linearIndependent_iff']
        intro s g hg r hr
        let w : Fin d → ℝ := fun i ↦ if i ∈ s then g i else 0
        have hw0 : M.transpose *ᵥ w = 0 := by
          funext j
          have hj := congrFun hg j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply, w,
            Pi.zero_apply, mul_ite, mul_zero, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (· ∈ s) = s := by ext i; simp
          rw [hfilt, ← hj]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        have hw_all : w = 0 := by
          by_contra hne
          exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hne, hw0⟩)
        simpa [w, hr] using congrFun hw_all r
      have hcomp := hli_d.comp e e.injective
      simpa [Function.comp_def] using hcomp
  rw [heq]
  exact isOpen_compl_singleton.preimage hcont

private theorem AEOrthoRep.equiv {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : _root_.SimpleGraph V₁} {G₂ : _root_.SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) {d : ℕ}
    (done todo : List V₁) (u : V₂ → EuclideanSpace ℝ (Fin d))
    (P : (V₂ → EuclideanSpace ℝ (Fin d)) → Prop) :
    AEOrthoRep G₂ d (done.map e) (todo.map e) u P ↔
      AEOrthoRep G₁ d done todo (u ∘ e) (fun w ↦ P (w ∘ e.symm)) := by
  induction todo generalizing done u with
  | nil =>
    have hcomp : (u ∘ e) ∘ e.symm = u := by funext x; simp
    simp [AEOrthoRep, hcomp]
  | cons v rest ih =>
    simp only [List.map_cons, AEOrthoRep]
    refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
    have hproj :
        gramSchmidtProj (((done.map e).filter fun w ↦ !decide (G₂.Adj w (e v))).map u) x =
        gramSchmidtProj ((done.filter fun w ↦ !decide (G₁.Adj w v)).map (u ∘ e)) x := by
      congr 1
      rw [List.filter_map, List.map_map]
      congr 1
      refine List.filter_congr fun w _ ↦ ?_
      simp [e.map_rel_iff]
    rw [hproj]
    have hupd :
        Function.update u (e v)
            (gramSchmidtProj ((done.filter fun w ↦ !decide (G₁.Adj w v)).map (u ∘ e)) x) ∘ e =
        Function.update (u ∘ e) v
            (gramSchmidtProj ((done.filter fun w ↦ !decide (G₁.Adj w v)).map (u ∘ e)) x) := by
      funext w
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [Function.update_of_ne hwv, Function.update_of_ne (e.injective.ne hwv)]
    rw [← List.map_cons, ← hupd]
    exact ih (v :: done) _

private theorem AEOrthoRep.induce_avoid {V : Type*} [DecidableEq V]
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {v : V}
    (done todo : List {w : V // w ≠ v}) (u : V → EuclideanSpace ℝ (Fin d))
    (Q : ({w : V // w ≠ v} → EuclideanSpace ℝ (Fin d)) → Prop) :
    AEOrthoRep G d (done.map Subtype.val) (todo.map Subtype.val) u (fun w ↦ Q (fun z ↦ w z.val)) ↔
      AEOrthoRep (G.induce {w : V | w ≠ v}) d done todo (fun z ↦ u z.val) Q := by
  induction todo generalizing done u with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, AEOrthoRep]
    refine Filter.eventually_congr (.of_forall fun x ↦ ?_)
    set p := gramSchmidtProj
      ((done.filter fun w ↦ !decide ((G.induce {w : V | w ≠ v}).Adj w a)).map (fun z ↦ u z.val)) x
    have hproj :
        gramSchmidtProj (((done.map Subtype.val).filter fun w ↦ !decide (G.Adj w a.val)).map u) x =
        p := by
      dsimp only [p]
      congr 1
      rw [List.filter_map, List.map_map]
      rfl
    rw [hproj]
    have hupd : (fun z : {w : V // w ≠ v} ↦ Function.update u a.val p z.val) =
        Function.update (fun z : {w : V // w ≠ v} ↦ u z.val) a p := by
      funext z
      by_cases hza : z = a
      · subst hza; simp
      · have hne : z.val ≠ a.val := fun h ↦ hza (Subtype.ext h)
        simp [Function.update_of_ne hza, Function.update_of_ne hne]
    rw [← List.map_cons]
    have hih := ih (a :: done) (Function.update u a.val p)
    convert hih using 2
    exact hupd.symm

private theorem isVertexConnected_induce_compl_singleton {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} {k : ℕ}
    (hconn : G.IsVertexConnected ((k + 1 : ℕ) : ℕ∞)) (v : V) :
    (G.induce {w : V | w ≠ v}).IsVertexConnected (k : ℕ∞) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [_root_.SimpleGraph.isVertexConnected_iff] at hconn ⊢
  refine ⟨?_, fun s hs ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  · have hcard := hconn.1
    rw [ENat.card_eq_coe_fintype_card] at hcard ⊢
    have hsub : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
      have h := Fintype.card_subtype_compl (fun w : V ↦ w = v)
      change Fintype.card {w : V // w ≠ v} = Fintype.card V - Fintype.card {w : V // w = v} at h
      have h1 : Fintype.card {w : V // w = v} = 1 := by simp
      have hle : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    have hcard_eq : Fintype.card {w : V | w ≠ v} = Fintype.card {w : V // w ≠ v} := rfl
    rw [hcard_eq]
    norm_cast at hcard ⊢
    omega
  · let s' : Set V := insert v (Subtype.val '' s)
    have hs'_card : s'.encard < ((k + 1 : ℕ) : ℕ∞) := by
      have hv_not : v ∉ Subtype.val '' s := by
        rintro ⟨w, _, hw⟩
        exact w.property hw
      rw [Set.encard_insert_of_notMem hv_not, Subtype.val_injective.encard_image s]
      cases hsc : s.encard with
      | top => rw [hsc] at hs; simp at hs
      | coe m =>
        rw [hsc] at hs
        norm_cast at hs ⊢
        omega
    have ha' : a.val ∉ s' := by
      rintro (h | ⟨w, hw, hw_eq⟩)
      · exact a.property h
      · exact ha (Subtype.ext hw_eq ▸ hw)
    have hb' : b.val ∉ s' := by
      rintro (h | ⟨w, hw, hw_eq⟩)
      · exact b.property h
      · exact hb (Subtype.ext hw_eq ▸ hw)
    obtain ⟨p⟩ := hconn.2 hs'_card ⟨a.val, ha'⟩ ⟨b.val, hb'⟩
    have hlift : ∀ {x y : {z : V // z ∉ s'}} (w : (G.induce s'ᶜ).Walk x y),
        have hx1 : x.val ≠ v := fun h ↦ x.property (h ▸ Set.mem_insert v _)
        have hy1 : y.val ≠ v := fun h ↦ y.property (h ▸ Set.mem_insert v _)
        have hx2 : (⟨x.val, hx1⟩ : {z : V // z ≠ v}) ∉ s := fun hm ↦
          x.property (Set.mem_insert_of_mem v ⟨_, hm, rfl⟩)
        have hy2 : (⟨y.val, hy1⟩ : {z : V // z ≠ v}) ∉ s := fun hm ↦
          y.property (Set.mem_insert_of_mem v ⟨_, hm, rfl⟩)
        ((G.induce {z : V | z ≠ v}).induce sᶜ).Reachable
          ⟨⟨x.val, hx1⟩, hx2⟩ ⟨⟨y.val, hy1⟩, hy2⟩ := by
      intro x y w
      induction w with
      | nil => exact .rfl
      | @cons x z y hadj w' ih =>
        have hadj' : ((G.induce {u : V | u ≠ v}).induce sᶜ).Adj
            ⟨⟨x.val, fun h ↦ x.property (h ▸ Set.mem_insert v _)⟩,
              fun hm ↦ x.property (Set.mem_insert_of_mem v ⟨_, hm, rfl⟩)⟩
            ⟨⟨z.val, fun h ↦ z.property (h ▸ Set.mem_insert v _)⟩,
              fun hm ↦ z.property (Set.mem_insert_of_mem v ⟨_, hm, rfl⟩)⟩ := hadj
        exact hadj'.reachable.trans ih
    exact hlift p

/-- Core Lovász–Saks–Schrijver induction on `k = n - d`: for every `k`-vertex-connected simple
graph on `Fin (d + k)` (`1 ≤ d`), all vertex orderings share the same measurable null sets and
almost every sequential representation is in general position. -/
private theorem lss_induction {d : ℕ} (hd1 : 1 ≤ d) :
    ∀ (k : ℕ) (G : _root_.SimpleGraph (Fin (d + k))) [DecidableRel G.Adj],
      G.IsVertexConnected (k : ℕ∞) →
      (∀ (l₁ l₂ : List (Fin (d + k))), l₁.Nodup → l₂.Nodup →
          l₁.length = d + k → l₂.length = d + k →
          ∀ {P : Set (Fin (d + k) → EuclideanSpace ℝ (Fin d))}, MeasurableSet P →
            (AEOrthoRep G d [] l₁ 0 (· ∈ P) ↔ AEOrthoRep G d [] l₂ 0 (· ∈ P))) ∧
      (∀ (l : List (Fin (d + k))), l.Nodup → l.length = d + k →
          AEOrthoRep G d [] l 0 fun u ↦
            IsGeneralPositionOrthogonalRep G ℝ (fun v j ↦ u v j)) := by
  intro k
  induction k with
  | zero =>
    intro G _ _
    have hperm_full : ∀ (l₁ l₂ : List (Fin (d + 0))), l₁.Nodup → l₂.Nodup →
        l₁.length = d + 0 → l₂.length = d + 0 → l₁.Perm l₂ := fun l₁ l₂ h1 h2 hl1 hl2 ↦ by
      have hmem1 : ∀ x : Fin (d + 0), x ∈ l₁ := fun x ↦ by
        have hsub : l₁.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [List.toFinset_card_of_nodup h1, hl1, Fintype.card_fin])
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ x)
      have hmem2 : ∀ x : Fin (d + 0), x ∈ l₂ := fun x ↦ by
        have hsub : l₂.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [List.toFinset_card_of_nodup h2, hl2, Fintype.card_fin])
        exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ x)
      exact (List.perm_ext_iff_of_nodup h1 h2).mpr fun x ↦ ⟨fun _ ↦ hmem2 x, fun _ ↦ hmem1 x⟩
    refine ⟨fun l₁ l₂ h1 h2 hl1 hl2 P hP ↦
      AEOrthoRep.perm_base (hperm_full l₁ l₂ h1 h2 hl1 hl2) h1 (by omega) hP,
      fun l hnd hlen ↦ ?_⟩
    have horth := AEOrthoRep.orthogonal_invariant (G := G) (d := d) (done := []) (todo := l)
      (u := 0) (fun _ h ↦ by cases h) hnd (fun _ h ↦ by cases h)
    have hli := AEOrthoRep.base_linearIndependent (G := G) (d := d) (done := []) (todo := l)
      (u := 0) (fun _ h ↦ by cases h) hnd (by simp [hlen])
      (linearIndependent_iff'.mpr fun _ _ _ v _ ↦ by cases v.property)
    have hmem_l : ∀ x : Fin (d + 0), x ∈ l := fun x ↦ by
      have hsub : l.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
      exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ x)
    refine (horth.and hli).mono fun u ⟨hu_orth, hu_li⟩ ↦ ⟨?_, ?_⟩
    · intro a b hab hna
      have h0 := hu_orth a (by simp [hmem_l a]) b (by simp [hmem_l b]) hab hna
      simpa [dotProduct, PiLp.inner_apply, mul_comm] using h0
    · intro S _
      let eL : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] (Fin d → ℝ) := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
      have hli_fn : LinearIndependent ℝ
          (fun z : {z : Fin (d + 0) // z ∈ l ++ []} ↦ fun j : Fin d ↦ u z.val j) :=
        hu_li.map' eL.toLinearMap eL.ker
      let emb : S → {z : Fin (d + 0) // z ∈ l ++ []} := fun v ↦ ⟨v.val, by simp [hmem_l v.val]⟩
      have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
      exact hli_fn.comp emb hemb
  | succ k ih =>
    intro G _ hconn
    have hsame_end : ∀ (v : Fin (d + (k + 1))) (m₁ m₂ : List (Fin (d + (k + 1)))),
        (m₁ ++ [v]).Nodup → (m₂ ++ [v]).Nodup →
        m₁.length = d + k → m₂.length = d + k →
        ∀ {P : Set (Fin (d + (k + 1)) → EuclideanSpace ℝ (Fin d))}, MeasurableSet P →
          (AEOrthoRep G d [] (m₁ ++ [v]) 0 (· ∈ P) ↔
            AEOrthoRep G d [] (m₂ ++ [v]) 0 (· ∈ P)) := by
      intro v m₁ m₂ hnd1 hnd2 hl1 hl2 P hP
      have hv_not1 : v ∉ m₁ := by
        rw [List.nodup_append] at hnd1
        exact fun hm ↦ hnd1.2.2 v hm v (List.mem_singleton_self v) rfl
      have hv_not2 : v ∉ m₂ := by
        rw [List.nodup_append] at hnd2
        exact fun hm ↦ hnd2.2.2 v hm v (List.mem_singleton_self v) rfl
      have hnd_m1 : m₁.Nodup := (List.nodup_append.mp hnd1).1
      have hnd_m2 : m₂.Nodup := (List.nodup_append.mp hnd2).1
      have hmem_m1 : ∀ w : Fin (d + (k + 1)), w ≠ v → w ∈ m₁ := fun w hw ↦ by
        have hsub : (m₁ ++ [v]).toFinset = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [List.toFinset_card_of_nodup hnd1, List.length_append, hl1]; simp; omega)
        have hm := List.mem_toFinset.mp (hsub ▸ Finset.mem_univ w)
        rcases List.mem_append.mp hm with h1 | h2
        · exact h1
        · exact absurd (List.mem_singleton.mp h2) hw
      have hmem_m2 : ∀ w : Fin (d + (k + 1)), w ≠ v → w ∈ m₂ := fun w hw ↦ by
        have hsub : (m₂ ++ [v]).toFinset = Finset.univ :=
          Finset.eq_univ_of_card _
            (by rw [List.toFinset_card_of_nodup hnd2, List.length_append, hl2]; simp; omega)
        have hm := List.mem_toFinset.mp (hsub ▸ Finset.mem_univ w)
        rcases List.mem_append.mp hm with h1 | h2
        · exact h1
        · exact absurd (List.mem_singleton.mp h2) hw
      let nonNbrV : List {w : Fin (d + (k + 1)) // w ≠ v} :=
        (Finset.univ.filter fun w : {w : Fin (d + (k + 1)) // w ≠ v} ↦ ¬ G.Adj w.val v).toList
      let Q_sub : Set ({w : Fin (d + (k + 1)) // w ≠ v} → EuclideanSpace ℝ (Fin d)) :=
        {u_sub | ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
          (fun w : Fin (d + (k + 1)) ↦
            if hw : w = v then gramSchmidtProj (nonNbrV.map u_sub) x else u_sub ⟨w, hw⟩) ∈ P}
      have hQ_meas : MeasurableSet Q_sub := by
        have hupd : Measurable fun p :
            ({w : Fin (d + (k + 1)) // w ≠ v} → EuclideanSpace ℝ (Fin d)) ×
              EuclideanSpace ℝ (Fin d) ↦
            (fun w : Fin (d + (k + 1)) ↦
              if hw : w = v then gramSchmidtProj (nonNbrV.map p.1) p.2 else p.1 ⟨w, hw⟩) := by
          rw [measurable_pi_iff]; intro w
          by_cases hw : w = v
          · simp only [hw, ↓reduceDIte]
            exact measurable_gramSchmidtProj_map nonNbrV
              (fun z ↦ (measurable_pi_apply z).comp measurable_fst) measurable_snd
          · simp only [hw, ↓reduceDIte]
            exact (measurable_pi_apply (⟨w, hw⟩ : {z : Fin (d + (k + 1)) // z ≠ v})).comp
              measurable_fst
        exact measurableSet_ae_right (hupd hP)
      have hsplit : ∀ (m : List (Fin (d + (k + 1)))) (hm_not : v ∉ m)
          (hm_all : ∀ w, w ≠ v → w ∈ m),
          ∃ m_sub : List {w : Fin (d + (k + 1)) // w ≠ v},
            m_sub.map Subtype.val = m ∧
            (AEOrthoRep G d [] (m ++ [v]) 0 (· ∈ P) ↔
              AEOrthoRep (G.induce {w | w ≠ v}) d [] m_sub 0 (· ∈ Q_sub)) := by
        intro m hm_not hm_all
        let m_sub : List {w : Fin (d + (k + 1)) // w ≠ v} :=
          m.attach.map fun x ↦ ⟨x.val, fun h ↦ hm_not (h ▸ x.property)⟩
        have hmap : m_sub.map Subtype.val = m := by
          dsimp only [m_sub]; rw [List.map_map]; simp [Function.comp_def]
        refine ⟨m_sub, hmap, ?_⟩
        rw [AEOrthoRep.append]
        have hstep :
            AEOrthoRep G d [] m 0 (fun w ↦ AEOrthoRep G d (m.reverse ++ []) [v] w (· ∈ P)) ↔
            AEOrthoRep G d [] m 0 (fun w ↦ (fun z : {z // z ≠ v} ↦ w z.val) ∈ Q_sub) := by
          refine ⟨fun h ↦ h.mono fun w hw ↦ ?_, fun h ↦ h.mono fun w hw ↦ ?_⟩
          all_goals
            have hproj : ∀ x : EuclideanSpace ℝ (Fin d),
                gramSchmidtProj (((m.reverse ++ []).filter fun z ↦ !decide (G.Adj z v)).map w) x =
                gramSchmidtProj (nonNbrV.map fun z : {z // z ≠ v} ↦ w z.val) x := fun x ↦ by
              rw [gramSchmidtProj_eq_starProjection, gramSchmidtProj_eq_starProjection]
              have hset :
                  {y | y ∈ ((m.reverse ++ []).filter fun z ↦ !decide (G.Adj z v)).map w} =
                  {y | y ∈ nonNbrV.map fun z : {z // z ≠ v} ↦ w z.val} := by
                ext y
                simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_filter, List.append_nil,
                  List.mem_reverse, Bool.not_eq_true', decide_eq_false_iff_not, nonNbrV,
                  Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by rintro ⟨z, ⟨hz, hna⟩, rfl⟩
                          exact ⟨⟨z, fun h ↦ hm_not (h ▸ hz)⟩, hna, rfl⟩,
                  by rintro ⟨z, hna, rfl⟩
                     exact ⟨z.val, ⟨hm_all z.val z.property, hna⟩, rfl⟩⟩
              rw [hset]
            have hupd_eq : ∀ x : EuclideanSpace ℝ (Fin d),
                Function.update w v
                  (gramSchmidtProj (nonNbrV.map fun z : {z // z ≠ v} ↦ w z.val) x) =
                (fun z ↦ if hz : z = v then
                  gramSchmidtProj (nonNbrV.map fun z : {z // z ≠ v} ↦ w z.val) x else w z) :=
              fun x ↦ by funext z; by_cases hz : z = v <;> simp [hz]
            simp only [AEOrthoRep, Q_sub, Set.mem_ofPred_eq, hproj, hupd_eq] at hw ⊢
            exact hw
        rw [hstep, ← hmap]
        exact AEOrthoRep.induce_avoid (G := G) (d := d) (v := v) [] m_sub 0 (· ∈ Q_sub)
      obtain ⟨m1_sub, hm1_map, hiff1⟩ := hsplit m₁ hv_not1 hmem_m1
      obtain ⟨m2_sub, hm2_map, hiff2⟩ := hsplit m₂ hv_not2 hmem_m2
      rw [hiff1, hiff2]
      have hcard_sub : Fintype.card {w : Fin (d + (k + 1)) // w ≠ v} = d + k := by
        classical
        have h := Fintype.card_subtype_compl (fun w : Fin (d + (k + 1)) ↦ w = v)
        change Fintype.card {w : Fin (d + (k + 1)) // w ≠ v} =
          Fintype.card (Fin (d + (k + 1))) - Fintype.card {w : Fin (d + (k + 1)) // w = v} at h
        have h1 : Fintype.card {w : Fin (d + (k + 1)) // w = v} = 1 := by simp
        rw [Fintype.card_fin] at h; omega
      let eqv : {w : Fin (d + (k + 1)) // w ≠ v} ≃ Fin (d + k) :=
        Fintype.equivFinOfCardEq hcard_sub
      let G' : _root_.SimpleGraph (Fin (d + k)) :=
        (G.induce {w | w ≠ v}).comap eqv.symm.toEmbedding
      let iso : G.induce {w | w ≠ v} ≃g G' :=
        { toEquiv := eqv
          map_rel_iff' := by intro a b; simp [G'] }
      have hconn' : G'.IsVertexConnected (k : ℕ∞) :=
        (_root_.SimpleGraph.Iso.isVertexConnected_iff iso).mpr
          (isVertexConnected_induce_compl_singleton hconn v)
      let Q_fin : Set (Fin (d + k) → EuclideanSpace ℝ (Fin d)) :=
        {w | (w ∘ eqv) ∈ Q_sub}
      have hQ_fin_meas : MeasurableSet Q_fin := by
        have hcomp : Measurable fun w : Fin (d + k) → EuclideanSpace ℝ (Fin d) ↦ w ∘ eqv := by
          rw [measurable_pi_iff]; intro z; exact measurable_pi_apply (eqv z)
        exact hcomp hQ_meas
      have htr1 : AEOrthoRep (G.induce {w | w ≠ v}) d [] m1_sub 0 (· ∈ Q_sub) ↔
          AEOrthoRep G' d [] (m1_sub.map iso) 0 (· ∈ Q_fin) := by
        have h := AEOrthoRep.equiv iso [] m1_sub 0 (· ∈ Q_fin)
        have hfun : ∀ w, (w ∘ iso.symm ∈ Q_fin) ↔ w ∈ Q_sub := fun w ↦ by
          simp only [Q_fin, Set.mem_ofPred_eq]
          have : (w ∘ iso.symm) ∘ eqv = w := by
            funext z; exact congrArg w (eqv.symm_apply_apply z)
          rw [this]
        simpa [hfun] using h.symm
      have htr2 : AEOrthoRep (G.induce {w | w ≠ v}) d [] m2_sub 0 (· ∈ Q_sub) ↔
          AEOrthoRep G' d [] (m2_sub.map iso) 0 (· ∈ Q_fin) := by
        have h := AEOrthoRep.equiv iso [] m2_sub 0 (· ∈ Q_fin)
        have hfun : ∀ w, (w ∘ iso.symm ∈ Q_fin) ↔ w ∈ Q_sub := fun w ↦ by
          simp only [Q_fin, Set.mem_ofPred_eq]
          have : (w ∘ iso.symm) ∘ eqv = w := by
            funext z; exact congrArg w (eqv.symm_apply_apply z)
          rw [this]
        simpa [hfun] using h.symm
      rw [htr1, htr2]
      have hnd1' : (m1_sub.map iso).Nodup :=
        (List.nodup_map_iff_inj_on (List.Nodup.of_map Subtype.val (hm1_map ▸ hnd_m1))).mpr
          (fun _ _ _ _ h ↦ iso.injective h)
      have hnd2' : (m2_sub.map iso).Nodup :=
        (List.nodup_map_iff_inj_on (List.Nodup.of_map Subtype.val (hm2_map ▸ hnd_m2))).mpr
          (fun _ _ _ _ h ↦ iso.injective h)
      have hl1' : (m1_sub.map iso).length = d + k := by
        rw [List.length_map, ← List.length_map Subtype.val, hm1_map, hl1]
      have hl2' : (m2_sub.map iso).length = d + k := by
        rw [List.length_map, ← List.length_map Subtype.val, hm2_map, hl2]
      exact (ih G' hconn').1 (m1_sub.map iso) (m2_sub.map iso) hnd1' hnd2' hl1' hl2' hQ_fin_meas
    have hlist_end : ∀ v : Fin (d + (k + 1)),
        ∃ m : List (Fin (d + (k + 1))), (m ++ [v]).Nodup ∧ m.length = d + k := fun v ↦ by
      let m := (Finset.univ.erase v).toList
      have hm_nd : m.Nodup := Finset.nodup_toList _
      have hv_not : v ∉ m := by simp [m]
      refine ⟨m, List.nodup_append.mpr ⟨hm_nd, List.nodup_singleton v, fun a ha b hb h ↦ ?_⟩, ?_⟩
      · rw [List.mem_singleton.mp hb] at h; exact hv_not (h ▸ ha)
      · rw [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin]
        omega
    have hstep_adj : ∀ {u v : Fin (d + (k + 1))}, G.Adj u v →
        ∀ (m₁ m₂ : List (Fin (d + (k + 1)))),
          (m₁ ++ [u]).Nodup → (m₂ ++ [v]).Nodup →
          m₁.length = d + k → m₂.length = d + k →
          ∀ {P : Set (Fin (d + (k + 1)) → EuclideanSpace ℝ (Fin d))}, MeasurableSet P →
            (AEOrthoRep G d [] (m₁ ++ [u]) 0 (· ∈ P) ↔
              AEOrthoRep G d [] (m₂ ++ [v]) 0 (· ∈ P)) := by
      intro u v huv m₁ m₂ hnd1 hnd2 hl1 hl2 P hP
      let r : List (Fin (d + (k + 1))) := ((Finset.univ.erase u).erase v).toList
      have hr_nd : r.Nodup := Finset.nodup_toList _
      have hu_not : u ∉ r := by simp [r]
      have hv_not : v ∉ r := by simp [r]
      have hr_len : r.length = d + k - 1 := by
        rw [Finset.length_toList,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.ne', Finset.mem_univ v⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        omega
      have hnd_vu : ((r ++ [v]) ++ [u]).Nodup := by
        rw [List.append_assoc, List.nodup_append]
        refine ⟨hr_nd, by simp [huv.ne'], fun a ha b hb heq ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hv_not (heq ▸ ha)
        · rw [List.mem_singleton.mp hb'] at heq; exact hu_not (heq ▸ ha)
      have hnd_uv : ((r ++ [u]) ++ [v]).Nodup := by
        rw [List.append_assoc, List.nodup_append]
        refine ⟨hr_nd, by simp [huv.ne], fun a ha b hb heq ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hu_not (heq ▸ ha)
        · rw [List.mem_singleton.mp hb'] at heq; exact hv_not (heq ▸ ha)
      have hlen_rv : (r ++ [v]).length = d + k := by simp [hr_len]; omega
      have hlen_ru : (r ++ [u]).length = d + k := by simp [hr_len]; omega
      rw [hsame_end u m₁ (r ++ [v]) hnd1 hnd_vu hl1 hlen_rv hP,
        hsame_end v m₂ (r ++ [u]) hnd2 hnd_uv hl2 hlen_ru hP,
        List.append_assoc, List.append_assoc, AEOrthoRep.append, AEOrthoRep.append]
      refine ⟨fun h ↦ h.mono fun w hw ↦ (AEOrthoRep.swap_adj huv.symm w hP).mp hw,
        fun h ↦ h.mono fun w hw ↦ (AEOrthoRep.swap_adj huv w hP).mp hw⟩
    have hpreconn : G.Preconnected := hconn.preconnected (by simp)
    have hfull_eq : ∀ (l₁ l₂ : List (Fin (d + (k + 1)))), l₁.Nodup → l₂.Nodup →
        l₁.length = d + (k + 1) → l₂.length = d + (k + 1) →
        ∀ {P : Set (Fin (d + (k + 1)) → EuclideanSpace ℝ (Fin d))}, MeasurableSet P →
          (AEOrthoRep G d [] l₁ 0 (· ∈ P) ↔ AEOrthoRep G d [] l₂ 0 (· ∈ P)) := by
      intro l₁ l₂ hnd1 hnd2 hl1 hl2 P hP
      have hne1 : l₁ ≠ [] := by intro h; simp [h] at hl1
      have hne2 : l₂ ≠ [] := by intro h; simp [h] at hl2
      let v₁ := l₁.getLast hne1
      let v₂ := l₂.getLast hne2
      have h1_eq : l₁.dropLast ++ [v₁] = l₁ := List.dropLast_append_getLast hne1
      have h2_eq : l₂.dropLast ++ [v₂] = l₂ := List.dropLast_append_getLast hne2
      have hdl1 : l₁.dropLast.length = d + k := by rw [List.length_dropLast, hl1]; omega
      have hdl2 : l₂.dropLast.length = d + k := by rw [List.length_dropLast, hl2]; omega
      rw [← h1_eq, ← h2_eq]
      obtain ⟨p⟩ := hpreconn v₁ v₂
      have hwalk : ∀ {a b : Fin (d + (k + 1))} (w : G.Walk a b)
          (ma mb : List (Fin (d + (k + 1)))),
          (ma ++ [a]).Nodup → (mb ++ [b]).Nodup → ma.length = d + k → mb.length = d + k →
          (AEOrthoRep G d [] (ma ++ [a]) 0 (· ∈ P) ↔
            AEOrthoRep G d [] (mb ++ [b]) 0 (· ∈ P)) := by
        intro a b w
        induction w with
        | @nil a => exact fun ma mb h1 h2 l1 l2 ↦ hsame_end a ma mb h1 h2 l1 l2 hP
        | @cons a c b hac w' ihw =>
          intro ma mb h1 h2 l1 l2
          obtain ⟨mc, hmc_nd, hmc_len⟩ := hlist_end c
          exact (hstep_adj hac ma mc h1 hmc_nd l1 hmc_len hP).trans
            (ihw mc mb hmc_nd h2 hmc_len l2)
      exact hwalk p l₁.dropLast l₂.dropLast (h1_eq.symm ▸ hnd1) (h2_eq.symm ▸ hnd2) hdl1 hdl2
    refine ⟨hfull_eq, fun l hnd hlen ↦ ?_⟩
    have horth := AEOrthoRep.orthogonal_invariant (G := G) (d := d) (done := []) (todo := l)
      (u := 0) (fun _ h ↦ by cases h) hnd (fun _ h ↦ by cases h)
    have hmem_l : ∀ x : Fin (d + (k + 1)), x ∈ l := fun x ↦ by
      have hsub : l.toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin])
      exact List.mem_toFinset.mp (hsub ▸ Finset.mem_univ x)
    have hT_one : ∀ T : Finset (Fin (d + (k + 1))), T.card = d →
        AEOrthoRep G d [] l 0 fun u ↦
          LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦ u z.val j) := by
      intro T hT
      obtain ⟨v, hv_not⟩ : ∃ v : Fin (d + (k + 1)), v ∉ T := by
        by_contra hall; push Not at hall
        have huniv : T = Finset.univ :=
          Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ hall x⟩
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hT
        omega
      obtain ⟨m, hm_nd, hm_len⟩ := hlist_end v
      have hmeas_T : MeasurableSet {u : Fin (d + (k + 1)) → EuclideanSpace ℝ (Fin d) |
          LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦ u z.val j)} :=
        (isOpen_linearIndependent_fin T hT).measurableSet
      change AEOrthoRep G d [] l 0
        (· ∈ {u : Fin (d + (k + 1)) → EuclideanSpace ℝ (Fin d) |
          LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦ u z.val j)})
      rw [hfull_eq l (m ++ [v]) hnd hm_nd hlen (by simp [hm_len]; omega) hmeas_T, AEOrthoRep.append]
      have hcard_sub : Fintype.card {w : Fin (d + (k + 1)) // w ≠ v} = d + k := by
        classical
        have h := Fintype.card_subtype_compl (fun w : Fin (d + (k + 1)) ↦ w = v)
        change Fintype.card {w : Fin (d + (k + 1)) // w ≠ v} =
          Fintype.card (Fin (d + (k + 1))) - Fintype.card {w : Fin (d + (k + 1)) // w = v} at h
        have h1 : Fintype.card {w : Fin (d + (k + 1)) // w = v} = 1 := by simp
        rw [Fintype.card_fin] at h; omega
      let eqv : {w : Fin (d + (k + 1)) // w ≠ v} ≃ Fin (d + k) :=
        Fintype.equivFinOfCardEq hcard_sub
      let G' : _root_.SimpleGraph (Fin (d + k)) :=
        (G.induce {w | w ≠ v}).comap eqv.symm.toEmbedding
      let iso : G.induce {w | w ≠ v} ≃g G' :=
        { toEquiv := eqv
          map_rel_iff' := by intro a b; simp [G'] }
      have hconn' : G'.IsVertexConnected (k : ℕ∞) :=
        (_root_.SimpleGraph.Iso.isVertexConnected_iff iso).mpr
          (isVertexConnected_induce_compl_singleton hconn v)
      have hv_not_m : v ∉ m := by
        rw [List.nodup_append] at hm_nd
        exact fun hm ↦ hm_nd.2.2 v hm v (List.mem_singleton_self v) rfl
      let m_sub : List {w : Fin (d + (k + 1)) // w ≠ v} :=
        m.attach.map fun x ↦ ⟨x.val, fun h ↦ hv_not_m (h ▸ x.property)⟩
      have hm_map : m_sub.map Subtype.val = m := by
        dsimp only [m_sub]; rw [List.map_map]; simp [Function.comp_def]
      have hnd_m_iso : (m_sub.map iso).Nodup :=
        (List.nodup_map_iff_inj_on
          (List.Nodup.of_map Subtype.val (hm_map ▸ (List.nodup_append.mp hm_nd).1))).mpr
          (fun _ _ _ _ h ↦ iso.injective h)
      have hl_m_iso : (m_sub.map iso).length = d + k := by
        rw [List.length_map, ← List.length_map Subtype.val, hm_map, hm_len]
      have hgp' := (ih G' hconn').2 (m_sub.map iso) hnd_m_iso hl_m_iso
      let T' : Finset (Fin (d + k)) :=
        T.attach.image fun x ↦ eqv ⟨x.val, fun h ↦ hv_not (h ▸ x.property)⟩
      have hT'_card : T'.card ≤ d := by
        calc T'.card ≤ T.attach.card := Finset.card_image_le
          _ = T.card := Finset.card_attach
          _ = d := hT
      have hgp_sub : AEOrthoRep (G.induce {w | w ≠ v}) d [] m_sub 0 fun u_sub ↦
          LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦
            u_sub ⟨z.val, fun h ↦ hv_not (h ▸ z.property)⟩ j) := by
        have htr := (AEOrthoRep.equiv iso [] m_sub 0
          (fun u_fin ↦ IsGeneralPositionOrthogonalRep G' ℝ (fun x j ↦ u_fin x j))).mp hgp'
        refine htr.mono fun u_sub hu_gp ↦ ?_
        have hli' := hu_gp.generalPosition T' hT'_card
        let emb : T → T' := fun z ↦
          ⟨eqv ⟨z.val, fun h ↦ hv_not (h ▸ z.property)⟩,
            Finset.mem_image.mpr ⟨⟨z.val, z.property⟩, Finset.mem_attach _ _, rfl⟩⟩
        have hemb : Function.Injective emb := fun a b h ↦ by
          have h1 := eqv.injective (Subtype.mk.inj h)
          exact Subtype.ext (Subtype.mk.inj h1)
        have hcomp := hli'.comp emb hemb
        simpa [Function.comp_def, emb, iso] using hcomp
      have hgp_m : AEOrthoRep G d [] m 0 fun u ↦
          LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦ u z.val j) := by
        rw [← hm_map]
        exact (AEOrthoRep.induce_avoid (G := G) (d := d) (v := v) [] m_sub 0 _).mpr hgp_sub
      refine hgp_m.mono fun u hu ↦ Filter.Eventually.of_forall fun x ↦ ?_
      dsimp only [AEOrthoRep, Set.mem_ofPred_eq]
      have heq_fn : (fun z : T ↦ fun j : Fin d ↦
          Function.update u v
            (gramSchmidtProj (((m.reverse ++ []).filter fun w ↦ !decide (G.Adj w v)).map u) x)
            z.val j) = (fun z : T ↦ fun j : Fin d ↦ u z.val j) := by
        funext z j
        have hzv : z.val ≠ v := fun h ↦ hv_not (h ▸ z.property)
        rw [Function.update_of_ne hzv]
      rw [heq_fn]
      exact hu
    have hT_all : ∀ s : Finset (Finset (Fin (d + (k + 1)))),
        (∀ T ∈ s, T.card = d) →
        AEOrthoRep G d [] l 0 fun u ↦
          ∀ T ∈ s, LinearIndependent ℝ (fun z : T ↦ fun j : Fin d ↦ u z.val j) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _; exact AEOrthoRep.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
      | insert T s hTs ihs =>
        intro hcards
        have h1 := hT_one T (hcards T (Finset.mem_insert_self T s))
        have h2 := ihs fun T' hT' ↦ hcards T' (Finset.mem_insert_of_mem hT')
        refine (h1.and h2).mono fun u ⟨hu1, hu2⟩ T' hT' ↦ ?_
        rcases Finset.mem_insert.mp hT' with rfl | hT's
        · exact hu1
        · exact hu2 T' hT's
    have hall_d := hT_all (Finset.univ.filter fun T : Finset (Fin (d + (k + 1))) ↦ T.card = d)
      (fun T hT ↦ (Finset.mem_filter.mp hT).2)
    refine (horth.and hall_d).mono fun u ⟨hu_orth, hu_d⟩ ↦ ⟨?_, ?_⟩
    · intro a b hab hna
      have h0 := hu_orth a (by simp [hmem_l a]) b (by simp [hmem_l b]) hab hna
      simpa [dotProduct, PiLp.inner_apply, mul_comm] using h0
    · intro S hS
      obtain ⟨T, hST, hT_card⟩ :=
        Finset.exists_superset_card_eq hS (by rw [Fintype.card_fin]; omega)
      have hliT := hu_d T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_card⟩)
      let emb : S → T := fun z ↦ ⟨z.val, hST z.property⟩
      exact hliT.comp emb (fun a b h ↦ Subtype.ext (Subtype.mk.inj h))

end ProofHelpers

/-- **Lovász–Saks–Schrijver Orthogonal Representation Theorem (sufficiency)**
(L. Lovász, M. Saks, and A. Schrijver, *Orthogonal representations and connectivity of graphs*,
Linear Algebra and its Applications 114/115 (1989), 439–454, Theorem 1.1; corrected proof in
Linear Algebra and its Applications 313 (2000), 101–105, Theorem 1):

Every finite `(Fintype.card V - d)`-vertex-connected simple graph `G` with `1 ≤ d ≤ Fintype.card V`
admits a general-position orthogonal representation in `ℝ^d`, proved unconditionally under standard
Lean axioms. -/
theorem lovasz_saks_schrijver_orthogonal_rep {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) {d : ℕ} (hd1 : 1 ≤ d) (hdV : d ≤ Fintype.card V)
    (hconn : G.IsVertexConnected ((Fintype.card V - d : ℕ) : ℕ∞)) :
    HasGeneralPositionOrthogonalRep G ℝ d := by
  classical
  set k := Fintype.card V - d
  have hcard_eq : Fintype.card V = d + k := by omega
  let e : V ≃ Fin (d + k) := Fintype.equivFinOfCardEq hcard_eq
  let G' : _root_.SimpleGraph (Fin (d + k)) := G.comap e.symm.toEmbedding
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by intro a b; simp [G'] }
  have hconn' : G'.IsVertexConnected (k : ℕ∞) :=
    (_root_.SimpleGraph.Iso.isVertexConnected_iff iso).mpr hconn
  have hgp := (lss_induction hd1 k G' hconn').2 (List.finRange (d + k))
    (List.nodup_finRange (d + k)) (List.length_finRange)
  obtain ⟨u, hu⟩ := hgp.exists
  refine ⟨fun v j ↦ u (e v) j, ⟨fun a b hab hna ↦ ?_, fun S hS ↦ ?_⟩⟩
  · exact hu.orthogonal (e.injective.ne hab) (fun hadj ↦ hna (iso.map_rel_iff.mp hadj))
  · let S' : Finset (Fin (d + k)) := S.image e
    have hS'_card : S'.card ≤ d := (Finset.card_image_le).trans hS
    have hli' := hu.generalPosition S' hS'_card
    let emb : S → S' := fun v ↦ ⟨e v.val, Finset.mem_image_of_mem e v.property⟩
    have hemb : Function.Injective emb := fun a b h ↦ Subtype.ext (e.injective (Subtype.mk.inj h))
    exact hli'.comp emb hemb

/-- **Lovász–Saks–Schrijver Theorem (equivalence)**: for `1 ≤ d ≤ Fintype.card V`, a finite simple
graph `G` admits a general-position orthogonal representation in `ℝ^d` if and only if `G` is
`(Fintype.card V - d)`-vertex-connected. -/
theorem hasGeneralPositionOrthogonalRep_iff_isVertexConnected {V : Type u} [Fintype V]
    (G : _root_.SimpleGraph V) {d : ℕ} (hd1 : 1 ≤ d) (hdV : d ≤ Fintype.card V) :
    HasGeneralPositionOrthogonalRep G ℝ d ↔
      G.IsVertexConnected ((Fintype.card V - d : ℕ) : ℕ∞) :=
  ⟨fun h ↦ h.isVertexConnected hd1 hdV, lovasz_saks_schrijver_orthogonal_rep G hd1 hdV⟩

end PaperLib.SimpleGraph
