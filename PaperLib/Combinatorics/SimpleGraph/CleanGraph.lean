module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Data.ZMod.Basic

/-!
# Clean Graphs of Unital Rings: Definition, Functoriality, and Connectivity

This module develops the clean graph `SimpleGraph.cleanGraph` ($Cl(R)$) and its nonzero-idempotent
induced subgraph `SimpleGraph.cleanGraphTwo` ($Cl_2(R)$) associated to an arbitrary associative
unital ring $R$ (Habibi--Yetkin Çelikel--Abdioğlu, 2021):

1. **Definitions, decidability, and functoriality**:
   - `SimpleGraph.cleanGraph R` has vertices `{e : R // IsIdempotentElem e} × Rˣ`, with distinct
     vertices `(e, u)` and `(f, v)` adjacent iff `e * f = 0 ∧ f * e = 0` or `u * v = 1`
     (equivalently `u * v = 1 ∧ v * u = 1`).
   - `SimpleGraph.cleanGraphTwo R` is the induced subgraph on nonzero idempotents
     `{e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ`, equipped with the canonical induced graph
     embedding `SimpleGraph.cleanGraphTwoEmbedding R : cleanGraphTwo R ↪g cleanGraph R`,
     decidability instances, subsingleton collapse, and ring-isomorphism invariance
     (`SimpleGraph.cleanGraphIsoOfRingEquiv`, `SimpleGraph.cleanGraphTwoIsoOfRingEquiv`).
2. **Connectivity and diameter bound (Habibi--Yetkin Çelikel--Abdioğlu 2021)**:
   - For any associative unital ring $R$ possessing a nontrivial idempotent $e \notin \{0, 1\}$,
     `SimpleGraph.cleanGraphTwo R` is connected with extended diameter at most `3`
     (`SimpleGraph.connected_cleanGraphTwo_of_exists_nontrivial_idempotent`,
     `SimpleGraph.ediam_cleanGraphTwo_le_three_of_exists_nontrivial_idempotent`).
   - More generally, for any nontrivial associative unital ring $R$, `SimpleGraph.cleanGraphTwo R`
     is connected if and only if either $R$ has a nontrivial idempotent or $R^\times$ is a
     subsingleton (`SimpleGraph.connected_cleanGraphTwo_iff`); whenever connected, its extended
     diameter and diameter are at most `3`.
3. **Concrete witnesses**: `ZMod 2` (connected of diameter `0` despite having no nontrivial
   idempotents), `ZMod 3` (disconnected), and `ZMod 6` (connected of diameter `3`, witnessing
   sharpness of the diameter bound).

## Main declarations

* `SimpleGraph.cleanGraph`, `SimpleGraph.cleanGraph_def`, `SimpleGraph.cleanGraph_adj`,
  `SimpleGraph.cleanGraph_adj_iff_comm`, `SimpleGraph.cleanGraph_adj_iff_mul_units`,
  `SimpleGraph.instDecidableRelCleanGraphAdj`, `SimpleGraph.cleanGraph_of_subsingleton`,
  `SimpleGraph.cleanGraphIsoOfRingEquiv`, `SimpleGraph.cleanGraphIsoOfRingEquiv_apply`,
  `SimpleGraph.cleanGraphIsoOfRingEquiv_symm_apply`.
* `SimpleGraph.cleanGraphTwo`, `SimpleGraph.cleanGraphTwo_def`, `SimpleGraph.cleanGraphTwo_adj`,
  `SimpleGraph.cleanGraphTwo_adj_iff_comm`, `SimpleGraph.cleanGraphTwo_adj_iff_mul_units`,
  `SimpleGraph.instDecidableRelCleanGraphTwoAdj`, `SimpleGraph.cleanGraphTwoEmbedding`,
  `SimpleGraph.cleanGraphTwoEmbedding_apply`, `SimpleGraph.cleanGraphTwo_of_subsingleton`,
  `SimpleGraph.cleanGraphTwoIsoOfRingEquiv`, `SimpleGraph.cleanGraphTwoIsoOfRingEquiv_apply`,
  `SimpleGraph.cleanGraphTwoIsoOfRingEquiv_symm_apply`,
  `SimpleGraph.cleanGraphTwo_eq_top_of_subsingleton_units`.
* `SimpleGraph.connected_cleanGraphTwo_of_exists_nontrivial_idempotent`,
  `SimpleGraph.ediam_cleanGraphTwo_le_three_of_exists_nontrivial_idempotent`,
  `SimpleGraph.ediam_cleanGraphTwo_le_three_of_connected`,
  `SimpleGraph.diam_cleanGraphTwo_le_three_of_connected`,
  `SimpleGraph.connected_cleanGraphTwo_iff`,
  `SimpleGraph.not_connected_cleanGraphTwo_of_forall_idempotent_eq_zero_or_one`.
* `SimpleGraph.connected_cleanGraphTwo_zmod_two`, `SimpleGraph.diam_cleanGraphTwo_zmod_two`,
  `SimpleGraph.not_connected_cleanGraphTwo_zmod_three`,
  `SimpleGraph.connected_cleanGraphTwo_zmod_six`, `SimpleGraph.diam_cleanGraphTwo_zmod_six`.

## References

* Randhir Singh, S. C. Patekar, *On the Clean Graph of a Ring*, arXiv:2412.10491 (2024) (source
  licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Definitions, Decidability, and Functoriality -/

section Defs

/-- The **clean graph** $Cl(R)$ of an associative unital ring $R$: its vertices are pairs `(e, u)`
where `e : R` is idempotent (`IsIdempotentElem e`) and `u : Rˣ` is a unit, and two distinct
vertices `(e, u) ≠ (f, v)` are adjacent iff `e * f = 0 ∧ f * e = 0` or `u * v = 1`. -/
@[expose] def cleanGraph (R : Type*) [Ring R] :
    SimpleGraph ({e : R // IsIdempotentElem e} × Rˣ) where
  Adj x y := x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun hu ↦ mul_eq_one_comm.mp hu)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.cleanGraph`. -/
theorem cleanGraph_def (R : Type*) [Ring R] (x y : {e : R // IsIdempotentElem e} × Rˣ) :
    (cleanGraph R).Adj x y =
      (x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1)) :=
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.cleanGraph R`. -/
@[simp, grind =]
theorem cleanGraph_adj {R : Type*} [Ring R] {x y : {e : R // IsIdempotentElem e} × Rˣ} :
    (cleanGraph R).Adj x y ↔
      x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1) :=
  Iff.rfl

/-- Two-sided unit characterization of adjacency in `SimpleGraph.cleanGraph R`. -/
theorem cleanGraph_adj_iff_mul_units {R : Type*} [Ring R]
    {x y : {e : R // IsIdempotentElem e} × Rˣ} :
    (cleanGraph R).Adj x y ↔
      x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ (x.2 * y.2 = 1 ∧
        y.2 * x.2 = 1)) := by
  rw [cleanGraph_adj]
  exact and_congr_right fun _ ↦ or_congr_right
    ⟨fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩, fun h ↦ h.1⟩

/-- Simplified adjacency characterization in `SimpleGraph.cleanGraph R` for commutative rings. -/
theorem cleanGraph_adj_iff_comm {R : Type*} [CommRing R]
    {x y : {e : R // IsIdempotentElem e} × Rˣ} :
    (cleanGraph R).Adj x y ↔ x ≠ y ∧ (x.1.val * y.1.val = 0 ∨ x.2 * y.2 = 1) := by
  rw [cleanGraph_adj]
  exact and_congr_right fun _ ↦ or_congr_left ⟨fun h ↦ h.1, fun h ↦ ⟨h,
    mul_comm y.1.val x.1.val ▸ h⟩⟩

/-- Adjacency in `SimpleGraph.cleanGraph R` is decidable when equality on `R` is decidable. -/
instance instDecidableRelCleanGraphAdj (R : Type*) [Ring R] [DecidableEq R] :
    DecidableRel (cleanGraph R).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1))
    cleanGraph_adj.symm

/-- For any subsingleton ring `R`, `SimpleGraph.cleanGraph R` is edgeless (`⊥`). -/
@[simp]
theorem cleanGraph_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] : cleanGraph R = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism `cleanGraph R ≃g cleanGraph S`. -/
@[expose] def cleanGraphIsoOfRingEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    cleanGraph R ≃g cleanGraph S where
  toFun x := (⟨e x.1.val, x.1.property.map e⟩, Units.map e.toMonoidHom x.2)
  invFun y := (⟨e.symm y.1.val, y.1.property.map e.symm⟩, Units.map e.symm.toMonoidHom y.2)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_rel_iff' {x y} := by
    let φ : {a : R // IsIdempotentElem a} × Rˣ → {b : S // IsIdempotentElem b} × Sˣ :=
      fun p ↦ (⟨e p.1.val, p.1.property.map e⟩, Units.map e.toMonoidHom p.2)
    change (cleanGraph S).Adj (φ x) (φ y) ↔ (cleanGraph R).Adj x y
    rw [cleanGraph_adj, cleanGraph_adj]
    refine and_congr ?_ (or_congr ?_ ?_)
    · constructor
      · exact fun hne hxy ↦ hne (congrArg φ hxy)
      · intro hne hxy
        apply hne
        refine Prod.ext (Subtype.ext (e.injective (congrArg (fun p ↦ p.1.val) hxy))) ?_
        exact Units.ext (e.injective (congrArg (fun p ↦ (p.2 : S)) hxy))
    · simp [φ, ← map_mul]
    · constructor
      · intro h
        apply Units.ext
        exact e.injective (by simpa [φ] using congrArg Units.val h)
      · intro h
        dsimp only [φ]
        rw [← map_mul, h, map_one]

/-- Forward evaluation of `SimpleGraph.cleanGraphIsoOfRingEquiv`. -/
@[simp]
theorem cleanGraphIsoOfRingEquiv_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (x : {e : R // IsIdempotentElem e} × Rˣ) :
    cleanGraphIsoOfRingEquiv e x = (⟨e x.1.val, x.1.property.map e⟩, Units.map e.toMonoidHom x.2) :=
  rfl

/-- Inverse evaluation of `SimpleGraph.cleanGraphIsoOfRingEquiv`. -/
@[simp]
theorem cleanGraphIsoOfRingEquiv_symm_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (y : {e : S // IsIdempotentElem e} × Sˣ) :
    (cleanGraphIsoOfRingEquiv e).symm y =
      (⟨e.symm y.1.val, y.1.property.map e.symm⟩, Units.map e.symm.toMonoidHom y.2) :=
  rfl

/-- The **nonzero-idempotent clean graph** $Cl_2(R)$ of an associative unital ring $R$: the induced
subgraph of `cleanGraph R` on vertices `(e, u)` with `e ≠ 0`. -/
@[expose] def cleanGraphTwo (R : Type*) [Ring R] :
    SimpleGraph ({e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) where
  Adj x y := x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦
    ⟨hne.symm, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩) (fun hu ↦ mul_eq_one_comm.mp hu)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.cleanGraphTwo`. -/
theorem cleanGraphTwo_def (R : Type*) [Ring R]
    (x y : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :
    (cleanGraphTwo R).Adj x y =
      (x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1)) :=
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.cleanGraphTwo R`. -/
@[simp, grind =]
theorem cleanGraphTwo_adj {R : Type*} [Ring R]
    {x y : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ} :
    (cleanGraphTwo R).Adj x y ↔
      x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1) :=
  Iff.rfl

/-- Two-sided unit characterization of adjacency in `SimpleGraph.cleanGraphTwo R`. -/
theorem cleanGraphTwo_adj_iff_mul_units {R : Type*} [Ring R]
    {x y : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ} :
    (cleanGraphTwo R).Adj x y ↔
      x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ (x.2 * y.2 = 1 ∧
        y.2 * x.2 = 1)) := by
  rw [cleanGraphTwo_adj]
  exact and_congr_right fun _ ↦ or_congr_right
    ⟨fun h ↦ ⟨h, mul_eq_one_comm.mp h⟩, fun h ↦ h.1⟩

/-- Simplified adjacency characterization in `SimpleGraph.cleanGraphTwo R` for commutative rings. -/
theorem cleanGraphTwo_adj_iff_comm {R : Type*} [CommRing R]
    {x y : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ} :
    (cleanGraphTwo R).Adj x y ↔ x ≠ y ∧ (x.1.val * y.1.val = 0 ∨ x.2 * y.2 = 1) := by
  rw [cleanGraphTwo_adj]
  exact and_congr_right fun _ ↦ or_congr_left ⟨fun h ↦ h.1, fun h ↦ ⟨h,
    mul_comm y.1.val x.1.val ▸ h⟩⟩

/-- Adjacency in `SimpleGraph.cleanGraphTwo R` is decidable when equality on `R` is decidable. -/
instance instDecidableRelCleanGraphTwoAdj (R : Type*) [Ring R] [DecidableEq R] :
    DecidableRel (cleanGraphTwo R).Adj :=
  fun x y ↦ decidable_of_iff
    (x ≠ y ∧ ((x.1.val * y.1.val = 0 ∧ y.1.val * x.1.val = 0) ∨ x.2 * y.2 = 1))
    cleanGraphTwo_adj.symm

/-- Canonical induced subgraph embedding `cleanGraphTwo R ↪g cleanGraph R` realizing $Cl_2(R)$ as
the subgraph of $Cl(R)$ induced by nonzero idempotents. -/
@[expose] def cleanGraphTwoEmbedding (R : Type*) [Ring R] : cleanGraphTwo R ↪g cleanGraph R where
  toFun x := (⟨x.1.val, x.1.property.1⟩, x.2)
  inj' x y h := by
    let φ : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ → {e : R // IsIdempotentElem e} × Rˣ :=
      fun p ↦ (⟨p.1.val, p.1.property.1⟩, p.2)
    change φ x = φ y at h
    exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.val) h)) (congrArg (fun p ↦ p.2) h)
  map_rel_iff' {x y} := by
    let φ : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ → {e : R // IsIdempotentElem e} × Rˣ :=
      fun p ↦ (⟨p.1.val, p.1.property.1⟩, p.2)
    change (cleanGraph R).Adj (φ x) (φ y) ↔ (cleanGraphTwo R).Adj x y
    rw [cleanGraph_adj, cleanGraphTwo_adj]
    refine and_congr ?_ Iff.rfl
    constructor
    · exact fun hne hxy ↦ hne (congrArg φ hxy)
    · intro hne hxy
      apply hne
      exact Prod.ext (Subtype.ext (congrArg (fun p ↦ p.1.val) hxy)) (congrArg (fun p ↦ p.2) hxy)

/-- Evaluation of `SimpleGraph.cleanGraphTwoEmbedding`. -/
@[simp]
theorem cleanGraphTwoEmbedding_apply (R : Type*) [Ring R]
    (x : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :
    cleanGraphTwoEmbedding R x = (⟨x.1.val, x.1.property.1⟩, x.2) :=
  rfl

/-- For any subsingleton ring `R`, `SimpleGraph.cleanGraphTwo R` is edgeless (`⊥`). -/
@[simp]
theorem cleanGraphTwo_of_subsingleton (R : Type*) [Ring R] [Subsingleton R] :
    cleanGraphTwo R = ⊥ := by
  ext x y
  simp [Subsingleton.elim x y]

/-- A ring isomorphism `e : R ≃+* S` induces `cleanGraphTwo R ≃g cleanGraphTwo S`. -/
@[expose] def cleanGraphTwoIsoOfRingEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) :
    cleanGraphTwo R ≃g cleanGraphTwo S where
  toFun x := (⟨e x.1.val, x.1.property.1.map e,
    fun h ↦ x.1.property.2 (e.injective (by simpa using h))⟩,
    Units.map e.toMonoidHom x.2)
  invFun y := (⟨e.symm y.1.val, y.1.property.1.map e.symm,
    fun h ↦ y.1.property.2 (e.symm.injective (by simpa using h))⟩, Units.map e.symm.toMonoidHom y.2)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_rel_iff' {x y} := by
    let φ : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ →
        {b : S // IsIdempotentElem b ∧ b ≠ 0} × Sˣ :=
      fun p ↦ (⟨e p.1.val, p.1.property.1.map e,
        fun h ↦ p.1.property.2 (e.injective (by simpa using h))⟩,
        Units.map e.toMonoidHom p.2)
    change (cleanGraphTwo S).Adj (φ x) (φ y) ↔ (cleanGraphTwo R).Adj x y
    rw [cleanGraphTwo_adj, cleanGraphTwo_adj]
    refine and_congr ?_ (or_congr ?_ ?_)
    · constructor
      · exact fun hne hxy ↦ hne (congrArg φ hxy)
      · intro hne hxy
        apply hne
        refine Prod.ext (Subtype.ext (e.injective (congrArg (fun p ↦ p.1.val) hxy))) ?_
        exact Units.ext (e.injective (congrArg (fun p ↦ (p.2 : S)) hxy))
    · simp [φ, ← map_mul]
    · constructor
      · intro h
        apply Units.ext
        exact e.injective (by simpa [φ] using congrArg Units.val h)
      · intro h
        dsimp only [φ]
        rw [← map_mul, h, map_one]

/-- Forward evaluation of `SimpleGraph.cleanGraphTwoIsoOfRingEquiv`. -/
@[simp]
theorem cleanGraphTwoIsoOfRingEquiv_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (x : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :
    cleanGraphTwoIsoOfRingEquiv e x =
      (⟨e x.1.val, x.1.property.1.map e, fun h ↦ x.1.property.2 (e.injective (by simpa using h))⟩,
        Units.map e.toMonoidHom x.2) :=
  rfl

/-- Inverse evaluation of `SimpleGraph.cleanGraphTwoIsoOfRingEquiv`. -/
@[simp]
theorem cleanGraphTwoIsoOfRingEquiv_symm_apply {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    (y : {e : S // IsIdempotentElem e ∧ e ≠ 0} × Sˣ) :
    (cleanGraphTwoIsoOfRingEquiv e).symm y =
      (⟨e.symm y.1.val, y.1.property.1.map e.symm,
        fun h ↦ y.1.property.2 (e.symm.injective (by simpa using h))⟩,
        Units.map e.symm.toMonoidHom y.2) :=
  rfl

/-- When the unit group `Rˣ` is a subsingleton (equivalently `Rˣ = {1}`), `cleanGraphTwo R` is a
complete graph (`⊤`). -/
theorem cleanGraphTwo_eq_top_of_subsingleton_units (R : Type*) [Ring R] [Subsingleton Rˣ] :
    cleanGraphTwo R = ⊤ := by
  ext x y
  simp only [cleanGraphTwo_adj, top_adj, and_iff_left_iff_imp]
  intro _
  right
  rw [Subsingleton.elim x.2 1, Subsingleton.elim y.2 1, one_mul]

end Defs

/-! ### 2. Connectivity and Diameter Bound for `cleanGraphTwo` -/

section Connectivity

private lemma idempotent_ne_one_sub {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e)
    (hne : e ≠ 1) : e ≠ 1 - e := by
  intro h
  have h2 : e + e = 1 := eq_sub_iff_add_eq.mp h
  have hmul : e * (e + e) = e * 1 := congrArg (e * ·) h2
  rw [mul_add, he.eq, mul_one, h2] at hmul
  exact hne hmul.symm

private lemma idempotent_one_sub_ne_zero {R : Type*} [Ring R] {e : R} (hne : e ≠ 1) :
    1 - e ≠ 0 :=
  sub_ne_zero.mpr hne.symm

private lemma idempotent_one_sub_ne_one {R : Type*} [Ring R] {e : R} (hne : e ≠ 0) :
    1 - e ≠ 1 :=
  fun h ↦ hne (sub_eq_self.mp h)

private lemma idempotent_mul_one_sub {R : Type*} [Ring R] {e : R} (he : IsIdempotentElem e) :
    e * (1 - e) = 0 := by
  rw [mul_sub, mul_one, he.eq, sub_self]

private lemma edist_cleanGraphTwo_le_three_of_nontrivial_idem {R : Type*} [Ring R]
    {g : R} (hg : IsIdempotentElem g) (hg0 : g ≠ 0) (hg1 : g ≠ 1)
    (x y : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :
    (cleanGraphTwo R).edist x y ≤ 3 := by
  by_cases hxy : x = y
  · simp [hxy]
  by_cases hadj : (cleanGraphTwo R).Adj x y
  · exact (edist_le hadj.toWalk).trans (by simp)
  rcases hx : x with ⟨⟨e, he, he0⟩, u⟩
  rcases hy : y with ⟨⟨f, hf, hf0⟩, v⟩
  rw [hx, hy] at hxy hadj
  by_cases he1 : e = 1 <;> by_cases hf1 : f = 1
  · let z₁ : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ := (⟨g, hg, hg0⟩, u⁻¹)
    let z₂ : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ :=
      (⟨1 - g, hg.one_sub, idempotent_one_sub_ne_zero hg1⟩, v⁻¹)
    have hadj1 : (cleanGraphTwo R).Adj (⟨e, he, he0⟩, u) z₁ := by
      refine ⟨fun h ↦ hg1 ?_, Or.inr (mul_inv_cancel u)⟩
      exact he1 ▸ (congrArg (fun p ↦ p.1.val) h).symm
    have hadj2 : (cleanGraphTwo R).Adj z₁ z₂ := by
      refine ⟨fun h ↦ idempotent_ne_one_sub hg hg1 ?_, Or.inl ?_⟩
      · exact congrArg (fun p ↦ p.1.val) h
      · exact ⟨idempotent_mul_one_sub hg, hg.one_sub_mul_self⟩
    have hadj3 : (cleanGraphTwo R).Adj z₂ (⟨f, hf, hf0⟩, v) := by
      refine ⟨fun h ↦ idempotent_one_sub_ne_one hg0 ?_, Or.inr (inv_mul_cancel v)⟩
      exact (congrArg (fun p ↦ p.1.val) h).trans hf1
    exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 (Walk.cons hadj3 .nil)))).trans
      (by simp)
  · let z : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ :=
      (⟨1 - f, hf.one_sub, idempotent_one_sub_ne_zero hf1⟩, u⁻¹)
    have hadj1 : (cleanGraphTwo R).Adj (⟨e, he, he0⟩, u) z := by
      refine ⟨fun h ↦ idempotent_one_sub_ne_one hf0 ?_, Or.inr (mul_inv_cancel u)⟩
      exact (congrArg (fun p ↦ p.1.val) h).symm.trans he1
    have hadj2 : (cleanGraphTwo R).Adj z (⟨f, hf, hf0⟩, v) := by
      refine ⟨fun h ↦ idempotent_ne_one_sub hf hf1 ?_, Or.inl ?_⟩
      · exact (congrArg (fun p ↦ p.1.val) h).symm
      · exact ⟨hf.one_sub_mul_self, idempotent_mul_one_sub hf⟩
    exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans <| by
      simp only [Walk.length_cons, Walk.length_nil]
      decide
  · let z : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ :=
      (⟨1 - e, he.one_sub, idempotent_one_sub_ne_zero he1⟩, v⁻¹)
    have hadj1 : (cleanGraphTwo R).Adj (⟨e, he, he0⟩, u) z := by
      refine ⟨fun h ↦ idempotent_ne_one_sub he he1 ?_, Or.inl ?_⟩
      · exact congrArg (fun p ↦ p.1.val) h
      · exact ⟨idempotent_mul_one_sub he, he.one_sub_mul_self⟩
    have hadj2 : (cleanGraphTwo R).Adj z (⟨f, hf, hf0⟩, v) := by
      refine ⟨fun h ↦ idempotent_one_sub_ne_one he0 ?_, Or.inr (inv_mul_cancel v)⟩
      exact (congrArg (fun p ↦ p.1.val) h).trans hf1
    exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans <| by
      simp only [Walk.length_cons, Walk.length_nil]
      decide
  · let z : {a : R // IsIdempotentElem a ∧ a ≠ 0} × Rˣ :=
      (⟨1 - e, he.one_sub, idempotent_one_sub_ne_zero he1⟩, v⁻¹)
    have hadj1 : (cleanGraphTwo R).Adj (⟨e, he, he0⟩, u) z := by
      refine ⟨fun h ↦ idempotent_ne_one_sub he he1 ?_, Or.inl ?_⟩
      · exact congrArg (fun p ↦ p.1.val) h
      · exact ⟨idempotent_mul_one_sub he, he.one_sub_mul_self⟩
    have hadj2 : (cleanGraphTwo R).Adj z (⟨f, hf, hf0⟩, v) := by
      refine ⟨fun h ↦ hadj ?_, Or.inr (inv_mul_cancel v)⟩
      have h1e : 1 - e = f := congrArg (fun p ↦ p.1.val) h
      refine ⟨hxy, Or.inl ⟨?_, ?_⟩⟩
      · exact (congrArg (e * ·) h1e.symm).trans (idempotent_mul_one_sub he)
      · exact (congrArg (· * e) h1e.symm).trans he.one_sub_mul_self
    exact (edist_le (Walk.cons hadj1 (Walk.cons hadj2 .nil))).trans <| by
      simp only [Walk.length_cons, Walk.length_nil]
      decide

/-- **Habibi--Yetkin Çelikel--Abdioğlu (2021), sufficiency**: if an associative unital ring `R`
possesses a nontrivial idempotent `g ∉ {0, 1}`, then `cleanGraphTwo R` is connected. -/
theorem connected_cleanGraphTwo_of_exists_nontrivial_idempotent {R : Type*} [Ring R]
    (hex : ∃ g : R, IsIdempotentElem g ∧ g ≠ 0 ∧ g ≠ 1) :
    (cleanGraphTwo R).Connected := by
  obtain ⟨g, hg, hg0, hg1⟩ := hex
  have _ : Nonempty ({e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :=
    ⟨(⟨g, hg, hg0⟩, 1)⟩
  refine ⟨fun x y ↦ reachable_of_edist_ne_top ?_⟩
  exact ne_top_of_le_ne_top (by decide)
    (edist_cleanGraphTwo_le_three_of_nontrivial_idem hg hg0 hg1 x y)

/-- **Habibi--Yetkin Çelikel--Abdioğlu (2021), diameter bound**: if `R` has a nontrivial
idempotent, then `(cleanGraphTwo R).ediam ≤ 3`. -/
theorem ediam_cleanGraphTwo_le_three_of_exists_nontrivial_idempotent {R : Type*} [Ring R]
    (hex : ∃ g : R, IsIdempotentElem g ∧ g ≠ 0 ∧ g ≠ 1) :
    (cleanGraphTwo R).ediam ≤ 3 := by
  obtain ⟨g, hg, hg0, hg1⟩ := hex
  exact ediam_le_of_edist_le (edist_cleanGraphTwo_le_three_of_nontrivial_idem hg hg0 hg1)

private lemma exists_adj_of_reachable_ne {V : Type*} {G : SimpleGraph V} {a b : V}
    (hne : a ≠ b) (hr : G.Reachable a b) : ∃ c, G.Adj a c := by
  obtain ⟨w⟩ := hr
  cases w with
  | nil => exact absurd rfl hne
  | cons hadj _ => exact ⟨_, hadj⟩

/-- If `R` has no nontrivial idempotents (`∀ e, IsIdempotentElem e → e = 0 ∨ e = 1`), then
`cleanGraphTwo R` is disconnected whenever `Nontrivial Rˣ`. -/
theorem not_connected_cleanGraphTwo_of_forall_idempotent_eq_zero_or_one {R : Type*} [Ring R]
    [Nontrivial Rˣ] (hno : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ¬ (cleanGraphTwo R).Connected := by
  intro hconn
  obtain ⟨u, hu1⟩ := exists_ne (1 : Rˣ)
  have _ : Nontrivial R := nontrivial_of_ne (u : R) ((1 : Rˣ) : R) (fun h ↦ hu1 (Units.ext h))
  let v₀ : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ := (⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)
  let v₁ : {e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ := (⟨1, IsIdempotentElem.one, one_ne_zero⟩, u)
  have hvne : v₀ ≠ v₁ := fun h ↦ hu1 (congrArg Prod.snd h).symm
  obtain ⟨b, hadj⟩ := exists_adj_of_reachable_ne hvne (hconn v₀ v₁)
  rcases hadj with ⟨hne, ⟨h0, _⟩ | hunit⟩
  · have hb1 : b.1.val = 1 := (hno b.1.val b.1.property.1).resolve_left b.1.property.2
    rw [show v₀.1.val = 1 from rfl, hb1, mul_one] at h0
    exact one_ne_zero h0
  · rw [show v₀.2 = 1 from rfl, one_mul] at hunit
    apply hne
    ext1
    · exact Subtype.ext ((hno b.1.val b.1.property.1).resolve_left b.1.property.2).symm
    · exact hunit.symm

/-- **Exact connectivity characterization for `cleanGraphTwo R`**: for any nontrivial associative
unital ring `R`, `cleanGraphTwo R` is connected if and only if either `R` has a nontrivial
idempotent or `Rˣ` is a subsingleton. -/
theorem connected_cleanGraphTwo_iff (R : Type*) [Ring R] [Nontrivial R] :
    (cleanGraphTwo R).Connected ↔
      (∃ g : R, IsIdempotentElem g ∧ g ≠ 0 ∧ g ≠ 1) ∨ Subsingleton Rˣ := by
  constructor
  · intro hconn
    by_cases hex : ∃ g : R, IsIdempotentElem g ∧ g ≠ 0 ∧ g ≠ 1
    · exact Or.inl hex
    · right
      by_contra hnot
      rw [not_subsingleton_iff_nontrivial] at hnot
      push Not at hex
      have hno : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := by
        intro e he
        by_cases he0 : e = 0
        · exact Or.inl he0
        · exact Or.inr (hex e he he0)
      exact not_connected_cleanGraphTwo_of_forall_idempotent_eq_zero_or_one hno hconn
  · rintro (hex | hsub)
    · exact connected_cleanGraphTwo_of_exists_nontrivial_idempotent hex
    · have _ : Nonempty ({e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) :=
        ⟨(⟨1, IsIdempotentElem.one, one_ne_zero⟩, 1)⟩
      rw [cleanGraphTwo_eq_top_of_subsingleton_units R]
      exact SimpleGraph.connected_top

/-- Whenever `cleanGraphTwo R` is connected for an associative unital ring `R`, its extended
diameter satisfies `(cleanGraphTwo R).ediam ≤ 3`. -/
theorem ediam_cleanGraphTwo_le_three_of_connected (R : Type*) [Ring R]
    (hconn : (cleanGraphTwo R).Connected) : (cleanGraphTwo R).ediam ≤ 3 := by
  have _ : Nonempty ({e : R // IsIdempotentElem e ∧ e ≠ 0} × Rˣ) := hconn.nonempty
  have hnt : Nontrivial R := nontrivial_of_ne 1 0 <| by
    obtain ⟨⟨⟨e, _, he0⟩, _⟩⟩ := hconn.nonempty
    intro h10
    apply he0
    calc e = e * 1 := (mul_one e).symm
      _ = e * 0 := congrArg (e * ·) h10
      _ = 0 := mul_zero e
  rcases (connected_cleanGraphTwo_iff R).mp hconn with hex | hsub
  · exact ediam_cleanGraphTwo_le_three_of_exists_nontrivial_idempotent hex
  · rw [cleanGraphTwo_eq_top_of_subsingleton_units R]
    refine ediam_le_of_edist_le fun u v ↦ ?_
    by_cases huv : u = v
    · simp [huv]
    · exact (edist_le (by rw [top_adj]; exact huv : (⊤ : SimpleGraph _).Adj u v).toWalk).trans
        (by simp)

/-- Whenever `cleanGraphTwo R` is connected for an associative unital ring `R`, its diameter
satisfies `(cleanGraphTwo R).diam ≤ 3`. -/
theorem diam_cleanGraphTwo_le_three_of_connected (R : Type*) [Ring R]
    (hconn : (cleanGraphTwo R).Connected) : (cleanGraphTwo R).diam ≤ 3 := by
  rw [diam]
  have hle := ediam_cleanGraphTwo_le_three_of_connected R hconn
  exact ENat.toNat_le_of_le_natCast hle

end Connectivity

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- In `ZMod 2`, `cleanGraphTwo (ZMod 2)` is connected (having a single vertex `(1, 1)`) even though
`ZMod 2` has no nontrivial idempotents. -/
theorem connected_cleanGraphTwo_zmod_two : (cleanGraphTwo (ZMod 2)).Connected := by
  refine (connected_cleanGraphTwo_iff (ZMod 2)).mpr (Or.inr ⟨fun u v ↦ Units.ext ?_⟩)
  fin_cases u
  fin_cases v
  rfl

/-- The clean graph `cleanGraphTwo (ZMod 2)` has diameter `0`. -/
theorem diam_cleanGraphTwo_zmod_two : (cleanGraphTwo (ZMod 2)).diam = 0 := by
  have hne1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have hsub : Subsingleton ({e : ZMod 2 // IsIdempotentElem e ∧ e ≠ 0} × (ZMod 2)ˣ) := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨⟨a, _, ha0⟩, u⟩
    rcases y with ⟨⟨b, _, hb0⟩, v⟩
    have ha1 := hne1 a ha0
    have hb1 := hne1 b hb0
    subst ha1 hb1
    refine Prod.ext rfl (Units.ext ?_)
    fin_cases u
    fin_cases v
    rfl
  simpa using Or.inr hsub

/-- In `ZMod 3`, `cleanGraphTwo (ZMod 3)` is disconnected (`ZMod 3` is a field with `2` units). -/
theorem not_connected_cleanGraphTwo_zmod_three : ¬ (cleanGraphTwo (ZMod 3)).Connected := by
  have _ : Nontrivial (ZMod 3)ˣ := nontrivial_of_ne 1 (-1) (by decide)
  refine not_connected_cleanGraphTwo_of_forall_idempotent_eq_zero_or_one fun e he ↦ ?_
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have h2 : (2 : ZMod 3) * 2 = 2 := he.eq
    exact absurd h2 (by decide)

/-- In `ZMod 6`, `3` and `4` are nontrivial idempotents, so `cleanGraphTwo (ZMod 6)` is connected.
-/
theorem connected_cleanGraphTwo_zmod_six : (cleanGraphTwo (ZMod 6)).Connected :=
  connected_cleanGraphTwo_of_exists_nontrivial_idempotent
    ⟨(3 : ZMod 6), show (3 : ZMod 6) * 3 = 3 by decide, by decide, by decide⟩

/-- Sharpness witness for the diameter bound: `cleanGraphTwo (ZMod 6)` has diameter `3`. -/
theorem diam_cleanGraphTwo_zmod_six : (cleanGraphTwo (ZMod 6)).diam = 3 := by
  have hle : (cleanGraphTwo (ZMod 6)).diam ≤ 3 :=
    diam_cleanGraphTwo_le_three_of_connected (ZMod 6) connected_cleanGraphTwo_zmod_six
  let u₁ : {e : ZMod 6 // IsIdempotentElem e ∧ e ≠ 0} × (ZMod 6)ˣ :=
    (⟨1, IsIdempotentElem.one, by decide⟩, 1)
  let u₂ : {e : ZMod 6 // IsIdempotentElem e ∧ e ≠ 0} × (ZMod 6)ˣ :=
    (⟨1, IsIdempotentElem.one, by decide⟩, -1)
  have hed : 2 < (cleanGraphTwo (ZMod 6)).edist u₁ u₂ := by
    rw [two_lt_edist_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : (1 : ZMod 6) = -1 := congrArg (fun p ↦ (p.2 : ZMod 6)) h
      exact absurd h1 (by decide)
    · rw [cleanGraphTwo_adj]
      rintro ⟨_, ⟨h0, _⟩ | h1⟩
      · exact absurd h0 (by decide)
      · exact absurd (congrArg Units.val h1) (by decide)
    · ext z
      simp only [mem_commonNeighbors, cleanGraphTwo_adj, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, ⟨h01, _⟩ | hw1⟩, ⟨_, ⟨h02, _⟩ | hw2⟩⟩
      · rw [show u₁.1.val = 1 from rfl, one_mul] at h01
        exact z.1.property.2 h01
      · rw [show u₁.1.val = 1 from rfl, one_mul] at h01
        exact z.1.property.2 h01
      · rw [show u₂.1.val = 1 from rfl, one_mul] at h02
        exact z.1.property.2 h02
      · have h1w : (1 : (ZMod 6)ˣ) * z.2 = (-1 : (ZMod 6)ˣ) * z.2 := hw1.trans hw2.symm
        have h1 : (1 : ZMod 6) = -1 := congrArg Units.val (mul_right_cancel h1w)
        exact absurd h1 (by decide)
  have h3 : (3 : ℕ∞) ≤ (cleanGraphTwo (ZMod 6)).edist u₁ u₂ := Order.add_one_le_of_lt hed
  have hediam3 : (cleanGraphTwo (ZMod 6)).ediam = 3 :=
    le_antisymm (ediam_cleanGraphTwo_le_three_of_connected (ZMod 6)
      connected_cleanGraphTwo_zmod_six) (h3.trans edist_le_ediam)
  rw [diam, hediam3]
  rfl

end Witnesses

end SimpleGraph
