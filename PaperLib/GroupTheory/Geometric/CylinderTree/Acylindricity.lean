module

public import PaperLib.GroupTheory.Geometric.CylinderTree.Tree
public import TauCeti.GroupTheory.GTree.Line

import Mathlib.GroupTheory.Torsion

/-!
# The Guirardel–Levitt `G`-Tree of Cylinders, Two-Acylindricity, and Witnesses

Assembling the bipartite Serre tree `T.cylinderSerreGraph` and its inversion-free `G`-action
`T.cylinderGraphAut` yields the Guirardel–Levitt `G`-tree of cylinders `T.cylinderGTree`. Its
vertex stabilizers recover junction-vertex stabilizers in `T` and cylinder stabilizers
(commensurators), while dart stabilizers are their intersections `G_v ⊓ G_Y`.

When every subgroup `A ∈ 𝒜` has finite relative index in its commensurator, distinct cylinder
stabilizers have finite intersection in `G` and every reduced dart path of length at least `3` in
`T.cylinderGTree` has finite pointwise stabilizer—trivial when `G` is torsion-free, establishing
`2`-acylindricity. The module also provides the trivial-action segment `G`-tree `GTree.segment`
and `[Nontrivial]` positive and negative witnesses on `Multiplicative ℤ` and
`Multiplicative ℤ × Multiplicative ℤ`.

## Main declarations

* `TauCeti.GTree.cylinderGTree`, `TauCeti.GTree.inlCylinderGTree`,
  `TauCeti.GTree.inrCylinderGTree`, `TauCeti.GTree.cylinderGTree_stabilizer_inl`,
  `TauCeti.GTree.cylinderGTree_stabilizer_inr`, `TauCeti.GTree.cylinderGTree_stabilizer_dart`:
  the Guirardel–Levitt `G`-tree of cylinders and its vertex and dart stabilizer formulas.
* `TauCeti.GTree.finite_stabilizer_cylinder_inf_of_ne`,
  `TauCeti.GTree.exists_ne_cylinder_of_three_le_length`,
  `TauCeti.GTree.finite_iInf_stabilizer_darts_of_three_le_length`,
  `TauCeti.GTree.iInf_stabilizer_darts_eq_bot_of_three_le_length`:
  finiteness of intersections of distinct cylinder stabilizers and two-acylindricity of
  `T.cylinderGTree`.
* `TauCeti.GTree.segment`, `TauCeti.GTree.line_stabilizer_cylinder`,
  `Subgroup.isAdmissibleCylinderFamily_ne_bot_multiplicative_int`,
  `Subgroup.isFiniteRelIndex_commensurator_ne_bot_multiplicative_int`,
  `Subgroup.not_isAdmissibleCylinderFamily_infinite_prod_multiplicative_int`,
  `TauCeti.GTree.exists_nontrivial_cylinderGTree_multiplicative_int`:
  the segment `G`-tree and domain-authentic `[Nontrivial]` witnesses.
-/

public section

open scoped Pointwise

universe u v w

namespace Subgroup

section Group

variable {G : Type*} [Group G]

private lemma finite_of_le_finite {H L : Subgroup G} [Finite L] (h : H ≤ L) : Finite H :=
  Finite.of_injective (inclusion h) (inclusion_injective h)

private lemma eq_bot_of_finite_of_isMulTorsionFree [IsMulTorsionFree G]
    (H : Subgroup G) [Finite H] : H = ⊥ := by
  refine eq_bot_iff.mpr fun g hg ↦ mem_bot.mpr ?_
  have hfinOrd : IsOfFinOrder (⟨g, hg⟩ : H) := isMulTorsion_of_finite (⟨g, hg⟩ : H)
  have hfinOrdG : IsOfFinOrder g := Submonoid.isOfFinOrder_coe.mpr hfinOrd
  exact hfinOrdG.eq_one'

end Group

end Subgroup

namespace TauCeti

namespace GTree

open SerreGraph _root_.MulAction

section CylinderGTree

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

variable (T) in
/-- The **Guirardel–Levitt `G`-tree of cylinders** `T_c` associated to an inversion-free `G`-tree
`T` with nonempty dart set whose dart stabilizers belong to an admissible cylinder family `𝒜`. -/
@[expose] noncomputable def cylinderGTree [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) :
    GTree.{max u v, max u v} G where
  toSerreGraph := cylinderSerreGraph T
  isTree := cylinderSerreGraph_isTree h𝒜 hT
  action := cylinderGraphAut T
  action_smul_ne_rev := cylinderGraphAut_smul_ne_rev

/-- Embedding of a junction vertex into the vertex set of `T.cylinderGTree h𝒜 hT`. -/
def inlCylinderGTree [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (v : JunctionVertex T) :
    (T.cylinderGTree h𝒜 hT).V :=
  Sum.inl v

/-- Embedding of a cylinder into the vertex set of `T.cylinderGTree h𝒜 hT`. -/
def inrCylinderGTree [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (Y : Cylinder T) :
    (T.cylinderGTree h𝒜 hT).V :=
  Sum.inr Y

/-- Equivariance of `inlCylinderGTree` under the `G`-action. -/
@[simp, grind =]
theorem cylinderGTree_smul_inl [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (g : G) (v : JunctionVertex T) :
    g • T.inlCylinderGTree h𝒜 hT v = T.inlCylinderGTree h𝒜 hT (g • v) :=
  cylinderGraphAut_equivV_inl g v

/-- Equivariance of `inrCylinderGTree` under the `G`-action. -/
@[simp, grind =]
theorem cylinderGTree_smul_inr [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (g : G) (Y : Cylinder T) :
    g • T.inrCylinderGTree h𝒜 hT Y = T.inrCylinderGTree h𝒜 hT (g • Y) :=
  cylinderGraphAut_equivV_inr g Y

/-- The stabilizer in `G` of a junction vertex in `cylinderGTree` equals its stabilizer in `T`. -/
@[simp, grind =]
theorem cylinderGTree_stabilizer_inl [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (v : JunctionVertex T) :
    stabilizer G (T.inlCylinderGTree h𝒜 hT v) = stabilizer G v.val := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, cylinderGTree_smul_inl]
  exact ⟨fun h ↦ congrArg Subtype.val (Sum.inl.inj h),
    fun h ↦ congrArg (T.inlCylinderGTree h𝒜 hT) (Subtype.ext h)⟩

/-- The stabilizer in `G` of a cylinder vertex in `cylinderGTree` equals `stabilizer G Y`. -/
@[simp, grind =]
theorem cylinderGTree_stabilizer_inr [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (Y : Cylinder T) :
    stabilizer G (T.inrCylinderGTree h𝒜 hT Y) = stabilizer G Y := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, cylinderGTree_smul_inr]
  exact ⟨fun h ↦ Sum.inr.inj h, congrArg (T.inrCylinderGTree h𝒜 hT)⟩

/-- The stabilizer in `G` of a directed dart `(v, Y, b)` in the tree of cylinders equals the
intersection `G_v ⊓ G_Y` of the vertex stabilizer in `T` and the cylinder stabilizer. -/
@[simp, grind =]
theorem cylinderGTree_stabilizer_dart [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (d : (T.cylinderGTree h𝒜 hT).E) :
    stabilizer G d = stabilizer G d.1.val ⊓ stabilizer G d.2.1.val := by
  let d' : (cylinderSerreGraph T).E := d
  ext g
  rw [mem_stabilizer_iff, Subgroup.mem_inf, mem_stabilizer_iff, mem_stabilizer_iff,
    smul_dart_def, Aut.smul_dart_def]
  change (T.cylinderGraphAut g).equivE d' = d' ↔
      g • d'.1.val = d'.1.val ∧ g • d'.2.1.val = d'.2.1.val
  rw [cylinderGraphAut_equivE, cylinderDartEquiv_apply]
  constructor
  · intro h
    have hv' : g • d'.1 = d'.1 := congrArg Sigma.fst h
    have hY' : g • d'.2.1.val = d'.2.1.val :=
        congrArg (fun x : (cylinderSerreGraph T).E ↦ x.2.1.val) h
    exact ⟨congrArg Subtype.val hv', hY'⟩
  · rintro ⟨hv', hY'⟩
    exact cylinderDart_ext (Subtype.ext hv') hY' rfl

/-! ### Finiteness of cylinder stabilizer intersections and two-acylindricity -/

/-- If every subgroup `A ∈ 𝒜` has finite relative index in its commensurator, then the stabilizers
in `G` of any two distinct cylinders of `T` have finite intersection. -/
theorem finite_stabilizer_cylinder_inf_of_ne {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜)
    (hcomm : ∀ A ∈ 𝒜, A.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A))
    {Y₁ Y₂ : Cylinder T} (hY : Y₁ ≠ Y₂) :
    Finite ↥(stabilizer G Y₁ ⊓ stabilizer G Y₂) := by
  obtain ⟨e₁, rfl⟩ := T.toCylinder_surjective Y₁
  obtain ⟨e₂, rfl⟩ := T.toCylinder_surjective Y₂
  rw [stabilizer_toCylinder, stabilizer_toCylinder]
  let A₁ := stabilizer G e₁
  let A₂ := stabilizer G e₂
  let K := Subgroup.Commensurable.commensurator A₁ ⊓ Subgroup.Commensurable.commensurator A₂
  have : A₁.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A₁) := hcomm A₁ (hT e₁)
  have : A₂.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A₂) := hcomm A₂ (hT e₂)
  have hK₁ : A₁.IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_of_le_right A₁ inf_le_left
  have hK₂ : A₂.IsFiniteRelIndex K := Subgroup.isFiniteRelIndex_of_le_right A₂ inf_le_right
  have hK₁₂ : (A₁ ⊓ A₂).IsFiniteRelIndex K := hK₁.inf hK₂
  have hfi : ((A₁ ⊓ A₂).subgroupOf K).FiniteIndex :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mp hK₁₂
  have : Finite ↥(A₁ ⊓ A₂) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    exact hY (toCylinder_eq_iff.mpr
      (h𝒜.commensurable_of_infinite_inf (hT e₁) (hT e₂) hinf))
  let ι : ↥((A₁ ⊓ A₂).subgroupOf K) → ↥(A₁ ⊓ A₂) := fun x ↦ ⟨x.val.val, x.property⟩
  have hfinSub : Finite ↥((A₁ ⊓ A₂).subgroupOf K) :=
    Finite.of_injective ι fun x y hxy ↦ by
      have hval : x.val.val = y.val.val := congrArg (fun z : ↥(A₁ ⊓ A₂) ↦ z.val) hxy
      exact Subtype.ext (Subtype.ext hval)
  exact (Subgroup.finite_iff_finite_and_finiteIndex ((A₁ ⊓ A₂).subgroupOf K)).mpr ⟨hfinSub, hfi⟩

/-- Every reduced path of length at least `3` in `cylinderSerreGraph T` traverses darts incident to
two distinct cylinders. -/
theorem exists_ne_cylinder_of_three_le_length {a b : (cylinderSerreGraph T).V}
    {p : (cylinderSerreGraph T).Path a b}
    (hp : Path.IsReduced (cylinderSerreGraph T) p) (hlen : 3 ≤ p.length) :
    ∃ d₁ ∈ Path.darts (cylinderSerreGraph T) p,
      ∃ d₂ ∈ Path.darts (cylinderSerreGraph T) p, d₁.2.1.val ≠ d₂.2.1.val := by
  cases p with
  | nil => simp at hlen
  | @cons x₃ _ p₁ d₃ =>
    cases p₁ with
    | nil => simp at hlen
    | @cons x₂ _ p₂ d₂ =>
      cases p₂ with
      | nil => simp at hlen
      | @cons x₁ _ p₃ d₁ =>
        have hp₁ : Path.IsReduced (cylinderSerreGraph T) ((p₃.cons d₁).cons d₂) :=
          hp.of_cons (cylinderSerreGraph T)
        have hne₂₃ : d₃.val ≠ (cylinderSerreGraph T).rev d₂.val :=
          ((Path.isReduced_cons_cons (cylinderSerreGraph T) (p₃.cons d₁) d₂ d₃).mp hp).2
        have hne₁₂ : d₂.val ≠ (cylinderSerreGraph T).rev d₁.val :=
          ((Path.isReduced_cons_cons (cylinderSerreGraph T) p₃ d₁ d₂).mp hp₁).2
        have hd₁_mem : d₁.val ∈ Path.darts (cylinderSerreGraph T)
            (((p₃.cons d₁).cons d₂).cons d₃) :=
          by simp [Path.darts_cons]
        have hd₂_mem : d₂.val ∈ Path.darts (cylinderSerreGraph T)
            (((p₃.cons d₁).cons d₂).cons d₃) :=
          by simp [Path.darts_cons]
        have hd₃_mem : d₃.val ∈ Path.darts (cylinderSerreGraph T)
            (((p₃.cons d₁).cons d₂).cons d₃) :=
          by simp [Path.darts_cons]
        cases hdir₂ : d₂.val.2.2 with
        | false =>
          have hsrc₂' : x₂ = (Sum.inl d₂.val.1 : (cylinderSerreGraph T).V) := by
            simpa [cylinderSerreGraph_src, hdir₂] using d₂.property.1.symm
          have htgt₁' : (cylinderSerreGraph T).tgt d₁.val = Sum.inl d₂.val.1 :=
            d₁.property.2.trans hsrc₂'
          cases hdir₁ : d₁.val.2.2 with
          | false =>
            simp only [cylinderSerreGraph_tgt, hdir₁, Bool.false_eq_true, ↓reduceIte] at htgt₁'
            cases htgt₁'
          | true =>
            rw [cylinderSerreGraph_tgt, hdir₁] at htgt₁'
            have hv₁₂ : d₁.val.1 = d₂.val.1 := Sum.inl.inj htgt₁'
            have hYne : d₁.val.2.1.val ≠ d₂.val.2.1.val := by
              intro hYeq
              apply hne₁₂
              exact cylinderDart_ext hv₁₂.symm hYeq.symm
                (by rw [cylinderSerreGraph_rev, hdir₁, hdir₂]; rfl)
            exact ⟨d₁.val, hd₁_mem, d₂.val, hd₂_mem, hYne⟩
        | true =>
          have htgt₂' : x₃ = (Sum.inl d₂.val.1 : (cylinderSerreGraph T).V) := by
            simpa [cylinderSerreGraph_tgt, hdir₂] using d₂.property.2.symm
          have hsrc₃' : (cylinderSerreGraph T).src d₃.val = Sum.inl d₂.val.1 :=
            d₃.property.1.trans htgt₂'
          cases hdir₃ : d₃.val.2.2 with
          | true =>
            simp only [cylinderSerreGraph_src, hdir₃, ↓reduceIte] at hsrc₃'
            cases hsrc₃'
          | false =>
            rw [cylinderSerreGraph_src, hdir₃] at hsrc₃'
            have hv₃₂ : d₃.val.1 = d₂.val.1 := Sum.inl.inj hsrc₃'
            have hYne : d₂.val.2.1.val ≠ d₃.val.2.1.val := by
              intro hYeq
              apply hne₂₃
              exact cylinderDart_ext hv₃₂ hYeq.symm
                (by rw [cylinderSerreGraph_rev, hdir₂, hdir₃]; rfl)
            exact ⟨d₂.val, hd₂_mem, d₃.val, hd₃_mem, hYne⟩

/-- **Two-Acylindricity (Finite Stabilizers)**: when every `A ∈ 𝒜` has finite relative index in its
commensurator, the pointwise dart stabilizer in `G` of every reduced path of length at least `3` in
`T.cylinderGTree h𝒜 hT` is finite. -/
theorem finite_iInf_stabilizer_darts_of_three_le_length [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜)
    (hcomm : ∀ A ∈ 𝒜, A.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A))
    {a b : (T.cylinderGTree h𝒜 hT).V} {p : (T.cylinderGTree h𝒜 hT).Path a b}
    (hp : Path.IsReduced (T.cylinderGTree h𝒜 hT).toSerreGraph p) (hlen : 3 ≤ p.length) :
    Finite
      ↥(sInf (stabilizer G '' {d | d ∈ Path.darts (T.cylinderGTree h𝒜 hT).toSerreGraph p})) := by
  let L : List (T.cylinderGTree h𝒜 hT).E := Path.darts (T.cylinderGTree h𝒜 hT).toSerreGraph p
  obtain ⟨d₁, hd₁, d₂, hd₂, hYne⟩ :
      ∃ d₁ ∈ L, ∃ d₂ ∈ L, d₁.2.1.val ≠ d₂.2.1.val :=
    exists_ne_cylinder_of_three_le_length (T := T) hp hlen
  have : Finite ↥(stabilizer G d₁.2.1.val ⊓ stabilizer G d₂.2.1.val) :=
    finite_stabilizer_cylinder_inf_of_ne h𝒜 hT hcomm hYne
  refine Subgroup.finite_of_le_finite (L := stabilizer G d₁.2.1.val ⊓ stabilizer G d₂.2.1.val) ?_
  intro g hg
  rw [Subgroup.mem_sInf] at hg
  refine ⟨?_, ?_⟩
  · have hg₁ : g ∈ stabilizer G d₁ := hg (stabilizer G d₁) ⟨d₁, hd₁, rfl⟩
    exact ((cylinderGTree_stabilizer_dart h𝒜 hT d₁ ▸ hg₁ :
      g ∈ stabilizer G d₁.1.val ⊓ stabilizer G d₁.2.1.val)).2
  · have hg₂ : g ∈ stabilizer G d₂ := hg (stabilizer G d₂) ⟨d₂, hd₂, rfl⟩
    exact ((cylinderGTree_stabilizer_dart h𝒜 hT d₂ ▸ hg₂ :
      g ∈ stabilizer G d₂.1.val ⊓ stabilizer G d₂.2.1.val)).2

/-- **Two-Acylindricity (Torsion-Free Case)**: when `G` is torsion-free and every `A ∈ 𝒜` has finite
relative index in its commensurator, the pointwise dart stabilizer in `G` of every reduced path of
length at least `3` in `T.cylinderGTree h𝒜 hT` is trivial (`⊥`). -/
theorem iInf_stabilizer_darts_eq_bot_of_three_le_length [IsMulTorsionFree G] [Nonempty T.E]
    {𝒜 : Set (Subgroup G)} (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜)
    (hcomm : ∀ A ∈ 𝒜, A.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A))
    {a b : (T.cylinderGTree h𝒜 hT).V} {p : (T.cylinderGTree h𝒜 hT).Path a b}
    (hp : Path.IsReduced (T.cylinderGTree h𝒜 hT).toSerreGraph p) (hlen : 3 ≤ p.length) :
    sInf (stabilizer G '' {d | d ∈ Path.darts (T.cylinderGTree h𝒜 hT).toSerreGraph p}) = ⊥ := by
  have := finite_iInf_stabilizer_darts_of_three_le_length h𝒜 hT hcomm hp hlen
  exact Subgroup.eq_bot_of_finite_of_isMulTorsionFree _

end CylinderGTree

/-! ### The segment `G`-tree and domain-authentic non-vacuity witnesses -/

section SegmentAndWitnesses

/-- The two-vertex segment equipped with the trivial `G`-action, providing a canonical one-edge
`G`-tree with nonempty dart set and full-group dart stabilizers. -/
def segment (G : Type w) [Group G] : GTree.{0, 0} G where
  toSerreGraph := SerreGraph.segment
  isTree := SerreGraph.segment_isTree
  action := 1
  action_smul_ne_rev _ e := (SerreGraph.segment.rev_ne e).symm

/-- The segment `G`-tree has a nonempty dart set. -/
instance instNonemptySegmentDart (G : Type w) [Group G] : Nonempty (segment G).E :=
  ⟨true⟩

/-- The segment `G`-tree has two distinct vertices. -/
instance instNontrivialSegmentVertex (G : Type w) [Group G] : Nontrivial (segment G).V :=
  ⟨true, false, Bool.noConfusion⟩

/-- The group `G` acts trivially on vertices of `segment G`. -/
@[simp, grind =]
theorem segment_smul_vertex {G : Type w} [Group G] (g : G) (v : (segment G).V) :
    g • v = v := by
  rfl

/-- The group `G` acts trivially on darts of `segment G`. -/
@[simp, grind =]
theorem segment_smul_dart {G : Type w} [Group G] (g : G) (e : (segment G).E) :
    g • e = e := by
  rfl

/-- Every dart of `segment G` has full stabilizer `⊤`. -/
@[simp, grind =]
theorem segment_stabilizer_dart {G : Type w} [Group G] (e : (segment G).E) :
    stabilizer G e = ⊤ := by
  ext g
  simp [mem_stabilizer_iff]

/-- On `TauCeti.GTree.line`, although `Multiplicative ℤ` acts freely on darts, every translation
preserves the unique cylinder `line.toCylinder e` because `commensurator ⊥ = ⊤`. -/
theorem line_stabilizer_cylinder (e : line.E) :
    stabilizer (Multiplicative ℤ) (line.toCylinder e) = ⊤ := by
  rw [stabilizer_toCylinder, line_stabilizer_dart]
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rw [Subgroup.Commensurable.commensurator_mem_iff, Subgroup.Commensurable.bot_right_iff]
  have hbot : MulAut.conj g • (⊥ : Subgroup (Multiplicative ℤ)) = ⊥ := by simp
  rw [hbot]
  infer_instance

end SegmentAndWitnesses

end GTree

end TauCeti

namespace Subgroup

private lemma finiteIndex_and_infinite_of_ne_bot_multiplicative_int
    {A : Subgroup (Multiplicative ℤ)} (hA : A ≠ ⊥) :
    A.FiniteIndex ∧ Infinite A := by
  obtain ⟨x, hxA, hx1⟩ : ∃ x ∈ A, x ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hA (eq_bot_iff.mpr fun x hx ↦ mem_bot.mpr (hall x hx))
  have hx0 : x.toAdd ≠ 0 := fun h ↦ hx1 (Multiplicative.toAdd.injective h)
  let n : ℕ := x.toAdd.natAbs
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  have hn_mem : Multiplicative.ofAdd (n : ℤ) ∈ A := by
    rcases Int.natAbs_eq x.toAdd with hpos | hneg
    · have hx_eq : Multiplicative.ofAdd (n : ℤ) = x :=
        Multiplicative.toAdd.injective (by rw [toAdd_ofAdd]; exact hpos.symm)
      exact hx_eq ▸ hxA
    · have hx_eq : Multiplicative.ofAdd (n : ℤ) = x⁻¹ :=
        Multiplicative.toAdd.injective (by rw [toAdd_ofAdd, toAdd_inv, hneg, neg_neg])
      exact hx_eq ▸ A.inv_mem hxA
  have hmul_mem : ∀ q : ℤ, Multiplicative.ofAdd ((n : ℤ) * q) ∈ A := by
    intro q
    have hpow : (Multiplicative.ofAdd (n : ℤ)) ^ q = Multiplicative.ofAdd ((n : ℤ) * q) :=
      Multiplicative.toAdd.injective (by
        rw [toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, smul_eq_mul, mul_comm])
    exact hpow ▸ A.zpow_mem hn_mem q
  refine ⟨?_, ?_⟩
  · have : NeZero n := ⟨hn0⟩
    have hsurj : Function.Surjective
        (fun r : Fin n ↦ QuotientGroup.mk (s := A) (Multiplicative.ofAdd (r.val : ℤ))) := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
      let rem : ℤ := y.toAdd % (n : ℤ)
      have hrem_nonneg : 0 ≤ rem := Int.emod_nonneg y.toAdd (ne_of_gt hn_pos)
      have hrem_lt : rem < (n : ℤ) := Int.emod_lt_of_pos y.toAdd hn_pos
      refine ⟨⟨rem.toNat, ?_⟩, ?_⟩
      · have : (rem.toNat : ℤ) < (n : ℤ) := by
          rwa [Int.toNat_of_nonneg hrem_nonneg]
        exact Nat.cast_lt.mp this
      · rw [QuotientGroup.eq]
        have hdiv : -(rem.toNat : ℤ) + y.toAdd = (n : ℤ) * (y.toAdd / (n : ℤ)) := by
          have hed := Int.mul_ediv_add_emod y.toAdd (n : ℤ)
          have htn : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nonneg
          omega
        have heq : (Multiplicative.ofAdd (rem.toNat : ℤ))⁻¹ * y =
            Multiplicative.ofAdd ((n : ℤ) * (y.toAdd / (n : ℤ))) :=
          Multiplicative.toAdd.injective
            (by rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, hdiv])
        rw [heq]
        exact hmul_mem (y.toAdd / (n : ℤ))
    have : Finite (Multiplicative ℤ ⧸ A) := Finite.of_surjective _ hsurj
    exact finiteIndex_of_finite_quotient
  · refine Infinite.of_injective
      (fun k : ℕ ↦ (⟨Multiplicative.ofAdd ((n : ℤ) * (k : ℤ)), hmul_mem k⟩ : A)) ?_
    intro k₁ k₂ hk
    have hval : (n : ℤ) * (k₁ : ℤ) = (n : ℤ) * (k₂ : ℤ) := by
      have hk' := congrArg (fun a : A ↦ Multiplicative.toAdd a.val) hk
      simpa only [toAdd_ofAdd] using hk'
    exact Nat.cast_injective (mul_left_cancel₀ (ne_of_gt hn_pos) hval)

/-- Positive `[Nontrivial]` witness: the family of all nontrivial subgroups of `Multiplicative ℤ`
is an admissible cylinder family. -/
theorem isAdmissibleCylinderFamily_ne_bot_multiplicative_int :
    IsAdmissibleCylinderFamily {A : Subgroup (Multiplicative ℤ) | A ≠ ⊥} := by
  rw [isAdmissibleCylinderFamily_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro A hA g
    have hconj : MulAut.conj g • A = A := by
      ext x
      change x ∈ A.map (MulAut.conj g).toMonoidHom ↔ x ∈ A
      simp [mem_map]
    rwa [hconj]
  · intro A hA
    exact (finiteIndex_and_infinite_of_ne_bot_multiplicative_int hA).2
  · intro A₁ h₁ A₂ h₂ _
    have hfi₁ : A₁.FiniteIndex := (finiteIndex_and_infinite_of_ne_bot_multiplicative_int h₁).1
    have hfi₂ : A₂.FiniteIndex := (finiteIndex_and_infinite_of_ne_bot_multiplicative_int h₂).1
    exact (Commensurable.top_right_iff.mpr hfi₁).trans (Commensurable.top_left_iff.mpr hfi₂)

/-- Every nontrivial subgroup of `Multiplicative ℤ` has finite relative index in its commensurator.
-/
theorem isFiniteRelIndex_commensurator_ne_bot_multiplicative_int :
    ∀ A ∈ {A : Subgroup (Multiplicative ℤ) | A ≠ ⊥},
      A.IsFiniteRelIndex (Commensurable.commensurator A) := by
  intro A hA
  have : A.FiniteIndex := (finiteIndex_and_infinite_of_ne_bot_multiplicative_int hA).1
  exact isFiniteRelIndex_of_finiteIndex

/-- Negative `[Nontrivial]` witness: on `Multiplicative ℤ × Multiplicative ℤ`, the conjugation-
invariant family of all infinite subgroups is *not* an admissible cylinder family, because
`ℤ × {1}` and `ℤ × ℤ` have infinite intersection `ℤ × {1}` of infinite index in `ℤ × ℤ`. -/
theorem not_isAdmissibleCylinderFamily_infinite_prod_multiplicative_int :
    ¬ IsAdmissibleCylinderFamily
      {A : Subgroup (Multiplicative ℤ × Multiplicative ℤ) | Infinite A} := by
  intro h𝒜
  let A₁ : Subgroup (Multiplicative ℤ × Multiplicative ℤ) := prod ⊤ ⊥
  let A₂ : Subgroup (Multiplicative ℤ × Multiplicative ℤ) := ⊤
  have h₁ : Infinite A₁ :=
    Infinite.of_injective
      (fun k : ℤ ↦ (⟨(Multiplicative.ofAdd k, 1), by simp [A₁, mem_prod]⟩ : A₁))
      fun k₁ k₂ hk ↦ by
        have hp := congrArg (fun a : A₁ ↦ a.val.1) hk
        exact Multiplicative.ofAdd.injective hp
  have h₂ : Infinite A₂ :=
    Infinite.of_injective
      (fun k : ℤ ↦ (⟨(Multiplicative.ofAdd k, 1), mem_top _⟩ : A₂))
      fun k₁ k₂ hk ↦ by
        have hp := congrArg (fun a : A₂ ↦ a.val.1) hk
        exact Multiplicative.ofAdd.injective hp
  have hinf : Infinite ↥(A₁ ⊓ A₂) := by
    rw [show A₁ ⊓ A₂ = A₁ from inf_top_eq A₁]
    exact h₁
  have hcomm : A₁.Commensurable A₂ := h𝒜.commensurable_of_infinite_inf h₁ h₂ hinf
  have : A₁.FiniteIndex := Commensurable.top_right_iff.mp hcomm
  have : Finite ((Multiplicative ℤ × Multiplicative ℤ) ⧸ A₁) := inferInstance
  have : Infinite ((Multiplicative ℤ × Multiplicative ℤ) ⧸ A₁) := by
    refine Infinite.of_injective
      (fun k : ℤ ↦ QuotientGroup.mk (s := A₁) (1, Multiplicative.ofAdd k)) ?_
    intro k₁ k₂ hk
    rw [QuotientGroup.eq] at hk
    simp only [A₁, mem_prod, mem_top, mem_bot, Prod.inv_mk, inv_one, Prod.mk_mul_mk, one_mul,
      true_and, inv_mul_eq_one] at hk
    exact Multiplicative.ofAdd.injective hk
  exact not_finite ((Multiplicative ℤ × Multiplicative ℤ) ⧸ A₁)

end Subgroup

namespace TauCeti.GTree

/-- Concrete active witness instantiating `cylinderGTree` on `GTree.segment (Multiplicative ℤ)` over
the admissible cylinder family `{A : Subgroup (Multiplicative ℤ) | A ≠ ⊥}`. -/
theorem exists_nontrivial_cylinderGTree_multiplicative_int :
    ∃ (𝒜 : Set (Subgroup (Multiplicative ℤ)))
      (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
      (hT : ∀ e : (segment (Multiplicative ℤ)).E, MulAction.stabilizer (Multiplicative ℤ) e ∈ 𝒜),
      (∀ A ∈ 𝒜, A.IsFiniteRelIndex (Subgroup.Commensurable.commensurator A)) ∧
      Nonempty ((segment (Multiplicative ℤ)).cylinderGTree h𝒜 hT).V :=
  ⟨{A | A ≠ ⊥}, Subgroup.isAdmissibleCylinderFamily_ne_bot_multiplicative_int,
    fun e ↦ by simp,
    Subgroup.isFiniteRelIndex_commensurator_ne_bot_multiplicative_int,
    inferInstance⟩

end TauCeti.GTree
