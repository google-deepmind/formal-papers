module

public import PaperLib.GroupTheory.Geometric.CylinderTree.Basic

/-!
# Junction Vertices and the Bipartite Serre Tree of Cylinders

Given an inversion-free `G`-tree `T`, a *junction vertex* is a vertex belonging to at least two
distinct cylinders of `T`. The bipartite Guirardel–Levitt *graph of cylinders*
`T.cylinderSerreGraph` has vertex bipartition `JunctionVertex T ⊕ Cylinder T` with an undirected
edge between a junction vertex `v` and a cylinder `Y` whenever `v.1 ∈ Y.vertices`, and carries an
inversion-free `G`-action via `T.cylinderGraphAut`.

Whenever `T.E` is nonempty, `T.cylinderSerreGraph` is connected; whenever all dart stabilizers of
`T` belong to an admissible cylinder family `𝒜`, `T.cylinderSerreGraph` is acyclic and hence a
Serre tree.

## Main declarations

* `TauCeti.GTree.IsJunctionVertex`, `TauCeti.GTree.JunctionVertex`,
  `TauCeti.GTree.instMulActionJunctionVertex`, `TauCeti.GTree.stabilizer_junctionVertex`:
  junction vertices of `T` and their `G`-action.
* `TauCeti.GTree.cylinderSerreGraph`, `TauCeti.GTree.cylinderDartEquiv`,
  `TauCeti.GTree.cylinderGraphAut`, `TauCeti.GTree.cylinderGraphAut_smul_ne_rev`:
  bipartite Serre graph of cylinders and its inversion-free `G`-automorphism action.
* `TauCeti.GTree.cylinderSerreGraph_connected`, `TauCeti.GTree.cylinderSerreGraph_isAcyclic`,
  `TauCeti.GTree.cylinderSerreGraph_isTree`: connectedness, acyclicity, and Serre-tree structure of
  `cylinderSerreGraph T`.
-/

public section

universe u v w

namespace TauCeti

namespace GTree

open SerreGraph _root_.MulAction

section CylinderSerreGraph

variable {G : Type w} [Group G] {T : GTree.{u, v} G}

/-! ### Junction vertices and the bipartite graph of cylinders -/

variable (T) in
/-- A vertex `v` of `T` is a *junction vertex* when it belongs to at least two distinct cylinders
of `T`. -/
def IsJunctionVertex (v : T.V) : Prop :=
  ∃ Y₁ Y₂ : Cylinder T, Y₁ ≠ Y₂ ∧ v ∈ Y₁.vertices ∧ v ∈ Y₂.vertices

/-- Definitional characterization of `T.IsJunctionVertex v`. -/
@[grind =]
theorem isJunctionVertex_iff {v : T.V} :
    T.IsJunctionVertex v ↔
      ∃ Y₁ Y₂ : Cylinder T, Y₁ ≠ Y₂ ∧ v ∈ Y₁.vertices ∧ v ∈ Y₂.vertices :=
  Iff.rfl

/-- The property of being a junction vertex is `G`-invariant. -/
@[simp, grind =]
theorem isJunctionVertex_smul_iff (g : G) (v : T.V) :
    T.IsJunctionVertex (g • v) ↔ T.IsJunctionVertex v := by
  constructor
  · rintro ⟨Y₁, Y₂, hne, hv₁, hv₂⟩
    refine ⟨g⁻¹ • Y₁, g⁻¹ • Y₂, fun h ↦ hne ((MulAction.injective g⁻¹) h), ?_, ?_⟩
    · rw [Cylinder.mem_smul_vertices_iff, inv_inv]
      exact hv₁
    · rw [Cylinder.mem_smul_vertices_iff, inv_inv]
      exact hv₂
  · rintro ⟨Y₁, Y₂, hne, hv₁, hv₂⟩
    exact ⟨g • Y₁, g • Y₂, fun h ↦ hne ((MulAction.injective g) h),
      (Cylinder.smul_mem_smul_vertices_iff g v Y₁).mpr hv₁,
      (Cylinder.smul_mem_smul_vertices_iff g v Y₂).mpr hv₂⟩

variable (T) in
/-- The type of junction vertices of `T`, forming the vertex part `V₀(T_c)` of the graph of
cylinders. -/
abbrev JunctionVertex : Type u :=
  {v : T.V // T.IsJunctionVertex v}

/-- `G` acts on the junction vertices of `T`. -/
instance instMulActionJunctionVertex : MulAction G (JunctionVertex T) where
  smul g v := ⟨g • v.val, (isJunctionVertex_smul_iff g v.val).mpr v.property⟩
  one_smul v := Subtype.ext (one_smul G v.val)
  mul_smul g h v := Subtype.ext (mul_smul g h v.val)

/-- Coercion of `g • v` for a junction vertex `v` to `T.V` equals `g • v.1`. -/
@[simp, grind =]
theorem coe_smul_junctionVertex (g : G) (v : JunctionVertex T) :
    (g • v).val = g • v.val :=
  rfl

/-- The stabilizer in `G` of a junction vertex `v` equals the stabilizer of its underlying vertex
`v.1` in `T`. -/
@[simp, grind =]
theorem stabilizer_junctionVertex (v : JunctionVertex T) :
    stabilizer G v = stabilizer G v.val := by
  ext g
  simp [mem_stabilizer_iff, Subtype.ext_iff]

variable (T) in
/-- The bipartite Guirardel–Levitt *graph of cylinders* `T_c` of `T`, with vertex bipartition
`JunctionVertex T ⊕ Cylinder T` and a pair of mutually reverse darts between `v : JunctionVertex T`
and `Y : Cylinder T` whenever `v.1 ∈ Y.vertices` (`false` oriented `inl v → inr Y` and `true`
oriented `inr Y → inl v`). -/
@[expose] def cylinderSerreGraph : SerreGraph.{max u v, max u v} where
  V := JunctionVertex T ⊕ Cylinder T
  E := (v : JunctionVertex T) × {Y : Cylinder T // v.val ∈ Y.vertices} × Bool
  src d := if d.2.2 then Sum.inr d.2.1.val else Sum.inl d.1
  rev d := ⟨d.1, d.2.1, !d.2.2⟩
  rev_rev d := by
    obtain ⟨v, Y, b⟩ := d
    cases b <;> rfl
  rev_ne d := by
    obtain ⟨v, Y, b⟩ := d
    cases b <;> simp

/-- Source vertex of a dart in `cylinderSerreGraph T`. -/
@[simp, grind =]
theorem cylinderSerreGraph_src (d : (cylinderSerreGraph T).E) :
    (cylinderSerreGraph T).src d = if d.2.2 then Sum.inr d.2.1.val else Sum.inl d.1 :=
  rfl

/-- Reversal of a dart in `cylinderSerreGraph T` flips its orientation bit. -/
@[simp, grind =]
theorem cylinderSerreGraph_rev (d : (cylinderSerreGraph T).E) :
    (cylinderSerreGraph T).rev d = ⟨d.1, d.2.1, !d.2.2⟩ :=
  rfl

/-- Target vertex of a dart in `cylinderSerreGraph T`. -/
@[simp, grind =]
theorem cylinderSerreGraph_tgt (d : (cylinderSerreGraph T).E) :
    (cylinderSerreGraph T).tgt d = if d.2.2 then Sum.inl d.1 else Sum.inr d.2.1.val := by
  obtain ⟨v, Y, b⟩ := d
  cases b <;> rfl

/-- Two darts of `cylinderSerreGraph T` coincide when their junction vertex, cylinder, and
orientation agree. -/
theorem cylinderDart_ext {d₁ d₂ : (cylinderSerreGraph T).E}
    (hv : d₁.1 = d₂.1) (hY : d₁.2.1.val = d₂.2.1.val) (hb : d₁.2.2 = d₂.2.2) :
    d₁ = d₂ := by
  obtain ⟨v₁, ⟨Y₁, hv₁⟩, b₁⟩ := d₁
  obtain ⟨v₂, ⟨Y₂, hv₂⟩, b₂⟩ := d₂
  dsimp only at hv hY hb
  subst hv hY hb
  rfl

variable (T) in
/-- Equivalence describing the action of `g : G` on darts of `cylinderSerreGraph T`. -/
noncomputable def cylinderDartEquiv (g : G) :
    (cylinderSerreGraph T).E ≃ (cylinderSerreGraph T).E where
  toFun d :=
    ⟨g • d.1, ⟨g • d.2.1.val,
        (Cylinder.smul_mem_smul_vertices_iff g d.1.val d.2.1.val).mpr d.2.1.property⟩,
      d.2.2⟩
  invFun d :=
    ⟨g⁻¹ • d.1,
      ⟨g⁻¹ • d.2.1.val, (Cylinder.smul_mem_smul_vertices_iff g⁻¹ d.1.val d.2.1.val).mpr
          d.2.1.property⟩,
      d.2.2⟩
  left_inv d := cylinderDart_ext (inv_smul_smul g d.1) (inv_smul_smul g d.2.1.val) rfl
  right_inv d := cylinderDart_ext (smul_inv_smul g d.1) (smul_inv_smul g d.2.1.val) rfl

/-- Evaluation formula for `T.cylinderDartEquiv g` on a dart `d`. -/
@[simp, grind =]
theorem cylinderDartEquiv_apply (g : G) (d : (cylinderSerreGraph T).E) :
    T.cylinderDartEquiv g d =
      ⟨g • d.1, ⟨g • d.2.1.val,
          (Cylinder.smul_mem_smul_vertices_iff g d.1.val d.2.1.val).mpr d.2.1.property⟩,
        d.2.2⟩ := by
  rfl

/-- Evaluation formula for `(T.cylinderDartEquiv g).symm` on a dart `d`. -/
@[simp, grind =]
theorem cylinderDartEquiv_symm_apply (g : G) (d : (cylinderSerreGraph T).E) :
    (T.cylinderDartEquiv g).symm d =
      ⟨g⁻¹ • d.1,
        ⟨g⁻¹ • d.2.1.val, (Cylinder.smul_mem_smul_vertices_iff g⁻¹ d.1.val d.2.1.val).mpr
            d.2.1.property⟩,
        d.2.2⟩ := by
  rfl

variable (T) in
/-- Canonical homomorphism from `G` to the Serre graph automorphism group of
`cylinderSerreGraph T`. -/
noncomputable def cylinderGraphAut : G →* (cylinderSerreGraph T).Aut where
  toFun g :=
    { equivV := Equiv.sumCongr (MulAction.toPerm g) (MulAction.toPerm g)
      equivE := T.cylinderDartEquiv g
      map_src := fun ⟨v, ⟨Y, hv⟩, b⟩ ↦ by cases b <;> rfl
      map_rev := fun ⟨v, ⟨Y, hv⟩, b⟩ ↦ rfl }
  map_one' := Iso.ext
    (fun x ↦ by
      cases x with
      | inl v => exact congrArg Sum.inl (one_smul G v)
      | inr Y => exact congrArg Sum.inr (one_smul G Y))
    (fun d ↦ cylinderDart_ext (one_smul G d.1) (one_smul G d.2.1.val) rfl)
  map_mul' g h := Iso.ext
    (fun x ↦ by
      cases x with
      | inl v => exact congrArg Sum.inl (mul_smul g h v)
      | inr Y => exact congrArg Sum.inr (mul_smul g h Y))
    (fun d ↦ cylinderDart_ext (mul_smul g h d.1) (mul_smul g h d.2.1.val) rfl)

/-- Action of `T.cylinderGraphAut g` on a junction vertex `Sum.inl v`. -/
@[simp, grind =]
theorem cylinderGraphAut_equivV_inl (g : G) (v : JunctionVertex T) :
    (T.cylinderGraphAut g).equivV (Sum.inl v) = Sum.inl (g • v) := by
  rfl

/-- Action of `T.cylinderGraphAut g` on a cylinder vertex `Sum.inr Y`. -/
@[simp, grind =]
theorem cylinderGraphAut_equivV_inr (g : G) (Y : Cylinder T) :
    (T.cylinderGraphAut g).equivV (Sum.inr Y) = Sum.inr (g • Y) := by
  rfl

/-- Action of `T.cylinderGraphAut g` on a dart `d` equals `T.cylinderDartEquiv g d`. -/
@[simp, grind =]
theorem cylinderGraphAut_equivE (g : G) (d : (cylinderSerreGraph T).E) :
    (T.cylinderGraphAut g).equivE d = T.cylinderDartEquiv g d := by
  rfl

/-- Because `G` preserves the bipartition of `cylinderSerreGraph T`, its action has no dart
inversions. -/
theorem cylinderGraphAut_smul_ne_rev (g : G) (d : (cylinderSerreGraph T).E) :
    (T.cylinderGraphAut g).equivE d ≠ (cylinderSerreGraph T).rev d := by
  intro h
  have hb : ((T.cylinderGraphAut g).equivE d).2.2 = ((cylinderSerreGraph T).rev d).2.2 :=
    congrArg (fun x : (cylinderSerreGraph T).E ↦ x.2.2) h
  have hb' : d.2.2 = !d.2.2 := hb
  exact (Bool.eq_not_self d.2.2).mp hb'

private lemma cylinderSerreGraph_nonempty_path_inr_of_common_vertex
    {Y Y' : Cylinder T} {u : T.V} (hu : u ∈ Y.vertices) (hu' : u ∈ Y'.vertices) :
    Nonempty ((cylinderSerreGraph T).Path (Sum.inr Y) (Sum.inr Y')) := by
  by_cases hYY' : Y = Y'
  · subst hYY'
    exact ⟨Quiver.Path.nil⟩
  · let v : JunctionVertex T := ⟨u, Y, Y', hYY', hu, hu'⟩
    let d₁ : @Quiver.Hom (cylinderSerreGraph T).V (cylinderSerreGraph T).toQuiver
        (Sum.inr Y) (Sum.inl v) :=
      ⟨⟨v, ⟨Y, hu⟩, true⟩, rfl, rfl⟩
    let d₂ : @Quiver.Hom (cylinderSerreGraph T).V (cylinderSerreGraph T).toQuiver
        (Sum.inl v) (Sum.inr Y') :=
      ⟨⟨v, ⟨Y', hu'⟩, false⟩, rfl, rfl⟩
    exact ⟨(Quiver.Path.nil.cons d₁).cons d₂⟩

private lemma cylinderSerreGraph_nonempty_path_inr_of_tree_path
    {u w : T.V} (p : T.Path u w) :
    ∀ (Y Y' : Cylinder T), u ∈ Y.vertices → w ∈ Y'.vertices →
      Nonempty ((cylinderSerreGraph T).Path (Sum.inr Y) (Sum.inr Y')) := by
  induction p with
  | nil =>
    intro Y Y' hu hu'
    exact cylinderSerreGraph_nonempty_path_inr_of_common_vertex hu hu'
  | @cons b c q f ih =>
    intro Y Y' hu hc
    let Yf : Cylinder T := T.toCylinder f.val
    have hbYf : b ∈ Yf.vertices := f.property.1 ▸ Cylinder.src_mem_vertices f.val
    have hcYf : c ∈ Yf.vertices := f.property.2 ▸ Cylinder.tgt_mem_vertices f.val
    obtain ⟨P₁⟩ := ih Y Yf hu hbYf
    obtain ⟨P₂⟩ := cylinderSerreGraph_nonempty_path_inr_of_common_vertex hcYf hc
    exact ⟨P₁.comp P₂⟩

/-- Whenever `T` has at least one dart, the bipartite graph of cylinders `cylinderSerreGraph T` is
connected. -/
theorem cylinderSerreGraph_connected (T : GTree.{u, v} G) [Nonempty T.E] :
    (cylinderSerreGraph T).Connected := by
  obtain ⟨e₀⟩ := ‹Nonempty T.E›
  let Y₀ : Cylinder T := T.toCylinder e₀
  refine (connected_iff (cylinderSerreGraph T)).mpr
    ⟨⟨Sum.inr Y₀⟩, preconnected_of_forall_nonempty_path (cylinderSerreGraph T) (Sum.inr Y₀) ?_⟩
  intro x
  have hcyl : ∀ Y : Cylinder T,
      Nonempty ((cylinderSerreGraph T).Path (Sum.inr Y₀) (Sum.inr Y)) := by
    intro Y
    obtain ⟨u₀, hu₀⟩ := Y₀.vertices_nonempty
    obtain ⟨u, hu⟩ := Y.vertices_nonempty
    obtain ⟨p⟩ := T.nonempty_path u₀ u
    exact cylinderSerreGraph_nonempty_path_inr_of_tree_path p Y₀ Y hu₀ hu
  cases x with
  | inr Y => exact hcyl Y
  | inl v =>
    obtain ⟨Y, _, _, hvY, -⟩ := v.property
    obtain ⟨P⟩ := hcyl Y
    let d : @Quiver.Hom (cylinderSerreGraph T).V (cylinderSerreGraph T).toQuiver
        (Sum.inr Y) (Sum.inl v) :=
      ⟨⟨v, ⟨Y, hvY⟩, true⟩, rfl, rfl⟩
    exact ⟨P.cons d⟩

/-- Inductive invariant relating reduced paths in `cylinderSerreGraph T` starting at a junction
vertex `Sum.inl v₀` to reduced paths in the underlying tree `T`. -/
private def cylinderInlInvariant (T : GTree.{u, v} G) (v₀ : JunctionVertex T) :
    ∀ (b : (cylinderSerreGraph T).V),
      (cylinderSerreGraph T).Path (Sum.inl v₀) b → Prop
  | Sum.inl v, P =>
    (P.length = 0 ∧ v = v₀) ∨
      ∃ (Y : Cylinder T) (γ : T.Path v₀.val v.val),
        (∀ d ∈ (Path.darts (cylinderSerreGraph T) P).getLast?,
          d.1 = v ∧ d.2.1.val = Y ∧ d.2.2 = true) ∧
        Path.IsReduced T.toSerreGraph γ ∧
        Path.darts T.toSerreGraph γ ≠ [] ∧
        ∀ e ∈ (Path.darts T.toSerreGraph γ).getLast?,
          T.toCylinder e = Y
  | Sum.inr Y, P =>
    ∃ v : JunctionVertex T, v.val ∈ Y.vertices ∧ ∃ γ : T.Path v₀.val v.val,
      (∀ d ∈ (Path.darts (cylinderSerreGraph T) P).getLast?,
        d.1 = v ∧ d.2.1.val = Y ∧ d.2.2 = false) ∧
      Path.IsReduced T.toSerreGraph γ ∧
      ∀ e ∈ (Path.darts T.toSerreGraph γ).getLast?,
        T.toCylinder e ≠ Y

private lemma not_rev_of_isReduced_cons {Γ : SerreGraph} {a b c : Γ.V}
    {Q : Γ.Path a b} {d : Quiver.Hom b c} (h : Path.IsReduced Γ (Q.cons d)) :
    ∀ d' ∈ (Path.darts Γ Q).getLast?, d.val ≠ Γ.rev d' := by
  have hcomp : Path.IsReduced Γ (Q.comp d.toPath) := by
    rwa [Quiver.Path.comp_toPath_eq_cons]
  intro d' hd'
  exact ((Path.isReduced_comp_iff Γ Q d.toPath).mp hcomp).2.2 d' hd' d.val (by simp)

private lemma getLast?_darts_cons_eq {Γ : SerreGraph} {a b c : Γ.V}
    (Q : Γ.Path a b) (d : Quiver.Hom b c) :
    (Path.darts Γ (Q.cons d)).getLast? = some d.val := by
  rw [Path.darts_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil d.val []),
    List.getLast?_singleton]

private lemma cylinderInlInvariant_of_isReduced {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (v₀ : JunctionVertex T) :
    ∀ {b : (cylinderSerreGraph T).V} (P : (cylinderSerreGraph T).Path (Sum.inl v₀) b),
      Path.IsReduced (cylinderSerreGraph T) P → cylinderInlInvariant T v₀ b P := by
  intro b P hP
  induction P with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons x y Q d ih =>
    have hQ : Path.IsReduced (cylinderSerreGraph T) Q := hP.of_cons (cylinderSerreGraph T)
    have hnotrev := not_rev_of_isReduced_cons hP
    have hlast_cons := getLast?_darts_cons_eq (Γ := cylinderSerreGraph T) Q d
    obtain ⟨⟨v_d, ⟨Y_d, hv_d⟩, dir_d⟩, hsrc, htgt⟩ := d
    cases dir_d with
    | false =>
      have hx : x = (Sum.inl v_d : (cylinderSerreGraph T).V) := hsrc.symm
      have hy : y = (Sum.inr Y_d : (cylinderSerreGraph T).V) := htgt.symm
      subst hx hy
      have ihQ := ih hQ
      simp only [cylinderInlInvariant] at ihQ ⊢
      rcases ihQ with ⟨hlenQ, rfl⟩ | ⟨Y_prev, γ, hlastQ, hγred, hγne, hγlast⟩
      · refine ⟨v_d, hv_d, Quiver.Path.nil, ?_, Path.isReduced_nil _ _, by simp⟩
        intro d' hd'
        rw [hlast_cons, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact ⟨rfl, rfl, rfl⟩
      · have hneQ : Path.darts (cylinderSerreGraph T) Q ≠ [] := by
          intro hnil
          have hveq : v₀ = v_d :=
            Sum.inl.inj (Path.eq_of_darts_eq_nil (cylinderSerreGraph T) Q hnil)
          subst hveq
          have hγnil : γ = Quiver.Path.nil := T.isTree.eq_nil_of_isReduced _ γ hγred
          rw [hγnil, Path.darts_nil] at hγne
          exact hγne rfl
        obtain ⟨d_last, hd_last⟩ : ∃ d_last,
            (Path.darts (cylinderSerreGraph T) Q).getLast? = some d_last :=
          ⟨_, List.getLast?_eq_some_getLast hneQ⟩
        obtain ⟨hv_last, hY_last, hdir_last⟩ := hlastQ d_last hd_last
        have hYne : Y_prev ≠ Y_d := by
          intro hYeq
          apply hnotrev d_last hd_last
          exact cylinderDart_ext hv_last.symm (hY_last.trans hYeq).symm
            (by rw [cylinderSerreGraph_rev, hdir_last]; rfl)
        refine ⟨v_d, hv_d, γ, ?_, hγred, fun e he ↦ hγlast e he ▸ hYne⟩
        intro d' hd'
        rw [hlast_cons, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact ⟨rfl, rfl, rfl⟩
    | true =>
      have hx : x = (Sum.inr Y_d : (cylinderSerreGraph T).V) := hsrc.symm
      have hy : y = (Sum.inl v_d : (cylinderSerreGraph T).V) := htgt.symm
      subst hx hy
      have ihQ := ih hQ
      simp only [cylinderInlInvariant] at ihQ ⊢
      obtain ⟨v_prev, hv_prev, γ_prev, hlastQ, hγred, hγlast⟩ := ihQ
      have hneQ : Path.darts (cylinderSerreGraph T) Q ≠ [] := by
        intro hnil
        have heq := Path.eq_of_darts_eq_nil (cylinderSerreGraph T) Q hnil
        cases heq
      obtain ⟨d_last, hd_last⟩ : ∃ d_last,
          (Path.darts (cylinderSerreGraph T) Q).getLast? = some d_last :=
        ⟨_, List.getLast?_eq_some_getLast hneQ⟩
      obtain ⟨hv_last, hY_last, hdir_last⟩ := hlastQ d_last hd_last
      have hv_ne : v_prev.val ≠ v_d.val := by
        intro hveq
        apply hnotrev d_last hd_last
        have hv_eq' : v_d = d_last.1 := (Subtype.ext hveq.symm).trans hv_last.symm
        exact cylinderDart_ext hv_eq' hY_last.symm
          (by rw [cylinderSerreGraph_rev, hdir_last]; rfl)
      obtain ⟨δ, hδred, -⟩ := T.isTree.existsUnique_isReduced v_prev.val v_d.val
      have hδne : Path.darts T.toSerreGraph δ ≠ [] :=
        fun hnil ↦ hv_ne (Path.eq_of_darts_eq_nil T.toSerreGraph δ hnil)
      have hδcyl : ∀ f ∈ Path.darts T.toSerreGraph δ, T.toCylinder f = Y_d :=
        fun f hf ↦ Cylinder.mem_cylinder_of_mem_darts h𝒜 hT hv_prev hv_d hδred hf
      have hcomp_red : Path.IsReduced T.toSerreGraph (γ_prev.comp δ) := by
        refine (Path.isReduced_comp_iff T.toSerreGraph γ_prev δ).mpr ⟨hγred, hδred, ?_⟩
        intro e he f hf hfe
        have hfY : T.toCylinder f = Y_d := hδcyl f (List.mem_of_mem_head? hf)
        rw [hfe, toCylinder_rev] at hfY
        exact hγlast e he hfY
      refine Or.inr ⟨Y_d, γ_prev.comp δ, ?_, hcomp_red, ?_, ?_⟩
      · intro d' hd'
        rw [hlast_cons, Option.mem_def, Option.some.injEq] at hd'
        subst hd'
        exact ⟨rfl, rfl, rfl⟩
      · rw [Path.darts_comp]
        exact List.append_ne_nil_of_right_ne_nil _ hδne
      · intro e he
        rw [Path.darts_comp, List.getLast?_append_of_ne_nil _ hδne] at he
        exact hδcyl e (List.mem_of_mem_getLast? he)

private lemma cylinderSerreGraph_eq_nil_of_inl {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) (v₀ : JunctionVertex T)
    (P : (cylinderSerreGraph T).Path (Sum.inl v₀) (Sum.inl v₀))
    (hP : Path.IsReduced (cylinderSerreGraph T) P) :
    P = Quiver.Path.nil := by
  rcases cylinderInlInvariant_of_isReduced h𝒜 hT v₀ P hP with ⟨hlen, -⟩ |
      ⟨_, γ, _, hγred, hγne, -⟩
  · exact Quiver.Path.eq_nil_of_length_zero P hlen
  · have hγnil : γ = Quiver.Path.nil := T.isTree.eq_nil_of_isReduced _ γ hγred
    rw [hγnil, Path.darts_nil] at hγne
    exact absurd rfl hγne

private lemma path_length_zero_or_exists_toPath_comp {Γ : SerreGraph} {a b : Γ.V}
    (P : Γ.Path a b) :
    P.length = 0 ∨ ∃ (c : Γ.V) (d₁ : Quiver.Hom a c) (R : Γ.Path c b), P = d₁.toPath.comp R := by
  induction P with
  | nil => exact .inl rfl
  | @cons x y Q d₂ ih =>
    rcases ih with hlen | ⟨c, d₁, R, rfl⟩
    · have hax : a = x := Q.eq_of_length_zero hlen
      subst hax
      have hQ : Q = Quiver.Path.nil := Quiver.Path.eq_nil_of_length_zero Q hlen
      subst hQ
      exact .inr ⟨y, d₂, Quiver.Path.nil, by simp [Quiver.Hom.toPath]⟩
    · exact .inr ⟨c, d₁, R.cons d₂, rfl⟩

/-- When all dart stabilizers belong to an admissible cylinder family `𝒜`, the bipartite graph of
cylinders `cylinderSerreGraph T` is acyclic. -/
theorem cylinderSerreGraph_isAcyclic {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) :
    (cylinderSerreGraph T).IsAcyclic := by
  refine (isAcyclic_iff (cylinderSerreGraph T)).mpr fun u P hP ↦ ?_
  cases u with
  | inl v₀ => exact cylinderSerreGraph_eq_nil_of_inl h𝒜 hT v₀ P hP
  | inr Y₀ =>
    rcases path_length_zero_or_exists_toPath_comp P with hlen | ⟨b, d₁, R, rfl⟩
    · exact Quiver.Path.eq_nil_of_length_zero P hlen
    · obtain ⟨d₁_val, hsrc₁, htgt₁⟩ := d₁
      cases hdir₁ : d₁_val.2.2 with
      | false =>
        simp only [cylinderSerreGraph_src, hdir₁, Bool.false_eq_true, ↓reduceIte] at hsrc₁
        cases hsrc₁
      | true =>
        simp only [cylinderSerreGraph_src, hdir₁, ↓reduceIte] at hsrc₁
        simp only [cylinderSerreGraph_tgt, hdir₁, ↓reduceIte] at htgt₁
        obtain ⟨v₁, ⟨Y₁, hv₁⟩, _⟩ := d₁_val
        dsimp only at hdir₁ hsrc₁ htgt₁
        subst hdir₁
        cases Sum.inr.inj hsrc₁
        cases htgt₁.symm
        cases R with
        | @cons c _ M d₂ =>
          obtain ⟨d₂_val, hsrc₂, htgt₂⟩ := d₂
          cases hdir₂ : d₂_val.2.2 with
          | true =>
            simp only [cylinderSerreGraph_tgt, hdir₂, ↓reduceIte] at htgt₂
            cases htgt₂
          | false =>
            simp only [cylinderSerreGraph_src, hdir₂, Bool.false_eq_true, ↓reduceIte] at hsrc₂
            simp only [cylinderSerreGraph_tgt, hdir₂, Bool.false_eq_true, ↓reduceIte] at htgt₂
            obtain ⟨v₂, ⟨Y₂, hv₂⟩, _⟩ := d₂_val
            dsimp only at hdir₂ hsrc₂ htgt₂
            subst hdir₂
            cases hsrc₂.symm
            cases Sum.inr.inj htgt₂
            let vtx₁ : (cylinderSerreGraph T).V := Sum.inl v₁
            let vtx₂ : (cylinderSerreGraph T).V := Sum.inl v₂
            let vtxY : (cylinderSerreGraph T).V := Sum.inr Y₁
            let d₁' : Quiver.Hom vtxY vtx₁ := ⟨⟨v₁, ⟨Y₁, hv₁⟩, true⟩, rfl, rfl⟩
            let d₂' : Quiver.Hom vtx₂ vtxY := ⟨⟨v₂, ⟨Y₁, hv₂⟩, false⟩, rfl, rfl⟩
            let M' : (cylinderSerreGraph T).Path vtx₁ vtx₂ := M
            have hR : Path.IsReduced (cylinderSerreGraph T) (M'.cons d₂') :=
              hP.of_comp_right (cylinderSerreGraph T)
            by_cases hv : v₁ = v₂
            · subst hv
              have hMred : Path.IsReduced (cylinderSerreGraph T) M' :=
                hR.of_cons (cylinderSerreGraph T)
              have hMnil : M' = Quiver.Path.nil :=
                cylinderSerreGraph_eq_nil_of_inl h𝒜 hT v₁ M' hMred
              have hnil_d₂ : M'.cons d₂' = Quiver.Path.nil.cons d₂' :=
                congrArg (fun q : (cylinderSerreGraph T).Path vtx₁ vtx₁ ↦ q.cons d₂') hMnil
              have hP_eq : d₁'.toPath.comp (M'.cons d₂') =
                  (Quiver.Path.nil.cons d₁').cons d₂' := by
                rw [hnil_d₂]
                rfl
              have hP' : Path.IsReduced (cylinderSerreGraph T)
                  ((Quiver.Path.nil.cons d₁').cons d₂') := hP_eq ▸ hP
              exact False.elim (((Path.isReduced_cons_cons
                (cylinderSerreGraph T) Quiver.Path.nil d₁' d₂').mp hP').2 rfl)
            · have hQred : Path.IsReduced (cylinderSerreGraph T) ((M'.cons d₂').cons d₁') := by
                refine (Path.isReduced_cons_cons (cylinderSerreGraph T) M' d₂' d₁').mpr ⟨hR, ?_⟩
                intro hrev
                exact hv (congrArg Sigma.fst hrev)
              have hQnil :=
                cylinderSerreGraph_eq_nil_of_inl h𝒜 hT v₁ ((M'.cons d₂').cons d₁') hQred
              cases hQnil

/-- When `T.E` is nonempty and all dart stabilizers belong to an admissible cylinder family `𝒜`,
the bipartite graph of cylinders `cylinderSerreGraph T` is a Serre tree. -/
theorem cylinderSerreGraph_isTree [Nonempty T.E] {𝒜 : Set (Subgroup G)}
    (h𝒜 : Subgroup.IsAdmissibleCylinderFamily 𝒜)
    (hT : ∀ e : T.E, stabilizer G e ∈ 𝒜) :
    (cylinderSerreGraph T).IsTree :=
  (isTree_iff (cylinderSerreGraph T)).mpr
    ⟨cylinderSerreGraph_connected T, cylinderSerreGraph_isAcyclic h𝒜 hT⟩

end CylinderSerreGraph

end GTree

end TauCeti
