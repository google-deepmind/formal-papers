/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessEmbed

/-!
# Dual Graph, Primal Boundary, Cycle-Span Decomposition, and Dual Empty-Vertex Witness

Given a canonical rotation map `M : RotationMap G` on a locally finite graph `G` with no dual
loops or multiple edges, this module develops:

1. The orientation-preserving automorphism subgroup `orientPresAut M ≤ (G ≃g G)`, its isometric
   actions on `G` and on `dualGraph M`, finiteness of vertex, face, and dual-edge orbits, and
   the equivariant incident-faces witness `incidentFacesFinset M`.
2. The primal edge boundary `primalBoundary M A` and its `ZMod 2` indicator `primalBoundaryVec M A`,
   establishing the bijection with `(dualGraph M).paEdgeBdy A`, disjoint-union additivity,
   the even-degree property at every vertex via `M.rot` and `M.faceOf_rot_symm`, and strong
   induction decomposing every finite even-degree edge set into closed walks of length at most
   its cardinality (`mem_inCycleSpanLe_of_even_finset`).
3. Minimality implies dual bond (`dual_isBond_of_min_not_inCycleSpanLe`), every dual bond is the
   edge set of a single nonempty closed walk (`dual_isBond_exists_closed_walk`), and the dual
   empty-vertex 3-branch witness lemma (`dual_emptyVertex_witness`) feeding directly into
   `SimpleGraph.NestedCuts.card_unorientedCut_orbits_le`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Orientation-Preserving Automorphisms and Dual Graph Structure -/

section DualGraphStructure

variable {V : Type u} {G : SimpleGraph V}

lemma isoDartEquiv_one :
    RotationMap.isoDartEquiv (1 : G ≃g G) = Equiv.refl G.Dart := by
  ext d <;> rfl

lemma isoDartEquiv_mul (f g : G ≃g G) :
    RotationMap.isoDartEquiv (f * g) =
      (RotationMap.isoDartEquiv g).trans (RotationMap.isoDartEquiv f) := by
  ext d <;> rfl

lemma isoDartEquiv_inv (f : G ≃g G) :
    RotationMap.isoDartEquiv f⁻¹ = (RotationMap.isoDartEquiv f).symm := by
  ext d <;> rfl

lemma mapIso_one (M : RotationMap G) : M.mapIso (1 : G ≃g G) = M := by
  refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
  change RotationMap.isoDartEquiv (1 : G ≃g G)
      (M.rot ((RotationMap.isoDartEquiv (1 : G ≃g G)).symm d)) = M.rot d
  rw [isoDartEquiv_one]; rfl

lemma mapIso_mul (M : RotationMap G) (f g : G ≃g G) :
    M.mapIso (f * g) = (M.mapIso g).mapIso f := by
  refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
  change RotationMap.isoDartEquiv (f * g) (M.rot ((RotationMap.isoDartEquiv (f * g)).symm d)) =
    RotationMap.isoDartEquiv f
      (RotationMap.isoDartEquiv g
        (M.rot ((RotationMap.isoDartEquiv g).symm ((RotationMap.isoDartEquiv f).symm d))))
  rw [isoDartEquiv_mul]; rfl

lemma mapIso_reverse (M : RotationMap G) (f : G ≃g G) :
    M.reverse.mapIso f = (M.mapIso f).reverse := by
  refine RotationMap.ext (Equiv.Perm.ext fun d ↦ ?_)
  change (RotationMap.isoDartEquiv f).permCongr M.rot⁻¹ d =
    ((RotationMap.isoDartEquiv f).permCongr M.rot)⁻¹ d
  rw [← Equiv.permCongrHom_coe, map_inv, Equiv.permCongrHom_coe]

/-- The subgroup of graph automorphisms preserving the rotation system `M`. -/
def orientPresAut (M : RotationMap G) : Subgroup (G ≃g G) where
  carrier := {f : G ≃g G | M.mapIso f = M}
  one_mem' := mapIso_one M
  mul_mem' {f g} hf hg := by
    change M.mapIso (f * g) = M
    rw [mapIso_mul, hg, hf]
  inv_mem' {f} hf := by
    change M.mapIso f⁻¹ = M
    have h1 : (M.mapIso f).mapIso f⁻¹ = M.mapIso (f⁻¹ * f) := (mapIso_mul M f⁻¹ f).symm
    rw [hf, inv_mul_cancel, mapIso_one] at h1
    exact h1

lemma mem_orientPresAut_iff (M : RotationMap G) {f : G ≃g G} :
    f ∈ orientPresAut M ↔ M.mapIso f = M := Iff.rfl

/-- `orientPresAut M` acts isometrically on `G` (via its inherited subgroup `MulAction` on `V`). -/
instance orientPresAut_isIsometricAction (M : RotationMap G) :
    G.IsIsometricAction (orientPresAut M) where
  adj_smul_iff g := g.val.map_rel_iff

/-- If `G` is quasi-transitive and every automorphism fixes or reverses `M`, then `orientPresAut M`
acts quasi-transitively on `G` (index at most `2` in `G ≃g G`). -/
theorem orientPresAut_isQuasiTransitiveAction (M : RotationMap G)
    (hqt : G.IsQuasiTransitive)
    (hcanon : ∀ f : G ≃g G, M.mapIso f = M ∨ M.mapIso f = M.reverse) :
    G.IsQuasiTransitiveAction (orientPresAut M) := by
  classical
  refine ⟨?_, inferInstance⟩
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  by_cases hex : ∃ r : G ≃g G, M.mapIso r = M.reverse
  · obtain ⟨r, hr⟩ := hex
    let φ : Bool × MulAction.orbitRel.Quotient (G ≃g G) V →
        MulAction.orbitRel.Quotient (orientPresAut M) V := fun p ↦
      if p.1 then Quotient.mk _ (r p.2.out) else Quotient.mk _ p.2.out
    have hsurj : Function.Surjective φ := by
      intro q
      induction q using Quotient.inductionOn with | _ v =>
      let qv : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ v
      obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq qv)
      change f v = qv.out at hf
      rcases hcanon f with hfix | hrev
      · exact ⟨(false, qv), Quotient.sound ⟨⟨f, hfix⟩, hf⟩⟩
      · have hrf : M.mapIso (r * f) = M := by
          rw [mapIso_mul, hrev, mapIso_reverse, hr, RotationMap.reverse_reverse]
        refine ⟨(true, qv), Quotient.sound ⟨⟨r * f, hrf⟩, ?_⟩⟩
        change r (f v) = r qv.out
        rw [hf]
    exact Finite.of_surjective φ hsurj
  · push Not at hex
    let φ : MulAction.orbitRel.Quotient (G ≃g G) V →
        MulAction.orbitRel.Quotient (orientPresAut M) V := fun q ↦ Quotient.mk _ q.out
    have hsurj : Function.Surjective φ := by
      intro q
      induction q using Quotient.inductionOn with | _ v =>
      let qv : MulAction.orbitRel.Quotient (G ≃g G) V := Quotient.mk _ v
      obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq qv)
      change f v = qv.out at hf
      exact ⟨qv, Quotient.sound ⟨⟨f, (hcanon f).resolve_right (hex f)⟩, hf⟩⟩
    exact Finite.of_surjective φ hsurj

lemma orientPresAut_isoDartEquiv_rot (M : RotationMap G) (g : orientPresAut M) (d : G.Dart) :
    RotationMap.isoDartEquiv g.val (M.rot d) = M.rot (RotationMap.isoDartEquiv g.val d) := by
  have hg := congrArg (fun M' : RotationMap G ↦ M'.rot
      (RotationMap.isoDartEquiv g.val d)) g.property
  change RotationMap.isoDartEquiv g.val
      (M.rot ((RotationMap.isoDartEquiv g.val).symm (RotationMap.isoDartEquiv g.val d))) =
    M.rot (RotationMap.isoDartEquiv g.val d) at hg
  rwa [Equiv.symm_apply_apply] at hg

lemma orientPresAut_isoDartEquiv_facePerm (M : RotationMap G) (g : orientPresAut M) (d : G.Dart) :
    RotationMap.isoDartEquiv g.val (M.facePerm d) =
        M.facePerm (RotationMap.isoDartEquiv g.val d) := by
  change RotationMap.isoDartEquiv g.val (M.rot d.symm) =
    M.rot (RotationMap.isoDartEquiv g.val d).symm
  rw [orientPresAut_isoDartEquiv_rot]
  rfl

lemma orientPresAut_isoDartEquiv_facePerm_zpow (M : RotationMap G) (g : orientPresAut M)
    (k : ℤ) (d : G.Dart) :
    RotationMap.isoDartEquiv g.val ((M.facePerm ^ k) d) =
      (M.facePerm ^ k) (RotationMap.isoDartEquiv g.val d) := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n by ring, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, orientPresAut_isoDartEquiv_facePerm, ih]
  | pred n ih =>
    have h1 := orientPresAut_isoDartEquiv_facePerm M g ((M.facePerm ^ (-(n : ℤ) - 1)) d)
    have h2 : M.facePerm ((M.facePerm ^ (-(n : ℤ) - 1)) d) = (M.facePerm ^ (-(n : ℤ))) d := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
        show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    rw [h2, ih] at h1
    have h3 : M.facePerm ((M.facePerm ^ (-(n : ℤ) - 1)) (RotationMap.isoDartEquiv g.val d)) =
        (M.facePerm ^ (-(n : ℤ))) (RotationMap.isoDartEquiv g.val d) := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add,
        show (1 : ℤ) + (-(n : ℤ) - 1) = -(n : ℤ) by ring]
    exact M.facePerm.injective (h1.symm.trans h3.symm)

private lemma orientPresAut_isoDartEquiv_cancel (M : RotationMap G) (g : orientPresAut M)
    (d : G.Dart) :
    RotationMap.isoDartEquiv g.val (RotationMap.isoDartEquiv g⁻¹.val d) = d := by
  rw [← Equiv.trans_apply, ← isoDartEquiv_mul, ← Subgroup.coe_mul, mul_inv_cancel,
    Subgroup.coe_one, isoDartEquiv_one]; rfl

/-- Induced action of `orientPresAut M` on the faces `M.Face`. -/
instance orientPresAutActionFace (M : RotationMap G) : MulAction (orientPresAut M) M.Face where
  smul g := Quotient.lift (fun d ↦ M.faceOf (RotationMap.isoDartEquiv g.val d)) fun a b hab ↦ by
    obtain ⟨k, hk⟩ := hab
    apply Quotient.sound
    refine ⟨k, ?_⟩
    rw [← orientPresAut_isoDartEquiv_facePerm_zpow, hk]
  one_smul f := by
    induction f using Quotient.inductionOn with | _ d =>
    change M.faceOf (RotationMap.isoDartEquiv (1 : G ≃g G) d) = M.faceOf d
    rw [isoDartEquiv_one]; rfl
  mul_smul g h f := by
    induction f using Quotient.inductionOn with | _ d =>
    change M.faceOf (RotationMap.isoDartEquiv (g.val * h.val) d) =
      M.faceOf (RotationMap.isoDartEquiv g.val (RotationMap.isoDartEquiv h.val d))
    rw [isoDartEquiv_mul]; rfl

@[simp]
lemma orientPresAut_smul_faceOf (M : RotationMap G) (g : orientPresAut M) (d : G.Dart) :
    g • M.faceOf d = M.faceOf (RotationMap.isoDartEquiv g.val d) := rfl

/-- The simple dual graph `dualGraph M` on vertex set `M.Face`: two distinct faces are adjacent iff
some primal dart has one face on its left and the other on its right. -/
def dualGraph (M : RotationMap G) : SimpleGraph M.Face where
  Adj f₁ f₂ := f₁ ≠ f₂ ∧ ∃ d : G.Dart, M.faceOf d = f₁ ∧ M.faceOf d.symm = f₂
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ ↦ ⟨hne.symm, d.symm, h2, by simpa using h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma dualGraph_adj_iff (M : RotationMap G) {f₁ f₂ : M.Face} :
    (dualGraph M).Adj f₁ f₂ ↔
      f₁ ≠ f₂ ∧ ∃ d : G.Dart, M.faceOf d = f₁ ∧ M.faceOf d.symm = f₂ := Iff.rfl

instance dualGraph_isIsometricAction (M : RotationMap G) :
    (dualGraph M).IsIsometricAction (orientPresAut M) where
  adj_smul_iff g {f₁ f₂} := by
    simp only [dualGraph_adj_iff]
    constructor
    · rintro ⟨hne, d, h1, h2⟩
      refine ⟨fun hEq ↦ hne (congrArg (g • ·) hEq), RotationMap.isoDartEquiv g⁻¹.val d, ?_, ?_⟩
      · apply MulAction.injective g; dsimp only
        rw [orientPresAut_smul_faceOf, orientPresAut_isoDartEquiv_cancel]; exact h1
      · apply MulAction.injective g; dsimp only
        rw [orientPresAut_smul_faceOf]
        have hsym : (RotationMap.isoDartEquiv g⁻¹.val d).symm =
            RotationMap.isoDartEquiv g⁻¹.val d.symm := rfl
        rw [hsym, orientPresAut_isoDartEquiv_cancel]; exact h2
    · rintro ⟨hne, d, h1, h2⟩
      refine ⟨fun hEq ↦ hne (MulAction.injective g hEq), RotationMap.isoDartEquiv g.val d, ?_, ?_⟩
      · rw [← orientPresAut_smul_faceOf, h1]
      · have hsym : (RotationMap.isoDartEquiv g.val d).symm =
          RotationMap.isoDartEquiv g.val d.symm :=
          rfl
        rw [hsym, ← orientPresAut_smul_faceOf, h2]

/-- If `G` is connected and has at least one dart, then `dualGraph M` is connected. -/
theorem dualGraph_connected (M : RotationMap G) (hconn : G.Connected) [hnd : Nonempty G.Dart] :
    (dualGraph M).Connected := by
  let _ : Nonempty M.Face := ⟨M.faceOf hnd.some⟩
  refine ⟨fun f₁ f₂ ↦ ?_⟩
  induction f₁ using Quotient.inductionOn with | _ d₁ =>
  induction f₂ using Quotient.inductionOn with | _ d₂ =>
  obtain ⟨⟨g, hg⟩, hgd⟩ := (M.mem_orbit_closure_iff_reachable).mpr (hconn d₁.fst d₂.fst)
  rw [M.closure_rot_symm_eq_closure_facePerm_symm] at hg
  have hreach : ∀ {k : Equiv.Perm G.Dart},
      k ∈ Subgroup.closure ({M.facePerm, paDartSymm G} : Set (Equiv.Perm G.Dart)) →
      ∀ d : G.Dart, (dualGraph M).Reachable (M.faceOf d) (M.faceOf (k d)) := by
    intro k hk
    induction hk using Subgroup.closure_induction with
    | mem x hx =>
      intro d
      rcases hx with rfl | rfl
      · rw [M.faceOf_facePerm]
      · by_cases hEq : M.faceOf d = M.faceOf d.symm
        · exact hEq ▸ Reachable.refl _
        · exact (dualGraph_adj_iff M |>.mpr ⟨hEq, d, rfl, rfl⟩).reachable
    | one => intro d; exact Reachable.refl _
    | mul x y _ _ ihx ihy => intro d; exact (ihy d).trans (ihx (y d))
    | inv x _ ihx =>
      intro d
      have h := ihx (x⁻¹ d)
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
      exact h.symm
  have h := hreach hg d₁
  change g d₁ = d₂ at hgd
  rwa [hgd] at h

/-- Locally finite `G` with finitely many `orientPresAut M`-vertex orbits has finitely many
`orientPresAut M`-face orbits. -/
theorem finite_faceOrbits (M : RotationMap G) [G.LocallyFinite]
    [Finite (MulAction.orbitRel.Quotient (orientPresAut M) V)] :
    Finite (MulAction.orbitRel.Quotient (orientPresAut M) M.Face) := by
  classical
  let _ : Fintype (MulAction.orbitRel.Quotient (orientPresAut M) V) := Fintype.ofFinite _
  let φ : (Σ q : MulAction.orbitRel.Quotient (orientPresAut M) V, G.neighborFinset q.out) →
      MulAction.orbitRel.Quotient (orientPresAut M) M.Face := fun p ↦
    Quotient.mk _ (M.faceOf ⟨(p.1.out, p.2.val),
        (mem_neighborFinset G p.1.out p.2.val).mp p.2.property⟩)
  have hsurj : Function.Surjective φ := by
    intro qf
    induction qf using Quotient.inductionOn with | _ f =>
    induction f using Quotient.inductionOn with | _ d =>
    let qv : MulAction.orbitRel.Quotient (orientPresAut M) V := Quotient.mk _ d.fst
    obtain ⟨g, hg⟩ := Quotient.exact (Quotient.out_eq qv)
    change g.val d.fst = qv.out at hg
    have hadj : G.Adj qv.out (g.val d.snd) := by
      rw [← hg]; exact g.val.map_rel_iff.mpr d.adj
    refine ⟨⟨qv, ⟨g.val d.snd, (mem_neighborFinset G qv.out (g.val d.snd)).mpr hadj⟩⟩, ?_⟩
    have hdEq : (⟨(qv.out, g.val d.snd), hadj⟩ : G.Dart) = RotationMap.isoDartEquiv g.val d :=
      Dart.ext _ _ (Prod.ext hg.symm rfl)
    refine Quotient.sound ⟨g, ?_⟩
    change g • M.faceOf d = M.faceOf ⟨(qv.out, g.val d.snd), hadj⟩
    rw [orientPresAut_smul_faceOf, hdEq]
  exact Finite.of_surjective φ hsurj

/-- Choose a dart representing a primal edge. -/
noncomputable def chooseDart (e : G.edgeSet) : G.Dart :=
  (show ∃ d : G.Dart, d.edge = e.val by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩).choose

lemma chooseDart_edge (e : G.edgeSet) : (chooseDart e).edge = e.val :=
  (show ∃ d : G.Dart, d.edge = e.val by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v => exact ⟨⟨(u, v), he⟩, rfl⟩).choose_spec

/-- Helper sending a primal edge to its dual edge when `M` has no dual loops. -/
noncomputable def toDualEdgeVal (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (e : G.edgeSet) : (dualGraph M).edgeSet :=
  ⟨s(M.faceOf (chooseDart e), M.faceOf (chooseDart e).symm),
    ⟨hno_loop (chooseDart e), chooseDart e, rfl, rfl⟩⟩

lemma dart_eq_or_eq_symm_of_edge_eq {d₁ d₂ : G.Dart} (h : d₁.edge = d₂.edge) :
    d₁ = d₂ ∨ d₁ = d₂.symm := by
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
  · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))

lemma toDualEdgeVal_dart (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm) (d : G.Dart) :
    (toDualEdgeVal M hno_loop ⟨d.edge, d.adj⟩).val = s(M.faceOf d, M.faceOf d.symm) := by
  change s(M.faceOf (chooseDart ⟨d.edge, d.adj⟩), M.faceOf (chooseDart ⟨d.edge, d.adj⟩).symm) =
    s(M.faceOf d, M.faceOf d.symm)
  rcases dart_eq_or_eq_symm_of_edge_eq (chooseDart_edge ⟨d.edge, d.adj⟩) with h | h
  · rw [h]
  · rw [h, Dart.symm_symm, Sym2.eq_swap]

/-- Canonical bijection between primal edges and dual edges when `M` has no dual loops and no
parallel dual edges. -/
noncomputable def dualEdgeEquiv (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge) :
    G.edgeSet ≃ (dualGraph M).edgeSet := by
  refine Equiv.ofBijective (toDualEdgeVal M hno_loop) ⟨?_, ?_⟩
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    let d₁ : G.Dart := ⟨(u₁, v₁), he₁⟩
    let d₂ : G.Dart := ⟨(u₂, v₂), he₂⟩
    have hval := congrArg Subtype.val hEq
    change (toDualEdgeVal M hno_loop ⟨d₁.edge, d₁.adj⟩).val =
      (toDualEdgeVal M hno_loop ⟨d₂.edge, d₂.adj⟩).val at hval
    rw [toDualEdgeVal_dart, toDualEdgeVal_dart] at hval
    apply Subtype.ext
    change d₁.edge = d₂.edge
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hno_multi d₁ d₂ h1 h2
    · have := hno_multi d₁ d₂.symm h1 (by simpa using h2)
      simpa only [Dart.edge_symm] using this
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ f₁ f₂ =>
    obtain ⟨_, d, h1, h2⟩ := (dualGraph_adj_iff M).mp he
    refine ⟨⟨d.edge, d.adj⟩, Subtype.ext ?_⟩
    rw [toDualEdgeVal_dart, h1, h2]

lemma dualEdgeEquiv_apply_dart (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (d : G.Dart) :
    (dualEdgeEquiv M hno_loop hno_multi ⟨d.edge, d.adj⟩).val =
      s(M.faceOf d, M.faceOf d.symm) :=
  toDualEdgeVal_dart M hno_loop d

lemma dualEdgeEquiv_smul (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (g : orientPresAut M) (e : G.edgeSet) :
    (dualEdgeEquiv M hno_loop hno_multi
      (@HSMul.hSMul _ _ _ (@instHSMul _ _ (edgeMulAction G (orientPresAut M)).toSMul) g e)).val =
      Sym2.map (g • ·) (dualEdgeEquiv M hno_loop hno_multi e).val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  let d : G.Dart := ⟨(u, v), he⟩
  let dg : G.Dart := RotationMap.isoDartEquiv g.val d
  have h1 : (⟨Sym2.map (g • ·) d.edge, (IsIsometricAction.adj_smul_iff g).mpr he⟩ : G.edgeSet) =
      ⟨dg.edge, dg.adj⟩ := Subtype.ext rfl
  change (dualEdgeEquiv M hno_loop hno_multi
      ⟨Sym2.map (g • ·) d.edge, (IsIsometricAction.adj_smul_iff g).mpr he⟩).val =
    Sym2.map (g • ·) (dualEdgeEquiv M hno_loop hno_multi ⟨d.edge, d.adj⟩).val
  rw [h1, dualEdgeEquiv_apply_dart, dualEdgeEquiv_apply_dart]
  change s(M.faceOf dg, M.faceOf dg.symm) = s(g • M.faceOf d, g • M.faceOf d.symm)
  rfl

/-- Locally finite `G` with finitely many `orientPresAut M`-vertex orbits has finitely many
dual edge orbits. -/
theorem finite_dualEdgeOrbits (M : RotationMap G) [G.LocallyFinite]
    [Finite (MulAction.orbitRel.Quotient (orientPresAut M) V)]
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge) :
    Finite (EdgeOrbits (dualGraph M) (orientPresAut M)) := by
  have _ : Finite (EdgeOrbits G (orientPresAut M)) := finite_edgeOrbits_of_locallyFinite
  let eEquiv := dualEdgeEquiv M hno_loop hno_multi
  let _ : MulAction (orientPresAut M) G.edgeSet := edgeMulAction G (orientPresAut M)
  let _ : MulAction (orientPresAut M) (dualGraph M).edgeSet :=
    edgeMulAction (dualGraph M) (orientPresAut M)
  let φ : EdgeOrbits G (orientPresAut M) → EdgeOrbits (dualGraph M) (orientPresAut M) :=
    Quotient.map eEquiv fun e₁ e₂ ⟨g, hg⟩ ↦ ⟨g, by
      dsimp only at hg ⊢
      apply Subtype.ext
      rw [← hg]
      exact (dualEdgeEquiv_smul M hno_loop hno_multi g e₂).symm⟩
  have hsurj : Function.Surjective φ := by
    intro q
    induction q using Quotient.inductionOn with | _ e =>
    refine ⟨Quotient.mk _ (eEquiv.symm e), ?_⟩
    change Quotient.mk _ (eEquiv (eEquiv.symm e)) = Quotient.mk _ e
    rw [eEquiv.apply_symm_apply]
  exact Finite.of_surjective φ hsurj

/-- The finite set of faces incident to a vertex `v` in a locally finite graph. -/
noncomputable def incidentFacesFinset (M : RotationMap G) [G.LocallyFinite] (v : V) :
    Finset M.Face := by
  classical
  exact (G.neighborFinset v).attach.image fun w ↦
    M.faceOf ⟨(v, w.val), (mem_neighborFinset G v w.val).mp w.property⟩

lemma mem_incidentFacesFinset_iff (M : RotationMap G) [G.LocallyFinite] (v : V) (f : M.Face) :
    f ∈ incidentFacesFinset M v ↔ ∃ d : G.Dart, d.fst = v ∧ M.faceOf d = f := by
  classical
  simp only [incidentFacesFinset, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨⟨(v, w), (mem_neighborFinset G v w).mp hw⟩, rfl, rfl⟩
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨d.snd, (mem_neighborFinset G d.fst d.snd).mpr d.adj, rfl⟩

lemma faceOf_mem_incidentFacesFinset_fst (M : RotationMap G) [G.LocallyFinite] (d : G.Dart) :
    M.faceOf d ∈ incidentFacesFinset M d.fst :=
  (mem_incidentFacesFinset_iff M d.fst (M.faceOf d)).mpr ⟨d, rfl, rfl⟩

lemma faceOf_symm_mem_incidentFacesFinset_fst (M : RotationMap G) [G.LocallyFinite] (d : G.Dart) :
    M.faceOf d.symm ∈ incidentFacesFinset M d.fst :=
  (mem_incidentFacesFinset_iff M d.fst (M.faceOf d.symm)).mpr
    ⟨M.rot d, M.fst_rot d, M.faceOf_rot_symm d⟩

lemma faceOf_mem_incidentFacesFinset_snd (M : RotationMap G) [G.LocallyFinite] (d : G.Dart) :
    M.faceOf d ∈ incidentFacesFinset M d.snd := by
  have h := faceOf_symm_mem_incidentFacesFinset_fst M d.symm
  simpa only [Dart.symm_symm, Dart.fst_symm] using h

lemma faceOf_symm_mem_incidentFacesFinset_snd (M : RotationMap G) [G.LocallyFinite] (d : G.Dart) :
    M.faceOf d.symm ∈ incidentFacesFinset M d.snd :=
  faceOf_mem_incidentFacesFinset_fst M d.symm

lemma mem_incidentFacesFinset_smul_iff (M : RotationMap G) [G.LocallyFinite]
    (g : orientPresAut M) (v : V) (f : M.Face) :
    f ∈ incidentFacesFinset M v ↔ g • f ∈ incidentFacesFinset M (g • v) := by
  simp only [mem_incidentFacesFinset_iff]
  constructor
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨RotationMap.isoDartEquiv g.val d, rfl, rfl⟩
  · rintro ⟨d, hfst, hface⟩
    refine ⟨RotationMap.isoDartEquiv g⁻¹.val d, ?_, ?_⟩
    · change g⁻¹.val d.fst = v
      rw [hfst]; exact g.val.symm_apply_apply v
    · apply MulAction.injective g; dsimp only
      rw [orientPresAut_smul_faceOf, orientPresAut_isoDartEquiv_cancel, hface]

end DualGraphStructure

/-! ### 2. Primal Boundary, `ZMod 2` Even-Degree Decomposition, and Dual Bonds -/

section PrimalBoundaryAndCycleSpan

variable {V : Type u} {G : SimpleGraph V}

/-- The primal edge set corresponding to the dual edge boundary of a face subset `A`. -/
def primalBoundary (M : RotationMap G) (A : Set M.Face) : Set (Sym2 V) :=
  {e : Sym2 V | ∃ d : G.Dart, d.edge = e ∧ M.faceOf d ∈ A ∧ M.faceOf d.symm ∉ A}

lemma primalBoundary_subset_edgeSet (M : RotationMap G) (A : Set M.Face) :
    primalBoundary M A ⊆ G.edgeSet := by
  rintro e ⟨d, rfl, _, _⟩
  exact d.adj

lemma mem_primalBoundary_dart (M : RotationMap G) (A : Set M.Face) (d : G.Dart) :
    d.edge ∈ primalBoundary M A ↔ (M.faceOf d ∈ A ↔ M.faceOf d.symm ∉ A) := by
  constructor
  · rintro ⟨d', hd', h1, h2⟩
    rcases dart_eq_or_eq_symm_of_edge_eq hd' with rfl | rfl
    · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
    · simp only [Dart.symm_symm] at h2
      exact ⟨fun h ↦ (h2 h).elim, fun h ↦ (h h1).elim⟩
  · intro hiff
    by_cases h1 : M.faceOf d ∈ A
    · exact ⟨d, rfl, h1, hiff.mp h1⟩
    · have h2 : M.faceOf d.symm ∈ A := by by_contra hn; exact h1 (hiff.mpr hn)
      exact ⟨d.symm, Dart.edge_symm d, h2, by simpa using h1⟩

@[simp]
lemma primalBoundary_compl (M : RotationMap G) (A : Set M.Face) :
    primalBoundary M Aᶜ = primalBoundary M A := by
  ext e
  constructor
  · rintro ⟨d, rfl, h1, h2⟩
    exact ⟨d.symm, Dart.edge_symm d, Classical.not_not.mp h2, by simpa using h1⟩
  · rintro ⟨d, rfl, h1, h2⟩
    exact ⟨d.symm, Dart.edge_symm d, h2, by simpa using h1⟩

lemma dualEdgeEquiv_mem_edgeBoundary_iff (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (A : Set M.Face) (e : G.edgeSet) :
    (dualEdgeEquiv M hno_loop hno_multi e).val ∈ (dualGraph M).paEdgeBdy A ↔
      e.val ∈ primalBoundary M A := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with | _ u v =>
  let d : G.Dart := ⟨(u, v), he⟩
  change (dualEdgeEquiv M hno_loop hno_multi ⟨d.edge, d.adj⟩).val ∈ (dualGraph M).paEdgeBdy A ↔
    d.edge ∈ primalBoundary M A
  rw [dualEdgeEquiv_apply_dart, mem_edgeBoundary_pair, mem_primalBoundary_dart]
  have hadj : (dualGraph M).Adj (M.faceOf d) (M.faceOf d.symm) := ⟨hno_loop d, d, rfl, rfl⟩
  simp only [hadj, true_and, Set.mem_compl_iff]
  tauto

lemma primalBoundary_image_dualEdgeEquiv (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (A : Set M.Face) :
    (Subtype.val ∘ dualEdgeEquiv M hno_loop hno_multi) ''
        {e : G.edgeSet | e.val ∈ primalBoundary M A} =
      (dualGraph M).paEdgeBdy A := by
  ext f
  constructor
  · rintro ⟨e, he, rfl⟩
    exact (dualEdgeEquiv_mem_edgeBoundary_iff M hno_loop hno_multi A e).mpr he
  · intro hf
    have hf_edge : f ∈ (dualGraph M).edgeSet := hf.1
    let e := (dualEdgeEquiv M hno_loop hno_multi).symm ⟨f, hf_edge⟩
    refine ⟨e, ?_, by simp [e]⟩
    have hmem := (dualEdgeEquiv_mem_edgeBoundary_iff M hno_loop hno_multi A e).mp
    simp only [e, Equiv.apply_symm_apply] at hmem
    exact hmem hf

lemma primalBoundary_finite_iff (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (A : Set M.Face) :
    (primalBoundary M A).Finite ↔ ((dualGraph M).paEdgeBdy A).Finite := by
  have hval : Subtype.val '' {e : G.edgeSet | e.val ∈ primalBoundary M A} = primalBoundary M A := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx; exact ⟨⟨x, primalBoundary_subset_edgeSet M A hx⟩, hx, rfl⟩
  rw [← hval, ← primalBoundary_image_dualEdgeEquiv M hno_loop hno_multi A]
  have hinj1 : Function.Injective (Subtype.val : G.edgeSet → Sym2 V) := Subtype.val_injective
  have hinj2 : Function.Injective (Subtype.val ∘ dualEdgeEquiv M hno_loop hno_multi) :=
    Subtype.val_injective.comp (dualEdgeEquiv M hno_loop hno_multi).injective
  rw [Set.finite_image_iff hinj1.injOn, Set.finite_image_iff hinj2.injOn]

lemma primalBoundary_ncard_eq (M : RotationMap G)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (A : Set M.Face) :
    (primalBoundary M A).ncard = ((dualGraph M).paEdgeBdy A).ncard := by
  have hval : Subtype.val '' {e : G.edgeSet | e.val ∈ primalBoundary M A} = primalBoundary M A := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx; exact ⟨⟨x, primalBoundary_subset_edgeSet M A hx⟩, hx, rfl⟩
  rw [← hval, ← primalBoundary_image_dualEdgeEquiv M hno_loop hno_multi A,
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _
      (Subtype.val_injective.comp (dualEdgeEquiv M hno_loop hno_multi).injective)]

/-- The `ZMod 2` indicator vector of `primalBoundary M A`. -/
noncomputable def primalBoundaryVec (M : RotationMap G) (A : Set M.Face) (e : Sym2 V) : ZMod 2 :=
  @ite _ (e ∈ primalBoundary M A) (Classical.propDecidable _) (1 : ZMod 2) 0

lemma primalBoundaryVec_dart (M : RotationMap G) (A : Set M.Face) (d : G.Dart) :
    primalBoundaryVec M A d.edge =
      @ite _ (M.faceOf d ∈ A) (Classical.propDecidable _) (1 : ZMod 2) 0 +
      @ite _ (M.faceOf d.symm ∈ A) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
  unfold primalBoundaryVec
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [mem_primalBoundary_dart]
  by_cases h1 : M.faceOf d ∈ A <;> by_cases h2 : M.faceOf d.symm ∈ A <;> simp [h1, h2, h11]

lemma primalBoundaryVec_eq_zero_of_notMem_edgeSet (M : RotationMap G) (A : Set M.Face)
    {e : Sym2 V} (he : e ∉ G.edgeSet) : primalBoundaryVec M A e = 0 := by
  unfold primalBoundaryVec
  have hn : e ∉ primalBoundary M A := fun h ↦ he (primalBoundary_subset_edgeSet M A h)
  simp [hn]

@[simp]
lemma primalBoundaryVec_compl (M : RotationMap G) (A : Set M.Face) :
    primalBoundaryVec M Aᶜ = primalBoundaryVec M A := by
  ext e; unfold primalBoundaryVec; rw [primalBoundary_compl]

@[simp]
lemma primalBoundaryVec_empty (M : RotationMap G) :
    primalBoundaryVec M ∅ = 0 := by
  ext e
  unfold primalBoundaryVec
  have hn : e ∉ primalBoundary M ∅ := by rintro ⟨_, _, h, _⟩; exact h
  simp [hn]

@[simp]
lemma primalBoundaryVec_univ (M : RotationMap G) :
    primalBoundaryVec M Set.univ = 0 := by
  rw [← Set.compl_empty, primalBoundaryVec_compl, primalBoundaryVec_empty]

lemma primalBoundaryVec_disjoint_union (M : RotationMap G) {X Y : Set M.Face}
    (hdisj : Disjoint X Y) :
    primalBoundaryVec M (X ∪ Y) = primalBoundaryVec M X + primalBoundaryVec M Y := by
  ext e
  by_cases he : e ∈ G.edgeSet
  · induction e using Sym2.ind with | _ u v =>
    let d : G.Dart := ⟨(u, v), he⟩
    change primalBoundaryVec M (X ∪ Y) d.edge =
      primalBoundaryVec M X d.edge + primalBoundaryVec M Y d.edge
    rw [primalBoundaryVec_dart, primalBoundaryVec_dart, primalBoundaryVec_dart]
    have hsplit : ∀ f : M.Face,
        @ite _ (f ∈ X ∪ Y) (Classical.propDecidable _) (1 : ZMod 2) 0 =
          @ite _ (f ∈ X) (Classical.propDecidable _) (1 : ZMod 2) 0 +
          @ite _ (f ∈ Y) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
      intro f
      by_cases hx : f ∈ X
      · have hy : f ∉ Y := Set.disjoint_left.mp hdisj hx
        simp [hx, hy]
      · by_cases hy : f ∈ Y <;> simp [hx, hy]
    rw [hsplit (M.faceOf d), hsplit (M.faceOf d.symm)]
    ring
  · change primalBoundaryVec M (X ∪ Y) e = primalBoundaryVec M X e + primalBoundaryVec M Y e
    rw [primalBoundaryVec_eq_zero_of_notMem_edgeSet M (X ∪ Y) he,
      primalBoundaryVec_eq_zero_of_notMem_edgeSet M X he,
      primalBoundaryVec_eq_zero_of_notMem_edgeSet M Y he, add_zero]

lemma primalBoundaryVec_inter_add_sdiff (M : RotationMap G) (A B : Set M.Face) :
    primalBoundaryVec M (A ∩ B) + primalBoundaryVec M (A \ B) = primalBoundaryVec M A := by
  rw [← primalBoundaryVec_disjoint_union M disjoint_inf_sdiff, Set.inter_union_sdiff]

lemma primalBoundaryVec_union_add_sdiff (M : RotationMap G) (A B : Set M.Face) :
    primalBoundaryVec M (A ∪ B) + primalBoundaryVec M (B \ A) = primalBoundaryVec M A := by
  have hun : primalBoundaryVec M (A ∪ B) =
      primalBoundaryVec M A + primalBoundaryVec M (B \ A) := by
    rw [← Set.union_sdiff_self, primalBoundaryVec_disjoint_union M disjoint_sdiff_self_right]
  rw [hun, add_assoc]
  ext e
  have h2 : primalBoundaryVec M (B \ A) e + primalBoundaryVec M (B \ A) e = 0 :=
    CharTwo.add_self_eq_zero _
  change primalBoundaryVec M A e +
      (primalBoundaryVec M (B \ A) e + primalBoundaryVec M (B \ A) e) =
    primalBoundaryVec M A e
  rw [h2, add_zero]

lemma primalBoundaryVec_smul (M : RotationMap G) (g : orientPresAut M) (A : Set M.Face)
    (e : Sym2 V) :
    primalBoundaryVec M ((g • ·) '' A) e = primalBoundaryVec M A (Sym2.map (g⁻¹ • ·) e) := by
  unfold primalBoundaryVec
  have hiff : e ∈ primalBoundary M ((g • ·) '' A) ↔ Sym2.map (g⁻¹ • ·) e ∈ primalBoundary M A := by
    constructor
    · rintro ⟨d, rfl, h1, h2⟩
      refine ⟨RotationMap.isoDartEquiv g⁻¹.val d, rfl, ?_, ?_⟩
      · obtain ⟨f, hfA, hfEq⟩ := h1
        have hEq : M.faceOf (RotationMap.isoDartEquiv g⁻¹.val d) = f := by
          apply MulAction.injective g; dsimp only
          rw [orientPresAut_smul_faceOf, orientPresAut_isoDartEquiv_cancel]; exact hfEq.symm
        rwa [hEq]
      · intro hmem
        apply h2
        refine ⟨M.faceOf (RotationMap.isoDartEquiv g⁻¹.val d).symm, hmem, ?_⟩
        dsimp only
        rw [orientPresAut_smul_faceOf]
        have hs : (RotationMap.isoDartEquiv g⁻¹.val d).symm =
            RotationMap.isoDartEquiv g⁻¹.val d.symm := rfl
        rw [hs, orientPresAut_isoDartEquiv_cancel]
    · rintro ⟨d, hdEq, h1, h2⟩
      have heEq : (RotationMap.isoDartEquiv g.val d).edge = e := by
        change Sym2.map (g • ·) d.edge = e
        rw [hdEq, Sym2.map_map]
        have hcomp : ((g • ·) ∘ (g⁻¹ • ·) : V → V) = id := funext (smul_inv_smul g)
        rw [hcomp, Sym2.map_id]; rfl
      refine ⟨RotationMap.isoDartEquiv g.val d, heEq, ⟨M.faceOf d, h1, rfl⟩, ?_⟩
      rintro ⟨f, hfA, hfEq⟩
      have hsym : M.faceOf (RotationMap.isoDartEquiv g.val d).symm = g • M.faceOf d.symm := rfl
      rw [hsym] at hfEq
      exact h2 (MulAction.injective g hfEq ▸ hfA)
  by_cases h : e ∈ primalBoundary M ((g • ·) '' A)
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- **Even-degree property of primal boundaries**: for every vertex `v`, the sum of
`primalBoundaryVec M A s(v, w)` over all neighbors `w` of `v` vanishes in `ZMod 2`. -/
lemma sum_neighbor_primalBoundaryVec_eq_zero (M : RotationMap G) [G.LocallyFinite]
    (A : Set M.Face) (v : V) :
    ∑ w ∈ G.neighborFinset v, primalBoundaryVec M A s(v, w) = 0 := by
  classical
  let Nv := {w : V // w ∈ G.neighborFinset v}
  let dOf : Nv → G.Dart := fun x ↦ ⟨(v, x.val), (mem_neighborFinset G v x.val).mp x.property⟩
  have hrot_adj : ∀ x : Nv, G.Adj v (M.rot (dOf x)).snd := fun x ↦ by
    have hfst : (M.rot (dOf x)).fst = v := M.fst_rot (dOf x)
    exact hfst ▸ (M.rot (dOf x)).adj
  have hrot_inv_adj : ∀ x : Nv, G.Adj v (M.rot⁻¹ (dOf x)).snd := fun x ↦ by
    have hfst : (M.rot⁻¹ (dOf x)).fst = v := M.fst_rot_inv (dOf x)
    exact hfst ▸ (M.rot⁻¹ (dOf x)).adj
  let σ : Nv ≃ Nv :=
    { toFun := fun x ↦ ⟨(M.rot (dOf x)).snd, (mem_neighborFinset G v _).mpr (hrot_adj x)⟩
      invFun := fun x ↦ ⟨(M.rot⁻¹ (dOf x)).snd, (mem_neighborFinset G v _).mpr (hrot_inv_adj x)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have h1 : dOf ⟨(M.rot (dOf x)).snd, (mem_neighborFinset G v _).mpr (hrot_adj x)⟩ =
            M.rot (dOf x) := Dart.ext _ _ (Prod.ext (M.fst_rot (dOf x)).symm rfl)
        change (M.rot⁻¹ (dOf _)).snd = x.val
        rw [h1, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      right_inv := fun x ↦ by
        apply Subtype.ext
        have h1 : dOf ⟨(M.rot⁻¹ (dOf x)).snd, (mem_neighborFinset G v _).mpr (hrot_inv_adj x)⟩ =
            M.rot⁻¹ (dOf x) := Dart.ext _ _ (Prod.ext (M.fst_rot_inv (dOf x)).symm rfl)
        change (M.rot (dOf _)).snd = x.val
        rw [h1, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] }
  have hdσ : ∀ x : Nv, dOf (σ x) = M.rot (dOf x) := fun x ↦
    Dart.ext _ _ (Prod.ext (M.fst_rot (dOf x)).symm rfl)
  let χ : M.Face → ZMod 2 := fun f ↦ @ite _ (f ∈ A) (Classical.propDecidable _) (1 : ZMod 2) 0
  rw [← Finset.sum_attach (G.neighborFinset v)]
  have hterm : ∀ x : Nv, primalBoundaryVec M A s(v, x.val) =
      χ (M.faceOf (dOf x)) + χ (M.faceOf (dOf (σ x))) := by
    intro x
    change primalBoundaryVec M A (dOf x).edge = _
    rw [primalBoundaryVec_dart, hdσ, M.faceOf_rot_symm]
  trans ∑ x : Nv, (χ (M.faceOf (dOf x)) + χ (M.faceOf (dOf (σ x))))
  · exact Finset.sum_congr rfl fun x _ ↦ hterm x
  · rw [Finset.sum_add_distrib, Fintype.sum_equiv σ _ (fun x ↦ χ (M.faceOf (dOf x))) (fun _ ↦ rfl)]
    exact CharTwo.add_self_eq_zero _

/-- Even-degree property for arbitrary walks in `ZMod 2`. -/
lemma sum_neighbor_walkEdgeParity_walk [G.LocallyFinite]
    {a b : V} (p : G.Walk a b) (v : V) :
    ∑ w ∈ G.neighborFinset v, walkEdgeParity p s(v, w) =
      @ite _ (v = a) (Classical.propDecidable _) (1 : ZMod 2) 0 +
      @ite _ (v = b) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
  classical
  induction p with
  | @nil a =>
    simp only [walkEdgeParity_nil, Finset.sum_const_zero]
    exact (CharTwo.add_self_eq_zero _).symm
  | @cons x y z hxy q ih =>
    simp only [walkEdgeParity_cons, Finset.sum_add_distrib, ih]
    have hstep :
        ∑ w ∈ G.neighborFinset v,
          @ite _ (s(v, w) = s(x, y)) (Classical.propDecidable _) (1 : ZMod 2) 0 =
        @ite _ (v = x) (Classical.propDecidable _) (1 : ZMod 2) 0 +
        @ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
      by_cases hvx : v = x
      · subst hvx
        have hne : v ≠ y := hxy.ne
        have hyN : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr hxy
        have hcongr : ∀ w ∈ G.neighborFinset v,
            @ite _ (s(v, w) = s(v, y)) (Classical.propDecidable _) (1 : ZMod 2) 0 =
              if w = y then (1 : ZMod 2) else 0 := by
          intro w _
          have hiff : s(v, w) = s(v, y) ↔ w = y := by
            rw [Sym2.eq_iff]
            exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (hne h2.1).elim),
              fun h ↦ Or.inl ⟨rfl, h⟩⟩
          by_cases hwy : w = y <;> simp [hiff, hwy]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp [hyN, hne]
      · by_cases hvy : v = y
        · subst hvy
          have hne : x ≠ v := hxy.ne
          have hxN : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr hxy.symm
          have hcongr : ∀ w ∈ G.neighborFinset v,
              @ite _ (s(v, w) = s(x, v)) (Classical.propDecidable _) (1 : ZMod 2) 0 =
                if w = x then (1 : ZMod 2) else 0 := by
            intro w _
            have hiff : s(v, w) = s(x, v) ↔ w = x := by
              rw [Sym2.eq_iff]
              exact ⟨fun h ↦ h.elim (fun h1 ↦ (hvx h1.1).elim) (fun h2 ↦ h2.2),
                fun h ↦ Or.inr ⟨rfl, h⟩⟩
            by_cases hwx : w = x <;> simp [hiff, hwx]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
          simp [hxN, hvx]
        · have hzero : ∀ w ∈ G.neighborFinset v,
              @ite _ (s(v, w) = s(x, y)) (Classical.propDecidable _) (1 : ZMod 2) 0 = 0 := by
            intro w _
            have hne : s(v, w) ≠ s(x, y) := by
              intro hEq
              rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hvx h1
              · exact hvy h1
            simp [hne]
          rw [Finset.sum_eq_zero hzero]
          simp [hvx, hvy]
    rw [hstep]
    have hcancel :
        (@ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0) +
        (@ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0) = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      (@ite _ (v = x) (Classical.propDecidable _) (1 : ZMod 2) 0 +
          @ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0) +
        (@ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0 +
          @ite _ (v = z) (Classical.propDecidable _) (1 : ZMod 2) 0)
        = @ite _ (v = x) (Classical.propDecidable _) (1 : ZMod 2) 0 +
          ((@ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0 +
            @ite _ (v = y) (Classical.propDecidable _) (1 : ZMod 2) 0) +
            @ite _ (v = z) (Classical.propDecidable _) (1 : ZMod 2) 0) := by ring
      _ = @ite _ (v = x) (Classical.propDecidable _) (1 : ZMod 2) 0 +
          @ite _ (v = z) (Classical.propDecidable _) (1 : ZMod 2) 0 := by rw [hcancel, zero_add]

lemma sum_neighbor_walkEdgeParity_eq_zero [G.LocallyFinite]
    {u : V} (c : G.Walk u u) (v : V) :
    ∑ w ∈ G.neighborFinset v, walkEdgeParity c s(v, w) = 0 := by
  rw [sum_neighbor_walkEdgeParity_walk c v]
  exact CharTwo.add_self_eq_zero _

/-- An edge-parity vector `f : Sym2 V → ZMod 2` lies in the `ZMod 2`-span of closed walks of length
at most `m`. -/
def InCycleSpanLe (G : SimpleGraph V) (m : ℕ) (f : Sym2 V → ZMod 2) : Prop :=
  ∃ (n : ℕ) (v : Fin n → V) (c : ∀ i : Fin n, G.Walk (v i) (v i)),
    (∀ i, (c i).length ≤ m) ∧ ∀ e : Sym2 V, f e = ∑ i : Fin n, walkEdgeParity (c i) e

lemma InCycleSpanLe.zero (G : SimpleGraph V) (m : ℕ) : InCycleSpanLe G m 0 :=
  ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun _ ↦ by simp⟩

lemma InCycleSpanLe.mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {f : Sym2 V → ZMod 2}
    (hf : InCycleSpanLe G m₁ f) : InCycleSpanLe G m₂ f := by
  obtain ⟨n, v, c, hlen, hsum⟩ := hf
  exact ⟨n, v, c, fun i ↦ (hlen i).trans hm, hsum⟩

lemma InCycleSpanLe.of_walk {u : V} (c : G.Walk u u) {m : ℕ} (hc : c.length ≤ m) :
    InCycleSpanLe G m (walkEdgeParity c) :=
  ⟨1, fun _ ↦ u, fun _ ↦ c, fun _ ↦ hc, fun e ↦ by simp⟩

lemma walkEdgeParity_copy {a b a' b' : V} (p : G.Walk a b) (ha : a = a') (hb : b = b')
    (e : Sym2 V) : walkEdgeParity (p.copy ha hb) e = walkEdgeParity p e := by
  subst ha; subst hb; rfl

lemma InCycleSpanLe.add {m : ℕ} {f₁ f₂ : Sym2 V → ZMod 2}
    (h1 : InCycleSpanLe G m f₁) (h2 : InCycleSpanLe G m f₂) :
    InCycleSpanLe G m (f₁ + f₂) := by
  obtain ⟨n₁, v₁, c₁, hlen₁, hsum₁⟩ := h1
  obtain ⟨n₂, v₂, c₂, hlen₂, hsum₂⟩ := h2
  let v : Fin (n₁ + n₂) → V := Fin.addCases v₁ v₂
  let c : ∀ i : Fin (n₁ + n₂), G.Walk (v i) (v i) :=
    Fin.addCases (motive := fun i ↦ G.Walk (v i) (v i))
      (fun j ↦ (c₁ j).copy (by simp [v]) (by simp [v]))
      (fun j ↦ (c₂ j).copy (by simp [v]) (by simp [v]))
  refine ⟨n₁ + n₂, v, c, fun i ↦ ?_, fun e ↦ ?_⟩
  · refine Fin.addCases (motive := fun j ↦ (c j).length ≤ m) ?_ ?_ i
    · intro j; simp only [c, Fin.addCases_left, Walk.length_copy]; exact hlen₁ j
    · intro j; simp only [c, Fin.addCases_right, Walk.length_copy]; exact hlen₂ j
  · change f₁ e + f₂ e = ∑ i : Fin (n₁ + n₂), walkEdgeParity (c i) e
    rw [Fin.sum_univ_add, hsum₁ e, hsum₂ e]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [c, Fin.addCases_left, walkEdgeParity_copy]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [c, Fin.addCases_right, walkEdgeParity_copy]

lemma walkEdgeParity_map_iso {Γ : Type*} [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ]
    (g : Γ) {a b : V} (p : G.Walk a b) (e : Sym2 V) :
    walkEdgeParity (p.map (G.mulActionIso g).toHom) e =
      walkEdgeParity p (Sym2.map (g⁻¹ • ·) e) := by
  induction p with
  | nil => rfl
  | @cons x y z hxy q ih =>
    rw [Walk.map_cons, walkEdgeParity_cons, walkEdgeParity_cons, ih]
    congr 1
    have hiff : e = s(g • x, g • y) ↔ Sym2.map (g⁻¹ • ·) e = s(x, y) := by
      constructor
      · rintro rfl; change s(g⁻¹ • (g • x), g⁻¹ • (g • y)) = s(x, y)
        rw [inv_smul_smul, inv_smul_smul]
      · intro h
        have h1 := congrArg (Sym2.map (g • ·)) h
        rw [Sym2.map_map] at h1
        have hcomp : ((g • ·) ∘ (g⁻¹ • ·) : V → V) = id := funext (smul_inv_smul g)
        rw [hcomp, Sym2.map_id] at h1
        exact h1
    by_cases h : e = s(g • x, g • y)
    · have h' : e = s((G.mulActionIso g).toHom x, (G.mulActionIso g).toHom y) := h
      rw [ite_eq_left h', ite_eq_left (hiff.mp h)]
    · have h' : ¬ e = s((G.mulActionIso g).toHom x, (G.mulActionIso g).toHom y) := h
      rw [ite_eq_right h', ite_eq_right (mt hiff.mpr h)]

lemma InCycleSpanLe.smul {Γ : Type*} [Group Γ] [MulAction Γ V] [G.IsIsometricAction Γ]
    (g : Γ) {m : ℕ} {f : Sym2 V → ZMod 2} (hf : InCycleSpanLe G m f) :
    InCycleSpanLe G m (fun e ↦ f (Sym2.map (g⁻¹ • ·) e)) := by
  obtain ⟨n, v, c, hlen, hsum⟩ := hf
  refine ⟨n, fun i ↦ (G.mulActionIso g).toHom (v i),
    fun i ↦ (c i).map (G.mulActionIso g).toHom,
    fun i ↦ by rw [Walk.length_map]; exact hlen i, fun e ↦ ?_⟩
  dsimp only
  rw [hsum]
  exact Finset.sum_congr rfl fun i _ ↦ (walkEdgeParity_map_iso g (c i) e).symm

lemma walkEdgeParity_of_edges_nodup {a b : V} (p : G.Walk a b) (hnd : p.edges.Nodup) (e : Sym2 V) :
    walkEdgeParity p e = @ite _ (e ∈ p.edges) (Classical.propDecidable _) (1 : ZMod 2) 0 := by
  induction p with
  | nil => change (0 : ZMod 2) = _; simp
  | @cons x y z hxy q ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hnd
    rw [walkEdgeParity_cons, ih hnd.2, Walk.edges_cons, List.mem_cons]
    by_cases h : e = s(x, y)
    · subst h; simp [hnd.1]
    · by_cases hq : e ∈ q.edges <;> simp [h, hq]

/-- Every nonempty finite even-degree edge subset of `G` contains a nonempty closed walk with no
repeated edges. -/
lemma exists_nodup_closedWalk_of_even_finset [G.LocallyFinite] [DecidableEq V]
    {E : Finset (Sym2 V)} (hE_sub : ∀ e ∈ E, e ∈ G.edgeSet) (hE_ne : E.Nonempty)
    (heven : ∀ v : V,
      ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) = 0) :
    ∃ (u : V) (c : G.Walk u u), 1 ≤ c.length ∧ c.edges.Nodup ∧ ∀ e ∈ c.edges, e ∈ E := by
  let L : Set ℕ := {k : ℕ | ∃ (a b : V) (p : G.Walk a b),
    p.IsPath ∧ (∀ e ∈ p.edges, e ∈ E) ∧ p.length = k}
  have hL_le : ∀ k ∈ L, k ≤ E.card := by
    rintro k ⟨a, b, p, hp, hpE, rfl⟩
    have hnd : p.edges.Nodup := hp.isTrail.edges_nodup
    have hsub : p.edges.toFinset ⊆ E := fun e he ↦ hpE e (List.mem_toFinset.mp he)
    calc p.length = p.edges.length := p.length_edges.symm
      _ = p.edges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hL_fin : L.Finite := (Set.finite_le_nat E.card).subset hL_le
  have h1_mem : 1 ∈ L := by
    obtain ⟨e, he⟩ := hE_ne
    have hedge : e ∈ G.edgeSet := hE_sub e he
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := hedge
    refine ⟨a, b, Walk.cons hab Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]),
      ?_, rfl⟩
    intro x hx
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hx
    exact hx ▸ he
  obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := exists_maximal_of_strictOrder hL_fin ⟨1, h1_mem⟩
    (fun m n ↦ m < n) (fun _ _ h ↦ h.ne rfl) (fun _ _ _ _ _ _ h1 h2 ↦ lt_trans h1 h2)
  have h1_le_kmax : 1 ≤ kmax := by
    by_contra hlt
    have hk0 : kmax = 0 := by omega
    exact hkmax_max 1 h1_mem (by omega)
  obtain ⟨a, b, p, hp, hpE, hp_len⟩ := hkmax_mem
  have hprev_path : p.reverse.IsPath := hp.reverse
  have hprev_edges : ∀ e ∈ p.reverse.edges, e ∈ E := fun e he ↦
    hpE e (by rwa [Walk.edges_reverse, List.mem_reverse] at he)
  cases hpr : p.reverse with
  | nil =>
    have := congrArg Walk.length hpr
    simp only [Walk.length_reverse, Walk.length_nil] at this
    omega
  | @cons _ p' _ hbp' rest =>
    rw [hpr] at hprev_path hprev_edges
    have hbp'_E : s(b, p') ∈ E := hprev_edges s(b, p') (by simp)
    have hp'_N : p' ∈ G.neighborFinset b := (mem_neighborFinset G b p').mpr hbp'
    have hex_z : ∃ z ∈ G.neighborFinset b, z ≠ p' ∧ s(b, z) ∈ E := by
      by_contra hall
      push Not at hall
      have hsum1 : ∑ w ∈ G.neighborFinset b, (if s(b, w) ∈ E then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single p']
        · simp [hbp'_E]
        · intro w hw hne
          simp [hall w hw hne]
        · intro hnot; exact (hnot hp'_N).elim
      have h0 := heven b
      rw [hsum1] at h0
      exact one_ne_zero h0
    obtain ⟨z, hzN, hzp', hbz_E⟩ := hex_z
    have hbz : G.Adj b z := (mem_neighborFinset G b z).mp hzN
    have hz_supp : z ∈ (Walk.cons hbp' rest).support := by
      by_contra hz_not
      let pext : G.Walk z a := Walk.cons hbz.symm (Walk.cons hbp' rest)
      have hpext_path : pext.IsPath := Walk.IsPath.cons hprev_path hz_not
      have hpext_E : ∀ e ∈ pext.edges, e ∈ E := by
        intro e he
        rw [Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | he
        · rwa [Sym2.eq_swap]
        · exact hprev_edges e he
      have hlen_ext : pext.length = kmax + 1 := by
        have hlen_pr := congrArg Walk.length hpr
        simp only [Walk.length_reverse, Walk.length_cons, hp_len] at hlen_pr
        simp only [pext, Walk.length_cons]
        omega
      exact hkmax_max (kmax + 1) ⟨z, a, pext, hpext_path, hpext_E, hlen_ext⟩ (Nat.lt_succ_self kmax)
    have hz_rest : z ∈ rest.support := by
      rw [Walk.support_cons, List.mem_cons] at hz_supp
      exact hz_supp.resolve_left hbz.ne.symm
    have hrest_path : rest.IsPath := hprev_path.of_cons
    have hb_not_rest : b ∉ rest.support := by
      have hnd := hprev_path.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    let q : G.Walk p' z := rest.takeUntil z hz_rest
    have hq_path : q.IsPath := hrest_path.takeUntil hz_rest
    have hb_not_q : b ∉ q.support := fun hb ↦
      hb_not_rest (rest.support_takeUntil_subset_support hz_rest hb)
    let c : G.Walk z z := Walk.cons hbz.symm (Walk.cons hbp' q)
    have hsbp'_not_q : s(b, p') ∉ q.edges := fun hmem ↦
      hb_not_q (Walk.fst_mem_support_of_mem_edges q hmem)
    have hszb_not_q : s(z, b) ∉ q.edges := fun hmem ↦
      hb_not_q (Walk.snd_mem_support_of_mem_edges q hmem)
    have hszb_ne : s(z, b) ≠ s(b, p') := by
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbz.ne h1.symm
      · exact hzp' h1
    have hc_nd : c.edges.Nodup := by
      simp only [c, Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hszb_ne, hszb_not_q⟩, hsbp'_not_q, hq_path.isTrail.edges_nodup⟩
    have hc_E : ∀ e ∈ c.edges, e ∈ E := by
      intro e he
      simp only [c, Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | rfl | heq
      · rwa [Sym2.eq_swap]
      · exact hbp'_E
      · exact hprev_edges e (by
          rw [Walk.edges_cons, List.mem_cons]
          exact Or.inr (Walk.edges_takeUntil_subset_edges rest hz_rest heq))
    exact ⟨z, c, by simp [c], hc_nd, hc_E⟩

/-- **Cycle-span decomposition of finite even-degree edge sets**: every finite even-degree edge
subset `E ⊆ G.edgeSet` has indicator vector in `InCycleSpanLe G E.card`. -/
theorem mem_inCycleSpanLe_of_even_finset [G.LocallyFinite] [DecidableEq V] :
    ∀ (n : ℕ) (E : Finset (Sym2 V)), E.card ≤ n →
      (∀ e ∈ E, e ∈ G.edgeSet) →
      (∀ v : V, ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) = 0) →
      InCycleSpanLe G n (fun e ↦ if e ∈ E then (1 : ZMod 2) else 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcard hsub heven
    by_cases hne : E.Nonempty
    · obtain ⟨u, c, hclen, hcnd, hcE⟩ := exists_nodup_closedWalk_of_even_finset hsub hne heven
      let C : Finset (Sym2 V) := c.edges.toFinset
      have hC_sub : C ⊆ E := fun e he ↦ hcE e (List.mem_toFinset.mp he)
      have hC_card : C.card = c.length := by
        rw [List.toFinset_card_of_nodup hcnd, Walk.length_edges]
      have hclen_le : c.length ≤ n := hC_card ▸ (Finset.card_le_card hC_sub).trans hcard
      let E' : Finset (Sym2 V) := E \ C
      have hE'_card : E'.card < n := by
        have h1 : E'.card + C.card = E.card := Finset.card_sdiff_add_card_eq_card hC_sub
        omega
      have hE'_sub : ∀ e ∈ E', e ∈ G.edgeSet := fun e he ↦ hsub e (Finset.mem_sdiff.mp he).1
      have hsplit : ∀ e : Sym2 V,
          (if e ∈ E' then (1 : ZMod 2) else 0) =
            (if e ∈ E then (1 : ZMod 2) else 0) + walkEdgeParity c e := by
        intro e
        rw [walkEdgeParity_of_edges_nodup c hcnd e]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        by_cases heC : e ∈ c.edges
        · have heE : e ∈ E := hcE e heC
          have heE' : e ∉ E' := fun hm ↦ (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr heC)
          simp [heC, heE, heE', h11]
        · have heC' : e ∉ C := fun hm ↦ heC (List.mem_toFinset.mp hm)
          by_cases heE : e ∈ E
          · have heE' : e ∈ E' := Finset.mem_sdiff.mpr ⟨heE, heC'⟩
            simp [heC, heE, heE']
          · have heE' : e ∉ E' := fun hm ↦ heE (Finset.mem_sdiff.mp hm).1
            simp [heC, heE, heE']
      have hE'_even : ∀ v : V,
          ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E' then (1 : ZMod 2) else 0) = 0 := by
        intro v
        have hcongr :
            ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E' then (1 : ZMod 2) else 0) =
              ∑ w ∈ G.neighborFinset v,
                ((if s(v, w) ∈ E then (1 : ZMod 2) else 0) + walkEdgeParity c s(v, w)) :=
          Finset.sum_congr rfl fun w _ ↦ hsplit s(v, w)
        rw [hcongr, Finset.sum_add_distrib, heven v, sum_neighbor_walkEdgeParity_eq_zero c v,
          add_zero]
      have hspanE' : InCycleSpanLe G n (fun e ↦ if e ∈ E' then (1 : ZMod 2) else 0) :=
        (ih E'.card hE'_card E' le_rfl hE'_sub hE'_even).mono hE'_card.le
      have hspanC : InCycleSpanLe G n (walkEdgeParity c) := InCycleSpanLe.of_walk c hclen_le
      have hEq : (fun e ↦ if e ∈ E then (1 : ZMod 2) else 0) =
          (fun e ↦ if e ∈ E' then (1 : ZMod 2) else 0) + walkEdgeParity c := by
        ext e
        change (if e ∈ E then (1 : ZMod 2) else 0) =
          (if e ∈ E' then (1 : ZMod 2) else 0) + walkEdgeParity c e
        rw [hsplit e, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hEq]
      exact hspanE'.add hspanC
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have h0 : (fun e : Sym2 V ↦ if e ∈ (∅ : Finset (Sym2 V)) then (1 : ZMod 2) else 0) = 0 := by
        ext e; simp
      rw [h0]; exact InCycleSpanLe.zero G n

/-- Every dual cut `A` with finite dual edge boundary of size at most `m` has
`primalBoundaryVec M A` in `InCycleSpanLe G m`. -/
theorem mem_inCycleSpanLe_of_ncard_le (M : RotationMap G) [G.LocallyFinite]
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    {A : Set M.Face} (hfin : ((dualGraph M).paEdgeBdy A).Finite) {m : ℕ}
    (hle : ((dualGraph M).paEdgeBdy A).ncard ≤ m) :
    InCycleSpanLe G m (primalBoundaryVec M A) := by
  classical
  have hpfin : (primalBoundary M A).Finite :=
    (primalBoundary_finite_iff M hno_loop hno_multi A).mpr hfin
  let E : Finset (Sym2 V) := hpfin.toFinset
  have hEcard : E.card ≤ m := by
    rw [← Set.ncard_eq_toFinset_card _ hpfin, primalBoundary_ncard_eq M hno_loop hno_multi A]
    exact hle
  have hEsub : ∀ e ∈ E, e ∈ G.edgeSet := fun e he ↦
    primalBoundary_subset_edgeSet M A ((Set.Finite.mem_toFinset hpfin).mp he)
  have hind : (fun e ↦ if e ∈ E then (1 : ZMod 2) else 0) = primalBoundaryVec M A := by
    ext e
    unfold primalBoundaryVec
    by_cases h : e ∈ primalBoundary M A
    · have hE : e ∈ E := (Set.Finite.mem_toFinset hpfin).mpr h
      simp [h, hE]
    · have hE : e ∉ E := fun hm ↦ h ((Set.Finite.mem_toFinset hpfin).mp hm)
      simp [h, hE]
  have hEeven : ∀ v : V,
      ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) = 0 := by
    intro v
    have hcongr :
        ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) =
          ∑ w ∈ G.neighborFinset v, primalBoundaryVec M A s(v, w) :=
      Finset.sum_congr rfl fun w _ ↦ congrFun hind s(v, w)
    rw [hcongr]
    exact sum_neighbor_primalBoundaryVec_eq_zero M A v
  rw [← hind]
  exact mem_inCycleSpanLe_of_even_finset m E hEcard hEsub hEeven

/-- Any dual cut `A` of minimum dual boundary size among all finite-boundary cuts with
`primalBoundaryVec M A ∉ InCycleSpanLe G K₀` is a dual bond. -/
theorem dual_isBond_of_min_not_inCycleSpanLe (M : RotationMap G)
    (hconn_d : (dualGraph M).Connected) {K₀ : ℕ} {A : Set M.Face}
    (hfin : ((dualGraph M).paEdgeBdy A).Finite)
    (hnot : ¬ InCycleSpanLe G K₀ (primalBoundaryVec M A))
    (hmin : ∀ B : Set M.Face, ((dualGraph M).paEdgeBdy B).Finite →
      ¬ InCycleSpanLe G K₀ (primalBoundaryVec M B) →
      ((dualGraph M).paEdgeBdy A).ncard ≤ ((dualGraph M).paEdgeBdy B).ncard) :
    (dualGraph M).IsBond A := by
  have hAne : A.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hnot (by simpa using InCycleSpanLe.zero G K₀)
  have hAcne : Aᶜ.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp; subst hemp
    exact hnot (by simpa using InCycleSpanLe.zero G K₀)
  have hconn_side : ∀ {X : Set M.Face}, X.Nonempty → Xᶜ.Nonempty →
      ((dualGraph M).paEdgeBdy X).Finite →
      ¬ InCycleSpanLe G K₀ (primalBoundaryVec M X) →
      (∀ B : Set M.Face, ((dualGraph M).paEdgeBdy B).Finite →
        ¬ InCycleSpanLe G K₀ (primalBoundaryVec M B) →
        ((dualGraph M).paEdgeBdy X).ncard ≤ ((dualGraph M).paEdgeBdy B).ncard) →
      ((dualGraph M).induce X).Connected := by
    intro X hXne hXcne hXfin hXnot hXmin
    classical
    obtain ⟨x₀, hx₀⟩ := hXne
    let _ : Nonempty X := ⟨⟨x₀, hx₀⟩⟩
    refine ⟨?_⟩
    by_contra hnot_pre
    have hex_unreach : ∃ y : X, ¬ ((dualGraph M).induce X).Reachable ⟨x₀, hx₀⟩ y := by
      by_contra hall; push Not at hall; exact hnot_pre fun a b ↦ (hall a).symm.trans (hall b)
    obtain ⟨⟨y₀, hy₀⟩, hy₀_unreach⟩ := hex_unreach
    let C : Set M.Face :=
      {f : M.Face | ∃ hf : f ∈ X, ((dualGraph M).induce X).Reachable ⟨x₀, hx₀⟩ ⟨f, hf⟩}
    let D : Set M.Face := X \ C
    have hCX : C ⊆ X := fun _ ⟨hf, _⟩ ↦ hf
    have hCne : C.Nonempty := ⟨x₀, hx₀, Reachable.refl _⟩
    have hDne : D.Nonempty := ⟨y₀, hy₀, fun ⟨_, hr⟩ ↦ hy₀_unreach hr⟩
    have hCcne : Cᶜ.Nonempty := ⟨y₀, fun ⟨_, hr⟩ ↦ hy₀_unreach hr⟩
    have hDcne : Dᶜ.Nonempty := ⟨x₀, fun h ↦ h.2 ⟨hx₀, Reachable.refl _⟩⟩
    have hdisjCD : Disjoint C D := disjoint_sdiff_self_right
    have hunCD : C ∪ D = X := Set.union_sdiff_cancel hCX
    have hno_edge : ∀ {c d : M.Face}, c ∈ C → d ∈ D → ¬ (dualGraph M).Adj c d := by
      rintro c d ⟨hcX, hrc⟩ ⟨hdX, hdnotC⟩ hadj
      exact hdnotC ⟨hdX, hrc.trans (Adj.reachable (show ((dualGraph M).induce X).Adj
        ⟨c, hcX⟩ ⟨d, hdX⟩ from hadj))⟩
    have hbd_eq : (dualGraph M).paEdgeBdy X =
        (dualGraph M).paEdgeBdy C ∪ (dualGraph M).paEdgeBdy D := by
      ext e
      induction e using Sym2.ind with | _ u v =>
      simp only [Set.mem_union, mem_edgeBoundary_pair, Set.mem_compl_iff]
      constructor
      · rintro ⟨hadj, ⟨huX, hvX⟩ | ⟨hvX, huX⟩⟩
        · by_cases huC : u ∈ C
          · exact Or.inl ⟨hadj, Or.inl ⟨huC, fun hvC ↦ hvX (hCX hvC)⟩⟩
          · exact Or.inr ⟨hadj, Or.inl ⟨⟨huX, huC⟩, fun hvD ↦ hvX hvD.1⟩⟩
        · by_cases hvC : v ∈ C
          · exact Or.inl ⟨hadj, Or.inr ⟨hvC, fun huC ↦ huX (hCX huC)⟩⟩
          · exact Or.inr ⟨hadj, Or.inr ⟨⟨hvX, hvC⟩, fun huD ↦ huX huD.1⟩⟩
      · rintro (⟨hadj, ⟨huC, hvC⟩ | ⟨hvC, huC⟩⟩ | ⟨hadj, ⟨huD, hvD⟩ | ⟨hvD, huD⟩⟩)
        · exact ⟨hadj, Or.inl ⟨hCX huC, fun hvX ↦ hno_edge huC ⟨hvX, hvC⟩ hadj⟩⟩
        · exact ⟨hadj, Or.inr ⟨hCX hvC, fun huX ↦ hno_edge hvC ⟨huX, huC⟩ hadj.symm⟩⟩
        · refine ⟨hadj, Or.inl ⟨huD.1, fun hvX ↦ ?_⟩⟩
          exact if hvC : v ∈ C then hno_edge hvC huD hadj.symm else hvD ⟨hvX, hvC⟩
        · refine ⟨hadj, Or.inr ⟨hvD.1, fun huX ↦ ?_⟩⟩
          exact if huC : u ∈ C then hno_edge huC hvD hadj else huD ⟨huX, huC⟩
    have hbd_disj : Disjoint ((dualGraph M).paEdgeBdy C) ((dualGraph M).paEdgeBdy D) := by
      rw [Set.disjoint_left]
      intro e heC heD
      induction e using Sym2.ind with | _ u v =>
      rw [mem_edgeBoundary_pair] at heC heD
      rcases heC.2 with ⟨huC, hvC⟩ | ⟨hvC, huC⟩ <;> rcases heD.2 with ⟨huD, hvD⟩ | ⟨hvD, huD⟩
      · exact huD.2 huC
      · exact hno_edge huC hvD heC.1
      · exact hno_edge hvC huD heC.1.symm
      · exact hvD.2 hvC
    have hCfin : ((dualGraph M).paEdgeBdy C).Finite :=
      hXfin.subset (hbd_eq ▸ Set.subset_union_left)
    have hDfin : ((dualGraph M).paEdgeBdy D).Finite :=
      hXfin.subset (hbd_eq ▸ Set.subset_union_right)
    have hCpos : 0 < ((dualGraph M).paEdgeBdy C).ncard :=
      (Set.ncard_pos hCfin).mpr (paEdgeBdy_nonempty_of_conn hconn_d hCne hCcne)
    have hDpos : 0 < ((dualGraph M).paEdgeBdy D).ncard :=
      (Set.ncard_pos hDfin).mpr (paEdgeBdy_nonempty_of_conn hconn_d hDne hDcne)
    have hadd : ((dualGraph M).paEdgeBdy C).ncard + ((dualGraph M).paEdgeBdy D).ncard =
        ((dualGraph M).paEdgeBdy X).ncard := by
      rw [hbd_eq, Set.ncard_union_eq hbd_disj hCfin hDfin]
    have hCin : InCycleSpanLe G K₀ (primalBoundaryVec M C) := by
      by_contra hCnot; have := hXmin C hCfin hCnot; omega
    have hDin : InCycleSpanLe G K₀ (primalBoundaryVec M D) := by
      by_contra hDnot; have := hXmin D hDfin hDnot; omega
    have hXin : InCycleSpanLe G K₀ (primalBoundaryVec M X) := by
      rw [← hunCD, primalBoundaryVec_disjoint_union M hdisjCD]
      exact hCin.add hDin
    exact hXnot hXin
  refine ⟨hAne, hAcne, hfin,
    hconn_side hAne hAcne hfin hnot hmin,
    hconn_side hAcne (by simpa using hAne) (by simpa [paEdgeBdy_compl] using hfin)
      (by simpa [primalBoundaryVec_compl] using hnot)
      (fun B hBf hBn ↦ by simpa [paEdgeBdy_compl] using hmin B hBf hBn)⟩

/-- **Dual Bond → Single Nonempty Closed Walk**: under `hdual_sep`, the primal boundary of every
dual bond `A` is the exact edge set of a single nonempty closed walk `c` in `G`. -/
theorem dual_isBond_exists_closed_walk (M : RotationMap G) [G.LocallyFinite]
    (hconn_d : (dualGraph M).Connected)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (hdual_sep : ∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
      walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U))
    {A : Set M.Face} (hA : (dualGraph M).IsBond A) :
    ∃ (u : V) (c : G.Walk u u), 1 ≤ c.length ∧
      ∀ e : Sym2 V, e ∈ c.edges ↔ e ∈ primalBoundary M A := by
  classical
  have hpfin : (primalBoundary M A).Finite :=
    (primalBoundary_finite_iff M hno_loop hno_multi A).mpr hA.2.2.1
  let E : Finset (Sym2 V) := hpfin.toFinset
  have hEne : E.Nonempty := by
    obtain ⟨f, hf⟩ := paEdgeBdy_nonempty_of_conn hconn_d hA.1 hA.2.1
    rw [← primalBoundary_image_dualEdgeEquiv M hno_loop hno_multi A] at hf
    obtain ⟨e, he, _⟩ := hf
    exact ⟨e.val, (Set.Finite.mem_toFinset hpfin).mpr he⟩
  have hEsub : ∀ e ∈ E, e ∈ G.edgeSet := fun e he ↦
    primalBoundary_subset_edgeSet M A ((Set.Finite.mem_toFinset hpfin).mp he)
  have hEeven : ∀ v : V,
      ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) = 0 := by
    intro v
    have hcongr :
        ∑ w ∈ G.neighborFinset v, (if s(v, w) ∈ E then (1 : ZMod 2) else 0) =
          ∑ w ∈ G.neighborFinset v, primalBoundaryVec M A s(v, w) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      unfold primalBoundaryVec
      by_cases h : s(v, w) ∈ primalBoundary M A
      · simp [E, Set.Finite.mem_toFinset, h]
      · simp [E, Set.Finite.mem_toFinset, h]
    rw [hcongr]
    exact sum_neighbor_primalBoundaryVec_eq_zero M A v
  obtain ⟨u, c, hclen, hcnd, hcE⟩ := exists_nodup_closedWalk_of_even_finset hEsub hEne hEeven
  have hc_sub_bd : ∀ e ∈ c.edges, e ∈ primalBoundary M A := fun e he ↦
    (Set.Finite.mem_toFinset hpfin).mp (hcE e he)
  obtain ⟨U, hU⟩ := hdual_sep c
  have hU_dart : ∀ d : G.Dart, d.edge ∈ c.edges ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U) := by
    intro d
    rw [← hU d, walkEdgeParity_of_edges_nodup c hcnd d.edge]
    by_cases h : d.edge ∈ c.edges <;> simp [h]
  have hconst_side : ∀ {S : Set M.Face}, ((dualGraph M).induce S).Connected →
      (S = A ∨ S = Aᶜ) → ∀ f₁ ∈ S, ∀ f₂ ∈ S, (f₁ ∈ U ↔ f₂ ∈ U) := by
    intro S hS hSA f₁ hf₁ f₂ hf₂
    obtain ⟨p⟩ := hS.preconnected ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    have hwalk : ∀ {x y : S} (q : ((dualGraph M).induce S).Walk x y), (x.val ∈ U ↔ y.val ∈ U) := by
      intro x y q
      induction q with
      | nil => exact Iff.rfl
      | @cons a b _ hab _ ih =>
        obtain ⟨_, d, hd1, hd2⟩ := (dualGraph_adj_iff M).mp hab
        have hnot_bd : d.edge ∉ primalBoundary M A := by
          intro hbd
          have hiff := (mem_primalBoundary_dart M A d).mp hbd
          rw [hd1, hd2] at hiff
          rcases hSA with rfl | rfl
          · exact hiff.mp a.property b.property
          · exact a.property (hiff.mpr b.property)
        have hnot_c : d.edge ∉ c.edges := fun hm ↦ hnot_bd (hc_sub_bd d.edge hm)
        have hstep : a.val ∈ U ↔ b.val ∈ U := by
          have h := hU_dart d
          rw [hd1, hd2] at h
          exact ⟨fun ha ↦ by by_contra hb; exact hnot_c (h.mpr ⟨fun _ ↦ hb, fun _ ↦ ha⟩),
            fun hb ↦ by by_contra ha
                        exact hnot_c (h.mpr ⟨fun h1 ↦ (ha h1).elim, fun h2 ↦ (h2 hb).elim⟩)⟩
        exact hstep.trans ih
    exact hwalk p
  obtain ⟨a₀, ha₀⟩ := hA.1
  obtain ⟨b₀, hb₀⟩ := hA.2.1
  have hdiff_ab : ¬ (a₀ ∈ U ↔ b₀ ∈ U) := by
    intro heq_ab
    have hall_U : ∀ f : M.Face, f ∈ U ↔ a₀ ∈ U := by
      intro f
      by_cases hf : f ∈ A
      · exact hconst_side hA.2.2.2.1 (Or.inl rfl) f hf a₀ ha₀
      · exact (hconst_side hA.2.2.2.2 (Or.inr rfl) f hf b₀ hb₀).trans heq_ab.symm
    cases hce : c with
    | nil =>
      have := congrArg Walk.length hce
      simp only [Walk.length_nil] at this
      omega
    | @cons _ w _ huw _ =>
      let d₀ : G.Dart := ⟨(u, w), huw⟩
      have hd₀_mem : d₀.edge ∈ c.edges := by rw [hce, Walk.edges_cons]; exact List.mem_cons_self
      have hiff := (hU_dart d₀).mp hd₀_mem
      have heq_d : M.faceOf d₀ ∈ U ↔ M.faceOf d₀.symm ∈ U :=
        (hall_U (M.faceOf d₀)).trans (hall_U (M.faceOf d₀.symm)).symm
      by_cases h1 : M.faceOf d₀ ∈ U
      · exact (hiff.mp h1) (heq_d.mp h1)
      · exact h1 (hiff.mpr fun h2 ↦ h1 (heq_d.mpr h2))
  refine ⟨u, c, hclen, fun e ↦ ⟨hc_sub_bd e, fun he_bd ↦ ?_⟩⟩
  obtain ⟨d, rfl, h1, h2⟩ := he_bd
  rw [hU_dart d]
  have ha : M.faceOf d ∈ U ↔ a₀ ∈ U := hconst_side hA.2.2.2.1 (Or.inl rfl) _ h1 a₀ ha₀
  have hb : M.faceOf d.symm ∈ U ↔ b₀ ∈ U := hconst_side hA.2.2.2.2 (Or.inr rfl) _ h2 b₀ hb₀
  by_cases ha0 : a₀ ∈ U
  · have hb0 : b₀ ∉ U := fun hb0 ↦ hdiff_ab ⟨fun _ ↦ hb0, fun _ ↦ ha0⟩
    exact ⟨fun _ hb' ↦ hb0 (hb.mp hb'), fun _ ↦ ha.mpr ha0⟩
  · have hb0 : b₀ ∈ U := by
      by_contra hb0
      exact hdiff_ab ⟨fun h ↦ (ha0 h).elim, fun h ↦ (hb0 h).elim⟩
    exact ⟨fun ha' ↦ (ha0 (ha.mp ha')).elim, fun hnb ↦ (hnb (hb.mpr hb0)).elim⟩

/-- **Dual empty-vertex 3-branch witness**: for any nested family `S` of dual bonds and any empty
vertex `O` of `S.cutTree`, some primal vertex `v : V` has `incidentFacesFinset M v` meeting at
least three distinct minimal branches of `O`. -/
theorem dual_emptyVertex_witness (M : RotationMap G) [G.LocallyFinite]
    (hconn_d : (dualGraph M).Connected)
    (hno_loop : ∀ d : G.Dart, M.faceOf d ≠ M.faceOf d.symm)
    (hno_multi : ∀ d₁ d₂ : G.Dart, M.faceOf d₁ = M.faceOf d₂ →
      M.faceOf d₁.symm = M.faceOf d₂.symm → d₁.edge = d₂.edge)
    (hdual_sep : ∀ {u : V} (c : G.Walk u u), ∃ U : Set M.Face, ∀ d : G.Dart,
      walkEdgeParity c d.edge = 1 ↔ (M.faceOf d ∈ U ↔ M.faceOf d.symm ∉ U))
    (S : NestedCuts M.Face) (hbond : ∀ A ∈ S.cuts, (dualGraph M).IsBond A)
    (O : S.TreeVertex) (hemp : ∀ f : M.Face, O ≠ S.principalVertex f) :
    ∃ v : V, ∃ A₁ A₂ A₃ : Set M.Face,
      A₁ ∈ S.minimalCuts O ∧ A₂ ∈ S.minimalCuts O ∧ A₃ ∈ S.minimalCuts O ∧
      A₁ ≠ A₂ ∧ A₁ ≠ A₃ ∧ A₂ ≠ A₃ ∧
      (∃ f ∈ incidentFacesFinset M v, f ∈ A₁ᶜ) ∧
      (∃ f ∈ incidentFacesFinset M v, f ∈ A₂ᶜ) ∧
      (∃ f ∈ incidentFacesFinset M v, f ∈ A₃ᶜ) := by
  let _ : Nonempty M.Face := hconn_d.nonempty
  by_contra hno3
  have hpart := (S.emptyVertex_minimal_partition hemp).1
  have hconst_part : ∀ P ∈ S.minimalCuts O, ∃ Q ∈ S.minimalCuts O, Q ≠ P ∧
      ∀ d : G.Dart, M.faceOf d ∈ Pᶜ → M.faceOf d.symm ∈ P → M.faceOf d.symm ∈ Qᶜ := by
    intro P hPM
    have hP_bond : (dualGraph M).IsBond P := hbond P (O.sub hPM.1)
    obtain ⟨u, c, hclen, hc_iff⟩ :=
      dual_isBond_exists_closed_walk M hconn_d hno_loop hno_multi hdual_sep hP_bond
    cases hce : c with
    | nil =>
      have := congrArg Walk.length hce
      simp only [Walk.length_nil] at this
      omega
    | @cons _ w _ huw q =>
      let d₀ : G.Dart := ⟨(u, w), huw⟩
      have hd₀_bd : d₀.edge ∈ primalBoundary M P :=
        (hc_iff d₀.edge).mp (by rw [hce, Walk.edges_cons]; exact List.mem_cons_self)
      have hstart_P : ∃ f ∈ incidentFacesFinset M u, f ∈ Pᶜ := by
        have hiff := (mem_primalBoundary_dart M P d₀).mp hd₀_bd
        by_cases h1 : M.faceOf d₀ ∈ P
        · exact ⟨M.faceOf d₀.symm, faceOf_symm_mem_incidentFacesFinset_fst M d₀, hiff.mp h1⟩
        · exact ⟨M.faceOf d₀, faceOf_mem_incidentFacesFinset_fst M d₀, h1⟩
      have hstart_other : ∃ f ∈ incidentFacesFinset M u, f ∈ P := by
        have hiff := (mem_primalBoundary_dart M P d₀).mp hd₀_bd
        by_cases h1 : M.faceOf d₀ ∈ P
        · exact ⟨M.faceOf d₀, faceOf_mem_incidentFacesFinset_fst M d₀, h1⟩
        · exact ⟨M.faceOf d₀.symm, faceOf_symm_mem_incidentFacesFinset_fst M d₀,
            by by_contra h2; exact h1 (hiff.mpr h2)⟩
      obtain ⟨f₀, hf₀_inc, hf₀_P⟩ := hstart_other
      obtain ⟨Q, ⟨hQM, hf₀_Qc⟩, _⟩ := hpart f₀
      have hQP : Q ≠ P := fun hEq ↦ hf₀_Qc (hEq ▸ hf₀_P)
      have hwalk_ind : ∀ {a b : V} (p : G.Walk a b),
          (∀ e ∈ p.edges, e ∈ primalBoundary M P) →
          (∃ f ∈ incidentFacesFinset M a, f ∈ Pᶜ) →
          (∃ f ∈ incidentFacesFinset M a, f ∈ Qᶜ) →
          ∀ e ∈ p.edges, ∀ d : G.Dart, d.edge = e → M.faceOf d ∈ Pᶜ → M.faceOf d.symm ∈ Qᶜ := by
        intro a b p
        induction p with
        | nil => intro _ _ _ _ he; simp at he
        | @cons x y z hxy rest ih =>
          intro hbd hP_inc hQ_inc e he d hdEq hdPc
          let dx : G.Dart := ⟨(x, y), hxy⟩
          have hdx_bd : dx.edge ∈ primalBoundary M P := hbd dx.edge (by simp [dx])
          have hstep_dx : ∀ d' : G.Dart, d'.edge = dx.edge →
              M.faceOf d' ∈ Pᶜ → M.faceOf d'.symm ∈ Qᶜ := by
            intro d' hd'Eq hd'Pc
            have hd's_P : M.faceOf d'.symm ∈ P := by
              by_contra hn
              exact hd'Pc (((mem_primalBoundary_dart M P d').mp (hd'Eq ▸ hdx_bd)).mpr hn)
            have hd's_inc : M.faceOf d'.symm ∈ incidentFacesFinset M x := by
              rcases dart_eq_or_eq_symm_of_edge_eq hd'Eq with rfl | rfl
              · exact faceOf_symm_mem_incidentFacesFinset_fst M dx
              · simpa only [Dart.symm_symm] using faceOf_mem_incidentFacesFinset_fst M dx
            obtain ⟨R, ⟨hRM, hRc⟩, _⟩ := hpart (M.faceOf d'.symm)
            have hRP : R ≠ P := fun hEq ↦ hRc (hEq ▸ hd's_P)
            have hRQ : R = Q := by
              by_contra hne
              exact hno3 ⟨x, P, Q, R, hPM, hQM, hRM, hQP.symm, hRP.symm, fun h ↦ hne h.symm,
                hP_inc, hQ_inc, ⟨M.faceOf d'.symm, hd's_inc, hRc⟩⟩
            exact hRQ ▸ hRc
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he_rest
          · exact hstep_dx d hdEq hdPc
          · have hnext_P : ∃ f ∈ incidentFacesFinset M y, f ∈ Pᶜ := by
              have hiff := (mem_primalBoundary_dart M P dx).mp hdx_bd
              by_cases h1 : M.faceOf dx ∈ P
              · exact ⟨M.faceOf dx.symm, faceOf_symm_mem_incidentFacesFinset_snd M dx, hiff.mp h1⟩
              · exact ⟨M.faceOf dx, faceOf_mem_incidentFacesFinset_snd M dx, h1⟩
            have hnext_Q : ∃ f ∈ incidentFacesFinset M y, f ∈ Qᶜ := by
              have hiff := (mem_primalBoundary_dart M P dx).mp hdx_bd
              by_cases h1 : M.faceOf dx ∈ P
              · have h2 : M.faceOf dx.symm ∈ Pᶜ := hiff.mp h1
                have h3 : M.faceOf dx ∈ Qᶜ := by
                  simpa only [Dart.symm_symm] using hstep_dx dx.symm (Dart.edge_symm dx) h2
                exact ⟨M.faceOf dx, faceOf_mem_incidentFacesFinset_snd M dx, h3⟩
              · exact ⟨M.faceOf dx.symm, faceOf_symm_mem_incidentFacesFinset_snd M dx,
                  hstep_dx dx rfl h1⟩
            exact ih (fun e' he' ↦ hbd e' (by
                rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ he'))
              hnext_P hnext_Q e he_rest d hdEq hdPc
      refine ⟨Q, hQM, hQP, fun d hdPc hdP ↦ ?_⟩
      have hd_c : d.edge ∈ (Walk.cons huw q).edges := by
        rw [← hce, hc_iff]
        exact (mem_primalBoundary_dart M P d).mpr ⟨fun h ↦ (hdPc h).elim, fun h ↦ (h hdP).elim⟩
      exact hwalk_ind (Walk.cons huw q) (fun e he ↦ (hc_iff e).mp (hce ▸ he))
        hstart_P ⟨f₀, hf₀_inc, hf₀_Qc⟩ d.edge hd_c d rfl hdPc
  obtain ⟨f₀⟩ := hconn_d.nonempty
  obtain ⟨A, ⟨hAM, hf₀Ac⟩, _⟩ := hpart f₀
  obtain ⟨B, hBM, hBA, hA_to_B⟩ := hconst_part A hAM
  obtain ⟨C, hCM, hCB, hB_to_C⟩ := hconst_part B hBM
  have hA_bond : (dualGraph M).IsBond A := hbond A (O.sub hAM.1)
  have hCA : C = A := by
    obtain ⟨e, he⟩ := paEdgeBdy_nonempty_of_conn hconn_d hA_bond.1 hA_bond.2.1
    obtain ⟨hadj_e, f₁, f₂, rfl, hf₁A, hf₂Ac⟩ := he
    have hadj : (dualGraph M).Adj f₁ f₂ := hadj_e
    obtain ⟨_, d, hd1, hd2⟩ := (dualGraph_adj_iff M).mp hadj
    have hd_Ac : M.faceOf d.symm ∈ Aᶜ := hd2.symm ▸ hf₂Ac
    have hd_A : M.faceOf d ∈ A := hd1.symm ▸ hf₁A
    have hd_Bc : M.faceOf d ∈ Bᶜ := by
      have h1 := hA_to_B d.symm hd_Ac (by simpa only [Dart.symm_symm] using hd_A)
      simpa only [Dart.symm_symm] using h1
    have hd_B : M.faceOf d.symm ∈ B :=
      Classical.not_not.mp (Set.disjoint_left.mp
        (S.disjoint_compl_of_mem_minimalCuts hAM hBM hBA.symm) hd_Ac)
    have hd_Cc : M.faceOf d.symm ∈ Cᶜ := hB_to_C d hd_Bc hd_B
    exact (hpart (M.faceOf d.symm)).unique ⟨hCM, hd_Cc⟩ ⟨hAM, hd_Ac⟩
  rw [hCA] at hB_to_C
  have hcompl_empty : (Aᶜ ∪ Bᶜ)ᶜ = ∅ := by
    by_contra hne
    have hne' : (Aᶜ ∪ Bᶜ)ᶜ.Nonempty := Set.ne_empty_iff_nonempty.mp hne
    obtain ⟨e, he⟩ := paEdgeBdy_nonempty_of_conn hconn_d ⟨f₀, Or.inl hf₀Ac⟩ hne'
    obtain ⟨hadj_e, x, y, rfl, hx, hy⟩ := he
    have hadj : (dualGraph M).Adj x y := hadj_e
    obtain ⟨_, d, hd1, hd2⟩ := (dualGraph_adj_iff M).mp hadj
    have hyA : y ∈ A := Classical.not_not.mp (fun h ↦ hy (Or.inl h))
    have hyB : y ∈ B := Classical.not_not.mp (fun h ↦ hy (Or.inr h))
    rcases hx with hxAc | hxBc
    · exact (hA_to_B d (hd1.symm ▸ hxAc) (hd2.symm ▸ hyA)) (hd2.symm ▸ hyB)
    · exact (hB_to_C d (hd1.symm ▸ hxBc) (hd2.symm ▸ hyB)) (hd2.symm ▸ hyA)
  have huniv : Aᶜ ∪ Bᶜ = Set.univ := Set.compl_empty_iff.mp hcompl_empty
  have hdisj : Disjoint Aᶜ Bᶜ := S.disjoint_compl_of_mem_minimalCuts hAM hBM hBA.symm
  have hEq : B = Aᶜ := by
    ext f
    constructor
    · intro hfB hfA
      have : f ∈ Aᶜ ∪ Bᶜ := huniv.symm ▸ Set.mem_univ f
      rcases this with h | h
      · exact h hfA
      · exact h hfB
    · intro hfAc
      exact Classical.not_not.mp (Set.disjoint_left.mp hdisj hfAc)
  exact O.not_mem_compl hAM.1 (hEq ▸ hBM.1)

end PrimalBoundaryAndCycleSpan

end SimpleGraph
