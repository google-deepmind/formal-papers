module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.TriangleFreeGenus
public import PaperLib.Combinatorics.SurfaceEmbedding.Subdivision

import PaperLib.Combinatorics.SurfaceEmbedding.Iso
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Maximum Orientable Genus, Surface-Embedding Bridge, and Girth-4 Euler Bounds

This module develops three connected results linking combinatorial graph rotation systems
(`SimpleGraph.IsGraphRotation`, `SimpleGraph.rotationGenus`, `SimpleGraph.graphGenus`) with closed
2-cell polygonal surface embeddings (`SimpleGraph.SurfaceEmbedding`, `SimpleGraph.orientableGenus`)
on finite simple graphs:

1. **Rotation-system to surface-embedding bridge**:
   Every rotation system `ρ` on a finite connected simple graph `G` with `Nontrivial V` produces an
   orientable closed 2-cell surface embedding `hρ.toSurfaceEmbedding hconn : G.SurfaceEmbedding` of
   genus `rotationGenus G ρ`, whose faces correspond bijectively to `RotationFace G ρ` with face
   lengths matching `rotationFaceDegree`. Conversely, any orientable `Φ : G.SurfaceEmbedding` has
   `Φ.genus = rotationGenus G (Φ.toRotationMap ho).rot`, proving
   `G.orientableGenus = (G.graphGenus : ℕ∞)`.
2. **Maximum orientable genus, upper-embeddability, and quadrilateral embeddings**:
   `SimpleGraph.maxGraphGenus`, the cycle-rank Betti bound
   `2 * G.maxGraphGenus ≤ G.edgeFinset.card + 1 - Fintype.card V`, `SimpleGraph.IsUpperEmbeddable`,
   `SimpleGraph.AdmitsQuadrilateralEmbedding`, and `SimpleGraph.quadrilateralDistance`.
3. **Girth-4 Euler bounds and quadrilateral-embedding rigidity**:
   For `4 ≤ G.girth`, `|E| + 4 ≤ 2|V| + 4g`, so `1 + |E|/4 - |V|/2 ≤ g` and
   `0 ≤ G.quadrilateralDistance`, with equality on connected graphs if and only if
   `G.AdmitsQuadrilateralEmbedding`.

## Main declarations

* `SimpleGraph.IsGraphRotation.toSurfaceEmbedding`,
  `SimpleGraph.IsGraphRotation.toSurfaceEmbedding_isOrientable`,
  `SimpleGraph.IsGraphRotation.toSurfaceEmbedding_genus`,
  `SimpleGraph.IsGraphRotation.toSurfaceEmbeddingFaceEquiv`,
  `SimpleGraph.IsGraphRotation.toSurfaceEmbedding_sides`,
  `SimpleGraph.SurfaceEmbedding.genus_eq_rotationGenus_toRotationMap`,
  `SimpleGraph.orientableGenus_eq_graphGenus`.
* `SimpleGraph.maxGraphGenus`, `SimpleGraph.maxGraphGenus_def`,
  `SimpleGraph.rotationGenus_le_maxGraphGenus`,
  `SimpleGraph.exists_isGraphRotation_rotationGenus_eq_maxGraphGenus`,
  `SimpleGraph.graphGenus_le_maxGraphGenus`, `SimpleGraph.Iso.maxGraphGenus_eq`,
  `SimpleGraph.two_mul_maxGraphGenus_le_betti`,
  `SimpleGraph.IsUpperEmbeddable`, `SimpleGraph.isUpperEmbeddable_def`,
  `SimpleGraph.isUpperEmbeddable_iff`, `SimpleGraph.IsUpperEmbeddable.iso`,
  `SimpleGraph.AdmitsQuadrilateralEmbedding`, `SimpleGraph.admitsQuadrilateralEmbedding_def`,
  `SimpleGraph.admitsQuadrilateralEmbedding_iff`, `SimpleGraph.AdmitsQuadrilateralEmbedding.iso`,
  `SimpleGraph.quadrilateralDistance`, `SimpleGraph.quadrilateralDistance_def`.
* `SimpleGraph.card_edgeFinset_add_four_le_of_four_le_girth`,
  `SimpleGraph.euler_girth_le_graphGenus`, `SimpleGraph.quadrilateralDistance_nonneg`,
  `SimpleGraph.graphGenus_eq_euler_girth_iff`, `SimpleGraph.quadrilateralDistance_eq_zero_iff`.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace SimpleGraph

open Equiv Equiv.Perm MulAction TauCeti TauCeti.PolygonalComplex TauCeti.SurfaceModel

/-! ### 1. Rotation-System to Surface-Embedding Bridge -/

section SurfaceBridge

private lemma exists_adj_of_connected_nontrivial {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (u : V) : ∃ w : V, G.Adj u w := by
  obtain ⟨v, hne⟩ := exists_ne u
  obtain ⟨p⟩ := hconn.preconnected u v
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ w _ huw _ => exact ⟨w, huw⟩

private lemma nonempty_dart_of_connected_nontrivial {V : Type u} {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] : Nonempty G.Dart := by
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨w, hw⟩ := exists_adj_of_connected_nontrivial hconn u
  exact ⟨⟨(u, w), hw⟩⟩

private lemma exists_nat_pow_eq_of_sameCycle' {α : Type*} [Finite α] (π : Perm α)
    {a b : α} (hsc : π.SameCycle a b) : ∃ r : ℕ, (π ^ r) a = b := by
  set N := Function.minimalPeriod π a
  have hN_pos : 0 < N :=
    Function.minimalPeriod_pos_of_mem_periodicPts (π.injective.mem_periodicPts a)
  obtain ⟨m, hm⟩ := hsc
  let r : ℕ := (m % (N : ℤ)).toNat
  have hm_eq : m = (N : ℤ) * (m / (N : ℤ)) + (r : ℤ) := by
    have hr : (r : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
    have := Int.mul_ediv_add_emod m (N : ℤ)
    omega
  have hN_fix : (π ^ (N : ℤ)) a = a := by
    rw [zpow_natCast, Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hmul_fix : ∀ q : ℤ, (π ^ ((N : ℤ) * q)) a = a := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ t ih => rw [mul_add, mul_one, zpow_add, Perm.mul_apply, hN_fix, ih]
    | pred t ih =>
      rw [mul_sub, mul_one, zpow_sub, Perm.mul_apply]
      have hinv : (π ^ (N : ℤ))⁻¹ a = a := (π ^ (N : ℤ)).injective <| by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, hN_fix]
      rw [hinv, ih]
  exact ⟨r, by rw [← hm, hm_eq, add_comm, zpow_add, Perm.mul_apply, hmul_fix, zpow_natCast]⟩

private noncomputable def rotationFaceEquivFin {V : Type u} [Finite V]
    (G : SimpleGraph V) (ρ : Perm G.Dart) :
    Fin (Nat.card (RotationFace G ρ)) ≃ RotationFace G ρ :=
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (RotationFace G ρ) := Finite.of_surjective _ (rotationFaceOf_surjective G ρ)
  (Finite.equivFin (RotationFace G ρ)).symm

private noncomputable def rotationFaceBaseDart {V : Type u} (G : SimpleGraph V)
    (ρ : Perm G.Dart) (f : RotationFace G ρ) : G.Dart :=
  (rotationFaceOf_surjective G ρ f).choose

private lemma rotationFaceOf_baseDart {V : Type u} (G : SimpleGraph V) (ρ : Perm G.Dart)
    (f : RotationFace G ρ) : rotationFaceOf G ρ (rotationFaceBaseDart G ρ f) = f :=
  (rotationFaceOf_surjective G ρ f).choose_spec

private lemma natCard_rotationFaceFiber_eq_degree {V : Type u}
    (G : SimpleGraph V) (ρ : Perm G.Dart) [Fintype G.Dart] [DecidableEq G.Dart]
    (f : RotationFace G ρ) :
    Nat.card {d : G.Dart // rotationFaceOf G ρ d = f} = rotationFaceDegree G ρ f := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, rotationFaceDegree_def,
    rotationFaceDarts_def]

private lemma natCard_rotationFaceFiber_eq_minimalPeriod {V : Type u} [Finite V]
    (G : SimpleGraph V) (ρ : Perm G.Dart) (f : RotationFace G ρ) :
    Nat.card {d : G.Dart // rotationFaceOf G ρ d = f} =
      Function.minimalPeriod (rotationFacePerm G ρ) (rotationFaceBaseDart G ρ f) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [natCard_rotationFaceFiber_eq_degree,
    ← rotationFaceDegree_eq_minimalPeriod G ρ (rotationFaceBaseDart G ρ f),
    rotationFaceOf_baseDart]

private lemma rotationFacePerm_pow_mem_fiber {V : Type u} (G : SimpleGraph V) (ρ : Perm G.Dart)
    (d₀ : G.Dart) (k : ℕ) :
    rotationFaceOf G ρ ((rotationFacePerm G ρ ^ k) d₀) = rotationFaceOf G ρ d₀ :=
  (rotationFaceOf_eq_iff G ρ).mpr ((SameCycle.refl _ d₀).trans ⟨(k : ℤ), by simp⟩).symm

private noncomputable def rotationPolygonalComplex {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    PolygonalComplex.{u, u, 0} where
  graph := G.toSerreGraph
  Face := Fin (Nat.card (RotationFace G ρ))
  sides f :=
    Nat.card {d : G.Dart // rotationFaceOf G ρ d = rotationFaceEquivFin G ρ f}
  sides_pos f := by
    have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
    have _ : Nonempty {d : G.Dart // rotationFaceOf G ρ d = rotationFaceEquivFin G ρ f} :=
      ⟨⟨rotationFaceBaseDart G ρ (rotationFaceEquivFin G ρ f),
        rotationFaceOf_baseDart G ρ (rotationFaceEquivFin G ρ f)⟩⟩
    exact Nat.card_pos
  side f i :=
    (rotationFacePerm G ρ ^ i.val) (rotationFaceBaseDart G ρ (rotationFaceEquivFin G ρ f))
  tgt_side f i := by
    let eF := rotationFaceEquivFin G ρ
    let d₀ := rotationFaceBaseDart G ρ (eF f)
    let n := Nat.card {d : G.Dart // rotationFaceOf G ρ d = eF f}
    have hn_pos : 0 < n := by
      have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      have _ : Nonempty {d : G.Dart // rotationFaceOf G ρ d = eF f} :=
        ⟨⟨d₀, rotationFaceOf_baseDart G ρ (eF f)⟩⟩
      exact Nat.card_pos
    have _ : NeZero n := ⟨hn_pos.ne'⟩
    have hn_per : n = Function.minimalPeriod (rotationFacePerm G ρ) d₀ :=
      natCard_rotationFaceFiber_eq_minimalPeriod G ρ (eF f)
    have hval : (finRotate n i).val =
        (i.val + 1) % Function.minimalPeriod (rotationFacePerm G ρ) d₀ := by
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hn_per]
    change ((rotationFacePerm G ρ ^ i.val) d₀).snd =
      ((rotationFacePerm G ρ ^ (finRotate n i).val) d₀).fst
    rw [hval, Perm.coe_pow, Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq,
      Function.iterate_succ_apply', rotationFacePerm_fst hρ]

private lemma rotationPolygonalComplex_side_finRotate {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (f : (rotationPolygonalComplex hρ).Face)
    (i : Fin ((rotationPolygonalComplex hρ).sides f)) :
    (rotationPolygonalComplex hρ).side f (finRotate ((rotationPolygonalComplex hρ).sides f) i) =
      rotationFacePerm G ρ ((rotationPolygonalComplex hρ).side f i) := by
  let C := rotationPolygonalComplex hρ
  let eF := rotationFaceEquivFin G ρ
  let d₀ := rotationFaceBaseDart G ρ (eF f)
  have _ : NeZero (C.sides f) := ⟨(C.sides_pos f).ne'⟩
  have hn_per : C.sides f = Function.minimalPeriod (rotationFacePerm G ρ) d₀ :=
    natCard_rotationFaceFiber_eq_minimalPeriod G ρ (eF f)
  have hval : (finRotate (C.sides f) i).val =
      (i.val + 1) % Function.minimalPeriod (rotationFacePerm G ρ) d₀ := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod, ← hn_per]
  change (rotationFacePerm G ρ ^ (finRotate (C.sides f) i).val) d₀ =
    rotationFacePerm G ρ ((rotationFacePerm G ρ ^ i.val) d₀)
  rw [hval, Perm.coe_pow, Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq,
    Function.iterate_succ_apply']

private lemma rotationPolygonalComplex_outgoing_bijective {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    Function.Bijective (rotationPolygonalComplex hρ).outgoing := by
  let C := rotationPolygonalComplex hρ
  let eF := rotationFaceEquivFin G ρ
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  refine ⟨?_, ?_⟩
  · rintro ⟨f₁, i₁⟩ ⟨f₂, i₂⟩ heq
    rw [PolygonalComplex.outgoing_def C ⟨f₁, i₁⟩, PolygonalComplex.outgoing_def C ⟨f₂, i₂⟩] at heq
    change (rotationFacePerm G ρ ^ i₁.val) (rotationFaceBaseDart G ρ (eF f₁)) =
      (rotationFacePerm G ρ ^ i₂.val) (rotationFaceBaseDart G ρ (eF f₂)) at heq
    have hf : f₁ = f₂ := by
      have hq := congrArg (rotationFaceOf G ρ) heq
      rw [rotationFacePerm_pow_mem_fiber, rotationFacePerm_pow_mem_fiber,
        rotationFaceOf_baseDart, rotationFaceOf_baseDart] at hq
      exact eF.injective hq
    subst hf
    have hper1 : i₁.val < Function.minimalPeriod (rotationFacePerm G ρ)
        (rotationFaceBaseDart G ρ (eF f₁)) := by
      rw [← natCard_rotationFaceFiber_eq_minimalPeriod G ρ (eF f₁)]; exact i₁.isLt
    have hper2 : i₂.val < Function.minimalPeriod (rotationFacePerm G ρ)
        (rotationFaceBaseDart G ρ (eF f₁)) := by
      rw [← natCard_rotationFaceFiber_eq_minimalPeriod G ρ (eF f₁)]; exact i₂.isLt
    rw [Perm.coe_pow, Perm.coe_pow] at heq
    have hi : i₁ = i₂ := Fin.ext (Function.iterate_injOn_Iio_minimalPeriod hper1 hper2 heq)
    subst hi
    rfl
  · intro d
    let f : Fin (Nat.card (RotationFace G ρ)) := eF.symm (rotationFaceOf G ρ d)
    have hsc : (rotationFacePerm G ρ).SameCycle (rotationFaceBaseDart G ρ (eF f)) d :=
      (rotationFaceOf_eq_iff G ρ).mp ((rotationFaceOf_baseDart G ρ (eF f)).trans
        (eF.apply_symm_apply _))
    obtain ⟨r, hr⟩ := exists_nat_pow_eq_of_sameCycle' (rotationFacePerm G ρ) hsc
    let d₀ := rotationFaceBaseDart G ρ (eF f)
    have hn_per : C.sides f = Function.minimalPeriod (rotationFacePerm G ρ) d₀ :=
      natCard_rotationFaceFiber_eq_minimalPeriod G ρ (eF f)
    refine ⟨⟨f, ⟨r % C.sides f, Nat.mod_lt r (C.sides_pos f)⟩⟩, ?_⟩
    rw [PolygonalComplex.outgoing_def C _]
    change (rotationFacePerm G ρ ^ (r % C.sides f)) d₀ = d
    rw [Perm.coe_pow, hn_per, Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow]
    exact hr

/-- Build a closed orientable 2-cell surface embedding `G.SurfaceEmbedding.{u, 0}` from a graph
rotation system `ρ` on a finite connected nontrivial simple graph `G`. -/
noncomputable def IsGraphRotation.toSurfaceEmbedding {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hconn : G.Connected) [Nontrivial V] : G.SurfaceEmbedding.{u, 0} :=
  let C := rotationPolygonalComplex hρ
  have hbij := rotationPolygonalComplex_outgoing_bijective hρ
  have hfinFace : Finite C.Face := inferInstanceAs (Finite (Fin _))
  have hsc : ∀ d : G.Dart, C.sideCount d = 1 := fun d ↦ by
    rw [PolygonalComplex.sideCount_def C (d : C.graph.E)]
    obtain ⟨c, hc⟩ := hbij.2 d
    have _ : Unique {x : C.Corner // C.outgoing x = d} :=
      ⟨⟨⟨c, hc⟩⟩, fun ⟨x, hx⟩ ↦ Subtype.ext (hbij.1 (hx.trans hc.symm))⟩
    exact Nat.card_unique
  have hlink : ∀ v : V, C.HasSurfaceLink v := fun v ↦ by
    have _ : Finite C.Corner := inferInstance
    rw [PolygonalComplex.hasSurfaceLink_iff C v]
    refine ⟨inferInstanceAs (Finite ({c : C.Corner // C.cornerVertex c = v} × Bool)),
      ?_, .inl fun e _ ↦ ?_⟩
    · have hstep : ∀ a : (C.vertexLink v).V,
          Nonempty ((C.vertexLink v).Path a ⟨ρ a.val, (hρ.fst_apply a.val).trans a.property⟩) :=
              fun a ↦ by
        obtain ⟨c, hc⟩ := hbij.2 a.val
        have hcv : C.cornerVertex c = v :=
          (C.src_outgoing c).symm.trans ((congrArg (fun x : G.Dart ↦ x.fst) hc).trans a.property)
        have hrot_eq : C.graph.rev (C.incoming c) = ρ a.val := by
          have hstepC : C.outgoing c = rotationFacePerm G ρ (C.incoming c) := by
            rw [PolygonalComplex.outgoing_def C c, PolygonalComplex.incoming_def C c]
            have h := rotationPolygonalComplex_side_finRotate hρ c.1
              ((finRotate (C.sides c.1)).symm c.2)
            rwa [(finRotate (C.sides c.1)).apply_symm_apply] at h
          rw [hc] at hstepC
          let d_in : G.Dart := C.incoming c
          have hstepC' : (a.val : G.Dart) = rotationFacePerm G ρ d_in := hstepC
          rw [rotationFacePerm_apply] at hstepC'
          have hρ_apply := congrArg ρ hstepC'
          change ρ a.val = ρ (ρ.symm d_in.symm) at hρ_apply
          rw [Equiv.apply_symm_apply] at hρ_apply
          exact hρ_apply.symm
        exact C.nonempty_vertexLink_path ⟨c, hcv⟩ hc.symm hrot_eq.symm
      have hsc_pow : ∀ (m : ℕ) (x : G.Dart), ρ.SameCycle ((ρ ^ m) x) x := fun m x ↦
        ⟨-(m : ℤ), by
          rw [← Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
            Perm.one_apply]⟩
      have hcomp : ∀ {x y z : (C.vertexLink v).V},
          y = z → Nonempty ((C.vertexLink v).Path x y) → Nonempty ((C.vertexLink v).Path x z) := by
        rintro x y _ rfl h; exact h
      have hpow : ∀ (n : ℕ) (a : (C.vertexLink v).V),
          Nonempty ((C.vertexLink v).Path a
            ⟨(ρ ^ n) a.val, ((hρ _ _).mp (hsc_pow n a.val)).trans a.property⟩) := fun n ↦ by
        induction n with
        | zero => intro a; exact ⟨.nil⟩
        | succ k ih =>
          intro a
          let v1 : (C.vertexLink v).V :=
            ⟨(ρ ^ k) a.val, ((hρ _ _).mp (hsc_pow k a.val)).trans a.property⟩
          let v2 : (C.vertexLink v).V := ⟨ρ v1.val, (hρ.fst_apply v1.val).trans v1.property⟩
          let v3 : (C.vertexLink v).V :=
            ⟨(ρ ^ (k + 1)) a.val, ((hρ _ _).mp (hsc_pow (k + 1) a.val)).trans a.property⟩
          have hv23 : v2 = v3 := Subtype.ext (by
            let d_a : G.Dart := a.val
            change ρ ((ρ ^ k) d_a) = (ρ ^ (k + 1)) d_a
            rw [pow_succ', Perm.mul_apply])
          obtain ⟨p₁⟩ := ih a
          obtain ⟨p₂⟩ := hstep v1
          exact hcomp hv23 ⟨p₁.comp p₂⟩
      obtain ⟨w, hw⟩ := exists_adj_of_connected_nontrivial hconn v
      let a₀ : (C.vertexLink v).V := ⟨⟨(v, w), hw⟩, rfl⟩
      refine (C.vertexLink v).connected_iff.mpr
        ⟨⟨a₀⟩, (C.vertexLink v).preconnected_of_forall_nonempty_path a₀ fun b ↦ ?_⟩
      have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
      obtain ⟨n, hn⟩ := exists_nat_pow_eq_of_sameCycle' ρ ((hρ a₀.val b.val).mpr b.property.symm)
      exact hcomp (Subtype.ext hn) (hpow n a₀)
    · rw [PolygonalComplex.linkDegree_eq_sideCount_rev_add_sideCount C e]
      exact congrArg₂ (· + ·) (hsc (C.graph.rev e)) (hsc e)
  { Face := C.Face
    finite_face := hfinFace
    sides := C.sides
    sides_pos := C.sides_pos
    side := C.side
    tgt_side := C.tgt_side
    connected := toSerreGraph_connected_of_connected hconn
    hasSurfaceLink := hlink
    isClosed := isClosed_iff_forall_sideCount_eq_two.mpr fun d ↦ by
      have hrev : C.graph.rev d = d.symm := rfl
      change C.sideCount (C.graph.rev d) + C.sideCount d = 2
      rw [hrev, hsc d.symm, hsc d] }

/-- The surface embedding `hρ.toSurfaceEmbedding hconn` induced by a graph rotation system is
always orientable. -/
theorem IsGraphRotation.toSurfaceEmbedding_isOrientable {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hconn : G.Connected) [Nontrivial V] :
    (hρ.toSurfaceEmbedding hconn).IsOrientable := by
  rw [SurfaceEmbedding.isOrientable_iff, PolygonalComplex.isOrientable_iff]
  let S := (hρ.toSurfaceEmbedding hconn).toSurfaceModel
  refine ⟨fun _ ↦ true, fun c₁ c₂ hne hgeom ↦ ?_⟩
  rw [S.orientedSide_of_eq_true rfl, S.orientedSide_of_eq_true rfl]
  rcases S.graph.toGeomEdge_eq_toGeomEdge_iff.mp hgeom with heq | heq
  · exact (hne ((rotationPolygonalComplex_outgoing_bijective hρ).1 heq).symm).elim
  · exact heq

/-- Canonical equivalence between the faces of `hρ.toSurfaceEmbedding hconn` and the combinatorial
faces `RotationFace G ρ`. -/
noncomputable def IsGraphRotation.toSurfaceEmbeddingFaceEquiv {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hconn : G.Connected) [Nontrivial V] :
    (hρ.toSurfaceEmbedding hconn).Face ≃ RotationFace G ρ :=
  rotationFaceEquivFin G ρ

/-- The number of sides of each face `f` of `hρ.toSurfaceEmbedding hconn` equals the combinatorial
face degree `rotationFaceDegree G ρ (hρ.toSurfaceEmbeddingFaceEquiv hconn f)`. -/
theorem IsGraphRotation.toSurfaceEmbedding_sides {V : Type u} [Finite V]
    {G : SimpleGraph V} [Fintype G.Dart] [DecidableEq G.Dart]
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) (hconn : G.Connected) [Nontrivial V]
    (f : (hρ.toSurfaceEmbedding hconn).Face) :
    (hρ.toSurfaceEmbedding hconn).sides f =
      rotationFaceDegree G ρ (hρ.toSurfaceEmbeddingFaceEquiv hconn f) :=
  natCard_rotationFaceFiber_eq_degree G ρ (rotationFaceEquivFin G ρ f)

private lemma surfaceEmbedding_euler_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    (Fintype.card V : ℤ) - G.edgeFinset.card + Nat.card Φ.Face = 2 - 2 * (Φ.genus : ℤ) := by
  have hχ := Φ.eulerChar_eq_two_sub_two_mul_genus ho
  rw [SurfaceEmbedding.eulerChar_def, PolygonalComplex.eulerChar_def] at hχ
  change (Nat.card V : ℤ) - Nat.card G.toSerreGraph.GeomEdge + Nat.card Φ.Face = _ at hχ
  have hE : Nat.card G.toSerreGraph.GeomEdge = G.edgeFinset.card := by
    rw [SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet, ← SimpleGraph.coe_edgeFinset,
      Set.ncard_coe_finset]
  rwa [Nat.card_eq_fintype_card, hE] at hχ

/-- The combinatorial genus of `hρ.toSurfaceEmbedding hconn` equals `rotationGenus G ρ`. -/
theorem IsGraphRotation.toSurfaceEmbedding_genus {V : Type u} [Finite V]
    {G : SimpleGraph V} {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ)
    (hconn : G.Connected) [Nontrivial V] :
    (hρ.toSurfaceEmbedding hconn).genus = rotationGenus G ρ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let Φ := hρ.toSurfaceEmbedding hconn
  have hχ := surfaceEmbedding_euler_eq Φ (hρ.toSurfaceEmbedding_isOrientable hconn)
  have hF : Nat.card Φ.Face = Fintype.card (RotationFace G ρ) := by
    rw [Nat.card_congr (hρ.toSurfaceEmbeddingFaceEquiv hconn), Nat.card_eq_fintype_card]
  have heuler := euler_formula_of_isGraphRotation hconn
    (nonempty_dart_of_connected_nontrivial hconn) hρ
  rw [hF] at hχ
  dsimp only [Φ] at hχ
  omega

/-- The genus of any orientable closed 2-cell surface embedding `Φ` equals the rotation genus of
its induced combinatorial rotation map `Φ.toRotationMap ho`. -/
theorem SurfaceEmbedding.genus_eq_rotationGenus_toRotationMap {V : Type u} [Finite V]
    {G : SimpleGraph V} (Φ : G.SurfaceEmbedding.{u, w}) (ho : Φ.IsOrientable) :
    Φ.genus = rotationGenus G (Φ.toRotationMap ho).rot := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let M := Φ.toRotationMap ho
  have hconn : G.Connected := Φ.graph_connected
  obtain ⟨v₀⟩ := hconn.nonempty
  obtain ⟨-, hconn_v₀, -⟩ := (Φ.toSurfaceModel.hasSurfaceLink_iff v₀).mp (Φ.hasSurfaceLink v₀)
  obtain ⟨⟨d₀, _⟩⟩ := (Φ.toSurfaceModel.vertexLink v₀).connected_iff.mp hconn_v₀ |>.1
  have hrot : IsGraphRotation G M.rot := fun _ _ ↦ M.sameCycle_rot_iff
  have heuler := euler_formula_of_isGraphRotation hconn ⟨d₀⟩ hrot
  have hχ := surfaceEmbedding_euler_eq Φ ho
  have hsymm_eq : paDartSymm G = dartSymmPerm G := Equiv.ext fun _ ↦ rfl
  have hF : Nat.card (RotationFace G M.rot) = Nat.card Φ.Face := by
    change Nat.card (Quotient (SameCycle.setoid (rotationFacePerm G M.rot))) = _
    rw [← orbitCount_def, orbitCount_rotationFacePerm, ← orbitCount_mul_comm, ← hsymm_eq]
    change orbitCount M.facePerm = _
    rw [orbitCount_def]
    exact Nat.card_congr (Φ.toRotationMapFaceEquiv ho).symm
  rw [← Nat.card_eq_fintype_card (α := RotationFace G M.rot), hF] at heuler
  dsimp only [M] at heuler
  omega

/-- On every finite connected nontrivial simple graph `G`, the `ℕ∞`-valued orientable 2-cell
surface genus `G.orientableGenus` coincides with the combinatorial rotation genus
`(G.graphGenus : ℕ∞)`. -/
theorem orientableGenus_eq_graphGenus {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] :
    G.orientableGenus = (G.graphGenus : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
    let Φ := hρ.toSurfaceEmbedding hconn
    have hhas : G.HasOrientableEmbedding G.graphGenus :=
      G.hasOrientableEmbedding_of_surfaceEmbedding Φ (hρ.toSurfaceEmbedding_isOrientable hconn)
        ((hρ.toSurfaceEmbedding_genus hconn).trans hgen).le
    exact (G.orientableGenus_le_iff G.graphGenus).mpr hhas
  · rw [orientableGenus_def]
    refine le_iInf₂ fun g hg ↦ ?_
    obtain ⟨Φ, ho, hΦg⟩ := (G.hasOrientableEmbedding_iff g).mp hg
    have hrot : IsGraphRotation G (Φ.toRotationMap ho).rot := fun _ _ ↦
      (Φ.toRotationMap ho).sameCycle_rot_iff
    have hle : G.graphGenus ≤ Φ.genus :=
      (graphGenus_le_rotationGenus hrot).trans
        (SurfaceEmbedding.genus_eq_rotationGenus_toRotationMap Φ ho).symm.le
    exact Nat.cast_le.mpr (hle.trans hΦg)

end SurfaceBridge

/-! ### 2. Maximum Genus, Upper-Embeddability, and Quadrilateral Embeddings -/

section MaxGenusAndInvariants

/-- The **maximum orientable genus** of a finite simple graph `G`: the supremum of
`rotationGenus G ρ` over all graph rotation systems `ρ` on `G`. -/
noncomputable def maxGraphGenus {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {g : ℕ | ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = g}

lemma maxGraphGenus_def {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.maxGraphGenus =
      sSup {g : ℕ | ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = g} :=
  (rfl)

private lemma finite_rotationGenus_set {V : Type u} [Finite V] (G : SimpleGraph V) :
    {g : ℕ | ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = g}.Finite := by
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite (Perm G.Dart) := inferInstance
  refine Set.Finite.subset (Set.finite_range (rotationGenus G)) ?_
  rintro g ⟨ρ, _, rfl⟩
  exact ⟨ρ, rfl⟩

/-- Every graph rotation system `ρ` on `G` has `rotationGenus G ρ ≤ G.maxGraphGenus`. -/
theorem rotationGenus_le_maxGraphGenus {V : Type u} [Finite V] {G : SimpleGraph V}
    {ρ : Perm G.Dart} (hρ : IsGraphRotation G ρ) :
    rotationGenus G ρ ≤ G.maxGraphGenus :=
  le_csSup (finite_rotationGenus_set G).bddAbove ⟨ρ, hρ, rfl⟩

/-- Every finite simple graph admits a rotation system realizing `G.maxGraphGenus`. -/
theorem exists_isGraphRotation_rotationGenus_eq_maxGraphGenus {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = G.maxGraphGenus := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isGraphRotation G
  rw [maxGraphGenus_def]
  let S : Set ℕ := {g : ℕ | ∃ ρ : Perm G.Dart, IsGraphRotation G ρ ∧ rotationGenus G ρ = g}
  exact Set.Nonempty.csSup_mem (⟨rotationGenus G ρ₀, ρ₀, hρ₀, rfl⟩ : S.Nonempty)
    (finite_rotationGenus_set G)

/-- Every finite simple graph satisfies `G.graphGenus ≤ G.maxGraphGenus`. -/
theorem graphGenus_le_maxGraphGenus {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.graphGenus ≤ G.maxGraphGenus := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
  exact hgen ▸ rotationGenus_le_maxGraphGenus hρ

private lemma rotationGenus_permCongr_iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : Perm G.Dart) :
    rotationGenus H ((Iso.mapDart e).permCongr ρ) = rotationGenus G ρ := by
  classical
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  have hsymm : (Iso.mapDart e).permCongr (dartSymmPerm G) = dartSymmPerm H :=
    Equiv.ext fun d ↦ by
      rw [Equiv.permCongr_apply, dartSymmPerm_apply, dartSymmPerm_apply,
        Iso.mapDart_symm_dart, Equiv.apply_symm_apply]
  have h1 := two_mul_rotationGenus G ρ
  have h2 := two_mul_rotationGenus H ((Iso.mapDart e).permCongr ρ)
  have hχ : dartEulerChar ((Iso.mapDart e).permCongr ρ) (dartSymmPerm H) =
      dartEulerChar ρ (dartSymmPerm G) := by
    rw [← hsymm]; exact dartEulerChar_permCongr (Iso.mapDart e) ρ (dartSymmPerm G)
  have hc : Nat.card (orbitRel.Quotient
        (Subgroup.closure {(Iso.mapDart e).permCongr ρ, dartSymmPerm H}) H.Dart) =
      Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) := by
    let eD := Iso.mapDart e
    let H₁ := Subgroup.closure ({ρ, dartSymmPerm G} : Set (Perm G.Dart))
    have hmap : H₁.map (eD.permCongrHom : Perm G.Dart →* Perm H.Dart) =
        Subgroup.closure ({eD.permCongr ρ, dartSymmPerm H} : Set (Perm H.Dart)) := by
      rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
      have h1_coe : (eD.permCongrHom : Perm G.Dart →* Perm H.Dart) ρ = eD.permCongr ρ := rfl
      have h2_coe : (eD.permCongrHom : Perm G.Dart →* Perm H.Dart) (dartSymmPerm G) =
          eD.permCongr (dartSymmPerm G) := rfl
      rw [h1_coe, h2_coe, hsymm]
    rw [← hmap]
    exact (Nat.card_congr (TauCeti.MulAction.orbitRelQuotientCongr
      (eD.permCongrHom.subgroupMap H₁) eD fun g x ↦ by
        change eD (g.val x) = (eD.permCongr g.val) (eD x)
        simp [Equiv.permCongr_apply])).symm
  omega

private lemma Iso.maxGraphGenus_le {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maxGraphGenus ≤ H.maxGraphGenus := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_maxGraphGenus G
  have hrot : IsGraphRotation H ((Iso.mapDart e).permCongr ρ) := fun d₁ d₂ ↦ by
    rw [Equiv.Perm.sameCycle_permCongr_iff, hρ, Iso.mapDart_symm, Iso.mapDart_fst,
      Iso.mapDart_fst]
    exact e.symm.injective.eq_iff
  rw [← hgen, ← rotationGenus_permCongr_iso e ρ]
  exact rotationGenus_le_maxGraphGenus hrot

/-- Maximum orientable combinatorial genus is invariant under graph isomorphism. -/
theorem Iso.maxGraphGenus_eq {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maxGraphGenus = H.maxGraphGenus :=
  le_antisymm (Iso.maxGraphGenus_le e) (Iso.maxGraphGenus_le e.symm)

/-- **Cycle-rank (Betti) upper bound on maximum genus**: for every finite connected simple graph
`G`, `2 * G.maxGraphGenus ≤ G.edgeFinset.card + 1 - Fintype.card V`. -/
theorem two_mul_maxGraphGenus_le_betti {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) :
    2 * G.maxGraphGenus ≤ G.edgeFinset.card + 1 - Fintype.card V := by
  classical
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_maxGraphGenus G
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hempty : IsEmpty G.Dart := ⟨fun d ↦ d.fst_ne_snd (Subsingleton.elim _ _)⟩
    have hq : ∀ σ : Perm G.Dart, Nat.card (Quotient (SameCycle.setoid σ)) = 0 := fun _ ↦
      Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩)
    have hc : Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, dartSymmPerm G}) G.Dart) = 0 :=
      Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩)
    have hχ : dartEulerChar ρ (dartSymmPerm G) = 0 := by
      rw [dartEulerChar_eq_sum_sub_card, orbitCount_def, orbitCount_def, orbitCount_def,
        hq, hq, hq, Fintype.card_eq_zero]
      rfl
    have htwo := two_mul_rotationGenus G ρ
    rw [hgen, hc, hχ] at htwo
    omega
  · have hd : Nonempty G.Dart := nonempty_dart_of_connected_nontrivial hconn
    have heuler := euler_formula_of_isGraphRotation hconn hd hρ
    rw [hgen] at heuler
    have hF_pos : 1 ≤ Fintype.card (RotationFace G ρ) :=
      Fintype.card_pos_iff.mpr ⟨rotationFaceOf G ρ hd.some⟩
    omega

/-- A finite simple graph `G` is **upper-embeddable** (`SimpleGraph.IsUpperEmbeddable`) if its
maximum orientable genus attains the Betti bound `⌊(|E| - |V| + 1) / 2⌋`. -/
def IsUpperEmbeddable {V : Type u} [Finite V] (G : SimpleGraph V) : Prop :=
  G.maxGraphGenus = (G.edgeSet.ncard + 1 - Nat.card V) / 2

lemma isUpperEmbeddable_def {V : Type u} [Finite V] (G : SimpleGraph V) :
    G.IsUpperEmbeddable = (G.maxGraphGenus = (G.edgeSet.ncard + 1 - Nat.card V) / 2) :=
  (rfl)

@[simp, grind =]
theorem isUpperEmbeddable_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.IsUpperEmbeddable ↔
      G.maxGraphGenus = (G.edgeFinset.card + 1 - Fintype.card V) / 2 := by
  rw [isUpperEmbeddable_def, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card]

/-- Upper-embeddability is preserved under graph isomorphism. -/
theorem IsUpperEmbeddable.iso {V : Type u} {W : Type v} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (h : G.IsUpperEmbeddable) (e : G ≃g H) :
    H.IsUpperEmbeddable := by
  rw [isUpperEmbeddable_def] at h ⊢
  have hE : H.edgeSet.ncard = G.edgeSet.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e.mapEdgeSet.symm
  have hV : Nat.card W = Nat.card V := Nat.card_congr e.toEquiv.symm
  rw [← Iso.maxGraphGenus_eq e, hE, hV]
  exact h

/-- A simple graph `G` **admits a quadrilateral embedding** if it has a strong orientable closed
2-cell surface embedding in which every face is a `4`-cycle. -/
def AdmitsQuadrilateralEmbedding {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ Φ : G.SurfaceEmbedding.{u, 0}, Φ.IsOrientable ∧ Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 4

lemma admitsQuadrilateralEmbedding_def {V : Type u} (G : SimpleGraph V) :
    G.AdmitsQuadrilateralEmbedding =
      (∃ Φ : G.SurfaceEmbedding.{u, 0},
        Φ.IsOrientable ∧ Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 4) :=
  (rfl)

@[simp, grind =]
theorem admitsQuadrilateralEmbedding_iff {V : Type u} (G : SimpleGraph V) :
    G.AdmitsQuadrilateralEmbedding ↔
      ∃ Φ : G.SurfaceEmbedding.{u, 0},
        Φ.IsOrientable ∧ Φ.IsStrong ∧ ∀ f : Φ.Face, Φ.sides f = 4 :=
  Iff.rfl

/-- Admitting a quadrilateral embedding is preserved under graph isomorphism. -/
theorem AdmitsQuadrilateralEmbedding.iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.AdmitsQuadrilateralEmbedding) (e : G ≃g H) :
    H.AdmitsQuadrilateralEmbedding := by
  obtain ⟨Φ, ho, hs, h4⟩ := (G.admitsQuadrilateralEmbedding_iff).mp h
  exact (H.admitsQuadrilateralEmbedding_iff).mpr
    ⟨Iso.mapSurfaceEmbedding e Φ, (Iso.mapSurfaceEmbedding_isOrientable_iff e Φ).mpr ho,
      (Iso.mapSurfaceEmbedding_isStrong_iff e Φ).mpr hs, fun f ↦ by
        rw [Iso.mapSurfaceEmbedding_sides e Φ f]; exact h4 f⟩

/-- The **quadrilateral Euler deficit** `g(G) - (1 + |E|/4 - |V|/2) ∈ ℚ` measuring how far `G`
is from attaining the girth-`4` orientable Euler lower bound. -/
noncomputable def quadrilateralDistance {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℚ :=
  (G.graphGenus : ℚ) - (1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2)

lemma quadrilateralDistance_def {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.quadrilateralDistance =
      (G.graphGenus : ℚ) - (1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2) :=
  (rfl)

end MaxGenusAndInvariants

/-! ### 3. Girth-4 Euler Bounds and Quadrilateral-Embedding Rigidity -/

section GirthFourEuler

private lemma cliqueFree_three_of_four_le_girth {V : Type u} {G : SimpleGraph V}
    (hg : 4 ≤ G.girth) : G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab_ne, hac_ne, hbc_ne, hs_eq⟩ := Finset.card_eq_three.mp hs.card_eq
  have hadj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y := fun _ hx _ hy hxy ↦ hs.isClique hx hy hxy
  have hab : G.Adj a b := hadj a (hs_eq ▸ by simp) b (hs_eq ▸ by simp) hab_ne
  have hbc : G.Adj b c := hadj b (hs_eq ▸ by simp) c (hs_eq ▸ by simp) hbc_ne
  have hca : G.Adj c a := hadj c (hs_eq ▸ by simp) a (hs_eq ▸ by simp) hac_ne.symm
  let w : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
  have hcyc : w.IsCycle :=
    { edges_nodup := by simp [w, hab_ne, hac_ne, hbc_ne, hab_ne.symm, hac_ne.symm]
      ne_nil := by simp [w]
      support_nodup := by simp [w, hbc_ne, hab_ne.symm, hac_ne.symm] }
  have hle := hcyc.girth_le_length
  have hlen : w.length = 3 := rfl
  omega

private lemma four_le_card_of_four_le_girth {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hg : 4 ≤ G.girth) : 4 ≤ Fintype.card V := by
  have hnot_acyc : ¬ G.IsAcyclic := girth_eq_zero.not.mp (by omega)
  obtain ⟨a, w, hcyc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
  have htail_len : w.support.tail.length = w.length := by
    rw [List.length_tail, w.length_support, Nat.add_sub_cancel]
  have hle : w.support.tail.length ≤ Fintype.card V := hcyc.support_nodup.length_le_card
  omega

/-- **Girth-4 combinatorial Euler edge bound**: any finite simple graph of girth at least `4`
satisfies `|E| + 4 ≤ 2|V| + 4 * G.graphGenus`. -/
theorem card_edgeFinset_add_four_le_of_four_le_girth {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hg : 4 ≤ G.girth) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card V + 4 * G.graphGenus := by
  have h4 := four_le_card_of_four_le_girth hg
  exact card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree G
    (cliqueFree_three_of_four_le_girth hg) (by omega)

/-- **Girth-4 rational Euler genus lower bound**: for any finite simple graph of girth at least `4`,
`1 + |E|/4 - |V|/2 ≤ G.graphGenus` in `ℚ`. -/
theorem euler_girth_le_graphGenus {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : 4 ≤ G.girth) :
    1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 ≤ (G.graphGenus : ℚ) := by
  have h : (G.edgeFinset.card : ℚ) + 4 ≤ 2 * (Fintype.card V : ℚ) + 4 * (G.graphGenus : ℚ) := by
    exact_mod_cast card_edgeFinset_add_four_le_of_four_le_girth G hg
  linarith

/-- For any finite simple graph of girth at least `4`, `0 ≤ G.quadrilateralDistance`. -/
theorem quadrilateralDistance_nonneg {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hg : 4 ≤ G.girth) :
    0 ≤ G.quadrilateralDistance := by
  rw [quadrilateralDistance_def]
  linarith [euler_girth_le_graphGenus G hg]

private lemma edgeSet_ncard_induce_add_degree_le {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.edgeSet.ncard ≤ (G.induce {x : V | x ≠ v}).edgeSet.ncard + G.degree v := by
  classical
  let s_in : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∈ e)
  let s_out : Finset (Sym2 V) := G.edgeFinset.filter (fun e ↦ v ∉ e)
  have hsplit : G.edgeFinset.card = s_in.card + s_out.card :=
    (Finset.card_filter_add_card_filter_not (s := G.edgeFinset) (fun e ↦ v ∈ e)).symm
  have hin_le : s_in.card ≤ G.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun e ↦ if h : v ∈ e then Sym2.Mem.other h else v)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    · have hmem := Finset.mem_filter.mp he
      simp only [hmem.2, ↓reduceDIte]
      have hedge : s(v, Sym2.Mem.other hmem.2) ∈ G.edgeSet := by
        rw [Sym2.other_spec hmem.2]; exact mem_edgeFinset.mp hmem.1
      exact (mem_neighborFinset G v _).mpr hedge
    · have h1 := (Finset.mem_filter.mp he₁).2; have h2 := (Finset.mem_filter.mp he₂).2
      simp only [h1, h2, ↓reduceDIte] at heq
      rw [← Sym2.other_spec h1, ← Sym2.other_spec h2, heq]
  have hout_le : s_out.card ≤ (G.induce {x : V | x ≠ v}).edgeFinset.card := by
    let emb : Sym2 {x : V // x ≠ v} ↪ Sym2 V :=
      ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    have hsub : s_out ⊆ (G.induce {x : V | x ≠ v}).edgeFinset.map emb := by
      intro e he; have hmem := Finset.mem_filter.mp he
      induction e using Sym2.ind with | _ a b =>
      have hav : a ≠ v := fun h ↦ hmem.2 (by rw [h]; exact Sym2.mem_mk_left _ _)
      have hbv : b ≠ v := fun h ↦ hmem.2 (by rw [h]; exact Sym2.mem_mk_right _ _)
      have hadj : G.Adj a b := mem_edgeFinset.mp hmem.1
      exact Finset.mem_map.mpr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), mem_edgeFinset.mpr hadj, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_map _).le
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  omega

private lemma two_le_degree_of_euler_girth_eq {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hV : 4 ≤ Fintype.card V) (hcf : G.CliqueFree 3)
    (heq : G.edgeFinset.card + 4 = 2 * Fintype.card V + 4 * G.graphGenus) (v : V) :
    2 ≤ G.degree v := by
  by_contra! hlt
  classical
  let V' := {x : V // x ≠ v}
  let G' : SimpleGraph V' := G.induce {x : V | x ≠ v}
  have hcard' : Fintype.card V' = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcf' : G'.CliqueFree 3 := (G.cliqueFree_induce_iff _ 3).mpr hcf.cliqueFreeOn
  have hbound := card_edgeFinset_add_four_le_of_graphGenus_of_cliqueFree G' hcf' (by omega)
  have hgen := graphGenus_induce_le G {x : V | x ≠ v}
  have hedge := edgeSet_ncard_induce_add_degree_le G v
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset] at hedge
  dsimp only [G', V'] at hbound hcard'
  omega

private lemma isStrong_toSurfaceEmbedding_of_four {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hconn : G.Connected) [Nontrivial V]
    (hmin : ∀ v : V, 2 ≤ G.degree v)
    (hdeg4 : ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4) :
    (hρ.toSurfaceEmbedding hconn).IsStrong := by
  let Φ := hρ.toSurfaceEmbedding hconn
  rw [SurfaceEmbedding.isStrong_iff]
  intro f
  have hfsides : Φ.sides f = 4 := by rw [hρ.toSurfaceEmbedding_sides]; exact hdeg4 _
  refine ⟨by rw [hfsides]; decide, fun i j hij ↦ ?_⟩
  let d₀ := rotationFaceBaseDart G ρ (rotationFaceEquivFin G ρ f)
  have hd₀_deg : rotationFaceDegree G ρ (rotationFaceOf G ρ d₀) = 4 := by
    rw [rotationFaceOf_baseDart]; exact hdeg4 _
  obtain ⟨_, _, _, _, _, h01, h02, h03, h12, h13, h23, _⟩ := fourFace_spec hρ hmin hd₀_deg
  have hfv : ∀ k : Fin (Φ.sides f),
      Φ.faceVertex f k = ((rotationFacePerm G ρ ^ k.val) d₀).fst := fun _ ↦ rfl
  rw [hfv i, hfv j] at hij
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rw [hfsides] at hi hj
  dsimp only at hij
  suffices i = j from Fin.ext this
  interval_cases i <;> interval_cases j <;>
    simp only [pow_zero, Perm.one_apply, show (2 : ℕ) = 1 + 1 from rfl,
      show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply] at hij <;>
    first
    | rfl
    | exact (h01 hij).elim
    | exact (h02 hij).elim
    | exact (h03 hij).elim
    | exact (h01 hij.symm).elim
    | exact (h12 hij).elim
    | exact (h13 hij).elim
    | exact (h02 hij.symm).elim
    | exact (h12 hij.symm).elim
    | exact (h23 hij).elim
    | exact (h03 hij.symm).elim
    | exact (h13 hij.symm).elim
    | exact (h23 hij.symm).elim

/-- **Quadrilateral-embedding rigidity**: for a finite connected simple graph `G` with
`4 ≤ G.girth`, the girth-`4` orientable Euler lower bound is attained if and only if `G` admits
an orientable strong quadrilateral embedding. -/
theorem graphGenus_eq_euler_girth_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hg : 4 ≤ G.girth) :
    (G.graphGenus : ℚ) = 1 + (G.edgeFinset.card : ℚ) / 4 - (Fintype.card V : ℚ) / 2 ↔
      G.AdmitsQuadrilateralEmbedding := by
  classical
  have h4 : 4 ≤ Fintype.card V := four_le_card_of_four_le_girth hg
  have hcf : G.CliqueFree 3 := cliqueFree_three_of_four_le_girth hg
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : DecidableEq V := Classical.decEq V
  constructor
  · intro heqQ
    have heq : G.edgeFinset.card + 4 = 2 * Fintype.card V + 4 * G.graphGenus := by
      have : (G.edgeFinset.card : ℚ) + 4 =
          2 * (Fintype.card V : ℚ) + 4 * (G.graphGenus : ℚ) := by linarith
      exact_mod_cast this
    have hmin : ∀ v : V, 2 ≤ G.degree v := two_le_degree_of_euler_girth_eq h4 hcf heq
    obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus G
    have hd : Nonempty G.Dart := nonempty_dart_of_connected_nontrivial hconn
    have heuler := euler_formula_of_isGraphRotation hconn hd hρ
    rw [hgen] at heuler
    have h4F : 4 * Fintype.card (RotationFace G ρ) = 2 * G.edgeFinset.card := by omega
    have hsum := sum_rotationFaceDegree_eq_two_mul_card_edges G ρ
    have hle4 : ∀ f : RotationFace G ρ, 4 ≤ rotationFaceDegree G ρ f := fun f ↦
      four_le_rotationFaceDegree_of_cliqueFree hρ hmin hcf f
    have hsum_eq : ∑ _f : RotationFace G ρ, (4 : ℕ) =
        ∑ f : RotationFace G ρ, rotationFaceDegree G ρ f := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [mul_comm, h4F, hsum]
    have hdeg4 : ∀ f : RotationFace G ρ, rotationFaceDegree G ρ f = 4 := fun f ↦
      ((Finset.sum_eq_sum_iff_of_le fun g _ ↦ hle4 g).mp hsum_eq f (Finset.mem_univ f)).symm
    exact (G.admitsQuadrilateralEmbedding_iff).mpr
      ⟨hρ.toSurfaceEmbedding hconn, hρ.toSurfaceEmbedding_isOrientable hconn,
        isStrong_toSurfaceEmbedding_of_four hρ hconn hmin hdeg4, fun f ↦ by
          rw [hρ.toSurfaceEmbedding_sides]; exact hdeg4 _⟩
  · intro hQ
    obtain ⟨Φ, ho, -, h4f⟩ := (G.admitsQuadrilateralEmbedding_iff).mp hQ
    have hsum := Φ.sum_sides_eq_two_mul_edgeCard
    have _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
    rw [finsum_eq_sum_of_fintype] at hsum
    have h4F_sum : ∑ f : Φ.Face, Φ.sides f = 4 * Nat.card Φ.Face := by
      calc ∑ f : Φ.Face, Φ.sides f = ∑ _f : Φ.Face, (4 : ℕ) :=
            Finset.sum_congr rfl fun f _ ↦ h4f f
        _ = 4 * Nat.card Φ.Face := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
              mul_comm]
    have hE_ncard : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    have h2F_eq_E : 2 * Nat.card Φ.Face = G.edgeFinset.card := by omega
    have hχ := surfaceEmbedding_euler_eq Φ ho
    have hΦ_eq : G.edgeFinset.card + 4 = 2 * Fintype.card V + 4 * Φ.genus := by omega
    have hrot : IsGraphRotation G (Φ.toRotationMap ho).rot := fun _ _ ↦
      (Φ.toRotationMap ho).sameCycle_rot_iff
    have hg_le : G.graphGenus ≤ Φ.genus :=
      (graphGenus_le_rotationGenus hrot).trans
        (SurfaceEmbedding.genus_eq_rotationGenus_toRotationMap Φ ho).symm.le
    have heuler_g := card_edgeFinset_add_four_le_of_four_le_girth G hg
    have hEq_nat : G.edgeFinset.card + 4 = 2 * Fintype.card V + 4 * G.graphGenus := by omega
    have hEqQ : (G.edgeFinset.card : ℚ) + 4 =
        2 * (Fintype.card V : ℚ) + 4 * (G.graphGenus : ℚ) := by exact_mod_cast hEq_nat
    linarith

/-- For a finite connected simple graph `G` of girth at least `4`, `G.quadrilateralDistance = 0`
if and only if `G.AdmitsQuadrilateralEmbedding`. -/
theorem quadrilateralDistance_eq_zero_iff {V : Type u} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hg : 4 ≤ G.girth) :
    G.quadrilateralDistance = 0 ↔ G.AdmitsQuadrilateralEmbedding := by
  rw [quadrilateralDistance_def, sub_eq_zero]
  exact graphGenus_eq_euler_girth_iff G hconn hg

end GirthFourEuler

end SimpleGraph
