module

public import PaperLib.Order.Frame.SmallJoinFrame.Basis

import Mathlib.Logic.Small.Basic

/-!
# Predicative Posetal Adjoint Functor Theorem and Heyting Implication

The predicative posetal Adjoint Functor Theorem for `PaperLib.Order.SmallJoinFrame.{v, w}`
equipped with a small basis, together with the resulting Heyting implication
`PaperLib.Order.SmallJoinFrame.himp`, right adjoints of `PaperLib.Order.SmallFrameHom`, perfect
morphisms (`PaperLib.Order.SmallFrameHom.IsPerfect`), and way-below preservation.

## Main definitions

* `PaperLib.Order.SmallJoinFrame.rightAdjointFun`: candidate right adjoint
  `y ↦ famSup (fun p : Shrink {i : B.index // h (B.elem i) ≤ y} ↦ ...)` of a map out of a
  `SmallJoinFrame` equipped with a `SmallIntensionalBasis`.
* `PaperLib.Order.SmallJoinFrame.himp`, `PaperLib.Order.SmallJoinFrame.toHeytingAlgebra`:
  predicative Heyting implication and `HeytingAlgebra` structure on any `SmallJoinFrame.{v, w}`
  admitting a `SmallIntensionalBasis.{v, w}`.
* `PaperLib.Order.SmallFrameHom.rightAdjoint`: right adjoint of a `SmallFrameHom` when the
  domain carries a small basis.
* `PaperLib.Order.SmallFrameHom.IsPerfect`: predicate asserting `f.rightAdjoint B` preserves
  small-directed joins.

## Main results

* `PaperLib.Order.SmallJoinFrame.galoisConnection_of_map_famSup`: constructs a Galois connection
  `(h, rightAdjointFun B h)` for any monotone `Type w`-join-preserving map `h`.
* `PaperLib.Order.SmallJoinFrame.posetalAdjointFunctorTheorem`: a monotone map preserves
  `famSup` iff it admits a right adjoint.
* `PaperLib.Order.SmallFrameHom.gc`, `PaperLib.Order.SmallFrameHom.rightAdjoint_comp`: Galois
  connection and contravariant functoriality for `SmallFrameHom.rightAdjoint`.
* `PaperLib.Order.SmallFrameHom.IsPerfect.map_smallWayBelow`,
  `PaperLib.Order.SmallFrameHom.IsPerfect.map_isSmallCompact`: perfect homomorphisms preserve
  `SmallWayBelow` and `IsSmallCompact`.

## References

* G. Sambin, *Some points in formal topology*, Theoretical Computer Science **305** (2003),
  347–408, DOI `10.1016/s0304-3975(02)00704-1`.
* J. Picado and A. Pultr, *Frames and Locales: Topology without Points*, Frontiers in Mathematics,
  Birkhäuser Basel (2011), DOI `10.1007/978-3-0348-0154-6`, ISBN `978-3-0348-0153-9`.
* S. Vickers, *Topology via Logic*, Cambridge University Press (1989), ISBN `0-521-57651-2`.
* Igor Arrieta, Martín Hötzel Escardó, Ayberk Tosun, *The Patch Topology in Univalent
  Foundations*, arXiv:2402.03134 (2024) (source licensed under CC BY 4.0).
-/

public section

universe v₁ v₂ v₃ w

namespace PaperLib

namespace Order

section PosetalAFT

variable {K : Type v₁} {L : Type v₂}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]

namespace SmallJoinFrame

/-- The candidate right adjoint `K_* ← L` of a map `h : K → L` using a small basis `B` of `K`:
`g y = ⋁ {B.elem i | i : Shrink (Subtype (h (B.elem i) ≤ y))}`. -/
@[expose]
noncomputable def rightAdjointFun (B : SmallIntensionalBasis.{v₁, w} K) (h : K → L) (y : L) : K :=
  famSup (fun j : Shrink.{w} {i : B.index // h (B.elem i) ≤ y} ↦
    B.elem ((equivShrink.{w} {i : B.index // h (B.elem i) ≤ y}).symm j).val)

/-- `B.elem i ≤ rightAdjointFun B h y` whenever `h (B.elem i) ≤ y`. -/
lemma elem_le_rightAdjointFun (B : SmallIntensionalBasis.{v₁, w} K) (h : K → L) {i : B.index}
    {y : L} (hi : h (B.elem i) ≤ y) :
    B.elem i ≤ rightAdjointFun B h y := by
  let e := equivShrink.{w} {i : B.index // h (B.elem i) ≤ y}
  exact SmallJoinFrame.le_famSup_of_le
    (fun j : Shrink.{w} {i : B.index // h (B.elem i) ≤ y} ↦ B.elem (e.symm j).val)
    (e ⟨i, hi⟩) (by simp [e])

/-- `rightAdjointFun B h` is monotone. -/
theorem rightAdjointFun_mono (B : SmallIntensionalBasis.{v₁, w} K) (h : K → L) :
    Monotone (rightAdjointFun B h) := fun _ _ hy ↦
  SmallJoinFrame.famSup_le _ fun j ↦
    let p := (equivShrink.{w} {i : B.index // h (B.elem i) ≤ _}).symm j
    elem_le_rightAdjointFun B h (p.property.trans hy)

/-- If `h : K → L` is monotone and preserves `Type w`-indexed joins `famSup`, then
`(h, rightAdjointFun B h)` is a `GaloisConnection`. -/
theorem galoisConnection_of_map_famSup (B : SmallIntensionalBasis.{v₁, w} K) {h : K → L}
    (hmono : Monotone h)
    (hsup : ∀ {I : Type w} (f : I → K), h (famSup f) = famSup (fun i ↦ h (f i))) :
    GaloisConnection h (rightAdjointFun B h) := by
  intro x y
  refine ⟨fun hxy ↦ ?_, fun hxg ↦ ?_⟩
  · conv_lhs => rw [B.cover_eq x]
    refine SmallJoinFrame.famSup_le _ fun j ↦ elem_le_rightAdjointFun B h ?_
    have hle : B.elem (B.coverMap x j) ≤ x :=
      calc B.elem (B.coverMap x j)
          ≤ famSup (fun k ↦ B.elem (B.coverMap x k)) :=
            SmallJoinFrame.le_famSup (fun k ↦ B.elem (B.coverMap x k)) j
        _ = x := (B.cover_eq x).symm
    exact (hmono hle).trans hxy
  · calc h x ≤ h (rightAdjointFun B h y) := hmono hxg
      _ = famSup (fun j : Shrink.{w} {i : B.index // h (B.elem i) ≤ y} ↦
            h (B.elem ((equivShrink.{w} {i : B.index // h (B.elem i) ≤ y}).symm j).val)) :=
          hsup _
      _ ≤ y := SmallJoinFrame.famSup_le _ fun j ↦
          ((equivShrink.{w} {i : B.index // h (B.elem i) ≤ y}).symm j).property

/-- Any monotone map admitting a right adjoint preserves `Type w`-indexed joins `famSup`. -/
theorem map_famSup_of_galoisConnection {h : K → L} {g : L → K} (hgc : GaloisConnection h g)
    {I : Type w} (f : I → K) : h (famSup f) = famSup (fun i ↦ h (f i)) := by
  refine le_antisymm ?_ ?_
  · rw [hgc (famSup f) (famSup (fun i ↦ h (f i)))]
    exact SmallJoinFrame.famSup_le f fun i ↦
      (hgc (f i) _).mp (SmallJoinFrame.le_famSup (fun k ↦ h (f k)) i)
  · exact SmallJoinFrame.famSup_le _ fun i ↦ hgc.monotone_l (SmallJoinFrame.le_famSup f i)

/-- Predicative Posetal Adjoint Functor Theorem: a monotone map `h : K → L` from a
`SmallJoinFrame` with a small basis `B` admits a right adjoint if and only if it preserves
`Type w`-indexed joins `famSup`. -/
theorem posetalAdjointFunctorTheorem (B : SmallIntensionalBasis.{v₁, w} K) {h : K → L}
    (hmono : Monotone h) :
    (∃ g : L → K, GaloisConnection h g) ↔
      (∀ {I : Type w} (f : I → K), h (famSup f) = famSup (fun i ↦ h (f i))) :=
  ⟨fun ⟨_, hgc⟩ ↦ map_famSup_of_galoisConnection hgc,
   fun hsup ↦ ⟨rightAdjointFun B h, galoisConnection_of_map_famSup B hmono hsup⟩⟩

end SmallJoinFrame

end PosetalAFT

section HeytingImplication

variable {L : Type v₁} [SmallJoinFrame.{v₁, w} L]

namespace SmallJoinFrame

/-- Predicative Heyting implication `a ⇨_B b` constructed via the Posetal Adjoint Functor Theorem
applied to `(· ⊓ a)` relative to a small basis `B` of `L`. -/
@[expose]
noncomputable def himp (B : SmallIntensionalBasis.{v₁, w} L) (a b : L) : L :=
  rightAdjointFun B (fun x ↦ x ⊓ a) b

/-- Definitional formula for `PaperLib.Order.SmallJoinFrame.himp`. -/
lemma himp_def (B : SmallIntensionalBasis.{v₁, w} L) (a b : L) :
    himp B a b = rightAdjointFun B (fun x ↦ x ⊓ a) b :=
  rfl

/-- Characterization `x ⊓ a ≤ b ↔ x ≤ himp B a b`. -/
theorem le_himp_iff (B : SmallIntensionalBasis.{v₁, w} L) {x a b : L} :
    x ≤ himp B a b ↔ x ⊓ a ≤ b := by
  have hgc : GaloisConnection (fun z : L ↦ z ⊓ a) (himp B a) := by
    refine galoisConnection_of_map_famSup B (fun _ _ h ↦ inf_le_inf_right a h) fun f ↦ ?_
    exact SmallJoinFrame.famSup_inf_eq f a
  exact (hgc x b).symm

/-- `himp B` is independent of the choice of small basis `B`. -/
theorem himp_eq_himp (B₁ B₂ : SmallIntensionalBasis.{v₁, w} L) (a b : L) :
    himp B₁ a b = himp B₂ a b :=
  le_antisymm
    ((le_himp_iff B₂).mpr ((le_himp_iff B₁).mp le_rfl))
    ((le_himp_iff B₁).mpr ((le_himp_iff B₂).mp le_rfl))

/-- Construct a `HeytingAlgebra L` instance from a `SmallJoinFrame.{v₁, w} L` and a small
basis `B : SmallIntensionalBasis.{v₁, w} L` (scoped `@[instance_reducible]` helper to avoid global
non-canonical instances). -/
@[expose, instance_reducible]
noncomputable def toHeytingAlgebra (B : SmallIntensionalBasis.{v₁, w} L) : HeytingAlgebra L where
  __ := (inferInstance : Lattice L)
  __ := (inferInstance : BoundedOrder L)
  himp := himp B
  compl a := himp B a ⊥
  le_himp_iff _ _ _ := le_himp_iff B
  himp_bot _ := rfl

end SmallJoinFrame

end HeytingImplication

section FrameHomAdjointAndPerfect

namespace SmallFrameHom

variable {K : Type v₁} {L : Type v₂}
  [SmallJoinFrame.{v₁, w} K] [SmallJoinFrame.{v₂, w} L]

/-- Right adjoint `f_* : L → K` of a `SmallFrameHom f : K → L` relative to a small basis `B`
of `K`. -/
@[expose]
noncomputable def rightAdjoint (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) : L → K :=
  SmallJoinFrame.rightAdjointFun B f

/-- Definitional formula for `PaperLib.Order.SmallFrameHom.rightAdjoint`. -/
lemma rightAdjoint_def (B : SmallIntensionalBasis.{v₁, w} K) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    f.rightAdjoint B = SmallJoinFrame.rightAdjointFun B f :=
  rfl

/-- Every `SmallFrameHom` out of a small-based `SmallJoinFrame` forms a `GaloisConnection` with
its right adjoint `f.rightAdjoint B`. -/
theorem gc (B : SmallIntensionalBasis.{v₁, w} K) (f : SmallFrameHom.{v₁, v₂, w} K L) :
    GaloisConnection f (f.rightAdjoint B) :=
  SmallJoinFrame.galoisConnection_of_map_famSup B f.monotone fun g ↦ f.map_famSup g

/-- Adjunction equivalence `f a ≤ b ↔ a ≤ f.rightAdjoint B b`. -/
theorem le_rightAdjoint_iff (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) {a : K} {b : L} :
    a ≤ f.rightAdjoint B b ↔ f a ≤ b :=
  ((f.gc B) a b).symm

/-- `f.rightAdjoint B` is independent of the choice of small basis `B`. -/
theorem rightAdjoint_eq_rightAdjoint (B₁ B₂ : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (b : L) :
    f.rightAdjoint B₁ b = f.rightAdjoint B₂ b :=
  le_antisymm
    ((f.le_rightAdjoint_iff B₂).mpr ((f.le_rightAdjoint_iff B₁).mp le_rfl))
    ((f.le_rightAdjoint_iff B₁).mpr ((f.le_rightAdjoint_iff B₂).mp le_rfl))

/-- Unit inequality `a ≤ f.rightAdjoint B (f a)`. -/
theorem le_rightAdjoint_apply (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (a : K) :
    a ≤ f.rightAdjoint B (f a) :=
  (f.gc B).le_u_l a

/-- Counit inequality `f (f.rightAdjoint B b) ≤ b`. -/
theorem apply_rightAdjoint_le (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (b : L) :
    f (f.rightAdjoint B b) ≤ b :=
  (f.gc B).l_u_le b

/-- Right adjoint preserves `⊤`. -/
@[simp]
theorem rightAdjoint_top (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) :
    f.rightAdjoint B ⊤ = ⊤ :=
  (f.gc B).u_top

/-- Right adjoint preserves binary meets. -/
@[simp]
theorem rightAdjoint_inf (B : SmallIntensionalBasis.{v₁, w} K)
    (f : SmallFrameHom.{v₁, v₂, w} K L) (b₁ b₂ : L) :
    f.rightAdjoint B (b₁ ⊓ b₂) = f.rightAdjoint B b₁ ⊓ f.rightAdjoint B b₂ :=
  (f.gc B).u_inf

/-- Right adjoint of the identity is the identity. -/
@[simp]
theorem rightAdjoint_id (B : SmallIntensionalBasis.{v₁, w} K) (a : K) :
    (SmallFrameHom.id K).rightAdjoint B a = a :=
  le_antisymm ((SmallFrameHom.id K).apply_rightAdjoint_le B a)
    ((SmallFrameHom.id K).le_rightAdjoint_apply B a)

/-- Contravariant functoriality of right adjoints under composition. -/
theorem rightAdjoint_comp {M : Type v₃} [SmallJoinFrame.{v₃, w} M]
    (B₁ : SmallIntensionalBasis.{v₁, w} K) (B₂ : SmallIntensionalBasis.{v₂, w} L)
    (g : SmallFrameHom.{v₂, v₃, w} L M) (f : SmallFrameHom.{v₁, v₂, w} K L) (c : M) :
    (g.comp f).rightAdjoint B₁ c = f.rightAdjoint B₁ (g.rightAdjoint B₂ c) :=
  le_antisymm
    ((f.le_rightAdjoint_iff B₁).mpr ((g.le_rightAdjoint_iff B₂).mpr
      (((g.comp f).le_rightAdjoint_iff B₁).mp le_rfl)))
    (((g.comp f).le_rightAdjoint_iff B₁).mpr
      ((g.le_rightAdjoint_iff B₂).mp ((f.le_rightAdjoint_iff B₁).mp le_rfl)))

/-- A `SmallFrameHom f : K → L` is *perfect* (`IsPerfect`) if `K` admits a small basis `B` and
its right adjoint `f.rightAdjoint B` preserves small-directed joins (`IsSmallDirected`). Because
`rightAdjoint` is basis-independent, `IsPerfect` does not depend on `B`. -/
@[expose]
def IsPerfect (f : SmallFrameHom.{v₁, v₂, w} K L) : Prop :=
  ∃ B : SmallIntensionalBasis.{v₁, w} K,
    ∀ {I : Type w} (d : I → L), IsSmallDirected d →
      f.rightAdjoint B (famSup d) = famSup (fun i ↦ f.rightAdjoint B (d i))

/-- Unfolding formula for `PaperLib.Order.SmallFrameHom.IsPerfect`. -/
lemma isPerfect_def (f : SmallFrameHom.{v₁, v₂, w} K L) :
    f.IsPerfect =
      (∃ B : SmallIntensionalBasis.{v₁, w} K,
        ∀ {I : Type w} (d : I → L), IsSmallDirected d →
          f.rightAdjoint B (famSup d) = famSup (fun i ↦ f.rightAdjoint B (d i))) :=
  rfl

/-- For any given basis `B` of `K`, `f` is perfect iff `f.rightAdjoint B` preserves small-directed
joins. -/
theorem isPerfect_iff_of_basis (B : SmallIntensionalBasis.{v₁, w} K)
    {f : SmallFrameHom.{v₁, v₂, w} K L} :
    f.IsPerfect ↔
      ∀ {I : Type w} (d : I → L), IsSmallDirected d →
        f.rightAdjoint B (famSup d) = famSup (fun i ↦ f.rightAdjoint B (d i)) := by
  refine ⟨fun ⟨B', hB'⟩ I d hd ↦ ?_, fun h ↦ ⟨B, h⟩⟩
  calc f.rightAdjoint B (famSup d)
      = f.rightAdjoint B' (famSup d) := rightAdjoint_eq_rightAdjoint B B' f (famSup d)
    _ = famSup (fun i ↦ f.rightAdjoint B' (d i)) := hB' d hd
    _ = famSup (fun i ↦ f.rightAdjoint B (d i)) := by
        congr 1; ext i; exact rightAdjoint_eq_rightAdjoint B' B f (d i)

/-- Every perfect `SmallFrameHom` preserves `SmallWayBelow`. -/
theorem IsPerfect.map_smallWayBelow {f : SmallFrameHom.{v₁, v₂, w} K L} (hf : f.IsPerfect)
    {a b : K} (hab : SmallWayBelow.{v₁, w} a b) : SmallWayBelow.{v₂, w} (f a) (f b) := by
  obtain ⟨B, hdir⟩ := hf
  exact SmallWayBelow.map_of_rightAdjoint_dirSup f (f.rightAdjoint B)
    (fun x y ↦ (f.le_rightAdjoint_iff B).symm) hdir hab

/-- Every perfect `SmallFrameHom` preserves small-compact opens. -/
theorem IsPerfect.map_isSmallCompact {f : SmallFrameHom.{v₁, v₂, w} K L} (hf : f.IsPerfect)
    {k : K} (hk : IsSmallCompact.{v₁, w} k) : IsSmallCompact.{v₂, w} (f k) :=
  hf.map_smallWayBelow hk

/-- The identity `SmallFrameHom` is perfect when `K` has a small basis. -/
theorem isPerfect_id (B : SmallIntensionalBasis.{v₁, w} K) :
    (SmallFrameHom.id K).IsPerfect :=
  (isPerfect_iff_of_basis B).mpr fun d _ ↦ by simp

/-- Composition of perfect `SmallFrameHom`s is perfect. -/
theorem IsPerfect.comp {M : Type v₃} [SmallJoinFrame.{v₃, w} M]
    {g : SmallFrameHom.{v₂, v₃, w} L M} {f : SmallFrameHom.{v₁, v₂, w} K L}
    (hg : g.IsPerfect) (hf : f.IsPerfect) : (g.comp f).IsPerfect := by
  obtain ⟨B₁, hf₁⟩ := hf
  obtain ⟨B₂, hg₂⟩ := hg
  refine (isPerfect_iff_of_basis B₁).mpr fun d hd ↦ ?_
  rw [rightAdjoint_comp B₁ B₂ g f (famSup d), hg₂ d hd]
  have hd' : IsSmallDirected (fun i ↦ g.rightAdjoint B₂ (d i)) :=
    hd.comp_mono (g.gc B₂).monotone_u
  rw [hf₁ _ hd']
  congr 1
  ext i
  exact (rightAdjoint_comp B₁ B₂ g f (d i)).symm

end SmallFrameHom

end FrameHomAdjointAndPerfect

section Witnesses

-- Joint non-vacuity witness: nontrivial `ULift.{v₁ + 1} (Set Bool)` admits a `SmallBasis`,
-- `SmallJoinFrame.toHeytingAlgebra`, and perfect identity homomorphism `SmallFrameHom.id`.
example :
    ∃ (L : Type (v₁ + 1)) (_ : Nontrivial L) (inst : SmallJoinFrame.{v₁ + 1, v₁} L),
      Nonempty (@SmallIntensionalBasis L inst) ∧
      Nonempty (HeytingAlgebra L) ∧
      @SmallFrameHom.IsPerfect L L inst inst (@SmallFrameHom.id L inst) := by
  let inst0 : SmallJoinFrame.{0, v₁} (Set Bool) := SmallJoinFrame.ofFrame.{0, v₁} (Set Bool)
  let inst : SmallJoinFrame.{v₁ + 1, v₁} (ULift.{v₁ + 1} (Set Bool)) :=
    @SmallJoinFrame.instULift (Set Bool) inst0
  let _ := inst0
  let _ := inst
  let L := ULift.{v₁ + 1} (Set Bool)
  have hnt : Nontrivial L :=
    ⟨⟨⟨∅⟩, ⟨Set.univ⟩, fun h ↦ Set.empty_ne_univ (congrArg ULift.down h)⟩⟩
  let bFun : ULift.{v₁} (Bool → Bool) → L := fun s ↦ ⟨{b | s.down b = true}⟩
  let cover : L → ULift.{v₁} Unit → ULift.{v₁} (Bool → Bool) := fun a _ ↦
    ⟨@fun b ↦ @decide (b ∈ a.down) (Classical.propDecidable _)⟩
  let B : SmallIntensionalBasis.{v₁ + 1, v₁} L :=
    { index := ULift.{v₁} (Bool → Bool)
      elem := bFun
      coverIndex := fun _ ↦ ULift.{v₁} Unit
      coverMap := cover
      cover_directed := fun a ↦ isSmallDirected_const (ULift.{v₁} Unit) (bFun (cover a ⟨()⟩))
      cover_eq := fun a ↦ by
        have hconst : famSup (fun _ : ULift.{v₁} Unit ↦ bFun (cover a ⟨()⟩)) =
            bFun (cover a ⟨()⟩) :=
          SmallJoinFrame.famSup_const (I := ULift.{v₁} Unit) (bFun (cover a ⟨()⟩))
        have ha : a = bFun (cover a ⟨()⟩) := by
          apply ULift.ext
          ext b
          simp [bFun, cover]
        exact ha.trans hconst.symm }
  exact ⟨L, hnt, inst, ⟨B⟩, ⟨SmallJoinFrame.toHeytingAlgebra B⟩, SmallFrameHom.isPerfect_id B⟩

end Witnesses

end Order

end PaperLib
