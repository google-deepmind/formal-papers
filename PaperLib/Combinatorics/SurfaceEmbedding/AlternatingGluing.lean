module

public import PaperLib.Combinatorics.SurfaceEmbedding.BridgeGluing
public import PaperLib.Combinatorics.SurfaceEmbedding.ProductGluing
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Tactic.FinCases

/-!
# Double Four-Cycle Packings and Alternating Gluing for Box Products with Paths

This module defines `SimpleGraph.DoubleFourCyclePacking`, packaging a connected finite simple
graph `G` of minimum degree at least `2` with an all-degree-4 rotation system and two
face-disjoint families of degree-4 faces each partitioning `V`, and proves:

* `SimpleGraph.DoubleFourCyclePacking.iso`: transport of packings along graph isomorphisms.
* `SimpleGraph.DoubleFourCyclePacking.admitsQuadrilateralEmbedding`: every graph admitting a
  `DoubleFourCyclePacking` admits a strong orientable quadrilateral surface embedding.
* `SimpleGraph.DoubleFourCyclePacking.boxProd_pathGraph_add_one`: for every `m : ℕ`, the box
  product `G □ SimpleGraph.pathGraph (m + 1)` also admits a `DoubleFourCyclePacking`, proved by
  alternating 4-face handle gluing across consecutive slices.

## Main declarations

* `SimpleGraph.DoubleFourCyclePacking`
* `SimpleGraph.DoubleFourCyclePacking.iso`
* `SimpleGraph.DoubleFourCyclePacking.admitsQuadrilateralEmbedding`
* `SimpleGraph.DoubleFourCyclePacking.boxProd_pathGraph_add_one`

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace SimpleGraph

open Equiv Equiv.Perm

section AlternatingProductPacking

/-- A connected finite simple graph `G` of minimum degree at least `2` equipped with an
all-degree-4 rotation system and two face-disjoint families of degree-4 faces (`dartA` and
`dartB`), each bijectively covering all vertices of `G`. -/
structure DoubleFourCyclePacking {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] where
  /-- The underlying graph rotation permutation on `G.Dart`. -/
  rot : Equiv.Perm G.Dart
  /-- Proof that `rot` is a valid graph rotation system on `G`. -/
  isRot : IsGraphRotation G rot
  /-- Connectedness of `G`. -/
  connected : G.Connected
  /-- Minimum degree at least `2`. -/
  minDeg : ∀ v : V, 2 ≤ G.degree v
  /-- Every rotation face has degree `4`. -/
  allFour : ∀ f : RotationFace G rot, rotationFaceDegree G rot f = 4
  /-- Index type for the first vertex-covering family of degree-4 faces. -/
  IdxA : Type u
  /-- Fintype instance for `IdxA`. -/
  finA : Fintype IdxA
  /-- Base darts for the first family of degree-4 faces. -/
  dartA : IdxA → G.Dart
  /-- Index type for the second vertex-covering family of degree-4 faces. -/
  IdxB : Type u
  /-- Fintype instance for `IdxB`. -/
  finB : Fintype IdxB
  /-- Base darts for the second family of degree-4 faces. -/
  dartB : IdxB → G.Dart
  /-- Distinct indices in `IdxA` select distinct rotation faces. -/
  faceA_inj : Function.Injective (fun i ↦ rotationFaceOf G rot (dartA i))
  /-- Distinct indices in `IdxB` select distinct rotation faces. -/
  faceB_inj : Function.Injective (fun j ↦ rotationFaceOf G rot (dartB j))
  /-- The two families select pairwise disjoint sets of rotation faces. -/
  faceA_ne_faceB : ∀ i j, rotationFaceOf G rot (dartA i) ≠ rotationFaceOf G rot (dartB j)
  /-- The 4-cycles of `dartA` bijectively partition the vertices of `G`. -/
  vertA_bij : Function.Bijective (fun p : IdxA × Fin 4 ↦
    ((rotationFacePerm G rot ^ p.2.val) (dartA p.1)).fst)
  /-- The 4-cycles of `dartB` bijectively partition the vertices of `G`. -/
  vertB_bij : Function.Bijective (fun p : IdxB × Fin 4 ↦
    ((rotationFacePerm G rot ^ p.2.val) (dartB p.1)).fst)

attribute [instance] DoubleFourCyclePacking.finA DoubleFourCyclePacking.finB

private def isoDartEquiv {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv d := by
    rcases d with ⟨⟨a, b⟩, h⟩
    exact Dart.ext _ _ (Prod.ext (e.symm_apply_apply a) (e.symm_apply_apply b))
  right_inv d := by
    rcases d with ⟨⟨a, b⟩, h⟩
    exact Dart.ext _ _ (Prod.ext (e.apply_symm_apply a) (e.apply_symm_apply b))

private lemma isoDartEquiv_rotationFacePerm {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : Perm G.Dart) :
    rotationFacePerm H ((isoDartEquiv e).permCongr ρ) =
      (isoDartEquiv e).permCongr (rotationFacePerm G ρ) := by
  have hα : dartSymmPerm H = (isoDartEquiv e).permCongr (dartSymmPerm G) := by
    refine Equiv.ext fun y ↦ ?_
    obtain ⟨d, rfl⟩ := (isoDartEquiv e).surjective y
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, dartSymmPerm_apply, dartSymmPerm_apply]
    exact Dart.ext _ _ rfl
  have hinv : ((isoDartEquiv e).permCongr ρ)⁻¹ = (isoDartEquiv e).permCongr ρ⁻¹ :=
    Equiv.ext fun _ ↦ rfl
  rw [rotationFacePerm_def, rotationFacePerm_def, hα, hinv, ← Equiv.permCongr_mul]

private lemma isoDartEquiv_rotationFacePerm_pow {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : Perm G.Dart)
    (n : ℕ) (d : G.Dart) :
    (rotationFacePerm H ((isoDartEquiv e).permCongr ρ) ^ n) (isoDartEquiv e d) =
      isoDartEquiv e ((rotationFacePerm G ρ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, isoDartEquiv_rotationFacePerm,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, ← Perm.mul_apply, ← pow_succ']

private lemma isoDartEquiv_rotationFaceOf_eq_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (ρ : Perm G.Dart) (d₁ d₂ : G.Dart) :
    rotationFaceOf H ((isoDartEquiv e).permCongr ρ) (isoDartEquiv e d₁) =
        rotationFaceOf H ((isoDartEquiv e).permCongr ρ) (isoDartEquiv e d₂) ↔
      rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂ := by
  rw [rotationFaceOf_eq_iff, rotationFaceOf_eq_iff, isoDartEquiv_rotationFacePerm,
    Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private noncomputable def DoubleFourCyclePacking.isoWith {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (P : DoubleFourCyclePacking G) (e : G ≃g H)
    (IdxA' : Type v) (finA' : Fintype IdxA') (eA : IdxA' ≃ P.IdxA)
    (IdxB' : Type v) (finB' : Fintype IdxB') (eB : IdxB' ≃ P.IdxB) :
    DoubleFourCyclePacking H :=
  let dE := isoDartEquiv e
  let ρ' := dE.permCongr P.rot
  { rot := ρ'
    isRot := fun y₁ y₂ ↦ by
      obtain ⟨d₁, rfl⟩ := dE.surjective y₁; obtain ⟨d₂, rfl⟩ := dE.surjective y₂
      rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        P.isRot d₁ d₂]
      exact ⟨fun h ↦ congrArg e h, fun h ↦ e.injective h⟩
    connected :=
      { preconnected := fun y₁ y₂ ↦ by
          obtain ⟨w⟩ := P.connected.preconnected (e.symm y₁) (e.symm y₂)
          exact ⟨(w.map e.toHom).copy (e.apply_symm_apply y₁) (e.apply_symm_apply y₂)⟩
        nonempty := ⟨e P.connected.nonempty.some⟩ }
    minDeg := fun w ↦ by
      have hdeg : G.degree (e.symm w) = H.degree w := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
          ← Fintype.card_coe (G.neighborFinset (e.symm w)),
          ← Fintype.card_coe (H.neighborFinset w)]
        refine Fintype.card_congr
          (show G.neighborFinset (e.symm w) ≃ H.neighborFinset w from
            { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, (mem_neighborFinset H w (e x)).mpr (by
                have hadj := e.map_rel_iff.mpr ((mem_neighborFinset G (e.symm w) x).mp hx)
                rwa [e.apply_symm_apply] at hadj)⟩
              invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, (mem_neighborFinset G (e.symm w) (e.symm y)).mpr
                (e.symm.map_rel_iff.mpr ((mem_neighborFinset H w y).mp hy))⟩
              left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) })
      rw [← hdeg]; exact P.minDeg (e.symm w)
    allFour := fun f ↦ by
      obtain ⟨y, rfl⟩ := rotationFaceOf_surjective H ρ' f
      obtain ⟨d, rfl⟩ := dE.surjective y
      rw [rotationFaceDegree_eq_minimalPeriod]
      have hper : Function.minimalPeriod (rotationFacePerm H ρ') (dE d) =
          Function.minimalPeriod (rotationFacePerm G P.rot) d := by
        refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
          (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
        · change (rotationFacePerm H ρ' ^
              Function.minimalPeriod (rotationFacePerm G P.rot) d) (dE d) = dE d
          rw [isoDartEquiv_rotationFacePerm_pow]
          exact congrArg dE Function.iterate_minimalPeriod
        · have hp := Function.iterate_minimalPeriod
            (f := ⇑(rotationFacePerm H ρ')) (x := dE d)
          rw [← Perm.coe_pow, isoDartEquiv_rotationFacePerm_pow] at hp
          exact dE.injective hp
      rw [hper, ← rotationFaceDegree_eq_minimalPeriod]; exact P.allFour _
    IdxA := IdxA'
    finA := finA'
    dartA := fun i ↦ dE (P.dartA (eA i))
    IdxB := IdxB'
    finB := finB'
    dartB := fun j ↦ dE (P.dartB (eB j))
    faceA_inj := fun i₁ i₂ h ↦ eA.injective
      (P.faceA_inj ((isoDartEquiv_rotationFaceOf_eq_iff e P.rot _ _).mp h))
    faceB_inj := fun j₁ j₂ h ↦ eB.injective
      (P.faceB_inj ((isoDartEquiv_rotationFaceOf_eq_iff e P.rot _ _).mp h))
    faceA_ne_faceB := fun i j h ↦ P.faceA_ne_faceB (eA i) (eB j)
      ((isoDartEquiv_rotationFaceOf_eq_iff e P.rot _ _).mp h)
    vertA_bij := by
      have hcomp : (fun p : IdxA' × Fin 4 ↦
          ((rotationFacePerm H ρ' ^ p.2.val) (dE (P.dartA (eA p.1)))).fst) =
          fun p ↦ e (((rotationFacePerm G P.rot ^ p.2.val) (P.dartA (eA p.1))).fst) := by
        ext ⟨i, k⟩; rw [isoDartEquiv_rotationFacePerm_pow]; rfl
      rw [hcomp]
      exact e.bijective.comp
        (P.vertA_bij.comp (eA.prodCongr (Equiv.refl (Fin 4))).bijective)
    vertB_bij := by
      have hcomp : (fun p : IdxB' × Fin 4 ↦
          ((rotationFacePerm H ρ' ^ p.2.val) (dE (P.dartB (eB p.1)))).fst) =
          fun p ↦ e (((rotationFacePerm G P.rot ^ p.2.val) (P.dartB (eB p.1))).fst) := by
        ext ⟨j, k⟩; rw [isoDartEquiv_rotationFacePerm_pow]; rfl
      rw [hcomp]
      exact e.bijective.comp
        (P.vertB_bij.comp (eB.prodCongr (Equiv.refl (Fin 4))).bijective) }

/-- Transport a `DoubleFourCyclePacking` along a simple-graph isomorphism `e : G ≃g H`. -/
noncomputable def DoubleFourCyclePacking.iso {V : Type u} {W : Type v}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (P : DoubleFourCyclePacking G) (e : G ≃g H) : DoubleFourCyclePacking H :=
  P.isoWith e
    (ULift.{v, 0} (Fin (Fintype.card P.IdxA))) inferInstance
    (Equiv.ulift.trans (Fintype.equivFin P.IdxA).symm)
    (ULift.{v, 0} (Fin (Fintype.card P.IdxB))) inferInstance
    (Equiv.ulift.trans (Fintype.equivFin P.IdxB).symm)

/-- Any graph admitting a `DoubleFourCyclePacking` admits a strong orientable quadrilateral
surface embedding. -/
theorem DoubleFourCyclePacking.admitsQuadrilateralEmbedding {V : Type u} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (P : DoubleFourCyclePacking G) :
    G.AdmitsQuadrilateralEmbedding :=
  admitsQuadrilateralEmbedding_of_forall_faceDegree_eq_four
    P.connected P.minDeg P.isRot P.allFour

private def DoubleFourCyclePacking.swap {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : DoubleFourCyclePacking G) :
    DoubleFourCyclePacking G where
  rot := P.rot
  isRot := P.isRot
  connected := P.connected
  minDeg := P.minDeg
  allFour := P.allFour
  IdxA := P.IdxB
  finA := P.finB
  dartA := P.dartB
  IdxB := P.IdxA
  finB := P.finA
  dartB := P.dartA
  faceA_inj := P.faceB_inj
  faceB_inj := P.faceA_inj
  faceA_ne_faceB := fun i j ↦ (P.faceA_ne_faceB j i).symm
  vertA_bij := P.vertB_bij
  vertB_bij := P.vertA_bij

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Perm α) (n : ℕ) :
    e.permCongr σ ^ n = e.permCongr (σ ^ n) := by
  induction n with
  | zero => exact Equiv.ext fun x ↦ by simp
  | succ k ih => rw [pow_succ', ih, ← Equiv.permCongr_mul, pow_succ']

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Perm α) (m : ℤ) :
    e.permCongr σ ^ m = e.permCongr (σ ^ m) := by
  have hinv : (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := Equiv.ext fun _ ↦ rfl
  cases m with
  | ofNat n => simp [permCongr_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hinv, permCongr_pow, inv_pow, ← zpow_negSucc]

private lemma rotationFacePerm_inv_eq {V : Type u}
    {G : SimpleGraph V} (ρ : Perm G.Dart) :
    rotationFacePerm G ρ⁻¹ = ρ.permCongr (rotationFacePerm G ρ)⁻¹ := by
  refine Equiv.ext fun d ↦ ?_
  rw [rotationFacePerm_def, inv_inv, Equiv.permCongr_apply, Perm.mul_apply, dartSymmPerm_apply,
    rotationFacePerm_def, mul_inv_rev, inv_inv, Perm.mul_apply]
  have hρ : ρ (ρ.symm d) = d := ρ.apply_symm_apply d
  change ρ d.symm = ρ ((dartSymmPerm G)⁻¹ (ρ (ρ.symm d)))
  rw [hρ]
  have hsymm : (dartSymmPerm G)⁻¹ d = d.symm :=
    (dartSymmPerm G).symm_apply_eq.mpr (by rw [dartSymmPerm_apply, Dart.symm_symm])
  rw [hsymm]

private lemma rotationFacePerm_inv_zpow_fst {V : Type u}
    {G : SimpleGraph V} {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (m : ℤ) (d : G.Dart) :
    ((rotationFacePerm G ρ⁻¹ ^ m) (ρ d)).fst = ((rotationFacePerm G ρ ^ (-m)) d).fst := by
  rw [rotationFacePerm_inv_eq, permCongr_zpow, Equiv.permCongr_apply, ρ.symm_apply_apply,
    inv_zpow, ← zpow_neg]
  exact hρ.fst_apply _

private lemma rotationFacePerm_zpow_neg_of_deg_four {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) (k : Fin 4) :
    (rotationFacePerm G ρ ^ (-(k.val : ℤ))) d = (rotationFacePerm G ρ ^ (-k).val) d := by
  have h4 : (rotationFacePerm G ρ ^ (4 : ℤ)) d = d := by
    have h1 := faceCycleEquiv_add_one G ρ d (Fin.cast hdeg.symm 3)
    have hadd : Fin.cast hdeg.symm (3 : Fin 4) + 1 = Fin.cast hdeg.symm 0 := by
      ext; simp [Fin.val_add, hdeg]
    rw [hadd] at h1
    have hp4 : (rotationFacePerm G ρ ^ 4) d = d := by
      simpa [pow_succ', Perm.mul_apply] using h1.symm
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; exact hp4
  have hshift : ∀ m : ℤ, (rotationFacePerm G ρ ^ m) d = (rotationFacePerm G ρ ^ (m + 4)) d :=
    fun m ↦ by rw [zpow_add, Perm.mul_apply, h4]
  fin_cases k
  · simp
  · change (rotationFacePerm G ρ ^ (-1 : ℤ)) d = (rotationFacePerm G ρ ^ 3) d
    rw [hshift (-1), show (-1 + 4 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]
  · change (rotationFacePerm G ρ ^ (-2 : ℤ)) d = (rotationFacePerm G ρ ^ 2) d
    rw [hshift (-2), show (-2 + 4 : ℤ) = (2 : ℕ) by norm_num, zpow_natCast]
  · change (rotationFacePerm G ρ ^ (-3 : ℤ)) d = (rotationFacePerm G ρ ^ 1) d
    rw [hshift (-3), show (-3 + 4 : ℤ) = (1 : ℕ) by norm_num, zpow_natCast]

private lemma rotationFaceOf_inv_rot_eq_iff {V : Type u}
    {G : SimpleGraph V} (ρ : Perm G.Dart) (d₁ d₂ : G.Dart) :
    rotationFaceOf G ρ⁻¹ (ρ d₁) = rotationFaceOf G ρ⁻¹ (ρ d₂) ↔
      rotationFaceOf G ρ d₁ = rotationFaceOf G ρ d₂ := by
  rw [rotationFaceOf_eq_iff, rotationFaceOf_eq_iff, rotationFacePerm_inv_eq,
    Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Equiv.Perm.sameCycle_inv]

private def DoubleFourCyclePacking.inv {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : DoubleFourCyclePacking G) :
    DoubleFourCyclePacking G where
  rot := P.rot⁻¹
  isRot := fun d₁ d₂ ↦ by rw [Equiv.Perm.sameCycle_inv]; exact P.isRot d₁ d₂
  connected := P.connected
  minDeg := P.minDeg
  allFour := fun f ↦ by
    obtain ⟨x, rfl⟩ := rotationFaceOf_surjective G P.rot⁻¹ f
    let d := P.rot⁻¹ x
    have hx : x = P.rot d := (P.rot.apply_symm_apply x).symm
    rw [hx, rotationFaceDegree_eq_minimalPeriod]
    have hper : Function.minimalPeriod (rotationFacePerm G P.rot⁻¹) (P.rot d) =
        Function.minimalPeriod (rotationFacePerm G P.rot) d := by
      have hpow' : ∀ n : ℕ,
          (rotationFacePerm G P.rot⁻¹ ^ n) (P.rot d) =
            P.rot (((rotationFacePerm G P.rot)⁻¹ ^ n) d) := fun n ↦ by
        rw [rotationFacePerm_inv_eq, permCongr_pow, Equiv.permCongr_apply, P.rot.symm_apply_apply]
      have hfix : ∀ n : ℕ,
          (rotationFacePerm G P.rot⁻¹ ^ n) (P.rot d) = P.rot d ↔
            (rotationFacePerm G P.rot ^ n) d = d := fun n ↦ by
        rw [hpow' n, P.rot.injective.eq_iff, inv_pow]
        exact ⟨fun h ↦ by
          have := congrArg (⇑(rotationFacePerm G P.rot ^ n)) h
          rwa [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, eq_comm] at this,
          fun h ↦ by
          have := congrArg (⇑(rotationFacePerm G P.rot ^ n)⁻¹) h
          rwa [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply, eq_comm] at this⟩
      refine Nat.dvd_antisymm
        (Function.IsPeriodicPt.minimalPeriod_dvd ((hfix _).mpr Function.iterate_minimalPeriod))
        (Function.IsPeriodicPt.minimalPeriod_dvd ((hfix _).mp Function.iterate_minimalPeriod))
    rw [hper, ← rotationFaceDegree_eq_minimalPeriod]; exact P.allFour _
  IdxA := P.IdxA
  finA := P.finA
  dartA := fun i ↦ P.rot (P.dartA i)
  IdxB := P.IdxB
  finB := P.finB
  dartB := fun j ↦ P.rot (P.dartB j)
  faceA_inj := fun i₁ i₂ h ↦ P.faceA_inj ((rotationFaceOf_inv_rot_eq_iff P.rot _ _).mp h)
  faceB_inj := fun j₁ j₂ h ↦ P.faceB_inj ((rotationFaceOf_inv_rot_eq_iff P.rot _ _).mp h)
  faceA_ne_faceB := fun i j h ↦
    P.faceA_ne_faceB i j ((rotationFaceOf_inv_rot_eq_iff P.rot _ _).mp h)
  vertA_bij := by
    have hcomp : (fun p : P.IdxA × Fin 4 ↦
        ((rotationFacePerm G P.rot⁻¹ ^ p.2.val) (P.rot (P.dartA p.1))).fst) =
        fun p ↦ ((rotationFacePerm G P.rot ^ (-p.2).val) (P.dartA p.1)).fst := by
      ext ⟨i, k⟩
      rw [← zpow_natCast, rotationFacePerm_inv_zpow_fst P.isRot (k.val : ℤ),
        rotationFacePerm_zpow_neg_of_deg_four (P.allFour _) k]
    rw [hcomp]
    have hneg : Function.Bijective (fun p : P.IdxA × Fin 4 ↦ (p.1, -p.2)) :=
      ⟨fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ h ↦ by
        obtain ⟨rfl, hk⟩ := Prod.mk.inj h; exact Prod.ext rfl (neg_inj.mp hk),
       fun ⟨i, k⟩ ↦ ⟨(i, -k), by simp⟩⟩
    exact P.vertA_bij.comp hneg
  vertB_bij := by
    have hcomp : (fun p : P.IdxB × Fin 4 ↦
        ((rotationFacePerm G P.rot⁻¹ ^ p.2.val) (P.rot (P.dartB p.1))).fst) =
        fun p ↦ ((rotationFacePerm G P.rot ^ (-p.2).val) (P.dartB p.1)).fst := by
      ext ⟨j, k⟩
      rw [← zpow_natCast, rotationFacePerm_inv_zpow_fst P.isRot (k.val : ℤ),
        rotationFacePerm_zpow_neg_of_deg_four (P.allFour _) k]
    rw [hcomp]
    have hneg : Function.Bijective (fun p : P.IdxB × Fin 4 ↦ (p.1, -p.2)) :=
      ⟨fun ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h ↦ by
        obtain ⟨rfl, hk⟩ := Prod.mk.inj h; exact Prod.ext rfl (neg_inj.mp hk),
       fun ⟨j, k⟩ ↦ ⟨(j, -k), by simp⟩⟩
    exact P.vertB_bij.comp hneg

private def boxProdPathOneIso {V : Type u} (G : SimpleGraph V) : G □ pathGraph 1 ≃g G where
  toFun := Prod.fst
  invFun v := (v, 0)
  left_inv := fun ⟨_, j⟩ ↦ Prod.ext rfl (Fin.ext (by omega))
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ by
    rcases x with ⟨x₁, j₁⟩; rcases y with ⟨x₂, j₂⟩
    have hj : j₁ = j₂ := Fin.ext (by omega)
    simp [boxProd_adj, hj]

private def tubeStepEquiv : Fin 2 × Fin 4 ≃ Bool × Fin 4 where
  toFun
    | (0, 0) => (false, 0)
    | (0, 1) => (false, 1)
    | (0, 2) => (true, 1)
    | (0, 3) => (true, 0)
    | (1, 0) => (false, 2)
    | (1, 1) => (false, 3)
    | (1, 2) => (true, 3)
    | (1, 3) => (true, 2)
  invFun
    | (false, 0) => (0, 0)
    | (false, 1) => (0, 1)
    | (true, 1) => (0, 2)
    | (true, 0) => (0, 3)
    | (false, 2) => (1, 0)
    | (false, 3) => (1, 1)
    | (true, 3) => (1, 2)
    | (true, 2) => (1, 3)
  left_inv := fun ⟨r, k⟩ ↦ by fin_cases r <;> fin_cases k <;> rfl
  right_inv := fun ⟨b, k⟩ ↦ by fin_cases b <;> fin_cases k <;> rfl

@[instance_reducible]
private def decRelBoxProdAdj_ag {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G □ H).Adj := fun x y ↦
  decidable_of_iff
    ((G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (H.Adj x.2 y.2 ∧ x.1 = y.1))
    (boxProd_adj (G := G) (H := H)).symm

section BoxProdPackingInternal

attribute [local instance] decRelBoxProdAdj_ag

private noncomputable def boxProdPackingStep {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (m : ℕ)
    (Pcur : DoubleFourCyclePacking G)
    (Q : DoubleFourCyclePacking (G □ pathGraph (m + 1)))
    (topEmb : Pcur.IdxA ↪ Q.IdxA)
    (htop : ∀ i (k : Fin 4),
      ((rotationFacePerm (G □ pathGraph (m + 1)) Q.rot ^ k.val) (Q.dartA (topEmb i))).fst =
        (((rotationFacePerm G Pcur.rot ^ k.val) (Pcur.dartA i)).fst, Fin.last m)) :
    Σ' (Pnext : DoubleFourCyclePacking G)
      (Qnext : DoubleFourCyclePacking (G □ pathGraph (m + 2)))
      (topEmbNext : Pnext.IdxA ↪ Qnext.IdxA),
      ∀ i (k : Fin 4),
        ((rotationFacePerm (G □ pathGraph (m + 2)) Qnext.rot ^ k.val)
            (Qnext.dartA (topEmbNext i))).fst =
          (((rotationFacePerm G Pnext.rot ^ k.val) (Pnext.dartA i)).fst, Fin.last (m + 1)) := by
  let G₁ := G □ pathGraph (m + 1)
  let P₂ := Pcur.inv
  let a : Pcur.IdxA → G₁.Dart := fun t ↦ Q.dartA (topEmb t)
  let b : Pcur.IdxA → G.Dart := fun t ↦ P₂.dartA t
  let u : Pcur.IdxA → Fin 4 → V × Fin (m + 1) :=
    fun t k ↦ ((rotationFacePerm G₁ Q.rot ^ k.val) (a t)).fst
  let v : Pcur.IdxA → Fin 4 → V :=
    fun t k ↦ ((rotationFacePerm G P₂.rot ^ (-(k.val : ℤ))) (b t)).fst
  have hu_eq : ∀ t k, u t k = (((rotationFacePerm G Pcur.rot ^ k.val) (Pcur.dartA t)).fst,
      Fin.last m) := fun t k ↦ htop t k
  have hv_eq : ∀ t k, v t k = ((rotationFacePerm G Pcur.rot ^ k.val) (Pcur.dartA t)).fst :=
    fun t k ↦ by
      dsimp only [v, P₂, b, DoubleFourCyclePacking.inv]
      have h := rotationFacePerm_inv_zpow_fst Pcur.isRot (-(k.val : ℤ)) (Pcur.dartA t)
      rw [neg_neg, zpow_natCast] at h; exact h
  have ha4 : ∀ t, rotationFaceDegree G₁ Q.rot (rotationFaceOf G₁ Q.rot (a t)) = 4 :=
    fun _ ↦ Q.allFour _
  have hb4 : ∀ t, rotationFaceDegree G P₂.rot (rotationFaceOf G P₂.rot (b t)) = 4 :=
    fun _ ↦ P₂.allFour _
  have ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ Q.rot (a t)) :=
    Q.faceA_inj.comp topEmb.injective
  have hb_inj : Function.Injective (fun t ↦ rotationFaceOf G P₂.rot (b t)) := P₂.faceA_inj
  have hbridge_inj : Function.Injective (fun p : Pcur.IdxA × Fin 4 ↦ (u p.1 p.2, v p.1 p.2)) := by
    rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq
    have hv : v t₁ k₁ = v t₂ k₂ := (Prod.mk.inj heq).2
    rw [hv_eq, hv_eq] at hv; exact Pcur.vertA_bij.1 hv
  have _ : Nonempty Pcur.IdxA := by
    obtain ⟨v₀⟩ := Pcur.connected.nonempty
    obtain ⟨p, _⟩ := Pcur.vertA_bij.2 v₀
    exact ⟨p.1⟩
  let Gg := faceGluedGraph G₁ G u v
  let ρg := faceGluedRotation Q.rot P₂.rot a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let twoMul : Fin 2 → Fin 4
    | 0 => 0
    | 1 => 2
  have htwoMul_inj : Function.Injective twoMul := fun r₁ r₂ h ↦ by
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd (congrArg Fin.val h) (by simp [twoMul])
    · exact absurd (congrArg Fin.val h) (by simp [twoMul])
    · rfl
  let IdxAg := {i : Q.IdxA // i ∉ Set.range topEmb} ⊕ (Pcur.IdxA × Fin 2)
  let finAg : Fintype IdxAg := by classical exact inferInstance
  let dartAg : IdxAg → Gg.Dart
    | .inl i => faceGluedDartInl G₁ G u v (Q.dartA i.val)
    | .inr (t, r) => faceGluedDartInl G₁ G u v ((rotationFacePerm G₁ Q.rot ^ (twoMul r).val) (a t))
  let IdxBg := Q.IdxB ⊕ Pcur.IdxB
  let finBg : Fintype IdxBg := inferInstance
  let dartBg : IdxBg → Gg.Dart
    | .inl j => faceGluedDartInl G₁ G u v (Q.dartB j)
    | .inr j => faceGluedDartInr G₁ G u v (P₂.dartB j)
  have hnotA : ∀ i : Q.IdxA, i ∉ Set.range topEmb →
      rotationFaceOf G₁ Q.rot (Q.dartA i) ∉ Set.range (fun t ↦ rotationFaceOf G₁ Q.rot (a t)) :=
    fun i hi ⟨t, ht⟩ ↦ hi ⟨t, (Q.faceA_inj ht.symm).symm⟩
  have hnotBA : ∀ j : Q.IdxB,
      rotationFaceOf G₁ Q.rot (Q.dartB j) ∉ Set.range (fun t ↦ rotationFaceOf G₁ Q.rot (a t)) :=
    fun j ⟨t, ht⟩ ↦ Q.faceA_ne_faceB (topEmb t) j ht
  have hnotBB : ∀ j : Pcur.IdxB,
      rotationFaceOf G P₂.rot (P₂.dartB j) ∉ Set.range (fun t ↦ rotationFaceOf G P₂.rot (b t)) :=
    fun j ⟨t, ht⟩ ↦ P₂.faceA_ne_faceB t j ht
  let eF := faceGluedRotationFaceEquiv Q.rot P₂.rot a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let tubeFace : Pcur.IdxA × Fin 2 × Fin 4 → (V × Fin (m + 1)) ⊕ V := fun ⟨t, r, k⟩ ↦
    ((rotationFacePerm Gg ρg ^ k.val) (dartAg (.inr (t, r)))).fst
  have htubeFace : ∀ t r k,
      tubeFace (t, r, k) =
        if (tubeStepEquiv (r, k)).1 then Sum.inr (v t (tubeStepEquiv (r, k)).2)
        else Sum.inl (v t (tubeStepEquiv (r, k)).2, Fin.last m) := fun t r k ↦ by
    dsimp only [tubeFace, dartAg]
    fin_cases r
    · obtain ⟨h1, h2, h3, -⟩ :=
        rotationFacePerm_faceGluedRotation_tube_pows Q.rot P₂.rot a b ha4 hb4 ha_inj hb_inj
          hbridge_inj t 0
      fin_cases k
      · change Sum.inl (u t 0) = _; rw [hu_eq, hv_eq]; rfl
      · change ((rotationFacePerm Gg ρg ^ 1) _).fst = _; rw [h1]
        exact congrArg Sum.inl ((hu_eq t 1).trans (by rw [hv_eq]; rfl))
      · change ((rotationFacePerm Gg ρg ^ 2) _).fst = _; rw [h2]; rfl
      · change ((rotationFacePerm Gg ρg ^ 3) _).fst = _; rw [h3]; rfl
    · obtain ⟨h1, h2, h3, -⟩ :=
        rotationFacePerm_faceGluedRotation_tube_pows Q.rot P₂.rot a b ha4 hb4 ha_inj hb_inj
          hbridge_inj t 2
      fin_cases k
      · change Sum.inl (u t 2) = _; rw [hu_eq, hv_eq]; rfl
      · change ((rotationFacePerm Gg ρg ^ 1) _).fst = _; rw [h1]
        exact congrArg Sum.inl ((hu_eq t 3).trans (by rw [hv_eq]; rfl))
      · change ((rotationFacePerm Gg ρg ^ 2) _).fst = _; rw [h2]; rfl
      · change ((rotationFacePerm Gg ρg ^ 3) _).fst = _; rw [h3]; rfl
  let Qglue : DoubleFourCyclePacking Gg :=
    { rot := ρg
      isRot := isGraphRotation_faceGluedRotation Q.isRot P₂.isRot a b ha4 hb4 ha_inj hb_inj
        hbridge_inj
      connected := faceGluedGraph_connected u v Q.connected P₂.connected
      minDeg := fun x ↦ by
        rcases x with x₁ | x₂
        · have hle : G₁.degree x₁ ≤ Gg.degree (Sum.inl x₁) := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Sum.inl (fun y hy ↦ ?_) (fun _ _ _ _ h ↦
              Sum.inl.inj h)
            exact (mem_neighborFinset Gg (Sum.inl x₁) (Sum.inl y)).mpr
              ((faceGluedGraph_adj_inl_inl G₁ G u v x₁ y).mpr ((mem_neighborFinset G₁ x₁ y).mp hy))
          exact (Q.minDeg x₁).trans (by convert hle)
        · have hle : G.degree x₂ ≤ Gg.degree (Sum.inr x₂) := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_injOn Sum.inr (fun y hy ↦ ?_) (fun _ _ _ _ h ↦
              Sum.inr.inj h)
            exact (mem_neighborFinset Gg (Sum.inr x₂) (Sum.inr y)).mpr
              ((faceGluedGraph_adj_inr_inr G₁ G u v x₂ y).mpr ((mem_neighborFinset G x₂ y).mp hy))
          exact (P₂.minDeg x₂).trans hle
      allFour := fun f ↦ rotationFaceDegree_faceGluedRotation_eq_four Q.rot P₂.rot a b ha4 hb4
        ha_inj hb_inj hbridge_inj Q.allFour P₂.allFour f
      IdxA := IdxAg
      finA := finAg
      dartA := dartAg
      IdxB := IdxBg
      finB := finBg
      dartB := dartBg
      faceA_inj := fun x₁ x₂ hx ↦ by
        have hx' := congrArg eF hx
        rcases x₁ with ⟨i₁, hi₁⟩ | ⟨t₁, r₁⟩ <;> rcases x₂ with ⟨i₂, hi₂⟩ | ⟨t₂, r₂⟩
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i₁ hi₁),
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i₂ hi₂)] at hx'
          exact congrArg Sum.inl
            (Subtype.ext (Q.faceA_inj (congrArg Subtype.val (Sum.inl.inj hx'))))
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i₁ hi₁),
            faceGluedRotationFaceEquiv_tube] at hx'
          exact (Sum.inl_ne_inr hx').elim
        · rw [faceGluedRotationFaceEquiv_tube,
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i₂ hi₂)] at hx'
          exact (Sum.inr_ne_inl hx').elim
        · rw [faceGluedRotationFaceEquiv_tube,
            faceGluedRotationFaceEquiv_tube] at hx'
          have hp := Sum.inr.inj (Sum.inr.inj hx')
          exact congrArg Sum.inr (Prod.ext (Prod.mk.inj hp).1 (htwoMul_inj (Prod.mk.inj hp).2))
      faceB_inj := fun y₁ y₂ hy ↦ by
        have hy' := congrArg eF hy
        rcases y₁ with j₁ | j₁ <;> rcases y₂ with j₂ | j₂
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j₁),
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j₂)] at hy'
          exact congrArg Sum.inl (Q.faceB_inj (congrArg Subtype.val (Sum.inl.inj hy')))
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j₁),
            faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j₂)] at hy'
          exact (Sum.inl_ne_inr hy').elim
        · rw [faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j₁),
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j₂)] at hy'
          exact (Sum.inr_ne_inl hy').elim
        · rw [faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j₁),
            faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j₂)] at hy'
          exact congrArg Sum.inr
            (P₂.faceB_inj (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj hy'))))
      faceA_ne_faceB := fun x y h ↦ by
        have h' := congrArg eF h
        rcases x with ⟨i, hi⟩ | ⟨t, r⟩ <;> rcases y with j | j
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i hi),
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j)] at h'
          exact Q.faceA_ne_faceB i j (congrArg Subtype.val (Sum.inl.inj h'))
        · rw [faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotA i hi),
            faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j)] at h'
          exact Sum.inl_ne_inr h'
        · rw [faceGluedRotationFaceEquiv_tube,
            faceGluedRotationFaceEquiv_inl _ _ _ _ _ _ _ _ _ (hnotBA j)] at h'
          exact Sum.inr_ne_inl h'
        · rw [faceGluedRotationFaceEquiv_tube,
            faceGluedRotationFaceEquiv_inr _ _ _ _ _ _ _ _ _ (hnotBB j)] at h'
          exact Sum.inr_ne_inl (Sum.inr.inj h')
      vertA_bij := by
        refine ⟨?_, ?_⟩
        · rintro ⟨x₁, k₁⟩ ⟨x₂, k₂⟩ heq
          rcases x₁ with ⟨i₁, hi₁⟩ | ⟨t₁, r₁⟩ <;> rcases x₂ with ⟨i₂, hi₂⟩ | ⟨t₂, r₂⟩
          · dsimp only at heq
            rw [rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotA i₁ hi₁),
              rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotA i₂ hi₂)] at heq
            change Sum.inl (((rotationFacePerm G₁ Q.rot ^ k₁.val) (Q.dartA i₁)).fst) =
              Sum.inl (((rotationFacePerm G₁ Q.rot ^ k₂.val) (Q.dartA i₂)).fst) at heq
            have hp := Q.vertA_bij.1 (show (fun p : Q.IdxA × Fin 4 ↦
              ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst) (i₁, k₁) =
              (fun p : Q.IdxA × Fin 4 ↦
                ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst) (i₂, k₂)
              from Sum.inl.inj heq)
            exact Prod.ext (congrArg Sum.inl (Subtype.ext (Prod.mk.inj hp).1)) (Prod.mk.inj hp).2
          · dsimp only at heq
            rw [rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotA i₁ hi₁)] at heq
            change Sum.inl (((rotationFacePerm G₁ Q.rot ^ k₁.val) (Q.dartA i₁)).fst) =
              tubeFace (t₂, r₂, k₂) at heq
            rw [htubeFace t₂ r₂ k₂] at heq
            cases hb : (tubeStepEquiv (r₂, k₂)).1
            · rw [hb] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              have hq := Sum.inl.inj heq
              rw [hv_eq, ← hu_eq t₂ (tubeStepEquiv (r₂, k₂)).2] at hq
              have hp := Q.vertA_bij.1 (show (fun p : Q.IdxA × Fin 4 ↦
                ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst) (i₁, k₁) =
                (fun p : Q.IdxA × Fin 4 ↦
                  ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst)
                  (topEmb t₂, (tubeStepEquiv (r₂, k₂)).2) from hq)
              exact (hi₁ ⟨t₂, (Prod.mk.inj hp).1.symm⟩).elim
            · rw [hb] at heq; simp only [↓reduceIte] at heq; exact (Sum.inl_ne_inr heq).elim
          · dsimp only at heq
            rw [rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotA i₂ hi₂)] at heq
            change tubeFace (t₁, r₁, k₁) =
              Sum.inl (((rotationFacePerm G₁ Q.rot ^ k₂.val) (Q.dartA i₂)).fst) at heq
            rw [htubeFace t₁ r₁ k₁] at heq
            cases hb : (tubeStepEquiv (r₁, k₁)).1
            · rw [hb] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              have hq := Sum.inl.inj heq
              rw [hv_eq, ← hu_eq t₁ (tubeStepEquiv (r₁, k₁)).2] at hq
              have hp := Q.vertA_bij.1 (show (fun p : Q.IdxA × Fin 4 ↦
                ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst)
                  (topEmb t₁, (tubeStepEquiv (r₁, k₁)).2) =
                (fun p : Q.IdxA × Fin 4 ↦
                  ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartA p.1)).fst) (i₂, k₂) from hq)
              exact (hi₂ ⟨t₁, (Prod.mk.inj hp).1⟩).elim
            · rw [hb] at heq; simp only [↓reduceIte] at heq; exact (Sum.inr_ne_inl heq).elim
          · change tubeFace (t₁, r₁, k₁) = tubeFace (t₂, r₂, k₂) at heq
            rw [htubeFace t₁ r₁ k₁, htubeFace t₂ r₂ k₂] at heq
            cases hb₁ : (tubeStepEquiv (r₁, k₁)).1 <;> cases hb₂ : (tubeStepEquiv (r₂, k₂)).1
            · rw [hb₁, hb₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              have hv : v t₁ (tubeStepEquiv (r₁, k₁)).2 = v t₂ (tubeStepEquiv (r₂, k₂)).2 :=
                (Prod.mk.inj (Sum.inl.inj heq)).1
              rw [hv_eq, hv_eq] at hv
              have hp := Pcur.vertA_bij.1 (show (fun p : Pcur.IdxA × Fin 4 ↦
                ((rotationFacePerm G Pcur.rot ^ p.2.val) (Pcur.dartA p.1)).fst)
                  (t₁, (tubeStepEquiv (r₁, k₁)).2) =
                (fun p : Pcur.IdxA × Fin 4 ↦
                  ((rotationFacePerm G Pcur.rot ^ p.2.val) (Pcur.dartA p.1)).fst)
                  (t₂, (tubeStepEquiv (r₂, k₂)).2) from hv)
              have hts : tubeStepEquiv (r₁, k₁) = tubeStepEquiv (r₂, k₂) :=
                Prod.ext (hb₁.trans hb₂.symm) (Prod.mk.inj hp).2
              have hrk := tubeStepEquiv.injective hts
              exact Prod.ext (congrArg Sum.inr (Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hrk).1))
                (Prod.mk.inj hrk).2
            · rw [hb₁, hb₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              exact (Sum.inl_ne_inr heq).elim
            · rw [hb₁, hb₂] at heq; simp only [Bool.false_eq_true, ↓reduceIte] at heq
              exact (Sum.inr_ne_inl heq).elim
            · rw [hb₁, hb₂] at heq; simp only [↓reduceIte] at heq
              have hv : v t₁ (tubeStepEquiv (r₁, k₁)).2 = v t₂ (tubeStepEquiv (r₂, k₂)).2 :=
                Sum.inr.inj heq
              rw [hv_eq, hv_eq] at hv
              have hp := Pcur.vertA_bij.1 (show (fun p : Pcur.IdxA × Fin 4 ↦
                ((rotationFacePerm G Pcur.rot ^ p.2.val) (Pcur.dartA p.1)).fst)
                  (t₁, (tubeStepEquiv (r₁, k₁)).2) =
                (fun p : Pcur.IdxA × Fin 4 ↦
                  ((rotationFacePerm G Pcur.rot ^ p.2.val) (Pcur.dartA p.1)).fst)
                  (t₂, (tubeStepEquiv (r₂, k₂)).2) from hv)
              have hts : tubeStepEquiv (r₁, k₁) = tubeStepEquiv (r₂, k₂) :=
                Prod.ext (hb₁.trans hb₂.symm) (Prod.mk.inj hp).2
              have hrk := tubeStepEquiv.injective hts
              exact Prod.ext (congrArg Sum.inr (Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hrk).1))
                (Prod.mk.inj hrk).2
        · rintro (⟨x, j⟩ | y)
          · by_cases hj : j = Fin.last m
            · subst hj
              obtain ⟨⟨t, k'⟩, hk'⟩ := Pcur.vertA_bij.2 x
              obtain ⟨⟨r, k⟩, hrk⟩ := tubeStepEquiv.surjective (false, k')
              refine ⟨(.inr (t, r), k), ?_⟩
              change tubeFace (t, r, k) = Sum.inl (x, Fin.last m)
              rw [htubeFace t r k, hrk]; dsimp only
              simp only [Bool.false_eq_true, ↓reduceIte, hv_eq]
              exact congrArg (fun z ↦ Sum.inl (z, Fin.last m)) hk'
            · obtain ⟨⟨i, k⟩, hik⟩ := Q.vertA_bij.2 (x, j)
              have hi : i ∉ Set.range topEmb := by
                rintro ⟨t, rfl⟩; have ht := htop t k
                dsimp only at hik; rw [hik] at ht
                exact hj (Prod.mk.inj ht).2
              refine ⟨(.inl ⟨i, hi⟩, k), ?_⟩
              dsimp only
              rw [rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotA i hi)]
              exact congrArg Sum.inl hik
          · obtain ⟨⟨t, k'⟩, hk'⟩ := Pcur.vertA_bij.2 y
            obtain ⟨⟨r, k⟩, hrk⟩ := tubeStepEquiv.surjective (true, k')
            refine ⟨(.inr (t, r), k), ?_⟩
            change tubeFace (t, r, k) = Sum.inr y
            rw [htubeFace t r k, hrk]; dsimp only
            simp only [↓reduceIte, hv_eq]; exact congrArg Sum.inr hk'
      vertB_bij := by
        have hcomp : (fun p : IdxBg × Fin 4 ↦
            ((rotationFacePerm Gg ρg ^ p.2.val) (dartBg p.1)).fst) =
            (Sum.map
              (fun p : Q.IdxB × Fin 4 ↦ ((rotationFacePerm G₁ Q.rot ^ p.2.val) (Q.dartB p.1)).fst)
              (fun p : Pcur.IdxB × Fin 4 ↦
                ((rotationFacePerm G P₂.rot ^ p.2.val) (P₂.dartB p.1)).fst)) ∘
              (Equiv.sumProdDistrib Q.IdxB Pcur.IdxB (Fin 4)) := by
          ext ⟨j | j, k⟩
          · change ((rotationFacePerm Gg ρg ^ k.val) (faceGluedDartInl G₁ G u v (Q.dartB j))).fst =
              Sum.inl (((rotationFacePerm G₁ Q.rot ^ k.val) (Q.dartB j)).fst)
            rw [rotationFacePerm_faceGluedRotation_inl_pow _ _ _ _ _ _ _ _ _ (hnotBA j)]; rfl
          · change ((rotationFacePerm Gg ρg ^ k.val) (faceGluedDartInr G₁ G u v (P₂.dartB j))).fst =
              Sum.inr (((rotationFacePerm G P₂.rot ^ k.val) (P₂.dartB j)).fst)
            rw [rotationFacePerm_faceGluedRotation_inr_pow _ _ _ _ _ _ _ _ _ (hnotBB j)]; rfl
        rw [hcomp]
        exact (Q.vertB_bij.sumMap P₂.vertB_bij).comp (Equiv.sumProdDistrib _ _ _).bijective }
  let eGlued : Gg ≃g G □ pathGraph (m + 2) :=
    { toFun := Sum.elim (fun p ↦ (p.1, p.2.castSucc)) (fun y ↦ (y, Fin.last (m + 1)))
      invFun := fun (x, j) ↦
        if h : j.val < m + 1 then .inl (x, ⟨j.val, h⟩) else .inr x
      left_inv := fun p ↦ by
        rcases p with ⟨x, j⟩ | y
        · dsimp only [Sum.elim]; split_ifs with h
          · exact congrArg Sum.inl (Prod.ext rfl (Fin.ext (by simp)))
          · exact absurd (by simp [j.isLt] : j.castSucc.val < m + 1) h
        · dsimp only [Sum.elim]; split_ifs with h
          · simp [Fin.val_last] at h
          · rfl
      right_inv := fun ⟨x, j⟩ ↦ by
        dsimp only; split_ifs with h
        · exact Prod.ext rfl (Fin.ext (by dsimp only [Sum.elim]; simp))
        · exact Prod.ext rfl (Fin.ext (by
            dsimp only [Sum.elim]; simp only [Fin.val_last]; have := j.isLt; omega))
      map_rel_iff' := fun {p₁ p₂} ↦ by
        rcases p₁ with ⟨x₁, j₁⟩ | y₁ <;> rcases p₂ with ⟨x₂, j₂⟩ | y₂
        · change (G □ pathGraph (m + 2)).Adj (x₁, j₁.castSucc) (x₂, j₂.castSucc) ↔
            Gg.Adj (.inl (x₁, j₁)) (.inl (x₂, j₂))
          rw [faceGluedGraph_adj_inl_inl]
          dsimp only [G₁]
          simp only [boxProd_adj, Fin.castSucc_inj, pathGraph_adj, Fin.val_castSucc]
        · change (G □ pathGraph (m + 2)).Adj (x₁, j₁.castSucc) (y₂, Fin.last (m + 1)) ↔
            Gg.Adj (.inl (x₁, j₁)) (.inr y₂)
          have hne : j₁.castSucc ≠ Fin.last (m + 1) := fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; have := j₁.isLt; omega
          have hadj : (pathGraph (m + 2)).Adj j₁.castSucc (Fin.last (m + 1)) ↔ j₁ = Fin.last m := by
            rw [pathGraph_adj]
            simp only [Fin.val_castSucc, Fin.val_last]
            constructor
            · rintro (h | h)
              · exact Fin.ext (by simp [Fin.val_last]; omega)
              · have := j₁.isLt; omega
            · rintro rfl; left; simp
          simp only [boxProd_adj, hne, and_false, false_or, hadj]
          change (j₁ = Fin.last m ∧ x₁ = y₂) ↔ (∃ t k, u t k = (x₁, j₁) ∧ v t k = y₂)
          constructor
          · rintro ⟨rfl, rfl⟩
            obtain ⟨⟨t, k⟩, hk⟩ := Pcur.vertA_bij.2 x₁
            dsimp only at hk
            exact ⟨t, k, by rw [hu_eq, hk], by rw [hv_eq, hk]⟩
          · rintro ⟨t, k, hu, hv⟩
            rw [hu_eq] at hu; rw [hv_eq] at hv
            exact ⟨(Prod.mk.inj hu).2.symm, (Prod.mk.inj hu).1.symm.trans hv⟩
        · change (G □ pathGraph (m + 2)).Adj (y₁, Fin.last (m + 1)) (x₂, j₂.castSucc) ↔
            Gg.Adj (.inr y₁) (.inl (x₂, j₂))
          have hne : Fin.last (m + 1) ≠ j₂.castSucc := fun h ↦ by
            have hv := congrArg Fin.val h; simp at hv; have := j₂.isLt; omega
          have hadj : (pathGraph (m + 2)).Adj (Fin.last (m + 1)) j₂.castSucc ↔ j₂ = Fin.last m := by
            rw [pathGraph_adj]
            simp only [Fin.val_castSucc, Fin.val_last]
            constructor
            · rintro (h | h)
              · have := j₂.isLt; omega
              · exact Fin.ext (by simp [Fin.val_last]; omega)
            · rintro rfl; right; simp
          simp only [boxProd_adj, hne, and_false, false_or, hadj]
          change (j₂ = Fin.last m ∧ y₁ = x₂) ↔ (∃ t k, u t k = (x₂, j₂) ∧ v t k = y₁)
          constructor
          · rintro ⟨rfl, rfl⟩
            obtain ⟨⟨t, k⟩, hk⟩ := Pcur.vertA_bij.2 y₁
            dsimp only at hk
            exact ⟨t, k, by rw [hu_eq, hk], by rw [hv_eq, hk]⟩
          · rintro ⟨t, k, hu, hv⟩
            rw [hu_eq] at hu; rw [hv_eq] at hv
            exact ⟨(Prod.mk.inj hu).2.symm, hv.symm.trans (Prod.mk.inj hu).1⟩
        · change (G □ pathGraph (m + 2)).Adj (y₁, Fin.last (m + 1)) (y₂, Fin.last (m + 1)) ↔
            Gg.Adj (.inr y₁) (.inr y₂)
          have hna : ¬ (pathGraph (m + 2)).Adj (Fin.last (m + 1)) (Fin.last (m + 1)) :=
            (pathGraph (m + 2)).loopless.irrefl _
          simp only [boxProd_adj, hna, false_and, or_false, and_true, Gg,
            faceGluedGraph_adj_inr_inr] }
  let Pnext := Pcur.inv.swap
  let Qnext := Qglue.swap.isoWith eGlued IdxBg finBg (Equiv.refl _) IdxAg finAg (Equiv.refl _)
  let topEmbNext : Pnext.IdxA ↪ Qnext.IdxA :=
    ⟨fun j ↦ (Sum.inr j : IdxBg), fun _ _ h ↦ Sum.inr.inj h⟩
  refine ⟨Pnext, Qnext, topEmbNext, fun j k ↦ ?_⟩
  change ((rotationFacePerm _ ((isoDartEquiv eGlued).permCongr ρg) ^ k.val)
      (isoDartEquiv eGlued (faceGluedDartInr G₁ G u v (P₂.dartB j)))).fst = _
  rw [isoDartEquiv_rotationFacePerm_pow,
    rotationFacePerm_faceGluedRotation_inr_pow _ _ _ _ _ _ _ _ _ (hnotBB j)]
  rfl

private noncomputable def boxProdPackingAux {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : DoubleFourCyclePacking G) :
    ∀ m : ℕ, Σ' (Pcur : DoubleFourCyclePacking G)
      (Q : DoubleFourCyclePacking (G □ pathGraph (m + 1)))
      (topEmb : Pcur.IdxA ↪ Q.IdxA),
      ∀ i (k : Fin 4),
        ((rotationFacePerm (G □ pathGraph (m + 1)) Q.rot ^ k.val) (Q.dartA (topEmb i))).fst =
          (((rotationFacePerm G Pcur.rot ^ k.val) (Pcur.dartA i)).fst, Fin.last m)
  | 0 =>
    let Q₀ := P.isoWith (boxProdPathOneIso G).symm P.IdxA P.finA (Equiv.refl _)
      P.IdxB P.finB (Equiv.refl _)
    ⟨P, Q₀, ⟨fun i ↦ (i : Q₀.IdxA), fun _ _ h ↦ h⟩, fun i k ↦ by
      change ((rotationFacePerm _ ((isoDartEquiv (boxProdPathOneIso G).symm).permCongr P.rot) ^
          k.val) (isoDartEquiv (boxProdPathOneIso G).symm (P.dartA i))).fst = _
      rw [isoDartEquiv_rotationFacePerm_pow]
      rfl⟩
  | m + 1 =>
    let ⟨Pcur, Q, topEmb, htop⟩ := boxProdPackingAux P m
    boxProdPackingStep m Pcur Q topEmb htop

end BoxProdPackingInternal

/-- Iterated box product of a `DoubleFourCyclePacking` graph `G` with any nonempty path graph
`pathGraph (m + 1)` admits a `DoubleFourCyclePacking`. -/
theorem DoubleFourCyclePacking.boxProd_pathGraph_add_one {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (P : DoubleFourCyclePacking G) (m : ℕ)
    [d : DecidableRel (G □ pathGraph (m + 1)).Adj] :
    Nonempty (DoubleFourCyclePacking (G □ pathGraph (m + 1))) := by
  let d₀ := decRelBoxProdAdj_ag G (pathGraph (m + 1))
  obtain rfl : d₀ = d := Subsingleton.elim _ _
  exact ⟨(boxProdPackingAux P m).2.1⟩

end AlternatingProductPacking

end SimpleGraph
