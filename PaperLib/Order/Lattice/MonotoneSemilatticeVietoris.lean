module

public import PaperLib.Order.Lattice.MonotoneSemilatticeDuality

/-!
# Monotone Lower-Vietoris Families and Quotient Congruences

This module develops Lower-Vietoris-type representations for $mS$-spaces and monotone
meet-semilattices with top following Calomino, Menchón, and Zuluaga Botero (*A Topological
Duality for Monotone Expansions of Semilattices*, Appl. Categor. Struct. 30 (2022), 1257–1282,
Section 5). It introduces hit-increasing subbase subsets, relational hit-images, the canonical
Vietoris multirelation, monotone Lower-Vietoris-type families, induced multirelations on quotients
by surjective homomorphisms, one-to-one monotone meet-relations, and congruence-kernel bridges.
All results are proved under standard Lean axioms.

## References

* B. Gimenez, G. Pelaitay, W. Zuluaga, *A Stone-type duality for semilattices with adjunctions*,
  arXiv:2412.02063 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Order

section HitIncreasingAndRelHitImage

private lemma mem_vietorisHit_iff {X : Type*} {K F : Set (Set X)} {U : Set X}
    {Y : LowerVietoris K F} :
    Y ∈ vietorisHit K F U ↔ (Y.val ∩ U).Nonempty := by rfl

/-- Subbasic elements `V ∈ K` whose Lower-Vietoris hit set `◇_F(V)` contains `◇_F(U)` for some
`U ∈ H ∩ K`. -/
def hitIncreasing {X : Type*} (K F H : Set (Set X)) : Set (Set X) :=
  {V ∈ K | ∃ U ∈ H ∩ K, vietorisHit K F U ⊆ vietorisHit K F V}

/-- Definitional unfolding of `Order.hitIncreasing`. -/
theorem hitIncreasing_def {X : Type*} (K F H : Set (Set X)) :
    hitIncreasing K F H = {V ∈ K | ∃ U ∈ H ∩ K, vietorisHit K F U ⊆ vietorisHit K F V} := by
  rfl

@[simp] lemma mem_hitIncreasing_iff {X : Type*} {K F H : Set (Set X)} {V : Set X} :
    V ∈ hitIncreasing K F H ↔ V ∈ K ∧ ∃ U ∈ H ∩ K, vietorisHit K F U ⊆ vietorisHit K F V := by
  rfl

/-- `H` is hit-increasing in `K` relative to `F` if `hitIncreasing K F H = H ∩ K`. -/
def IsHitIncreasing {X : Type*} (K F H : Set (Set X)) : Prop :=
  hitIncreasing K F H = H ∩ K

/-- Definitional unfolding of `Order.IsHitIncreasing`. -/
theorem isHitIncreasing_def {X : Type*} (K F H : Set (Set X)) :
    IsHitIncreasing K F H = (hitIncreasing K F H = H ∩ K) := by rfl

@[simp] lemma isHitIncreasing_iff {X : Type*} {K F H : Set (Set X)} :
    IsHitIncreasing K F H ↔ hitIncreasing K F H = H ∩ K := by rfl

/-- Elementwise characterization of `Order.IsHitIncreasing`. -/
theorem isHitIncreasing_iff_forall {X : Type*} {K F H : Set (Set X)} :
    IsHitIncreasing K F H ↔
      ∀ U ∈ H ∩ K, ∀ V ∈ K, vietorisHit K F U ⊆ vietorisHit K F V → V ∈ H := by
  refine ⟨fun h U hU V hV hsub ↦ ?_, fun h ↦ Set.Subset.antisymm ?_ ?_⟩
  · have hmem : V ∈ hitIncreasing K F H := ⟨hV, U, hU, hsub⟩
    rw [h] at hmem
    exact hmem.1
  · rintro V ⟨hVK, U, hU, hsub⟩
    exact ⟨h U hU V hVK hsub, hVK⟩
  · rintro U ⟨hUH, hUK⟩
    exact ⟨hUK, U, ⟨hUH, hUK⟩, Set.Subset.rfl⟩

/-- Multirelation hit-image `{Z ∈ 𝒵(X) | ∃ y ∈ Y, (y, Z) ∈ M.rel}` of a set `Y : Set X`. -/
def relHitImage {X : Type*} [TopologicalSpace X] (M : MSpace X) (Y : Set X) : Set (Set X) :=
  {Z ∈ subbasicIntersections M.toSSpace.subbase | ∃ y ∈ Y, (y, Z) ∈ M.rel}

/-- Definitional unfolding of `Order.relHitImage`. -/
theorem relHitImage_def {X : Type*} [TopologicalSpace X] (M : MSpace X) (Y : Set X) :
    relHitImage M Y = {Z ∈ subbasicIntersections M.toSSpace.subbase | ∃ y ∈ Y, (y, Z) ∈ M.rel} :=
  by rfl

@[simp] lemma mem_relHitImage_iff {X : Type*} [TopologicalSpace X] {M : MSpace X}
    {Y Z : Set X} :
    Z ∈ relHitImage M Y ↔
      Z ∈ subbasicIntersections M.toSSpace.subbase ∧ ∃ y ∈ Y, (y, Z) ∈ M.rel := by
  rfl

/-- For a subbasic open set `U ∈ M.toSSpace.subbase`, membership `U ∈ relHitImage M Y` holds if
and only if `¬ Y ⊆ modalOp M.toSSpace.subbase M.rel Uᶜ`. -/
theorem subbase_mem_relHitImage_iff {X : Type*} [TopologicalSpace X] {M : MSpace X}
    {Y U : Set X} (hU : U ∈ M.toSSpace.subbase) :
    U ∈ relHitImage M Y ↔ ¬ Y ⊆ modalOp M.toSSpace.subbase M.rel Uᶜ := by
  rw [mem_relHitImage_iff, and_iff_right (subset_subbasicIntersections M.toSSpace.subbase hU),
    Set.not_subset]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦
    M.isMSpace.compl_mem_relImage_iff_not_mem_modalOp hU y

/-- Antitonicity of `vietorisHit K F (SemilatticeSpectrum.beta ·)ᶜ` in the semilattice order. -/
theorem vietorisHit_compl_beta_antitone {A : Type u} [SemilatticeInf A] [OrderTop A]
    {K F : Set (Set (SemilatticeSpectrum A))} {a b : A} (hab : a ≤ b) :
    vietorisHit K F (SemilatticeSpectrum.beta b)ᶜ ⊆
      vietorisHit K F (SemilatticeSpectrum.beta a)ᶜ := fun _ ⟨P, hPY, hPb⟩ ↦
  ⟨P, hPY, fun hPa ↦ hPb (SemilatticeSpectrum.beta_subset_beta_iff.mpr hab hPa)⟩

/-- Characterization of `(⟨relImage T x, hx⟩ : LowerVietoris K F) ∈ vietorisHit K F (beta a)ᶜ`
via non-membership in `SetRel.core T (beta a)`. -/
theorem relImage_mem_vietorisHit_compl_beta_iff {X : Type*} {A : Type u}
    [SemilatticeInf A] [OrderTop A] {K F : Set (Set (SemilatticeSpectrum A))}
    {T : Set (X × SemilatticeSpectrum A)} {x : X} (hx : relImage T x ∈ F) (a : A) :
    (⟨relImage T x, hx⟩ : LowerVietoris K F) ∈
        vietorisHit K F (SemilatticeSpectrum.beta a)ᶜ ↔
      x ∉ SetRel.core T (SemilatticeSpectrum.beta a) := by
  change _ ↔ ¬relImage T x ⊆ SemilatticeSpectrum.beta a
  rw [Set.not_subset]
  exact ⟨fun ⟨y, hy1, hy2⟩ ↦ ⟨y, hy1, hy2⟩, fun ⟨y, hy1, hy2⟩ ↦ ⟨y, hy1, hy2⟩⟩

end HitIncreasingAndRelHitImage

section CanonicalVietorisMultirelation

private lemma core_vietorisCanonRel {X : Type u} (K F : Set (Set X)) (A : Set X) :
    SetRel.core (vietorisCanonRel K F) A = (vietorisHit K F Aᶜ)ᶜ := by
  ext Y
  simp only [SetRel.mem_core, Set.mem_compl_iff, mem_vietorisHit_iff,
    Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
  refine ⟨fun h x ⟨hxY, hxAc⟩ ↦ hxAc (h hxY), fun h x hxY ↦ by_contra fun hxA ↦ h x ⟨hxY, hxA⟩⟩

/-- Canonical Lower-Vietoris multirelation `R_F` on `LowerVietoris M.toSSpace.subbase F`. -/
def vietorisCanonMultirel {X : Type u} [TopologicalSpace X] (M : MSpace X) (F : Set (Set X)) :
    Set (LowerVietoris M.toSSpace.subbase F × Set (LowerVietoris M.toSSpace.subbase F)) :=
  {p | p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
    ∀ U ∈ M.toSSpace.subbase, U ∉ relHitImage M p.1.val →
      (p.2 ∩ (vietorisHit M.toSSpace.subbase F U)ᶜ).Nonempty}

/-- Definitional unfolding of `Order.vietorisCanonMultirel`. -/
theorem vietorisCanonMultirel_def {X : Type u} [TopologicalSpace X] (M : MSpace X)
    (F : Set (Set X)) :
    vietorisCanonMultirel M F =
      {p | p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
        ∀ U ∈ M.toSSpace.subbase, U ∉ relHitImage M p.1.val →
          (p.2 ∩ (vietorisHit M.toSSpace.subbase F U)ᶜ).Nonempty} := by rfl

@[simp] lemma mem_vietorisCanonMultirel_iff {X : Type u} [TopologicalSpace X]
    {M : MSpace X} {F : Set (Set X)}
    {p : LowerVietoris M.toSSpace.subbase F × Set (LowerVietoris M.toSSpace.subbase F)} :
    p ∈ vietorisCanonMultirel M F ↔
      p.2 ∈ subbasicIntersections (vietorisSubbase M.toSSpace.subbase F) ∧
        ∀ U ∈ M.toSSpace.subbase, U ∉ relHitImage M p.1.val →
          (p.2 ∩ (vietorisHit M.toSSpace.subbase F U)ᶜ).Nonempty := by rfl

/-- Modal action of `vietorisCanonMultirel M F` on complements of subbasic hit sets. -/
theorem modalOp_vietorisCanonMultirel {X : Type u} [TopologicalSpace X] {M : MSpace X}
    {F : Set (Set X)}
    (hInc : ∀ Y ∈ F, IsHitIncreasing M.toSSpace.subbase F (relHitImage M Y))
    {U : Set X} (hU : U ∈ M.toSSpace.subbase) :
    modalOp (vietorisSubbase M.toSSpace.subbase F) (vietorisCanonMultirel M F)
        (vietorisHit M.toSSpace.subbase F U)ᶜ =
      {Y : LowerVietoris M.toSSpace.subbase F | Y.val ⊆ modalOp M.toSSpace.subbase M.rel Uᶜ} := by
  ext Y
  rw [mem_modalOp_iff]
  refine ⟨fun hY ↦ by_contra fun hnot ↦ ?_,
    fun hsub Z hZ ↦ mem_hitSubbasicIntersections_iff.mpr ⟨hZ.1, ?_⟩⟩
  · have hUhit : U ∈ relHitImage M Y.val := (subbase_mem_relHitImage_iff hU).mpr hnot
    have hmem : (Y, vietorisHit M.toSSpace.subbase F U) ∈ vietorisCanonMultirel M F := by
      refine ⟨subset_subbasicIntersections _ ⟨U, hU, rfl⟩, fun V hV hVnot ↦ ?_⟩
      by_contra hEmp
      rw [Set.not_nonempty_iff_eq_empty] at hEmp
      have hsubV : vietorisHit M.toSSpace.subbase F U ⊆ vietorisHit M.toSSpace.subbase F V :=
        fun x hx ↦ by_contra fun hxV ↦ Set.eq_empty_iff_forall_notMem.mp hEmp x ⟨hx, hxV⟩
      exact hVnot
        ((isHitIncreasing_iff_forall.mp (hInc Y.val Y.property)) U ⟨hUhit, hU⟩ V hV hsubV)
    obtain ⟨W, hW1, hW2⟩ := (mem_hitSubbasicIntersections_iff.mp (hY _ hmem)).2
    exact hW2 hW1
  · exact hZ.2 U hU ((subbase_mem_relHitImage_iff hU).not.mpr (not_not.mpr hsub))

/-- Specialization of `modalOp_vietorisCanonMultirel` to the dual $mS$-space `M.dualMSpace`. -/
theorem modalOp_vietorisCanonMultirel_dualMSpace {A : Type u} [SemilatticeInf A] [OrderTop A]
    (M : MonotoneSemilattice A) {F : Set (Set (SemilatticeSpectrum A))}
    (hInc : ∀ Y ∈ F, IsHitIncreasing M.dualMSpace.toSSpace.subbase F
      (relHitImage M.dualMSpace Y))
    (a : A) :
    modalOp (vietorisSubbase M.dualMSpace.toSSpace.subbase F)
        (vietorisCanonMultirel M.dualMSpace F)
        (vietorisHit M.dualMSpace.toSSpace.subbase F (SemilatticeSpectrum.beta a)ᶜ)ᶜ =
      (vietorisHit M.dualMSpace.toSSpace.subbase F
        (SemilatticeSpectrum.beta (M.op a))ᶜ)ᶜ := by
  have hU : (SemilatticeSpectrum.beta a)ᶜ ∈ M.dualMSpace.toSSpace.subbase := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
    exact ⟨a, rfl⟩
  rw [modalOp_vietorisCanonMultirel hInc hU]
  ext Y
  simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, mem_vietorisHit_iff,
    Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
  rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    MonotoneSemilattice.dualMSpace_rel, compl_compl, modalOp_dualMultirel_beta M.monotone a]
  exact ⟨fun h P ⟨hPY, hPc⟩ ↦ hPc (h hPY), fun h P hPY ↦ by_contra fun hPc ↦ h P ⟨hPY, hPc⟩⟩

/-- If `F` is a Lower-Vietoris-type family whose `relHitImage M Y` sets are hit-increasing, then
`vietorisCanonMultirel M F` defines an $mS$-space structure on `hF.2.toSSpace`. -/
theorem isMSpace_vietorisCanonMultirel {X : Type u} [TopologicalSpace X] {M : MSpace X}
    {F : Set (Set X)} (hF : IsLowerVietorisFamily M.toSSpace F)
    (hInc : ∀ Y ∈ F, IsHitIncreasing M.toSSpace.subbase F (relHitImage M Y)) :
    IsMSpace hF.2.toSSpace (vietorisCanonMultirel M F) := by
  rw [isMSpace_iff, hF.2.toSSpace_subbase]
  refine ⟨fun _ _ h ↦ h.1, fun W hW ↦ ?_, fun Y Z ↦ ?_⟩
  · rw [mem_subbasicCompls_iff] at hW
    obtain ⟨U, hU, hUW⟩ := hW
    have hWeq : W = (vietorisHit M.toSSpace.subbase F U)ᶜ := by rw [← hUW, compl_compl]
    rw [hWeq, modalOp_vietorisCanonMultirel hInc hU]
    have hmod : (modalOp M.toSSpace.subbase M.rel Uᶜ)ᶜ ∈ M.toSSpace.subbase :=
      mem_subbasicCompls_iff.mp
        ((isMSpace_iff.mp M.isMSpace).2.1 (compl_mem_subbasicCompls_iff.mpr hU))
    rw [mem_subbasicCompls_iff]
    refine ⟨(modalOp M.toSSpace.subbase M.rel Uᶜ)ᶜ, hmod, ?_⟩
    ext Y
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, mem_vietorisHit_iff, Set.not_subset]
    exact ⟨fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hx2⟩, fun ⟨x, hx1, hx2⟩ ↦ ⟨x, hx1, hx2⟩⟩
  · refine ⟨fun hYZ ↦ ⟨hYZ.1, fun W _ hY ↦
        mem_hitSubbasicIntersections_iff.mpr ⟨hYZ.1, (mem_hitSubbasicIntersections_iff.mp
          ((mem_modalOp_iff.mp hY) Z hYZ)).2⟩⟩,
      fun ⟨hZ, hall⟩ ↦ ⟨hZ, fun U hU hUnot ↦ ?_⟩⟩
    have hW : (vietorisHit M.toSSpace.subbase F U)ᶜ ∈
        subbasicCompls (vietorisSubbase M.toSSpace.subbase F) :=
      compl_mem_subbasicCompls_iff.mpr ⟨U, hU, rfl⟩
    have hY : Y ∈ modalOp (vietorisSubbase M.toSSpace.subbase F) (vietorisCanonMultirel M F)
        (vietorisHit M.toSSpace.subbase F U)ᶜ := by
      rw [modalOp_vietorisCanonMultirel hInc hU]
      exact by_contra fun hnot ↦ hUnot ((subbase_mem_relHitImage_iff hU).mpr hnot)
    exact (mem_hitSubbasicIntersections_iff.mp (hall _ hW hY)).2

/-- A family `F` is a monotone Lower-Vietoris-type family for `M` if it is a Lower-Vietoris-type
family for `M.toSSpace` and `relHitImage M Y` is hit-increasing for every `Y ∈ F`. -/
def IsMonotoneLowerVietorisFamily {X : Type u} [TopologicalSpace X] (M : MSpace X)
    (F : Set (Set X)) : Prop :=
  IsLowerVietorisFamily M.toSSpace F ∧
    ∀ Y ∈ F, IsHitIncreasing M.toSSpace.subbase F (relHitImage M Y)

/-- Definitional unfolding of `Order.IsMonotoneLowerVietorisFamily`. -/
theorem isMonotoneLowerVietorisFamily_def {X : Type u} [TopologicalSpace X] (M : MSpace X)
    (F : Set (Set X)) :
    IsMonotoneLowerVietorisFamily M F =
      (IsLowerVietorisFamily M.toSSpace F ∧
        ∀ Y ∈ F, IsHitIncreasing M.toSSpace.subbase F (relHitImage M Y)) := by rfl

@[simp] lemma isMonotoneLowerVietorisFamily_iff {X : Type u} [TopologicalSpace X]
    {M : MSpace X} {F : Set (Set X)} :
    IsMonotoneLowerVietorisFamily M F ↔
      IsLowerVietorisFamily M.toSSpace F ∧
        ∀ Y ∈ F, IsHitIncreasing M.toSSpace.subbase F (relHitImage M Y) := by rfl

namespace IsMonotoneLowerVietorisFamily

/-- Underlying `Order.IsLowerVietorisFamily` witness of a monotone Lower-Vietoris-type family. -/
theorem isLowerVietorisFamily {X : Type u} [TopologicalSpace X] {M : MSpace X} {F : Set (Set X)}
    (hF : IsMonotoneLowerVietorisFamily M F) : IsLowerVietorisFamily M.toSSpace F := hF.1

/-- Construct the canonical `MSpace` on `LowerVietoris M.toSSpace.subbase F` from a monotone
Lower-Vietoris-type family. -/
noncomputable def toMSpace {X : Type u} [TopologicalSpace X] {M : MSpace X} {F : Set (Set X)}
    (hF : IsMonotoneLowerVietorisFamily M F) :
    MSpace (LowerVietoris M.toSSpace.subbase F) where
  toSSpace := hF.1.2.toSSpace
  rel := vietorisCanonMultirel M F
  isMSpace := isMSpace_vietorisCanonMultirel hF.1 hF.2

/-- Underlying $S$-space equality for `IsMonotoneLowerVietorisFamily.toMSpace`. -/
theorem toSSpace_eq {X : Type u} [TopologicalSpace X] {M : MSpace X} {F : Set (Set X)}
    (hF : IsMonotoneLowerVietorisFamily M F) :
    hF.toMSpace.toSSpace = hF.isLowerVietorisFamily.2.toSSpace := by rfl

@[simp] lemma subbase_eq {X : Type u} [TopologicalSpace X] {M : MSpace X} {F : Set (Set X)}
    (hF : IsMonotoneLowerVietorisFamily M F) :
    hF.toMSpace.toSSpace.subbase = vietorisSubbase M.toSSpace.subbase F :=
  hF.1.2.toSSpace_subbase

@[simp] lemma rel_eq {X : Type u} [TopologicalSpace X] {M : MSpace X} {F : Set (Set X)}
    (hF : IsMonotoneLowerVietorisFamily M F) :
    hF.toMSpace.rel = vietorisCanonMultirel M F := by rfl

/-- The canonical evaluation relation `vietorisCanonRel M.toSSpace.subbase F` is a one-to-one
meet-relation. -/
theorem isOneToOneMeetRelation {X : Type u} [TopologicalSpace X] {M : MSpace X}
    {F : Set (Set X)} (hF : IsMonotoneLowerVietorisFamily M F) :
    IsOneToOneMeetRelation hF.toMSpace.toSSpace M.toSSpace
      (vietorisCanonRel M.toSSpace.subbase F) :=
  isOneToOneMeetRelation_vietorisCanonRel hF.1

end IsMonotoneLowerVietorisFamily

/-- For every monotone Lower-Vietoris-type family `F`, `vietorisCanonRel M.toSSpace.subbase F`
is a monotone meet-relation from `hF.toMSpace` to `M`. -/
theorem isMonotoneMeetRelation_vietorisCanonRel {X : Type u} [TopologicalSpace X]
    {M : MSpace X} {F : Set (Set X)} (hF : IsMonotoneLowerVietorisFamily M F) :
    IsMonotoneMeetRelation hF.toMSpace M (vietorisCanonRel M.toSSpace.subbase F) := by
  refine isMonotoneMeetRelation_iff.mpr ⟨hF.isOneToOneMeetRelation.1, fun A hA ↦ ?_⟩
  rw [hF.subbase_eq, hF.rel_eq]
  have hAc : Aᶜ ∈ M.toSSpace.subbase := mem_subbasicCompls_iff.mp hA
  conv_rhs => rw [core_vietorisCanonRel, modalOp_vietorisCanonMultirel hF.2 hAc, compl_compl]
  ext Y
  simp only [SetRel.mem_core, Set.mem_ofPred_eq]
  rfl

end CanonicalVietorisMultirelation

section SurjectiveHomomorphisms

/-- Map `Q ↦ ⟨relImage (dualHomRel h) Q, Q, rfl⟩` onto the range of `relImage (dualHomRel h)`. -/
def vietorisRangeMap {A : Type u} {B : Type v} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (h : InfTopHom A B) :
    SemilatticeSpectrum B →
      LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) :=
  fun Q ↦ ⟨relImage (dualHomRel h) Q, Q, rfl⟩

@[simp] lemma vietorisRangeMap_apply {A : Type u} {B : Type v} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (h : InfTopHom A B) (Q : SemilatticeSpectrum B) :
    vietorisRangeMap h Q = ⟨relImage (dualHomRel h) Q, Q, rfl⟩ := by rfl

/-- When `h : InfTopHom A B` is surjective, `vietorisRangeMap h` is bijective. -/
theorem vietorisRangeMap_bijective {A : Type u} {B : Type v} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] {h : InfTopHom A B} (hh : Function.Surjective h) :
    Function.Bijective (vietorisRangeMap h) := by
  refine ⟨fun Q₁ Q₂ hQ ↦ SemilatticeSpectrum.ext fun b ↦ ?_, fun ⟨_, Q, rfl⟩ ↦ ⟨Q, rfl⟩⟩
  obtain ⟨a, rfl⟩ := hh b
  have hfib : relImage (dualHomRel h) Q₁ = relImage (dualHomRel h) Q₂ := congrArg Subtype.val hQ
  change Q₁ ∈ SemilatticeSpectrum.beta (h a) ↔ Q₂ ∈ SemilatticeSpectrum.beta (h a)
  rw [← core_dualHomRel_beta h a]
  change relImage (dualHomRel h) Q₁ ⊆ _ ↔ relImage (dualHomRel h) Q₂ ⊆ _
  rw [hfib]

/-- Preimage of a subbasic hit set under `vietorisRangeMap h`. -/
theorem vietorisRangeMap_preimage_hit_compl_beta {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (a : A) :
    vietorisRangeMap h ⁻¹'
        vietorisHit (SemilatticeSpectrum.subbasicOpens A)
          (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta a)ᶜ =
      (SemilatticeSpectrum.beta (h a))ᶜ := by
  ext Q
  have hx : relImage (dualHomRel h) Q ∈ Set.range (relImage (dualHomRel h)) := ⟨Q, rfl⟩
  exact (relImage_mem_vietorisHit_compl_beta_iff (K := SemilatticeSpectrum.subbasicOpens A)
    hx a).trans (by rw [core_dualHomRel_beta]; rfl)

/-- Direct image of `(beta (h a))ᶜ` under `vietorisRangeMap h` for surjective `h`. -/
theorem vietorisRangeMap_image_compl_beta {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {h : InfTopHom A B} (hh : Function.Surjective h) (a : A) :
    vietorisRangeMap h '' (SemilatticeSpectrum.beta (h a))ᶜ =
      vietorisHit (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta a)ᶜ := by
  rw [← vietorisRangeMap_preimage_hit_compl_beta h a,
    Set.image_preimage_eq _ (vietorisRangeMap_bijective hh).2]

private lemma vietorisSubbase_range_dualHomRel_eq {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (hh : Function.Surjective h) :
    vietorisSubbase (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) =
      (fun V ↦ vietorisRangeMap h '' V) '' SemilatticeSpectrum.subbasicOpens B := by
  ext W
  refine ⟨fun ⟨U, hU, hUW⟩ ↦ ?_, fun ⟨V, hV, hVW⟩ ↦ ?_⟩
  · rw [SemilatticeSpectrum.mem_subbasicOpens_iff] at hU
    obtain ⟨a, rfl⟩ := hU
    exact ⟨(SemilatticeSpectrum.beta (h a))ᶜ, ⟨h a, rfl⟩,
      hUW ▸ vietorisRangeMap_image_compl_beta hh a⟩
  · rw [SemilatticeSpectrum.mem_subbasicOpens_iff] at hV
    obtain ⟨b, rfl⟩ := hV
    obtain ⟨a, rfl⟩ := hh b
    refine ⟨(SemilatticeSpectrum.beta a)ᶜ, ⟨a, rfl⟩, ?_⟩
    rw [← hVW]
    dsimp only
    exact vietorisRangeMap_image_compl_beta hh a

private lemma isSSpaceSubbase_lowerVietoris_congr {X : Type u} {K₁ K₂ F : Set (Set X)}
    (hK : K₁ = K₂) (h : IsSSpaceSubbase (vietorisSubbase K₁ F)) :
    IsSSpaceSubbase (vietorisSubbase K₂ F) := by
  subst hK
  exact h

/-- For a surjective `InfTopHom A B`, the range of `relImage (dualHomRel h)` is a
Lower-Vietoris-type family in `SemilatticeSpectrum A`. -/
theorem isLowerVietorisFamily_range_dualHomRel {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {h : InfTopHom A B} (hh : Function.Surjective h) :
    IsLowerVietorisFamily (SemilatticeSpectrum.dualSSpace A)
      (Set.range (relImage (dualHomRel h))) := by
  have h11 : IsOneToOneMeetRelation (SemilatticeSpectrum.dualSSpace B)
      (SemilatticeSpectrum.dualSSpace A) (dualHomRel h) :=
    (surjective_iff_isOneToOneMeetRelation_dualHomRel h).mp hh
  refine ⟨?_, ?_⟩
  · rintro _ ⟨Q, rfl⟩
    exact ⟨(isMeetRelation_dualHomRel h).relImage_mem_subbasicCloseds Q,
      relImage_nonempty_of_isOneToOneMeetRelation h11 Q⟩
  · have hK : vietorisSubbase (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) =
        (fun V ↦ vietorisRangeMap h '' V) '' (SemilatticeSpectrum.dualSSpace B).subbase := by
      rw [SemilatticeSpectrum.dualSSpace_subbase]
      exact vietorisSubbase_range_dualHomRel_eq h hh
    refine isSSpaceSubbase_lowerVietoris_congr (SemilatticeSpectrum.dualSSpace_subbase A).symm
      ⟨⟨SSpace.ofBijective (SemilatticeSpectrum.dualSSpace B) (vietorisRangeMap h)
        (vietorisRangeMap_bijective hh) _ rfl hK,
        SSpace.ofBijective_subbase (SemilatticeSpectrum.dualSSpace B) (vietorisRangeMap h)
          (vietorisRangeMap_bijective hh) _ rfl hK⟩⟩

/-- Multirelation on `LowerVietoris (subbasicOpens A) (Set.range (relImage (dualHomRel h)))`
induced by transporting `R₂` along `vietorisRangeMap h`. -/
noncomputable def vietorisInducedMultirel {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (R₂ : Set (SemilatticeSpectrum B × Set (SemilatticeSpectrum B))) :
    Set (LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
          (Set.range (relImage (dualHomRel h))) ×
         Set (LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
          (Set.range (relImage (dualHomRel h))))) :=
  {p | (Classical.choose p.1.property, vietorisRangeMap h ⁻¹' p.2) ∈ R₂}

/-- Definitional unfolding of `Order.vietorisInducedMultirel`. -/
theorem vietorisInducedMultirel_def {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (R₂ : Set (SemilatticeSpectrum B × Set (SemilatticeSpectrum B))) :
    vietorisInducedMultirel h R₂ =
      {p | (Classical.choose p.1.property, vietorisRangeMap h ⁻¹' p.2) ∈ R₂} := by rfl

@[simp] lemma mem_vietorisInducedMultirel_iff {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {h : InfTopHom A B} {R₂ : Set (SemilatticeSpectrum B × Set (SemilatticeSpectrum B))}
    {p : LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
          (Set.range (relImage (dualHomRel h))) ×
         Set (LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
          (Set.range (relImage (dualHomRel h))))} :
    p ∈ vietorisInducedMultirel h R₂ ↔
      (Classical.choose p.1.property, vietorisRangeMap h ⁻¹' p.2) ∈ R₂ := by rfl

/-- Membership characterization of `vietorisInducedMultirel` at `vietorisRangeMap h Q` when `h`
is surjective. -/
theorem vietorisRangeMap_mem_vietorisInducedMultirel_iff {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {h : InfTopHom A B} (hh : Function.Surjective h)
    {R₂ : Set (SemilatticeSpectrum B × Set (SemilatticeSpectrum B))}
    (Q : SemilatticeSpectrum B)
    (Z : Set (LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
      (Set.range (relImage (dualHomRel h))))) :
    (vietorisRangeMap h Q, Z) ∈ vietorisInducedMultirel h R₂ ↔
      (Q, vietorisRangeMap h ⁻¹' Z) ∈ R₂ := by
  rw [mem_vietorisInducedMultirel_iff]
  have hch : Classical.choose (vietorisRangeMap h Q).property = Q :=
    (vietorisRangeMap_bijective hh).1
      (LowerVietoris.ext (Classical.choose_spec (vietorisRangeMap h Q).property))
  rw [hch]

/-- Transported $mS$-space on `LowerVietoris (subbasicOpens A)
(Set.range (relImage (dualHomRel h)))` induced by `M₂` along `vietorisRangeMap h`
(`h` surjective). -/
noncomputable def vietorisInducedMSpace {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (hh : Function.Surjective h)
    (M₂ : MSpace (SemilatticeSpectrum B))
    (hsub : M₂.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens B) :
    MSpace (LowerVietoris (SemilatticeSpectrum.subbasicOpens A)
      (Set.range (relImage (dualHomRel h)))) :=
  M₂.ofBijective (Equiv.ofBijective (vietorisRangeMap h) (vietorisRangeMap_bijective hh))
    (vietorisSubbase (SemilatticeSpectrum.subbasicOpens A)
      (Set.range (relImage (dualHomRel h))))
    rfl
    (by rw [hsub]; exact vietorisSubbase_range_dualHomRel_eq h hh)

@[simp] lemma vietorisInducedMSpace_subbase {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (hh : Function.Surjective h)
    (M₂ : MSpace (SemilatticeSpectrum B))
    (hsub : M₂.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens B) :
    (vietorisInducedMSpace h hh M₂ hsub).toSSpace.subbase =
      vietorisSubbase (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) :=
  M₂.ofBijective_subbase _ _ rfl _

@[simp] lemma vietorisInducedMSpace_rel {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (hh : Function.Surjective h)
    (M₂ : MSpace (SemilatticeSpectrum B))
    (hsub : M₂.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens B) :
    (vietorisInducedMSpace h hh M₂ hsub).rel = vietorisInducedMultirel h M₂.rel := by
  ext ⟨Y, Z⟩
  dsimp only [vietorisInducedMSpace]
  rw [MSpace.mem_ofBijective_rel_iff, mem_vietorisInducedMultirel_iff]
  have heq : Equiv.ofBijective (vietorisRangeMap h) (vietorisRangeMap_bijective hh)
      (Classical.choose Y.property) = Y :=
    LowerVietoris.ext (Classical.choose_spec Y.property)
  have hsymm : (Equiv.ofBijective (vietorisRangeMap h)
      (vietorisRangeMap_bijective hh)).symm Y = Classical.choose Y.property :=
    (Equiv.ofBijective (vietorisRangeMap h) (vietorisRangeMap_bijective hh)).symm_apply_eq.mpr
      heq.symm
  rw [hsymm]
  rfl

/-- `bijectiveMeetRel (vietorisRangeMap h)` is a monotone meet-relation from `M₂` to
`vietorisInducedMSpace h hh M₂ hsub`. -/
theorem isMonotoneMeetRelation_vietorisInducedMSpace {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    (h : InfTopHom A B) (hh : Function.Surjective h)
    (M₂ : MSpace (SemilatticeSpectrum B))
    (hsub : M₂.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens B) :
    IsMonotoneMeetRelation M₂ (vietorisInducedMSpace h hh M₂ hsub)
      (bijectiveMeetRel (vietorisRangeMap h)) :=
  M₂.isMonotoneMeetRelation_ofBijective
    (Equiv.ofBijective (vietorisRangeMap h) (vietorisRangeMap_bijective hh))
    (vietorisSubbase (SemilatticeSpectrum.subbasicOpens A)
      (Set.range (relImage (dualHomRel h))))
    rfl
    (by rw [hsub]; exact vietorisSubbase_range_dualHomRel_eq h hh)

/-- Characterization of `(beta a)ᶜ ∈ relHitImage M₁.dualMSpace (relImage (dualHomRel h) P)`
via membership in `vietorisInducedMultirel`. -/
theorem subbasicOpen_mem_relHitImage_iff_compl_mem_vietorisInducedMultirel
    {A₁ : Type u} {A₂ : Type v} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂]
    {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂}
    (h : MonotoneSemilatticeHom M₁ M₂) (hh : Function.Surjective h)
    (a : A₁) (P : SemilatticeSpectrum A₂) :
    (SemilatticeSpectrum.beta a)ᶜ ∈
        relHitImage M₁.dualMSpace (relImage (dualHomRel h.toInfTopHom) P) ↔
      (vietorisRangeMap h.toInfTopHom P,
        vietorisHit (SemilatticeSpectrum.subbasicOpens A₁)
          (Set.range (relImage (dualHomRel h.toInfTopHom)))
          (SemilatticeSpectrum.beta a)ᶜ) ∈
        vietorisInducedMultirel h.toInfTopHom (dualMultirel M₂.op) := by
  have hU₁ : (SemilatticeSpectrum.beta a)ᶜ ∈ M₁.dualMSpace.toSSpace.subbase := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
    exact ⟨a, rfl⟩
  have hU₂ : (SemilatticeSpectrum.beta (h a))ᶜ ∈ M₂.dualMSpace.toSSpace.subbase := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
    exact ⟨h a, rfl⟩
  rw [subbase_mem_relHitImage_iff hU₁,
    vietorisRangeMap_mem_vietorisInducedMultirel_iff (by simpa using hh),
    vietorisRangeMap_preimage_hit_compl_beta]
  rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    MonotoneSemilattice.dualMSpace_rel, compl_compl, modalOp_dualMultirel_beta M₁.monotone a]
  change ¬ relImage (dualHomRel h.toInfTopHom) P ⊆ SemilatticeSpectrum.beta (M₁.op a) ↔
    (P, (SemilatticeSpectrum.beta (h a))ᶜ) ∈ M₂.dualMSpace.rel
  rw [M₂.dualMSpace.isMSpace.compl_mem_relImage_iff_not_mem_modalOp hU₂ P,
    MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    MonotoneSemilattice.dualMSpace_rel, compl_compl,
    modalOp_dualMultirel_beta M₂.monotone (h a), ← h.map_op a,
    ← MonotoneSemilatticeHom.coe_toInfTopHom h,
    ← core_dualHomRel_beta h.toInfTopHom (M₁.op a)]
  rfl

/-- For a `MonotoneSemilatticeHom`, `relHitImage M₁.dualMSpace Y` is hit-increasing for every
`Y ∈ Set.range (relImage (dualHomRel h.toInfTopHom))`. -/
theorem isHitIncreasing_relHitImage_range_dualHomRel {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂}
    (h : MonotoneSemilatticeHom M₁ M₂)
    {Y : Set (SemilatticeSpectrum A₁)}
    (hY : Y ∈ Set.range (relImage (dualHomRel h.toInfTopHom))) :
    IsHitIncreasing M₁.dualMSpace.toSSpace.subbase
      (Set.range (relImage (dualHomRel h.toInfTopHom)))
      (relHitImage M₁.dualMSpace Y) := by
  obtain ⟨P, rfl⟩ := hY
  rw [isHitIncreasing_iff_forall]
  rintro U ⟨hUhit, hU⟩ V hV hUV
  rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase,
    SemilatticeSpectrum.mem_subbasicOpens_iff] at hU hV
  obtain ⟨a, rfl⟩ := hU
  obtain ⟨b, rfl⟩ := hV
  have hUa : (SemilatticeSpectrum.beta a)ᶜ ∈ M₁.dualMSpace.toSSpace.subbase := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
    exact ⟨a, rfl⟩
  have hUb : (SemilatticeSpectrum.beta b)ᶜ ∈ M₁.dualMSpace.toSSpace.subbase := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
    exact ⟨b, rfl⟩
  have hpre : vietorisRangeMap h.toInfTopHom ⁻¹'
      vietorisHit (SemilatticeSpectrum.subbasicOpens A₁)
        (Set.range (relImage (dualHomRel h.toInfTopHom))) (SemilatticeSpectrum.beta a)ᶜ ⊆
      vietorisRangeMap h.toInfTopHom ⁻¹'
        vietorisHit (SemilatticeSpectrum.subbasicOpens A₁)
          (Set.range (relImage (dualHomRel h.toInfTopHom))) (SemilatticeSpectrum.beta b)ᶜ :=
    Set.preimage_mono hUV
  rw [vietorisRangeMap_preimage_hit_compl_beta, vietorisRangeMap_preimage_hit_compl_beta] at hpre
  have hle : h.toInfTopHom b ≤ h.toInfTopHom a := SemilatticeSpectrum.beta_subset_beta_iff.mp
    fun Q hQb ↦ by_contra fun hQa ↦ hpre hQa hQb
  have hma : M₂.op (h a) ∉ P := by
    rw [subbase_mem_relHitImage_iff hUa, MonotoneSemilattice.dualMSpace_toSSpace,
      SemilatticeSpectrum.dualSSpace_subbase, MonotoneSemilattice.dualMSpace_rel, compl_compl,
      modalOp_dualMultirel_beta M₁.monotone a] at hUhit
    change P ∉ SetRel.core (dualHomRel h.toInfTopHom)
      (SemilatticeSpectrum.beta (M₁.op a)) at hUhit
    rw [core_dualHomRel_beta, SemilatticeSpectrum.mem_beta,
      MonotoneSemilatticeHom.coe_toInfTopHom, h.map_op a] at hUhit
    exact hUhit
  have hmb : M₂.op (h b) ∉ P := fun hmem ↦ hma (P.mem_of_le (M₂.monotone hle) hmem)
  rw [subbase_mem_relHitImage_iff hUb, MonotoneSemilattice.dualMSpace_toSSpace,
    SemilatticeSpectrum.dualSSpace_subbase, MonotoneSemilattice.dualMSpace_rel, compl_compl,
    modalOp_dualMultirel_beta M₁.monotone b]
  change P ∉ SetRel.core (dualHomRel h.toInfTopHom) (SemilatticeSpectrum.beta (M₁.op b))
  rw [core_dualHomRel_beta, SemilatticeSpectrum.mem_beta,
    MonotoneSemilatticeHom.coe_toInfTopHom, h.map_op b]
  exact hmb

/-- For a surjective `MonotoneSemilatticeHom`, `Set.range (relImage (dualHomRel h.toInfTopHom))`
is a monotone Lower-Vietoris-type family for `M₁.dualMSpace`. -/
theorem isMonotoneLowerVietorisFamily_range_dualHomRel {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂}
    (h : MonotoneSemilatticeHom M₁ M₂) (hh : Function.Surjective h) :
    IsMonotoneLowerVietorisFamily M₁.dualMSpace
      (Set.range (relImage (dualHomRel h.toInfTopHom))) :=
  ⟨by rw [MonotoneSemilattice.dualMSpace_toSSpace]
      exact isLowerVietorisFamily_range_dualHomRel (by simpa using hh),
    fun _ hY ↦ isHitIncreasing_relHitImage_range_dualHomRel h hY⟩

private lemma isMSpace_lowerVietoris_congr {X : Type u} {K₁ K₂ F : Set (Set X)} (hK : K₁ = K₂)
    {S₁ : SSpace (LowerVietoris K₁ F)} {S₂ : SSpace (LowerVietoris K₂ F)}
    (hsub : S₁.subbase = S₂.subbase) {R : Set (LowerVietoris K₁ F × Set (LowerVietoris K₁ F))}
    (hR : IsMSpace S₁ R) :
    IsMSpace S₂ R := by
  subst hK
  rw [isMSpace_iff, ← hsub, ← isMSpace_iff]
  exact hR

private lemma modalOp_vietorisCanonMultirel_dualMSpace_of_eq {A : Type u} [SemilatticeInf A]
    [OrderTop A] (M : MonotoneSemilattice A) {F : Set (Set (SemilatticeSpectrum A))}
    (hInc : ∀ Y ∈ F, IsHitIncreasing M.dualMSpace.toSSpace.subbase F
      (relHitImage M.dualMSpace Y))
    {K : Set (Set (SemilatticeSpectrum A))} (hK : M.dualMSpace.toSSpace.subbase = K) (a : A) :
    modalOp (vietorisSubbase K F) (vietorisCanonMultirel M.dualMSpace F)
        (vietorisHit K F (SemilatticeSpectrum.beta a)ᶜ)ᶜ =
      (vietorisHit K F (SemilatticeSpectrum.beta (M.op a))ᶜ)ᶜ := by
  subst hK
  exact modalOp_vietorisCanonMultirel_dualMSpace M hInc a

/-- For a surjective `MonotoneSemilatticeHom`, the canonical Vietoris multirelation coincides
with the multirelation induced from `M₂.dualMSpace`. -/
theorem vietorisCanonMultirel_eq_vietorisInducedMultirel {A₁ : Type u} {A₂ : Type v}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    {M₁ : MonotoneSemilattice A₁} {M₂ : MonotoneSemilattice A₂}
    (h : MonotoneSemilatticeHom M₁ M₂) (hh : Function.Surjective h) :
    vietorisCanonMultirel M₁.dualMSpace (Set.range (relImage (dualHomRel h.toInfTopHom))) =
      vietorisInducedMultirel h.toInfTopHom (dualMultirel M₂.op) := by
  have hh' : Function.Surjective h.toInfTopHom := by simpa using hh
  let F := Set.range (relImage (dualHomRel h.toInfTopHom))
  have hsub2 : M₂.dualMSpace.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens A₂ := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
  let M_ind := vietorisInducedMSpace h.toInfTopHom hh' M₂.dualMSpace hsub2
  have hsub1 : M₁.dualMSpace.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens A₁ := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
  have hMon := isMonotoneLowerVietorisFamily_range_dualHomRel h hh
  have hCanon : IsMSpace M_ind.toSSpace (vietorisCanonMultirel M₁.dualMSpace F) :=
    isMSpace_lowerVietoris_congr hsub1
      (by rw [hMon.1.2.toSSpace_subbase, vietorisInducedMSpace_subbase, hsub1])
      (isMSpace_vietorisCanonMultirel hMon.1 hMon.2)
  have hInd : IsMSpace M_ind.toSSpace
      (vietorisInducedMultirel h.toInfTopHom (dualMultirel M₂.op)) := by
    have hrel : M_ind.rel = vietorisInducedMultirel h.toInfTopHom (dualMultirel M₂.op) :=
      vietorisInducedMSpace_rel h.toInfTopHom hh' M₂.dualMSpace hsub2
    exact hrel ▸ M_ind.isMSpace
  refine hCanon.ext hInd fun W hW ↦ ?_
  rw [vietorisInducedMSpace_subbase, mem_subbasicCompls_iff] at hW
  obtain ⟨U, hU, hUW⟩ := hW
  rw [SemilatticeSpectrum.mem_subbasicOpens_iff] at hU
  obtain ⟨a, rfl⟩ := hU
  have hWeq : W = (vietorisHit (SemilatticeSpectrum.subbasicOpens A₁) F
      (SemilatticeSpectrum.beta a)ᶜ)ᶜ := by rw [← hUW, compl_compl]
  rw [hWeq, vietorisInducedMSpace_subbase]
  refine (modalOp_vietorisCanonMultirel_dualMSpace_of_eq M₁ hMon.2 hsub1 a).trans ?_
  ext Y
  obtain ⟨P, rfl⟩ := (vietorisRangeMap_bijective hh').2 Y
  have hmemSub : vietorisHit (SemilatticeSpectrum.subbasicOpens A₁) F
      (SemilatticeSpectrum.beta a)ᶜ ∈ M_ind.toSSpace.subbase := by
    rw [vietorisInducedMSpace_subbase]
    exact ⟨(SemilatticeSpectrum.beta a)ᶜ, ⟨a, rfl⟩, rfl⟩
  have hiff := hInd.compl_mem_relImage_iff_not_mem_modalOp hmemSub
    (vietorisRangeMap h.toInfTopHom P)
  rw [vietorisInducedMSpace_subbase] at hiff
  rw [Set.mem_compl_iff]
  have hnot := (not_congr hiff).symm
  rw [not_not] at hnot
  rw [hnot, ← subbasicOpen_mem_relHitImage_iff_compl_mem_vietorisInducedMultirel h hh a P]
  have hUa : (SemilatticeSpectrum.beta a)ᶜ ∈ M₁.dualMSpace.toSSpace.subbase := by
    rw [hsub1]; exact ⟨a, rfl⟩
  rw [subbase_mem_relHitImage_iff hUa, hsub1, MonotoneSemilattice.dualMSpace_rel, compl_compl,
    modalOp_dualMultirel_beta M₁.monotone a, not_not, mem_vietorisHit_iff,
    Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem]
  simp [Set.mem_inter_iff, vietorisRangeMap_apply, Set.subset_def]

end SurjectiveHomomorphisms

section OneToOneMonotoneMeetRelations

/-- Map `x ↦ ⟨relImage T x, x, rfl⟩` onto `Set.range (relImage T)` in `LowerVietoris S₂.subbase`.
-/
def vietorisOneToOneMap {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₂] (S₂ : SSpace X₂)
    (T : Set (X₁ × X₂)) : X₁ → LowerVietoris S₂.subbase (Set.range (relImage T)) :=
  fun x ↦ ⟨relImage T x, x, rfl⟩

@[simp] lemma vietorisOneToOneMap_apply {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₂]
    (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) (x : X₁) :
    vietorisOneToOneMap S₂ T x = ⟨relImage T x, x, rfl⟩ := by rfl

/-- When `T` is a one-to-one meet-relation, `vietorisOneToOneMap S₂ T` is bijective. -/
theorem vietorisOneToOneMap_bijective {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {S₁ : SSpace X₁} {S₂ : SSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneMeetRelation S₁ S₂ T) :
    Function.Bijective (vietorisOneToOneMap S₂ T) := by
  refine ⟨fun x y hxy ↦ S₁.evalPoint_injective (SemilatticeSpectrum.ext fun A ↦ ?_),
    fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩
  have hfib : relImage T x = relImage T y := congrArg Subtype.val hxy
  simp only [S₁.mem_evalPoint_iff]
  refine ⟨fun hxA ↦ by_contra fun hyA ↦ ?_, fun hyA ↦ by_contra fun hxA ↦ ?_⟩
  · obtain ⟨V, _, hAV, hyV⟩ := hT.2 y A.val A.property hyA
    exact hyV (fun z hz ↦ hAV hxA ((Set.ext_iff.mp hfib z).mpr hz))
  · obtain ⟨V, _, hAV, hxV⟩ := hT.2 x A.val A.property hxA
    exact hxV (fun z hz ↦ hAV hyA ((Set.ext_iff.mp hfib z).mp hz))

private lemma vietorisOneToOneMap_preimage_hit {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₂]
    (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) (V : Set X₂) :
    vietorisOneToOneMap S₂ T ⁻¹'
        vietorisHit S₂.subbase (Set.range (relImage T)) V =
      (SetRel.core T Vᶜ)ᶜ := by
  ext x
  change (relImage T x ∩ V).Nonempty ↔ ¬relImage T x ⊆ Vᶜ
  rw [Set.not_subset]
  exact ⟨fun ⟨y, hyT, hyV⟩ ↦ ⟨y, hyT, fun hVc ↦ hVc hyV⟩,
    fun ⟨y, hyT, hyVc⟩ ↦ ⟨y, hyT, not_not.mp hyVc⟩⟩

private lemma vietorisSubbase_range_relImage_eq {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {S₁ : SSpace X₁} {S₂ : SSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneMeetRelation S₁ S₂ T) :
    vietorisSubbase S₂.subbase (Set.range (relImage T)) =
      (fun W ↦ vietorisOneToOneMap S₂ T '' W) '' S₁.subbase := by
  have hbij := vietorisOneToOneMap_bijective hT
  ext Z
  refine ⟨fun ⟨V, hV, hVZ⟩ ↦ ?_, fun ⟨W, hW, hWZ⟩ ↦ ?_⟩
  · refine ⟨(SetRel.core T Vᶜ)ᶜ,
      mem_subbasicCompls_iff.mp (hT.1.1 (compl_mem_subbasicCompls_iff.mpr hV)), ?_⟩
    rw [hVZ]
    dsimp only
    rw [← vietorisOneToOneMap_preimage_hit S₂ T V, Set.image_preimage_eq _ hbij.2]
  · obtain ⟨A, hA⟩ := (boxHom_surjective_iff_isOneToOneMeetRelation hT.1).mpr hT
      ⟨Wᶜ, compl_mem_subbasicCompls_iff.mpr hW⟩
    have hboxA : SetRel.core T A.val = Wᶜ :=
      (hT.1.coe_boxHom_apply A).symm.trans (congrArg Subtype.val hA)
    refine ⟨A.valᶜ, mem_subbasicCompls_iff.mp A.property, ?_⟩
    rw [← hWZ]
    dsimp only
    rw [← Set.image_preimage_eq (vietorisHit S₂.subbase (Set.range (relImage T)) A.valᶜ) hbij.2,
      vietorisOneToOneMap_preimage_hit, compl_compl, hboxA, compl_compl]

/-- For every one-to-one meet-relation `T` from `S₁` to `S₂`, `Set.range (relImage T)` is a
Lower-Vietoris-type family in `S₂`. -/
theorem isLowerVietorisFamily_range_relImage {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {S₁ : SSpace X₁} {S₂ : SSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneMeetRelation S₁ S₂ T) :
    IsLowerVietorisFamily S₂ (Set.range (relImage T)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨hT.1.relImage_mem_subbasicCloseds x,
      relImage_nonempty_of_isOneToOneMeetRelation hT x⟩
  · have hK := vietorisSubbase_range_relImage_eq hT
    exact ⟨⟨SSpace.ofBijective S₁ (vietorisOneToOneMap S₂ T)
      (vietorisOneToOneMap_bijective hT) _ rfl hK,
      SSpace.ofBijective_subbase S₁ (vietorisOneToOneMap S₂ T)
        (vietorisOneToOneMap_bijective hT) _ rfl hK⟩⟩

/-- If `T` is a one-to-one monotone meet-relation from `M₁` to `M₂`, then `Set.range (relImage T)`
is a monotone Lower-Vietoris-type family in `M₂`. -/
theorem isMonotoneLowerVietorisFamily_range_relImage {X₁ : Type u} {X₂ : Type v}
    [TopologicalSpace X₁] [TopologicalSpace X₂] {M₁ : MSpace X₁} {M₂ : MSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsMonotoneMeetRelation M₁ M₂ T)
    (h11 : IsOneToOneMeetRelation M₁.toSSpace M₂.toSSpace T) :
    IsMonotoneLowerVietorisFamily M₂ (Set.range (relImage T)) := by
  refine isMonotoneLowerVietorisFamily_iff.mpr ⟨isLowerVietorisFamily_range_relImage h11, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [isHitIncreasing_iff_forall]
  rintro U ⟨hUhit, hU⟩ V hV hUV
  rw [subbase_mem_relHitImage_iff hU] at hUhit
  change x ∉ SetRel.core T (modalOp M₂.toSSpace.subbase M₂.rel Uᶜ) at hUhit
  rw [(isMonotoneMeetRelation_iff.mp hT).2 Uᶜ (compl_mem_subbasicCompls_iff.mpr hU)] at hUhit
  have hpre : (SetRel.core T Uᶜ)ᶜ ⊆ (SetRel.core T Vᶜ)ᶜ := by
    have h1 := Set.preimage_mono (f := vietorisOneToOneMap M₂.toSSpace T) hUV
    rwa [vietorisOneToOneMap_preimage_hit, vietorisOneToOneMap_preimage_hit] at h1
  have hbox : SetRel.core T Vᶜ ⊆ SetRel.core T Uᶜ := Set.compl_subset_compl.mp hpre
  have hmono : modalOp M₁.toSSpace.subbase M₁.rel (SetRel.core T Vᶜ) ⊆
      modalOp M₁.toSSpace.subbase M₁.rel (SetRel.core T Uᶜ) :=
    modalOp_mono M₁.toSSpace.subbase M₁.rel hbox
  rw [subbase_mem_relHitImage_iff hV]
  change x ∉ SetRel.core T (modalOp M₂.toSSpace.subbase M₂.rel Vᶜ)
  rw [(isMonotoneMeetRelation_iff.mp hT).2 Vᶜ (compl_mem_subbasicCompls_iff.mpr hV)]
  exact fun hx ↦ hUhit (hmono hx)

end OneToOneMonotoneMeetRelations

section CongruenceBridges

/-- Kernel equivalence for a surjective `InfTopHom h`: `◇_F((beta a)ᶜ) = ◇_F((beta b)ᶜ)` if and
only if `h a = h b`. -/
theorem vietorisHit_compl_beta_eq_iff_of_surjective {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {h : InfTopHom A B} (hh : Function.Surjective h) (a b : A) :
    vietorisHit (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta a)ᶜ =
      vietorisHit (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta b)ᶜ ↔
      h a = h b := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hpre := congrArg (Set.preimage (vietorisRangeMap h)) heq
    rw [vietorisRangeMap_preimage_hit_compl_beta, vietorisRangeMap_preimage_hit_compl_beta] at hpre
    exact SemilatticeSpectrum.beta_injective (compl_injective hpre)
  · have hpre : vietorisRangeMap h ⁻¹' vietorisHit (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta a)ᶜ =
      vietorisRangeMap h ⁻¹' vietorisHit (SemilatticeSpectrum.subbasicOpens A)
        (Set.range (relImage (dualHomRel h))) (SemilatticeSpectrum.beta b)ᶜ := by
      rw [vietorisRangeMap_preimage_hit_compl_beta, vietorisRangeMap_preimage_hit_compl_beta, heq]
    have himg := congrArg (Set.image (vietorisRangeMap h)) hpre
    rwa [Set.image_preimage_eq _ (vietorisRangeMap_bijective hh).2,
      Set.image_preimage_eq _ (vietorisRangeMap_bijective hh).2] at himg

private def comapSpectrum {C D : Type*} [SemilatticeInf C] [OrderTop C]
    [SemilatticeInf D] [OrderTop D] (e : C ≃o D) (P : SemilatticeSpectrum D) :
    SemilatticeSpectrum C :=
  let F : PFilter C := (IsPFilter.of_def (F := {c | e c ∈ P})
    ⟨⊤, by simp only [Set.mem_ofPred_eq, map_top, SemilatticeSpectrum.top_mem]⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, by
      simp only [Set.mem_ofPred_eq, map_inf, SemilatticeSpectrum.inf_mem_iff]
      exact ⟨hx, hy⟩, inf_le_left, inf_le_right⟩)
    (fun hxy hx ↦ P.mem_of_le (e.monotone hxy) hx)).toPFilter
  SemilatticeSpectrum.mk F ⟨fun hmax ↦ by
    obtain ⟨d, hd⟩ := P.exists_notMem
    have hmem : e.symm d ∈ F := (hmax le_top) (PFilter.mem_top (e.symm d))
    change e (e.symm d) ∈ P at hmem
    rw [e.apply_symm_apply] at hmem
    exact hd hmem, fun F₁ F₂ hinf ↦ by
    let mapPF : PFilter C → PFilter D := fun G ↦ (IsPFilter.of_def (F := {d | e.symm d ∈ G})
      ⟨⊤, by simp only [Set.mem_ofPred_eq, map_top]; exact G.top_mem⟩
      (fun x hx y hy ↦ ⟨x ⊓ y, by
        simp only [Set.mem_ofPred_eq, map_inf]
        exact G.inf_mem hx hy, inf_le_left, inf_le_right⟩)
      (fun hxy hx ↦ G.mem_of_le (e.symm.monotone hxy) hx)).toPFilter
    have hG : mapPF F₁ ⊓ mapPF F₂ = P.toPFilter := by
      ext d
      change d ∈ mapPF F₁ ⊓ mapPF F₂ ↔ d ∈ P
      rw [PFilter.mem_inf]
      change (e.symm d ∈ F₁ ∧ e.symm d ∈ F₂) ↔ d ∈ P
      rw [← PFilter.mem_inf, hinf]
      change e (e.symm d) ∈ P ↔ d ∈ P
      rw [e.apply_symm_apply]
    rcases P.infIrred.2 hG with h1 | h2
    · left; ext c
      have hc : e c ∈ mapPF F₁ ↔ e c ∈ P.toPFilter := by rw [h1]
      change e.symm (e c) ∈ F₁ ↔ c ∈ F at hc
      simpa using hc
    · right; ext c
      have hc : e c ∈ mapPF F₂ ↔ e c ∈ P.toPFilter := by rw [h2]
      change e.symm (e c) ∈ F₂ ↔ c ∈ F at hc
      simpa using hc⟩

private lemma mem_comapSpectrum_iff {C D : Type*} [SemilatticeInf C] [OrderTop C]
    [SemilatticeInf D] [OrderTop D] (e : C ≃o D) (P : SemilatticeSpectrum D) (c : C) :
    c ∈ comapSpectrum e P ↔ e c ∈ P := by rfl

/-- Any Lower-Vietoris-type family `F` in `SemilatticeSpectrum A` whose hit equality matches the
kernel of a surjective `InfTopHom h : A → B` coincides with
`Set.range (relImage (dualHomRel h))`. -/
theorem surjective_range_dualHomRel_eq_of_hit_eq {A : Type u} {B : Type v}
    [SemilatticeInf A] [OrderTop A] [SemilatticeInf B] [OrderTop B]
    {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsLowerVietorisFamily (SemilatticeSpectrum.dualSSpace A) F)
    {h : InfTopHom A B} (hh : Function.Surjective h)
    (hker : ∀ a b : A, h a = h b ↔
      vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta a)ᶜ =
        vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta b)ᶜ) :
    Set.range (relImage (dualHomRel h)) = F := by
  let LV := LowerVietoris (SemilatticeSpectrum.dualSSpace A).subbase F
  let S_F := hF.2.toSSpace
  have hT_F : IsOneToOneMeetRelation S_F (SemilatticeSpectrum.dualSSpace A)
      (vietorisCanonRel (SemilatticeSpectrum.dualSSpace A).subbase F) :=
    isOneToOneMeetRelation_vietorisCanonRel hF
  let g : InfTopHom A S_F.DualSemilattice :=
    hT_F.1.boxHom.comp (SemilatticeSpectrum.betaInfTopHom A)
  have hg_coe : ∀ a : A, (g a).val =
      (vietorisHit (SemilatticeSpectrum.dualSSpace A).subbase F
        (SemilatticeSpectrum.beta a)ᶜ)ᶜ := by
    intro a
    change ((hT_F.1.boxHom (SemilatticeSpectrum.betaInfTopHom A a) :
      S_F.DualSemilattice) : Set LV) = _
    rw [IsMeetRelation.coe_boxHom_apply, SemilatticeSpectrum.coe_betaInfTopHom_apply,
      core_vietorisCanonRel]
  have hg_surj : Function.Surjective g := by
    intro U
    obtain ⟨V, hV⟩ := (boxHom_surjective_iff_isOneToOneMeetRelation hT_F.1).mpr hT_F U
    refine ⟨SemilatticeSpectrum.betaInfTopSymmHom A V, ?_⟩
    change hT_F.1.boxHom (SemilatticeSpectrum.betaInfTopHom A
      (SemilatticeSpectrum.betaInfTopSymmHom A V)) = U
    rw [SemilatticeSpectrum.betaInfTopHom_betaInfTopSymmHom, hV]
  have hker_hit : ∀ a b : A,
      vietorisHit (SemilatticeSpectrum.dualSSpace A).subbase F (SemilatticeSpectrum.beta a)ᶜ =
        vietorisHit (SemilatticeSpectrum.dualSSpace A).subbase F (SemilatticeSpectrum.beta b)ᶜ ↔
      vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta a)ᶜ =
        vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta b)ᶜ := by
    intro a b
    simp only [Set.ext_iff, mem_vietorisHit_iff]
    rfl
  have hker_g : ∀ a b : A, h a = h b ↔ g a = g b := fun a b ↦ by
    rw [hker a b, ← hker_hit a b]
    refine ⟨fun heq ↦ Subtype.ext (by
      rw [hg_coe a, hg_coe b]; exact congrArg compl heq), fun heq ↦ ?_⟩
    have heq' := congrArg (fun u : S_F.DualSemilattice ↦ u.val) heq
    rw [hg_coe a, hg_coe b] at heq'
    exact compl_injective heq'
  let φ : B ≃o S_F.DualSemilattice :=
    { toFun := fun b ↦ g (Classical.choose (hh b))
      invFun := fun U ↦ h (Classical.choose (hg_surj U))
      left_inv := fun b ↦ by
        have h1 : g (Classical.choose (hg_surj (g (Classical.choose (hh b))))) =
            g (Classical.choose (hh b)) :=
          Classical.choose_spec (hg_surj (g (Classical.choose (hh b))))
        rw [← hker_g] at h1
        exact h1.trans (Classical.choose_spec (hh b))
      right_inv := fun U ↦ by
        have h1 : h (Classical.choose (hh (h (Classical.choose (hg_surj U))))) =
            h (Classical.choose (hg_surj U)) :=
          Classical.choose_spec (hh (h (Classical.choose (hg_surj U))))
        rw [hker_g] at h1
        exact h1.trans (Classical.choose_spec (hg_surj U))
      map_rel_iff' := fun {b₁ b₂} ↦ by
        let a₁ := Classical.choose (hh b₁)
        let a₂ := Classical.choose (hh b₂)
        have ha₁ : h a₁ = b₁ := Classical.choose_spec (hh b₁)
        have ha₂ : h a₂ = b₂ := Classical.choose_spec (hh b₂)
        change g a₁ ≤ g a₂ ↔ b₁ ≤ b₂
        rw [← inf_eq_left, ← map_inf, eq_comm, ← hker_g, map_inf, ha₁, ha₂, eq_comm,
          inf_eq_left] }
  have hφh : ∀ a : A, φ (h a) = g a := fun a ↦
    (hker_g (Classical.choose (hh (h a))) a).mp (Classical.choose_spec (hh (h a)))
  have hY_iff : ∀ Y : LV, ∀ Q : SemilatticeSpectrum B,
      (∀ a : A, h a ∈ Q ↔ Y ∈ (g a).val) → relImage (dualHomRel h) Q = Y.val := by
    intro Y Q hYQ
    have hYsub : ∀ a : A, Y.val ⊆ SemilatticeSpectrum.beta a ↔ h a ∈ Q := fun a ↦ by
      rw [hYQ a, hg_coe a, Set.mem_compl_iff, mem_vietorisHit_iff,
        Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem]
      exact ⟨fun h x hx ↦ hx.2 (h hx.1), fun h x hx ↦ by_contra fun hx' ↦ h x ⟨hx, hx'⟩⟩
    obtain ⟨𝒜, h𝒜, hYA⟩ := (hF.1 Y.val Y.property).1
    ext R
    refine ⟨fun hR ↦ ?_, fun hR a haQ ↦ ?_⟩
    · rw [hYA, Set.mem_sInter]
      intro W hW
      obtain ⟨a, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp
        (SemilatticeSpectrum.dualSSpace_subbase A ▸ h𝒜 hW)
      exact hR ((hYsub a).mp (hYA ▸ Set.sInter_subset_of_mem hW))
    · exact (hYsub a).mpr haQ hR
  ext Y
  refine ⟨fun ⟨Q, hQ⟩ ↦ ?_, fun hYF ↦ ?_⟩
  · obtain ⟨Z, hZ⟩ := S_F.evalPoint_surjective (comapSpectrum φ.symm Q)
    have hZQ : ∀ a : A, h a ∈ Q ↔ Z ∈ (g a).val := fun a ↦ by
      have hev : g a ∈ S_F.evalPoint Z ↔ g a ∈ comapSpectrum φ.symm Q := by rw [hZ]
      rw [S_F.mem_evalPoint_iff, mem_comapSpectrum_iff] at hev
      change Z ∈ (g a).val ↔ φ.symm (g a) ∈ Q at hev
      conv_rhs at hev => rw [← hφh a, φ.symm_apply_apply]
      exact hev.symm
    rw [← hQ, hY_iff Z Q hZQ]
    exact Z.property
  · let Y' : LV := ⟨Y, hYF⟩
    let Q := comapSpectrum φ (S_F.evalPoint Y')
    refine ⟨Q, hY_iff Y' Q fun a ↦ ?_⟩
    change φ (h a) ∈ S_F.evalPoint Y' ↔ Y' ∈ (g a).val
    rw [hφh a, S_F.mem_evalPoint_iff]
    rfl

/-- Congruence property for `M.op`: for a monotone Lower-Vietoris-type family `F` on
`M.dualMSpace`, hit equality is preserved by `M.op`. -/
theorem op_vietorisHit_compl_beta_eq_of_isMonotoneLowerVietorisFamily {A : Type u}
    [SemilatticeInf A] [OrderTop A] {M : MonotoneSemilattice A}
    {F : Set (Set (SemilatticeSpectrum A))}
    (hF : IsMonotoneLowerVietorisFamily M.dualMSpace F) {a b : A}
    (heq : vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta a)ᶜ =
      vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta b)ᶜ) :
    vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta (M.op a))ᶜ =
      vietorisHit (SemilatticeSpectrum.subbasicOpens A) F (SemilatticeSpectrum.beta (M.op b))ᶜ := by
  have heqc := congrArg (fun S ↦ modalOp (vietorisSubbase M.dualMSpace.toSSpace.subbase F)
    (vietorisCanonMultirel M.dualMSpace F) Sᶜ) heq
  have hsub : M.dualMSpace.toSSpace.subbase = SemilatticeSpectrum.subbasicOpens A := by
    rw [MonotoneSemilattice.dualMSpace_toSSpace, SemilatticeSpectrum.dualSSpace_subbase]
  rw [← hsub] at heqc
  rw [modalOp_vietorisCanonMultirel_dualMSpace M hF.2 a,
    modalOp_vietorisCanonMultirel_dualMSpace M hF.2 b, hsub] at heqc
  exact compl_injective heqc

/-- Non-vacuity witness: `(MonotoneSemilattice.id Bool).dualMSpace` admits a nonempty monotone
Lower-Vietoris-type family. -/
theorem exists_isMonotoneLowerVietorisFamily :
    ∃ F : Set (Set (SemilatticeSpectrum Bool)),
      IsMonotoneLowerVietorisFamily (MonotoneSemilattice.id Bool).dualMSpace F ∧ F.Nonempty := by
  let h := MonotoneSemilatticeHom.id (MonotoneSemilattice.id Bool)
  refine ⟨Set.range (relImage (dualHomRel h.toInfTopHom)),
    isMonotoneLowerVietorisFamily_range_dualHomRel h
      (fun a ↦ ⟨a, MonotoneSemilatticeHom.id_apply _ a⟩),
    ?_⟩
  obtain ⟨P⟩ := nonempty_semilatticeSpectrum_bool
  exact ⟨relImage (dualHomRel h.toInfTopHom) P, P, rfl⟩

end CongruenceBridges

end Order
