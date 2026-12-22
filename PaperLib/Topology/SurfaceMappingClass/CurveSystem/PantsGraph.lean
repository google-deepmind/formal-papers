module

public import PaperLib.Topology.SurfaceMappingClass.CurveSystem.Basic

/-!
# Disjoint Curve Systems, Pants Decompositions, Elementary Moves, and the Pants Graph

Combinatorial theory of disjoint curve systems, pants decompositions (maximal disjoint curve
systems) with their canonical `Homeomorph.MappingClassGroup` action, elementary $S$- and
$A$-moves, the Hatcher--Thurston pants graph $\mathcal{P}(X)$, and its $A$-move subgraph.

## Main declarations

- `TopologicalSpace.IsDisjointCurveSystem`, `TopologicalSpace.isDisjointCurveSystem_empty`,
  `TopologicalSpace.isDisjointCurveSystem_singleton`,
  `TopologicalSpace.IsDisjointCurveSystem.subset`,
  `TopologicalSpace.IsDisjointCurveSystem.geomIntersectionNum_eq_zero`,
  `TopologicalSpace.isDisjointCurveSystem_map_congr_iff`,
  `TopologicalSpace.isDisjointCurveSystem_map_smul_iff`
- `TopologicalSpace.IsPantsDecomposition`, `TopologicalSpace.isPantsDecomposition_map_congr_iff`,
  `TopologicalSpace.isPantsDecomposition_map_smul_iff`, `TopologicalSpace.PantsDecomposition`,
  `TopologicalSpace.PantsDecomposition.congr`,
  `TopologicalSpace.PantsDecomposition.instMulActionMappingClassGroup`
- `TopologicalSpace.IsPantsSMove`, `TopologicalSpace.IsPantsAMove`,
  `TopologicalSpace.pantsGraph`, `TopologicalSpace.pantsGraphCongrIso`,
  `TopologicalSpace.pantsGraphSmulIso`, `TopologicalSpace.pantsAMoveGraph`
-/

@[expose] public section

namespace TopologicalSpace

/-! ### 1. Disjoint Curve Systems and Pants Decompositions -/

section CurveSystems
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A finite set `P` of essential curve classes is a *disjoint curve system* if its elements admit
simultaneously pairwise disjoint representatives. -/
def IsDisjointCurveSystem (P : Finset (EssentialCurveClass X)) : Prop :=
  ∃ rep : P → Set X,
    (∀ α : P, ∃ hC : IsEssentialSimpleClosedCurve (rep α),
      EssentialCurveClass.mk (rep α) hC = α.val) ∧
    Pairwise (fun α β : P ↦ Disjoint (rep α) (rep β))

/-- Characterization of `IsDisjointCurveSystem`. -/
@[grind =] theorem isDisjointCurveSystem_iff {P : Finset (EssentialCurveClass X)} :
    IsDisjointCurveSystem P ↔
      ∃ rep : P → Set X,
        (∀ α : P, ∃ hC : IsEssentialSimpleClosedCurve (rep α),
          EssentialCurveClass.mk (rep α) hC = α.val) ∧
        Pairwise (fun α β : P ↦ Disjoint (rep α) (rep β)) := Iff.rfl

/-- The empty curve system is disjoint. -/
theorem isDisjointCurveSystem_empty :
    IsDisjointCurveSystem (∅ : Finset (EssentialCurveClass X)) :=
  ⟨fun α ↦ (Finset.notMem_empty α.val α.property).elim,
    fun α ↦ (Finset.notMem_empty α.val α.property).elim, fun α ↦
        (Finset.notMem_empty α.val α.property).elim⟩

/-- Every singleton curve system is disjoint. -/
theorem isDisjointCurveSystem_singleton (α : EssentialCurveClass X) :
    IsDisjointCurveSystem ({α} : Finset (EssentialCurveClass X)) := by
  obtain ⟨C, hC, rfl⟩ := EssentialCurveClass.mk_surjective α
  exact ⟨fun _ ↦ C, fun p ↦ ⟨hC, (Finset.mem_singleton.mp p.property).symm⟩, fun p q hpq ↦
    (hpq (Subtype.ext
      ((Finset.mem_singleton.mp p.property).trans (Finset.mem_singleton.mp q.property).symm))).elim⟩

/-- Downward closure of disjoint curve systems under subset inclusion. -/
theorem IsDisjointCurveSystem.subset {P Q : Finset (EssentialCurveClass X)}
    (hQ : IsDisjointCurveSystem Q) (hPQ : P ⊆ Q) : IsDisjointCurveSystem P := by
  obtain ⟨rep, hrep, hdisj⟩ := hQ
  exact ⟨fun α ↦ rep ⟨α.val, hPQ α.property⟩, fun α ↦ hrep ⟨α.val, hPQ α.property⟩,
    fun _ _ hne ↦ hdisj (fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : Q → _) h)))⟩

/-- Distinct curves in a disjoint curve system have geometric intersection number `0`. -/
theorem IsDisjointCurveSystem.geomIntersectionNum_eq_zero {P : Finset (EssentialCurveClass X)}
    (hP : IsDisjointCurveSystem P) {α β : EssentialCurveClass X}
    (hα : α ∈ P) (hβ : β ∈ P) (hne : α ≠ β) : geomIntersectionNum α β = 0 := by
  obtain ⟨rep, hrep, hdisj⟩ := hP
  obtain ⟨h₁, hm₁⟩ := hrep ⟨α, hα⟩; obtain ⟨h₂, hm₂⟩ := hrep ⟨β, hβ⟩
  rw [geomIntersectionNum_eq_zero_iff]
  exact ⟨_, h₁, _, h₂, hm₁, hm₂, hdisj (fun h ↦ hne (congrArg Subtype.val h))⟩

/-- Transport of a disjoint curve system along a homeomorphism `e : X ≃ₜ Y`. -/
theorem IsDisjointCurveSystem.map_congr (e : X ≃ₜ Y) {P : Finset (EssentialCurveClass X)}
    (hP : IsDisjointCurveSystem P) :
    IsDisjointCurveSystem (P.map (EssentialCurveClass.congr e).toEmbedding) := by
  obtain ⟨rep, hrep, hdisj⟩ := hP
  have hpre (β : P.map (EssentialCurveClass.congr e).toEmbedding) :
      (EssentialCurveClass.congr e).symm β.val ∈ P := by
    obtain ⟨α, hα, hαβ⟩ := Finset.mem_map.mp β.property
    rw [Equiv.coe_toEmbedding] at hαβ; rwa [← hαβ, Equiv.symm_apply_apply]
  refine ⟨fun β ↦ e '' rep ⟨(EssentialCurveClass.congr e).symm β.val, hpre β⟩, fun β ↦ ?_,
    fun _ _ hne ↦ Set.disjoint_image_of_injective e.injective (hdisj fun h ↦ hne <|
      Subtype.ext ((EssentialCurveClass.congr e).symm.injective
        (congrArg (Subtype.val : P → _) h)))⟩
  obtain ⟨hC, hm⟩ := hrep ⟨(EssentialCurveClass.congr e).symm β.val, hpre β⟩
  exact ⟨hC.image e, (EssentialCurveClass.congr_mk e _ hC).symm.trans
    (by rw [hm, Equiv.apply_symm_apply])⟩

/-- Homeomorphism invariance of `IsDisjointCurveSystem`. -/
@[simp] theorem isDisjointCurveSystem_map_congr_iff (e : X ≃ₜ Y)
    {P : Finset (EssentialCurveClass X)} :
    IsDisjointCurveSystem (P.map (EssentialCurveClass.congr e).toEmbedding) ↔
      IsDisjointCurveSystem P :=
  ⟨fun h ↦ by
      simpa [Finset.map_map, ← EssentialCurveClass.congr_symm,
        Function.Embedding.trans] using h.map_congr e.symm,
    fun h ↦ h.map_congr e⟩

private lemma toPerm_mk_eq_congr (f : X ≃ₜ X) :
    (MulAction.toPerm (Homeomorph.MappingClassGroup.mk f)).toEmbedding =
      (EssentialCurveClass.congr f).toEmbedding := by
  ext α; exact EssentialCurveClass.smul_eq_congr f α

/-- `MappingClassGroup X`-invariance of `IsDisjointCurveSystem`. -/
@[simp] theorem isDisjointCurveSystem_map_smul_iff (g : Homeomorph.MappingClassGroup X)
    {P : Finset (EssentialCurveClass X)} :
    IsDisjointCurveSystem (P.map (MulAction.toPerm g).toEmbedding) ↔ IsDisjointCurveSystem P := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [toPerm_mk_eq_congr]; exact isDisjointCurveSystem_map_congr_iff f

/-- A finite set `P` of essential curve classes is a *pants decomposition* if it is a maximal
disjoint curve system under inclusion. -/
def IsPantsDecomposition (P : Finset (EssentialCurveClass X)) : Prop :=
  IsDisjointCurveSystem P ∧
    ∀ Q : Finset (EssentialCurveClass X), IsDisjointCurveSystem Q → P ⊆ Q → Q = P

/-- Characterization of `IsPantsDecomposition`. -/
@[grind =] theorem isPantsDecomposition_iff {P : Finset (EssentialCurveClass X)} :
    IsPantsDecomposition P ↔
      IsDisjointCurveSystem P ∧
        ∀ Q : Finset (EssentialCurveClass X), IsDisjointCurveSystem Q → P ⊆ Q → Q = P := Iff.rfl

private lemma isPantsDecomposition_map_congr (e : X ≃ₜ Y) {P : Finset (EssentialCurveClass X)}
    (hP : IsPantsDecomposition P) :
    IsPantsDecomposition (P.map (EssentialCurveClass.congr e).toEmbedding) := by
  refine ⟨hP.1.map_congr e, fun Q hQ hsub ↦ ?_⟩
  let Q' := Q.map (EssentialCurveClass.congr e.symm).toEmbedding
  have hEq : Q' = P := hP.2 Q' (hQ.map_congr e.symm) fun α hα ↦ Finset.mem_map.mpr
    ⟨EssentialCurveClass.congr e α, hsub (Finset.mem_map.mpr ⟨α, hα, rfl⟩), by
      rw [Equiv.coe_toEmbedding, ← EssentialCurveClass.congr_symm, Equiv.symm_apply_apply]⟩
  have hmap := congrArg (Finset.map (EssentialCurveClass.congr e).toEmbedding) hEq
  have hQ' : Q'.map (EssentialCurveClass.congr e).toEmbedding = Q := by
    simp [Q', Finset.map_map, ← EssentialCurveClass.congr_symm, Function.Embedding.trans]
  rwa [hQ'] at hmap

/-- Homeomorphism invariance of `IsPantsDecomposition`. -/
@[simp] theorem isPantsDecomposition_map_congr_iff (e : X ≃ₜ Y)
    {P : Finset (EssentialCurveClass X)} :
    IsPantsDecomposition (P.map (EssentialCurveClass.congr e).toEmbedding) ↔
      IsPantsDecomposition P :=
  ⟨fun h ↦ by
      simpa [Finset.map_map, ← EssentialCurveClass.congr_symm,
        Function.Embedding.trans] using isPantsDecomposition_map_congr e.symm h,
    fun h ↦ isPantsDecomposition_map_congr e h⟩

/-- `MappingClassGroup X`-invariance of `IsPantsDecomposition`. -/
@[simp] theorem isPantsDecomposition_map_smul_iff (g : Homeomorph.MappingClassGroup X)
    {P : Finset (EssentialCurveClass X)} :
    IsPantsDecomposition (P.map (MulAction.toPerm g).toEmbedding) ↔ IsPantsDecomposition P := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [toPerm_mk_eq_congr]; exact isPantsDecomposition_map_congr_iff f

end CurveSystems

/-- The type of pants decompositions (maximal disjoint curve systems) of `X`. -/
abbrev PantsDecomposition (X : Type*) [TopologicalSpace X] : Type _ :=
  {P : Finset (EssentialCurveClass X) // IsPantsDecomposition P}

namespace PantsDecomposition

section Congr
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Homeomorphism transport equivalence `PantsDecomposition X ≃ PantsDecomposition Y`. -/
noncomputable def congr (e : X ≃ₜ Y) : PantsDecomposition X ≃ PantsDecomposition Y where
  toFun P :=
    ⟨P.val.map (EssentialCurveClass.congr e).toEmbedding,
      (isPantsDecomposition_map_congr_iff e).mpr P.property⟩
  invFun Q :=
    ⟨Q.val.map (EssentialCurveClass.congr e.symm).toEmbedding,
      (isPantsDecomposition_map_congr_iff e.symm).mpr Q.property⟩
  left_inv P := Subtype.ext <| by
    ext α; simp only [Finset.mem_map, Equiv.coe_toEmbedding, ← EssentialCurveClass.congr_symm]
    refine ⟨fun ⟨_, ⟨α', hα', rfl⟩, h⟩ ↦ ?_,
      fun hα ↦ ⟨EssentialCurveClass.congr e α, ⟨α, hα, rfl⟩, Equiv.symm_apply_apply _ _⟩⟩
    rw [Equiv.symm_apply_apply] at h; exact h ▸ hα'
  right_inv Q := Subtype.ext <| by
    ext β; simp only [Finset.mem_map, Equiv.coe_toEmbedding, ← EssentialCurveClass.congr_symm]
    refine ⟨fun ⟨_, ⟨β', hβ', rfl⟩, h⟩ ↦ ?_,
      fun hβ ↦ ⟨(EssentialCurveClass.congr e).symm β, ⟨β, hβ, rfl⟩, Equiv.apply_symm_apply _ _⟩⟩
    rw [Equiv.apply_symm_apply] at h; exact h ▸ hβ'

/-- Underlying finset of `PantsDecomposition.congr e P`. -/
@[simp, grind =] theorem coe_congr (e : X ≃ₜ Y) (P : PantsDecomposition X) :
    (congr e P).val = P.val.map (EssentialCurveClass.congr e).toEmbedding := rfl

/-- Underlying finset of `(PantsDecomposition.congr e).symm Q`. -/
@[simp, grind =] theorem coe_congr_symm (e : X ≃ₜ Y) (Q : PantsDecomposition Y) :
    ((congr e).symm Q).val = Q.val.map (EssentialCurveClass.congr e.symm).toEmbedding := rfl

/-- Transport on `PantsDecomposition` preserves composition of homeomorphisms. -/
@[simp] theorem congr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext P γ; simp only [Equiv.trans_apply, coe_congr, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨α, hα, h⟩ ↦ ⟨EssentialCurveClass.congr e₁ α, ⟨α, hα, rfl⟩,
      by rw [← h, EssentialCurveClass.congr_trans]; rfl⟩,
    fun ⟨_, ⟨α, hα, rfl⟩, h⟩ ↦ ⟨α, hα, by rw [← h, EssentialCurveClass.congr_trans]; rfl⟩⟩

/-- Transport along `e.symm` equals `(congr e).symm`. -/
@[simp] theorem congr_symm (e : X ≃ₜ Y) : (congr e).symm = congr e.symm := by ext Q α; rfl

end Congr

/-- Transport along `Homeomorph.refl X` is the identity equivalence on `PantsDecomposition X`. -/
@[simp] theorem congr_refl (X : Type*) [TopologicalSpace X] :
    congr (Homeomorph.refl X) = Equiv.refl (PantsDecomposition X) := by ext P α; simp

/-- Canonical action of `Homeomorph.MappingClassGroup X` on `PantsDecomposition X`. -/
noncomputable instance instMulActionMappingClassGroup (X : Type*) [TopologicalSpace X] :
    MulAction (Homeomorph.MappingClassGroup X) (PantsDecomposition X) where
  smul g P :=
    ⟨P.val.map (MulAction.toPerm g).toEmbedding,
        (isPantsDecomposition_map_smul_iff g).mpr P.property⟩
  one_smul P := Subtype.ext <| by
    ext α; change α ∈ P.val.map (MulAction.toPerm
        (1 : Homeomorph.MappingClassGroup X)).toEmbedding ↔
      α ∈ P.val
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, MulAction.toPerm_apply, one_smul,
      exists_eq_right]
  mul_smul g₁ g₂ P := Subtype.ext <| by
    ext α
    change α ∈ P.val.map (MulAction.toPerm (g₁ * g₂)).toEmbedding ↔
      α ∈ (P.val.map (MulAction.toPerm g₂).toEmbedding).map (MulAction.toPerm g₁).toEmbedding
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, MulAction.toPerm_apply]
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨g₂ • β, ⟨β, hβ, rfl⟩, by rw [← mul_smul, h]⟩,
      fun ⟨_, ⟨β, hβ, rfl⟩, h⟩ ↦ ⟨β, hβ, by rw [mul_smul, h]⟩⟩

/-- Underlying finset of `g • P` for a pants decomposition `P`. -/
@[simp, grind =] theorem coe_smul {X : Type*} [TopologicalSpace X]
    (g : Homeomorph.MappingClassGroup X) (P : PantsDecomposition X) :
    (g • P).val = P.val.map (MulAction.toPerm g).toEmbedding := rfl

/-- Action of a mapping class `[f]` on `PantsDecomposition X` coincides with `congr f`. -/
theorem smul_eq_congr {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (P : PantsDecomposition X) :
    Homeomorph.MappingClassGroup.mk f • P = congr f P :=
  Subtype.ext (by rw [coe_smul, coe_congr, toPerm_mk_eq_congr])

end PantsDecomposition

/-! ### 2. Elementary $S$-Moves, $A$-Moves, and the Pants Graph -/

section PantsMoves
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An *elementary $S$-move* between two pants decompositions `P` and `Q` replaces a single curve
`α ∈ P` by a distinct curve `β ∈ Q` with `geomIntersectionNum α β = 1` while leaving the remaining
curves unchanged. -/
def IsPantsSMove (P Q : PantsDecomposition X) : Prop :=
  let _ := Classical.decEq (EssentialCurveClass X)
  ∃ α ∈ P.val, ∃ β ∈ Q.val, α ≠ β ∧ P.val.erase α = Q.val.erase β ∧ geomIntersectionNum α β = 1

/-- Definitional unfolding of `IsPantsSMove`. -/
theorem isPantsSMove_def (P Q : PantsDecomposition X) :
    IsPantsSMove P Q =
      (let _ := Classical.decEq (EssentialCurveClass X)
        ∃ α ∈ P.val, ∃ β ∈ Q.val, α ≠ β ∧ P.val.erase α = Q.val.erase β ∧
          geomIntersectionNum α β = 1) := rfl

/-- Unpacked characterization of `IsPantsSMove`. -/
theorem isPantsSMove_iff {P Q : PantsDecomposition X} :
    IsPantsSMove P Q ↔
      ∃ α ∈ P.val, ∃ β ∈ Q.val, α ≠ β ∧
        (∀ γ, (γ ∈ P.val ∧ γ ≠ α) ↔ (γ ∈ Q.val ∧ γ ≠ β)) ∧ geomIntersectionNum α β = 1 := by
  let _ := Classical.decEq (EssentialCurveClass X)
  refine ⟨fun ⟨α, hα, β, hβ, hne, her, hi⟩ ↦ ⟨α, hα, β, hβ, hne, fun γ ↦ by
      simpa [Finset.mem_erase, and_comm] using Finset.ext_iff.mp her γ, hi⟩,
    fun ⟨α, hα, β, hβ, hne, hall, hi⟩ ↦ ⟨α, hα, β, hβ, hne,
      Finset.ext fun γ ↦ by simpa [Finset.mem_erase, and_comm] using hall γ, hi⟩⟩

/-- Symmetry of `IsPantsSMove`. -/
theorem IsPantsSMove.symm {P Q : PantsDecomposition X} (h : IsPantsSMove P Q) :
    IsPantsSMove Q P := by
  rw [isPantsSMove_iff] at h ⊢; obtain ⟨α, hα, β, hβ, hne, hall, hi⟩ := h
  exact ⟨β, hβ, α, hα, hne.symm, fun γ ↦ (hall γ).symm, (geomIntersectionNum_symm _ _).trans hi⟩

/-- Two pants decompositions connected by an $S$-move are distinct. -/
theorem IsPantsSMove.ne {P Q : PantsDecomposition X} (h : IsPantsSMove P Q) : P ≠ Q := by
  rintro rfl; rw [isPantsSMove_iff] at h; obtain ⟨α, hα, β, hβ, hne, _, hi⟩ := h
  rw [P.property.1.geomIntersectionNum_eq_zero hα hβ hne] at hi; exact zero_ne_one hi

/-- Homeomorphism transport of `IsPantsSMove`. -/
theorem IsPantsSMove.congr (e : X ≃ₜ Y) {P Q : PantsDecomposition X} (h : IsPantsSMove P Q) :
    IsPantsSMove (PantsDecomposition.congr e P) (PantsDecomposition.congr e Q) := by
  rw [isPantsSMove_iff] at h ⊢; obtain ⟨α, hα, β, hβ, hne, hall, hi⟩ := h
  refine ⟨EssentialCurveClass.congr e α, Finset.mem_map.mpr ⟨α, hα, rfl⟩,
    EssentialCurveClass.congr e β, Finset.mem_map.mpr ⟨β, hβ, rfl⟩,
    (EssentialCurveClass.congr e).injective.ne hne, fun γ ↦ ?_, by simpa using hi⟩
  obtain ⟨γ₀, rfl⟩ := (EssentialCurveClass.congr e).surjective γ
  simpa [(EssentialCurveClass.congr e).injective.eq_iff] using hall γ₀

/-- Homeomorphism invariance of `IsPantsSMove`. -/
@[simp] theorem isPantsSMove_congr_iff (e : X ≃ₜ Y) {P Q : PantsDecomposition X} :
    IsPantsSMove (PantsDecomposition.congr e P) (PantsDecomposition.congr e Q) ↔
      IsPantsSMove P Q :=
  ⟨fun h ↦ by simpa [← PantsDecomposition.congr_symm] using h.congr e.symm, fun h ↦ h.congr e⟩

/-- `MappingClassGroup X`-transport of `IsPantsSMove`. -/
theorem IsPantsSMove.smul (g : Homeomorph.MappingClassGroup X) {P Q : PantsDecomposition X}
    (h : IsPantsSMove P Q) : IsPantsSMove (g • P) (g • Q) := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [PantsDecomposition.smul_eq_congr, PantsDecomposition.smul_eq_congr]; exact h.congr f

/-- `MappingClassGroup X`-invariance of `IsPantsSMove`. -/
@[simp] theorem isPantsSMove_smul_iff (g : Homeomorph.MappingClassGroup X)
    {P Q : PantsDecomposition X} : IsPantsSMove (g • P) (g • Q) ↔ IsPantsSMove P Q :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

/-- An *elementary $A$-move* between two pants decompositions `P` and `Q` replaces a single curve
`α ∈ P` by a distinct curve `β ∈ Q` with `geomIntersectionNum α β = 2`, leaving the remaining
curves unchanged, such that neither `α` nor `β` admits a dual curve `δ` of intersection number `1`
disjoint from the remaining curves. -/
def IsPantsAMove (P Q : PantsDecomposition X) : Prop :=
  let _ := Classical.decEq (EssentialCurveClass X)
  ∃ α ∈ P.val, ∃ β ∈ Q.val, α ≠ β ∧ P.val.erase α = Q.val.erase β ∧ geomIntersectionNum α β = 2 ∧
    (∀ δ, IsDisjointCurveSystem (insert δ (P.val.erase α)) → geomIntersectionNum α δ ≠ 1) ∧
    (∀ δ, IsDisjointCurveSystem (insert δ (Q.val.erase β)) → geomIntersectionNum β δ ≠ 1)

/-- Unpacked characterization of `IsPantsAMove`. -/
theorem isPantsAMove_iff {P Q : PantsDecomposition X} :
    IsPantsAMove P Q ↔
      let _ := Classical.decEq (EssentialCurveClass X)
      ∃ α ∈ P.val, ∃ β ∈ Q.val, α ≠ β ∧ P.val.erase α = Q.val.erase β ∧
          geomIntersectionNum α β = 2 ∧
        (∀ δ, IsDisjointCurveSystem (insert δ (P.val.erase α)) → geomIntersectionNum α δ ≠ 1) ∧
        (∀ δ, IsDisjointCurveSystem (insert δ (Q.val.erase β)) → geomIntersectionNum β δ ≠ 1) :=
  Iff.rfl

/-- Symmetry of `IsPantsAMove`. -/
theorem IsPantsAMove.symm {P Q : PantsDecomposition X} (h : IsPantsAMove P Q) :
    IsPantsAMove Q P := by
  obtain ⟨α, hα, β, hβ, hne, her, hi, hnoα, hnoβ⟩ := h
  exact ⟨β, hβ, α, hα, hne.symm, her.symm, (geomIntersectionNum_symm _ _).trans hi, hnoβ, hnoα⟩

/-- Two pants decompositions connected by an $A$-move are distinct. -/
theorem IsPantsAMove.ne {P Q : PantsDecomposition X} (h : IsPantsAMove P Q) : P ≠ Q := by
  rintro rfl; obtain ⟨α, hα, β, hβ, hne, _, hi, _, _⟩ := h
  rw [P.property.1.geomIntersectionNum_eq_zero hα hβ hne] at hi; exact (by decide : (0 : ℕ∞) ≠ 2) hi

/-- Homeomorphism transport of `IsPantsAMove`. -/
theorem IsPantsAMove.congr (e : X ≃ₜ Y) {P Q : PantsDecomposition X} (h : IsPantsAMove P Q) :
    IsPantsAMove (PantsDecomposition.congr e P) (PantsDecomposition.congr e Q) := by
  let _ := Classical.decEq (EssentialCurveClass X)
  let _ := Classical.decEq (EssentialCurveClass Y)
  obtain ⟨α, hα, β, hβ, hne, her, hi, hnoα, hnoβ⟩ := h
  refine ⟨EssentialCurveClass.congr e α, Finset.mem_map.mpr ⟨α, hα, rfl⟩,
    EssentialCurveClass.congr e β, Finset.mem_map.mpr ⟨β, hβ, rfl⟩,
    (EssentialCurveClass.congr e).injective.ne hne, ?_, by simpa using hi, ?_, ?_⟩
  · ext y; obtain ⟨x, rfl⟩ := (EssentialCurveClass.congr e).surjective y
    simpa [(EssentialCurveClass.congr e).injective.eq_iff, Finset.mem_erase] using
      Finset.ext_iff.mp her x
  · intro δ hδ; obtain ⟨δ₀, rfl⟩ := (EssentialCurveClass.congr e).surjective δ
    rw [PantsDecomposition.coe_congr, ← Equiv.coe_toEmbedding (EssentialCurveClass.congr e),
      ← Finset.map_erase, ← Finset.map_insert, isDisjointCurveSystem_map_congr_iff] at hδ
    simpa using hnoα δ₀ hδ
  · intro δ hδ; obtain ⟨δ₀, rfl⟩ := (EssentialCurveClass.congr e).surjective δ
    rw [PantsDecomposition.coe_congr, ← Equiv.coe_toEmbedding (EssentialCurveClass.congr e),
      ← Finset.map_erase, ← Finset.map_insert, isDisjointCurveSystem_map_congr_iff] at hδ
    simpa using hnoβ δ₀ hδ

/-- Homeomorphism invariance of `IsPantsAMove`. -/
@[simp] theorem isPantsAMove_congr_iff (e : X ≃ₜ Y) {P Q : PantsDecomposition X} :
    IsPantsAMove (PantsDecomposition.congr e P) (PantsDecomposition.congr e Q) ↔
      IsPantsAMove P Q :=
  ⟨fun h ↦ by simpa [← PantsDecomposition.congr_symm] using h.congr e.symm, fun h ↦ h.congr e⟩

/-- `MappingClassGroup X`-transport of `IsPantsAMove`. -/
theorem IsPantsAMove.smul (g : Homeomorph.MappingClassGroup X) {P Q : PantsDecomposition X}
    (h : IsPantsAMove P Q) : IsPantsAMove (g • P) (g • Q) := by
  obtain ⟨f, rfl⟩ := Homeomorph.MappingClassGroup.mk_surjective X g
  rw [PantsDecomposition.smul_eq_congr, PantsDecomposition.smul_eq_congr]; exact h.congr f

/-- `MappingClassGroup X`-invariance of `IsPantsAMove`. -/
@[simp] theorem isPantsAMove_smul_iff (g : Homeomorph.MappingClassGroup X)
    {P Q : PantsDecomposition X} : IsPantsAMove (g • P) (g • Q) ↔ IsPantsAMove P Q :=
  ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

end PantsMoves

/-- The *Hatcher--Thurston pants graph* $\mathcal{P}(X)$ on `PantsDecomposition X`: two pants
decompositions are adjacent iff they differ by an elementary $S$-move or $A$-move. -/
noncomputable def pantsGraph (X : Type*) [TopologicalSpace X] :
    SimpleGraph (PantsDecomposition X) where
  Adj P Q := IsPantsSMove P Q ∨ IsPantsAMove P Q
  symm := ⟨fun _ _ h ↦ h.imp IsPantsSMove.symm IsPantsAMove.symm⟩
  loopless := ⟨fun _ h ↦ h.elim (fun hs ↦ hs.ne rfl) (fun ha ↦ ha.ne rfl)⟩

section PantsGraphIsos
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Adjacency characterization for `pantsGraph`. -/
@[simp, grind =] theorem pantsGraph_adj {P Q : PantsDecomposition X} :
    (pantsGraph X).Adj P Q ↔ IsPantsSMove P Q ∨ IsPantsAMove P Q := Iff.rfl

/-- Graph isomorphism `pantsGraph X ≃g pantsGraph Y` induced by a homeomorphism `e : X ≃ₜ Y`. -/
noncomputable def pantsGraphCongrIso (e : X ≃ₜ Y) : pantsGraph X ≃g pantsGraph Y where
  toEquiv := PantsDecomposition.congr e
  map_rel_iff' := by intro P Q; simp

/-- Application formula for `pantsGraphCongrIso`. -/
@[simp, grind =] theorem pantsGraphCongrIso_apply (e : X ≃ₜ Y) (P : PantsDecomposition X) :
    pantsGraphCongrIso e P = PantsDecomposition.congr e P := rfl

/-- Graph automorphism `pantsGraph X ≃g pantsGraph X` induced by a mapping class `g`. -/
noncomputable def pantsGraphSmulIso (g : Homeomorph.MappingClassGroup X) :
    pantsGraph X ≃g pantsGraph X where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by intro P Q; simp

/-- Application formula for `pantsGraphSmulIso`. -/
@[simp, grind =] theorem pantsGraphSmulIso_apply (g : Homeomorph.MappingClassGroup X)
    (P : PantsDecomposition X) : pantsGraphSmulIso g P = g • P := rfl

end PantsGraphIsos

/-- The *$A$-move subgraph* on `PantsDecomposition X`, retaining only elementary $A$-moves. -/
noncomputable def pantsAMoveGraph (X : Type*) [TopologicalSpace X] :
    SimpleGraph (PantsDecomposition X) where
  Adj P Q := IsPantsAMove P Q
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

/-- Adjacency characterization for `pantsAMoveGraph`. -/
@[simp, grind =] theorem pantsAMoveGraph_adj {X : Type*} [TopologicalSpace X]
    {P Q : PantsDecomposition X} :
    (pantsAMoveGraph X).Adj P Q ↔ IsPantsAMove P Q := Iff.rfl

end TopologicalSpace
