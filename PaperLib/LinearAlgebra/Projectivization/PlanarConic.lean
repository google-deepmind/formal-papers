module

public import PaperLib.LinearAlgebra.LinearSet.BlockingSet
public import PaperLib.LinearAlgebra.Projectivization.Quadric
public import PaperLib.LinearAlgebra.Projectivization.SubspaceAvoidance
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Planar Arcs, Bose's Bound, Irreducible Conics, and Finite Oval Characterization

Projective planar arcs, Bose's upper bound, characteristic-free irreducible planar conics, and the
exact oval characterization of irreducible conic sections over finite fields, building on
`PaperLib.LinearAlgebra.Projectivization.Subspace`, `SubspaceAvoidance`, `Quadric`, and
`PaperLib.LinearAlgebra.LinearSet.BlockingSet`:

1. **Planar arcs and ovals (`IsPlanarArc`, `IsPlanarOval`, `IsOval`)**: intrinsic
   no-three-collinear definition sound on both finite and infinite sets, line-intersection
   characterizations, semilinear / linear projective invariance, subspace restriction equivalence,
   **Bose's arc bound** `S.ncard ≤ Nat.card F + 2` in ambient (`Module.finrank F V = 3`) and
   embedded (`Module.finrank F P.submodule = 3`, `S ⊆ P`) projective planes, and planar ovals.
2. **Characteristic-free irreducible planar conics**: `IsIrreducibleConicInPlane` and
   `IsQuadricIrreducibleConicSection` via `QuadraticMap.Nondegenerate` in all characteristics.
3. **Conic geometry and finite-field oval equivalence**: collinear 3-point vanishing on quadrics,
   absence of lines in nondegenerate ternary quadrics, arc property, normal form `x₀ x₂ + a x₁^2`
   (`a ≠ 0`) and point count `Nat.card F + 1` over finite fields, and the converse proving any
   planar quadric arc of cardinality `≥ 2` (in particular any planar oval) is nondegenerate.
4. **Concrete witnesses**: 4-point hyperoval and 3-point irreducible conic over `ZMod 2` in
   `ℙ (ZMod 2) (Fin 3 → ZMod 2)`, and negative witness `¬ IsPlanarArc Set.univ` over `ℚ`.

## Main declarations

- `Projectivization.IsPlanarArc`, `Projectivization.IsPlanarArc.mono`,
  `Projectivization.IsPlanarArc.image_semilinearMapEquiv`,
  `Projectivization.isPlanarArc_image_semilinearMapEquiv_iff`,
  `Projectivization.isPlanarArc_image_mapEquiv_iff`,
  `Projectivization.isPlanarArc_image_subtype_iff`,
  `Projectivization.isPlanarArc_preimage_equivProjectivizationSubmodule_iff`,
  `Projectivization.isPlanarArc_iff_forall_line_three_eq`,
  `Projectivization.isPlanarArc_iff_forall_line_ncard_le_two_of_finite`,
  `Projectivization.isPlanarArc_iff_forall_line_ncard_le_two`.
- `Projectivization.ncard_linePencil_plane_eq`,
  `Projectivization.ncard_le_card_add_two_of_forall_line_le_two`,
  `Projectivization.IsPlanarArc.ncard_le_card_add_two`,
  `Projectivization.ncard_le_card_add_two_of_subset_of_forall_line_le_two`,
  `Projectivization.IsPlanarArc.ncard_le_card_add_two_of_subset`,
  `Projectivization.IsOval`, `Projectivization.IsPlanarOval`.
- `Projectivization.IsIrreducibleConicInPlane`,
  `Projectivization.IsQuadricIrreducibleConicSection`,
  `Projectivization.IsQuadricIrreducibleConicSection.isIrreducibleConicInPlane`.
- `Projectivization.line_subset_projectiveQuadric_of_three_mem`,
  `Projectivization.not_line_subset_projectiveQuadric_of_nondegenerate_finrank_three`,
  `Projectivization.isPlanarArc_projectiveQuadric_of_nondegenerate`,
  `Projectivization.IsIrreducibleConicInPlane.isPlanarArc`,
  `Projectivization.exists_ne_zero_isotropic_of_finrank_three`,
  `Projectivization.ncard_projectiveQuadric_of_nondegenerate_finrank_three`,
  `Projectivization.IsIrreducibleConicInPlane.isPlanarOval`,
  `Projectivization.nondegenerate_of_isPlanarArc_projectiveQuadric`,
  `Projectivization.isQuadricIrreducibleConicSection_iff_isPlanarOval`,
  `Projectivization.isIrreducibleConicInPlane_inter_projectiveQuadric_iff_isPlanarOval`,
  `Projectivization.isQuadricIrreducibleConicSection_iff_isIrreducibleConicInPlane`.
- `Projectivization.stdTernaryConicForm`, `Projectivization.nondegenerate_stdTernaryConicForm`,
  `Projectivization.exists_hyperoval_fin_three_zmod_two`,
  `Projectivization.exists_irreducibleConic_oval_fin_three_zmod_two`,
  `Projectivization.not_isPlanarArc_univ_fin_three_rat`.

## References

* Bikramaditya Sahu, *A characterization of the planes meeting a hyperbolic quadric of
  $\PG(3,q)$ in a conic*, arXiv:2102.03813 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Projectivization

/-! ### 1. Planar arcs, line-intersection characterizations, Bose's bound, and ovals -/

section PlanarArcDivisionRing

variable {K L V W : Type*} [DivisionRing K] [DivisionRing L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]

/-- A subset `S ⊆ ℙ K V` is a *planar arc* if no three pairwise distinct points of `S` are
collinear (formulated via `joinLine` so that it is sound on both finite and infinite sets). -/
def IsPlanarArc (S : Set (ℙ K V)) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃p₃⦄, p₃ ∈ S →
    p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₃ ∉ joinLine p₁ p₂

/-- Definitional unfolding of `Projectivization.IsPlanarArc`. -/
theorem isPlanarArc_def (S : Set (ℙ K V)) :
    IsPlanarArc S =
      (∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃p₃⦄, p₃ ∈ S →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₃ ∉ joinLine p₁ p₂) := rfl

@[simp, grind =] theorem isPlanarArc_iff {S : Set (ℙ K V)} :
    IsPlanarArc S ↔
      ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → ∀ ⦃p₃⦄, p₃ ∈ S →
        p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ → p₃ ∉ joinLine p₁ p₂ := Iff.rfl

/-- Every subset of a planar arc is a planar arc. -/
theorem IsPlanarArc.mono {S T : Set (ℙ K V)} (hT : IsPlanarArc T) (hST : S ⊆ T) :
    IsPlanarArc S :=
  fun _ hp₁ _ hp₂ _ hp₃ h₁₂ h₁₃ h₂₃ ↦ hT (hST hp₁) (hST hp₂) (hST hp₃) h₁₂ h₁₃ h₂₃

/-- The empty set in `ℙ K V` is a planar arc. -/
theorem isPlanarArc_empty : IsPlanarArc (∅ : Set (ℙ K V)) := fun _ hp₁ ↦ hp₁.elim

/-- Every singleton `{p} ⊆ ℙ K V` is a planar arc. -/
theorem isPlanarArc_singleton (p : ℙ K V) : IsPlanarArc ({p} : Set (ℙ K V)) :=
  fun _ hp₁ _ hp₂ _ _ h₁₂ ↦ (h₁₂ (hp₁.trans hp₂.symm)).elim

/-- Every pair `{p, q} ⊆ ℙ K V` is a planar arc. -/
theorem isPlanarArc_pair (p q : ℙ K V) : IsPlanarArc ({p, q} : Set (ℙ K V)) := by
  intro p₁ hp₁ p₂ hp₂ p₃ hp₃ h₁₂ h₁₃ h₂₃ _
  rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;> rcases hp₃ with rfl | rfl
  all_goals first | exact h₁₂ rfl | exact h₁₃ rfl | exact h₂₃ rfl

private lemma mem_joinLine_semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {p₁ p₂ p₃ : ℙ K V}
    (h : p₃ ∈ joinLine p₁ p₂) :
    semilinearMapEquiv e p₃ ∈ joinLine (semilinearMapEquiv e p₁) (semilinearMapEquiv e p₂) := by
  have hle : Subspace.map e.toLinearMap e.injective (joinLine p₁ p₂) ≤
      joinLine (semilinearMapEquiv e p₁) (semilinearMapEquiv e p₂) := by
    rw [Subspace.map_le_iff_le_comap, joinLine_le_iff, Subspace.mem_comap_iff,
      Subspace.mem_comap_iff, ← semilinearMapEquiv_apply, ← semilinearMapEquiv_apply]
    exact ⟨mem_joinLine_left _ _, mem_joinLine_right _ _⟩
  exact hle ((Subspace.mem_map_iff _ _ _).mpr ⟨p₃, h, rfl⟩)

private lemma mem_joinLine_semilinearMapEquiv_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) (p₁ p₂ p₃ : ℙ K V) :
    semilinearMapEquiv e p₃ ∈ joinLine (semilinearMapEquiv e p₁) (semilinearMapEquiv e p₂) ↔
      p₃ ∈ joinLine p₁ p₂ := by
  refine ⟨fun h ↦ ?_, mem_joinLine_semilinearMapEquiv e⟩
  have h' := mem_joinLine_semilinearMapEquiv e.symm h
  have hret (p : ℙ K V) : semilinearMapEquiv e.symm (semilinearMapEquiv e p) = p :=
    (semilinearMapEquiv e).symm_apply_apply p
  rwa [hret p₁, hret p₂, hret p₃] at h'

/-- Semilinear projective equivalences preserve `IsPlanarArc`. -/
theorem IsPlanarArc.image_semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {S : Set (ℙ K V)}
    (hS : IsPlanarArc S) : IsPlanarArc (semilinearMapEquiv e '' S) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨p₃, hp₃, rfl⟩ h₁₂ h₁₃ h₂₃ hmem
  exact hS hp₁ hp₂ hp₃ (fun h ↦ h₁₂ (congrArg _ h)) (fun h ↦ h₁₃ (congrArg _ h))
    (fun h ↦ h₂₃ (congrArg _ h)) ((mem_joinLine_semilinearMapEquiv_iff e p₁ p₂ p₃).mp hmem)

/-- Semilinear projective equivalences preserve and reflect `IsPlanarArc`. -/
theorem isPlanarArc_image_semilinearMapEquiv_iff {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) {S : Set (ℙ K V)} :
    IsPlanarArc (semilinearMapEquiv e '' S) ↔ IsPlanarArc S := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_semilinearMapEquiv e⟩
  have h' := h.image_semilinearMapEquiv e.symm
  have himg : semilinearMapEquiv e.symm '' (semilinearMapEquiv e '' S) = S := by
    rw [← Set.image_comp, show (semilinearMapEquiv e.symm ∘ semilinearMapEquiv e) = id from
      funext fun p ↦ (semilinearMapEquiv e).symm_apply_apply p, Set.image_id]
  rwa [himg] at h'

/-- Linear projective equivalences preserve and reflect `IsPlanarArc`. -/
theorem isPlanarArc_image_mapEquiv_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (e : V ≃ₗ[K] V') {S : Set (ℙ K V)} :
    IsPlanarArc (mapEquiv e '' S) ↔ IsPlanarArc S :=
  isPlanarArc_image_semilinearMapEquiv_iff e

private lemma mem_joinLine_map_iff {V' : Type*} [AddCommGroup V'] [Module K V']
    (f : V →ₗ[K] V') (hf : Function.Injective f) (p₁ p₂ p₃ : ℙ K V) :
    map f hf p₃ ∈ joinLine (map f hf p₁) (map f hf p₂) ↔ p₃ ∈ joinLine p₁ p₂ := by
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  induction p₃ using ind with | h v₃ hv₃ =>
  rw [map_mk, map_mk, map_mk, ← Subspace.mem_submodule_iff _ (map_zero f ▸ hf.ne hv₃),
    ← Subspace.mem_submodule_iff _ hv₃, submodule_joinLine, submodule_joinLine,
    submodule_mk, submodule_mk, submodule_mk, submodule_mk]
  constructor
  · intro h; obtain ⟨u₁, hu₁, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    have hv₃_eq : a • v₁ + b • v₂ = v₃ := hf (by simpa [map_add, map_smul] using hsum)
    rw [← hv₃_eq]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v₁))
      (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self v₂))
  · intro h; obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    rw [map_add, map_smul, map_smul]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self (f v₁)))
      (Submodule.smul_mem _ b (Submodule.mem_span_singleton_self (f v₂)))

/-- Subspace restriction invariance: for `P : Subspace K V` and `S₀ : Set (ℙ K P.submodule)`, the
image of `S₀` in `ℙ K V` under `Projectivization.map P.submodule.subtype _` is a planar arc if and
only if `S₀` is a planar arc in `ℙ K P.submodule`. -/
theorem isPlanarArc_image_subtype_iff (P : Subspace K V) (S₀ : Set (ℙ K P.submodule)) :
    IsPlanarArc (map P.submodule.subtype P.submodule.subtype_injective '' S₀) ↔ IsPlanarArc S₀ := by
  have hinj := map_injective P.submodule.subtype P.submodule.subtype_injective
  refine ⟨fun h p₁ hp₁ p₂ hp₂ p₃ hp₃ h₁₂ h₁₃ h₂₃ hmem ↦ ?_, fun h ↦ ?_⟩
  · exact h ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩ ⟨p₃, hp₃, rfl⟩ (hinj.ne h₁₂) (hinj.ne h₁₃)
      (hinj.ne h₂₃) ((mem_joinLine_map_iff _ _ p₁ p₂ p₃).mpr hmem)
  · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ _ ⟨p₃, hp₃, rfl⟩ h₁₂ h₁₃ h₂₃ hmem
    exact h hp₁ hp₂ hp₃ (fun heq ↦ h₁₂ (congrArg _ heq)) (fun heq ↦ h₁₃ (congrArg _ heq))
      (fun heq ↦ h₂₃ (congrArg _ heq)) ((mem_joinLine_map_iff _ _ p₁ p₂ p₃).mp hmem)

/-- Equivalence with `Subspace.equivProjectivizationSubmodule`: for `S ⊆ P`, `S` is a planar arc
in `ℙ K V` if and only if its pullback along `Subspace.equivProjectivizationSubmodule P` is a
planar arc in `ℙ K P.submodule`. -/
theorem isPlanarArc_preimage_equivProjectivizationSubmodule_iff (P : Subspace K V)
    {S : Set (ℙ K V)} (hSP : S ⊆ P) :
    IsPlanarArc
        ((fun q : ℙ K P.submodule ↦ (Subspace.equivProjectivizationSubmodule P q : ℙ K V)) ⁻¹' S) ↔
      IsPlanarArc S := by
  have himg : map P.submodule.subtype P.submodule.subtype_injective ''
      ((fun q : ℙ K P.submodule ↦
          (Subspace.equivProjectivizationSubmodule P q : ℙ K V)) ⁻¹' S) = S := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, Subspace.coe_equivProjectivizationSubmodule_apply]
    exact ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq, fun hpS ↦
      ⟨(Subspace.equivProjectivizationSubmodule P).symm ⟨p, hSP hpS⟩, by simpa using hpS,
        Subspace.map_subtype_equivProjectivizationSubmodule_symm P ⟨p, hSP hpS⟩⟩⟩
  rw [← isPlanarArc_image_subtype_iff P, himg]

/-- **Line-intersection characterization of planar arcs** over an arbitrary division ring `K`:
`S ⊆ ℙ K V` is a planar arc if and only if every projective line `L : Subspace K V`
(`Module.finrank K L.submodule = 2`) meets `S` in at most two points. -/
theorem isPlanarArc_iff_forall_line_three_eq {S : Set (ℙ K V)} :
    IsPlanarArc S ↔
      ∀ L : Subspace K V, Module.finrank K L.submodule = 2 →
        ∀ ⦃p₁ p₂ p₃⦄, p₁ ∈ (L : Set (ℙ K V)) ∩ S → p₂ ∈ (L : Set (ℙ K V)) ∩ S →
          p₃ ∈ (L : Set (ℙ K V)) ∩ S → p₁ = p₂ ∨ p₁ = p₃ ∨ p₂ = p₃ := by
  refine ⟨fun hS L hL p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ ?_, fun h p₁ hp₁ p₂ hp₂ p₃ hp₃ h₁₂ h₁₃ h₂₃ hmem ↦ ?_⟩
  · by_contra! hne; rcases hne with ⟨h₁₂, h₁₃, h₂₃⟩
    have hL_eq := eq_joinLine_of_mem_linePencil ⟨hp₁.1, hL⟩ hp₂.1 h₁₂.symm
    exact hS hp₁.2 hp₂.2 hp₃.2 h₁₂ h₁₃ h₂₃ (hL_eq ▸ hp₃.1)
  · have hdim := finrank_submodule_joinLine_eq_two_iff.mpr h₁₂
    rcases h (joinLine p₁ p₂) hdim ⟨mem_joinLine_left _ _, hp₁⟩ ⟨mem_joinLine_right _ _, hp₂⟩
      ⟨hmem, hp₃⟩ with rfl | rfl | rfl
    · exact h₁₂ rfl
    · exact h₁₃ rfl
    · exact h₂₃ rfl

/-- When `S` is finite, `IsPlanarArc S` holds if and only if every projective line meets `S` in at
most `2` points (`Set.ncard ≤ 2`). -/
theorem isPlanarArc_iff_forall_line_ncard_le_two_of_finite {S : Set (ℙ K V)} (hS : S.Finite) :
    IsPlanarArc S ↔
      ∀ L : Subspace K V, Module.finrank K L.submodule = 2 →
        ((L : Set (ℙ K V)) ∩ S).ncard ≤ 2 := by
  rw [isPlanarArc_iff_forall_line_three_eq]
  refine ⟨fun h L hL ↦ ?_, fun h L hL p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ ?_⟩
  · by_contra! hgt
    obtain ⟨A, hAsub, hAcard⟩ := Set.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    have hAfin : A.Finite := hS.subset (hAsub.trans Set.inter_subset_right)
    obtain ⟨p₁, B, hp₁B, rfl, hBcard⟩ := (Set.ncard_eq_succ hAfin).mp hAcard
    obtain ⟨p₂, C, hp₂C, rfl, hCcard⟩ :=
      (Set.ncard_eq_succ (hAfin.subset (Set.subset_insert p₁ B))).mp hBcard
    obtain ⟨p₃, rfl⟩ := Set.ncard_eq_one.mp hCcard
    have hp₁_mem := hAsub (Set.mem_insert p₁ _)
    have hp₂_mem := hAsub (Set.mem_insert_of_mem p₁ (Set.mem_insert p₂ _))
    have hp₃_mem := hAsub
      (Set.mem_insert_of_mem p₁ (Set.mem_insert_of_mem p₂ (Set.mem_singleton p₃)))
    rcases h L hL hp₁_mem hp₂_mem hp₃_mem with rfl | rfl | rfl
    · exact hp₁B (by simp)
    · exact hp₁B (by simp)
    · exact hp₂C (by simp)
  · by_contra! hne; rcases hne with ⟨h₁₂, h₁₃, h₂₃⟩
    have hsub : ({p₁, p₂, p₃} : Set (ℙ K V)) ⊆ (L : Set (ℙ K V)) ∩ S := by
      rintro x (rfl | rfl | rfl) <;> assumption
    have hcard3 : ({p₁, p₂, p₃} : Set (ℙ K V)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]),
        Set.ncard_insert_of_notMem (by simp [h₂₃]), Set.ncard_singleton]
    have hle := Set.ncard_le_ncard hsub (hS.subset Set.inter_subset_right)
    have h2 := h L hL; omega

/-- Over a finite division ring `K` and finite-dimensional space `V`, `IsPlanarArc S` holds if and
only if every projective line meets `S` in at most `2` points. -/
theorem isPlanarArc_iff_forall_line_ncard_le_two [Finite K] [FiniteDimensional K V]
    {S : Set (ℙ K V)} :
    IsPlanarArc S ↔
      ∀ L : Subspace K V, Module.finrank K L.submodule = 2 →
        ((L : Set (ℙ K V)) ∩ S).ncard ≤ 2 := by
  have : Finite V := Module.finite_of_finite K
  exact isPlanarArc_iff_forall_line_ncard_le_two_of_finite (Set.toFinite S)

end PlanarArcDivisionRing

section BoseBound

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- In a finite projective plane (`Module.finrank F V = 3`), there are `Nat.card F + 1` projective
lines passing through any point `p : ℙ F V`. -/
theorem ncard_linePencil_plane_eq (hV : Module.finrank F V = 3) (p : ℙ F V) :
    (linePencil p).ncard = Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  rw [ncard_linePencil, hV, show 3 - 1 = 2 by rfl, qSum_succ, qSum_one, pow_one, add_comm]

/-- **Line-by-line secant bound in a finite projective plane**: if `Module.finrank F V = 3` and
every projective line `L` (`Module.finrank F L.submodule = 2`) meets `S` in at most `2` points,
then `S.ncard ≤ Nat.card F + 2`. -/
theorem ncard_le_card_add_two_of_forall_line_le_two (hV : Module.finrank F V = 3)
    {S : Set (ℙ F V)}
    (hlines : ∀ L : Subspace F V, Module.finrank F L.submodule = 2 →
      ((L : Set (ℙ F V)) ∩ S).ncard ≤ 2) :
    S.ncard ≤ Nat.card F + 2 := by
  classical
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite F
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    let Pf : Finset (Subspace F V) := (Set.toFinite (linePencil p)).toFinset
    let f (L : Subspace F V) : Finset (ℙ F V) :=
      (Set.toFinite (((L : Set (ℙ F V)) ∩ S) \ {p})).toFinset
    have hdisj : (Pf : Set (Subspace F V)).PairwiseDisjoint f := fun L₁ hL₁ L₂ hL₂ hne ↦ by
      change Disjoint (f L₁) (f L₂); rw [Finset.disjoint_left]; intro x hx₁ hx₂
      have h1 := (Set.Finite.mem_toFinset _).mp hx₁
      have h2 := (Set.Finite.mem_toFinset _).mp hx₂
      exact Set.disjoint_left.mp (linePencil_pairwiseDisjoint p
        ((Set.Finite.mem_toFinset _).mp hL₁) ((Set.Finite.mem_toFinset _).mp hL₂) hne)
        ⟨h1.1.1, h1.2⟩ ⟨h2.1.1, h2.2⟩
    have hbiUnion : Pf.biUnion f = (Set.toFinite (S \ {p})).toFinset := by
      ext x; simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_sdiff,
        Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff, Pf, f]
      exact ⟨fun ⟨_, _, ⟨_, hxS⟩, hxp⟩ ↦ ⟨hxS, hxp⟩, fun ⟨hxS, hxp⟩ ↦
        ⟨joinLine p x, joinLine_mem_linePencil hxp, ⟨mem_joinLine_right p x, hxS⟩, hxp⟩⟩
    have hle_one (L : Subspace F V) (hL : L ∈ Pf) : (f L).card ≤ 1 := by
      have hLp : L ∈ linePencil p := (Set.Finite.mem_toFinset _).mp hL
      rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      change (((L : Set (ℙ F V)) ∩ S) \ {p}).ncard ≤ 1
      have hpLS : ({p} : Set (ℙ F V)) ⊆ (L : Set (ℙ F V)) ∩ S :=
        Set.singleton_subset_iff.mpr ⟨hLp.1, hp⟩
      rw [Set.ncard_sdiff hpLS (Set.toFinite _), Set.ncard_singleton]
      have h2 := hlines L hLp.2; omega
    have hcard_diff : (S \ {p}).ncard ≤ Nat.card F + 1 := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _), ← hbiUnion, Finset.card_biUnion hdisj]
      calc ∑ L ∈ Pf, (f L).card ≤ ∑ _L ∈ Pf, 1 := Finset.sum_le_sum hle_one
        _ = Pf.card := by simp
        _ = (linePencil p).ncard := (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
        _ = Nat.card F + 1 := ncard_linePencil_plane_eq hV p
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hp) (Set.toFinite _),
      Set.ncard_singleton] at hcard_diff; omega
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Set.ncard_empty]; omega

/-- **Bose's planar arc bound** (ambient form): in a finite projective plane `ℙ F V`
(`Module.finrank F V = 3`), every planar arc `S` has cardinality at most `Nat.card F + 2`. -/
theorem IsPlanarArc.ncard_le_card_add_two (hV : Module.finrank F V = 3)
    {S : Set (ℙ F V)} (hS : IsPlanarArc S) : S.ncard ≤ Nat.card F + 2 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  exact ncard_le_card_add_two_of_forall_line_le_two hV
    (isPlanarArc_iff_forall_line_ncard_le_two.mp hS)

/-- **Subspace secant bound** (embedded projective plane): if `P : Subspace F V` is a projective
plane (`Module.finrank F P.submodule = 3`), `S ⊆ P`, and every projective line `L ≤ P`
(`Module.finrank F L.submodule = 2`) meets `S` in at most `2` points, then
`S.ncard ≤ Nat.card F + 2`. -/
theorem ncard_le_card_add_two_of_subset_of_forall_line_le_two
    {P : Subspace F V} (hP : Module.finrank F P.submodule = 3) {S : Set (ℙ F V)} (hSP : S ⊆ P)
    (hlines : ∀ L : Subspace F V, L ≤ P → Module.finrank F L.submodule = 2 →
      ((L : Set (ℙ F V)) ∩ S).ncard ≤ 2) : S.ncard ≤ Nat.card F + 2 := by
  let ι := map P.submodule.subtype P.submodule.subtype_injective
  have hι_inj := map_injective P.submodule.subtype P.submodule.subtype_injective
  let S₀ : Set (ℙ F P.submodule) := ι ⁻¹' S
  have himg : ι '' S₀ = S := by
    ext p; simp only [Set.mem_image, S₀, Set.mem_preimage]
    exact ⟨fun ⟨_, hq, hqp⟩ ↦ hqp ▸ hq, fun hpS ↦
      ⟨(Subspace.equivProjectivizationSubmodule P).symm ⟨p, hSP hpS⟩, by simpa [ι] using hpS,
        Subspace.map_subtype_equivProjectivizationSubmodule_symm P ⟨p, hSP hpS⟩⟩⟩
  rw [← himg, Set.ncard_image_of_injective S₀ hι_inj]
  refine ncard_le_card_add_two_of_forall_line_le_two hP fun L₀ hL₀ ↦ ?_
  let L : Subspace F V := Subspace.map P.submodule.subtype P.submodule.subtype_injective L₀
  have hLP : L ≤ P := fun x hx ↦ by
    obtain ⟨q, _, rfl⟩ := (Subspace.mem_map_iff _ _ _).mp hx
    rw [← Subspace.coe_equivProjectivizationSubmodule_apply]
    exact (Subspace.equivProjectivizationSubmodule P q).property
  have hLdim : Module.finrank F L.submodule = 2 := by
    rw [Subspace.submodule_map, Submodule.finrank_map_subtype_eq, hL₀]
  have hinter : ι '' ((L₀ : Set (ℙ F P.submodule)) ∩ S₀) = (L : Set (ℙ F V)) ∩ S := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe, S₀, Set.mem_preimage]
    constructor
    · rintro ⟨q, ⟨hqL₀, hqS⟩, rfl⟩
      exact ⟨(Subspace.mem_map_iff _ _ _).mpr ⟨q, hqL₀, rfl⟩, hqS⟩
    · rintro ⟨hxL, hxS⟩
      obtain ⟨q, hqL₀, rfl⟩ := (Subspace.mem_map_iff _ _ _).mp hxL
      exact ⟨q, ⟨hqL₀, hxS⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ hι_inj, hinter]
  exact hlines L hLP hLdim

/-- **Bose's planar arc bound in a projective plane subspace**: if `P : Subspace F V` satisfies
`Module.finrank F P.submodule = 3`, `S ⊆ P`, and `IsPlanarArc S`, then
`S.ncard ≤ Nat.card F + 2`. -/
theorem IsPlanarArc.ncard_le_card_add_two_of_subset
    {P : Subspace F V} (hP : Module.finrank F P.submodule = 3)
    {S : Set (ℙ F V)} (hSP : S ⊆ P) (hS : IsPlanarArc S) : S.ncard ≤ Nat.card F + 2 := by
  have : FiniteDimensional F P.submodule := Module.finite_of_finrank_eq_succ hP
  have : Finite P.submodule := Module.finite_of_finite F
  have hPfin : (P : Set (ℙ F V)).Finite := by
    have : Finite P := Finite.of_equiv _ (Subspace.equivProjectivizationSubmodule P)
    exact Set.toFinite (P : Set (ℙ F V))
  exact ncard_le_card_add_two_of_subset_of_forall_line_le_two hP hSP fun L _ hL ↦
    (isPlanarArc_iff_forall_line_ncard_le_two_of_finite (hPfin.subset hSP)).mp hS L hL

end BoseBound

section PlanarOvalDefs

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- A subset `O ⊆ ℙ F V` of an ambient projective plane is an *oval* if `F` is finite,
`Module.finrank F V = 3`, `O` is a planar arc, and `O.ncard = Nat.card F + 1`. -/
def IsOval (O : Set (ℙ F V)) : Prop :=
  Finite F ∧ Module.finrank F V = 3 ∧ IsPlanarArc O ∧ O.ncard = Nat.card F + 1

/-- Definitional unfolding of `Projectivization.IsOval`. -/
theorem isOval_def (O : Set (ℙ F V)) :
    IsOval O =
      (Finite F ∧ Module.finrank F V = 3 ∧ IsPlanarArc O ∧ O.ncard = Nat.card F + 1) := rfl

@[simp, grind =] theorem isOval_iff {O : Set (ℙ F V)} :
    IsOval O ↔
      Finite F ∧ Module.finrank F V = 3 ∧ IsPlanarArc O ∧ O.ncard = Nat.card F + 1 := Iff.rfl

/-- A subset `O ⊆ ℙ F V` is a *planar oval* in a projective subspace `P : Subspace F V` if `F` is
finite, `P` is a projective plane (`Module.finrank F P.submodule = 3`), `O ⊆ P`, `O` is a planar
arc, and `O.ncard = Nat.card F + 1`. -/
def IsPlanarOval (P : Subspace F V) (O : Set (ℙ F V)) : Prop :=
  Finite F ∧ Module.finrank F P.submodule = 3 ∧ O ⊆ P ∧ IsPlanarArc O ∧ O.ncard = Nat.card F + 1

/-- Definitional unfolding of `Projectivization.IsPlanarOval`. -/
theorem isPlanarOval_def (P : Subspace F V) (O : Set (ℙ F V)) :
    IsPlanarOval P O =
      (Finite F ∧ Module.finrank F P.submodule = 3 ∧ O ⊆ P ∧ IsPlanarArc O ∧
        O.ncard = Nat.card F + 1) := rfl

@[simp, grind =] theorem isPlanarOval_iff {P : Subspace F V} {O : Set (ℙ F V)} :
    IsPlanarOval P O ↔
      Finite F ∧ Module.finrank F P.submodule = 3 ∧ O ⊆ P ∧ IsPlanarArc O ∧
        O.ncard = Nat.card F + 1 :=
  Iff.rfl

/-- In the top subspace `⊤`, `IsPlanarOval ⊤ O` coincides with `IsOval O`. -/
theorem isPlanarOval_top_iff {O : Set (ℙ F V)} :
    IsPlanarOval ⊤ O ↔ IsOval O := by
  have htop : Module.finrank F (⊤ : Subspace F V).submodule = Module.finrank F V := by
    rw [Subspace.submodule.map_top, finrank_top]
  rw [isPlanarOval_iff, isOval_iff, Subspace.coe_top, htop]; simp

end PlanarOvalDefs

/-! ### 2. Characteristic-free nondegenerate ternary quadratic forms & irreducible planar conics -/

section IrreducibleConicDefs

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A subset `C ⊆ ℙ K V` is an *irreducible conic* in a projective plane `P : Subspace K V`
(`Module.finrank K P.submodule = 3`) if `C` is the image in `ℙ K V` of `projectiveQuadric Q` for
some nondegenerate quadratic form `Q : QuadraticForm K P.submodule`. -/
def IsIrreducibleConicInPlane (P : Subspace K V) (C : Set (ℙ K V)) : Prop :=
  Module.finrank K P.submodule = 3 ∧
    ∃ Q : QuadraticForm K P.submodule,
      Q.Nondegenerate ∧
        C = map P.submodule.subtype P.submodule.subtype_injective '' projectiveQuadric Q

/-- Definitional unfolding of `Projectivization.IsIrreducibleConicInPlane`. -/
theorem isIrreducibleConicInPlane_def (P : Subspace K V) (C : Set (ℙ K V)) :
    IsIrreducibleConicInPlane P C =
      (Module.finrank K P.submodule = 3 ∧ ∃ Q : QuadraticForm K P.submodule, Q.Nondegenerate ∧
        C = map P.submodule.subtype P.submodule.subtype_injective '' projectiveQuadric Q) := rfl

@[simp, grind =] theorem isIrreducibleConicInPlane_iff {P : Subspace K V} {C : Set (ℙ K V)} :
    IsIrreducibleConicInPlane P C ↔
      Module.finrank K P.submodule = 3 ∧ ∃ Q : QuadraticForm K P.submodule, Q.Nondegenerate ∧
        C = map P.submodule.subtype P.submodule.subtype_injective '' projectiveQuadric Q := Iff.rfl

/-- Every irreducible conic in `P` is contained in `P`. -/
theorem IsIrreducibleConicInPlane.subset {P : Subspace K V} {C : Set (ℙ K V)}
    (hC : IsIrreducibleConicInPlane P C) : C ⊆ P := by
  rcases hC with ⟨_, _, _, rfl⟩; rintro _ ⟨q, _, rfl⟩
  rw [← Subspace.coe_equivProjectivizationSubmodule_apply]
  exact (Subspace.equivProjectivizationSubmodule P q).property

/-- A projective plane `P : Subspace K V` cuts a quadratic form `Q : QuadraticForm K V` in an
*irreducible conic section* if `Module.finrank K P.submodule = 3` and `Q.restrict P.submodule` is
nondegenerate. -/
def IsQuadricIrreducibleConicSection (Q : QuadraticForm K V) (P : Subspace K V) : Prop :=
  Module.finrank K P.submodule = 3 ∧ (Q.restrict P.submodule).Nondegenerate

/-- Definitional unfolding of `Projectivization.IsQuadricIrreducibleConicSection`. -/
theorem isQuadricIrreducibleConicSection_def (Q : QuadraticForm K V) (P : Subspace K V) :
    IsQuadricIrreducibleConicSection Q P =
      (Module.finrank K P.submodule = 3 ∧ (Q.restrict P.submodule).Nondegenerate) := rfl

@[simp, grind =] theorem isQuadricIrreducibleConicSection_iff {Q : QuadraticForm K V}
    {P : Subspace K V} :
    IsQuadricIrreducibleConicSection Q P ↔
      Module.finrank K P.submodule = 3 ∧ (Q.restrict P.submodule).Nondegenerate := Iff.rfl

/-- The image of `projectiveQuadric (Q.restrict P.submodule)` under the subtype map into `ℙ K V`
coincides with `(P : Set (ℙ K V)) ∩ projectiveQuadric Q`. -/
theorem image_subtype_projectiveQuadric_restrict (Q : QuadraticForm K V) (P : Subspace K V) :
    map P.submodule.subtype P.submodule.subtype_injective ''
        projectiveQuadric (Q.restrict P.submodule) =
      (P : Set (ℙ K V)) ∩ projectiveQuadric Q := by
  ext p; simp only [Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe]
  constructor
  · rintro ⟨q, hq, rfl⟩; induction q using ind with | h v hv =>
    have hv0 : (v : V) ≠ 0 := fun h ↦ hv (Subtype.ext h)
    have hQv : Q v.val = 0 := by
      simpa [QuadraticMap.restrict_apply] using (mk_mem_projectiveQuadric_iff hv).mp hq
    exact ⟨(Subspace.mem_submodule_iff P hv0).mp v.property,
        (mk_mem_projectiveQuadric_iff hv0).mpr hQv⟩
  · rintro ⟨hpP, hpQ⟩; induction p using ind with | h v hv =>
    have hvP : v ∈ P.submodule := (Subspace.mem_submodule_iff P hv).mpr hpP
    have hv' : (⟨v, hvP⟩ : P.submodule) ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
    exact ⟨mk K ⟨v, hvP⟩ hv',
      (mk_mem_projectiveQuadric_iff hv').mpr ((mk_mem_projectiveQuadric_iff hv).mp hpQ), rfl⟩

/-- Every irreducible conic section of `projectiveQuadric Q` by a plane `P` is an irreducible
conic in `P`. -/
theorem IsQuadricIrreducibleConicSection.isIrreducibleConicInPlane {Q : QuadraticForm K V}
    {P : Subspace K V} (h : IsQuadricIrreducibleConicSection Q P) :
    IsIrreducibleConicInPlane P ((P : Set (ℙ K V)) ∩ projectiveQuadric Q) :=
  ⟨h.1, Q.restrict P.submodule, h.2, (image_subtype_projectiveQuadric_restrict Q P).symm⟩

end IrreducibleConicDefs

/-! ### 3. Conic properties & exact oval characterization over finite fields -/

section ConicArcProperties

variable {K W V : Type*} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]

/-- **Collinear 3-point vanishing on projective quadrics**: over any field `K`, if a projective
line `L : Subspace K W` (`Module.finrank K L.submodule = 2`) contains three pairwise distinct
points of `projectiveQuadric Q`, then `(L : Set (ℙ K W)) ⊆ projectiveQuadric Q`. -/
theorem line_subset_projectiveQuadric_of_three_mem {Q : QuadraticForm K W}
    {L : Subspace K W} (hL : Module.finrank K L.submodule = 2)
    {p₁ p₂ p₃ : ℙ K W} (hp₁L : p₁ ∈ L) (hp₂L : p₂ ∈ L) (hp₃L : p₃ ∈ L)
    (hp₁Q : p₁ ∈ projectiveQuadric Q) (hp₂Q : p₂ ∈ projectiveQuadric Q)
    (hp₃Q : p₃ ∈ projectiveQuadric Q) (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₂₃ : p₂ ≠ p₃) :
    (L : Set (ℙ K W)) ⊆ projectiveQuadric Q := by
  have hLeq : L = joinLine p₁ p₂ := eq_joinLine_of_mem_linePencil ⟨hp₁L, hL⟩ hp₂L h₁₂.symm
  rw [hLeq, joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hp₁Q hp₂Q]
  have hp₃_join : p₃ ∈ joinLine p₁ p₂ := hLeq ▸ hp₃L
  induction p₁ using ind with | h v₁ hv₁ =>
  induction p₂ using ind with | h v₂ hv₂ =>
  induction p₃ using ind with | h v₃ hv₃ =>
  have hQv₁ : Q v₁ = 0 := (mk_mem_projectiveQuadric_iff hv₁).mp hp₁Q
  have hQv₂ : Q v₂ = 0 := (mk_mem_projectiveQuadric_iff hv₂).mp hp₂Q
  have hQv₃ : Q v₃ = 0 := (mk_mem_projectiveQuadric_iff hv₃).mp hp₃Q
  obtain ⟨u₁, hu₁, u₂, hu₂, hv₃_eq⟩ := Submodule.mem_sup.mp <| by
    simpa only [submodule_joinLine, submodule_mk] using
      (Subspace.mem_submodule_iff _ hv₃).mpr hp₃_join
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  have ha : a ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at hv₃_eq
    exact h₂₃ ((mk_eq_mk_iff' K _ _ hv₃ hv₂).mpr ⟨b, hv₃_eq⟩).symm
  have hb : b ≠ 0 := by
    rintro rfl; rw [zero_smul, add_zero] at hv₃_eq
    exact h₁₃ ((mk_eq_mk_iff' K _ _ hv₃ hv₁).mpr ⟨a, hv₃_eq⟩).symm
  have hpol_zero : a * (b * QuadraticMap.polar Q v₁ v₂) = 0 := by
    have hcalc := hv₃_eq ▸ hQv₃
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, QuadraticMap.map_smul,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hQv₁, hQv₂] at hcalc
    simpa [smul_eq_mul, mul_assoc] using hcalc
  rw [arePolarOrthogonal_mk_iff hv₁ hv₂]
  exact ((mul_eq_zero.mp hpol_zero).resolve_left ha |> mul_eq_zero.mp).resolve_left hb

/-- **No line in a nondegenerate ternary quadric (characteristic-free)**: over any field `K` (of
odd or even characteristic), if `Module.finrank K W = 3` and `Q : QuadraticForm K W` is
nondegenerate, then `projectiveQuadric Q` contains no projective line. -/
theorem not_line_subset_projectiveQuadric_of_nondegenerate_finrank_three
    (hW : Module.finrank K W = 3) {Q : QuadraticForm K W} (hQ : Q.Nondegenerate)
    (L : Subspace K W) (hL : Module.finrank K L.submodule = 2) :
    ¬ (L : Set (ℙ K W)) ⊆ projectiveQuadric Q := by
  have : FiniteDimensional K W := Module.finite_of_finrank_eq_succ hW
  intro hsub
  have htot : Q.IsTotallyIsotropic L.submodule :=
    QuadraticMap.isTotallyIsotropic_iff.mpr fun v hv ↦ by
      by_cases hv0 : v = 0
      · rw [hv0, map_zero]
      · exact (mk_mem_projectiveQuadric_iff hv0).mp
          (hsub ((Subspace.mem_submodule_iff L hv0).mp hv))
  obtain ⟨e₃, he₃⟩ : ∃ e₃ : W, e₃ ∉ L.submodule := by
    by_contra! hall
    have hdim := congrArg (fun U : Submodule K W ↦ Module.finrank K U)
      (eq_top_iff.mpr fun x _ ↦ hall x)
    rw [hL, finrank_top, hW] at hdim; omega
  have hsup : L.submodule ⊔ (K ∙ e₃) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [Submodule.finrank_sup_span_singleton he₃, hL, hW])
  let φ : L.submodule →ₗ[K] K := (Q.polarBilin e₃).comp L.submodule.subtype
  have hker_pos : 0 < Module.finrank K (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hle : Module.finrank K (LinearMap.range φ) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
    omega
  obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.ker φ) (by intro hb; rw [hb, finrank_bot] at hker_pos; omega)
  have hpol_e₃ : QuadraticMap.polar Q w₀.val e₃ = 0 := by
    rw [QuadraticMap.polar_comm]
    simpa [φ, QuadraticMap.polarBilin_apply_apply] using LinearMap.mem_ker.mp hw₀_ker
  have hpol_all (z : W) : QuadraticMap.polar Q w₀.val z = 0 := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [QuadraticMap.polar_add_right, htot.polar_eq_zero w₀.property hu,
      QuadraticMap.polar_smul_right, hpol_e₃, smul_zero, add_zero]
  have hrad : (w₀ : W) ∈ Q.radical := QuadraticMap.mem_radical_iff'.mpr
    ⟨htot.apply_eq_zero w₀.property, fun z ↦ by
      rw [QuadraticMap.map_add Q, htot.apply_eq_zero w₀.property, hpol_all z, zero_add, add_zero]⟩
  rw [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
  exact Subtype.coe_injective.ne hw₀_ne hrad

/-- Every nondegenerate ternary quadric (`Module.finrank K W = 3`, `Q.Nondegenerate`) is a planar
arc in `ℙ K W`, in arbitrary characteristic. -/
theorem isPlanarArc_projectiveQuadric_of_nondegenerate (hW : Module.finrank K W = 3)
    {Q : QuadraticForm K W} (hQ : Q.Nondegenerate) : IsPlanarArc (projectiveQuadric Q) :=
  fun p₁ hp₁ p₂ hp₂ _ hp₃ h₁₂ h₁₃ h₂₃ hmem ↦
    let hL := finrank_submodule_joinLine_eq_two_iff.mpr h₁₂
    not_line_subset_projectiveQuadric_of_nondegenerate_finrank_three hW hQ (joinLine p₁ p₂) hL
      (line_subset_projectiveQuadric_of_three_mem hL (mem_joinLine_left _ _)
        (mem_joinLine_right _ _) hmem hp₁ hp₂ hp₃ h₁₂ h₁₃ h₂₃)

/-- Every irreducible conic in a projective plane `P` is a planar arc. -/
theorem IsIrreducibleConicInPlane.isPlanarArc {P : Subspace K V} {C : Set (ℙ K V)}
    (hC : IsIrreducibleConicInPlane P C) : IsPlanarArc C := by
  rcases hC with ⟨hP, Q, hQ, rfl⟩
  exact (isPlanarArc_image_subtype_iff P _).mpr
    (isPlanarArc_projectiveQuadric_of_nondegenerate hP hQ)

private lemma exists_ternary_conic_basis_of_isotropic (hW : Module.finrank K W = 3)
    {Q : QuadraticForm K W} (hQ : Q.Nondegenerate) {u : W} (hu : u ≠ 0) (huQ : Q u = 0) :
    ∃ (b : Module.Basis (Fin 3) K W) (a : K),
      a ≠ 0 ∧ ∀ x : Fin 3 → K, Q (b.equivFun.symm x) = x 0 * x 2 + a * x 1 ^ 2 := by
  have : FiniteDimensional K W := Module.finite_of_finrank_eq_succ hW
  have hpol_u_ne : Q.polarBilin u ≠ 0 := fun h0 ↦ hu <| by
    have hrad : u ∈ Q.radical := QuadraticMap.mem_radical_iff'.mpr ⟨huQ, fun z ↦ by
      have h0z := LinearMap.congr_fun h0 z
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at h0z
      rw [QuadraticMap.map_add Q, huQ, h0z, zero_add, add_zero]⟩
    rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : W, QuadraticMap.polar Q u y₀ ≠ 0 := by
    by_contra! hall; exact hpol_u_ne (LinearMap.ext hall)
  let y : W := (QuadraticMap.polar Q u y₀)⁻¹ • y₀
  have hpol_uy : QuadraticMap.polar Q u y = 1 := by
    change QuadraticMap.polar Q u ((QuadraticMap.polar Q u y₀)⁻¹ • y₀) = 1
    rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hy₀]
  let v : W := y - Q y • u
  have hv_eq : v = y + -(Q y • u) := sub_eq_add_neg y (Q y • u)
  have hvQ : Q v = 0 := by
    rw [hv_eq, QuadraticMap.map_add Q, QuadraticMap.map_neg, QuadraticMap.map_smul Q (Q y) u,
      huQ, smul_zero, add_zero, QuadraticMap.polar_neg_right,
      QuadraticMap.polar_smul_right Q (Q y), QuadraticMap.polar_comm Q y u, hpol_uy,
      smul_eq_mul, mul_one, add_neg_cancel]
  have hpol_uv : QuadraticMap.polar Q u v = 1 := by
    rw [hv_eq, QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
      QuadraticMap.polar_smul_right Q (Q y), QuadraticMap.polar_self, huQ, smul_zero, smul_zero,
      neg_zero, add_zero, hpol_uy]
  let Φ : W →ₗ[K] K × K := LinearMap.prod (Q.polarBilin u) (Q.polarBilin v)
  have hΦ_surj : Function.Surjective Φ := fun ⟨c₁, c₂⟩ ↦ ⟨c₁ • v + c₂ • u, Prod.ext
    (by change QuadraticMap.polar Q u (c₁ • v + c₂ • u) = c₁
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_smul_right, QuadraticMap.polar_self, huQ, hpol_uv]; simp)
    (by change QuadraticMap.polar Q v (c₁ • v + c₂ • u) = c₂
        rw [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right,
          QuadraticMap.polar_smul_right, QuadraticMap.polar_self, hvQ,
          QuadraticMap.polar_comm Q v u, hpol_uv]; simp)⟩
  have hker_dim : Module.finrank K (LinearMap.ker Φ) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, hW] at hrk; omega
  obtain ⟨z, hz_ker, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.ker Φ) (by intro hb; rw [hb, finrank_bot] at hker_dim; omega)
  have hp_uz : QuadraticMap.polar Q u z = 0 := (Prod.mk.inj (LinearMap.mem_ker.mp hz_ker)).1
  have hp_vz : QuadraticMap.polar Q v z = 0 := (Prod.mk.inj (LinearMap.mem_ker.mp hz_ker)).2
  have hli : LinearIndependent K ![u, z, v] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : c 0 • u + c 1 • z + c 2 • v = 0 := by simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        huQ, hp_uz, hpol_uv] using congrArg (QuadraticMap.polar Q u) hsum
    have hc0 : c 0 = 0 := by
      simpa [QuadraticMap.polar_add_right, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
        hvQ, hp_vz, QuadraticMap.polar_comm Q v u, hpol_uv] using
        congrArg (QuadraticMap.polar Q v) hsum
    have hc1 : c 1 = 0 :=
      (smul_eq_zero.mp (by simpa [hc0, hc2] using hsum : c 1 • z = 0)).resolve_right hz_ne
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) K W :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hW])
  have hb0 : b 0 = u := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 0
  have hb1 : b 1 = z := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 1
  have hb2 : b 2 = v := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli _) 2
  have hQz_ne : Q z ≠ 0 := fun hQz0 ↦ hz_ne <| by
    have hpol_z (w : W) : QuadraticMap.polar Q z w = 0 := by
      have hw := (b.sum_repr w).symm; rw [Fin.sum_univ_three, hb0, hb1, hb2] at hw
      rw [hw, QuadraticMap.polar_add_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_smul_right,
        QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q z u, hp_uz,
        QuadraticMap.polar_self, hQz0, smul_zero, QuadraticMap.polar_comm Q z v, hp_vz]; simp
    have hrad : z ∈ Q.radical := QuadraticMap.mem_radical_iff'.mpr ⟨hQz0, fun w ↦ by
      rw [QuadraticMap.map_add Q, hQz0, hpol_z w, zero_add, add_zero]⟩
    rwa [hQ.radical_eq_bot, Submodule.mem_bot] at hrad
  refine ⟨b, Q z, hQz_ne, fun x ↦ ?_⟩
  have hsymm : b.equivFun.symm x = (x 0 • u + x 1 • z) + x 2 • v := by
    rw [b.equivFun_symm_apply, Fin.sum_univ_three, hb0, hb1, hb2]
  have hp01 : QuadraticMap.polar Q (x 0 • u) (x 1 • z) = 0 := by
    rw [QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, hp_uz, smul_zero, smul_zero]
  have hp012 : QuadraticMap.polar Q (x 0 • u + x 1 • z) (x 2 • v) = x 0 * x 2 := by
    rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right,
      QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_comm Q z v,
      hp_vz, hpol_uv]; simp [smul_eq_mul]
  rw [hsymm, QuadraticMap.map_add Q, QuadraticMap.map_add Q, hp01, hp012,
    QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul, huQ, hvQ]
  simp only [smul_eq_mul, mul_zero, add_zero, zero_add]; ring

end ConicArcProperties

section FiniteConicOval

variable {F W V : Type*} [Field F] [Finite F] [AddCommGroup W] [Module F W]
  [AddCommGroup V] [Module F V]

/-- Over a finite field `F`, every quadratic form `Q : QuadraticForm F W` on a `3`-dimensional
space `W` admits a nonzero isotropic vector (`u ≠ 0`, `Q u = 0`), by the Chevalley–Warning theorem
(total degree `≤ 2 < 3`). -/
theorem exists_ne_zero_isotropic_of_finrank_three (hW : Module.finrank F W = 3)
    (Q : QuadraticForm F W) : ∃ u : W, u ≠ 0 ∧ Q u = 0 := by
  classical
  have : FiniteDimensional F W := Module.finite_of_finrank_eq_succ hW
  have : Fintype F := Fintype.ofFinite F
  let b : Module.Basis (Fin 3) F W := Module.finBasisOfFinrankEq F W hW
  obtain ⟨B, hB⟩ := Q.exists_companion
  let f : MvPolynomial (Fin 3) F :=
    MvPolynomial.C (Q (b 0)) * MvPolynomial.X 0 ^ 2 +
      MvPolynomial.C (Q (b 1)) * MvPolynomial.X 1 ^ 2 +
      MvPolynomial.C (Q (b 2)) * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (B (b 0) (b 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
      MvPolynomial.C (B (b 0) (b 2)) * MvPolynomial.X 0 * MvPolynomial.X 2 +
      MvPolynomial.C (B (b 1) (b 2)) * MvPolynomial.X 1 * MvPolynomial.X 2
  have hf_eval (x : Fin 3 → F) : MvPolynomial.eval x f = Q (b.equivFun.symm x) := by
    have hsymm : b.equivFun.symm x = (x 0 • b 0 + x 1 • b 1) + x 2 • b 2 := by
      rw [b.equivFun_symm_apply, Fin.sum_univ_three]
    rw [hsymm, hB (x 0 • b 0 + x 1 • b 1) (x 2 • b 2), hB (x 0 • b 0) (x 1 • b 1),
      QuadraticMap.map_smul, QuadraticMap.map_smul, QuadraticMap.map_smul]
    simp only [f, map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have hf_deg : f.totalDegree < Fintype.card (Fin 3) := by
    rw [Fintype.card_fin]
    have hsq (c : F) (i : Fin 3) :
        (MvPolynomial.C c * (MvPolynomial.X i : MvPolynomial (Fin 3) F) ^ 2).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul _ _).trans <| by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    have hxy (c : F) (i j : Fin 3) :
        (MvPolynomial.C c * MvPolynomial.X i *
          (MvPolynomial.X j : MvPolynomial (Fin 3) F)).totalDegree ≤ 2 :=
      (MvPolynomial.totalDegree_mul (MvPolynomial.C c * MvPolynomial.X i)
          (MvPolynomial.X j)).trans <| by
        have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C c)
          (MvPolynomial.X i : MvPolynomial (Fin 3) F)
        rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X] at h1
        rw [MvPolynomial.totalDegree_X]; omega
    have hle : f.totalDegree ≤ 2 := by
      dsimp only [f]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hxy _ _ _))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hxy _ _ _))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hxy _ _ _))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hsq _ _))
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hsq _ _) (hsq _ _))
    omega
  rcases CharP.exists F with ⟨p, hp⟩
  have hp_prime : p.Prime := CharP.char_is_prime F p
  have hdvd := char_dvd_card_solutions p hf_deg
  let Sol := {x : Fin 3 → F // MvPolynomial.eval x f = 0}
  have hpos : 0 < Fintype.card Sol :=
    Fintype.card_pos_iff.mpr ⟨⟨0, by rw [hf_eval, map_zero, map_zero]⟩⟩
  have hge_two : 2 ≤ Fintype.card Sol := le_trans hp_prime.two_le (Nat.le_of_dvd hpos hdvd)
  obtain ⟨s₁, s₂, hs_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card Sol)
  by_cases hs₁ : s₁.val = 0
  · have hs₂0 : s₂.val ≠ 0 := fun h ↦ hs_ne (Subtype.ext (hs₁.trans h.symm))
    exact ⟨b.equivFun.symm s₂.val, map_zero b.equivFun.symm ▸ b.equivFun.symm.injective.ne hs₂0,
      (hf_eval s₂.val).symm.trans s₂.property⟩
  · exact ⟨b.equivFun.symm s₁.val, map_zero b.equivFun.symm ▸ b.equivFun.symm.injective.ne hs₁,
      (hf_eval s₁.val).symm.trans s₁.property⟩

/-- **Point count of a nondegenerate ternary quadric over a finite field**: in all characteristics
(both odd and `2`), if `Module.finrank F W = 3` and `Q : QuadraticForm F W` is nondegenerate, then
`(projectiveQuadric Q).ncard = Nat.card F + 1`. -/
theorem ncard_projectiveQuadric_of_nondegenerate_finrank_three (hW : Module.finrank F W = 3)
    {Q : QuadraticForm F W} (hQ : Q.Nondegenerate) :
    (projectiveQuadric Q).ncard = Nat.card F + 1 := by
  classical
  have : FiniteDimensional F W := Module.finite_of_finrank_eq_succ hW
  have : Finite W := Module.finite_of_finite F
  obtain ⟨u, hu, huQ⟩ := exists_ne_zero_isotropic_of_finrank_three hW Q
  obtain ⟨b, a, ha, hQrepr⟩ := exists_ternary_conic_basis_of_isotropic hW hQ hu huQ
  let Q₀ : QuadraticForm F (Fin 3 → F) := Q.comp b.equivFun.symm.toLinearMap
  have himg : mapEquiv b.equivFun.symm '' projectiveQuadric Q₀ = projectiveQuadric Q := by
    ext p; simp only [Set.mem_image]; refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨q, hq, rfl⟩; induction q using ind with | h x hx =>
      rw [mapEquiv_mk, mk_mem_projectiveQuadric_iff]; exact (mk_mem_projectiveQuadric_iff hx).mp hq
    · refine ⟨(mapEquiv b.equivFun.symm).symm p, ?_, (mapEquiv b.equivFun.symm).apply_symm_apply p⟩
      induction p using ind with | h w hw =>
      rw [mapEquiv_symm, mapEquiv_mk, mk_mem_projectiveQuadric_iff]
      change Q (b.equivFun.symm (b.equivFun w)) = 0
      rw [b.equivFun.symm_apply_apply]; exact (mk_mem_projectiveQuadric_iff hw).mp hp
  rw [← himg, Set.ncard_image_of_injective _ (mapEquiv b.equivFun.symm).injective]
  let param : Option F → ℙ F (Fin 3 → F)
    | none => mk F ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2))
    | some t => mk F ![1, t, -a * t ^ 2] (fun h ↦ one_ne_zero (congrFun h 0))
  have hparam_inj : Function.Injective param := fun o₁ o₂ h ↦ by
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some t =>
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
        have hc0 : c = 0 := by simpa using congrFun hc 0
        have h2 := congrFun hc 2; simp [hc0] at h2
    | some t₁ =>
      cases o₂ with
      | none =>
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
        have h0 := congrFun hc 0; simp at h0
      | some t₂ =>
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h
        have hc1 : c = 1 := by simpa using congrFun hc 0
        exact congrArg some (by simpa [hc1] using congrFun hc 1 : t₂ = t₁).symm
  have hrange : Set.range param = projectiveQuadric Q₀ := by
    ext p; simp only [Set.mem_range]; constructor
    · rintro ⟨_ | t, rfl⟩
      · rw [mk_mem_projectiveQuadric_iff, show Q₀ ![0, 0, 1] = _ from hQrepr _]; simp
      · rw [mk_mem_projectiveQuadric_iff, show Q₀ ![1, t, -a * t ^ 2] = _ from hQrepr _]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · intro hp; induction p using ind with | h x hx =>
      have hxQ : x 0 * x 2 + a * x 1 ^ 2 = 0 :=
        (hQrepr x).symm.trans ((mk_mem_projectiveQuadric_iff hx).mp hp)
      by_cases hx0 : x 0 = 0
      · have hx1 : x 1 = 0 :=
          sq_eq_zero_iff.mp ((mul_eq_zero.mp (by simpa [hx0] using hxQ)).resolve_left ha)
        have hx2 : x 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> simp [hx0, hx1, h2])
        refine ⟨none, ((mk_eq_mk_iff' F _ _ hx _).mpr ⟨x 2, ?_⟩).symm⟩
        ext i; fin_cases i <;> simp [hx0, hx1]
      · let t : F := x 1 / x 0
        have hx2_eq : x 0 * (-a * t ^ 2) = x 2 := by
          dsimp only [t]; field_simp [hx0]; linear_combination -hxQ
        refine ⟨some t, ((mk_eq_mk_iff' F _ _ hx _).mpr ⟨x 0, ?_⟩).symm⟩
        ext i; fin_cases i
        · simp
        · simp [t, mul_div_cancel₀ _ hx0]
        · exact hx2_eq
  rw [← hrange, Set.ncard_range_of_injective hparam_inj]
  have : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

/-- **Every irreducible conic in a finite projective plane is a planar oval** (in both odd and even
characteristic). -/
theorem IsIrreducibleConicInPlane.isPlanarOval {P : Subspace F V} {C : Set (ℙ F V)}
    (hC : IsIrreducibleConicInPlane P C) : IsPlanarOval P C := by
  refine ⟨‹Finite F›, hC.1, hC.subset, hC.isPlanarArc, ?_⟩
  rcases hC with ⟨hP, Q, hQ, rfl⟩
  rw [Set.ncard_image_of_injective _
    (map_injective P.submodule.subtype P.submodule.subtype_injective)]
  exact ncard_projectiveQuadric_of_nondegenerate_finrank_three hP hQ

private lemma rank_ker_polarBilin_le_one_of_radical_eq_bot [FiniteDimensional F W]
    {Q : QuadraticForm F W} (hrad : Q.radical = ⊥) : Module.rank F Q.polarBilin.ker ≤ 1 := by
  by_cases h2 : (2 : F) = 0
  · have : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    let σ : F ≃+* F := RingEquiv.ofBijective (frobenius F 2)
      ⟨CharTwo.sq_injective, Finite.surjective_of_injective CharTwo.sq_injective⟩
    let φ : Q.polarBilin.ker →ₗ[F] F :=
      { toFun := fun x ↦ σ.symm (Q x.val)
        map_add' := fun x y ↦ by
          have hx_ker := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) y.val
          rw [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at hx_ker
          change σ.symm (Q (x.val + y.val)) = σ.symm (Q x.val) + σ.symm (Q y.val)
          rw [QuadraticMap.map_add Q, hx_ker, add_zero, map_add]
        map_smul' := fun c x ↦ by
          change σ.symm (Q (c • x.val)) = c • σ.symm (Q x.val)
          have hc : σ.symm (c ^ 2) = c := σ.symm_apply_apply c
          rw [QuadraticMap.map_smul, smul_eq_mul, ← pow_two, map_mul, hc, smul_eq_mul] }
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun x hx ↦ by
      have hQx : Q x.val = 0 := by simpa [φ, σ.apply_symm_apply] using congrArg σ hx
      have hx_rad : x.val ∈ Q.radical := QuadraticMap.mem_radical_iff'.mpr ⟨hQx, fun z ↦ by
        have hx_ker := LinearMap.congr_fun (LinearMap.mem_ker.mp x.property) z
        rw [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at hx_ker
        rw [QuadraticMap.map_add Q, hQx, hx_ker, zero_add, add_zero]⟩
      rw [hrad, Submodule.mem_bot] at hx_rad; exact Subtype.ext hx_rad
    have hfin : Module.finrank F Q.polarBilin.ker ≤ 1 := by
      simpa [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [← Module.finrank_eq_rank]; exact_mod_cast hfin
  · let : Invertible (2 : F) := invertibleOfNonzero h2
    rw [← QuadraticMap.radical_eq_ker_polarBilin, hrad]; simp

/-- **Converse nondegeneracy criterion for finite planar quadrics**: over a finite field `F`, if
`Module.finrank F W = 3` and `Q : QuadraticForm F W` satisfies `IsPlanarArc (projectiveQuadric Q)`
and `2 ≤ (projectiveQuadric Q).ncard` (in particular whenever
`(projectiveQuadric Q).ncard = Nat.card F + 1`), then `Q.Nondegenerate`. -/
theorem nondegenerate_of_isPlanarArc_projectiveQuadric (hW : Module.finrank F W = 3)
    {Q : QuadraticForm F W} (harc : IsPlanarArc (projectiveQuadric Q))
    (hcard : 2 ≤ (projectiveQuadric Q).ncard) : Q.Nondegenerate := by
  have : FiniteDimensional F W := Module.finite_of_finrank_eq_succ hW
  have : Finite W := Module.finite_of_finite F
  have hrad : Q.radical = ⊥ := by
    by_contra hne_bot
    obtain ⟨r, hr_rad, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    let pr : ℙ F W := mk F r hr_ne
    have hpr_Q : pr ∈ projectiveQuadric Q :=
      (mk_mem_projectiveQuadric_iff hr_ne).mpr (QuadraticMap.mem_radical_iff'.mp hr_rad).1
    obtain ⟨p, hpQ, hpr_p⟩ : ∃ p ∈ projectiveQuadric Q, p ≠ pr := by
      by_contra! hall
      have hsub : projectiveQuadric Q ⊆ {pr} := fun p hp ↦ hall p hp
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_singleton] at hle; omega
    have horth : ArePolarOrthogonal Q pr p := by
      induction p using ind with | h w hw =>
      rw [arePolarOrthogonal_mk_iff hr_ne hw, QuadraticMap.polar,
        (QuadraticMap.mem_radical_iff'.mp hr_rad).2 w,
        (QuadraticMap.mem_radical_iff'.mp hr_rad).1, sub_zero, sub_self]
    have hline_sub := (joinLine_subset_projectiveQuadric_iff_arePolarOrthogonal hpr_Q hpQ).mpr horth
    have hLdim := finrank_submodule_joinLine_eq_two_iff.mpr hpr_p.symm
    have hLcard :
        ((joinLine pr p : Set (ℙ F W)) ∩ projectiveQuadric Q).ncard = Nat.card F + 1 := by
      rw [Set.inter_eq_left.mpr hline_sub, ncard_subspace_eq_qSum, hLdim, qSum_succ, qSum_one,
        pow_one, add_comm]
    have hle2 := (isPlanarArc_iff_forall_line_ncard_le_two.mp harc) (joinLine pr p) hLdim
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card
    omega
  exact ⟨hrad, rank_ker_polarBilin_le_one_of_radical_eq_bot hrad⟩

/-- **Exact oval characterization of irreducible quadric sections over finite fields**: for any
quadratic form `Q : QuadraticForm F V` and any projective subspace `P : Subspace F V`, `P` cuts `Q`
in an irreducible conic section if and only if `(P : Set (ℙ F V)) ∩ projectiveQuadric Q` is a
planar oval in `P`. -/
theorem isQuadricIrreducibleConicSection_iff_isPlanarOval (Q : QuadraticForm F V)
    (P : Subspace F V) :
    IsQuadricIrreducibleConicSection Q P ↔
      IsPlanarOval P ((P : Set (ℙ F V)) ∩ projectiveQuadric Q) := by
  refine ⟨fun h ↦ h.isIrreducibleConicInPlane.isPlanarOval, fun ⟨_, hP, _, harc, hcard⟩ ↦ ?_⟩
  refine ⟨hP, nondegenerate_of_isPlanarArc_projectiveQuadric hP ?_ ?_⟩
  · rwa [← isPlanarArc_image_subtype_iff P, image_subtype_projectiveQuadric_restrict]
  · rw [← Set.ncard_image_of_injective _
        (map_injective P.submodule.subtype P.submodule.subtype_injective),
      image_subtype_projectiveQuadric_restrict, hcard]
    have hq : 2 ≤ Nat.card F := Finite.one_lt_card; omega

/-- Over a finite field `F`, `(P : Set (ℙ F V)) ∩ projectiveQuadric Q` is an irreducible conic in
`P` if and only if it is a planar oval in `P`. -/
theorem isIrreducibleConicInPlane_inter_projectiveQuadric_iff_isPlanarOval
    (Q : QuadraticForm F V) (P : Subspace F V) :
    IsIrreducibleConicInPlane P ((P : Set (ℙ F V)) ∩ projectiveQuadric Q) ↔
      IsPlanarOval P ((P : Set (ℙ F V)) ∩ projectiveQuadric Q) :=
  ⟨IsIrreducibleConicInPlane.isPlanarOval, fun h ↦
    ((isQuadricIrreducibleConicSection_iff_isPlanarOval Q P).mpr h).isIrreducibleConicInPlane⟩

/-- Over a finite field `F`, `IsQuadricIrreducibleConicSection Q P` is equivalent to
`IsIrreducibleConicInPlane P ((P : Set (ℙ F V)) ∩ projectiveQuadric Q)`. -/
theorem isQuadricIrreducibleConicSection_iff_isIrreducibleConicInPlane
    (Q : QuadraticForm F V) (P : Subspace F V) :
    IsQuadricIrreducibleConicSection Q P ↔
      IsIrreducibleConicInPlane P ((P : Set (ℙ F V)) ∩ projectiveQuadric Q) :=
  (isQuadricIrreducibleConicSection_iff_isPlanarOval Q P).trans
    (isIrreducibleConicInPlane_inter_projectiveQuadric_iff_isPlanarOval Q P).symm

end FiniteConicOval

/-! ### 4. Concrete witnesses over `ZMod 2` and `ℚ` -/

section ConcreteWitnesses

/-- The canonical ternary conic form `x ↦ x 0 * x 2 + x 1 ^ 2` over a commutative ring `R`. -/
def stdTernaryConicForm (R : Type*) [CommRing R] : QuadraticForm R (Fin 3 → R) :=
  LinearMap.BilinMap.toQuadraticMap
    ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 3)) (LinearMap.proj 2) +
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1))

/-- Definitional unfolding of `Projectivization.stdTernaryConicForm`. -/
theorem stdTernaryConicForm_def (R : Type*) [CommRing R] :
    stdTernaryConicForm R =
      LinearMap.BilinMap.toQuadraticMap
        ((LinearMap.mul R R).compl₁₂ (LinearMap.proj (0 : Fin 3)) (LinearMap.proj 2) +
          (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)) := rfl

@[simp, grind =] theorem stdTernaryConicForm_apply {R : Type*} [CommRing R] (x : Fin 3 → R) :
    stdTernaryConicForm R x = x 0 * x 2 + x 1 ^ 2 := by
  change x 0 * x 2 + x 1 * x 1 = _; ring

/-- Over any field `K` (of odd or even characteristic), `stdTernaryConicForm K` (`x₀ x₂ + x₁^2`)
is nondegenerate. -/
theorem nondegenerate_stdTernaryConicForm (K : Type*) [Field K] :
    (stdTernaryConicForm K).Nondegenerate := by
  have hpol (x y : Fin 3 → K) : QuadraticMap.polar (stdTernaryConicForm K) x y =
      x 0 * y 2 + x 2 * y 0 + 2 * x 1 * y 1 := by
    simp only [QuadraticMap.polar, stdTernaryConicForm_apply, Pi.add_apply]; ring
  let e₁ : Fin 3 → K := ![0, 1, 0]
  have hker_le : (stdTernaryConicForm K).polarBilin.ker ≤ (K ∙ e₁) := fun x hx ↦ by
    have hx_pol (y : Fin 3 → K) : QuadraticMap.polar (stdTernaryConicForm K) x y = 0 := by
      have hy := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
      rwa [QuadraticMap.polarBilin_apply_apply, LinearMap.zero_apply] at hy
    have hx0 : x 0 = 0 := by simpa [hpol] using hx_pol ![0, 0, 1]
    have hx2 : x 2 = 0 := by simpa [hpol] using hx_pol ![1, 0, 0]
    exact Submodule.mem_span_singleton.mpr ⟨x 1, by ext i; fin_cases i <;> simp [e₁, hx0, hx2]⟩
  have hrad : (stdTernaryConicForm K).radical = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp
      (hker_le ((stdTernaryConicForm K).radical_le_ker_polarBilin hx))
    have hc0 : c = 0 := sq_eq_zero_iff.mp
      (by simpa [stdTernaryConicForm_apply, e₁] using (QuadraticMap.mem_radical_iff'.mp hx).1)
    simp [hc0]
  refine ⟨hrad, ?_⟩
  have hfin : Module.finrank K (stdTernaryConicForm K).polarBilin.ker ≤ 1 := by
    have hmono := Submodule.finrank_mono hker_le
    have h1 : Module.finrank K (K ∙ e₁) = 1 :=
      finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 1))
    omega
  rw [← Module.finrank_eq_rank]; exact_mod_cast hfin

/-- **Concrete `ZMod 2` irreducible conic witness**: in the Fano plane
`ℙ (ZMod 2) (Fin 3 → ZMod 2)`, `projectiveQuadric (stdTernaryConicForm (ZMod 2))` is a
nondegenerate irreducible conic and planar oval of exact cardinality `3 = q + 1`. -/
theorem exists_irreducibleConic_oval_fin_three_zmod_two :
    ∃ Q : QuadraticForm (ZMod 2) (Fin 3 → ZMod 2),
      Q.Nondegenerate ∧ IsIrreducibleConicInPlane ⊤ (projectiveQuadric Q) ∧
        IsPlanarOval ⊤ (projectiveQuadric Q) ∧ (projectiveQuadric Q).ncard = 3 := by
  let Q := stdTernaryConicForm (ZMod 2)
  have hQ : Q.Nondegenerate := nondegenerate_stdTernaryConicForm (ZMod 2)
  have hsec : IsQuadricIrreducibleConicSection Q ⊤ := by
    refine ⟨by rw [Subspace.submodule.map_top, finrank_top, Module.finrank_fin_fun], ?_⟩
    let e : (⊤ : Subspace (ZMod 2) (Fin 3 → ZMod 2)).submodule ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      (LinearEquiv.ofEq _ _ Subspace.submodule.map_top).trans Submodule.topEquiv
    exact ({ e with map_app' := fun _ ↦ rfl } :
      (Q.restrict _).IsometryEquiv Q).nondegenerate_iff.mpr hQ
  have hconic := hsec.isIrreducibleConicInPlane
  rw [Subspace.coe_top, Set.univ_inter] at hconic
  have hoval := hconic.isPlanarOval
  exact ⟨Q, hQ, hconic, hoval, by simpa [Nat.card_zmod] using hoval.2.2.2.2⟩

/-- **Concrete `ZMod 2` hyperoval sharpness witness**: in the Fano plane
`ℙ (ZMod 2) (Fin 3 → ZMod 2)`, the standard `4`-point projective frame
`Set.range (stdProjectiveFrame (ZMod 2) 2)` is a planar arc of cardinality
`4 = Nat.card (ZMod 2) + 2`, demonstrating sharpness of Bose's `q + 2` bound. -/
theorem exists_hyperoval_fin_three_zmod_two :
    ∃ H : Set (ℙ (ZMod 2) (Fin 3 → ZMod 2)),
      IsPlanarArc H ∧ H.ncard = 4 ∧ H.ncard = Nat.card (ZMod 2) + 2 := by
  let f := stdProjectiveFrame (ZMod 2) 2
  have hframe : IsProjectiveFrame f :=
    ⟨by rw [Fintype.card_fin]; decide, stdFrameVec (ZMod 2) 2, isFrameLift_stdFrameVec (ZMod 2) 2⟩
  have hgp3 : InGeneralPosition 3 f := by
    simpa [Module.finrank_fin_fun] using hframe.inGeneralPosition_finrank
  have hinj := hframe.injective_of_three_le_card (by rw [Fintype.card_fin]; decide)
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨i₁, rfl⟩ _ ⟨i₂, rfl⟩ _ ⟨i₃, rfl⟩ h₁₂ h₁₃ h₂₃ hmem
    have hi₁₂ : i₁ ≠ i₂ := fun h ↦ h₁₂ (congrArg f h)
    have hi₁₃ : i₁ ≠ i₃ := fun h ↦ h₁₃ (congrArg f h)
    have hi₂₃ : i₂ ≠ i₃ := fun h ↦ h₂₃ (congrArg f h)
    let s : Finset (Fin 4) := {i₁, i₂, i₃}
    have hindep_s := inGeneralPosition_iff.mp hgp3 s
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    let g : Fin 3 → s := ![⟨i₁, by simp [s]⟩, ⟨i₂, by simp [s]⟩, ⟨i₃, by simp [s]⟩]
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      have hv := congrArg Subtype.val hab
      fin_cases a <;> fin_cases b <;>
        first | rfl | exact (hi₁₂ hv).elim | exact (hi₁₃ hv).elim | exact (hi₁₂ hv.symm).elim |
          exact (hi₂₃ hv).elim | exact (hi₁₃ hv.symm).elim | exact (hi₂₃ hv.symm).elim
    have hindep : Projectivization.Independent ![f i₁, f i₂, f i₃] := by
      convert hindep_s.comp_injective hg_inj using 1; ext k; fin_cases k <;> rfl
    have hli := independent_iff.mp hindep
    have hspan_le : Submodule.span (ZMod 2)
        (Set.range (Projectivization.rep ∘ ![f i₁, f i₂, f i₃])) ≤
        (joinLine (f i₁) (f i₂)).submodule := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; fin_cases k
      · rw [submodule_joinLine]; exact Submodule.mem_sup_left
          (by rw [submodule_eq]; exact Submodule.mem_span_singleton_self _)
      · rw [submodule_joinLine]; exact Submodule.mem_sup_right
          (by rw [submodule_eq]; exact Submodule.mem_span_singleton_self _)
      · exact (Subspace.mem_submodule_iff _ (f i₃).rep_ne_zero).mpr
          (by simpa [(f i₃).mk_rep] using hmem)
    have hle := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hli, Fintype.card_fin,
      finrank_submodule_joinLine_eq_two_iff.mpr h₁₂] at hle
    omega
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin,
      Nat.card_zmod]

/-- **Negative witness over `ℚ`**: the full rational projective plane
`Set.univ : Set (ℙ ℚ (Fin 3 → ℚ))` is *not* a planar arc. -/
theorem not_isPlanarArc_univ_fin_three_rat :
    ¬ IsPlanarArc (Set.univ : Set (ℙ ℚ (Fin 3 → ℚ))) := by
  intro harc
  let p₁ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  let p₂ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1))
  let p₃ : ℙ ℚ (Fin 3 → ℚ) := mk ℚ ![1, 1, 0] (fun h ↦ one_ne_zero (congrFun h 0))
  have h₁₂ : p₁ ≠ p₂ := fun h ↦ by
    obtain ⟨_, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp h; simpa using congrFun hc 0
  have h₁₃ : p₁ ≠ p₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp h
    have hc1 : c = 1 := by simpa using congrFun hc 0
    have h1 := congrFun hc 1; simp [hc1] at h1
  have h₂₃ : p₂ ≠ p₃ := fun h ↦ by
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp h
    have hc1 : c = 1 := by simpa using congrFun hc 1
    have h0 := congrFun hc 0; simp [hc1] at h0
  have hmem : p₃ ∈ joinLine p₁ p₂ := by
    rw [← Subspace.mem_submodule_iff _ (fun h ↦ one_ne_zero (congrFun h 0)),
      submodule_joinLine, submodule_mk, submodule_mk,
      show (![1, 1, 0] : Fin 3 → ℚ) = ![1, 0, 0] + ![0, 1, 0] by ext i; fin_cases i <;> simp]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
      (Submodule.mem_span_singleton_self _)
  exact harc (Set.mem_univ p₁) (Set.mem_univ p₂) (Set.mem_univ p₃) h₁₂ h₁₃ h₂₃ hmem

end ConcreteWitnesses

end Projectivization
