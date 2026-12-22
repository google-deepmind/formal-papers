module

public import TauCeti.Geometry.Symplectic.Cotangent.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod

import TauCeti.LinearAlgebra.BilinearForm.TotallyIsotropic

/-!
# Algebraic Lagrangian Submodules and Cotangent Graphs

For a bilinear form `B` on an `R`-module `M` over a commutative semiring `R`, every submodule
`L ≤ M` has a right orthogonal complement `B.orthogonal L = {x : M | ∀ y ∈ L, B y x = 0}`. This
module develops the algebraic theory of isotropic (`L ≤ B.orthogonal L`), coisotropic
(`B.orthogonal L ≤ L`), and Lagrangian (`B.orthogonal L = L`) submodules at their natural
semiring, commutative-ring, and finite-dimensional field generality, together with the canonical
alternating pairing on the algebraic cotangent space `M × Module.Dual R M` and the classification
of Lagrangian submodules transverse to the cotangent fiber as graphs of symmetric bilinear forms.

## Main declarations

- `PaperLib.LinearMap.BilinForm.IsIsotropic`, `PaperLib.LinearMap.BilinForm.IsCoisotropic`,
  `PaperLib.LinearMap.BilinForm.IsLagrangian`: isotropic, coisotropic, and Lagrangian submodules
  of a bilinear space over a commutative semiring.
- `PaperLib.LinearMap.BilinForm.IsometryEquiv.orthogonal_map`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isCoisotropic_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff`: invariance under isometric
  equivalences of bilinear forms.
- `PaperLib.LinearMap.BilinForm.orthogonal_prod`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_prod_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_prod_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_prod_iff`: componentwise orthogonal complements and
  isotropic, coisotropic, and Lagrangian criteria on orthogonal direct sums `B₁.prod B₂`.
- `PaperLib.LinearMap.BilinForm.IsLagrangian.maximal_isIsotropic`,
  `PaperLib.LinearMap.BilinForm.maximal_isIsotropic_iff_isLagrangian`: maximality of Lagrangian
  submodules among isotropic submodules, and exact equivalence for alternating forms over
  commutative rings.
- `PaperLib.LinearMap.BilinForm.IsLagrangian.two_mul_finrank`,
  `PaperLib.LinearMap.BilinForm.IsIsotropic.isLagrangian_of_two_mul_finrank_eq`,
  `PaperLib.LinearMap.BilinForm.IsCoisotropic.isLagrangian_of_two_mul_finrank_eq`: half-dimension
  characterizations over finite-dimensional vector spaces.
- `PaperLib.LinearMap.BilinForm.isIsotropic_toBilinForm_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_toBilinForm_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_toBilinForm_iff`,
  `PaperLib.LinearMap.BilinForm.toBilinForm_cotangentSymplecticForm`: bridges to `TauCeti`'s real
  symplectic-form and cotangent-space API.
- `PaperLib.LinearMap.BilinForm.cotangent`, `PaperLib.LinearMap.BilinForm.cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.cotangentFiber`: canonical alternating bilinear form
  `((v, α), (w, β)) ↦ β v - α w`, zero section `M × {0}`, and cotangent fiber `{0} × M*` on
  `M × Module.Dual R M`.
- `PaperLib.LinearMap.BilinForm.orthogonal_cotangent_graph`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_cotangent_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_cotangent_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_cotangent_graph_iff`: exact identity
  `(cotangent R M).orthogonal (LinearMap.graph A) = LinearMap.graph A.flip` and symmetry criteria
  for graphs of bilinear forms.
- `PaperLib.LinearMap.BilinForm.isCompl_graph_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.isCompl_cotangentFiber_iff_existsUnique_graph`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_and_isCompl_cotangentFiber_iff`: classification of
  submodules transverse to the cotangent fiber as graphs of bilinear forms, and of transverse
  Lagrangian submodules as graphs of symmetric bilinear forms.
- `PaperLib.LinearMap.BilinForm.cotangentSymmWitness`,
  `PaperLib.LinearMap.BilinForm.cotangentAsymmWitness`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_graph_cotangentSymmWitness`,
  `PaperLib.LinearMap.BilinForm.not_isIsotropic_graph_cotangentAsymmWitness`,
  `PaperLib.LinearMap.BilinForm.exists_isLagrangian_cotangent_graph_ne_zeroSection`,
  `PaperLib.LinearMap.BilinForm.exists_not_isIsotropic_cotangent_graph`: nontrivial positive and
  negative separation witnesses on `Fin 2 → R` over any nontrivial commutative ring `R`.
- `PaperLib.LinearMap.BilinForm.subsingleton_dual_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.orthogonal_cotangentFiber_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.not_isLagrangian_cotangentFiber_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.not_maximal_isIsotropic_cotangentFiber_int_zmod_two`:
  torsion-module witness (`R = ℤ`, `M = ZMod 2`) where `cotangentFiber ℤ (ZMod 2)` is isotropic
  yet neither maximal isotropic nor Lagrangian.

## Source correspondence

- `sec:cotangent_lagrangian` (`subsec:bilinear_isotropy_maximality`,
  `subsec:cotangent_graphical_submodules`): module-level algebraic cotangent and Lagrangian graph
  theory.
- `def:bilinear_lagrangian_submodules`: `PaperLib.LinearMap.BilinForm.IsIsotropic`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_def`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_iff_le`,
  `PaperLib.LinearMap.BilinForm.IsCoisotropic`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_def`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_iff_le`,
  `PaperLib.LinearMap.BilinForm.IsLagrangian`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_def`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_iff_orthogonal_eq`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_iff_isIsotropic_and_isCoisotropic`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_toBilinForm_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_toBilinForm_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_toBilinForm_iff`.
- `rem:bilinear_symmetry_conventions`: reuses Mathlib's `LinearMap.BilinForm.IsSymm`,
  `LinearMap.BilinForm.IsRefl`, `LinearMap.BilinForm.IsAlt`, `LinearMap.IsAlt.isRefl`, and
  `LinearMap.BilinForm.Nondegenerate`, together with `TauCeti`'s
  `LinearMap.BilinForm.IsometryEquiv` and `LinearMap.BilinForm.prod`.
- `prop:bilinear_lagrangian_properties`: `PaperLib.LinearMap.BilinForm.isIsotropic_span_iff`,
  `PaperLib.LinearMap.BilinForm.IsIsotropic.mono`,
  `PaperLib.LinearMap.BilinForm.IsCoisotropic.mono`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_bot`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_top`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.orthogonal_map`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isCoisotropic_map_iff`,
  `PaperLib.LinearMap.BilinForm.IsometryEquiv.isLagrangian_map_iff`,
  `PaperLib.LinearMap.BilinForm.orthogonal_prod`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_prod_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_prod_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_prod_iff`,
  `PaperLib.LinearMap.BilinForm.IsLagrangian.maximal_isIsotropic`,
  `PaperLib.LinearMap.BilinForm.maximal_isIsotropic_iff_isLagrangian`,
  `PaperLib.LinearMap.BilinForm.IsLagrangian.two_mul_finrank`,
  `PaperLib.LinearMap.BilinForm.IsIsotropic.isLagrangian_of_two_mul_finrank_eq`,
  `PaperLib.LinearMap.BilinForm.IsCoisotropic.isLagrangian_of_two_mul_finrank_eq`.
- `def:cotangent_alternating_form`: `PaperLib.LinearMap.BilinForm.cotangent`,
  `PaperLib.LinearMap.BilinForm.cotangent_def`,
  `PaperLib.LinearMap.BilinForm.cotangent_apply`,
  `PaperLib.LinearMap.BilinForm.toBilinForm_cotangentSymplecticForm`,
  `PaperLib.LinearMap.BilinForm.cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.cotangentZeroSection_def`,
  `PaperLib.LinearMap.BilinForm.mem_cotangentZeroSection_iff`,
  `PaperLib.LinearMap.BilinForm.cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.cotangentFiber_def`,
  `PaperLib.LinearMap.BilinForm.mem_cotangentFiber_iff`.
- `thm:cotangent_graph_lagrangian`: `PaperLib.LinearMap.BilinForm.isAlt_cotangent`,
  `PaperLib.LinearMap.BilinForm.isRefl_cotangent`,
  `PaperLib.LinearMap.BilinForm.orthogonal_cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_cotangentZeroSection`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_cotangentFiber_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.orthogonal_cotangent_graph`,
  `PaperLib.LinearMap.BilinForm.isIsotropic_cotangent_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isCoisotropic_cotangent_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_cotangent_graph_iff`,
  `PaperLib.LinearMap.BilinForm.isCompl_graph_cotangentFiber`,
  `PaperLib.LinearMap.BilinForm.isCompl_cotangentFiber_iff_existsUnique_graph`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_and_isCompl_cotangentFiber_iff`,
  `PaperLib.LinearMap.BilinForm.cotangentSymmWitness`,
  `PaperLib.LinearMap.BilinForm.cotangentAsymmWitness`,
  `PaperLib.LinearMap.BilinForm.isLagrangian_graph_cotangentSymmWitness`,
  `PaperLib.LinearMap.BilinForm.not_isIsotropic_graph_cotangentAsymmWitness`,
  `PaperLib.LinearMap.BilinForm.exists_isLagrangian_cotangent_graph_ne_zeroSection`,
  `PaperLib.LinearMap.BilinForm.exists_not_isIsotropic_cotangent_graph`.
- `rem:cotangent_torsion_fiber`: `PaperLib.LinearMap.BilinForm.subsingleton_dual_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.cotangentFiber_int_zmod_two_eq_bot`,
  `PaperLib.LinearMap.BilinForm.cotangentZeroSection_int_zmod_two_eq_top`,
  `PaperLib.LinearMap.BilinForm.orthogonal_cotangentFiber_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.cotangentFiber_int_zmod_two_lt_orthogonal`,
  `PaperLib.LinearMap.BilinForm.not_isLagrangian_cotangentFiber_int_zmod_two`,
  `PaperLib.LinearMap.BilinForm.not_maximal_isIsotropic_cotangentFiber_int_zmod_two`.

## References

* Frederick Dehmel, Shilun Li, *A Symplectic Proof of the Quantum Singleton Bound*,
  arXiv:2602.20186 (2026) (source licensed under CC BY 4.0).
-/

public section

open LinearMap (BilinForm)

namespace PaperLib.LinearMap.BilinForm

/-! ### Part A: Isotropic, Coisotropic, and Lagrangian Submodules -/

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
variable {B : LinearMap.BilinForm R M} {L L' : Submodule R M}

/-- A submodule `L` of `(M, B)` is isotropic if `L ≤ B.orthogonal L`. -/
@[expose]
def IsIsotropic (B : LinearMap.BilinForm R M) (L : Submodule R M) : Prop := L ≤ B.orthogonal L

/-- A submodule `L` of `(M, B)` is coisotropic if `B.orthogonal L ≤ L`. -/
@[expose]
def IsCoisotropic (B : LinearMap.BilinForm R M) (L : Submodule R M) : Prop := B.orthogonal L ≤ L

/-- A submodule `L` of `(M, B)` is Lagrangian if `B.orthogonal L = L`. -/
@[expose]
def IsLagrangian (B : LinearMap.BilinForm R M) (L : Submodule R M) : Prop := B.orthogonal L = L

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsIsotropic`. -/
lemma isIsotropic_def (B : LinearMap.BilinForm R M) (L : Submodule R M) :
    IsIsotropic B L = (L ≤ B.orthogonal L) := rfl

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsCoisotropic`. -/
lemma isCoisotropic_def (B : LinearMap.BilinForm R M) (L : Submodule R M) :
    IsCoisotropic B L = (B.orthogonal L ≤ L) := rfl

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.IsLagrangian`. -/
lemma isLagrangian_def (B : LinearMap.BilinForm R M) (L : Submodule R M) :
    IsLagrangian B L = (B.orthogonal L = L) := rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.IsIsotropic` via
`L ≤ B.orthogonal L`. -/
@[simp, grind =]
lemma isIsotropic_iff_le : IsIsotropic B L ↔ L ≤ B.orthogonal L := Iff.rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.IsCoisotropic` via
`B.orthogonal L ≤ L`. -/
@[simp, grind =]
lemma isCoisotropic_iff_le : IsCoisotropic B L ↔ B.orthogonal L ≤ L := Iff.rfl

/-- Normal-form characterization of `PaperLib.LinearMap.BilinForm.IsLagrangian` via
`B.orthogonal L = L`. -/
@[simp, grind =]
lemma isLagrangian_iff_orthogonal_eq : IsLagrangian B L ↔ B.orthogonal L = L := Iff.rfl

/-- A submodule is Lagrangian if and only if it is both isotropic and coisotropic. -/
lemma isLagrangian_iff_isIsotropic_and_isCoisotropic :
    IsLagrangian B L ↔ IsIsotropic B L ∧ IsCoisotropic B L := by
  rw [isLagrangian_iff_orthogonal_eq, isIsotropic_iff_le, isCoisotropic_iff_le, le_antisymm_iff,
    and_comm]

/-- Every Lagrangian submodule is isotropic. -/
lemma IsLagrangian.isIsotropic (h : IsLagrangian B L) : IsIsotropic B L :=
  (isLagrangian_iff_isIsotropic_and_isCoisotropic.mp h).1

/-- Every Lagrangian submodule is coisotropic. -/
lemma IsLagrangian.isCoisotropic (h : IsLagrangian B L) : IsCoisotropic B L :=
  (isLagrangian_iff_isIsotropic_and_isCoisotropic.mp h).2

/-- The orthogonal complement of a Lagrangian submodule equals the submodule itself. -/
lemma IsLagrangian.orthogonal_eq (h : IsLagrangian B L) : B.orthogonal L = L :=
  isLagrangian_iff_orthogonal_eq.mp h

/-- A submodule `L` is isotropic for `B` if and only if `B x y = 0` for all `x, y ∈ L`. -/
lemma isIsotropic_iff_forall : IsIsotropic B L ↔ ∀ x ∈ L, ∀ y ∈ L, B x y = 0 :=
  ⟨fun h x hx _ hy ↦ BilinForm.mem_orthogonal_iff.mp (h hy) x hx,
    fun h y hy ↦ BilinForm.mem_orthogonal_iff.mpr fun x hx ↦ h x hx y hy⟩

/-- The bilinear form vanishes on pairs of elements in a Lagrangian submodule. -/
lemma IsLagrangian.apply_eq_zero (h : IsLagrangian B L) {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    B x y = 0 :=
  isIsotropic_iff_forall.mp h.isIsotropic x hx y hy

/-- The `R`-span of a subset `s ⊆ M` is isotropic if and only if `B` vanishes on `s × s`. -/
lemma isIsotropic_span_iff {s : Set M} :
    IsIsotropic B (Submodule.span R s) ↔ ∀ x ∈ s, ∀ y ∈ s, B x y = 0 := by
  refine ⟨fun h x hx y hy ↦ isIsotropic_iff_forall.mp h x (Submodule.subset_span hx)
    y (Submodule.subset_span hy), fun h ↦ ?_⟩
  rw [isIsotropic_iff_le, Submodule.span_le]
  intro y hy
  rw [SetLike.mem_coe, BilinForm.mem_orthogonal_iff]
  have hker : Submodule.span R s ≤ LinearMap.ker (B.flip y) :=
    Submodule.span_le.mpr fun x hx ↦ h x hx y hy
  exact fun _ hx ↦ hker hx

/-- Isotropy is downward-closed under submodule inclusion. -/
lemma IsIsotropic.mono (h : IsIsotropic B L') (hL : L ≤ L') : IsIsotropic B L :=
  hL.trans (h.trans (B.orthogonal_le hL))

/-- Coisotropy is upward-closed under submodule inclusion. -/
lemma IsCoisotropic.mono (h : IsCoisotropic B L) (hL : L ≤ L') : IsCoisotropic B L' :=
  (B.orthogonal_le hL).trans (h.trans hL)

/-- The zero submodule is isotropic for every bilinear form. -/
lemma isIsotropic_bot (B : LinearMap.BilinForm R M) : IsIsotropic B ⊥ := by simp

/-- The ambient module `⊤` is coisotropic for every bilinear form. -/
lemma isCoisotropic_top (B : LinearMap.BilinForm R M) : IsCoisotropic B ⊤ := by simp

/-- Every Lagrangian submodule is maximal among isotropic submodules, over any commutative
semiring. -/
theorem IsLagrangian.maximal_isIsotropic (h : IsLagrangian B L) : Maximal (IsIsotropic B) L :=
  ⟨h.isIsotropic, fun _ hL' hLL' ↦ hL'.trans ((B.orthogonal_le hLL').trans h.orthogonal_eq.le)⟩

end Semiring

section IsometryEquiv

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]
variable {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂}

/-- An isometric equivalence between bilinear spaces commutes with right orthogonal complements. -/
@[simp]
theorem IsometryEquiv.orthogonal_map (f : B₁.IsometryEquiv B₂) (L : Submodule R M₁) :
    B₂.orthogonal (L.map (f : M₁ ≃ₗ[R] M₂).toLinearMap) =
      (B₁.orthogonal L).map (f : M₁ ≃ₗ[R] M₂).toLinearMap := by
  ext y
  obtain ⟨x, rfl⟩ := (f : M₁ ≃ₗ[R] M₂).surjective y
  simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
    BilinForm.IsometryEquiv.coe_toLinearEquiv, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, f.map_app]
  exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨z, hz, hfz⟩ ↦ EquivLike.injective f hfz ▸ hz⟩

/-- Mapping a submodule along an isometric equivalence preserves and reflects isotropy. -/
theorem IsometryEquiv.isIsotropic_map_iff (f : B₁.IsometryEquiv B₂) {L : Submodule R M₁} :
    IsIsotropic B₂ (L.map (f : M₁ ≃ₗ[R] M₂).toLinearMap) ↔ IsIsotropic B₁ L := by
  rw [isIsotropic_iff_le, isIsotropic_iff_le, IsometryEquiv.orthogonal_map f,
    Submodule.map_le_map_iff_of_injective (f : M₁ ≃ₗ[R] M₂).injective]

/-- Mapping a submodule along an isometric equivalence preserves and reflects coisotropy. -/
theorem IsometryEquiv.isCoisotropic_map_iff (f : B₁.IsometryEquiv B₂) {L : Submodule R M₁} :
    IsCoisotropic B₂ (L.map (f : M₁ ≃ₗ[R] M₂).toLinearMap) ↔ IsCoisotropic B₁ L := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, IsometryEquiv.orthogonal_map f,
    Submodule.map_le_map_iff_of_injective (f : M₁ ≃ₗ[R] M₂).injective]

/-- Mapping a submodule along an isometric equivalence preserves and reflects the Lagrangian
property. -/
theorem IsometryEquiv.isLagrangian_map_iff (f : B₁.IsometryEquiv B₂) {L : Submodule R M₁} :
    IsLagrangian B₂ (L.map (f : M₁ ≃ₗ[R] M₂).toLinearMap) ↔ IsLagrangian B₁ L := by
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq,
    IsometryEquiv.orthogonal_map f,
    (Submodule.map_injective_of_injective (f : M₁ ≃ₗ[R] M₂).injective).eq_iff]

end IsometryEquiv

section Prod

variable {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [Module R M₁] [Module R M₂]
variable {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂}
variable {L₁ : Submodule R M₁} {L₂ : Submodule R M₂}

private lemma prod_le_prod_iff {P₁ Q₁ : Submodule R M₁} {P₂ Q₂ : Submodule R M₂} :
    P₁.prod P₂ ≤ Q₁.prod Q₂ ↔ P₁ ≤ Q₁ ∧ P₂ ≤ Q₂ :=
  ⟨fun h ↦ ⟨fun x hx ↦ (@h (x, 0) ⟨hx, P₂.zero_mem⟩).1,
      fun y hy ↦ (@h (0, y) ⟨P₁.zero_mem, hy⟩).2⟩,
    fun ⟨h₁, h₂⟩ ↦ Submodule.prod_mono h₁ h₂⟩

/-- For the orthogonal direct-sum bilinear form `B₁.prod B₂`, the orthogonal complement of
`L₁.prod L₂` is `(B₁.orthogonal L₁).prod (B₂.orthogonal L₂)`. -/
@[simp]
theorem orthogonal_prod (B₁ : LinearMap.BilinForm R M₁) (B₂ : LinearMap.BilinForm R M₂)
    (L₁ : Submodule R M₁) (L₂ : Submodule R M₂) :
    (B₁.prod B₂).orthogonal (L₁.prod L₂) = (B₁.orthogonal L₁).prod (B₂.orthogonal L₂) := by
  ext x
  simp only [BilinForm.mem_orthogonal_iff, Submodule.mem_prod, BilinForm.prod_apply]
  refine ⟨fun h ↦ ⟨fun y₁ hy₁ ↦ ?_, fun y₂ hy₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ y ⟨hy₁, hy₂⟩ ↦ ?_⟩
  · simpa using h (y₁, 0) ⟨hy₁, L₂.zero_mem⟩
  · simpa using h (0, y₂) ⟨L₁.zero_mem, hy₂⟩
  · rw [h₁ y.1 hy₁, h₂ y.2 hy₂, add_zero]

/-- A product submodule `L₁.prod L₂` is isotropic for `B₁.prod B₂` iff both factors are. -/
theorem isIsotropic_prod_iff :
    IsIsotropic (B₁.prod B₂) (L₁.prod L₂) ↔ IsIsotropic B₁ L₁ ∧ IsIsotropic B₂ L₂ := by
  rw [isIsotropic_iff_le, isIsotropic_iff_le, isIsotropic_iff_le, orthogonal_prod, prod_le_prod_iff]

/-- A product submodule `L₁.prod L₂` is coisotropic for `B₁.prod B₂` iff both factors are. -/
theorem isCoisotropic_prod_iff :
    IsCoisotropic (B₁.prod B₂) (L₁.prod L₂) ↔ IsCoisotropic B₁ L₁ ∧ IsCoisotropic B₂ L₂ := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, isCoisotropic_iff_le, orthogonal_prod,
    prod_le_prod_iff]

/-- A product submodule `L₁.prod L₂` is Lagrangian for `B₁.prod B₂` iff both factors are. -/
theorem isLagrangian_prod_iff :
    IsLagrangian (B₁.prod B₂) (L₁.prod L₂) ↔ IsLagrangian B₁ L₁ ∧ IsLagrangian B₂ L₂ := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic,
    isLagrangian_iff_isIsotropic_and_isCoisotropic,
    isLagrangian_iff_isIsotropic_and_isCoisotropic,
    isIsotropic_prod_iff, isCoisotropic_prod_iff, and_and_and_comm]

/-- The product of two isotropic submodules is isotropic for `B₁.prod B₂`. -/
lemma IsIsotropic.prod (h₁ : IsIsotropic B₁ L₁) (h₂ : IsIsotropic B₂ L₂) :
    IsIsotropic (B₁.prod B₂) (L₁.prod L₂) :=
  isIsotropic_prod_iff.mpr ⟨h₁, h₂⟩

/-- The product of two coisotropic submodules is coisotropic for `B₁.prod B₂`. -/
lemma IsCoisotropic.prod (h₁ : IsCoisotropic B₁ L₁) (h₂ : IsCoisotropic B₂ L₂) :
    IsCoisotropic (B₁.prod B₂) (L₁.prod L₂) :=
  isCoisotropic_prod_iff.mpr ⟨h₁, h₂⟩

/-- The product of two Lagrangian submodules is Lagrangian for `B₁.prod B₂`. -/
lemma IsLagrangian.prod (h₁ : IsLagrangian B₁ L₁) (h₂ : IsLagrangian B₂ L₂) :
    IsLagrangian (B₁.prod B₂) (L₁.prod L₂) :=
  isLagrangian_prod_iff.mpr ⟨h₁, h₂⟩

end Prod

section AlternatingMaximality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable {B : LinearMap.BilinForm R M} {L : Submodule R M}

/-- Adjoining a vector from `B.orthogonal L` to an isotropic submodule preserves isotropy for an
alternating form over a commutative ring. -/
lemma IsAlt.isIsotropic_sup_span_singleton (hB : B.IsAlt) (hL : IsIsotropic B L)
    {v : M} (hv : v ∈ B.orthogonal L) : IsIsotropic B (L ⊔ R ∙ v) :=
  LinearMap.BilinForm.IsRefl.sup_span_singleton_le_orthogonal hB.isRefl hL hv (hB v)

/-- Every maximal isotropic submodule for an alternating form over a commutative ring is
coisotropic, without any field, nondegeneracy, or finite-rank hypothesis. -/
lemma IsAlt.isCoisotropic_of_maximal_isIsotropic (hB : B.IsAlt) (h : Maximal (IsIsotropic B) L) :
    IsCoisotropic B L :=
  fun v hv ↦ h.2 (IsAlt.isIsotropic_sup_span_singleton hB h.1 hv) le_sup_left
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))

/-- For an alternating bilinear form over a commutative ring, a submodule is maximal among
isotropic submodules if and only if it is Lagrangian. -/
theorem maximal_isIsotropic_iff_isLagrangian (hB : B.IsAlt) :
    Maximal (IsIsotropic B) L ↔ IsLagrangian B L :=
  ⟨fun h ↦ isLagrangian_iff_isIsotropic_and_isCoisotropic.mpr
      ⟨h.1, IsAlt.isCoisotropic_of_maximal_isIsotropic hB h⟩,
    IsLagrangian.maximal_isIsotropic⟩

end AlternatingMaximality

section FiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : LinearMap.BilinForm K V} {L : Submodule K V}

/-- Every Lagrangian subspace of a finite-dimensional nondegenerate bilinear space is
half-dimensional: `2 * finrank K L = finrank K V`. -/
theorem IsLagrangian.two_mul_finrank (hL : IsLagrangian B L) (hnd : B.Nondegenerate) :
    2 * Module.finrank K L = Module.finrank K V := by
  have horth : Module.finrank K (B.orthogonal L) = Module.finrank K L := by rw [hL.orthogonal_eq]
  rw [B.finrank_orthogonal hnd L] at horth
  have hle := Submodule.finrank_le L
  omega

/-- An isotropic subspace of half the ambient dimension in a finite-dimensional nondegenerate
bilinear space is Lagrangian. -/
theorem IsIsotropic.isLagrangian_of_two_mul_finrank_eq (hL : IsIsotropic B L)
    (hnd : B.Nondegenerate) (hdim : 2 * Module.finrank K L = Module.finrank K V) :
    IsLagrangian B L := by
  rw [isLagrangian_iff_orthogonal_eq]
  refine (Submodule.eq_of_le_of_finrank_eq hL ?_).symm
  rw [B.finrank_orthogonal hnd L]
  omega

/-- A coisotropic subspace of half the ambient dimension in a finite-dimensional nondegenerate
bilinear space is Lagrangian. -/
theorem IsCoisotropic.isLagrangian_of_two_mul_finrank_eq (hL : IsCoisotropic B L)
    (hnd : B.Nondegenerate) (hdim : 2 * Module.finrank K L = Module.finrank K V) :
    IsLagrangian B L := by
  rw [isLagrangian_iff_orthogonal_eq]
  refine Submodule.eq_of_le_of_finrank_eq hL ?_
  rw [B.finrank_orthogonal hnd L]
  omega

/-- For a reflexive nondegenerate bilinear form in finite dimension, `B.orthogonal L` is
Lagrangian if and only if `L` is Lagrangian. -/
theorem isLagrangian_orthogonal_iff (hB : B.IsRefl) (hnd : B.Nondegenerate) :
    IsLagrangian B (B.orthogonal L) ↔ IsLagrangian B L := by
  rw [isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq,
    B.orthogonal_orthogonal hnd hB L, eq_comm]

end FiniteDimensional

section SymplecticFormBridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ω : TauCeti.SymplecticForm V} {L : Submodule ℝ V}

/-- Bridge identifying `PaperLib.LinearMap.BilinForm.IsIsotropic` on `ω.toBilinForm` with
`TauCeti.SymplecticForm.IsIsotropic`. -/
@[grind =]
theorem isIsotropic_toBilinForm_iff :
    IsIsotropic ω.toBilinForm L ↔ ω.IsIsotropic L := by
  rw [isIsotropic_iff_le, TauCeti.SymplecticForm.isIsotropic_iff_le,
    TauCeti.SymplecticForm.orthogonal_def]

/-- Bridge identifying `PaperLib.LinearMap.BilinForm.IsCoisotropic` on `ω.toBilinForm` with
`TauCeti.SymplecticForm.IsCoisotropic`. -/
@[grind =]
theorem isCoisotropic_toBilinForm_iff :
    IsCoisotropic ω.toBilinForm L ↔ ω.IsCoisotropic L := by
  rw [isCoisotropic_iff_le, TauCeti.SymplecticForm.isCoisotropic_iff_le,
    TauCeti.SymplecticForm.orthogonal_def]

/-- Bridge identifying `PaperLib.LinearMap.BilinForm.IsLagrangian` on `ω.toBilinForm` with
`TauCeti.SymplecticForm.IsLagrangian`. -/
@[grind =]
theorem isLagrangian_toBilinForm_iff :
    IsLagrangian ω.toBilinForm L ↔ ω.IsLagrangian L := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic, TauCeti.SymplecticForm.isLagrangian_iff,
    isIsotropic_toBilinForm_iff, isCoisotropic_toBilinForm_iff]

end SymplecticFormBridge

/-! ### Part B: Canonical Algebraic Cotangent Form and Graph Classification -/

section CotangentSectionsDefs

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The zero section `M × {0}` inside the algebraic cotangent module `M × Module.Dual R M`. -/
@[expose]
def cotangentZeroSection : Submodule R (M × Module.Dual R M) :=
  LinearMap.range (LinearMap.inl R M (Module.Dual R M))

/-- The cotangent fiber `{0} × M*` inside the algebraic cotangent module `M × Module.Dual R M`. -/
@[expose]
def cotangentFiber : Submodule R (M × Module.Dual R M) :=
  LinearMap.range (LinearMap.inr R M (Module.Dual R M))

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.cotangentZeroSection`. -/
lemma cotangentZeroSection_def :
    cotangentZeroSection R M = LinearMap.range (LinearMap.inl R M (Module.Dual R M)) := rfl

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.cotangentFiber`. -/
lemma cotangentFiber_def :
    cotangentFiber R M = LinearMap.range (LinearMap.inr R M (Module.Dual R M)) := rfl

end CotangentSectionsDefs

section CotangentSectionsMem

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Membership in `cotangentZeroSection R M` is vanishing of the covector component. -/
@[simp, grind =]
lemma mem_cotangentZeroSection_iff {x : M × Module.Dual R M} :
    x ∈ cotangentZeroSection R M ↔ x.2 = 0 := by
  rw [cotangentZeroSection_def, LinearMap.range_inl, LinearMap.mem_ker]
  rfl

/-- Membership in `cotangentFiber R M` is vanishing of the base component. -/
@[simp, grind =]
lemma mem_cotangentFiber_iff {x : M × Module.Dual R M} :
    x ∈ cotangentFiber R M ↔ x.1 = 0 := by
  rw [cotangentFiber_def, LinearMap.range_inr, LinearMap.mem_ker]
  rfl

end CotangentSectionsMem

section CotangentFormDefs

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical alternating bilinear form on `M × Module.Dual R M`, given by
`((v, α), (w, β)) ↦ β v - α w`. -/
@[expose]
def cotangent : LinearMap.BilinForm R (M × Module.Dual R M) :=
  (Module.Dual.eval R M).compl₁₂ (LinearMap.fst R M (Module.Dual R M))
      (LinearMap.snd R M (Module.Dual R M)) -
    (LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M).compl₁₂
      (LinearMap.snd R M (Module.Dual R M)) (LinearMap.fst R M (Module.Dual R M))

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.cotangent`. -/
lemma cotangent_def :
    cotangent R M =
      (Module.Dual.eval R M).compl₁₂ (LinearMap.fst R M (Module.Dual R M))
          (LinearMap.snd R M (Module.Dual R M)) -
        (LinearMap.id : Module.Dual R M →ₗ[R] Module.Dual R M).compl₁₂
          (LinearMap.snd R M (Module.Dual R M)) (LinearMap.fst R M (Module.Dual R M)) := rfl

end CotangentFormDefs

section CotangentFormLemmas

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Pointwise evaluation formula for `PaperLib.LinearMap.BilinForm.cotangent`. -/
@[simp, grind =]
lemma cotangent_apply (x y : M × Module.Dual R M) : cotangent R M x y = y.2 x.1 - x.2 y.1 := rfl

/-- The canonical cotangent bilinear form `cotangent R M` is alternating in every characteristic. -/
theorem isAlt_cotangent : (cotangent R M).IsAlt := fun x ↦ by simp

/-- The canonical cotangent bilinear form `cotangent R M` is reflexive. -/
theorem isRefl_cotangent : (cotangent R M).IsRefl := isAlt_cotangent.isRefl

/-- The right orthogonal complement of `cotangentZeroSection R M` under `cotangent R M`
is `cotangentZeroSection R M` itself. -/
@[simp]
theorem orthogonal_cotangentZeroSection :
    (cotangent R M).orthogonal (cotangentZeroSection R M) = cotangentZeroSection R M := by
  ext x
  rw [BilinForm.mem_orthogonal_iff, mem_cotangentZeroSection_iff]
  refine ⟨fun hx ↦ LinearMap.ext fun m ↦ ?_, fun hx y hy ↦ ?_⟩
  · simpa using hx (m, 0) (by simp)
  · rw [mem_cotangentZeroSection_iff] at hy
    simp [hx, hy]

/-- The zero section `M × {0}` is unconditionally Lagrangian for `cotangent R M`. -/
theorem isLagrangian_cotangentZeroSection :
    IsLagrangian (cotangent R M) (cotangentZeroSection R M) := by simp

/-- The cotangent fiber `{0} × M*` is unconditionally isotropic for `cotangent R M`. -/
theorem isIsotropic_cotangentFiber :
    IsIsotropic (cotangent R M) (cotangentFiber R M) :=
  isIsotropic_iff_forall.mpr fun x hx y hy ↦ by
    simp [mem_cotangentFiber_iff.mp hx, mem_cotangentFiber_iff.mp hy]

/-- The cotangent fiber `{0} × M*` is Lagrangian for `cotangent R M` if and only if
`Module.Dual R M` separates points of `M`. -/
theorem isLagrangian_cotangentFiber_iff :
    IsLagrangian (cotangent R M) (cotangentFiber R M) ↔
      ∀ x : M, (∀ α : Module.Dual R M, α x = 0) → x = 0 := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic]
  simp only [isIsotropic_cotangentFiber, true_and, isCoisotropic_iff_le]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem : (x, (0 : Module.Dual R M)) ∈ (cotangent R M).orthogonal (cotangentFiber R M) := by
      rw [BilinForm.mem_orthogonal_iff]
      intro y hy
      rw [mem_cotangentFiber_iff] at hy
      simp [hy, hx y.2]
    simpa using mem_cotangentFiber_iff.mp (h hmem)
  · rw [mem_cotangentFiber_iff]
    exact h x.1 fun α ↦ by simpa using BilinForm.mem_orthogonal_iff.mp hx (0, α) (by simp)

/-- When `M` is projective (in particular when `[Module.Free R M]`), `cotangentFiber R M` is
Lagrangian for `cotangent R M`. -/
theorem isLagrangian_cotangentFiber [Module.Projective R M] :
    IsLagrangian (cotangent R M) (cotangentFiber R M) :=
  isLagrangian_cotangentFiber_iff.mpr fun x ↦ (Module.forall_dual_apply_eq_zero_iff R x).mp

/-! ### Graph Orthogonal Identity and Transverse Lagrangian Classification -/

/-- **Cotangent graph orthogonal identity**: the `cotangent R M`-orthogonal complement of
`LinearMap.graph A` is `LinearMap.graph A.flip`. -/
@[simp]
theorem orthogonal_cotangent_graph (A : LinearMap.BilinForm R M) :
    (cotangent R M).orthogonal (LinearMap.graph A) = LinearMap.graph A.flip := by
  ext x
  rw [BilinForm.mem_orthogonal_iff, LinearMap.mem_graph_iff]
  refine ⟨fun h ↦ LinearMap.ext fun m ↦ ?_, fun hx y hy ↦ ?_⟩
  · simpa [sub_eq_zero] using h (m, A m) rfl
  · rw [LinearMap.mem_graph_iff] at hy
    simp [hx, hy]

private lemma graph_le_graph_iff {N : Type*} [AddCommMonoid N] [Module R N] {f g : M →ₗ[R] N} :
    LinearMap.graph f ≤ LinearMap.graph g ↔ f = g :=
  ⟨fun h ↦ LinearMap.ext fun m ↦
      (g.mem_graph_iff (m, f m)).mp (h ((f.mem_graph_iff (m, f m)).mpr rfl)),
    fun h ↦ h ▸ le_rfl⟩

/-- The graph of `A : LinearMap.BilinForm R M` is isotropic for `cotangent R M` iff `A.IsSymm`. -/
theorem isIsotropic_cotangent_graph_iff {A : LinearMap.BilinForm R M} :
    IsIsotropic (cotangent R M) (LinearMap.graph A) ↔ A.IsSymm := by
  rw [isIsotropic_iff_le, orthogonal_cotangent_graph, graph_le_graph_iff, BilinForm.isSymm_def]
  exact ⟨fun h x y ↦ LinearMap.congr_fun₂ h x y, fun h ↦ LinearMap.ext₂ h⟩

/-- The graph of `A : LinearMap.BilinForm R M` is coisotropic for `cotangent R M` iff `A.IsSymm`. -/
theorem isCoisotropic_cotangent_graph_iff {A : LinearMap.BilinForm R M} :
    IsCoisotropic (cotangent R M) (LinearMap.graph A) ↔ A.IsSymm := by
  rw [isCoisotropic_iff_le, orthogonal_cotangent_graph, graph_le_graph_iff, BilinForm.isSymm_def]
  exact ⟨fun h x y ↦ LinearMap.congr_fun₂ h y x, fun h ↦ LinearMap.ext₂ fun x y ↦ h y x⟩

/-- The graph of `A : LinearMap.BilinForm R M` is Lagrangian for `cotangent R M` iff `A.IsSymm`. -/
theorem isLagrangian_cotangent_graph_iff {A : LinearMap.BilinForm R M} :
    IsLagrangian (cotangent R M) (LinearMap.graph A) ↔ A.IsSymm := by
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic, isIsotropic_cotangent_graph_iff,
    isCoisotropic_cotangent_graph_iff, and_self]

/-- Every graph `LinearMap.graph A` is complementary to `cotangentFiber R M`. -/
theorem isCompl_graph_cotangentFiber (A : LinearMap.BilinForm R M) :
    IsCompl (LinearMap.graph A) (cotangentFiber R M) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxg hxf ↦ ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · rw [LinearMap.mem_graph_iff] at hxg
    rw [mem_cotangentFiber_iff] at hxf
    exact Prod.ext hxf (by simp [hxg, hxf])
  · intro x _
    refine Submodule.mem_sup.mpr ⟨(x.1, A x.1), rfl, (0, x.2 - A x.1), by simp, ?_⟩
    ext <;> simp

/-- **Transverse submodule characterization**: `L ≤ M × Module.Dual R M` is complementary to
`cotangentFiber R M` if and only if `L` is the graph of a unique `A : LinearMap.BilinForm R M`. -/
theorem isCompl_cotangentFiber_iff_existsUnique_graph
    {L : Submodule R (M × Module.Dual R M)} :
    IsCompl L (cotangentFiber R M) ↔ ∃! A : LinearMap.BilinForm R M, L = LinearMap.graph A := by
  refine ⟨fun hC ↦ ?_, fun ⟨A, hL, _⟩ ↦ hL ▸ isCompl_graph_cotangentFiber A⟩
  have hbij : Function.Bijective (Prod.fst ∘ L.subtype) := by
    refine ⟨fun u v huv ↦ Subtype.ext ?_, fun m ↦ ?_⟩
    · have hsub : (u - v : M × Module.Dual R M) ∈ cotangentFiber R M := by
        rw [mem_cotangentFiber_iff]
        exact sub_eq_zero.mpr huv
      exact sub_eq_zero.mp (Submodule.disjoint_def.mp hC.disjoint _ (u - v).property hsub)
    · obtain ⟨y, hy, z, hz, hyz⟩ :=
        Submodule.mem_sup.mp (hC.sup_eq_top ▸ Submodule.mem_top (x := (m, 0)))
      refine ⟨⟨y, hy⟩, ?_⟩
      have hz1 : z.1 = 0 := mem_cotangentFiber_iff.mp hz
      simpa [Function.comp_apply, hz1] using congrArg Prod.fst hyz
  obtain ⟨A, rfl⟩ := Submodule.exists_eq_graph hbij
  exact ⟨A, rfl, fun B hB ↦ graph_le_graph_iff.mp hB.symm.le⟩

/-- **Cotangent Lagrangian graph theorem**: `L ≤ M × Module.Dual R M` is Lagrangian for
`cotangent R M` and complementary to `cotangentFiber R M` if and only if `L` is the graph of a
symmetric bilinear form `A : LinearMap.BilinForm R M`. -/
theorem isLagrangian_and_isCompl_cotangentFiber_iff
    {L : Submodule R (M × Module.Dual R M)} :
    IsLagrangian (cotangent R M) L ∧ IsCompl L (cotangentFiber R M) ↔
      ∃ A : LinearMap.BilinForm R M, A.IsSymm ∧ L = LinearMap.graph A := by
  refine ⟨fun ⟨hLag, hC⟩ ↦ ?_, fun ⟨A, hSymm, hL⟩ ↦ ?_⟩
  · obtain ⟨A, rfl⟩ := (isCompl_cotangentFiber_iff_existsUnique_graph.mp hC).exists
    exact ⟨A, isLagrangian_cotangent_graph_iff.mp hLag, rfl⟩
  · exact ⟨hL ▸ isLagrangian_cotangent_graph_iff.mpr hSymm, hL ▸ isCompl_graph_cotangentFiber A⟩

end CotangentFormLemmas

section CotangentSymplecticBridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Over `ℝ`, `(TauCeti.cotangentSymplecticForm).toBilinForm` equals `cotangent ℝ V`. -/
@[simp]
theorem toBilinForm_cotangentSymplecticForm :
    (TauCeti.cotangentSymplecticForm (V := V)).toBilinForm = cotangent ℝ V :=
  LinearMap.ext₂ fun x y ↦
    (TauCeti.cotangentSymplecticForm_apply x y).trans (cotangent_apply x y).symm

end CotangentSymplecticBridge

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

section SeparationWitnessDefs

variable (R : Type*) [CommSemiring R]

/-- Standard diagonal symmetric bilinear form `(u, v) ↦ u 0 * v 0 + u 1 * v 1` on `Fin 2 → R`. -/
def cotangentSymmWitness : LinearMap.BilinForm R (Fin 2 → R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0) +
    (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1)

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.cotangentSymmWitness`. -/
lemma cotangentSymmWitness_def :
    cotangentSymmWitness R =
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 0) +
        (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 1) := by
  rfl

/-- Asymmetric bilinear form `(u, v) ↦ u 1 * v 0` on `Fin 2 → R`. -/
def cotangentAsymmWitness : LinearMap.BilinForm R (Fin 2 → R) :=
  (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)

/-- Definitional equality unfolding `PaperLib.LinearMap.BilinForm.cotangentAsymmWitness`. -/
lemma cotangentAsymmWitness_def :
    cotangentAsymmWitness R =
      (LinearMap.mul R R).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0) := by
  rfl

end SeparationWitnessDefs

section SeparationWitnessSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation formula for `PaperLib.LinearMap.BilinForm.cotangentSymmWitness`. -/
@[simp, grind =]
lemma cotangentSymmWitness_apply (u v : Fin 2 → R) :
    cotangentSymmWitness R u v = u 0 * v 0 + u 1 * v 1 := by
  rfl

/-- Evaluation formula for `PaperLib.LinearMap.BilinForm.cotangentAsymmWitness`. -/
@[simp, grind =]
lemma cotangentAsymmWitness_apply (u v : Fin 2 → R) :
    cotangentAsymmWitness R u v = u 1 * v 0 := by
  rfl

/-- The bilinear form `cotangentSymmWitness R` is symmetric over every commutative semiring. -/
lemma isSymm_cotangentSymmWitness : (cotangentSymmWitness R).IsSymm :=
  ⟨fun u v ↦ by simp [mul_comm]⟩

end SeparationWitnessSemiring

section SeparationWitnessRing

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, `cotangentAsymmWitness R` is not symmetric. -/
lemma not_isSymm_cotangentAsymmWitness : ¬ (cotangentAsymmWitness R).IsSymm := by
  intro h
  have heq := h.eq (Pi.single 1 1) (Pi.single 0 1)
  simp at heq

/-- Over any nontrivial commutative ring `R`, `LinearMap.graph (cotangentSymmWitness R)` is
Lagrangian for `cotangent R (Fin 2 → R)`, complementary to `cotangentFiber R (Fin 2 → R)`, and
distinct from `cotangentZeroSection R (Fin 2 → R)`. -/
theorem isLagrangian_graph_cotangentSymmWitness :
    IsLagrangian (cotangent R (Fin 2 → R)) (LinearMap.graph (cotangentSymmWitness R)) ∧
      IsCompl (LinearMap.graph (cotangentSymmWitness R)) (cotangentFiber R (Fin 2 → R)) ∧
      LinearMap.graph (cotangentSymmWitness R) ≠ cotangentZeroSection R (Fin 2 → R) := by
  refine ⟨isLagrangian_cotangent_graph_iff.mpr isSymm_cotangentSymmWitness,
    isCompl_graph_cotangentFiber (cotangentSymmWitness R), fun h ↦ ?_⟩
  let e₀ : Fin 2 → R := Pi.single 0 1
  have hmem : (e₀, cotangentSymmWitness R e₀) ∈ cotangentZeroSection R (Fin 2 → R) :=
    h ▸ ((cotangentSymmWitness R).mem_graph_iff (e₀, cotangentSymmWitness R e₀)).mpr rfl
  have h0 : cotangentSymmWitness R e₀ = 0 := mem_cotangentZeroSection_iff.mp hmem
  have hzero : cotangentSymmWitness R e₀ e₀ = 0 := by rw [h0, LinearMap.zero_apply]
  simp [e₀] at hzero

/-- Over any nontrivial commutative ring `R`, `LinearMap.graph (cotangentAsymmWitness R)` is
complementary to `cotangentFiber R (Fin 2 → R)` and is neither isotropic, coisotropic, nor
Lagrangian for `cotangent R (Fin 2 → R)`. -/
theorem not_isIsotropic_graph_cotangentAsymmWitness :
    IsCompl (LinearMap.graph (cotangentAsymmWitness R)) (cotangentFiber R (Fin 2 → R)) ∧
      ¬ IsIsotropic (cotangent R (Fin 2 → R)) (LinearMap.graph (cotangentAsymmWitness R)) ∧
      ¬ IsCoisotropic (cotangent R (Fin 2 → R)) (LinearMap.graph (cotangentAsymmWitness R)) ∧
      ¬ IsLagrangian (cotangent R (Fin 2 → R)) (LinearMap.graph (cotangentAsymmWitness R)) := by
  rw [isIsotropic_cotangent_graph_iff, isCoisotropic_cotangent_graph_iff,
    isLagrangian_cotangent_graph_iff]
  exact ⟨isCompl_graph_cotangentFiber (cotangentAsymmWitness R),
    not_isSymm_cotangentAsymmWitness, not_isSymm_cotangentAsymmWitness,
    not_isSymm_cotangentAsymmWitness⟩

end SeparationWitnessRing

section SeparationWitnessExists

variable (R : Type*) [CommRing R] [Nontrivial R]

/-- Existential positive witness: on `Fin 2 → R` over a nontrivial commutative ring `R`, there
exists a Lagrangian graph complementary to `cotangentFiber R (Fin 2 → R)` and distinct from
`cotangentZeroSection R (Fin 2 → R)`. -/
theorem exists_isLagrangian_cotangent_graph_ne_zeroSection :
    ∃ A : LinearMap.BilinForm R (Fin 2 → R),
      IsLagrangian (cotangent R (Fin 2 → R)) (LinearMap.graph A) ∧
        IsCompl (LinearMap.graph A) (cotangentFiber R (Fin 2 → R)) ∧
        LinearMap.graph A ≠ cotangentZeroSection R (Fin 2 → R) :=
  ⟨cotangentSymmWitness R, isLagrangian_graph_cotangentSymmWitness⟩

/-- Existential negative witness: on `Fin 2 → R` over a nontrivial commutative ring `R`, there
exists a submodule complementary to `cotangentFiber R (Fin 2 → R)` that is neither isotropic,
coisotropic, nor Lagrangian for `cotangent R (Fin 2 → R)`. -/
theorem exists_not_isIsotropic_cotangent_graph :
    ∃ L : Submodule R ((Fin 2 → R) × Module.Dual R (Fin 2 → R)),
      IsCompl L (cotangentFiber R (Fin 2 → R)) ∧
        ¬ IsIsotropic (cotangent R (Fin 2 → R)) L ∧
        ¬ IsCoisotropic (cotangent R (Fin 2 → R)) L ∧
        ¬ IsLagrangian (cotangent R (Fin 2 → R)) L :=
  ⟨LinearMap.graph (cotangentAsymmWitness R), not_isIsotropic_graph_cotangentAsymmWitness⟩

end SeparationWitnessExists

/-! ### Torsion-Module Cotangent Fiber Witness -/

section TorsionFiberWitness

private lemma dual_int_zmod_two_apply_eq_zero (α : Module.Dual ℤ (ZMod 2)) (x : ZMod 2) :
    α x = 0 := by
  have hx : x + x = 0 := by
    rw [← two_mul]
    exact zero_mul x
  have h2 : α x + α x = 0 := by rw [← map_add, hx, map_zero]
  omega

/-- The algebraic `ℤ`-dual `Module.Dual ℤ (ZMod 2)` of the torsion module `ZMod 2` is trivial,
since `ℤ` is torsion-free while every element of `ZMod 2` is annihilated by `2`. -/
theorem subsingleton_dual_int_zmod_two : Subsingleton (Module.Dual ℤ (ZMod 2)) :=
  ⟨fun α β ↦ LinearMap.ext fun x ↦
    (dual_int_zmod_two_apply_eq_zero α x).trans (dual_int_zmod_two_apply_eq_zero β x).symm⟩

/-- For `R = ℤ` and `M = ZMod 2`, the cotangent fiber `{0} × (ZMod 2)*` is the zero submodule. -/
theorem cotangentFiber_int_zmod_two_eq_bot : cotangentFiber ℤ (ZMod 2) = ⊥ := by
  ext x
  rw [mem_cotangentFiber_iff, Submodule.mem_bot]
  exact ⟨fun hx ↦ Prod.ext hx (LinearMap.ext (dual_int_zmod_two_apply_eq_zero x.2)),
    fun hx ↦ congrArg Prod.fst hx⟩

/-- For `R = ℤ` and `M = ZMod 2`, the zero section `ZMod 2 × {0}` is the full cotangent module. -/
theorem cotangentZeroSection_int_zmod_two_eq_top : cotangentZeroSection ℤ (ZMod 2) = ⊤ := by
  ext x
  simp only [mem_cotangentZeroSection_iff, Submodule.mem_top, iff_true]
  exact LinearMap.ext (dual_int_zmod_two_apply_eq_zero x.2)

/-- For `R = ℤ` and `M = ZMod 2`, the right orthogonal complement of `cotangentFiber ℤ (ZMod 2)`
under `cotangent ℤ (ZMod 2)` equals `cotangentZeroSection ℤ (ZMod 2)`. -/
@[simp]
theorem orthogonal_cotangentFiber_int_zmod_two :
    (cotangent ℤ (ZMod 2)).orthogonal (cotangentFiber ℤ (ZMod 2)) =
      cotangentZeroSection ℤ (ZMod 2) := by
  rw [cotangentFiber_int_zmod_two_eq_bot, BilinForm.orthogonal_bot,
    cotangentZeroSection_int_zmod_two_eq_top]

/-- For `R = ℤ` and `M = ZMod 2`, `cotangentFiber ℤ (ZMod 2)` is strictly contained in its right
orthogonal complement `cotangentZeroSection ℤ (ZMod 2)`. -/
theorem cotangentFiber_int_zmod_two_lt_orthogonal :
    cotangentFiber ℤ (ZMod 2) <
      (cotangent ℤ (ZMod 2)).orthogonal (cotangentFiber ℤ (ZMod 2)) := by
  refine lt_of_le_of_ne isIsotropic_cotangentFiber fun h ↦ ?_
  have hmem : ((1 : ZMod 2), (0 : Module.Dual ℤ (ZMod 2))) ∈ cotangentFiber ℤ (ZMod 2) := by
    rw [h, orthogonal_cotangentFiber_int_zmod_two, mem_cotangentZeroSection_iff]
  exact one_ne_zero (mem_cotangentFiber_iff.mp hmem)

/-- For `R = ℤ` and `M = ZMod 2`, `cotangentFiber ℤ (ZMod 2)` is not Lagrangian for
`cotangent ℤ (ZMod 2)`, witnessing that the dual point-separation hypothesis in
`isLagrangian_cotangentFiber_iff` is non-tautological. -/
theorem not_isLagrangian_cotangentFiber_int_zmod_two :
    ¬ IsLagrangian (cotangent ℤ (ZMod 2)) (cotangentFiber ℤ (ZMod 2)) :=
  fun h ↦ cotangentFiber_int_zmod_two_lt_orthogonal.ne h.orthogonal_eq.symm

/-- For `R = ℤ` and `M = ZMod 2`, `cotangentFiber ℤ (ZMod 2)` is isotropic yet not maximal among
isotropic submodules for `cotangent ℤ (ZMod 2)`. -/
theorem not_maximal_isIsotropic_cotangentFiber_int_zmod_two :
    ¬ Maximal (IsIsotropic (cotangent ℤ (ZMod 2))) (cotangentFiber ℤ (ZMod 2)) := by
  rw [maximal_isIsotropic_iff_isLagrangian isAlt_cotangent]
  exact not_isLagrangian_cotangentFiber_int_zmod_two

end TorsionFiberWitness

end PaperLib.LinearMap.BilinForm
