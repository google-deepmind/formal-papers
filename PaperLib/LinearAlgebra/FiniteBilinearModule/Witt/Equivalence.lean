module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Anisotropic

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Graph
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.Prod

/-!
# Relational composition of Lagrangians, Witt equivalence, and uniqueness of anisotropic cores

We define relational composition `lagrangianComp` of correspondences and prove via the four-factor
orthogonal-complement intersection law that composing quadratic Lagrangians preserves the
Lagrangian property. Defining Witt equivalence `WittEquiv A B` as metabolicity of `A ⊥ (-B)`, we
establish equivalence and congruence laws, Gauss-sign invariance, the canonical subquotient
Lagrangian correspondence `A ~_W (H⊥ / H)`, metabolic characterization via `zero`, stable isometry
characterizations (`wittEquiv_iff_exists_isometry_prod_metabolic` and its same-universe variant),
and nontrivial positive/negative witnesses.

Finally, we show that Witt equivalence between anisotropic finite quadratic modules is realized by
an isometry, yielding uniqueness up to isometry of maximal-isotropic orthogonal quotients and
anisotropic cores, together with the anisotropic-core criteria for Witt equivalence and
metabolicity.

## Main declarations

* `lagrangianComp`, `lagrangianComp_def`, `mem_lagrangianComp_iff`, `IsIsotropic.lagrangianComp`,
  `IsNondegenerate.isLagrangian_lagrangianComp`, `WittEquiv`, `wittEquiv_def`,
  `wittEquiv_iff_exists_isLagrangian`, `IsNondegenerate.wittEquiv_refl`, `wittEquiv_symm`,
  `wittEquiv_comm`, `IsNondegenerate.wittEquiv_trans`, `Isometry.wittEquiv`,
  `IsNondegenerate.wittEquiv_prod_assoc`, `Isometry.wittEquiv_iff`, `WittEquiv.prod`,
  `wittEquiv_neg_iff`, `WittEquiv.gaussSign_eq`, `subquotientCorrespondence`,
  `subquotientCorrespondence_def`, `mem_subquotientCorrespondence_iff`,
  `isIsotropic_subquotientCorrespondence`, `IsNondegenerate.isLagrangian_subquotientCorrespondence`,
  `IsNondegenerate.wittEquiv_orthogonalQuotient`, `IsNondegenerate.wittEquiv_anisotropicCore`,
  `wittEquiv_of_subsingleton_iff`, `wittEquiv_zero_iff`, `zero_wittEquiv_iff`,
  `IsNondegenerate.wittEquiv_prod_of_isMetabolic`,
  `IsNondegenerate.wittEquiv_iff_exists_isometry_prod_metabolic`,
  `IsNondegenerate.wittEquiv_iff_exists_isometry_prod_metabolic_sameUniverse`,
  `nontrivial_and_wittEquiv_not_isometric_dyadicU_oddCyclic_nine`,
  `nontrivial_and_not_wittEquiv_dyadicCyclic_one_dyadicU_one`: Lagrangian composition, Witt
  equivalence, subquotient correspondence, stable isometry, and witnesses.
* `WittEquiv.nonempty_isometry_of_isAnisotropic`,
  `IsNondegenerate.wittEquiv_iff_nonempty_isometry_of_isAnisotropic`,
  `IsNondegenerate.nonempty_isometry_orthogonalQuotient_of_maximal`,
  `IsNondegenerate.nonempty_isometry_orthogonalQuotient_anisotropicCore`,
  `IsNondegenerate.wittEquiv_iff_nonempty_isometry_anisotropicCore`,
  `IsNondegenerate.isMetabolic_iff_subsingleton_anisotropicCore`: uniqueness of anisotropic cores.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w t

namespace TauCeti.FiniteQuadraticModule

/-! ## Relational composition of Lagrangians and Witt equivalence -/

section WittEquiv

/-- Relational composite `L₁ ∘ L₂ := {(x, z) | ∃ y, (x, y) ∈ L₁ ∧ (y, z) ∈ L₂}`. -/
@[expose] def lagrangianComp {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
    [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]
    (L₁ : AddSubgroup (G₁ × G₂)) (L₂ : AddSubgroup (G₂ × G₃)) : AddSubgroup (G₁ × G₃) where
  carrier := {p : G₁ × G₃ | ∃ y : G₂, (p.1, y) ∈ L₁ ∧ (y, p.2) ∈ L₂}
  zero_mem' := ⟨0, L₁.zero_mem, L₂.zero_mem⟩
  add_mem' := fun ⟨y₁, h₁, h₁'⟩ ⟨y₂, h₂, h₂'⟩ ↦
    ⟨y₁ + y₂, L₁.add_mem h₁ h₂, L₂.add_mem h₁' h₂'⟩
  neg_mem' := fun ⟨y, h, h'⟩ ↦ ⟨-y, L₁.neg_mem h, L₂.neg_mem h'⟩

/-- Underlying carrier set of `lagrangianComp`. -/
theorem lagrangianComp_def {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
    [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]
    (L₁ : AddSubgroup (G₁ × G₂)) (L₂ : AddSubgroup (G₂ × G₃)) :
    (lagrangianComp L₁ L₂ : Set (G₁ × G₃)) =
      {p : G₁ × G₃ | ∃ y : G₂, (p.1, y) ∈ L₁ ∧ (y, p.2) ∈ L₂} := rfl

/-- Membership criterion for the relational composite `lagrangianComp L₁ L₂`. -/
@[simp, grind =]
theorem mem_lagrangianComp_iff {G₁ : Type u} {G₂ : Type v} {G₃ : Type w}
    [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]
    (L₁ : AddSubgroup (G₁ × G₂)) (L₂ : AddSubgroup (G₂ × G₃)) (p : G₁ × G₃) :
    p ∈ lagrangianComp L₁ L₂ ↔ ∃ y : G₂, (p.1, y) ∈ L₁ ∧ (y, p.2) ∈ L₂ := Iff.rfl

/-- Relational composition preserves quadratic isotropy without nondegeneracy assumptions. -/
theorem IsIsotropic.lagrangianComp {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    {C : FiniteQuadraticModule.{w}} {L₁ : AddSubgroup (A × B)} {L₂ : AddSubgroup (B × C)}
    (hL₁ : (A.prod B.neg).IsIsotropic L₁) (hL₂ : (B.prod C.neg).IsIsotropic L₂) :
    (A.prod C.neg).IsIsotropic (FiniteQuadraticModule.lagrangianComp L₁ L₂) := by
  rw [(A.prod C.neg).isIsotropic_def]
  rintro ⟨x, z⟩ ⟨y, hy₁, hy₂⟩
  have h₁ : A.quadratic x + -B.quadratic y = 0 := (A.prod B.neg).isIsotropic_def.mp hL₁ (x, y) hy₁
  have h₂ : B.quadratic y + -C.quadratic z = 0 := (B.prod C.neg).isIsotropic_def.mp hL₂ (y, z) hy₂
  change A.quadratic x + -C.quadratic z = 0
  calc
    A.quadratic x + -C.quadratic z =
        (A.quadratic x + -B.quadratic y) + (B.quadratic y + -C.quadratic z) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- **Relational composition of quadratic Lagrangians.** If `A`, `B`, `C` are nondegenerate,
`L₁ ≤ A × B` is a quadratic Lagrangian of `A ⊥ (-B)`, and `L₂ ≤ B × C` is a quadratic Lagrangian
of `B ⊥ (-C)`, then `lagrangianComp L₁ L₂` is a quadratic Lagrangian of `A ⊥ (-C)`. -/
theorem IsNondegenerate.isLagrangian_lagrangianComp {A : FiniteQuadraticModule.{u}}
    {B : FiniteQuadraticModule.{v}} {C : FiniteQuadraticModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate)
    {L₁ : AddSubgroup (A × B)} {L₂ : AddSubgroup (B × C)}
    (hL₁ : (A.prod B.neg).IsLagrangian L₁) (hL₂ : (B.prod C.neg).IsLagrangian L₂) :
    (A.prod C.neg).IsLagrangian (FiniteQuadraticModule.lagrangianComp L₁ L₂) := by
  have hiso := hL₁.isIsotropic.lagrangianComp hL₂.isIsotropic
  refine ((A.prod C.neg).isLagrangian_def _).mpr ⟨hiso, ?_⟩
  rw [(A.prod C.neg).toFiniteBilinearModule.isLagrangian_def]
  refine le_antisymm hiso.le_orthogonalComplement fun p hxz ↦ ?_
  let x : A := p.1
  let z : C := p.2
  let M := (A.prod B.neg).toFiniteBilinearModule.prod (B.prod C.neg).toFiniteBilinearModule
  have hM : M.IsNondegenerate :=
    ((A.prod B.neg).toFiniteBilinearModule.isNondegenerate_prod _).mpr
      ⟨(A.isNondegenerate_prod B.neg).mpr ⟨hA, B.isNondegenerate_neg.mpr hB⟩,
        (B.isNondegenerate_prod C.neg).mpr ⟨hB, C.isNondegenerate_neg.mpr hC⟩⟩
  let L₁' : AddSubgroup (A.prod B.neg).toFiniteBilinearModule := L₁
  let L₂' : AddSubgroup (B.prod C.neg).toFiniteBilinearModule := L₂
  let P : AddSubgroup M := L₁'.prod L₂'
  have hP : M.IsLagrangian P :=
    ((A.prod B.neg).toFiniteBilinearModule.isLagrangian_prod_iff
      (B.prod C.neg).toFiniteBilinearModule L₁' L₂').mpr
      ⟨hL₁.toFiniteBilinearModule, hL₂.toFiniteBilinearModule⟩
  let ιB : B →+ M :=
    ((0 : B →+ A).prod (AddMonoidHom.id B)).prod ((AddMonoidHom.id B).prod (0 : B →+ C))
  let N : AddSubgroup M := ιB.range
  let u : M := ((x, (0 : B)), ((0 : B), z))
  have hu : u ∈ M.orthogonalComplement (P ⊓ M.orthogonalComplement N) := by
    rw [M.mem_orthogonalComplement_iff]
    rintro ⟨⟨(a : A), (b₁ : B)⟩, ⟨(b₂ : B), (c : C)⟩⟩ hw
    obtain ⟨hwP, hwN⟩ := AddSubgroup.mem_inf.mp hw
    have hb : b₁ = b₂ :=
      FiniteBilinearModule.IsNondegenerate.injective hB <|
        AddMonoidHom.ext fun y ↦ by
      have htest := (M.mem_orthogonalComplement_iff N _).mp hwN (ιB y) ⟨y, rfl⟩
      change ((A.toFiniteBilinearModule.pairing a 0 + -B.toFiniteBilinearModule.pairing b₁ y) +
        (B.toFiniteBilinearModule.pairing b₂ y + -C.toFiniteBilinearModule.pairing c 0)) = 0
        at htest
      rw [FiniteBilinearModule.pairing_zero_right, FiniteBilinearModule.pairing_zero_right,
        neg_zero, zero_add, add_zero, neg_add_eq_zero] at htest
      exact htest
    subst hb
    obtain ⟨haL₁, hcL₂⟩ := AddSubgroup.mem_prod.mp hwP
    have hpair := ((A.prod C.neg).toFiniteBilinearModule.mem_orthogonalComplement_iff _ p).mp
      hxz (a, c) ⟨b₁, haL₁, hcL₂⟩
    change (A.toFiniteBilinearModule.pairing x a + -B.toFiniteBilinearModule.pairing 0 b₁) +
      (B.toFiniteBilinearModule.pairing 0 b₁ + -C.toFiniteBilinearModule.pairing z c) = 0
    rw [FiniteBilinearModule.pairing_zero_left, neg_zero, add_zero, zero_add]
    exact hpair
  rw [hM.orthogonalComplement_inf P (M.orthogonalComplement N), ← M.isLagrangian_def P |>.mp hP,
    hM.orthogonalComplement_orthogonalComplement N] at hu
  obtain ⟨⟨⟨a, b₁⟩, ⟨b₂, c⟩⟩, hpP, _, ⟨y, rfl⟩, hsum⟩ := AddSubgroup.mem_sup.mp hu
  have hx_eq : a = x := (add_zero a).symm.trans (congrArg (fun w : M ↦ w.1.1) hsum)
  have hz_eq : c = z := (add_zero c).symm.trans (congrArg (fun w : M ↦ w.2.2) hsum)
  have hb₁_eq : b₁ = -y := eq_neg_of_add_eq_zero_left (congrArg (fun w : M ↦ w.1.2) hsum)
  have hb₂_eq : b₂ = -y := eq_neg_of_add_eq_zero_left (congrArg (fun w : M ↦ w.2.1) hsum)
  subst hx_eq; subst hz_eq; subst hb₁_eq; subst hb₂_eq
  obtain ⟨h₁, h₂⟩ := AddSubgroup.mem_prod.mp hpP
  exact ⟨-y, h₁, h₂⟩

/-- Two finite quadratic modules `A` and `B` are **Witt equivalent** (`A ~_W B`) if `A ⊥ (-B)` is
metabolic. -/
def WittEquiv (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) : Prop :=
  (A.prod B.neg).IsMetabolic

/-- Unfolded definition of `WittEquiv` as metabolicity of `A ⊥ (-B)`. -/
theorem wittEquiv_def (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) :
    WittEquiv A B ↔ (A.prod B.neg).IsMetabolic := Iff.rfl

/-- `WittEquiv A B` holds iff `A ⊥ (-B)` admits a quadratic Lagrangian correspondence. -/
theorem wittEquiv_iff_exists_isLagrangian (A : FiniteQuadraticModule.{u})
    (B : FiniteQuadraticModule.{v}) :
    WittEquiv A B ↔ ∃ L : AddSubgroup (A × B), (A.prod B.neg).IsLagrangian L :=
  (A.prod B.neg).isMetabolic_def

/-- Reflexivity of Witt equivalence on nondegenerate finite quadratic modules. -/
theorem IsNondegenerate.wittEquiv_refl {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    WittEquiv A A :=
  hA.isMetabolic_prod_neg

private def prodNegSwapIsometry (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) :
    Isometry (A.prod B.neg).neg (B.prod A.neg) where
  toLinearEquiv := LinearEquiv.prodComm ℤ A B
  map_app' := fun ⟨x, y⟩ ↦ by
    change B.quadratic y + -A.quadratic x = -(A.quadratic x + -B.quadratic y); abel

/-- Symmetry of Witt equivalence. -/
@[symm]
theorem wittEquiv_symm {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (h : WittEquiv A B) : WittEquiv B A :=
  (prodNegSwapIsometry A B).isMetabolic_iff.mp ((isMetabolic_neg_iff (A.prod B.neg)).mpr h)

/-- Symmetry equivalence for `WittEquiv`. -/
theorem wittEquiv_comm (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) :
    WittEquiv A B ↔ WittEquiv B A :=
  ⟨wittEquiv_symm, wittEquiv_symm⟩

/-- Transitivity of Witt equivalence across nondegenerate finite quadratic modules. -/
theorem IsNondegenerate.wittEquiv_trans {A : FiniteQuadraticModule.{u}}
    {B : FiniteQuadraticModule.{v}} {C : FiniteQuadraticModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate)
    (hAB : WittEquiv A B) (hBC : WittEquiv B C) : WittEquiv A C := by
  obtain ⟨L₁, hL₁⟩ := (wittEquiv_iff_exists_isLagrangian A B).mp hAB
  obtain ⟨L₂, hL₂⟩ := (wittEquiv_iff_exists_isLagrangian B C).mp hBC
  exact (wittEquiv_iff_exists_isLagrangian A C).mpr
    ⟨lagrangianComp L₁ L₂, isLagrangian_lagrangianComp hA hB hC hL₁ hL₂⟩

/-- Any isometry from a nondegenerate module `A` onto `B` induces `WittEquiv A B`. -/
theorem Isometry.wittEquiv {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (e : Isometry A B) (hA : A.IsNondegenerate) : WittEquiv A B :=
  (wittEquiv_iff_exists_isLagrangian A B).mpr ⟨(e.toAddEquiv : A →+ B).graph,
    (A.isLagrangian_graph_iff B.neg e.toAddEquiv hA).mpr fun x ↦
      (B.neg_quadratic (e x)).trans (congrArg Neg.neg (e.map_app x))⟩

/-- Associativity of orthogonal sums up to Witt equivalence. -/
theorem IsNondegenerate.wittEquiv_prod_assoc {A : FiniteQuadraticModule.{u}}
    {B : FiniteQuadraticModule.{v}} {C : FiniteQuadraticModule.{w}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (hC : C.IsNondegenerate) :
    WittEquiv ((A.prod B).prod C) (A.prod (B.prod C)) :=
  Isometry.wittEquiv (QuadraticMap.IsometryEquiv.prodAssoc A.quadratic B.quadratic C.quadratic)
    (((A.prod B).isNondegenerate_prod C).mpr ⟨(A.isNondegenerate_prod B).mpr ⟨hA, hB⟩, hC⟩)

private def negCongrIsometry {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (e : Isometry A B) : Isometry A.neg B.neg where
  toLinearEquiv := e.toLinearEquiv
  map_app' x := congrArg Neg.neg (e.map_app x)

/-- Quadratic isometries in both arguments preserve and reflect Witt equivalence. -/
theorem Isometry.wittEquiv_iff {A₁ : FiniteQuadraticModule.{u}} {A₂ : FiniteQuadraticModule.{v}}
    {B₁ : FiniteQuadraticModule.{w}} {B₂ : FiniteQuadraticModule.{t}}
    (eA : Isometry A₁ A₂) (eB : Isometry B₁ B₂) :
    WittEquiv A₁ B₁ ↔ WittEquiv A₂ B₂ :=
  Isometry.isMetabolic_iff (eA.prod (negCongrIsometry eB))

private def prodProdNegInterchangeIsometry (A₁ : FiniteQuadraticModule.{u})
    (A₂ : FiniteQuadraticModule.{w}) (B₁ : FiniteQuadraticModule.{v})
    (B₂ : FiniteQuadraticModule.{t}) :
    Isometry ((A₁.prod B₁.neg).prod (A₂.prod B₂.neg))
      ((A₁.prod A₂).prod (B₁.prod B₂).neg) where
  toLinearEquiv := (AddEquiv.prodProdProdComm A₁ B₁ A₂ B₂).toIntLinearEquiv
  map_app' := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ ↦ by
    change (A₁.quadratic a₁ + A₂.quadratic a₂) + -(B₁.quadratic b₁ + B₂.quadratic b₂) =
      (A₁.quadratic a₁ + -B₁.quadratic b₁) + (A₂.quadratic a₂ + -B₂.quadratic b₂); abel

/-- Witt equivalence is compatible with orthogonal direct sums. -/
theorem WittEquiv.prod {A₁ : FiniteQuadraticModule.{u}} {B₁ : FiniteQuadraticModule.{v}}
    {A₂ : FiniteQuadraticModule.{w}} {B₂ : FiniteQuadraticModule.{t}}
    (h₁ : WittEquiv A₁ B₁) (h₂ : WittEquiv A₂ B₂) :
    WittEquiv (A₁.prod A₂) (B₁.prod B₂) :=
  (prodProdNegInterchangeIsometry A₁ A₂ B₁ B₂).isMetabolic_iff.mp (IsMetabolic.prod h₁ h₂)

private def negProdNegNegIsometry (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) :
    Isometry (A.prod B.neg).neg (A.neg.prod B.neg.neg) where
  toLinearEquiv := LinearEquiv.refl ℤ (A × B)
  map_app' := fun ⟨x, y⟩ ↦ by
    change -A.quadratic x + -(-B.quadratic y) = -(A.quadratic x + -B.quadratic y); abel

/-- Witt equivalence is compatible with form negation. -/
@[simp, grind =]
theorem wittEquiv_neg_iff (A : FiniteQuadraticModule.{u}) (B : FiniteQuadraticModule.{v}) :
    WittEquiv A.neg B.neg ↔ WittEquiv A B :=
  (negProdNegNegIsometry A B).isMetabolic_iff.symm.trans (isMetabolic_neg_iff (A.prod B.neg))

/-- Witt-equivalent nondegenerate finite quadratic modules have equal modulo-`8` Gauss signs. -/
theorem WittEquiv.gaussSign_eq {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) (h : WittEquiv A B) :
    A.gaussSign = B.gaussSign := by
  have h0 : (A.prod B.neg).gaussSign = 0 := gaussSign_eq_zero_of_isMetabolic h
  rw [gaussSign_prod hA (B.isNondegenerate_neg.mpr hB), gaussSign_neg, add_neg_eq_zero] at h0
  exact h0

/-! ### Subquotient correspondence, metabolic characterization, and stable isometry -/

/-- Canonical correspondence subgroup `Γ_H := {(x, π_H(x)) : x ∈ H⊥} ≤ A × (H⊥ / H)`. -/
@[expose] noncomputable def subquotientCorrespondence (A : FiniteQuadraticModule.{u})
    (H : AddSubgroup A) (hH : A.IsIsotropic H) : AddSubgroup (A × A.orthogonalQuotient H hH) :=
  ((A.toFiniteBilinearModule.orthogonalComplement H).subtype.prod
    (A.orthogonalQuotientMk H hH)).range

/-- Explicit range definition of `subquotientCorrespondence`. -/
theorem subquotientCorrespondence_def (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (hH : A.IsIsotropic H) :
    A.subquotientCorrespondence H hH =
      ((A.toFiniteBilinearModule.orthogonalComplement H).subtype.prod
        (A.orthogonalQuotientMk H hH)).range := rfl

/-- Membership criterion for the canonical subquotient correspondence subgroup `Γ_H`. -/
@[simp, grind =]
theorem mem_subquotientCorrespondence_iff (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (hH : A.IsIsotropic H) (p : A × A.orthogonalQuotient H hH) :
    p ∈ A.subquotientCorrespondence H hH ↔
      ∃ hx : p.1 ∈ A.toFiniteBilinearModule.orthogonalComplement H,
        A.orthogonalQuotientMk H hH ⟨p.1, hx⟩ = p.2 := by
  rw [subquotientCorrespondence_def, AddMonoidHom.mem_range]
  refine ⟨?_, fun ⟨hx, hmk⟩ ↦ ⟨⟨p.1, hx⟩, Prod.ext rfl hmk⟩⟩
  rintro ⟨⟨x₁, hx₁⟩, hxp⟩
  have hx1 : x₁ = p.1 := congrArg Prod.fst hxp
  subst hx1
  exact ⟨hx₁, congrArg Prod.snd hxp⟩

/-- `subquotientCorrespondence A H hH` is quadratically isotropic in `A ⊥ -(H⊥ / H)`. -/
theorem isIsotropic_subquotientCorrespondence (A : FiniteQuadraticModule.{u}) (H : AddSubgroup A)
    (hH : A.IsIsotropic H) :
    (A.prod (A.orthogonalQuotient H hH).neg).IsIsotropic
      (A.subquotientCorrespondence H hH) := by
  refine ((A.prod (A.orthogonalQuotient H hH).neg).isIsotropic_def).mpr fun p hxp ↦ ?_
  obtain ⟨hx, hmk⟩ := (A.mem_subquotientCorrespondence_iff H hH p).mp hxp
  change A.quadratic p.1 + -(A.orthogonalQuotient H hH).quadratic p.2 = 0
  rw [← hmk, A.orthogonalQuotient_quadratic_mk H hH ⟨p.1, hx⟩, add_neg_cancel]

/-- **Canonical subquotient Lagrangian correspondence.** For nondegenerate `A` and
quadratic-isotropic `H ≤ A`, `subquotientCorrespondence A H hH` is a quadratic Lagrangian of
`A ⊥ -(H⊥ / H)`. -/
theorem IsNondegenerate.isLagrangian_subquotientCorrespondence {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (H : AddSubgroup A) (hH : A.IsIsotropic H) :
    (A.prod (A.orthogonalQuotient H hH).neg).IsLagrangian
      (A.subquotientCorrespondence H hH) := by
  let Q := A.orthogonalQuotient H hH
  have hQ : Q.IsNondegenerate := hA.isNondegenerate_orthogonalQuotient hH
  have hnd : (A.prod Q.neg).IsNondegenerate :=
    (A.isNondegenerate_prod Q.neg).mpr ⟨hA, Q.isNondegenerate_neg.mpr hQ⟩
  let φ := (A.toFiniteBilinearModule.orthogonalComplement H).subtype.prod
    (A.orthogonalQuotientMk H hH)
  have hφ_inj : Function.Injective φ := fun _ _ hxy ↦ Subtype.ext (congrArg Prod.fst hxy)
  have hcard_range : Nat.card (A.subquotientCorrespondence H hH) =
      Nat.card (A.toFiniteBilinearModule.orthogonalComplement H) :=
    Nat.card_congr (Equiv.ofInjective φ hφ_inj).symm
  have hmul₁ := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement hA H
  have hmul₂ := hA.card_orthogonalQuotient_mul_card_sq hH
  have hsq : Nat.card (A.subquotientCorrespondence H hH) ^ 2 = Nat.card (A.prod Q.neg) := by
    have hA_eq : Nat.card (A.prod Q.neg) = Nat.card A * Nat.card Q := Nat.card_prod A Q
    rw [hcard_range, hA_eq]
    refine Nat.mul_left_cancel (pow_pos (Nat.card_pos (α := H)) 2) ?_
    calc
      Nat.card H ^ 2 * Nat.card (A.toFiniteBilinearModule.orthogonalComplement H) ^ 2
          = (Nat.card H * Nat.card (A.toFiniteBilinearModule.orthogonalComplement H)) ^ 2 := by
            ring
      _ = Nat.card A * Nat.card A := by rw [hmul₁, pow_two]
      _ = Nat.card A * (Nat.card Q * Nat.card H ^ 2) := by rw [← hmul₂]
      _ = Nat.card H ^ 2 * (Nat.card A * Nat.card Q) := by ring
  exact (A.isIsotropic_subquotientCorrespondence H hH).isLagrangian_of_card_sq_eq hnd hsq

/-- Every nondegenerate `A` is Witt equivalent to `H⊥ / H` for any quadratic-isotropic `H`. -/
theorem IsNondegenerate.wittEquiv_orthogonalQuotient {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A} (hH : A.IsIsotropic H) :
    WittEquiv A (A.orthogonalQuotient H hH) :=
  (wittEquiv_iff_exists_isLagrangian _ _).mpr ⟨_, hA.isLagrangian_subquotientCorrespondence H hH⟩

/-- Every nondegenerate finite quadratic module is Witt equivalent to its anisotropic core. -/
theorem IsNondegenerate.wittEquiv_anisotropicCore {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) : WittEquiv A A.anisotropicCore :=
  hA.wittEquiv_orthogonalQuotient A.isIsotropic_maximalIsotropicSubgroup

/-- `A` is Witt equivalent to a subsingleton module `B` if and only if `A` is metabolic. -/
theorem wittEquiv_of_subsingleton_iff (A : FiniteQuadraticModule.{u})
    (B : FiniteQuadraticModule.{v}) [Subsingleton B] :
    WittEquiv A B ↔ A.IsMetabolic := by
  have : Subsingleton B.neg := ‹Subsingleton B›
  exact (prodSubsingletonRightIsometry A B.neg).isMetabolic_iff

/-- A finite quadratic module is Witt equivalent to `zero` if and only if it is metabolic. -/
@[simp, grind =] theorem wittEquiv_zero_iff (A : FiniteQuadraticModule.{u}) :
    WittEquiv A zero ↔ A.IsMetabolic := wittEquiv_of_subsingleton_iff A zero

/-- `zero` is Witt equivalent to a finite quadratic module if and only if the module is
metabolic. -/
@[simp, grind =] theorem zero_wittEquiv_iff (A : FiniteQuadraticModule.{u}) :
    WittEquiv zero A ↔ A.IsMetabolic := (wittEquiv_comm zero A).trans (wittEquiv_zero_iff A)

/-- Absorbing a metabolic summand preserves the Witt equivalence class of a nondegenerate module. -/
theorem IsNondegenerate.wittEquiv_prod_of_isMetabolic {A : FiniteQuadraticModule.{u}}
    {M : FiniteQuadraticModule.{v}} (hA : A.IsNondegenerate) (hM : M.IsMetabolic) :
    WittEquiv (A.prod M) A :=
  (Isometry.wittEquiv_iff (QuadraticMap.IsometryEquiv.refl (A.prod M).quadratic)
    (prodSubsingletonRightIsometry A zero)).mp
    (hA.wittEquiv_refl.prod ((wittEquiv_zero_iff M).mpr hM))

private theorem wittEquiv_of_isometry_prod_metabolic
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    {M₁ : FiniteQuadraticModule.{w}} {M₂ : FiniteQuadraticModule.{t}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate)
    (hM₁nd : M₁.IsNondegenerate) (hM₂nd : M₂.IsNondegenerate)
    (hM₁ : M₁.IsMetabolic) (hM₂ : M₂.IsMetabolic)
    (e : Isometry (A.prod M₁) (B.prod M₂)) : WittEquiv A B := by
  have hAM₁nd : (A.prod M₁).IsNondegenerate := (A.isNondegenerate_prod M₁).mpr ⟨hA, hM₁nd⟩
  have hBM₂nd : (B.prod M₂).IsNondegenerate := (B.isNondegenerate_prod M₂).mpr ⟨hB, hM₂nd⟩
  exact hA.wittEquiv_trans hAM₁nd hB (wittEquiv_symm (hA.wittEquiv_prod_of_isMetabolic hM₁))
    (hAM₁nd.wittEquiv_trans hBM₂nd hB (Isometry.wittEquiv e hAM₁nd)
      (hB.wittEquiv_prod_of_isMetabolic hM₂))

/-- **Stable isometry characterization of Witt equivalence (small metabolic witnesses).** -/
theorem IsNondegenerate.wittEquiv_iff_exists_isometry_prod_metabolic
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    WittEquiv A B ↔
      ∃ M₁ M₂ : FiniteQuadraticModule.{0},
        M₁.IsNondegenerate ∧ M₂.IsNondegenerate ∧ M₁.IsMetabolic ∧ M₂.IsMetabolic ∧
          Nonempty (Isometry (A.prod M₁) (B.prod M₂)) :=
  ⟨fun hAB ↦ ⟨(B.prod B.neg).smallModel, (A.prod B.neg).smallModel,
      ((B.isNondegenerate_prod B.neg).mpr ⟨hB, B.isNondegenerate_neg.mpr hB⟩).smallModel,
      ((A.isNondegenerate_prod B.neg).mpr ⟨hA, B.isNondegenerate_neg.mpr hB⟩).smallModel,
      (isMetabolic_smallModel_iff _).mpr hB.isMetabolic_prod_neg,
      (isMetabolic_smallModel_iff _).mpr hAB,
      ⟨((QuadraticMap.IsometryEquiv.refl A.quadratic).prod
          (B.prod B.neg).smallModelIsometry).trans
        ((QuadraticMap.IsometryEquiv.prodLeftComm A.quadratic B.quadratic B.neg.quadratic).trans
          ((QuadraticMap.IsometryEquiv.refl B.quadratic).prod
            (A.prod B.neg).smallModelIsometry.symm))⟩⟩,
    fun ⟨_, _, hM₁nd, hM₂nd, hM₁, hM₂, ⟨e⟩⟩ ↦
      wittEquiv_of_isometry_prod_metabolic hA hB hM₁nd hM₂nd hM₁ hM₂ e⟩

/-- **Same-universe stable isometry characterization of Witt equivalence.** -/
theorem IsNondegenerate.wittEquiv_iff_exists_isometry_prod_metabolic_sameUniverse
    {A B : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    WittEquiv A B ↔
      ∃ M₁ M₂ : FiniteQuadraticModule.{u},
        M₁.IsNondegenerate ∧ M₂.IsNondegenerate ∧ M₁.IsMetabolic ∧ M₂.IsMetabolic ∧
          Nonempty (Isometry (A.prod M₁) (B.prod M₂)) :=
  ⟨fun hAB ↦ ⟨B.prod B.neg, A.prod B.neg,
      (B.isNondegenerate_prod B.neg).mpr ⟨hB, B.isNondegenerate_neg.mpr hB⟩,
      (A.isNondegenerate_prod B.neg).mpr ⟨hA, B.isNondegenerate_neg.mpr hB⟩,
      hB.isMetabolic_prod_neg, hAB,
      ⟨QuadraticMap.IsometryEquiv.prodLeftComm A.quadratic B.quadratic B.neg.quadratic⟩⟩,
    fun ⟨_, _, hM₁nd, hM₂nd, hM₁, hM₂, ⟨e⟩⟩ ↦
      wittEquiv_of_isometry_prod_metabolic hA hB hM₁nd hM₂nd hM₁ hM₂ e⟩

/-- Positive `[Nontrivial]` non-isometric witness for `WittEquiv`: `dyadicU 1` and
`oddCyclic 9 _ 1` are nontrivial, nondegenerate, non-isometric, and Witt equivalent. -/
theorem nontrivial_and_wittEquiv_not_isometric_dyadicU_oddCyclic_nine :
    Nontrivial (dyadicU 1) ∧ Nontrivial (oddCyclic 9 (by decide) 1) ∧
      WittEquiv (dyadicU 1) (oddCyclic 9 (by decide) 1) ∧
      ¬ Nonempty (Isometry (dyadicU 1) (oddCyclic 9 (by decide) 1)) := by
  obtain ⟨hnt9, hnd9, hmet9, _⟩ := isMetabolic_and_not_hyperbolic_oddCyclic_nine.{0}
  refine ⟨nontrivial_and_not_isAnisotropic_dyadicU_one.1, hnt9,
    (isNondegenerate_dyadicU 1).wittEquiv_trans isNondegenerate_zero hnd9
      ((wittEquiv_zero_iff _).mpr (isMetabolic_dyadicU 1)) ((zero_wittEquiv_iff _).mpr hmet9), ?_⟩
  rintro ⟨e⟩
  have hcard := Nat.card_congr e.toLinearEquiv.toEquiv
  rw [natCard_dyadicU, natCard_oddCyclic] at hcard
  omega

/-- Negative `[Nontrivial]` witness for `WittEquiv`: `dyadicCyclic 1 1` and `dyadicU 1`. -/
theorem nontrivial_and_not_wittEquiv_dyadicCyclic_one_dyadicU_one :
    Nontrivial (dyadicCyclic 1 1) ∧ Nontrivial (dyadicU 1) ∧
      ¬ WittEquiv (dyadicCyclic 1 1) (dyadicU 1) := by
  refine ⟨nontrivial_and_isAnisotropic_dyadicCyclic_one.1,
    nontrivial_and_not_isAnisotropic_dyadicU_one.1, fun h ↦ ?_⟩
  have hsign := h.gaussSign_eq ((isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one)
    (isNondegenerate_dyadicU 1)
  rw [gaussSign_dyadicCyclic 1 odd_one, gaussSign_dyadicU] at hsign
  exact (by decide : ((1 + 4 * (1 : ℕ) * (((1 : ℤ) ^ 2 - 1) / 8) : ℤ) : ZMod 8) ≠ 0) hsign

end WittEquiv

/-! ## Uniqueness of anisotropic cores -/

section AnisotropicCoreUniqueness

/-- Any Witt equivalence between two anisotropic finite quadratic modules is realized by an
isometry. -/
theorem WittEquiv.nonempty_isometry_of_isAnisotropic {A : FiniteQuadraticModule.{u}}
    {B : FiniteQuadraticModule.{v}} (h : WittEquiv A B)
    (hA : A.IsAnisotropic) (hB : B.IsAnisotropic) :
    Nonempty (Isometry A B) := by
  obtain ⟨L, hL⟩ := (wittEquiv_iff_exists_isLagrangian A B).mp h
  have hleft : ∀ x : A, (x, (0 : B.neg)) ∈ L → x = 0 := fun x hx ↦ by
    have hq := (A.prod B.neg).isIsotropic_def.mp hL.isIsotropic (x, 0) hx
    rw [A.prod_quadratic B.neg, B.neg.quadratic.map_zero, add_zero] at hq
    exact hA.eq_zero_of_quadratic_eq_zero hq
  have hright : ∀ y : B.neg, ((0 : A), y) ∈ L → y = 0 := fun (y : B) hy ↦ by
    have hq := (A.prod B.neg).isIsotropic_def.mp hL.isIsotropic (0, y) hy
    change A.quadratic 0 + -B.quadratic y = 0 at hq
    rw [A.quadratic.map_zero, zero_add, neg_eq_zero] at hq
    exact hB.eq_zero_of_quadratic_eq_zero hq
  obtain ⟨e, _⟩ := A.exists_isometry_neg_mem_iff_of_isLagrangian B.neg hL hleft hright
  exact ⟨e.trans (Isometry.ofEq (neg_neg B))⟩

/-- **Witt equivalence on anisotropic modules is isometry.** -/
theorem IsNondegenerate.wittEquiv_iff_nonempty_isometry_of_isAnisotropic
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hA_aniso : A.IsAnisotropic) (hB_aniso : B.IsAnisotropic) :
    WittEquiv A B ↔ Nonempty (Isometry A B) :=
  ⟨fun h ↦ h.nonempty_isometry_of_isAnisotropic hA_aniso hB_aniso,
    fun ⟨e⟩ ↦ Isometry.wittEquiv e hA⟩

/-- **Uniqueness of maximal-isotropic orthogonal quotients.** Any two maximal quadratic-isotropic
subgroups `H₁, H₂` of a nondegenerate module `A` yield isometric quotients `H₁⊥ / H₁ ≅ H₂⊥ / H₂`. -/
theorem IsNondegenerate.nonempty_isometry_orthogonalQuotient_of_maximal
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H₁ H₂ : AddSubgroup A} (hH₁ : Maximal A.IsIsotropic H₁) (hH₂ : Maximal A.IsIsotropic H₂) :
    Nonempty (Isometry (A.orthogonalQuotient H₁ hH₁.prop) (A.orthogonalQuotient H₂ hH₂.prop)) := by
  have hQ₁nd := hA.isNondegenerate_orthogonalQuotient hH₁.prop
  have hQ₂nd := hA.isNondegenerate_orthogonalQuotient hH₂.prop
  exact (hQ₁nd.wittEquiv_trans hA hQ₂nd (wittEquiv_symm (hA.wittEquiv_orthogonalQuotient hH₁.prop))
    (hA.wittEquiv_orthogonalQuotient hH₂.prop)).nonempty_isometry_of_isAnisotropic
      ((isAnisotropic_orthogonalQuotient_iff_maximal hH₁.prop).mpr hH₁)
      ((isAnisotropic_orthogonalQuotient_iff_maximal hH₂.prop).mpr hH₂)

/-- For maximal quadratic-isotropic `H ≤ A` (`A` nondegenerate), `H⊥ / H ≅ A.anisotropicCore`. -/
theorem IsNondegenerate.nonempty_isometry_orthogonalQuotient_anisotropicCore
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H : AddSubgroup A} (hH : Maximal A.IsIsotropic H) :
    Nonempty (Isometry (A.orthogonalQuotient H hH.prop) A.anisotropicCore) :=
  hA.nonempty_isometry_orthogonalQuotient_of_maximal hH A.maximal_maximalIsotropicSubgroup

/-- **Anisotropic-core criterion for Witt equivalence.** Two nondegenerate modules `A` and `B` are
Witt equivalent if and only if their anisotropic cores are isometric. -/
theorem IsNondegenerate.wittEquiv_iff_nonempty_isometry_anisotropicCore
    {A : FiniteQuadraticModule.{u}} {B : FiniteQuadraticModule.{v}}
    (hA : A.IsNondegenerate) (hB : B.IsNondegenerate) :
    WittEquiv A B ↔ Nonempty (Isometry A.anisotropicCore B.anisotropicCore) := by
  rw [← hA.isNondegenerate_anisotropicCore.wittEquiv_iff_nonempty_isometry_of_isAnisotropic
    A.isAnisotropic_anisotropicCore B.isAnisotropic_anisotropicCore]
  refine ⟨fun hAB ↦ hA.isNondegenerate_anisotropicCore.wittEquiv_trans hA
      hB.isNondegenerate_anisotropicCore (wittEquiv_symm hA.wittEquiv_anisotropicCore)
      (hA.wittEquiv_trans hB hB.isNondegenerate_anisotropicCore hAB hB.wittEquiv_anisotropicCore),
    fun hcore ↦ hA.wittEquiv_trans hA.isNondegenerate_anisotropicCore hB
      hA.wittEquiv_anisotropicCore
      (hA.isNondegenerate_anisotropicCore.wittEquiv_trans hB.isNondegenerate_anisotropicCore hB
        hcore (wittEquiv_symm hB.wittEquiv_anisotropicCore))⟩

/-- **Anisotropic-core criterion for metabolicity.** A nondegenerate module is metabolic if and
only if its anisotropic core is trivial (`Subsingleton`). -/
theorem IsNondegenerate.isMetabolic_iff_subsingleton_anisotropicCore
    {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    A.IsMetabolic ↔ Subsingleton A.anisotropicCore := by
  rw [← wittEquiv_zero_iff A]
  refine ⟨fun h ↦ ?_, fun _ ↦ hA.wittEquiv_trans hA.isNondegenerate_anisotropicCore
      isNondegenerate_zero hA.wittEquiv_anisotropicCore
      (Isometry.wittEquiv (Isometry.ofSubsingleton : Isometry A.anisotropicCore zero)
        hA.isNondegenerate_anisotropicCore)⟩
  obtain ⟨e⟩ := (hA.isNondegenerate_anisotropicCore.wittEquiv_trans hA isNondegenerate_zero
      (wittEquiv_symm hA.wittEquiv_anisotropicCore) h).nonempty_isometry_of_isAnisotropic
    A.isAnisotropic_anisotropicCore isAnisotropic_zero
  exact e.toLinearEquiv.toEquiv.subsingleton

end AnisotropicCoreUniqueness

end TauCeti.FiniteQuadraticModule
