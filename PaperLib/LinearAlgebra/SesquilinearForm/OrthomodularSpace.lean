module

public import PaperLib.Logic.NonClassical.Orthoset
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.DerivationConnection.StarHermitian
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Anisotropic Hermitian Spaces, Orthomodular Spaces, Closed Subspaces, and Projective Orthosets

For a `*`-ring (or division `*`-ring) `K` and a right `K`-module `H` (`Module Kᵐᵒᵖ H`) equipped
with `h : TauCeti.StarHermitianForm K H`, develops `OrthomodularSpace.IsAnisotropic`,
`perpSubmodule`, `IsClosedSubmodule`, `IsOrthomodular`, `IsOrthomodular.orthoProj`,
`ClosedSubspace` (complete ortholattice, `spanSingleton`, `isACLattice`, Husimi equivalence
`completeOrthomodularLattice_iff_isOrthomodular`), and `Projective h han`
(`isPointClosed_projective`, `isIrreducible_projective`, `closedSubspaceOrderIsoOrthoClosed`,
`isProductIrreducible_closedSubspace`, and `congrOfSemilinearEquiv`).

## References

* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace OrthomodularSpace

open MulOpposite TauCeti Order Order.Orthoset
open scoped LinearAlgebra.Projectivization Order.Orthoset

universe u v

/-! ### Anisotropy, Orthogonal Complements, and Closed Submodules -/

section RingBase
variable {K : Type u} {H : Type v} [Ring K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

/-- Symmetry of vanishing of a `*`-Hermitian form: `h x y = 0 ↔ h y x = 0`. -/
theorem apply_eq_zero_comm (h : StarHermitianForm K H) {x y : H} : h x y = 0 ↔ h y x = 0 :=
  ⟨fun hxy ↦ by rw [← h.star_apply x y, hxy, star_zero],
   fun hyx ↦ by rw [← h.star_apply y x, hyx, star_zero]⟩

/-- A `*`-Hermitian form `h` is *anisotropic* if `h x x = 0` implies `x = 0`. -/
def IsAnisotropic (h : StarHermitianForm K H) : Prop := ∀ x : H, h x x = 0 → x = 0

lemma isAnisotropic_def (h : StarHermitianForm K H) :
    IsAnisotropic h = (∀ x : H, h x x = 0 → x = 0) := rfl

@[grind =] theorem isAnisotropic_iff (h : StarHermitianForm K H) :
    IsAnisotropic h ↔ ∀ x : H, h x x = 0 → x = 0 := Iff.rfl

theorem IsAnisotropic.self_ne_zero {h : StarHermitianForm K H} (han : IsAnisotropic h)
    {x : H} (hx : x ≠ 0) : h x x ≠ 0 := fun h0 ↦ hx (han x h0)

theorem IsAnisotropic.eq_zero_of_forall_apply_eq_zero {h : StarHermitianForm K H}
    (han : IsAnisotropic h) {x : H} (H0 : ∀ y : H, h x y = 0) : x = 0 := han x (H0 x)

theorem isAnisotropic_neg_iff (h : StarHermitianForm K H) : IsAnisotropic (-h) ↔ IsAnisotropic h :=
  by simp only [isAnisotropic_iff, StarHermitianForm.neg_apply, neg_eq_zero]

/-- The orthogonal complement `S⊥ = {x : H | ∀ y ∈ S, h x y = 0}` as a right `K`-submodule. -/
def perpSubmodule (h : StarHermitianForm K H) (S : Set H) : Submodule Kᵐᵒᵖ H where
  carrier := {x : H | ∀ y ∈ S, h x y = 0}; zero_mem' y _ := h.zero_left y
  add_mem' hx₁ hx₂ y hy := by rw [h.add_left, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' c x hx y hy := by rw [← op_unop c, h.op_smul_left, hx y hy, mul_zero]

lemma perpSubmodule_def (h : StarHermitianForm K H) (S : Set H) :
    (perpSubmodule h S : Set H) = {x : H | ∀ y ∈ S, h x y = 0} := rfl

@[simp, grind =] theorem mem_perpSubmodule_iff (h : StarHermitianForm K H) (S : Set H) {x : H} :
    x ∈ perpSubmodule h S ↔ ∀ y ∈ S, h x y = 0 := Iff.rfl

theorem perpSubmodule_anti (h : StarHermitianForm K H) {S T : Set H} (hsub : S ⊆ T) :
    perpSubmodule h T ≤ perpSubmodule h S := fun _ hx y hy ↦ hx y (hsub hy)

theorem subset_perpSubmodule_perpSubmodule (h : StarHermitianForm K H) (S : Set H) :
    S ⊆ (perpSubmodule h (perpSubmodule h S : Set H) : Set H) :=
  fun _ hx _ hy ↦ (apply_eq_zero_comm h).mp (hy _ hx)

theorem le_perpSubmodule_perpSubmodule (h : StarHermitianForm K H) (M : Submodule Kᵐᵒᵖ H) :
    M ≤ perpSubmodule h (perpSubmodule h (M : Set H) : Set H) :=
  subset_perpSubmodule_perpSubmodule h (M : Set H)

@[simp] theorem perpSubmodule_perpSubmodule_perpSubmodule (h : StarHermitianForm K H) (S : Set H) :
    perpSubmodule h (perpSubmodule h (perpSubmodule h S : Set H) : Set H) = perpSubmodule h S :=
  le_antisymm (perpSubmodule_anti h (subset_perpSubmodule_perpSubmodule h S))
    (subset_perpSubmodule_perpSubmodule h _)

@[simp] theorem perpSubmodule_empty (h : StarHermitianForm K H) :
    perpSubmodule h (∅ : Set H) = ⊤ := by ext; simp

theorem perpSubmodule_bot (h : StarHermitianForm K H) :
    perpSubmodule h ((⊥ : Submodule Kᵐᵒᵖ H) : Set H) = ⊤ := by ext; simp

theorem perpSubmodule_univ_of_isAnisotropic {h : StarHermitianForm K H} (han : IsAnisotropic h) :
    perpSubmodule h (Set.univ : Set H) = ⊥ := by
  ext x; simp only [mem_perpSubmodule_iff, Set.mem_univ, forall_true_left, Submodule.mem_bot]
  exact ⟨han.eq_zero_of_forall_apply_eq_zero, fun hx y ↦ by rw [hx, h.zero_left]⟩

theorem perpSubmodule_union (h : StarHermitianForm K H) (S T : Set H) :
    perpSubmodule h (S ∪ T) = perpSubmodule h S ⊓ perpSubmodule h T := by
  ext; simp [or_imp, forall_and]

theorem perpSubmodule_sup (h : StarHermitianForm K H) (M N : Submodule Kᵐᵒᵖ H) :
    perpSubmodule h ((M ⊔ N : Submodule Kᵐᵒᵖ H) : Set H) =
      perpSubmodule h (M : Set H) ⊓ perpSubmodule h (N : Set H) := by
  ext x; simp only [mem_perpSubmodule_iff, SetLike.mem_coe, Submodule.mem_inf]
  refine ⟨fun hx ↦ ⟨fun m hm ↦ hx m (Submodule.mem_sup_left hm),
    fun n hn ↦ hx n (Submodule.mem_sup_right hn)⟩, fun ⟨hM, hN⟩ z hz ↦ ?_⟩
  obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.mp hz
  rw [h.add_right, hM m hm, hN n hn, add_zero]

/-- A right `K`-submodule `M` is *orthoclosed* (`perp`-closed) if `(M⊥)⊥ = M`. -/
def IsClosedSubmodule (h : StarHermitianForm K H) (M : Submodule Kᵐᵒᵖ H) : Prop :=
  perpSubmodule h (perpSubmodule h (M : Set H) : Set H) = M

lemma isClosedSubmodule_def (h : StarHermitianForm K H) (M : Submodule Kᵐᵒᵖ H) :
    IsClosedSubmodule h M = (perpSubmodule h (perpSubmodule h (M : Set H) : Set H) = M) := rfl

@[grind =] theorem isClosedSubmodule_iff (h : StarHermitianForm K H) (M : Submodule Kᵐᵒᵖ H) :
    IsClosedSubmodule h M ↔ perpSubmodule h (perpSubmodule h (M : Set H) : Set H) = M := Iff.rfl

theorem isClosedSubmodule_perpSubmodule (h : StarHermitianForm K H) (S : Set H) :
    IsClosedSubmodule h (perpSubmodule h S) := perpSubmodule_perpSubmodule_perpSubmodule h S

theorem isClosedSubmodule_top (h : StarHermitianForm K H) :
    IsClosedSubmodule h (⊤ : Submodule Kᵐᵒᵖ H) :=
  perpSubmodule_empty h ▸ isClosedSubmodule_perpSubmodule h ∅

theorem isClosedSubmodule_bot_of_isAnisotropic {h : StarHermitianForm K H} (han : IsAnisotropic h) :
    IsClosedSubmodule h (⊥ : Submodule Kᵐᵒᵖ H) :=
  perpSubmodule_univ_of_isAnisotropic han ▸ isClosedSubmodule_perpSubmodule h Set.univ

theorem isClosedSubmodule_sInf {h : StarHermitianForm K H} (S : Set (Submodule Kᵐᵒᵖ H))
    (hS : ∀ M ∈ S, IsClosedSubmodule h M) : IsClosedSubmodule h (sInf S) :=
  le_antisymm (fun _ hx ↦ Submodule.mem_sInf.mpr fun M hMS ↦ (hS M hMS) ▸
    perpSubmodule_anti h (SetLike.coe_subset_coe.mpr (perpSubmodule_anti h
      (SetLike.coe_subset_coe.mpr (sInf_le hMS)))) hx) (le_perpSubmodule_perpSubmodule h (sInf S))

theorem isClosedSubmodule_inf {h : StarHermitianForm K H} {M N : Submodule Kᵐᵒᵖ H}
    (hM : IsClosedSubmodule h M) (hN : IsClosedSubmodule h N) : IsClosedSubmodule h (M ⊓ N) := by
  rw [← sInf_pair]; exact isClosedSubmodule_sInf {M, N} fun _ hK ↦ by
    rcases hK with rfl | rfl <;> assumption

theorem inf_perpSubmodule_eq_bot_of_isAnisotropic {h : StarHermitianForm K H}
    (han : IsAnisotropic h) (M : Submodule Kᵐᵒᵖ H) : M ⊓ perpSubmodule h (M : Set H) = ⊥ :=
  eq_bot_iff.mpr fun x ⟨hxM, hxperp⟩ ↦ (Submodule.mem_bot Kᵐᵒᵖ).mpr (han x (hxperp x hxM))

/-- An anisotropic `*`-Hermitian space is *orthomodular* if every orthoclosed submodule `M`
satisfies `M ⊔ M⊥ = ⊤`. -/
def IsOrthomodular (h : StarHermitianForm K H) : Prop :=
  IsAnisotropic h ∧ ∀ M : Submodule Kᵐᵒᵖ H, IsClosedSubmodule h M →
    M ⊔ perpSubmodule h (M : Set H) = ⊤

lemma isOrthomodular_def (h : StarHermitianForm K H) : IsOrthomodular h = (IsAnisotropic h ∧
    ∀ M : Submodule Kᵐᵒᵖ H, IsClosedSubmodule h M → M ⊔ perpSubmodule h (M : Set H) = ⊤) := rfl

@[grind =] theorem isOrthomodular_iff (h : StarHermitianForm K H) : IsOrthomodular h ↔
    IsAnisotropic h ∧ ∀ M : Submodule Kᵐᵒᵖ H, IsClosedSubmodule h M →
      M ⊔ perpSubmodule h (M : Set H) = ⊤ := Iff.rfl

theorem IsOrthomodular.isAnisotropic {h : StarHermitianForm K H} (hom : IsOrthomodular h) :
    IsAnisotropic h := hom.1

theorem IsOrthomodular.sup_perp_eq_top {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    {M : Submodule Kᵐᵒᵖ H} (hM : IsClosedSubmodule h M) :
    M ⊔ perpSubmodule h (M : Set H) = ⊤ := hom.2 M hM

theorem isOrthomodular_neg_iff (h : StarHermitianForm K H) :
    IsOrthomodular (-h) ↔ IsOrthomodular h := by
  have hperp (S : Set H) : perpSubmodule (-h) S = perpSubmodule h S := by
    ext; simp only [mem_perpSubmodule_iff, StarHermitianForm.neg_apply, neg_eq_zero]
  simp only [isOrthomodular_iff, isAnisotropic_neg_iff, isClosedSubmodule_iff, hperp]

/-! ### Complete Ortholattice of Orthoclosed Subspaces -/

/-- The orthoclosed submodules of an anisotropic `*`-Hermitian space `(K, H, h)`. -/
structure ClosedSubspace (h : StarHermitianForm K H) (han : IsAnisotropic h) where
  /-- Underlying orthoclosed right `K`-submodule. -/ toSubmodule : Submodule Kᵐᵒᵖ H
  /-- Proof that `toSubmodule` equals its double orthogonal complement. -/
  isClosed' : IsClosedSubmodule h toSubmodule

namespace ClosedSubspace
section LatticeAPI
variable {h : StarHermitianForm K H} {han : IsAnisotropic h}

theorem toSubmodule_injective :
    Function.Injective (toSubmodule : ClosedSubspace h han → Submodule Kᵐᵒᵖ H)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instSetLike : SetLike (ClosedSubspace h han) H where
  coe M := M.toSubmodule; coe_injective _ _ hEq := toSubmodule_injective (SetLike.coe_injective hEq)

@[ext] theorem ext {M N : ClosedSubspace h han} (H0 : ∀ x : H, x ∈ M ↔ x ∈ N) : M = N :=
  SetLike.ext H0

@[simp] theorem mem_toSubmodule_iff (M : ClosedSubspace h han) (x : H) :
    x ∈ M.toSubmodule ↔ x ∈ M := Iff.rfl

@[simp] theorem coe_toSubmodule (M : ClosedSubspace h han) :
    ((M.toSubmodule : Submodule Kᵐᵒᵖ H) : Set H) = M := rfl

@[simp] theorem perpSubmodule_perpSubmodule (M : ClosedSubspace h han) :
    perpSubmodule h (perpSubmodule h (M : Set H) : Set H) = M.toSubmodule := M.isClosed'

theorem isClosedSubmodule (M : ClosedSubspace h han) :
    IsClosedSubmodule h M.toSubmodule := M.isClosed'

/-- Orthocomplement of a closed subspace `M : ClosedSubspace h han`. -/
def complOp (M : ClosedSubspace h han) : ClosedSubspace h han :=
  ⟨perpSubmodule h (M : Set H), isClosedSubmodule_perpSubmodule h (M : Set H)⟩

instance instCompl : Compl (ClosedSubspace h han) := ⟨complOp⟩

@[simp] theorem toSubmodule_compl (M : ClosedSubspace h han) :
    (Mᶜ).toSubmodule = perpSubmodule h (M : Set H) := rfl

@[simp, grind =] theorem mem_compl_iff (M : ClosedSubspace h han) {x : H} :
    x ∈ Mᶜ ↔ ∀ y ∈ M, h x y = 0 := Iff.rfl

variable (h han) in
/-- Orthoclosure `S ↦ S⊥⊥` sending `S : Set H` to the least `ClosedSubspace` containing `S`. -/
def closure (S : Set H) : ClosedSubspace h han :=
  ⟨perpSubmodule h (perpSubmodule h S : Set H), isClosedSubmodule_perpSubmodule h _⟩

lemma closure_def (S : Set H) : closure h han S =
    ⟨perpSubmodule h (perpSubmodule h S : Set H), isClosedSubmodule_perpSubmodule h _⟩ := rfl

@[simp] theorem toSubmodule_closure (S : Set H) :
    (closure h han S).toSubmodule = perpSubmodule h (perpSubmodule h S : Set H) := rfl

theorem subset_closure (S : Set H) : S ⊆ (closure h han S : Set H) :=
  subset_perpSubmodule_perpSubmodule h S

theorem closure_le_toSubmodule_iff {S : Set H} {M : ClosedSubspace h han} :
    (closure h han S).toSubmodule ≤ M.toSubmodule ↔ S ⊆ (M : Set H) :=
  ⟨fun hsub ↦ (subset_closure S).trans hsub, fun hsub ↦ by
    rw [toSubmodule_closure, ← M.perpSubmodule_perpSubmodule]
    exact perpSubmodule_anti h (SetLike.coe_subset_coe.mpr (perpSubmodule_anti h hsub))⟩

theorem closure_mem (M : ClosedSubspace h han) : closure h han (M : Set H) = M :=
  toSubmodule_injective M.perpSubmodule_perpSubmodule

instance instCompleteLattice : CompleteLattice (ClosedSubspace h han) where
  le M N := M.toSubmodule ≤ N.toSubmodule; le_refl _ := le_refl _; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := toSubmodule_injective (le_antisymm h₁ h₂)
  sup M N := closure h han ((M : Set H) ∪ N)
  inf M N := ⟨M.toSubmodule ⊓ N.toSubmodule, isClosedSubmodule_inf M.isClosed' N.isClosed'⟩
  top := ⟨⊤, isClosedSubmodule_top h⟩; bot := ⟨⊥, isClosedSubmodule_bot_of_isAnisotropic han⟩
  sSup S := closure h han (⋃ M ∈ S, (M : Set H))
  sInf S := ⟨sInf (toSubmodule '' S), isClosedSubmodule_sInf _ <|
    by rintro _ ⟨M, _, rfl⟩; exact M.isClosed'⟩
  le_sup_left _ _ _ hx := subset_closure _ (Or.inl hx)
  le_sup_right _ _ _ hx := subset_closure _ (Or.inr hx)
  sup_le _ _ _ h₁ h₂ := closure_le_toSubmodule_iff.mpr (Set.union_subset h₁ h₂)
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right; le_inf _ _ _ := le_inf
  le_top _ := le_top; bot_le _ := bot_le
  isLUB_sSup S := ⟨fun _ hM _ hx ↦ subset_closure _ (Set.mem_biUnion hM hx),
    fun _ hN ↦ closure_le_toSubmodule_iff.mpr (Set.iUnion₂_subset fun M hM ↦ hN hM)⟩
  isGLB_sInf S :=
    ⟨fun M hM ↦ show sInf (toSubmodule '' S) ≤ M.toSubmodule from sInf_le ⟨M, hM, rfl⟩,
     fun _ hN ↦ show _ ≤ sInf (toSubmodule '' S) from le_sInf <|
       by rintro _ ⟨M, hM, rfl⟩; exact hN hM⟩

instance instIsMemLE : IsMemLE (ClosedSubspace h han) H := ⟨Iff.rfl⟩

@[simp] theorem toSubmodule_bot : (⊥ : ClosedSubspace h han).toSubmodule = ⊥ := rfl

@[simp] theorem toSubmodule_top : (⊤ : ClosedSubspace h han).toSubmodule = ⊤ := rfl

@[simp] theorem toSubmodule_inf (M N : ClosedSubspace h han) :
    (M ⊓ N).toSubmodule = M.toSubmodule ⊓ N.toSubmodule := rfl

@[simp] theorem toSubmodule_sup (M N : ClosedSubspace h han) :
    (M ⊔ N).toSubmodule = perpSubmodule h (perpSubmodule h ((M : Set H) ∪ N) : Set H) := rfl

@[simp] theorem mem_bot_iff {x : H} : x ∈ (⊥ : ClosedSubspace h han) ↔ x = 0 := Iff.rfl

@[simp] theorem mem_top_iff {x : H} : x ∈ (⊤ : ClosedSubspace h han) ↔ True := by
  change x ∈ (⊤ : Submodule Kᵐᵒᵖ H) ↔ True; simp

@[simp] theorem mem_inf_iff {M N : ClosedSubspace h han} {x : H} :
    x ∈ M ⊓ N ↔ x ∈ M ∧ x ∈ N := Iff.rfl

theorem closure_le_iff {S : Set H} {M : ClosedSubspace h han} :
    closure h han S ≤ M ↔ S ⊆ (M : Set H) := closure_le_toSubmodule_iff

theorem le_iff_toSubmodule_le {M N : ClosedSubspace h han} :
    M ≤ N ↔ M.toSubmodule ≤ N.toSubmodule := Iff.rfl

theorem sup_eq_closure_sup (M N : ClosedSubspace h han) :
    M ⊔ N = closure h han ((M.toSubmodule ⊔ N.toSubmodule : Submodule Kᵐᵒᵖ H) : Set H) :=
  le_antisymm (sup_le (fun _ hx ↦ subset_closure _ (Submodule.mem_sup_left hx))
      (fun _ hx ↦ subset_closure _ (Submodule.mem_sup_right hx)))
    (closure_le_iff.mpr fun _ hx ↦ let ⟨_, hm, _, hn, heq⟩ := Submodule.mem_sup.mp hx
      heq ▸ (M ⊔ N).toSubmodule.add_mem ((le_sup_left : M ≤ M ⊔ N) hm)
        ((le_sup_right : N ≤ M ⊔ N) hn))

instance instCompleteOrtholattice : CompleteOrtholattice (ClosedSubspace h han) where
  toCompleteLattice := instCompleteLattice; toCompl := instCompl
  compl_compl M := toSubmodule_injective M.perpSubmodule_perpSubmodule
  compl_anti {M N} hMN := show perpSubmodule h (N : Set H) ≤ perpSubmodule h (M : Set H) from
    perpSubmodule_anti h (SetLike.coe_subset_coe.mpr hMN)
  inf_compl_eq_bot M :=
    toSubmodule_injective (inf_perpSubmodule_eq_bot_of_isAnisotropic han M.toSubmodule)
  sup_compl_eq_top M := toSubmodule_injective <| by
    have hbot : perpSubmodule h ((M : Set H) ∪ (Mᶜ : ClosedSubspace h han)) = ⊥ := by
      rw [perpSubmodule_union, eq_bot_iff]; intro x ⟨hxMc, hxMcc⟩
      exact (Submodule.mem_bot Kᵐᵒᵖ).mpr <| han x (hxMc x <| by
        change x ∈ perpSubmodule h (perpSubmodule h (M : Set H) : Set H) at hxMcc
        rwa [M.perpSubmodule_perpSubmodule] at hxMcc)
    change perpSubmodule h (perpSubmodule h ((M : Set H) ∪ (Mᶜ : ClosedSubspace h han)) : Set H) = ⊤
    rw [hbot, perpSubmodule_bot]

end LatticeAPI
end ClosedSubspace

/-! ### Orthogonal Projections in Orthomodular Spaces -/

section OrthoProj

/-- Orthomodularity yields `IsCompl M.toSubmodule (Mᶜ).toSubmodule` for every closed subspace. -/
theorem IsOrthomodular.isCompl_compl {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic) : IsCompl M.toSubmodule (Mᶜ).toSubmodule :=
  IsCompl.of_eq (inf_perpSubmodule_eq_bot_of_isAnisotropic hom.isAnisotropic M.toSubmodule)
    (hom.sup_perp_eq_top M.isClosed')

/-- The linear orthogonal projection `H →ₗ[Kᵐᵒᵖ] H` onto a closed subspace `M` in an orthomodular
space. -/
noncomputable def IsOrthomodular.orthoProj {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic) : H →ₗ[Kᵐᵒᵖ] H :=
  M.toSubmodule.projection (Mᶜ).toSubmodule (hom.isCompl_compl M)

lemma IsOrthomodular.orthoProj_def {h : StarHermitianForm K H} (hom : IsOrthomodular h)
    (M : ClosedSubspace h hom.isAnisotropic) :
    hom.orthoProj M = M.toSubmodule.projection (Mᶜ).toSubmodule (hom.isCompl_compl M) := rfl

section OrthoProjAPI
variable {h : StarHermitianForm K H} (hom : IsOrthomodular h)
  (M : ClosedSubspace h hom.isAnisotropic)

@[simp] theorem IsOrthomodular.orthoProj_mem (x : H) : hom.orthoProj M x ∈ M :=
  M.toSubmodule.projection_apply_mem (hom.isCompl_compl M) x

@[simp] theorem IsOrthomodular.orthoProj_apply_of_mem {x : H} (hx : x ∈ M) :
    hom.orthoProj M x = x := M.toSubmodule.projection_apply_of_mem_left (hom.isCompl_compl M) hx

@[simp] theorem IsOrthomodular.orthoProj_apply_of_mem_compl {x : H} (hx : x ∈ Mᶜ) :
    hom.orthoProj M x = 0 := M.toSubmodule.projection_apply_of_mem_right (hom.isCompl_compl M) hx

theorem IsOrthomodular.sub_orthoProj_mem_compl (x : H) : x - hom.orthoProj M x ∈ Mᶜ := by
  have hc := (hom.isCompl_compl M).symm
  rw [show x - hom.orthoProj M x = (Mᶜ).toSubmodule.projection M.toSubmodule hc x from
    sub_eq_of_eq_add (Submodule.projection_add_projection_eq_self hc x).symm]
  exact (Mᶜ).toSubmodule.projection_apply_mem hc x

@[simp] theorem IsOrthomodular.orthoProj_eq_zero_iff {x : H} : hom.orthoProj M x = 0 ↔ x ∈ Mᶜ :=
  ⟨fun hx ↦ by have hm := hom.sub_orthoProj_mem_compl M x; rwa [hx, sub_zero] at hm,
    hom.orthoProj_apply_of_mem_compl M⟩

theorem IsOrthomodular.orthoProj_self_adjoint (x y : H) :
    h (hom.orthoProj M x) y = h x (hom.orthoProj M y) := by
  let px := hom.orthoProj M x; let py := hom.orthoProj M y
  have h1 : h px y = h px py := by
    conv_lhs => rw [← add_sub_cancel py y]
    rw [h.add_right, (apply_eq_zero_comm h).mp
      (hom.sub_orthoProj_mem_compl M y px (hom.orthoProj_mem M x)), add_zero]
  have h2 : h x py = h px py := by
    conv_lhs => rw [← add_sub_cancel px x]
    rw [h.add_left, hom.sub_orthoProj_mem_compl M x py (hom.orthoProj_mem M y), add_zero]
  exact h1.trans h2.symm

theorem IsOrthomodular.orthoProj_perp_iff (x y : H) :
    h (hom.orthoProj M x) y = 0 ↔ h x (hom.orthoProj M y) = 0 := by
  rw [hom.orthoProj_self_adjoint M x y]

theorem IsOrthomodular.orthoProj_idem (x : H) :
    hom.orthoProj M (hom.orthoProj M x) = hom.orthoProj M x :=
  hom.orthoProj_apply_of_mem M (hom.orthoProj_mem M x)

omit M in
/-- Forward direction: orthomodularity equips `ClosedSubspace` with Husimi's law. -/
@[instance_reducible] def IsOrthomodular.toCompleteOrthomodularLattice :
    CompleteOrthomodularLattice (ClosedSubspace h hom.isAnisotropic) where
  __ := ClosedSubspace.instCompleteOrtholattice
  orthomodular {M N} hMN := le_antisymm (fun x hxN ↦ by
    have hpx := hom.orthoProj_mem M x; rw [← add_sub_cancel (hom.orthoProj M x) x]
    exact (M ⊔ (N ⊓ Mᶜ)).toSubmodule.add_mem ((le_sup_left : M ≤ M ⊔ (N ⊓ Mᶜ)) hpx)
      ((le_sup_right : N ⊓ Mᶜ ≤ M ⊔ (N ⊓ Mᶜ))
        ⟨N.toSubmodule.sub_mem hxN (hMN hpx), hom.sub_orthoProj_mem_compl M x⟩))
    (sup_le hMN inf_le_left)

end OrthoProjAPI
end OrthoProj
end RingBase

/-! ### Division `*`-Rings: Closed Join with a Line, AC Lattice, and `Projective h han` -/

section DivisionRingBase
variable {K : Type u} {H : Type v} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

/-- Over a division `*`-ring, joining any closed subspace `M` with a 1-dimensional span `Kᵐᵒᵖ ∙ y`
produces an already-closed submodule `M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y)`. -/
theorem isClosedSubmodule_sup_span_singleton {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (M : ClosedSubspace h han) (y : H) : IsClosedSubmodule h (M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y)) := by
  refine le_antisymm ?_ (le_perpSubmodule_perpSubmodule h _)
  by_cases hy : y ∈ M
  · rw [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hy)]
    exact M.perpSubmodule_perpSubmodule.le
  · have hy_not : ¬ ∀ w ∈ perpSubmodule h (M : Set H), h y w = 0 := fun hy_in ↦ hy <| by
      change y ∈ perpSubmodule h (perpSubmodule h (M : Set H) : Set H) at hy_in
      rwa [M.perpSubmodule_perpSubmodule] at hy_in
    push Not at hy_not; obtain ⟨w₀, hw₀M, hcw⟩ := hy_not
    let c : K := h y w₀; intro z hz; let lam : K := star (h z w₀ * c⁻¹)
    have hdiff : z - op lam • y ∈ M.toSubmodule := by
      rw [← M.perpSubmodule_perpSubmodule, mem_perpSubmodule_iff]; intro u huM
      let v : H := u - op (c⁻¹ * h y u) • w₀
      have hvy : h y v = 0 := by
        dsimp only [v]; rw [h.sub_right, h.op_smul_right, ← mul_assoc, mul_inv_cancel₀ hcw,
          one_mul, sub_self]
      have hzv : h z v = 0 := hz v <| by
        change v ∈ perpSubmodule h ((M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y) : Submodule Kᵐᵒᵖ H) : Set H)
        rw [perpSubmodule_sup, Submodule.mem_inf]
        refine ⟨(perpSubmodule h (M : Set H)).sub_mem huM
          ((perpSubmodule h (M : Set H)).smul_mem _ hw₀M), fun w hw ↦ ?_⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
        rw [← op_unop a, h.op_smul_right, (apply_eq_zero_comm h).mp hvy, zero_mul]
      dsimp only [v] at hzv; rw [h.sub_right, h.op_smul_right, sub_eq_zero] at hzv
      rw [h.sub_left, hzv, h.op_smul_left]; dsimp only [lam]; rw [star_star, mul_assoc, sub_self]
    rw [← sub_add_cancel z (op lam • y)]; exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.smul_mem _ (op lam) (Submodule.subset_span rfl)))

/-- Every 1-dimensional span `Kᵐᵒᵖ ∙ x` is closed in an anisotropic Hermitian space. -/
theorem isClosedSubmodule_span_singleton {h : StarHermitianForm K H} (han : IsAnisotropic h)
    (x : H) : IsClosedSubmodule h (Kᵐᵒᵖ ∙ x) := by
  simpa only [ClosedSubspace.toSubmodule_bot, bot_sup_eq] using
    isClosedSubmodule_sup_span_singleton han (⊥ : ClosedSubspace h han) x

namespace ClosedSubspace
variable {h : StarHermitianForm K H} {han : IsAnisotropic h}

variable (h han) in
/-- The closed subspace `Kᵐᵒᵖ ∙ x` generated by a single vector `x : H`. -/
def spanSingleton (x : H) : ClosedSubspace h han :=
  ⟨Kᵐᵒᵖ ∙ x, isClosedSubmodule_span_singleton han x⟩

lemma spanSingleton_def (x : H) :
    spanSingleton h han x = ⟨Kᵐᵒᵖ ∙ x, isClosedSubmodule_span_singleton han x⟩ := rfl

@[simp] theorem toSubmodule_spanSingleton (x : H) :
    (spanSingleton h han x).toSubmodule = Kᵐᵒᵖ ∙ x := rfl

theorem spanSingleton_le_iff {x : H} {M : ClosedSubspace h han} :
    spanSingleton h han x ≤ M ↔ x ∈ M := Submodule.span_singleton_le_iff_mem x M.toSubmodule

theorem mem_spanSingleton_iff {x y : H} : y ∈ spanSingleton h han x ↔ ∃ a : K, op a • x = y := by
  change y ∈ Kᵐᵒᵖ ∙ x ↔ _; rw [Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.unop, by simpa only [op_unop] using ha⟩, fun ⟨a, ha⟩ ↦ ⟨op a, ha⟩⟩

theorem spanSingleton_eq_bot_iff {x : H} : spanSingleton h han x = ⊥ ↔ x = 0 := by
  rw [← toSubmodule_injective.eq_iff, toSubmodule_spanSingleton, toSubmodule_bot,
    Submodule.span_singleton_eq_bot]

theorem toSubmodule_sup_spanSingleton (M : ClosedSubspace h han) (y : H) :
    (M ⊔ spanSingleton h han y).toSubmodule = M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y) :=
  congrArg toSubmodule <| le_antisymm
    (sup_le (show M.toSubmodule ≤ (⟨M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y),
        isClosedSubmodule_sup_span_singleton han M y⟩ : ClosedSubspace h han).toSubmodule from
          le_sup_left)
      (spanSingleton_le_iff.mpr (Submodule.mem_sup_right (Submodule.subset_span rfl))))
    (show M.toSubmodule ⊔ (Kᵐᵒᵖ ∙ y) ≤ (M ⊔ spanSingleton h han y).toSubmodule from sup_le
      (show M ≤ M ⊔ spanSingleton h han y from le_sup_left)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr
        ((le_sup_right : spanSingleton h han y ≤ M ⊔ spanSingleton h han y)
          (spanSingleton_le_iff.mp le_rfl))))

theorem isAtom_spanSingleton {x : H} (hx : x ≠ 0) : IsAtom (spanSingleton h han x) := by
  refine ⟨mt spanSingleton_eq_bot_iff.mp hx, fun N hN ↦ ?_⟩
  rw [← toSubmodule_injective.eq_iff, toSubmodule_bot]; by_contra hNne
  rw [Submodule.eq_bot_iff] at hNne; push Not at hNne; obtain ⟨y, hyN, hy0⟩ := hNne
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hN.le hyN : y ∈ Kᵐᵒᵖ ∙ x)
  have ha0 : a ≠ 0 := fun ha ↦ hy0 (by rw [ha, zero_smul])
  exact hN.not_ge (spanSingleton_le_iff.mpr <| by
    change x ∈ N.toSubmodule; simpa only [inv_smul_smul₀ ha0] using N.toSubmodule.smul_mem a⁻¹ hyN)

theorem isAtom_closedSubspace_iff {A : ClosedSubspace h han} :
    IsAtom A ↔ ∃ x : H, x ≠ 0 ∧ A = spanSingleton h han x := by
  refine ⟨fun hA ↦ ?_, fun ⟨x, hx, heq⟩ ↦ heq ▸ isAtom_spanSingleton hx⟩
  have hAne : A.toSubmodule ≠ ⊥ :=
    fun hbot ↦ hA.1 (toSubmodule_injective (hbot.trans toSubmodule_bot.symm))
  rw [ne_eq, Submodule.eq_bot_iff] at hAne; push Not at hAne; obtain ⟨x, hxA, hx0⟩ := hAne
  exact ⟨x, hx0, ((hA.le_iff_eq (isAtom_spanSingleton hx0).1).mp
    (spanSingleton_le_iff.mpr hxA)).symm⟩

/-- `ClosedSubspace h han` is an AC lattice for every anisotropic Hermitian space over a
division `*`-ring. -/
theorem isACLattice (h : StarHermitianForm K H) (han : IsAnisotropic h) :
    IsACLattice (ClosedSubspace h han) :=
  @IsACLattice.mk (ClosedSubspace h han) _ _
    ⟨fun M ↦ ⟨{A | ∃ x ∈ M, x ≠ 0 ∧ A = spanSingleton h han x},
      ⟨by rintro _ ⟨_, hxM, _, rfl⟩; exact spanSingleton_le_iff.mpr hxM, fun N hN x hxM ↦ by
        by_cases hx0 : x = 0; · subst hx0; exact N.toSubmodule.zero_mem
        · exact spanSingleton_le_iff.mp (hN ⟨x, hxM, hx0, rfl⟩)⟩,
      by rintro _ ⟨x, _, hx0, rfl⟩; exact isAtom_spanSingleton hx0⟩⟩
    ⟨fun M A hA hAM ↦ by
      obtain ⟨y, _, rfl⟩ := isAtom_closedSubspace_iff.mp hA
      have hyM : y ∉ M := fun hy ↦ hAM (spanSingleton_le_iff.mpr hy)
      refine ⟨lt_of_le_of_ne le_sup_left fun hEq ↦ hyM (hEq.symm ▸
        ((le_sup_right : spanSingleton h han y ≤ M ⊔ spanSingleton h han y)
          (spanSingleton_le_iff.mp le_rfl))), fun C hMC hCsup ↦ ?_⟩
      obtain ⟨c, hcC, hcM⟩ : ∃ c ∈ C, c ∉ M :=
        by by_contra hnone; push Not at hnone; exact hMC.not_ge fun c hc ↦ hnone c hc
      obtain ⟨m, hmM, _, hzspan, rfl⟩ :=
        Submodule.mem_sup.mp (toSubmodule_sup_spanSingleton M y ▸ hCsup.le hcC)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzspan
      have ha0 : a ≠ 0 := fun ha ↦ hcM (by rw [ha, zero_smul, add_zero]; exact hmM)
      exact hCsup.not_ge (sup_le hMC.le (spanSingleton_le_iff.mpr <| by
        change y ∈ C.toSubmodule; simpa only [add_sub_cancel_left, inv_smul_smul₀ ha0] using
          C.toSubmodule.smul_mem a⁻¹ (C.toSubmodule.sub_mem hcC (hMC.le hmM))))⟩

/-- Husimi's orthomodular law on `ClosedSubspace h han` holds if and only if `IsOrthomodular h`. -/
theorem completeOrthomodularLattice_iff_isOrthomodular
    (h : StarHermitianForm K H) (han : IsAnisotropic h) :
    (∀ ⦃M N : ClosedSubspace h han⦄, M ≤ N → N = M ⊔ (N ⊓ Mᶜ)) ↔ IsOrthomodular h := by
  refine ⟨fun hom ↦ ⟨han, fun Msub hMcl ↦ eq_top_iff.mpr fun x _ ↦ ?_⟩,
    fun hom M N hMN ↦ (IsOrthomodular.toCompleteOrthomodularLattice hom).orthomodular hMN⟩
  let M : ClosedSubspace h han := ⟨Msub, hMcl⟩
  by_cases hxM : x ∈ M; · exact Submodule.mem_sup_left hxM
  · let N : ClosedSubspace h han := M ⊔ spanSingleton h han x
    have hN : N = M ⊔ (N ⊓ Mᶜ) := hom le_sup_left
    have hinf_ne : (N ⊓ Mᶜ).toSubmodule ≠ ⊥ := fun hbot ↦ by
      rw [toSubmodule_injective (hbot.trans toSubmodule_bot.symm), sup_bot_eq] at hN
      exact hxM (hN ▸ ((le_sup_right : spanSingleton h han x ≤ M ⊔ spanSingleton h han x)
        (spanSingleton_le_iff.mp le_rfl)))
    rw [ne_eq, Submodule.eq_bot_iff] at hinf_ne; push Not at hinf_ne
    obtain ⟨y, ⟨hyN, hyMc⟩, hy0⟩ := hinf_ne
    obtain ⟨m, hmM, _, hzspan, hmy⟩ :=
      Submodule.mem_sup.mp (toSubmodule_sup_spanSingleton M x ▸ (hyN : y ∈ N.toSubmodule))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzspan
    have ha0 : a ≠ 0 := fun ha ↦ hy0 <| by
      rw [ha, zero_smul, add_zero] at hmy; exact han y (hyMc y (hmy ▸ hmM))
    rw [show x = -(a⁻¹ • m) + a⁻¹ • y by
      rw [← inv_smul_smul₀ ha0 x, eq_sub_of_add_eq' hmy, smul_sub, sub_eq_add_neg, add_comm]]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (M.toSubmodule.neg_mem
      (M.toSubmodule.smul_mem a⁻¹ hmM)))
      (Submodule.mem_sup_right ((perpSubmodule h (M : Set H)).smul_mem a⁻¹ hyMc))

end ClosedSubspace
end DivisionRingBase

/-! ### The Projective Orthoset `Projective h han` and Semilinear Transport -/

section ProjectiveOrthoset
variable {K : Type u} {H : Type v} [DivisionRing K] [StarRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]

/-- The orthoset `P(H)` of 1-dimensional subspaces `ℙ Kᵐᵒᵖ H` equipped with orthogonality
induced by an anisotropic `*`-Hermitian form `h`. -/
@[ext] structure Projective (h : StarHermitianForm K H) (han : IsAnisotropic h) where
  /-- Construct from a point in `ℙ Kᵐᵒᵖ H`. -/ ofPt ::
  /-- Underlying point of `ℙ Kᵐᵒᵖ H`. -/ pt : ℙ Kᵐᵒᵖ H

namespace Projective
section Core
variable {h : StarHermitianForm K H} {han : IsAnisotropic h}

variable (h han) in
/-- Construct a point in `Projective h han` from a nonzero vector `x : H`. -/
def mk (x : H) (hx : x ≠ 0) : Projective h han := ⟨Projectivization.mk Kᵐᵒᵖ x hx⟩

lemma mk_def (x : H) (hx : x ≠ 0) : mk h han x hx = ⟨Projectivization.mk Kᵐᵒᵖ x hx⟩ := rfl

@[simp] theorem submodule_mk (x : H) (hx : x ≠ 0) :
    (mk h han x hx).pt.submodule = Kᵐᵒᵖ ∙ x := Projectivization.submodule_mk x hx

theorem mk_submodule_le_iff (x : H) (hx : x ≠ 0) (M : Submodule Kᵐᵒᵖ H) :
    (mk h han x hx).pt.submodule ≤ M ↔ x ∈ M := by
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem]

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {P : Projective h han → Prop} (H0 : ∀ (x : H) (hx : x ≠ 0), P (mk h han x hx)) :
    ∀ p : Projective h han, P p
  | ⟨p⟩ => Projectivization.ind (fun x hx ↦ H0 x hx) p

theorem mk_eq_mk_iff {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk h han x hx = mk h han y hy ↔ ∃ a : K, op a • y = x := by
  rw [mk_def, mk_def, ofPt.injEq, Projectivization.mk_eq_mk_iff' Kᵐᵒᵖ]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.unop, by simpa only [op_unop] using ha⟩, fun ⟨a, ha⟩ ↦ ⟨op a, ha⟩⟩

instance instOrthoset : Orthoset (Projective h han) where
  perp p q := ∀ u ∈ p.pt.submodule, ∀ v ∈ q.pt.submodule, h u v = 0
  perp_symm {_ _} hpq v hv u hu := (apply_eq_zero_comm h).mp (hpq u hu v hv)
  perp_irrefl p hp := p.pt.rep_ne_zero (han p.pt.rep (hp p.pt.rep
    (by rw [p.pt.submodule_eq]; exact Submodule.subset_span rfl)
    p.pt.rep (by rw [p.pt.submodule_eq]; exact Submodule.subset_span rfl)))

@[simp, grind =] theorem perp_mk_iff {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    mk h han x hx ⊥ₒ mk h han y hy ↔ h x y = 0 := by
  refine ⟨fun hp ↦ hp x (by rw [submodule_mk]; exact Submodule.subset_span rfl)
      y (by rw [submodule_mk]; exact Submodule.subset_span rfl), fun hxy u hu v hv ↦ ?_⟩
  rw [submodule_mk, Submodule.mem_span_singleton] at hu hv
  obtain ⟨a, rfl⟩ := hu; obtain ⟨b, rfl⟩ := hv
  rw [← op_unop a, ← op_unop b, h.op_smul_left, h.op_smul_right, hxy, zero_mul, mul_zero]

theorem mk_rep (p : Projective h han) : mk h han p.pt.rep p.pt.rep_ne_zero = p := by
  ext1; exact p.pt.mk_rep

theorem perp_iff_rep {p q : Projective h han} : p ⊥ₒ q ↔ h p.pt.rep q.pt.rep = 0 := by
  simpa only [mk_rep] using
    perp_mk_iff (h := h) (han := han) p.pt.rep_ne_zero q.pt.rep_ne_zero

theorem perp_iff_submodule {p q : Projective h han} :
    p ⊥ₒ q ↔ ∀ u ∈ p.pt.submodule, ∀ v ∈ q.pt.submodule, h u v = 0 := Iff.rfl

instance instNonempty [Nontrivial H] : Nonempty (Projective h han) :=
  let ⟨x, hx⟩ := exists_ne (0 : H); ⟨mk h han x hx⟩

end Core

section StructureTheorems
variable (h : StarHermitianForm K H) (han : IsAnisotropic h)

/-- The projective orthoset `Projective h han` is point-closed over any division `*`-ring. -/
theorem isPointClosed_projective : IsPointClosed (Projective h han) := fun p ↦ by
  induction p with | H0 x hx =>
  rw [isOrthoClosed_iff]; ext q; induction q with | H0 y hy =>
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hqq ↦ ?_, fun hEq ↦ hEq ▸ subset_perpSet_perpSet _ (Set.mem_singleton _)⟩
  have hy_cl : y ∈ perpSubmodule h (perpSubmodule h ((Kᵐᵒᵖ ∙ x) : Set H) : Set H) := fun z hz ↦ by
    by_cases hz0 : z = 0; · rw [hz0, h.zero_right]
    · exact (perp_mk_iff hy hz0).mp (hqq _ fun r hr ↦ by
        rw [Set.mem_singleton_iff.mp hr, perp_mk_iff]; exact hz x (Submodule.subset_span rfl))
  rw [isClosedSubmodule_span_singleton han x, Submodule.mem_span_singleton] at hy_cl
  obtain ⟨a, ha⟩ := hy_cl; exact (mk_eq_mk_iff hy hx).mpr ⟨a.unop, by simpa only [op_unop] using ha⟩

/-- The projective orthoset `Projective h han` is irreducible (even in characteristic `2`). -/
theorem isIrreducible_projective : IsIrreducible (Projective h han) := by
  rintro ⟨A, B, ⟨p, hpA⟩, ⟨q, hqB⟩, hunion, _, hperp⟩
  induction p with | H0 x hx => induction q with | H0 y hy =>
  have hxy : h x y = 0 := (perp_mk_iff hx hy).mp (hperp _ hpA _ hqB)
  have hsum_ne : x + y ≠ 0 := fun h0 ↦ hx (han x <| by
    rw [eq_neg_of_add_eq_zero_right h0, h.neg_right, neg_eq_zero] at hxy; exact hxy)
  rcases (show mk h han (x + y) hsum_ne ∈ A ∪ B by rw [hunion]; trivial) with hrA | hrB
  · have hrq := hperp _ hrA _ hqB
    rw [perp_mk_iff, h.add_left, hxy, zero_add] at hrq; exact hy (han y hrq)
  · have hpr := hperp _ hpA _ hrB
    rw [perp_mk_iff, h.add_right, hxy, add_zero] at hpr; exact hx (han x hpr)

theorem perpSet_projective_closedSubspace (M : ClosedSubspace h han) :
    perpSet ({p : Projective h han | p.pt.submodule ≤ M.toSubmodule} : Set (Projective h han)) =
      {p : Projective h han | p.pt.submodule ≤ (Mᶜ).toSubmodule} := by
  ext p; induction p with | H0 x hx =>
  simp only [mem_perpSet_iff, Set.mem_ofPred_eq, ClosedSubspace.toSubmodule_compl,
    mk_submodule_le_iff]
  refine ⟨fun hp y hy ↦ ?_, fun hxM _ hq u hu v hv ↦ ?_⟩
  · by_cases hy0 : y = 0; · rw [hy0, h.zero_right]
    · exact hp (mk h han y hy0) ((mk_submodule_le_iff y hy0 M.toSubmodule).mpr hy)
        x (by rw [submodule_mk]; exact Submodule.subset_span rfl)
        y (by rw [submodule_mk]; exact Submodule.subset_span rfl)
  · rw [submodule_mk, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu; rw [← op_unop a, h.op_smul_left, hxM v (hq hv), mul_zero]

/-- Canonical ortholattice isomorphism `ClosedSubspace h han ≃ₒ⊥ OrthoClosed (Projective h han)`. -/
def closedSubspaceOrderIsoOrthoClosed :
    ClosedSubspace h han ≃ₒ⊥ OrthoClosed (Projective h han) where
  toFun M := ⟨{p : Projective h han | p.pt.submodule ≤ M.toSubmodule}, by
    rw [isOrthoClosed_iff, perpSet_projective_closedSubspace, perpSet_projective_closedSubspace,
      show Mᶜᶜ = M from Ortholattice.compl_compl M]⟩
  invFun A := ClosedSubspace.closure h han {x : H | ∃ hx : x ≠ 0, mk h han x hx ∈ A}
  left_inv M := ClosedSubspace.toSubmodule_injective <| by
    have hperp : perpSubmodule h {x : H | ∃ hx : x ≠ 0, mk h han x hx ∈
        ({p : Projective h han | p.pt.submodule ≤ M.toSubmodule} : Set _)} =
        perpSubmodule h (M : Set H) := by
      ext y; simp only [SetLike.mem_coe, mem_perpSubmodule_iff, Set.mem_ofPred_eq]
      refine ⟨fun hy x hx ↦ ?_, fun hy x ⟨hx0, hxsub⟩ ↦
        hy x ((mk_submodule_le_iff x hx0 M.toSubmodule).mp hxsub)⟩
      by_cases hx0 : x = 0; · rw [hx0, h.zero_right]
      · exact hy x ⟨hx0, (mk_submodule_le_iff x hx0 M.toSubmodule).mpr hx⟩
    exact (congrArg (fun S : Submodule Kᵐᵒᵖ H ↦ perpSubmodule h (S : Set H)) hperp).trans
      M.perpSubmodule_perpSubmodule
  right_inv A := by
    ext p; induction p with | H0 x hx =>
    dsimp only; change (mk h han x hx).pt.submodule ≤ (ClosedSubspace.closure h han _).toSubmodule ↔
      mk h han x hx ∈ A
    rw [mk_submodule_le_iff, ClosedSubspace.toSubmodule_closure, mem_perpSubmodule_iff]
    refine ⟨fun hxcl ↦ ?_, fun hxA y hy ↦ (apply_eq_zero_comm h).mp (hy x ⟨hx, hxA⟩)⟩
    change mk h han x hx ∈ (A : Set (Projective h han)); rw [← A.perpSet_perpSet, mem_perpSet_iff]
    intro q hq; induction q with | H0 y hy =>
    rw [perp_mk_iff]; exact hxcl y fun z ⟨hz0, hzA⟩ ↦ (perp_mk_iff hy hz0).mp (hq _ hzA)
  map_rel_iff' {M N} :=
    ⟨fun hsub x hxM ↦ by
      by_cases hx0 : x = 0; · subst hx0; exact N.toSubmodule.zero_mem
      · exact (mk_submodule_le_iff x hx0 N.toSubmodule).mp <| @hsub (mk h han x hx0) <| by
          change (mk h han x hx0).pt.submodule ≤ M.toSubmodule
          exact (mk_submodule_le_iff x hx0 M.toSubmodule).mpr hxM,
     fun hMN p (hp : p.pt.submodule ≤ M.toSubmodule) ↦ hp.trans hMN⟩
  map_compl' M := SetLike.coe_injective (perpSet_projective_closedSubspace h han M).symm

theorem mem_closedSubspaceOrderIsoOrthoClosed_iff (M : ClosedSubspace h han)
    (p : Projective h han) :
    p ∈ closedSubspaceOrderIsoOrthoClosed h han M ↔ p.pt.submodule ≤ M.toSubmodule := by
  dsimp only [closedSubspaceOrderIsoOrthoClosed]; rfl

@[simp] theorem mk_mem_closedSubspaceOrderIsoOrthoClosed_iff (M : ClosedSubspace h han)
    (x : H) (hx : x ≠ 0) :
    mk h han x hx ∈ closedSubspaceOrderIsoOrthoClosed h han M ↔ x ∈ M := by
  rw [mem_closedSubspaceOrderIsoOrthoClosed_iff, mk_submodule_le_iff]; rfl

/-- `ClosedSubspace h han` is product-irreducible for every anisotropic Hermitian space over a
division `*`-ring. -/
theorem isProductIrreducible_closedSubspace : IsProductIrreducible (ClosedSubspace h han) :=
  OrthoLatticeIso.isProductIrreducible_of_orthoLatticeIso (closedSubspaceOrderIsoOrthoClosed h han)
    (isProductIrreducible_orthoClosed_of_isPointClosed (isPointClosed_projective h han)
      (isIrreducible_projective h han))

end StructureTheorems

section SemilinearTransport
variable {K₁ K₂ H₁ H₂ : Type*}
  [DivisionRing K₁] [StarRing K₁] [AddCommGroup H₁] [Module K₁ᵐᵒᵖ H₁]
  [DivisionRing K₂] [StarRing K₂] [AddCommGroup H₂] [Module K₂ᵐᵒᵖ H₂]

private lemma mk_semilinear_rep {h₁ : StarHermitianForm K₁ H₁} {han₁ : IsAnisotropic h₁}
    {h₂ : StarHermitianForm K₂ H₂} {han₂ : IsAnisotropic h₂}
    {σ : K₁ᵐᵒᵖ →+* K₂ᵐᵒᵖ} {σ' : K₂ᵐᵒᵖ →+* K₁ᵐᵒᵖ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (T : H₁ ≃ₛₗ[σ] H₂) {x : H₁} (hx : x ≠ 0) (htx : T x ≠ 0) (hr : T (mk h₁ han₁ x hx).pt.rep ≠ 0) :
    mk h₂ han₂ (T (mk h₁ han₁ x hx).pt.rep) hr = mk h₂ han₂ (T x) htx := by
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff (mk h₁ han₁ x hx).pt.rep_ne_zero hx).mp (mk_rep _)
  exact (mk_eq_mk_iff hr htx).mpr ⟨(σ (op a)).unop, by rw [op_unop, ← map_smulₛₗ, ha]⟩

/-- An orthogonality-preserving semilinear equivalence `T : H₁ ≃ₛₗ[σ] H₂` induces an orthoset
isomorphism `Projective h₁ han₁ ≃⊥ₒ Projective h₂ han₂`. -/
noncomputable def congrOfSemilinearEquiv
    {h₁ : StarHermitianForm K₁ H₁} {han₁ : IsAnisotropic h₁}
    {h₂ : StarHermitianForm K₂ H₂} {han₂ : IsAnisotropic h₂}
    {σ : K₁ᵐᵒᵖ →+* K₂ᵐᵒᵖ} {σ' : K₂ᵐᵒᵖ →+* K₁ᵐᵒᵖ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (T : H₁ ≃ₛₗ[σ] H₂) (hperp : ∀ x y : H₁, h₂ (T x) (T y) = 0 ↔ h₁ x y = 0) :
    Projective h₁ han₁ ≃⊥ₒ Projective h₂ han₂ where
  toFun p := mk h₂ han₂ (T p.pt.rep)
    fun h0 ↦ p.pt.rep_ne_zero (T.toEquiv.injective (h0.trans (map_zero T).symm))
  invFun q := mk h₁ han₁ (T.symm q.pt.rep)
    fun h0 ↦ q.pt.rep_ne_zero (T.symm.toEquiv.injective (h0.trans (map_zero T.symm).symm))
  left_inv p := by
    induction p using ind with | H0 x hx =>
    have hTx : T x ≠ 0 := fun h0 ↦ hx (T.toEquiv.injective (h0.trans (map_zero T).symm))
    have hSTx : T.symm (T x) ≠ 0 := by rwa [T.symm_apply_apply]
    dsimp only; rw [mk_semilinear_rep T hx hTx, mk_semilinear_rep T.symm hTx hSTx]
    exact (mk_eq_mk_iff hSTx hx).mpr ⟨1, by rw [op_one, one_smul, T.symm_apply_apply]⟩
  right_inv q := by
    induction q using ind with | H0 y hy =>
    have hSy : T.symm y ≠ 0 :=
      fun h0 ↦ hy (T.symm.toEquiv.injective (h0.trans (map_zero T.symm).symm))
    have hTSy : T (T.symm y) ≠ 0 := by rwa [T.apply_symm_apply]
    dsimp only; rw [mk_semilinear_rep T.symm hy hSy, mk_semilinear_rep T hSy hTSy]
    exact (mk_eq_mk_iff hTSy hy).mpr ⟨1, by rw [op_one, one_smul, T.apply_symm_apply]⟩
  map_perp_iff' {p q} := by
    rw [perp_mk_iff, hperp, ← perp_mk_iff p.pt.rep_ne_zero q.pt.rep_ne_zero, mk_rep, mk_rep]

@[simp] theorem congrOfSemilinearEquiv_mk
    {h₁ : StarHermitianForm K₁ H₁} {han₁ : IsAnisotropic h₁}
    {h₂ : StarHermitianForm K₂ H₂} {han₂ : IsAnisotropic h₂}
    {σ : K₁ᵐᵒᵖ →+* K₂ᵐᵒᵖ} {σ' : K₂ᵐᵒᵖ →+* K₁ᵐᵒᵖ} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    (T : H₁ ≃ₛₗ[σ] H₂) (hperp : ∀ x y : H₁, h₂ (T x) (T y) = 0 ↔ h₁ x y = 0)
    {x : H₁} (hx : x ≠ 0) :
    congrOfSemilinearEquiv T hperp (mk h₁ han₁ x hx) = mk h₂ han₂ (T x)
      fun h0 ↦ hx (T.toEquiv.injective (h0.trans (map_zero T).symm)) :=
  mk_semilinear_rep T hx _ _

end SemilinearTransport
end Projective
end ProjectiveOrthoset
end OrthomodularSpace
