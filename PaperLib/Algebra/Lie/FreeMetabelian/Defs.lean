module

public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Geometry.SubRiemannian.CarnotAlgebra
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Lie.Free.Grading

import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Lie.Free.LowerCentral
import TauCeti.Algebra.Lie.Graded.Hom
import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Metabelian Lie Algebras, Free Metabelian Lie Algebras, and Word-Length Grading

This module provides foundational infrastructure for metabelian Lie algebras, free metabelian Lie
algebras, lower-central congruence subgroups, and word-length gradings:

1. **Automorphism groups, congruence subgroups, and metabelian Lie algebras**:
   `LieEquiv.instGroupAutomorphism` (imported from `CarnotAlgebra`), `LieEquiv.congruenceSubgroup`,
   `LieEquiv.IAut R L k`, `LieEquiv.abelianizationHom` with kernel `IAut R L 1`, and
   `LieAlgebra.IsMetabelian`.
2. **Free metabelian Lie algebras and abelianization**:
   `FreeMetabelianLie R X = FreeLieAlgebra R X ⧸ derivedSeries 2` with `mk`, `of`, `lift`,
   `derivedSeries_one_comap`, `abelianizationEquiv`, `abelianizationLinearEquiv`, `mvPolyEnd`,
   `mvPolyEquiv`, and `abelianizationGLHom` with kernel `IAut R (FreeMetabelianLie R X) 1`.
3. **Word-length grading and tail ideals**:
   Homogeneity of `derivedSeries R (FreeLieAlgebra R X) k`, `derivedSeries 2 ≤ tailSubmodule 3`,
   `LieIdeal.gradedTail`, `FreeMetabelianLie.homogeneousSubmodule`, `gradedLieAlgebra`, and
   `tailSubmodule k = lowerCentralSeries k`.

## Main declarations

* `LieEquiv.aut_mul_apply`, `LieEquiv.congruenceSubgroup`, `LieEquiv.IAut`,
  `LieEquiv.abelianizationHom`, `LieEquiv.ker_abelianizationHom`, `LieAlgebra.IsMetabelian`.
* `LieAlgebra.FreeMetabelianLie`, `LieAlgebra.FreeMetabelianLie.mk`,
  `LieAlgebra.FreeMetabelianLie.of`, `LieAlgebra.FreeMetabelianLie.lift`,
  `LieAlgebra.FreeMetabelianLie.abelianizationEquiv`,
  `LieAlgebra.FreeMetabelianLie.abelianizationLinearEquiv`,
  `LieAlgebra.FreeMetabelianLie.mvPolyEnd`, `LieAlgebra.FreeMetabelianLie.mvPolyEquiv`,
  `LieAlgebra.FreeMetabelianLie.abelianizationGLHom`,
  `LieAlgebra.FreeMetabelianLie.ker_abelianizationGLHom`.
* `LieIdeal.gradedTail`, `FreeLieAlgebra.tailSubmodule`,
  `FreeLieAlgebra.derivedSeries_two_le_tailSubmodule_three`,
  `LieAlgebra.FreeMetabelianLie.homogeneousSubmodule`,
  `LieAlgebra.FreeMetabelianLie.gradedLieAlgebra`,
  `LieAlgebra.FreeMetabelianLie.tailSubmodule`.

## References

* Ualbai Umirbaev, *Erroneous proofs of the wildness of some automorphisms of free metabelian
  Lie algebras*, arXiv:2401.07182 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum Matrix

/-! ### 1. Lie automorphism groups, congruence subgroups, and metabelian Lie algebras -/

namespace LieEquiv

section AutGroup

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

theorem aut_mul_apply (f g : L ≃ₗ⁅R⁆ L) (x : L) : (f * g) x = f (g x) := rfl

private theorem aut_inv_apply (f : L ≃ₗ⁅R⁆ L) (x : L) : f⁻¹ x = f.symm x := rfl

private theorem aut_one_eq_refl : (1 : L ≃ₗ⁅R⁆ L) = refl := rfl

private theorem aut_mul_eq_trans (f g : L ≃ₗ⁅R⁆ L) : f * g = g.trans f := rfl

end AutGroup

section Congruence

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The congruence subgroup of Lie automorphisms acting trivially modulo a Lie ideal `I`. -/
def congruenceSubgroup (I : LieIdeal R L) : Subgroup (L ≃ₗ⁅R⁆ L) where
  carrier := {φ | ∀ x : L, φ x - x ∈ I}
  one_mem' x := by simp [I.zero_mem]
  mul_mem' {φ ψ} hφ hψ x := by
    have hid : φ (ψ x) - x = (φ (ψ x - x) - (ψ x - x)) + (ψ x - x) + (φ x - x) := by
      simp [map_sub]
    rw [aut_mul_apply, hid]
    exact I.add_mem (I.add_mem (hφ (ψ x - x)) (hψ x)) (hφ x)
  inv_mem' {φ} hφ x := by
    have h := hφ (φ.symm x); rw [apply_symm_apply] at h
    simpa [aut_inv_apply] using I.neg_mem h

@[simp, grind =] theorem mem_congruenceSubgroup_iff {I : LieIdeal R L} {φ : L ≃ₗ⁅R⁆ L} :
    φ ∈ congruenceSubgroup I ↔ ∀ x : L, φ x - x ∈ I := Iff.rfl

@[simp] theorem congruenceSubgroup_top : congruenceSubgroup (⊤ : LieIdeal R L) = ⊤ :=
  eq_top_iff.2 fun _ _ _ ↦ LieSubmodule.mem_top _

@[simp] theorem congruenceSubgroup_bot : congruenceSubgroup (⊥ : LieIdeal R L) = ⊥ :=
  eq_bot_iff.2 fun _ hφ ↦ ext fun x ↦ sub_eq_zero.1 ((LieSubmodule.mem_bot _).1 (hφ x))

theorem congruenceSubgroup_mono : Monotone (congruenceSubgroup (R := R) (L := L)) :=
  fun _ _ hIJ _ hφ x ↦ hIJ (hφ x)

theorem congruenceSubgroup_normal_of_forall_map_le (I : LieIdeal R L)
    (hI : ∀ ψ : L ≃ₗ⁅R⁆ L, I.map (ψ : L →ₗ⁅R⁆ L) ≤ I) : (congruenceSubgroup I).Normal where
  conj_mem φ hφ ψ x := by
    have hmap := hI ψ (LieIdeal.mem_map (hφ (ψ.symm x)))
    simpa [aut_mul_apply, aut_inv_apply, map_sub, apply_symm_apply] using hmap

theorem mem_congruenceSubgroup_of_lieSpan_eq_top {I : LieIdeal R L} {s : Set L}
    (hs : LieSubalgebra.lieSpan R L s = ⊤) {φ : L ≃ₗ⁅R⁆ L} :
    φ ∈ congruenceSubgroup I ↔ ∀ x ∈ s, φ x - x ∈ I := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  let K : LieSubalgebra R L :=
    { carrier := {y : L | φ y - y ∈ I}
      zero_mem' := by simp [I.zero_mem]
      add_mem' := fun {a b} ha hb ↦ by
        change φ (a + b) - (a + b) ∈ I; rw [map_add, add_sub_add_comm]; exact I.add_mem ha hb
      smul_mem' := fun r {a} ha ↦ by
        change φ (r • a) - r • a ∈ I; rw [map_smul, ← smul_sub]; exact I.smul_mem r ha
      lie_mem' := fun {a b} ha hb ↦ by
        change φ ⁅a, b⁆ - ⁅a, b⁆ ∈ I
        have hid : φ ⁅a, b⁆ - ⁅a, b⁆ = -⁅φ b, φ a - a⁆ + ⁅a, φ b - b⁆ := by
          rw [LieEquiv.map_lie, lie_skew (φ a - a) (φ b), sub_lie, lie_sub]; abel
        rw [hid]; exact I.add_mem (I.neg_mem (I.lie_mem ha)) (I.lie_mem hb) }
  have hK : LieSubalgebra.lieSpan R L s ≤ K := LieSubalgebra.lieSpan_le.2 fun y hy ↦ h y hy
  rw [hs] at hK; exact hK (LieSubalgebra.mem_top x)

variable (R L)

/-- The `k`-th lower-central congruence subgroup `IAut R L k`. -/
def IAut (k : ℕ) : Subgroup (L ≃ₗ⁅R⁆ L) :=
  congruenceSubgroup (LieModule.lowerCentralSeries R L L k)

theorem IAut_def (k : ℕ) :
    IAut R L k = congruenceSubgroup (LieModule.lowerCentralSeries R L L k) := rfl

variable {R L}

@[simp, grind =] theorem mem_IAut_iff {k : ℕ} {φ : L ≃ₗ⁅R⁆ L} :
    φ ∈ IAut R L k ↔ ∀ x : L, φ x - x ∈ LieModule.lowerCentralSeries R L L k := Iff.rfl

@[simp] theorem IAut_zero : IAut R L 0 = ⊤ := by
  rw [IAut_def, LieModule.lowerCentralSeries_zero]; exact congruenceSubgroup_top

theorem IAut_antitone : Antitone (IAut R L) :=
  fun _ _ hkl ↦ congruenceSubgroup_mono (LieModule.antitone_lowerCentralSeries R L L hkl)

instance instNormalIAut (k : ℕ) : (IAut R L k).Normal :=
  congruenceSubgroup_normal_of_forall_map_le _ fun ψ ↦
    LieIdeal.map_lowerCentralSeries_le (f := (ψ : L →ₗ⁅R⁆ L)) k

variable (R L)

/-- Group homomorphism sending an automorphism of `L` to its induced automorphism on
`LieAlgebra.Abelianization R L`. -/
def abelianizationHom :
    (L ≃ₗ⁅R⁆ L) →* (LieAlgebra.Abelianization R L ≃ₗ⁅R⁆ LieAlgebra.Abelianization R L) where
  toFun φ := φ.abelianizationCongr
  map_one' := by
    ext q; obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
    simp [abelianizationCongr_mk]
  map_mul' φ ψ := by
    ext q; obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
    simp [abelianizationCongr_mk]

@[simp] theorem abelianizationHom_apply (φ : L ≃ₗ⁅R⁆ L) :
    abelianizationHom R L φ = φ.abelianizationCongr := rfl

theorem ker_abelianizationHom : (abelianizationHom R L).ker = IAut R L 1 := by
  ext φ
  rw [MonoidHom.mem_ker, mem_IAut_iff]
  have h1 : LieModule.lowerCentralSeries R L L 1 = LieAlgebra.derivedSeries R L 1 := rfl
  rw [h1]; constructor
  · intro hφ x
    have hx := DFunLike.congr_fun hφ (LieAlgebra.Abelianization.mk R L x)
    change φ.abelianizationCongr (LieAlgebra.Abelianization.mk R L x) =
      LieAlgebra.Abelianization.mk R L x at hx
    rwa [abelianizationCongr_mk, ← sub_eq_zero, ← map_sub,
      LieAlgebra.Abelianization.mk_eq_zero_iff] at hx
  · intro hφ; ext q; obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R L q
    change φ.abelianizationCongr (LieAlgebra.Abelianization.mk R L x) =
      LieAlgebra.Abelianization.mk R L x
    rw [abelianizationCongr_mk, ← sub_eq_zero, ← map_sub,
      LieAlgebra.Abelianization.mk_eq_zero_iff]
    exact hφ x

end Congruence

end LieEquiv

namespace LieAlgebra

section Metabelian

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An `R`-Lie algebra `L` is *metabelian* if `LieAlgebra.derivedSeries R L 2 = ⊥`. -/
@[mk_iff]
class IsMetabelian : Prop where
  /-- The second derived ideal of `L` vanishes. -/
  derivedSeries_two_eq_bot : derivedSeries R L 2 = ⊥

variable {R L}

theorem isMetabelian_iff_lie_lie :
    IsMetabelian R L ↔ ∀ a b c d : L, ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 := by
  rw [isMetabelian_iff, derivedSeries_def, derivedSeriesOfIdeal_succ, eq_bot_iff,
    ← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.bot_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
  have hmem : ∀ a b : L, ⁅a, b⁆ ∈ (derivedSeries R L 1).toSubmodule := fun a b ↦ by
    rw [← LieIdeal.toLieSubalgebra_toSubmodule, coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨a, b, rfl⟩
  constructor
  · intro h a b c d
    exact (Submodule.mem_bot R).1 (h ⟨⁅a, b⁆, hmem a b, ⁅c, d⁆, hmem c d, rfl⟩)
  · rintro h _ ⟨u, hu, v, hv, rfl⟩
    rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
      coe_derivedSeries_one_eq] at hu hv
    rw [SetLike.mem_coe, Submodule.mem_bot]
    refine Submodule.span_induction (p := fun u _ ↦ ⁅u, v⁆ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [add_lie, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [smul_lie, hx, smul_zero]) hu
    rintro _ ⟨a, b, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ ⁅⁅a, b⁆, v⁆ = 0) ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [lie_add, hx, hy, add_zero])
      (fun r x _ hx ↦ by rw [lie_smul, hx, smul_zero]) hv
    rintro _ ⟨c, d, rfl⟩; exact h a b c d

theorem isMetabelian_lie_lie [IsMetabelian R L] (a b c d : L) : ⁅⁅a, b⁆, ⁅c, d⁆⁆ = 0 :=
  isMetabelian_iff_lie_lie (R := R).1 inferInstance a b c d

theorem isMetabelian_iff_isLieAbelian_derivedSeries_one :
    IsMetabelian R L ↔ IsLieAbelian (derivedSeries R L 1) := by
  rw [isMetabelian_iff, derivedSeries_def, ← abelian_iff_derived_succ_eq_bot (⊤ : LieIdeal R L) 1]

instance instIsLieAbelianDerivedSeriesOneOfIsMetabelian [IsMetabelian R L] :
    IsLieAbelian (derivedSeries R L 1) :=
  isMetabelian_iff_isLieAbelian_derivedSeries_one.1 inferInstance

instance instIsMetabelianOfIsLieAbelian [IsLieAbelian L] : IsMetabelian R L :=
  isMetabelian_iff_lie_lie.2 fun a b c d ↦ by simp [trivial_lie_zero]

theorem isSolvable_of_isMetabelian [IsMetabelian R L] : IsSolvable L := by
  refine ⟨2, ?_⟩
  rw [← SetLike.coe_set_eq, ← LieIdeal.coe_derivedSeries_eq_int (R := R) (L := L) 2,
    IsMetabelian.derivedSeries_two_eq_bot (R := R) (L := L)]
  rfl

theorem isMetabelian_of_injective {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {f : L₁ →ₗ⁅R⁆ L₂} (hf : Function.Injective f)
    [IsMetabelian R L₂] : IsMetabelian R L₁ :=
  isMetabelian_iff_lie_lie.2 fun a b c d ↦ hf <| by
    simp only [LieHom.map_lie, map_zero, isMetabelian_lie_lie (R := R)]

theorem isMetabelian_of_surjective {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] {f : L₁ →ₗ⁅R⁆ L₂} (hf : Function.Surjective f)
    [IsMetabelian R L₁] : IsMetabelian R L₂ :=
  (isMetabelian_iff R L₂).2 <| by
    rw [← LieIdeal.derivedSeries_map_eq 2 hf,
      IsMetabelian.derivedSeries_two_eq_bot (R := R) (L := L₁)]
    simp

instance instIsMetabelianQuotientDerivedSeriesTwo :
    IsMetabelian R (L ⧸ derivedSeries R L 2) :=
  isMetabelian_iff_lie_lie.2 fun a b c d ↦ by
    obtain ⟨a, rfl⟩ := (derivedSeries R L 2).surjective_mkQ a
    obtain ⟨b, rfl⟩ := (derivedSeries R L 2).surjective_mkQ b
    obtain ⟨c, rfl⟩ := (derivedSeries R L 2).surjective_mkQ c
    obtain ⟨d, rfl⟩ := (derivedSeries R L 2).surjective_mkQ d
    rw [← LieHom.map_lie, ← LieHom.map_lie, ← LieHom.map_lie, LieIdeal.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, derivedSeries_def, derivedSeriesOfIdeal_succ]
    refine LieSubmodule.lie_mem_lie ?_ ?_ <;>
      · rw [derivedSeriesOfIdeal_succ]; exact LieSubmodule.lie_mem_lie trivial trivial

end Metabelian

/-! ### 2. The free metabelian Lie algebra and its abelianization -/

noncomputable section

/-- The *free metabelian Lie algebra* over `R` on `X`, defined as
`FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2`. -/
def FreeMetabelianLie (R : Type*) (X : Type*) [CommRing R] : Type _ :=
  FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2

namespace FreeMetabelianLie

section Instances

variable {R : Type*} {X : Type*} [CommRing R]

instance : AddCommGroup (FreeMetabelianLie R X) := inferInstanceAs <| AddCommGroup
  (FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2)

instance : Module R (FreeMetabelianLie R X) := inferInstanceAs <| Module R
  (FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2)

instance : LieRing (FreeMetabelianLie R X) := inferInstanceAs <| LieRing
  (FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2)

instance : LieAlgebra R (FreeMetabelianLie R X) := inferInstanceAs <| LieAlgebra R
  (FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2)

instance : Inhabited (FreeMetabelianLie R X) := ⟨0⟩

instance : LieAlgebra.IsMetabelian R (FreeMetabelianLie R X) :=
  inferInstanceAs <| LieAlgebra.IsMetabelian R
    (FreeLieAlgebra R X ⧸ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2)

end Instances

section UniversalProperty

variable (R : Type*) (X : Type*) [CommRing R]

/-- The canonical quotient homomorphism `FreeLieAlgebra R X →ₗ⁅R⁆ FreeMetabelianLie R X`. -/
def mk : FreeLieAlgebra R X →ₗ⁅R⁆ FreeMetabelianLie R X :=
  (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).mkQ

theorem mk_surjective : Function.Surjective (mk R X) :=
  (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).surjective_mkQ

@[simp] theorem ker_mk : (mk R X).ker = LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 :=
  (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).mkQ_ker

variable {R X}

@[simp] theorem mk_eq_zero_iff {x : FreeLieAlgebra R X} :
    mk R X x = 0 ↔ x ∈ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 :=
  (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).mkQ_eq_zero

theorem mk_eq_mk_iff {x y : FreeLieAlgebra R X} :
    mk R X x = mk R X y ↔ x - y ∈ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

variable (R)

/-- The canonical embedding `X → FreeMetabelianLie R X` of the free generators. -/
def of : X → FreeMetabelianLie R X := fun x ↦ mk R X (FreeLieAlgebra.of R x)

@[simp] theorem mk_of (x : X) : mk R X (FreeLieAlgebra.of R x) = of R x := rfl

theorem lieSpan_range_of_eq_top :
    LieSubalgebra.lieSpan R (FreeMetabelianLie R X) (Set.range (of R)) = ⊤ := by
  have himg : mk R X '' Set.range (FreeLieAlgebra.of R) = Set.range (of R) := by
    ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mk_of]
  rw [← himg, ← LieSubalgebra.map_lieSpan, TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top]
  exact eq_top_iff.2 fun y _ ↦ by
    obtain ⟨x, rfl⟩ := mk_surjective R X y
    exact ⟨x, LieSubalgebra.mem_top x, rfl⟩

section Lift

variable {L : Type*} [LieRing L] [LieAlgebra R L] [LieAlgebra.IsMetabelian R L]

/-- Universal property of `FreeMetabelianLie R X`. -/
def lift : (X → L) ≃ (FreeMetabelianLie R X →ₗ⁅R⁆ L) where
  toFun f :=
    (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ (FreeLieAlgebra.lift R f) <| by
      intro x hx; rw [LieHom.mem_ker]
      have hmap : (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).map
          (FreeLieAlgebra.lift R f) ≤ LieAlgebra.derivedSeries R L 2 :=
        LieIdeal.derivedSeries_map_le 2
      rw [LieAlgebra.IsMetabelian.derivedSeries_two_eq_bot (R := R) (L := L),
        le_bot_iff, LieIdeal.map_eq_bot_iff] at hmap
      exact hmap hx
  invFun F := F ∘ of R
  left_inv f := by
    ext x
    change ((LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ
      (FreeLieAlgebra.lift R f) _) (LieSubmodule.Quotient.mk (FreeLieAlgebra.of R x)) = f x
    rw [LieIdeal.liftQ_apply, FreeLieAlgebra.lift_of_apply]
  right_inv F := by
    ext y; obtain ⟨x, rfl⟩ := mk_surjective R X y
    have hcomp : FreeLieAlgebra.lift R (F ∘ of R) = F.comp (mk R X) := by
      apply FreeLieAlgebra.hom_ext; intro s; simp [mk_of]
    change ((LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ
      (FreeLieAlgebra.lift R (F ∘ of R)) _) (LieSubmodule.Quotient.mk x) = F (mk R X x)
    rw [LieIdeal.liftQ_apply]; exact DFunLike.congr_fun hcomp x

variable {R}

@[simp] theorem lift_symm_apply (F : FreeMetabelianLie R X →ₗ⁅R⁆ L) :
    (lift R).symm F = F ∘ of R := rfl

@[simp] theorem lift_mk (f : X → L) (x : FreeLieAlgebra R X) :
    lift R f (mk R X x) = FreeLieAlgebra.lift R f x := by
  change ((LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).liftQ
    (FreeLieAlgebra.lift R f) _) (LieSubmodule.Quotient.mk x) = _
  rw [LieIdeal.liftQ_apply]

@[simp] theorem lift_of_apply (f : X → L) (x : X) : lift R f (of R x) = f x :=
  (lift_mk f (FreeLieAlgebra.of R x)).trans (FreeLieAlgebra.lift_of_apply f x)

@[simp] theorem of_comp_lift (f : X → L) : lift R f ∘ of R = f := (lift R).left_inv f

@[simp] theorem lift_comp_of (F : FreeMetabelianLie R X →ₗ⁅R⁆ L) : lift R (F ∘ of R) = F :=
  (lift R).apply_symm_apply F

@[simp] theorem lift_unique (f : X → L) (g : FreeMetabelianLie R X →ₗ⁅R⁆ L) :
    g ∘ of R = f ↔ g = lift R f := (lift R).symm_apply_eq

@[ext] theorem hom_ext {F₁ F₂ : FreeMetabelianLie R X →ₗ⁅R⁆ L}
    (h : ∀ x, F₁ (of R x) = F₂ (of R x)) :
    F₁ = F₂ := (lift R).symm.injective (funext h)

end Lift

end UniversalProperty

section Abelianization

variable (R : Type*) (X : Type*) [CommRing R]

theorem derivedSeries_one_comap :
    (LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1).comap (mk R X) =
      LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 1 := by
  apply le_antisymm
  · intro x hx
    rw [LieIdeal.mem_comap, ← LieIdeal.derivedSeries_map_eq 1 (mk_surjective R X),
      ← LieSubmodule.mem_toSubmodule, LieIdeal.coe_map_of_surjective (mk_surjective R X),
      Submodule.mem_map] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have hker : x - y ∈ LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 := by
      rw [← mk_eq_zero_iff, map_sub]; exact sub_eq_zero.2 hyx.symm
    have hle : LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 ≤
        LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 1 :=
      LieAlgebra.derivedSeriesOfIdeal_antitone (I := ⊤) (by decide : 1 ≤ 2)
    rw [← sub_add_cancel x y]
    exact (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 1).add_mem (hle hker) hy
  · intro x hx; rw [LieIdeal.mem_comap]; exact LieIdeal.derivedSeries_map_le 1 (LieIdeal.mem_map hx)

/-- The canonical Lie isomorphism between `Abelianization R (FreeMetabelianLie R X)` and
`Abelianization R (FreeLieAlgebra R X)`. -/
def abelianizationEquiv :
    LieAlgebra.Abelianization R (FreeMetabelianLie R X) ≃ₗ⁅R⁆
      LieAlgebra.Abelianization R (FreeLieAlgebra R X) :=
  let toFreeAb : FreeMetabelianLie R X →ₗ⁅R⁆ LieAlgebra.Abelianization R (FreeLieAlgebra R X) :=
    lift R (fun x ↦ LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x))
  have hcomp : toFreeAb.comp (mk R X) = LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) := by
    apply FreeLieAlgebra.hom_ext; intro s; simp [toFreeAb]
  { toFun := LieAlgebra.Abelianization.lift toFreeAb
    invFun := (mk R X).abelianizationMap
    map_add' := map_add _
    map_smul' := map_smul _
    map_lie' := fun {x y} ↦ LieHom.map_lie _ x y
    left_inv := fun q ↦ by
      obtain ⟨y, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R _ q
      obtain ⟨x, rfl⟩ := mk_surjective R X y
      change (mk R X).abelianizationMap (LieAlgebra.Abelianization.lift toFreeAb _) = _
      rw [LieAlgebra.Abelianization.lift_mk, ← LieHom.comp_apply toFreeAb (mk R X), hcomp,
        LieHom.abelianizationMap_mk]
    right_inv := fun q ↦ by
      obtain ⟨x, rfl⟩ := LieAlgebra.Abelianization.mk_surjective R _ q
      change LieAlgebra.Abelianization.lift toFreeAb ((mk R X).abelianizationMap _) = _
      rw [LieHom.abelianizationMap_mk, LieAlgebra.Abelianization.lift_mk,
        ← LieHom.comp_apply toFreeAb (mk R X), hcomp] }

@[simp] theorem abelianizationEquiv_mk_of (x : X) :
    abelianizationEquiv R X (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R x)) =
      LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x) := by
  change LieAlgebra.Abelianization.lift _ _ = _
  rw [LieAlgebra.Abelianization.lift_mk, lift_of_apply]

@[simp] theorem abelianizationEquiv_symm_mk_of (x : X) :
    (abelianizationEquiv R X).symm
        (LieAlgebra.Abelianization.mk R (FreeLieAlgebra R X) (FreeLieAlgebra.of R x)) =
      LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R x) :=
  (abelianizationEquiv R X).symm_apply_eq.2 (abelianizationEquiv_mk_of R X x).symm

/-- Linear identification `Abelianization R (FreeMetabelianLie R X) ≃ₗ[R] (X →₀ R)`. -/
def abelianizationLinearEquiv :
    LieAlgebra.Abelianization R (FreeMetabelianLie R X) ≃ₗ[R] (X →₀ R) :=
  (abelianizationEquiv R X).toLinearEquiv.trans (FreeLieAlgebra.abelianizationLinearEquiv R X)

@[simp] theorem abelianizationLinearEquiv_mk_of (x : X) :
    abelianizationLinearEquiv R X
        (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R x)) = Finsupp.single x 1 := by
  simp [abelianizationLinearEquiv]

@[simp] theorem abelianizationLinearEquiv_symm_single (x : X) (r : R) :
    (abelianizationLinearEquiv R X).symm (Finsupp.single x r) =
      r • LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R x) := by
  rw [abelianizationLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    FreeLieAlgebra.abelianizationLinearEquiv_symm_single, map_smul]
  change r • (abelianizationEquiv R X).symm _ = _
  rw [abelianizationEquiv_symm_mk_of]

/-- Canonical linear embedding `(X →₀ R) →ₗ[R] MvPolynomial X R`. -/
def finsuppToMvPolynomial : (X →₀ R) →ₗ[R] MvPolynomial X R :=
  Finsupp.lsum R fun x ↦ LinearMap.toSpanSingleton R (MvPolynomial X R) (MvPolynomial.X x)

@[simp] theorem finsuppToMvPolynomial_single (x : X) (r : R) :
    finsuppToMvPolynomial R X (Finsupp.single x r) = r • MvPolynomial.X x := by
  simp [finsuppToMvPolynomial]

variable {R X}

/-- The `R`-algebra endomorphism of `MvPolynomial X R` induced by a Lie endomorphism of
`FreeMetabelianLie R X`. -/
def mvPolyEnd (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    MvPolynomial X R →ₐ[R] MvPolynomial X R :=
  MvPolynomial.aeval fun x ↦ finsuppToMvPolynomial R X (abelianizationLinearEquiv R X
    (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (φ (of R x))))

@[simp] theorem mvPolyEnd_X (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) (x : X) :
    mvPolyEnd φ (MvPolynomial.X x) = finsuppToMvPolynomial R X (abelianizationLinearEquiv R X
      (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (φ (of R x)))) :=
  MvPolynomial.aeval_X _ x

@[simp] theorem mvPolyEnd_id :
    mvPolyEnd (LieHom.id : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) =
      AlgHom.id R (MvPolynomial X R) := by
  ext x; simp [mvPolyEnd]

private theorem mvPolyEnd_apply_finsupp (φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X)
    (v : X →₀ R) :
    mvPolyEnd φ (finsuppToMvPolynomial R X v) = finsuppToMvPolynomial R X (abelianizationLinearEquiv
      R X (φ.abelianizationMap ((abelianizationLinearEquiv R X).symm v))) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single x r => simp [map_smul, LieHom.abelianizationMap_mk]

theorem mvPolyEnd_comp (ψ φ : FreeMetabelianLie R X →ₗ⁅R⁆ FreeMetabelianLie R X) :
    mvPolyEnd (ψ.comp φ) = (mvPolyEnd ψ).comp (mvPolyEnd φ) := by
  ext x
  simp only [AlgHom.coe_comp, Function.comp_apply, mvPolyEnd_X, LieHom.comp_apply]
  rw [mvPolyEnd_apply_finsupp, LinearEquiv.symm_apply_apply, LieHom.abelianizationMap_mk]

/-- The `R`-algebra automorphism of `MvPolynomial X R` induced by a Lie automorphism of
`FreeMetabelianLie R X`. -/
def mvPolyEquiv :
    (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) →*
      (MvPolynomial X R ≃ₐ[R] MvPolynomial X R) where
  toFun φ :=
    { toFun := mvPolyEnd φ.toLieHom
      invFun := mvPolyEnd φ.symm.toLieHom
      map_mul' := map_mul (mvPolyEnd φ.toLieHom)
      map_add' := map_add (mvPolyEnd φ.toLieHom)
      map_smul' := map_smul (mvPolyEnd φ.toLieHom)
      left_inv := fun p ↦ by
        change ((mvPolyEnd φ.symm.toLieHom).comp (mvPolyEnd φ.toLieHom)) p = p
        have hcomp : φ.symm.toLieHom.comp φ.toLieHom = LieHom.id := LieHom.ext fun y ↦ φ.left_inv y
        rw [← mvPolyEnd_comp, hcomp, mvPolyEnd_id]; rfl
      right_inv := fun p ↦ by
        change ((mvPolyEnd φ.toLieHom).comp (mvPolyEnd φ.symm.toLieHom)) p = p
        have hcomp : φ.toLieHom.comp φ.symm.toLieHom = LieHom.id :=
          LieHom.ext fun y ↦ φ.right_inv y
        rw [← mvPolyEnd_comp, hcomp, mvPolyEnd_id]; rfl }
  map_one' := AlgEquiv.ext fun x ↦ by
    change mvPolyEnd (LieHom.id : FreeMetabelianLie R X →ₗ⁅R⁆ _) x = x
    rw [mvPolyEnd_id]; rfl
  map_mul' φ ψ := AlgEquiv.ext fun x ↦ by
    change mvPolyEnd (φ * ψ).toLieHom x = mvPolyEnd φ.toLieHom (mvPolyEnd ψ.toLieHom x)
    have hcomp : (φ * ψ).toLieHom = φ.toLieHom.comp ψ.toLieHom := LieHom.ext fun _ ↦ rfl
    rw [hcomp, mvPolyEnd_comp]; rfl

@[simp] theorem mvPolyEquiv_apply (φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X)
    (p : MvPolynomial X R) : mvPolyEquiv φ p = mvPolyEnd φ.toLieHom p := rfl

section MatrixAbelianization

variable (R X) [Fintype X] [DecidableEq X]

/-- Group homomorphism from `FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X` to `GL X R`. -/
def abelianizationGLHom : (FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X) →* GL X R :=
  let e := (abelianizationLinearEquiv R X).trans (Finsupp.linearEquivFunOnFinite R R X)
  let autCongr : (LieAlgebra.Abelianization R (FreeMetabelianLie R X) ≃ₗ⁅R⁆
      LieAlgebra.Abelianization R (FreeMetabelianLie R X)) →* ((X → R) ≃ₗ[R] (X → R)) :=
    { toFun := fun α ↦ e.symm.trans (α.toLinearEquiv.trans e)
      map_one' := by ext v i; simp [e]
      map_mul' := fun α β ↦ by ext v i; simp [e] }
  let toGL : ((X → R) ≃ₗ[R] (X → R)) →* GL X R :=
    Matrix.GeneralLinearGroup.toLin.symm.toMonoidHom.comp
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R (X → R)).symm.toMonoidHom
  toGL.comp (autCongr.comp (LieEquiv.abelianizationHom R (FreeMetabelianLie R X)))

theorem abelianizationGLHom_apply_col (φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X)
    (i j : X) :
    (abelianizationGLHom R X φ : Matrix X X R) i j =
      abelianizationLinearEquiv R X
        (LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (φ (of R j))) i := by
  let e := (abelianizationLinearEquiv R X).trans (Finsupp.linearEquivFunOnFinite R R X)
  have hlin : Matrix.mulVec (abelianizationGLHom R X φ : Matrix X X R) (Pi.single j 1) =
      e ((LieEquiv.abelianizationHom R (FreeMetabelianLie R X) φ).toLinearEquiv
        (e.symm (Pi.single j 1))) := by
    change (Matrix.GeneralLinearGroup.toLin (abelianizationGLHom R X φ) :
      (X → R) →ₗ[R] (X → R)) (Pi.single j 1) = _
    rw [← LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap]
    dsimp only [abelianizationGLHom, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom,
      Function.comp_apply]
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    rfl
  have hcol : (Matrix.mulVec (abelianizationGLHom R X φ : Matrix X X R) (Pi.single j 1)) i =
      (abelianizationGLHom R X φ : Matrix X X R) i j := by
    simp [Matrix.mulVec_single]
  rw [← hcol, congrFun hlin i]
  have he : e.symm (Pi.single j 1) =
      LieAlgebra.Abelianization.mk R (FreeMetabelianLie R X) (of R j) := by
    apply (abelianizationLinearEquiv R X).injective; ext k
    simp [e, Finsupp.single_apply]
  simp only [he, LieEquiv.abelianizationHom_apply, LieEquiv.coe_toLinearEquiv,
    LieEquiv.abelianizationCongr_mk]
  rfl

theorem ker_abelianizationGLHom :
    (abelianizationGLHom R X).ker = LieEquiv.IAut R (FreeMetabelianLie R X) 1 := by
  rw [← LieEquiv.ker_abelianizationHom]; ext φ
  simp only [MonoidHom.mem_ker, abelianizationGLHom, MonoidHom.coe_comp,
    MulEquiv.coe_toMonoidHom, Function.comp_apply, MulEquiv.symm_apply_eq, map_one]
  constructor
  · intro h; ext q
    let e := (abelianizationLinearEquiv R X).trans (Finsupp.linearEquivFunOnFinite R R X)
    have h1 : (e.symm.trans ((LieEquiv.abelianizationHom R (FreeMetabelianLie R X)
        φ).toLinearEquiv.trans e)) (e q) = e q := LinearEquiv.congr_fun h (e q)
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h1
    exact e.injective h1
  · intro h; rw [h]; ext v i; simp

end MatrixAbelianization

end Abelianization

end FreeMetabelianLie

end

end LieAlgebra

/-! ### 3. Word-length grading and tail ideals -/

noncomputable section

section GradedTail

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (ℒ : ℕ → Submodule R L) [GradedLieAlgebra ℒ]

theorem LieIdeal.isHomogeneous_bracket (I J : LieIdeal R L)
    (hI : DirectSum.SetLike.IsHomogeneous ℒ I.toSubmodule)
    (hJ : DirectSum.SetLike.IsHomogeneous ℒ J.toSubmodule) :
    DirectSum.SetLike.IsHomogeneous ℒ (⁅I, J⁆ : LieIdeal R L).toSubmodule := by
  classical
  have hspan : (⁅I, J⁆ : LieIdeal R L).toSubmodule =
      Submodule.span R {z : L | ∃ p q : ℕ, ∃ x ∈ I, ∃ y ∈ J,
        x ∈ ℒ p ∧ y ∈ ℒ q ∧ ⁅x, y⁆ = z} := by
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [← DirectSum.sum_support_decompose ℒ a, ← DirectSum.sum_support_decompose ℒ b]
      have had : ∀ (s : Finset ℕ) (f : ℕ → L) (y : L),
          ⁅∑ p ∈ s, f p, y⁆ = ∑ p ∈ s, ⁅f p, y⁆ := fun s f y ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons p s hp ih => rw [Finset.sum_cons, add_lie, ih, Finset.sum_cons]
      have hbd : ∀ (x : L) (s : Finset ℕ) (f : ℕ → L),
          ⁅x, ∑ q ∈ s, f q⁆ = ∑ q ∈ s, ⁅x, f q⁆ := fun x s f ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons q s hq ih => rw [Finset.sum_cons, lie_add, ih, Finset.sum_cons]
      rw [had]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [hbd]
      exact Submodule.sum_mem _ fun q _ ↦ Submodule.subset_span
        ⟨p, q, _, hI p ha, _, hJ q hb,
          (DirectSum.decompose ℒ a p).property, (DirectSum.decompose ℒ b q).property, rfl⟩
    · rintro _ ⟨p, q, x, hx, y, hy, _, _, rfl⟩; exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
  rw [hspan]
  intro d x hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p, q, a, _, b, _, ha, hb, rfl⟩ := h
    have hmem : ⁅a, b⁆ ∈ ℒ (p + q) := by
      simpa [vadd_eq_add] using SetLike.GradedBracket.bracket_mem ha hb
    by_cases hpq : p + q = d
    · rw [← hpq, DirectSum.decompose_of_mem_same _ hmem]
      exact Submodule.subset_span ⟨p, q, a, ‹_›, b, ‹_›, ha, hb, rfl⟩
    · rw [DirectSum.decompose_of_mem_ne _ hmem hpq]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy =>
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
    exact Submodule.smul_mem _ r hx

/-- The `k`-th tail ideal of a `ℕ`-graded Lie algebra, spanned by pieces of degree `> k`. -/
def LieIdeal.gradedTail (k : ℕ) : LieIdeal R L where
  carrier := (⨆ (d : ℕ) (_ : k < d), ℒ d : Submodule R L)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  smul_mem' r _ := Submodule.smul_mem _ r
  lie_mem := by
    classical
    intro x y hy
    change y ∈ ⨆ (d : ℕ) (_ : k < d), ℒ d at hy
    change ⁅x, y⁆ ∈ ⨆ (d : ℕ) (_ : k < d), ℒ d
    rw [← DirectSum.sum_support_decompose ℒ x]
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → L), ⁅∑ c ∈ s, f c, y⁆ = ∑ c ∈ s, ⁅f c, y⁆ :=
      fun s f ↦ by induction s using Finset.cons_induction with
        | empty => simp | cons _ _ _ ih => rw [Finset.sum_cons, add_lie, ih, Finset.sum_cons]
    rw [hsum]
    refine Submodule.sum_mem _ fun c _ ↦ ?_
    have hle : (⨆ (d : ℕ) (_ : k < d), ℒ d).map
        (LieAlgebra.ad R L (DirectSum.decompose ℒ x c : L)) ≤
        ⨆ (d : ℕ) (_ : k < d), ℒ d := by
      rw [Submodule.map_le_iff_le_comap]
      exact iSup_le fun d ↦ iSup_le fun hd u hu ↦
        Submodule.mem_iSup_of_mem (c + d) (Submodule.mem_iSup_of_mem (by omega)
          (SetLike.GradedBracket.bracket_mem (DirectSum.decompose ℒ x c).property hu))
    exact hle (Submodule.mem_map_of_mem hy)

@[simp] theorem LieIdeal.gradedTail_toSubmodule (k : ℕ) :
    (LieIdeal.gradedTail ℒ k).toSubmodule = ⨆ (d : ℕ) (_ : k < d), ℒ d := rfl

theorem LieIdeal.mem_gradedTail_iff {k : ℕ} {x : L} :
    x ∈ LieIdeal.gradedTail ℒ k ↔ ∀ d ≤ k, (DirectSum.decompose ℒ x d : L) = 0 := by
  classical
  constructor
  · intro hx d hdk
    let S : Submodule R L :=
      { carrier := {y | ∀ d ≤ k, (DirectSum.decompose ℒ y d : L) = 0}
        add_mem' := fun {a b} ha hb d hd ↦ by
          change (DirectSum.decompose ℒ (a + b) d : L) = 0
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, ha d hd, hb d hd,
            add_zero]
        zero_mem' := fun _ _ ↦ by simp
        smul_mem' := fun r {a} ha d hd ↦ by
          change (DirectSum.decompose ℒ (r • a) d : L) = 0
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul, ha d hd,
            smul_zero] }
    have hle : (LieIdeal.gradedTail ℒ k).toSubmodule ≤ S :=
      iSup_le fun n ↦ iSup_le fun hn y hy d hd ↦
        DirectSum.decompose_of_mem_ne ℒ hy (by omega)
    exact hle hx d hdk
  · intro h
    rw [← DirectSum.sum_support_decompose ℒ x]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    by_cases hd : k < d
    · exact Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd
        (DirectSum.decompose ℒ x d).property)
    · rw [h d (by omega)]; exact (LieIdeal.gradedTail ℒ k).zero_mem

end GradedTail

namespace FreeLieAlgebra

variable (R : Type*) (X : Type*) [CommRing R]

theorem isHomogeneous_derivedSeries (k : ℕ) :
    DirectSum.SetLike.IsHomogeneous (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X)
      (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) k).toSubmodule := by
  induction k with
  | zero => intro d x _; simp [Submodule.mem_top]
  | succ k ih =>
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    exact LieIdeal.isHomogeneous_bracket _ _ _ ih ih

/-- The `k`-th word-length tail ideal of `FreeLieAlgebra R X`. -/
def tailSubmodule (k : ℕ) : LieIdeal R (FreeLieAlgebra R X) :=
  LieIdeal.gradedTail (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) k

@[simp] theorem tailSubmodule_toSubmodule (k : ℕ) :
    (tailSubmodule R X k).toSubmodule =
      ⨆ (d : ℕ) (_ : k < d), TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d := rfl

theorem tailSubmodule_eq_lowerCentralSeries (k : ℕ) :
    tailSubmodule R X k =
      LieModule.lowerCentralSeries R (FreeLieAlgebra R X) (FreeLieAlgebra R X) k := by
  rw [← LieSubmodule.toSubmodule_inj, tailSubmodule_toSubmodule,
    TauCeti.FreeLieAlgebra.lowerCentralSeries_toSubmodule_eq_iSup]

@[simp] theorem tailSubmodule_zero : tailSubmodule R X 0 = ⊤ := by
  rw [tailSubmodule_eq_lowerCentralSeries, LieModule.lowerCentralSeries_zero]

@[simp] theorem tailSubmodule_one :
    tailSubmodule R X 1 = LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 1 := by
  rw [tailSubmodule_eq_lowerCentralSeries]; rfl

theorem tailSubmodule_antitone : Antitone (tailSubmodule R X) := fun _ _ h ↦ by
  simp only [tailSubmodule_eq_lowerCentralSeries]
  exact LieModule.antitone_lowerCentralSeries R _ _ h

theorem lie_tailSubmodule_le (k l : ℕ) :
    ⁅tailSubmodule R X k, tailSubmodule R X l⁆ ≤ tailSubmodule R X (k + l + 1) := by
  simp only [tailSubmodule_eq_lowerCentralSeries]
  exact TauCeti.lie_lowerCentralSeries_le (FreeLieAlgebra R X) k l

theorem derivedSeries_two_le_tailSubmodule_three :
    LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 ≤ tailSubmodule R X 3 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, ← tailSubmodule_one]
  simpa using lie_tailSubmodule_le R X 1 1

theorem mem_tailSubmodule_iff {k : ℕ} {x : FreeLieAlgebra R X} :
    x ∈ tailSubmodule R X k ↔
      ∀ d ≤ k, (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) x d :
        FreeLieAlgebra R X) = 0 :=
  LieIdeal.mem_gradedTail_iff _

variable {R X}

theorem mem_IAut_iff_of {k : ℕ} {φ : FreeLieAlgebra R X ≃ₗ⁅R⁆ FreeLieAlgebra R X} :
    φ ∈ LieEquiv.IAut R (FreeLieAlgebra R X) k ↔
      ∀ x : X, φ (of R x) - of R x ∈ tailSubmodule R X k := by
  rw [LieEquiv.IAut_def, ← tailSubmodule_eq_lowerCentralSeries]
  exact (LieEquiv.mem_congruenceSubgroup_of_lieSpan_eq_top
    (TauCeti.FreeLieAlgebra.lieSpan_range_of_eq_top R X)).trans
    ⟨fun h x ↦ h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩

end FreeLieAlgebra

namespace LieAlgebra.FreeMetabelianLie

variable (R : Type*) (X : Type*) [CommRing R]

/-- The degree-`d` homogeneous piece of `FreeMetabelianLie R X`. -/
def homogeneousSubmodule (d : ℕ) : Submodule R (FreeMetabelianLie R X) :=
  (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d).map (mk R X).toLinearMap

theorem homogeneousSubmodule_def (d : ℕ) :
    homogeneousSubmodule R X d =
      (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d).map (mk R X).toLinearMap := rfl

@[simp] theorem homogeneousSubmodule_zero : homogeneousSubmodule R X 0 = ⊥ := by
  rw [homogeneousSubmodule_def, TauCeti.FreeLieAlgebra.homogeneousSubmodule_zero, Submodule.map_bot]

@[simp] theorem homogeneousSubmodule_one :
    homogeneousSubmodule R X 1 = Submodule.span R (Set.range (of R)) := by
  rw [homogeneousSubmodule_def, TauCeti.FreeLieAlgebra.homogeneousSubmodule_one, Submodule.map_span]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; rfl

theorem iSup_homogeneousSubmodule_eq_top : ⨆ d : ℕ, homogeneousSubmodule R X d = ⊤ := by
  simp only [homogeneousSubmodule_def]
  rw [← Submodule.map_iSup, TauCeti.FreeLieAlgebra.iSup_homogeneousSubmodule_eq_top,
    Submodule.map_top, LinearMap.range_eq_top]
  exact mk_surjective R X

theorem homogeneousSubmodule_iSupIndep : iSupIndep (homogeneousSubmodule R X) := by
  classical
  refine iSupIndep.map_of_ker_inf_iSup_le
    (TauCeti.FreeLieAlgebra.homogeneousSubmodule_iSupIndep R X) (mk R X).toLinearMap ?_
  rw [TauCeti.FreeLieAlgebra.iSup_homogeneousSubmodule_eq_top, inf_top_eq]
  intro x hx
  have hker : LinearMap.ker (mk R X).toLinearMap =
      (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2).toSubmodule := by
    ext z; exact mk_eq_zero_iff
  rw [hker] at hx ⊢
  rw [← DirectSum.sum_support_decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) x]
  refine Submodule.sum_mem _ fun d _ ↦ Submodule.mem_iSup_of_mem d ?_
  exact ⟨FreeLieAlgebra.isHomogeneous_derivedSeries R X 2 d hx,
    (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) x d).property⟩

theorem isInternal_homogeneousSubmodule : DirectSum.IsInternal (homogeneousSubmodule R X) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (homogeneousSubmodule_iSupIndep R X) (iSup_homogeneousSubmodule_eq_top R X)

instance instGradedBracketHomogeneousSubmodule :
    SetLike.GradedBracket (homogeneousSubmodule R X) (homogeneousSubmodule R X) :=
  LieHom.gradedBracket_map (mk R X) (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X)

instance gradedLieAlgebra : GradedLieAlgebra (homogeneousSubmodule R X) where
  toGradedBracket := inferInstance
  toDecomposition := (isInternal_homogeneousSubmodule R X).chooseDecomposition

@[simp] theorem mk_decompose (x : FreeLieAlgebra R X) (d : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R X) (mk R X x) d : FreeMetabelianLie R X) =
      mk R X (DirectSum.decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) x d :
        FreeLieAlgebra R X) :=
  (DirectSum.map_decompose_shift (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X)
    (homogeneousSubmodule R X) (mk R X).toAddMonoidHom id Function.injective_id
    (fun _ _ hx ↦ Submodule.mem_map_of_mem hx) d x).symm

theorem eq_zero_of_mk_eq_zero_of_mem_le_three {x : FreeLieAlgebra R X}
    (hx : x ∈ ⨆ (d : ℕ) (_ : d ≤ 3), TauCeti.FreeLieAlgebra.homogeneousSubmodule R X d)
    (hmk : mk R X x = 0) : x = 0 := by
  classical
  rw [mk_eq_zero_iff] at hmk
  have htail := FreeLieAlgebra.derivedSeries_two_le_tailSubmodule_three R X hmk
  rw [FreeLieAlgebra.mem_tailSubmodule_iff] at htail
  rw [← DirectSum.sum_support_decompose (TauCeti.FreeLieAlgebra.homogeneousSubmodule R X) x]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hd : d ≤ 3
  · exact htail d hd
  · let ℋ := TauCeti.FreeLieAlgebra.homogeneousSubmodule R X
    let S : Submodule R (FreeLieAlgebra R X) :=
      { carrier := {y | (DirectSum.decompose ℋ y d : FreeLieAlgebra R X) = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change (DirectSum.decompose ℋ (a + b) d : FreeLieAlgebra R X) = 0
          rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
            show (DirectSum.decompose ℋ a d : FreeLieAlgebra R X) = 0 from ha,
            show (DirectSum.decompose ℋ b d : FreeLieAlgebra R X) = 0 from hb, add_zero]
        zero_mem' := by simp
        smul_mem' := fun r {a} ha ↦ by
          change (DirectSum.decompose ℋ (r • a) d : FreeLieAlgebra R X) = 0
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
            show (DirectSum.decompose ℋ a d : FreeLieAlgebra R X) = 0 from ha, smul_zero] }
    have hle : (⨆ (n : ℕ) (_ : n ≤ 3), ℋ n) ≤ S :=
      iSup_le fun n ↦ iSup_le fun hn y hy ↦
        DirectSum.decompose_of_mem_ne ℋ hy (by omega)
    exact hle hx

theorem eq_zero_of_mk_eq_zero_of_mem_one {x : FreeLieAlgebra R X}
    (hx : x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X 1) (hmk : mk R X x = 0) : x = 0 :=
  eq_zero_of_mk_eq_zero_of_mem_le_three R X
    (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide : 1 ≤ 3) hx)) hmk

/-- The `k`-th word-length tail ideal of `FreeMetabelianLie R X`. -/
def tailSubmodule (k : ℕ) : LieIdeal R (FreeMetabelianLie R X) :=
  LieIdeal.gradedTail (homogeneousSubmodule R X) k

@[simp] theorem tailSubmodule_toSubmodule (k : ℕ) :
    (tailSubmodule R X k).toSubmodule = ⨆ (d : ℕ) (_ : k < d), homogeneousSubmodule R X d := rfl

theorem map_tailSubmodule (k : ℕ) :
    (FreeLieAlgebra.tailSubmodule R X k).map (mk R X) = tailSubmodule R X k := by
  rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_map_of_surjective (mk_surjective R X),
    FreeLieAlgebra.tailSubmodule_toSubmodule, tailSubmodule_toSubmodule]
  simp only [Submodule.map_iSup]; rfl

theorem tailSubmodule_eq_lowerCentralSeries (k : ℕ) :
    tailSubmodule R X k =
      LieModule.lowerCentralSeries R (FreeMetabelianLie R X) (FreeMetabelianLie R X) k := by
  rw [← map_tailSubmodule R X k, FreeLieAlgebra.tailSubmodule_eq_lowerCentralSeries]
  exact LieIdeal.lowerCentralSeries_map_eq k (mk_surjective R X)

@[simp] theorem tailSubmodule_zero : tailSubmodule R X 0 = ⊤ := by
  rw [tailSubmodule_eq_lowerCentralSeries, LieModule.lowerCentralSeries_zero]

@[simp] theorem tailSubmodule_one :
    tailSubmodule R X 1 = LieAlgebra.derivedSeries R (FreeMetabelianLie R X) 1 := by
  rw [tailSubmodule_eq_lowerCentralSeries]; rfl

theorem tailSubmodule_antitone : Antitone (tailSubmodule R X) := fun _ _ h ↦ by
  simp only [tailSubmodule_eq_lowerCentralSeries]
  exact LieModule.antitone_lowerCentralSeries R _ _ h

theorem mem_tailSubmodule_iff {k : ℕ} {x : FreeMetabelianLie R X} :
    x ∈ tailSubmodule R X k ↔
      ∀ d ≤ k, (DirectSum.decompose (homogeneousSubmodule R X) x d :
        FreeMetabelianLie R X) = 0 :=
  LieIdeal.mem_gradedTail_iff _

variable {R X}

theorem mem_IAut_iff_of {k : ℕ} {φ : FreeMetabelianLie R X ≃ₗ⁅R⁆ FreeMetabelianLie R X} :
    φ ∈ LieEquiv.IAut R (FreeMetabelianLie R X) k ↔
      ∀ x : X, φ (of R x) - of R x ∈ tailSubmodule R X k := by
  rw [LieEquiv.IAut_def, ← tailSubmodule_eq_lowerCentralSeries]
  exact (LieEquiv.mem_congruenceSubgroup_of_lieSpan_eq_top
    (lieSpan_range_of_eq_top (R := R) (X := X))).trans
    ⟨fun h x ↦ h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩

end LieAlgebra.FreeMetabelianLie

end
