module

public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import PaperLib.RingTheory.OreLocalization.NormalElement
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic

import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Singular Submodules, Nonsingular Modules, and Johnson's Nonsingularity Theorem

This module develops singular submodules and nonsingular modules and rings over semirings and rings
built directly on `Ideal.torsionOf`, `TauCeti.IsEssential`, and `TauCeti.IsInjectiveEnvelope`,
two-sidedness of the left singular ideal, closure under submodules, products, direct sums,
essential monomorphisms, and injective envelopes, and Johnson's nonsingularity theorem for
semiprime rings satisfying the ascending chain condition on annihilator ideals.

## Main declarations

- `Module.singularSubmodule`, `Module.IsNonsingular`, `Ring.IsLeftNonsingular`,
  `Ring.IsRightNonsingular`, `Module.instIsTwoSidedSingularSubmoduleSelf`: singular submodules and
  nonsingular modules/rings, two-sidedness of the left singular ideal $Z({}_R R)$, closure under
  submodules, `LinearEquiv`, products `∀ i, P i`, direct sums `Π₀ i, P i`, `MulOpposite`, essential
  monomorphisms (`TauCeti.IsEssential.isNonsingular_iff_of_injective`), and injective envelopes
  (`TauCeti.IsInjectiveEnvelope.isNonsingular_iff`,
  `Module.isNonsingular_iff_exists_isInjectiveEnvelope`).
- `IsSemiprimeRing.isLeftNonsingular_of_hasLeftAnnihilatorACC`,
  `IsSemiprimeRing.isRightNonsingular_of_hasRightAnnihilatorACC`,
  `Ring.isLeftNonsingular_of_isDomain`, `Ring.isRightNonsingular_of_isDomain`,
  `Module.isNonsingular_int_rat`, `Ring.not_isLeftNonsingular_zmod_four`,
  `Ring.not_isRightNonsingular_zmod_four`: Johnson's nonsingularity theorem, domain
  specializations, and `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

section SingularSubmodulesSemiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- Preimage of `Ideal.torsionOf` under right multiplication by $a \in R$. -/
theorem Ideal.comap_mulRight_torsionOf (a : R) (m : M) :
    Submodule.comap (LinearMap.mulRight R a) (Ideal.torsionOf R M m) =
      Ideal.torsionOf R M (a • m) := by
  ext r
  simp [mul_smul]

variable (R M) in
/-- The **singular submodule**
$Z({}_R M) = \{m \in M \mid \ell_R(m)\text{ is essential in }{}_R R\}$ of a left $R$-module $M$,
defined via `Ideal.torsionOf` and `TauCeti.IsEssential`. -/
def Module.singularSubmodule : Submodule R M where
  carrier := {m : M | TauCeti.IsEssential (Ideal.torsionOf R M m)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, Ideal.torsionOf_zero]
    exact TauCeti.isEssential_top
  add_mem' {x y} hx hy := (hx.inf hy).mono fun r hr ↦ by
    rcases Submodule.mem_inf.mp hr with ⟨hrx, hry⟩
    rw [Ideal.mem_torsionOf_iff] at hrx hry ⊢
    rw [smul_add, hrx, hry, add_zero]
  smul_mem' a {m} hm := by
    rw [Set.mem_ofPred_eq, ← Ideal.comap_mulRight_torsionOf]
    exact hm.comap (LinearMap.mulRight R a)

variable (R M) in
/-- Underlying carrier characterization of `Module.singularSubmodule`. -/
theorem Module.singularSubmodule_def :
    (Module.singularSubmodule R M : Set M) =
      {m : M | TauCeti.IsEssential (Ideal.torsionOf R M m)} :=
  rfl

/-- Membership characterization of `Module.singularSubmodule`. -/
@[simp, grind =]
lemma Module.mem_singularSubmodule_iff {m : M} :
    m ∈ Module.singularSubmodule R M ↔ TauCeti.IsEssential (Ideal.torsionOf R M m) :=
  Iff.rfl

variable (R M) in
/-- A left $R$-module $M$ is **nonsingular** (`Module.IsNonsingular`) if $Z({}_R M) = \bot$. -/
def Module.IsNonsingular : Prop :=
  Module.singularSubmodule R M = ⊥

variable (R M) in
/-- Definitional unfolding of `Module.IsNonsingular`. -/
lemma Module.isNonsingular_def :
    Module.IsNonsingular R M = (Module.singularSubmodule R M = ⊥) :=
  rfl

variable (R M) in
/-- Characterization of `Module.IsNonsingular` via vanishing of `Module.singularSubmodule`. -/
@[simp, grind =]
lemma Module.isNonsingular_iff :
    Module.IsNonsingular R M ↔ Module.singularSubmodule R M = ⊥ :=
  Iff.rfl

/-- Elementwise characterization of `Module.IsNonsingular`: every element of $M$ whose left
annihilator is essential in ${}_R R$ is zero. -/
theorem Module.isNonsingular_iff_forall_ne_zero :
    Module.IsNonsingular R M ↔ ∀ m : M, TauCeti.IsEssential (Ideal.torsionOf R M m) → m = 0 :=
  Submodule.eq_bot_iff (Module.singularSubmodule R M)

variable (R) in
/-- A semiring $R$ is **left nonsingular** if ${}_R R$ is nonsingular. -/
def Ring.IsLeftNonsingular : Prop :=
  Module.IsNonsingular R R

variable (R) in
/-- Definitional unfolding of `Ring.IsLeftNonsingular`. -/
lemma Ring.isLeftNonsingular_def :
    Ring.IsLeftNonsingular R = Module.IsNonsingular R R :=
  rfl

variable (R) in
/-- Characterization of `Ring.IsLeftNonsingular`. -/
@[simp, grind =]
lemma Ring.isLeftNonsingular_iff :
    Ring.IsLeftNonsingular R ↔ Module.IsNonsingular R R :=
  Iff.rfl

variable (R) in
/-- A semiring $R$ is **right nonsingular** if $R_R$ (viewed as a left $R^{\mathrm{op}}$-module) is
nonsingular. -/
def Ring.IsRightNonsingular : Prop :=
  Module.IsNonsingular Rᵐᵒᵖ R

variable (R) in
/-- Definitional unfolding of `Ring.IsRightNonsingular`. -/
lemma Ring.isRightNonsingular_def :
    Ring.IsRightNonsingular R = Module.IsNonsingular Rᵐᵒᵖ R :=
  rfl

variable (R) in
/-- Characterization of `Ring.IsRightNonsingular`. -/
@[simp, grind =]
lemma Ring.isRightNonsingular_iff :
    Ring.IsRightNonsingular R ↔ Module.IsNonsingular Rᵐᵒᵖ R :=
  Iff.rfl

/-- Every $R$-linear map $f : M \to_R N$ satisfies $f(Z({}_R M)) \le Z({}_R N)$. -/
theorem LinearMap.map_singularSubmodule_le (f : M →ₗ[R] N) :
    (Module.singularSubmodule R M).map f ≤ Module.singularSubmodule R N := by
  rintro _ ⟨m, hm, rfl⟩
  exact hm.mono fun r hr ↦ by
    rw [Ideal.mem_torsionOf_iff] at hr ⊢
    rw [← map_smul, hr, map_zero]

/-- An injective $R$-linear map $f : M \to_R N$ satisfies $f^{-1}(Z({}_R N)) = Z({}_R M)$. -/
theorem LinearMap.comap_singularSubmodule_of_injective {f : M →ₗ[R] N}
    (hf : Function.Injective f) :
    (Module.singularSubmodule R N).comap f = Module.singularSubmodule R M := by
  ext m
  have heq : Ideal.torsionOf R N (f m) = Ideal.torsionOf R M m := by
    ext r
    rw [Ideal.mem_torsionOf_iff, Ideal.mem_torsionOf_iff, ← map_smul, map_eq_zero_iff f hf]
  rw [Submodule.mem_comap, Module.mem_singularSubmodule_iff, Module.mem_singularSubmodule_iff, heq]

/-- Nonsingularity transfers backwards along injective $R$-linear maps. -/
theorem Module.IsNonsingular.of_injective {f : M →ₗ[R] N} (hf : Function.Injective f)
    (hN : Module.IsNonsingular R N) : Module.IsNonsingular R M := by
  rw [Module.isNonsingular_iff, ← LinearMap.comap_singularSubmodule_of_injective hf,
    hN, Submodule.comap_bot, eq_bot_iff]
  intro x hx
  exact (Submodule.mem_bot R).mpr (hf (by rw [(Submodule.mem_bot R).mp hx, map_zero]))

/-- Every submodule of a nonsingular module is nonsingular. -/
theorem Submodule.isNonsingular (hM : Module.IsNonsingular R M) (K : Submodule R M) :
    Module.IsNonsingular R K :=
  hM.of_injective K.injective_subtype

/-- $R$-linear equivalences preserve and reflect `Module.IsNonsingular`. -/
theorem LinearEquiv.isNonsingular_iff (e : M ≃ₗ[R] N) :
    Module.IsNonsingular R M ↔ Module.IsNonsingular R N :=
  ⟨fun h ↦ h.of_injective e.symm.injective, fun h ↦ h.of_injective e.injective⟩

/-- Arbitrary direct products $\prod_{i \in \iota} P_i$ of nonsingular modules are nonsingular. -/
theorem Module.isNonsingular_pi {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] (hP : ∀ i, Module.IsNonsingular R (P i)) :
    Module.IsNonsingular R (∀ i, P i) := by
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro f hf
  ext i
  exact (Module.isNonsingular_iff_forall_ne_zero.mp (hP i)) (f i)
    (hf.mono fun r hr ↦ by simpa [Ideal.mem_torsionOf_iff] using congr_fun hr i)

/-- Arbitrary direct sums $\bigoplus_{i \in \iota} P_i$ (`Π₀ i, P i`) of nonsingular modules are
nonsingular. -/
theorem Module.isNonsingular_dfinsupp {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] (hP : ∀ i, Module.IsNonsingular R (P i)) :
    Module.IsNonsingular R (Π₀ i, P i) :=
  (Module.isNonsingular_pi hP).of_injective (f := DFinsupp.coeFnLinearMap R)
    fun _ _ h ↦ DFinsupp.ext (congr_fun h)

/-- A semiring $R$ is right nonsingular if and only if $R^{\mathrm{op}}$ is left nonsingular. -/
theorem Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite :
    Ring.IsRightNonsingular R ↔ Ring.IsLeftNonsingular Rᵐᵒᵖ :=
  (MulOpposite.opLinearEquiv Rᵐᵒᵖ).isNonsingular_iff

/-- Along an essential $R$-linear monomorphism $f : M \to_R N$ (`Function.Injective f` and
`TauCeti.IsEssential (LinearMap.range f)`), $M$ is nonsingular if and only if $N$ is
nonsingular. -/
theorem TauCeti.IsEssential.isNonsingular_iff_of_injective {f : M →ₗ[R] N}
    (hf : Function.Injective f) (hrange : TauCeti.IsEssential (LinearMap.range f)) :
    Module.IsNonsingular R M ↔ Module.IsNonsingular R N := by
  refine ⟨fun hM ↦ Module.isNonsingular_iff_forall_ne_zero.mpr fun x hx ↦ ?_,
    fun hN ↦ hN.of_injective hf⟩
  by_contra hx0
  obtain ⟨r, ⟨m, hm⟩, hrx0⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hrange x hx0
  have hxN : x ∈ Module.singularSubmodule R N := Module.mem_singularSubmodule_iff.mpr hx
  have hm_sing : m ∈ Module.singularSubmodule R M := by
    rw [← LinearMap.comap_singularSubmodule_of_injective hf, Submodule.mem_comap, hm]
    exact (Module.singularSubmodule R N).smul_mem r hxN
  have hm0 : m = 0 := (Submodule.mem_bot R).mp ((Module.isNonsingular_iff R M).mp hM ▸ hm_sing)
  rw [hm0, map_zero] at hm
  exact hrx0 hm.symm

end SingularSubmodulesSemiring

section NonsingularRingSelf

variable {R : Type*} [Ring R]

/-- On a ring $R$, the set-wise left annihilator `Ring.leftAnnihilator` of a singleton $\{x\}$
coincides with `Ideal.torsionOf R R x`. -/
@[simp, grind =]
theorem Ring.leftAnnihilator_singleton (x : R) :
    Ring.leftAnnihilator ({x} : Set R) = Ideal.torsionOf R R x := by
  ext r
  simp

/-- Every element annihilator `Ideal.torsionOf R R x` on ${}_R R$ is a left annihilator ideal. -/
theorem Ring.isLeftAnnihilatorIdeal_torsionOf (x : R) :
    IsLeftAnnihilatorIdeal R (Ideal.torsionOf R R x) :=
  ⟨{x}, (Ring.leftAnnihilator_singleton x).symm⟩

/-- On $R_R$, `Ideal.torsionOf Rᵐᵒᵖ R x` is the image of the singleton right annihilator
`Ring.rightAnnihilator {x}` under `MulOpposite.opLinearEquiv Rᵐᵒᵖ`. -/
theorem Ideal.torsionOf_mulOpposite_self_eq_map_rightAnnihilator_singleton (x : R) :
    Ideal.torsionOf Rᵐᵒᵖ R x =
      (Ring.rightAnnihilator ({x} : Set R)).map (MulOpposite.opLinearEquiv Rᵐᵒᵖ).toLinearMap := by
  ext y
  rcases MulOpposite.op_surjective y with ⟨r, rfl⟩
  simp [MulOpposite.smul_eq_mul_unop]

/-- Membership of $x \in R$ in $Z({}_{R^{\mathrm{op}}} R)$ coincides with having an essential right
annihilator $\rho_R(\{x\})$ in $R_R$. -/
theorem Module.mem_singularSubmodule_mulOpposite_self_iff {x : R} :
    x ∈ Module.singularSubmodule Rᵐᵒᵖ R ↔
      TauCeti.IsEssential (Ring.rightAnnihilator ({x} : Set R)) := by
  rw [Module.mem_singularSubmodule_iff,
    Ideal.torsionOf_mulOpposite_self_eq_map_rightAnnihilator_singleton,
    TauCeti.isEssential_map_equiv_iff (MulOpposite.opLinearEquiv Rᵐᵒᵖ)]

/-- The left singular ideal $Z({}_R R)$ of any ring $R$ is closed under right multiplication. -/
theorem Ring.mul_mem_singularSubmodule_self {z : R}
    (hz : z ∈ Module.singularSubmodule R R) (c : R) :
    z * c ∈ Module.singularSubmodule R R :=
  (Module.mem_singularSubmodule_iff.mp hz).mono fun t ht ↦ by
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at ht ⊢
    rw [← mul_assoc, ht, zero_mul]

namespace Module

variable (R) in
/-- The left singular ideal $Z({}_R R)$ of any ring $R$ is a two-sided ideal
(`Ideal.IsTwoSided`). -/
instance instIsTwoSidedSingularSubmoduleSelf :
    Ideal.IsTwoSided (Module.singularSubmodule R R) where
  mul_mem_of_left c hz := Ring.mul_mem_singularSubmodule_self hz c

end Module

end NonsingularRingSelf

section NonsingularInjectiveEnvelope

universe u v w

variable {R : Type u} {M : Type v} {E : Type w}
  [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]

/-- For any injective envelope $f : M \to_R E$ (`TauCeti.IsInjectiveEnvelope f`), $M$ is
nonsingular if and only if $E$ is nonsingular. -/
theorem TauCeti.IsInjectiveEnvelope.isNonsingular_iff {f : M →ₗ[R] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.IsNonsingular R M ↔ Module.IsNonsingular R E :=
  hf.isEssential_range.isNonsingular_iff_of_injective hf.injective

/-- A left $R$-module $M$ (with `Small.{v} R`) is nonsingular if and only if it admits a
nonsingular injective envelope in its universe (`TauCeti.exists_isInjectiveEnvelope`). -/
theorem Module.isNonsingular_iff_exists_isInjectiveEnvelope [Small.{v} R] :
    Module.IsNonsingular R M ↔
      ∃ (Q : Type v) (_ : AddCommGroup Q) (_ : Module R Q) (i : M →ₗ[R] Q),
        TauCeti.IsInjectiveEnvelope i ∧ Module.IsNonsingular R Q := by
  constructor
  · intro hM
    obtain ⟨Q, hAdd, hMod, i, hi⟩ := TauCeti.exists_isInjectiveEnvelope R M
    exact ⟨Q, hAdd, hMod, i, hi, hi.isNonsingular_iff.mp hM⟩
  · rintro ⟨Q, _, _, i, hi, hQ⟩
    exact hi.isNonsingular_iff.mpr hQ

end NonsingularInjectiveEnvelope

section JohnsonsTheoremAndWitnesses

variable {R : Type*} [Ring R]

/-- **Johnson's Nonsingularity Theorem (left form)**: every semiprime ring satisfying the ascending
chain condition on left annihilator ideals is left nonsingular. -/
theorem IsSemiprimeRing.isLeftNonsingular_of_hasLeftAnnihilatorACC
    (hsp : IsSemiprimeRing R) (hacc : HasLeftAnnihilatorACC R) :
    Ring.IsLeftNonsingular R := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff]
  by_contra hne
  let S : Set {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
    {I | ∃ z ∈ Module.singularSubmodule R R, z ≠ 0 ∧ I.val = Ideal.torsionOf R R z}
  obtain ⟨z₀, hz₀_mem, hz₀_ne⟩ := (Submodule.ne_bot_iff _).mp hne
  have hwf : WellFoundedGT {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
    (hasLeftAnnihilatorACC_iff R).mp hacc
  obtain ⟨I₀, ⟨z, hzZ, hz0, hI₀⟩, hmax⟩ :=
    WellFounded.has_min hwf S ⟨⟨Ideal.torsionOf R R z₀,
      Ring.isLeftAnnihilatorIdeal_torsionOf z₀⟩, z₀, hz₀_mem, hz₀_ne, rfl⟩
  refine hz0 (hsp.eq_zero_of_forall_mul_self fun r ↦ ?_)
  by_cases hy0 : r * z = 0
  · rw [mul_assoc, hy0, mul_zero]
  · have hyZ : r * z ∈ Module.singularSubmodule R R :=
      (Module.singularSubmodule R R).smul_mem r hzZ
    obtain ⟨t, ht_ann, htz0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp
        (Module.mem_singularSubmodule_iff.mp hyZ) z hz0
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, smul_eq_mul] at ht_ann
    rw [smul_eq_mul] at htz0
    have hzyZ : z * (r * z) ∈ Module.singularSubmodule R R :=
      Ideal.mul_mem_right (r * z) (Module.singularSubmodule R R) hzZ
    by_contra hzrz0
    have hzy0 : z * (r * z) ≠ 0 := by rwa [← mul_assoc]
    let I₁ : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
      ⟨Ideal.torsionOf R R (z * (r * z)), Ring.isLeftAnnihilatorIdeal_torsionOf _⟩
    have hlt : I₀ < I₁ := Subtype.coe_lt_coe.mp <| by
      rw [hI₀]
      refine lt_of_le_not_ge (fun u hu ↦ ?_) fun hge ↦ htz0 ?_
      · rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hu ⊢
        rw [← mul_assoc, hu, zero_mul]
      · have ht_mem : t ∈ Ideal.torsionOf R R (z * (r * z)) := by
          rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc]
          exact ht_ann
        have htz_mem : t ∈ Ideal.torsionOf R R z := hge ht_mem
        rwa [Ideal.mem_torsionOf_iff, smul_eq_mul] at htz_mem
    exact hmax I₁ ⟨z * (r * z), hzyZ, hzy0, rfl⟩ hlt

/-- **Johnson's Nonsingularity Theorem (right form)**: every semiprime ring satisfying the
ascending chain condition on right annihilator ideals is right nonsingular. -/
theorem IsSemiprimeRing.isRightNonsingular_of_hasRightAnnihilatorACC
    (hsp : IsSemiprimeRing R) (hacc : HasRightAnnihilatorACC R) :
    Ring.IsRightNonsingular R := by
  rw [Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite]
  exact (isSemiprimeRing_mulOpposite_iff.mpr hsp).isLeftNonsingular_of_hasLeftAnnihilatorACC
    (hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite.mp hacc)

/-- Every domain is left nonsingular. -/
theorem Ring.isLeftNonsingular_of_isDomain [IsDomain R] : Ring.IsLeftNonsingular R :=
  isSemiprimeRing_of_isDomain.isLeftNonsingular_of_hasLeftAnnihilatorACC
    hasLeftAnnihilatorACC_of_isDomain

/-- Every domain is right nonsingular. -/
theorem Ring.isRightNonsingular_of_isDomain [IsDomain R] : Ring.IsRightNonsingular R :=
  Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite.mpr Ring.isLeftNonsingular_of_isDomain

/-- The ring of integers $\mathbb{Z}$ is left nonsingular. -/
theorem Ring.isLeftNonsingular_int : Ring.IsLeftNonsingular ℤ :=
  Ring.isLeftNonsingular_of_isDomain

/-- The ring of integers $\mathbb{Z}$ is right nonsingular. -/
theorem Ring.isRightNonsingular_int : Ring.IsRightNonsingular ℤ :=
  Ring.isRightNonsingular_of_isDomain

/-- The rational numbers $\mathbb{Q}$ form a nonsingular $\mathbb{Z}$-module. -/
theorem Module.isNonsingular_int_rat : Module.IsNonsingular ℤ ℚ := by
  rw [Module.isNonsingular_iff_forall_ne_zero]
  intro q hq
  by_contra hq0
  obtain ⟨r, hr_ann, hr1⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hq (1 : ℤ) one_ne_zero
  have hrq : (r : ℚ) * q = 0 := by
    simpa [Ideal.mem_torsionOf_iff, zsmul_eq_mul] using hr_ann
  exact hq0 ((mul_eq_zero.mp hrq).resolve_left (Int.cast_ne_zero.mpr (by simpa using hr1)))

/-- The nontrivial commutative ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is not left nonsingular. -/
theorem Ring.not_isLeftNonsingular_zmod_four : ¬ Ring.IsLeftNonsingular (ZMod 4) := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff_forall_ne_zero]
  intro h
  have hess : TauCeti.IsEssential (Ideal.torsionOf (ZMod 4) (ZMod 4) (2 : ZMod 4)) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    by_cases hx2 : x * (2 : ZMod 4) = 0
    · exact ⟨1, by simpa [Ideal.mem_torsionOf_iff, mul_comm] using hx2, by simpa using hx⟩
    · refine ⟨2, ?_, by rwa [smul_eq_mul, mul_comm]⟩
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul]
      revert x
      decide
  exact absurd (h 2 hess) (by decide)

/-- The nontrivial commutative ring $\mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) is not right nonsingular. -/
theorem Ring.not_isRightNonsingular_zmod_four : ¬ Ring.IsRightNonsingular (ZMod 4) := by
  rw [Ring.isRightNonsingular_iff, Module.isNonsingular_iff, Submodule.eq_bot_iff]
  intro h
  have hess : (2 : ZMod 4) ∈ Module.singularSubmodule (ZMod 4)ᵐᵒᵖ (ZMod 4) := by
    rw [Module.mem_singularSubmodule_mulOpposite_self_iff,
      TauCeti.isEssential_iff_forall_exists_smul]
    intro x hx
    by_cases hx2 : (2 : ZMod 4) * x = 0
    · exact ⟨MulOpposite.op 1, by simpa using hx2,
        by simpa [MulOpposite.smul_eq_mul_unop] using hx⟩
    · refine ⟨MulOpposite.op 2, ?_,
        by rwa [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_comm]⟩
      rw [Ring.mem_rightAnnihilator]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      revert x
      decide
  exact absurd (h 2 hess) (by decide)

/-- Positive non-vacuity witness for `Module.IsNonsingular` on a nontrivial module (`ℤ`, `ℚ`). -/
theorem Module.exists_isNonsingular :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
      Module.IsNonsingular R M :=
  ⟨ℤ, ℚ, inferInstance, inferInstance, inferInstance, inferInstance, Module.isNonsingular_int_rat⟩

/-- Negative non-tautology witness for `Module.IsNonsingular` on a nontrivial module
(`ZMod 4`). -/
theorem Module.exists_not_isNonsingular :
    ∃ (R M : Type) (_ : Ring R) (_ : AddCommGroup M) (_ : Module R M) (_ : Nontrivial M),
      ¬ Module.IsNonsingular R M :=
  ⟨ZMod 4, ZMod 4, inferInstance, inferInstance, inferInstance,
    ZMod.nontrivial_iff.mpr (by decide), Ring.not_isLeftNonsingular_zmod_four⟩

/-- Positive non-vacuity witness for `Ring.IsLeftNonsingular` on a nontrivial ring (`ℤ`). -/
theorem Ring.exists_isLeftNonsingular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), Ring.IsLeftNonsingular R :=
  ⟨ℤ, inferInstance, inferInstance, Ring.isLeftNonsingular_int⟩

/-- Negative non-tautology witness for `Ring.IsLeftNonsingular` on a nontrivial ring
(`ZMod 4`). -/
theorem Ring.exists_not_isLeftNonsingular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ Ring.IsLeftNonsingular R :=
  ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide),
    Ring.not_isLeftNonsingular_zmod_four⟩

/-- Positive non-vacuity witness for `Ring.IsRightNonsingular` on a nontrivial ring (`ℤ`). -/
theorem Ring.exists_isRightNonsingular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), Ring.IsRightNonsingular R :=
  ⟨ℤ, inferInstance, inferInstance, Ring.isRightNonsingular_int⟩

/-- Negative non-tautology witness for `Ring.IsRightNonsingular` on a nontrivial ring
(`ZMod 4`). -/
theorem Ring.exists_not_isRightNonsingular :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ Ring.IsRightNonsingular R :=
  ⟨ZMod 4, inferInstance, ZMod.nontrivial_iff.mpr (by decide),
    Ring.not_isRightNonsingular_zmod_four⟩

end JohnsonsTheoremAndWitnesses
