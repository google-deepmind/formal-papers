module

public import TauCeti.Algebra.Lie.AffineLine
public import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import TauCeti.LinearAlgebra.SymmetricAlgebra.Polarization
import TauCeti.RepresentationTheory.Lie.AdNilpotent
import TauCeti.RepresentationTheory.Lie.Ado.ArbitraryField
import TauCeti.RingTheory.Nilpotent.Log

/-!
# Harish-Chandra's Residual Finiteness Theorem and Infinite-Dimensional Obstruction
Harish-Chandra (1949) proved that finite-dimensional representations of a finite-dimensional Lie
algebra `L` over any field `K` separate *all* of `UniversalEnvelopingAlgebra K L`. We formalize:
1. Cofinite residual radical (`Algebra.cofiniteResidualIdeal`, `Algebra.IsResiduallyFiniteDim`,
   `LieModule.envelopingAnnihilator`), embedding permanence, and Artinian subspace separation.
2. Four-way separation equivalence (`UniversalEnvelopingAlgebra.notMem_cofiniteResidualIdeal_tfae`).
3. Characteristic-zero truncated polynomial jet separation
   (`UniversalEnvelopingAlgebra.isResiduallyFiniteDim_of_charZero`).
4. Harish-Chandra's theorem (`UniversalEnvelopingAlgebra.instIsResiduallyFiniteDim`,
   `exists_finiteDimensional_representation_ne_zero`,
   `exists_finiteDimensional_representation_injOn`).
5. Infinite-dimensional polynomial affine obstruction (`LieAlgebra.PolynomialAffine`).

## Main declarations
- `Algebra.cofiniteResidualIdeal`, `Algebra.IsResiduallyFiniteDim`,
  `Algebra.isResiduallyFiniteDim_of_finiteDimensional`,
  `Algebra.isResiduallyFiniteDim_of_injective`, `Algebra.exists_cofinite_ideal_disjoint`,
  `LieModule.envelopingAnnihilator`.
- `UniversalEnvelopingAlgebra.notMem_cofiniteResidualIdeal_tfae`,
  `UniversalEnvelopingAlgebra.isResiduallyFiniteDim_of_charZero`,
  `UniversalEnvelopingAlgebra.instIsResiduallyFiniteDim`,
  `UniversalEnvelopingAlgebra.exists_finiteDimensional_representation_ne_zero`,
  `UniversalEnvelopingAlgebra.exists_finiteDimensional_representation_injOn`.
- `LieAlgebra.PolynomialAffine`, `LieAlgebra.PolynomialAffine.constOne`,
  `LieAlgebra.PolynomialAffine.apply_constOne_eq_zero_of_finiteDimensional`,
  `LieAlgebra.PolynomialAffine.not_isResiduallyFiniteDim_universalEnvelopingAlgebra`,
  `LieAlgebra.PolynomialAffine.not_exists_injective_finiteDimensional_representation`.

## References

* Benjamin Bachner, *Linear sofic representations of amenable algebras*, arXiv:2602.05039 (2026)
  (source licensed under CC BY 4.0).
-/

public section
universe u v w
attribute [local instance 100] LieRing.ofAssociativeRing
/-! ### 1. Cofinite residual radical, residual finite-dimensionality, and enveloping annihilator -/
namespace Algebra
section CofiniteResidual
variable (K : Type u) (A : Type v) [Field K] [Ring A] [Algebra K A]
/-- The **cofinite residual radical** of an associative `K`-algebra `A`: the ideal of elements
belonging to every two-sided ideal `I` of `A` with `FiniteDimensional K (A ⧸ I)`. -/
def cofiniteResidualIdeal : Ideal A where
  carrier := {a | ∀ I : Ideal A, I.IsTwoSided → FiniteDimensional K (A ⧸ I) → a ∈ I}
  add_mem' ha hb I hI hfin := I.add_mem (ha I hI hfin) (hb I hI hfin)
  zero_mem' I _ _ := I.zero_mem
  smul_mem' c _ ha I hI hfin := I.mul_mem_left c (ha I hI hfin)

/-- Underlying-set characterization of `Algebra.cofiniteResidualIdeal`. -/
theorem cofiniteResidualIdeal_def :
    (cofiniteResidualIdeal K A : Set A) =
      {a | ∀ I : Ideal A, I.IsTwoSided → FiniteDimensional K (A ⧸ I) → a ∈ I} := (rfl)

variable {K A} in
/-- Membership criterion for `Algebra.cofiniteResidualIdeal`. -/
@[simp, grind =]
theorem mem_cofiniteResidualIdeal {a : A} :
    a ∈ cofiniteResidualIdeal K A ↔
      ∀ I : Ideal A, I.IsTwoSided → FiniteDimensional K (A ⧸ I) → a ∈ I := (Iff.rfl)

/-- The cofinite residual radical of `A` is a two-sided ideal. -/
instance instIsTwoSidedCofiniteResidualIdeal : (cofiniteResidualIdeal K A).IsTwoSided where
  mul_mem_of_left b ha I hI hfin := by have := hI; exact Ideal.mul_mem_right b I (ha I hI hfin)

/-- Infimum formula for `Algebra.cofiniteResidualIdeal` over cofinite two-sided ideals. -/
theorem cofiniteResidualIdeal_eq_iInf :
    cofiniteResidualIdeal K A =
      ⨅ (I : Ideal A) (_ : I.IsTwoSided) (_ : FiniteDimensional K (A ⧸ I)), I := by ext a; simp

/-- An associative `K`-algebra `A` is **residually finite-dimensional** over `K` if its cofinite
residual radical `Algebra.cofiniteResidualIdeal K A` vanishes. -/
@[mk_iff]
class IsResiduallyFiniteDim : Prop where
  /-- Vanishing of the intersection of all cofinite two-sided ideals. -/
  cofiniteResidualIdeal_eq_bot : cofiniteResidualIdeal K A = ⊥
attribute [simp, grind =] isResiduallyFiniteDim_iff
/-- Every finite-dimensional `K`-algebra is residually finite-dimensional over `K`. -/
theorem isResiduallyFiniteDim_of_finiteDimensional [FiniteDimensional K A] :
    IsResiduallyFiniteDim K A where
  cofiniteResidualIdeal_eq_bot := le_bot_iff.mp fun _ ha ↦
    ha ⊥ inferInstance (Module.Finite.equiv (AlgEquiv.quotientBot K A).toLinearEquiv.symm)

private lemma finiteDimensional_quotient_of_twoSided {K : Type u} {A : Type v} [Field K] [Ring A]
    [Algebra K A] (I : Ideal A) (hI : I.IsTwoSided) (h : FiniteDimensional K (A ⧸ I)) :
    let _ := hI; FiniteDimensional K (A ⧸ I) := by
  let m0 : Module K (A ⧸ I) := inferInstance
  let _ := hI
  let m1 : Module K (A ⧸ I) := inferInstance
  let e : @LinearMap K K _ _ (RingHom.id K) (A ⧸ I) (A ⧸ I) _ _ m0 m1 :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ Quotient.inductionOn x fun a ↦ by
        rw [RingHom.id_apply] }
  exact @Module.Finite.of_surjective K (A ⧸ I) _ _ m0 K (A ⧸ I) _ _ m1 (RingHom.id K) h e
    (fun x ↦ ⟨x, rfl⟩)

private lemma finiteDimensional_submodule_of_twoSided {K : Type u} {A : Type v} [Field K] [Ring A]
    [Algebra K A] (I : Ideal A) (hI : I.IsTwoSided)
    (h : let _ := hI; FiniteDimensional K (A ⧸ I)) :
    FiniteDimensional K (A ⧸ I) := by
  let m0 : Module K (A ⧸ I) := inferInstance
  let _ := hI
  let m1 : Module K (A ⧸ I) := inferInstance
  let e : @LinearMap K K _ _ (RingHom.id K) (A ⧸ I) (A ⧸ I) _ _ m1 m0 :=
    { toFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c x ↦ Quotient.inductionOn x fun a ↦ by
        rw [RingHom.id_apply] }
  exact @Module.Finite.of_surjective K (A ⧸ I) _ _ m1 K (A ⧸ I) _ _ m0 (RingHom.id K) h e
    (fun x ↦ ⟨x, rfl⟩)

variable {K A} in
/-- Along an injective `K`-algebra map `φ : A₁ →ₐ[K] A`, residual finite-dimensionality descends. -/
theorem isResiduallyFiniteDim_of_injective {A₁ : Type w} [Ring A₁] [Algebra K A₁]
    (φ : A₁ →ₐ[K] A) (hφ : Function.Injective φ) [IsResiduallyFiniteDim K A] :
    IsResiduallyFiniteDim K A₁ where
  cofiniteResidualIdeal_eq_bot := le_bot_iff.mp fun a ha ↦ (Submodule.mem_bot _).mpr <| hφ <| by
    rw [map_zero, ← Submodule.mem_bot A,
      ← IsResiduallyFiniteDim.cofiniteResidualIdeal_eq_bot (K := K) (A := A),
      mem_cofiniteResidualIdeal]
    intro J hJ hfin
    have hfinJ : let _ := hJ; FiniteDimensional K (A ⧸ J) :=
      finiteDimensional_quotient_of_twoSided J hJ hfin
    have := hJ; have := hfinJ
    let f : A₁ →ₐ[K] A ⧸ J := (Ideal.Quotient.mkₐ K J).comp φ
    have hfin_ker : FiniteDimensional K (A₁ ⧸ RingHom.ker f.toRingHom) :=
      finiteDimensional_submodule_of_twoSided (RingHom.ker f.toRingHom) inferInstance
        (FiniteDimensional.of_injective (Ideal.kerLiftAlg f).toLinearMap
          (Ideal.kerLiftAlg_injective f))
    exact Ideal.Quotient.eq_zero_iff_mem.mp <| RingHom.mem_ker.mp <| ha (RingHom.ker f.toRingHom)
      inferInstance hfin_ker

variable {K A} in
/-- In a residually finite-dimensional `K`-algebra `A`, every finite-dimensional `K`-subspace
`W ≤ A` is disjoint from a single cofinite two-sided ideal. -/
theorem exists_cofinite_ideal_disjoint [IsResiduallyFiniteDim K A] (W : Submodule K A)
    [FiniteDimensional K W] :
    ∃ I : Ideal A, I.IsTwoSided ∧ FiniteDimensional K (A ⧸ I) ∧
      Disjoint W (I.restrictScalars K) := by
  let S := {I : Ideal A // I.IsTwoSided ∧ FiniteDimensional K (A ⧸ I)}
  have : Nonempty S := ⟨⟨⊤, inferInstance, by
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
    infer_instance⟩⟩
  let F : S → Submodule K A := fun I ↦ I.val.restrictScalars K
  have hdir : Directed (· ≥ ·) F := by
    rintro ⟨I₁, h₁, hf₁⟩ ⟨I₂, h₂, hf₂⟩
    have hf₁' : let _ := h₁; FiniteDimensional K (A ⧸ I₁) :=
      finiteDimensional_quotient_of_twoSided I₁ h₁ hf₁
    have hf₂' : let _ := h₂; FiniteDimensional K (A ⧸ I₂) :=
      finiteDimensional_quotient_of_twoSided I₂ h₂ hf₂
    have := h₁; have := h₂; have := hf₁'; have := hf₂'
    let f : A →ₐ[K] (A ⧸ I₁) × (A ⧸ I₂) :=
      (Ideal.Quotient.mkₐ K I₁).prod (Ideal.Quotient.mkₐ K I₂)
    have hfin_ker : FiniteDimensional K (A ⧸ RingHom.ker f.toRingHom) :=
      finiteDimensional_submodule_of_twoSided (RingHom.ker f.toRingHom) inferInstance
        (FiniteDimensional.of_injective (Ideal.kerLiftAlg f).toLinearMap
          (Ideal.kerLiftAlg_injective f))
    refine ⟨⟨RingHom.ker f.toRingHom, inferInstance, hfin_ker⟩,
      Submodule.restrictScalars_mono K fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg Prod.fst (RingHom.mem_ker.mp hx)),
      Submodule.restrictScalars_mono K fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mp
        (congrArg Prod.snd (RingHom.mem_ker.mp hx))⟩
  have hiInf : (⨅ i : S, F i) = ⊥ := eq_bot_iff.mpr fun a ha ↦ by
    have hmem : a ∈ cofiniteResidualIdeal K A :=
      mem_cofiniteResidualIdeal.mpr fun I hI hf ↦ (Submodule.mem_iInf _).mp ha ⟨I, hI, hf⟩
    rwa [IsResiduallyFiniteDim.cofiniteResidualIdeal_eq_bot, Submodule.mem_bot] at hmem
  obtain ⟨⟨I, hI, hf⟩, hdisj⟩ :=
    Submodule.exists_disjoint_of_directed W F hdir (hiInf ▸ disjoint_bot_right)
  exact ⟨I, hI, hf, hdisj⟩
end CofiniteResidual
end Algebra
namespace LieModule
section CommRing
variable (R : Type u) (L : Type v) (V : Type w) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
/-- The **enveloping annihilator** of a Lie module `V` over `(R, L)`: the kernel of its integrated
enveloping-algebra representation `TauCeti.UniversalEnvelopingAlgebra.representation R L V`. -/
noncomputable def envelopingAnnihilator : Ideal (UniversalEnvelopingAlgebra R L) :=
  RingHom.ker (TauCeti.UniversalEnvelopingAlgebra.representation R L V).toRingHom

/-- Defining equation for `LieModule.envelopingAnnihilator`. -/
theorem envelopingAnnihilator_def :
    envelopingAnnihilator R L V =
      RingHom.ker (TauCeti.UniversalEnvelopingAlgebra.representation R L V).toRingHom := (rfl)

variable {R L V} in
/-- Membership criterion for `LieModule.envelopingAnnihilator`. -/
@[simp, grind =]
theorem mem_envelopingAnnihilator {u : UniversalEnvelopingAlgebra R L} :
    u ∈ envelopingAnnihilator R L V ↔
      TauCeti.UniversalEnvelopingAlgebra.representation R L V u = 0 := RingHom.mem_ker

/-- The enveloping annihilator of any Lie module is a two-sided ideal. -/
instance instIsTwoSidedEnvelopingAnnihilator : (envelopingAnnihilator R L V).IsTwoSided := by
  rw [envelopingAnnihilator_def]; infer_instance
end CommRing
section Field
variable (K : Type u) (L : Type v) (V : Type w) [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
/-- For a finite-dimensional Lie module `V` over `(K, L)`, the quotient of
`UniversalEnvelopingAlgebra K L` by `LieModule.envelopingAnnihilator K L V` is
finite-dimensional. -/
instance instFiniteDimensionalQuotientEnvelopingAnnihilator [FiniteDimensional K V] :
    FiniteDimensional K (UniversalEnvelopingAlgebra K L ⧸ envelopingAnnihilator K L V) := by
  rw [envelopingAnnihilator_def, TauCeti.UniversalEnvelopingAlgebra.representation_def]
  exact TauCeti.UniversalEnvelopingAlgebra.finite_quotient_ker_lift K (LieModule.toEnd K L V)
end Field
end LieModule
/-! ### 2. Four-way equivalence for enveloping residual separation -/
namespace UniversalEnvelopingAlgebra
section TFAE
variable (K : Type u) (L : Type v) [Field K] [LieRing L] [LieAlgebra K L]
/-- **Four-way equivalence for enveloping residual separation.** Non-membership of `u` in
`Algebra.cofiniteResidualIdeal`, separation by a finite-dimensional associative `K`-algebra, by a
finite-dimensional `L`-representation, and by a matrix representation into `𝔤𝔩_n(K)` are TFAE. -/
theorem notMem_cofiniteResidualIdeal_tfae (u : UniversalEnvelopingAlgebra K L) :
    List.TFAE
      [u ∉ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L),
       ∃ (B : Type (max u v)) (_ : Ring B) (_ : Algebra K B) (_ : FiniteDimensional K B)
         (q : UniversalEnvelopingAlgebra K L →ₐ[K] B), q u ≠ 0,
       ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
         (σ : L →ₗ⁅K⁆ Module.End K V), UniversalEnvelopingAlgebra.lift K σ u ≠ 0,
       ∃ (n : ℕ) (τ : L →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K),
         UniversalEnvelopingAlgebra.lift K τ u ≠ 0] := by
  tfae_have 1 → 2 := fun hu ↦ by
    rw [Algebra.mem_cofiniteResidualIdeal] at hu; push Not at hu
    obtain ⟨I, hI, hfin, huI⟩ := hu
    have hfin' : let _ := hI; FiniteDimensional K (UniversalEnvelopingAlgebra K L ⧸ I) :=
      Algebra.finiteDimensional_quotient_of_twoSided I hI hfin
    have := hI
    refine ⟨UniversalEnvelopingAlgebra K L ⧸ I, inferInstance, inferInstance, hfin',
      Ideal.Quotient.mkₐ K I, ?_⟩
    rwa [Ideal.Quotient.mkₐ_eq_mk, Ne, Ideal.Quotient.eq_zero_iff_mem]
  tfae_have 2 → 3 := by
    rintro ⟨B, _, _, _, q, hqu⟩
    let σ := LieHom.leftRegularRep ((q : UniversalEnvelopingAlgebra K L →ₗ⁅K⁆ B).comp (ι K))
    have hlift : lift K σ = (Algebra.lmul K B).comp q := by ext x v; simp [σ]
    exact ⟨B, inferInstance, inferInstance, inferInstance, σ, fun h0 ↦ hqu <| by
      rw [hlift, AlgHom.comp_apply] at h0; simpa using LinearMap.congr_fun h0 1⟩
  tfae_have 3 → 4 := by
    rintro ⟨V, _, _, _, σ, hσ⟩
    let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K V)
    let τ : L →ₗ⁅K⁆ Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) K :=
      (e : Module.End K V →ₗ⁅K⁆ _).comp σ
    have hlift : lift K τ = e.toAlgHom.comp (lift K σ) := by ext x; simp [τ]
    exact ⟨Module.finrank K V, τ, fun h0 ↦ hσ <| e.injective <| by
      rw [hlift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h0; exact h0.trans (map_zero e).symm⟩
  tfae_have 4 → 1 := fun ⟨n, τ, hτ⟩ hu ↦ hτ <| RingHom.mem_ker.mp <|
    Algebra.mem_cofiniteResidualIdeal.mp hu (RingHom.ker (lift K τ).toRingHom) inferInstance
      (Algebra.finiteDimensional_submodule_of_twoSided (RingHom.ker (lift K τ).toRingHom)
        inferInstance (TauCeti.UniversalEnvelopingAlgebra.finite_quotient_ker_lift K τ))
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (2)` from `notMem_cofiniteResidualIdeal_tfae`. -/
theorem notMem_cofiniteResidualIdeal_iff_exists_algHom (u : UniversalEnvelopingAlgebra K L) :
    u ∉ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) ↔
      ∃ (B : Type (max u v)) (_ : Ring B) (_ : Algebra K B) (_ : FiniteDimensional K B)
        (q : UniversalEnvelopingAlgebra K L →ₐ[K] B), q u ≠ 0 :=
  (notMem_cofiniteResidualIdeal_tfae K L u).out 1 2

/-- Pairwise equivalence `(1) ↔ (3)` from `notMem_cofiniteResidualIdeal_tfae`. -/
theorem notMem_cofiniteResidualIdeal_iff_exists_representation
    (u : UniversalEnvelopingAlgebra K L) :
    u ∉ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) ↔
      ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
        (σ : L →ₗ⁅K⁆ Module.End K V), UniversalEnvelopingAlgebra.lift K σ u ≠ 0 :=
  (notMem_cofiniteResidualIdeal_tfae K L u).out 1 3

/-- Pairwise equivalence `(1) ↔ (4)` from `notMem_cofiniteResidualIdeal_tfae`. -/
theorem notMem_cofiniteResidualIdeal_iff_exists_matrix_representation
    (u : UniversalEnvelopingAlgebra K L) :
    u ∉ Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) ↔
      ∃ (n : ℕ) (τ : L →ₗ⁅K⁆ Matrix (Fin n) (Fin n) K),
        UniversalEnvelopingAlgebra.lift K τ u ≠ 0 :=
  (notMem_cofiniteResidualIdeal_tfae K L u).out 1 4
end TFAE
end UniversalEnvelopingAlgebra
/-! ### 3. Characteristic-zero truncated polynomial jet separation -/
namespace UniversalEnvelopingAlgebra
section CharZeroMatrix
open MvPolynomial TauCeti.UniversalEnvelopingAlgebra TauCeti.SymmetricAlgebra
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)
local notation "P" => MvPolynomial (Fin n × Fin n) K
private abbrev Mat := Matrix (Fin n) (Fin n) K

private abbrev UMat := UniversalEnvelopingAlgebra K (Mat K n)

private abbrev HomSym (d : ℕ) := homogeneousSubmodule K (Mat K n) d

private lemma exists_finsupp_pow_of_mem_homSym (d : ℕ) (p : HomSym K n d) :
    ∃ f : Mat K n →₀ K,
      (p : SymmetricAlgebra K (Mat K n)) =
        f.sum (fun x a ↦ a • SymmetricAlgebra.ι K (Mat K n) x ^ d) ∧
      pbwHomogeneousComponentMap K (Mat K n) d p =
        Submodule.Quotient.mk ⟨f.sum (fun x a ↦ a • ι K x ^ d), by
          rw [← pbwFiltration_def, Finsupp.sum]
          refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
          simpa using prod_map_ι_mem_pbwFiltration K (Mat K n)
            (l := List.replicate d x) (by simp)⟩ := by
  have hp : (p : SymmetricAlgebra K (Mat K n)) ∈
      Submodule.span K (Set.range fun x : Mat K n ↦ SymmetricAlgebra.ι K (Mat K n) x ^ d) := by
    rw [span_pow_eq_homogeneousSubmodule]; exact p.property
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨f, hf.symm, ?_⟩
  have hp' : p = f.sum (fun x a ↦ a • ⟨SymmetricAlgebra.ι K (Mat K n) x ^ d,
      Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ x) d⟩) := by
    apply Subtype.ext; simpa [Finsupp.sum, Submodule.coe_sum] using hf.symm
  let PPrev := TauCeti.Algebra.wordFiltration.previousRestricted
    (ι K (L := Mat K n)).toLinearMap d
  have hterm (x : Mat K n) : pbwHomogeneousComponentMap K (Mat K n) d
      ⟨SymmetricAlgebra.ι K (Mat K n) x ^ d,
        Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ x) d⟩ =
      Submodule.mkQ PPrev ⟨ι K x ^ d, by
        rw [← pbwFiltration_def]
        simpa using prod_map_ι_mem_pbwFiltration K (Mat K n)
          (l := List.replicate d x) (by simp)⟩ := by
    simpa [Submodule.mkQ_apply] using
      pbwHomogeneousComponentMap_prod_map_ι_of_length_eq K (Mat K n) (List.replicate d x) (by simp)
  rw [hp', Finsupp.sum, map_sum, Finset.sum_congr rfl fun x _ ↦ by
    rw [map_smul, hterm, ← map_smul (Submodule.mkQ PPrev)], ← map_sum (Submodule.mkQ PPrev)]
  exact congrArg (Submodule.mkQ PPrev) (Subtype.ext (by simp [Finsupp.sum]))

omit [CharZero K] in
private noncomputable def matDerivFun (A : Mat K n) (ij : Fin n × Fin n) : P :=
  C (A ij.1 ij.2) + ∑ k : Fin n, C (A k ij.2) * MvPolynomial.X (ij.1, k)

omit [CharZero K] in
private noncomputable def matDeriv (A : Mat K n) : Derivation K P P :=
  mkDerivation K (matDerivFun K n A)

omit [CharZero K] in
private lemma matDeriv_commutator (A₁ A₂ : Mat K n) :
    ⁅matDeriv K n A₁, matDeriv K n A₂⁆ = matDeriv K n ⁅A₁, A₂⁆ := by
  have hX (A : Mat K n) (ij : Fin n × Fin n) :
      matDeriv K n A (MvPolynomial.X ij) = matDerivFun K n A ij := by simp [matDeriv]
  have hC (A : Mat K n) (c : K) : matDeriv K n A (C c) = 0 :=
    Derivation.map_algebraMap (matDeriv K n A) c
  have hCm (A : Mat K n) (c : K) (p : P) : matDeriv K n A (C c * p) = C c * matDeriv K n A p := by
    rw [← smul_eq_C_mul, (matDeriv K n A).map_smul, smul_eq_C_mul]
  apply MvPolynomial.derivation_ext; intro ij
  rw [Derivation.commutator_apply, hX, hX, hX]
  simp only [matDerivFun, map_add, map_sum, hC, hCm, hX,
    zero_add, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have hentry (B₁ B₂ : Mat K n) :
      (∑ x : Fin n, C (B₂ x ij.2) * C (B₁ ij.1 x) : P) = C ((B₁ * B₂) ij.1 ij.2) ∧
        (∑ x : Fin n, ∑ k : Fin n, C (B₂ x ij.2) * (C (B₁ k x) * MvPolynomial.X (ij.1, k)) : P) =
          ∑ k : Fin n, C ((B₁ * B₂) k ij.2) * MvPolynomial.X (ij.1, k) :=
    ⟨by rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [← map_mul, mul_comm],
     by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [← mul_assoc, ← map_mul, mul_comm (B₂ x ij.2)]⟩
  rw [(hentry A₁ A₂).1, (hentry A₂ A₁).1, (hentry A₁ A₂).2, (hentry A₂ A₁).2]
  simp only [Ring.lie_def, Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]; abel

omit [CharZero K] in
private lemma matDeriv_mem_restrictTotalDegree (A : Mat K n) (M : ℕ) {p : P}
    (hp : p ∈ restrictTotalDegree (Fin n × Fin n) K M) :
    matDeriv K n A p ∈ restrictTotalDegree (Fin n × Fin n) K M := by
  classical
  have hd (ij : Fin n × Fin n) : (matDeriv K n A (MvPolynomial.X ij)).totalDegree ≤ 1 := by
    simp only [matDeriv, mkDerivation_X]
    exact (totalDegree_add _ _).trans <| max_le ((totalDegree_C _).le.trans (Nat.zero_le 1)) <|
      (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun _ _ ↦
        (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  rw [mem_restrictTotalDegree] at hp ⊢; rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hsM : (s.sum fun _ e ↦ e) ≤ M := (Finset.le_sup hs).trans hp
  rw [monomial_eq, ← smul_eq_C_mul, (matDeriv K n A).map_smul]
  refine (totalDegree_smul_le _ _).trans (le_trans ?_ hsM); rw [Finsupp.prod]
  change (matDeriv K n A (∏ ij ∈ s.support, MvPolynomial.X ij ^ s ij)).totalDegree ≤
    ∑ ij ∈ s.support, s ij
  clear hs hsM hp; induction s.support using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · have hx : (MvPolynomial.X a ^ s a : P).totalDegree ≤ s a :=
          (totalDegree_pow _ _).trans (by simp [totalDegree_X])
        exact (totalDegree_mul _ _).trans (by omega)
      · rcases eq_or_ne (s a) 0 with h0 | h0
        · simp [h0]
        · rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, mul_smul_comm]
          refine (totalDegree_smul_le _ _).trans ((totalDegree_mul _ _).trans ?_)
          have hS : (∏ x ∈ S, MvPolynomial.X x ^ s x : P).totalDegree ≤ ∑ x ∈ S, s x :=
            (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (totalDegree_pow _ _).trans (by simp [totalDegree_X]))
          have hp0 : (MvPolynomial.X a ^ (s a - 1) : P).totalDegree ≤ s a - 1 :=
            (totalDegree_pow _ _).trans (by simp [totalDegree_X])
          have hx : (MvPolynomial.X a ^ (s a - 1) * matDeriv K n A (MvPolynomial.X a)).totalDegree ≤
              s a := by have := hd a; exact (totalDegree_mul _ _).trans (by omega)
          omega

omit [CharZero K] in
private noncomputable def matTruncRep (M : ℕ) :
    Mat K n →ₗ⁅K⁆ Module.End K (restrictTotalDegree (Fin n × Fin n) K M) where
  toFun A := (matDeriv K n A).toLinearMap.restrict
    fun _ hp ↦ matDeriv_mem_restrictTotalDegree K n A M hp
  map_add' A₁ A₂ := by
    have h : matDeriv K n (A₁ + A₂) = matDeriv K n A₁ + matDeriv K n A₂ := by
      apply MvPolynomial.derivation_ext; intro ij
      simp only [matDeriv, mkDerivation_X, add_apply, matDerivFun, Matrix.add_apply, map_add,
        add_mul, Finset.sum_add_distrib]; abel
    ext q; simp [h]
  map_smul' c A := by
    have h : matDeriv K n (c • A) = c • matDeriv K n A := by
      apply MvPolynomial.derivation_ext; intro ij
      simp only [matDeriv, mkDerivation_X, smul_apply, matDerivFun, Matrix.smul_apply, smul_eq_mul,
        map_mul, smul_add, Finset.smul_sum, smul_eq_C_mul, mul_assoc]
    ext q; simp [h]
  map_lie' {A₁ A₂} := by
    apply LinearMap.ext; intro q; apply Subtype.ext
    change ((matDeriv K n ⁅A₁, A₂⁆) (q : P)) =
      matDeriv K n A₁ (matDeriv K n A₂ (q : P)) - matDeriv K n A₂ (matDeriv K n A₁ (q : P))
    rw [← matDeriv_commutator, Derivation.commutator_apply]

omit [CharZero K] in
private lemma coe_lift_matTruncRep_ι_pow (M : ℕ) (A : Mat K n) (d : ℕ)
    (q : restrictTotalDegree (Fin n × Fin n) K M) :
    ((lift K (matTruncRep K n M) (ι K A ^ d) q : restrictTotalDegree (Fin n × Fin n) K M) : P) =
      (((matDeriv K n A).toLinearMap ^ d) (q : P)) := by
  rw [map_pow, lift_ι_apply]; induction d generalizing q with
  | zero => simp
  | succ d ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
      change matDeriv K n A ((matTruncRep K n M A ^ d) q).val =
        matDeriv K n A (((matDeriv K n A).toLinearMap ^ d) q.val)
      congr 1; simpa [map_pow, lift_ι_apply] using ih q

omit [CharZero K] in
private abbrev JetQuot (N : ℕ) :=
  Polynomial K ⧸ Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial K))

omit [CharZero K] in
private noncomputable def jetSubstFun (N : ℕ) (A : Mat K n) (ij : Fin n × Fin n) : Polynomial K :=
  ∑ k ∈ Finset.Icc 1 N, Polynomial.C ((k.factorial : K)⁻¹ * (A ^ k) ij.1 ij.2) * Polynomial.X ^ k

omit [CharZero K] in
private noncomputable def jetSubst (N : ℕ) (A : Mat K n) : P →ₐ[K] Polynomial K :=
  MvPolynomial.aeval (jetSubstFun K n N A)

omit [CharZero K] in
private noncomputable def jetQuotMk (N : ℕ) : Polynomial K →ₐ[K] JetQuot K N :=
  Ideal.Quotient.mkₐ K (Ideal.span ({Polynomial.X ^ (N + 1)} : Set (Polynomial K)))

omit [CharZero K] in
private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simp [← Polynomial.lcoeff_apply]

omit [CharZero K] in
private lemma coeff_sum_C_mul_X_pow (N : ℕ) (g : ℕ → K) {d : ℕ} (hd : d ≤ N) :
    (∑ s ∈ Finset.range (N + 1), Polynomial.C (g s) * Polynomial.X ^ s).coeff d = g d := by
  rw [finset_sum_coeff, Finset.sum_eq_single d]
  · simp
  · intro s _ hne; simp [hne.symm]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_derivative_jetSubstFun (N : ℕ) (A : Matrix (Fin n) (Fin n) K)
    (ij : Fin n × Fin n) {m : ℕ} (hm : m < N) :
    (Polynomial.derivative (jetSubstFun K n N A ij)).coeff m =
      (jetSubst K n N A (matDerivFun K n A ij)).coeff m := by
  have hlhs : (Polynomial.derivative (jetSubstFun K n N A ij)).coeff m =
      (m.factorial : K)⁻¹ * (A ^ (m + 1)) ij.1 ij.2 := by
    rw [Polynomial.coeff_derivative, jetSubstFun, finset_sum_coeff, Finset.sum_eq_single (m + 1)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      have hf : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
      calc ((m + 1 : ℕ) : K)⁻¹ * (m.factorial : K)⁻¹ * (A ^ (m + 1)) ij.1 ij.2 * ((m : K) + 1)
          = (m.factorial : K)⁻¹ * (((m + 1 : ℕ) : K)⁻¹ * ((m + 1 : ℕ) : K)) *
              (A ^ (m + 1)) ij.1 ij.2 := by push_cast; ring
        _ = (m.factorial : K)⁻¹ * (A ^ (m + 1)) ij.1 ij.2 := by rw [inv_mul_cancel₀ hf, mul_one]
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne]; ring
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot
  rw [hlhs]
  simp only [jetSubst, matDerivFun, map_add, map_sum, map_mul, aeval_C, aeval_X,
    Polynomial.algebraMap_eq]
  rw [Polynomial.coeff_add, finset_sum_coeff]
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [Polynomial.coeff_C_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_one,
      Finset.sum_eq_zero (fun r _ ↦ by
        rw [Polynomial.coeff_C_mul, jetSubstFun, finset_sum_coeff, Finset.sum_eq_zero (fun k hk ↦ by
          have := (Finset.mem_Icc.mp hk).1
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
            ite_eq_right_iff.mpr fun _ ↦ by omega, mul_zero]), mul_zero]), add_zero]
  · rw [Polynomial.coeff_C_of_ne_zero hm0, zero_add, pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.coeff_C_mul, jetSubstFun, finset_sum_coeff, Finset.sum_eq_single m]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]; ring
    · intro k _ hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot

private lemma eval_zero_matDeriv_pow (N : ℕ) (A : Mat K n) (q : P) {d : ℕ} (hd : d ≤ N) :
    MvPolynomial.eval 0 (((matDeriv K n A).toLinearMap ^ d) q) =
      (d.factorial : K) * (jetSubst K n N A q).coeff d := by
  have h1 (r : P) : ∀ {m : ℕ}, m < N → (jetSubst K n N A (matDeriv K n A r)).coeff m =
      (Polynomial.derivative (jetSubst K n N A r)).coeff m := by
    induction r using MvPolynomial.induction_on with
    | C _ => intro _ _; simp
    | add _ _ ih₁ ih₂ =>
        intro m hm; rw [map_add, map_add, Polynomial.coeff_add, map_add, map_add,
          Polynomial.coeff_add, ih₁ hm, ih₂ hm]
    | mul_X p ij ih =>
        intro m hm
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
          mul_comm (jetSubst K n N A (MvPolynomial.X ij)), Polynomial.coeff_add, map_mul,
          Polynomial.derivative_mul, Polynomial.coeff_add, add_comm]
        congr 1
        · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          rw [ih (by have := Finset.mem_antidiagonal.mp huv; omega)]
        · rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          have huv2 : uv.2 < N := by have := Finset.mem_antidiagonal.mp huv; omega
          rw [show matDeriv K n A (MvPolynomial.X ij) = matDerivFun K n A ij by simp [matDeriv],
            ← coeff_derivative_jetSubstFun K n N A ij huv2,
            show jetSubst K n N A (MvPolynomial.X ij) = jetSubstFun K n N A ij by simp [jetSubst]]
  have hpow : ∀ {k : ℕ} (r : P) {m : ℕ}, m + k ≤ N →
      (jetSubst K n N A (((matDeriv K n A).toLinearMap ^ k) r)).coeff m =
        ((Polynomial.derivative ^ k) (jetSubst K n N A r)).coeff m := by
    intro k; induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
        intro r m hmk; rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]
        change (jetSubst K n N A (matDeriv K n A (((matDeriv K n A).toLinearMap ^ k) r))).coeff m =
          (Polynomial.derivative ((Polynomial.derivative ^ k) (jetSubst K n N A r))).coeff m
        rw [h1 _ (by omega), Polynomial.coeff_derivative, Polynomial.coeff_derivative,
          ih r (by omega)]
  have hev (r : P) : MvPolynomial.eval 0 r = (jetSubst K n N A r).coeff 0 := by
    let ev0 : P →ₐ[K] K := MvPolynomial.aeval 0; let c0 : Polynomial K →ₐ[K] K := Polynomial.aeval 0
    have hcomp : c0.comp (jetSubst K n N A) = ev0 := MvPolynomial.algHom_ext fun ij ↦ by
      simp only [AlgHom.comp_apply, jetSubst, aeval_X, ev0, c0, Pi.zero_apply, jetSubstFun, map_sum]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have := (Finset.mem_Icc.mp hk).1; simp [zero_pow (by omega : k ≠ 0)]
    rw [show MvPolynomial.eval 0 r = ev0 r by simp [ev0], ← AlgHom.congr_fun hcomp r,
      AlgHom.comp_apply]
    simp [c0, Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rw [hev, hpow q (by omega : 0 + d ≤ N), pow_apply_eq_iterate,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
    ← Nat.cast_smul_eq_nsmul K, smul_eq_mul]

omit [CharZero K] in
private noncomputable def varMat : Matrix (Fin n) (Fin n) P :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

omit [CharZero K] in
private noncomputable def logVarMat (N : ℕ) : Matrix (Fin n) (Fin n) P :=
  ∑ r ∈ Finset.range (N + 1), ((-1 : K) ^ (r + 1) / (r : K)) • (varMat K n) ^ r

omit [CharZero K] in
private noncomputable def testPoly (N : ℕ) (ℓ : Module.Dual K (Mat K n)) :
    restrictTotalDegree (Fin n × Fin n) K (N * N) :=
  let L : P := ∑ i : Fin n, ∑ j : Fin n, ℓ (Matrix.single i j 1) • logVarMat K n N i j
  ⟨∑ s ∈ Finset.range (N + 1), (s.factorial : K)⁻¹ • L ^ s, by
    have hvar (r : ℕ) : ∀ i j : Fin n, ((varMat K n) ^ r) i j ∈ restrictTotalDegree _ K r := by
      induction r with
      | zero => intro i j; simp [Matrix.one_apply, mem_restrictTotalDegree]; split_ifs <;> simp
      | succ r ih =>
          intro i j; rw [pow_succ, Matrix.mul_apply]
          refine Submodule.sum_mem _ fun k _ ↦ (mem_restrictTotalDegree _ _ _).mpr ?_
          have h1 := (mem_restrictTotalDegree _ _ _).mp (ih i k)
          have h2 : ((varMat K n) k j).totalDegree ≤ 1 := by simp [varMat, totalDegree_X]
          exact (totalDegree_mul _ _).trans (by omega)
    have hL : L ∈ restrictTotalDegree (Fin n × Fin n) K N :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ <| by
        rw [logVarMat, Matrix.sum_apply]; refine Submodule.sum_mem _ fun r hr ↦ ?_
        rw [Matrix.smul_apply]; exact Submodule.smul_mem _ _
          (restrictTotalDegree_mono _ K (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) (hvar r i j))
    refine Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ <|
      (mem_restrictTotalDegree _ _ _).mpr <| (totalDegree_pow _ _).trans <|
        Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          ((mem_restrictTotalDegree _ _ _).mp hL)⟩

private lemma coeff_jetSubst_testPoly (N : ℕ) (ℓ : Module.Dual K (Mat K n))
    (A : Matrix (Fin n) (Fin n) K) {d : ℕ} (hd : d ≤ N) :
    (jetSubst K n N A (testPoly K n N ℓ).val).coeff d = (d.factorial : K)⁻¹ * (ℓ A) ^ d := by
  have hr {R : Type u} [Ring R] [Algebra ℚ R] [Algebra K R] [IsScalarTower ℚ K R] (q : ℚ) (x : R) :
      q • x = ((q : K)) • x := by
    rw [← IsScalarTower.algebraMap_smul K q x, eq_ratCast (algebraMap ℚ K) q]
  let ψ : P →ₐ[K] JetQuot K N := (jetQuotMk K N).comp (jetSubst K n N A)
  let t : JetQuot K N := jetQuotMk K N Polynomial.X
  let B : Matrix (Fin n) (Fin n) (JetQuot K N) :=
    Matrix.of fun i j ↦ t * algebraMap K (JetQuot K N) (A i j)
  have hBpow (k : ℕ) : B ^ k =
      Matrix.of fun i j ↦ t ^ k * algebraMap K (JetQuot K N) ((A ^ k) i j) := by
    induction k with
    | zero => ext i j; simp [Matrix.one_apply, apply_ite (algebraMap K (JetQuot K N))]
    | succ k ih =>
        rw [pow_succ B k, ih]; ext i j; simp only [B, Matrix.mul_apply, Matrix.of_apply]
        rw [pow_succ A k, Matrix.mul_apply, pow_succ t k, map_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
  have hBnil : B ^ (N + 1) = 0 := by
    have ht : t ^ (N + 1) = 0 := by
      rw [← map_pow, jetQuotMk, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl
    rw [hBpow (N + 1), ht]; ext i j; simp
  have hC (c : K) : jetQuotMk K N (Polynomial.C c) = algebraMap K (JetQuot K N) c := by
    rw [← Polynomial.algebraMap_eq, AlgHom.commutes]
  have hZ : ψ.mapMatrix (varMat K n) = IsNilpotent.exp B - 1 := by
    rw [IsNilpotent.exp_eq_sum hBnil, Finset.sum_range_succ',
      show (((0 : ℕ).factorial : ℚ)⁻¹) • B ^ 0 = 1 by simp, add_sub_cancel_right]; ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, varMat, Matrix.of_apply, ψ,
      AlgHom.comp_apply, jetSubst, aeval_X, jetSubstFun, map_sum, map_mul, map_pow]
    rw [Matrix.sum_apply, show Finset.Icc 1 N = (Finset.range N).image (· + 1) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun _ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩,
      Finset.sum_image (fun _ _ _ _ _ ↦ by omega)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hr ((m + 1).factorial : ℚ)⁻¹ (B ^ (m + 1)), Matrix.smul_apply, hBpow (m + 1),
      Matrix.of_apply, Algebra.smul_def, hC, hC,
      show ((((m + 1).factorial : ℚ)⁻¹ : ℚ) : K) = ((m + 1).factorial : K)⁻¹ by push_cast; rfl]
    change algebraMap K (JetQuot K N) ((m + 1).factorial : K)⁻¹ *
        algebraMap K (JetQuot K N) ((A ^ (m + 1)) i j) * t ^ (m + 1) =
      algebraMap K (JetQuot K N) ((m + 1).factorial : K)⁻¹ *
        (t ^ (m + 1) * algebraMap K (JetQuot K N) ((A ^ (m + 1)) i j))
    ring
  have hlog : ψ.mapMatrix (logVarMat K n N) = B := by
    calc ψ.mapMatrix (logVarMat K n N)
        = ∑ r ∈ Finset.range (N + 1),
            ((-1 : K) ^ (r + 1) / (r : K)) • (ψ.mapMatrix (varMat K n)) ^ r := by
          rw [logVarMat, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← map_pow]; ext i j; exact map_smul ψ _ _
      _ = IsNilpotent.log (IsNilpotent.exp B) := by
          rw [hZ, IsNilpotent.log_eq_sum (IsNilpotent.pow_exp_sub_one_eq_zero hBnil)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hr ((-1 : ℚ) ^ (r + 1) / (r : ℚ)) ((IsNilpotent.exp B - 1) ^ r)]
          congr 1; rw [Rat.cast_div, Rat.cast_natCast]; congr 1
          have hp1 (m : ℕ) : (((-1 : ℚ) ^ m : ℚ) : K) = (-1 : K) ^ m := by
            induction m with
            | zero => simp
            | succ m ih => rw [pow_succ, pow_succ, Rat.cast_mul, ih, Rat.cast_neg, Rat.cast_one]
          exact (hp1 (r + 1)).symm
      _ = B := IsNilpotent.log_exp ⟨N + 1, hBnil⟩
  have hL : ψ (∑ i : Fin n, ∑ j : Fin n, ℓ (Matrix.single i j 1) • logVarMat K n N i j) =
      t * algebraMap K (JetQuot K N) (ℓ A) := by
    have hentry (i j : Fin n) :
        ψ (logVarMat K n N i j) = t * algebraMap K (JetQuot K N) (A i j) := by
      simpa [AlgHom.mapMatrix_apply, Matrix.map_apply, B] using
        congrArg (fun X : Matrix (Fin n) (Fin n) (JetQuot K N) ↦ X i j) hlog
    have hsum1 : (∑ i : Fin n, ψ (∑ j : Fin n, ℓ (Matrix.single i j 1) • logVarMat K n N i j)) =
        ∑ i : Fin n, ∑ j : Fin n, algebraMap K (JetQuot K N) (ℓ (Matrix.single i j 1)) *
          (t * algebraMap K (JetQuot K N) (A i j)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, hentry i j, ← Algebra.smul_def]
    rw [map_sum, hsum1]
    have hA : ℓ A = ∑ i : Fin n, ∑ j : Fin n, A i j * ℓ (Matrix.single i j 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single A]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [show Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : K) by
          rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
    rw [hA, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
  let target : Polynomial K :=
    ∑ s ∈ Finset.range (N + 1), Polynomial.C ((s.factorial : K)⁻¹ * (ℓ A) ^ s) * Polynomial.X ^ s
  have hraw : jetQuotMk K N (jetSubst K n N A (testPoly K n N ℓ).val) = jetQuotMk K N target := by
    change ψ (testPoly K n N ℓ).val = jetQuotMk K N target
    simp only [testPoly, target, map_sum, map_smul, map_pow, map_mul, hL]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hC, hC, mul_pow, ← Algebra.smul_def, smul_mul_assoc]
    change (s.factorial : K)⁻¹ • (t ^ s * algebraMap K (JetQuot K N) (ℓ A) ^ s) =
      (s.factorial : K)⁻¹ • (algebraMap K (JetQuot K N) (ℓ A) ^ s * t ^ s)
    rw [mul_comm (t ^ s)]
  rw [← sub_eq_zero, ← map_sub, jetQuotMk, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hraw
  have hce : (jetSubst K n N A (testPoly K n N ℓ).val).coeff d = target.coeff d :=
    sub_eq_zero.mp (by simpa [Polynomial.coeff_sub] using hraw d (by omega))
  rw [hce, coeff_sum_C_mul_X_pow K N _ hd]

private lemma eq_zero_of_pure_pow_eval (N : ℕ) {E : UMat K n →ₗ[K] (Module.Dual K (Mat K n) → K)}
    (hE : ∀ (d : ℕ), d ≤ N → ∀ (A : Mat K n) (ℓ : Module.Dual K (Mat K n)),
      E (ι K A ^ d) ℓ = (ℓ A) ^ d)
    {u : UMat K n} (hu : u ∈ pbwFiltration K (Mat K n) N) (hEu : E u = 0) : u = 0 := by
  have step (D : ℕ) (hDN : D ≤ N) :
      (∀ {w : UMat K n}, w ∈ pbwFiltration K (Mat K n) D → ∀ ℓ : Module.Dual K (Mat K n),
        ∃ q : Polynomial K, q.degree ≤ D ∧ ∀ c : K, E w (c • ℓ) = q.eval c) ∧
      (∀ {w : UMat K n}, w ∈ pbwFiltration K (Mat K n) D → E w = 0 → w = 0) := by
    induction D with
    | zero =>
        refine ⟨fun {w} hw ℓ ↦ ?_, fun {w} hw hEw ↦ ?_⟩
        · rw [pbwFiltration_zero K (Mat K n)] at hw; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hw
          refine ⟨Polynomial.C r, Polynomial.degree_C_le, fun c ↦ ?_⟩
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply,
            show (1 : UMat K n) = ι K (0 : Mat K n) ^ 0 by simp, hE 0 (by omega) 0 (c • ℓ)]; simp
        · rw [pbwFiltration_zero K (Mat K n)] at hw; obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hw
          have h1 := congrFun hEw 0
          rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, Pi.zero_apply,
            show (1 : UMat K n) = ι K (0 : Mat K n) ^ 0 by simp, hE 0 (by omega) 0 0,
            pow_zero, smul_eq_mul, mul_one] at h1
          simp [h1]
    | succ D ih =>
        obtain ⟨ih_poly, ih_zero⟩ := ih (by omega)
        have hdec {w : UMat K n} (hw : w ∈ pbwFiltration K (Mat K n) (D + 1)) :
            ∃ (pt : HomSym K n (D + 1)) (v₀ : UMat K n),
              pbwHomogeneousComponentMap K (Mat K n) (D + 1) pt =
                Submodule.Quotient.mk ⟨w, by rwa [← pbwFiltration_def]⟩ ∧
              v₀ ∈ pbwFiltration K (Mat K n) D ∧
              ∀ (ℓ : Module.Dual K (Mat K n)) (c : K),
                E w (c • ℓ) = E v₀ (c • ℓ) +
                  c ^ (D + 1) * SymmetricAlgebra.lift ℓ (pt : SymmetricAlgebra K (Mat K n)) := by
          have hw' : w ∈ TauCeti.Algebra.wordFiltration (ι K (L := Mat K n)).toLinearMap (D + 1) :=
            by rwa [← pbwFiltration_def]
          obtain ⟨pt, hpt⟩ := pbwHomogeneousComponentMap_surjective K (Mat K n) (D + 1)
            (Submodule.Quotient.mk ⟨w, hw'⟩)
          obtain ⟨ft, hft_sym, hft_mk⟩ := exists_finsupp_pow_of_mem_homSym K n (D + 1) pt
          let vt := ft.sum (fun x a ↦ a • ι K x ^ (D + 1))
          refine ⟨pt, w - vt, hpt, ?_, fun ℓ c ↦ ?_⟩
          · rw [← pbwFiltrationPrevious_succ, pbwFiltrationPrevious_def]
            have hq : (Submodule.Quotient.mk (⟨w, hw'⟩ - ⟨vt, by
                rw [← pbwFiltration_def]; dsimp only [vt]; rw [Finsupp.sum]
                refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ ?_
                simpa using prod_map_ι_mem_pbwFiltration K (Mat K n)
                  (l := List.replicate (D + 1) x) (by simp)⟩) :
                PBWGradedPiece K (Mat K n) (D + 1)) = 0 := by
              rw [Submodule.Quotient.mk_sub, ← hpt, hft_mk, sub_self]
            rwa [Submodule.Quotient.mk_eq_zero,
              TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff] at hq
          · conv_lhs => rw [← sub_add_cancel w vt, map_add, Pi.add_apply]
            congr 1; dsimp only [vt]
            rw [hft_sym, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_apply, map_sum,
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [map_smul, Pi.smul_apply, hE (D + 1) hDN x (c • ℓ), LinearMap.smul_apply,
              smul_eq_mul, map_pow, SymmetricAlgebra.lift_ι_apply, mul_pow]
            ring
        refine ⟨fun {w} hw ℓ ↦ ?_, fun {w} hw hEw ↦ ?_⟩
        · obtain ⟨pt, v₀, -, hv₀, hev⟩ := hdec hw
          obtain ⟨q₀, hq₀_deg, hq₀_ev⟩ := ih_poly hv₀ ℓ
          have hdle : (D : WithBot ℕ) ≤ ((D + 1 : ℕ) : WithBot ℕ) :=
            Nat.cast_le.mpr (Nat.le_succ D)
          refine ⟨q₀ + Polynomial.C (SymmetricAlgebra.lift ℓ pt) * Polynomial.X ^ (D + 1),
            (Polynomial.degree_add_le _ _).trans (max_le (hq₀_deg.trans hdle)
              (Polynomial.degree_C_mul_X_pow_le _ _)), fun c ↦ ?_⟩
          rw [hev ℓ c, hq₀_ev c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
        · obtain ⟨pt, v₀, hpt, hv₀, hev⟩ := hdec hw
          have hpt0 : pt = 0 := Subtype.ext <| eq_of_forall_lift_apply_eq fun ℓ ↦ by
            obtain ⟨q₀, hq₀_deg, hq₀_ev⟩ := ih_poly hv₀ ℓ
            have hq : q₀ + Polynomial.C (SymmetricAlgebra.lift ℓ pt) * Polynomial.X ^ (D + 1) = 0 :=
              Polynomial.funext fun c ↦ by
                have hw0 : E w (c • ℓ) = 0 := by rw [hEw]; rfl
                rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero, mul_comm,
                  ← hq₀_ev c, ← hev ℓ c, hw0]
            have hc := congrArg (fun r : Polynomial K ↦ r.coeff (D + 1)) hq
            have hlt : q₀.degree < ((D + 1 : ℕ) : WithBot ℕ) :=
              lt_of_le_of_lt hq₀_deg (Nat.cast_lt.mpr (Nat.lt_succ_self D))
            rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_degree_lt hlt, zero_add,
              Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_zero] at hc
            rw [Submodule.coe_zero, map_zero]; exact hc
          rw [hpt0, map_zero] at hpt
          exact ih_zero (by
            rw [← pbwFiltrationPrevious_succ, pbwFiltrationPrevious_def]
            exact (TauCeti.Algebra.wordFiltration.mem_previousRestricted_iff _ _ _).mp
              ((Submodule.Quotient.mk_eq_zero _).mp hpt.symm)) hEw
  exact (step N le_rfl).2 hu hEu

private lemma isResiduallyFiniteDim_matrix : Algebra.IsResiduallyFiniteDim K (UMat K n) where
  cofiniteResidualIdeal_eq_bot := le_bot_iff.mp fun u hu ↦ (Submodule.mem_bot _).mpr <| by
    obtain ⟨N, huN⟩ := exists_mem_pbwFiltration K (Mat K n) u
    let V_M := restrictTotalDegree (Fin n × Fin n) K (N * N)
    have : FiniteDimensional K V_M := Module.Basis.finiteDimensional_of_finite
      (basisRestrictTotalDegree (Fin n × Fin n) K (N * N))
    let I := RingHom.ker (lift K (matTruncRep K n (N * N))).toRingHom
    have hu0 : lift K (matTruncRep K n (N * N)) u = 0 :=
      RingHom.mem_ker.mp (Algebra.mem_cofiniteResidualIdeal.mp hu I inferInstance
        (finite_quotient_ker_lift K (matTruncRep K n (N * N))))
    let E : UMat K n →ₗ[K] (Module.Dual K (Mat K n) → K) :=
      { toFun := fun v ℓ ↦
          MvPolynomial.eval 0 ((lift K (matTruncRep K n (N * N)) v (testPoly K n N ℓ) : V_M) : P)
        map_add' := fun _ _ ↦ funext fun _ ↦ by simp
        map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }
    refine eq_zero_of_pure_pow_eval K n N (E := E) (fun d hd A ℓ ↦ ?_) huN ?_
    · dsimp only [E, LinearMap.coe_mk, AddHom.coe_mk]
      rw [coe_lift_matTruncRep_ι_pow, eval_zero_matDeriv_pow K n N A _ hd,
        coeff_jetSubst_testPoly K n N ℓ A hd, ← mul_assoc,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
    · ext ℓ; simp [E, hu0]
end CharZeroMatrix
/-- **Residual finite-dimensionality of universal enveloping algebras in characteristic zero.** -/
theorem isResiduallyFiniteDim_of_charZero (K : Type u) (L : Type v) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    Algebra.IsResiduallyFiniteDim K (UniversalEnvelopingAlgebra K L) := by
  obtain ⟨n, f, hf⟩ := TauCeti.exists_injective_lieHom_matrix K L
  have := isResiduallyFiniteDim_matrix K n
  exact Algebra.isResiduallyFiniteDim_of_injective
    (TauCeti.UniversalEnvelopingAlgebra.map K f)
    (TauCeti.UniversalEnvelopingAlgebra.map_injective K f hf)

/-! ### 4. Harish-Chandra's theorem over arbitrary fields -/

/-- **Harish-Chandra's theorem (residual finite-dimensionality form)** over an arbitrary field. -/
instance instIsResiduallyFiniteDim (K : Type u) (L : Type v) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    Algebra.IsResiduallyFiniteDim K (UniversalEnvelopingAlgebra K L) := by
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hprime | hzero
  · have : Fact (ringChar K).Prime := ⟨hprime⟩
    refine ⟨le_bot_iff.mp fun u hu ↦ ?_⟩
    rw [← TauCeti.UniversalEnvelopingAlgebra.iInf_centralAugmentationIdeal_pow_eq_bot
      K L (ringChar K), Ideal.mem_iInf]
    exact fun m ↦ Algebra.mem_cofiniteResidualIdeal.mp hu _ inferInstance
      (TauCeti.UniversalEnvelopingAlgebra.finiteDimensional_quotient_centralAugmentationIdeal_pow
        K L (ringChar K) m)
  · rw [CharP.ringChar_zero_iff_CharZero] at hzero
    exact isResiduallyFiniteDim_of_charZero K L

/-- Explicit equation form of Harish-Chandra's theorem: `cofiniteResidualIdeal = ⊥`. -/
@[simp]
theorem cofiniteResidualIdeal_eq_bot (K : Type u) (L : Type v) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] :
    Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K L) = ⊥ :=
  Algebra.IsResiduallyFiniteDim.cofiniteResidualIdeal_eq_bot

/-- **Harish-Chandra's theorem (pointwise representation separation)** over an arbitrary field. -/
theorem exists_finiteDimensional_representation_ne_zero (K : Type u) (L : Type v) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {u : UniversalEnvelopingAlgebra K L} (hu : u ≠ 0) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), UniversalEnvelopingAlgebra.lift K ρ u ≠ 0 := by
  apply (notMem_cofiniteResidualIdeal_iff_exists_representation K L u).mp
  rwa [cofiniteResidualIdeal_eq_bot K L, Submodule.mem_bot]

/-- **Harish-Chandra's theorem (simultaneous finite-subspace separation)** over any field. -/
theorem exists_finiteDimensional_representation_injOn (K : Type u) (L : Type v) [Field K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (W : Submodule K (UniversalEnvelopingAlgebra K L)) [FiniteDimensional K W] :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : L →ₗ⁅K⁆ Module.End K V), Set.InjOn (UniversalEnvelopingAlgebra.lift K ρ) W := by
  obtain ⟨I, hI, hfin, hdisj⟩ := Algebra.exists_cofinite_ideal_disjoint W; have := hI
  let q := Ideal.Quotient.mkₐ K I
  let ρ : L →ₗ⁅K⁆ Module.End K (UniversalEnvelopingAlgebra K L ⧸ I) :=
    LieHom.leftRegularRep ((q : UniversalEnvelopingAlgebra K L →ₗ⁅K⁆ _).comp (ι K))
  have hlift : lift K ρ = (Algebra.lmul K (UniversalEnvelopingAlgebra K L ⧸ I)).comp q := by
    ext x v; simp [ρ]
  refine ⟨UniversalEnvelopingAlgebra K L ⧸ I, inferInstance, inferInstance, hfin, ρ, ?_⟩
  intro x hx y hy hxy
  rw [hlift, AlgHom.comp_apply, AlgHom.comp_apply] at hxy
  have hxy1 : q x = q y := by simpa using LinearMap.congr_fun hxy 1
  have hsub : x - y ∈ I.restrictScalars K := by
    rw [← sub_eq_zero, ← map_sub] at hxy1; exact Ideal.Quotient.eq_zero_iff_mem.mp hxy1
  exact sub_eq_zero.mp ((Submodule.mem_bot K).mp (hdisj.le_bot ⟨W.sub_mem hx hy, hsub⟩))
end UniversalEnvelopingAlgebra
/-! ### 5. Infinite-dimensional polynomial affine counterexample -/
namespace LieAlgebra
/-- **The infinite-dimensional polynomial affine semidirect Lie algebra** `K[t] ⋊ 𝔞𝔣𝔣₁(K)` over a
commutative ring `K`, carried on pairs `(p, u)` of `p : Polynomial K` and
`u : TauCeti.LieAlgebra.AffineLine K`, with derivation action
`(a, b) • p = -a • (X * derivative p) + b • derivative p`. -/
structure PolynomialAffine (K : Type u) [CommRing K] : Type u where
  /-- The polynomial component in `K[t]`. -/
  fst : Polynomial K
  /-- The affine-line component in `𝔞𝔣𝔣₁(K)`. -/
  snd : TauCeti.LieAlgebra.AffineLine K
namespace PolynomialAffine
section CommRing
variable {K : Type u} [CommRing K]
/-- Coordinatewise extensionality on `PolynomialAffine K`. -/
@[ext]
theorem ext {x y : PolynomialAffine K} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

/-- Underlying additive group structure on `PolynomialAffine K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (PolynomialAffine K) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul_zero _ := ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

/-- Underlying `K`-module structure on `PolynomialAffine K`. -/
noncomputable instance instModule : Module K (PolynomialAffine K) where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _)

/-- First coordinate of `0 : PolynomialAffine K`. -/
@[simp, grind =] theorem fst_zero : (0 : PolynomialAffine K).fst = 0 := (rfl)

/-- Second coordinate of `0 : PolynomialAffine K`. -/
@[simp, grind =] theorem snd_zero : (0 : PolynomialAffine K).snd = 0 := (rfl)

/-- First coordinate of a sum in `PolynomialAffine K`. -/
@[simp, grind =] theorem fst_add (x y : PolynomialAffine K) : (x + y).fst = x.fst + y.fst := (rfl)

/-- Second coordinate of a sum in `PolynomialAffine K`. -/
@[simp, grind =] theorem snd_add (x y : PolynomialAffine K) : (x + y).snd = x.snd + y.snd := (rfl)

/-- First coordinate of a negation in `PolynomialAffine K`. -/
@[simp, grind =] theorem fst_neg (x : PolynomialAffine K) : (-x).fst = -x.fst := (rfl)

/-- Second coordinate of a negation in `PolynomialAffine K`. -/
@[simp, grind =] theorem snd_neg (x : PolynomialAffine K) : (-x).snd = -x.snd := (rfl)

/-- First coordinate of a difference in `PolynomialAffine K`. -/
@[simp, grind =] theorem fst_sub (x y : PolynomialAffine K) : (x - y).fst = x.fst - y.fst := (rfl)

/-- Second coordinate of a difference in `PolynomialAffine K`. -/
@[simp, grind =] theorem snd_sub (x y : PolynomialAffine K) : (x - y).snd = x.snd - y.snd := (rfl)

/-- First coordinate of a scalar multiple in `PolynomialAffine K`. -/
@[simp, grind =] theorem fst_smul (c : K) (x : PolynomialAffine K) :
    (c • x).fst = c • x.fst := (rfl)

/-- Second coordinate of a scalar multiple in `PolynomialAffine K`. -/
@[simp, grind =] theorem snd_smul (c : K) (x : PolynomialAffine K) :
    (c • x).snd = c • x.snd := (rfl)

/-- Derivation action `(a, b) • p = -a • (X * derivative p) + b • derivative p`. -/
noncomputable def action (u : TauCeti.LieAlgebra.AffineLine K) (p : Polynomial K) :
    Polynomial K :=
  -u.1 • (Polynomial.X * Polynomial.derivative p) + u.2 • Polynomial.derivative p

/-- Explicit formula for `PolynomialAffine.action`. -/
theorem action_def (u : TauCeti.LieAlgebra.AffineLine K) (p : Polynomial K) :
    action u p = -u.1 • (Polynomial.X * Polynomial.derivative p) + u.2 • Polynomial.derivative p :=
  (rfl)

/-- Semidirect Lie bracket on `PolynomialAffine K`. -/
noncomputable instance instBracket : Bracket (PolynomialAffine K) (PolynomialAffine K) :=
  ⟨fun x y ↦ ⟨action x.snd y.fst - action y.snd x.fst, ⁅x.snd, y.snd⁆⟩⟩

/-- First coordinate of the Lie bracket on `PolynomialAffine K`. -/
@[simp, grind =]
theorem fst_lie (x y : PolynomialAffine K) :
    (⁅x, y⁆ : PolynomialAffine K).fst = action x.snd y.fst - action y.snd x.fst := (rfl)

/-- Second coordinate of the Lie bracket on `PolynomialAffine K`. -/
@[simp, grind =]
theorem snd_lie (x y : PolynomialAffine K) :
    (⁅x, y⁆ : PolynomialAffine K).snd = ⁅x.snd, y.snd⁆ := (rfl)

/-- Lie ring structure on `PolynomialAffine K`. -/
noncomputable instance instLieRing : LieRing (PolynomialAffine K) where
  add_lie x y z := ext (by ext n; simp [action_def, mul_add]; ring) (add_lie x.snd y.snd z.snd)
  lie_add x y z := ext (by ext n; simp [action_def, mul_add]; ring) (lie_add x.snd y.snd z.snd)
  lie_self x := ext (sub_self _) (lie_self x.snd)
  leibniz_lie x y z := ext
    (by ext n; simp [action_def, Polynomial.derivative_mul, mul_add, mul_sub]; ring)
    (leibniz_lie x.snd y.snd z.snd)

/-- `K`-Lie algebra structure on `PolynomialAffine K`. -/
noncomputable instance instLieAlgebra : LieAlgebra K (PolynomialAffine K) where
  lie_smul c x y := ext (by ext n; simp [action_def]; ring) (lie_smul c x.snd y.snd)

variable (K) in
/-- The distinguished constant-polynomial element `z = (1, 0)` of `PolynomialAffine K`. -/
noncomputable def constOne : PolynomialAffine K := ⟨1, 0⟩

variable (K) in
/-- Defining equation for `PolynomialAffine.constOne`. -/
theorem constOne_def : constOne K = ⟨1, 0⟩ := (rfl)

/-- First coordinate of `PolynomialAffine.constOne`. -/
@[simp, grind =] theorem fst_constOne : (constOne K).fst = 1 := (rfl)

/-- Second coordinate of `PolynomialAffine.constOne`. -/
@[simp, grind =] theorem snd_constOne : (constOne K).snd = 0 := (rfl)

variable (K) in
/-- Over any nontrivial commutative ring `K`, `constOne K = (1, 0)` is nonzero. -/
theorem constOne_ne_zero [Nontrivial K] : constOne K ≠ 0 := fun h ↦
  one_ne_zero (congrArg PolynomialAffine.fst h : (constOne K).fst = (0 : PolynomialAffine K).fst)
end CommRing
section Field
variable (K : Type u) [Field K]
/-- Over any field `K`, `ι K (constOne K) ≠ 0` in the universal enveloping algebra. -/
theorem ι_constOne_ne_zero : UniversalEnvelopingAlgebra.ι K (constOne K) ≠ 0 := fun h ↦
  constOne_ne_zero K (TauCeti.UniversalEnvelopingAlgebra.ι_injective K (PolynomialAffine K)
    (h.trans (map_zero _).symm))

/-- Over a characteristic-zero field `K`, every finite-dimensional representation of
`PolynomialAffine K` annihilates `constOne K`. -/
theorem apply_constOne_eq_zero_of_finiteDimensional [CharZero K]
    {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : PolynomialAffine K →ₗ⁅K⁆ Module.End K V) : ρ (constOne K) = 0 := by
  have had (p : Polynomial K) (k : ℕ) :
      (ad K (PolynomialAffine K)
        (⟨0, TauCeti.LieAlgebra.AffineLine.translation K⟩ : PolynomialAffine K) ^ k)
        (⟨p, 0⟩ : PolynomialAffine K) =
        (⟨(Polynomial.derivative ^ k) p, 0⟩ : PolynomialAffine K) := by
    induction k with
    | zero => apply PolynomialAffine.ext <;> simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, ad_apply, ih, pow_succ', mul_apply_eq_comp]
        exact PolynomialAffine.ext (by simp [action_def]) (by ext <;> simp)
  let h_elem : PolynomialAffine K := ⟨0, TauCeti.LieAlgebra.AffineLine.dilation K⟩
  let y_elem : PolynomialAffine K := ⟨0, TauCeti.LieAlgebra.AffineLine.translation K⟩
  have hlie : ⁅h_elem, y_elem⁆ = (1 : K) • y_elem :=
    PolynomialAffine.ext (by simp [h_elem, y_elem, action_def]) (by simp [h_elem, y_elem])
  obtain ⟨m, hm⟩ := ad_nilpotent_of_nilpotent (R := K)
    (TauCeti.isNilpotent_apply_of_lie_eq_smul (ρ := ρ) one_ne_zero hlie)
  let w : PolynomialAffine K := ⟨(m.factorial : K)⁻¹ • (Polynomial.X : Polynomial K) ^ m, 0⟩
  have hw : (ad K (PolynomialAffine K) y_elem ^ m) w = constOne K := by
    rw [had ((m.factorial : K)⁻¹ • (Polynomial.X : Polynomial K) ^ m) m]
    refine PolynomialAffine.ext ?_ rfl
    change (Polynomial.derivative ^ m)
        ((m.factorial : K)⁻¹ • (Polynomial.X : Polynomial K) ^ m) = 1
    have hmf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [LinearMap.map_smul, pow_apply_eq_iterate, Polynomial.iterate_derivative_X_pow_eq_smul,
      Nat.descFactorial_self, Nat.sub_self, pow_zero, smul_smul, inv_mul_cancel₀ hmf, one_smul]
  rw [← hw, show ρ ((ad K (PolynomialAffine K) y_elem ^ m) w) =
    (ad K (Module.End K V) (ρ y_elem) ^ m) (ρ w) by simp, hm, LinearMap.zero_apply]

/-- Over a characteristic-zero field `K`, `ι K (constOne K)` lies in `cofiniteResidualIdeal`. -/
theorem ι_constOne_mem_cofiniteResidualIdeal [CharZero K] :
    UniversalEnvelopingAlgebra.ι K (constOne K) ∈
      Algebra.cofiniteResidualIdeal K (UniversalEnvelopingAlgebra K (PolynomialAffine K)) := by
  by_contra hnot
  obtain ⟨V, _, _, _, σ, hσ⟩ :=
    (UniversalEnvelopingAlgebra.notMem_cofiniteResidualIdeal_iff_exists_representation K
      (PolynomialAffine K) (UniversalEnvelopingAlgebra.ι K (constOne K))).mp hnot
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hσ
  exact hσ (apply_constOne_eq_zero_of_finiteDimensional K σ)

/-- **Infinite-dimensional failure of Harish-Chandra's theorem** in characteristic zero. -/
theorem not_isResiduallyFiniteDim_universalEnvelopingAlgebra [CharZero K] :
    ¬ Algebra.IsResiduallyFiniteDim K (UniversalEnvelopingAlgebra K (PolynomialAffine K)) := by
  intro hres; have hmem := ι_constOne_mem_cofiniteResidualIdeal K
  rw [Algebra.IsResiduallyFiniteDim.cofiniteResidualIdeal_eq_bot, Submodule.mem_bot] at hmem
  exact ι_constOne_ne_zero K hmem

/-- **Infinite-dimensional failure of Ado's theorem** in characteristic zero. -/
theorem not_exists_injective_finiteDimensional_representation [CharZero K] :
    ¬ ∃ (V : Type v) (_ : AddCommGroup V) (_ : Module K V) (_ : FiniteDimensional K V)
      (ρ : PolynomialAffine K →ₗ⁅K⁆ Module.End K V), Function.Injective ρ := by
  rintro ⟨V, _, _, _, ρ, hρ⟩
  exact constOne_ne_zero K <| hρ <|
    (apply_constOne_eq_zero_of_finiteDimensional K ρ).trans (map_zero ρ).symm
end Field
end PolynomialAffine
end LieAlgebra
namespace Algebra
/-- Positive `[Nontrivial]` witness for `Algebra.IsResiduallyFiniteDim` over `ℚ`. -/
theorem exists_nontrivial_isResiduallyFiniteDim :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A), Nontrivial A ∧ IsResiduallyFiniteDim ℚ A :=
  ⟨UniversalEnvelopingAlgebra ℚ (TauCeti.LieAlgebra.AffineLine ℚ),
    inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Negative `[Nontrivial]` witness for `Algebra.IsResiduallyFiniteDim` over `ℚ`. -/
theorem exists_nontrivial_not_isResiduallyFiniteDim :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A), Nontrivial A ∧ ¬ IsResiduallyFiniteDim ℚ A :=
  ⟨UniversalEnvelopingAlgebra ℚ (LieAlgebra.PolynomialAffine ℚ),
    inferInstance, inferInstance, inferInstance,
    LieAlgebra.PolynomialAffine.not_isResiduallyFiniteDim_universalEnvelopingAlgebra ℚ⟩
end Algebra
