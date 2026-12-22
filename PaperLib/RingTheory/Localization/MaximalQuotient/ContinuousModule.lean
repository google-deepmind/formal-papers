module

public import PaperLib.Algebra.Module.BaerInjective

import TauCeti.Algebra.Module.Injective.Basic
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Continuous and Quasi-Continuous Modules and the Mohamed–Müller Theorem

This module develops Mohamed and Müller's hierarchy of generalizations of injectivity for modules
over an arbitrary associative ring (or semiring where subtraction is not needed):

1. **Conditions $(C_2)$ and $(C_3)$, continuous modules, and quasi-continuous modules**:
   - `Module.HasC2`: every submodule isomorphic to a direct summand is a direct summand;
   - `Module.HasC3`: the sum of any two disjoint direct summands is a direct summand;
   - `Module.IsContinuousModule`: extending (`CS`, condition $(C_1)$) together with $(C_2)$;
   - `Module.IsQuasiContinuous`: extending (`CS`, condition $(C_1)$) together with $(C_3)$.
2. **Equivalence invariance, the implication hierarchy, and direct-summand permanence**:
   - invariance of `Module.HasC2`, `Module.HasC3`, `Module.IsContinuousModule`, and
     `Module.IsQuasiContinuous` across `R`-linear equivalences;
   - `Module.HasC2.hasC3` (`(C₂) → (C₃)` over a ring), yielding the strict hierarchy
     `Module.Injective → Module.IsQuasiInjective → Module.IsContinuousModule →
      Module.IsQuasiContinuous → Module.IsExtending`;
   - inheritance of `Module.HasC2`, `Module.HasC3`, `Module.IsContinuousModule`, and
     `Module.IsQuasiContinuous` by direct summands (`IsCompl`).
3. **Mohamed–Müller's idempotent-invariance characterization**:
   `Module.isQuasiContinuous_iff_forall_isIdempotentElem_mapsTo` proves that for any injective
   envelope `f : M →ₗ[R] E`, `M` is quasi-continuous if and only if `LinearMap.range f` is invariant
   under every idempotent endomorphism `e : Module.End R E` (contrasting with the Johnson–Wong
   characterization of quasi-injective modules via invariance under *all* endomorphisms of `E`).
4. **Concrete separating witnesses over `ℤ`**:
   - `ZMod 4` is continuous over `ℤ` (`Module.isContinuousModule_int_zmod_four`) without being
     injective;
   - `ℤ` is quasi-continuous (`Module.isQuasiContinuous_int_int`) but not continuous
     (`Module.not_isContinuousModule_int_int`);
   - `ℤ × ℤ` fails $(C_3)$ (`Module.not_hasC3_int_prod_int`) and hence is not quasi-continuous
     (`Module.not_isQuasiContinuous_int_prod_int`);
   - the countable-rank free `ℤ`-module `ℕ →₀ ℤ` is not extending
     (`Module.not_isExtending_finsupp_nat_int`).

## Main declarations

- `Module.HasC2`, `Module.HasC3`, `Module.IsContinuousModule`, `Module.IsQuasiContinuous`.
- `LinearEquiv.hasC2_iff`, `LinearEquiv.hasC3_iff`, `LinearEquiv.isContinuousModule_iff`,
  `LinearEquiv.isQuasiContinuous_iff`.
- `Module.HasC2.hasC3`, `Module.IsContinuousModule.instIsQuasiContinuous`,
  `Module.IsQuasiInjective.instIsContinuousModule`, `Module.Injective.instIsContinuousModule`,
  `Module.Injective.instIsQuasiContinuous`.
- `Module.HasC2.of_isCompl`, `Module.HasC3.of_isCompl`,
  `Module.IsContinuousModule.of_isCompl`, `Module.IsQuasiContinuous.of_isCompl`.
- `Module.isQuasiContinuous_iff_forall_isIdempotentElem_mapsTo`.
- `Module.isContinuousModule_int_zmod_four`, `Module.isQuasiContinuous_int_int`,
  `Module.not_hasC2_int_int`, `Module.not_isContinuousModule_int_int`,
  `Module.not_hasC3_int_prod_int`, `Module.not_isQuasiContinuous_int_prod_int`,
  `Module.not_isExtending_finsupp_nat_int`.

## Formalization notes

None.

## References

* Gangyong Lee, *The rational hull of modules*, arXiv:2309.12621 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Conditions $(C_2)$, $(C_3)$, continuous modules, and quasi-continuous modules -/

section ContinuousDefs
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

variable (R M) in
/-- A left `R`-module `M` satisfies Mohamed and Müller's condition $(C_2)$ if every submodule `N`
of `M` that is `R`-linearly isomorphic to a direct summand `D` of `M` is itself a direct summand of
`M`. -/
@[expose] def Module.HasC2 : Prop :=
  ∀ D N : Submodule R M,
    (∃ K : Submodule R M, IsCompl D K) → Nonempty (D ≃ₗ[R] N) →
      ∃ L : Submodule R M, IsCompl N L

variable (R M) in
/-- Definitional expansion of `Module.HasC2`. -/
theorem Module.hasC2_def :
    Module.HasC2 R M =
      (∀ D N : Submodule R M,
        (∃ K : Submodule R M, IsCompl D K) → Nonempty (D ≃ₗ[R] N) →
          ∃ L : Submodule R M, IsCompl N L) := rfl

/-- Characterization of `Module.HasC2` via direct-summand complements. -/
@[grind =]
theorem Module.hasC2_iff :
    Module.HasC2 R M ↔
      ∀ D N : Submodule R M,
        (∃ K : Submodule R M, IsCompl D K) → Nonempty (D ≃ₗ[R] N) →
          ∃ L : Submodule R M, IsCompl N L := Iff.rfl

variable (R M) in
/-- A left `R`-module `M` satisfies Mohamed and Müller's condition $(C_3)$ if for any two disjoint
direct summands `D₁` and `D₂` of `M`, their sum `D₁ ⊔ D₂` is also a direct summand of `M`. -/
@[expose] def Module.HasC3 : Prop :=
  ∀ D₁ D₂ : Submodule R M,
    (∃ K₁ : Submodule R M, IsCompl D₁ K₁) → (∃ K₂ : Submodule R M, IsCompl D₂ K₂) →
      Disjoint D₁ D₂ → ∃ L : Submodule R M, IsCompl (D₁ ⊔ D₂) L

variable (R M) in
/-- Definitional expansion of `Module.HasC3`. -/
theorem Module.hasC3_def :
    Module.HasC3 R M =
      (∀ D₁ D₂ : Submodule R M,
        (∃ K₁ : Submodule R M, IsCompl D₁ K₁) → (∃ K₂ : Submodule R M, IsCompl D₂ K₂) →
          Disjoint D₁ D₂ → ∃ L : Submodule R M, IsCompl (D₁ ⊔ D₂) L) := rfl

/-- Characterization of `Module.HasC3` via sums of disjoint direct summands. -/
@[grind =]
theorem Module.hasC3_iff :
    Module.HasC3 R M ↔
      ∀ D₁ D₂ : Submodule R M,
        (∃ K₁ : Submodule R M, IsCompl D₁ K₁) → (∃ K₂ : Submodule R M, IsCompl D₂ K₂) →
          Disjoint D₁ D₂ → ∃ L : Submodule R M, IsCompl (D₁ ⊔ D₂) L := Iff.rfl

variable (R M) in
/-- A left `R`-module `M` is **continuous** (Mohamed–Müller, generalizing Utumi's continuous rings)
if `M` is extending (`CS`, condition $(C_1)$) and satisfies condition $(C_2)$. -/
class Module.IsContinuousModule : Prop extends Module.IsExtending R M where
  /-- Every submodule of `M` isomorphic to a direct summand of `M` is a direct summand of `M`. -/
  hasC2 : Module.HasC2 R M

/-- Characterization of `Module.IsContinuousModule` as `Module.IsExtending` together with
`Module.HasC2`. -/
@[grind =]
theorem Module.isContinuousModule_iff :
    Module.IsContinuousModule R M ↔ Module.IsExtending R M ∧ Module.HasC2 R M :=
  ⟨fun h ↦ ⟨h.toIsExtending, h.hasC2⟩, fun ⟨h₁, h₂⟩ ↦ { toIsExtending := h₁, hasC2 := h₂ }⟩

variable (R M) in
/-- Definitional expansion of `Module.IsContinuousModule`. -/
theorem Module.isContinuousModule_def :
    Module.IsContinuousModule R M = (Module.IsExtending R M ∧ Module.HasC2 R M) :=
  propext Module.isContinuousModule_iff

variable (R M) in
/-- A left `R`-module `M` is **quasi-continuous** (Jeremy; Mohamed–Müller) if `M` is extending
(`CS`, condition $(C_1)$) and satisfies condition $(C_3)$. -/
class Module.IsQuasiContinuous : Prop extends Module.IsExtending R M where
  /-- The sum of any two disjoint direct summands of `M` is a direct summand of `M`. -/
  hasC3 : Module.HasC3 R M

/-- Characterization of `Module.IsQuasiContinuous` as `Module.IsExtending` together with
`Module.HasC3`. -/
@[grind =]
theorem Module.isQuasiContinuous_iff :
    Module.IsQuasiContinuous R M ↔ Module.IsExtending R M ∧ Module.HasC3 R M :=
  ⟨fun h ↦ ⟨h.toIsExtending, h.hasC3⟩, fun ⟨h₁, h₂⟩ ↦ { toIsExtending := h₁, hasC3 := h₂ }⟩

variable (R M) in
/-- Definitional expansion of `Module.IsQuasiContinuous`. -/
theorem Module.isQuasiContinuous_def :
    Module.IsQuasiContinuous R M = (Module.IsExtending R M ∧ Module.HasC3 R M) :=
  propext Module.isQuasiContinuous_iff

end ContinuousDefs

/-! ### 2. Equivalence invariance, implication hierarchy, and direct-summand permanence -/

section ContinuousEquiv
variable {R M M₂ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M₂] [Module R M₂]

/-- Condition $(C_2)$ is preserved across `R`-linear equivalences. -/
theorem Module.HasC2.of_linearEquiv (h : Module.HasC2 R M) (e : M ≃ₗ[R] M₂) :
    Module.HasC2 R M₂ := by
  rw [Module.hasC2_iff] at h ⊢
  intro D₂ N₂ ⟨K₂, hDK₂⟩ ⟨f⟩
  let Φ := Submodule.orderIsoMapComap e
  have hDK : IsCompl (Φ.symm D₂) (Φ.symm K₂) := Φ.symm.isCompl_iff.mp hDK₂
  let eD : Φ.symm D₂ ≃ₗ[R] D₂ :=
    (LinearEquiv.ofEq _ _ (Submodule.map_equiv_eq_comap_symm e.symm D₂).symm).trans
      (D₂.equivMapOfInjective e.symm.toLinearMap e.symm.injective).symm
  let eN : N₂ ≃ₗ[R] Φ.symm N₂ :=
    (N₂.equivMapOfInjective e.symm.toLinearMap e.symm.injective).trans
      (LinearEquiv.ofEq _ _ (Submodule.map_equiv_eq_comap_symm e.symm N₂))
  obtain ⟨L, hNL⟩ := h (Φ.symm D₂) (Φ.symm N₂) ⟨Φ.symm K₂, hDK⟩ ⟨eD ≪≫ₗ f ≪≫ₗ eN⟩
  have hmap := Φ.isCompl_iff.mp hNL
  rw [Φ.apply_symm_apply] at hmap
  exact ⟨Φ L, hmap⟩

/-- An `R`-linear equivalence preserves and reflects `Module.HasC2`. -/
theorem LinearEquiv.hasC2_iff (e : M ≃ₗ[R] M₂) :
    Module.HasC2 R M ↔ Module.HasC2 R M₂ :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Condition $(C_3)$ is preserved across `R`-linear equivalences. -/
theorem Module.HasC3.of_linearEquiv (h : Module.HasC3 R M) (e : M ≃ₗ[R] M₂) :
    Module.HasC3 R M₂ := by
  rw [Module.hasC3_iff] at h ⊢
  intro D₁ D₂ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ hdisj
  let Φ := Submodule.orderIsoMapComap e
  have hdisj' : Disjoint (Φ.symm D₁) (Φ.symm D₂) := by
    rw [disjoint_iff, ← map_inf, hdisj.eq_bot, map_bot]
  obtain ⟨L, hL⟩ := h (Φ.symm D₁) (Φ.symm D₂) ⟨Φ.symm K₁, Φ.symm.isCompl_iff.mp h₁⟩
    ⟨Φ.symm K₂, Φ.symm.isCompl_iff.mp h₂⟩ hdisj'
  refine ⟨Φ L, ?_⟩
  have hmap := Φ.isCompl_iff.mp hL
  rwa [map_sup, Φ.apply_symm_apply, Φ.apply_symm_apply] at hmap

/-- An `R`-linear equivalence preserves and reflects `Module.HasC3`. -/
theorem LinearEquiv.hasC3_iff (e : M ≃ₗ[R] M₂) :
    Module.HasC3 R M ↔ Module.HasC3 R M₂ :=
  ⟨fun h ↦ h.of_linearEquiv e, fun h ↦ h.of_linearEquiv e.symm⟩

/-- Continuous modules are preserved across `R`-linear equivalences. -/
theorem Module.IsContinuousModule.of_linearEquiv [Module.IsContinuousModule R M]
    (e : M ≃ₗ[R] M₂) : Module.IsContinuousModule R M₂ where
  toIsExtending := Module.IsExtending.of_linearEquiv e
  hasC2 := (Module.IsContinuousModule.hasC2 (R := R) (M := M)).of_linearEquiv e

/-- An `R`-linear equivalence preserves and reflects `Module.IsContinuousModule`. -/
theorem LinearEquiv.isContinuousModule_iff (e : M ≃ₗ[R] M₂) :
    Module.IsContinuousModule R M ↔ Module.IsContinuousModule R M₂ :=
  ⟨fun _ ↦ Module.IsContinuousModule.of_linearEquiv e,
    fun _ ↦ Module.IsContinuousModule.of_linearEquiv e.symm⟩

/-- Quasi-continuous modules are preserved across `R`-linear equivalences. -/
theorem Module.IsQuasiContinuous.of_linearEquiv [Module.IsQuasiContinuous R M]
    (e : M ≃ₗ[R] M₂) : Module.IsQuasiContinuous R M₂ where
  toIsExtending := Module.IsExtending.of_linearEquiv e
  hasC3 := (Module.IsQuasiContinuous.hasC3 (R := R) (M := M)).of_linearEquiv e

/-- An `R`-linear equivalence preserves and reflects `Module.IsQuasiContinuous`. -/
theorem LinearEquiv.isQuasiContinuous_iff (e : M ≃ₗ[R] M₂) :
    Module.IsQuasiContinuous R M ↔ Module.IsQuasiContinuous R M₂ :=
  ⟨fun _ ↦ Module.IsQuasiContinuous.of_linearEquiv e,
    fun _ ↦ Module.IsQuasiContinuous.of_linearEquiv e.symm⟩

end ContinuousEquiv

section HierarchyAndSummands
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Over a ring `R`, Mohamed and Müller's condition $(C_2)$ implies condition $(C_3)$. -/
theorem Module.HasC2.hasC3 (h : Module.HasC2 R M) : Module.HasC3 R M := by
  rw [Module.hasC2_iff] at h
  rw [Module.hasC3_iff]
  intro D₁ D₂ ⟨K₁, hDK₁⟩ ⟨K₂, hDK₂⟩ hdisj
  let π : M →ₗ[R] K₁ := K₁.projectionOnto D₁ hDK₁.symm
  let p : M →ₗ[R] M := K₁.subtype ∘ₗ π
  have hsub_mem : ∀ x : M, x - p x ∈ D₁ := fun x ↦ by
    simpa [p, π, Submodule.coe_projectionOnto_apply] using Submodule.sub_projection_mem hDK₁.symm x
  have hp_inj : Function.Injective (p ∘ₗ D₂.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hπx : π x.val = 0 := K₁.injective_subtype hx
    have hxD₁ : x.val ∈ D₁ := by
      have hmem : x.val ∈ LinearMap.ker π := hπx
      rwa [Submodule.ker_projectionOnto] at hmem
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x.val hxD₁ x.property)
  set N' : Submodule R M := LinearMap.range (p ∘ₗ D₂.subtype)
  have hN'K₁ : N' ≤ K₁ := by
    rintro _ ⟨x, rfl⟩; exact (π x.val).property
  obtain ⟨W, hNW⟩ := h D₂ N' ⟨K₂, hDK₂⟩ ⟨LinearEquiv.ofInjective (p ∘ₗ D₂.subtype) hp_inj⟩
  have hsup_eq : D₁ ⊔ N' = D₁ ⊔ D₂ := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rintro _ ⟨x, rfl⟩
      have heq : p x.val = -(x.val - p x.val) + x.val := by abel
      exact heq ▸ add_mem (Submodule.mem_sup_left (neg_mem (hsub_mem x.val)))
        (Submodule.mem_sup_right x.property)
    · intro x hx
      have heq : x = (x - p x) + p x := by abel
      exact heq ▸ add_mem (Submodule.mem_sup_left (hsub_mem x))
        (Submodule.mem_sup_right ⟨⟨x, hx⟩, rfl⟩)
  refine ⟨K₁ ⊓ W, hsup_eq ▸ ⟨Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ ?_, ?_⟩⟩
  · obtain ⟨d₁, hd₁, n', hn', rfl⟩ := Submodule.mem_sup.mp hz₁
    have hd₁K₁ : d₁ ∈ K₁ := by
      have heq : d₁ = (d₁ + n') - n' := by abel
      exact heq ▸ sub_mem hz₂.1 (hN'K₁ hn')
    have hd₁0 : d₁ = 0 := Submodule.disjoint_def.mp hDK₁.disjoint d₁ hd₁ hd₁K₁
    rw [hd₁0, zero_add] at hz₂ ⊢
    exact Submodule.disjoint_def.mp hNW.disjoint n' hn' hz₂.2
  · rw [codisjoint_iff_le_sup]
    intro m _
    obtain ⟨d₁, hd₁, k₁, hk₁, rfl⟩ := Submodule.mem_sup.mp
      (hDK₁.sup_eq_top ▸ Submodule.mem_top : m ∈ D₁ ⊔ K₁)
    obtain ⟨n', hn', w, hw, rfl⟩ := Submodule.mem_sup.mp
      (hNW.sup_eq_top ▸ Submodule.mem_top : k₁ ∈ N' ⊔ W)
    have hwK₁ : w ∈ K₁ := by
      have heq : w = (n' + w) - n' := by abel
      exact heq ▸ sub_mem hk₁ (hN'K₁ hn')
    rw [← add_assoc]
    exact Submodule.mem_sup.mpr ⟨d₁ + n',
      add_mem (Submodule.mem_sup_left hd₁) (Submodule.mem_sup_right hn'),
      w, ⟨hwK₁, hw⟩, rfl⟩

namespace Module.IsContinuousModule

/-- Over a ring `R`, every continuous left `R`-module is quasi-continuous. -/
instance instIsQuasiContinuous [Module.IsContinuousModule R M] :
    Module.IsQuasiContinuous R M where
  hasC3 := (Module.IsContinuousModule.hasC2 (R := R) (M := M)).hasC3

end Module.IsContinuousModule

namespace Module.Injective

/-- Every injective left `R`-module is a continuous module. -/
instance instIsContinuousModule [Module.Injective R M] :
    Module.IsContinuousModule R M where
  hasC2 := by
    rw [Module.hasC2_iff]
    intro D N ⟨K, hDK⟩ ⟨e⟩
    obtain ⟨h, hh⟩ := Module.Injective.out N.subtype N.injective_subtype
      (D.subtype ∘ₗ e.symm.toLinearMap)
    let r : M →ₗ[R] N := e.toLinearMap ∘ₗ D.projectionOnto K hDK ∘ₗ h
    refine ⟨LinearMap.ker r, LinearMap.isCompl_of_proj fun n ↦ ?_⟩
    change e (D.projectionOnto K hDK (h (N.subtype n))) = n
    rw [hh n]
    change e (D.projectionOnto K hDK (D.subtype (e.symm n))) = n
    rw [Submodule.coe_subtype, Submodule.projectionOnto_apply_left hDK, e.apply_symm_apply]

/-- Every injective left `R`-module is a quasi-continuous module. -/
instance instIsQuasiContinuous [Module.Injective R M] :
    Module.IsQuasiContinuous R M := inferInstance

end Module.Injective

private lemma isCompl_map_subtype_of_isCompl {D K : Submodule R M} (hDK : IsCompl D K)
    {A B : Submodule R D} (hAB : IsCompl A B) :
    IsCompl (A.map D.subtype) (B.map D.subtype ⊔ K) := by
  refine ⟨Submodule.disjoint_def.mpr fun x hxA hxBK ↦ ?_, ?_⟩
  · obtain ⟨a, haA, rfl⟩ := Submodule.mem_map.mp hxA
    obtain ⟨b', hb', k, hkK, hbk⟩ := Submodule.mem_sup.mp hxBK
    obtain ⟨b, hbB, rfl⟩ := Submodule.mem_map.mp hb'
    have hk0 : k = 0 := Submodule.disjoint_def.mp hDK.disjoint k
      ((eq_sub_of_add_eq' hbk) ▸ sub_mem a.property b.property) hkK
    rw [hk0, add_zero] at hbk
    have hab : a = b := D.injective_subtype hbk.symm
    have ha0 : a = 0 := Submodule.disjoint_def.mp hAB.disjoint a haA (hab ▸ hbB)
    simp [ha0]
  · rw [codisjoint_iff_le_sup]
    intro m _
    obtain ⟨d, hdD, k, hkK, rfl⟩ := Submodule.mem_sup.mp
      (hDK.sup_eq_top ▸ Submodule.mem_top : m ∈ D ⊔ K)
    obtain ⟨a, haA, b, hbB, hab⟩ := Submodule.mem_sup.mp
      (hAB.sup_eq_top ▸ Submodule.mem_top : (⟨d, hdD⟩ : D) ∈ A ⊔ B)
    have hd_eq : d = D.subtype a + D.subtype b := (congrArg Subtype.val hab).symm
    rw [hd_eq, add_assoc]
    exact Submodule.mem_sup.mpr ⟨D.subtype a, Submodule.mem_map_of_mem haA,
      D.subtype b + k, add_mem (Submodule.mem_sup_left (Submodule.mem_map_of_mem hbB))
        (Submodule.mem_sup_right hkK), rfl⟩

private lemma exists_isCompl_of_isCompl_map_subtype {D : Submodule R M} {N : Submodule R D}
    {L : Submodule R M} (hNL : IsCompl (N.map D.subtype) L) :
    ∃ C : Submodule R D, IsCompl N C := by
  let eN : N ≃ₗ[R] N.map D.subtype := N.equivMapOfInjective D.subtype D.injective_subtype
  let p : D →ₗ[R] N := eN.symm.toLinearMap ∘ₗ (N.map D.subtype).projectionOnto L hNL ∘ₗ D.subtype
  refine ⟨LinearMap.ker p, LinearMap.isCompl_of_proj fun x ↦ ?_⟩
  change eN.symm (((N.map D.subtype).projectionOnto L hNL) (D.subtype (N.subtype x))) = x
  rw [Submodule.projectionOnto_apply_of_mem_left hNL ⟨N.subtype x, x.property, rfl⟩]
  exact eN.symm_apply_apply x

/-- Over a ring `R`, every direct summand of a module satisfying $(C_2)$ also satisfies $(C_2)$. -/
theorem Module.HasC2.of_isCompl (hM : Module.HasC2 R M) {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.HasC2 R D := by
  rw [Module.hasC2_iff] at hM ⊢
  intro A N ⟨B, hAB⟩ ⟨e⟩
  let eA : A ≃ₗ[R] A.map D.subtype := A.equivMapOfInjective D.subtype D.injective_subtype
  let eN : N ≃ₗ[R] N.map D.subtype := N.equivMapOfInjective D.subtype D.injective_subtype
  obtain ⟨L, hNL⟩ := hM (A.map D.subtype) (N.map D.subtype)
    ⟨B.map D.subtype ⊔ K, isCompl_map_subtype_of_isCompl hDK hAB⟩ ⟨eA.symm ≪≫ₗ e ≪≫ₗ eN⟩
  exact exists_isCompl_of_isCompl_map_subtype hNL

/-- Over a ring `R`, every direct summand of a module satisfying $(C_3)$ also satisfies $(C_3)$. -/
theorem Module.HasC3.of_isCompl (hM : Module.HasC3 R M) {D K : Submodule R M}
    (hDK : IsCompl D K) : Module.HasC3 R D := by
  rw [Module.hasC3_iff] at hM ⊢
  intro A₁ A₂ ⟨B₁, h₁⟩ ⟨B₂, h₂⟩ hdisj
  have hdisj' : Disjoint (A₁.map D.subtype) (A₂.map D.subtype) := by
    refine Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_
    obtain ⟨a₁, ha₁, rfl⟩ := Submodule.mem_map.mp hx₁
    obtain ⟨a₂, ha₂, ha₁₂⟩ := Submodule.mem_map.mp hx₂
    have heq : a₁ = a₂ := D.injective_subtype ha₁₂.symm
    have ha0 : a₁ = 0 := Submodule.disjoint_def.mp hdisj a₁ ha₁ (heq ▸ ha₂)
    simp [ha0]
  obtain ⟨L, hL⟩ := hM (A₁.map D.subtype) (A₂.map D.subtype)
    ⟨B₁.map D.subtype ⊔ K, isCompl_map_subtype_of_isCompl hDK h₁⟩
    ⟨B₂.map D.subtype ⊔ K, isCompl_map_subtype_of_isCompl hDK h₂⟩ hdisj'
  rw [← Submodule.map_sup] at hL
  exact exists_isCompl_of_isCompl_map_subtype hL

/-- Over a ring `R`, every direct summand of a continuous left `R`-module is continuous. -/
theorem Module.IsContinuousModule.of_isCompl [Module.IsContinuousModule R M]
    {D K : Submodule R M} (hDK : IsCompl D K) : Module.IsContinuousModule R D where
  toIsExtending := Module.IsExtending.of_isCompl hDK
  hasC2 := (Module.IsContinuousModule.hasC2 (R := R) (M := M)).of_isCompl hDK

/-- Over a ring `R`, every direct summand of a quasi-continuous left `R`-module is
quasi-continuous. -/
theorem Module.IsQuasiContinuous.of_isCompl [Module.IsQuasiContinuous R M]
    {D K : Submodule R M} (hDK : IsCompl D K) : Module.IsQuasiContinuous R D where
  toIsExtending := Module.IsExtending.of_isCompl hDK
  hasC3 := (Module.IsQuasiContinuous.hasC3 (R := R) (M := M)).of_isCompl hDK

end HierarchyAndSummands

section QuasiInjectiveContinuous
universe u
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]

namespace Module.IsQuasiInjective

/-- Every quasi-injective left `R`-module is a continuous module. -/
instance instIsContinuousModule [Module.IsQuasiInjective R M] :
    Module.IsContinuousModule R M where
  hasC2 := by
    rw [Module.hasC2_iff]
    intro D N ⟨K, hDK⟩ ⟨e⟩
    obtain ⟨h, hh⟩ := (LinearMap.isRelInjective_iff _ _).mp
      (Module.IsQuasiInjective.isRelInjective_subtype N) (D.subtype ∘ₗ e.symm.toLinearMap)
    let r : M →ₗ[R] N := e.toLinearMap ∘ₗ D.projectionOnto K hDK ∘ₗ h
    refine ⟨LinearMap.ker r, LinearMap.isCompl_of_proj fun n ↦ ?_⟩
    have hhn : h (N.subtype n) = D.subtype (e.symm n) := LinearMap.congr_fun hh n
    change e (D.projectionOnto K hDK (h (N.subtype n))) = n
    rw [hhn, Submodule.coe_subtype, Submodule.projectionOnto_apply_left hDK, e.apply_symm_apply]

end Module.IsQuasiInjective

end QuasiInjectiveContinuous

/-! ### 3. Mohamed–Müller's idempotent-invariance theorem -/

section MohamedMuller
universe u v w
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
  {E : Type w} [AddCommGroup E] [Module R E]

private lemma isIdempotentElem_apply {e : Module.End R E} (he : IsIdempotentElem e) (x : E) :
    e (e x) = e x :=
  LinearMap.congr_fun he x

private lemma apply_eq_self_of_mem_range_of_isIdempotentElem {e : Module.End R E}
    (he : IsIdempotentElem e) {x : E} (hx : x ∈ LinearMap.range e) : e x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact isIdempotentElem_apply he y

private lemma isCompl_comap_range_ker_of_isIdempotentElem {N : Submodule R E} {e : Module.End R E}
    (he : IsIdempotentElem e) (hN : ∀ x ∈ N, e x ∈ N) :
    IsCompl ((LinearMap.range e).comap N.subtype) ((LinearMap.ker e).comap N.subtype) := by
  refine ⟨Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ Subtype.ext ?_, ?_⟩
  · have h₁ : e z.val = z.val := apply_eq_self_of_mem_range_of_isIdempotentElem he hz₁
    have h₂ : e z.val = 0 := hz₂
    exact h₁.symm.trans h₂
  · rw [codisjoint_iff_le_sup]
    intro z _
    let z₁ : N := ⟨e z.val, hN z.val z.property⟩
    let z₂ : N := ⟨z.val - e z.val, sub_mem z.property (hN z.val z.property)⟩
    have hz₁ : z₁ ∈ (LinearMap.range e).comap N.subtype := ⟨z.val, rfl⟩
    have hz₂ : z₂ ∈ (LinearMap.ker e).comap N.subtype := by
      change e (z.val - e z.val) = 0
      rw [map_sub, isIdempotentElem_apply he z.val, sub_self]
    exact Submodule.mem_sup.mpr ⟨z₁, hz₁, z₂, hz₂, Subtype.ext (add_sub_cancel (e z.val) z.val)⟩

private lemma isEssential_comap_preimage_of_isEssential_map {N E₁ : Submodule R E}
    {L : Submodule R N} (hess : TauCeti.IsEssential ((L.map N.subtype).comap E₁.subtype)) :
    TauCeti.IsEssential (L.comap (E₁.comap N.subtype).subtype) := by
  rw [TauCeti.isEssential_comap_subtype_iff] at hess ⊢
  intro b hbE₁ hb0
  have hb0' : (b : E) ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  obtain ⟨r, ⟨x, hxL, hrx⟩, hr0⟩ := hess (b : E) hbE₁ hb0'
  have hx_eq : r • b = x := N.injective_subtype hrx.symm
  exact ⟨r, hx_eq ▸ hxL, fun h ↦ hr0 (by simpa using congrArg Subtype.val h)⟩

private lemma exists_retraction_of_injective_submodule
    {P : Submodule R E} (hP : Module.Injective R P) :
    ∃ ρ : E →ₗ[R] P, ∀ p : P, ρ (P.subtype p) = p :=
  hP.out P.subtype P.injective_subtype LinearMap.id

private lemma injective_prod {M₁ M₂ : Type w} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (h₁ : Module.Injective R M₁) (h₂ : Module.Injective R M₂) :
    Module.Injective R (M₁ × M₂) where
  out X Y _ _ _ _ i hi g := by
    obtain ⟨f₁, hf₁⟩ := h₁.out i hi (LinearMap.fst R M₁ M₂ ∘ₗ g)
    obtain ⟨f₂, hf₂⟩ := h₂.out i hi (LinearMap.snd R M₁ M₂ ∘ₗ g)
    exact ⟨f₁.prod f₂, fun x ↦ Prod.ext (hf₁ x) (hf₂ x)⟩

private noncomputable def prodEquivSupOfDisjoint {E₁ E₂ : Submodule R E}
    (hdisj : Disjoint E₁ E₂) : (E₁ × E₂) ≃ₗ[R] ↥(E₁ ⊔ E₂) :=
  LinearEquiv.ofBijective
    (((E₁.subtype ∘ₗ LinearMap.fst R E₁ E₂) + (E₂.subtype ∘ₗ LinearMap.snd R E₁ E₂)).codRestrict
      (E₁ ⊔ E₂) fun x ↦
        add_mem (Submodule.mem_sup_left x.1.property) (Submodule.mem_sup_right x.2.property))
    ⟨fun ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h ↦ by
      have heq : (x₁ : E) + x₂ = y₁ + y₂ := congrArg Subtype.val h
      have hsub : (x₁ : E) - y₁ = y₂ - x₂ := by
        calc (x₁ : E) - y₁ = ((x₁ : E) + x₂) - y₁ - x₂ := by abel
          _ = (y₁ + y₂) - y₁ - x₂ := by rw [heq]
          _ = y₂ - x₂ := by abel
      have h0 : (x₁ : E) - y₁ = 0 := Submodule.disjoint_def.mp hdisj _
        (sub_mem x₁.property y₁.property) (hsub ▸ sub_mem y₂.property x₂.property)
      have hx : x₁ = y₁ := Subtype.ext (sub_eq_zero.mp h0)
      subst hx
      exact Prod.ext rfl (Subtype.ext (add_left_cancel heq)),
     fun ⟨z, hz⟩ ↦ by
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
      exact ⟨(⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩), rfl⟩⟩

private lemma exists_submodule_injective_and_isEssential [Module.Injective R E]
    (A : Submodule R E) :
    ∃ E₁ : Submodule R E, A ≤ E₁ ∧ Module.Injective R E₁ ∧
      TauCeti.IsEssential (A.comap E₁.subtype) := by
  obtain ⟨E₁, hAE₁, hE₁⟩ := A.subtype.exists_isInjectiveEnvelope_submodule A.injective_subtype
  have hAE₁' : A ≤ E₁ := by simpa [Submodule.range_subtype] using hAE₁
  have hrange : LinearMap.range (A.subtype.codRestrict E₁ fun x ↦ hAE₁ ⟨x, rfl⟩) =
      A.comap E₁.subtype := by
    ext ⟨y, hyE₁⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hyA ↦ ⟨⟨y, hyA⟩, rfl⟩⟩
    have hxy : (x : E) = y := congrArg Subtype.val hx
    exact hxy ▸ x.property
  exact ⟨E₁, hAE₁', hE₁.moduleInjective, hrange ▸ hE₁.isEssential_range⟩

private lemma exists_isCompl_and_map_eq_inf_range_of_isExtending {N : Submodule R E}
    [Module.IsExtending R N] (hessN : TauCeti.IsEssential N) {p : Module.End R E}
    (hp : IsIdempotentElem p) :
    ∃ B : Submodule R N, (∃ K : Submodule R N, IsCompl B K) ∧
      B.map N.subtype = N ⊓ LinearMap.range p := by
  set P₁ : Submodule R E := LinearMap.range p
  set P₂ : Submodule R E := LinearMap.ker p
  set A : Submodule R N := P₁.comap N.subtype
  have hA_map : A.map N.subtype = N ⊓ P₁ := by
    ext x
    simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_inf, A]
    exact ⟨fun ⟨y, hyP₁, hyx⟩ ↦ ⟨hyx ▸ y.property, hyx ▸ hyP₁⟩,
      fun ⟨hxN, hxP₁⟩ ↦ ⟨⟨x, hxN⟩, hxP₁, rfl⟩⟩
  obtain ⟨B, K, hBK, hAB, hessAB⟩ := Module.IsExtending.exists_isCompl_and_isEssential A
  set B' : Submodule R E := B.map N.subtype
  have hNP₁_le : N ⊓ P₁ ≤ B' := hA_map ▸ Submodule.map_mono hAB
  have hessB' : TauCeti.IsEssential ((N ⊓ P₁).comap B'.subtype) := by
    rw [TauCeti.isEssential_comap_subtype_iff]
    intro b' hb' hb'0
    obtain ⟨b, hbB, rfl⟩ := Submodule.mem_map.mp hb'
    have hb0 : b ≠ 0 := fun h ↦ hb'0 (by simp [h])
    obtain ⟨r, hrA, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessAB b hbB hb0
    exact ⟨r, hA_map ▸ Submodule.mem_map_of_mem hrA,
      fun h ↦ hr0 (N.injective_subtype (by simpa using h))⟩
  have hdisj_P₁₂ : Disjoint P₁ P₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
    have h₁ : p x = x := apply_eq_self_of_mem_range_of_isIdempotentElem hp hx₁
    exact h₁.symm.trans hx₂
  have hdisj_B'P₂ : Disjoint B' P₂ := Submodule.disjoint_def.mpr fun x hxB' hxP₂ ↦ by
    by_contra hx0
    obtain ⟨r, hrNP₁, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hessB' x hxB' hx0
    exact hr0 (Submodule.disjoint_def.mp hdisj_P₁₂ (r • x) hrNP₁.2 (P₂.smul_mem r hxP₂))
  have hess_NP₂ : TauCeti.IsEssential (N.comap P₂.subtype) := hessN.comap P₂.subtype
  have hB'_le : B' ≤ N ⊓ P₁ := by
    refine le_inf (Submodule.map_subtype_le N B) fun b hbB' ↦ ?_
    have hbN : b ∈ N := Submodule.map_subtype_le N B hbB'
    set y : E := b - p b
    have hyP₂ : y ∈ P₂ := by
      change p (b - p b) = 0
      rw [map_sub, isIdempotentElem_apply hp b, sub_self]
    have hy0 : y = 0 := by
      by_contra hy_ne
      obtain ⟨r, hrN, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess_NP₂ y hyP₂ hy_ne
      have hrpb_N : r • p b ∈ N := by
        have heq : r • p b = r • b - r • y := by simp [y, smul_sub]
        exact heq ▸ sub_mem (N.smul_mem r hbN) hrN
      have hrpb_B' : r • p b ∈ B' := hNP₁_le ⟨hrpb_N, ⟨r • b, map_smul p r b⟩⟩
      have hry_B' : r • y ∈ B' := by
        have heq : r • y = r • b - r • p b := by simp [y, smul_sub]
        exact heq ▸ sub_mem (B'.smul_mem r hbB') hrpb_B'
      exact hr0 (Submodule.disjoint_def.mp hdisj_B'P₂ (r • y) hry_B' (P₂.smul_mem r hyP₂))
    exact (sub_eq_zero.mp hy0) ▸ ⟨b, rfl⟩
  exact ⟨B, ⟨K, hBK⟩, le_antisymm hB'_le hNP₁_le⟩

/-- **Mohamed–Müller idempotent-invariance theorem**: for any injective envelope `f : M →ₗ[R] E`
(`TauCeti.IsInjectiveEnvelope f`), `M` is quasi-continuous if and only if `LinearMap.range f` is
invariant under every idempotent `R`-linear endomorphism `e : Module.End R E`. -/
theorem Module.isQuasiContinuous_iff_forall_isIdempotentElem_mapsTo
    {f : M →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.IsQuasiContinuous R M ↔
      ∀ e : Module.End R E, IsIdempotentElem e →
        ∀ x ∈ LinearMap.range f, e x ∈ LinearMap.range f := by
  set N : Submodule R E := LinearMap.range f
  rw [LinearEquiv.isQuasiContinuous_iff (LinearEquiv.ofInjective f hf.injective)]
  refine ⟨fun hQC e he ↦ ?_, fun hidem ↦ ?_⟩
  · set E₁ : Submodule R E := LinearMap.range e
    set E₂ : Submodule R E := LinearMap.ker e
    let e' : Module.End R E := LinearMap.id - e
    have he' : IsIdempotentElem e' := LinearMap.ext fun x ↦ by
      change e' (e' x) = e' x
      simp [e', isIdempotentElem_apply he x]
    have hrange_e' : LinearMap.range e' = E₂ := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, e', LinearMap.sub_apply,
        LinearMap.id_apply, E₂]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx0 ↦ ⟨x, by simp [hx0]⟩⟩
      rw [← hy, map_sub, isIdempotentElem_apply he y, sub_self]
    obtain ⟨B₁, hB₁_compl, hB₁_map⟩ :=
      exists_isCompl_and_map_eq_inf_range_of_isExtending hf.isEssential_range he
    obtain ⟨B₂, hB₂_compl, hB₂_map⟩ :=
      exists_isCompl_and_map_eq_inf_range_of_isExtending hf.isEssential_range he'
    rw [hrange_e'] at hB₂_map
    have hdisj_E₁₂ : Disjoint E₁ E₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦
      (apply_eq_self_of_mem_range_of_isIdempotentElem he hx₁).symm.trans hx₂
    have hdisj_B₁₂ : Disjoint B₁ B₂ := Submodule.disjoint_def.mpr fun z hz₁ hz₂ ↦ by
      have hz_mem₁ : (z : E) ∈ N ⊓ E₁ := hB₁_map ▸ Submodule.mem_map_of_mem hz₁
      have hz_mem₂ : (z : E) ∈ N ⊓ E₂ := hB₂_map ▸ Submodule.mem_map_of_mem hz₂
      exact Subtype.ext (Submodule.disjoint_def.mp hdisj_E₁₂ z.val hz_mem₁.2 hz_mem₂.2)
    obtain ⟨C, hBC⟩ := (Module.IsQuasiContinuous.hasC3 (R := R) (M := N)) B₁ B₂
      hB₁_compl hB₂_compl hdisj_B₁₂
    have hess_sum : TauCeti.IsEssential ((N ⊓ E₁) ⊔ (N ⊓ E₂)) := by
      rw [TauCeti.isEssential_iff_forall_exists_smul]
      have hess₁ := TauCeti.isEssential_comap_subtype_iff.mp (hf.isEssential_range.comap E₁.subtype)
      have hess₂ := TauCeti.isEssential_comap_subtype_iff.mp (hf.isEssential_range.comap E₂.subtype)
      intro x hx0
      set x₁ : E := e x
      set x₂ : E := x - e x
      have hx₁E₁ : x₁ ∈ E₁ := ⟨x, rfl⟩
      have hx₂E₂ : x₂ ∈ E₂ := by
        change e (x - e x) = 0; rw [map_sub, isIdempotentElem_apply he x, sub_self]
      have hx_sum : x = x₁ + x₂ := (add_sub_cancel (e x) x).symm
      by_cases hx₂0 : x₂ = 0
      · have hx₁0 : x₁ ≠ 0 := fun h ↦ hx0 (by rw [hx_sum, h, hx₂0, add_zero])
        obtain ⟨r, hrN, hr0⟩ := hess₁ x₁ hx₁E₁ hx₁0
        exact ⟨r, by
          rw [hx_sum, hx₂0, add_zero]
          exact Submodule.mem_sup_left ⟨hrN, E₁.smul_mem r hx₁E₁⟩,
          by rwa [hx_sum, hx₂0, add_zero]⟩
      · obtain ⟨r₁, hr₁N, hr₁0⟩ := hess₂ x₂ hx₂E₂ hx₂0
        by_cases hrx₁ : r₁ • x₁ = 0
        · refine ⟨r₁, ?_, ?_⟩
          · rw [hx_sum, smul_add, hrx₁, zero_add]
            exact Submodule.mem_sup_right ⟨hr₁N, E₂.smul_mem r₁ hx₂E₂⟩
          · rwa [hx_sum, smul_add, hrx₁, zero_add]
        · obtain ⟨r₂, hr₂N, hr₂0⟩ := hess₁ (r₁ • x₁) (E₁.smul_mem r₁ hx₁E₁) hrx₁
          refine ⟨r₂ * r₁, ?_, fun h0 ↦ hr₂0 ?_⟩
          · rw [mul_smul, hx_sum, smul_add, smul_add]
            exact add_mem (Submodule.mem_sup_left ⟨hr₂N, E₁.smul_mem r₂ (E₁.smul_mem r₁ hx₁E₁)⟩)
              (Submodule.mem_sup_right ⟨N.smul_mem r₂ hr₁N, E₂.smul_mem r₂ (E₂.smul_mem r₁ hx₂E₂)⟩)
          · rw [mul_smul, hx_sum, smul_add, smul_add] at h0
            exact Submodule.disjoint_def.mp hdisj_E₁₂ _ (E₁.smul_mem r₂ (E₁.smul_mem r₁ hx₁E₁))
              ((eq_neg_of_add_eq_zero_left h0) ▸ neg_mem (E₂.smul_mem r₂ (E₂.smul_mem r₁ hx₂E₂)))
    have hC_map_bot : C.map N.subtype = ⊥ := by
      refine TauCeti.isEssential_iff.mp hess_sum _ ((Submodule.eq_bot_iff _).mpr ?_)
      rintro y ⟨hy_sum, ⟨c, hcC, rfl⟩⟩
      have hmap_sup : (B₁ ⊔ B₂).map N.subtype = (N ⊓ E₁) ⊔ (N ⊓ E₂) := by
        rw [Submodule.map_sup, hB₁_map, hB₂_map]
      rw [← hmap_sup] at hy_sum
      obtain ⟨b, hbB, hbc⟩ := Submodule.mem_map.mp hy_sum
      have hbc_eq : b = c := N.injective_subtype hbc
      have hc0 : c = 0 := Submodule.disjoint_def.mp hBC.disjoint c (hbc_eq ▸ hbB) hcC
      simp [hc0]
    have hB_top : B₁ ⊔ B₂ = ⊤ := by
      have hC_bot : C = ⊥ := (Submodule.eq_bot_iff C).mpr fun c hcC ↦
        N.injective_subtype ((Submodule.mem_bot R).mp (hC_map_bot ▸ Submodule.mem_map_of_mem hcC))
      simpa [hC_bot] using hBC.sup_eq_top
    have hN_eq : (N ⊓ E₁) ⊔ (N ⊓ E₂) = N := by
      rw [← hB₁_map, ← hB₂_map, ← Submodule.map_sup, hB_top, Submodule.map_top,
        Submodule.range_subtype]
    intro x hxN
    rw [← hN_eq] at hxN
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hxN
    have he₁ : e y₁ = y₁ := apply_eq_self_of_mem_range_of_isIdempotentElem he hy₁.2
    have he₂ : e y₂ = 0 := hy₂.2
    rw [map_add, he₁, he₂, add_zero]
    exact hy₁.1
  · have : Module.Injective R E := hf.moduleInjective
    refine { exists_isCompl_and_isEssential := fun L ↦ ?_, hasC3 := ?_ }
    · obtain ⟨E₁, hLE₁, hE₁_inj, hess₁⟩ :=
        exists_submodule_injective_and_isEssential (L.map N.subtype)
      obtain ⟨ρ, hρ⟩ := exists_retraction_of_injective_submodule hE₁_inj
      let e : Module.End R E := E₁.subtype ∘ₗ ρ
      have he : IsIdempotentElem e := LinearMap.ext fun x ↦ by
        change E₁.subtype (ρ (E₁.subtype (ρ x))) = E₁.subtype (ρ x)
        rw [hρ (ρ x)]
      have hrange_e : LinearMap.range e = E₁ := le_antisymm
        (by rintro _ ⟨x, rfl⟩; exact (ρ x).property)
        (fun y hy ↦ ⟨y, congrArg Subtype.val (hρ ⟨y, hy⟩)⟩)
      have hcompl := isCompl_comap_range_ker_of_isIdempotentElem he (hidem e he)
      rw [hrange_e] at hcompl
      have hL_le : L ≤ E₁.comap N.subtype :=
        fun x hx ↦ hLE₁ (Submodule.mem_map_of_mem hx)
      exact ⟨E₁.comap N.subtype, (LinearMap.ker e).comap N.subtype, hcompl, hL_le,
        isEssential_comap_preimage_of_isEssential_map hess₁⟩
    · rw [Module.hasC3_iff]
      intro D₁ D₂ ⟨K₁, hDK₁⟩ ⟨K₂, hDK₂⟩ hdisj
      set D₁' : Submodule R E := D₁.map N.subtype
      set D₂' : Submodule R E := D₂.map N.subtype
      have hdisj' : Disjoint D₁' D₂' := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨d₁, hd₁, rfl⟩ := Submodule.mem_map.mp hx₁
        obtain ⟨d₂, hd₂, hd₁₂⟩ := Submodule.mem_map.mp hx₂
        have heq : d₁ = d₂ := N.injective_subtype hd₁₂.symm
        have hd0 : d₁ = 0 := Submodule.disjoint_def.mp hdisj d₁ hd₁ (heq ▸ hd₂)
        simp [hd0]
      obtain ⟨E₁, hD₁E₁, hE₁_inj, hess₁⟩ := exists_submodule_injective_and_isEssential D₁'
      obtain ⟨E₂, hD₂E₂, hE₂_inj, hess₂⟩ := exists_submodule_injective_and_isEssential D₂'
      have hdisj_E : Disjoint E₁ E₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
        by_contra hx0
        obtain ⟨r₁, hr₁D₁, hr₁0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess₁ x hx₁ hx0
        obtain ⟨r₂, hr₂D₂, hr₂0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess₂
          (r₁ • x) (E₂.smul_mem r₁ hx₂) hr₁0
        exact hr₂0 (Submodule.disjoint_def.mp hdisj' _ (D₁'.smul_mem r₂ hr₁D₁) hr₂D₂)
      have hD₁_eq : D₁ = E₁.comap N.subtype :=
        (Submodule.IsClosedSubmodule.of_isCompl hDK₁) (E₁.comap N.subtype)
          (fun x hx ↦ hD₁E₁ (Submodule.mem_map_of_mem hx))
          (isEssential_comap_preimage_of_isEssential_map hess₁)
      have hD₂_eq : D₂ = E₂.comap N.subtype :=
        (Submodule.IsClosedSubmodule.of_isCompl hDK₂) (E₂.comap N.subtype)
          (fun x hx ↦ hD₂E₂ (Submodule.mem_map_of_mem hx))
          (isEssential_comap_preimage_of_isEssential_map hess₂)
      let φ := prodEquivSupOfDisjoint hdisj_E
      have hsup_inj : Module.Injective R ↥(E₁ ⊔ E₂) :=
        Module.Injective.of_leftInverse (injective_prod hE₁_inj hE₂_inj)
          φ.symm.toLinearMap φ.toLinearMap φ.apply_symm_apply
      obtain ⟨ρ, hρ⟩ := exists_retraction_of_injective_submodule hsup_inj
      let e : Module.End R E := (E₁ ⊔ E₂).subtype ∘ₗ ρ
      have he : IsIdempotentElem e := LinearMap.ext fun x ↦ by
        change (E₁ ⊔ E₂).subtype (ρ ((E₁ ⊔ E₂).subtype (ρ x))) = (E₁ ⊔ E₂).subtype (ρ x)
        rw [hρ (ρ x)]
      have hrange_e : LinearMap.range e = E₁ ⊔ E₂ := le_antisymm
        (by rintro _ ⟨x, rfl⟩; exact (ρ x).property)
        (fun y hy ↦ ⟨y, congrArg Subtype.val (hρ ⟨y, hy⟩)⟩)
      let e₁ : Module.End R E :=
        E₁.subtype ∘ₗ LinearMap.fst R E₁ E₂ ∘ₗ φ.symm.toLinearMap ∘ₗ ρ
      have he₁_E₁ : ∀ y₁ : E, y₁ ∈ E₁ → e₁ y₁ = y₁ := fun y₁ hy₁ ↦ by
        have hφ_eq : φ (⟨y₁, hy₁⟩, 0) = ⟨y₁, Submodule.mem_sup_left hy₁⟩ :=
          Subtype.ext (add_zero y₁)
        have hρ_eq : ρ y₁ = φ (⟨y₁, hy₁⟩, 0) :=
          (hρ ⟨y₁, Submodule.mem_sup_left hy₁⟩).trans hφ_eq.symm
        change E₁.subtype (LinearMap.fst R E₁ E₂ (φ.symm (ρ y₁))) = y₁
        rw [hρ_eq, φ.symm_apply_apply]; rfl
      have he₁_E₂ : ∀ y₂ : E, y₂ ∈ E₂ → e₁ y₂ = 0 := fun y₂ hy₂ ↦ by
        have hφ_eq : φ (0, ⟨y₂, hy₂⟩) = ⟨y₂, Submodule.mem_sup_right hy₂⟩ :=
          Subtype.ext (zero_add y₂)
        have hρ_eq : ρ y₂ = φ (0, ⟨y₂, hy₂⟩) :=
          (hρ ⟨y₂, Submodule.mem_sup_right hy₂⟩).trans hφ_eq.symm
        change E₁.subtype (LinearMap.fst R E₁ E₂ (φ.symm (ρ y₂))) = 0
        rw [hρ_eq, φ.symm_apply_apply]; rfl
      have he₁ : IsIdempotentElem e₁ := LinearMap.ext fun x ↦ he₁_E₁ (e₁ x)
        (LinearMap.fst R E₁ E₂ (φ.symm (ρ x))).property
      have hcompl := isCompl_comap_range_ker_of_isIdempotentElem he (hidem e he)
      rw [hrange_e] at hcompl
      have hsup_comap : (E₁ ⊔ E₂).comap N.subtype = D₁ ⊔ D₂ := by
        refine le_antisymm (fun z hz ↦ ?_) (sup_le ?_ ?_)
        · obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := Submodule.mem_sup.mp hz
          change y₁ + y₂ = (z : E) at hy
          have he₁z : e₁ (z : E) = y₁ := by
            rw [← hy, map_add, he₁_E₁ y₁ hy₁, he₁_E₂ y₂ hy₂, add_zero]
          have hy₁N : y₁ ∈ N := he₁z ▸ hidem e₁ he₁ z.val z.property
          have hy₂N : y₂ ∈ N := (eq_sub_of_add_eq' hy) ▸ sub_mem z.property hy₁N
          have hz_eq : z = ⟨y₁, hy₁N⟩ + ⟨y₂, hy₂N⟩ := Subtype.ext hy.symm
          rw [hz_eq, hD₁_eq, hD₂_eq]
          exact add_mem (Submodule.mem_sup_left hy₁) (Submodule.mem_sup_right hy₂)
        · rw [hD₁_eq]; exact Submodule.comap_mono le_sup_left
        · rw [hD₂_eq]; exact Submodule.comap_mono le_sup_right
      exact ⟨(LinearMap.ker e).comap N.subtype, hsup_comap ▸ hcompl⟩

end MohamedMuller

/-! ### 4. Concrete separating witnesses over `ℤ` -/

section SeparatingWitnesses

/-- The cyclic torsion group `ZMod 4` is a continuous `ℤ`-module (without being injective). -/
theorem Module.isContinuousModule_int_zmod_four : Module.IsContinuousModule ℤ (ZMod 4) :=
  let _ := Module.isQuasiInjective_int_zmod_four; inferInstance

private lemma eq_bot_or_eq_top_of_isCompl_int {D K : Submodule ℤ ℤ} (hDK : IsCompl D K) :
    D = ⊥ ∨ D = ⊤ := by
  by_cases hD : D = ⊥
  · exact Or.inl hD
  · refine Or.inr ?_
    obtain ⟨a, haD, ha0⟩ := (Submodule.ne_bot_iff D).mp hD
    have hK : K = ⊥ := (Submodule.eq_bot_iff K).mpr fun b hbK ↦ by
      by_contra hb0
      have habD : a * b ∈ D := by simpa [mul_comm] using D.smul_mem b haD
      have habK : a * b ∈ K := K.smul_mem a hbK
      exact mul_ne_zero ha0 hb0 (Submodule.disjoint_def.mp hDK.disjoint (a * b) habD habK)
    simpa [hK] using hDK.sup_eq_top

/-- Separation witness: the regular `ℤ`-module `ℤ` is quasi-continuous. -/
theorem Module.isQuasiContinuous_int_int : Module.IsQuasiContinuous ℤ ℤ where
  toIsExtending := Module.isExtending_int_int
  hasC3 := by
    rw [Module.hasC3_iff]
    intro D₁ D₂ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ _
    rcases eq_bot_or_eq_top_of_isCompl_int h₁ with rfl | rfl <;>
      rcases eq_bot_or_eq_top_of_isCompl_int h₂ with rfl | rfl
    · exact ⟨⊤, by simpa using isCompl_bot_top⟩
    · exact ⟨⊥, by simpa using isCompl_top_bot⟩
    · exact ⟨⊥, by simpa using isCompl_top_bot⟩
    · exact ⟨⊥, by simpa using isCompl_top_bot⟩

/-- Separation witness: `ℤ` as a `ℤ`-module fails condition $(C_2)$ (`2ℤ ≃ₗ[ℤ] ℤ` is not a direct
summand). -/
theorem Module.not_hasC2_int_int : ¬ Module.HasC2 ℤ ℤ := by
  rw [Module.hasC2_iff]; push Not
  set N : Submodule ℤ ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
  let e : (⊤ : Submodule ℤ ℤ) ≃ₗ[ℤ] N :=
    { toFun := fun x ↦ ⟨2 * (x : ℤ), Ideal.mem_span_singleton.mpr ⟨(x : ℤ), rfl⟩⟩
      invFun := fun y ↦ ⟨(y : ℤ) / 2, Submodule.mem_top⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add 2 (x : ℤ) (y : ℤ))
      map_smul' := fun r x ↦ Subtype.ext (by change 2 * (r * (x : ℤ)) = r * (2 * (x : ℤ)); ring)
      left_inv := fun x ↦ Subtype.ext (Int.mul_ediv_cancel_left (x : ℤ) (by decide))
      right_inv := fun y ↦ Subtype.ext (by
        obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp y.property
        change 2 * ((y : ℤ) / 2) = (y : ℤ)
        rw [hk]; omega) }
  refine ⟨⊤, N, ⟨⊥, isCompl_top_bot⟩, ⟨e⟩, fun L hNL ↦ ?_⟩
  rcases eq_bot_or_eq_top_of_isCompl_int hNL with hbot | htop
  · have h2 : (2 : ℤ) ∈ N := Ideal.mem_span_singleton_self 2
    rw [hbot, Submodule.mem_bot] at h2; omega
  · have h1 : (1 : ℤ) ∈ N := htop ▸ Submodule.mem_top
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1; omega

/-- Separation witness: `ℤ` over `ℤ` is quasi-continuous (`Module.isQuasiContinuous_int_int`)
but not continuous. -/
theorem Module.not_isContinuousModule_int_int : ¬ Module.IsContinuousModule ℤ ℤ :=
  fun h ↦ Module.not_hasC2_int_int h.hasC2

/-- Separation witness: the free `ℤ`-module `ℤ × ℤ` fails condition $(C_3)$. -/
theorem Module.not_hasC3_int_prod_int : ¬ Module.HasC3 ℤ (ℤ × ℤ) := by
  rw [Module.hasC3_iff]; push Not
  set D₁ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((1 : ℤ), (0 : ℤ))}
  set D₂ : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((1 : ℤ), (2 : ℤ))}
  set K : Submodule ℤ (ℤ × ℤ) := Submodule.span ℤ {((0 : ℤ), (1 : ℤ))}
  have hDK₁ : IsCompl D₁ K := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hxK ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxK
      have ha : a = 0 := by simpa using (Prod.mk.inj hb).1.symm
      simp [ha]
    · rw [codisjoint_iff_le_sup]
      rintro ⟨x, y⟩ _
      exact Submodule.mem_sup.mpr ⟨(x, 0), Submodule.mem_span_singleton.mpr ⟨x, by ext <;> simp⟩,
        (0, y), Submodule.mem_span_singleton.mpr ⟨y, by ext <;> simp⟩, by ext <;> simp⟩
  have hDK₂ : IsCompl D₂ K := by
    refine ⟨Submodule.disjoint_def.mpr fun x hx₂ hxK ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxK
      have ha : a = 0 := by simpa using (Prod.mk.inj hb).1.symm
      simp [ha]
    · rw [codisjoint_iff_le_sup]
      rintro ⟨x, y⟩ _
      exact Submodule.mem_sup.mpr
        ⟨(x, 2 * x), Submodule.mem_span_singleton.mpr ⟨x, by ext <;> simp [mul_comm]⟩,
         (0, y - 2 * x), Submodule.mem_span_singleton.mpr ⟨y - 2 * x, by ext <;> simp⟩,
         by ext <;> simp⟩
  have hdisj : Disjoint D₁ D₂ := Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hx₂
    have hb0 : 2 * b = 0 := by simpa [mul_comm] using (Prod.mk.inj hb).2
    have ha0 : a = b := by simpa using (Prod.mk.inj hb).1.symm
    have : a = 0 := by omega
    simp [this]
  refine ⟨D₁, D₂, ⟨K, hDK₁⟩, ⟨K, hDK₂⟩, hdisj, fun L hL ↦ ?_⟩
  obtain ⟨u, hu, l, hl, hul⟩ := Submodule.mem_sup.mp
    (hL.sup_eq_top ▸ Submodule.mem_top : ((0 : ℤ), (1 : ℤ)) ∈ (D₁ ⊔ D₂) ⊔ L)
  have h2l_mem : (2 : ℤ) • l ∈ D₁ ⊔ D₂ := by
    have h02 : ((0 : ℤ), (2 : ℤ)) ∈ D₁ ⊔ D₂ := by
      have heq : ((0 : ℤ), (2 : ℤ)) = (-1 : ℤ) • ((1 : ℤ), (0 : ℤ)) + ((1 : ℤ), (2 : ℤ)) := by
        ext <;> decide
      exact heq ▸ add_mem (Submodule.mem_sup_left (D₁.smul_mem (-1)
        (Submodule.mem_span_singleton_self _)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have heq : (2 : ℤ) • l = ((0 : ℤ), (2 : ℤ)) - (2 : ℤ) • u := by
      have h2 : (2 : ℤ) • (u + l) = ((0 : ℤ), (2 : ℤ)) := by rw [hul]; ext <;> decide
      rw [smul_add] at h2; exact eq_sub_of_add_eq' h2
    exact heq ▸ sub_mem h02 ((D₁ ⊔ D₂).smul_mem 2 hu)
  have h2l0 : (2 : ℤ) • l = 0 := Submodule.disjoint_def.mp hL.disjoint _ h2l_mem (L.smul_mem 2 hl)
  have hl0 : l = 0 := by
    have h1 : 2 * l.1 = 0 := (Prod.mk.inj h2l0).1
    have h2 : 2 * l.2 = 0 := (Prod.mk.inj h2l0).2
    exact Prod.ext (show l.1 = 0 by omega) (show l.2 = 0 by omega)
  rw [hl0, add_zero] at hul
  rw [hul] at hu
  obtain ⟨d₁, hd₁, d₂, hd₂, hd⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hd₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hd₂
  have h2b : 2 * b = 1 := by simpa [mul_comm] using (Prod.mk.inj hd).2
  omega

/-- Separation witness: `ℤ × ℤ` over `ℤ` is not quasi-continuous. -/
theorem Module.not_isQuasiContinuous_int_prod_int : ¬ Module.IsQuasiContinuous ℤ (ℤ × ℤ) :=
  fun h ↦ Module.not_hasC3_int_prod_int h.hasC3

/-- Separation witness: the countable-rank free `ℤ`-module `ℕ →₀ ℤ` is not extending (`CS`). -/
theorem Module.not_isExtending_finsupp_nat_int : ¬ Module.IsExtending ℤ (ℕ →₀ ℤ) := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]; push Not
  let φ : (ℕ →₀ ℤ) →ₗ[ℤ] ℚ := Finsupp.linearCombination ℤ (fun n : ℕ ↦ ((2 : ℚ)⁻¹) ^ n)
  set K : Submodule ℤ (ℕ →₀ ℤ) := LinearMap.ker φ
  have hφ_single : ∀ n : ℕ, φ (Finsupp.single n 1) = ((2 : ℚ)⁻¹) ^ n := fun n ↦ by
    simp [φ]
  have hK_closed : K.IsClosedSubmodule := by
    intro L hKL hess
    refine le_antisymm hKL fun x hxL ↦ ?_
    change φ x = 0
    by_contra hφx
    have hx0 : x ≠ 0 := fun h ↦ hφx (by simp [h])
    obtain ⟨r, hrK, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess x hxL hx0
    have hr_ne : r ≠ 0 := fun h ↦ hr0 (by simp [h])
    have hrφ : (r : ℚ) * φ x = 0 := by
      rw [← zsmul_eq_mul, ← map_smul]; exact hrK
    exact (mul_eq_zero.mp hrφ).elim (Int.cast_ne_zero.mpr hr_ne) hφx
  refine ⟨K, hK_closed, fun D hKD ↦ ?_⟩
  obtain ⟨k₀, hk₀, d, hdD, hk₀d⟩ := Submodule.mem_sup.mp
    (hKD.sup_eq_top ▸ Submodule.mem_top : Finsupp.single 0 1 ∈ K ⊔ D)
  have hφd : φ d = 1 := by
    have hsum : φ (k₀ + d) = 1 := by rw [hk₀d, hφ_single 0, pow_zero]
    rw [map_add, (hk₀ : φ k₀ = 0), zero_add] at hsum; exact hsum
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hφd
  have hex_i : ∃ i : ℕ, d i ≠ 0 := by
    by_contra! hall
    exact hd0 (Finsupp.ext hall)
  obtain ⟨i, hdi⟩ := hex_i
  set m : ℕ := (d i).natAbs
  obtain ⟨km, hkm, dm, hdmD, hkmdm⟩ := Submodule.mem_sup.mp
    (hKD.sup_eq_top ▸ Submodule.mem_top : Finsupp.single m 1 ∈ K ⊔ D)
  have hφdm : φ dm = ((2 : ℚ)⁻¹) ^ m := by
    have hsum : φ (km + dm) = ((2 : ℚ)⁻¹) ^ m := by rw [hkmdm, hφ_single m]
    rw [map_add, (hkm : φ km = 0), zero_add] at hsum; exact hsum
  have hdiff_K : ((2 : ℤ) ^ m) • dm - d ∈ K := by
    change φ (((2 : ℤ) ^ m) • dm - d) = 0
    rw [map_sub, map_zsmul, zsmul_eq_mul, hφdm, hφd]
    push_cast
    rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, sub_self]
  have hdiff_D : ((2 : ℤ) ^ m) • dm - d ∈ D := sub_mem (D.smul_mem ((2 : ℤ) ^ m) hdmD) hdD
  have hdiff0 : ((2 : ℤ) ^ m) • dm - d = 0 :=
    Submodule.disjoint_def.mp hKD.disjoint _ hdiff_K hdiff_D
  have heq_d : ((2 : ℤ) ^ m) • dm = d := sub_eq_zero.mp hdiff0
  have heq_i : (2 : ℤ) ^ m * dm i = d i := by simpa using DFunLike.congr_fun heq_d i
  have hnat : 2 ^ m * (dm i).natAbs = m := by
    have h1 := congrArg Int.natAbs heq_i
    simpa [Int.natAbs_mul, Int.natAbs_pow, m] using h1
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hdi
  have hdm_pos : 1 ≤ (dm i).natAbs := by
    by_contra! h0
    have hzero : (dm i).natAbs = 0 := by omega
    rw [hzero, mul_zero] at hnat; omega
  have hle : 2 ^ m ≤ m := by
    calc 2 ^ m = 2 ^ m * 1 := (mul_one _).symm
      _ ≤ 2 ^ m * (dm i).natAbs := Nat.mul_le_mul_left (2 ^ m) hdm_pos
      _ = m := hnat
  exact absurd Nat.lt_two_pow_self (not_lt.mpr hle)

end SeparatingWitnesses

end PaperLib
