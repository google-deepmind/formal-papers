module

public import PaperLib.RingTheory.Localization.MaximalQuotient.Polyform
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.SimpleRing.Defs

import Mathlib.Algebra.Module.Shrink
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Right Rings of Quotients and the Utumi–Lambek Maximal Quotient Ring

This module develops the general theory of right rings of quotients and the Utumi–Lambek
maximal right ring of quotients $Q_{\max}^r(R)$ of an associative unital ring $R$:

1. **Right rings of quotients**:
   - `RingHom.IsRightQuotientRing` and `Subring.IsRightQuotientRing`: unital embeddings
     $\iota : R \hookrightarrow H$ whose range is a dense right $R$-submodule of $H_R$, with
     identity, composition (`RingHom.IsRightQuotientRing.comp`), and essential injectivity
     (`RingHom.IsRightQuotientRing.injective_of_comp`);
   - `RingHom.rightModule` (as a `def`, avoiding noncommutative centrality restrictions and
     instance diamonds), `RingHom.rightRangeSubmodule`, and
     `RingHom.isRightQuotientRing_iff_isDenseSubmodule`.
2. **Maximal right ring of quotients and Lambek's ring structure on $\widetilde{E}(R_R)$**:
   - `RingHom.IsMaximalRightQuotientRing` and
     `RingHom.IsMaximalRightQuotientRing.unique_ringEquiv`: universal embeddings and uniqueness up
     to unique $R$-ring isomorphism;
   - `Ring.MaximalRightQuotient` ($:= \widetilde{E}(R_R)$), Lambek's ring instance transported from
     $\mathrm{End}_R(\widetilde{E}(R_R))$ along evaluation at $1_Q$ while sharing the underlying
     `AddCommGroup` and `Module Rᵐᵒᵖ` structures, `Ring.maximalRightQuotientRingEquivEnd`,
     `Ring.toMaximalRightQuotient`, and `Ring.toMaximalRightQuotient_isMaximalRightQuotientRing`;
   - `RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete` and
     `RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete_rightModule`: universal
     characterization via rational completeness across arbitrary universes;
   - nonsingular and commutative specializations:
     `Ring.maximalRightQuotientRingEquivEndInjectiveHull`,
     `Ring.isVonNeumannRegular_maximalRightQuotient_of_isNonsingular`,
     `Ring.isRightSelfInjective_maximalRightQuotient_of_isNonsingular`,
     `Ring.mul_comm_maximalRightQuotient`, and `Ring.instCommRingMaximalRightQuotient`.
3. **Endomorphism rigidity, permanence, Utumi's Matrix Ring Theorem, and witnesses**:
   - `RingHom.map_op_smul_of_relDense`, `RingHom.endRingEquivOfRelDense`, and
     `RingHom.endRingEquivOfIsRelDense`: rigidity $\mathrm{End}_H(M_H) \simeq \mathrm{End}_R(M_R)$
     from relative density;
   - `IsPrimeRing.of_isRightQuotientRing`, `IsSemiprimeRing.of_isRightQuotientRing`, and
     `IsSimpleRing.of_isRightQuotientRing`, plus `Ring.MaximalRightQuotient` corollaries and the
     $2 \times 2$ upper-triangular matrix counterexample over `ℚ` showing converses fail;
   - `RingHom.IsRightQuotientRing.matrixMap`,
     `Ring.toMaximalRightQuotient_mapMatrix_isMaximalRightQuotientRing`, and
     `Ring.maximalRightQuotientMatrixEquiv`: Utumi's matrix ring theorem
     $Q_{\max}^r(\mathrm{Mat}_n(R)) \simeq \mathrm{Mat}_n(Q_{\max}^r(R))$, plus the concrete
     identification `Ring.maximalRightQuotientIntEquivRat : Ring.MaximalRightQuotient ℤ ≃+* ℚ`.

## Main declarations

- `RingHom.IsRightQuotientRing`, `RingHom.rightModule`, `RingHom.rightRangeSubmodule`,
  `RingHom.isRightQuotientRing_iff_isDenseSubmodule`, `Subring.IsRightQuotientRing`.
- `RingHom.IsMaximalRightQuotientRing`, `RingHom.IsMaximalRightQuotientRing.unique_ringEquiv`,
  `Ring.MaximalRightQuotient`, `Ring.maximalRightQuotientRingEquivEnd`,
  `Ring.toMaximalRightQuotient`, `Ring.toMaximalRightQuotient_isMaximalRightQuotientRing`,
  `RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete`.
- `Ring.maximalRightQuotientRingEquivEndInjectiveHull`,
  `Ring.isVonNeumannRegular_maximalRightQuotient_of_isNonsingular`,
  `Ring.isRightSelfInjective_maximalRightQuotient_of_isNonsingular`,
  `Ring.instCommRingMaximalRightQuotient`.
- `RingHom.endRingEquivOfRelDense`, `RingHom.endRingEquivOfIsRelDense`,
  `IsPrimeRing.of_isRightQuotientRing`, `IsSemiprimeRing.of_isRightQuotientRing`,
  `IsSimpleRing.of_isRightQuotientRing`.
- `RingHom.IsRightQuotientRing.matrixMap`,
  `Ring.toMaximalRightQuotient_mapMatrix_isMaximalRightQuotientRing`,
  `Ring.maximalRightQuotientMatrixEquiv`, `Ring.maximalRightQuotientIntEquivRat`,
  `Ring.upperTriangularMatrixSubring_isRightQuotientRing`,
  `Ring.not_isSemiprimeRing_upperTriangularMatrixSubring`.

## Formalization notes

None.

## References

* Gangyong Lee, *The rational hull of modules*, arXiv:2309.12621 (2023) (source licensed under
  CC BY 4.0).
-/

universe u v w

public section

namespace PaperLib

/-! ### 1. Right Rings of Quotients -/

section RightQuotientRing

namespace RingHom

/-- A unital ring homomorphism `f : R →+* H` makes `H` a **right ring of quotients** of `R` if
`f` is injective and `f(R)` is a dense right `R`-submodule of `H`: for every `p q : H` with
`q ≠ 0`, there exists `r : R` with `p * f r ∈ Set.range f` and `q * f r ≠ 0`. -/
@[expose] def IsRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    (f : R →+* H) : Prop :=
  Function.Injective f ∧ ∀ p q : H, q ≠ 0 → ∃ r : R, p * f r ∈ Set.range f ∧ q * f r ≠ 0

/-- Definitional unfolding of `RingHom.IsRightQuotientRing`. -/
theorem isRightQuotientRing_def {R : Type u} {H : Type v} [Ring R] [Ring H] (f : R →+* H) :
    IsRightQuotientRing f =
      (Function.Injective f ∧
        ∀ p q : H, q ≠ 0 → ∃ r : R, p * f r ∈ Set.range f ∧ q * f r ≠ 0) := rfl

/-- Characterization of `RingHom.IsRightQuotientRing`. -/
@[grind =]
theorem isRightQuotientRing_iff {R : Type u} {H : Type v} [Ring R] [Ring H] {f : R →+* H} :
    IsRightQuotientRing f ↔
      Function.Injective f ∧ ∀ p q : H, q ≠ 0 → ∃ r : R, p * f r ∈ Set.range f ∧ q * f r ≠ 0 :=
  Iff.rfl

/-- Any right ring of quotients embedding is injective. -/
theorem IsRightQuotientRing.injective {R : Type u} {H : Type v} [Ring R] [Ring H]
    {f : R →+* H} (hf : IsRightQuotientRing f) : Function.Injective f :=
  hf.1

/-- The identity homomorphism exhibits `R` as a right ring of quotients of itself. -/
theorem IsRightQuotientRing.id (R : Type u) [Ring R] :
    IsRightQuotientRing (_root_.RingHom.id R) :=
  ⟨Function.injective_id, fun p _ hq ↦ ⟨1, ⟨p, by simp⟩, by simpa using hq⟩⟩

/-- Composition of right rings of quotients is again a right ring of quotients. -/
theorem IsRightQuotientRing.comp {R : Type u} {H : Type v} {K : Type w}
    [Ring R] [Ring H] [Ring K] {f : R →+* H} {g : H →+* K}
    (hf : IsRightQuotientRing f) (hg : IsRightQuotientRing g) :
    IsRightQuotientRing (g.comp f) := by
  refine ⟨hg.1.comp hf.1, fun p q hq ↦ ?_⟩
  obtain ⟨h₁, ⟨h₀, hp₁⟩, hq₁⟩ := hg.2 p q hq
  obtain ⟨h₂, ⟨s, hqs⟩, hqs0⟩ := hg.2 (q * g h₁) (q * g h₁) hq₁
  have hs0 : s ≠ 0 := fun hs ↦ hqs0 (by rw [← hqs, hs, map_zero])
  have hp₁₂ : p * g (h₁ * h₂) = g (h₀ * h₂) := by
    rw [map_mul, ← mul_assoc, ← hp₁, map_mul]
  obtain ⟨r₁, ⟨u₁, hu₁⟩, hs₁⟩ := hf.2 (h₁ * h₂) s hs0
  obtain ⟨r₂, ⟨u₂, hu₂⟩, hs₂⟩ := hf.2 (h₀ * h₂ * f r₁) (s * f r₁) hs₁
  refine ⟨u₁ * r₂, ⟨u₂, ?_⟩, ?_⟩
  · calc (g.comp f) u₂ = g (f u₂) := rfl
      _ = g (h₀ * h₂) * g (f r₁) * g (f r₂) := by simp only [hu₂, map_mul]
      _ = p * g (h₁ * h₂) * g (f r₁) * g (f r₂) := by rw [hp₁₂]
      _ = p * (g.comp f) (u₁ * r₂) := by
        simp only [_root_.RingHom.comp_apply, map_mul f u₁ r₂, hu₁, map_mul g, mul_assoc]
  · intro h0
    apply hs₂
    apply hg.1
    rw [map_zero, ← h0, _root_.RingHom.comp_apply, map_mul f u₁ r₂, hu₁]
    simp only [map_mul g, hqs, mul_assoc]

/-- Essentiality of `f.IsRightQuotientRing`: any ring homomorphism `g : H →+* K` whose
composition with `f` is injective is itself injective. -/
theorem IsRightQuotientRing.injective_of_comp {R : Type u} {H : Type v} {K : Type w}
    [Ring R] [Ring H] [Ring K] {f : R →+* H} (hf : IsRightQuotientRing f)
    {g : H →+* K} (hgf : Function.Injective (g.comp f)) : Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  by_contra hh0
  obtain ⟨r, ⟨a, ha⟩, hr0⟩ := hf.2 h h hh0
  have ha0 : a ≠ 0 := fun h0 ↦ hr0 (by rw [← ha, h0, map_zero])
  have hga : (g.comp f) a = 0 := by rw [_root_.RingHom.comp_apply, ha, map_mul, hh, zero_mul]
  exact ha0 (hgf (hga.trans (map_zero (g.comp f)).symm))

/-- Restriction of scalars making `H` a right `R`-module (`Module Rᵐᵒᵖ H`) along `f : R →+* H`.
Defined as a `def` rather than a global `instance` to avoid noncommutative centrality
restrictions and instance diamonds. -/
@[expose, instance_reducible]
def rightModule {R : Type u} {H : Type v} [Ring R] [Ring H] (f : R →+* H) : Module Rᵐᵒᵖ H :=
  Module.compHom H f.op

/-- Scalar action formula for `f.rightModule`: `MulOpposite.op r • h = h * f r`. -/
theorem rightModule_smul {R : Type u} {H : Type v} [Ring R] [Ring H] (f : R →+* H)
    (r : R) (h : H) :
    (let _ := rightModule f; MulOpposite.op r • h) = h * f r :=
  rfl

/-- The image of `f : R →+* H` as a right `R`-submodule of `H` under `f.rightModule`. -/
@[expose] def rightRangeSubmodule {R : Type u} {H : Type v} [Ring R] [Ring H] (f : R →+* H) :
    @Submodule Rᵐᵒᵖ H _ _ (rightModule f) :=
  let _ := rightModule f
  { carrier := Set.range f
    add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add f a b⟩
    zero_mem' := ⟨0, map_zero f⟩
    smul_mem' := by
      rintro ⟨r⟩ _ ⟨a, rfl⟩
      exact ⟨a * r, map_mul f a r⟩ }

/-- Membership characterization of `RingHom.rightRangeSubmodule`. -/
@[simp]
theorem mem_rightRangeSubmodule_iff {R : Type u} {H : Type v} [Ring R] [Ring H]
    (f : R →+* H) {x : H} :
    @Membership.mem H (@Submodule Rᵐᵒᵖ H _ _ (rightModule f)) _ (rightRangeSubmodule f) x ↔
      x ∈ Set.range f :=
  Iff.rfl

/-- `f : R →+* H` makes `H` a right ring of quotients of `R` if and only if `f` is injective and
`f.rightRangeSubmodule` is a dense submodule of `H` under `f.rightModule`. -/
theorem isRightQuotientRing_iff_isDenseSubmodule {R : Type u} {H : Type v} [Ring R] [Ring H]
    (f : R →+* H) :
    IsRightQuotientRing f ↔
      Function.Injective f ∧
        @Submodule.IsDenseSubmodule Rᵐᵒᵖ H _ _ (rightModule f) (rightRangeSubmodule f) := by
  let _ := rightModule f
  rw [isRightQuotientRing_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [Submodule.isDenseSubmodule_iff]
  exact ⟨fun h p q hq ↦ let ⟨r, hr1, hr2⟩ := h p q hq; ⟨MulOpposite.op r, hr1, hr2⟩,
    fun h p q hq ↦ let ⟨r, hr1, hr2⟩ := h p q hq; ⟨r.unop, hr1, hr2⟩⟩

end RingHom

/-- A ring `H` is a **right ring of quotients** of a subring `R : Subring H` if `R.subtype` makes
`H` a right ring of quotients of `R`. -/
@[expose] def Subring.IsRightQuotientRing {H : Type u} [Ring H] (R : Subring H) : Prop :=
  RingHom.IsRightQuotientRing R.subtype

/-- Definitional unfolding of `Subring.IsRightQuotientRing`. -/
theorem Subring.isRightQuotientRing_def {H : Type u} [Ring H] (R : Subring H) :
    Subring.IsRightQuotientRing R = RingHom.IsRightQuotientRing R.subtype := rfl

/-- Elementwise characterization of `Subring.IsRightQuotientRing`. -/
@[grind =]
theorem Subring.isRightQuotientRing_iff {H : Type u} [Ring H] {R : Subring H} :
    Subring.IsRightQuotientRing R ↔ ∀ p q : H, q ≠ 0 → ∃ r ∈ R, p * r ∈ R ∧ q * r ≠ 0 := by
  rw [Subring.isRightQuotientRing_def, RingHom.isRightQuotientRing_iff,
    and_iff_right (show Function.Injective R.subtype from Subtype.coe_injective)]
  refine ⟨fun h p q hq ↦ ?_, fun h p q hq ↦ ?_⟩
  · obtain ⟨⟨r, hr⟩, ⟨⟨a, ha⟩, hpa⟩, hqa⟩ := h p q hq
    exact ⟨r, hr, hpa ▸ ha, hqa⟩
  · obtain ⟨r, hr, hpr, hqr⟩ := h p q hq
    exact ⟨⟨r, hr⟩, ⟨⟨p * r, hpr⟩, rfl⟩, hqr⟩

end RightQuotientRing

/-! ### 2. Maximal Right Ring of Quotients and Lambek's Construction -/

section MaximalQuotientDef

/-- A unital ring homomorphism `ι₀ : R →+* Q` makes `Q` a **maximal right ring of quotients** of
`R` if `ι₀` is a right ring of quotients of `R` and every right ring of quotients `ι : R →+* H`
(with `H` in the universe of `R`) factors uniquely through `ι₀` via a unital ring homomorphism
`σ : H →+* Q`. -/
@[expose] def RingHom.IsMaximalRightQuotientRing {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    (ι₀ : R →+* Q) : Prop :=
  RingHom.IsRightQuotientRing ι₀ ∧
    ∀ {H : Type u} [Ring H] (ι : R →+* H),
      RingHom.IsRightQuotientRing ι → ∃! σ : H →+* Q, σ.comp ι = ι₀

/-- Definitional unfolding of `RingHom.IsMaximalRightQuotientRing`. -/
theorem RingHom.isMaximalRightQuotientRing_def {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    (ι₀ : R →+* Q) :
    RingHom.IsMaximalRightQuotientRing ι₀ =
      (RingHom.IsRightQuotientRing ι₀ ∧
        ∀ {H : Type u} [Ring H] (ι : R →+* H), RingHom.IsRightQuotientRing ι →
          ∃! σ : H →+* Q, σ.comp ι = ι₀) := rfl

/-- Equivalence characterization of `RingHom.IsMaximalRightQuotientRing`. -/
@[grind =]
theorem RingHom.isMaximalRightQuotientRing_iff {R : Type u} {Q : Type v} [Ring R] [Ring Q]
    {ι₀ : R →+* Q} :
    RingHom.IsMaximalRightQuotientRing ι₀ ↔
      RingHom.IsRightQuotientRing ι₀ ∧
        ∀ {H : Type u} [Ring H] (ι : R →+* H), RingHom.IsRightQuotientRing ι →
          ∃! σ : H →+* Q, σ.comp ι = ι₀ := Iff.rfl

/-- Any two maximal right rings of quotients of `R` in `Type u` are isomorphic via a unique
unital ring equivalence commuting with the canonical embeddings of `R`. -/
theorem RingHom.IsMaximalRightQuotientRing.unique_ringEquiv {R : Type u} {Q₁ Q₂ : Type u}
    [Ring R] [Ring Q₁] [Ring Q₂] {ι₁ : R →+* Q₁} {ι₂ : R →+* Q₂}
    (h₁ : RingHom.IsMaximalRightQuotientRing ι₁) (h₂ : RingHom.IsMaximalRightQuotientRing ι₂) :
    ∃! e : Q₁ ≃+* Q₂, e.toRingHom.comp ι₁ = ι₂ := by
  obtain ⟨σ₁₂, hσ₁₂, hσ₁₂_uniq⟩ := h₂.2 ι₁ h₁.1
  obtain ⟨σ₂₁, hσ₂₁, _⟩ := h₁.2 ι₂ h₂.1
  have h11 : σ₂₁.comp σ₁₂ = _root_.RingHom.id Q₁ :=
    (h₁.2 ι₁ h₁.1).unique (by rw [_root_.RingHom.comp_assoc, hσ₁₂, hσ₂₁])
      (_root_.RingHom.id_comp ι₁)
  have h22 : σ₁₂.comp σ₂₁ = _root_.RingHom.id Q₂ :=
    (h₂.2 ι₂ h₂.1).unique (by rw [_root_.RingHom.comp_assoc, hσ₂₁, hσ₁₂])
      (_root_.RingHom.id_comp ι₂)
  let e : Q₁ ≃+* Q₂ :=
    { toFun := σ₁₂
      invFun := σ₂₁
      left_inv := DFunLike.congr_fun h11
      right_inv := DFunLike.congr_fun h22
      map_mul' := map_mul σ₁₂
      map_add' := map_add σ₁₂ }
  exact ⟨e, hσ₁₂, fun e' he' ↦ RingEquiv.ext
    fun x ↦ DFunLike.congr_fun (hσ₁₂_uniq e'.toRingHom he') x⟩

private theorem isMaximalRightQuotientRing_of_ringEquiv {R : Type u} {Q₁ : Type v} {Q₂ : Type w}
    [Ring R] [Ring Q₁] [Ring Q₂] {ι₁ : R →+* Q₁} (h₁ : RingHom.IsMaximalRightQuotientRing ι₁)
    (e : Q₁ ≃+* Q₂) : RingHom.IsMaximalRightQuotientRing (e.toRingHom.comp ι₁) := by
  refine ⟨h₁.1.comp ⟨e.injective, fun p q hq ↦ ⟨1, ⟨e.symm p, ?_⟩, ?_⟩⟩, fun ι hι ↦ ?_⟩
  · change e (e.symm p) = p * e 1
    rw [e.apply_symm_apply, map_one, mul_one]
  · change q * e 1 ≠ 0
    simpa [map_one] using hq
  · obtain ⟨σ, hσ, hσ_uniq⟩ := h₁.2 ι hι
    refine ⟨e.toRingHom.comp σ, by dsimp only; rw [_root_.RingHom.comp_assoc, hσ], fun τ hτ ↦ ?_⟩
    have hback : (e.symm.toRingHom.comp τ).comp ι = ι₁ := by
      rw [_root_.RingHom.comp_assoc, hτ, ← _root_.RingHom.comp_assoc]
      ext r
      simp
    have hτ' : e.symm.toRingHom.comp τ = σ := hσ_uniq _ hback
    ext x
    exact e.symm_apply_eq.mp (DFunLike.congr_fun hτ' x)

end MaximalQuotientDef

/-- The **Utumi–Lambek maximal right ring of quotients** $Q_{\max}^r(R)$ of an associative
unital ring $R$, realized on the canonical rational hull $\widetilde{E}(R_R)$. -/
@[expose] noncomputable def Ring.MaximalRightQuotient (R : Type u) [Ring R] : Type u :=
  Module.RationalHull Rᵐᵒᵖ R

section LambekConstruction

/-- Left multiplication by `q : Module.RationalHull Rᵐᵒᵖ R` as an `Rᵐᵒᵖ`-linear endomorphism
extending `j r ↦ MulOpposite.op r • q`. -/
noncomputable def Ring.MaximalRightQuotient.leftMul (R : Type u) [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) :
    Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) :=
  let j := Module.rationalHullEmbed Rᵐᵒᵖ R
  let e : R ≃ₗ[Rᵐᵒᵖ] LinearMap.range j :=
    LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective Rᵐᵒᵖ R)
  let act : R →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ R :=
    { toFun := fun r ↦ MulOpposite.op r • q
      map_add' := fun r₁ r₂ ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun s r ↦ by
        rw [RingHom.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul,
          MulOpposite.op_unop, mul_smul] }
  (Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ R).extensionOfIsRationallyComplete
    (act ∘ₗ (e.symm : _ →ₗ[Rᵐᵒᵖ] R))

/-- Action of `Ring.MaximalRightQuotient.leftMul R q` on `Module.rationalHullEmbed Rᵐᵒᵖ R r`. -/
theorem Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed (R : Type u) [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) (r : R) :
    Ring.MaximalRightQuotient.leftMul R q (Module.rationalHullEmbed Rᵐᵒᵖ R r) =
      MulOpposite.op r • q := by
  let j := Module.rationalHullEmbed Rᵐᵒᵖ R
  let e : R ≃ₗ[Rᵐᵒᵖ] LinearMap.range j :=
    LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective Rᵐᵒᵖ R)
  let act : R →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ R :=
    { toFun := fun s ↦ MulOpposite.op s • q
      map_add' := fun r₁ r₂ ↦ by rw [MulOpposite.op_add, add_smul]
      map_smul' := fun s r' ↦ by
        rw [RingHom.id_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul,
          MulOpposite.op_unop, mul_smul] }
  let φ : (LinearMap.range j) →ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ R :=
    act ∘ₗ (e.symm : _ →ₗ[Rᵐᵒᵖ] R)
  have hden0 := Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ R
  change hden0.extensionOfIsRationallyComplete φ (e r).val = MulOpposite.op r • q
  rw [hden0.extensionOfIsRationallyComplete_apply_coe φ (e r)]
  simp [φ, act, e.symm_apply_apply]

/-- Evaluation of `Ring.MaximalRightQuotient.leftMul R q` at `1`. -/
theorem Ring.MaximalRightQuotient.leftMul_apply_one (R : Type u) [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) :
    Ring.MaximalRightQuotient.leftMul R q (Module.rationalHullEmbed Rᵐᵒᵖ R 1) = q := by
  rw [Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed, MulOpposite.op_one, one_smul]

/-- Every `Rᵐᵒᵖ`-linear endomorphism of `Module.RationalHull Rᵐᵒᵖ R` is left multiplication by
its value at `1`. -/
theorem Ring.MaximalRightQuotient.leftMul_evalOne (R : Type u) [Ring R]
    (α : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R)) :
    Ring.MaximalRightQuotient.leftMul R (α (Module.rationalHullEmbed Rᵐᵒᵖ R 1)) = α := by
  let j := Module.rationalHullEmbed Rᵐᵒᵖ R
  let e : R ≃ₗ[Rᵐᵒᵖ] LinearMap.range j :=
    LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective Rᵐᵒᵖ R)
  let hden := Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ R
  symm
  refine hden.extensionOfIsRationallyComplete_unique ?_
  ext x
  obtain ⟨r, hr⟩ := e.surjective x
  rw [← hr]
  change α (j r) = MulOpposite.op (e.symm (e r)) • α (j 1)
  rw [e.symm_apply_apply]
  have hjr : j r = MulOpposite.op r • j 1 := by
    rw [← map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul]
  rw [hjr, map_smul]

private lemma evalOne_injective (R : Type u) [Ring R] :
    Function.Injective fun α : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) ↦
      α (Module.rationalHullEmbed Rᵐᵒᵖ R 1) := by
  intro α β (h : α (Module.rationalHullEmbed Rᵐᵒᵖ R 1) = β (Module.rationalHullEmbed Rᵐᵒᵖ R 1))
  rw [← Ring.MaximalRightQuotient.leftMul_evalOne R α,
    ← Ring.MaximalRightQuotient.leftMul_evalOne R β, h]

/-- Additivity of `Ring.MaximalRightQuotient.leftMul`. -/
theorem Ring.MaximalRightQuotient.leftMul_add (R : Type u) [Ring R]
    (a b : Module.RationalHull Rᵐᵒᵖ R) :
    Ring.MaximalRightQuotient.leftMul R (a + b) =
      Ring.MaximalRightQuotient.leftMul R a + Ring.MaximalRightQuotient.leftMul R b :=
  evalOne_injective R <| by
    change Ring.MaximalRightQuotient.leftMul R (a + b) (Module.rationalHullEmbed Rᵐᵒᵖ R 1) =
      Ring.MaximalRightQuotient.leftMul R a (Module.rationalHullEmbed Rᵐᵒᵖ R 1) +
        Ring.MaximalRightQuotient.leftMul R b (Module.rationalHullEmbed Rᵐᵒᵖ R 1)
    simp only [Ring.MaximalRightQuotient.leftMul_apply_one]

/-- Zero preservation of `Ring.MaximalRightQuotient.leftMul`. -/
theorem Ring.MaximalRightQuotient.leftMul_zero (R : Type u) [Ring R] :
    Ring.MaximalRightQuotient.leftMul R 0 = 0 :=
  evalOne_injective R <| by
    change Ring.MaximalRightQuotient.leftMul R 0 (Module.rationalHullEmbed Rᵐᵒᵖ R 1) = 0
    exact Ring.MaximalRightQuotient.leftMul_apply_one R 0

/-- Multiplicativity of `Ring.MaximalRightQuotient.leftMul`. -/
theorem Ring.MaximalRightQuotient.leftMul_mul (R : Type u) [Ring R]
    (a b : Module.RationalHull Rᵐᵒᵖ R) :
    Ring.MaximalRightQuotient.leftMul R (Ring.MaximalRightQuotient.leftMul R a b) =
      Ring.MaximalRightQuotient.leftMul R a * Ring.MaximalRightQuotient.leftMul R b :=
  evalOne_injective R <| by
    change Ring.MaximalRightQuotient.leftMul R
        (Ring.MaximalRightQuotient.leftMul R a b) (Module.rationalHullEmbed Rᵐᵒᵖ R 1) =
      Ring.MaximalRightQuotient.leftMul R a
        (Ring.MaximalRightQuotient.leftMul R b (Module.rationalHullEmbed Rᵐᵒᵖ R 1))
    rw [Ring.MaximalRightQuotient.leftMul_apply_one, Ring.MaximalRightQuotient.leftMul_apply_one]

/-- Identity preservation of `Ring.MaximalRightQuotient.leftMul`. -/
theorem Ring.MaximalRightQuotient.leftMul_one (R : Type u) [Ring R] :
    Ring.MaximalRightQuotient.leftMul R (Module.rationalHullEmbed Rᵐᵒᵖ R 1) = 1 :=
  evalOne_injective R <|
    Ring.MaximalRightQuotient.leftMul_apply_one R (Module.rationalHullEmbed Rᵐᵒᵖ R 1)

/-- Canonical identification `Ring.MaximalRightQuotient R → Module.RationalHull Rᵐᵒᵖ R`. -/
@[expose] noncomputable def Ring.MaximalRightQuotient.toRationalHull {R : Type u} [Ring R]
    (q : Ring.MaximalRightQuotient R) : Module.RationalHull Rᵐᵒᵖ R := q

/-- Canonical identification `Module.RationalHull Rᵐᵒᵖ R → Ring.MaximalRightQuotient R`. -/
@[expose] noncomputable def Ring.MaximalRightQuotient.ofRationalHull {R : Type u} [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) : Ring.MaximalRightQuotient R := q

@[simp]
theorem Ring.MaximalRightQuotient.toRationalHull_ofRationalHull {R : Type u} [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) :
    Ring.MaximalRightQuotient.toRationalHull (Ring.MaximalRightQuotient.ofRationalHull q) = q :=
  rfl

@[simp]
theorem Ring.MaximalRightQuotient.ofRationalHull_toRationalHull {R : Type u} [Ring R]
    (q : Ring.MaximalRightQuotient R) :
    Ring.MaximalRightQuotient.ofRationalHull (Ring.MaximalRightQuotient.toRationalHull q) = q :=
  rfl

open Ring.MaximalRightQuotient in
/-- Lambek's associative unital ring structure on `Ring.MaximalRightQuotient R` transported from
`Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R)` while sharing the underlying `AddCommGroup` and
`Module Rᵐᵒᵖ` structures. -/
noncomputable instance Ring.instRingMaximalRightQuotient (R : Type u) [Ring R] :
    Ring (Ring.MaximalRightQuotient R) where
  toAddCommGroup := Module.RationalHull.instAddCommGroup Rᵐᵒᵖ R
  mul q₁ q₂ := ofRationalHull (leftMul R (toRationalHull q₁) (toRationalHull q₂))
  one := ofRationalHull (Module.rationalHullEmbed Rᵐᵒᵖ R 1)
  natCast n := ofRationalHull (Module.rationalHullEmbed Rᵐᵒᵖ R n)
  intCast z := ofRationalHull (Module.rationalHullEmbed Rᵐᵒᵖ R z)
  left_distrib a b c := (leftMul R (toRationalHull a)).map_add (toRationalHull b) (toRationalHull c)
  right_distrib a b c := by
    change leftMul R (toRationalHull a + toRationalHull b) (toRationalHull c) =
      leftMul R (toRationalHull a) (toRationalHull c) +
        leftMul R (toRationalHull b) (toRationalHull c)
    rw [leftMul_add, LinearMap.add_apply]
  zero_mul a := by
    change leftMul R 0 (toRationalHull a) = 0
    rw [leftMul_zero, LinearMap.zero_apply]
  mul_zero a := (leftMul R (toRationalHull a)).map_zero
  mul_assoc a b c := by
    change leftMul R (leftMul R (toRationalHull a) (toRationalHull b)) (toRationalHull c) =
      leftMul R (toRationalHull a) (leftMul R (toRationalHull b) (toRationalHull c))
    rw [leftMul_mul]; rfl
  one_mul a := by
    change leftMul R (Module.rationalHullEmbed Rᵐᵒᵖ R 1) (toRationalHull a) = toRationalHull a
    rw [leftMul_one]; rfl
  mul_one a := leftMul_apply_one R (toRationalHull a)
  natCast_zero := by
    change Module.rationalHullEmbed Rᵐᵒᵖ R ((0 : ℕ) : R) = 0
    rw [Nat.cast_zero, map_zero]
  natCast_succ n := by
    change Module.rationalHullEmbed Rᵐᵒᵖ R ((n + 1 : ℕ) : R) =
      Module.rationalHullEmbed Rᵐᵒᵖ R (n : R) + Module.rationalHullEmbed Rᵐᵒᵖ R 1
    rw [Nat.cast_succ, map_add]
  intCast_ofNat n := by
    change Module.rationalHullEmbed Rᵐᵒᵖ R ((n : ℤ) : R) =
      Module.rationalHullEmbed Rᵐᵒᵖ R (n : R)
    rw [Int.cast_natCast]
  intCast_negSucc n := by
    change Module.rationalHullEmbed Rᵐᵒᵖ R ((Int.negSucc n : ℤ) : R) =
      -Module.rationalHullEmbed Rᵐᵒᵖ R ((n + 1 : ℕ) : R)
    rw [Int.cast_negSucc, map_neg]

/-- Right `R`-module (`Module Rᵐᵒᵖ`) structure on `Ring.MaximalRightQuotient R` inherited
directly from `Module.RationalHull Rᵐᵒᵖ R`. -/
noncomputable instance Ring.instModuleOpMaximalRightQuotient (R : Type u) [Ring R] :
    Module Rᵐᵒᵖ (Ring.MaximalRightQuotient R) :=
  Module.RationalHull.instModule Rᵐᵒᵖ R

/-- Canonical $R^{\mathrm{op}}$-linear equivalence
`Ring.MaximalRightQuotient R ≃ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ R`. -/
@[expose] noncomputable def Ring.maximalRightQuotientEquivRationalHull (R : Type u) [Ring R] :
    Ring.MaximalRightQuotient R ≃ₗ[Rᵐᵒᵖ] Module.RationalHull Rᵐᵒᵖ R where
  toFun := Ring.MaximalRightQuotient.toRationalHull
  invFun := Ring.MaximalRightQuotient.ofRationalHull
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem Ring.maximalRightQuotientEquivRationalHull_apply {R : Type u} [Ring R]
    (q : Ring.MaximalRightQuotient R) :
    Ring.maximalRightQuotientEquivRationalHull R q =
      Ring.MaximalRightQuotient.toRationalHull q :=
  rfl

@[simp]
theorem Ring.maximalRightQuotientEquivRationalHull_symm_apply {R : Type u} [Ring R]
    (q : Module.RationalHull Rᵐᵒᵖ R) :
    (Ring.maximalRightQuotientEquivRationalHull R).symm q =
      Ring.MaximalRightQuotient.ofRationalHull q :=
  rfl

/-- `Ring.MaximalRightQuotient R` is rationally complete as a right `R`-module (`Module Rᵐᵒᵖ`). -/
instance Ring.instIsRationallyCompleteMaximalRightQuotient (R : Type u) [Ring R] :
    Module.IsRationallyComplete Rᵐᵒᵖ (Ring.MaximalRightQuotient R) :=
  (LinearEquiv.isRationallyComplete_iff (Ring.maximalRightQuotientEquivRationalHull R)).mpr
    (Module.instIsRationallyCompleteRationalHull Rᵐᵒᵖ R)

/-- Lambek's canonical ring isomorphism
`Ring.MaximalRightQuotient R ≃+* Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R)`. -/
@[expose] noncomputable def Ring.maximalRightQuotientRingEquivEnd (R : Type u) [Ring R] :
    Ring.MaximalRightQuotient R ≃+* Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) where
  toFun q := Ring.MaximalRightQuotient.leftMul R (Ring.MaximalRightQuotient.toRationalHull q)
  invFun α := Ring.MaximalRightQuotient.ofRationalHull (α (Module.rationalHullEmbed Rᵐᵒᵖ R 1))
  left_inv q := Ring.MaximalRightQuotient.leftMul_apply_one R
    (Ring.MaximalRightQuotient.toRationalHull q)
  right_inv := Ring.MaximalRightQuotient.leftMul_evalOne R
  map_mul' a b := Ring.MaximalRightQuotient.leftMul_mul R
    (Ring.MaximalRightQuotient.toRationalHull a) (Ring.MaximalRightQuotient.toRationalHull b)
  map_add' a b := Ring.MaximalRightQuotient.leftMul_add R
    (Ring.MaximalRightQuotient.toRationalHull a) (Ring.MaximalRightQuotient.toRationalHull b)

@[simp]
theorem Ring.maximalRightQuotientRingEquivEnd_apply_one {R : Type u} [Ring R]
    (q : Ring.MaximalRightQuotient R) :
    Ring.maximalRightQuotientRingEquivEnd R q (Module.rationalHullEmbed Rᵐᵒᵖ R 1) =
      Ring.MaximalRightQuotient.toRationalHull q :=
  Ring.MaximalRightQuotient.leftMul_apply_one R (Ring.MaximalRightQuotient.toRationalHull q)

@[simp]
theorem Ring.maximalRightQuotientRingEquivEnd_symm_apply {R : Type u} [Ring R]
    (α : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R)) :
    (Ring.maximalRightQuotientRingEquivEnd R).symm α =
      Ring.MaximalRightQuotient.ofRationalHull (α (Module.rationalHullEmbed Rᵐᵒᵖ R 1)) :=
  rfl

@[simp]
theorem Ring.maximalRightQuotientRingEquivEnd_mul_eq {R : Type u} [Ring R]
    (q₁ q₂ : Ring.MaximalRightQuotient R) :
    Ring.MaximalRightQuotient.ofRationalHull
        (Ring.maximalRightQuotientRingEquivEnd R q₁
          (Ring.MaximalRightQuotient.toRationalHull q₂)) =
      q₁ * q₂ :=
  rfl

/-- Canonical ring embedding `R →+* Ring.MaximalRightQuotient R` with underlying map
`Module.rationalHullEmbed Rᵐᵒᵖ R`. -/
@[expose] noncomputable def Ring.toMaximalRightQuotient (R : Type u) [Ring R] :
    R →+* Ring.MaximalRightQuotient R where
  toFun r := Ring.MaximalRightQuotient.ofRationalHull (Module.rationalHullEmbed Rᵐᵒᵖ R r)
  map_one' := rfl
  map_mul' r₁ r₂ := by
    change Module.rationalHullEmbed Rᵐᵒᵖ R (r₁ * r₂) =
      Ring.MaximalRightQuotient.leftMul R (Module.rationalHullEmbed Rᵐᵒᵖ R r₁)
        (Module.rationalHullEmbed Rᵐᵒᵖ R r₂)
    rw [Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed, ← map_smul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  map_zero' := (Module.rationalHullEmbed Rᵐᵒᵖ R).map_zero
  map_add' := (Module.rationalHullEmbed Rᵐᵒᵖ R).map_add

/-- Compatibility between ring multiplication in `Ring.MaximalRightQuotient R` and its inherited
`Module Rᵐᵒᵖ` scalar action. -/
theorem Ring.mul_toMaximalRightQuotient {R : Type u} [Ring R]
    (q : Ring.MaximalRightQuotient R) (r : R) :
    q * Ring.toMaximalRightQuotient R r = MulOpposite.op r • q :=
  Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed R
    (Ring.MaximalRightQuotient.toRationalHull q) r

/-- `Ring.toMaximalRightQuotient R` is injective. -/
theorem Ring.toMaximalRightQuotient_injective (R : Type u) [Ring R] :
    Function.Injective (Ring.toMaximalRightQuotient R) :=
  Module.rationalHullEmbed_injective Rᵐᵒᵖ R

/-- `Ring.toMaximalRightQuotient R` exhibits `Ring.MaximalRightQuotient R` as a right ring of
quotients of `R`. -/
theorem Ring.toMaximalRightQuotient_isRightQuotientRing (R : Type u) [Ring R] :
    RingHom.IsRightQuotientRing (Ring.toMaximalRightQuotient R) := by
  refine ⟨Ring.toMaximalRightQuotient_injective R, fun p q hq ↦ ?_⟩
  let p' : Module.RationalHull Rᵐᵒᵖ R := Ring.MaximalRightQuotient.toRationalHull p
  let q' : Module.RationalHull Rᵐᵒᵖ R := Ring.MaximalRightQuotient.toRationalHull q
  have hq' : q' ≠ 0 := hq
  have hden := Submodule.isDenseSubmodule_iff.mp
    (Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ R)
  obtain ⟨r, ⟨a, ha⟩, hqr⟩ := hden p' q' hq'
  refine ⟨r.unop, ⟨a, ?_⟩, ?_⟩
  · change Module.rationalHullEmbed Rᵐᵒᵖ R a =
      Ring.MaximalRightQuotient.leftMul R p' (Module.rationalHullEmbed Rᵐᵒᵖ R r.unop)
    rw [Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed, MulOpposite.op_unop, ha]
  · change Ring.MaximalRightQuotient.leftMul R q' (Module.rationalHullEmbed Rᵐᵒᵖ R r.unop) ≠ 0
    rwa [Ring.MaximalRightQuotient.leftMul_apply_rationalHullEmbed, MulOpposite.op_unop]

end LambekConstruction

section UniversalAndCharacterizations

private theorem isRationallyComplete_of_linearEquiv_small
    {A : Type u} {M : Type u} {N : Type v}
    [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) [hM : Module.IsRationallyComplete A M] :
    Module.IsRationallyComplete A N where
  surjective_of_isDenseSubmodule_range {F} _ _ g hg hden y := by
    let V : Submodule A F := LinearMap.range g ⊔ Submodule.span A {y}
    let s : (M × A) →ₗ[A] V :=
      { toFun := fun p ↦ ⟨g (e p.1) + p.2 • y,
          Submodule.add_mem _ (Submodule.mem_sup_left ⟨e p.1, rfl⟩)
            (Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨p.2, rfl⟩))⟩
        map_add' := fun p₁ p₂ ↦ Subtype.ext <| by simp [map_add, add_smul]; abel
        map_smul' := fun a p ↦ Subtype.ext <| by simp [map_smul, smul_add, smul_smul] }
    have hs_surj : Function.Surjective s := by
      rintro ⟨z, hz⟩
      obtain ⟨u, ⟨n, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
      exact ⟨(e.symm n, a), Subtype.ext (by simp [s])⟩
    have hsmall : Small.{u} V := small_of_surjective hs_surj
    let eV : V ≃ₗ[A] Shrink.{u} V := (Shrink.linearEquiv A V).symm
    let gV : N →ₗ[A] V := g.codRestrict V fun n ↦ Submodule.mem_sup_left ⟨n, rfl⟩
    let j : M →ₗ[A] Shrink.{u} V := (eV : V →ₗ[A] Shrink.{u} V) ∘ₗ gV ∘ₗ (e : M →ₗ[A] N)
    have hj_inj : Function.Injective j :=
      eV.injective.comp (fun a b hab ↦ e.injective (hg (congrArg Subtype.val hab)))
    have hcomap_den : Submodule.IsDenseSubmodule ((LinearMap.range g).comap V.subtype) :=
      (Submodule.IsRelDense.comap hden V.subtype).of_injective_right V.injective_subtype
    have hj_den : Submodule.IsDenseSubmodule (LinearMap.range j) := by
      have hj_range : LinearMap.range j = (LinearMap.range gV).map (eV : V →ₗ[A] Shrink.{u} V) := by
        dsimp only [j]
        rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top gV (LinearEquiv.range e)]
      rw [hj_range, LinearMap.range_codRestrict, Submodule.isDenseSubmodule_map_equiv_iff eV]
      exact hcomap_den
    obtain ⟨m, hm⟩ := hM.surjective_of_isDenseSubmodule_range j hj_inj hj_den
      (eV ⟨y, Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)⟩)
    exact ⟨e m, congrArg Subtype.val (eV.injective hm)⟩

private theorem existsUnique_ringHom_of_isRationallyComplete_aux
    {R : Type u} {H : Type w} {Q₀ : Type v} [Ring R] [Ring H] [Ring Q₀]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι)
    [Module Rᵐᵒᵖ H] (hsmulH : ∀ (h : H) (r : R), MulOpposite.op r • h = h * ι r)
    {ι₀ : R →+* Q₀} (hι₀ : RingHom.IsRightQuotientRing ι₀)
    [Module Rᵐᵒᵖ Q₀] (hsmulQ : ∀ (q : Q₀) (r : R), MulOpposite.op r • q = q * ι₀ r)
    [Module.IsRationallyComplete Rᵐᵒᵖ Q₀] :
    ∃! σ : H →+* Q₀, σ.comp ι = ι₀ := by
  have hsmall : Small.{v} Rᵐᵒᵖ :=
    small_of_injective (hι₀.1.comp MulOpposite.unop_injective)
  let ιLin : R →ₗ[Rᵐᵒᵖ] H :=
    { toFun := ι
      map_add' := map_add ι
      map_smul' := fun s r ↦ by
        rw [_root_.RingHom.id_apply, MulOpposite.smul_eq_mul_unop, map_mul,
          ← MulOpposite.op_unop s, hsmulH, MulOpposite.op_unop] }
  let N : Submodule Rᵐᵒᵖ H := LinearMap.range ιLin
  have hN_rel : Submodule.IsRelDense Q₀ N := by
    rw [Submodule.isRelDense_iff]
    intro m x hx0
    obtain ⟨r₁, ⟨a, ha⟩, hxr₁⟩ := hι₀.2 x x hx0
    have ha0 : a ≠ 0 := fun h0 ↦ hxr₁ (by rw [← ha, h0, map_zero])
    have hιa0 : ι a ≠ 0 := fun h0 ↦ ha0 (hι.1 (h0.trans (map_zero ι).symm))
    obtain ⟨r₂, ⟨b, hb⟩, har₂⟩ := hι.2 (m * ι r₁) (ι a) hιa0
    refine ⟨MulOpposite.op (r₁ * r₂), ⟨b, ?_⟩, ?_⟩
    · change ι b = MulOpposite.op (r₁ * r₂) • m
      rw [hsmulH, map_mul, ← mul_assoc, hb]
    · rw [hsmulQ, map_mul, ← mul_assoc, ← ha, ← map_mul]
      exact fun h0 ↦ har₂ (by rw [← map_mul ι, hι₀.1 (h0.trans (map_zero ι₀).symm), map_zero])
  let e : R ≃ₗ[Rᵐᵒᵖ] N := LinearEquiv.ofInjective ιLin hι.1
  let φ₀ : R →ₗ[Rᵐᵒᵖ] Q₀ :=
    { toFun := ι₀
      map_add' := map_add ι₀
      map_smul' := fun s r ↦ by
        rw [_root_.RingHom.id_apply, MulOpposite.smul_eq_mul_unop, map_mul,
          ← MulOpposite.op_unop s, hsmulQ, MulOpposite.op_unop] }
  let φ : N →ₗ[Rᵐᵒᵖ] Q₀ := φ₀ ∘ₗ (e.symm : N →ₗ[Rᵐᵒᵖ] R)
  let σLin : H →ₗ[Rᵐᵒᵖ] Q₀ := hN_rel.extensionOfIsRationallyComplete φ
  have hσ_ι : ∀ r : R, σLin (ι r) = ι₀ r := fun r ↦ by
    have heval := hN_rel.extensionOfIsRationallyComplete_apply_coe φ (e r)
    change σLin (ι r) = φ₀ (e.symm (e r)) at heval
    rwa [e.symm_apply_apply] at heval
  have hσ_mul : ∀ h₁ h₂ : H, σLin (h₁ * h₂) = σLin h₁ * σLin h₂ := fun h₁ h₂ ↦ by
    let μ₁ : H →ₗ[Rᵐᵒᵖ] Q₀ :=
      { toFun := fun x ↦ σLin (h₁ * x)
        map_add' := fun x y ↦ by rw [mul_add, map_add]
        map_smul' := fun s x ↦ by
          rw [_root_.RingHom.id_apply, ← MulOpposite.op_unop s, hsmulH x s.unop, ← mul_assoc,
            ← hsmulH (h₁ * x) s.unop, σLin.map_smul, MulOpposite.op_unop] }
    let μ₂ : H →ₗ[Rᵐᵒᵖ] Q₀ :=
      { toFun := fun x ↦ σLin h₁ * σLin x
        map_add' := fun x y ↦ by rw [map_add, mul_add]
        map_smul' := fun s x ↦ by
          rw [_root_.RingHom.id_apply, σLin.map_smul s x, ← MulOpposite.op_unop s, hsmulQ, hsmulQ,
            mul_assoc] }
    have hcomp_eq : μ₁ ∘ₗ N.subtype = μ₂ ∘ₗ N.subtype := by
      ext ⟨_, r, rfl⟩
      change σLin (h₁ * ι r) = σLin h₁ * σLin (ι r)
      rw [← hsmulH, σLin.map_smul, hsmulQ, hσ_ι r]
    have h1 := hN_rel.extensionOfIsRationallyComplete_unique (φ := μ₁ ∘ₗ N.subtype) rfl
    have h2 := hN_rel.extensionOfIsRationallyComplete_unique (φ := μ₁ ∘ₗ N.subtype) hcomp_eq.symm
    exact LinearMap.congr_fun (h1.trans h2.symm) h₂
  let σ : H →+* Q₀ :=
    { toFun := σLin
      map_one' := by rw [← map_one ι, hσ_ι 1, map_one]
      map_mul' := hσ_mul
      map_zero' := σLin.map_zero
      map_add' := σLin.map_add }
  refine ⟨σ, _root_.RingHom.ext hσ_ι, fun τ hτ ↦ ?_⟩
  have hτr : ∀ r : R, τ (ι r) = ι₀ r := DFunLike.congr_fun hτ
  let τLin : H →ₗ[Rᵐᵒᵖ] Q₀ :=
    { toFun := τ
      map_add' := map_add τ
      map_smul' := fun s x ↦ by
        rw [_root_.RingHom.id_apply, ← MulOpposite.op_unop s, hsmulH, map_mul, hτr s.unop, hsmulQ] }
  have hcomp_τ : τLin ∘ₗ N.subtype = φ := by
    ext ⟨_, r, rfl⟩
    change τ (ι r) = φ₀ (e.symm (e r))
    rw [e.symm_apply_apply]
    exact hτr r
  exact _root_.RingHom.ext
    (LinearMap.congr_fun (hN_rel.extensionOfIsRationallyComplete_unique hcomp_τ))

private theorem existsUnique_ringHom_of_isRationallyComplete
    {R : Type u} {H : Type w} {Q₀ : Type v} [Ring R] [Ring H] [Ring Q₀]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι)
    {ι₀ : R →+* Q₀} (hι₀ : RingHom.IsRightQuotientRing ι₀)
    [Module Rᵐᵒᵖ Q₀] (hsmul : ∀ (q : Q₀) (r : R), MulOpposite.op r • q = q * ι₀ r)
    [Module.IsRationallyComplete Rᵐᵒᵖ Q₀] :
    ∃! σ : H →+* Q₀, σ.comp ι = ι₀ :=
  @existsUnique_ringHom_of_isRationallyComplete_aux R H Q₀ _ _ _ ι hι (RingHom.rightModule ι)
    (fun _ _ ↦ rfl) ι₀ hι₀ _ hsmul _

/-- **Utumi–Lambek universality theorem**: `Ring.toMaximalRightQuotient R` makes
`Ring.MaximalRightQuotient R` a maximal right ring of quotients of `R`. -/
theorem Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (R : Type u) [Ring R] :
    RingHom.IsMaximalRightQuotientRing (Ring.toMaximalRightQuotient R) :=
  ⟨Ring.toMaximalRightQuotient_isRightQuotientRing R, fun _ hι ↦
    existsUnique_ringHom_of_isRationallyComplete hι
      (Ring.toMaximalRightQuotient_isRightQuotientRing R)
      (fun q r ↦ (Ring.mul_toMaximalRightQuotient q r).symm)⟩

/-- A right ring of quotients `ι₀ : R →+* Q₀` equipped with a compatible right `R`-module
structure is a maximal right ring of quotients of `R` if and only if `Q₀` is rationally complete
as a right `R`-module (`Module Rᵐᵒᵖ Q₀`). -/
theorem RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete
    {R : Type u} {Q₀ : Type v} [Ring R] [Ring Q₀]
    {ι₀ : R →+* Q₀} (hι₀ : RingHom.IsRightQuotientRing ι₀)
    [Module Rᵐᵒᵖ Q₀] (hsmul : ∀ (q : Q₀) (r : R), MulOpposite.op r • q = q * ι₀ r) :
    RingHom.IsMaximalRightQuotientRing ι₀ ↔ Module.IsRationallyComplete Rᵐᵒᵖ Q₀ := by
  refine ⟨fun hmax ↦ ?_, fun _ ↦ ⟨hι₀, fun _ hι ↦
    existsUnique_ringHom_of_isRationallyComplete hι hι₀ hsmul⟩⟩
  obtain ⟨σ, hσ, _⟩ := hmax.2 (Ring.toMaximalRightQuotient R)
    (Ring.toMaximalRightQuotient_isRightQuotientRing R)
  obtain ⟨τ, hτ, _⟩ := existsUnique_ringHom_of_isRationallyComplete hι₀
    (Ring.toMaximalRightQuotient_isRightQuotientRing R)
    (fun q r ↦ (Ring.mul_toMaximalRightQuotient q r).symm)
  have hσr : ∀ r : R, σ (Ring.toMaximalRightQuotient R r) = ι₀ r := DFunLike.congr_fun hσ
  have hτr : ∀ r : R, τ (ι₀ r) = Ring.toMaximalRightQuotient R r := DFunLike.congr_fun hτ
  have hστ : σ.comp τ = _root_.RingHom.id Q₀ := by
    ext x
    by_contra hne
    obtain ⟨r, ⟨a, ha⟩, har⟩ := hι₀.2 x (σ (τ x) - x) (sub_ne_zero.mpr hne)
    apply har
    calc (σ (τ x) - x) * ι₀ r
        = σ (τ x) * σ (τ (ι₀ r)) - ι₀ a := by rw [sub_mul, hτr r, hσr r, ha]
      _ = σ (τ (ι₀ a)) - ι₀ a := by rw [← map_mul σ, ← map_mul τ, ← ha]
      _ = 0 := by rw [hτr a, hσr a, sub_self]
  have hτσ : τ.comp σ = _root_.RingHom.id (Ring.MaximalRightQuotient R) :=
    ((Ring.toMaximalRightQuotient_isMaximalRightQuotientRing R).2 (Ring.toMaximalRightQuotient R)
      (Ring.toMaximalRightQuotient_isRightQuotientRing R)).unique
      (by rw [_root_.RingHom.comp_assoc, hσ, hτ]) (_root_.RingHom.id_comp _)
  let eLin : Ring.MaximalRightQuotient R ≃ₗ[Rᵐᵒᵖ] Q₀ :=
    { toFun := σ
      invFun := τ
      left_inv := DFunLike.congr_fun hτσ
      right_inv := DFunLike.congr_fun hστ
      map_add' := map_add σ
      map_smul' := fun s q ↦ by
        rw [_root_.RingHom.id_apply, ← MulOpposite.op_unop s,
          ← Ring.mul_toMaximalRightQuotient q s.unop, map_mul, hσr s.unop, hsmul] }
  exact isRationallyComplete_of_linearEquiv_small eLin

/-- Rational-completeness characterization of `RingHom.IsMaximalRightQuotientRing` with respect to
the canonical restricted module `ι₀.rightModule`. -/
theorem RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete_rightModule
    {R : Type u} {Q₀ : Type v} [Ring R] [Ring Q₀]
    {ι₀ : R →+* Q₀} (hι₀ : RingHom.IsRightQuotientRing ι₀) :
    RingHom.IsMaximalRightQuotientRing ι₀ ↔
      @Module.IsRationallyComplete Rᵐᵒᵖ Q₀ _ _ (RingHom.rightModule ι₀) :=
  @RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete R Q₀ _ _ ι₀ hι₀
    (RingHom.rightModule ι₀) (fun _ _ ↦ rfl)

end UniversalAndCharacterizations

section Specializations

/-- When `R` is right nonsingular (`Module.IsNonsingular Rᵐᵒᵖ R`), `Ring.MaximalRightQuotient R`
is canonically ring-isomorphic to `Module.End Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ R)`. -/
noncomputable def Ring.maximalRightQuotientRingEquivEndInjectiveHull {R : Type u} [Ring R]
    (hns : Module.IsNonsingular Rᵐᵒᵖ R) :
    Ring.MaximalRightQuotient R ≃+* Module.End Rᵐᵒᵖ (Module.InjectiveHull Rᵐᵒᵖ R) :=
  (Ring.maximalRightQuotientRingEquivEnd R).trans
    (Module.rationalHullEquivInjectiveHullOfIsNonsingular hns).conjRingEquiv

/-- When `R` is right nonsingular (`Module.IsNonsingular Rᵐᵒᵖ R`), its maximal right quotient ring
`Ring.MaximalRightQuotient R` is von Neumann regular. -/
theorem Ring.isVonNeumannRegular_maximalRightQuotient_of_isNonsingular {R : Type u} [Ring R]
    (hns : Module.IsNonsingular Rᵐᵒᵖ R) :
    _root_.Ring.IsVonNeumannRegular (Ring.MaximalRightQuotient R) := by
  have _ : Module.IsPolyform Rᵐᵒᵖ R := Module.IsNonsingular.isPolyform hns
  exact (Ring.maximalRightQuotientRingEquivEnd R).isVonNeumannRegular_iff.mpr
    Module.isVonNeumannRegular_end_rationalHull_of_isPolyform

/-- When `R` is right nonsingular (`Module.IsNonsingular Rᵐᵒᵖ R`), its maximal right quotient ring
`Ring.MaximalRightQuotient R` is right self-injective. -/
theorem Ring.isRightSelfInjective_maximalRightQuotient_of_isNonsingular {R : Type u} [Ring R]
    (hns : Module.IsNonsingular Rᵐᵒᵖ R) :
    _root_.Ring.IsRightSelfInjective (Ring.MaximalRightQuotient R) := by
  have _ : Module.IsPolyform Rᵐᵒᵖ R := Module.IsNonsingular.isPolyform hns
  exact (Ring.maximalRightQuotientRingEquivEnd R).isRightSelfInjective_iff.mpr
    Module.isRightSelfInjective_end_rationalHull_of_isPolyform

private lemma end_eq_of_comp_rationalHullEmbed {R : Type u} [Ring R]
    (f g : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R))
    (h : ∀ r : R, f (Module.rationalHullEmbed Rᵐᵒᵖ R r) = g (Module.rationalHullEmbed Rᵐᵒᵖ R r)) :
    f = g := by
  let j := Module.rationalHullEmbed Rᵐᵒᵖ R
  let hden := Module.isDenseSubmodule_range_rationalHullEmbed Rᵐᵒᵖ R
  have hcomp : f ∘ₗ (LinearMap.range j).subtype = g ∘ₗ (LinearMap.range j).subtype := by
    ext ⟨_, r, rfl⟩
    exact h r
  have h1 := hden.extensionOfIsRationallyComplete_unique (φ := f ∘ₗ (LinearMap.range j).subtype) rfl
  have h2 := hden.extensionOfIsRationallyComplete_unique (φ := f ∘ₗ (LinearMap.range j).subtype)
    hcomp.symm
  exact h1.trans h2.symm

/-- When `R` is commutative, multiplication on `Ring.MaximalRightQuotient R` is commutative. -/
theorem Ring.mul_comm_maximalRightQuotient {R : Type u} [CommRing R]
    (x y : Ring.MaximalRightQuotient R) : x * y = y * x := by
  let toRH := @Ring.MaximalRightQuotient.toRationalHull R _
  let ofRH := @Ring.MaximalRightQuotient.ofRationalHull R _
  have hcenter : ∀ (r : R) (z : Ring.MaximalRightQuotient R),
      Ring.toMaximalRightQuotient R r * z = z * Ring.toMaximalRightQuotient R r := fun r z ↦ by
    let μ₁ : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) :=
      Ring.maximalRightQuotientRingEquivEnd R (Ring.toMaximalRightQuotient R r)
    let μ₂ : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) :=
      { toFun := fun w ↦ toRH (ofRH w * Ring.toMaximalRightQuotient R r)
        map_add' := fun a b ↦ add_mul (ofRH a) (ofRH b) (Ring.toMaximalRightQuotient R r)
        map_smul' := fun s w ↦ congrArg toRH <| by
          change (s • ofRH w) * Ring.toMaximalRightQuotient R r =
            s • (ofRH w * Ring.toMaximalRightQuotient R r)
          rw [← MulOpposite.op_unop s, ← Ring.mul_toMaximalRightQuotient (ofRH w),
            ← Ring.mul_toMaximalRightQuotient, mul_assoc, mul_assoc, ← map_mul,
            mul_comm s.unop r, map_mul] }
    have hμ : μ₁ = μ₂ := end_eq_of_comp_rationalHullEmbed μ₁ μ₂ fun a ↦ by
      have ha : Ring.toMaximalRightQuotient R r * Ring.toMaximalRightQuotient R a =
          Ring.toMaximalRightQuotient R a * Ring.toMaximalRightQuotient R r := by
        rw [← map_mul, ← map_mul, mul_comm r a]
      exact congrArg toRH ha
    exact congrArg ofRH (LinearMap.congr_fun hμ (toRH z))
  let ν₁ : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) :=
    Ring.maximalRightQuotientRingEquivEnd R x
  let ν₂ : Module.End Rᵐᵒᵖ (Module.RationalHull Rᵐᵒᵖ R) :=
    { toFun := fun w ↦ toRH (ofRH w * x)
      map_add' := fun a b ↦ add_mul (ofRH a) (ofRH b) x
      map_smul' := fun s w ↦ congrArg toRH <| by
        change (s • ofRH w) * x = s • (ofRH w * x)
        rw [← MulOpposite.op_unop s, ← Ring.mul_toMaximalRightQuotient (ofRH w),
          ← Ring.mul_toMaximalRightQuotient, mul_assoc, hcenter s.unop x, ← mul_assoc] }
  have hν : ν₁ = ν₂ := end_eq_of_comp_rationalHullEmbed ν₁ ν₂ fun a ↦
    congrArg toRH (hcenter a x).symm
  exact congrArg ofRH (LinearMap.congr_fun hν (toRH y))

/-- When `R` is commutative, `Ring.MaximalRightQuotient R` is a commutative ring sharing its
underlying `Ring` structure with `Ring.instRingMaximalRightQuotient R`. -/
noncomputable instance Ring.instCommRingMaximalRightQuotient (R : Type u) [CommRing R] :
    CommRing (Ring.MaximalRightQuotient R) where
  toRing := Ring.instRingMaximalRightQuotient R
  mul_comm := Ring.mul_comm_maximalRightQuotient

end Specializations

/-! ### 3. Endomorphism Rigidity, Permanence, and Utumi's Matrix Ring Theorem -/

section EndomorphismRigidity

namespace RingHom

/-- **Scalar-extension endomorphism rigidity**: if `ι : R →+* H` makes `ι(R)` relatively
`M`-dense in `H` against a compatible right `H`-module `M`, then every right `R`-linear
endomorphism of `M` is automatically right `H`-linear. -/
theorem map_op_smul_of_relDense {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module Rᵐᵒᵖ M]
    (hsmul : ∀ (m : M) (r : R), MulOpposite.op r • m = MulOpposite.op (ι r) • m)
    (hden : ∀ (h : H) (m : M), m ≠ 0 → ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • m ≠ 0)
    (f : Module.End Rᵐᵒᵖ M) (h : Hᵐᵒᵖ) (m : M) : f (h • m) = h • f m := by
  rcases MulOpposite.op_surjective h with ⟨h₀, rfl⟩
  by_contra hne
  obtain ⟨r, ⟨r', hr'⟩, hrx⟩ :=
    hden h₀ (f (MulOpposite.op h₀ • m) - MulOpposite.op h₀ • f m) (sub_ne_zero.mpr hne)
  have hstep : ∀ y : M, MulOpposite.op r • (MulOpposite.op h₀ • y) = MulOpposite.op r' • y :=
    fun y ↦ by rw [hsmul, ← mul_smul, ← MulOpposite.op_mul, ← hr', hsmul]
  apply hrx
  rw [smul_sub, ← f.map_smul, hstep m, hstep (f m), f.map_smul, sub_self]

/-- Canonical ring isomorphism `Module.End Hᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ M` induced by
scalar-extension endomorphism rigidity. -/
@[expose] def endRingEquivOfRelDense {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module Rᵐᵒᵖ M]
    (hsmul : ∀ (m : M) (r : R), MulOpposite.op r • m = MulOpposite.op (ι r) • m)
    (hden : ∀ (h : H) (m : M), m ≠ 0 → ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • m ≠ 0) :
    Module.End Hᵐᵒᵖ M ≃+* Module.End Rᵐᵒᵖ M where
  toFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r m ↦ by
        rw [_root_.RingHom.id_apply, ← MulOpposite.op_unop r, hsmul, hsmul, f.map_smul] }
  invFun f :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun h m ↦ map_op_smul_of_relDense ι hsmul hden f h m }
  left_inv _ := LinearMap.ext fun _ ↦ rfl
  right_inv _ := LinearMap.ext fun _ ↦ rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ rfl
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp]
theorem endRingEquivOfRelDense_apply {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module Rᵐᵒᵖ M]
    (hsmul : ∀ (m : M) (r : R), MulOpposite.op r • m = MulOpposite.op (ι r) • m)
    (hden : ∀ (h : H) (m : M), m ≠ 0 → ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • m ≠ 0)
    (f : Module.End Hᵐᵒᵖ M) (m : M) :
    endRingEquivOfRelDense ι hsmul hden f m = f m :=
  rfl

@[simp]
theorem endRingEquivOfRelDense_symm_apply {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M] [Module Rᵐᵒᵖ M]
    (hsmul : ∀ (m : M) (r : R), MulOpposite.op r • m = MulOpposite.op (ι r) • m)
    (hden : ∀ (h : H) (m : M), m ≠ 0 → ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op r • m ≠ 0)
    (f : Module.End Rᵐᵒᵖ M) (m : M) :
    (endRingEquivOfRelDense ι hsmul hden).symm f m = f m :=
  rfl

/-- Bridge characterizing `Submodule.IsRelDense` of `ι.rightRangeSubmodule` against
`Module.compHom M ι.op` in elementwise form. -/
theorem isRelDense_rightRangeSubmodule_iff {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M] :
    @Submodule.IsRelDense M Rᵐᵒᵖ H _ _ (rightModule ι) _ (Module.compHom M ι.op)
        (rightRangeSubmodule ι) ↔
      ∀ (h : H) (m : M), m ≠ 0 →
        ∃ r : R, h * ι r ∈ Set.range ι ∧ MulOpposite.op (ι r) • m ≠ 0 := by
  let _ := rightModule ι
  let _ := Module.compHom M ι.op
  rw [Submodule.isRelDense_iff]
  exact ⟨fun h p m hm ↦ let ⟨r, hr1, hr2⟩ := h p m hm; ⟨r.unop, hr1, hr2⟩,
    fun h p m hm ↦ let ⟨r, hr1, hr2⟩ := h p m hm; ⟨MulOpposite.op r, hr1, hr2⟩⟩

/-- Endomorphism rigidity directly from `Submodule.IsRelDense` of `ι.rightRangeSubmodule` against
`Module.compHom M ι.op`. -/
@[expose] def endRingEquivOfIsRelDense {R : Type u} {H : Type v} {M : Type w}
    [Ring R] [Ring H] (ι : R →+* H) [AddCommGroup M] [Module Hᵐᵒᵖ M]
    (hden : @Submodule.IsRelDense M Rᵐᵒᵖ H _ _ (rightModule ι) _ (Module.compHom M ι.op)
      (rightRangeSubmodule ι)) :
    Module.End Hᵐᵒᵖ M ≃+* @Module.End Rᵐᵒᵖ M _ _ (Module.compHom M ι.op) :=
  @endRingEquivOfRelDense R H M _ _ ι _ _ (Module.compHom M ι.op) (fun _ _ ↦ rfl)
    ((isRelDense_rightRangeSubmodule_iff ι).mp hden)

end RingHom

end EndomorphismRigidity

section Permanence

/-- **Prime permanence**: if `R` is a prime ring and `ι : R →+* H` makes `H` a right ring of
quotients of `R`, then `H` is a prime ring. -/
theorem IsPrimeRing.of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι) [hR : _root_.IsPrimeRing R] :
    _root_.IsPrimeRing H := by
  rw [isPrimeRing_iff_forall_mul_mul_eq_zero]
  refine ⟨hι.1.nontrivial, fun p q hpq ↦ ?_⟩
  by_contra hne
  obtain ⟨hp0, hq0⟩ := not_or.mp hne
  obtain ⟨r₁, ⟨a, ha⟩, har₁⟩ := hι.2 p p hp0
  obtain ⟨r₂, ⟨b, hb⟩, hbr₂⟩ := hι.2 q q hq0
  have ha0 : a ≠ 0 := fun h0 ↦ har₁ (by rw [← ha, h0, map_zero])
  have hb0 : b ≠ 0 := fun h0 ↦ hbr₂ (by rw [← hb, h0, map_zero])
  have hab : ∀ x : R, a * x * b = 0 := fun x ↦ hι.1 <| by
    rw [map_mul, map_mul, ha, hb, map_zero]
    calc (p * ι r₁) * ι x * (q * ι r₂)
        = (p * ι (r₁ * x) * q) * ι r₂ := by rw [map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hpq (ι (r₁ * x)), zero_mul]
  exact (hR.eq_zero_or_eq_zero hab).elim ha0 hb0

/-- **Semiprime permanence**: if `R` is a semiprime ring and `ι : R →+* H` makes `H` a right ring
of quotients of `R`, then `H` is a semiprime ring. -/
theorem IsSemiprimeRing.of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι) [hR : _root_.IsSemiprimeRing R] :
    _root_.IsSemiprimeRing H := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro p hp
  by_contra hp0
  obtain ⟨r, ⟨a, ha⟩, har⟩ := hι.2 p p hp0
  have ha0 : a ≠ 0 := fun h0 ↦ har (by rw [← ha, h0, map_zero])
  have haa : ∀ x : R, a * x * a = 0 := fun x ↦ hι.1 <| by
    rw [map_mul, map_mul, ha, map_zero]
    calc (p * ι r) * ι x * (p * ι r)
        = (p * ι (r * x) * p) * ι r := by rw [map_mul]; simp only [mul_assoc]
      _ = 0 := by rw [hp (ι (r * x)), zero_mul]
  exact ha0 (hR.eq_zero_of_forall_mul_self haa)

/-- **Simple permanence**: if `R` is a simple ring and `ι : R →+* H` makes `H` a right ring of
quotients of `R`, then `H` is a simple ring. -/
theorem IsSimpleRing.of_isRightQuotientRing {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι) [_root_.IsSimpleRing R] :
    _root_.IsSimpleRing H := by
  have _ : Nontrivial H := hι.1.nontrivial
  refine _root_.IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ ?_
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    obtain ⟨y, hyJ, hy0⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hJ : ⊥ < J)
    obtain ⟨r, ⟨a, ha⟩, har⟩ := hι.2 y y hy0
    have ha0 : a ≠ 0 := fun h0 ↦ har (by rw [← ha, h0, map_zero])
    have haJ : a ∈ J.comap ι := (TwoSidedIdeal.mem_comap ι).mpr (by
      rw [ha]; exact J.mul_mem_right y (ι r) hyJ)
    have h1 : (1 : R) ∈ J.comap ι :=
      _root_.IsSimpleRing.one_mem_of_ne_zero_mem (J.comap ι) ha0 haJ
    exact J.one_mem_iff.mp (by simpa using (TwoSidedIdeal.mem_comap ι).mp h1)

/-- If `R` is a prime ring, then `Ring.MaximalRightQuotient R` is a prime ring. -/
instance IsPrimeRing.maximalRightQuotient {R : Type u} [Ring R] [_root_.IsPrimeRing R] :
    _root_.IsPrimeRing (Ring.MaximalRightQuotient R) :=
  IsPrimeRing.of_isRightQuotientRing (Ring.toMaximalRightQuotient_isRightQuotientRing R)

/-- If `R` is a semiprime ring, then `Ring.MaximalRightQuotient R` is a semiprime ring. -/
instance IsSemiprimeRing.maximalRightQuotient {R : Type u} [Ring R] [_root_.IsSemiprimeRing R] :
    _root_.IsSemiprimeRing (Ring.MaximalRightQuotient R) :=
  IsSemiprimeRing.of_isRightQuotientRing (Ring.toMaximalRightQuotient_isRightQuotientRing R)

/-- If `R` is a simple ring, then `Ring.MaximalRightQuotient R` is a simple ring. -/
instance IsSimpleRing.maximalRightQuotient {R : Type u} [Ring R] [_root_.IsSimpleRing R] :
    _root_.IsSimpleRing (Ring.MaximalRightQuotient R) :=
  IsSimpleRing.of_isRightQuotientRing (Ring.toMaximalRightQuotient_isRightQuotientRing R)

end Permanence

section UtumiMatrixRingTheorem

/-- Entrywise application `ι.mapMatrix` preserves the property of being a right ring of
quotients. -/
theorem RingHom.IsRightQuotientRing.matrixMap {R : Type u} {H : Type v} [Ring R] [Ring H]
    {ι : R →+* H} (hι : RingHom.IsRightQuotientRing ι) (n : Type w) [Fintype n] [DecidableEq n] :
    RingHom.IsRightQuotientRing (ι.mapMatrix (m := n)) := by
  refine ⟨fun A B h ↦ Matrix.ext fun i j ↦ hι.1 (congrArg (fun M : Matrix n n H ↦ M i j) h),
    fun P X hX ↦ ?_⟩
  have hex : ∃ i₀ j₀ : n, X i₀ j₀ ≠ 0 := by
    by_contra! hzero
    exact hX (Matrix.ext fun i j ↦ hzero i j)
  obtain ⟨i₀, j₀, hX0⟩ := hex
  have hfin : ∀ (s : Finset n) (r₀ : R), X i₀ j₀ * ι r₀ ≠ 0 →
      ∃ r : R, (∀ i ∈ s, P i j₀ * ι (r₀ * r) ∈ Set.range ι) ∧ X i₀ j₀ * ι (r₀ * r) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun r₀ hr₀ ↦ ⟨1, fun _ hi ↦ (Finset.notMem_empty _ hi).elim, by simpa using hr₀⟩
    | insert a s _ ih =>
      intro r₀ hr₀
      obtain ⟨r₁, hs, hX₁⟩ := ih r₀ hr₀
      obtain ⟨u, ha, hX₂⟩ := hι.2 (P a j₀ * ι (r₀ * r₁)) (X i₀ j₀ * ι (r₀ * r₁)) hX₁
      refine ⟨r₁ * u, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · rwa [← mul_assoc, map_mul, ← mul_assoc]
        · obtain ⟨c, hc⟩ := hs i his
          exact ⟨c * u, by rw [map_mul, hc, mul_assoc, ← map_mul, mul_assoc]⟩
      · rwa [← mul_assoc, map_mul, ← mul_assoc]
  obtain ⟨r, hrP, hrX⟩ := hfin Finset.univ 1 (by simpa using hX0)
  let c : n → R := fun i ↦ (hrP i (Finset.mem_univ i)).choose
  have hc : ∀ i : n, ι (c i) = P i j₀ * ι (1 * r) :=
    fun i ↦ (hrP i (Finset.mem_univ i)).choose_spec
  refine ⟨Matrix.single j₀ j₀ (1 * r),
    ⟨Matrix.of fun i j ↦ if j = j₀ then c i else 0, ?_⟩, ?_⟩
  · ext i j
    change ((Matrix.of fun i j ↦ if j = j₀ then c i else 0).map ι) i j =
      (P * (Matrix.single j₀ j₀ (1 * r)).map ι) i j
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.map_single]
    by_cases hj : j = j₀
    · subst hj; simp [Matrix.mul_single_apply_same, hc i]
    · simp [hj, Ne.symm hj, Matrix.mul_apply, Matrix.single]
  · intro h0
    have hval := congrArg (fun M : Matrix n n H ↦ M i₀ j₀) h0
    change (X * (Matrix.single j₀ j₀ (1 * r)).map ι) i₀ j₀ = 0 at hval
    rw [Matrix.map_single, Matrix.mul_single_apply_same] at hval
    exact hrX hval

private theorem isMaximalRightQuotientRing_subsingleton {R : Type u} {Q₀ : Type v}
    [Ring R] [Ring Q₀] [Subsingleton R] (ι₀ : R →+* Q₀) (hι₀ : RingHom.IsRightQuotientRing ι₀) :
    RingHom.IsMaximalRightQuotientRing ι₀ := by
  have _ : Subsingleton Q₀ :=
    ⟨fun x y ↦ by
      have h10 : (1 : Q₀) = 0 := by rw [← map_one ι₀, ← map_zero ι₀, Subsingleton.elim (1 : R) 0]
      rw [← one_mul x, ← one_mul y, h10, zero_mul, zero_mul]⟩
  let z : {H : Type u} → [Ring H] → H →+* Q₀ := fun {H} _ ↦
    { toFun := fun _ ↦ 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
  exact ⟨hι₀, fun {H} _ _ _ ↦
    ⟨z, _root_.RingHom.ext fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ _root_.RingHom.ext fun _ ↦ Subsingleton.elim _ _⟩⟩

private lemma matrix_eq_sum_single_mul_scalar {α n : Type*} [Ring α] [Fintype n] [DecidableEq n]
    (A : Matrix n n α) :
    A = ∑ i : n, ∑ j : n, Matrix.single i j 1 * Matrix.scalar n (A i j) := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · simp
    · intro j _ hjv; simp [hjv]
    · exact fun hv ↦ absurd (Finset.mem_univ v) hv
  · intro i _ hiu
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hiu]
  · exact fun hu ↦ absurd (Finset.mem_univ u) hu

private lemma matrix_eq_sum_scalar_mul_single {α n : Type*} [Ring α] [Fintype n] [DecidableEq n]
    (A : Matrix n n α) :
    A = ∑ i : n, ∑ j : n, Matrix.scalar n (A i j) * Matrix.single i j 1 := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.single, Matrix.scalar_apply,
    Matrix.diagonal_apply]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · simp
      · intro k _ hku; simp [hku.symm]
      · exact fun hu ↦ absurd (Finset.mem_univ u) hu
    · intro j _ hjv
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hjv]
    · exact fun hv ↦ absurd (Finset.mem_univ v) hv
  · intro i _ hiu
    exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      by_cases huk : u = k
      · simp [← huk, hiu]
      · simp [huk]
  · exact fun hu ↦ absurd (Finset.mem_univ u) hu

private lemma scalar_apply_eq_sum_single_mul {α n : Type*} [Ring α] [Fintype n] [DecidableEq n]
    (A : Matrix n n α) (i₀ j₀ : n) :
    Matrix.scalar n (A i₀ j₀) = ∑ k : n, Matrix.single k i₀ 1 * A * Matrix.single j₀ k 1 := by
  have hterm : ∀ k : n,
      Matrix.single k i₀ (1 : α) * A * Matrix.single j₀ k 1 = Matrix.single k k (A i₀ j₀) :=
    fun k ↦ by rw [Matrix.single_mul_mul_single, one_mul, mul_one]
  simp_rw [hterm, Matrix.sum_single_eq_diagonal, Matrix.scalar_apply]

private lemma scalar_mul_single_one {α n : Type*} [Ring α] [Fintype n] [DecidableEq n]
    (a : α) (i j : n) :
    Matrix.scalar n a * Matrix.single i j 1 = Matrix.single i j 1 * Matrix.scalar n a := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.single, Matrix.scalar_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · by_cases hiu : i = u <;> by_cases hjv : j = v <;> simp [hiu, hjv, eq_comm]
  · intro k _ hki
    simp [hki.symm]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- **Utumi's Matrix Ring Theorem**: for any finite type `n` with decidable equality, entrywise
application `(Ring.toMaximalRightQuotient R).mapMatrix` exhibits
`Matrix n n (Ring.MaximalRightQuotient R)` as a maximal right ring of quotients of
`Matrix n n R`. -/
theorem Ring.toMaximalRightQuotient_mapMatrix_isMaximalRightQuotientRing
    (R : Type u) [Ring R] (n : Type w) [Fintype n] [DecidableEq n] :
    RingHom.IsMaximalRightQuotientRing
      ((Ring.toMaximalRightQuotient R).mapMatrix (m := n)) := by
  by_cases hn : Nonempty n
  · set Q := Ring.MaximalRightQuotient R
    set Q' := Ring.MaximalRightQuotient (Matrix n n R)
    set jR := Ring.toMaximalRightQuotient R
    set j' := Ring.toMaximalRightQuotient (Matrix n n R)
    set ι₀ : Matrix n n R →+* Matrix n n Q := jR.mapMatrix
    have hι₀ : RingHom.IsRightQuotientRing ι₀ :=
      (Ring.toMaximalRightQuotient_isRightQuotientRing R).matrixMap n
    obtain ⟨σ, hσ, _⟩ :=
      (Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Matrix n n R)).2 ι₀ hι₀
    have hσ_inj : Function.Injective σ :=
      hι₀.injective_of_comp (by rw [hσ]; exact Ring.toMaximalRightQuotient_injective _)
    let e : n → n → Q' := fun i j ↦ j' (Matrix.single i j 1)
    have he_single : ∀ i j : n, σ (Matrix.single i j 1) = e i j := fun i j ↦ by
      have hmap : ι₀ (Matrix.single i j 1) = Matrix.single i j (1 : Q) := by
        change (Matrix.single i j (1 : R)).map jR = _
        rw [Matrix.map_single, map_one]
      rw [← hmap, ← _root_.RingHom.comp_apply σ ι₀, hσ]
    have he_mul : ∀ u v w z : n, e u v * e w z = if v = w then e u z else 0 := fun u v w z ↦ by
      change j' (Matrix.single u v 1) * j' (Matrix.single w z 1) = _
      rw [← map_mul j']
      split_ifs with hvw
      · subst hvw; rw [Matrix.single_mul_single_same, mul_one]
      · simp [hvw]
    let C : Subring Q' :=
      { carrier := {c : Q' | ∀ i j : n, c * e i j = e i j * c}
        mul_mem' := fun {a b} ha hb i j ↦ by
          rw [mul_assoc, hb i j, ← mul_assoc, ha i j, mul_assoc]
        one_mem' := fun i j ↦ by rw [one_mul, mul_one]
        add_mem' := fun {a b} ha hb i j ↦ by rw [add_mul, mul_add, ha i j, hb i j]
        zero_mem' := fun i j ↦ by rw [zero_mul, mul_zero]
        neg_mem' := fun {a} ha i j ↦ by rw [neg_mul, mul_neg, ha i j] }
    let κ : Q →+* C :=
      (σ.comp (Matrix.scalar n)).codRestrict C fun q i j ↦ by
        change σ (Matrix.scalar n q) * e i j = e i j * σ (Matrix.scalar n q)
        have hsq : Matrix.scalar n q * Matrix.single i j 1 =
            Matrix.single i j 1 * Matrix.scalar n q := scalar_mul_single_one q i j
        rw [← he_single i j, ← map_mul σ, hsq, map_mul σ]
    let κ₀ : R →+* C := κ.comp jR
    have hκ₀_val : ∀ r : R, (κ₀ r : Q') = j' (Matrix.scalar n r) := fun r ↦ by
      have hsc : ι₀ (Matrix.scalar n r) = Matrix.scalar n (jR r) := by
        ext i j; by_cases hij : i = j <;> simp [ι₀, hij]
      change σ (Matrix.scalar n (jR r)) = j' (Matrix.scalar n r)
      rw [← hsc, ← _root_.RingHom.comp_apply σ ι₀, hσ]
    have hκ₀ : RingHom.IsRightQuotientRing κ₀ := by
      refine ⟨fun r₁ r₂ h ↦ Matrix.scalar_inj.mp (Ring.toMaximalRightQuotient_injective
          (Matrix n n R) ?_), fun p q hq ↦ ?_⟩
      · simpa only [hκ₀_val] using congrArg Subtype.val h
      · obtain ⟨A, ⟨B, hB⟩, hqA⟩ := (Ring.toMaximalRightQuotient_isRightQuotientRing _).2
          p.val q.val (fun h0 ↦ hq (Subtype.ext h0))
        have hsum_j' : j' A = ∑ i : n, ∑ j : n, e i j * j' (Matrix.scalar n (A i j)) := by
          conv_lhs => rw [matrix_eq_sum_single_mul_scalar A]
          simp only [map_sum, map_mul, e]
        have hex_term : ∃ i₀ j₀ : n, q.val * (e i₀ j₀ * j' (Matrix.scalar n (A i₀ j₀))) ≠ 0 := by
          by_contra! hzero
          apply hqA
          rw [hsum_j', Finset.mul_sum]
          exact Finset.sum_eq_zero fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun j _ ↦ hzero i j
        obtain ⟨i₀, j₀, hterm⟩ := hex_term
        refine ⟨A i₀ j₀, ⟨B i₀ j₀, Subtype.ext ?_⟩, fun h0 ↦ hterm ?_⟩
        · symm
          change p.val * (κ₀ (A i₀ j₀) : Q') = (κ₀ (B i₀ j₀) : Q')
          rw [hκ₀_val, hκ₀_val, scalar_apply_eq_sum_single_mul A i₀ j₀,
            scalar_apply_eq_sum_single_mul B i₀ j₀, map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, p.property k i₀,
            mul_assoc (e k i₀), ← hB, map_mul, map_mul]
        · have hval : q.val * (κ₀ (A i₀ j₀) : Q') = 0 := congrArg Subtype.val h0
          rw [hκ₀_val] at hval
          rw [← mul_assoc, q.property i₀ j₀, mul_assoc, hval, mul_zero]
    obtain ⟨ρ, hρ, _⟩ := existsUnique_ringHom_of_isRationallyComplete hκ₀
      (Ring.toMaximalRightQuotient_isRightQuotientRing R)
      (fun q r ↦ (Ring.mul_toMaximalRightQuotient q r).symm)
    have hρr : ∀ r : R, ρ (κ₀ r) = jR r := DFunLike.congr_fun hρ
    have hκρ : κ.comp ρ = _root_.RingHom.id C := by
      ext c
      by_contra hne
      have hcne : κ (ρ c) ≠ c := fun h0 ↦ hne (congrArg Subtype.val h0)
      obtain ⟨r, ⟨a, ha⟩, har⟩ := hκ₀.2 c (κ (ρ c) - c) (sub_ne_zero.mpr hcne)
      apply har
      calc (κ (ρ c) - c) * κ₀ r
          = κ (ρ c) * κ (ρ (κ₀ r)) - κ₀ a := by
            rw [sub_mul, hρr r, ← ha]; rfl
        _ = κ (ρ (κ₀ a)) - κ₀ a := by rw [← map_mul κ, ← map_mul ρ, ← ha]
        _ = 0 := by
          have hκ₀a : κ (jR a) = κ₀ a := rfl
          rw [hρr a, hκ₀a, sub_self]
    have hσ_surj : Function.Surjective σ := fun y ↦ by
      let c : n → n → C := fun i j ↦
        ⟨∑ k : n, e k i * y * e j k, fun a b ↦ by
          rw [Finset.sum_mul, Finset.mul_sum]
          have hL : ∑ k : n, e k i * y * e j k * e a b = e a i * y * e j b := by
            rw [Finset.sum_eq_single a]
            · simp [mul_assoc, he_mul]
            · intro k _ hka; simp [mul_assoc, he_mul, hka]
            · exact fun ha' ↦ absurd (Finset.mem_univ a) ha'
          have hR : ∑ k : n, e a b * (e k i * y * e j k) = e a i * y * e j b := by
            rw [Finset.sum_eq_single b]
            · simp [← mul_assoc, he_mul]
            · intro k _ hkb; simp [← mul_assoc, he_mul, hkb.symm]
            · exact fun hb' ↦ absurd (Finset.mem_univ b) hb'
          rw [hL, hR]⟩
      refine ⟨Matrix.of fun i j ↦ ρ (c i j), ?_⟩
      rw [matrix_eq_sum_scalar_mul_single (Matrix.of fun i j ↦ ρ (c i j)), map_sum]
      have hterm : ∀ i j : n,
          σ (Matrix.scalar n (ρ (c i j)) * Matrix.single i j 1) = e i i * y * e j j := by
        intro i j
        rw [map_mul, he_single i j,
          show σ (Matrix.scalar n (ρ (c i j))) = (c i j : Q') from
            congrArg Subtype.val (DFunLike.congr_fun hκρ (c i j))]
        change (∑ k : n, e k i * y * e j k) * e i j = e i i * y * e j j
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · simp [mul_assoc, he_mul]
        · intro k _ hki; simp [mul_assoc, he_mul, hki]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi
      have hsum_id : ∑ i : n, e i i = 1 := by
        change ∑ i : n, j' (Matrix.single i i 1) = 1
        rw [← map_sum j', Matrix.sum_single_one, map_one]
      calc ∑ i : n, σ (∑ j : n, Matrix.scalar n (ρ (c i j)) * Matrix.single i j 1)
          = ∑ i : n, ∑ j : n, e i i * y * e j j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ hterm i j
        _ = (∑ i : n, e i i) * y * (∑ j : n, e j j) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
        _ = y := by rw [hsum_id, one_mul, mul_one]
    let eQ : Q' ≃+* Matrix n n Q := (RingEquiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩).symm
    have heQ : eQ.toRingHom.comp j' = ι₀ := by
      ext M i j
      exact congrArg (fun Z : Matrix n n Q ↦ Z i j)
        ((RingEquiv.ofBijective σ ⟨hσ_inj, hσ_surj⟩).symm_apply_eq.mpr
          (DFunLike.congr_fun hσ M).symm)
    rw [← heQ]
    exact isMaximalRightQuotientRing_of_ringEquiv
      (Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Matrix n n R)) eQ
  · let _ : Subsingleton (Matrix n n R) := ⟨fun _ _ ↦ Matrix.ext fun i _ ↦ (hn ⟨i⟩).elim⟩
    exact isMaximalRightQuotientRing_subsingleton _
      ((Ring.toMaximalRightQuotient_isRightQuotientRing R).matrixMap n)

/-- **Utumi's Matrix Ring Theorem (canonical equivalence)**:
`Ring.MaximalRightQuotient (Matrix n n R) ≃+* Matrix n n (Ring.MaximalRightQuotient R)`
commuting with the canonical embeddings of `Matrix n n R`. -/
noncomputable def Ring.maximalRightQuotientMatrixEquiv
    (R : Type u) [Ring R] (n : Type w) [Fintype n] [DecidableEq n] :
    Ring.MaximalRightQuotient (Matrix n n R) ≃+* Matrix n n (Ring.MaximalRightQuotient R) :=
  ((Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Matrix n n R)).unique_ringEquiv
    (Ring.toMaximalRightQuotient_mapMatrix_isMaximalRightQuotientRing R n)).choose

/-- `Ring.maximalRightQuotientMatrixEquiv R n` intertwines
`Ring.toMaximalRightQuotient (Matrix n n R)` with
`(Ring.toMaximalRightQuotient R).mapMatrix`. -/
theorem Ring.maximalRightQuotientMatrixEquiv_comp_toMaximalRightQuotient
    (R : Type u) [Ring R] (n : Type w) [Fintype n] [DecidableEq n] :
    (Ring.maximalRightQuotientMatrixEquiv R n).toRingHom.comp
        (Ring.toMaximalRightQuotient (Matrix n n R)) =
      (Ring.toMaximalRightQuotient R).mapMatrix :=
  ((Ring.toMaximalRightQuotient_isMaximalRightQuotientRing (Matrix n n R)).unique_ringEquiv
    (Ring.toMaximalRightQuotient_mapMatrix_isMaximalRightQuotientRing R n)).choose_spec.1

/-- Inverse form of `Ring.maximalRightQuotientMatrixEquiv_comp_toMaximalRightQuotient`. -/
theorem Ring.maximalRightQuotientMatrixEquiv_symm_comp_mapMatrix
    (R : Type u) [Ring R] (n : Type w) [Fintype n] [DecidableEq n] :
    (Ring.maximalRightQuotientMatrixEquiv R n).symm.toRingHom.comp
        ((Ring.toMaximalRightQuotient R).mapMatrix (m := n)) =
      Ring.toMaximalRightQuotient (Matrix n n R) := by
  ext M
  have h := DFunLike.congr_fun
    (Ring.maximalRightQuotientMatrixEquiv_comp_toMaximalRightQuotient R n) M
  exact (Ring.maximalRightQuotientMatrixEquiv R n).symm_apply_eq.mpr h.symm

end UtumiMatrixRingTheorem

/-! ### 4. Concrete Arithmetic and Matrix Witnesses -/

section ConcreteWitnesses

/-- The canonical inclusion `ℤ →+* ℚ` makes `ℚ` a right ring of quotients of `ℤ`. -/
theorem Int.castRingHom_isRightQuotientRing :
    RingHom.IsRightQuotientRing (_root_.Int.castRingHom ℚ) := by
  refine ⟨_root_.Int.cast_injective, fun p q hq ↦ ?_⟩
  have hden0 : (p.den : ℤ) ≠ 0 := _root_.Int.natCast_ne_zero.mpr p.pos.ne'
  refine ⟨(p.den : ℤ), ⟨p.num, ?_⟩, ?_⟩
  · change ((p.num : ℤ) : ℚ) = p * ((p.den : ℤ) : ℚ)
    exact (Rat.mul_den_eq_num p).symm
  · change q * ((p.den : ℤ) : ℚ) ≠ 0
    exact mul_ne_zero hq (_root_.Int.cast_ne_zero.mpr hden0)

/-- The canonical inclusion `ℤ →+* ℚ` makes `ℚ` a maximal right ring of quotients of `ℤ`. -/
theorem Int.castRingHom_isMaximalRightQuotientRing :
    RingHom.IsMaximalRightQuotientRing (_root_.Int.castRingHom ℚ) := by
  have hmod :
      @Module.IsRationallyComplete ℤᵐᵒᵖ ℚ _ _ (RingHom.rightModule (_root_.Int.castRingHom ℚ)) := by
    let _ : Module ℤᵐᵒᵖ ℚ := RingHom.rightModule (_root_.Int.castRingHom ℚ)
    refine Module.IsRationallyComplete.mk fun {F} _ _ g hg hden y ↦ ?_
    have hsmul_Q : ∀ (z : ℤ) (q : ℚ), z • q = MulOpposite.op z • q := fun z q ↦ by
      change (z : ℚ) * q = q * (z : ℚ)
      exact mul_comm _ _
    have hsmul_F : ∀ (z : ℤ) (x : F), z • x = MulOpposite.op z • x := fun z x ↦ by
      have hz : (z • (1 : ℤᵐᵒᵖ)) = MulOpposite.op z := by
        rw [zsmul_eq_mul, mul_one]; rfl
      rw [← hz, smul_one_smul]
    let gZ : ℚ →ₗ[ℤ] F :=
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun z q ↦ by
          rw [_root_.RingHom.id_apply, hsmul_Q z q, g.map_smul, ← hsmul_F z (g q)] }
    have hdenZ : Submodule.IsDenseSubmodule (LinearMap.range gZ) := by
      rw [Submodule.isDenseSubmodule_iff]
      intro m x hx
      obtain ⟨r, ⟨q, hq⟩, hrx⟩ := Submodule.isDenseSubmodule_iff.mp hden m x hx
      refine ⟨r.unop, ⟨q, ?_⟩, ?_⟩
      · change gZ q = r.unop • m
        rw [hsmul_F, MulOpposite.op_unop]
        exact hq
      · change r.unop • x ≠ 0
        rwa [hsmul_F, MulOpposite.op_unop]
    exact Rat.instIsRationallyCompleteInt.surjective_of_isDenseSubmodule_range gZ hg hdenZ y
  exact (RingHom.isMaximalRightQuotientRing_iff_isRationallyComplete_rightModule
    Int.castRingHom_isRightQuotientRing).mpr hmod

/-- Concrete computation of the maximal right quotient ring of `ℤ`:
`Ring.MaximalRightQuotient ℤ ≃+* ℚ`. -/
noncomputable def Ring.maximalRightQuotientIntEquivRat : Ring.MaximalRightQuotient ℤ ≃+* ℚ :=
  ((Ring.toMaximalRightQuotient_isMaximalRightQuotientRing ℤ).unique_ringEquiv
    Int.castRingHom_isMaximalRightQuotientRing).choose

/-- The subring of $2 \times 2$ upper-triangular matrices over `ℚ`. -/
@[expose] def Ring.upperTriangularMatrixSubring : Subring (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {M | M 1 0 = 0}
  mul_mem' {A B} hA hB := by
    change (A * B) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, show A 1 0 = 0 from hA, show B 1 0 = 0 from hB]
  one_mem' := by simp
  add_mem' {A B} hA hB := by
    change A 1 0 + B 1 0 = 0
    rw [show A 1 0 = 0 from hA, show B 1 0 = 0 from hB, add_zero]
  zero_mem' := rfl
  neg_mem' {A} hA := by
    change -A 1 0 = 0
    rw [show A 1 0 = 0 from hA, neg_zero]

@[simp]
theorem Ring.mem_upperTriangularMatrixSubring_iff {M : Matrix (Fin 2) (Fin 2) ℚ} :
    M ∈ Ring.upperTriangularMatrixSubring ↔ M 1 0 = 0 := Iff.rfl

/-- `Matrix (Fin 2) (Fin 2) ℚ` is a right ring of quotients of its $2 \times 2$
upper-triangular subring `Ring.upperTriangularMatrixSubring`. -/
theorem Ring.upperTriangularMatrixSubring_isRightQuotientRing :
    Subring.IsRightQuotientRing Ring.upperTriangularMatrixSubring := by
  rw [Subring.isRightQuotientRing_iff]
  intro P Q hQ
  have hex : ∃ i j : Fin 2, Q i j ≠ 0 := by
    by_contra! hzero
    exact hQ (Matrix.ext fun i j ↦ hzero i j)
  obtain ⟨i, j, hQij⟩ := hex
  refine ⟨Matrix.single j 1 1, by simp [Matrix.single], by simp [Matrix.mul_apply, Matrix.single],
    fun h0 ↦ hQij ?_⟩
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M i 1) h0
  rwa [Matrix.mul_single_apply_same, mul_one] at hij

/-- Counterexample showing the converses of prime, semiprime, and simple permanence fail:
`Matrix (Fin 2) (Fin 2) ℚ` is a right ring of quotients of `Ring.upperTriangularMatrixSubring`
that is simple (hence prime and semiprime), whereas `Ring.upperTriangularMatrixSubring` is not
semiprime (and hence neither prime nor simple). -/
theorem Ring.not_isSemiprimeRing_upperTriangularMatrixSubring :
    ¬ _root_.IsSemiprimeRing Ring.upperTriangularMatrixSubring := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro h
  let a : Ring.upperTriangularMatrixSubring := ⟨Matrix.single 0 1 1, by simp [Matrix.single]⟩
  have ha0 : a = 0 := h a fun r ↦ Subtype.ext <| by
    change (Matrix.single 0 1 (1 : ℚ)) * r.val * Matrix.single 0 1 1 = 0
    rw [Matrix.single_mul_mul_single, one_mul, mul_one,
      Ring.mem_upperTriangularMatrixSubring_iff.mp r.property, Matrix.single_zero]
  have h1 : (a.val 0 1 : ℚ) = 0 :=
    congrArg (fun M : Ring.upperTriangularMatrixSubring ↦ M.val 0 1) ha0
  simp [a] at h1

end ConcreteWitnesses

end PaperLib
