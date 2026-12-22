module

public import PaperLib.Algebra.LieSuperalgebra.FreePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Basic

import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# Central-Ideal Exact Sequence and Epicenter Criterion for the Schur Multiplier

The five-term exact sequence for a central graded ideal `H ≤ Z(L)` of a Lie superalgebra `(L, ℒ)`
over an arbitrary commutative ring `R`,
```
  (L ⧸ [L, L]) ⊗[R] H —→ M(L) —→ M(L ⧸ H) —→ H ⊓ [L, L] —→ 0,
```
together with the epicenter criterion characterizing `H ≤ Z^*(L)` by the vanishing of
`centralExtensionMap`.

## Main declarations

- `LieSuperalgebra.centralExtensionMap`, `LieSuperalgebra.centralExtensionMap_tmul`: the map
  `(L ⧸ [L, L]) ⊗[R] H →ₗ[R] M(L)`.
- `LieSuperalgebra.quotientMultiplierMap`: the induced map `M(L) →ₗ[R] M(L ⧸ H)`.
- `LieSuperalgebra.transgressionMap`, `LieSuperalgebra.transgressionMap_surjective`: the
  transgression map `M(L ⧸ H) →ₗ[R] H ⊓ [L, L]` and its surjectivity.
- `LieSuperalgebra.range_quotientMultiplierMap_eq_ker_transgressionMap`,
  `LieSuperalgebra.range_centralExtensionMap_eq_ker_quotientMultiplierMap`: exactness at
  `M(L ⧸ H)` and `M(L)`.
- `LieSuperalgebra.le_epicenter_iff_range_centralExtensionMap_eq_bot`: `H ≤ epicenter ℒ` if and
  only if `LinearMap.range (centralExtensionMap P hH hHZ) = ⊥`.

## References

* Ibrahem Yakzan Hasan, Rudra Narayan Padhan, *Finite-dimensional nilpotent Lie superalgebras of
  class two and skew-supersymmetric bilinear maps*, arXiv:2303.15088 (2023) (source licensed
  under CC0 1.0).
-/

public section

universe u

open Superalgebra
open LieSuperalgebra hiding Module Subalgebra Equiv
open scoped TensorProduct

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [_root_.Module R M]
    [AddCommGroup N] [_root_.Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) =
      u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_eq_zero_of_mem_center_right {R L : Type*} [CommRing R] [AddCommGroup L]
    [_root_.Module R L] (ℒ : ZMod 2 →
      Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (x : L) {y : L} (hy : y ∈ centerSubmodule ℒ) : bracket ℒ x y = 0 := by
  have hhom : ∀ {i j : ZMod 2} {a b : L},
      a ∈ ℒ i → b ∈ ℒ j → b ∈ centerSubmodule ℒ → bracket ℒ a b = 0 :=
    fun {i j a b} ha hb hbZ ↦ by
      rw [bracket_skew ha hb, (mem_centerSubmodule_iff ℒ).mp hbZ a, smul_zero, neg_zero]
  rw [← proj_zero_add_proj_one ℒ x, ← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply]
  rw [hhom (proj_mem ℒ 0 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 0 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 0 y) (isGradedSubmodule_centerSubmodule ℒ 0 y hy),
      hhom (proj_mem ℒ 1 x) (proj_mem ℒ 1 y) (isGradedSubmodule_centerSubmodule ℒ 1 y hy)]
  simp

namespace LieSuperalgebra

/-! ### Central-ideal exact sequence and epicenter characterization -/

section CentralIdealSequence
variable {R L F F₁ F₂ : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
  [AddCommGroup F] [_root_.Module R F] [AddCommGroup F₁] [_root_.Module R F₁] [AddCommGroup F₂]
    [_root_.Module R F₂]
  {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
  {ℱ₁ : ZMod 2 → Submodule R F₁} {ℱ₂ : ZMod 2 → Submodule R F₂}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]
  [DirectSum.Decomposition ℱ₁] [LieSuperalgebra R ℱ₁]
  [DirectSum.Decomposition ℱ₂] [LieSuperalgebra R ℱ₂]

private lemma bracket_mem_ker_of_mem_comap_center (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hHZ : H ≤ centerSubmodule ℒ) (x : F) {s : F} (hs : P.π s ∈ H) :
    bracket ℱ x s ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule :=
  ⟨bracket_mem_derivedSubmodule ℱ x s,
   P.π.mem_kerSubmodule_iff.mpr (by
     rw [P.π.map_bracket]
     exact bracket_eq_zero_of_mem_center_right ℒ (P.π x) (hHZ hs))⟩

private lemma bracket_derived_comap_center_mem (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ)
    {d : F} (hd : d ∈ derivedSubmodule ℱ) {s : F} (hs : P.π s ∈ H) :
    bracket ℱ d s ∈ bracketIdeal ℱ P.π.kerSubmodule := by
  have hhom : ∀ {i j k : ZMod 2} {a b c : F},
      a ∈ ℱ i → b ∈ ℱ j → c ∈ ℱ k → P.π c ∈ H →
        bracket ℱ (bracket ℱ a b) c ∈ bracketIdeal ℱ P.π.kerSubmodule :=
    fun {i j k a b c} ha hb _ hcH ↦ by
      have hjac : bracket ℱ (bracket ℱ a b) c =
          bracket ℱ a (bracket ℱ b c) - koszulSign i j • bracket ℱ b (bracket ℱ a c) :=
        eq_sub_of_add_eq (bracket_jacobi c ha hb).symm
      rw [hjac, Units.smul_def]
      exact sub_mem
        (bracket_mem_bracketIdeal ℱ a (bracket_mem_ker_of_mem_comap_center P hHZ b hcH).2)
        (zsmul_mem
          (bracket_mem_bracketIdeal ℱ b (bracket_mem_ker_of_mem_comap_center P hHZ a hcH).2) _)
  have hprojH : ∀ (k : ZMod 2), P.π (proj ℱ k s) ∈ H := fun k ↦ by
    rw [← P.π.proj_map k s]
    exact hH.isGradedSubmodule k (P.π s) hs
  rw [derivedSubmodule_def] at hd
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
    rw [map_add, LinearMap.add_apply]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hu) hd
  rintro _ ⟨a, b, rfl⟩
  rw [← proj_zero_add_proj_one ℱ a, ← proj_zero_add_proj_one ℱ b, ← proj_zero_add_proj_one ℱ s]
  simp only [map_add, LinearMap.add_apply]
  refine add_mem (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_))
    (add_mem (add_mem ?_ ?_) (add_mem ?_ ?_)) <;>
    exact hhom (proj_mem ℱ _ _) (proj_mem ℱ _ _) (proj_mem ℱ _ _) (hprojH _)

private noncomputable def centralExtensionPre (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hHZ : H ≤ centerSubmodule ℒ) :
    F →ₗ[R] ↥H →ₗ[R] schurMultiplier P := by
  have hmk_indep : ∀ (x : F) (z : ↥H) (s₁ s₂ : F) (hs₁ : P.π s₁ = z.val) (hs₂ : P.π s₂ = z.val),
      schurMultiplier.mk P ⟨bracket ℱ x s₁, bracket_mem_ker_of_mem_comap_center P hHZ x
        (hs₁ ▸ z.property)⟩ =
      schurMultiplier.mk P ⟨bracket ℱ x s₂, bracket_mem_ker_of_mem_comap_center P hHZ x
        (hs₂ ▸ z.property)⟩ := fun x z s₁ s₂ hs₁ hs₂ ↦ by
    refine (schurMultiplier.mk_eq_iff P _ _).mpr ?_
    change bracket ℱ x s₁ - bracket ℱ x s₂ ∈ bracketIdeal ℱ P.π.kerSubmodule
    rw [← map_sub]
    refine bracket_mem_bracketIdeal ℱ x ?_
    rw [Hom.mem_kerSubmodule_iff, map_sub, hs₁, hs₂, sub_self]
  refine
    { toFun := fun x ↦
        { toFun := fun z ↦
            let s := Classical.choose (P.surjective z.val)
            have hs : P.π s = z.val := Classical.choose_spec (P.surjective z.val)
            schurMultiplier.mk P ⟨bracket ℱ x s,
              bracket_mem_ker_of_mem_comap_center P hHZ x (hs ▸ z.property)⟩
          map_add' := fun z₁ z₂ ↦ by
            let s₁ := Classical.choose (P.surjective z₁.val)
            have hs₁ : P.π s₁ = z₁.val := Classical.choose_spec (P.surjective z₁.val)
            let s₂ := Classical.choose (P.surjective z₂.val)
            have hs₂ : P.π s₂ = z₂.val := Classical.choose_spec (P.surjective z₂.val)
            have hs₁₂ : P.π (s₁ + s₂) = (z₁ + z₂).val := by
              rw [map_add, hs₁, hs₂]; rfl
            exact (hmk_indep x (z₁ + z₂) _ (s₁ + s₂)
              (Classical.choose_spec (P.surjective (z₁ + z₂).val)) hs₁₂).trans
              ((congrArg (schurMultiplier.mk P)
                (Subtype.ext (map_add (bracket ℱ x) s₁ s₂))).trans
                (schurMultiplier.mk_add P _ _))
          map_smul' := fun r z ↦ by
            let s := Classical.choose (P.surjective z.val)
            have hs : P.π s = z.val := Classical.choose_spec (P.surjective z.val)
            have hrs : P.π (r • s) = (r • z).val := by
              rw [map_smul, hs]; rfl
            rw [RingHom.id_apply]
            exact (hmk_indep x (r • z) _ (r • s)
              (Classical.choose_spec (P.surjective (r • z).val)) hrs).trans
              ((congrArg (schurMultiplier.mk P)
                (Subtype.ext (map_smul (bracket ℱ x) r s))).trans
                (schurMultiplier.mk_smul P r _)) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun z ↦
        (congrArg (schurMultiplier.mk P) (Subtype.ext (by simp))).trans
          (schurMultiplier.mk_add P _ _)
      map_smul' := fun r x ↦ LinearMap.ext fun z ↦
        (congrArg (schurMultiplier.mk P) (Subtype.ext (by simp))).trans
          (schurMultiplier.mk_smul P r _) }

private lemma centralExtensionPre_apply (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hHZ : H ≤ centerSubmodule ℒ)
    (x : F) {s : F} (hs : P.π s ∈ H) :
    centralExtensionPre P hHZ x ⟨P.π s, hs⟩ =
      schurMultiplier.mk P ⟨bracket ℱ x s, bracket_mem_ker_of_mem_comap_center P hHZ x hs⟩ := by
  dsimp [centralExtensionPre]
  let s₀ := Classical.choose (P.surjective (P.π s))
  have hs₀ : P.π s₀ = P.π s := Classical.choose_spec (P.surjective (P.π s))
  refine (schurMultiplier.mk_eq_iff P _ _).mpr ?_
  change bracket ℱ x s₀ - bracket ℱ x s ∈ bracketIdeal ℱ P.π.kerSubmodule
  rw [← map_sub]
  exact bracket_mem_bracketIdeal ℱ x (P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hs₀, sub_self]))

private lemma centralExtensionPre_eq_zero_of_mem_derived (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ)
    {x : F} (hx : P.π x ∈ derivedSubmodule ℒ) :
    centralExtensionPre P hHZ x = 0 := by
  rw [← P.π.map_derivedSubmodule_eq_of_surjective P.surjective] at hx
  rcases hx with ⟨d, hd, hdx⟩
  have hdx' : P.π d = P.π x := hdx
  have hr : x - d ∈ P.π.kerSubmodule :=
    P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hdx', sub_self])
  ext z
  rcases P.surjective z.val with ⟨s, hs⟩
  have hz : z = ⟨P.π s, hs ▸ z.property⟩ := Subtype.ext hs.symm
  rw [hz, centralExtensionPre_apply, LinearMap.zero_apply, schurMultiplier.mk_eq_zero_iff]
  change bracket ℱ x s ∈ bracketIdeal ℱ P.π.kerSubmodule
  have hsplit : bracket ℱ x s = bracket ℱ d s + bracket ℱ (x - d) s := by
    rw [← LinearMap.add_apply, ← map_add, add_sub_cancel]
  rw [hsplit]
  exact add_mem
    (bracket_derived_comap_center_mem P hH hHZ hd (hs ▸ z.property))
    (bracket_mem_bracketIdeal_right ℱ P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule hr s)

private noncomputable def abelQuotEquiv (P : FreePresentation ℒ ℱ) :
    (F ⧸ (derivedSubmodule ℒ).comap P.π.toLinearMap) ≃ₗ[R] (L ⧸ derivedSubmodule ℒ) :=
  let K := (derivedSubmodule ℒ).comap P.π.toLinearMap
  let g : (F ⧸ K) →ₗ[R] (L ⧸ derivedSubmodule ℒ) :=
    K.liftQ ((derivedSubmodule ℒ).mkQ.comp P.π.toLinearMap) fun _ hx ↦
      (LinearMap.mem_ker).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hx)
  LinearEquiv.ofBijective g
    ⟨fun q₁ q₂ ↦ Submodule.Quotient.induction_on K q₁ fun x₁ ↦
      Submodule.Quotient.induction_on K q₂ fun x₂ h ↦ by
        rw [Submodule.Quotient.eq, Submodule.mem_comap, map_sub]
        have h'' : (derivedSubmodule ℒ).mkQ (P.π x₁) = (derivedSubmodule ℒ).mkQ (P.π x₂) := h
        have h' : (derivedSubmodule ℒ).mkQ (P.π x₁ - P.π x₂) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr h''
        exact (Submodule.Quotient.mk_eq_zero _).mp h',
     fun q ↦ Submodule.Quotient.induction_on (derivedSubmodule ℒ) q fun l ↦ by
      rcases P.surjective l with ⟨x, rfl⟩
      exact ⟨K.mkQ x, rfl⟩⟩

/-- Canonical `R`-linear map `(L ⧸ [L, L]) ⊗[R] H →ₗ[R] M(L)` in the central-ideal exact sequence
sending `(π(x) + [L, L]) ⊗ π(s)` to `[x, s] + [F, R]` for `H ≤ Z(L)`. -/
noncomputable def centralExtensionMap (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    (L ⧸ derivedSubmodule ℒ) ⊗[R] ↥H →ₗ[R] schurMultiplier P :=
  TensorProduct.lift
    ((((derivedSubmodule ℒ).comap P.π.toLinearMap).liftQ (centralExtensionPre P hHZ)
      (fun _ hx ↦ LinearMap.mem_ker.mpr
        (centralExtensionPre_eq_zero_of_mem_derived P hH hHZ hx))).comp
      (abelQuotEquiv P).symm.toLinearMap)

/-- Evaluation of `centralExtensionMap` on a pure tensor `(π(x) + [L, L]) ⊗ π(s)`. -/
@[simp] theorem centralExtensionMap_tmul (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ)
    (x : F) {s : F} (hs : P.π s ∈ H) :
    centralExtensionMap P hH hHZ
      ((Submodule.Quotient.mk (P.π x) : L ⧸ derivedSubmodule ℒ) ⊗ₜ[R] ⟨P.π s, hs⟩) =
      schurMultiplier.mk P ⟨bracket ℱ x s,
        Submodule.mem_inf.mpr ⟨bracket_mem_derivedSubmodule ℱ x s,
         P.π.mem_kerSubmodule_iff.mpr (by
           rw [P.π.map_bracket]
           exact bracket_eq_zero_of_mem_center_right ℒ (P.π x) (hHZ hs))⟩⟩ := by
  have heq : (abelQuotEquiv P).symm
      (Submodule.Quotient.mk (P.π x) : L ⧸ derivedSubmodule ℒ) =
      ((derivedSubmodule ℒ).comap P.π.toLinearMap).mkQ x :=
    (abelQuotEquiv P).symm_apply_eq.mpr rfl
  rw [centralExtensionMap, TensorProduct.lift.tmul, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, heq]
  exact centralExtensionPre_apply P hHZ x hs

private lemma mem_quotient_ker_iff (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (x : F) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    x ∈ (P.quotient hH).π.kerSubmodule ↔ P.π x ∈ H := by
  intro _ _
  rw [Hom.mem_kerSubmodule_iff, FreePresentation.quotient_π_apply, mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Canonical `R`-linear map `M(L) →ₗ[R] M(L ⧸ H)` induced by the quotient presentation
`P.quotient hH`. -/
def quotientMultiplierMap (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    schurMultiplier P →ₗ[R] schurMultiplier (P.quotient hH) :=
  let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hH
  have hker : P.π.kerSubmodule ≤ (P.quotient hH).π.kerSubmodule := fun x hx ↦
    (mem_quotient_ker_iff P hH x).mpr (by rw [P.π.mem_kerSubmodule_iff.mp hx]; exact zero_mem H)
  Submodule.mapQ
    ((bracketIdeal ℱ P.π.kerSubmodule).comap (derivedSubmodule ℱ ⊓ P.π.kerSubmodule).subtype)
    ((bracketIdeal ℱ (P.quotient hH).π.kerSubmodule).comap
      (derivedSubmodule ℱ ⊓ (P.quotient hH).π.kerSubmodule).subtype)
    (Submodule.inclusion (inf_le_inf_left _ hker))
    (fun _ hx ↦ bracketIdeal_mono ℱ hker hx)

private lemma quotientMultiplierMap_mk (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (x : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    quotientMultiplierMap P hH (schurMultiplier.mk P x) =
      schurMultiplier.mk (P.quotient hH) ⟨x.val, x.property.1,
        (mem_quotient_ker_iff P hH x.val).mpr
          (by rw [P.π.mem_kerSubmodule_iff.mp x.property.2]; exact zero_mem H)⟩ := by
  intro _ _
  rw [schurMultiplier.mk_def, schurMultiplier.mk_def]
  rfl

/-- Canonical transgression map `M(L ⧸ H) →ₗ[R] H ⊓ [L, L]` sending `x + [F, S]` to `π(x)` for a
central ideal `H ≤ Z(L)`. -/
def transgressionMap (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    schurMultiplier (P.quotient hH) →ₗ[R] ↥(H ⊓ derivedSubmodule ℒ) :=
  let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℒ hH
  ((bracketIdeal ℱ (P.quotient hH).π.kerSubmodule).comap
      (derivedSubmodule ℱ ⊓ (P.quotient hH).π.kerSubmodule).subtype).liftQ
    ((P.π.toLinearMap.comp
      (derivedSubmodule ℱ ⊓ (P.quotient hH).π.kerSubmodule).subtype).codRestrict
      (H ⊓ derivedSubmodule ℒ) fun x ↦
        ⟨(mem_quotient_ker_iff P hH x.val).mp x.property.2,
         P.π.map_derivedSubmodule_le ⟨x.val, x.property.1, rfl⟩⟩)
    (fun x hx ↦ by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change P.π x.val = 0
      have hmem : P.π x.val ∈ bracketIdeal ℒ H :=
        P.π.map_bracketIdeal_le (by
          rintro _ ⟨s, hs, rfl⟩
          exact (mem_quotient_ker_iff P hH s).mp hs) ⟨x.val, hx, rfl⟩
      rw [bracketIdeal_eq_bot_of_le_center ℒ hHZ, Submodule.mem_bot] at hmem
      exact hmem)

private lemma transgressionMap_mk (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    ∀ x : ↥(derivedSubmodule ℱ ⊓ (P.quotient hH).π.kerSubmodule),
      transgressionMap P hH hHZ (schurMultiplier.mk (P.quotient hH) x) =
        ⟨P.π x.val, (mem_quotient_ker_iff P hH x.val).mp x.property.2,
          P.π.map_derivedSubmodule_le ⟨x.val, x.property.1, rfl⟩⟩ := by
  intro _ _ x
  rw [schurMultiplier.mk_def]
  rfl

/-- Surjectivity of `transgressionMap` at the right end of the central-ideal exact sequence. -/
theorem transgressionMap_surjective (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    Function.Surjective (transgressionMap P hH hHZ) := by
  intro _ _
  rintro ⟨y, hyH, hyD⟩
  rw [← P.π.map_derivedSubmodule_eq_of_surjective P.surjective] at hyD
  rcases hyD with ⟨x, hxD, hxy⟩
  refine ⟨schurMultiplier.mk (P.quotient hH)
    ⟨x, hxD, (mem_quotient_ker_iff P hH x).mpr (hxy ▸ hyH)⟩, ?_⟩
  rw [transgressionMap_mk P hH hHZ]
  exact Subtype.ext hxy

/-- Exactness at `M(L ⧸ H)` in the central-ideal exact sequence:
`range (quotientMultiplierMap P hH) = ker (transgressionMap P hH hHZ)`. -/
theorem range_quotientMultiplierMap_eq_ker_transgressionMap (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    LinearMap.range (quotientMultiplierMap P hH) = LinearMap.ker (transgressionMap P hH hHZ) := by
  intro _ _
  apply le_antisymm
  · rintro _ ⟨q, rfl⟩
    rcases schurMultiplier.mk_surjective P q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, quotientMultiplierMap_mk P hH, transgressionMap_mk P hH hHZ]
    exact Subtype.ext (P.π.mem_kerSubmodule_iff.mp x.property.2)
  · intro q hq
    rcases schurMultiplier.mk_surjective (P.quotient hH) q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, transgressionMap_mk P hH hHZ, Subtype.ext_iff] at hq
    exact ⟨schurMultiplier.mk P ⟨x.val, x.property.1, P.π.mem_kerSubmodule_iff.mpr hq⟩,
      quotientMultiplierMap_mk P hH _⟩

/-- Exactness at `M(L)` in the central-ideal exact sequence:
`range (centralExtensionMap P hH hHZ) = ker (quotientMultiplierMap P hH)`. -/
theorem range_centralExtensionMap_eq_ker_quotientMultiplierMap (P : FreePresentation ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    let _ := decompositionQuotientGrading ℒ hH.isGradedSubmodule
    let _ := quotientLieSuperalgebra ℒ hH
    LinearMap.range (centralExtensionMap P hH hHZ) =
      LinearMap.ker (quotientMultiplierMap P hH) := by
  intro _ _
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    refine TensorProduct.inductionOn t (fun q z ↦ ?_) (fun u v hu hv ↦ by
      rw [map_add, map_add, hu, hv, add_zero])
    rcases Submodule.Quotient.mk_surjective _ q with ⟨l, rfl⟩
    rcases P.surjective l with ⟨x, rfl⟩
    rcases P.surjective z.val with ⟨s, hs⟩
    have hz : z = ⟨P.π s, hs ▸ z.property⟩ := Subtype.ext hs.symm
    rw [hz, centralExtensionMap_tmul, quotientMultiplierMap_mk P hH,
      schurMultiplier.mk_eq_zero_iff]
    exact bracket_mem_bracketIdeal ℱ x ((mem_quotient_ker_iff P hH s).mpr (hs ▸ z.property))
  · intro q hq
    rcases schurMultiplier.mk_surjective P q with ⟨x, rfl⟩
    rw [LinearMap.mem_ker, quotientMultiplierMap_mk P hH, schurMultiplier.mk_eq_zero_iff] at hq
    have hsub : ∀ w ∈ bracketIdeal ℱ (P.quotient hH).π.kerSubmodule,
        ∀ hw : w ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule,
          schurMultiplier.mk P ⟨w, hw⟩ ∈ LinearMap.range (centralExtensionMap P hH hHZ) := by
      intro w hw
      rw [bracketIdeal_def] at hw
      refine Submodule.span_induction ?_
        (fun hw₀ ↦ ⟨0, by
          rw [map_zero]
          exact (schurMultiplier.mk_zero P).symm⟩)
        (fun u v hu_br hv_br hu hv hwuv ↦ by
          rw [← bracketIdeal_def] at hu_br hv_br
          have hu' : u ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule :=
            ⟨(bracketIdeal_le_derivedSubmodule_inf ℱ
              (P.quotient hH).π.isGradedIdeal_kerSubmodule hu_br).1,
             P.π.mem_kerSubmodule_iff.mpr (by
               have hbr : P.π u ∈ bracketIdeal ℒ H :=
                 P.π.map_bracketIdeal_le (by
                   rintro _ ⟨s, hs, rfl⟩; exact (mem_quotient_ker_iff P hH s).mp hs)
                   ⟨u, hu_br, rfl⟩
               rw [bracketIdeal_eq_bot_of_le_center ℒ hHZ, Submodule.mem_bot] at hbr
               exact hbr)⟩
          have hv' : v ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule :=
            ⟨(bracketIdeal_le_derivedSubmodule_inf ℱ
              (P.quotient hH).π.isGradedIdeal_kerSubmodule hv_br).1,
             P.π.mem_kerSubmodule_iff.mpr (by
               have hbr : P.π v ∈ bracketIdeal ℒ H :=
                 P.π.map_bracketIdeal_le (by
                   rintro _ ⟨s, hs, rfl⟩; exact (mem_quotient_ker_iff P hH s).mp hs)
                   ⟨v, hv_br, rfl⟩
               rw [bracketIdeal_eq_bot_of_le_center ℒ hHZ, Submodule.mem_bot] at hbr
               exact hbr)⟩
          have heq : (⟨u + v, hwuv⟩ : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) =
            ⟨u, hu'⟩ + ⟨v, hv'⟩ :=
            rfl
          rw [heq, schurMultiplier.mk_add]
          exact add_mem (hu hu') (hv hv'))
        (fun r u hu_br hu hwru ↦ by
          rw [← bracketIdeal_def] at hu_br
          have hu' : u ∈ derivedSubmodule ℱ ⊓ P.π.kerSubmodule :=
            ⟨(bracketIdeal_le_derivedSubmodule_inf ℱ
              (P.quotient hH).π.isGradedIdeal_kerSubmodule hu_br).1,
             P.π.mem_kerSubmodule_iff.mpr (by
               have hbr : P.π u ∈ bracketIdeal ℒ H :=
                 P.π.map_bracketIdeal_le (by
                   rintro _ ⟨s, hs, rfl⟩; exact (mem_quotient_ker_iff P hH s).mp hs)
                   ⟨u, hu_br, rfl⟩
               rw [bracketIdeal_eq_bot_of_le_center ℒ hHZ, Submodule.mem_bot] at hbr
               exact hbr)⟩
          have heq : (⟨r • u, hwru⟩ : ↥(derivedSubmodule ℱ ⊓ P.π.kerSubmodule)) = r • ⟨u, hu'⟩ :=
            rfl
          rw [heq, schurMultiplier.mk_smul]
          exact Submodule.smul_mem _ r (hu hu')) hw
      rintro _ ⟨a, s, hs, rfl⟩ hw
      have hsH : P.π s ∈ H := (mem_quotient_ker_iff P hH s).mp hs
      refine ⟨(Submodule.Quotient.mk (P.π a) : L ⧸ derivedSubmodule ℒ) ⊗ₜ[R] ⟨P.π s, hsH⟩, ?_⟩
      rw [centralExtensionMap_tmul]
    exact hsub x.val hq x.property

private lemma centralExtensionMap_comp_iso (P₁ : FreePresentation ℒ ℱ₁) (P₂ : FreePresentation ℒ ℱ₂)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    (schurMultiplierIso P₁ P₂).toLinearMap.comp (centralExtensionMap P₁ hH hHZ) =
      centralExtensionMap P₂ hH hHZ := by
  apply TensorProduct.ext'
  intro q z
  rcases Submodule.Quotient.mk_surjective _ q with ⟨l, rfl⟩
  rcases P₁.surjective l with ⟨x, rfl⟩
  rcases P₁.surjective z.val with ⟨s, hs⟩
  have hz : z = ⟨P₁.π s, hs ▸ z.property⟩ := Subtype.ext hs.symm
  let φ := Classical.choose (P₁.lifting ℱ₂ P₂.π P₂.surjective)
  have hφ : P₂.π.comp φ = P₁.π := Classical.choose_spec (P₁.lifting ℱ₂ P₂.π P₂.surjective)
  have hφx : P₂.π (φ x) = P₁.π x := (Hom.comp_apply P₂.π φ x).symm.trans
    (congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g x) hφ)
  have hφs : P₂.π (φ s) = P₁.π s := (Hom.comp_apply P₂.π φ s).symm.trans
    (congrArg (fun g : Hom _ ℱ₁ ℒ ↦ g s) hφ)
  rw [hz, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    centralExtensionMap_tmul, schurMultiplierIso_mk, ← hφx,
    show (⟨P₁.π s, hs ▸ z.property⟩ : ↥H) = ⟨P₂.π (φ s), hφs ▸ hs ▸ z.property⟩ from
      Subtype.ext hφs.symm,
    centralExtensionMap_tmul]
  exact congrArg (schurMultiplier.mk P₂) (Subtype.ext (φ.map_bracket x s))

end CentralIdealSequence

section EpicenterCriterion

@[instance_reducible] private noncomputable def quotRingModule {R R₀ M : Type*} [CommRing R]
    [CommRing R₀] [AddCommGroup M] [_root_.Module R M] (toR₀ : R →+* R₀)
    (htoR₀ : Function.Surjective toR₀) (hann : ∀ r : R, toR₀ r = 0 → ∀ m : M, r • m = 0) :
    _root_.Module R₀ M where
  smul r₀ m := (Classical.choose (htoR₀ r₀)) • m
  one_smul m := by
    have h1 : toR₀ (Classical.choose (htoR₀ (1 : R₀)) - 1) = 0 := by
      rw [map_sub, Classical.choose_spec (htoR₀ (1 : R₀)), map_one, sub_self]
    have hsub : (Classical.choose (htoR₀ (1 : R₀)) - (1 : R)) • m =
        Classical.choose (htoR₀ (1 : R₀)) • m - m := by rw [sub_smul, one_smul]
    exact sub_eq_zero.mp (hsub.symm.trans (hann _ h1 m))
  mul_smul r₀ s₀ m := by
    have hm : toR₀ (Classical.choose (htoR₀ (r₀ * s₀)) -
        Classical.choose (htoR₀ r₀) * Classical.choose (htoR₀ s₀)) = 0 := by
      rw [map_sub, map_mul, Classical.choose_spec (htoR₀ (r₀ * s₀)),
        Classical.choose_spec (htoR₀ r₀), Classical.choose_spec (htoR₀ s₀), sub_self]
    change Classical.choose (htoR₀ (r₀ * s₀)) • m =
      Classical.choose (htoR₀ r₀) • (Classical.choose (htoR₀ s₀) • m)
    rw [← mul_smul]
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact hann _ hm m)
  smul_zero _ := smul_zero _
  smul_add _ m₁ m₂ := smul_add _ m₁ m₂
  add_smul r₀ s₀ m := by
    have ha : toR₀ (Classical.choose (htoR₀ (r₀ + s₀)) -
        (Classical.choose (htoR₀ r₀) + Classical.choose (htoR₀ s₀))) = 0 := by
      rw [map_sub, map_add, Classical.choose_spec (htoR₀ (r₀ + s₀)),
        Classical.choose_spec (htoR₀ r₀), Classical.choose_spec (htoR₀ s₀), sub_self]
    change Classical.choose (htoR₀ (r₀ + s₀)) • m =
      Classical.choose (htoR₀ r₀) • m + Classical.choose (htoR₀ s₀) • m
    rw [← add_smul]
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact hann _ ha m)
  zero_smul m := hann _ (Classical.choose_spec (htoR₀ (0 : R₀))) m

private lemma quotRingModule_smul_toR₀ {R R₀ M : Type*} [CommRing R] [CommRing R₀]
    [AddCommGroup M] [_root_.Module R M] (toR₀ : R →+* R₀) (htoR₀ : Function.Surjective toR₀)
    (hann : ∀ r : R, toR₀ r = 0 → ∀ m : M, r • m = 0) (r : R) (m : M) :
    (quotRingModule toR₀ htoR₀ hann).smul (toR₀ r) m = r • m := by
  have hd : toR₀ (Classical.choose (htoR₀ (toR₀ r)) - r) = 0 := by
    rw [map_sub, Classical.choose_spec (htoR₀ (toR₀ r)), sub_self]
  change Classical.choose (htoR₀ (toR₀ r)) • m = r • m
  exact sub_eq_zero.mp (by rw [← sub_smul]; exact hann _ hd m)

private def quotRingGrading {R R₀ M : Type*} [CommRing R] [CommRing R₀]
    [AddCommGroup M] [_root_.Module R M] (mR₀ : _root_.Module R₀ M)
    (ℳ : ZMod 2 → Submodule R M) (hsmul : ∀ (r₀ : R₀) (i : ZMod 2) (m : M),
      m ∈ ℳ i → mR₀.smul r₀ m ∈ ℳ i) (i : ZMod 2) : Submodule R₀ M where
  carrier := ℳ i
  zero_mem' := (ℳ i).zero_mem
  add_mem' := (ℳ i).add_mem
  smul_mem' r₀ {_} hm := hsmul r₀ i _ hm

@[instance_reducible] private def quotRingDecomposition {R R₀ M : Type*} [CommRing R]
    [CommRing R₀] [AddCommGroup M] [_root_.Module R M] (mR₀ : _root_.Module R₀ M)
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]
    (hsmul : ∀ (r₀ : R₀) (i : ZMod 2) (m : M), m ∈ ℳ i → mR₀.smul r₀ m ∈ ℳ i)
    (hproj : ∀ (i : ZMod 2) (r₀ : R₀) (m : M),
      proj ℳ i (mR₀.smul r₀ m) = mR₀.smul r₀ (proj ℳ i m)) :
    let _ := mR₀
    DirectSum.Decomposition (quotRingGrading mR₀ ℳ hsmul) :=
  let _ := mR₀
  let p (i : ZMod 2) : M →ₗ[R₀] ↥(quotRingGrading mR₀ ℳ hsmul i) :=
    { toFun := fun m ↦ ⟨proj ℳ i m, proj_mem ℳ i m⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun r₀ m ↦ Subtype.ext (hproj i r₀ m) }
  DirectSum.Decomposition.ofLinearMap (quotRingGrading mR₀ ℳ hsmul)
    ((DirectSum.lof R₀ (ZMod 2) (fun i ↦ ↥(quotRingGrading mR₀ ℳ hsmul i)) 0).comp (p 0) +
      (DirectSum.lof R₀ (ZMod 2) (fun i ↦ ↥(quotRingGrading mR₀ ℳ hsmul i)) 1).comp (p 1))
    (LinearMap.ext fun m ↦ by
      rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
        DirectSum.coeLinearMap_lof]
      exact proj_zero_add_proj_one ℳ m)
    (DirectSum.linearMap_ext R₀ fun i ↦ LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        DirectSum.coeLinearMap_lof]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 y.val = y := Subtype.ext (proj_of_mem_same ℳ y.property)
        have h1 : p 1 y.val = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.property (by decide : (0 : ZMod 2) ≠ 1))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.val = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.property (by decide : (1 : ZMod 2) ≠ 0))
        have h1 : p 1 y.val = y := Subtype.ext (proj_of_mem_same ℳ y.property)
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def quotRingLieSuperalgebra {R R₀ M : Type*} [CommRing R]
    [CommRing R₀] [AddCommGroup M] [_root_.Module R M] (mR₀ : _root_.Module R₀ M)
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    (hsmul : ∀ (r₀ : R₀) (i : ZMod 2) (m : M), m ∈ ℳ i → mR₀.smul r₀ m ∈ ℳ i)
    (hproj : ∀ (i : ZMod 2) (r₀ : R₀) (m : M), proj ℳ i (mR₀.smul r₀ m) = mR₀.smul r₀ (proj ℳ i m))
    (hbrL : ∀ (r₀ : R₀) (x y : M), bracket ℳ (mR₀.smul r₀ x) y = mR₀.smul r₀ (bracket ℳ x y))
    (hbrR : ∀ (r₀ : R₀) (x y : M), bracket ℳ x (mR₀.smul r₀ y) = mR₀.smul r₀ (bracket ℳ x y)) :
    let _ := mR₀
    let _ := quotRingDecomposition mR₀ ℳ hsmul hproj
    LieSuperalgebra R₀ (quotRingGrading mR₀ ℳ hsmul) :=
  let _ := mR₀
  let _ := quotRingDecomposition mR₀ ℳ hsmul hproj
  { bracket := LinearMap.mk₂ R₀ (fun x y ↦ bracket ℳ x y)
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply])
      (fun r₀ x y ↦ hbrL r₀ x y)
      (fun x y₁ y₂ ↦ map_add (bracket ℳ x) y₁ y₂)
      (fun r₀ x y ↦ hbrR r₀ x y)
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ (bracket_mem_grading (ℒ := ℳ) hx hy : _ ∈ ℳ _)
    bracket_skew := fun {_ _ _ _} hx hy ↦ bracket_skew (ℒ := ℳ) hx hy
    bracket_jacobi := fun {_ _ _ _} z hx hy ↦ bracket_jacobi (ℒ := ℳ) z hx hy }

private def restrictRingGrading {R R₀ M : Type*} [CommRing R] [CommRing R₀]
    [AddCommGroup M] [_root_.Module R₀ M] (toR₀ : R →+* R₀)
    (ℳ : ZMod 2 → Submodule R₀ M) (i : ZMod 2) :
    let _ := _root_.Module.compHom M toR₀
    Submodule R M :=
  let _ := _root_.Module.compHom M toR₀
  { carrier := ℳ i
    zero_mem' := (ℳ i).zero_mem
    add_mem' := (ℳ i).add_mem
    smul_mem' := fun r {_} hx ↦ (ℳ i).smul_mem (toR₀ r) hx }

@[instance_reducible] private def restrictRingDecomposition {R R₀ M : Type*} [CommRing R]
    [CommRing R₀] [AddCommGroup M] [_root_.Module R₀ M] (toR₀ : R →+* R₀)
    (ℳ : ZMod 2 → Submodule R₀ M) [DirectSum.Decomposition ℳ] :
    let _ := _root_.Module.compHom M toR₀
    DirectSum.Decomposition (restrictRingGrading toR₀ ℳ) :=
  let _ := _root_.Module.compHom M toR₀
  let p (i : ZMod 2) : M →ₗ[R] ↥(restrictRingGrading toR₀ ℳ i) :=
    { toFun := fun x ↦ ⟨proj ℳ i x, proj_mem ℳ i x⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun r x ↦ Subtype.ext (map_smul _ (toR₀ r) x) }
  DirectSum.Decomposition.ofLinearMap (restrictRingGrading toR₀ ℳ)
    ((DirectSum.lof R (ZMod 2) (fun i ↦ ↥(restrictRingGrading toR₀ ℳ i)) 0).comp (p 0) +
      (DirectSum.lof R (ZMod 2) (fun i ↦ ↥(restrictRingGrading toR₀ ℳ i)) 1).comp (p 1))
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
        DirectSum.coeLinearMap_lof]
      exact proj_zero_add_proj_one ℳ x)
    (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun y ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
        DirectSum.coeLinearMap_lof]
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have h0 : p 0 y.val = y := Subtype.ext (proj_of_mem_same ℳ y.property)
        have h1 : p 1 y.val = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.property (by decide : (0 : ZMod 2) ≠ 1))
        rw [h0, h1, map_zero, add_zero]
      · have h0 : p 0 y.val = 0 :=
          Subtype.ext (proj_of_mem_ne ℳ y.property (by decide : (1 : ZMod 2) ≠ 0))
        have h1 : p 1 y.val = y := Subtype.ext (proj_of_mem_same ℳ y.property)
        rw [h0, h1, map_zero, zero_add])

@[instance_reducible] private def restrictRingLieSuperalgebra {R R₀ M : Type*} [CommRing R]
    [CommRing R₀] [AddCommGroup M] [_root_.Module R₀ M] (toR₀ : R →+* R₀)
    (ℳ : ZMod 2 → Submodule R₀ M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R₀ ℳ] :
    let _ := _root_.Module.compHom M toR₀
    let _ := restrictRingDecomposition toR₀ ℳ
    LieSuperalgebra R (restrictRingGrading toR₀ ℳ) :=
  let _ := _root_.Module.compHom M toR₀
  let _ := restrictRingDecomposition toR₀ ℳ
  { bracket := LinearMap.mk₂ R (fun x y ↦ bracket ℳ x y)
      (fun x₁ x₂ y ↦ by rw [map_add, LinearMap.add_apply])
      (fun r x y ↦ by
        change bracket ℳ (toR₀ r • x) y = toR₀ r • bracket ℳ x y
        rw [map_smul, LinearMap.smul_apply])
      (fun x y₁ y₂ ↦ map_add (bracket ℳ x) y₁ y₂)
      (fun r x y ↦ map_smul (bracket ℳ x) (toR₀ r) y)
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ (bracket_mem_grading (ℒ := ℳ) hx hy : _ ∈ ℳ _)
    bracket_skew := fun {_ _ _ _} hx hy ↦ bracket_skew (ℒ := ℳ) hx hy
    bracket_jacobi := fun {_ _ _ _} z hx hy ↦ bracket_jacobi (ℒ := ℳ) z hx hy }

@[instance_reducible] private def centralCocycleLieSuperalgebra {R₀ L D : Type*} [CommRing R₀]
    [AddCommGroup L] [_root_.Module R₀ L] [AddCommGroup D] [_root_.Module R₀ D]
    (ℒ₀ : ZMod 2 → Submodule R₀ L) [DirectSum.Decomposition ℒ₀] [LieSuperalgebra R₀ ℒ₀]
    (𝒟 : ZMod 2 → Submodule R₀ D) [DirectSum.Decomposition 𝒟]
    (br : L →ₗ[R₀] L →ₗ[R₀] D)
    (hmem : ∀ {i j : ZMod 2} {x y : L}, x ∈ ℒ₀ i → y ∈ ℒ₀ j → br x y ∈ 𝒟 (i + j))
    (hskew : ∀ {i j : ZMod 2} {x y : L},
      x ∈ ℒ₀ i → y ∈ ℒ₀ j → br x y = -(koszulSign i j • br y x))
    (hjac : ∀ {i j : ZMod 2} {x y : L} (z : L), x ∈ ℒ₀ i → y ∈ ℒ₀ j →
      br x (bracket ℒ₀ y z) = br (bracket ℒ₀ x y) z + koszulSign i j • br y (bracket ℒ₀ x z)) :
    let _ := decompositionDirectProdGrading ℒ₀ 𝒟
    LieSuperalgebra R₀ (TauCeti.Graded.prod ℒ₀ 𝒟) :=
  let _ := decompositionDirectProdGrading ℒ₀ 𝒟
  { bracket := LinearMap.mk₂ R₀
      (fun p q ↦ (bracket ℒ₀ p.1 q.1, br p.1 q.1))
      (fun p₁ p₂ q ↦ Prod.ext
        (by simp only [Prod.fst_add, map_add, LinearMap.add_apply])
        (by simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]))
      (fun r₀ p q ↦ Prod.ext
        (by simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply])
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply]))
      (fun p q₁ q₂ ↦ Prod.ext
        (map_add (bracket ℒ₀ p.1) q₁.1 q₂.1) (map_add (br p.1) q₁.1 q₂.1))
      (fun r₀ p q ↦ Prod.ext
        (map_smul (bracket ℒ₀ p.1) r₀ q.1) (map_smul (br p.1) r₀ q.1))
    bracket_mem_grading := fun {_ _ _ _} hp hq ↦
      TauCeti.Graded.mem_prod.mpr
        ⟨bracket_mem_grading (TauCeti.Graded.mem_prod.mp hp).1
          (TauCeti.Graded.mem_prod.mp hq).1,
         hmem (TauCeti.Graded.mem_prod.mp hp).1 (TauCeti.Graded.mem_prod.mp hq).1⟩
    bracket_skew := fun {_ _ _ _} hp hq ↦
      Prod.ext
        (bracket_skew (TauCeti.Graded.mem_prod.mp hp).1 (TauCeti.Graded.mem_prod.mp hq).1)
        (hskew (TauCeti.Graded.mem_prod.mp hp).1 (TauCeti.Graded.mem_prod.mp hq).1)
    bracket_jacobi := fun {_ _ _ _} r hp hq ↦
      Prod.ext
        (bracket_jacobi r.1 (TauCeti.Graded.mem_prod.mp hp).1
          (TauCeti.Graded.mem_prod.mp hq).1)
        (hjac r.1 (TauCeti.Graded.mem_prod.mp hp).1 (TauCeti.Graded.mem_prod.mp hq).1) }

private lemma centralCocycleLieSuperalgebra_bracket_apply {R₀ L D : Type*} [CommRing R₀]
    [AddCommGroup L] [_root_.Module R₀ L] [AddCommGroup D] [_root_.Module R₀ D]
    (ℒ₀ : ZMod 2 → Submodule R₀ L) [DirectSum.Decomposition ℒ₀] [LieSuperalgebra R₀ ℒ₀]
    (𝒟 : ZMod 2 → Submodule R₀ D) [DirectSum.Decomposition 𝒟]
    (br : L →ₗ[R₀] L →ₗ[R₀] D)
    (hmem : ∀ {i j : ZMod 2} {x y : L}, x ∈ ℒ₀ i → y ∈ ℒ₀ j → br x y ∈ 𝒟 (i + j))
    (hskew : ∀ {i j : ZMod 2} {x y : L},
      x ∈ ℒ₀ i → y ∈ ℒ₀ j → br x y = -(koszulSign i j • br y x))
    (hjac : ∀ {i j : ZMod 2} {x y : L} (z : L), x ∈ ℒ₀ i → y ∈ ℒ₀ j →
      br x (bracket ℒ₀ y z) = br (bracket ℒ₀ x y) z + koszulSign i j • br y (bracket ℒ₀ x z))
    (p q : L × D) :
    let _ := decompositionDirectProdGrading ℒ₀ 𝒟
    let _ := centralCocycleLieSuperalgebra ℒ₀ 𝒟 br hmem hskew hjac
    bracket (TauCeti.Graded.prod ℒ₀ 𝒟) p q = (bracket ℒ₀ p.1 q.1, br p.1 q.1) := by
  intro _ _
  change (centralCocycleLieSuperalgebra ℒ₀ 𝒟 br hmem hskew hjac).bracket p q = _
  rw [centralCocycleLieSuperalgebra]
  rfl

variable {R : Type*} {L : Type u} {F : Type*} [CommRing R] [AddCommGroup L] [_root_.Module R L]
  [AddCommGroup F] [_root_.Module R F]
  {ℒ : ZMod 2 → Submodule R L} {ℱ : ZMod 2 → Submodule R F}
  [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
  [DirectSum.Decomposition ℱ] [LieSuperalgebra R ℱ]

private lemma le_epicenter_forward_of_ringHom
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ)
    (hHepi : H ≤ epicenter.{u} ℒ)
    (R₀ : Type u) [CommRing R₀] (toR₀ : R →+* R₀)
    (htoR₀_surj : Function.Surjective toR₀)
    (hker_ann : ∀ r : R, toR₀ r = 0 → r ∈ _root_.Module.annihilator R L) :
    LinearMap.range (centralExtensionMap P hH hHZ) = ⊥ := by
  have hannL : ∀ r : R, toR₀ r = 0 → ∀ l : L, r • l = 0 := fun r hr l ↦
    _root_.Module.mem_annihilator.mp (hker_ann r hr) l
  let mL : _root_.Module R₀ L := quotRingModule toR₀ htoR₀_surj hannL
  let ℒ₀ := quotRingGrading mL ℒ (fun r₀ i l hl ↦ (ℒ i).smul_mem _ hl)
  let dℒ₀ := quotRingDecomposition mL ℒ (fun r₀ i l hl ↦ (ℒ i).smul_mem _ hl)
    (fun i r₀ l ↦ map_smul (proj ℒ i) (Classical.choose (htoR₀_surj r₀)) l)
  let sℒ₀ := quotRingLieSuperalgebra mL ℒ (fun r₀ i l hl ↦ (ℒ i).smul_mem _ hl)
    (fun i r₀ l ↦ map_smul (proj ℒ i) (Classical.choose (htoR₀_surj r₀)) l)
    (fun r₀ x y ↦ by
      change bracket ℒ ((Classical.choose (htoR₀_surj r₀)) • x) y =
        (Classical.choose (htoR₀_surj r₀)) • bracket ℒ x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r₀ x y ↦ map_smul (bracket ℒ x) (Classical.choose (htoR₀_surj r₀)) y)
  let F₀ : Type u := FreeLieSuperalgebra R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)
  let ℱ₀_base := freeLieSuperGrading R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)
  let mF₀ : _root_.Module R F₀ := _root_.Module.compHom F₀ toR₀
  let ℱ₀ := restrictRingGrading toR₀ ℱ₀_base
  let dℱ₀ := restrictRingDecomposition toR₀ ℱ₀_base
  let sℱ₀ := restrictRingLieSuperalgebra toR₀ ℱ₀_base
  let π₀₀ := @FreeLieSuperalgebra.lift R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1) L _ _ mL ℒ₀ dℒ₀ sℒ₀
    (fun x ↦ x) (fun y ↦ y)
  let hbr_ker := isGradedIdeal_bracketIdeal ℱ P.π.isGradedIdeal_kerSubmodule
  let _ := decompositionQuotientGrading ℱ hbr_ker.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℱ hbr_ker
  let 𝒢 := quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule)
  let qG : Hom _ ℱ 𝒢 := mkQ ℱ hbr_ker
  have hbr_le_ker : bracketIdeal ℱ P.π.kerSubmodule ≤ P.π.kerSubmodule := fun _ hw ↦
    (bracketIdeal_le_derivedSubmodule_inf ℱ P.π.isGradedIdeal_kerSubmodule hw).2
  let pG : Hom _ 𝒢 ℒ := quotientLift hbr_ker P.π hbr_le_ker
  have hpG_ker_center : pG.kerSubmodule ≤ centerSubmodule 𝒢 := by
    intro g hg
    rcases mkQ_surjective ℱ hbr_ker g with ⟨x, rfl⟩
    rw [Hom.mem_kerSubmodule_iff, mkQ_apply, Submodule.mkQ_apply, quotientLift_mkQ] at hg
    rw [mem_centerSubmodule_iff]
    intro g'
    rcases mkQ_surjective ℱ hbr_ker g' with ⟨y, rfl⟩
    rw [← (mkQ ℱ hbr_ker).map_bracket, mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact bracket_mem_bracketIdeal_right ℱ P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule
      (P.π.mem_kerSubmodule_iff.mpr hg) y
  have hann_der : ∀ (r : R), r ∈ _root_.Module.annihilator R L →
      ∀ d ∈ derivedSubmodule 𝒢, r • d = 0 := by
    intro r hr d hd
    rw [derivedSubmodule_def] at hd
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [smul_add, hu, hv, add_zero]) (fun s u _ hu ↦ by
      rw [smul_comm, hu, smul_zero]) hd
    rintro _ ⟨g₁, g₂, rfl⟩
    rcases mkQ_surjective ℱ hbr_ker g₁ with ⟨a, rfl⟩
    rcases mkQ_surjective ℱ hbr_ker g₂ with ⟨b, rfl⟩
    rw [← (mkQ ℱ hbr_ker).map_bracket, ← map_smul, mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, ← LinearMap.smul_apply, ← map_smul]
    refine bracket_mem_bracketIdeal_right ℱ P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule ?_ b
    exact P.π.mem_kerSubmodule_iff.mpr
      (by rw [map_smul]; exact _root_.Module.mem_annihilator.mp hr (P.π a))
  let D := derivedSubmodule 𝒢
  let mD : _root_.Module R₀ D := quotRingModule toR₀ htoR₀_surj fun r hr d ↦
    Subtype.ext (hann_der r (hker_ann r hr) d.val d.property)
  have hbrG_well : ∀ (a₁ a₂ b₁ b₂ : F), P.π a₁ = P.π a₂ → P.π b₁ = P.π b₂ →
      qG (bracket ℱ a₁ b₁) = qG (bracket ℱ a₂ b₂) := fun a₁ a₂ b₁ b₂ ha hb ↦ by
    have ha' : a₁ - a₂ ∈ P.π.kerSubmodule :=
      P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, ha, sub_self])
    have hb' : b₁ - b₂ ∈ P.π.kerSubmodule :=
      P.π.mem_kerSubmodule_iff.mpr (by rw [map_sub, hb, sub_self])
    have hsplit : bracket ℱ a₁ b₁ - bracket ℱ a₂ b₂ =
        bracket ℱ (a₁ - a₂) b₁ + bracket ℱ a₂ (b₁ - b₂) := by
      rw [map_sub, LinearMap.sub_apply, map_sub]; abel
    change mkQ ℱ hbr_ker (bracket ℱ a₁ b₁) = mkQ ℱ hbr_ker (bracket ℱ a₂ b₂)
    rw [mkQ_apply, mkQ_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
      hsplit]
    exact add_mem
      (bracket_mem_bracketIdeal_right ℱ P.π.isGradedIdeal_kerSubmodule.isGradedSubmodule ha' b₁)
      (bracket_mem_bracketIdeal ℱ a₂ hb')
  let _ := mL
  let _ := mD
  let brL : L →ₗ[R₀] L →ₗ[R₀] D :=
    { toFun := fun l₁ ↦
        { toFun := fun l₂ ↦
            ⟨qG (bracket ℱ (Classical.choose (P.surjective l₁))
                (Classical.choose (P.surjective l₂))),
             qG.map_bracket _ _ ▸ bracket_mem_derivedSubmodule 𝒢 _ _⟩
          map_add' := fun l₂ l₂' ↦ Subtype.ext (by
            have h12 : P.π (Classical.choose (P.surjective l₂) +
                Classical.choose (P.surjective l₂')) =
                P.π (Classical.choose (P.surjective (l₂ + l₂'))) := by
              rw [map_add, Classical.choose_spec (P.surjective l₂),
                Classical.choose_spec (P.surjective l₂'),
                Classical.choose_spec (P.surjective (l₂ + l₂'))]
            dsimp only [Submodule.coe_add]
            rw [← map_add, ← hbrG_well _ _ _ _ rfl h12, map_add])
          map_smul' := fun r₀ l₂ ↦ Subtype.ext (by
            let r := Classical.choose (htoR₀_surj r₀)
            have hr : P.π (r • Classical.choose (P.surjective l₂)) =
                P.π (Classical.choose (P.surjective (r₀ • l₂))) := by
              rw [map_smul, Classical.choose_spec (P.surjective l₂),
                Classical.choose_spec (P.surjective (r₀ • l₂))]; rfl
            rw [RingHom.id_apply]
            change qG (bracket ℱ (Classical.choose (P.surjective l₁))
                (Classical.choose (P.surjective (r₀ • l₂)))) =
              r • qG (bracket ℱ (Classical.choose (P.surjective l₁))
                (Classical.choose (P.surjective l₂)))
            rw [← map_smul, ← map_smul]
            exact hbrG_well _ _ _ _ rfl hr.symm) }
      map_add' := fun l₁ l₁' ↦ LinearMap.ext fun l₂ ↦ Subtype.ext (by
        have h12 : P.π (Classical.choose (P.surjective l₁) +
            Classical.choose (P.surjective l₁')) =
            P.π (Classical.choose (P.surjective (l₁ + l₁'))) := by
          rw [map_add, Classical.choose_spec (P.surjective l₁),
            Classical.choose_spec (P.surjective l₁'),
            Classical.choose_spec (P.surjective (l₁ + l₁'))]
        dsimp only [Submodule.coe_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [← map_add, ← LinearMap.add_apply, ← map_add]
        exact hbrG_well _ _ _ _ h12.symm rfl)
      map_smul' := fun r₀ l₁ ↦ LinearMap.ext fun l₂ ↦ Subtype.ext (by
        let r := Classical.choose (htoR₀_surj r₀)
        have hr : P.π (r • Classical.choose (P.surjective l₁)) =
            P.π (Classical.choose (P.surjective (r₀ • l₁))) := by
          rw [map_smul, Classical.choose_spec (P.surjective l₁),
            Classical.choose_spec (P.surjective (r₀ • l₁))]; rfl
        rw [RingHom.id_apply, LinearMap.smul_apply]
        change qG (bracket ℱ (Classical.choose (P.surjective (r₀ • l₁)))
            (Classical.choose (P.surjective l₂))) =
          r • qG (bracket ℱ (Classical.choose (P.surjective l₁))
            (Classical.choose (P.surjective l₂)))
        rw [← map_smul, ← LinearMap.smul_apply, ← map_smul]
        exact hbrG_well _ _ _ _ hr.symm rfl) }
  have hbrL_apply : ∀ (a b : F),
      (brL (P.π a) (P.π b)).val = qG (bracket ℱ a b) := fun a b ↦
    hbrG_well _ a _ b (Classical.choose_spec (P.surjective (P.π a)))
      (Classical.choose_spec (P.surjective (P.π b)))
  let _ := mL
  let _ := dℒ₀
  let _ := sℒ₀
  let _ := mD
  let 𝒟 : ZMod 2 → Submodule R₀ D := fun i ↦
    { carrier := {d | d.val ∈ 𝒢 i}
      zero_mem' := (𝒢 i).zero_mem
      add_mem' := fun ha hb ↦ (𝒢 i).add_mem ha hb
      smul_mem' := fun r₀ {d} hd ↦ (𝒢 i).smul_mem _ hd }
  let d𝒟 : DirectSum.Decomposition 𝒟 :=
    let pD (i : ZMod 2) : D →ₗ[R₀] ↥(𝒟 i) :=
      { toFun := fun d ↦
          ⟨⟨proj 𝒢 i d.val, isGradedSubmodule_derivedSubmodule 𝒢 i d.val d.property⟩,
            proj_mem 𝒢 i d.val⟩
        map_add' := fun a b ↦ Subtype.ext (Subtype.ext (map_add _ a.val b.val))
        map_smul' := fun r₀ d ↦ Subtype.ext (Subtype.ext
          (map_smul (proj 𝒢 i) (Classical.choose (htoR₀_surj r₀)) d.val)) }
    DirectSum.Decomposition.ofLinearMap 𝒟
      ((DirectSum.lof R₀ (ZMod 2) (fun i ↦ ↥(𝒟 i)) 0).comp (pD 0) +
        (DirectSum.lof R₀ (ZMod 2) (fun i ↦ ↥(𝒟 i)) 1).comp (pD 1))
      (LinearMap.ext fun d ↦ by
        rw [LinearMap.comp_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof,
          DirectSum.coeLinearMap_lof]
        exact Subtype.ext (proj_zero_add_proj_one 𝒢 d.val))
      (DirectSum.linearMap_ext R₀ fun i ↦ LinearMap.ext fun y ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
          DirectSum.coeLinearMap_lof]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · have h0 : pD 0 y.val = y := Subtype.ext (Subtype.ext (proj_of_mem_same 𝒢 y.property))
          have h1 : pD 1 y.val = 0 :=
            Subtype.ext (Subtype.ext
              (proj_of_mem_ne 𝒢 y.property (by decide : (0 : ZMod 2) ≠ 1)))
          rw [h0, h1, map_zero, add_zero]
        · have h0 : pD 0 y.val = 0 :=
            Subtype.ext (Subtype.ext
              (proj_of_mem_ne 𝒢 y.property (by decide : (1 : ZMod 2) ≠ 0)))
          have h1 : pD 1 y.val = y := Subtype.ext (Subtype.ext (proj_of_mem_same 𝒢 y.property))
          rw [h0, h1, map_zero, zero_add])
  let _ := d𝒟
  let ℰL : ZMod 2 → Submodule R₀ (L × D) := TauCeti.Graded.prod ℒ₀ 𝒟
  let dℰL := decompositionDirectProdGrading ℒ₀ 𝒟
  let sℰL := centralCocycleLieSuperalgebra ℒ₀ 𝒟 brL
    (fun {i j x y} hx hy ↦ by
      rcases P.surjective x with ⟨a, ha⟩
      rcases P.surjective y with ⟨b, hb⟩
      have ha' : proj ℱ i a ∈ ℱ i ∧ P.π (proj ℱ i a) = x :=
        ⟨proj_mem ℱ i a, by rw [← P.π.proj_map i a, ha, proj_of_mem_same ℒ hx]⟩
      have hb' : proj ℱ j b ∈ ℱ j ∧ P.π (proj ℱ j b) = y :=
        ⟨proj_mem ℱ j b, by rw [← P.π.proj_map j b, hb, proj_of_mem_same ℒ hy]⟩
      change (brL x y).val ∈ 𝒢 (i + j)
      rw [← ha'.2, ← hb'.2, hbrL_apply, qG.map_bracket]
      change bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
        (mkQ ℱ hbr_ker (proj ℱ i a)) (mkQ ℱ hbr_ker (proj ℱ j b)) ∈
        quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule) (i + j)
      rw [mkQ_apply, mkQ_apply]
      exact bracket_mem_grading (mkQ_mem_quotientGrading ℱ _ ha'.1)
        (mkQ_mem_quotientGrading ℱ _ hb'.1))
    (fun {i j x y} hx hy ↦ by
      rcases P.surjective x with ⟨a, ha⟩
      rcases P.surjective y with ⟨b, hb⟩
      have ha' : proj ℱ i a ∈ ℱ i ∧ P.π (proj ℱ i a) = x :=
        ⟨proj_mem ℱ i a, by rw [← P.π.proj_map i a, ha, proj_of_mem_same ℒ hx]⟩
      have hb' : proj ℱ j b ∈ ℱ j ∧ P.π (proj ℱ j b) = y :=
        ⟨proj_mem ℱ j b, by rw [← P.π.proj_map j b, hb, proj_of_mem_same ℒ hy]⟩
      apply Subtype.ext
      change (brL x y).val = -(koszulSign i j • (brL y x).val)
      rw [← ha'.2, ← hb'.2, hbrL_apply, hbrL_apply, qG.map_bracket, qG.map_bracket]
      change bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
        (mkQ ℱ hbr_ker (proj ℱ i a)) (mkQ ℱ hbr_ker (proj ℱ j b)) =
        -(koszulSign i j • bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
          (mkQ ℱ hbr_ker (proj ℱ j b)) (mkQ ℱ hbr_ker (proj ℱ i a)))
      rw [mkQ_apply, mkQ_apply]
      exact bracket_skew (mkQ_mem_quotientGrading ℱ _ ha'.1)
        (mkQ_mem_quotientGrading ℱ _ hb'.1))
    (fun {i j x y} z hx hy ↦ by
      rcases P.surjective x with ⟨a, ha⟩
      rcases P.surjective y with ⟨b, hb⟩
      rcases P.surjective z with ⟨c, hc⟩
      have ha' : proj ℱ i a ∈ ℱ i ∧ P.π (proj ℱ i a) = x :=
        ⟨proj_mem ℱ i a, by rw [← P.π.proj_map i a, ha, proj_of_mem_same ℒ hx]⟩
      have hb' : proj ℱ j b ∈ ℱ j ∧ P.π (proj ℱ j b) = y :=
        ⟨proj_mem ℱ j b, by rw [← P.π.proj_map j b, hb, proj_of_mem_same ℒ hy]⟩
      apply Subtype.ext
      change (brL x (bracket ℒ y z)).val =
        (brL (bracket ℒ x y) z + koszulSign i j • brL y (bracket ℒ x z)).val
      rw [← ha'.2, ← hb'.2, ← hc, ← P.π.map_bracket, ← P.π.map_bracket, ← P.π.map_bracket]
      change (brL (P.π (proj ℱ i a)) (P.π (bracket ℱ (proj ℱ j b) c))).val =
        (brL (P.π (bracket ℱ (proj ℱ i a) (proj ℱ j b))) (P.π c)).val +
          koszulSign i j • (brL (P.π (proj ℱ j b)) (P.π (bracket ℱ (proj ℱ i a) c))).val
      rw [hbrL_apply, hbrL_apply, hbrL_apply, qG.map_bracket, qG.map_bracket,
        qG.map_bracket, qG.map_bracket, qG.map_bracket, qG.map_bracket]
      change bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
          (mkQ ℱ hbr_ker (proj ℱ i a))
          (bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
            (mkQ ℱ hbr_ker (proj ℱ j b)) (mkQ ℱ hbr_ker c)) =
        bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
          (bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
            (mkQ ℱ hbr_ker (proj ℱ i a)) (mkQ ℱ hbr_ker (proj ℱ j b)))
          (mkQ ℱ hbr_ker c) +
        koszulSign i j • bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
          (mkQ ℱ hbr_ker (proj ℱ j b))
          (bracket (quotientGrading ℱ (bracketIdeal ℱ P.π.kerSubmodule))
            (mkQ ℱ hbr_ker (proj ℱ i a)) (mkQ ℱ hbr_ker c))
      rw [mkQ_apply, mkQ_apply, mkQ_apply]
      exact bracket_jacobi ((bracketIdeal ℱ P.π.kerSubmodule).mkQ c)
        (mkQ_mem_quotientGrading ℱ _ ha'.1) (mkQ_mem_quotientGrading ℱ _ hb'.1))
  let ψ : Hom _ (freeLieSuperGrading R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)) (TauCeti.Graded.prod ℒ₀ 𝒟) :=
    FreeLieSuperalgebra.lift
      (fun x ↦ ⟨(x.val, 0), TauCeti.Graded.mem_prod.mpr ⟨x.property, zero_mem _⟩⟩)
      (fun y ↦ ⟨(y.val, 0), TauCeti.Graded.mem_prod.mpr ⟨y.property, zero_mem _⟩⟩)
  have hψ_fst : ∀ w : F₀, (ψ w).1 = π₀₀ w := by
    let f₁ : Hom _ (freeLieSuperGrading R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)) ℒ₀ :=
      { toLinearMap :=
          { toFun := fun z ↦ (ψ z).1
            map_add' := fun a b ↦ congrArg Prod.fst (map_add ψ a b)
            map_smul' := fun r₀ z ↦ congrArg Prod.fst (map_smul ψ r₀ z) }
        map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hz ↦ by
          rw [add_zero]; exact (TauCeti.Graded.mem_prod.mp (ψ.map_mem_grading hz)).1
        map_bracket' := fun a b ↦ by
          change (ψ (bracket ℱ₀_base a b)).1 = bracket ℒ₀ (ψ a).1 (ψ b).1
          rw [ψ.map_bracket, centralCocycleLieSuperalgebra_bracket_apply] }
    have huniq : f₁ = π₀₀ := FreeLieSuperalgebra.lift_unique _ _ f₁
      (fun x ↦ congrArg Prod.fst
        (FreeLieSuperalgebra.lift_ofEven_apply (R := R₀)
          (ℒ := TauCeti.Graded.prod ℒ₀ 𝒟) _ _ x))
      (fun y ↦ congrArg Prod.fst
        (FreeLieSuperalgebra.lift_ofOdd_apply (R := R₀)
          (ℒ := TauCeti.Graded.prod ℒ₀ 𝒟) _ _ y))
    exact fun w ↦ congrArg (fun g : Hom _ (freeLieSuperGrading R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)) ℒ₀ ↦ g w) huniq
  have hψ_br_ker : ∀ w ∈ bracketIdeal (freeLieSuperGrading R₀ ↥(ℒ₀ 0) ↥(ℒ₀ 1)) π₀₀.kerSubmodule,
      ψ w = 0 := by
    intro w hw
    rw [bracketIdeal_def] at hw
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [map_add, hu, hv, add_zero]) (fun r₀ u _ hu ↦ by
      rw [map_smul, hu, smul_zero]) hw
    rintro _ ⟨a, r, hr, rfl⟩
    rw [ψ.map_bracket, centralCocycleLieSuperalgebra_bracket_apply]
    have hr1 : (ψ r).1 = 0 := (hψ_fst r).trans (π₀₀.mem_kerSubmodule_iff.mp hr)
    apply Prod.ext
    · change bracket ℒ (ψ a).1 (ψ r).1 = 0; rw [hr1, map_zero]
    · apply Subtype.ext
      change (brL (ψ a).1 (ψ r).1).val = 0
      rw [hr1, map_zero]; rfl
  let _ := mF₀
  let _ := dℱ₀
  let _ := sℱ₀
  let π₀ : Hom _ ℱ₀ ℒ :=
    { toLinearMap :=
        { toFun := fun w ↦ π₀₀ w
          map_add' := fun a b ↦ map_add π₀₀ a b
          map_smul' := fun r w ↦ by
            change π₀₀ (toR₀ r • w) = r • π₀₀ w
            rw [map_smul]
            exact quotRingModule_smul_toR₀ toR₀ htoR₀_surj hannL r (π₀₀ w) }
      map_mem' := LieSuperalgebra.map_mem_of_add_zero fun _ _ hw ↦ by
        rw [add_zero]; exact π₀₀.map_mem_grading hw
      map_bracket' := fun a b ↦ π₀₀.map_bracket a b }
  have hπ₀_surj : Function.Surjective π₀ := fun l ↦ by
    refine ⟨FreeLieSuperalgebra.ofEven R₀ ⟨proj ℒ 0 l, proj_mem ℒ 0 l⟩ +
      FreeLieSuperalgebra.ofOdd R₀ ⟨proj ℒ 1 l, proj_mem ℒ 1 l⟩, ?_⟩
    change π₀₀ _ = l
    rw [map_add, FreeLieSuperalgebra.lift_ofEven_apply, FreeLieSuperalgebra.lift_ofOdd_apply,
      proj_zero_add_proj_one]
  rcases P.lifting ℱ₀ π₀ hπ₀_surj with ⟨φ, hφ⟩
  let hbr₀ := isGradedIdeal_bracketIdeal ℱ₀ π₀.isGradedIdeal_kerSubmodule
  let _ := decompositionQuotientGrading ℱ₀ hbr₀.isGradedSubmodule
  let _ := quotientLieSuperalgebra ℱ₀ hbr₀
  let ℰ₀ := quotientGrading ℱ₀ (bracketIdeal ℱ₀ π₀.kerSubmodule)
  let p₀ : Hom _ ℰ₀ ℒ := quotientLift hbr₀ π₀ fun _ hw ↦
    (bracketIdeal_le_derivedSubmodule_inf ℱ₀ π₀.isGradedIdeal_kerSubmodule hw).2
  have hp₀ : IsCentralExtension p₀ :=
    { surjective := fun l ↦ by
        rcases hπ₀_surj l with ⟨w, rfl⟩
        exact ⟨mkQ ℱ₀ hbr₀ w, by rw [mkQ_apply, Submodule.mkQ_apply, quotientLift_mkQ]⟩
      ker_le_center := fun e he ↦ by
        rcases (mkQ_surjective ℱ₀ hbr₀) e with ⟨w, rfl⟩
        rw [Hom.mem_kerSubmodule_iff, mkQ_apply, Submodule.mkQ_apply, quotientLift_mkQ] at he
        rw [mem_centerSubmodule_iff]
        intro e'
        rcases (mkQ_surjective ℱ₀ hbr₀) e' with ⟨u, rfl⟩
        rw [← (mkQ ℱ₀ hbr₀).map_bracket, mkQ_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact bracket_mem_bracketIdeal_right ℱ₀ π₀.isGradedIdeal_kerSubmodule.isGradedSubmodule
          (π₀.mem_kerSubmodule_iff.mpr he) u }
  rw [eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  refine TensorProduct.inductionOn t (fun q z ↦ ?_) (fun u v hu hv ↦ by
    rw [map_add]; exact Submodule.add_mem _ hu hv)
  rcases Submodule.Quotient.mk_surjective _ q with ⟨l, rfl⟩
  rcases P.surjective l with ⟨x, rfl⟩
  rcases P.surjective z.val with ⟨s, hs⟩
  have hz : z = ⟨P.π s, hs ▸ z.property⟩ := Subtype.ext hs.symm
  rw [hz, centralExtensionMap_tmul, Submodule.mem_bot,
    schurMultiplier.mk_eq_zero_iff]
  have hs_epi : P.π s ∈ (centerSubmodule ℰ₀).map p₀.toLinearMap :=
    epicenter_le_map_center hp₀ (hHepi (hs ▸ z.property))
  have hps₀ : p₀ (mkQ ℱ₀ hbr₀ (φ s)) = P.π s := by
    rw [mkQ_apply, Submodule.mkQ_apply, quotientLift_mkQ]
    exact (Hom.comp_apply π₀ φ s).symm.trans (congrArg (fun g : Hom _ ℱ ℒ ↦ g s) hφ)
  have hφs_center : mkQ ℱ₀ hbr₀ (φ s) ∈ centerSubmodule ℰ₀ :=
    hp₀.mem_map_center_iff.mp (hps₀.symm ▸ hs_epi)
  have hbr_zero : mkQ ℱ₀ hbr₀ (φ (bracket ℱ x s)) = 0 := by
    rw [φ.map_bracket, (mkQ ℱ₀ hbr₀).map_bracket]
    exact bracket_eq_zero_of_mem_center_right ℰ₀ _ hφs_center
  rw [mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hbr_zero
  have hbr_ker₀ : φ (bracket ℱ x s) ∈ bracketIdeal ℱ₀_base π₀₀.kerSubmodule := by
    rw [bracketIdeal_def] at hbr_zero ⊢
    refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ Submodule.smul_mem _ (toR₀ r) ha) hbr_zero
    rintro _ ⟨a, r, hr, rfl⟩
    exact Submodule.subset_span ⟨a, r, π₀₀.mem_kerSubmodule_iff.mpr (π₀.mem_kerSubmodule_iff.mp hr),
      rfl⟩
  have hψ0 : ψ (φ (bracket ℱ x s)) = 0 := hψ_br_ker _ hbr_ker₀
  have hpx : π₀₀ (φ x) = P.π x :=
    (Hom.comp_apply π₀ φ x).symm.trans (congrArg (fun g : Hom _ ℱ ℒ ↦ g x) hφ)
  have hps : π₀₀ (φ s) = P.π s :=
    (Hom.comp_apply π₀ φ s).symm.trans (congrArg (fun g : Hom _ ℱ ℒ ↦ g s) hφ)
  have hsnd : (ψ (φ (bracket ℱ x s))).2.val = qG (bracket ℱ x s) := by
    rw [φ.map_bracket]
    change (ψ (bracket ℱ₀_base (φ x) (φ s))).2.val = qG (bracket ℱ x s)
    rw [ψ.map_bracket, centralCocycleLieSuperalgebra_bracket_apply]
    change (brL (ψ (φ x)).1 (ψ (φ s)).1).val = qG (bracket ℱ x s)
    rw [hψ_fst, hψ_fst, hpx, hps, hbrL_apply]
  have hqG0 : qG (bracket ℱ x s) = 0 := by
    rw [← hsnd, hψ0]; rfl
  change mkQ ℱ hbr_ker (bracket ℱ x s) = 0 at hqG0
  rwa [mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hqG0

/-- **Epicenter Criterion**: a graded central ideal `H ≤ Z(L)` is contained in the epicenter
`Z^*(L)` (`L : Type u`) iff the map `centralExtensionMap P hH hHZ` is identically zero. -/
theorem le_epicenter_iff_range_centralExtensionMap_eq_bot
    (P : FreePresentation.{_, u, _, u} ℒ ℱ)
    {H : Submodule R L} (hH : IsGradedIdeal ℒ H) (hHZ : H ≤ centerSubmodule ℒ) :
    H ≤ epicenter.{u} ℒ ↔ LinearMap.range (centralExtensionMap P hH hHZ) = ⊥ := by
  constructor
  · intro hHepi
    let R₁ := R ⧸ _root_.Module.annihilator R L
    let act : R₁ →ₗ[R] L →ₗ[R] L :=
      (_root_.Module.annihilator R L).liftQ
        { toFun := fun r ↦ r • LinearMap.id
          map_add' := fun r₁ r₂ ↦ LinearMap.ext fun l ↦ add_smul r₁ r₂ l
          map_smul' := fun c r ↦ LinearMap.ext fun l ↦ mul_smul c r l }
        (fun r hr ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun l ↦
          _root_.Module.mem_annihilator.mp hr l))
    have hsmall : Small.{u} R₁ := small_of_injective
      (f := fun q : R₁ ↦ (act q : L → L))
      fun q₁ q₂ ↦ Submodule.Quotient.induction_on (_root_.Module.annihilator R L) q₁ fun r₁ ↦
        Submodule.Quotient.induction_on (_root_.Module.annihilator R L) q₂ fun r₂ h ↦
          Ideal.Quotient.eq.mpr (_root_.Module.mem_annihilator.mpr fun l ↦ by
            rw [sub_smul, sub_eq_zero]
            exact congrFun h l)
    let : Small.{u} R₁ := hsmall
    let R₀ := Shrink.{u} R₁
    let : CommRing R₀ := (equivShrink R₁).symm.commRing
    let toR₀ : R →+* R₀ := (equivShrink R₁).symm.ringEquiv.symm.toRingHom.comp
      (Ideal.Quotient.mk (_root_.Module.annihilator R L))
    have htoR₀_surj : Function.Surjective toR₀ :=
      ((equivShrink R₁).symm.ringEquiv.symm.surjective).comp Ideal.Quotient.mk_surjective
    have hker_ann : ∀ r : R, toR₀ r = 0 → r ∈ _root_.Module.annihilator R L := fun r hr ↦ by
      have hq : Ideal.Quotient.mk (_root_.Module.annihilator R L) r = 0 :=
        (equivShrink R₁).symm.ringEquiv.symm.injective (hr.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq
    exact le_epicenter_forward_of_ringHom P hH hHZ hHepi R₀ toR₀ htoR₀_surj hker_ann
  · intro hbot h hhH
    rw [mem_epicenter_iff]
    intro E _ _ ℰ _ _ p hp
    rcases P.lifting ℰ p hp.surjective with ⟨φ, hφ⟩
    rcases P.surjective h with ⟨s, rfl⟩
    refine ⟨φ s, ?_, (Hom.comp_apply p φ s).symm.trans (congrArg (fun g : Hom _ ℱ ℒ ↦ g s) hφ)⟩
    rw [SetLike.mem_coe, mem_centerSubmodule_iff]
    intro e
    rcases P.surjective (p e) with ⟨x, hx⟩
    have hpx : p (φ x) = P.π x :=
      (Hom.comp_apply p φ x).symm.trans (congrArg (fun g : Hom _ ℱ ℒ ↦ g x) hφ)
    have hdiff_center : e - φ x ∈ centerSubmodule ℰ :=
      hp.ker_le_center (p.mem_kerSubmodule_iff.mpr (by rw [map_sub, hpx, hx, sub_self]))
    have hsplit : bracket ℰ (φ s) e =
        bracket ℰ (φ s) (e - φ x) + bracket ℰ (φ s) (φ x) := by
      rw [← map_add, sub_add_cancel]
    rw [hsplit, bracket_eq_zero_of_mem_center_right ℰ (φ s) hdiff_center, zero_add]
    have hbr_sx : ∀ (i j : ZMod 2),
        bracket ℰ (φ (proj ℱ i s)) (φ (proj ℱ j x)) = 0 := fun i j ↦ by
      have hsiH : P.π (proj ℱ i s) ∈ H := by
        rw [← P.π.proj_map i s]
        exact hH.isGradedSubmodule i (P.π s) hhH
      have hbr0 : centralExtensionMap P hH hHZ
          ((Submodule.Quotient.mk (P.π (proj ℱ j x)) : L ⧸ derivedSubmodule ℒ) ⊗ₜ[R]
            ⟨P.π (proj ℱ i s), hsiH⟩) = 0 := by
        rw [← Submodule.mem_bot R, ← hbot]
        exact ⟨_, rfl⟩
      rw [centralExtensionMap_tmul, schurMultiplier.mk_eq_zero_iff] at hbr0
      have hmap : (bracketIdeal ℱ P.π.kerSubmodule).map φ.toLinearMap ≤
          bracketIdeal ℰ (centerSubmodule ℰ) :=
        φ.map_bracketIdeal_le (by
          rintro _ ⟨r, hr, rfl⟩
          exact hp.ker_le_center (p.mem_kerSubmodule_iff.mpr
            ((Hom.comp_apply p φ r).symm.trans
              ((congrArg (fun g : Hom _ ℱ ℒ ↦ g r) hφ).trans (P.π.mem_kerSubmodule_iff.mp hr)))))
      rw [bracketIdeal_eq_bot_of_le_center ℰ le_rfl] at hmap
      have hφ_br : φ (bracket ℱ (proj ℱ j x) (proj ℱ i s)) = 0 :=
        (Submodule.mem_bot R).mp
          (hmap ⟨bracket ℱ (proj ℱ j x) (proj ℱ i s), hbr0, rfl⟩)
      rw [← φ.map_bracket, bracket_skew (proj_mem ℱ i s) (proj_mem ℱ j x), map_neg,
        Units.smul_def, ← Int.cast_smul_eq_zsmul R, map_smul, hφ_br, smul_zero, neg_zero]
    have hsplit_s : s = proj ℱ 0 s + proj ℱ 1 s := (proj_zero_add_proj_one ℱ s).symm
    have hsplit_x : x = proj ℱ 0 x + proj ℱ 1 x := (proj_zero_add_proj_one ℱ x).symm
    rw [hsplit_s, hsplit_x]
    simp only [map_add, LinearMap.add_apply, hbr_sx 0 0, hbr_sx 0 1, hbr_sx 1 0, hbr_sx 1 1,
      add_zero]

end EpicenterCriterion

end LieSuperalgebra
