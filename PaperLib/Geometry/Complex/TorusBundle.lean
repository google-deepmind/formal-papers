/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.KahlerRicci.Models

import Mathlib.LinearAlgebra.Countable
import TauCeti.RingTheory.Noetherian.Countable

/-!
# Complex Tori, Isogenies, Homological Lifting, and Constant-Cocycle Torus Bundles

Reusable complex-torus and principal-torus-bundle infrastructure built directly on `Mathlib` and
`TauCeti`'s smooth lattice-quotient manifolds `AddAction.orbitRel.Quotient L E`:

- **Holomorphic translations and torus isogenies**: smooth/holomorphic translation diffeomorphisms
  `TauCeti.torusTranslation` on `AddAction.orbitRel.Quotient L E` (compatible with the additive
  translation action), the isogeny predicate `TauCeti.IsTorusIsogeny` on `AddMonoidHom` (closure
  under identities and composition, finite-index sublattice criterion, and multiplication-by-$n$
  isogenies on complex and real tori with exact kernel cardinality), and countability of
  sublattices and finite-index sublattices of any finitely generated $\mathbb{Z}$-lattice.
- **Homological lifting theorems for principal torus bundles**: proved under standard Lean axioms,
  diagram chases proving the
  torsion-Chern constant-cocycle lifting theorem (`TauCeti.exists_lift_of_isTorsion_chern`) and the
  zero-Chern isogeny extension lifting theorem (`TauCeti.exists_lift_of_chern_eq_zero`), together
  with non-uniqueness by $\ker q \cap \ker c'$ and concrete sharpness counterexamples.
- **Constant-cocycle principal torus bundles and equivariant slice gluing**: the constant-cocycle
  predicate `TauCeti.IsConstantCocycle`, the twisted principal bundle quotient
  `TauCeti.TwistedTorusBundle` with its free fiberwise `AddAction`, local trivializations,
  transition laws, and pullback equivalence, and the global equivariant slice-gluing and retraction
  equivalence (`TauCeti.GluedSlice`, `TauCeti.retractToSlice`, `TauCeti.equivFiberProduct`,
  `TauCeti.equivPullbackBundle`).
- **Nontrivial witnesses**: explicit positive and negative witnesses on
  `TauCeti.GaussianComplexTorus`, a non-coboundary constant $1$-cocycle on a $3$-set cover, and
  homological sharpness counterexamples.

## Main declarations

- `TauCeti.torusTranslation`, `TauCeti.torusTranslationHom`, `TauCeti.torusTranslation_injective`,
  `TauCeti.contMDiff_torusTranslation_uncurry`.
- `TauCeti.IsTorusIsogeny`, `TauCeti.isTorusIsogeny_id`, `TauCeti.IsTorusIsogeny.comp`,
  `TauCeti.isTorusIsogeny_orbitRelQuotientMap_id_iff`, `TauCeti.isTorusIsogeny_nsmul`,
  `TauCeti.card_ker_nsmul_orbitRelQuotient`.
- `TauCeti.countable_sublattices`, `TauCeti.countable_finiteIndex_sublattices`,
  `TauCeti.countable_finiteIndex_sublattices_of_isZLattice`.
- `TauCeti.exists_lift_of_isTorsion_chern`, `TauCeti.not_exists_lift_of_not_isTorsion_chern`,
  `TauCeti.exists_lift_of_chern_eq_zero`, `TauCeti.lift_add_mem_iff_of_chern_eq_zero`,
  `TauCeti.exists_ne_lift_of_chern_eq_zero`, `TauCeti.not_exists_lift_of_chern_ne_zero`.
- `TauCeti.IsConstantCocycle`, `TauCeti.IsConstantCocycle.symm`,
  `TauCeti.IsConstantCocycle.pullback`, `TauCeti.IsConstantCocycle.map`.
- `TauCeti.twistedTorusSetoid`, `TauCeti.TwistedTorusBundle`, `TauCeti.TwistedTorusBundle.mk`,
  `TauCeti.TwistedTorusBundle.proj`, `TauCeti.TwistedTorusBundle.instAddAction`,
  `TauCeti.TwistedTorusBundle.localTriv`, `TauCeti.TwistedTorusBundle.localTriv_transition`,
  `TauCeti.TwistedTorusBundle.pullbackEquiv`, `TauCeti.TwistedTorusBundle.trivialEquiv`,
  `TauCeti.TwistedTorusBundle.map`, `TauCeti.TwistedTorusBundle.mapFiberEquiv`.
- `TauCeti.localSlice`, `TauCeti.gluedSliceSetoid`, `TauCeti.GluedSlice`,
  `TauCeti.gluedSliceProj`, `TauCeti.retractToSlice`, `TauCeti.equivFiberProduct`,
  `TauCeti.equivPullbackBundle`.
- `TauCeti.nontrivial_orbitRelQuotient`, `TauCeti.instNontrivialGaussianComplexTorus`,
  `TauCeti.exists_torusTranslation_gaussian_ne_refl`,
  `TauCeti.isTorusIsogeny_two_gaussianComplexTorus`,
  `TauCeti.not_isTorusIsogeny_zero_gaussianComplexTorus`,
  `TauCeti.exists_nontrivial_noncoboundary_isConstantCocycle`,
  `TauCeti.exists_not_isConstantCocycle`.

## References

* Shin-ichi Matsumura, Chenghao Qing, *On compact K\"ahler manifolds with pseudo-effective
  tangent bundle*, arXiv:2502.00623 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped ContDiff Manifold Pointwise

namespace TauCeti

/-! ### Part 1: Complex tori, translations, isogenies, and sublattice countability -/

section TorusTranslation
noncomputable section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [LocallyCompactSpace E] {R : Type*} [Ring R] [Module R E]
  (L : Submodule R E) [DiscreteTopology L] {n : ℕ∞ω}

/-- The $C^n$ (in particular holomorphic for $\mathbb{k} = \mathbb{C}$, $n = \infty$) translation
diffeomorphism $x \mapsto x + a$ on the quotient Lie group `AddAction.orbitRel.Quotient L E`. -/
def torusTranslation (a : AddAction.orbitRel.Quotient L E) :
    Diffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) (AddAction.orbitRel.Quotient L E)
      (AddAction.orbitRel.Quotient L E) n where
  toEquiv := Equiv.addRight a
  contMDiff_toFun := contMDiff_id.add contMDiff_const
  contMDiff_invFun := contMDiff_id.add contMDiff_const

theorem torusTranslation_def (a : AddAction.orbitRel.Quotient L E) :
    (torusTranslation (𝕜 := 𝕜) (n := n) L a).toEquiv = Equiv.addRight a := rfl

@[simp, grind =] theorem torusTranslation_apply (a x : AddAction.orbitRel.Quotient L E) :
    torusTranslation (𝕜 := 𝕜) (n := n) L a x = x + a := rfl

/-- Evaluation of the inverse of `TauCeti.torusTranslation` at a point. -/
@[grind =] theorem torusTranslation_symm_apply (a x : AddAction.orbitRel.Quotient L E) :
    (torusTranslation (𝕜 := 𝕜) (n := n) L a).symm x = x - a :=
  (sub_eq_add_neg x a).symm

/-- Compatibility of `TauCeti.torusTranslation` with the canonical `AddAction` on the torus. -/
theorem torusTranslation_eq_vadd (a x : AddAction.orbitRel.Quotient L E) :
    torusTranslation (𝕜 := 𝕜) (n := n) L a x = a +ᵥ x := add_comm x a

@[simp] theorem torusTranslation_zero :
    torusTranslation (𝕜 := 𝕜) (n := n) L 0 = Diffeomorph.refl 𝓘(𝕜, E) _ n := by
  ext x; simp

@[simp] theorem torusTranslation_add (a b : AddAction.orbitRel.Quotient L E) :
    torusTranslation (𝕜 := 𝕜) (n := n) L (a + b) =
      (torusTranslation (𝕜 := 𝕜) (n := n) L a).trans
        (torusTranslation (𝕜 := 𝕜) (n := n) L b) := by
  ext x; simp [add_assoc]

@[simp] theorem torusTranslation_symm (a : AddAction.orbitRel.Quotient L E) :
    (torusTranslation (𝕜 := 𝕜) (n := n) L a).symm =
      torusTranslation (𝕜 := 𝕜) (n := n) L (-a) := by
  ext x; rw [torusTranslation_symm_apply, torusTranslation_apply, sub_eq_add_neg]

/-- The translation map $a \mapsto (x \mapsto x + a)$ is injective. -/
theorem torusTranslation_injective :
    Injective (torusTranslation (𝕜 := 𝕜) (n := n) L) := fun _ _ hab ↦ by
  simpa using DFunLike.congr_fun hab 0

/-- The action map `(a, x) ↦ torusTranslation L a x` is jointly $C^n$. -/
theorem contMDiff_torusTranslation_uncurry :
    ContMDiff (𝓘(𝕜, E).prod 𝓘(𝕜, E)) 𝓘(𝕜, E) n
      (fun p : AddAction.orbitRel.Quotient L E × AddAction.orbitRel.Quotient L E ↦
        torusTranslation (𝕜 := 𝕜) (n := n) L p.1 p.2) :=
  contMDiff_snd.add contMDiff_fst

/-- The translation homomorphism from `Multiplicative (AddAction.orbitRel.Quotient L E)` into the
diffeomorphism group of the torus `AddAction.orbitRel.Quotient L E`. -/
def torusTranslationHom :
    Multiplicative (AddAction.orbitRel.Quotient L E) →*
      (AddAction.orbitRel.Quotient L E ≃ₘ^n⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯
        AddAction.orbitRel.Quotient L E) where
  toFun a := torusTranslation (𝕜 := 𝕜) (n := n) L (Multiplicative.toAdd a)
  map_one' := torusTranslation_zero L
  map_mul' a b := by
    ext x
    simp only [toAdd_mul, torusTranslation_apply, Diffeomorph.mul_apply]
    abel

@[simp, grind =] theorem torusTranslationHom_apply
    (a : Multiplicative (AddAction.orbitRel.Quotient L E)) :
    torusTranslationHom (𝕜 := 𝕜) (n := n) L a =
      torusTranslation (𝕜 := 𝕜) (n := n) L (Multiplicative.toAdd a) := rfl

/-- The translation homomorphism `TauCeti.torusTranslationHom` is injective. -/
theorem torusTranslationHom_injective :
    Injective (torusTranslationHom (𝕜 := 𝕜) (n := n) L) := fun _ _ h ↦
  Multiplicative.toAdd.injective (torusTranslation_injective L h)

end
end TorusTranslation

section TorusIsogeny

/-- An additive group homomorphism $\varphi : A' \to A$ is a *torus isogeny* (finite-kernel
epimorphism) if it is surjective and has finite kernel. -/
def IsTorusIsogeny {A' A : Type*} [AddGroup A'] [AddGroup A] (φ : A' →+ A) : Prop :=
  Surjective φ ∧ Finite φ.ker

/-- Definitional equality for `TauCeti.IsTorusIsogeny`. -/
theorem isTorusIsogeny_def {A' A : Type*} [AddGroup A'] [AddGroup A] (φ : A' →+ A) :
    IsTorusIsogeny φ = (Surjective φ ∧ Finite φ.ker) := rfl

/-- Unfolding characterization of `TauCeti.IsTorusIsogeny`. -/
@[simp, grind =] theorem isTorusIsogeny_iff {A' A : Type*} [AddGroup A'] [AddGroup A]
    {φ : A' →+ A} : IsTorusIsogeny φ ↔ Surjective φ ∧ Finite φ.ker := Iff.rfl

/-- The identity homomorphism on an additive group is a torus isogeny. -/
theorem isTorusIsogeny_id (A : Type*) [AddGroup A] : IsTorusIsogeny (AddMonoidHom.id A) := by
  refine ⟨surjective_id, ?_⟩
  have : Subsingleton (AddMonoidHom.id A).ker :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (by simp at hx hy; exact hx.trans hy.symm)⟩
  infer_instance

/-- Every additive group equivalence is a torus isogeny. -/
theorem isTorusIsogeny_of_addEquiv {A' A : Type*} [AddGroup A'] [AddGroup A] (e : A' ≃+ A) :
    IsTorusIsogeny e.toAddMonoidHom := by
  refine ⟨e.surjective, ?_⟩
  have : Subsingleton e.toAddMonoidHom.ker :=
    ⟨fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ Subtype.ext (by simp at hx hy; exact hx.trans hy.symm)⟩
  infer_instance

/-- The composition of two torus isogenies is a torus isogeny. -/
theorem IsTorusIsogeny.comp {A'' A' A : Type*} [AddGroup A''] [AddGroup A'] [AddGroup A]
    {φ : A' →+ A} {ψ : A'' →+ A'} (hφ : IsTorusIsogeny φ) (hψ : IsTorusIsogeny ψ) :
    IsTorusIsogeny (φ.comp ψ) := by
  refine ⟨hφ.1.comp hψ.1, ?_⟩
  have : Finite φ.ker := hφ.2
  have : Finite ψ.ker := hψ.2
  let f : (φ.comp ψ).ker → φ.ker := fun x ↦ ⟨ψ x.val, x.property⟩
  have hfiber : ∀ y : φ.ker, Finite {x : (φ.comp ψ).ker // f x = y} := fun y ↦ by
    by_cases hne : Nonempty {x : (φ.comp ψ).ker // f x = y}
    · obtain ⟨⟨x₀, hx₀⟩⟩ := hne
      refine Finite.of_injective
        (fun z : {x : (φ.comp ψ).ker // f x = y} ↦ (⟨z.val.val - x₀.val, by
          simp only [AddMonoidHom.mem_ker, map_sub]
          have h1 : ψ z.val.val = y.val := congrArg Subtype.val z.property
          have h2 : ψ x₀.val = y.val := congrArg Subtype.val hx₀
          rw [h1, h2, sub_self]⟩ : ψ.ker)) ?_
      intro z₁ z₂ hz
      exact Subtype.ext (Subtype.ext (sub_left_inj.mp (congrArg Subtype.val hz)))
    · have : IsEmpty {x : (φ.comp ψ).ker // f x = y} := not_nonempty_iff.mp hne
      infer_instance
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)

end TorusIsogeny

section SublatticeAndNsmulIsogeny

/-- For submodules $L' \le L$ of an abelian group $E$, the kernel of the induced projection
$E / L' \to E / L$ is additively equivalent to $L / L'$. -/
noncomputable def orbitRelQuotientMapIdKerEquiv {E : Type*} [AddCommGroup E]
    {L' L : Submodule ℤ E} (hL : L' ≤ L) :
    (L'.orbitRelQuotientMap L LinearMap.id (by simpa using hL)).ker ≃+
      (L ⧸ L'.comap L.subtype) := by
  let φ : L →+ (L'.orbitRelQuotientMap L LinearMap.id (by simpa using hL)).ker :=
    { toFun v := ⟨Quotient.mk
        (AddAction.orbitRel L' E) v.val, by simp [AddMonoidHom.mem_ker, v.property]⟩
      map_zero' := Subtype.ext L'.orbitRelQuotient_mk_zero
      map_add' x y := Subtype.ext (L'.orbitRelQuotient_mk_add x.val y.val) }
  have hsurj : Surjective φ := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h x =>
    exact ⟨⟨x, by simpa [AddMonoidHom.mem_ker] using hq⟩, rfl⟩
  have hker : φ.ker = (L'.comap L.subtype).toAddSubgroup := by
    ext v; simp [φ, AddMonoidHom.mem_ker, Subtype.ext_iff]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)

/-- **Sublattice isogeny criterion**: for submodules $L' \le L$ of an abelian group $E$, the
canonical quotient homomorphism $E / L' \to E / L$ is a torus isogeny if and only if $L'$ has
finite index in $L$. -/
theorem isTorusIsogeny_orbitRelQuotientMap_id_iff {E : Type*} [AddCommGroup E]
    {L' L : Submodule ℤ E} (hL : L' ≤ L) :
    IsTorusIsogeny (L'.orbitRelQuotientMap L LinearMap.id (by simpa using hL)) ↔
      Finite (L ⧸ L'.comap L.subtype) := by
  rw [isTorusIsogeny_iff, and_iff_right (L'.orbitRelQuotientMap_surjective L surjective_id _)]
  exact (orbitRelQuotientMapIdKerEquiv hL).toEquiv.finite_iff

/-- On a real vector space $E$ with a $\mathbb{Z}$-submodule $L$, for nonzero $n \in \mathbb{N}$
the kernel of multiplication by $n$ on $E / L$ is additively equivalent to $L / n L$. -/
noncomputable def kerNsmulOrbitRelQuotientEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : Submodule ℤ E) {n : ℕ} (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) n).ker ≃+
      (L ⧸ ((n : ℝ) • L).submoduleOf L) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hmk_nsmul (x : E) :
      n • Quotient.mk (AddAction.orbitRel L E) x =
        Quotient.mk (AddAction.orbitRel L E) (n • x) := by
    simpa only [L.coe_orbitRelQuotientMkHom] using (map_nsmul L.orbitRelQuotientMkHom n x).symm
  let ψ : L →+ (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) n).ker :=
    { toFun v := ⟨Quotient.mk (AddAction.orbitRel L E) ((n : ℝ)⁻¹ • (v : E)), by
        simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, hmk_nsmul]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul]
        exact L.orbitRelQuotient_mk_eq_zero_iff.mpr v.property⟩
      map_zero' := Subtype.ext (by simp [smul_zero])
      map_add' x y := Subtype.ext (by simp [smul_add]) }
  have hsurj : Surjective ψ := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h x =>
    have hnx : n • x ∈ L := by
      simp only [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, hmk_nsmul,
        L.orbitRelQuotient_mk_eq_zero_iff] at hq
      exact hq
    refine ⟨⟨n • x, hnx⟩, Subtype.ext ?_⟩
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hnR, one_smul]
  have hker : ψ.ker = (((n : ℝ) • L).submoduleOf L).toAddSubgroup := by
    ext v
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff, AddSubgroup.coe_zero, Submodule.mem_toAddSubgroup,
      ZLattice.mem_smul_submoduleOf_iff]
    change Quotient.mk (AddAction.orbitRel L E) ((n : ℝ)⁻¹ • (v : E)) = 0 ↔ ∃ w : L, n • w = v
    rw [L.orbitRelQuotient_mk_eq_zero_iff]
    constructor
    · intro hv
      refine ⟨⟨(n : ℝ)⁻¹ • (v : E), hv⟩, Subtype.ext ?_⟩
      simp only [Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ hnR, one_smul]
    · rintro ⟨w, rfl⟩
      simpa only [Submodule.coe_smul_of_tower, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hnR, one_smul] using w.property
  exact (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)

/-- Multiplication by any nonzero $n \in \mathbb{N}$ on $E / L$ (for a real normed space $E$) is
surjective. -/
theorem nsmul_orbitRelQuotient_surjective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {n : ℕ} (hn : n ≠ 0) :
    Surjective (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) n) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  intro q
  induction q using Quotient.inductionOn with | h x =>
  refine ⟨Quotient.mk (AddAction.orbitRel L E) ((n : ℝ)⁻¹ • x), ?_⟩
  have hq : n • Quotient.mk (AddAction.orbitRel L E) ((n : ℝ)⁻¹ • x) =
      Quotient.mk (AddAction.orbitRel L E) (n • ((n : ℝ)⁻¹ • x)) := by
    simpa only [L.coe_orbitRelQuotientMkHom] using
      (map_nsmul L.orbitRelQuotientMkHom n ((n : ℝ)⁻¹ • x)).symm
  simp only [nsmulAddMonoidHom_apply]
  rw [hq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hnR, one_smul]

/-- For a full lattice $L$ in a finite-dimensional real normed space $E$ and any nonzero
$n \in \mathbb{N}$, the kernel of multiplication by $n$ on the torus $E / L$ has cardinality
$n^{\dim_{\mathbb{R}} E}$. -/
theorem card_ker_nsmul_orbitRelQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn : n ≠ 0) :
    Nat.card (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) n).ker =
      n ^ Module.finrank ℝ E := by
  rw [Nat.card_congr (kerNsmulOrbitRelQuotientEquiv L hn).toEquiv,
    ZLattice.card_quotient_smul_submoduleOf]

/-- **Multiplication-by-$n$ isogeny theorem**: for a full lattice $L$ in a finite-dimensional real
normed space $E$ and any nonzero $n \in \mathbb{N}$, multiplication by $n$ on $E / L$ is a torus
isogeny. -/
theorem isTorusIsogeny_nsmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hn : n ≠ 0) :
    IsTorusIsogeny (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) n) := by
  refine ⟨nsmul_orbitRelQuotient_surjective L hn, Nat.finite_of_card_ne_zero ?_⟩
  rw [card_ker_nsmul_orbitRelQuotient L hn]
  exact pow_ne_zero _ hn

end SublatticeAndNsmulIsogeny

section SublatticeCountability

/-- Every finitely generated $\mathbb{Z}$-submodule $L$ of an abelian group $E$ contains only
countably many $\mathbb{Z}$-submodules $L' \le L$. -/
theorem countable_sublattices {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    [Module.Finite ℤ L] : Countable {L' : Submodule ℤ E // L' ≤ L} := by
  have : Countable L := Countable.of_moduleFinite (R := ℤ)
  have : IsNoetherian ℤ L := isNoetherian_of_isNoetherianRing_of_finite ℤ L
  have : Countable (Submodule ℤ L) := Submodule.countable_of_isNoetherian
  refine Function.Injective.countable
    (f := fun L' : {L' : Submodule ℤ E // L' ≤ L} ↦ L'.val.comap L.subtype) ?_
  intro L₁ L₂ h
  dsimp only at h
  apply Subtype.ext; ext x
  exact ⟨fun hx ↦ by
      have hmem : (⟨x, L₁.property hx⟩ : L) ∈ L₁.val.comap L.subtype := hx
      rwa [h] at hmem,
    fun hx ↦ by
      have hmem : (⟨x, L₂.property hx⟩ : L) ∈ L₂.val.comap L.subtype := hx
      rwa [← h] at hmem⟩

/-- Every finitely generated $\mathbb{Z}$-submodule $L$ of an abelian group $E$ contains only
countably many finite-index sublattices $L' \le L$. -/
theorem countable_finiteIndex_sublattices {E : Type*} [AddCommGroup E] (L : Submodule ℤ E)
    [Module.Finite ℤ L] :
    Countable {L' : Submodule ℤ E // L' ≤ L ∧ Finite (L ⧸ L'.comap L.subtype)} := by
  have : Countable {L' : Submodule ℤ E // L' ≤ L} := countable_sublattices L
  refine Function.Injective.countable
    (f := fun L' : {L' : Submodule ℤ E // L' ≤ L ∧ Finite (L ⧸ L'.comap L.subtype)} ↦
      (⟨L'.val, L'.property.1⟩ : {L' : Submodule ℤ E // L' ≤ L})) ?_
  intro L₁ L₂ h
  exact Subtype.ext (Subtype.mk.inj h)

/-- Every full lattice $L$ in a finite-dimensional real normed space $E$ contains only countably
many finite-index sublattices $L' \le L$. -/
theorem countable_finiteIndex_sublattices_of_isZLattice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    Countable {L' : Submodule ℤ E // L' ≤ L ∧ Finite (L ⧸ L'.comap L.subtype)} := by
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  exact countable_finiteIndex_sublattices L

end SublatticeCountability

/-! ### Part 2: Homological lifting theorems for principal torus bundles -/

section HomologicalLifting

/-- **Torsion-Chern constant-cocycle lifting theorem**: in a commutative diagram of additive group
homomorphisms with surjective $u : H^1_C \to H^1_{\mathcal{O}}$, torsion-free $H^2_C$, exactness
at $H^1_{\mathcal{O}_A}$ ($\ker c \subseteq \mathrm{im}\,\mathrm{exp}$), and exactness at $H^2_L$
($\ker \iota \subseteq \mathrm{im}\,c'$), every class $\eta \in H^1_{\mathcal{O}_A}$ whose Chern
class $c(\eta) \in H^2_L$ is torsion lifts to a constant-cocycle class $\alpha' \in H^1_A$ with
$v(\alpha') = \eta$. -/
theorem exists_lift_of_isTorsion_chern
    {H1C H1A H2L H2C H1O H1OA : Type*}
    [AddGroup H1C] [AddGroup H1A] [AddGroup H2L] [AddGroup H2C] [AddGroup H1O] [AddGroup H1OA]
    (exp' : H1C →+ H1A) (c' : H1A →+ H2L) (ι : H2L →+ H2C)
    (exp : H1O →+ H1OA) (c : H1OA →+ H2L) (u : H1C →+ H1O) (v : H1A →+ H1OA)
    (hcomm_exp : ∀ x, v (exp' x) = exp (u x))
    (hcomm_c : ∀ x, c (v x) = c' x)
    (hu : Surjective u)
    (hH2C : ∀ x : H2C, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0)
    (hexact_OA : ∀ η, c η = 0 → ∃ β, exp β = η)
    (hexact_L : ∀ y, ι y = 0 → ∃ α, c' α = y)
    {η : H1OA} (htor : ∃ n : ℕ, n ≠ 0 ∧ n • c η = 0) :
    ∃ α' : H1A, v α' = η := by
  obtain ⟨n, hn, hnc⟩ := htor
  have hι : ι (c η) = 0 := hH2C (ι (c η)) n hn (by rw [← map_nsmul, hnc, map_zero])
  obtain ⟨α, hα⟩ := hexact_L (c η) hι
  obtain ⟨β, hβ⟩ := hexact_OA (η - v α) (by rw [map_sub, hcomm_c, hα, sub_self])
  obtain ⟨γ, hγ⟩ := hu β
  exact ⟨exp' γ + α, by rw [map_add, hcomm_exp, hγ, hβ, sub_add_cancel]⟩

/-- **Sharpness of the torsion hypothesis**: there exists a commutative diagram of nontrivial
additive groups satisfying every hypothesis of `TauCeti.exists_lift_of_isTorsion_chern` except
that $c(\eta)$ is torsion, for which no lift $\alpha'$ with $v(\alpha') = \eta$ exists. -/
theorem not_exists_lift_of_not_isTorsion_chern :
    ∃ (exp' : ℤ →+ ℤ) (c' : ℤ →+ ℤ) (ι : ℤ →+ ℤ)
      (exp : ℤ →+ ℤ × ℤ) (c : ℤ × ℤ →+ ℤ) (u : ℤ →+ ℤ) (v : ℤ →+ ℤ × ℤ) (η : ℤ × ℤ),
      (∀ x, v (exp' x) = exp (u x)) ∧ (∀ x, c (v x) = c' x) ∧ Surjective u ∧
      (∀ x : ℤ, ∀ n : ℕ, n ≠ 0 → n • x = 0 → x = 0) ∧
      (∀ η', c η' = 0 → ∃ β, exp β = η') ∧ (∀ y, ι y = 0 → ∃ α, c' α = y) ∧
      (¬ ∃ n : ℕ, n ≠ 0 ∧ n • c η = 0) ∧ (¬ ∃ α' : ℤ, v α' = η) := by
  refine ⟨AddMonoidHom.id ℤ, 0, AddMonoidHom.id ℤ, AddMonoidHom.inl ℤ ℤ,
    AddMonoidHom.snd ℤ ℤ, AddMonoidHom.id ℤ, AddMonoidHom.inl ℤ ℤ, (0, 1),
    fun _ ↦ rfl, fun _ ↦ rfl, surjective_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro x n hn hnx
    rw [nsmul_eq_mul] at hnx
    exact (mul_eq_zero.mp hnx).resolve_left (Nat.cast_ne_zero.mpr hn)
  · rintro ⟨x, y⟩ hy; exact ⟨x, Prod.ext rfl (by simpa using hy.symm)⟩
  · intro y hy; exact ⟨0, by simpa using hy.symm⟩
  · rintro ⟨n, hn, hnc⟩
    change n • (1 : ℤ) = 0 at hnc
    rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hnc
    exact hn hnc
  · rintro ⟨α', hα'⟩; have h2 : (0 : ℤ) = 1 := congrArg Prod.snd hα'; omega

/-- **Zero-Chern isogeny extension lifting theorem**: given homomorphisms
$\mathrm{exp}' : H^1_{\mathcal{O}} \to H^1_{\mathcal{O}_{A'}}$,
$\mathrm{exp} : H^1_{\mathcal{O}} \to H^1_{\mathcal{O}_A}$,
$q : H^1_{\mathcal{O}_{A'}} \to H^1_{\mathcal{O}_A}$,
$c' : H^1_{\mathcal{O}_{A'}} \to H^2_{L'}$, and $c : H^1_{\mathcal{O}_A} \to H^2_L$ with
$q \circ \mathrm{exp}' = \mathrm{exp}$, $c' \circ \mathrm{exp}' = 0$, and
$\ker c \subseteq \mathrm{im}\,\mathrm{exp}$, every class $\eta \in H^1_{\mathcal{O}_A}$ with
$c(\eta) = 0$ lifts to a class $\eta' \in H^1_{\mathcal{O}_{A'}}$ satisfying $q(\eta') = \eta$ and
$c'(\eta') = 0$. -/
theorem exists_lift_of_chern_eq_zero
    {H1O H1OA' H1OA H2L' H2L : Type*}
    [AddGroup H1O] [AddGroup H1OA'] [AddGroup H1OA] [AddGroup H2L'] [AddGroup H2L]
    (exp' : H1O →+ H1OA') (exp : H1O →+ H1OA) (q : H1OA' →+ H1OA)
    (c' : H1OA' →+ H2L') (c : H1OA →+ H2L)
    (hcomm : ∀ β, q (exp' β) = exp β)
    (hzero : ∀ β, c' (exp' β) = 0)
    (hexact : ∀ η, c η = 0 → ∃ β, exp β = η)
    {η : H1OA} (hc : c η = 0) :
    ∃ η' : H1OA', q η' = η ∧ c' η' = 0 := by
  obtain ⟨β, hβ⟩ := hexact η hc
  exact ⟨exp' β, by rw [hcomm, hβ], hzero β⟩

/-- Shifting a zero-Chern lift $\eta'$ by $\delta$ preserves $q(\eta' + \delta) = \eta$ and
$c'(\eta' + \delta) = 0$ if and only if $\delta \in \ker q \cap \ker c'$. -/
theorem lift_add_mem_iff_of_chern_eq_zero
    {H1OA' H1OA H2L' : Type*} [AddGroup H1OA'] [AddGroup H1OA] [AddGroup H2L']
    {q : H1OA' →+ H1OA} {c' : H1OA' →+ H2L'} {η : H1OA} {η' : H1OA'}
    (hη' : q η' = η ∧ c' η' = 0) (δ : H1OA') :
    (q (η' + δ) = η ∧ c' (η' + δ) = 0) ↔ δ ∈ q.ker ⊓ c'.ker := by
  simp only [map_add, hη'.1, hη'.2, add_eq_left, zero_add, AddSubgroup.mem_inf,
    AddMonoidHom.mem_ker]

/-- Whenever $\ker q \cap \ker c'$ contains a nonzero element, every zero-Chern lift in
`TauCeti.exists_lift_of_chern_eq_zero` is non-unique. -/
theorem exists_ne_lift_of_chern_eq_zero
    {H1OA' H1OA H2L' : Type*} [AddGroup H1OA'] [AddGroup H1OA] [AddGroup H2L']
    {q : H1OA' →+ H1OA} {c' : H1OA' →+ H2L'} {η : H1OA} {η' : H1OA'}
    (hη' : q η' = η ∧ c' η' = 0) {δ : H1OA'} (hδ_ne : δ ≠ 0) (hδ : δ ∈ q.ker ⊓ c'.ker) :
    ∃ η'' : H1OA', η'' ≠ η' ∧ q η'' = η ∧ c' η'' = 0 :=
  ⟨η' + δ, fun h ↦ hδ_ne (add_eq_left.mp h),
    (lift_add_mem_iff_of_chern_eq_zero hη' δ).mpr hδ⟩

/-- **Sharpness of the vanishing-Chern hypothesis**: there exists a diagram of nontrivial additive
groups satisfying every hypothesis of `TauCeti.exists_lift_of_chern_eq_zero` except $c(\eta) = 0$,
for which no lift $\eta'$ with $q(\eta') = \eta$ and $c'(\eta') = 0$ exists. -/
theorem not_exists_lift_of_chern_ne_zero :
    ∃ (exp' : ℤ →+ ℤ × ℤ) (exp : ℤ →+ ℤ × ℤ) (q : ℤ × ℤ →+ ℤ × ℤ)
      (c' : ℤ × ℤ →+ ℤ) (c : ℤ × ℤ →+ ℤ) (η : ℤ × ℤ),
      (∀ β, q (exp' β) = exp β) ∧ (∀ β, c' (exp' β) = 0) ∧
      (∀ η', c η' = 0 → ∃ β, exp β = η') ∧ c η ≠ 0 ∧
      (¬ ∃ η' : ℤ × ℤ, q η' = η ∧ c' η' = 0) := by
  let q : ℤ × ℤ →+ ℤ × ℤ :=
    { toFun p := (p.1, 2 * p.2)
      map_zero' := by simp
      map_add' x y := Prod.ext rfl (by simp [mul_add]) }
  refine ⟨AddMonoidHom.inl ℤ ℤ, AddMonoidHom.inl ℤ ℤ, q,
    AddMonoidHom.snd ℤ ℤ, AddMonoidHom.snd ℤ ℤ, (0, 1),
    fun β ↦ by simp [q], fun _ ↦ rfl, ?_, by simp, ?_⟩
  · rintro ⟨x, y⟩ hy; exact ⟨x, Prod.ext rfl (by simpa using hy.symm)⟩
  · rintro ⟨⟨x, y⟩, hq, _⟩; have h2 : 2 * y = 1 := congrArg Prod.snd hq; omega

end HomologicalLifting

/-! ### Part 3: Constant-cocycle principal torus bundles and equivariant slice gluing -/

section ConstantCocycle

variable {I Y A : Type*} [AddCommGroup A]

/-- A family of constant transitions $a_{ij} \in A$ on a cover $\{U_i\}_{i \in I}$ of $Y$ is a
*constant $1$-cocycle* if $a_{ii} = 0$ for all $i$ and $a_{ij} + a_{jk} = a_{ik}$ whenever
$U_i \cap U_j \cap U_k \neq \emptyset$. -/
def IsConstantCocycle (U : I → Set Y) (a : I → I → A) : Prop :=
  (∀ i, a i i = 0) ∧ ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a i j + a j k = a i k

theorem isConstantCocycle_def (U : I → Set Y) (a : I → I → A) :
    IsConstantCocycle U a =
      ((∀ i, a i i = 0) ∧ ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a i j + a j k = a i k) := rfl

@[simp, grind =] theorem isConstantCocycle_iff {U : I → Set Y} {a : I → I → A} :
    IsConstantCocycle U a ↔
      (∀ i, a i i = 0) ∧ ∀ i j k, (U i ∩ U j ∩ U k).Nonempty → a i j + a j k = a i k := Iff.rfl

/-- The identically zero transition family is a constant $1$-cocycle. -/
theorem IsConstantCocycle.zero (U : I → Set Y) : IsConstantCocycle U (fun _ _ ↦ (0 : A)) :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ add_zero 0⟩

/-- Every constant $0$-cochain $b : I \to A$ determines a constant coboundary $1$-cocycle
$a_{ij} = b_j - b_i$. -/
theorem IsConstantCocycle.coboundary (U : I → Set Y) (b : I → A) :
    IsConstantCocycle U (fun i j ↦ b j - b i) :=
  ⟨fun i ↦ sub_self (b i), fun i j k _ ↦ by dsimp only; abel⟩

/-- Antisymmetry of a constant $1$-cocycle on nonempty pairwise overlaps: $a_{ji} = -a_{ij}$. -/
theorem IsConstantCocycle.symm {U : I → Set Y} {a : I → I → A} (hcoc : IsConstantCocycle U a)
    {i j : I} (hij : (U i ∩ U j).Nonempty) : a j i = -a i j := by
  obtain ⟨y, hyi, hyj⟩ := hij
  exact eq_neg_of_add_eq_zero_right <| by rw [hcoc.2 i j i ⟨y, ⟨hyi, hyj⟩, hyi⟩, hcoc.1 i]

/-- Sum of opposite transitions vanishes on nonempty pairwise overlaps: $a_{ij} + a_{ji} = 0$. -/
theorem IsConstantCocycle.add_symm {U : I → Set Y} {a : I → I → A} (hcoc : IsConstantCocycle U a)
    {i j : I} (hij : (U i ∩ U j).Nonempty) : a i j + a j i = 0 := by
  rw [hcoc.symm hij, add_neg_cancel]

/-- Pullback of a constant $1$-cocycle along any map $u : W \to Y$. -/
theorem IsConstantCocycle.pullback {W : Type*} {U : I → Set Y} {a : I → I → A}
    (hcoc : IsConstantCocycle U a) (u : W → Y) :
    IsConstantCocycle (fun i ↦ u ⁻¹' U i) a :=
  ⟨hcoc.1, fun i j k ⟨w, ⟨hwi, hwj⟩, hwk⟩ ↦ hcoc.2 i j k ⟨u w, ⟨hwi, hwj⟩, hwk⟩⟩

/-- Pushforward of a constant $1$-cocycle along an additive group homomorphism
$\varphi : A \to B$. -/
theorem IsConstantCocycle.map {B : Type*} [AddCommGroup B] {U : I → Set Y} {a : I → I → A}
    (hcoc : IsConstantCocycle U a) (φ : A →+ B) :
    IsConstantCocycle U (fun i j ↦ φ (a i j)) :=
  ⟨fun i ↦ by dsimp only; rw [hcoc.1 i, map_zero],
    fun i j k hne ↦ by dsimp only; rw [← map_add, hcoc.2 i j k hne]⟩

end ConstantCocycle

section TwistedTorusBundle

variable {I Y A : Type*} [AddCommGroup A]

/-- Gluing equivalence relation on $\bigsqcup_{i \in I} (U_i \times A)$ defined by
$(i, y_1, t_1) \sim (j, y_2, t_2) \iff y_1 = y_2 \land t_2 = t_1 + a_{ij}$. -/
def twistedTorusSetoid (U : I → Set Y) (a : I → I → A) (hcoc : IsConstantCocycle U a) :
    Setoid (Σ i : I, U i × A) where
  r p q := (p.2.1 : Y) = (q.2.1 : Y) ∧ q.2.2 = p.2.2 + a p.1 q.1
  iseqv :=
    { refl := fun p ↦ ⟨rfl, by rw [hcoc.1 p.1, add_zero]⟩
      symm := fun {p q} ⟨hy, ht⟩ ↦
        ⟨hy.symm, by
          have hij : (U p.1 ∩ U q.1).Nonempty := ⟨p.2.1.val, p.2.1.property, hy ▸ q.2.1.property⟩
          rw [ht, add_assoc, hcoc.add_symm hij, add_zero]⟩
      trans := fun {p q r} ⟨hy₁, ht₁⟩ ⟨hy₂, ht₂⟩ ↦
        ⟨hy₁.trans hy₂, by
          have hne : (U p.1 ∩ U q.1 ∩ U r.1).Nonempty :=
            ⟨p.2.1.val, ⟨p.2.1.property, hy₁ ▸ q.2.1.property⟩, (hy₁.trans hy₂) ▸ r.2.1.property⟩
          rw [ht₂, ht₁, add_assoc, hcoc.2 p.1 q.1 r.1 hne]⟩ }

@[simp] theorem twistedTorusSetoid_rel_iff {U : I → Set Y} {a : I → I → A}
    {hcoc : IsConstantCocycle U a} {p q : Σ i : I, U i × A} :
    (twistedTorusSetoid U a hcoc).r p q ↔
      (p.2.1 : Y) = (q.2.1 : Y) ∧ q.2.2 = p.2.2 + a p.1 q.1 := Iff.rfl

/-- The constant-cocycle principal $A$-bundle $(Y \times A)^\eta$ constructed as the quotient of
$\bigsqcup_{i \in I} (U_i \times A)$ by the transition relation `TauCeti.twistedTorusSetoid`. -/
def TwistedTorusBundle (U : I → Set Y) (a : I → I → A) (hcoc : IsConstantCocycle U a) : Type _ :=
  Quotient (twistedTorusSetoid U a hcoc)

namespace TwistedTorusBundle

variable {U : I → Set Y} {a : I → I → A} {hcoc : IsConstantCocycle U a}

/-- Canonical quotient constructor for points of `TauCeti.TwistedTorusBundle`. -/
def mk (i : I) (y : U i) (t : A) : TwistedTorusBundle U a hcoc :=
  Quotient.mk (twistedTorusSetoid U a hcoc) ⟨i, y, t⟩

theorem mk_def (i : I) (y : U i) (t : A) :
    (mk i y t : TwistedTorusBundle U a hcoc) =
      Quotient.mk (twistedTorusSetoid U a hcoc) ⟨i, y, t⟩ := rfl

@[simp, grind =] theorem mk_eq_mk_iff {i j : I} {y₁ : U i} {y₂ : U j} {t₁ t₂ : A} :
    (mk i y₁ t₁ : TwistedTorusBundle U a hcoc) = mk j y₂ t₂ ↔
      (y₁ : Y) = (y₂ : Y) ∧ t₂ = t₁ + a i j :=
  Quotient.eq (r := twistedTorusSetoid U a hcoc)

/-- Induction principle on `TauCeti.TwistedTorusBundle` via chart representatives `mk i y t`. -/
@[elab_as_elim] theorem inductionOn {motive : TwistedTorusBundle U a hcoc → Prop}
    (p : TwistedTorusBundle U a hcoc) (h : ∀ (i : I) (y : U i) (t : A), motive (mk i y t)) :
    motive p :=
  Quotient.inductionOn p fun ⟨i, y, t⟩ ↦ h i y t

/-- Bundle projection $(Y \times A)^\eta \to Y$. -/
def proj : TwistedTorusBundle U a hcoc → Y :=
  Quotient.lift (fun p ↦ (p.2.1 : Y)) fun _ _ h ↦ h.1

@[simp, grind =] theorem proj_mk (i : I) (y : U i) (t : A) :
    proj (mk i y t : TwistedTorusBundle U a hcoc) = (y : Y) := rfl

/-- Surjectivity of `TwistedTorusBundle.proj` when $\{U_i\}$ covers $Y$. -/
theorem proj_surjective (hcover : ⋃ i, U i = Set.univ) :
    Surjective (proj : TwistedTorusBundle U a hcoc → Y) := fun y ↦ by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ y)
  exact ⟨mk i ⟨y, hi⟩ 0, rfl⟩

/-- Principal fiberwise translation action of $A$ on `TauCeti.TwistedTorusBundle`. -/
instance instAddAction : AddAction A (TwistedTorusBundle U a hcoc) where
  vadd t₀ := Quotient.map' (fun p ↦ ⟨p.1, p.2.1, t₀ + p.2.2⟩) fun _ _ ⟨hy, ht⟩ ↦
    ⟨hy, by rw [ht, add_assoc]⟩
  zero_vadd p := by
    induction p using inductionOn with | h i y t =>
    change mk i y (0 + t) = mk i y t; rw [zero_add]
  add_vadd t₁ t₂ p := by
    induction p using inductionOn with | h i y t =>
    change mk i y ((t₁ + t₂) + t) = mk i y (t₁ + (t₂ + t)); rw [add_assoc]

@[simp, grind =] theorem vadd_mk (t₀ : A) (i : I) (y : U i) (t : A) :
    t₀ +ᵥ (mk i y t : TwistedTorusBundle U a hcoc) = mk i y (t₀ + t) := rfl

@[simp, grind =] theorem proj_vadd (t₀ : A) (p : TwistedTorusBundle U a hcoc) :
    proj (t₀ +ᵥ p) = proj p := by
  induction p using inductionOn with | h i y t => rfl

@[simp, grind =] theorem vadd_left_cancel_iff {t₁ t₂ : A} {p : TwistedTorusBundle U a hcoc} :
    t₁ +ᵥ p = t₂ +ᵥ p ↔ t₁ = t₂ := by
  induction p using inductionOn with | h i y t =>
  simp only [vadd_mk, mk_eq_mk_iff, true_and, hcoc.1 i, add_zero, add_left_inj, eq_comm]

/-- The principal $A$-action is simply transitive on every fiber of `proj`. -/
theorem existsUnique_vadd_eq_of_proj_eq {p q : TwistedTorusBundle U a hcoc}
    (hpq : proj p = proj q) : ∃! t : A, t +ᵥ p = q := by
  induction p using inductionOn with | h i y₁ t₁ =>
  induction q using inductionOn with | h j y₂ t₂ =>
  simp only [proj_mk] at hpq
  refine ⟨t₂ - (t₁ + a i j), ?_, fun t ht ↦ ?_⟩
  · dsimp only; rw [vadd_mk, mk_eq_mk_iff]; exact ⟨hpq, by abel⟩
  · dsimp only at ht; rw [vadd_mk, mk_eq_mk_iff] at ht
    calc t = (t + t₁ + a i j) - (t₁ + a i j) := by abel
      _ = t₂ - (t₁ + a i j) := by rw [← ht.2]

/-- Local trivialization over the chart $U_i$, identifying $\{p \mid \mathrm{proj}(p) \in U_i\}$
with $U_i \times A$. -/
def localTriv (i : I) : {p : TwistedTorusBundle U a hcoc // proj p ∈ U i} ≃ U i × A where
  toFun p :=
    (⟨proj p.val, p.property⟩,
      Quotient.hrecOn (motive := fun q : TwistedTorusBundle U a hcoc ↦ proj q ∈ U i → A)
        p.val (fun q _ ↦ q.2.2 + a q.1 i)
        (fun q₁ q₂ ⟨hy, ht⟩ ↦
          Function.hfunext
            (by change ((q₁.2.1 : Y) ∈ U i) = ((q₂.2.1 : Y) ∈ U i); rw [hy])
            fun h₁ _ _ ↦ heq_of_eq <| by
              have hne : (U q₁.1 ∩ U q₂.1 ∩ U i).Nonempty :=
                ⟨q₁.2.1.val, ⟨q₁.2.1.property, hy ▸ q₂.2.1.property⟩, h₁⟩
              rw [ht, add_assoc, hcoc.2 q₁.1 q₂.1 i hne])
        p.property)
  invFun q := ⟨mk i q.1 q.2, q.1.property⟩
  left_inv p := by
    rcases p with ⟨p, hp⟩
    induction p using inductionOn with | h j y t =>
    apply Subtype.ext
    change mk i ⟨y.val, hp⟩ (t + a j i) = mk j y t
    rw [mk_eq_mk_iff]
    exact ⟨rfl, by rw [add_assoc, hcoc.add_symm ⟨y.val, y.property, hp⟩, add_zero]⟩
  right_inv q := by
    rcases q with ⟨y, t⟩
    exact Prod.ext rfl (by change t + a i i = t; rw [hcoc.1 i, add_zero])

@[simp, grind =] theorem localTriv_mk (i j : I) (y : U j) (t : A) (hp : (y : Y) ∈ U i) :
    localTriv (hcoc := hcoc) i ⟨mk j y t, hp⟩ = (⟨y.val, hp⟩, t + a j i) := rfl

@[simp, grind =] theorem localTriv_symm_apply (i : I) (y : U i) (t : A) :
    (localTriv (hcoc := hcoc) i).symm (y, t) = ⟨mk i y t, y.property⟩ := rfl

@[simp, grind =] theorem localTriv_fst (i : I)
    (p : {p : TwistedTorusBundle U a hcoc // proj p ∈ U i}) :
    ((localTriv i p).1 : Y) = proj p.val := rfl

@[simp, grind =] theorem localTriv_vadd (i : I) (t₀ : A) (p : TwistedTorusBundle U a hcoc)
    (hp : proj p ∈ U i) :
    localTriv i ⟨t₀ +ᵥ p, by simpa using hp⟩ =
      ((localTriv i ⟨p, hp⟩).1, t₀ + (localTriv i ⟨p, hp⟩).2) := by
  induction p using inductionOn with | h j y t =>
  exact Prod.ext rfl (add_assoc t₀ t (a j i))

/-- Transition law between local trivializations over $U_i \cap U_j$:
$\phi_j \circ \phi_i^{-1}(y, t) = (y, t + a_{ij})$. -/
theorem localTriv_transition (i j : I) (y : Y) (hi : y ∈ U i) (hj : y ∈ U j) (t : A) :
    localTriv (hcoc := hcoc) j ⟨((localTriv (hcoc := hcoc) i).symm (⟨y, hi⟩, t)).val, hj⟩ =
      (⟨y, hj⟩, t + a i j) := rfl

/-- Change-of-chart formula for the fiber coordinate of `localTriv` on $U_i \cap U_j$. -/
theorem localTriv_snd_transition (i j : I) (p : TwistedTorusBundle U a hcoc)
    (hi : proj p ∈ U i) (hj : proj p ∈ U j) :
    (localTriv j ⟨p, hj⟩).2 = (localTriv i ⟨p, hi⟩).2 + a i j := by
  induction p using inductionOn with | h k y t =>
  change t + a k j = (t + a k i) + a i j
  rw [add_assoc, hcoc.2 k i j ⟨y.val, ⟨y.property, hi⟩, hj⟩]

/-- Pullback equivalence identifying `TwistedTorusBundle (fun i ↦ u ⁻¹' U i) a (hcoc.pullback u)`
with the fiber product $\{p : W \times (Y \times A)^\eta \mid u(p_1) = \mathrm{proj}(p_2)\}$. -/
def pullbackEquiv {W : Type*} (hcoc : IsConstantCocycle U a) (u : W → Y) :
    TwistedTorusBundle (fun i ↦ u ⁻¹' U i) a (hcoc.pullback u) ≃
      {p : W × TwistedTorusBundle U a hcoc // u p.1 = proj p.2} where
  toFun := Quotient.lift
    (fun q ↦ ⟨(q.2.1.val, mk q.1 ⟨u q.2.1.val, q.2.1.property⟩ q.2.2), rfl⟩)
    (fun q₁ q₂ ⟨hw, ht⟩ ↦ Subtype.ext <| Prod.ext hw <| by
      rw [mk_eq_mk_iff]; exact ⟨congrArg u hw, ht⟩)
  invFun p :=
    Quotient.hrecOn
      (motive := fun b : TwistedTorusBundle U a hcoc ↦ u p.val.1 = proj b →
        TwistedTorusBundle (fun i ↦ u ⁻¹' U i) a (hcoc.pullback u))
      p.val.2
      (fun q hq ↦ mk q.1 ⟨p.val.1, show u p.val.1 ∈ U q.1 from hq.symm ▸ q.2.1.property⟩ q.2.2)
      (fun q₁ q₂ ⟨hy, ht⟩ ↦
        Function.hfunext
          (by change (u p.val.1 = (q₁.2.1 : Y)) = (u p.val.1 = (q₂.2.1 : Y)); rw [hy])
          fun _ _ _ ↦ heq_of_eq <| by rw [mk_eq_mk_iff]; exact ⟨rfl, ht⟩)
      p.property
  left_inv q := by induction q using inductionOn with | h i w t => rfl
  right_inv p := by
    rcases p with ⟨⟨w, b⟩, hwb⟩
    induction b using inductionOn with | h i y t =>
    apply Subtype.ext; refine Prod.ext rfl ?_
    change mk i ⟨u w, _⟩ t = mk i y t
    rw [mk_eq_mk_iff]; exact ⟨hwb, by rw [hcoc.1 i, add_zero]⟩

@[simp, grind =] theorem pullbackEquiv_mk {W : Type*} (hcoc : IsConstantCocycle U a) (u : W → Y)
    (i : I) (w : u ⁻¹' U i) (t : A) :
    pullbackEquiv hcoc u (mk i w t) = ⟨(w.val, mk i ⟨u w.val, w.property⟩ t), rfl⟩ := rfl

@[simp, grind =] theorem pullbackEquiv_symm_mk {W : Type*} (hcoc : IsConstantCocycle U a)
    (u : W → Y) (w : W) (i : I) (y : U i) (t : A) (h : u w = (y : Y)) :
    (pullbackEquiv hcoc u).symm ⟨(w, mk i y t), h⟩ =
      mk i ⟨w, show u w ∈ U i from h.symm ▸ y.property⟩ t := rfl

@[simp, grind =] theorem pullbackEquiv_fst {W : Type*} (hcoc : IsConstantCocycle U a) (u : W → Y)
    (q : TwistedTorusBundle (fun i ↦ u ⁻¹' U i) a (hcoc.pullback u)) :
    (pullbackEquiv hcoc u q).val.1 = proj q := by
  induction q using inductionOn with | h i w t => rfl

@[simp, grind =] theorem pullbackEquiv_vadd {W : Type*} (hcoc : IsConstantCocycle U a) (u : W → Y)
    (t₀ : A) (q : TwistedTorusBundle (fun i ↦ u ⁻¹' U i) a (hcoc.pullback u)) :
    (pullbackEquiv hcoc u (t₀ +ᵥ q)).val =
      ((pullbackEquiv hcoc u q).val.1, t₀ +ᵥ (pullbackEquiv hcoc u q).val.2) := by
  induction q using inductionOn with | h i w t => rfl

/-- For the identically zero cocycle on a cover of $Y$, `TwistedTorusBundle` is canonically
equivalent to the product $Y \times A$. -/
noncomputable def trivialEquiv (U : I → Set Y) (hcover : ⋃ i, U i = Set.univ) :
    TwistedTorusBundle U (fun _ _ ↦ (0 : A)) (IsConstantCocycle.zero U) ≃ Y × A where
  toFun := Quotient.lift (fun q ↦ ((q.2.1 : Y), q.2.2)) fun _ _ ⟨hy, ht⟩ ↦
    Prod.ext hy (by simpa using ht.symm)
  invFun p :=
    let hi := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ p.1)
    mk hi.choose ⟨p.1, hi.choose_spec⟩ p.2
  left_inv q := by
    induction q using inductionOn with | h i y t =>
    simp only [mk_eq_mk_iff, add_zero]; exact ⟨rfl, rfl⟩
  right_inv _ := rfl

@[simp, grind =] theorem trivialEquiv_mk (U : I → Set Y) (hcover : ⋃ i, U i = Set.univ)
    (i : I) (y : U i) (t : A) :
    trivialEquiv (A := A) U hcover (mk i y t) = ((y : Y), t) := rfl

section BundleMorphism

variable {A' : Type*} [AddCommGroup A'] {a' : I → I → A'} {hcoc' : IsConstantCocycle U a'}

/-- Bundle morphism $(Y \times A')^{a'} \to (Y \times A)^a$ over $Y$ induced by a fiber additive
homomorphism $\varphi : A' \to+ A$ intertwining the constant cocycles on overlaps. -/
def map (φ : A' →+ A) (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j) :
    TwistedTorusBundle U a' hcoc' → TwistedTorusBundle U a hcoc :=
  Quotient.lift (fun p ↦ mk p.1 p.2.1 (φ p.2.2)) fun p q ⟨hy, ht⟩ ↦ by
    rw [mk_eq_mk_iff]
    exact ⟨hy, by rw [ht, map_add, hφa p.1 q.1 ⟨p.2.1.val, p.2.1.property, hy ▸ q.2.1.property⟩]⟩

/-- Definitional equality for `TwistedTorusBundle.map`. -/
theorem map_def (φ : A' →+ A) (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j) :
    map (hcoc := hcoc) (hcoc' := hcoc') φ hφa =
      Quotient.lift (s := twistedTorusSetoid U a' hcoc')
        (fun p ↦ mk p.1 p.2.1 (φ p.2.2)) fun p q ⟨hy, ht⟩ ↦ by
          rw [mk_eq_mk_iff]
          exact ⟨hy, by rw [ht, map_add, hφa p.1 q.1 ⟨p.2.1.val, p.2.1.property, hy ▸
              q.2.1.property⟩]⟩ := rfl

@[simp, grind =] theorem map_mk (φ : A' →+ A)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    (i : I) (y : U i) (t' : A') :
    map (hcoc := hcoc) (hcoc' := hcoc') φ hφa (mk i y t') = mk i y (φ t') := rfl

@[simp, grind =] theorem proj_map (φ : A' →+ A)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    (p : TwistedTorusBundle U a' hcoc') :
    proj (map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p) = proj p := by
  induction p using inductionOn with | h i y t' => rfl

@[simp, grind =] theorem map_vadd (φ : A' →+ A)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    (t' : A') (p : TwistedTorusBundle U a' hcoc') :
    map (hcoc := hcoc) (hcoc' := hcoc') φ hφa (t' +ᵥ p) =
      φ t' +ᵥ map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p := by
  induction p using inductionOn with | h i y s' =>
  simp [map_add]

theorem map_vadd_ker (φ : A' →+ A)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    (g : φ.ker) (p : TwistedTorusBundle U a' hcoc') :
    map (hcoc := hcoc) (hcoc' := hcoc') φ hφa (g.val +ᵥ p) =
      map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p := by
  rw [map_vadd, g.property, zero_vadd]

/-- Surjectivity of `TwistedTorusBundle.map` whenever $\varphi : A' \to+ A$ is surjective. -/
theorem map_surjective {φ : A' →+ A} (hsurj : Surjective φ)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j) :
    Surjective (map (hcoc := hcoc) (hcoc' := hcoc') φ hφa) := fun q ↦ by
  induction q using inductionOn with | h i y t =>
  obtain ⟨t', rfl⟩ := hsurj t
  exact ⟨mk i y t', rfl⟩

/-- The kernel $\ker\varphi$ acts freely and simply transitively on every fiber of
`TwistedTorusBundle.map`. -/
theorem existsUnique_ker_vadd_of_map_eq (φ : A' →+ A)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    {p q : TwistedTorusBundle U a' hcoc'}
    (hpq : map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p =
      map (hcoc := hcoc) (hcoc' := hcoc') φ hφa q) :
    ∃! g : φ.ker, g.val +ᵥ p = q := by
  have hproj : proj p = proj q := by
    rw [← proj_map (hcoc := hcoc) φ hφa p, ← proj_map (hcoc := hcoc) φ hφa q, hpq]
  obtain ⟨t', ht', huniq⟩ := existsUnique_vadd_eq_of_proj_eq hproj
  have hker : t' ∈ φ.ker := by
    rw [AddMonoidHom.mem_ker]
    have h1 : φ t' +ᵥ map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p =
        (0 : A) +ᵥ map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p := by
      rw [← map_vadd, ht', zero_vadd, hpq]
    exact vadd_left_cancel_iff.mp h1
  exact ⟨⟨t', hker⟩, ht', fun g hg ↦ Subtype.ext (huniq g.val hg)⟩

/-- Canonical bijection between any fiber of `TwistedTorusBundle.map` (when $\varphi$ is
surjective) and the deck transformation group $\ker\varphi$. -/
noncomputable def mapFiberEquiv {φ : A' →+ A} (hsurj : Surjective φ)
    (hφa : ∀ i j, (U i ∩ U j).Nonempty → φ (a' i j) = a i j)
    (q : TwistedTorusBundle U a hcoc) :
    {p : TwistedTorusBundle U a' hcoc' //
      map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p = q} ≃ φ.ker :=
  let p₀ := (map_surjective (hcoc := hcoc) (hcoc' := hcoc') hsurj hφa q).choose
  let hp₀ : map (hcoc := hcoc) (hcoc' := hcoc') φ hφa p₀ = q :=
    (map_surjective (hcoc := hcoc) (hcoc' := hcoc') hsurj hφa q).choose_spec
  { toFun := fun p ↦
      (existsUnique_ker_vadd_of_map_eq (hcoc := hcoc) φ hφa (hp₀.trans p.property.symm)).choose
    invFun := fun k ↦ ⟨k.val +ᵥ p₀, (map_vadd_ker φ hφa k p₀).trans hp₀⟩
    left_inv := fun p ↦ Subtype.ext
      (existsUnique_ker_vadd_of_map_eq (hcoc := hcoc) φ hφa
        (hp₀.trans p.property.symm)).choose_spec.1
    right_inv := fun k ↦
      ((existsUnique_ker_vadd_of_map_eq (hcoc := hcoc) φ hφa
        (hp₀.trans ((map_vadd_ker φ hφa k p₀).trans hp₀).symm)).choose_spec.2 k rfl).symm }

end BundleMorphism

end TwistedTorusBundle
end TwistedTorusBundle

section LocalSlice

variable {I Y A X : Type*} [AddCommGroup A]
  {U : I → Set Y} {a : I → I → A} {hcoc : IsConstantCocycle U a}

/-- The $i$-th local slice $\{x \in X \mid \mathrm{proj}(h(x)) \in U_i \land
(\phi_i(h(x)))_2 = a_0\}$ associated to a map $h : X \to (Y \times A)^\eta$ and base fiber point
$a_0 \in A$. -/
def localSlice (h : X → TwistedTorusBundle U a hcoc) (a₀ : A) (i : I) : Set X :=
  {x : X | ∃ hx : TwistedTorusBundle.proj (h x) ∈ U i,
    (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2 = a₀}

theorem localSlice_def (h : X → TwistedTorusBundle U a hcoc) (a₀ : A) (i : I) :
    localSlice h a₀ i =
      {x : X | ∃ hx : TwistedTorusBundle.proj (h x) ∈ U i,
        (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2 = a₀} := rfl

@[simp, grind =] theorem mem_localSlice_iff {h : X → TwistedTorusBundle U a hcoc} {a₀ : A}
    {i : I} {x : X} :
    x ∈ localSlice h a₀ i ↔
      ∃ hx : TwistedTorusBundle.proj (h x) ∈ U i,
        (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2 = a₀ := Iff.rfl

end LocalSlice

section EquivariantSliceGluing

variable {I Y A X : Type*} [AddCommGroup A] [AddAction A X]
  {U : I → Set Y} {a : I → I → A} {hcoc : IsConstantCocycle U a}
  (h : X → TwistedTorusBundle U a hcoc)
  (heq : ∀ (t : A) (x : X), h (t +ᵥ x) = t +ᵥ h x) (a₀ : A)

include heq in
/-- Slice transition preserves membership in local slices: if $x \in S_i$ and
$\mathrm{proj}(h(x)) \in U_j$, then $(-a_{ij}) +ᵥ x \in S_j$. -/
theorem neg_cocycle_vadd_mem_localSlice {i j : I} {x : X}
    (hx : x ∈ localSlice h a₀ i) (hj : TwistedTorusBundle.proj (h x) ∈ U j) :
    (-a i j) +ᵥ x ∈ localSlice h a₀ j := by
  obtain ⟨hi, hti⟩ := hx
  have hj' : TwistedTorusBundle.proj (h ((-a i j) +ᵥ x)) ∈ U j := by
    rw [heq, TwistedTorusBundle.proj_vadd]; exact hj
  refine ⟨hj', ?_⟩
  have htr : (TwistedTorusBundle.localTriv j ⟨h ((-a i j) +ᵥ x), hj'⟩).2 =
      (-a i j) + (TwistedTorusBundle.localTriv j ⟨h x, hj⟩).2 := by
    simpa only [heq] using congrArg Prod.snd (TwistedTorusBundle.localTriv_vadd j (-a i j) (h x) hj)
  rw [htr, TwistedTorusBundle.localTriv_snd_transition i j (h x) hi hj, hti]; abel

/-- Gluing equivalence relation on $\bigsqcup_{i \in I} S_i$ defined by
$(i, x) \sim (j, y) \iff y = (-a_{ij}) +ᵥ x$. -/
def gluedSliceSetoid : Setoid (Σ i : I, localSlice h a₀ i) where
  r p q := q.2.val = (-a p.1 q.1) +ᵥ p.2.val
  iseqv :=
    { refl := fun p ↦ by rw [hcoc.1 p.1, neg_zero, zero_vadd]
      symm := fun {p q} hpq ↦ by
        have hproj : TwistedTorusBundle.proj (h q.2.val) = TwistedTorusBundle.proj (h p.2.val) := by
          rw [hpq, heq, TwistedTorusBundle.proj_vadd]
        have hij : (U p.1 ∩ U q.1).Nonempty :=
          ⟨TwistedTorusBundle.proj (h p.2.val), p.2.property.1, hproj ▸ q.2.property.1⟩
        rw [hpq, vadd_vadd, hcoc.symm hij, neg_neg, add_neg_cancel, zero_vadd]
      trans := fun {p q r} hpq hqr ↦ by
        have hproj₁ : TwistedTorusBundle.proj (h q.2.val) =
            TwistedTorusBundle.proj (h p.2.val) := by
          rw [hpq, heq, TwistedTorusBundle.proj_vadd]
        have hproj₂ : TwistedTorusBundle.proj (h r.2.val) =
            TwistedTorusBundle.proj (h p.2.val) := by
          rw [hqr, heq, TwistedTorusBundle.proj_vadd, hproj₁]
        have hne : (U p.1 ∩ U q.1 ∩ U r.1).Nonempty :=
          ⟨TwistedTorusBundle.proj
              (h p.2.val), ⟨p.2.property.1, hproj₁ ▸ q.2.property.1⟩, hproj₂ ▸ r.2.property.1⟩
        rw [hqr, hpq, vadd_vadd, ← neg_add_rev, add_comm (a p.1 q.1) (a q.1 r.1),
          add_comm (a q.1 r.1) (a p.1 q.1), hcoc.2 p.1 q.1 r.1 hne] }

@[simp] theorem gluedSliceSetoid_rel_iff {p q : Σ i : I, localSlice h a₀ i} :
    (gluedSliceSetoid h heq a₀).r p q ↔ q.2.val = (-a p.1 q.1) +ᵥ p.2.val := Iff.rfl

/-- The glued slice quotient $W = \bigl(\bigsqcup_{i \in I} S_i\bigr) / \sim$ constructed from the
local slices of an $A$-equivariant map $h : X \to (Y \times A)^\eta$. -/
def GluedSlice : Type _ := Quotient (gluedSliceSetoid h heq a₀)

namespace GluedSlice

variable {h heq a₀}

/-- Canonical quotient constructor for `TauCeti.GluedSlice`. -/
def mk (i : I) (x : localSlice h a₀ i) : GluedSlice h heq a₀ :=
  Quotient.mk (gluedSliceSetoid h heq a₀) ⟨i, x⟩

theorem mk_def (i : I) (x : localSlice h a₀ i) :
    (mk i x : GluedSlice h heq a₀) = Quotient.mk (gluedSliceSetoid h heq a₀) ⟨i, x⟩ := rfl

@[simp, grind =] theorem mk_eq_mk_iff {i j : I} {x : localSlice h a₀ i} {y : localSlice h a₀ j} :
    (mk i x : GluedSlice h heq a₀) = mk j y ↔ y.val = (-a i j) +ᵥ x.val :=
  Quotient.eq (r := gluedSliceSetoid h heq a₀)

/-- Induction principle on `TauCeti.GluedSlice` via local-slice representatives. -/
@[elab_as_elim] theorem inductionOn {motive : GluedSlice h heq a₀ → Prop} (s : GluedSlice h heq a₀)
    (H : ∀ (i : I) (x : localSlice h a₀ i), motive (mk i x)) : motive s :=
  Quotient.inductionOn s fun ⟨i, x⟩ ↦ H i x

end GluedSlice

/-- Canonical projection $u : W \to Y$ from the glued slice to the base $Y$. -/
def gluedSliceProj : GluedSlice h heq a₀ → Y :=
  Quotient.lift (fun p ↦ TwistedTorusBundle.proj (h p.2.val)) fun p q hpq ↦ by
    have hq : q.2.val = (-a p.1 q.1) +ᵥ p.2.val := hpq
    rw [hq, heq, TwistedTorusBundle.proj_vadd]

@[simp, grind =] theorem gluedSliceProj_mk (i : I) (x : localSlice h a₀ i) :
    gluedSliceProj h heq a₀ (GluedSlice.mk i x) = TwistedTorusBundle.proj (h x.val) := rfl

/-- Local retraction of $x \in X$ into the $i$-th local slice $S_i$ when
$\mathrm{proj}(h(x)) \in U_i$. -/
def localRetract (i : I) (x : X) (hx : TwistedTorusBundle.proj (h x) ∈ U i) :
    localSlice h a₀ i :=
  ⟨(a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) +ᵥ x, by
    have hx' : TwistedTorusBundle.proj
        (h ((a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) +ᵥ x)) ∈ U i := by
      rw [heq, TwistedTorusBundle.proj_vadd]; exact hx
    refine ⟨hx', ?_⟩
    have h2 : (TwistedTorusBundle.localTriv i
        ⟨h ((a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) +ᵥ x), hx'⟩).2 =
        (a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) +
          (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2 := by
      simpa only [heq] using congrArg Prod.snd
        (TwistedTorusBundle.localTriv_vadd i
          (a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) (h x) hx)
    rw [h2, sub_add_cancel]⟩

@[simp, grind =] theorem coe_localRetract (i : I) (x : X)
    (hx : TwistedTorusBundle.proj (h x) ∈ U i) :
    (localRetract h heq a₀ i x hx : X) =
      (a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hx⟩).2) +ᵥ x := rfl

section Retraction

variable (hcover : ⋃ i, U i = Set.univ)

/-- Global $A$-invariant retraction $r : X \to W$ glued from the local retractions
$r_i(x) = (a_0 - (\phi_i(h(x)))_2) +ᵥ x$. -/
noncomputable def retractToSlice (x : X) : GluedSlice h heq a₀ :=
  let hi := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (TwistedTorusBundle.proj (h x)))
  GluedSlice.mk hi.choose (localRetract h heq a₀ hi.choose x hi.choose_spec)

/-- Chart-independent characterization of `TauCeti.retractToSlice`: for any chart $U_i$ containing
$\mathrm{proj}(h(x))$, `retractToSlice` equals the class of the local retraction in $S_i$. -/
theorem retractToSlice_eq_mk (x : X) {i : I} (hx : TwistedTorusBundle.proj (h x) ∈ U i) :
    retractToSlice h heq a₀ hcover x = GluedSlice.mk i (localRetract h heq a₀ i x hx) := by
  dsimp only [retractToSlice]
  set hi := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (TwistedTorusBundle.proj (h x)))
  rw [GluedSlice.mk_eq_mk_iff, coe_localRetract, coe_localRetract, vadd_vadd,
    TwistedTorusBundle.localTriv_snd_transition hi.choose i (h x) hi.choose_spec hx]
  congr 1; abel

/-- The global retraction `TauCeti.retractToSlice` is $A$-invariant. -/
@[simp, grind =] theorem retractToSlice_vadd (t : A) (x : X) :
    retractToSlice h heq a₀ hcover (t +ᵥ x) = retractToSlice h heq a₀ hcover x := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (TwistedTorusBundle.proj (h x)))
  have hit : TwistedTorusBundle.proj (h (t +ᵥ x)) ∈ U i := by
    rw [heq, TwistedTorusBundle.proj_vadd]; exact hi
  rw [retractToSlice_eq_mk h heq a₀ hcover (t +ᵥ x) hit,
    retractToSlice_eq_mk h heq a₀ hcover x hi, GluedSlice.mk_eq_mk_iff,
    hcoc.1 i, neg_zero, zero_vadd, coe_localRetract, coe_localRetract, vadd_vadd]
  have h2 : (TwistedTorusBundle.localTriv i ⟨h (t +ᵥ x), hit⟩).2 =
      t + (TwistedTorusBundle.localTriv i ⟨h x, hi⟩).2 := by
    simpa only [heq] using congrArg Prod.snd (TwistedTorusBundle.localTriv_vadd i t (h x) hi)
  rw [h2]; congr 1; abel

@[simp, grind =] theorem gluedSliceProj_retractToSlice (x : X) :
    gluedSliceProj h heq a₀ (retractToSlice h heq a₀ hcover x) =
      TwistedTorusBundle.proj (h x) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ (TwistedTorusBundle.proj (h x)))
  rw [retractToSlice_eq_mk h heq a₀ hcover x hi, gluedSliceProj_mk, coe_localRetract, heq,
    TwistedTorusBundle.proj_vadd]

@[simp, grind =] theorem retractToSlice_of_mem_localSlice {i : I} (x : localSlice h a₀ i) :
    retractToSlice h heq a₀ hcover x.val = GluedSlice.mk i x := by
  rw [retractToSlice_eq_mk h heq a₀ hcover x.val x.property.1, GluedSlice.mk_eq_mk_iff,
    hcoc.1 i, neg_zero, zero_vadd, coe_localRetract, x.property.2, sub_self, zero_vadd]

/-- **Equivariant slice-gluing fiber-product equivalence**: any $A$-space $X$ equipped with an
$A$-equivariant map $h : X \to (Y \times A)^\eta$ over a cover $\{U_i\}$ of $Y$ is canonically
equivalent to the fiber product $W \times_Y (Y \times A)^\eta$ over the glued slice $W$. -/
noncomputable def equivFiberProduct :
    X ≃ {p : GluedSlice h heq a₀ × TwistedTorusBundle U a hcoc //
      gluedSliceProj h heq a₀ p.1 = TwistedTorusBundle.proj p.2} :=
  let inv (b : TwistedTorusBundle U a hcoc) (s : GluedSlice h heq a₀)
      (hs : gluedSliceProj h heq a₀ s = TwistedTorusBundle.proj b) : X :=
    Quotient.hrecOn
      (motive := fun s : GluedSlice h heq a₀ ↦
        gluedSliceProj h heq a₀ s = TwistedTorusBundle.proj b → X)
      s
      (fun q hq ↦ ((TwistedTorusBundle.localTriv q.1 ⟨b, hq ▸ q.2.property.1⟩).2 - a₀) +ᵥ q.2.val)
      (fun q₁ q₂ hpq ↦ by
        have hq : q₂.2.val = (-a q₁.1 q₂.1) +ᵥ q₁.2.val := hpq
        have hproj : TwistedTorusBundle.proj (h q₁.2.val) =
            TwistedTorusBundle.proj (h q₂.2.val) := by
          rw [hq, heq, TwistedTorusBundle.proj_vadd]
        refine Function.hfunext
          (by
            change (TwistedTorusBundle.proj (h q₁.2.val) = TwistedTorusBundle.proj b) =
              (TwistedTorusBundle.proj (h q₂.2.val) = TwistedTorusBundle.proj b)
            rw [hproj])
          fun h₁ h₂ _ ↦ heq_of_eq ?_
        rw [hq, vadd_vadd, TwistedTorusBundle.localTriv_snd_transition q₁.1 q₂.1 b
          (h₁ ▸ q₁.2.property.1) (h₂ ▸ q₂.2.property.1)]
        congr 1; abel)
      hs
  { toFun := fun x ↦ ⟨(retractToSlice h heq a₀ hcover x, h x),
      gluedSliceProj_retractToSlice h heq a₀ hcover x⟩
    invFun := fun p ↦ inv p.val.2 p.val.1 p.property
    left_inv := fun x ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
        (hcover.symm ▸ Set.mem_univ (TwistedTorusBundle.proj (h x)))
      have hbody : ∀ (s : GluedSlice h heq a₀)
          (hs : gluedSliceProj h heq a₀ s = TwistedTorusBundle.proj (h x)),
          s = GluedSlice.mk i (localRetract h heq a₀ i x hi) → inv (h x) s hs = x := by
        rintro _ _ rfl
        change ((TwistedTorusBundle.localTriv i ⟨h x, hi⟩).2 - a₀) +ᵥ
          ((a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hi⟩).2) +ᵥ x) = x
        rw [vadd_vadd]
        have h0 : ((TwistedTorusBundle.localTriv i ⟨h x, hi⟩).2 - a₀) +
            (a₀ - (TwistedTorusBundle.localTriv i ⟨h x, hi⟩).2) = 0 := by abel
        rw [h0, zero_vadd]
      exact hbody _ _ (retractToSlice_eq_mk h heq a₀ hcover x hi)
    right_inv := fun p ↦ by
      rcases p with ⟨⟨s, b⟩, hsb⟩
      induction s using GluedSlice.inductionOn with | H i x =>
      have hb : TwistedTorusBundle.proj b ∈ U i := hsb ▸ x.property.1
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change retractToSlice h heq a₀ hcover
          (((TwistedTorusBundle.localTriv i ⟨b, hb⟩).2 - a₀) +ᵥ x.val) = GluedSlice.mk i x
        rw [retractToSlice_vadd, retractToSlice_of_mem_localSlice]
      · change h (((TwistedTorusBundle.localTriv i ⟨b, hb⟩).2 - a₀) +ᵥ x.val) = b
        rw [heq]
        have hbp : TwistedTorusBundle.proj
            (((TwistedTorusBundle.localTriv i ⟨b, hb⟩).2 - a₀) +ᵥ h x.val) ∈ U i := by
          rw [TwistedTorusBundle.proj_vadd]; exact x.property.1
        have heq_triv : TwistedTorusBundle.localTriv i
            ⟨((TwistedTorusBundle.localTriv i ⟨b, hb⟩).2 - a₀) +ᵥ h x.val, hbp⟩ =
            TwistedTorusBundle.localTriv i ⟨b, hb⟩ := by
          rw [TwistedTorusBundle.localTriv_vadd i _ (h x.val) x.property.1]
          exact Prod.ext (Subtype.ext hsb) (by simp only [x.property.2, sub_add_cancel])
        exact congrArg Subtype.val ((TwistedTorusBundle.localTriv i).injective heq_triv) }

@[simp, grind =] theorem equivFiberProduct_apply (x : X) :
    (equivFiberProduct h heq a₀ hcover x).val = (retractToSlice h heq a₀ hcover x, h x) := rfl

@[simp, grind =] theorem equivFiberProduct_symm_mk (i : I) (x : localSlice h a₀ i)
    (b : TwistedTorusBundle U a hcoc)
    (hsb : gluedSliceProj h heq a₀ (GluedSlice.mk i x) = TwistedTorusBundle.proj b) :
    (equivFiberProduct h heq a₀ hcover).symm ⟨(GluedSlice.mk i x, b), hsb⟩ =
      ((TwistedTorusBundle.localTriv i ⟨b, hsb ▸ x.property.1⟩).2 - a₀) +ᵥ x.val := rfl

/-- `TauCeti.equivFiberProduct` is $A$-equivariant on the fiber component and $A$-invariant on the
glued slice component. -/
theorem equivFiberProduct_vadd (t : A) (x : X) :
    (equivFiberProduct h heq a₀ hcover (t +ᵥ x)).val =
      ((equivFiberProduct h heq a₀ hcover x).val.1,
        t +ᵥ (equivFiberProduct h heq a₀ hcover x).val.2) := by
  simp [equivFiberProduct_apply, heq]

/-- **Composite pullback-bundle equivalence**: any $A$-space $X$ with an $A$-equivariant map
$h : X \to (Y \times A)^\eta$ over a cover $\{U_i\}$ is $A$-equivariantly equivalent to the
pulled-back constant-cocycle bundle $(W \times A)^{u^*\eta}$ over the glued slice $W$. -/
noncomputable def equivPullbackBundle :
    X ≃ TwistedTorusBundle (fun i ↦ gluedSliceProj h heq a₀ ⁻¹' U i) a
      (hcoc.pullback (gluedSliceProj h heq a₀)) :=
  (equivFiberProduct h heq a₀ hcover).trans
    (TwistedTorusBundle.pullbackEquiv hcoc (gluedSliceProj h heq a₀)).symm

theorem equivPullbackBundle_def :
    equivPullbackBundle h heq a₀ hcover =
      (equivFiberProduct h heq a₀ hcover).trans
        (TwistedTorusBundle.pullbackEquiv hcoc (gluedSliceProj h heq a₀)).symm := rfl

@[simp, grind =] theorem equivPullbackBundle_vadd (t : A) (x : X) :
    equivPullbackBundle h heq a₀ hcover (t +ᵥ x) =
      t +ᵥ equivPullbackBundle h heq a₀ hcover x := by
  apply (TwistedTorusBundle.pullbackEquiv hcoc (gluedSliceProj h heq a₀)).injective
  apply Subtype.ext
  rw [equivPullbackBundle_def, Equiv.trans_apply, Equiv.apply_symm_apply,
    TwistedTorusBundle.pullbackEquiv_vadd, Equiv.trans_apply, Equiv.apply_symm_apply,
    equivFiberProduct_vadd]

@[simp, grind =] theorem proj_equivPullbackBundle (x : X) :
    TwistedTorusBundle.proj (equivPullbackBundle h heq a₀ hcover x) =
      retractToSlice h heq a₀ hcover x := by
  rw [← TwistedTorusBundle.pullbackEquiv_fst hcoc (gluedSliceProj h heq a₀),
    equivPullbackBundle_def, Equiv.trans_apply, Equiv.apply_symm_apply,
    equivFiberProduct_apply]

end Retraction
end EquivariantSliceGluing

/-! ### Part 4: Nontrivial witnesses on `GaussianComplexTorus` and constant cocycles -/

section Witnesses

open PaperLib.Geometry.Complex (GaussianComplexTorus gaussianLattice)

/-- Every torus $E / L$ formed by a full lattice $L$ in a nontrivial finite-dimensional real
normed space $E$ is nontrivial (containing at least $2^{\dim_{\mathbb{R}} E} \ge 2$ two-torsion
points). -/
theorem nontrivial_orbitRelQuotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : Nontrivial (AddAction.orbitRel.Quotient L E) := by
  have : Finite (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) 2).ker :=
    (isTorusIsogeny_nsmul L two_ne_zero).2
  have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hcard : 1 < Nat.card (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) 2).ker := by
    rw [card_ker_nsmul_orbitRelQuotient L two_ne_zero]
    exact one_lt_pow₀ one_lt_two hpos.ne'
  have : Nontrivial (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) 2).ker :=
    Finite.one_lt_card_iff_nontrivial.mp hcard
  exact (Subtype.val_injective (p :=
    (· ∈ (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient L E) 2).ker))).nontrivial

/-- The Gaussian complex torus $\mathbb{C} / (\mathbb{Z} + \mathbb{Z} i)$ is nontrivial. -/
instance instNontrivialGaussianComplexTorus : Nontrivial GaussianComplexTorus :=
  nontrivial_orbitRelQuotient gaussianLattice

/-- There exists a nonzero holomorphic translation on `TauCeti.GaussianComplexTorus` distinct from
the identity biholomorphism. -/
theorem exists_torusTranslation_gaussian_ne_refl :
    ∃ a : GaussianComplexTorus,
      torusTranslation (𝕜 := ℂ) (n := ∞) gaussianLattice a ≠
        Diffeomorph.refl 𝓘(ℂ, ℂ) GaussianComplexTorus ∞ := by
  obtain ⟨a, ha⟩ := exists_ne (0 : GaussianComplexTorus)
  exact ⟨a, fun h ↦ ha (by simpa using DFunLike.congr_fun h 0)⟩

/-- Multiplication by $2$ on `TauCeti.GaussianComplexTorus` is a torus isogeny with kernel of
cardinality $4$. -/
theorem isTorusIsogeny_two_gaussianComplexTorus :
    IsTorusIsogeny (nsmulAddMonoidHom (α := GaussianComplexTorus) 2) ∧
      Nat.card (nsmulAddMonoidHom (α := GaussianComplexTorus) 2).ker = 4 := by
  refine ⟨isTorusIsogeny_nsmul gaussianLattice two_ne_zero, ?_⟩
  rw [card_ker_nsmul_orbitRelQuotient gaussianLattice two_ne_zero, Complex.finrank_real_complex]
  norm_num

/-- The zero endomorphism of `TauCeti.GaussianComplexTorus` is not a torus isogeny (negative
witness on a nontrivial complex torus). -/
theorem not_isTorusIsogeny_zero_gaussianComplexTorus :
    ¬ IsTorusIsogeny (0 : GaussianComplexTorus →+ GaussianComplexTorus) := by
  rintro ⟨hsurj, _⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : GaussianComplexTorus)
  obtain ⟨x, hx⟩ := hsurj a
  exact ha (by simpa using hx.symm)

/-- There exists a constant $1$-cocycle on a $3$-set cover of `Fin 3` with values in $\mathbb{Z}$
that is not a coboundary (positive witness of a genuinely nontrivial constant $1$-cocycle). -/
theorem exists_nontrivial_noncoboundary_isConstantCocycle :
    ∃ (U : Fin 3 → Set (Fin 3)) (a : Fin 3 → Fin 3 → ℤ),
      (⋃ i, U i = Set.univ) ∧ IsConstantCocycle U a ∧
      ¬ ∃ b : Fin 3 → ℤ, ∀ i j, (U i ∩ U j).Nonempty → a i j = b j - b i := by
  let U : Fin 3 → Set (Fin 3) := fun i ↦ match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 0}
  let a : Fin 3 → Fin 3 → ℤ := fun i j ↦ match i, j with | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0
  refine ⟨U, a, ?_, ⟨fun i ↦ by fin_cases i <;> rfl, ?_⟩, ?_⟩
  · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases x
    · exact ⟨0, by simp [U]⟩
    · exact ⟨0, by simp [U]⟩
    · exact ⟨1, by simp [U]⟩
  · intro i j k ⟨x, ⟨hxi, hxj⟩, hxk⟩
    fin_cases x <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [U, a] at hxi hxj hxk ⊢
  · rintro ⟨b, hb⟩
    have h01 : a 0 1 = b 1 - b 0 := hb 0 1 ⟨1, by simp [U], by simp [U]⟩
    have h12 : a 1 2 = b 2 - b 1 := hb 1 2 ⟨2, by simp [U], by simp [U]⟩
    have h20 : a 2 0 = b 0 - b 2 := hb 2 0 ⟨0, by simp [U], by simp [U]⟩
    simp only [a] at h01 h12 h20; omega

/-- Negative witness showing that not every zero-diagonal transition family on a cover satisfies
`TauCeti.IsConstantCocycle`. -/
theorem exists_not_isConstantCocycle :
    ∃ (U : Fin 3 → Set (Fin 3)) (a : Fin 3 → Fin 3 → ℤ),
      (∀ i, a i i = 0) ∧ ¬ IsConstantCocycle U a := by
  let U : Fin 3 → Set (Fin 3) := fun _ ↦ Set.univ
  let a : Fin 3 → Fin 3 → ℤ := fun i j ↦ match i, j with | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0
  refine ⟨U, a, fun i ↦ by fin_cases i <;> rfl, fun hcoc ↦ ?_⟩
  have h := hcoc.2 0 1 2 ⟨0, ⟨trivial, trivial⟩, trivial⟩
  simp [a] at h

end Witnesses

end TauCeti
