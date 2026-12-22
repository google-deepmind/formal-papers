module

public import Mathlib.Algebra.Lie.Character
public import Mathlib.Data.Finsupp.Weight
public import TauCeti.Algebra.Lie.UniversalEnveloping.Abelian
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Module

import Mathlib.Algebra.Lie.Classical
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# Induced Lie Modules, Relative PBW Decomposition, and Character Modules

This module develops the general theory of induced Lie modules
$\mathrm{Ind}_{\mathfrak{b}}^{\mathfrak{g}}(E) = U(\mathfrak{g}) \otimes_{U(\mathfrak{b})} E$
for an arbitrary commutative ring `R`, Lie algebra `L`, Lie subalgebra `B : LieSubalgebra R L`,
and `B`-module `E`, built directly on Mathlib's `UniversalEnvelopingAlgebra` and TauCeti's
enveloping-algebra dictionary (`TauCeti.Algebra.Lie.UniversalEnveloping.{Module, Functoriality,
Abelian, PBW.Basis, PBW.Decomposition}`).

1. **General induced Lie module and Frobenius reciprocity**:
   - `LieModule.inducedRelSubmodule R B E` is the `U(L)`-submodule of `U(L) ⊗[R] E` spanned by
     `map R B.incl (ι R b) ⊗ₜ e - 1 ⊗ₜ ⁅b, e⁆`.
   - `LieModule.Induced R B E` is the quotient `(U(L) ⊗[R] E) ⧸ inducedRelSubmodule R B E`,
     equipped with its canonical `U(L)`-module and `L`-Lie-module structures.
   - `LieModule.Induced.mk`, `LieModule.Induced.of`, `LieModule.Induced.mk_mul_map_tmul`,
     `LieModule.Induced.lie_of`, `LieModule.Induced.lieSpan_range_of_eq_top`.
   - Frobenius reciprocity `LieModule.Induced.lift` between `E →ₗ⁅R,B⁆ N` and
     `Induced R B E →ₗ⁅R,L⁆ N`, extensionality `LieModule.Induced.hom_ext`, and surjectivity
     criteria `Induced.surjective_lift_of_lieSpan_eq_top` and
     `Induced.surjective_lift_of_isIrreducible`.
2. **Relative PBW equivalence and filtration**:
   - For a complementary free Lie subalgebra `A` (`hAB : IsCompl (A : Submodule R L) B`,
     `[Module.Free R A]`, `[Module.Free R B]`), `LieModule.Induced.pbwEquiv A hAB` identifies
     `U(A) ⊗[R] E ≃ₗ[R] Induced R B E` via `TauCeti`'s `LieSubalgebra.mulEquiv`.
   - `LieModule.Induced.of_injective_of_isCompl` proves injectivity of `of R B E`.
   - `LieModule.Induced.pbwFiltration A hAB` is the integer-indexed PBW filtration on
     `Induced R B E`.
3. **Abelian free complement specialization**:
   - When `A` is abelian with basis `bA : Basis ι R A`, `LieModule.Induced.finsuppEquiv A hAB bA`
     identifies `((ι →₀ ℕ) →₀ E) ≃ₗ[R] Induced R B E` with explicit generator shift
     `⁅(bA i : L), finsuppEquiv (single α e)⁆ = finsuppEquiv (single (α + single i 1) e)`.
   - `LieModule.Induced.abelianGrade` and `LieModule.Induced.abelianFiltration` provide the
     degree grading and filtration with coordinate-vanishing characterizations and comparison
     `abelianFiltration_eq_pbwFiltration`.
4. **One-dimensional character modules**:
   - `LieModule.CharModule R L χ` is a nominal one-field wrapper around `R` carrying the
     character action `⁅b, toChar χ r⁆ = toChar χ (χ b * r)` without typeclass diamonds, with
     `CharModule.linearEquiv`, `CharModule.gen`, `CharModule.isIrreducible_of_field`, and
     `Induced.charPbwEquiv A hAB χ : U(A) ≃ₗ[R] Induced R B (CharModule R B χ)`.

## Main declarations

* `LieModule.inducedRelSubmodule`, `LieModule.Induced`, `LieModule.Induced.mk`,
  `LieModule.Induced.of`, `LieModule.Induced.mk_mul_map_tmul`, `LieModule.Induced.lie_of`,
  `LieModule.Induced.lieSpan_range_of_eq_top`, `LieModule.Induced.hom_ext`,
  `LieModule.Induced.lift`, `LieModule.Induced.surjective_lift_of_lieSpan_eq_top`,
  `LieModule.Induced.surjective_lift_of_isIrreducible`,
  `LieModule.Induced.pbwEquiv`, `LieModule.Induced.of_injective_of_isCompl`,
  `LieModule.Induced.pbwFiltration`, `LieModule.Induced.finsuppEquiv`,
  `LieModule.Induced.abelianGrade`, `LieModule.Induced.abelianFiltration`,
  `LieModule.Induced.abelianFiltration_eq_pbwFiltration`,
  `LieModule.CharModule`, `LieModule.CharModule.linearEquiv`, `LieModule.CharModule.gen`,
  `LieModule.CharModule.isIrreducible_of_field`, `LieModule.Induced.charPbwEquiv`,
  `LieModule.Induced.exists_nontrivial_induced_witness`,
  `LieModule.Induced.exists_surjective_lift_witness`.

## References

* Zhiqiang Li, Cunguang Cheng, Shiyuan Liu, Rencai Lu, Kaiming Zhao, et al., *Simple smooth
  modules over the Lie algebras of polynomial vector fields*, arXiv:2506.18262 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct

namespace LieModule

open TauCeti.UniversalEnvelopingAlgebra

universe u v w x

/-! ### Construction of the general induced Lie module -/

section Definition

variable (R : Type u) {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (B : LieSubalgebra R L) (E : Type w) [AddCommGroup E] [Module R E] [LieRingModule B E]

local notation "U" => UniversalEnvelopingAlgebra R L

/-- The `U(L)`-submodule of `U(L) ⊗[R] E` encoding the balancing relations
`(map B.incl (ι b)) ⊗ₜ e = 1 ⊗ₜ ⁅b, e⁆` for `b : B` and `e : E`. -/
noncomputable def inducedRelSubmodule : Submodule U (U ⊗[R] E) :=
  Submodule.span U (Set.range fun p : B × E ↦
    map R B.incl (UniversalEnvelopingAlgebra.ι R p.1) ⊗ₜ[R] p.2 - (1 : U) ⊗ₜ[R] ⁅p.1, p.2⁆)

/-- Defining formula for `LieModule.inducedRelSubmodule`. -/
theorem inducedRelSubmodule_def :
    inducedRelSubmodule R B E =
      Submodule.span U (Set.range fun p : B × E ↦
        map R B.incl (UniversalEnvelopingAlgebra.ι R p.1) ⊗ₜ[R] p.2 - (1 : U) ⊗ₜ[R] ⁅p.1, p.2⁆) :=
  (rfl)

/-- A `U(L)`-submodule contains `inducedRelSubmodule R B E` iff it contains every generator. -/
theorem inducedRelSubmodule_le_iff {P : Submodule U (U ⊗[R] E)} :
    inducedRelSubmodule R B E ≤ P ↔
      ∀ (b : B) (e : E),
        map R B.incl (UniversalEnvelopingAlgebra.ι R b) ⊗ₜ[R] e - (1 : U) ⊗ₜ[R] ⁅b, e⁆ ∈ P := by
  rw [inducedRelSubmodule_def, Submodule.span_le]
  exact ⟨fun h b e ↦ h ⟨(b, e), rfl⟩, by rintro h _ ⟨⟨b, e⟩, rfl⟩; exact h b e⟩

/-- Every balancing generator lies in `inducedRelSubmodule R B E`. -/
theorem sub_tmul_mem_inducedRelSubmodule (b : B) (e : E) :
    map R B.incl (UniversalEnvelopingAlgebra.ι R b) ⊗ₜ[R] e - (1 : U) ⊗ₜ[R] ⁅b, e⁆ ∈
      inducedRelSubmodule R B E :=
  Submodule.subset_span ⟨(b, e), rfl⟩

/-- Left multiplication of a balancing generator by any `u : U(L)` stays in
`inducedRelSubmodule R B E`. -/
theorem mul_map_tmul_sub_mem_inducedRelSubmodule (u : U) (b : B) (e : E) :
    (u * map R B.incl (UniversalEnvelopingAlgebra.ι R b)) ⊗ₜ[R] e - u ⊗ₜ[R] ⁅b, e⁆ ∈
      inducedRelSubmodule R B E := by
  have h := (inducedRelSubmodule R B E).smul_mem u (sub_tmul_mem_inducedRelSubmodule R B E b e)
  simpa [smul_sub, TensorProduct.smul_tmul', smul_eq_mul] using h

/-- **The induced Lie module** $\mathrm{Ind}_B^L(E) = U(L) \otimes_{U(B)} E$, realized as the
quotient of the left `U(L)`-module `U(L) ⊗[R] E` by `LieModule.inducedRelSubmodule R B E`. -/
def Induced : Type (max u v w) :=
  (U ⊗[R] E) ⧸ inducedRelSubmodule R B E

namespace Induced

/-- The canonical additive commutative group structure on `LieModule.Induced R B E`. -/
noncomputable instance : AddCommGroup (Induced R B E) :=
  inferInstanceAs (AddCommGroup ((U ⊗[R] E) ⧸ inducedRelSubmodule R B E))

/-- The canonical left `U(L)`-module structure on `LieModule.Induced R B E`. -/
noncomputable instance : Module U (Induced R B E) :=
  inferInstanceAs (Module U ((U ⊗[R] E) ⧸ inducedRelSubmodule R B E))

/-- The canonical `R`-module structure on `LieModule.Induced R B E`. -/
noncomputable instance : Module R (Induced R B E) :=
  inferInstanceAs (Module R ((U ⊗[R] E) ⧸ inducedRelSubmodule R B E))

/-- The `R`-action on `LieModule.Induced R B E` is compatible with the `U(L)`-action. -/
instance : IsScalarTower R U (Induced R B E) :=
  inferInstanceAs (IsScalarTower R U ((U ⊗[R] E) ⧸ inducedRelSubmodule R B E))

/-- The canonical `L`-Lie-ring-module structure on `LieModule.Induced R B E`. -/
noncomputable instance : LieRingModule L (Induced R B E) :=
  asLieRingModule R L (Induced R B E)

/-- The canonical `L`-Lie-module structure on `LieModule.Induced R B E`. -/
instance : LieModule R L (Induced R B E) := by
  exact asLieModule R L (Induced R B E)

/-- The canonical `U(L)`-linear quotient map `U(L) ⊗[R] E →ₗ[U(L)] Induced R B E`. -/
noncomputable def mk : U ⊗[R] E →ₗ[U] Induced R B E :=
  (inducedRelSubmodule R B E).mkQ

/-- The quotient map `Induced.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R B E) :=
  Submodule.mkQ_surjective _

/-- An element of `U(L) ⊗[R] E` maps to zero iff it belongs to `inducedRelSubmodule R B E`. -/
theorem mk_eq_zero_iff {t : U ⊗[R] E} : mk R B E t = 0 ↔ t ∈ inducedRelSubmodule R B E :=
  Submodule.Quotient.mk_eq_zero _

/-- The Lie action of `L` on `Induced R B E` is left scalar multiplication by `ι R x`. -/
theorem lie_eq_ι_smul (x : L) (w : Induced R B E) :
    ⁅x, w⁆ = UniversalEnvelopingAlgebra.ι R x • w := by
  exact asLieRingModule_bracket R L (Induced R B E) x w

@[simp]
theorem representation_apply (u : U) (w : Induced R B E) :
    representation R L (Induced R B E) u w = u • w := by
  induction u using induction_ι R L generalizing w with
  | ι x => rw [representation_ι_apply, lie_eq_ι_smul]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add _ _ ih₁ ih₂ => simp [map_add, add_smul, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [map_mul, mul_smul, ih₁, ih₂]

/-- The canonical `B`-equivariant map `E →ₗ⁅R,B⁆ Induced R B E` sending `e ↦ mk (1 ⊗ₜ e)`. -/
noncomputable def of : E →ₗ⁅R,B⁆ Induced R B E where
  toFun e := mk R B E ((1 : U) ⊗ₜ[R] e)
  map_add' e₁ e₂ := by rw [TensorProduct.tmul_add, map_add]
  map_smul' r e := by rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower]; rfl
  map_lie' {b e} := by
    change mk R B E ((1 : U) ⊗ₜ[R] ⁅b, e⁆) = ⁅(b : L), mk R B E ((1 : U) ⊗ₜ[R] e)⁆
    rw [lie_eq_ι_smul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hmem := sub_tmul_mem_inducedRelSubmodule R B E b e
    rw [map_ι, LieSubalgebra.coe_incl] at hmem
    have hzero := (mk_eq_zero_iff R B E).mpr hmem
    rw [map_sub, sub_eq_zero] at hzero
    exact hzero.symm

/-- Defining formula for `Induced.of`. -/
theorem of_def (e : E) : of R B E e = mk R B E ((1 : U) ⊗ₜ[R] e) := (rfl)

@[simp]
theorem mk_tmul (u : U) (e : E) : mk R B E (u ⊗ₜ[R] e) = u • of R B E e := by
  rw [of_def, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Elements of `B` act on the image of `Induced.of` via the original `B`-module bracket. -/
theorem lie_of (b : B) (e : E) : ⁅(b : L), of R B E e⁆ = of R B E ⁅b, e⁆ :=
  ((of R B E).map_lie b e).symm

/-- Induction principle on `Induced R B E` along pure elements `u • of R B E e` and addition. -/
theorem induction_on {P : Induced R B E → Prop} (w : Induced R B E)
    (smul_of : ∀ (u : U) (e : E), P (u • of R B E e))
    (add : ∀ w₁ w₂, P w₁ → P w₂ → P (w₁ + w₂)) : P w := by
  obtain ⟨t, rfl⟩ := mk_surjective R B E w
  induction t using TensorProduct.inductionOn with
  | tmul u e => simpa [mk_tmul] using smul_of u e
  | add _ _ ih₁ ih₂ => simpa [map_add] using add _ _ ih₁ ih₂

/-- **Balancing over `U(B)` on pure tensors**: multiplying `u : U(L)` on the right by the image
of `v : U(B)` transfers to the `U(B)`-representation on `E`. -/
theorem mk_mul_map_tmul [LieModule R B E] (u : U) (v : UniversalEnvelopingAlgebra R B) (e : E) :
    mk R B E ((u * map R B.incl v) ⊗ₜ[R] e) =
      mk R B E (u ⊗ₜ[R] representation R B E v e) := by
  induction v using induction_ι R B generalizing u e with
  | ι b =>
    rw [representation_ι_apply, mk_tmul, mk_tmul, mul_smul, ← lie_of, lie_eq_ι_smul,
      map_ι, LieSubalgebra.coe_incl]
  | algebraMap r =>
    rw [AlgHom.commutes, representation_def, AlgHom.commutes]
    change mk R B E ((u * algebraMap R U r) ⊗ₜ[R] e) = mk R B E (u ⊗ₜ[R] (r • e))
    rw [← Algebra.commutes, ← Algebra.smul_def, TensorProduct.smul_tmul]
  | add _ _ ih₁ ih₂ =>
    rw [map_add, mul_add, TensorProduct.add_tmul, map_add, ih₁, ih₂, map_add,
      LinearMap.add_apply, TensorProduct.tmul_add, map_add]
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul, ← mul_assoc, ih₂, ih₁, map_mul]
    rfl

@[simp]
theorem map_smul_of [LieModule R B E] (v : UniversalEnvelopingAlgebra R B) (e : E) :
    map R B.incl v • of R B E e = of R B E (representation R B E v e) := by
  simpa [mk_tmul] using mk_mul_map_tmul R B E 1 v e

/-- The image of `E` generates `Induced R B E` as an `L`-Lie module. -/
theorem lieSpan_range_of_eq_top : LieSubmodule.lieSpan R L (Set.range (of R B E)) = ⊤ := by
  have hcompat : ∀ (x : L) (w : Induced R B E), UniversalEnvelopingAlgebra.ι R x • w = ⁅x, w⁆ :=
    fun x w ↦ (lie_eq_ι_smul R B E x w).symm
  apply (lieSubmoduleOrderIso hcompat).injective
  rw [lieSubmoduleOrderIso_lieSpan hcompat, map_top, eq_top_iff]
  intro w _
  induction w using induction_on R B E with
  | smul_of u e => exact Submodule.smul_mem _ u (Submodule.subset_span ⟨e, rfl⟩)
  | add _ _ ih₁ ih₂ => exact add_mem (ih₁ trivial) (ih₂ trivial)

private noncomputable def descR {M' : Type*} [AddCommGroup M'] [Module R M']
    (f : U ⊗[R] E →ₗ[R] M') (hf : ∀ t ∈ inducedRelSubmodule R B E, f t = 0) :
    Induced R B E →ₗ[R] M' :=
  ((inducedRelSubmodule R B E).restrictScalars R).liftQ f fun t ht ↦ LinearMap.mem_ker.mpr (hf t ht)

/-! ### Frobenius reciprocity -/

section Frobenius

variable {R B E}
variable {N : Type x} [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Two `L`-Lie-module homomorphisms out of `Induced R B E` are equal if they agree on
`of R B E e` for all `e : E`. -/
@[ext]
theorem hom_ext {g₁ g₂ : Induced R B E →ₗ⁅R,L⁆ N}
    (h : ∀ e : E, g₁ (of R B E e) = g₂ (of R B E e)) : g₁ = g₂ := by
  ext w
  induction w using induction_on R B E with
  | smul_of u e =>
    rw [← representation_apply R B E u (of R B E e), map_representation, map_representation, h e]
  | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

private noncomputable def liftTensor (f : E →ₗ⁅R,B⁆ N) :
    let _ := asModule R L N
    let _ := isScalarTower_asModule R L N
    U ⊗[R] E →ₗ[U] N := by
  let _ := asModule R L N
  let _ := isScalarTower_asModule R L N
  refine TensorProduct.AlgebraTensorModule.lift
    { toFun := fun u ↦ (representation R L N u).comp f.toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by
        ext e
        simp only [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, RingHom.id_apply,
          LinearMap.smul_apply, smul_eq_mul, map_mul, mul_apply_eq_comp, asModule_smul_def] }

private noncomputable def liftToFun (f : E →ₗ⁅R,B⁆ N) : Induced R B E →ₗ⁅R,L⁆ N := by
  let _ := asModule R L N
  let _ := isScalarTower_asModule R L N
  have hker : inducedRelSubmodule R B E ≤ LinearMap.ker (liftTensor f) := by
    rw [inducedRelSubmodule_le_iff]
    intro b e
    rw [LinearMap.mem_ker, map_sub]
    change representation R L N (map R B.incl (UniversalEnvelopingAlgebra.ι R b)) (f e) -
        representation R L N 1 (f ⁅b, e⁆) = 0
    rw [map_ι, LieSubalgebra.coe_incl, representation_ι_apply, map_one, one_apply_eq_self,
      f.map_lie, LieSubalgebra.coe_bracket_of_module, sub_self]
  let φ : Induced R B E →ₗ[U] N := (inducedRelSubmodule R B E).liftQ (liftTensor f) hker
  exact
    { toLinearMap := φ.restrictScalars R
      map_lie' := fun {x w} ↦ by
        change φ ⁅x, w⁆ = ⁅x, φ w⁆
        rw [lie_eq_ι_smul, map_smul, asModule_ι_smul] }

private theorem liftToFun_mk_tmul (f : E →ₗ⁅R,B⁆ N) (u : U) (e : E) :
    liftToFun f (mk R B E (u ⊗ₜ[R] e)) = representation R L N u (f e) :=
  rfl

/-- **Frobenius reciprocity for induced Lie modules**: `L`-equivariant homomorphisms out of
`Induced R B E` correspond canonically and `R`-linearly to `B`-equivariant homomorphisms out
of `E`. -/
noncomputable def lift : (E →ₗ⁅R,B⁆ N) ≃ₗ[R] (Induced R B E →ₗ⁅R,L⁆ N) where
  toFun := liftToFun
  map_add' f₁ f₂ := by
    ext e
    simp only [add_apply, of_def, liftToFun_mk_tmul, map_one, one_apply_eq_self]
  map_smul' r f := by
    ext e
    simp only [smul_apply, RingHom.id_apply, of_def, liftToFun_mk_tmul, map_one, one_apply_eq_self]
  invFun g := (g.restrictLie B).comp (of R B E)
  left_inv f := by
    ext e
    change liftToFun f (of R B E e) = f e
    rw [of_def, liftToFun_mk_tmul, map_one, one_apply_eq_self]
  right_inv g := by
    ext e
    change liftToFun ((g.restrictLie B).comp (of R B E)) (of R B E e) = g (of R B E e)
    rw [of_def, liftToFun_mk_tmul, map_one, one_apply_eq_self]
    rfl

@[simp]
theorem lift_of (f : E →ₗ⁅R,B⁆ N) (e : E) : lift f (of R B E e) = f e := by
  change liftToFun f (of R B E e) = f e
  rw [of_def, liftToFun_mk_tmul, map_one, one_apply_eq_self]

/-- Formula for `Induced.lift f` on the quotient class of a pure tensor. -/
theorem lift_mk_tmul (f : E →ₗ⁅R,B⁆ N) (u : U) (e : E) :
    lift f (mk R B E (u ⊗ₜ[R] e)) = representation R L N u (f e) :=
  liftToFun_mk_tmul f u e

@[simp]
theorem lift_smul_of (f : E →ₗ⁅R,B⁆ N) (u : U) (e : E) :
    lift f (u • of R B E e) = representation R L N u (f e) := by
  rw [← mk_tmul, lift_mk_tmul]

@[simp]
theorem lift_symm_apply (g : Induced R B E →ₗ⁅R,L⁆ N) (e : E) : lift.symm g e = g (of R B E e) :=
  (rfl)

/-- If `Set.range f` generates `N` as an `L`-Lie module, then `Induced.lift f` is surjective. -/
theorem surjective_lift_of_lieSpan_eq_top (f : E →ₗ⁅R,B⁆ N)
    (h : LieSubmodule.lieSpan R L (Set.range f) = ⊤) : Function.Surjective (lift f) := by
  have hle : LieSubmodule.lieSpan R L (Set.range f) ≤ (lift f).range := by
    refine LieSubmodule.lieSpan_le.mpr ?_
    rintro _ ⟨e, rfl⟩
    exact ⟨of R B E e, lift_of f e⟩
  rw [h, top_le_iff] at hle
  intro n
  have hn : n ∈ (lift f).range := by rw [hle]; exact LieSubmodule.mem_top n
  exact hn

/-- Every nonzero `B`-equivariant homomorphism from `E` into an irreducible `L`-module `N` lifts
to a surjective `L`-equivariant homomorphism `Induced R B E →ₗ⁅R,L⁆ N`. -/
theorem surjective_lift_of_isIrreducible [LieModule.IsIrreducible R L N]
    (f : E →ₗ⁅R,B⁆ N) (hf : f ≠ 0) : Function.Surjective (lift f) := by
  have hne : ∃ e : E, f e ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (LieModuleHom.ext h)
  obtain ⟨e, he⟩ := hne
  refine surjective_lift_of_lieSpan_eq_top f (top_unique ?_)
  rw [← TauCeti.lieSpan_singleton_eq_top_of_ne_zero he]
  exact LieSubmodule.lieSpan_mono (Set.singleton_subset_iff.mpr ⟨e, rfl⟩)

end Frobenius

/-! ### Relative PBW equivalence and filtration -/

section RelativePBW

variable {R B E} [LieModule R B E]
variable (A : LieSubalgebra R L) (hAB : IsCompl (A : Submodule R L) (B : Submodule R L))
  [Module.Free R A] [Module.Free R B]

local notation "UA" => UniversalEnvelopingAlgebra R A

private noncomputable def actB : UniversalEnvelopingAlgebra R B ⊗[R] E →ₗ[R] E :=
  TensorProduct.lift (representation R B E).toLinearMap

private noncomputable def pbwInvRaw : U ⊗[R] E →ₗ[R] UA ⊗[R] E :=
  ((actB (R := R) (B := B) (E := E)).lTensor UA).comp <|
    (TensorProduct.assoc R UA (UniversalEnvelopingAlgebra R B) E).toLinearMap.comp <|
      (LieSubalgebra.mulEquiv A B hAB).symm.toLinearMap.rTensor E

private theorem pbwInvRaw_mul_tmul (a : UA) (v : UniversalEnvelopingAlgebra R B) (e : E) :
    pbwInvRaw (E := E) A hAB ((map R A.incl a * map R B.incl v) ⊗ₜ[R] e) =
      a ⊗ₜ[R] representation R B E v e := by
  simp only [pbwInvRaw, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap,
    LieSubalgebra.mulEquiv_symm_mul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, actB,
    TensorProduct.lift.tmul, AlgHom.toLinearMap_apply]

private theorem pbwInvRaw_mul_map_tmul (u : U) (v : UniversalEnvelopingAlgebra R B) (e : E) :
    pbwInvRaw (E := E) A hAB ((u * map R B.incl v) ⊗ₜ[R] e) =
      pbwInvRaw (E := E) A hAB (u ⊗ₜ[R] representation R B E v e) := by
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv A B hAB).surjective u
  induction t using TensorProduct.inductionOn with
  | tmul a v' =>
    rw [LieSubalgebra.mulEquiv_tmul, mul_assoc, ← map_mul,
      pbwInvRaw_mul_tmul, pbwInvRaw_mul_tmul, map_mul]
    rfl
  | add _ _ ih₁ ih₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, ih₁, ih₂]

private theorem pbwInvRaw_eq_zero_of_mem_rel {t : U ⊗[R] E} (ht : t ∈ inducedRelSubmodule R B E) :
    pbwInvRaw (E := E) A hAB t = 0 := by
  suffices key : ∀ w : U, pbwInvRaw (E := E) A hAB (w • t) = 0 by simpa using key 1
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨b, e⟩, rfl⟩ := hx
    intro w
    simp only [smul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_sub]
    rw [pbwInvRaw_mul_map_tmul, representation_ι_apply, sub_self]
  | zero => intro _; simp
  | add _ _ _ _ hx hy => intro w; rw [smul_add, map_add, hx w, hy w, add_zero]
  | smul u _ _ hx => intro w; rw [← mul_smul]; exact hx (w * u)

private noncomputable def pbwToFun : UA ⊗[R] E →ₗ[R] Induced R B E :=
  ((mk R B E).restrictScalars R).comp ((map R A.incl).toLinearMap.rTensor E)

private noncomputable def pbwInvFun : Induced R B E →ₗ[R] UA ⊗[R] E :=
  descR R B E (pbwInvRaw (E := E) A hAB) (fun _ ht ↦ pbwInvRaw_eq_zero_of_mem_rel A hAB ht)

/-- **Relative PBW equivalence for induced Lie modules**: whenever a free Lie subalgebra `A`
complements a free Lie subalgebra `B` in `L`, `Induced R B E` is canonically `R`-linearly
isomorphic to `U(A) ⊗[R] E` via `a ⊗ₜ e ↦ (map R A.incl a) • of R B E e`. -/
noncomputable def pbwEquiv : UA ⊗[R] E ≃ₗ[R] Induced R B E :=
  LinearEquiv.ofLinearMap (pbwToFun (E := E) A) (pbwInvFun (E := E) A hAB)
    (by
      ext w
      induction w using induction_on R B E with
      | smul_of u e =>
        obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv A B hAB).surjective u
        induction t using TensorProduct.inductionOn with
        | tmul a v =>
          rw [LinearMap.comp_apply, LinearMap.id_apply, ← mk_tmul, LieSubalgebra.mulEquiv_tmul]
          change pbwToFun (E := E) A
            (pbwInvRaw (E := E) A hAB ((map R A.incl a * map R B.incl v) ⊗ₜ[R] e)) = _
          rw [pbwInvRaw_mul_tmul]
          change mk R B E (map R A.incl a ⊗ₜ[R] representation R B E v e) = _
          rw [← mk_mul_map_tmul]
        | add _ _ ih₁ ih₂ =>
          simp only [map_add, add_smul]
          exact congrArg₂ (· + ·) ih₁ ih₂
      | add _ _ ih₁ ih₂ =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂])
    (TensorProduct.ext' fun a e ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      change pbwInvRaw (E := E) A hAB (map R A.incl a ⊗ₜ[R] e) = a ⊗ₜ[R] e
      have h1 : map R A.incl a = map R A.incl a * map R B.incl 1 := by simp
      rw [h1, pbwInvRaw_mul_tmul, map_one, one_apply_eq_self])

@[simp]
theorem pbwEquiv_tmul (a : UA) (e : E) :
    pbwEquiv A hAB (a ⊗ₜ[R] e) = map R A.incl a • of R B E e := by
  change mk R B E (map R A.incl a ⊗ₜ[R] e) = map R A.incl a • of R B E e
  rw [mk_tmul]

/-- The relative PBW equivalence sends `1 ⊗ₜ e` to `of R B E e`. -/
theorem pbwEquiv_one_tmul (e : E) : pbwEquiv A hAB ((1 : UA) ⊗ₜ[R] e) = of R B E e := by simp

@[simp]
theorem pbwEquiv_symm_of (e : E) : (pbwEquiv A hAB).symm (of R B E e) = (1 : UA) ⊗ₜ[R] e :=
  (pbwEquiv A hAB).injective (by simp)

@[simp]
theorem pbwEquiv_symm_smul_of (a : UA) (e : E) :
    (pbwEquiv A hAB).symm (map R A.incl a • of R B E e) = a ⊗ₜ[R] e :=
  (pbwEquiv A hAB).injective (by simp)

@[simp]
theorem map_smul_pbwEquiv (a : UA) (t : UA ⊗[R] E) :
    map R A.incl a • pbwEquiv A hAB t = pbwEquiv A hAB (a • t) := by
  induction t using TensorProduct.inductionOn with
  | tmul u e =>
    rw [pbwEquiv_tmul, smul_smul, ← map_mul, TensorProduct.smul_tmul', smul_eq_mul, pbwEquiv_tmul]
  | add _ _ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂]

/-- Left multiplication in `U(A)` corresponds under `pbwEquiv` to scalar action by `map A.incl`. -/
theorem pbwEquiv_mul_tmul (a₁ a₂ : UA) (e : E) :
    pbwEquiv A hAB ((a₁ * a₂) ⊗ₜ[R] e) = map R A.incl a₁ • pbwEquiv A hAB (a₂ ⊗ₜ[R] e) := by
  simp [map_mul, mul_smul]

@[simp]
theorem lie_pbwEquiv_of_mem_left (a : A) (t : UA ⊗[R] E) :
    ⁅(a : L), pbwEquiv A hAB t⁆ = pbwEquiv A hAB (UniversalEnvelopingAlgebra.ι R a • t) := by
  rw [lie_eq_ι_smul, ← LieSubalgebra.coe_incl (L' := A), ← map_ι, map_smul_pbwEquiv]

/-- Action of an element of `A` on the PBW image of a pure tensor `u ⊗ₜ e`. -/
theorem lie_pbwEquiv_tmul_of_mem_left (a : A) (u : UA) (e : E) :
    ⁅(a : L), pbwEquiv A hAB (u ⊗ₜ[R] e)⁆ =
      pbwEquiv A hAB ((UniversalEnvelopingAlgebra.ι R a * u) ⊗ₜ[R] e) := by
  rw [lie_pbwEquiv_of_mem_left, TensorProduct.smul_tmul', smul_eq_mul]

include A hAB in
/-- **Injectivity of `of R B E`** whenever `B` admits a complementary free Lie subalgebra `A`
and `B` is free. -/
theorem of_injective_of_isCompl : Function.Injective (of R B E) := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  let ε : UA →ₐ[R] R := UniversalEnvelopingAlgebra.lift R (0 : A →ₗ⁅R⁆ R)
  let r : Induced R B E →ₗ[R] E :=
    (TensorProduct.lid R E).toLinearMap.comp
      ((ε.toLinearMap.rTensor E).comp (pbwEquiv A hAB).symm.toLinearMap)
  exact Function.LeftInverse.injective (g := r) fun e ↦ by simp [r, ε]

/-- **The relative PBW filtration** on `Induced R B E` indexed by `m : ℤ`: it is `⊥` for `m < 0`,
and for `m ≥ 0` it is the image under `pbwEquiv A hAB` of `pbwFiltration R A m.toNat` tensored
with `E`. -/
noncomputable def pbwFiltration (m : ℤ) : Submodule R (Induced R B E) :=
  if m < 0 then ⊥
  else
    (LinearMap.range
      ((TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m.toNat).subtype.rTensor E)).map
      (pbwEquiv A hAB).toLinearMap

/-- Defining formula for `Induced.pbwFiltration`. -/
theorem pbwFiltration_def (m : ℤ) :
    pbwFiltration (E := E) A hAB m =
      if m < 0 then ⊥
      else
        (LinearMap.range
          ((TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m.toNat).subtype.rTensor E)).map
          (pbwEquiv A hAB).toLinearMap :=
  (rfl)

@[simp]
theorem pbwFiltration_of_neg {m : ℤ} (hm : m < 0) : pbwFiltration (E := E) A hAB m = ⊥ := by
  rw [pbwFiltration_def, ite_eq_left hm]

/-- Pure tensors `u ⊗ₜ e` with `u ∈ pbwFiltration R A m.toNat` lie in `pbwFiltration A hAB m`. -/
theorem pbwEquiv_tmul_mem_pbwFiltration {m : ℤ} (hm : 0 ≤ m) {u : UA}
    (hu : u ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m.toNat) (e : E) :
    pbwEquiv A hAB (u ⊗ₜ[R] e) ∈ pbwFiltration A hAB m := by
  rw [pbwFiltration_def, ite_eq_right (not_lt.mpr hm)]
  exact ⟨u ⊗ₜ[R] e, ⟨⟨u, hu⟩ ⊗ₜ[R] e, rfl⟩, rfl⟩

@[simp]
theorem pbwFiltration_zero :
    pbwFiltration (E := E) A hAB 0 = LinearMap.range (of R B E).toLinearMap := by
  apply le_antisymm
  · rw [pbwFiltration_def, ite_eq_right (lt_irrefl 0), Submodule.map_le_iff_le_comap]
    rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | tmul u e =>
      have hu : u.val ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A 0 := u.property
      rw [TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_zero] at hu
      obtain ⟨r, hr⟩ := Submodule.mem_one.mp hu
      change pbwEquiv A hAB (u.val ⊗ₜ[R] e) ∈ LinearMap.range (of R B E).toLinearMap
      rw [← hr, pbwEquiv_tmul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_assoc,
        one_smul, ← map_smul]
      exact ⟨r • e, rfl⟩
    | add _ _ ih₁ ih₂ =>
      simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, map_add] at ih₁ ih₂ ⊢
      exact add_mem ih₁ ih₂
  · rintro _ ⟨e, rfl⟩
    simpa using pbwEquiv_tmul_mem_pbwFiltration A hAB le_rfl
      (TauCeti.UniversalEnvelopingAlgebra.one_mem_pbwFiltration R A 0) e

/-- The relative PBW filtration is monotone in `m : ℤ`. -/
theorem pbwFiltration_mono : Monotone (pbwFiltration (E := E) A hAB) := by
  intro m₁ m₂ hle
  by_cases hm₁ : m₁ < 0
  · rw [pbwFiltration_of_neg A hAB hm₁]; exact bot_le
  · have hm₂ : ¬ m₂ < 0 := not_lt.mpr ((not_lt.mp hm₁).trans hle)
    rw [pbwFiltration_def, pbwFiltration_def, ite_eq_right hm₁, ite_eq_right hm₂]
    refine Submodule.map_mono ?_
    have hsub := TauCeti.UniversalEnvelopingAlgebra.pbwFiltration_mono R A (Int.toNat_le_toNat hle)
    have hcomp :
        (TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m₁.toNat).subtype.rTensor E =
          ((TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m₂.toNat).subtype.rTensor E).comp
            ((Submodule.inclusion hsub).rTensor E) := by
      ext; rfl
    rw [hcomp]
    exact LinearMap.range_comp_le_range _ _

/-- Bracketing with an element of `A` increases the relative PBW filtration degree by at most
`1`. -/
theorem lie_mem_pbwFiltration_add_one (a : A) (m : ℤ) {w : Induced R B E}
    (hw : w ∈ pbwFiltration A hAB m) : ⁅(a : L), w⁆ ∈ pbwFiltration A hAB (m + 1) := by
  by_cases hm : m < 0
  · rw [pbwFiltration_of_neg A hAB hm, Submodule.mem_bot] at hw
    rw [hw, lie_zero]; exact zero_mem _
  · have hm1 : 0 ≤ m + 1 := by omega
    rw [pbwFiltration_def, ite_eq_right hm] at hw
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hw
    rw [LinearEquiv.coe_toLinearMap, lie_pbwEquiv_of_mem_left]
    induction t using TensorProduct.inductionOn with
    | tmul u e =>
      simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, TensorProduct.smul_tmul',
        smul_eq_mul]
      have hmul : UniversalEnvelopingAlgebra.ι R a * u.val ∈
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A (m + 1).toNat := by
        rw [show (m + 1).toNat = 1 + m.toNat by omega]
        exact TauCeti.UniversalEnvelopingAlgebra.mul_mem_pbwFiltration R A
          (TauCeti.UniversalEnvelopingAlgebra.ι_mem_pbwFiltration_one R A a) u.property
      exact pbwEquiv_tmul_mem_pbwFiltration A hAB hm1 hmul e
    | add _ _ ih₁ ih₂ => simp only [map_add, smul_add]; exact add_mem ih₁ ih₂

/-- The relative PBW filtration is exhaustive. -/
theorem exists_mem_pbwFiltration (w : Induced R B E) :
    ∃ m : ℤ, 0 ≤ m ∧ w ∈ pbwFiltration A hAB m := by
  obtain ⟨t, rfl⟩ := (pbwEquiv A hAB).surjective w
  induction t using TensorProduct.inductionOn with
  | tmul u e =>
    obtain ⟨k, hk⟩ := TauCeti.UniversalEnvelopingAlgebra.exists_mem_pbwFiltration R A u
    exact ⟨k, Int.natCast_nonneg k,
      pbwEquiv_tmul_mem_pbwFiltration A hAB (Int.natCast_nonneg k) (by simpa using hk) e⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, hw₁⟩ := ih₁
    obtain ⟨m₂, hm₂, hw₂⟩ := ih₂
    exact ⟨max m₁ m₂, le_trans hm₁ (le_max_left _ _), by
      rw [map_add]
      exact add_mem (pbwFiltration_mono A hAB (le_max_left m₁ m₂) hw₁)
        (pbwFiltration_mono A hAB (le_max_right m₁ m₂) hw₂)⟩

end RelativePBW

/-! ### Abelian free complement specialization -/

section AbelianComplement

variable {R B E} [LieModule R B E]
variable (A : LieSubalgebra R L) (hAB : IsCompl (A : Submodule R L) (B : Submodule R L))
  [IsLieAbelian A] [Module.Free R B] {ι : Type*} (bA : Module.Basis ι R A)

/-- **Finsupp coordinates for an abelian free complement**: when `A` is an abelian Lie subalgebra
with basis `bA : Basis ι R A` complementing a free Lie subalgebra `B`, `Induced R B E` is
canonically `R`-linearly isomorphic to `(ι →₀ ℕ) →₀ E`. -/
noncomputable def finsuppEquiv : ((ι →₀ ℕ) →₀ E) ≃ₗ[R] Induced R B E :=
  let _ : Module.Free R A := Module.Free.of_basis bA
  let _ := Classical.decEq (ι →₀ ℕ)
  (TensorProduct.equivFinsuppOfBasisLeft (basisMonomials R A bA)).symm.trans (pbwEquiv A hAB)

/-- Formula for `finsuppEquiv` on a single term `Finsupp.single α e`. -/
theorem finsuppEquiv_single (α : ι →₀ ℕ) (e : E) :
    finsuppEquiv A hAB bA (Finsupp.single α e) =
      map R A.incl (basisMonomials R A bA α) • of R B E e := by
  let _ : Module.Free R A := Module.Free.of_basis bA
  let _ := Classical.decEq (ι →₀ ℕ)
  change pbwEquiv A hAB
    ((TensorProduct.equivFinsuppOfBasisLeft (basisMonomials R A bA)).symm (Finsupp.single α e)) = _
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_single_index (by simp),
    pbwEquiv_tmul]

/-- Explicit monomial-product formula for `finsuppEquiv (Finsupp.single α e)`. -/
theorem finsuppEquiv_single_eq_prod_smul (α : ι →₀ ℕ) (e : E) :
    finsuppEquiv A hAB bA (Finsupp.single α e) =
      map R A.incl (α.prod fun i k ↦ UniversalEnvelopingAlgebra.ι R (bA i) ^ k) • of R B E e := by
  rw [finsuppEquiv_single, basisMonomials_apply]

@[simp]
theorem finsuppEquiv_single_zero (e : E) :
    finsuppEquiv A hAB bA (Finsupp.single 0 e) = of R B E e := by
  rw [finsuppEquiv_single, basisMonomials_apply]
  simp

@[simp]
theorem finsuppEquiv_symm_of (e : E) :
    (finsuppEquiv A hAB bA).symm (of R B E e) = Finsupp.single 0 e :=
  (finsuppEquiv A hAB bA).injective (by simp)

private theorem ι_mul_basisMonomials (i : ι) (α : ι →₀ ℕ) :
    UniversalEnvelopingAlgebra.ι R (bA i) * basisMonomials R A bA α =
      basisMonomials R A bA (α + Finsupp.single i 1) := by
  rw [basisMonomials_apply, basisMonomials_apply,
    Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
  have hsingle :
      (Finsupp.single i 1).prod (fun j k ↦ UniversalEnvelopingAlgebra.ι R (bA j) ^ k) =
        UniversalEnvelopingAlgebra.ι R (bA i) := by
    rw [Finsupp.prod_single_index (h := fun j k ↦ UniversalEnvelopingAlgebra.ι R (bA j) ^ k)
      (pow_zero _), pow_one]
  rw [hsingle, mul_comm]

/-- **Generator shift formula**: acting by `bA i` shifts the multi-index of
`finsuppEquiv (Finsupp.single α e)` by `Finsupp.single i 1`. -/
@[simp]
theorem lie_finsuppEquiv_single (i : ι) (α : ι →₀ ℕ) (e : E) :
    ⁅(bA i : L), finsuppEquiv A hAB bA (Finsupp.single α e)⁆ =
      finsuppEquiv A hAB bA (Finsupp.single (α + Finsupp.single i 1) e) := by
  let _ : Module.Free R A := Module.Free.of_basis bA
  rw [finsuppEquiv_single, finsuppEquiv_single, ← pbwEquiv_tmul A hAB, ← pbwEquiv_tmul A hAB,
    lie_pbwEquiv_tmul_of_mem_left, ι_mul_basisMonomials]

/-- In `finsuppEquiv` coordinates, acting by `bA i` pushes support forward by `+ single i 1`. -/
theorem finsuppEquiv_symm_lie_basis (i : ι) (w : Induced R B E) :
    (finsuppEquiv A hAB bA).symm ⁅(bA i : L), w⁆ =
      ((finsuppEquiv A hAB bA).symm w).mapDomain (· + Finsupp.single i 1) := by
  obtain ⟨c, rfl⟩ := (finsuppEquiv A hAB bA).surjective w
  rw [LinearEquiv.symm_apply_apply]
  induction c using Finsupp.induction with
  | zero => simp
  | single_add _ _ _ _ _ ih =>
    simp only [map_add, lie_add, lie_finsuppEquiv_single, LinearEquiv.symm_apply_apply,
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

/-- **The abelian degree grading** on `Induced R B E`: the `R`-submodule of elements whose
`finsuppEquiv` coordinates are supported on multi-indices of total degree `m` (`⊥` for `m < 0`). -/
noncomputable def abelianGrade (m : ℤ) : Submodule R (Induced R B E) :=
  (Finsupp.supported E R {α : ι →₀ ℕ | (α.degree : ℤ) = m}).map
    (finsuppEquiv A hAB bA).toLinearMap

/-- **The abelian degree filtration** on `Induced R B E`: the `R`-submodule of elements whose
`finsuppEquiv` coordinates are supported on multi-indices of degree at most `m` (`⊥` if `m < 0`). -/
noncomputable def abelianFiltration (m : ℤ) : Submodule R (Induced R B E) :=
  (Finsupp.supported E R {α : ι →₀ ℕ | (α.degree : ℤ) ≤ m}).map
    (finsuppEquiv A hAB bA).toLinearMap

/-- Defining formula for `Induced.abelianGrade`. -/
theorem abelianGrade_def (m : ℤ) :
    abelianGrade (E := E) A hAB bA m =
      (Finsupp.supported E R {α : ι →₀ ℕ | (α.degree : ℤ) = m}).map
        (finsuppEquiv A hAB bA).toLinearMap :=
  (rfl)

/-- Defining formula for `Induced.abelianFiltration`. -/
theorem abelianFiltration_def (m : ℤ) :
    abelianFiltration (E := E) A hAB bA m =
      (Finsupp.supported E R {α : ι →₀ ℕ | (α.degree : ℤ) ≤ m}).map
        (finsuppEquiv A hAB bA).toLinearMap :=
  (rfl)

@[simp]
theorem mem_abelianGrade_iff {m : ℤ} {w : Induced R B E} :
    w ∈ abelianGrade A hAB bA m ↔
      ∀ α : ι →₀ ℕ, (α.degree : ℤ) ≠ m → (finsuppEquiv A hAB bA).symm w α = 0 := by
  rw [abelianGrade_def, Submodule.mem_map_equiv]
  exact Finsupp.mem_supported' R _

@[simp]
theorem mem_abelianFiltration_iff {m : ℤ} {w : Induced R B E} :
    w ∈ abelianFiltration A hAB bA m ↔
      ∀ α : ι →₀ ℕ, m < (α.degree : ℤ) → (finsuppEquiv A hAB bA).symm w α = 0 := by
  rw [abelianFiltration_def, Submodule.mem_map_equiv, Finsupp.mem_supported']
  simp only [Set.mem_ofPred_eq, not_le]

@[simp]
theorem abelianGrade_of_neg {m : ℤ} (hm : m < 0) : abelianGrade (E := E) A hAB bA m = ⊥ := by
  ext w
  rw [mem_abelianGrade_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ (finsuppEquiv A hAB bA).symm.injective ?_, by rintro rfl _ _; simp⟩
  rw [map_zero]
  ext α
  exact h α (by omega)

@[simp]
theorem abelianFiltration_of_neg {m : ℤ} (hm : m < 0) :
    abelianFiltration (E := E) A hAB bA m = ⊥ := by
  ext w
  rw [mem_abelianFiltration_iff, Submodule.mem_bot]
  refine ⟨fun h ↦ (finsuppEquiv A hAB bA).symm.injective ?_, by rintro rfl _ _; simp⟩
  rw [map_zero]
  ext α
  exact h α (by omega)

/-- `abelianGrade A hAB bA m` is spanned over `R` by `finsuppEquiv (single α e)` of degree `m`. -/
theorem abelianGrade_eq_span (m : ℤ) :
    abelianGrade (E := E) A hAB bA m =
      Submodule.span R {w | ∃ (α : ι →₀ ℕ) (e : E),
        (α.degree : ℤ) = m ∧ w = finsuppEquiv A hAB bA (Finsupp.single α e)} := by
  classical
  apply le_antisymm
  · intro w hw
    rw [mem_abelianGrade_iff] at hw
    set c := (finsuppEquiv A hAB bA).symm w
    have hwc : w = finsuppEquiv A hAB bA c := ((finsuppEquiv A hAB bA).apply_symm_apply w).symm
    rw [hwc, ← c.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.subset_span ⟨α, c α, ?_, rfl⟩
    by_contra hne
    exact Finsupp.mem_support_iff.mp hα (hw α hne)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, e, hdeg, rfl⟩
    rw [SetLike.mem_coe, mem_abelianGrade_iff]
    intro β hβ
    rw [LinearEquiv.symm_apply_apply, Finsupp.single_apply]
    split_ifs with h
    · exact absurd (h ▸ hdeg) hβ
    · rfl

/-- `abelianFiltration A hAB bA m` is spanned by `finsuppEquiv (single α e)` of degree `≤ m`. -/
theorem abelianFiltration_eq_span (m : ℤ) :
    abelianFiltration (E := E) A hAB bA m =
      Submodule.span R {w | ∃ (α : ι →₀ ℕ) (e : E),
        (α.degree : ℤ) ≤ m ∧ w = finsuppEquiv A hAB bA (Finsupp.single α e)} := by
  classical
  apply le_antisymm
  · intro w hw
    rw [mem_abelianFiltration_iff] at hw
    set c := (finsuppEquiv A hAB bA).symm w
    have hwc : w = finsuppEquiv A hAB bA c := ((finsuppEquiv A hAB bA).apply_symm_apply w).symm
    rw [hwc, ← c.sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ Submodule.subset_span ⟨α, c α, ?_, rfl⟩
    by_contra hgt
    exact Finsupp.mem_support_iff.mp hα (hw α (not_le.mp hgt))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨α, e, hdeg, rfl⟩
    rw [SetLike.mem_coe, mem_abelianFiltration_iff]
    intro β hβ
    rw [LinearEquiv.symm_apply_apply, Finsupp.single_apply]
    split_ifs with h
    · exact absurd (h ▸ hdeg) (not_le.mpr hβ)
    · rfl

/-- The abelian degree filtration is monotone in `m : ℤ`. -/
theorem abelianFiltration_mono : Monotone (abelianFiltration (E := E) A hAB bA) :=
  fun _ _ hle ↦ Submodule.map_mono (Finsupp.supported_mono fun _ h ↦ h.trans hle)

/-- Every graded piece lies in the corresponding filtration step. -/
theorem abelianGrade_le_abelianFiltration (m : ℤ) :
    abelianGrade (E := E) A hAB bA m ≤ abelianFiltration (E := E) A hAB bA m :=
  Submodule.map_mono (Finsupp.supported_mono fun _ h ↦ le_of_eq h)

@[simp]
theorem abelianGrade_zero_eq_range_of :
    abelianGrade (E := E) A hAB bA 0 = LinearMap.range (of R B E).toLinearMap := by
  classical
  ext w
  rw [mem_abelianGrade_iff]
  constructor
  · intro hw
    refine ⟨(finsuppEquiv A hAB bA).symm w 0, (finsuppEquiv A hAB bA).symm.injective ?_⟩
    rw [LieModuleHom.coe_toLinearMap, finsuppEquiv_symm_of]
    ext α
    by_cases hα : α = 0
    · subst hα; simp
    · rw [Finsupp.single_apply, ite_eq_right hα]
      rcases Finsupp.support_nonempty_iff.mpr hα with ⟨i, hi⟩
      have hi_pos : 0 < α i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hpos : 0 < α.degree := lt_of_lt_of_le hi_pos
        (Finset.single_le_sum (f := fun j ↦ α j) (fun _ _ ↦ Nat.zero_le _) hi)
      exact (hw α (by omega)).symm
  · rintro ⟨e, rfl⟩ α hα
    rw [LieModuleHom.coe_toLinearMap, finsuppEquiv_symm_of, Finsupp.single_apply]
    have hne : α ≠ 0 := by rintro rfl; exact hα (by simp)
    exact ite_eq_right hne

@[simp]
theorem abelianFiltration_zero_eq_range_of :
    abelianFiltration (E := E) A hAB bA 0 = LinearMap.range (of R B E).toLinearMap := by
  have heq : {α : ι →₀ ℕ | (α.degree : ℤ) ≤ 0} = {α : ι →₀ ℕ | (α.degree : ℤ) = 0} := by
    ext α; simp only [Set.mem_ofPred_eq]; omega
  rw [abelianFiltration_def, heq, ← abelianGrade_def, abelianGrade_zero_eq_range_of]

/-- Advancing the abelian filtration by `1` adjoins the next graded piece. -/
theorem abelianFiltration_add_one_eq_sup (m : ℤ) :
    abelianFiltration (E := E) A hAB bA (m + 1) =
      abelianFiltration (E := E) A hAB bA m ⊔ abelianGrade (E := E) A hAB bA (m + 1) := by
  have hunion : {α : ι →₀ ℕ | (α.degree : ℤ) ≤ m + 1} =
      {α : ι →₀ ℕ | (α.degree : ℤ) ≤ m} ∪ {α : ι →₀ ℕ | (α.degree : ℤ) = m + 1} := by
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  rw [abelianFiltration_def, abelianFiltration_def, abelianGrade_def, hunion,
    Finsupp.supported_union, Submodule.map_sup]

/-- Each graded piece of degree `m + 1` is disjoint from filtration step `m`. -/
theorem disjoint_abelianFiltration_abelianGrade (m : ℤ) :
    Disjoint (abelianFiltration (E := E) A hAB bA m)
      (abelianGrade (E := E) A hAB bA (m + 1)) := by
  rw [Submodule.disjoint_def]
  intro w hw₁ hw₂
  rw [mem_abelianFiltration_iff] at hw₁
  rw [mem_abelianGrade_iff] at hw₂
  apply (finsuppEquiv A hAB bA).symm.injective
  rw [map_zero]
  ext α
  by_cases h : (α.degree : ℤ) = m + 1
  · exact hw₁ α (by omega)
  · exact hw₂ α h

/-- Acting by a basis vector `bA i` shifts `abelianGrade` degree by `1`. -/
theorem lie_basis_mem_abelianGrade_add_one (i : ι) (m : ℤ) {w : Induced R B E}
    (hw : w ∈ abelianGrade A hAB bA m) : ⁅(bA i : L), w⁆ ∈ abelianGrade A hAB bA (m + 1) := by
  classical
  rw [abelianGrade_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, e, hdeg, rfl⟩ := hx
    rw [lie_finsuppEquiv_single, mem_abelianGrade_iff]
    intro β hβ
    rw [LinearEquiv.symm_apply_apply, Finsupp.single_apply]
    split_ifs with h
    · exfalso; apply hβ; rw [h, map_add, Finsupp.degree_single]; omega
    · rfl
  | zero => simp
  | add _ _ _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

/-- Acting by a basis vector `bA i` shifts `abelianFiltration` degree by at most `1`. -/
theorem lie_basis_mem_abelianFiltration_add_one (i : ι) (m : ℤ) {w : Induced R B E}
    (hw : w ∈ abelianFiltration A hAB bA m) :
    ⁅(bA i : L), w⁆ ∈ abelianFiltration A hAB bA (m + 1) := by
  classical
  rw [abelianFiltration_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, e, hdeg, rfl⟩ := hx
    rw [lie_finsuppEquiv_single, mem_abelianFiltration_iff]
    intro β hβ
    rw [LinearEquiv.symm_apply_apply, Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have hdeg' : ((α + Finsupp.single i 1).degree : ℤ) ≤ m + 1 := by
        rw [map_add, Finsupp.degree_single]; omega
      exact (not_le.mpr hβ) (h ▸ hdeg')
    · rfl
  | zero => simp
  | add _ _ _ _ hx hy => rw [lie_add]; exact add_mem hx hy
  | smul r _ _ hx => rw [lie_smul]; exact Submodule.smul_mem _ r hx

/-- For an abelian free complement `A` with basis `bA`, the abelian degree filtration agrees with
the general relative PBW filtration. -/
theorem abelianFiltration_eq_pbwFiltration [Module.Free R A] (m : ℤ) :
    abelianFiltration (E := E) A hAB bA m = pbwFiltration (E := E) A hAB m := by
  by_cases hm : m < 0
  · rw [abelianFiltration_of_neg A hAB bA hm, pbwFiltration_of_neg A hAB hm]
  · have hm0 : 0 ≤ m := not_lt.mp hm
    have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
    have hbasis_eq : ∀ α : ι →₀ ℕ, bA.pbwBasis α = basisMonomials R A bA α := fun α ↦ by
      rw [Module.Basis.pbwBasis_eq_prod_pow, basisMonomials_apply, Finsupp.prod,
        ← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
      rfl
    apply le_antisymm
    · rw [abelianFiltration_eq_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨α, e, hdeg, rfl⟩
      rw [SetLike.mem_coe, finsuppEquiv_single, ← pbwEquiv_tmul A hAB]
      have hmem : basisMonomials R A bA α ∈
          TauCeti.UniversalEnvelopingAlgebra.pbwFiltration R A m.toNat := by
        rw [← hbasis_eq α, ← bA.span_image_pbwBasis_eq_pbwFiltration m.toNat]
        exact Submodule.subset_span ⟨α, show α.degree ≤ m.toNat by omega, rfl⟩
      exact pbwEquiv_tmul_mem_pbwFiltration A hAB hm0 hmem e
    · rw [pbwFiltration_def, ite_eq_right hm, Submodule.map_le_iff_le_comap]
      rintro _ ⟨t, rfl⟩
      induction t using TensorProduct.inductionOn with
      | tmul u e =>
        rcases u with ⟨u, hu⟩
        change pbwEquiv A hAB (u ⊗ₜ[R] e) ∈ abelianFiltration A hAB bA m
        rw [← bA.span_image_pbwBasis_eq_pbwFiltration] at hu
        induction hu using Submodule.span_induction with
        | mem a ha =>
          obtain ⟨α, hα, rfl⟩ := ha
          rw [hbasis_eq α, pbwEquiv_tmul, ← finsuppEquiv_single A hAB bA, abelianFiltration_eq_span]
          have hα' : (α.degree : ℤ) ≤ m := by
            have hle : α.degree ≤ m.toNat := hα
            omega
          exact Submodule.subset_span ⟨α, e, hα', rfl⟩
        | zero => simp
        | add _ _ _ _ ha₁ ha₂ => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha₁ ha₂
        | smul r _ _ ha =>
          rw [← TensorProduct.smul_tmul', map_smul]; exact Submodule.smul_mem _ r ha
      | add _ _ ih₁ ih₂ =>
        simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, map_add] at ih₁ ih₂ ⊢
        exact add_mem ih₁ ih₂

end AbelianComplement

end Induced

end Definition

/-! ### One-dimensional Lie character module -/

section CharModule

variable (R : Type u) (L : Type v) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- **The one-dimensional Lie character module** attached to `χ : LieAlgebra.LieCharacter R L`:
a nominal one-field copy of `R` equipped with the Lie action `⁅b, toChar χ r⁆ = toChar χ (χ b * r)`.
Using a nominal structure prevents any typeclass diamond with the scalar ring `R`. -/
structure CharModule (χ : LieAlgebra.LieCharacter R L) where
  /-- View a scalar `r : R` as an element of `CharModule R L χ`. -/
  toChar (χ) ::
  /-- Extract the underlying scalar from an element of `CharModule R L χ`. -/
  ofChar : R

namespace CharModule

variable {R L} (χ : LieAlgebra.LieCharacter R L)

/-- The underlying type equivalence `CharModule R L χ ≃ R`. -/
protected def equiv : CharModule R L χ ≃ R where
  toFun := ofChar
  invFun := toChar χ
  left_inv _ := rfl
  right_inv _ := rfl

/-- `CharModule R L χ` is nontrivial whenever `R` is nontrivial. -/
instance [Nontrivial R] : Nontrivial (CharModule R L χ) := (CharModule.equiv χ).nontrivial

/-- The additive commutative group structure on `CharModule R L χ` transported from `R`. -/
instance : AddCommGroup (CharModule R L χ) := (CharModule.equiv χ).addCommGroup

/-- The additive equivalence `CharModule R L χ ≃+ R`. -/
protected def addEquiv : CharModule R L χ ≃+ R where
  __ := CharModule.equiv χ
  map_add' _ _ := rfl

/-- The `R`-module structure on `CharModule R L χ` transported from `R`. -/
instance : Module R (CharModule R L χ) := (CharModule.addEquiv χ).module R

/-- **The underlying `R`-linear equivalence** `CharModule R L χ ≃ₗ[R] R`. -/
protected def linearEquiv : CharModule R L χ ≃ₗ[R] R where
  __ := CharModule.addEquiv χ
  map_smul' _ _ := rfl

/-- `CharModule R L χ` is free of rank one over `R`. -/
instance : Module.Free R (CharModule R L χ) := Module.Free.of_equiv (CharModule.linearEquiv χ).symm

/-- `CharModule R L χ` is finite over `R`. -/
instance : Module.Finite R (CharModule R L χ) := Module.Finite.equiv (CharModule.linearEquiv χ).symm

variable {χ} in
/-- `ofChar` is injective. -/
theorem ofChar_injective : Function.Injective (ofChar : CharModule R L χ → R) :=
  (CharModule.equiv χ).injective

@[simp]
theorem ofChar_toChar (r : R) : ofChar (toChar χ r) = r := (rfl)

@[simp]
theorem toChar_ofChar (x : CharModule R L χ) : toChar χ (ofChar x) = x := (rfl)

@[simp]
theorem coe_linearEquiv : ⇑(CharModule.linearEquiv χ) = ofChar := (rfl)

@[simp]
theorem coe_linearEquiv_symm : ⇑(CharModule.linearEquiv χ).symm = toChar χ := (rfl)

@[simp]
theorem ofChar_zero : ofChar (0 : CharModule R L χ) = 0 := (rfl)

@[simp]
theorem ofChar_add (x y : CharModule R L χ) : ofChar (x + y) = ofChar x + ofChar y := (rfl)

@[simp]
theorem ofChar_neg (x : CharModule R L χ) : ofChar (-x) = -ofChar x := (rfl)

@[simp]
theorem ofChar_sub (x y : CharModule R L χ) : ofChar (x - y) = ofChar x - ofChar y := (rfl)

@[simp]
theorem ofChar_smul (r : R) (x : CharModule R L χ) : ofChar (r • x) = r * ofChar x := (rfl)

/-- The `L`-Lie-ring-module structure on `CharModule R L χ` defined by `⁅b, x⁆ = χ b • x`. -/
instance : LieRingModule L (CharModule R L χ) where
  bracket b x := toChar χ (χ b * ofChar x)
  add_lie _ _ _ := ofChar_injective <| by simp only [ofChar_add, map_add, add_mul]
  lie_add _ _ _ := ofChar_injective <| by simp only [ofChar_add, mul_add]
  leibniz_lie _ _ _ := ofChar_injective <| by
    simp only [ofChar_add, LieAlgebra.lieCharacter_apply_lie, zero_mul, zero_add]; ring

@[simp]
theorem ofChar_lie (b : L) (x : CharModule R L χ) : ofChar ⁅b, x⁆ = χ b * ofChar x := (rfl)

@[simp]
theorem lie_toChar (b : L) (r : R) : ⁅b, toChar χ r⁆ = toChar χ (χ b * r) := (rfl)

/-- The `L`-Lie-module structure on `CharModule R L χ`. -/
instance : LieModule R L (CharModule R L χ) where
  smul_lie _ _ _ := ofChar_injective <| by
    simp only [ofChar_lie, map_smul, smul_eq_mul, ofChar_smul]; ring
  lie_smul _ _ _ := ofChar_injective <| by simp only [ofChar_lie, ofChar_smul]; ring

/-- The canonical basis generator `toChar χ 1` of `CharModule R L χ`. -/
def gen : CharModule R L χ := toChar χ 1

/-- Defining formula for `CharModule.gen`. -/
theorem gen_def : gen χ = toChar χ 1 := (rfl)

@[simp]
theorem ofChar_gen : ofChar (gen χ) = 1 := (rfl)

@[simp]
theorem lie_gen (b : L) : ⁅b, gen χ⁆ = χ b • gen χ := ofChar_injective <| by simp

/-- Every element of `CharModule R L χ` is a scalar multiple of `gen χ`. -/
theorem toChar_eq_smul_gen (r : R) : toChar χ r = r • gen χ := ofChar_injective <| by simp

/-- Over a nontrivial ring, `CharModule.gen χ` is nonzero. -/
theorem gen_ne_zero [Nontrivial R] : gen χ ≠ 0 := fun h ↦
  (one_ne_zero : (1 : R) ≠ 0) (by simpa using congrArg ofChar h)

/-- The enveloping-algebra representation on `CharModule R L χ` acts via the algebra lift of `χ`. -/
theorem representation_toChar (v : UniversalEnvelopingAlgebra R L) (r : R) :
    let _ : LieRing R := LieRing.ofAssociativeRing
    representation R L (CharModule R L χ) v (toChar χ r) =
      toChar χ (UniversalEnvelopingAlgebra.lift R χ v * r) := by
  let _ : LieRing R := LieRing.ofAssociativeRing
  induction v using induction_ι R L generalizing r with
  | ι b => rw [representation_ι_apply, lie_toChar, UniversalEnvelopingAlgebra.lift_ι_apply]
  | algebraMap c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact ofChar_injective <| by simp [Module.algebraMap_end_apply]
  | add _ _ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, ih₁, ih₂, map_add, add_mul]
    exact ofChar_injective <| by simp
  | mul _ _ ih₁ ih₂ =>
    rw [map_mul, mul_apply_eq_comp, ih₂, ih₁, map_mul, mul_assoc]

/-- Over a field, every one-dimensional character module is irreducible. -/
theorem isIrreducible_of_field {K : Type u} {L' : Type v} [Field K] [LieRing L']
    [LieAlgebra K L'] (χ' : LieAlgebra.LieCharacter K L') :
    LieModule.IsIrreducible K L' (CharModule K L' χ') := by
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  have hne : ∃ x : CharModule K L' χ', x ∈ N ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hN (eq_bot_iff.mpr fun x hx ↦ by simpa using h x hx)
  obtain ⟨x, hxN, hx0⟩ := hne
  have hox : ofChar x ≠ 0 := fun h ↦ hx0 (ofChar_injective (by simpa using h))
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hsmul : (ofChar y * (ofChar x)⁻¹) • x = y := ofChar_injective <| by
    simp [mul_assoc, inv_mul_cancel₀ hox]
  rw [← hsmul]
  exact N.smul_mem _ hxN

end CharModule

end CharModule

/-! ### Relative PBW equivalence for modules induced from a character -/

section InducedChar

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]
variable {B : LieSubalgebra R L} (A : LieSubalgebra R L)
  (hAB : IsCompl (A : Submodule R L) (B : Submodule R L))
  [Module.Free R A] [Module.Free R B] (χ : LieAlgebra.LieCharacter R B)

namespace Induced

/-- **Relative PBW equivalence for a character-induced module**: `Induced R B (CharModule R B χ)`
is canonically `R`-linearly isomorphic to `U(A)`. -/
noncomputable def charPbwEquiv :
    UniversalEnvelopingAlgebra R A ≃ₗ[R] Induced R B (CharModule R B χ) :=
  (TensorProduct.rid R (UniversalEnvelopingAlgebra R A)).symm.trans <|
    (LinearEquiv.lTensor (UniversalEnvelopingAlgebra R A)
      (CharModule.linearEquiv χ).symm).trans (pbwEquiv A hAB)

@[simp]
theorem charPbwEquiv_apply (a : UniversalEnvelopingAlgebra R A) :
    charPbwEquiv A hAB χ a = map R A.incl a • of R B (CharModule R B χ) (CharModule.gen χ) := by
  simp [charPbwEquiv, CharModule.gen_def]

/-- `charPbwEquiv` sends `1` to `of (CharModule.gen χ)`. -/
theorem charPbwEquiv_one :
    charPbwEquiv A hAB χ 1 = of R B (CharModule R B χ) (CharModule.gen χ) := by simp

@[simp]
theorem charPbwEquiv_symm_of (x : CharModule R B χ) :
    (charPbwEquiv A hAB χ).symm (of R B (CharModule R B χ) x) =
      algebraMap R (UniversalEnvelopingAlgebra R A) (CharModule.ofChar x) := by
  apply (charPbwEquiv A hAB χ).injective
  rw [LinearEquiv.apply_symm_apply, charPbwEquiv_apply, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul, ← map_smul,
    ← CharModule.toChar_eq_smul_gen, CharModule.toChar_ofChar]

/-- The inverse of `charPbwEquiv` sends `of (CharModule.gen χ)` to `1`. -/
theorem charPbwEquiv_symm_of_gen :
    (charPbwEquiv A hAB χ).symm (of R B (CharModule R B χ) (CharModule.gen χ)) = 1 := by simp

/-- Action of `a : A` on `charPbwEquiv A hAB χ u` is left multiplication by `ι R a` in `U(A)`. -/
theorem lie_charPbwEquiv_of_mem_left (a : A) (u : UniversalEnvelopingAlgebra R A) :
    ⁅(a : L), charPbwEquiv A hAB χ u⁆ =
      charPbwEquiv A hAB χ (UniversalEnvelopingAlgebra.ι R a * u) := by
  rw [charPbwEquiv_apply, charPbwEquiv_apply, ← pbwEquiv_tmul A hAB, ← pbwEquiv_tmul A hAB,
    lie_pbwEquiv_tmul_of_mem_left]

include A hAB in
/-- Over a nontrivial ring, `of (CharModule.gen χ)` is nonzero. -/
theorem of_gen_ne_zero [Nontrivial R] :
    of R B (CharModule R B χ) (CharModule.gen χ) ≠ 0 := fun h ↦
  CharModule.gen_ne_zero χ (of_injective_of_isCompl A hAB (by simpa using h))

end Induced

end InducedChar

/-! ### Non-vacuity witnesses on nontrivial carriers -/

section Witnesses

namespace Induced

private abbrev Sl2Q := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ

private def sl2LowerSubalgebra : LieSubalgebra ℚ Sl2Q where
  carrier := {x | x.val 0 0 = 0 ∧ x.val 0 1 = 0 ∧ x.val 1 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], by simp [hx.2.2, hy.2.2]⟩
  smul_mem' _ {x} hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩
  lie_mem' {x y} hx hy := by
    refine ⟨?_, ?_, ?_⟩
    · change (x.val * y.val - y.val * x.val) 0 0 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hy.1, hy.2.1]
    · change (x.val * y.val - y.val * x.val) 0 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
    · change (x.val * y.val - y.val * x.val) 1 1 = 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx.2.1, hx.2.2, hy.2.1, hy.2.2]

private def sl2BorelSubalgebra : LieSubalgebra ℚ Sl2Q where
  carrier := {x | x.val 1 0 = 0}
  zero_mem' := rfl
  add_mem' {x y} hx hy := by
    change x.val 1 0 + y.val 1 0 = 0
    rw [Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy, add_zero]
  smul_mem' c {x} hx := by
    change c * x.val 1 0 = 0; rw [Set.mem_ofPred_eq.mp hx, mul_zero]
  lie_mem' {x y} hx hy := by
    change (x.val * y.val - y.val * x.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Set.mem_ofPred_eq.mp hx, Set.mem_ofPred_eq.mp hy]

private theorem sl2Lower_isLieAbelian : IsLieAbelian sl2LowerSubalgebra := by
  refine ⟨fun x y ↦ Subtype.ext (Subtype.ext ?_)⟩
  ext i j
  change (x.val.val * y.val.val - y.val.val * x.val.val) i j = 0
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, x.property.1, x.property.2.1, x.property.2.2,
      y.property.1, y.property.2.1, y.property.2.2]

private theorem sl2Lower_isCompl_borel :
    IsCompl (sl2LowerSubalgebra : Submodule ℚ Sl2Q) (sl2BorelSubalgebra : Submodule ℚ Sl2Q) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x ⟨hxA, hxB⟩
    rw [Submodule.mem_bot]
    refine Subtype.ext ?_; ext i j
    fin_cases i <;> fin_cases j
    · exact hxA.1
    · exact hxA.2.1
    · exact hxB
    · exact hxA.2.2
  · rw [eq_top_iff]
    intro x _
    let aMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 (x.val 1 0)
    have haSl : aMat ∈ Sl2Q := by
      change aMat.trace = 0
      simp [aMat, Matrix.trace]
    let a : Sl2Q := ⟨aMat, haSl⟩
    have haA : a ∈ sl2LowerSubalgebra := ⟨by simp [a, aMat], by simp [a, aMat], by simp [a, aMat]⟩
    have hbB : x - a ∈ sl2BorelSubalgebra := by change x.val 1 0 - aMat 1 0 = 0; simp [aMat]
    rw [show x = a + (x - a) from (add_sub_cancel a x).symm]
    exact Submodule.add_mem_sup haA hbB

private noncomputable def sl2LowerBasis : Module.Basis (Fin 1) ℚ sl2LowerSubalgebra := by
  let fMat : Matrix (Fin 2) (Fin 2) ℚ := Matrix.single 1 0 1
  have hfSl : fMat ∈ Sl2Q := by
    change fMat.trace = 0
    simp [fMat, Matrix.trace]
  let f : sl2LowerSubalgebra :=
    ⟨⟨fMat, hfSl⟩, by simp [fMat], by simp [fMat], by simp [fMat]⟩
  refine Module.Basis.ofEquivFun
    { toFun := fun x _ ↦ x.val.val 1 0
      map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl
      invFun := fun v ↦ v 0 • f
      left_inv := fun x ↦ by
        refine Subtype.ext (Subtype.ext ?_); ext i j
        fin_cases i <;> fin_cases j <;> simp [f, fMat, x.property.1, x.property.2.1, x.property.2.2]
      right_inv := fun v ↦ by ext i; fin_cases i; simp [f, fMat] }

private def sl2BorelChar : LieAlgebra.LieCharacter ℚ sl2BorelSubalgebra :=
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  { toFun := fun x ↦ x.val.val 0 0
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    map_lie' := fun {x y} ↦ by
      have hx : x.val.val 1 0 = 0 := x.property
      have hy : y.val.val 1 0 = 0 := y.property
      change (x.val.val * y.val.val - y.val.val * x.val.val) 0 0 =
        x.val.val 0 0 * y.val.val 0 0 - y.val.val 0 0 * x.val.val 0 0
      simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy] }

/-- **Non-vacuity witness** on the Verma module of `sl₂(ℚ)` induced from a nonzero Borel character,
exhibiting simultaneous positive and negative filtration membership on a nontrivial non-abelian
Lie algebra over `ℚ`. -/
theorem exists_nontrivial_induced_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
      (A B : LieSubalgebra ℚ L) (hAB : IsCompl (A : Submodule ℚ L) (B : Submodule ℚ L))
      (_ : IsLieAbelian A) (_ : Module.Free ℚ A) (_ : Module.Free ℚ B)
      (bA : Module.Basis (Fin 1) ℚ A) (χ : LieAlgebra.LieCharacter ℚ B)
      (w₀ w₁ : Induced ℚ B (CharModule ℚ B χ)),
      w₀ ≠ 0 ∧ w₁ ≠ 0 ∧
      w₀ ∈ abelianFiltration A hAB bA 0 ∧
      w₁ ∈ abelianGrade A hAB bA 1 ∧
      w₁ ∉ abelianFiltration A hAB bA 0 ∧
      LieModule.IsIrreducible ℚ B (CharModule ℚ B χ) := by
  have : IsLieAbelian sl2LowerSubalgebra := sl2Lower_isLieAbelian
  let w₀ : Induced ℚ sl2BorelSubalgebra (CharModule ℚ sl2BorelSubalgebra sl2BorelChar) :=
    of ℚ sl2BorelSubalgebra (CharModule ℚ sl2BorelSubalgebra sl2BorelChar)
      (CharModule.gen sl2BorelChar)
  let w₁ : Induced ℚ sl2BorelSubalgebra (CharModule ℚ sl2BorelSubalgebra sl2BorelChar) :=
    ⁅(sl2LowerBasis 0 : Sl2Q), w₀⁆
  have hw₀_ne : w₀ ≠ 0 := of_gen_ne_zero sl2LowerSubalgebra sl2Lower_isCompl_borel sl2BorelChar
  have hw₀_mem :
      w₀ ∈ abelianFiltration sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis 0 := by
    rw [abelianFiltration_zero_eq_range_of]; exact ⟨CharModule.gen sl2BorelChar, rfl⟩
  have hw₁_eq : w₁ = finsuppEquiv sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis
      (Finsupp.single (Finsupp.single 0 1) (CharModule.gen sl2BorelChar)) := by
    dsimp only [w₁, w₀]
    rw [← finsuppEquiv_single_zero sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis,
      lie_finsuppEquiv_single, zero_add]
  have hw₁_ne : w₁ ≠ 0 := fun h ↦ by
    rw [hw₁_eq] at h
    have h0 := (finsuppEquiv sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis).injective
      (h.trans (map_zero _).symm)
    have h1 := congrFun (congrArg DFunLike.coe h0) (Finsupp.single 0 1)
    simp only [Finsupp.single_eq_same, zero_apply] at h1
    exact CharModule.gen_ne_zero sl2BorelChar h1
  have hw₁_grade : w₁ ∈ abelianGrade sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis 1 := by
    rw [hw₁_eq, abelianGrade_eq_span]
    exact Submodule.subset_span ⟨Finsupp.single 0 1, CharModule.gen sl2BorelChar, by simp, rfl⟩
  have hw₁_not_filt0 :
      w₁ ∉ abelianFiltration sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis 0 := fun h ↦
    hw₁_ne <| Submodule.disjoint_def.mp
      (disjoint_abelianFiltration_abelianGrade (E := CharModule ℚ sl2BorelSubalgebra sl2BorelChar)
        sl2LowerSubalgebra sl2Lower_isCompl_borel sl2LowerBasis 0)
      w₁ h (by simpa using hw₁_grade)
  exact ⟨Sl2Q, inferInstance, inferInstance, sl2LowerSubalgebra, sl2BorelSubalgebra,
    sl2Lower_isCompl_borel, sl2Lower_isLieAbelian, inferInstance, inferInstance, sl2LowerBasis,
    sl2BorelChar, w₀, w₁, hw₀_ne, hw₁_ne, hw₀_mem, hw₁_grade, hw₁_not_filt0,
    CharModule.isIrreducible_of_field sl2BorelChar⟩

/-- **Non-vacuity witness for Frobenius surjectivity onto an irreducible module** over `sl₂(ℚ)`. -/
theorem exists_surjective_lift_witness :
    ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℚ L)
      (B : LieSubalgebra ℚ L) (χ : LieAlgebra.LieCharacter ℚ L)
      (E : Type) (_ : AddCommGroup E) (_ : Module ℚ E)
      (_ : LieRingModule B E) (_ : LieModule ℚ B E)
      (f : E →ₗ⁅ℚ,B⁆ CharModule ℚ L χ),
      LieModule.IsIrreducible ℚ L (CharModule ℚ L χ) ∧ f ≠ 0 ∧ Function.Surjective (lift f) := by
  let _ : LieRing ℚ := LieRing.ofAssociativeRing
  let χ : LieAlgebra.LieCharacter ℚ Sl2Q := 0
  let f : CharModule ℚ Sl2Q χ →ₗ⁅ℚ,sl2BorelSubalgebra⁆ CharModule ℚ Sl2Q χ :=
    (LieModuleHom.id : CharModule ℚ Sl2Q χ →ₗ⁅ℚ,Sl2Q⁆ CharModule ℚ Sl2Q χ).restrictLie
      sl2BorelSubalgebra
  have hf : f ≠ 0 := fun h0 ↦ CharModule.gen_ne_zero χ
    (congrArg (fun g : CharModule ℚ Sl2Q χ →ₗ⁅ℚ,sl2BorelSubalgebra⁆ CharModule ℚ Sl2Q χ ↦
      g (CharModule.gen χ)) h0)
  have : LieModule.IsIrreducible ℚ Sl2Q (CharModule ℚ Sl2Q χ) :=
    CharModule.isIrreducible_of_field χ
  exact ⟨Sl2Q, inferInstance, inferInstance, sl2BorelSubalgebra, χ,
    CharModule ℚ Sl2Q χ, inferInstance, inferInstance, inferInstance, inferInstance,
    f, inferInstance, hf, surjective_lift_of_isIrreducible f hf⟩

end Induced

end Witnesses

end LieModule
