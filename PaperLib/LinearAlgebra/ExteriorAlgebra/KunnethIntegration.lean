module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
public import Mathlib.RingTheory.Trace.Defs

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Top-Degree Integration, Künneth Fiber Integration, and Lie-Algebra-Valued Exterior Brackets

Given a commutative ring `R`, `R`-modules `M` and `N`, and an `R`-Lie algebra `L`, this module
develops degree-trace pairs and the alternating exterior Euler characteristic, top-degree volume
integration along finite linearly ordered bases together with determinant scaling and Poincaré
unimodularity, Künneth fiber integration across `ExteriorAlgebra.prodEquivTensor` together with
push-pull projection and tuple translation/difference formulas, and the graded Lie superalgebra
bracket on `ExteriorAlgebra R M ⊗[R] L`:

1. **Degree-trace pairs and alternating exterior Euler characteristic**:
   - `LinearMap.IsDegreeTracePair`, `LinearMap.IsDegreeTracePair.nsmul_eq_zero_of_mem_ker`,
     `LinearMap.IsDegreeTracePair.ker_nsmul_eq_zero`,
     `LinearMap.IsDegreeTracePair.injective_of_nsmul_eq_zero`,
     `LinearMap.IsDegreeTracePair.comp`, `LinearMap.IsDegreeTracePair.comp_mul_comm`,
     `LinearMap.isDegreeTracePair_algebraMap_trace`, and
     `ExteriorAlgebra.alternating_sum_finrank_exteriorPower`.
2. **Top-degree integration, determinant scaling, and Poincaré unimodularity**:
   - `Module.Basis.topIntegral`, `Module.Basis.topIntegral_basis_univ`,
     `Module.Basis.topIntegral_eq_zero_of_mem_exteriorPower_ne`, `Module.Basis.topIntegral_map`,
     `Module.Basis.topIntegral_basis_mul_compl_sq`, and
     `Module.Basis.topIntegral_basis_mul_eq_zero_of_ne_compl`.
3. **Künneth fiber integration and tuple translation/difference formulas**:
   - `ExteriorAlgebra.gradedFiberIntegral`, `ExteriorAlgebra.prodFiberIntegral`,
     `ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr`, `ExteriorAlgebra.firstCoordIncl`,
     `ExteriorAlgebra.zeroSumDiffIncl`, `ExteriorAlgebra.sumTailEquiv`,
     `ExteriorAlgebra.prodFiberIntegral_map_sumTailEquiv_mul`, and
     `ExteriorAlgebra.prodFiberIntegral_topIntegral_map_sumTailEquiv_eq_zero_of_lt`.
4. **Lie-algebra-valued exterior forms and graded Lie superalgebra identities**:
   - `ExteriorAlgebra.lieHomogeneousSubmodule`, `ExteriorAlgebra.lieBracket`,
     `ExteriorAlgebra.lieBracket_mem_lieHomogeneousSubmodule`,
     `ExteriorAlgebra.lieBracket_comm_of_mem_lieHomogeneousSubmodule`,
     `ExteriorAlgebra.two_nsmul_lieBracket_self_eq_zero_of_even`,
     `ExteriorAlgebra.lieBracket_self_eq_zero_of_even`, `ExteriorAlgebra.lieBracket_super_jacobi`,
     `ExteriorAlgebra.lieBracket_sum_ι_tmul_self`,
     `ExteriorAlgebra.lieBracket_eq_zero_of_isLieAbelian`, `ExteriorAlgebra.sl2MaurerCartanForm`,
     `ExteriorAlgebra.lieBracket_sl2MaurerCartanForm_self_ne_zero`, and
     `ExteriorAlgebra.lieBracket_sl2MaurerCartanForm_int_ne_zero`.

## Main declarations

- `LinearMap.IsDegreeTracePair`, `LinearMap.IsDegreeTracePair.nsmul_eq_zero_of_mem_ker`,
  `LinearMap.IsDegreeTracePair.ker_nsmul_eq_zero`,
  `LinearMap.IsDegreeTracePair.injective_of_nsmul_eq_zero`,
  `LinearMap.IsDegreeTracePair.comp`, `LinearMap.isDegreeTracePair_algebraMap_trace`,
  `LinearMap.exists_isDegreeTracePair_fin_two`
- `ExteriorAlgebra.alternating_sum_finrank_exteriorPower`
- `Module.Basis.topIntegral`, `Module.Basis.topIntegral_basis_univ`,
  `Module.Basis.topIntegral_eq_zero_of_mem_exteriorPower_ne`, `Module.Basis.topIntegral_map`,
  `Module.Basis.topIntegral_basis_mul_compl_sq`,
  `Module.Basis.topIntegral_basis_mul_eq_zero_of_ne_compl`,
  `Module.Basis.topIntegral_basis_mul_ne_zero_iff`
- `ExteriorAlgebra.gradedFiberIntegral`, `ExteriorAlgebra.prodFiberIntegral`,
  `ExteriorAlgebra.prodFiberIntegral_map_inl_mul_map_inr`,
  `ExteriorAlgebra.firstCoordIncl`, `ExteriorAlgebra.zeroSumDiffIncl`,
  `ExteriorAlgebra.sumTailEquiv`, `ExteriorAlgebra.prodFiberIntegral_map_sumTailEquiv_mul`,
  `ExteriorAlgebra.prodFiberIntegral_topIntegral_map_sumTailEquiv_eq_zero_of_lt`
- `ExteriorAlgebra.lieHomogeneousSubmodule`, `ExteriorAlgebra.lieBracket`,
  `ExteriorAlgebra.lieBracket_mem_lieHomogeneousSubmodule`,
  `ExteriorAlgebra.lieBracket_comm_of_mem_lieHomogeneousSubmodule`,
  `ExteriorAlgebra.two_nsmul_lieBracket_self_eq_zero_of_even`,
  `ExteriorAlgebra.lieBracket_self_eq_zero_of_even`, `ExteriorAlgebra.lieBracket_super_jacobi`,
  `ExteriorAlgebra.lieBracket_sum_ι_tmul_self`,
  `ExteriorAlgebra.lieBracket_eq_zero_of_isLieAbelian`, `ExteriorAlgebra.sl2MaurerCartanForm`,
  `ExteriorAlgebra.lieBracket_sl2MaurerCartanForm_self_ne_zero`,
  `ExteriorAlgebra.lieBracket_sl2MaurerCartanForm_int_ne_zero`
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Degree-Trace Pairs and Alternating Exterior Euler Characteristic -/

namespace LinearMap

section Semiring

variable {R M N P : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]

/-- A pair of `R`-linear maps `f : M →ₗ[R] N` and `tr : N →ₗ[R] M` is a **degree-`d` trace pair**
(`d : ℕ`) if `tr (f x) = d • x` for every `x : M`. -/
def IsDegreeTracePair (f : M →ₗ[R] N) (tr : N →ₗ[R] M) (d : ℕ) : Prop :=
  ∀ x : M, tr (f x) = d • x

/-- Characterization of `LinearMap.IsDegreeTracePair f tr d` by pointwise evaluation. -/
@[grind =]
theorem isDegreeTracePair_iff {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ} :
    IsDegreeTracePair f tr d ↔ ∀ x : M, tr (f x) = d • x := Iff.rfl

/-- `IsDegreeTracePair f tr d` holds if and only if the composite `tr ∘ₗ f` equals `d • id`. -/
theorem isDegreeTracePair_iff_comp_eq {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ} :
    IsDegreeTracePair f tr d ↔ tr ∘ₗ f = d • LinearMap.id := by
  rw [isDegreeTracePair_iff, LinearMap.ext_iff]; rfl

/-- Pointwise evaluation for a degree-`d` trace pair `(f, tr)`. -/
theorem IsDegreeTracePair.apply {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ}
    (h : IsDegreeTracePair f tr d) (x : M) : tr (f x) = d • x := h x

/-- `(id, id)` is a degree-`1` trace pair on any `R`-module `M`. -/
theorem IsDegreeTracePair.id :
    IsDegreeTracePair (LinearMap.id : M →ₗ[R] M) LinearMap.id 1 := fun _ ↦ by simp

/-- `(f, 0)` is a degree-`0` trace pair for any `R`-linear map `f : M →ₗ[R] N`. -/
theorem IsDegreeTracePair.zero_right (f : M →ₗ[R] N) :
    IsDegreeTracePair f 0 0 := fun _ ↦ by simp

/-- If `(f, tr)` is a degree-`d` trace pair, every element of `LinearMap.ker f` is annihilated by
multiplication by `d`. -/
theorem IsDegreeTracePair.nsmul_eq_zero_of_mem_ker {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ}
    (h : IsDegreeTracePair f tr d) {x : M} (hx : x ∈ LinearMap.ker f) : d • x = 0 := by
  rw [← h x, LinearMap.mem_ker.mp hx, map_zero]

/-- Kernel torsion annihilation for a degree-`d` trace pair: `d • x = 0` for all `x ∈ ker f`. -/
theorem IsDegreeTracePair.ker_nsmul_eq_zero {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ}
    (h : IsDegreeTracePair f tr d) : ∀ x ∈ LinearMap.ker f, d • x = 0 :=
  fun _ hx ↦ h.nsmul_eq_zero_of_mem_ker hx

/-- Degree-trace pairs compose by multiplying degrees: if `(f₁, tr₁)` has degree `d₁` and
`(f₂, tr₂)` has degree `d₂`, then `(f₂ ∘ₗ f₁, tr₁ ∘ₗ tr₂)` has degree `d₂ * d₁`. -/
theorem IsDegreeTracePair.comp {f₁ : M →ₗ[R] N} {tr₁ : N →ₗ[R] M}
    {f₂ : N →ₗ[R] P} {tr₂ : P →ₗ[R] N} {d₁ d₂ : ℕ}
    (h₁ : IsDegreeTracePair f₁ tr₁ d₁) (h₂ : IsDegreeTracePair f₂ tr₂ d₂) :
    IsDegreeTracePair (f₂ ∘ₗ f₁) (tr₁ ∘ₗ tr₂) (d₂ * d₁) := fun x ↦ by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂ (f₁ x), map_nsmul, h₁ x, ← mul_nsmul,
    Nat.mul_comm]

/-- Commuted-degree form of `IsDegreeTracePair.comp`: `(f₂ ∘ₗ f₁, tr₁ ∘ₗ tr₂)` has degree
`d₁ * d₂`. -/
theorem IsDegreeTracePair.comp_mul_comm {f₁ : M →ₗ[R] N} {tr₁ : N →ₗ[R] M}
    {f₂ : N →ₗ[R] P} {tr₂ : P →ₗ[R] N} {d₁ d₂ : ℕ}
    (h₁ : IsDegreeTracePair f₁ tr₁ d₁) (h₂ : IsDegreeTracePair f₂ tr₂ d₂) :
    IsDegreeTracePair (f₂ ∘ₗ f₁) (tr₁ ∘ₗ tr₂) (d₁ * d₂) :=
  Nat.mul_comm d₁ d₂ ▸ h₁.comp h₂

/-- Degree-trace pairs are preserved under conjugation by `R`-linear equivalences. -/
theorem IsDegreeTracePair.congr {M' N' : Type*} [AddCommMonoid M'] [AddCommMonoid N']
    [Module R M'] [Module R N'] (eM : M ≃ₗ[R] M') (eN : N ≃ₗ[R] N')
    {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ} (h : IsDegreeTracePair f tr d) :
    IsDegreeTracePair (eN.toLinearMap ∘ₗ f ∘ₗ eM.symm.toLinearMap)
      (eM.toLinearMap ∘ₗ tr ∘ₗ eN.symm.toLinearMap) d := fun x ↦ by
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, eN.symm_apply_apply, h (eM.symm x),
    map_nsmul, eM.apply_symm_apply]

end Semiring

section AddCommGroup

variable {R M N : Type*} [Semiring R] [AddCommGroup M] [AddCommMonoid N] [Module R M] [Module R N]

/-- If `(f, tr)` is a degree-`d` trace pair on an `R`-module `M` whose underlying additive group
has trivial `d`-torsion (`∀ x : M, d • x = 0 → x = 0`), then `f` is injective. -/
theorem IsDegreeTracePair.injective_of_nsmul_eq_zero {f : M →ₗ[R] N} {tr : N →ₗ[R] M} {d : ℕ}
    (h : IsDegreeTracePair f tr d) (htor : ∀ x : M, d • x = 0 → x = 0) :
    Function.Injective f := by
  intro x y hxy
  have hsub : (tr ∘ₗ f).toAddMonoidHom (x - y) = 0 := by
    rw [map_sub, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, LinearMap.comp_apply, hxy,
      sub_self]
  rw [LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, h (x - y)] at hsub
  exact sub_eq_zero.mp (htor (x - y) hsub)

end AddCommGroup

section AlgebraTrace

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Module.Free R S] [Module.Finite R S]

/-- For every finite free commutative `R`-algebra `S`, the unit map `Algebra.linearMap R S` and the
algebra trace `Algebra.trace R S` form a degree-`(Module.finrank R S)` trace pair. -/
theorem isDegreeTracePair_algebraMap_trace :
    IsDegreeTracePair (Algebra.linearMap R S) (Algebra.trace R S) (Module.finrank R S) := by
  intro x
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · classical
    let b := Module.Free.chooseBasis R S
    have : Finite (Module.Free.ChooseBasisIndex R S) := Module.Finite.finite_basis b
    cases nonempty_fintype (Module.Free.ChooseBasisIndex R S)
    rw [Algebra.linearMap_apply, Algebra.trace_algebraMap_of_basis b,
      Module.finrank_eq_card_basis b]

end AlgebraTrace

section Witnesses

variable (R : Type*) [Ring R] [Nontrivial R]

/-- Over any nontrivial ring `R`, the diagonal inclusion `R →ₗ[R] (Fin 2 → R)` and coordinate sum
`(Fin 2 → R) →ₗ[R] R` form a degree-`2` trace pair that is not a degree-`1` trace pair, providing
simultaneous positive and negative witnesses for `LinearMap.IsDegreeTracePair`. -/
theorem exists_isDegreeTracePair_fin_two :
    ∃ (f : R →ₗ[R] (Fin 2 → R)) (tr : (Fin 2 → R) →ₗ[R] R),
      IsDegreeTracePair f tr 2 ∧ ¬ IsDegreeTracePair f tr 1 := by
  refine ⟨LinearMap.pi (fun _ : Fin 2 ↦ LinearMap.id),
    LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 0 +
      LinearMap.proj (R := R) (φ := fun _ : Fin 2 ↦ R) 1,
    fun x ↦ ?_, fun h ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.id_apply,
      two_nsmul]
  · have hsub := congrArg (· - (1 : R)) (h 1)
    simp only [LinearMap.add_apply, LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.id_apply,
      one_nsmul, add_sub_cancel_right, sub_self] at hsub
    exact one_ne_zero hsub

end Witnesses

end LinearMap

namespace ExteriorAlgebra

section EulerCharacteristic

/-- **Alternating exterior Euler characteristic**: for any finite free module `M` over a nontrivial
commutative ring `R`, the alternating sum of the ranks of `⋀[R]^k M` for `0 ≤ k ≤ finrank R M`
equals `1` if `Module.finrank R M = 0` and `0` otherwise. -/
theorem alternating_sum_finrank_exteriorPower (R M : Type*) [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    ∑ k ∈ Finset.range (Module.finrank R M + 1),
        (-1 : ℤ) ^ k * (Module.finrank R (⋀[R]^k M) : ℤ) =
      if Module.finrank R M = 0 then 1 else 0 := by
  simp_rw [exteriorPower.finrank_eq R M]
  exact Int.alternating_sum_range_choose

end EulerCharacteristic

end ExteriorAlgebra

/-! ### 2. Top-Degree Integration, Determinant Scaling, and Poincaré Unimodularity -/

namespace Module.Basis

section TopIntegral

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [Fintype κ] [LinearOrder κ] (b : Module.Basis κ R M)

/-- The **top-degree integration functional** `∫_b : ExteriorAlgebra R M →ₗ[R] R` associated with a
finite linearly ordered basis `b : Module.Basis κ R M`, defined as the coordinate functional along
the top exterior basis element `b.ExteriorAlgebra Finset.univ`. -/
noncomputable def topIntegral : _root_.ExteriorAlgebra R M →ₗ[R] R :=
  b.ExteriorAlgebra.coord Finset.univ

/-- Definitional unfolding of `Module.Basis.topIntegral`. -/
theorem topIntegral_def : b.topIntegral = b.ExteriorAlgebra.coord Finset.univ := rfl

/-- Pointwise evaluation of `b.topIntegral` as the `Finset.univ`-coordinate of
`b.ExteriorAlgebra`. -/
theorem topIntegral_apply (ω : _root_.ExteriorAlgebra R M) :
    b.topIntegral ω = b.ExteriorAlgebra.repr ω Finset.univ := rfl

/-- Top-degree integration sends the top exterior basis element `b.ExteriorAlgebra Finset.univ` to
`1`. -/
@[simp, grind =]
theorem topIntegral_basis_univ : b.topIntegral (b.ExteriorAlgebra Finset.univ) = 1 := by
  simp [topIntegral]

/-- Top-degree integration vanishes on every proper exterior basis wedge `S ≠ Finset.univ`. -/
@[simp, grind =]
theorem topIntegral_basis_of_ne {S : Finset κ} (hS : S ≠ Finset.univ) :
    b.topIntegral (b.ExteriorAlgebra S) = 0 := by
  rw [topIntegral_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hS.symm]

/-- Evaluation of `b.topIntegral` on any exterior basis element `b.ExteriorAlgebra S`. -/
@[grind =]
theorem topIntegral_basis (S : Finset κ) :
    b.topIntegral (b.ExteriorAlgebra S) = if S = Finset.univ then 1 else 0 := by
  by_cases hS : S = Finset.univ <;> simp [hS]

/-- Top-degree integration vanishes on every homogeneous exterior power `⋀[R]^d M` of degree
`d ≠ Fintype.card κ`. -/
theorem topIntegral_eq_zero_of_mem_exteriorPower_ne {d : ℕ} {ω : _root_.ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^d M) (hd : d ≠ Fintype.card κ) : b.topIntegral ω = 0 := by
  have hmem : (⟨ω, hω⟩ : ⋀[R]^d M) ∈ Submodule.span R (Set.range (b.exteriorPower d)) := by
    rw [(b.exteriorPower d).span_eq]; trivial
  suffices ∀ x : ⋀[R]^d M, x ∈ Submodule.span R (Set.range (b.exteriorPower d)) →
      b.topIntegral (x : _root_.ExteriorAlgebra R M) = 0 from this ⟨ω, hω⟩ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    rw [← _root_.ExteriorAlgebra.basis_eq_coe_basis b s]
    exact b.topIntegral_basis_of_ne fun huniv ↦ hd (by simpa [huniv] using s.prop.symm)
  | zero => simp
  | add u v _ _ ihu ihv => simp [ihu, ihv]
  | smul r u _ ihu => simp [ihu]

/-- Sub-top vanishing: `b.topIntegral ω = 0` whenever `ω ∈ ⋀[R]^d M` with `d < Fintype.card κ`. -/
theorem topIntegral_eq_zero_of_mem_exteriorPower_lt {d : ℕ} {ω : _root_.ExteriorAlgebra R M}
    (hω : ω ∈ ⋀[R]^d M) (hd : d < Fintype.card κ) : b.topIntegral ω = 0 :=
  b.topIntegral_eq_zero_of_mem_exteriorPower_ne hω (ne_of_lt hd)

/-- **Determinant scaling of top-degree integration**: for every `f : Module.End R M` and every
`ω : ExteriorAlgebra R M`, `b.topIntegral (ExteriorAlgebra.map f ω) = det f * b.topIntegral ω`. -/
@[simp, grind =]
theorem topIntegral_map (f : Module.End R M) (ω : _root_.ExteriorAlgebra R M) :
    b.topIntegral (_root_.ExteriorAlgebra.map f ω) = LinearMap.det f * b.topIntegral ω := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have : Module.Free R M := Module.Free.of_basis b
  have hrank : Module.finrank R M = Fintype.card κ := Module.finrank_eq_card_basis b
  change (b.topIntegral ∘ₗ (_root_.ExteriorAlgebra.map f).toLinearMap) ω =
    (LinearMap.det f • b.topIntegral) ω
  refine LinearMap.congr_fun (b.ExteriorAlgebra.ext fun S ↦ ?_) ω
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul]
  obtain ⟨d, hdS⟩ : ∃ d, S.card = d := ⟨S.card, rfl⟩
  let s : Set.powersetCard κ d := Set.powersetCard.ofCard hdS
  have hs : (s : Finset κ) = S := rfl
  rw [← hs, _root_.ExteriorAlgebra.basis_eq_coe_basis b s, ← _root_.exteriorPower.coe_map f]
  by_cases hd : d = Fintype.card κ
  · have hd' : d = Module.finrank R M := hd.trans hrank.symm
    subst hd'
    rw [LinearMap.map_exteriorPower_finrank_eq_det_smul f, LinearMap.smul_apply,
      LinearMap.id_apply, Submodule.coe_smul_of_tower,
      ← _root_.ExteriorAlgebra.basis_eq_coe_basis b s, map_smul, smul_eq_mul]
  · rw [b.topIntegral_eq_zero_of_mem_exteriorPower_ne
        (_root_.exteriorPower.map d f (b.exteriorPower d s)).prop hd,
      ← _root_.ExteriorAlgebra.basis_eq_coe_basis b s, hs,
      b.topIntegral_basis_of_ne (fun huniv ↦ hd (by simp [← hdS, huniv])), mul_zero]

/-- **Poincaré unimodularity on complementary basis wedges**: for every subset `S : Finset κ`, the
top integral of `b.ExteriorAlgebra S * b.ExteriorAlgebra (Sᶜ)` equals `±1`, so its square is `1`. -/
theorem topIntegral_basis_mul_compl_sq (S : Finset κ) :
    (b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra (Sᶜ))) ^ 2 = 1 := by
  let s : Set.powersetCard κ S.card := Set.powersetCard.ofCard rfl
  let t : Set.powersetCard κ (Sᶜ).card := Set.powersetCard.ofCard rfl
  have hs : (s : Finset κ) = S := rfl
  have ht : (t : Finset κ) = Sᶜ := rfl
  have hdisj : Disjoint s.val t.val := disjoint_compl_right
  nth_rw 1 [← hs]
  rw [← ht, _root_.ExteriorAlgebra.basis_mul_of_disjoint b s t hdisj]
  have huniv : ((Set.powersetCard.disjUnion hdisj : Set.powersetCard κ _) : Finset κ) =
      Finset.univ := by ext x; simp [hs, ht]
  rw [Units.smul_def, map_zsmul, huniv, b.topIntegral_basis_univ]
  rcases Int.units_eq_one_or (Set.powersetCard.permOfDisjoint hdisj).sign with h | h <;> simp [h]

/-- **Off-complement vanishing of the Poincaré pairing**: whenever `T ≠ Sᶜ`, the top integral of
`b.ExteriorAlgebra S * b.ExteriorAlgebra T` vanishes. -/
theorem topIntegral_basis_mul_eq_zero_of_ne_compl {S T : Finset κ} (hT : T ≠ Sᶜ) :
    b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra T) = 0 := by
  let s : Set.powersetCard κ S.card := Set.powersetCard.ofCard rfl
  let t : Set.powersetCard κ T.card := Set.powersetCard.ofCard rfl
  have hs : (s : Finset κ) = S := rfl
  have ht : (t : Finset κ) = T := rfl
  rw [← hs, ← ht]
  by_cases hdisj : Disjoint s.val t.val
  · rw [_root_.ExteriorAlgebra.basis_mul_of_disjoint b s t hdisj, Units.smul_def, map_zsmul]
    have hne : ((Set.powersetCard.disjUnion hdisj : Set.powersetCard κ _) : Finset κ) ≠
        Finset.univ := by
      intro huniv
      refine hT ((IsCompl.symm ⟨hdisj, codisjoint_iff.mpr ?_⟩).eq_compl)
      ext x
      simpa [hs, ht] using Finset.ext_iff.mp huniv x
    rw [b.topIntegral_basis_of_ne hne, smul_zero]
  · rw [_root_.ExteriorAlgebra.basis_mul_of_not_disjoint b s t hdisj, map_zero]

/-- Over a nontrivial commutative ring `R`, the Poincaré basis pairing
`b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra T)` is nonzero if and only if `T = Sᶜ`. -/
theorem topIntegral_basis_mul_ne_zero_iff [Nontrivial R] (S T : Finset κ) :
    b.topIntegral (b.ExteriorAlgebra S * b.ExteriorAlgebra T) ≠ 0 ↔ T = Sᶜ := by
  refine ⟨fun hne ↦ by_contra fun hT ↦ hne (b.topIntegral_basis_mul_eq_zero_of_ne_compl hT), ?_⟩
  rintro rfl hzero
  have hsq := b.topIntegral_basis_mul_compl_sq S
  rw [hzero, sq, mul_zero] at hsq
  exact zero_ne_one hsq

end TopIntegral

end Module.Basis

/-! ### 3. Künneth Fiber Integration and Tuple Translation/Difference Formulas -/

namespace ExteriorAlgebra

section FiberIntegration

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Graded tensor fiber integration** along an `R`-linear functional
`μ : ExteriorAlgebra R M →ₗ[R] R`, sending each pure graded tensor `α ᵍ⊗ₜ[R] β` to `μ α • β`. -/
noncomputable def gradedFiberIntegral (μ : ExteriorAlgebra R M →ₗ[R] R) :
    ((fun i : ℕ ↦ ⋀[R]^i M) ᵍ⊗[R] (fun i : ℕ ↦ ⋀[R]^i N)) →ₗ[R] ExteriorAlgebra R N :=
  TensorProduct.lift (LinearMap.lsmul R (ExteriorAlgebra R N) ∘ₗ μ) ∘ₗ
    (GradedTensorProduct.of R (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i N)).symm.toLinearMap

/-- Definitional unfolding of `ExteriorAlgebra.gradedFiberIntegral`. -/
theorem gradedFiberIntegral_def (μ : ExteriorAlgebra R M →ₗ[R] R) :
    gradedFiberIntegral μ =
      TensorProduct.lift (LinearMap.lsmul R (ExteriorAlgebra R N) ∘ₗ μ) ∘ₗ
        (GradedTensorProduct.of R (fun i : ℕ ↦ ⋀[R]^i M) (fun i : ℕ ↦ ⋀[R]^i N)).symm.toLinearMap :=
  rfl

/-- Evaluation of `gradedFiberIntegral μ` on a pure graded tensor `α ᵍ⊗ₜ[R] β`. -/
@[simp, grind =]
theorem gradedFiberIntegral_tmul (μ : ExteriorAlgebra R M →ₗ[R] R)
    (α : ExteriorAlgebra R M) (β : ExteriorAlgebra R N) :
    gradedFiberIntegral μ (α ᵍ⊗ₜ[R] β) = μ α • β := rfl

/-- The canonical Künneth isomorphism `ExteriorAlgebra.prodEquivTensor` carries
`map inl α * map inr β` to the pure graded tensor `α ᵍ⊗ₜ[R] β`. -/
@[simp, grind =]
theorem prodEquivTensor_map_inl_mul_map_inr (α : ExteriorAlgebra R M) (β : ExteriorAlgebra R N) :
    prodEquivTensor R M N (map (LinearMap.inl R M N) α * map (LinearMap.inr R M N) β) =
      α ᵍ⊗ₜ[R] β := by
  rw [← prodEquivTensor_symm_tmul]
  exact (prodEquivTensor R M N).apply_symm_apply (α ᵍ⊗ₜ[R] β)

/-- **Product Künneth fiber integration** `p_{2*}(μ) : ExteriorAlgebra R (M × N) →ₗ[R]
ExteriorAlgebra R N`, defined by transporting `gradedFiberIntegral μ` across
`ExteriorAlgebra.prodEquivTensor R M N`. -/
noncomputable def prodFiberIntegral (μ : ExteriorAlgebra R M →ₗ[R] R) :
    ExteriorAlgebra R (M × N) →ₗ[R] ExteriorAlgebra R N :=
  gradedFiberIntegral μ ∘ₗ (prodEquivTensor R M N).toLinearMap

/-- Definitional unfolding of `ExteriorAlgebra.prodFiberIntegral`. -/
theorem prodFiberIntegral_def (μ : ExteriorAlgebra R M →ₗ[R] R) :
    prodFiberIntegral μ = gradedFiberIntegral μ ∘ₗ (prodEquivTensor R M N).toLinearMap := rfl

/-- Pointwise evaluation of `ExteriorAlgebra.prodFiberIntegral`. -/
theorem prodFiberIntegral_apply (μ : ExteriorAlgebra R M →ₗ[R] R)
    (z : ExteriorAlgebra R (M × N)) :
    prodFiberIntegral μ z = gradedFiberIntegral μ (prodEquivTensor R M N z) := rfl

/-- **Künneth push-pull projection formula**: product fiber integration along `μ` sends
`map inl α * map inr β` to `μ α • β`. -/
@[simp, grind =]
theorem prodFiberIntegral_map_inl_mul_map_inr (μ : ExteriorAlgebra R M →ₗ[R] R)
    (α : ExteriorAlgebra R M) (β : ExteriorAlgebra R N) :
    prodFiberIntegral μ (map (LinearMap.inl R M N) α * map (LinearMap.inr R M N) β) =
      μ α • β := by
  rw [prodFiberIntegral_apply, prodEquivTensor_map_inl_mul_map_inr, gradedFiberIntegral_tmul]

/-- Product fiber integration of a left factor `map inl α` yields `μ α • 1`. -/
@[simp, grind =]
theorem prodFiberIntegral_map_inl (μ : ExteriorAlgebra R M →ₗ[R] R) (α : ExteriorAlgebra R M) :
    prodFiberIntegral μ (map (LinearMap.inl R M N) α) = μ α • 1 := by
  simpa using prodFiberIntegral_map_inl_mul_map_inr μ α 1

/-- Product fiber integration of a right factor `map inr β` yields `μ 1 • β`. -/
@[simp, grind =]
theorem prodFiberIntegral_map_inr (μ : ExteriorAlgebra R M →ₗ[R] R) (β : ExteriorAlgebra R N) :
    prodFiberIntegral μ (map (LinearMap.inr R M N) β) = μ 1 • β := by
  simpa using prodFiberIntegral_map_inl_mul_map_inr μ 1 β

/-- Product fiber integration of the unit `1` yields `μ 1 • 1`. -/
@[simp, grind =]
theorem prodFiberIntegral_one (μ : ExteriorAlgebra R M →ₗ[R] R) :
    prodFiberIntegral μ (1 : ExteriorAlgebra R (M × N)) = μ 1 • 1 := by
  simpa using prodFiberIntegral_map_inl (N := N) μ 1

end FiberIntegration

section TranslationTuple

/-- Inclusion of `M` into the `0`-th coordinate of `Fin (m + 1) → M`, sending `x ↦ Fin.cons x 0`. -/
def firstCoordIncl {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m : ℕ} :
    M →ₗ[R] (Fin (m + 1) → M) where
  toFun x := Fin.cons x 0
  map_add' _ _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp
  map_smul' _ _ := by ext i; refine Fin.cases ?_ ?_ i <;> simp

/-- Pointwise evaluation `firstCoordIncl x = Fin.cons x 0`. -/
@[simp, grind =]
theorem firstCoordIncl_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {m : ℕ}
    (x : M) : firstCoordIncl (R := R) (m := m) x = Fin.cons x 0 := rfl

/-- Zero-sum difference inclusion `(Fin m → M) →ₗ[R] (Fin (m + 1) → M)` sending
`w ↦ Fin.cons (-∑ j, w j) w`. -/
def zeroSumDiffIncl {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {m : ℕ} :
    (Fin m → M) →ₗ[R] (Fin (m + 1) → M) where
  toFun w := Fin.cons (-∑ j : Fin m, w j) w
  map_add' _ _ := by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp [Finset.sum_add_distrib, add_comm]
  map_smul' _ _ := by
    ext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; simp [Finset.smul_sum]

/-- Pointwise evaluation `zeroSumDiffIncl w = Fin.cons (-∑ j, w j) w`. -/
@[simp, grind =]
theorem zeroSumDiffIncl_apply {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (w : Fin m → M) : zeroSumDiffIncl (R := R) w = Fin.cons (-∑ j : Fin m, w j) w := rfl

/-- Total-sum and tail `R`-linear equivalence `(Fin (m + 1) → M) ≃ₗ[R] M × (Fin m → M)` sending
`u ↦ (∑ j, u j, Fin.tail u)` with explicit inverse `(y, w) ↦ Fin.cons (y - ∑ j, w j) w`. -/
def sumTailEquiv {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {m : ℕ} :
    (Fin (m + 1) → M) ≃ₗ[R] M × (Fin m → M) where
  toFun u := (∑ j : Fin (m + 1), u j, Fin.tail u)
  map_add' _ _ := Prod.ext (by simp [Finset.sum_add_distrib]) rfl
  map_smul' _ _ := Prod.ext (by simp [Finset.smul_sum]) rfl
  invFun yw := Fin.cons (yw.1 - ∑ j : Fin m, yw.2 j) yw.2
  left_inv u := by
    change Fin.cons ((∑ j : Fin (m + 1), u j) - ∑ j : Fin m, Fin.tail u j) (Fin.tail u) = u
    have hsum : (∑ j : Fin (m + 1), u j) - ∑ j : Fin m, Fin.tail u j = u 0 := by
      rw [Fin.sum_univ_succ]; exact add_sub_cancel_right (u 0) (∑ j : Fin m, u j.succ)
    rw [hsum, Fin.cons_self_tail]
  right_inv yw := by
    rcases yw with ⟨y, w⟩
    refine Prod.ext ?_ (Fin.tail_cons (α := fun _ : Fin (m + 1) ↦ M) (y - ∑ j : Fin m, w j) w)
    simp [Fin.sum_univ_succ]

/-- Pointwise evaluation `sumTailEquiv u = (∑ j, u j, Fin.tail u)`. -/
@[simp, grind =]
theorem sumTailEquiv_apply {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (u : Fin (m + 1) → M) : sumTailEquiv (R := R) u = (∑ j : Fin (m + 1), u j, Fin.tail u) := rfl

/-- Pointwise inverse formula `sumTailEquiv.symm (y, w) = Fin.cons (y - ∑ j, w j) w`. -/
@[simp, grind =]
theorem sumTailEquiv_symm_apply {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M] {m : ℕ}
    (yw : M × (Fin m → M)) :
    (sumTailEquiv (R := R) (M := M) (m := m)).symm yw =
      Fin.cons (yw.1 - ∑ j : Fin m, yw.2 j) yw.2 := rfl

/-- Composing `sumTailEquiv` with `firstCoordIncl` yields `LinearMap.inl R M (Fin m → M)`. -/
@[simp, grind =]
theorem sumTailEquiv_comp_firstCoordIncl {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {m : ℕ} :
    (sumTailEquiv (R := R) (M := M) (m := m)).toLinearMap ∘ₗ firstCoordIncl =
      LinearMap.inl R M (Fin m → M) :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp [Fin.sum_univ_succ]) (by ext; simp)

/-- Composing `sumTailEquiv` with `zeroSumDiffIncl` yields `LinearMap.inr R M (Fin m → M)`. -/
@[simp, grind =]
theorem sumTailEquiv_comp_zeroSumDiffIncl {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    {m : ℕ} :
    (sumTailEquiv (R := R) (M := M) (m := m)).toLinearMap ∘ₗ zeroSumDiffIncl =
      LinearMap.inr R M (Fin m → M) :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp [Fin.sum_univ_succ]) (by ext; simp)

/-- **Künneth translation and difference formula on `Fin (m + 1) → M`**: transporting the wedge
product `map firstCoordIncl α * map zeroSumDiffIncl β` along `sumTailEquiv` and integrating along
`μ` yields `μ α • β`. -/
theorem prodFiberIntegral_map_sumTailEquiv_mul {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m : ℕ} (μ : ExteriorAlgebra R M →ₗ[R] R)
    (α : ExteriorAlgebra R M) (β : ExteriorAlgebra R (Fin m → M)) :
    prodFiberIntegral μ
        (map sumTailEquiv.toLinearMap (map firstCoordIncl α * map zeroSumDiffIncl β)) =
      μ α • β := by
  have h₁ : map (sumTailEquiv (R := R) (M := M) (m := m)).toLinearMap (map firstCoordIncl α) =
      map (LinearMap.inl R M (Fin m → M)) α := by
    rw [← AlgHom.comp_apply, map_comp_map, sumTailEquiv_comp_firstCoordIncl]
  have h₂ : map (sumTailEquiv (R := R) (M := M) (m := m)).toLinearMap (map zeroSumDiffIncl β) =
      map (LinearMap.inr R M (Fin m → M)) β := by
    rw [← AlgHom.comp_apply, map_comp_map, sumTailEquiv_comp_zeroSumDiffIncl]
  rw [map_mul, h₁, h₂, prodFiberIntegral_map_inl_mul_map_inr]

/-- **Sub-top vanishing of the Künneth translation integral**: for a finite linearly ordered basis
`b : Module.Basis κ R M`, whenever `α ∈ ⋀[R]^d M` has sub-top degree `d < Fintype.card κ`, the
translated Künneth fiber integral against `b.topIntegral` vanishes identically. -/
theorem prodFiberIntegral_topIntegral_map_sumTailEquiv_eq_zero_of_lt
    {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ R M) {m d : ℕ} {α : ExteriorAlgebra R M} (hα : α ∈ ⋀[R]^d M)
    (hd : d < Fintype.card κ) (β : ExteriorAlgebra R (Fin m → M)) :
    prodFiberIntegral b.topIntegral
        (map sumTailEquiv.toLinearMap (map firstCoordIncl α * map zeroSumDiffIncl β)) = 0 := by
  rw [prodFiberIntegral_map_sumTailEquiv_mul, b.topIntegral_eq_zero_of_mem_exteriorPower_lt hα hd,
    zero_smul]

end TranslationTuple

/-! ### 4. Lie-Algebra-Valued Exterior Brackets, Super-Jacobi, and Maurer–Cartan Formula -/

section LieHomogeneous

variable (R M L : Type*) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup L] [Module R L]

/-- The **homogeneous degree-`p` submodule** of Lie-algebra-valued (or module-valued) exterior
forms `ExteriorAlgebra R M ⊗[R] L`, spanned by pure tensors `ω ⊗ₜ[R] x` with `ω ∈ ⋀[R]^p M` and
`x : L`. -/
def lieHomogeneousSubmodule (p : ℕ) : Submodule R (ExteriorAlgebra R M ⊗[R] L) :=
  Submodule.map₂ (TensorProduct.mk R (ExteriorAlgebra R M) L) (⋀[R]^p M) ⊤

/-- Definitional unfolding of `ExteriorAlgebra.lieHomogeneousSubmodule`. -/
theorem lieHomogeneousSubmodule_def (p : ℕ) :
    lieHomogeneousSubmodule R M L p =
      Submodule.map₂ (TensorProduct.mk R (ExteriorAlgebra R M) L) (⋀[R]^p M) ⊤ := rfl

variable {R M L}

/-- Pure tensors `ω ⊗ₜ[R] x` with `ω ∈ ⋀[R]^p M` belong to `lieHomogeneousSubmodule R M L p`. -/
theorem tmul_mem_lieHomogeneousSubmodule {p : ℕ} {ω : ExteriorAlgebra R M} (hω : ω ∈ ⋀[R]^p M)
    (x : L) : ω ⊗ₜ[R] x ∈ lieHomogeneousSubmodule R M L p :=
  Submodule.apply_mem_map₂ (TensorProduct.mk R (ExteriorAlgebra R M) L) hω Submodule.mem_top

/-- Degree-`1` pure generators `ι R m ⊗ₜ[R] x` belong to `lieHomogeneousSubmodule R M L 1`. -/
theorem ι_tmul_mem_lieHomogeneousSubmodule_one (m : M) (x : L) :
    ι R m ⊗ₜ[R] x ∈ lieHomogeneousSubmodule R M L 1 :=
  tmul_mem_lieHomogeneousSubmodule (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one m) x

private lemma eq_zero_of_mem_lieHomogeneousSubmodule {N : Type*} [AddCommGroup N] [Module R N]
    {p : ℕ} (F : (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] N)
    (hF : ∀ ⦃ω : ExteriorAlgebra R M⦄, ω ∈ ⋀[R]^p M → ∀ x : L, F (ω ⊗ₜ[R] x) = 0)
    {α : ExteriorAlgebra R M ⊗[R] L} (hα : α ∈ lieHomogeneousSubmodule R M L p) : F α = 0 :=
  LinearMap.mem_ker.mp
    ((Submodule.map₂_le.mpr fun _ hω x _ ↦ LinearMap.mem_ker.mpr (hF hω x)) hα)

end LieHomogeneous

section LieBracket

variable {R M L : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LieRing L] [LieAlgebra R L]

/-- The **graded Lie-exterior bracket** `[· ∧ ·]` on `ExteriorAlgebra R M ⊗[R] L`, the unique
`R`-bilinear map sending pure tensors `(ω ⊗ₜ x)` and `(η ⊗ₜ y)` to `(ω * η) ⊗ₜ ⁅x, y⁆`. -/
noncomputable def lieBracket :
    (ExteriorAlgebra R M ⊗[R] L) →ₗ[R]
      (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] (ExteriorAlgebra R M ⊗[R] L) :=
  TensorProduct.lift <|
    LinearMap.mk₂ R
      (fun ω x ↦ TensorProduct.map (LinearMap.mul R (ExteriorAlgebra R M) ω)
        (LieAlgebra.ad R L x))
      (fun _ _ _ ↦ by rw [map_add, TensorProduct.map_add_left])
      (fun _ _ _ ↦ by rw [map_smul, TensorProduct.map_smul_left])
      (fun _ _ _ ↦ by rw [map_add, TensorProduct.map_add_right])
      (fun _ _ _ ↦ by rw [map_smul, TensorProduct.map_smul_right])

/-- Partial evaluation of `ExteriorAlgebra.lieBracket` on a pure tensor `ω ⊗ₜ[R] x`. -/
theorem lieBracket_def (ω : ExteriorAlgebra R M) (x : L) :
    lieBracket (ω ⊗ₜ[R] x) =
      TensorProduct.map (LinearMap.mul R (ExteriorAlgebra R M) ω) (LieAlgebra.ad R L x) := rfl

/-- Evaluation of `ExteriorAlgebra.lieBracket` on pure tensors `ω ⊗ₜ[R] x` and `η ⊗ₜ[R] y`. -/
@[simp, grind =]
theorem lieBracket_tmul (ω η : ExteriorAlgebra R M) (x y : L) :
    lieBracket (ω ⊗ₜ[R] x) (η ⊗ₜ[R] y) = (ω * η) ⊗ₜ[R] ⁅x, y⁆ := rfl

/-- **Degree additivity of the graded Lie-exterior bracket**: if `α` has degree `p` and `β` has
degree `q`, then `lieBracket α β` has degree `p + q`. -/
theorem lieBracket_mem_lieHomogeneousSubmodule {p q : ℕ}
    {α β : ExteriorAlgebra R M ⊗[R] L}
    (hα : α ∈ lieHomogeneousSubmodule R M L p)
    (hβ : β ∈ lieHomogeneousSubmodule R M L q) :
    lieBracket α β ∈ lieHomogeneousSubmodule R M L (p + q) := by
  refine (Submodule.map₂_le.mpr fun u hu v hv ↦ ?_) (Submodule.apply_mem_map₂ lieBracket hα hβ)
  refine (Submodule.map₂_le (r := (lieHomogeneousSubmodule R M L (p + q)).comap
      (lieBracket.flip v)).mpr fun ω hω x _ ↦ ?_) hu
  rw [Submodule.mem_comap, TensorProduct.mk_apply, LinearMap.flip_apply]
  refine (Submodule.map₂_le (r := (lieHomogeneousSubmodule R M L (p + q)).comap
      (lieBracket (ω ⊗ₜ[R] x))).mpr fun η hη y _ ↦ ?_) hv
  rw [Submodule.mem_comap, TensorProduct.mk_apply, lieBracket_tmul]
  exact tmul_mem_lieHomogeneousSubmodule (SetLike.mul_mem_graded hω hη) ⁅x, y⁆

/-- **Graded skew-symmetry of `lieBracket`**: for homogeneous elements `α` of degree `p` and `β` of
degree `q`, `lieBracket α β = -((-1 : R) ^ (p * q) • lieBracket β α)`. -/
theorem lieBracket_comm_of_mem_lieHomogeneousSubmodule {p q : ℕ}
    {α β : ExteriorAlgebra R M ⊗[R] L}
    (hα : α ∈ lieHomogeneousSubmodule R M L p)
    (hβ : β ∈ lieHomogeneousSubmodule R M L q) :
    lieBracket α β = -((-1 : R) ^ (p * q) • lieBracket β α) := by
  let B : (ExteriorAlgebra R M ⊗[R] L) →ₗ[R]
      (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] (ExteriorAlgebra R M ⊗[R] L) :=
    lieBracket + (-1 : R) ^ (p * q) • lieBracket.flip
  suffices B α β = 0 from eq_neg_of_add_eq_zero_left this
  refine eq_zero_of_mem_lieHomogeneousSubmodule (B.flip β) (fun ω hω x ↦ ?_) hα
  refine eq_zero_of_mem_lieHomogeneousSubmodule (B (ω ⊗ₜ[R] x)) (fun η hη y ↦ ?_) hβ
  simp only [B, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply, lieBracket_tmul]
  rw [TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem hω hη, mul_comm q p,
    ← TensorProduct.smul_tmul', ← lie_skew x y, TensorProduct.tmul_neg, smul_neg, neg_add_cancel]

/-- **Characteristic-free `2`-torsion of even self-brackets**: if `p` is even and `α` is
homogeneous of degree `p`, then `2 • lieBracket α α = 0`. -/
theorem two_nsmul_lieBracket_self_eq_zero_of_even {p : ℕ} (hp : Even p)
    {α : ExteriorAlgebra R M ⊗[R] L} (hα : α ∈ lieHomogeneousSubmodule R M L p) :
    2 • lieBracket α α = 0 := by
  have hskew := lieBracket_comm_of_mem_lieHomogeneousSubmodule hα hα
  rw [(hp.mul_left p).neg_one_pow, one_smul] at hskew
  rw [two_nsmul]; nth_rw 1 [hskew]; exact neg_add_cancel (lieBracket α α)

/-- When `2` is invertible in `R`, every homogeneous element `α` of even degree `p` satisfies
`lieBracket α α = 0`. -/
theorem lieBracket_self_eq_zero_of_even [Invertible (2 : R)] {p : ℕ} (hp : Even p)
    {α : ExteriorAlgebra R M ⊗[R] L} (hα : α ∈ lieHomogeneousSubmodule R M L p) :
    lieBracket α α = 0 := by
  have htwo : (2 : R) • lieBracket α α = 0 := by
    simpa only [Nat.cast_ofNat] using
      (Nat.cast_smul_eq_nsmul R 2 (lieBracket α α)).trans
        (two_nsmul_lieBracket_self_eq_zero_of_even hp hα)
  rw [← invOf_smul_smul (2 : R) (lieBracket α α), htwo, smul_zero]

/-- **Graded super-Jacobi identity**: for homogeneous elements `α`, `β`, `γ` of degrees `p`, `q`,
`r`, the Koszul-signed cyclic double bracket sum vanishes identically. -/
theorem lieBracket_super_jacobi {p q r : ℕ}
    {α β γ : ExteriorAlgebra R M ⊗[R] L}
    (hα : α ∈ lieHomogeneousSubmodule R M L p)
    (hβ : β ∈ lieHomogeneousSubmodule R M L q)
    (hγ : γ ∈ lieHomogeneousSubmodule R M L r) :
    (-1 : R) ^ (p * r) • lieBracket (lieBracket α β) γ +
      (-1 : R) ^ (p * q) • lieBracket (lieBracket β γ) α +
      (-1 : R) ^ (q * r) • lieBracket (lieBracket γ α) β = 0 := by
  let F₁ : (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] (ExteriorAlgebra R M ⊗[R] L) :=
    (-1 : R) ^ (p * r) • (lieBracket.flip γ ∘ₗ lieBracket.flip β) +
      (-1 : R) ^ (p * q) • lieBracket (lieBracket β γ) +
      (-1 : R) ^ (q * r) • (lieBracket.flip β ∘ₗ lieBracket γ)
  refine eq_zero_of_mem_lieHomogeneousSubmodule F₁ (fun ω hω x ↦ ?_) hα
  let F₂ : (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] (ExteriorAlgebra R M ⊗[R] L) :=
    (-1 : R) ^ (p * r) • (lieBracket.flip γ ∘ₗ lieBracket (ω ⊗ₜ[R] x)) +
      (-1 : R) ^ (p * q) • (lieBracket.flip (ω ⊗ₜ[R] x) ∘ₗ lieBracket.flip γ) +
      (-1 : R) ^ (q * r) • lieBracket (lieBracket γ (ω ⊗ₜ[R] x))
  refine eq_zero_of_mem_lieHomogeneousSubmodule F₂ (fun η hη y ↦ ?_) hβ
  let F₃ : (ExteriorAlgebra R M ⊗[R] L) →ₗ[R] (ExteriorAlgebra R M ⊗[R] L) :=
    (-1 : R) ^ (p * r) • lieBracket (lieBracket (ω ⊗ₜ[R] x) (η ⊗ₜ[R] y)) +
      (-1 : R) ^ (p * q) • (lieBracket.flip (ω ⊗ₜ[R] x) ∘ₗ lieBracket (η ⊗ₜ[R] y)) +
      (-1 : R) ^ (q * r) • (lieBracket.flip (η ⊗ₜ[R] y) ∘ₗ lieBracket.flip (ω ⊗ₜ[R] x))
  refine eq_zero_of_mem_lieHomogeneousSubmodule F₃ (fun ζ hζ z ↦ ?_) hγ
  simp only [F₃, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, lieBracket_tmul]
  have h₂ : (-1 : R) ^ (p * q) • (((η * ζ) * ω) ⊗ₜ[R] ⁅⁅y, z⁆, x⁆) =
      ((-1 : R) ^ (p * r) • (ω * η * ζ)) ⊗ₜ[R] ⁅⁅y, z⁆, x⁆ := by
    rw [TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem (SetLike.mul_mem_graded hη hζ)
        hω, ← mul_assoc ω η ζ, ← TensorProduct.smul_tmul', smul_smul]
    have hsign : (-1 : R) ^ (p * q) * (-1 : R) ^ (p * (q + r)) = (-1 : R) ^ (p * r) := by
      rw [← pow_add]
      have hexp : p * q + p * (q + r) = p * r + 2 * (p * q) := by ring
      rw [hexp, pow_add, Even.neg_one_pow (even_two_mul _), mul_one]
    rw [hsign, TensorProduct.smul_tmul']
  have h₃ : (-1 : R) ^ (q * r) • (((ζ * ω) * η) ⊗ₜ[R] ⁅⁅z, x⁆, y⁆) =
      ((-1 : R) ^ (p * r) • (ω * η * ζ)) ⊗ₜ[R] ⁅⁅z, x⁆, y⁆ := by
    rw [mul_assoc ζ ω η,
      TauCeti.ExteriorAlgebra.mul_eq_neg_one_pow_smul_mul_of_mem hζ (SetLike.mul_mem_graded hω hη),
      ← TensorProduct.smul_tmul', smul_smul]
    have hsign : (-1 : R) ^ (q * r) * (-1 : R) ^ ((p + q) * r) = (-1 : R) ^ (p * r) := by
      rw [← pow_add]
      have hexp : q * r + (p + q) * r = p * r + 2 * (q * r) := by ring
      rw [hexp, pow_add, Even.neg_one_pow (even_two_mul _), mul_one]
    rw [hsign, TensorProduct.smul_tmul']
  rw [TensorProduct.smul_tmul' ((-1 : R) ^ (p * r)), h₂, h₃, ← TensorProduct.tmul_add,
    ← TensorProduct.tmul_add]
  have hjac : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = (0 : L) := by
    rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y,
      ← neg_add, ← neg_add, neg_eq_zero]
    exact lie_jacobi z x y
  rw [hjac, TensorProduct.tmul_zero]

/-- **Degree-`1` Maurer–Cartan coordinate expansion**: for any finite linearly ordered index type
`κ` and families `m : κ → M`, `x : κ → L`, the self-bracket of
`A = ∑ i : κ, ι R (m i) ⊗ₜ[R] x i` equals twice the strict upper-triangular wedge-commutator sum. -/
theorem lieBracket_sum_ι_tmul_self {κ : Type*} [Fintype κ] [LinearOrder κ]
    (m : κ → M) (x : κ → L) :
    lieBracket (∑ i : κ, ι R (m i) ⊗ₜ[R] x i) (∑ i : κ, ι R (m i) ⊗ₜ[R] x i) =
      2 • ∑ i : κ, ∑ j ∈ Finset.univ.filter (i < ·),
        (ι R (m i) * ι R (m j)) ⊗ₜ[R] ⁅x i, x j⁆ := by
  let term (i j : κ) : ExteriorAlgebra R M ⊗[R] L :=
    (ι R (m i) * ι R (m j)) ⊗ₜ[R] ⁅x i, x j⁆
  have hsymm (i j : κ) : term j i = term i j := by
    dsimp only [term]
    have hswap : ι R (m j) * ι R (m i) = -(ι R (m i) * ι R (m j)) :=
      eq_neg_of_add_eq_zero_left (ι_add_mul_swap (m j) (m i))
    rw [hswap, ← lie_skew (x j) (x i), TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  have hdiag (i : κ) : term i i = 0 := by dsimp only [term]; rw [lie_self, TensorProduct.tmul_zero]
  have hexpand :
      lieBracket (∑ i : κ, ι R (m i) ⊗ₜ[R] x i) (∑ j : κ, ι R (m j) ⊗ₜ[R] x j) =
        ∑ i : κ, ∑ j : κ, term i j := by
    rw [map_sum (lieBracket (R := R) (M := M) (L := L)), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ lieBracket_tmul _ _ _ _
  rw [hexpand]
  have hsplit (i : κ) :
      ∑ j : κ, term i j =
        (∑ j ∈ Finset.univ.filter (i < ·), term i j) +
          ∑ j ∈ Finset.univ.filter (· < i), term i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·)]
    congr 1
    refine (Finset.sum_subset ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj ⊢
      exact le_of_lt hj
    · intro j hj₁ hj₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj₁ hj₂
      rcases eq_or_lt_of_le hj₁ with rfl | hlt
      · exact hdiag j
      · exact absurd hlt (not_lt_of_ge hj₂)
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlower :
      (∑ i : κ, ∑ j ∈ Finset.univ.filter (· < i), term i j) =
        ∑ i : κ, ∑ j ∈ Finset.univ.filter (i < ·), term i j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsymm i j]
  rw [hlower, ← two_nsmul]

/-- **Abelian Lie algebra vanishing**: when `L` is an abelian Lie algebra (`[IsLieAbelian L]`),
`lieBracket α β = 0` for all `α, β : ExteriorAlgebra R M ⊗[R] L`. -/
theorem lieBracket_eq_zero_of_isLieAbelian [IsLieAbelian L]
    (α β : ExteriorAlgebra R M ⊗[R] L) : lieBracket α β = 0 := by
  have hzero : lieBracket (R := R) (M := M) (L := L) = 0 := by
    refine TensorProduct.ext' fun ω x ↦ TensorProduct.ext' fun η y ↦ ?_
    rw [lieBracket_tmul, LieModule.IsTrivial.trivial, TensorProduct.tmul_zero,
      LinearMap.zero_apply, LinearMap.zero_apply]
  rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply]

end LieBracket

section Sl2Witness

/-- Canonical `𝔰𝔩₂(R)`-valued `1`-form `A = ι(e₀) ⊗ E₀₁ + ι(e₁) ⊗ E₁₀` on `M = Fin 2 → R`. -/
def sl2MaurerCartanForm (R : Type*) [CommRing R] :
    ExteriorAlgebra R (Fin 2 → R) ⊗[R] LieAlgebra.SpecialLinear.sl (Fin 2) R :=
  ι R (Pi.single 0 1) ⊗ₜ[R] LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) 1 +
    ι R (Pi.single 1 1) ⊗ₜ[R] LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) 1

/-- Definitional unfolding of `ExteriorAlgebra.sl2MaurerCartanForm`. -/
theorem sl2MaurerCartanForm_def (R : Type*) [CommRing R] :
    sl2MaurerCartanForm R =
      ι R (Pi.single 0 1) ⊗ₜ[R] LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) 1 +
        ι R (Pi.single 1 1) ⊗ₜ[R] LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) 1 :=
  rfl

/-- `sl2MaurerCartanForm R` is a homogeneous `𝔰𝔩₂(R)`-valued exterior `1`-form. -/
theorem sl2MaurerCartanForm_mem_lieHomogeneousSubmodule_one (R : Type*) [CommRing R] :
    sl2MaurerCartanForm R ∈
      lieHomogeneousSubmodule R (Fin 2 → R) (LieAlgebra.SpecialLinear.sl (Fin 2) R) 1 :=
  Submodule.add_mem _ (ι_tmul_mem_lieHomogeneousSubmodule_one _ _)
    (ι_tmul_mem_lieHomogeneousSubmodule_one _ _)

/-- **Non-abelian `𝔰𝔩₂(R)` curvature witness**: over any commutative ring `R` in which
`(2 : R) ≠ 0`, the `𝔰𝔩₂(R)`-valued `1`-form `sl2MaurerCartanForm R` on `M = Fin 2 → R` satisfies
`lieBracket A A ≠ 0` despite `A` having odd exterior degree `1`. -/
theorem lieBracket_sl2MaurerCartanForm_self_ne_zero {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    lieBracket (sl2MaurerCartanForm R) (sl2MaurerCartanForm R) ≠ 0 := by
  intro hzero
  set E₀₁ : LieAlgebra.SpecialLinear.sl (Fin 2) R :=
    LieAlgebra.SpecialLinear.single (0 : Fin 2) 1 (by decide) 1
  set E₁₀ : LieAlgebra.SpecialLinear.sl (Fin 2) R :=
    LieAlgebra.SpecialLinear.single (1 : Fin 2) 0 (by decide) 1
  let b := Pi.basisFun R (Fin 2)
  let e₀ : Fin 2 → R := Pi.single 0 1
  let e₁ : Fin 2 → R := Pi.single 1 1
  let entry00 : LieAlgebra.SpecialLinear.sl (Fin 2) R →ₗ[R] R :=
    { toFun := fun X ↦ X.val 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Φ : (ExteriorAlgebra R (Fin 2 → R) ⊗[R] LieAlgebra.SpecialLinear.sl (Fin 2) R) →ₗ[R] R :=
    (TensorProduct.lid R R).toLinearMap ∘ₗ TensorProduct.map b.topIntegral entry00
  have hΦ0 : Φ (lieBracket (sl2MaurerCartanForm R) (sl2MaurerCartanForm R)) = 0 := by
    rw [hzero, map_zero]
  have hm : sl2MaurerCartanForm R = ∑ i : Fin 2, ι R (![e₀, e₁] i) ⊗ₜ[R] (![E₀₁, E₁₀] i) := by
    rw [Fin.sum_univ_two]; rfl
  have hmc := lieBracket_sum_ι_tmul_self (R := R) (![e₀, e₁]) (![E₀₁, E₁₀])
  rw [← hm] at hmc
  have hsum :
      (∑ i : Fin 2, ∑ j ∈ Finset.univ.filter (i < ·),
        (ι R (![e₀, e₁] i) * ι R (![e₀, e₁] j)) ⊗ₜ[R] ⁅![E₀₁, E₁₀] i, ![E₀₁, E₁₀] j⁆) =
      (ι R e₀ * ι R e₁) ⊗ₜ[R] ⁅E₀₁, E₁₀⁆ := by
    rw [Fin.sum_univ_two]
    have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
    simp [hf0, hf1]
  rw [hsum] at hmc
  have hE : entry00 ⁅E₀₁, E₁₀⁆ = 1 := by
    change ⁅E₀₁, E₁₀⁆.val 0 0 = 1
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [E₀₁, E₁₀, Matrix.mul_apply, Matrix.single]
  set c : R := b.topIntegral (ι R e₀ * ι R e₁)
  have hc_sq : c ^ 2 = 1 := by
    have hc_compl : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
    dsimp only [c, b, e₀, e₁]
    rw [← Pi.basisFun_apply R (Fin 2) 0, ← Pi.basisFun_apply R (Fin 2) 1,
      ← TauCeti.ExteriorAlgebra.basis_singleton (Pi.basisFun R (Fin 2)) 0,
      ← TauCeti.ExteriorAlgebra.basis_singleton (Pi.basisFun R (Fin 2)) 1, ← hc_compl]
    exact b.topIntegral_basis_mul_compl_sq {0}
  have hΦ_val : Φ (lieBracket (sl2MaurerCartanForm R) (sl2MaurerCartanForm R)) = 2 * c := by
    rw [hmc, map_nsmul, two_nsmul]
    change (TensorProduct.lid R R) (c ⊗ₜ[R] entry00 ⁅E₀₁, E₁₀⁆) +
        (TensorProduct.lid R R) (c ⊗ₜ[R] entry00 ⁅E₀₁, E₁₀⁆) = 2 * c
    rw [hE, TensorProduct.lid_tmul, smul_eq_mul, mul_one, two_mul]
  have h2c : (2 : R) * c = 0 := hΦ_val.symm.trans hΦ0
  exact h2 <| calc
    (2 : R) = 2 * 1 := (mul_one 2).symm
    _ = 2 * c ^ 2 := by rw [hc_sq]
    _ = (2 * c) * c := by ring
    _ = 0 := by rw [h2c, zero_mul]

/-- Concrete integer specialization: the `𝔰𝔩₂(ℤ)`-valued `1`-form `sl2MaurerCartanForm ℤ` on
`Fin 2 → ℤ` satisfies `lieBracket A A ≠ 0`. -/
theorem lieBracket_sl2MaurerCartanForm_int_ne_zero :
    lieBracket (sl2MaurerCartanForm ℤ) (sl2MaurerCartanForm ℤ) ≠ 0 :=
  lieBracket_sl2MaurerCartanForm_self_ne_zero (by decide)

end Sl2Witness

end ExteriorAlgebra
