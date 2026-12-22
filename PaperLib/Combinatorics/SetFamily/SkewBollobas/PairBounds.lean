module

public import PaperLib.Combinatorics.SetFamily.SkewBollobas.Defs

import PaperLib.Algebra.DirectSum.Homogeneous
import PaperLib.Combinatorics.SetFamily.SkewBollobas.GenericProjection
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension

/-!
# Skew Bollobás Pair Bounds and Homogeneous Product Bounds

This module proves the quantitative upper bounds on ordered skew Bollobás systems of submodules
`Submodule.IsSkewBollobasSystem A B` inside a finite-dimensional vector space `V` over a field `F`,
together with sharpness and strict-skewness witnesses on `ℚ²` and `ℚ⁴`, under standard Lean
axioms:

1. **Global exterior-algebraic bound (`2 ^ dim V`)**: for any skew Bollobás subspace-pair family
   `(A i, B i)_{i ∈ ι}` indexed by a linear order `ι` inside a finite-dimensional `F`-vector space
   `V`, the index type `ι` is finite (`Submodule.IsSkewBollobasSystem.finite_of_finiteDimensional`)
   and satisfies `Fintype.card ι ≤ 2 ^ Module.finrank F V`
   (`Submodule.IsSkewBollobasSystem.card_le_two_pow_finrank`) as well as
   `Nat.card ι ≤ 2 ^ Module.finrank F V`
   (`Submodule.IsSkewBollobasSystem.natCard_le_two_pow_finrank`).
2. **Homogeneous direct-sum product-binomial bound**: over an infinite field `F`, when `V` splits
   as a finite internal direct sum `W : κ → Submodule F V` (equivalently via
   `DirectSum.IsInternal W` or `[DirectSum.Decomposition W]`) and each `A i`, `B i` is
   homogeneous with constant intersection dimensions `finrank F ↥(A i ⊓ W k) = a k` and
   `finrank F ↥(B i ⊓ W k) = b k`, generic coordinatewise projection and complementary-degree
   wedge pairings on `⨂[F] k, ⋀[F]^(a k) (Fin (a k + b k) → F)` yield
   `Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k)`
   (`Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isInternal`,
   `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isHomogeneous`) and the matching
   `Nat.card` bounds (`Submodule.IsSkewBollobasSystem.natCard_le_prod_choose_of_isInternal`,
   `Submodule.IsSkewBollobasSystem.natCard_le_prod_choose_of_isHomogeneous`).
3. **Sharpness and non-vacuity witnesses**: explicit strictly skew (non-symmetric) families on
   `Fin 2 → ℚ` attaining `2 ^ 2 = 4` (`Submodule.exists_isSkewBollobasSystem_sharp_two_pow`) and
   on `Fin 4 → ℚ` split as `W 0 ⊕ W 1` (`2 + 2`) with `a = ![1, 1]`, `b = ![1, 1]` attaining
   `∏ k, (a k + b k).choose (a k) = 4` (`Submodule.exists_isSkewBollobasSystem_isInternal_sharp`).

## Main declarations

- `Submodule.IsSkewBollobasSystem.finite_of_finiteDimensional`
- `Submodule.IsSkewBollobasSystem.card_le_two_pow_finrank`
- `Submodule.IsSkewBollobasSystem.natCard_le_two_pow_finrank`
- `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isInternal`
- `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isHomogeneous`
- `Submodule.IsSkewBollobasSystem.natCard_le_prod_choose_of_isInternal`
- `Submodule.IsSkewBollobasSystem.natCard_le_prod_choose_of_isHomogeneous`
- `Submodule.exists_isSkewBollobasSystem_sharp_two_pow`
- `Submodule.exists_isSkewBollobasSystem_isInternal_sharp`

## References

* Zhiyi Liu, Lihua Feng, Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
  invariance*, arXiv:2603.25007 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

section TwoPowBound

private noncomputable def exteriorBasisProduct {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (S : Submodule F V) :
    ExteriorAlgebra F V :=
  (exteriorPower.ιMulti F (Module.finrank F S) fun k ↦ (Module.finBasis F S k : V) :
    ExteriorAlgebra F V)

private theorem IsSkewBollobasSystem.linearIndependent_exterior
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) :
    LinearIndependent F (fun i ↦ exteriorBasisProduct (A i)) := by
  let x : ι → ExteriorAlgebra F V := fun i ↦ exteriorBasisProduct (A i)
  let y : ι → ExteriorAlgebra F V := fun j ↦ exteriorBasisProduct (B j)
  let Φ : ExteriorAlgebra F V →ₗ[F] ExteriorAlgebra F V →ₗ[F] ExteriorAlgebra F V :=
    LinearMap.mul F (ExteriorAlgebra F V)
  refine LinearIndependent.of_lowerTriangular_pairing Φ (x := x) (y := y) (fun i ↦ ?_)
    fun i j hij ↦ ?_
  · rw [LinearMap.mul_apply']
    exact (exteriorPower.coe_ιMulti_mul_coe_ιMulti_ne_zero_iff
      (Module.finBasis F (A i)) (Module.finBasis F (B i))).mpr (h.disjoint i)
  · rw [LinearMap.mul_apply']
    exact not_ne_iff.mp ((exteriorPower.coe_ιMulti_mul_coe_ιMulti_ne_zero_iff
      (Module.finBasis F (A i)) (Module.finBasis F (B j))).not.mpr (h.not_disjoint hij))

/-- Any ordered skew Bollobás system of submodules inside a finite-dimensional vector space over a
field has a finite index type. -/
theorem IsSkewBollobasSystem.finite_of_finiteDimensional
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) :
    Finite ι :=
  h.linearIndependent_exterior.finite

/-- For any finite ordered skew Bollobás system of submodules `(A i, B i)_{i ∈ ι}` inside a
finite-dimensional vector space `V` over a field `F`, `Fintype.card ι ≤ 2 ^ Module.finrank F V`. -/
theorem IsSkewBollobasSystem.card_le_two_pow_finrank
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] [Fintype ι] {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) :
    Fintype.card ι ≤ 2 ^ Module.finrank F V := by
  calc Fintype.card ι
    _ ≤ Module.finrank F (ExteriorAlgebra F V) :=
        h.linearIndependent_exterior.fintype_card_le_finrank
    _ = 2 ^ Module.finrank F V := TauCeti.ExteriorAlgebra.finrank_eq_two_pow

/-- For any ordered skew Bollobás system of submodules `(A i, B i)_{i ∈ ι}` inside a
finite-dimensional vector space `V` over a field `F`, `Nat.card ι ≤ 2 ^ Module.finrank F V`. -/
theorem IsSkewBollobasSystem.natCard_le_two_pow_finrank
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [LinearOrder ι] {A B : ι → Submodule F V} (h : IsSkewBollobasSystem A B) :
    Nat.card ι ≤ 2 ^ Module.finrank F V := by
  have : Finite ι := h.finite_of_finiteDimensional
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact h.card_le_two_pow_finrank

end TwoPowBound

section HomogeneousProductBound

open scoped TensorProduct

private noncomputable def comapSubtypeInfEquiv {F V : Type*} [Ring F] [AddCommGroup V]
    [Module F V] (S W : Submodule F V) :
    ↥((S ⊓ W).comap W.subtype) ≃ₗ[F] ↥(S ⊓ W) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, x.property.2⟩, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem disjoint_comap_subtype_inf {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]
    {A B W : Submodule F V} (hAB : Disjoint A B) :
    Disjoint ((A ⊓ W).comap W.subtype) ((B ⊓ W).comap W.subtype) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro ⟨x, hxW⟩ ⟨hxA, hxB⟩
  have hbot : x ∈ A ⊓ B := ⟨hxA.1, hxB.1⟩
  rw [disjoint_iff.mp hAB, Submodule.mem_bot] at hbot
  exact Subtype.ext hbot

private theorem disjoint_map_of_injOn {F M N : Type*} [Ring F] [AddCommGroup M] [Module F M]
    [AddCommGroup N] [Module F N] {A B : Submodule F M} (hAB : Disjoint A B)
    (T : M →ₗ[F] N) (hT : Set.InjOn T ((A ⊔ B : Submodule F M) : Set M)) :
    Disjoint (A.map T) (B.map T) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro w ⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩
  have hab : a = b := hT (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb) hba.symm
  have hbot : a ∈ A ⊓ B := ⟨ha, hab ▸ hb⟩
  rw [disjoint_iff.mp hAB, Submodule.mem_bot] at hbot
  rw [hbot, map_zero, Submodule.mem_bot]

private theorem finrank_map_of_injOn_left {F M N : Type*} [DivisionRing F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N]
    {A B : Submodule F M} (T : M →ₗ[F] N)
    (hT : Set.InjOn T ((A ⊔ B : Submodule F M) : Set M)) :
    Module.finrank F ↥(A.map T) = Module.finrank F ↥A := by
  have hinj : Function.Injective (T.domRestrict A) := by
    intro x y hxy
    exact Subtype.ext
      (hT (Submodule.mem_sup_left x.property) (Submodule.mem_sup_left y.property) hxy)
  rw [← LinearMap.range_domRestrict A T, LinearMap.finrank_range_of_inj hinj]

private theorem finrank_map_of_injOn_right {F M N : Type*} [DivisionRing F] [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N]
    {A B : Submodule F M} (T : M →ₗ[F] N)
    (hT : Set.InjOn T ((A ⊔ B : Submodule F M) : Set M)) :
    Module.finrank F ↥(B.map T) = Module.finrank F ↥B := by
  rw [sup_comm] at hT
  exact finrank_map_of_injOn_left T hT

/-- Homogeneous product-binomial upper bound for finite ordered skew Bollobás subspace-pair
families inside an internally direct-sum decomposed finite-dimensional space over an infinite
field `F`: if `W : κ → Submodule F V` satisfies `DirectSum.IsInternal W`, each `A i` and `B i`
equals `⨆ k, _ ⊓ W k`, and `finrank F ↥(A i ⊓ W k) = a k`, `finrank F ↥(B i ⊓ W k) = b k`, then
`Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k)`. -/
theorem IsSkewBollobasSystem.card_le_prod_choose_of_isInternal
    {F V ι κ : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A B : ι → Submodule F V} (hAB : IsSkewBollobasSystem A B)
    {W : κ → Submodule F V} (hW : DirectSum.IsInternal W)
    (hA_hom : ∀ i, (⨆ k, A i ⊓ W k) = A i) (hB_hom : ∀ i, (⨆ k, B i ⊓ W k) = B i)
    {a b : κ → ℕ}
    (ha : ∀ i k, Module.finrank F ↥(A i ⊓ W k) = a k)
    (hb : ∀ i k, Module.finrank F ↥(B i ⊓ W k) = b k) :
    Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) := by
  classical
  let Ak (i : ι) (k : κ) : Submodule F ↥(W k) := (A i ⊓ W k).comap (W k).subtype
  let Bk (i : ι) (k : κ) : Submodule F ↥(W k) := (B i ⊓ W k).comap (W k).subtype
  have hAk_fin : ∀ i k, Module.finrank F ↥(Ak i k) = a k := fun i k ↦ by
    rw [(comapSubtypeInfEquiv (A i) (W k)).finrank_eq, ha i k]
  have hBk_fin : ∀ i k, Module.finrank F ↥(Bk i k) = b k := fun i k ↦ by
    rw [(comapSubtypeInfEquiv (B i) (W k)).finrank_eq, hb i k]
  have hABk_disj : ∀ i k, Disjoint (Ak i k) (Bk i k) :=
    fun i k ↦ disjoint_comap_subtype_inf (hAB.disjoint i)
  have hABk_sup_fin : ∀ i k, Module.finrank F ↥(Ak i k ⊔ Bk i k) = a k + b k := by
    intro i k
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (Ak i k) (Bk i k)
    rw [disjoint_iff.mp (hABk_disj i k), finrank_bot, add_zero, hAk_fin i k, hBk_fin i k] at hdim
    exact hdim
  have hex_proj : ∀ k : κ, ∃ π : ↥(W k) →ₗ[F] (Fin (a k + b k) → F),
      ∀ i : ι, Set.InjOn π ((Ak i k ⊔ Bk i k : Submodule F ↥(W k)) : Set ↥(W k)) := by
    intro k
    obtain ⟨π, hπ⟩ := LinearMap.exists_injOn_subspaces_of_finrank_eq (s := a k + b k)
      (Finset.univ : Finset ι) (fun i ↦ Ak i k ⊔ Bk i k) (fun i _ ↦ hABk_sup_fin i k)
    exact ⟨π, fun i ↦ hπ i (Finset.mem_univ i)⟩
  choose π hπ using hex_proj
  let U : κ → Type _ := fun k ↦ Fin (a k + b k) → F
  let A' : ι → ∀ k : κ, Submodule F (U k) := fun i k ↦ (Ak i k).map (π k)
  let B' : ι → ∀ k : κ, Submodule F (U k) := fun i k ↦ (Bk i k).map (π k)
  have hdisj' : ∀ i k, Disjoint (A' i k) (B' i k) :=
    fun i k ↦ disjoint_map_of_injOn (hABk_disj i k) (π k) (hπ k i)
  have hfin_A' : ∀ i k, Module.finrank F ↥(A' i k) = a k := fun i k ↦ by
    rw [finrank_map_of_injOn_left (π k) (hπ k i), hAk_fin i k]
  have hfin_B' : ∀ i k, Module.finrank F ↥(B' i k) = b k := fun i k ↦ by
    rw [finrank_map_of_injOn_right (π k) (hπ k i), hBk_fin i k]
  let : DirectSum.Decomposition W := hW.chooseDecomposition
  have hnot_disj' : ∀ ⦃i j : ι⦄, i < j → ∃ k : κ, ¬ Disjoint (A' i k) (B' j k) := by
    intro i j hij
    have hne : A i ⊓ B j ≠ ⊥ := disjoint_iff.not.mp (hAB.not_disjoint hij)
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hdv0 : DirectSum.decompose W v ≠ 0 := by
      intro hd0
      apply hv0
      have hv_eq := congrArg (DirectSum.decompose W).symm hd0
      simpa only [Equiv.symm_apply_apply, DirectSum.decompose_symm_zero] using hv_eq
    have hex_k : ∃ k : κ, DirectSum.decompose W v k ≠ 0 := by
      by_contra! hzero
      apply hdv0
      exact DFinsupp.ext hzero
    obtain ⟨k, hk0⟩ := hex_k
    have hA_hom_k : DirectSum.SetLike.IsHomogeneous W (A i) :=
      (Submodule.isHomogeneous_iff_iSup_inf_eq W (A i)).mpr (hA_hom i)
    have hB_hom_k : DirectSum.SetLike.IsHomogeneous W (B j) :=
      (Submodule.isHomogeneous_iff_iSup_inf_eq W (B j)).mpr (hB_hom j)
    let w : ↥(W k) := DirectSum.decompose W v k
    have hwA : w ∈ Ak i k := ⟨hA_hom_k k hv_mem.1, w.property⟩
    have hwB : w ∈ Bk j k := ⟨hB_hom_k k hv_mem.2, w.property⟩
    have hπw0 : π k w ≠ 0 := by
      intro h0
      apply hk0
      exact hπ k i (Submodule.mem_sup_left hwA) (Ak i k ⊔ Bk i k).zero_mem
        (h0.trans (map_zero (π k)).symm)
    refine ⟨k, fun hdisj ↦ hπw0 ?_⟩
    have hmem : π k w ∈ A' i k ⊓ B' j k :=
      ⟨Submodule.mem_map_of_mem hwA, Submodule.mem_map_of_mem hwB⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hmem
    exact hmem
  have hU_fin : ∀ k : κ, Module.finrank F (U k) = a k + b k :=
    fun k ↦ Module.finrank_fin_fun F
  have hvol_dim : ∀ k : κ,
      Module.finrank F (⋀[F]^(Module.finrank F (U k)) (U k)) = Module.finrank F F := by
    intro k
    rw [exteriorPower.finrank_eq, Nat.choose_self, Module.finrank_self]
  let vol : ∀ k : κ, ⋀[F]^(Module.finrank F (U k)) (U k) ≃ₗ[F] F :=
    fun k ↦ LinearEquiv.ofFinrankEq _ _ (hvol_dim k)
  let bA : ∀ (i : ι) (k : κ), Module.Basis (Fin (a k)) F ↥(A' i k) :=
    fun i k ↦ Module.finBasisOfFinrankEq F ↥(A' i k) (hfin_A' i k)
  let bB : ∀ (j : ι) (k : κ), Module.Basis (Fin (b k)) F ↥(B' j k) :=
    fun j k ↦ Module.finBasisOfFinrankEq F ↥(B' j k) (hfin_B' j k)
  let ωA : ∀ (i : ι) (k : κ), ⋀[F]^(a k) (U k) :=
    fun i k ↦ exteriorPower.ιMulti F (a k) fun r ↦ (bA i k r : U k)
  let ωB : ∀ (j : ι) (k : κ), ⋀[F]^(b k) (U k) :=
    fun j k ↦ exteriorPower.ιMulti F (b k) fun r ↦ (bB j k r : U k)
  let x : ι → ⨂[F] k : κ, ⋀[F]^(a k) (U k) := fun i ↦ PiTensorProduct.tprod F (ωA i)
  let y : ι → ⨂[F] k : κ, ⋀[F]^(b k) (U k) := fun j ↦ PiTensorProduct.tprod F (ωB j)
  let Φ : (⨂[F] k : κ, ⋀[F]^(a k) (U k)) →ₗ[F]
      (⨂[F] k : κ, ⋀[F]^(b k) (U k)) →ₗ[F] F :=
    PiTensorProduct.dualDistrib ∘ₗ
      PiTensorProduct.map fun k ↦ exteriorPower.wedgePairing (vol k) (hU_fin k).symm
  have hpair : ∀ i j : ι, Φ (x i) (y j) =
      ∏ k : κ, exteriorPower.wedgePairing (vol k) (hU_fin k).symm (ωA i k) (ωB j k) := by
    intro i j
    simp only [Φ, x, y, LinearMap.comp_apply, PiTensorProduct.map_tprod,
      PiTensorProduct.dualDistrib_apply]
  have hli : LinearIndependent F x := by
    refine LinearIndependent.of_lowerTriangular_pairing Φ (x := x) (y := y)
      (fun i ↦ ?_) fun i j hij ↦ ?_
    · rw [hpair i i, Finset.prod_ne_zero_iff]
      intro k _
      exact (exteriorPower.wedgePairing_ιMulti_ne_zero_iff (vol k) (hU_fin k).symm
        (bA i k) (bB i k)).mpr (hdisj' i k)
    · obtain ⟨k, hk⟩ := hnot_disj' hij
      have hk0 : exteriorPower.wedgePairing (vol k) (hU_fin k).symm (ωA i k) (ωB j k) = 0 :=
        not_ne_iff.mp ((exteriorPower.wedgePairing_ιMulti_ne_zero_iff (vol k) (hU_fin k).symm
          (bA i k) (bB j k)).not.mpr hk)
      rw [hpair i j]
      exact Finset.prod_eq_zero (Finset.mem_univ k) hk0
  have : Module.Finite F (⨂[F] k : κ, ⋀[F]^(a k) (U k)) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun k ↦ Module.finBasis F (⋀[F]^(a k) (U k)))
  calc Fintype.card ι
    _ ≤ Module.finrank F (⨂[F] k : κ, ⋀[F]^(a k) (U k)) := hli.fintype_card_le_finrank
    _ = ∏ k : κ, (Module.finrank F (U k)).choose (a k) := PiTensorProduct.finrank_exteriorPower
    _ = ∏ k : κ, (a k + b k).choose (a k) :=
        Finset.prod_congr rfl fun k _ ↦ by rw [hU_fin k]

/-- Homogeneous product-binomial upper bound formulated directly with `[DirectSum.Decomposition W]`
and `DirectSum.SetLike.IsHomogeneous`. -/
theorem IsSkewBollobasSystem.card_le_prod_choose_of_isHomogeneous
    {F V ι κ : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LinearOrder ι] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A B : ι → Submodule F V} (hAB : IsSkewBollobasSystem A B)
    {W : κ → Submodule F V} [DirectSum.Decomposition W]
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {a b : κ → ℕ}
    (ha : ∀ i k, Module.finrank F ↥(A i ⊓ W k) = a k)
    (hb : ∀ i k, Module.finrank F ↥(B i ⊓ W k) = b k) :
    Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) :=
  hAB.card_le_prod_choose_of_isInternal (DirectSum.Decomposition.isInternal W)
    (fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (A i)).mp (hA_hom i))
    (fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (B i)).mp (hB_hom i))
    ha hb

/-- `Nat.card` form of `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isInternal` without
requiring a prior `[Fintype ι]` instance. -/
theorem IsSkewBollobasSystem.natCard_le_prod_choose_of_isInternal
    {F V ι κ : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A B : ι → Submodule F V} (hAB : IsSkewBollobasSystem A B)
    {W : κ → Submodule F V} (hW : DirectSum.IsInternal W)
    (hA_hom : ∀ i, (⨆ k, A i ⊓ W k) = A i) (hB_hom : ∀ i, (⨆ k, B i ⊓ W k) = B i)
    {a b : κ → ℕ}
    (ha : ∀ i k, Module.finrank F ↥(A i ⊓ W k) = a k)
    (hb : ∀ i k, Module.finrank F ↥(B i ⊓ W k) = b k) :
    Nat.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) := by
  have : Finite ι := hAB.finite_of_finiteDimensional
  let : Fintype ι := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact hAB.card_le_prod_choose_of_isInternal hW hA_hom hB_hom ha hb

/-- `Nat.card` form of `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isHomogeneous` without
requiring a prior `[Fintype ι]` instance. -/
theorem IsSkewBollobasSystem.natCard_le_prod_choose_of_isHomogeneous
    {F V ι κ : Type*} [Field F] [Infinite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A B : ι → Submodule F V} (hAB : IsSkewBollobasSystem A B)
    {W : κ → Submodule F V} [DirectSum.Decomposition W]
    (hA_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (A i))
    (hB_hom : ∀ i, DirectSum.SetLike.IsHomogeneous W (B i))
    {a b : κ → ℕ}
    (ha : ∀ i k, Module.finrank F ↥(A i ⊓ W k) = a k)
    (hb : ∀ i k, Module.finrank F ↥(B i ⊓ W k) = b k) :
    Nat.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) :=
  hAB.natCard_le_prod_choose_of_isInternal (DirectSum.Decomposition.isInternal W)
    (fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (A i)).mp (hA_hom i))
    (fun i ↦ (Submodule.isHomogeneous_iff_iSup_inf_eq W (B i)).mp (hB_hom i))
    ha hb

end HomogeneousProductBound

section SharpnessWitnesses

private theorem disjoint_span_singleton_of_coord_ne {n : ℕ} {u v : Fin n → ℚ}
    (i : Fin n) (hu0 : u i = 0) (hv0 : v i ≠ 0) :
    Disjoint (Submodule.span ℚ {u}) (Submodule.span ℚ {v}) := by
  rw [Submodule.disjoint_span_singleton]
  intro hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hci : c * u i = v i := by simpa [smul_eq_mul] using congrFun hc i
  rw [hu0, mul_zero] at hci
  exact False.elim (hv0 hci.symm)

private theorem disjoint_span_singleton_of_coords {n : ℕ} {u v : Fin n → ℚ}
    (i : Fin n) (hu0 : u i ≠ 0) (hv0 : v i = 0) :
    Disjoint (Submodule.span ℚ {u}) (Submodule.span ℚ {v}) :=
  (disjoint_span_singleton_of_coord_ne i hv0 hu0).symm

/-- Sharpness witness for `Submodule.IsSkewBollobasSystem.card_le_two_pow_finrank` on
`Fin 2 → ℚ`: four strictly skew subspace pairs attain the bound `2 ^ 2 = 4`. -/
theorem exists_isSkewBollobasSystem_sharp_two_pow :
    ∃ A B : Fin 4 → Submodule ℚ (Fin 2 → ℚ),
      IsSkewBollobasSystem A B ∧
        (∃ i j : Fin 4, i < j ∧ Disjoint (A j) (B i)) ∧
        Fintype.card (Fin 4) = 2 ^ Module.finrank ℚ (Fin 2 → ℚ) := by
  let e₀ : Fin 2 → ℚ := Pi.single 0 1
  let e₁ : Fin 2 → ℚ := Pi.single 1 1
  let d : Fin 2 → ℚ := e₀ + e₁
  let L₀ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₀}
  let L₁ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₁}
  let Ld : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {d}
  let A : Fin 4 → Submodule ℚ (Fin 2 → ℚ) := fun i ↦
    match i with
    | 0 => ⊤
    | 1 => L₀
    | 2 => Ld
    | 3 => ⊥
  let B : Fin 4 → Submodule ℚ (Fin 2 → ℚ) := fun i ↦
    match i with
    | 0 => ⊥
    | 1 => L₁
    | 2 => L₀
    | 3 => ⊤
  have he₀0 : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congrFun h 0
  have he₁0 : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congrFun h 1
  have hd0 : d ≠ 0 := fun h ↦ by simpa [d, e₀, e₁] using congrFun h 0
  have hL₀_L₁ : Disjoint L₀ L₁ :=
    disjoint_span_singleton_of_coord_ne 1 (by simp [e₀]) (by simp [e₁])
  have hLd_L₀ : Disjoint Ld L₀ :=
    disjoint_span_singleton_of_coords 1 (by simp [d, e₀, e₁]) (by simp [e₀])
  have hLd_L₁ : Disjoint Ld L₁ :=
    disjoint_span_singleton_of_coords 0 (by simp [d, e₀, e₁]) (by simp [e₁])
  have hmem_nd : ∀ {S T : Submodule ℚ (Fin 2 → ℚ)} {v : Fin 2 → ℚ},
      v ≠ 0 → v ∈ S → v ∈ T → ¬ Disjoint S T := fun hv0 hvS hvT hdisj ↦
    hv0 ((Submodule.mem_bot ℚ).mp (disjoint_iff.mp hdisj ▸ ⟨hvS, hvT⟩))
  refine ⟨A, B, isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩,
    ⟨1, 2, by decide, hLd_L₁⟩, ?_⟩
  · fin_cases i
    · exact disjoint_bot_right
    · exact hL₀_L₁
    · exact hLd_L₀
    · exact disjoint_bot_left
  · fin_cases i <;> fin_cases j
    all_goals
      try exact False.elim (by revert hij; decide)
    · exact hmem_nd he₁0 Submodule.mem_top (Submodule.subset_span rfl)
    · exact hmem_nd he₀0 Submodule.mem_top (Submodule.subset_span rfl)
    · exact hmem_nd he₀0 Submodule.mem_top Submodule.mem_top
    · exact hmem_nd he₀0 (Submodule.subset_span rfl) (Submodule.subset_span rfl)
    · exact hmem_nd he₀0 (Submodule.subset_span rfl) Submodule.mem_top
    · exact hmem_nd hd0 (Submodule.subset_span rfl) Submodule.mem_top
  · rw [Module.finrank_fin_fun]
    decide

private theorem sup_span_inf_left {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {W₀ W₁ : Submodule F V} (hd : Disjoint W₀ W₁) {u v : V} (hu : u ∈ W₀) (hv : v ∈ W₁) :
    (Submodule.span F {u} ⊔ Submodule.span F {v}) ⊓ W₀ = Submodule.span F {u} := by
  refine le_antisymm ?_ (le_inf le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hu))
  intro x ⟨hx_sup, hxW₀⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_sup
  have hyW₀ : y ∈ W₀ := (Submodule.span_singleton_le_iff_mem _ _).mpr hu hy
  have hzW₁ : z ∈ W₁ := (Submodule.span_singleton_le_iff_mem _ _).mpr hv hz
  have hzW₀ : z ∈ W₀ := by
    simpa only [add_sub_cancel_left] using W₀.sub_mem hxW₀ hyW₀
  have hz0 : z = 0 := (Submodule.mem_bot F).mp (disjoint_iff.mp hd ▸ ⟨hzW₀, hzW₁⟩)
  simpa [hz0] using hy

private theorem sup_span_inf_right {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {W₀ W₁ : Submodule F V} (hd : Disjoint W₀ W₁) {u v : V} (hu : u ∈ W₀) (hv : v ∈ W₁) :
    (Submodule.span F {u} ⊔ Submodule.span F {v}) ⊓ W₁ = Submodule.span F {v} := by
  rw [sup_comm]
  exact sup_span_inf_left hd.symm hv hu

private theorem disjoint_sup_span_pair {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {W₀ W₁ : Submodule F V} (hdW : Disjoint W₀ W₁) {u p v q : V}
    (hu : u ∈ W₀) (hp : p ∈ W₀) (hv : v ∈ W₁) (hq : q ∈ W₁)
    (hup : Disjoint (Submodule.span F {u}) (Submodule.span F {p}))
    (hvq : Disjoint (Submodule.span F {v}) (Submodule.span F {q})) :
    Disjoint (Submodule.span F {u} ⊔ Submodule.span F {v})
      (Submodule.span F {p} ⊔ Submodule.span F {q}) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x ⟨hxA, hxB⟩
  obtain ⟨xu, hxu, xv, hxv, rfl⟩ := Submodule.mem_sup.mp hxA
  obtain ⟨xp, hxp, xq, hxq, heq⟩ := Submodule.mem_sup.mp hxB
  have hdiffW₀ : xu - xp ∈ W₀ := W₀.sub_mem
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hu hxu)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hp hxp)
  have hdiffW₁ : xq - xv ∈ W₁ := W₁.sub_mem
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hq hxq)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv hxv)
  have hdiff_eq : xu - xp = xq - xv :=
    sub_eq_sub_iff_add_eq_add.mpr (heq.symm.trans (add_comm xp xq))
  have h0 : xu - xp = 0 := (Submodule.mem_bot F).mp
    (disjoint_iff.mp hdW ▸ ⟨hdiffW₀, hdiff_eq ▸ hdiffW₁⟩)
  have hxu_eq : xu = xp := sub_eq_zero.mp h0
  have hxv_eq : xv = xq := (sub_eq_zero.mp (hdiff_eq ▸ h0)).symm
  have hxu0 : xu = 0 := (Submodule.mem_bot F).mp
    (disjoint_iff.mp hup ▸ ⟨hxu, hxu_eq ▸ hxp⟩)
  have hxv0 : xv = 0 := (Submodule.mem_bot F).mp
    (disjoint_iff.mp hvq ▸ ⟨hxv, hxv_eq ▸ hxq⟩)
  simp [hxu0, hxv0]

private def sharpW₀ : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private def sharpW₁ : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' _ _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

private def sharpW : Fin 2 → Submodule ℚ (Fin 4 → ℚ)
  | 0 => sharpW₀
  | 1 => sharpW₁

private theorem isCompl_sharpW : IsCompl sharpW₀ sharpW₁ := by
  refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hx0, hx1⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · ext j
    fin_cases j <;> simp [hx0.1, hx0.2, hx1.1, hx1.2]
  · let y₀ : Fin 4 → ℚ := ![x 0, x 1, 0, 0]
    let y₁ : Fin 4 → ℚ := ![0, 0, x 2, x 3]
    have hy₀ : y₀ ∈ sharpW₀ := ⟨rfl, rfl⟩
    have hy₁ : y₁ ∈ sharpW₁ := ⟨rfl, rfl⟩
    have hxy : x = y₀ + y₁ := by
      ext j
      fin_cases j <;> simp [y₀, y₁]
    rw [hxy]
    exact Submodule.add_mem_sup hy₀ hy₁

private theorem isInternal_sharpW : DirectSum.IsInternal sharpW :=
  (DirectSum.isInternal_submodule_iff_isCompl sharpW (by decide : (0 : Fin 2) ≠ 1)
    (by ext k; fin_cases k <;> simp)).mpr isCompl_sharpW

private theorem finrank_sharpW (k : Fin 2) : Module.finrank ℚ (sharpW k) = 2 := by
  let eW₀ : (Fin 2 → ℚ) ≃ₗ[ℚ] sharpW₀ :=
    { toFun := fun v ↦ ⟨![v 0, v 1, 0, 0], ⟨rfl, rfl⟩⟩
      invFun := fun x ↦ ![x.val 0, x.val 1]
      map_add' := fun u v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      map_smul' := fun c v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun x ↦ Subtype.ext
        (by ext j; fin_cases j <;> simp [x.property.1, x.property.2]) }
  let eW₁ : (Fin 2 → ℚ) ≃ₗ[ℚ] sharpW₁ :=
    { toFun := fun v ↦ ⟨![0, 0, v 0, v 1], ⟨rfl, rfl⟩⟩
      invFun := fun x ↦ ![x.val 2, x.val 3]
      map_add' := fun u v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      map_smul' := fun c v ↦ Subtype.ext (by ext j; fin_cases j <;> simp)
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun x ↦ Subtype.ext
        (by ext j; fin_cases j <;> simp [x.property.1, x.property.2]) }
  fin_cases k
  · change Module.finrank ℚ sharpW₀ = 2
    rw [← eW₀.finrank_eq, Module.finrank_fin_fun]
  · change Module.finrank ℚ sharpW₁ = 2
    rw [← eW₁.finrank_eq, Module.finrank_fin_fun]

private def sharpU : Fin 4 → (Fin 4 → ℚ)
  | 0 => Pi.single 0 1
  | 1 => Pi.single 0 1
  | 2 => Pi.single 0 1 + Pi.single 1 1
  | 3 => Pi.single 0 1 + Pi.single 1 1

private def sharpV : Fin 4 → (Fin 4 → ℚ)
  | 0 => Pi.single 2 1
  | 1 => Pi.single 2 1 + Pi.single 3 1
  | 2 => Pi.single 2 1
  | 3 => Pi.single 2 1 + Pi.single 3 1

private def sharpP : Fin 4 → (Fin 4 → ℚ)
  | 0 => Pi.single 1 1
  | 1 => Pi.single 1 1
  | 2 => Pi.single 0 1
  | 3 => Pi.single 0 1

private def sharpQ : Fin 4 → (Fin 4 → ℚ)
  | 0 => Pi.single 3 1
  | 1 => Pi.single 2 1
  | 2 => Pi.single 3 1
  | 3 => Pi.single 2 1

private def sharpA (i : Fin 4) : Submodule ℚ (Fin 4 → ℚ) :=
  Submodule.span ℚ {sharpU i} ⊔ Submodule.span ℚ {sharpV i}

private def sharpB (i : Fin 4) : Submodule ℚ (Fin 4 → ℚ) :=
  Submodule.span ℚ {sharpP i} ⊔ Submodule.span ℚ {sharpQ i}

private theorem sharpU_mem (i : Fin 4) : sharpU i ∈ sharpW₀ := by
  fin_cases i <;> exact ⟨by simp [sharpU], by simp [sharpU]⟩

private theorem sharpP_mem (i : Fin 4) : sharpP i ∈ sharpW₀ := by
  fin_cases i <;> exact ⟨by simp [sharpP], by simp [sharpP]⟩

private theorem sharpV_mem (i : Fin 4) : sharpV i ∈ sharpW₁ := by
  fin_cases i <;> exact ⟨by simp [sharpV], by simp [sharpV]⟩

private theorem sharpQ_mem (i : Fin 4) : sharpQ i ∈ sharpW₁ := by
  fin_cases i <;> exact ⟨by simp [sharpQ], by simp [sharpQ]⟩

private theorem sharpU_ne (i : Fin 4) : sharpU i ≠ 0 := fun h ↦ by
  fin_cases i <;> simpa [sharpU] using congrFun h 0

private theorem sharpV_ne (i : Fin 4) : sharpV i ≠ 0 := fun h ↦ by
  fin_cases i <;> simpa [sharpV] using congrFun h 2

private theorem sharpP_ne (i : Fin 4) : sharpP i ≠ 0 := fun h ↦ by
  fin_cases i <;> first | simpa [sharpP] using congrFun h 1 | simpa [sharpP] using congrFun h 0

private theorem sharpQ_ne (i : Fin 4) : sharpQ i ≠ 0 := fun h ↦ by
  fin_cases i <;> first | simpa [sharpQ] using congrFun h 3 | simpa [sharpQ] using congrFun h 2

private theorem sharp_not_disjoint_lt {i j : Fin 4} (hij : i < j) :
    ¬ Disjoint (sharpA i) (sharpB j) := by
  have hmem : ∀ {x : Fin 4 → ℚ}, x ≠ 0 → x ∈ sharpA i → x ∈ sharpB j →
      ¬ Disjoint (sharpA i) (sharpB j) := fun hx0 hxA hxB hd ↦
    hx0 ((Submodule.mem_bot ℚ).mp (disjoint_iff.mp hd ▸ ⟨hxA, hxB⟩))
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  change i < j at hij
  rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j
  all_goals
    try exact False.elim (by omega)
  · exact hmem (sharpV_ne 0) (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))
  · exact hmem (sharpU_ne 0) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (sharpU_ne 0) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (sharpU_ne 1) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (sharpU_ne 1) (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_left (Submodule.subset_span rfl))
  · exact hmem (sharpV_ne 2) (Submodule.mem_sup_right (Submodule.subset_span rfl))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- Sharpness witness for `Submodule.IsSkewBollobasSystem.card_le_prod_choose_of_isInternal` on
`Fin 4 → ℚ` split as `W 0 ⊕ W 1` (`2 + 2`) with `a = ![1, 1]`, `b = ![1, 1]`: four strictly skew
homogeneous pairs attain `∏ k, (a k + b k).choose (a k) = 4`. -/
theorem exists_isSkewBollobasSystem_isInternal_sharp :
    ∃ (W : Fin 2 → Submodule ℚ (Fin 4 → ℚ))
      (A B : Fin 4 → Submodule ℚ (Fin 4 → ℚ))
      (a b : Fin 2 → ℕ),
      DirectSum.IsInternal W ∧
        (∀ k, Module.finrank ℚ (W k) = 2) ∧
        a = ![1, 1] ∧ b = ![1, 1] ∧
        IsSkewBollobasSystem A B ∧
        (∀ i, (⨆ k, A i ⊓ W k) = A i) ∧
        (∀ i, (⨆ k, B i ⊓ W k) = B i) ∧
        (∀ i k, Module.finrank ℚ ↥(A i ⊓ W k) = a k) ∧
        (∀ i k, Module.finrank ℚ ↥(B i ⊓ W k) = b k) ∧
        (∃ i j : Fin 4, i < j ∧ Disjoint (A j) (B i)) ∧
        Fintype.card (Fin 4) = ∏ k : Fin 2, (a k + b k).choose (a k) := by
  have hA0 : ∀ i, sharpA i ⊓ sharpW 0 = Submodule.span ℚ {sharpU i} :=
    fun i ↦ sup_span_inf_left isCompl_sharpW.disjoint (sharpU_mem i) (sharpV_mem i)
  have hA1 : ∀ i, sharpA i ⊓ sharpW 1 = Submodule.span ℚ {sharpV i} :=
    fun i ↦ sup_span_inf_right isCompl_sharpW.disjoint (sharpU_mem i) (sharpV_mem i)
  have hB0 : ∀ i, sharpB i ⊓ sharpW 0 = Submodule.span ℚ {sharpP i} :=
    fun i ↦ sup_span_inf_left isCompl_sharpW.disjoint (sharpP_mem i) (sharpQ_mem i)
  have hB1 : ∀ i, sharpB i ⊓ sharpW 1 = Submodule.span ℚ {sharpQ i} :=
    fun i ↦ sup_span_inf_right isCompl_sharpW.disjoint (sharpP_mem i) (sharpQ_mem i)
  have hup_disj : ∀ i, Disjoint (Submodule.span ℚ {sharpU i}) (Submodule.span ℚ {sharpP i}) := by
    intro i
    fin_cases i
    · exact disjoint_span_singleton_of_coords 0 (by simp [sharpU]) (by simp [sharpP])
    · exact disjoint_span_singleton_of_coords 0 (by simp [sharpU]) (by simp [sharpP])
    · exact disjoint_span_singleton_of_coords 1 (by simp [sharpU]) (by simp [sharpP])
    · exact disjoint_span_singleton_of_coords 1 (by simp [sharpU]) (by simp [sharpP])
  have hvq_disj : ∀ i, Disjoint (Submodule.span ℚ {sharpV i}) (Submodule.span ℚ {sharpQ i}) := by
    intro i
    fin_cases i
    · exact disjoint_span_singleton_of_coords 2 (by simp [sharpV]) (by simp [sharpQ])
    · exact disjoint_span_singleton_of_coords 3 (by simp [sharpV]) (by simp [sharpQ])
    · exact disjoint_span_singleton_of_coords 2 (by simp [sharpV]) (by simp [sharpQ])
    · exact disjoint_span_singleton_of_coords 3 (by simp [sharpV]) (by simp [sharpQ])
  have hA1B0 : Disjoint (sharpA 1) (sharpB 0) :=
    disjoint_sup_span_pair isCompl_sharpW.disjoint
      (sharpU_mem 1) (sharpP_mem 0) (sharpV_mem 1) (sharpQ_mem 0)
      (disjoint_span_singleton_of_coords 0 (by simp [sharpU]) (by simp [sharpP]))
      (disjoint_span_singleton_of_coords 2 (by simp [sharpV]) (by simp [sharpQ]))
  have hiSup_fin_two : ∀ f : Fin 2 → Submodule ℚ (Fin 4 → ℚ), (⨆ k, f k) = f 0 ⊔ f 1 := fun f ↦
    le_antisymm (iSup_le fun k ↦ by fin_cases k <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup f 0) (le_iSup f 1))
  refine ⟨sharpW, sharpA, sharpB, ![1, 1], ![1, 1], isInternal_sharpW, finrank_sharpW, rfl, rfl,
    isSkewBollobasSystem_iff.2 ⟨fun i ↦ ?_, fun _ _ hij ↦ sharp_not_disjoint_lt hij⟩,
    fun i ↦ ?_, fun i ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, ⟨0, 1, by decide, hA1B0⟩, ?_⟩
  · exact disjoint_sup_span_pair isCompl_sharpW.disjoint
      (sharpU_mem i) (sharpP_mem i) (sharpV_mem i) (sharpQ_mem i) (hup_disj i) (hvq_disj i)
  · rw [hiSup_fin_two, hA0 i, hA1 i]; rfl
  · rw [hiSup_fin_two, hB0 i, hB1 i]; rfl
  · rcases k with ⟨_ | _ | k, hk⟩
    · change Module.finrank ℚ ↥(sharpA i ⊓ sharpW 0) = 1
      rw [(LinearEquiv.ofEq _ _ (hA0 i)).finrank_eq, finrank_span_singleton (sharpU_ne i)]
    · change Module.finrank ℚ ↥(sharpA i ⊓ sharpW 1) = 1
      rw [(LinearEquiv.ofEq _ _ (hA1 i)).finrank_eq, finrank_span_singleton (sharpV_ne i)]
    · exact False.elim (by omega)
  · rcases k with ⟨_ | _ | k, hk⟩
    · change Module.finrank ℚ ↥(sharpB i ⊓ sharpW 0) = 1
      rw [(LinearEquiv.ofEq _ _ (hB0 i)).finrank_eq, finrank_span_singleton (sharpP_ne i)]
    · change Module.finrank ℚ ↥(sharpB i ⊓ sharpW 1) = 1
      rw [(LinearEquiv.ofEq _ _ (hB1 i)).finrank_eq, finrank_span_singleton (sharpQ_ne i)]
    · exact False.elim (by omega)
  · decide

end SharpnessWitnesses

end Submodule
