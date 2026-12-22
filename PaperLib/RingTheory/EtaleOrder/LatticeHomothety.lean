module

public import PaperLib.RingTheory.EtaleOrder.MonogenicDuality

public import Mathlib.GroupTheory.GroupAction.Quotient

import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice

/-!
# Relative Lattice Indices and Homothety Classes of Order Lattices

For a nonarchimedean local field $K$ with valuation ring $\mathcal{O}_K$ and residue cardinality
$q = |\kappa_K|$, and a finite family $(L_i)_{i \in \iota}$ of local field extensions of $K$ with
compatible valuations, this module develops the signed relative index exponent $e(M, N) \in
\mathbb{Z}$ for full $\mathcal{O}_K$-lattices (including Chasles additivity, $K$-automorphism
invariance, bilinear-form duality, and the unit-scaling valuation law in $\prod_i L_i$), proves in
arbitrary characteristic that finite-index $\Lambda$-submodules of $\Lambda$-lattices are full
$\Lambda$-lattices and that $\mathcal{H}(\Lambda)$ has finitely many $(\prod_i L_i)^\times$-
homothety classes, and establishes involutive duality and $(M^{\vee_\ell} \cap L^\times) /
\Gamma_M$ orbit parametrization on each homothety fiber.

## Main declarations

- `EtaleOrder.sublatticeExp`, `EtaleOrder.relLatticeExp`, `EtaleOrder.relLatticeExp_add`,
  `EtaleOrder.relLatticeExp_dualSubmodule`, `EtaleOrder.relLatticeExp_self_unit_smul`: signed
  relative lattice index exponent and its Chasles, duality, and unit-valuation laws.
- `EtaleOrder.OrderLattice`, `EtaleOrder.HomothetyClass`, `EtaleOrder.finite_homothetyClass`:
  $\Lambda$-lattices in $\prod_i L_i$, unit homothety classes, and finiteness of
  $\mathcal{H}(\Lambda)$.
- `EtaleOrder.dualOrderLattice`, `EtaleOrder.dualHomothetyEquiv`,
  `EtaleOrder.exists_rep_dualOrderLattice_le_prodIntegerOrder`: involutive $\ell$-duality on
  $\Lambda$-lattices and homothety classes and integral-dual representative selection.
- `EtaleOrder.submoduleToOrderLattice`, `EtaleOrder.homothetyFiberEquiv`,
  `EtaleOrder.natCard_quotient_homothetyFiberEquiv`: bijection between $(M^{\vee_\ell} \cap
  L^\times) / \Gamma_M$ and finite-index $\Lambda$-submodules of $\Lambda^{\vee_\ell}$ in $[M]$,
  with explicit $q$-power index formula.

## Source correspondence

- `sec:lh-lattice-homothety`: module overview of relative lattice indices and homothety classes.
- `def:lh-rel-exp-and-homothety`: `EtaleOrder.sublatticeExp`, `EtaleOrder.sublatticeExp_def`,
  `EtaleOrder.relLatticeExp`, `EtaleOrder.relLatticeExp_def`, `EtaleOrder.OrderLattice`,
  `EtaleOrder.OrderLattice.ext`, `EtaleOrder.instIsLatticeOrderLattice`,
  `EtaleOrder.instMulActionUnitsOrderLattice`, `EtaleOrder.mem_smul_orderLattice_iff`,
  `EtaleOrder.restrictScalars_smul_orderLattice`, `EtaleOrder.HomothetyClass`,
  `EtaleOrder.dualOrderLattice`, `EtaleOrder.mem_dualOrderLattice_iff`,
  `EtaleOrder.restrictScalars_dualOrderLattice`.
- `lem:lh-rel-exp-laws`: `Submodule.isLattice_inf`, `Submodule.isLattice_map_linearEquiv`,
  `Submodule.isLattice_dualSubmodule`, `Submodule.dualSubmodule_dualSubmodule_of_isSymm`,
  `EtaleOrder.natCard_quotient_eq_pow_sublatticeExp`, `EtaleOrder.sublatticeExp_add`,
  `EtaleOrder.relLatticeExp_self`, `EtaleOrder.relLatticeExp_of_le`,
  `EtaleOrder.relLatticeExp_swap`, `EtaleOrder.relLatticeExp_add`,
  `EtaleOrder.relLatticeExp_map_linearEquiv`, `EtaleOrder.relLatticeExp_dualSubmodule`,
  `LinearEquiv.unitMulLinearEquiv`, `EtaleOrder.isLattice_unit_smul`,
  `EtaleOrder.relLatticeExp_unit_smul`, `EtaleOrder.relLatticeExp_self_unit_smul`.
- `thm:lh-homothety-finiteness-and-orbits`: `EtaleOrder.isLattice_map_subtype_of_finite_quotient`,
  `EtaleOrder.isLattice_orderConductorSubmodule`, `EtaleOrder.exists_homothety_between_conductor`,
  `EtaleOrder.finite_homothetyClass`, `EtaleOrder.dualOrderLattice_dualOrderLattice`,
  `EtaleOrder.dualOrderLattice_smul`, `EtaleOrder.dualHomothetyEquiv`,
  `EtaleOrder.stabilizer_dualOrderLattice`, `EtaleOrder.stabilizer_smul_orderLattice`,
  `EtaleOrder.stabilizer_mem_prodIntegerOrder`,
  `EtaleOrder.exists_rep_dualOrderLattice_le_prodIntegerOrder`,
  `EtaleOrder.forall_mul_mem_dualOrderSubmodule_iff`, `EtaleOrder.submoduleToOrderLattice`,
  `EtaleOrder.homothetyFiber`, `EtaleOrder.dualUnitSet`,
  `EtaleOrder.instMulActionStabilizerDualUnitSet`, `EtaleOrder.homothetyFiberEquiv`,
  `EtaleOrder.natCard_quotient_homothetyFiberEquiv`,
  `EtaleOrder.natCard_homothetyClass_padic_three`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open ValuativeRel IsLocalRing
open scoped BigOperators Pointwise

local instance instValuativeExtensionSelfLH (A : Type*) [CommSemiring A] [ValuativeRel A] :
    ValuativeExtension A A where
  vle_iff_vle := Iff.rfl

local instance instNeZeroMaximalIdealPowLH {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (D : ℕ) : NeZero (𝓂[F] ^ D) :=
  ⟨pow_ne_zero D (IsDiscreteValuationRing.not_a_field 𝒪[F])⟩

/-! ### 1. Lattice closure properties and signed relative lattice exponent -/

namespace Submodule

section LatticeClosure

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The intersection of two full $\mathcal{O}_K$-lattices in $V$ is a full
$\mathcal{O}_K$-lattice. -/
theorem isLattice_inf {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] (M N : Submodule 𝒪[K] V)
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] :
    Submodule.IsFullLattice K (M ⊓ N) :=
  Submodule.IsFullLattice.inf K M N

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Image of a full $\mathcal{O}_K$-lattice under a $K$-linear equivalence is a full
$\mathcal{O}_K$-lattice. -/
theorem isLattice_map_linearEquiv {V W : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] [AddCommGroup W] [Module 𝒪[K] W] [Module K W]
    [IsScalarTower 𝒪[K] K W] (φ : V ≃ₗ[K] W) (M : Submodule 𝒪[K] V) [Submodule.IsFullLattice K M] :
    Submodule.IsFullLattice K (M.map (φ.toLinearMap.restrictScalars 𝒪[K])) where
  __ := Submodule.IsLattice.of_fg K ((Submodule.IsLattice.fg K M).map _)
  span_eq_top := eq_top_iff.mpr fun w _ ↦ by
    obtain ⟨r, hr0, hrv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K M
      Submodule.IsFullLattice.span_eq_top (φ.symm w)
    have hrK : (r : K) ≠ 0 := fun h ↦ hr0 (Subtype.ext h)
    have hmem : r • w ∈ M.map (φ.toLinearMap.restrictScalars 𝒪[K]) :=
      ⟨r • φ.symm w, hrv, by
        change φ (r • φ.symm w) = r • w
        rw [← IsScalarTower.algebraMap_smul K r, map_smul, φ.apply_symm_apply,
          IsScalarTower.algebraMap_smul K r]⟩
    have hs := Submodule.smul_mem
      (Submodule.span K (M.map (φ.toLinearMap.restrictScalars 𝒪[K]) : Set W)) (r : K)⁻¹
      (Submodule.subset_span hmem)
    have ha : (r : K) • w = r • w := IsScalarTower.algebraMap_smul K r w
    rwa [← ha, smul_smul, inv_mul_cancel₀ hrK, one_smul] at hs

/-- Dual of a full $\mathcal{O}_K$-lattice under a nondegenerate $K$-bilinear form is a full
$\mathcal{O}_K$-lattice. -/
theorem isLattice_dualSubmodule {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (M : Submodule 𝒪[K] V) [Submodule.IsFullLattice K M] :
    Submodule.IsFullLattice K (B.dualSubmodule M) := by
  have hfin : Module.Finite 𝒪[K] M := Submodule.IsLattice.finite K M
  have hfree : Module.Free 𝒪[K] M := Submodule.IsLattice.free K M
  classical
  let b0 := Module.Free.chooseBasis 𝒪[K] M
  let b := b0.extendOfIsFullLattice K
  let _ : Fintype (Module.Free.ChooseBasisIndex 𝒪[K] M) := Fintype.ofFinite _
  have hspan : B.dualSubmodule M = Submodule.span 𝒪[K] (Set.range (B.dualBasis hB b)) := by
    conv_lhs => rw [← b0.span_range_extendOfIsFullLattice (K := K)]
    exact B.dualSubmodule_span_of_basis hB b
  rw [hspan]
  exact Submodule.isFullLattice_span (Set.finite_range _) (B.dualBasis hB b).span_eq

/-- Double-duality $(M^{\vee_B})^{\vee_B} = M$ for a full $\mathcal{O}_K$-lattice under a
nondegenerate symmetric $K$-bilinear form $B$. -/
theorem dualSubmodule_dualSubmodule_of_isSymm {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    [Module K V] [IsScalarTower 𝒪[K] K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) (M : Submodule 𝒪[K] V) [Submodule.IsFullLattice K M] :
    B.dualSubmodule (B.dualSubmodule M) = M := by
  have hfin : Module.Finite 𝒪[K] M := Submodule.IsLattice.finite K M
  have hfree : Module.Free 𝒪[K] M := Submodule.IsLattice.free K M
  classical
  let b0 := Module.Free.chooseBasis 𝒪[K] M
  let b := b0.extendOfIsFullLattice K
  let _ : Fintype (Module.Free.ChooseBasisIndex 𝒪[K] M) := Fintype.ofFinite _
  let d := B.dualBasis hB b
  have hM : M = Submodule.span 𝒪[K] (Set.range b) := b0.span_range_extendOfIsFullLattice.symm
  have hD : B.dualSubmodule M = Submodule.span 𝒪[K] (Set.range d) := by
    conv_lhs => rw [hM]
    exact B.dualSubmodule_span_of_basis hB b
  have hdd : B.dualBasis hB d = b := by
    ext i
    apply eq_of_sub_eq_zero (hB.1 _ fun v ↦ ?_)
    rw [← d.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.BilinForm.sub_left, B.apply_dualBasis_left, hsymm.eq (b i) (d j),
      B.apply_dualBasis_left]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [hD, B.dualSubmodule_span_of_basis hB d, hdd, ← hM]

end LatticeClosure

end Submodule

namespace LinearEquiv

/-- $K$-linear equivalence of a commutative $K$-algebra $A$ given by multiplication by
$u \in A^\times$. -/
def unitMulLinearEquiv (K : Type*) [Field K] {A : Type*} [CommRing A] [Algebra K A]
    (u : Aˣ) : A ≃ₗ[K] A where
  toFun x := (u : A) * x
  invFun x := (↑u⁻¹ : A) * x
  map_add' x y := mul_add (u : A) x y
  map_smul' c x := by simp
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

end LinearEquiv

namespace EtaleOrder

noncomputable local instance instIsLatticeInfLH {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {V : Type*} [AddCommGroup V]
    [Module 𝒪[K] V] [Module K V] [IsScalarTower 𝒪[K] K V] (M N : Submodule 𝒪[K] V)
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] : Submodule.IsFullLattice K (M ⊓ N)
      :=
  Submodule.isLattice_inf M N

section RelativeLatticeExp

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private lemma range_inclusion_eq_submoduleOf {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    {M₁ M₂ : Submodule 𝒪[K] V} (hle : M₂ ≤ M₁) :
    LinearMap.range (Submodule.inclusion hle) = M₂.submoduleOf M₁ := by
  ext x
  simp only [LinearMap.mem_range, Submodule.submoduleOf, Submodule.mem_comap,
    Submodule.subtype_apply]
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩⟩

variable (K) in
/-- Nonnegative index exponent $e_0(M_1, M_2) = \mathrm{length}_{\mathcal{O}_K}(M_1 / M_2) \in
\mathbb{N}$ for $\mathcal{O}_K$-submodules $M_2 \le M_1$. -/
noncomputable def sublatticeExp {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    {M₁ M₂ : Submodule 𝒪[K] V} (hle : M₂ ≤ M₁) : ℕ :=
  (Module.length 𝒪[K] (M₁ ⧸ LinearMap.range (Submodule.inclusion hle))).toNat

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Explicit definition of `EtaleOrder.sublatticeExp`. -/
theorem sublatticeExp_def {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    {M₁ M₂ : Submodule 𝒪[K] V} (hle : M₂ ≤ M₁) :
    sublatticeExp K hle = (Module.length 𝒪[K] (M₁ ⧸ M₂.submoduleOf M₁)).toNat := by
  rw [sublatticeExp, range_inclusion_eq_submoduleOf hle]

/-- Cardinality formula $|M_1 / M_2| = |\kappa_K|^{e_0(M_1, M_2)}$ for full $\mathcal{O}_K$-lattices
$M_2 \le M_1$. -/
theorem natCard_quotient_eq_pow_sublatticeExp {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    [Module K V] [IsScalarTower 𝒪[K] K V] {M₁ M₂ : Submodule 𝒪[K] V}
    [Submodule.IsFullLattice K M₁] [Submodule.IsFullLattice K M₂] (hle : M₂ ≤ M₁) :
    Nat.card (M₁ ⧸ M₂.submoduleOf M₁) = (Nat.card 𝓀[K]) ^ sublatticeExp K hle := by
  obtain ⟨k, ⟨hcard, hlen⟩, -⟩ := existsUnique_natCard_quotient_eq_pow_length (K := K) hle
  rw [sublatticeExp_def, hlen, ENat.toNat_natCast, hcard]

/-- Tower additivity $e_0(M_1, M_3) = e_0(M_1, M_2) + e_0(M_2, M_3)$ for full
$\mathcal{O}_K$-lattices $M_3 \le M_2 \le M_1$. -/
theorem sublatticeExp_add {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] {M₁ M₂ M₃ : Submodule 𝒪[K] V}
    [Submodule.IsFullLattice K M₁] [Submodule.IsFullLattice K M₂] [Submodule.IsFullLattice K M₃]
    (h21 : M₂ ≤ M₁) (h32 : M₃ ≤ M₂) :
    sublatticeExp K (h32.trans h21) = sublatticeExp K h21 + sublatticeExp K h32 := by
  set N₁ := M₂.submoduleOf M₁
  set N₂ := M₃.submoduleOf M₁
  have hmul := Submodule.card_quotient_mul_card_quotient N₁ N₂ (fun _ hx ↦ h32 hx)
  let inc : M₂ →ₗ[𝒪[K]] M₁ :=
    { toFun := fun x ↦ ⟨x.val, h21 x.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let φ : M₂ →ₗ[𝒪[K]] (M₁ ⧸ N₂) := N₂.mkQ.comp inc
  have hker : LinearMap.ker φ = M₃.submoduleOf M₂ := by
    ext x; change N₂.mkQ (inc x) = 0 ↔ x.val ∈ M₃
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl
  have hran : LinearMap.range φ = Submodule.map N₂.mkQ N₁ := by
    ext y; simp only [φ, inc, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.val, h21 x.property⟩, x.property, hx⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨⟨z.val, hz⟩, hy⟩⟩
  let eqv := (Submodule.Quotient.equiv (M₃.submoduleOf M₂) (LinearMap.ker φ)
      (LinearEquiv.refl _ _) (by ext z; simp [hker])).trans
    (φ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hran))
  rw [← Nat.card_congr eqv.toEquiv] at hmul
  change Nat.card (M₂ ⧸ M₃.submoduleOf M₂) * Nat.card (M₁ ⧸ M₂.submoduleOf M₁) =
    Nat.card (M₁ ⧸ M₃.submoduleOf M₁) at hmul
  rw [natCard_quotient_eq_pow_sublatticeExp h32, natCard_quotient_eq_pow_sublatticeExp h21,
    natCard_quotient_eq_pow_sublatticeExp (h32.trans h21), ← pow_add, add_comm] at hmul
  exact Nat.pow_right_injective Finite.one_lt_card hmul.symm

variable (K) in
/-- Signed relative index exponent $e(M, N) = e_0(M, M \cap N) - e_0(N, M \cap N) \in \mathbb{Z}$
of two $\mathcal{O}_K$-submodules $M, N \subseteq V$. -/
noncomputable def relLatticeExp {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    (M N : Submodule 𝒪[K] V) : ℤ :=
  (sublatticeExp K (inf_le_left : M ⊓ N ≤ M) : ℤ) -
    (sublatticeExp K (inf_le_right : M ⊓ N ≤ N) : ℤ)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Explicit definition of `EtaleOrder.relLatticeExp`. -/
theorem relLatticeExp_def {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    (M N : Submodule 𝒪[K] V) :
    relLatticeExp K M N =
      (sublatticeExp K (inf_le_left : M ⊓ N ≤ M) : ℤ) -
        (sublatticeExp K (inf_le_right : M ⊓ N ≤ N) : ℤ) := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
@[simp, grind =]
theorem relLatticeExp_self {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    (M : Submodule 𝒪[K] V) :
    relLatticeExp K M M = 0 := sub_self _

/-- When $N \le M$, `relLatticeExp K M N` agrees with `sublatticeExp K hle`. -/
theorem relLatticeExp_of_le {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] {M N : Submodule 𝒪[K] V}
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] (hle : N ≤ M) :
    relLatticeExp K M N = (sublatticeExp K hle : ℤ) := by
  have h1 : sublatticeExp K (le_refl N) = 0 := by
    have hcard := natCard_quotient_eq_pow_sublatticeExp (K := K) (le_refl N)
    have htop : N.submoduleOf N = ⊤ := eq_top_iff.mpr fun x _ ↦ x.property
    rw [htop, Nat.card_unique] at hcard
    exact Nat.pow_right_injective Finite.one_lt_card (hcard.symm.trans (pow_zero _).symm)
  have hadd1 := sublatticeExp_add (K := K) (inf_le_left : M ⊓ N ≤ M)
    (le_inf hle (le_refl N) : N ≤ M ⊓ N)
  have hadd2 := sublatticeExp_add (K := K) (inf_le_right : M ⊓ N ≤ N)
    (le_inf hle (le_refl N) : N ≤ M ⊓ N)
  rw [relLatticeExp_def]
  omega

/-- **Chasles additivity of relative lattice exponents:** $e(M_1, M_3) = e(M_1, M_2) + e(M_2,
M_3)$. -/
theorem relLatticeExp_add {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] (M₁ M₂ M₃ : Submodule 𝒪[K] V)
    [Submodule.IsFullLattice K M₁] [Submodule.IsFullLattice K M₂] [Submodule.IsFullLattice K M₃] :
    relLatticeExp K M₁ M₃ = relLatticeExp K M₁ M₂ + relLatticeExp K M₂ M₃ := by
  let P := M₁ ⊓ M₂ ⊓ M₃
  have hrel : ∀ (A B : Submodule 𝒪[K] V) [Submodule.IsFullLattice K A] [Submodule.IsFullLattice K B]
      (hPA : P ≤ A) (hPB : P ≤ B),
      relLatticeExp K A B = (sublatticeExp K hPA : ℤ) - (sublatticeExp K hPB : ℤ) := by
    intro A B _ _ hPA hPB
    have h1 := sublatticeExp_add (K := K) (inf_le_left : A ⊓ B ≤ A) (le_inf hPA hPB)
    have h2 := sublatticeExp_add (K := K) (inf_le_right : A ⊓ B ≤ B) (le_inf hPA hPB)
    rw [relLatticeExp_def]; omega
  rw [hrel M₁ M₃ (inf_le_left.trans inf_le_left) inf_le_right,
    hrel M₁ M₂ (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right),
    hrel M₂ M₃ (inf_le_left.trans inf_le_right) inf_le_right]
  ring

/-- Antisymmetry $e(N, M) = -e(M, N)$. -/
theorem relLatticeExp_swap {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] (M N : Submodule 𝒪[K] V)
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] :
    relLatticeExp K N M = -relLatticeExp K M N := by
  have h0 := relLatticeExp_add (K := K) M N M
  rw [relLatticeExp_self] at h0
  omega

/-- $K$-linear equivalences preserve `relLatticeExp`. -/
theorem relLatticeExp_map_linearEquiv {V W : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] [AddCommGroup W] [Module 𝒪[K] W] [Module K W]
    [IsScalarTower 𝒪[K] K W] (φ : V ≃ₗ[K] W) (M N : Submodule 𝒪[K] V)
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] :
    relLatticeExp K (M.map (φ.toLinearMap.restrictScalars 𝒪[K]))
        (N.map (φ.toLinearMap.restrictScalars 𝒪[K])) =
      relLatticeExp K M N := by
  let _ := Submodule.isLattice_map_linearEquiv (K := K) φ M
  let _ := Submodule.isLattice_map_linearEquiv (K := K) φ N
  let φR : V ≃ₗ[𝒪[K]] W :=
    { toFun := φ
      invFun := φ.symm
      map_add' := φ.map_add'
      map_smul' := fun r v ↦ by
        rw [← IsScalarTower.algebraMap_smul K r, φ.map_smul, IsScalarTower.algebraMap_smul K r]
        rfl
      left_inv := φ.left_inv
      right_inv := φ.right_inv }
  have hsub : ∀ {A B : Submodule 𝒪[K] V} [Submodule.IsFullLattice K A] [Submodule.IsFullLattice K B]
      (hle : B ≤ A),
      sublatticeExp K (Submodule.map_mono hle :
          B.map (φ.toLinearMap.restrictScalars 𝒪[K]) ≤
            A.map (φ.toLinearMap.restrictScalars 𝒪[K])) =
        sublatticeExp K hle := by
    intro A B _ _ hle
    let _ := Submodule.isLattice_map_linearEquiv (K := K) φ A
    let _ := Submodule.isLattice_map_linearEquiv (K := K) φ B
    let eA : A ≃ₗ[𝒪[K]] A.map (φ.toLinearMap.restrictScalars 𝒪[K]) :=
      { toFun := fun x ↦ ⟨φ x.val, x.val, x.property, rfl⟩
        invFun := fun y ↦ ⟨φ.symm y.val, by
          obtain ⟨x, hx, hxy⟩ := y.property
          have hφx : φ x = y.val := hxy
          rwa [← hφx, φ.symm_apply_apply]⟩
        map_add' := fun x y ↦ Subtype.ext (φR.map_add x.val y.val)
        map_smul' := fun r x ↦ Subtype.ext (φR.map_smul r x.val)
        left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val) }
    have hmap : Submodule.map eA.toLinearMap (B.submoduleOf A) =
        (B.map (φ.toLinearMap.restrictScalars 𝒪[K])).submoduleOf
          (A.map (φ.toLinearMap.restrictScalars 𝒪[K])) := by
      ext y
      simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply, eA]
      constructor
      · rintro ⟨x, hxB, rfl⟩; exact ⟨x.val, hxB, rfl⟩
      · rintro ⟨x, hxB, hxy⟩
        have hxA : x ∈ A := by
          have hφx : φ x = y.val := hxy
          obtain ⟨x', hx', hx'y⟩ := y.property
          exact φ.injective (hφx.trans hx'y.symm) ▸ hx'
        exact ⟨⟨x, hxA⟩, hxB, Subtype.ext hxy⟩
    have hcard := Nat.card_congr (Submodule.Quotient.equiv _ _ eA hmap).toEquiv
    rw [natCard_quotient_eq_pow_sublatticeExp hle,
      natCard_quotient_eq_pow_sublatticeExp (Submodule.map_mono hle)] at hcard
    exact Nat.pow_right_injective Finite.one_lt_card hcard.symm
  let P := (M ⊓ N).map (φ.toLinearMap.restrictScalars 𝒪[K])
  let _ : Submodule.IsFullLattice K P := Submodule.isLattice_map_linearEquiv (K := K) φ (M ⊓ N)
  have h1 : relLatticeExp K (M.map (φ.toLinearMap.restrictScalars 𝒪[K])) P =
      (sublatticeExp K (inf_le_left : M ⊓ N ≤ M) : ℤ) := by
    rw [relLatticeExp_of_le (Submodule.map_mono inf_le_left), hsub inf_le_left]
  have h2 : relLatticeExp K (N.map (φ.toLinearMap.restrictScalars 𝒪[K])) P =
      (sublatticeExp K (inf_le_right : M ⊓ N ≤ N) : ℤ) := by
    rw [relLatticeExp_of_le (Submodule.map_mono inf_le_right), hsub inf_le_right]
  rw [relLatticeExp_add _ P (N.map (φ.toLinearMap.restrictScalars 𝒪[K])),
    relLatticeExp_swap (N.map (φ.toLinearMap.restrictScalars 𝒪[K])) P, h1, h2, relLatticeExp_def]
  ring

/-- **Bilinear duality of relative lattice exponents:** $e(N^{\vee_B}, M^{\vee_B}) = e(M, N)$. -/
theorem relLatticeExp_dualSubmodule {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V]
    [IsScalarTower 𝒪[K] K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (M N : Submodule 𝒪[K] V) [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] :
    relLatticeExp K (B.dualSubmodule N) (B.dualSubmodule M) = relLatticeExp K M N := by
  let _ := Submodule.isLattice_dualSubmodule hB M
  let _ := Submodule.isLattice_dualSubmodule hB N
  let _ := Submodule.isLattice_dualSubmodule hB (M ⊓ N)
  have hsub : ∀ {A C : Submodule 𝒪[K] V} [Submodule.IsFullLattice K A] [Submodule.IsFullLattice K C]
      (hle : C ≤ A),
      sublatticeExp K (B.dualSubmodule_anti hle) = sublatticeExp K hle := by
    intro A C _ _ hle
    let _ := Submodule.isLattice_dualSubmodule hB A
    let _ := Submodule.isLattice_dualSubmodule hB C
    have hcard := natCard_quotient_dualSubmodule_eq (K := K) hB hle
    rw [natCard_quotient_eq_pow_sublatticeExp (B.dualSubmodule_anti hle),
      natCard_quotient_eq_pow_sublatticeExp hle] at hcard
    exact Nat.pow_right_injective Finite.one_lt_card hcard
  rw [relLatticeExp_add (B.dualSubmodule N) (B.dualSubmodule (M ⊓ N)) (B.dualSubmodule M),
    relLatticeExp_swap (B.dualSubmodule (M ⊓ N)) (B.dualSubmodule N),
    relLatticeExp_of_le (B.dualSubmodule_anti (inf_le_right : M ⊓ N ≤ N)),
    relLatticeExp_of_le (B.dualSubmodule_anti (inf_le_left : M ⊓ N ≤ M)),
    hsub inf_le_right, hsub inf_le_left, relLatticeExp_def]
  ring

end RelativeLatticeExp

section ProductUnitScaling

variable {ι : Type*}
variable {K : Type*} [Field K] [ValuativeRel K]
variable {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

private lemma unit_smul_eq_map (u : (∀ i, L i)ˣ) (M : Submodule 𝒪[K] (∀ i, L i)) :
    (u : ∀ i, L i) • M =
      M.map ((LinearEquiv.unitMulLinearEquiv K u).toLinearMap.restrictScalars 𝒪[K]) := by
  ext x
  rw [Submodule.mem_smul_pointwise_iff_exists]
  rfl

/-- Scaling a full $\mathcal{O}_K$-lattice in $\prod_i L_i$ by $u \in (\prod_i L_i)^\times$ yields a
full $\mathcal{O}_K$-lattice. -/
theorem isLattice_unit_smul (u : (∀ i, L i)ˣ) (M : Submodule 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K M] :
    Submodule.IsFullLattice K ((u : ∀ i, L i) • M) := by
  rw [unit_smul_eq_map]
  exact Submodule.isLattice_map_linearEquiv (LinearEquiv.unitMulLinearEquiv K u) M

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Unit scaling preserves `relLatticeExp` on $\prod_i L_i$. -/
theorem relLatticeExp_unit_smul (u : (∀ i, L i)ˣ) (M N : Submodule 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K M] [Submodule.IsFullLattice K N] :
    relLatticeExp K ((u : ∀ i, L i) • M) ((u : ∀ i, L i) • N) = relLatticeExp K M N := by
  simp_rw [unit_smul_eq_map]
  exact relLatticeExp_map_linearEquiv (LinearEquiv.unitMulLinearEquiv K u) M N

variable [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

local instance instModuleFiniteKLLH (i : ι) : Module.Finite K (L i) :=
  TauCeti.finite_of_valuativeExtension K (L i)

/-- **Unit-valuation index law:** for any full $\mathcal{O}_K$-lattice $M \subseteq \prod_i L_i$ and
any $u \in (\prod_i L_i)^\times$ with $u \in \mathcal{O}_L$,
$e(M, u M) = \sum_{i \in \iota} f_i v_{L_i}(u_i)$. -/
theorem relLatticeExp_self_unit_smul [Fintype ι] (M : Submodule 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K M] (u : (∀ i, L i)ˣ) (hu : (u : ∀ i, L i) ∈ prodIntegerOrder K L) :
    relLatticeExp K M ((u : ∀ i, L i) • M) =
      ↑(∑ i : ι, TauCeti.inertiaDegree K (L i) *
        (IsDiscreteValuationRing.addVal 𝒪[L i] ⟨(u : ∀ j, L j) i, hu i⟩).toNat) := by
  let _ := isLattice_unit_smul u M
  set OL := (prodIntegerOrder K L).toSubmodule
  let _ := isLattice_unit_smul u OL
  have h_red : relLatticeExp K M ((u : ∀ i, L i) • M) =
      relLatticeExp K OL ((u : ∀ i, L i) • OL) := by
    rw [relLatticeExp_add M OL ((u : ∀ i, L i) • M),
      relLatticeExp_add OL ((u : ∀ i, L i) • OL) ((u : ∀ i, L i) • M),
      relLatticeExp_unit_smul u OL M, relLatticeExp_swap M OL]
    ring
  have hu_le : (u : ∀ i, L i) • OL ≤ OL := by
    rintro _ ⟨x, hx, rfl⟩
    exact (prodIntegerOrder K L).mul_mem hu hx
  rw [h_red, relLatticeExp_of_le hu_le]
  congr 1
  apply Nat.pow_right_injective (Finite.one_lt_card (α := 𝓀[K]))
  dsimp only
  rw [← natCard_quotient_eq_pow_sublatticeExp hu_le]
  let uO : ∀ i, 𝒪[L i] := fun i ↦ ⟨(u : ∀ j, L j) i, (mem_prodIntegerOrder_iff K L).mp hu i⟩
  let I : ∀ i, Submodule 𝒪[K] 𝒪[L i] :=
    fun i ↦ (Ideal.span ({uO i} : Set 𝒪[L i])).restrictScalars 𝒪[K]
  let e := (prodIntegerOrderEquiv K L).toLinearEquiv
  have hmap : Submodule.map e.toLinearMap (Submodule.pi Set.univ I) =
      ((u : ∀ i, L i) • OL).submoduleOf OL := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_const,
      Submodule.submoduleOf, Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists,
      I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      choose b hb using ha
      refine ⟨fun i ↦ (b i : L i), fun i ↦ (b i).property, funext fun i ↦ ?_⟩
      change (uO i : L i) * (b i : L i) = (a i : L i)
      rw [← Subring.coe_mul, ← hb i]
    · rintro ⟨x, hx, hux⟩
      refine ⟨fun i ↦ ⟨y.val i, y.property i⟩,
        fun i ↦ ⟨⟨x i, hx i⟩, Subtype.ext ?_⟩, Subtype.ext rfl⟩
      exact (congrFun hux i).symm
  classical
  let eqv := (Submodule.Quotient.equiv (Submodule.pi Set.univ I)
      (((u : ∀ i, L i) • OL).submoduleOf OL) e hmap).symm.trans (Submodule.quotientPi I)
  rw [Nat.card_congr eqv.toEquiv, Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hcard_i : Nat.card (𝒪[L i] ⧸ I i) = Nat.card (𝒪[L i] ⧸ Ideal.span ({uO i} : Set 𝒪[L i])) :=
    Nat.card_congr (Submodule.Quotient.restrictScalarsEquiv 𝒪[K]
      (Ideal.span ({uO i} : Set 𝒪[L i]))).toEquiv
  rw [hcard_i]
  have huO0 : uO i ≠ 0 := by
    intro h0
    have hmul : (u : ∀ j, L j) i * (↑u⁻¹ : ∀ j, L j) i = 1 := congrFun u.mul_inv i
    have hzi : (u : ∀ j, L j) i = 0 := congrArg Subtype.val h0
    rw [hzi, zero_mul] at hmul
    exact zero_ne_one hmul
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L i]
  obtain ⟨m, v, hmv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible huO0 hϖ
  have hm : (IsDiscreteValuationRing.addVal 𝒪[L i] (uO i)).toNat = m := by
    rw [hmv, IsDiscreteValuationRing.addVal_def' v hϖ m, ENat.toNat_natCast]
  have hspan : Ideal.span ({uO i} : Set 𝒪[L i]) = 𝓂[L i] ^ m := by
    rw [hmv, Ideal.span_singleton_mul_left_unit v.isUnit, ← Ideal.span_singleton_pow,
      ← hϖ.maximalIdeal_eq]
  rw [hm, hspan, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow,
    TauCeti.natCard_residueField K (L i), ← pow_mul]

end ProductUnitScaling

/-! ### 3. Order lattices, homothety classes, duality, and unit-orbit decomposition -/

section OrderLattices

variable {ι : Type*} (K : Type*) [Field K] [ValuativeRel K]
variable (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]

/-- A $\Lambda$-lattice in $\prod_i L_i$: a $\Lambda$-submodule whose restriction of scalars to
$\mathcal{O}_K$ is a full $\mathcal{O}_K$-lattice. -/
@[ext]
structure OrderLattice (Λ : Subalgebra 𝒪[K] (∀ i, L i)) where
  /-- Underlying $\Lambda$-submodule of $\prod_i L_i$. -/
  toSubmodule : Submodule Λ (∀ i, L i)
  /-- Full $\mathcal{O}_K$-lattice property of the underlying $\mathcal{O}_K$-submodule. -/
  isLattice : Submodule.IsFullLattice K (toSubmodule.restrictScalars 𝒪[K])

variable {K L}

scoped instance instIsLatticeOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (M : OrderLattice K L Λ) :
    Submodule.IsFullLattice K (M.toSubmodule.restrictScalars 𝒪[K]) :=
  M.isLattice

/-- Multiplicative scaling action of $(\prod_i L_i)^\times$ on $\Lambda$-lattices in
$\prod_i L_i$. -/
instance instMulActionUnitsOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)} :
    MulAction (∀ i, L i)ˣ (OrderLattice K L Λ) where
  smul u M :=
    let S : Submodule Λ (∀ i, L i) :=
      { carrier := {x : ∀ i, L i | (↑u⁻¹ : ∀ i, L i) * x ∈ M.toSubmodule}
        zero_mem' := by simp
        add_mem' {x y} hx hy := by
          change (↑u⁻¹ : ∀ i, L i) * (x + y) ∈ M.toSubmodule
          rw [mul_add]
          exact M.toSubmodule.add_mem hx hy
        smul_mem' a x hx := by
          change (↑u⁻¹ : ∀ i, L i) * (a • x) ∈ M.toSubmodule
          rw [Algebra.smul_def, Subalgebra.algebraMap_apply, mul_left_comm]
          exact M.toSubmodule.smul_mem a hx }
    have hS : S.restrictScalars 𝒪[K] =
        (u : ∀ i, L i) • (M.toSubmodule.restrictScalars 𝒪[K]) := by
      ext x
      rw [Submodule.mem_smul_pointwise_iff_exists]
      constructor
      · intro hx
        exact ⟨(↑u⁻¹ : ∀ i, L i) * x, hx, by simp [smul_eq_mul, ← mul_assoc]⟩
      · rintro ⟨y, hy, rfl⟩
        change (↑u⁻¹ : ∀ i, L i) * ((u : ∀ i, L i) * y) ∈ M.toSubmodule
        simpa [← mul_assoc] using hy
    ⟨S, hS ▸ isLattice_unit_smul u (M.toSubmodule.restrictScalars 𝒪[K])⟩
  one_smul M := OrderLattice.ext <| Submodule.ext fun x ↦ by
    change (1 : ∀ i, L i) * x ∈ M.toSubmodule ↔ x ∈ M.toSubmodule
    simp
  mul_smul u v M := OrderLattice.ext <| Submodule.ext fun x ↦ by
    change (↑((u * v)⁻¹) : ∀ i, L i) * x ∈ M.toSubmodule ↔
      (↑v⁻¹ : ∀ i, L i) * ((↑u⁻¹ : ∀ i, L i) * x) ∈ M.toSubmodule
    rw [mul_inv_rev, Units.val_mul, mul_assoc]

@[simp, grind =]
theorem mem_smul_orderLattice_iff {Λ : Subalgebra 𝒪[K] (∀ i, L i)} (u : (∀ i, L i)ˣ)
    (M : OrderLattice K L Λ) {x : ∀ i, L i} :
    x ∈ (u • M).toSubmodule ↔ (↑u⁻¹ : ∀ i, L i) * x ∈ M.toSubmodule :=
  Iff.rfl

@[simp, grind =]
theorem restrictScalars_smul_orderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)} (u : (∀ i, L i)ˣ)
    (M : OrderLattice K L Λ) :
    (u • M).toSubmodule.restrictScalars 𝒪[K] =
      (u : ∀ i, L i) • (M.toSubmodule.restrictScalars 𝒪[K]) := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_smul_orderLattice_iff,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hx
    exact ⟨(↑u⁻¹ : ∀ i, L i) * x, hx, by simp [smul_eq_mul, ← mul_assoc]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [smul_eq_mul, ← mul_assoc] using hy

variable (K L) in
/-- The set $\mathcal{H}(\Lambda)$ of $(\prod_i L_i)^\times$-homothety classes of
$\Lambda$-lattices in $\prod_i L_i$. -/
abbrev HomothetyClass (Λ : Subalgebra 𝒪[K] (∀ i, L i)) : Type _ :=
  MulAction.orbitRel.Quotient (∀ i, L i)ˣ (OrderLattice K L Λ)

/-- Unit scaling preserves the stabilizer subgroup of a $\Lambda$-lattice. -/
theorem stabilizer_smul_orderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)} (u : (∀ i, L i)ˣ)
    (M : OrderLattice K L Λ) :
    MulAction.stabilizer (∀ i, L i)ˣ (u • M) = MulAction.stabilizer (∀ i, L i)ˣ M := by
  simp

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- Dual of a $\Lambda$-lattice $M$ under a nondegenerate pairing $(x, y) \mapsto \ell(x y)$,
again bundled as a $\Lambda$-lattice. -/
noncomputable def dualOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) : OrderLattice K L Λ where
  toSubmodule :=
    { carrier := {x : ∀ i, L i | ∀ y ∈ M.toSubmodule, ℓ (x * y) ∈ (1 : Submodule 𝒪[K] K)}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun hx hy z hz ↦ by simpa [add_mul] using add_mem (hx z hz) (hy z hz)
      smul_mem' := fun a x hx z hz ↦ by
        rw [Algebra.smul_def, Subalgebra.algebraMap_apply,
          show a.val * x * z = x * (a.val * z) by ring]
        exact hx (a.val * z) (M.toSubmodule.smul_mem a hz) }
  isLattice := Submodule.isLattice_dualSubmodule hB (M.toSubmodule.restrictScalars 𝒪[K])

@[simp, grind =]
theorem mem_dualOrderLattice_iff {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) {x : ∀ i, L i} :
    x ∈ (dualOrderLattice hB M).toSubmodule ↔
      ∀ y ∈ M.toSubmodule, ℓ (x * y) ∈ (1 : Submodule 𝒪[K] K) :=
  Iff.rfl

@[simp, grind =]
theorem restrictScalars_dualOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) :
    (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K] =
      ℓ.mulBilinForm.dualSubmodule (M.toSubmodule.restrictScalars 𝒪[K]) :=
  rfl

/-- Double-duality $(M^{\vee_\ell})^{\vee_\ell} = M$ on $\Lambda$-lattices. -/
@[simp, grind =]
theorem dualOrderLattice_dualOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) :
    dualOrderLattice hB (dualOrderLattice hB M) = M := by
  ext x
  have hsymm : ℓ.mulBilinForm.IsSymm :=
    (LinearMap.isSymm_mulBilinForm_iff ℓ).mpr fun a b ↦ congrArg ℓ (mul_comm a b)
  have h := Submodule.dualSubmodule_dualSubmodule_of_isSymm hB hsymm
    (M.toSubmodule.restrictScalars 𝒪[K])
  change x ∈ (dualOrderLattice hB (dualOrderLattice hB M)).toSubmodule.restrictScalars 𝒪[K] ↔
    x ∈ M.toSubmodule.restrictScalars 𝒪[K]
  rw [restrictScalars_dualOrderLattice, restrictScalars_dualOrderLattice, h]

/-- Dualizing a unit-scaled $\Lambda$-lattice $u \cdot M$ scales the dual by $u^{-1}$. -/
@[simp, grind =]
theorem dualOrderLattice_smul {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (u : (∀ i, L i)ˣ) (M : OrderLattice K L Λ) :
    dualOrderLattice hB (u • M) = u⁻¹ • dualOrderLattice hB M := by
  ext x
  simp only [mem_dualOrderLattice_iff, mem_smul_orderLattice_iff, inv_inv]
  constructor
  · intro hx m hm
    have hmul : (u : ∀ i, L i) * x * m = x * ((u : ∀ i, L i) * m) := by ring
    rw [hmul]
    exact hx ((u : ∀ i, L i) * m) (by simpa [← mul_assoc] using hm)
  · intro hx y hy
    have hmul : x * y = (u : ∀ i, L i) * x * ((↑u⁻¹ : ∀ i, L i) * y) := by
      calc x * y = ((u : ∀ i, L i) * (↑u⁻¹ : ∀ i, L i)) * (x * y) := by simp
        _ = (u : ∀ i, L i) * x * ((↑u⁻¹ : ∀ i, L i) * y) := by ring
    rw [hmul]
    exact hx ((↑u⁻¹ : ∀ i, L i) * y) hy

/-- Involutive duality $[M] \mapsto [M^{\vee_\ell}]$ on homothety classes
$\mathcal{H}(\Lambda)$. -/
noncomputable def dualHomothetyEquiv {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate) :
    HomothetyClass K L Λ ≃ HomothetyClass K L Λ where
  toFun := Quotient.lift (fun M ↦ Quotient.mk'' (dualOrderLattice hB M)) fun M₁ M₂ h ↦ by
    obtain ⟨u, rfl⟩ := h
    exact Quotient.sound ⟨u⁻¹, (dualOrderLattice_smul hB u M₂).symm⟩
  invFun := Quotient.lift (fun M ↦ Quotient.mk'' (dualOrderLattice hB M)) fun M₁ M₂ h ↦ by
    obtain ⟨u, rfl⟩ := h
    exact Quotient.sound ⟨u⁻¹, (dualOrderLattice_smul hB u M₂).symm⟩
  left_inv C := by
    induction C using Quotient.inductionOn with | h M =>
    change Quotient.mk'' (dualOrderLattice hB (dualOrderLattice hB M)) = Quotient.mk'' M
    rw [dualOrderLattice_dualOrderLattice]
  right_inv C := by
    induction C using Quotient.inductionOn with | h M =>
    change Quotient.mk'' (dualOrderLattice hB (dualOrderLattice hB M)) = Quotient.mk'' M
    rw [dualOrderLattice_dualOrderLattice]

/-- Duality preserves the unit stabilizer subgroup: $\Gamma_{M^{\vee_\ell}} = \Gamma_M$. -/
@[simp, grind =]
theorem stabilizer_dualOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) :
    MulAction.stabilizer (∀ i, L i)ˣ (dualOrderLattice hB M) =
      MulAction.stabilizer (∀ i, L i)ˣ M := by
  ext g
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have h1 := congrArg (dualOrderLattice hB) hg
    rw [dualOrderLattice_smul, dualOrderLattice_dualOrderLattice] at h1
    have h2 := congrArg (g • ·) h1
    simpa [smul_smul] using h2.symm
  · intro hg
    have hinv : g⁻¹ • M = M := by
      have h1 := congrArg (g⁻¹ • ·) hg
      simpa [smul_smul] using h1.symm
    have h2 := congrArg (dualOrderLattice hB) hinv
    simpa [dualOrderLattice_smul] using h2

/-- A multiplier $w \in \prod_i L_i$ maps a $\Lambda$-lattice $M$ into $\Lambda^{\vee_\ell}$ if
and only if $w \in M^{\vee_\ell}$. -/
theorem forall_mul_mem_dualOrderSubmodule_iff {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) (w : ∀ i, L i) :
    (∀ m ∈ M.toSubmodule, w * m ∈ Subalgebra.dualOrderSubmodule ℓ Λ) ↔
      w ∈ (dualOrderLattice hB M).toSubmodule := by
  simp only [Subalgebra.mem_dualOrderSubmodule_iff, mem_dualOrderLattice_iff]
  constructor
  · intro h m hm
    simpa using h m hm 1 Λ.one_mem
  · intro h m hm a ha
    have heq : w * m * a = w * ((⟨a, ha⟩ : Λ) • m) := by
      rw [Algebra.smul_def, Subalgebra.algebraMap_apply]; ring
    rw [heq]
    exact h _ (M.toSubmodule.smul_mem ⟨a, ha⟩ hm)

/-- Every finite-index $\Lambda$-submodule $J \subseteq W$ of a $\Lambda$-lattice $W$ is itself a
full $\mathcal{O}_K$-lattice in $\prod_i L_i$ (valid in arbitrary characteristic). -/
theorem isLattice_map_subtype_of_finite_quotient {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (W : Submodule Λ (∀ i, L i)) [Submodule.IsFullLattice K (W.restrictScalars 𝒪[K])]
    (J : Submodule Λ W) [Finite (W ⧸ J)] :
    Submodule.IsFullLattice K ((J.map W.subtype).restrictScalars 𝒪[K]) where
  __ := Submodule.IsLattice.mono K (N := W.restrictScalars 𝒪[K])
    (by rintro _ ⟨y, _, rfl⟩; exact y.property)
  span_eq_top := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨r, hr0, hrx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K
      (W.restrictScalars 𝒪[K]) Submodule.IsFullLattice.span_eq_top x
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    let mkW : ℕ → W := fun k ↦
      ⟨(ϖ ^ k) • (r • x), (W.restrictScalars 𝒪[K]).smul_mem (ϖ ^ k) hrx⟩
    let f : ℕ → W ⧸ J := fun k ↦ Submodule.Quotient.mk (mkW k)
    obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hsub_mem : mkW k₁ - mkW k₂ ∈ J := (Submodule.Quotient.eq J).mp heq
    have hpow_ne : ϖ ^ k₁ ≠ ϖ ^ k₂ := by
      intro hpow
      have hval := congrArg (IsDiscreteValuationRing.addVal 𝒪[K]) hpow
      rw [hϖ.addVal_pow, hϖ.addVal_pow] at hval
      exact hne (Nat.cast_injective hval)
    let s : 𝒪[K] := (ϖ ^ k₁ - ϖ ^ k₂) * r
    have hs0 : (s : K) ≠ 0 :=
      fun h ↦ mul_ne_zero (sub_ne_zero.mpr hpow_ne) hr0 (Subtype.ext h)
    have hs_mem : s • x ∈ (J.map W.subtype).restrictScalars 𝒪[K] := by
      refine ⟨mkW k₁ - mkW k₂, hsub_mem, ?_⟩
      change (ϖ ^ k₁) • (r • x) - (ϖ ^ k₂) • (r • x) = ((ϖ ^ k₁ - ϖ ^ k₂) * r) • x
      rw [← sub_smul, ← mul_smul]
    have hspan := Submodule.smul_mem
      (Submodule.span K ((J.map W.subtype).restrictScalars 𝒪[K] : Set (∀ i, L i))) (s : K)⁻¹
      (Submodule.subset_span hs_mem)
    have ha : (s : K) • x = s • x := IsScalarTower.algebraMap_smul K s x
    rwa [← ha, smul_smul, inv_mul_cancel₀ hs0, one_smul] at hspan

/-- View a finite-index $\Lambda$-submodule $J \subseteq W$ of a $\Lambda$-lattice $W$ as a
$\Lambda$-lattice in $\prod_i L_i$. -/
noncomputable def submoduleToOrderLattice {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (W : Submodule Λ (∀ i, L i)) [Submodule.IsFullLattice K (W.restrictScalars 𝒪[K])]
    (J : Submodule.finiteIndexSubmodules Λ W) : OrderLattice K L Λ where
  toSubmodule := J.val.map W.subtype
  isLattice :=
    have : Finite (W ⧸ J.val) := J.property
    isLattice_map_subtype_of_finite_quotient W J.val

variable (K L) in
/-- The fiber of finite-index $\Lambda$-submodules of $\Lambda^{\vee_\ell}$ lying in a given
homothety class $\mathcal{C} \in \mathcal{H}(\Lambda)$. -/
noncomputable abbrev homothetyFiber (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) (C : HomothetyClass K L Λ) : Type _ :=
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  {J : Submodule.finiteIndexSubmodules Λ (Subalgebra.dualOrderSubmodule ℓ Λ) //
    Quotient.mk'' (submoduleToOrderLattice (Subalgebra.dualOrderSubmodule ℓ Λ) J) = C}

/-- The set $M^{\vee_\ell} \cap (\prod_i L_i)^\times$ of unit multipliers in the dual of $M$. -/
abbrev dualUnitSet {Λ : Subalgebra 𝒪[K] (∀ i, L i)} {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) (M : OrderLattice K L Λ) : Type _ :=
  {w : (∀ i, L i)ˣ // (w : ∀ i, L i) ∈ (dualOrderLattice hB M).toSubmodule}

/-- Multiplicative action of the unit stabilizer $\Gamma_M$ on $M^{\vee_\ell} \cap
(\prod_i L_i)^\times$. -/
instance instMulActionStabilizerDualUnitSet {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    {ℓ : (∀ i, L i) →ₗ[K] K} (hB : ℓ.mulBilinForm.Nondegenerate)
    (M : OrderLattice K L Λ) :
    MulAction (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M) where
  smul g w := ⟨g.val * w.val, by
    have hg : g.val • dualOrderLattice hB M = dualOrderLattice hB M := by
      have hg' : g.val ∈ MulAction.stabilizer (∀ i, L i)ˣ (dualOrderLattice hB M) :=
        (stabilizer_dualOrderLattice hB M).symm ▸ g.property
      exact hg'
    have hmem : ((g.val * w.val : (∀ i, L i)ˣ) : ∀ i, L i) ∈
        (g.val • dualOrderLattice hB M).toSubmodule := by
      rw [mem_smul_orderLattice_iff, Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
      exact w.property
    rwa [hg] at hmem⟩
  one_smul w := Subtype.ext (one_mul w.val)
  mul_smul g₁ g₂ w := Subtype.ext (mul_assoc g₁.val g₂.val w.val)

/-- **Homothety fiber orbit bijection:** for any representative $M \in \mathcal{C}$, $[w] \mapsto
w M$ induces a bijection $(M^{\vee_\ell} \cap L^\times) / \Gamma_M \simeq \{J \in
\mathcal{S}_\Lambda(\Lambda^{\vee_\ell}) \mid [J] = \mathcal{C}\}$. -/
noncomputable def homothetyFiberEquiv (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) {C : HomothetyClass K L Λ}
    (M : OrderLattice K L Λ) (hMC : Quotient.mk'' M = C) :
    MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M) ≃
      homothetyFiber K L Λ hB C :=
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  let toFiber : dualUnitSet hB M → homothetyFiber K L Λ hB C := fun w ↦
    have hle : (w.val • M).toSubmodule ≤ Subalgebra.dualOrderSubmodule ℓ Λ := fun x hx ↦ by
      have hx' : (↑w.val⁻¹ : ∀ i, L i) * x ∈ M.toSubmodule := hx
      have hmul := (forall_mul_mem_dualOrderSubmodule_iff hB M w.val).mpr w.property _ hx'
      simpa [← mul_assoc] using hmul
    let Jw : Submodule Λ (Subalgebra.dualOrderSubmodule ℓ Λ) :=
      (w.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ)
    have hfin : Finite (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ Jw) := by
      have hleO : (w.val • M).toSubmodule.restrictScalars 𝒪[K] ≤
          (Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K] := hle
      have hcard : Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ Jw) =
          (Nat.card 𝓀[K]) ^ sublatticeExp K hleO := by
        have eQ : (Subalgebra.dualOrderSubmodule ℓ Λ ⧸ Jw) ≃
            (((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) ⧸
              ((w.val • M).toSubmodule.restrictScalars 𝒪[K]).submoduleOf
                ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])) :=
          Quotient.congr (Equiv.refl _) fun _ _ ↦ Iff.rfl
        rw [Nat.card_congr eQ]
        exact natCard_quotient_eq_pow_sublatticeExp hleO
      exact Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (Nat.card_pos (α := 𝓀[K])).ne')
    have hmap : Jw.map (Subalgebra.dualOrderSubmodule ℓ Λ).subtype = (w.val • M).toSubmodule := by
      ext x
      simp only [Jw, Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
        Submodule.subtype_apply]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
    ⟨⟨Jw, hfin⟩, by
      have heq : submoduleToOrderLattice (Subalgebra.dualOrderSubmodule ℓ Λ) (⟨Jw, hfin⟩ :
          Submodule.finiteIndexSubmodules Λ (Subalgebra.dualOrderSubmodule ℓ Λ)) = w.val • M :=
        OrderLattice.ext hmap
      rw [heq]
      exact (Quotient.sound (s := MulAction.orbitRel (∀ i, L i)ˣ (OrderLattice K L Λ))
        ⟨w.val, rfl⟩).trans hMC⟩
  let φ : MulAction.orbitRel.Quotient (MulAction.stabilizer (∀ i, L i)ˣ M) (dualUnitSet hB M) →
      homothetyFiber K L Λ hB C :=
    Quotient.lift toFiber fun w₁ w₂ h ↦ by
      obtain ⟨g, hg⟩ := h
      have hw : w₁.val = g.val * w₂.val := (congrArg Subtype.val hg).symm
      have hsmul : w₁.val • M = w₂.val • M := by
        have hgm : g.val • M = M := g.property
        rw [hw, mul_comm, mul_smul, hgm]
      apply Subtype.ext; apply Subtype.ext
      change (w₁.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) =
        (w₂.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ)
      rw [hsmul]
  Equiv.ofBijective φ ⟨fun o₁ o₂ hφ ↦ by
    induction o₁ using Quotient.inductionOn with | h w₁ =>
    induction o₂ using Quotient.inductionOn with | h w₂ =>
    have hJ : (w₁.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) =
        (w₂.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) :=
      congrArg (fun x : homothetyFiber K L Λ hB C ↦ x.val.val) hφ
    have hle₁ : (w₁.val • M).toSubmodule ≤ Subalgebra.dualOrderSubmodule ℓ Λ := fun x hx ↦ by
      simpa [← mul_assoc] using
        (forall_mul_mem_dualOrderSubmodule_iff hB M w₁.val).mpr w₁.property _ hx
    have hle₂ : (w₂.val • M).toSubmodule ≤ Subalgebra.dualOrderSubmodule ℓ Λ := fun x hx ↦ by
      simpa [← mul_assoc] using
        (forall_mul_mem_dualOrderSubmodule_iff hB M w₂.val).mpr w₂.property _ hx
    have heqM : w₁.val • M = w₂.val • M := by
      ext x
      constructor
      · intro hx
        have h1 : (⟨x, hle₁ hx⟩ : Subalgebra.dualOrderSubmodule ℓ Λ) ∈
            (w₁.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) := hx
        rw [hJ] at h1
        exact h1
      · intro hx
        have h2 : (⟨x, hle₂ hx⟩ : Subalgebra.dualOrderSubmodule ℓ Λ) ∈
            (w₂.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) := hx
        rw [← hJ] at h2
        exact h2
    have hstab : w₁.val * w₂.val⁻¹ ∈ MulAction.stabilizer (∀ i, L i)ˣ M := by
      change (w₁.val * w₂.val⁻¹) • M = M
      rw [mul_comm, mul_smul, heqM, ← mul_smul, inv_mul_cancel, one_smul]
    exact Quotient.sound ⟨⟨w₁.val * w₂.val⁻¹, hstab⟩, Subtype.ext <| by
      change (w₁.val * w₂.val⁻¹) * w₂.val = w₁.val
      simp⟩,
  fun J ↦ by
    have hrel : Quotient.mk'' (submoduleToOrderLattice (Subalgebra.dualOrderSubmodule ℓ Λ) J.val) =
        Quotient.mk'' M := J.property.trans hMC.symm
    obtain ⟨u, hu⟩ := Quotient.eq''.mp hrel
    have hu' : u • M = submoduleToOrderLattice (Subalgebra.dualOrderSubmodule ℓ Λ) J.val := hu
    have hu_mem : (u : ∀ i, L i) ∈ (dualOrderLattice hB M).toSubmodule := by
      rw [← forall_mul_mem_dualOrderSubmodule_iff hB M]
      intro m hm
      have h1 : (u : ∀ i, L i) * m ∈ (u • M).toSubmodule := by
        rw [mem_smul_orderLattice_iff]; simpa [← mul_assoc] using hm
      rw [hu'] at h1
      obtain ⟨y, _, hyx⟩ := h1
      exact hyx ▸ y.property
    refine ⟨⟦⟨u, hu_mem⟩⟧, Subtype.ext <| Subtype.ext ?_⟩
    change (u • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ) = J.val.val
    rw [hu']
    ext y
    simp only [submoduleToOrderLattice, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.subtype_apply, Submodule.mem_map]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ (Subtype.ext hzy) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩⟩

variable [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, ValuativeExtension K (L i)]

local instance instModuleFiniteKLLH3 (i : ι) : Module.Finite K (L i) :=
  TauCeti.finite_of_valuativeExtension K (L i)

/-- The conductor $\mathfrak{f}(\Lambda, \mathcal{O}_L)$ of an $\mathcal{O}_K$-order
$\Lambda \le \mathcal{O}_L$ is a full $\mathcal{O}_K$-lattice in $\prod_i L_i$. -/
theorem isLattice_orderConductorSubmodule [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (hΛ_le : Λ ≤ prodIntegerOrder K L) [Submodule.IsFullLattice K Λ.toSubmodule] :
    Submodule.IsFullLattice K (Λ.conductorSubmodule (prodIntegerOrder K L)) where
  __ := Submodule.IsLattice.mono K (N := (prodIntegerOrder K L).toSubmodule) fun x hx ↦
    hΛ_le (by simpa using hx 1 (prodIntegerOrder K L).one_mem)
  span_eq_top := eq_top_iff.mpr fun v _ ↦ by
    obtain ⟨r, hr0, hrOL⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K
      Λ.toSubmodule Submodule.IsFullLattice.span_eq_top
      (M := (prodIntegerOrder K L).toSubmodule)
      (Submodule.IsLattice.fg K (prodIntegerOrder K L).toSubmodule)
    obtain ⟨s, hs0, hsv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem K
      (prodIntegerOrder K L).toSubmodule Submodule.IsFullLattice.span_eq_top v
    have hrs0 : ((r * s : 𝒪[K]) : K) ≠ 0 := fun h ↦ mul_ne_zero hr0 hs0 (Subtype.ext h)
    have hmem : (r * s) • v ∈ Λ.conductorSubmodule (prodIntegerOrder K L) := fun y hy ↦ by
      rw [mul_smul, smul_mul_assoc]
      exact hrOL ((s • v) * y) ((prodIntegerOrder K L).mul_mem hsv hy)
    have hspan := Submodule.smul_mem
      (Submodule.span K (Λ.conductorSubmodule (prodIntegerOrder K L) : Set (∀ i, L i)))
      ((r * s : 𝒪[K]) : K)⁻¹ (Submodule.subset_span hmem)
    have ha : ((r * s : 𝒪[K]) : K) • v = (r * s) • v :=
      IsScalarTower.algebraMap_smul K (r * s) v
    rwa [← ha, smul_smul, inv_mul_cancel₀ hrs0, one_smul] at hspan

/-- Every $\Lambda$-lattice $M$ is $(\prod_i L_i)^\times$-homothetic to a $\Lambda$-lattice
sandwiched between $\mathfrak{f}(\Lambda, \mathcal{O}_L)$ and $\mathcal{O}_L$. -/
theorem exists_homothety_between_conductor [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (M : OrderLattice K L Λ) :
    ∃ u : (∀ i, L i)ˣ,
      Λ.conductorSubmodule (prodIntegerOrder K L) ≤
        (u • M).toSubmodule.restrictScalars 𝒪[K] ∧
      (u • M).toSubmodule.restrictScalars 𝒪[K] ≤ (prodIntegerOrder K L).toSubmodule := by
  set OL := (prodIntegerOrder K L).toSubmodule
  set M₀ := M.toSubmodule.restrictScalars 𝒪[K]
  set P := OL * M₀
  have h1OL : (1 : ∀ i, L i) ∈ OL := (prodIntegerOrder K L).one_mem
  have hM₀_le_P : M₀ ≤ P := fun x hx ↦ by
    simpa using Submodule.mul_mem_mul h1OL hx
  have hP_lat : Submodule.IsFullLattice K P :=
    Submodule.IsFullLattice.of_le_of_fg K hM₀_le_P
      ((Submodule.IsLattice.fg K OL).mul (Submodule.IsLattice.fg K M₀))
  have hP_stable : OL * P ≤ P :=
    Submodule.mul_le.mpr fun a ha z hz ↦
      Submodule.mul_induction_on hz
        (fun b hb m hm ↦ by
          rw [← mul_assoc]
          exact Submodule.mul_mem_mul ((prodIntegerOrder K L).mul_mem ha hb) hm)
        (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
  obtain ⟨v, hv⟩ := exists_unit_smul_prodIntegerOrder_of_isLattice P hP_stable
  refine ⟨v⁻¹, fun c hc ↦ ?_, fun x hx ↦ ?_⟩
  · have h1_in_P : (v : ∀ i, L i) ∈ P := hv ▸ ⟨1, (prodIntegerOrder K L).one_mem, mul_one _⟩
    have hmul : ∀ z ∈ P, (↑v⁻¹ : ∀ i, L i) * (c * z) ∈ (v⁻¹ • M).toSubmodule := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun a ha m hm ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
      · rw [mem_smul_orderLattice_iff, inv_inv]
        have hca : c * a ∈ Λ := hc a ha
        have hcm : (⟨c * a, hca⟩ : Λ) • m ∈ M.toSubmodule := M.toSubmodule.smul_mem ⟨c * a, hca⟩ hm
        have heq : (v : ∀ i, L i) * ((↑v⁻¹ : ∀ i, L i) * (c * (a * m))) =
            (⟨c * a, hca⟩ : Λ) • m := by
          rw [Algebra.smul_def, Subalgebra.algebraMap_apply, ← mul_assoc, Units.mul_inv, one_mul,
            mul_assoc]
        rwa [heq]
      · rw [mul_add, mul_add]
        exact (v⁻¹ • M).toSubmodule.add_mem h₁ h₂
    have hcv := hmul (v : ∀ i, L i) h1_in_P
    have hsimp : (↑v⁻¹ : ∀ i, L i) * (c * (v : ∀ i, L i)) = c := by
      rw [mul_left_comm, Units.inv_mul, mul_one]
    rwa [hsimp] at hcv
  · have hx' : (v : ∀ i, L i) * x ∈ M₀ := by
      change (↑(v⁻¹)⁻¹ : ∀ i, L i) * x ∈ M.toSubmodule
      exact hx
    have hvxP : (v : ∀ i, L i) * x ∈ (v : ∀ i, L i) • OL := hv ▸ hM₀_le_P hx'
    rw [Submodule.mem_smul_pointwise_iff_exists] at hvxP
    obtain ⟨y, hy, hyv⟩ := hvxP
    have hxy : y = x := by
      have h1 := congrArg ((↑v⁻¹ : ∀ i, L i) * ·) hyv
      simpa [smul_eq_mul, ← mul_assoc] using h1
    exact hxy ▸ hy

/-- **Finiteness of homothety classes:** for any $\mathcal{O}_K$-order $\Lambda \le \mathcal{O}_L$
that is a full $\mathcal{O}_K$-lattice in $\prod_i L_i$, $\mathcal{H}(\Lambda)$ is finite. -/
theorem finite_homothetyClass [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (hΛ_le : Λ ≤ prodIntegerOrder K L) [Submodule.IsFullLattice K Λ.toSubmodule] :
    Finite (HomothetyClass K L Λ) := by
  classical
  set OL := (prodIntegerOrder K L).toSubmodule
  set 𝔣 := Λ.conductorSubmodule (prodIntegerOrder K L)
  let _ : Submodule.IsFullLattice K 𝔣 := isLattice_orderConductorSubmodule hΛ_le
  have h𝔣_le : 𝔣 ≤ OL := fun x hx ↦ hΛ_le (by simpa using hx 1 (prodIntegerOrder K L).one_mem)
  have hfinQ : Finite (OL ⧸ 𝔣.submoduleOf OL) :=
    Nat.finite_of_card_ne_zero <| by
      rw [natCard_quotient_eq_pow_sublatticeExp h𝔣_le]
      exact pow_ne_zero _ (Nat.card_pos (α := 𝓀[K])).ne'
  have hrep : ∀ C : HomothetyClass K L Λ, ∃ M : OrderLattice K L Λ,
      Quotient.mk'' M = C ∧ 𝔣 ≤ M.toSubmodule.restrictScalars 𝒪[K] ∧
      M.toSubmodule.restrictScalars 𝒪[K] ≤ OL := fun C ↦ by
    obtain ⟨u, h1, h2⟩ := exists_homothety_between_conductor C.out
    exact ⟨u • C.out,
      (Quotient.sound (s := MulAction.orbitRel (∀ i, L i)ˣ (OrderLattice K L Λ))
        ⟨u, rfl⟩).trans (Quotient.out_eq C), h1, h2⟩
  choose rep hrep_mk hrep_ge hrep_le using hrep
  let φ : HomothetyClass K L Λ → Set (OL ⧸ 𝔣.submoduleOf OL) :=
    fun C ↦ (((rep C).toSubmodule.restrictScalars 𝒪[K]).submoduleOf OL).map (𝔣.submoduleOf OL).mkQ
  refine Finite.of_injective φ fun C₁ C₂ hφ ↦ ?_
  have hsub_eq : (rep C₁).toSubmodule = (rep C₂).toSubmodule := by
    ext x
    constructor
    · intro hx
      have hxOL : x ∈ OL := hrep_le C₁ hx
      have hmk : (𝔣.submoduleOf OL).mkQ ⟨x, hxOL⟩ ∈ φ C₁ := ⟨⟨x, hxOL⟩, hx, rfl⟩
      rw [hφ] at hmk
      obtain ⟨y, hy, hyx⟩ := hmk
      have hdiff : (⟨x, hxOL⟩ : OL) - y ∈ 𝔣.submoduleOf OL :=
        (Submodule.Quotient.eq (𝔣.submoduleOf OL)).mp hyx.symm
      have hx_eq : x = y.val + (x - y.val) := by ring
      rw [hx_eq]
      exact (rep C₂).toSubmodule.add_mem hy (hrep_ge C₂ hdiff)
    · intro hx
      have hxOL : x ∈ OL := hrep_le C₂ hx
      have hmk : (𝔣.submoduleOf OL).mkQ ⟨x, hxOL⟩ ∈ φ C₂ := ⟨⟨x, hxOL⟩, hx, rfl⟩
      rw [← hφ] at hmk
      obtain ⟨y, hy, hyx⟩ := hmk
      have hdiff : (⟨x, hxOL⟩ : OL) - y ∈ 𝔣.submoduleOf OL :=
        (Submodule.Quotient.eq (𝔣.submoduleOf OL)).mp hyx.symm
      have hx_eq : x = y.val + (x - y.val) := by ring
      rw [hx_eq]
      exact (rep C₁).toSubmodule.add_mem hy (hrep_ge C₁ hdiff)
  rw [← hrep_mk C₁, ← hrep_mk C₂, OrderLattice.ext hsub_eq]

/-- Every element of the unit stabilizer $\Gamma_M$ lies in $\mathcal{O}_L^\times$ (both $g$ and
$g^{-1}$ belong to $\mathcal{O}_L$). -/
theorem stabilizer_mem_prodIntegerOrder [Finite ι] {Λ : Subalgebra 𝒪[K] (∀ i, L i)}
    (M : OrderLattice K L Λ) {g : (∀ i, L i)ˣ}
    (hg : g ∈ MulAction.stabilizer (∀ i, L i)ˣ M) :
    (g : ∀ i, L i) ∈ prodIntegerOrder K L ∧ (↑g⁻¹ : ∀ i, L i) ∈ prodIntegerOrder K L := by
  have hmem : ∀ h ∈ MulAction.stabilizer (∀ i, L i)ˣ M, (h : ∀ i, L i) ∈ prodIntegerOrder K L := by
    intro h hh
    set OL := (prodIntegerOrder K L).toSubmodule
    set M₀ := M.toSubmodule.restrictScalars 𝒪[K]
    set P := OL * M₀
    have h1OL : (1 : ∀ i, L i) ∈ OL := (prodIntegerOrder K L).one_mem
    have hM₀_le_P : M₀ ≤ P := fun x hx ↦ by
      simpa using Submodule.mul_mem_mul h1OL hx
    have hP_lat : Submodule.IsFullLattice K P :=
      Submodule.IsFullLattice.of_le_of_fg K hM₀_le_P
        ((Submodule.IsLattice.fg K OL).mul (Submodule.IsLattice.fg K M₀))
    have hP_stable : OL * P ≤ P :=
      Submodule.mul_le.mpr fun a ha z hz ↦
        Submodule.mul_induction_on hz
          (fun b hb m hm ↦ by
            rw [← mul_assoc]
            exact Submodule.mul_mem_mul ((prodIntegerOrder K L).mul_mem ha hb) hm)
          (fun z₁ z₂ h₁ h₂ ↦ by rw [mul_add]; exact P.add_mem h₁ h₂)
    obtain ⟨u, hu⟩ := exists_unit_smul_prodIntegerOrder_of_isLattice P hP_stable
    have hhM : (h : ∀ i, L i) • M₀ = M₀ := by
      rw [← restrictScalars_smul_orderLattice, show h • M = M from hh]
    have hhP : ∀ z ∈ P, (h : ∀ i, L i) * z ∈ P := by
      intro z hz
      refine Submodule.mul_induction_on hz (fun a ha m hm ↦ ?_) (fun z₁ z₂ h₁ h₂ ↦ ?_)
      · have hhm : (h : ∀ i, L i) * m ∈ M₀ := hhM ▸ ⟨m, hm, rfl⟩
        have heq : (h : ∀ i, L i) * (a * m) = a * ((h : ∀ i, L i) * m) := by ring
        rw [heq]
        exact Submodule.mul_mem_mul ha hhm
      · rw [mul_add]; exact P.add_mem h₁ h₂
    have hu_in_P : (u : ∀ i, L i) ∈ P := hu ▸ ⟨1, (prodIntegerOrder K L).one_mem, mul_one _⟩
    have hhu : (h : ∀ i, L i) * (u : ∀ i, L i) ∈ (u : ∀ i, L i) • OL :=
      hu ▸ hhP u hu_in_P
    rw [Submodule.mem_smul_pointwise_iff_exists] at hhu
    obtain ⟨y, hy, hyu⟩ := hhu
    have hyeq : y = (h : ∀ i, L i) := by
      have h1 := congrArg ((↑u⁻¹ : ∀ i, L i) * ·) hyu
      simpa [smul_eq_mul, mul_left_comm, ← mul_assoc] using h1
    exact hyeq ▸ hy
  exact ⟨hmem g hg, hmem g⁻¹ (Subgroup.inv_mem _ hg)⟩

/-- Every homothety class $\mathcal{C} \in \mathcal{H}(\Lambda)$ has a representative $M$ whose
dual $M^{\vee_\ell}$ is contained in $\mathcal{O}_L$. -/
theorem exists_rep_dualOrderLattice_le_prodIntegerOrder [Finite ι]
    {Λ : Subalgebra 𝒪[K] (∀ i, L i)} {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) (C : HomothetyClass K L Λ) :
    ∃ M : OrderLattice K L Λ,
      Quotient.mk'' M = C ∧
      (dualOrderLattice hB M).toSubmodule.restrictScalars 𝒪[K] ≤
        (prodIntegerOrder K L).toSubmodule := by
  let M₀ := C.out
  obtain ⟨r, hr0, hr_mem⟩ := Submodule.IsLattice.exists_ne_zero_forall_smul_mem K
    (prodIntegerOrder K L).toSubmodule Submodule.IsFullLattice.span_eq_top
    (M := (dualOrderLattice hB M₀).toSubmodule.restrictScalars 𝒪[K])
    (Submodule.IsLattice.fg K _)
  have hrK : (r : K) ≠ 0 := fun h ↦ hr0 (Subtype.ext h)
  let u : (∀ i, L i)ˣ := Units.map (algebraMap K (∀ i, L i)).toMonoidHom (Units.mk0 (r : K) hrK)
  refine ⟨u⁻¹ • M₀,
    (Quotient.sound (s := MulAction.orbitRel (∀ i, L i)ˣ (OrderLattice K L Λ))
      ⟨u⁻¹, rfl⟩).trans (Quotient.out_eq C), fun x hx ↦ ?_⟩
  rw [restrictScalars_dualOrderLattice] at hx
  have hx' : x ∈ (u • dualOrderLattice hB M₀).toSubmodule.restrictScalars 𝒪[K] := by
    rwa [← inv_inv u, ← dualOrderLattice_smul hB u⁻¹ M₀]
  rw [restrictScalars_smul_orderLattice, Submodule.mem_smul_pointwise_iff_exists] at hx'
  obtain ⟨y, hy, rfl⟩ := hx'
  have hsmul : (u : ∀ i, L i) • y = r • y := by
    ext i
    change algebraMap K (L i) (r : K) * y i = (r • y) i
    rw [Pi.smul_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply 𝒪[K] K (L i)]
    rfl
  rw [hsmul]
  exact hr_mem y hy

/-- **Index formula on homothety fibers:** for a representative $M \in \mathcal{C}$ and $w \in
M^{\vee_\ell} \cap (\prod_i L_i)^\times$ with $w \in \mathcal{O}_L$, the quotient cardinality of
$\Lambda^{\vee_\ell} / w M$ is $q^k$ where $k = e(\Lambda^{\vee_\ell}, M) + \sum_i f_i
v_{L_i}(w_i) \in \mathbb{N}$. -/
theorem natCard_quotient_homothetyFiberEquiv [Fintype ι] (Λ : Subalgebra 𝒪[K] (∀ i, L i))
    [Submodule.IsFullLattice K Λ.toSubmodule] {ℓ : (∀ i, L i) →ₗ[K] K}
    (hB : ℓ.mulBilinForm.Nondegenerate) {C : HomothetyClass K L Λ}
    (M : OrderLattice K L Λ) (hMC : Quotient.mk'' M = C) (w : dualUnitSet hB M)
    (hw : (w.val : ∀ i, L i) ∈ prodIntegerOrder K L) :
    ∃ k : ℕ,
      (k : ℤ) = relLatticeExp K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
          (M.toSubmodule.restrictScalars 𝒪[K]) +
        ↑(∑ i : ι, TauCeti.inertiaDegree K (L i) *
          (IsDiscreteValuationRing.addVal 𝒪[L i]
            ⟨(w.val : ∀ j, L j) i, (mem_prodIntegerOrder_iff K L).mp hw i⟩).toNat) ∧
      Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸
          (homothetyFiberEquiv Λ hB M hMC ⟦w⟧).val.val) = (Nat.card 𝓀[K]) ^ k := by
  let _ : Submodule.IsFullLattice K ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) :=
    Submodule.isLattice_dualSubmodule hB Λ.toSubmodule
  have hleΛ : (w.val • M).toSubmodule ≤ Subalgebra.dualOrderSubmodule ℓ Λ := fun x hx ↦ by
    have hx' : (↑w.val⁻¹ : ∀ i, L i) * x ∈ M.toSubmodule := hx
    have hmul := (forall_mul_mem_dualOrderSubmodule_iff hB M w.val).mpr w.property _ hx'
    simpa [← mul_assoc] using hmul
  have hle : (w.val • M).toSubmodule.restrictScalars 𝒪[K] ≤
      (Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K] := hleΛ
  refine ⟨sublatticeExp K hle, ?_, ?_⟩
  · rw [← relLatticeExp_of_le hle,
      relLatticeExp_add ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])
        (M.toSubmodule.restrictScalars 𝒪[K]) ((w.val • M).toSubmodule.restrictScalars 𝒪[K])]
    congr 1
    have hsmul := relLatticeExp_self_unit_smul (K := K) (L := L)
      (M.toSubmodule.restrictScalars 𝒪[K]) w.val hw
    simpa [restrictScalars_smul_orderLattice] using hsmul
  · change Nat.card (Subalgebra.dualOrderSubmodule ℓ Λ ⧸
      (w.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ)) =
        (Nat.card 𝓀[K]) ^ sublatticeExp K hle
    have eQ : (Subalgebra.dualOrderSubmodule ℓ Λ ⧸
          (w.val • M).toSubmodule.submoduleOf (Subalgebra.dualOrderSubmodule ℓ Λ)) ≃
        (((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K]) ⧸
          ((w.val • M).toSubmodule.restrictScalars 𝒪[K]).submoduleOf
            ((Subalgebra.dualOrderSubmodule ℓ Λ).restrictScalars 𝒪[K])) :=
      Quotient.congr (Equiv.refl _) fun _ _ ↦ Iff.rfl
    rw [Nat.card_congr eQ]
    exact natCard_quotient_eq_pow_sublatticeExp hle

end OrderLattices

section Benchmarks

local instance instFactPrimeThreeLH : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete triadic benchmark: the maximal order $\mathcal{O}_{\mathbb{Q}_3} \subseteq
\mathbb{Q}_3$ has exactly one homothety class of lattices. -/
theorem natCard_homothetyClass_padic_three :
    Nat.card (HomothetyClass ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])
      (prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]))) = 1 := by
  let OL := prodIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])
  let M_OL : OrderLattice ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) OL :=
    ⟨1, by
      have h1 : (1 : Submodule OL (Fin 1 → ℚ_[3])).restrictScalars 𝒪[ℚ_[3]] = OL.toSubmodule := by
        ext x
        simp only [Submodule.restrictScalars_mem, Submodule.mem_one, Subalgebra.mem_toSubmodule]
        exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
      rw [h1]
      exact instIsLatticeProdIntegerOrder ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3])⟩
  have hsub : ∀ C : HomothetyClass ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) OL, C = Quotient.mk'' M_OL := by
    intro C
    induction C using Quotient.inductionOn with | h M =>
    have hstable : OL.toSubmodule * M.toSubmodule.restrictScalars 𝒪[ℚ_[3]] ≤
        M.toSubmodule.restrictScalars 𝒪[ℚ_[3]] :=
      Submodule.mul_le.mpr fun a ha m hm ↦ M.toSubmodule.smul_mem ⟨a, ha⟩ hm
    obtain ⟨u, hu⟩ := exists_unit_smul_prodIntegerOrder_of_isLattice
      (M.toSubmodule.restrictScalars 𝒪[ℚ_[3]]) hstable
    have hM_eq : M = u • M_OL := OrderLattice.ext <| Submodule.ext fun x ↦ by
      have hx : x ∈ M.toSubmodule ↔ x ∈ (u • M_OL).toSubmodule := by
        change x ∈ M.toSubmodule.restrictScalars 𝒪[ℚ_[3]] ↔
          x ∈ (u • M_OL).toSubmodule.restrictScalars 𝒪[ℚ_[3]]
        rw [hu, restrictScalars_smul_orderLattice]
        have h1 : (M_OL.toSubmodule.restrictScalars 𝒪[ℚ_[3]]) = OL.toSubmodule := by
          ext y
          simp only [M_OL, Submodule.restrictScalars_mem, Submodule.mem_one,
            Subalgebra.mem_toSubmodule]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.property, fun hy ↦ ⟨⟨y, hy⟩, rfl⟩⟩
        rw [h1]
      exact hx
    rw [hM_eq]
    exact Quotient.eq''.mpr ⟨u, rfl⟩
  have : Unique (HomothetyClass ℚ_[3] (fun _ : Fin 1 ↦ ℚ_[3]) OL) :=
    ⟨⟨Quotient.mk'' M_OL⟩, hsub⟩
  exact Nat.card_unique

end Benchmarks

end EtaleOrder
