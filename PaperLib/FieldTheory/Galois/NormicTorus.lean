/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.RingTheory.Norm.Units

import TauCeti.RingTheory.Norm.Complex

/-!
# Normic Tori, Tower Norm Hierarchies, and Norm Fiber Torsors

This module develops the algebraic theory of normic tori $R_{L/K}^1\mathbb{G}_m(K)$, norm cokernels
$K^\times / N_{L/K}(L^\times)$, exact normic torus hierarchies in extension towers $K \to M \to L$,
Galois actions and Hilbert-90 multiplicative coboundaries on norm-one units, simply transitive
torsor actions on unit norm fibers, projective norm cones over finite field extensions, and concrete
real-complex circle torus examples, building on `TauCeti.Algebra.normUnits`.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Algebra.normOneSubgroup`: the normic torus
  $R_{L/K}^1\mathbb{G}_m(K) = \ker(N_{L/K} : L^\times \to^* K^\times) \le L^\times$.
- `PaperLib.Algebra.normCokernel`, `PaperLib.Algebra.instCommGroupNormCokernel`: the norm
  cokernel group $K^\times / N_{L/K}(L^\times)$ and its commutative group structure.
- `PaperLib.Algebra.normOneQuotientEquivRange`: the first isomorphism
  $L^\times / R_{L/K}^1\mathbb{G}_m(K) \simeq^* N_{L/K}(L^\times)$.
- `PaperLib.Algebra.towerNormOneHom`: canonical restriction homomorphism
  $R_{L/K}^1\mathbb{G}_m(K) \to^* R_{M/K}^1\mathbb{G}_m(K)$ along an algebra tower $K \to M \to L$.
- `PaperLib.Algebra.NormUnitFiber`: the unit norm fiber $\{u \in L^\times \mid N_{L/K}(u) = c\}$
  above $c \in K^\times$.
- `PaperLib.Algebra.complexUnitI`, `PaperLib.Algebra.complexCayleyUnit`: the imaginary unit and
  rational Cayley parametrization units inside $\mathbb{C}^\times$.

## Main results

- `PaperLib.Algebra.normCokernel_pow_finrank_eq_one`, `PaperLib.Algebra.isUnit_iff_isUnit_norm`:
  annihilation of $K^\times / N_{L/K}(L^\times)$ by $[L : K]$ and the finite-free unit criterion.
- `PaperLib.Algebra.normUnits_comp`, `PaperLib.Algebra.normOneSubgroup_le_of_tower`,
  `PaperLib.Algebra.mem_ker_towerNormOneHom_iff`, `PaperLib.Algebra.ker_towerNormOneHom`,
  `PaperLib.Algebra.mulExact_inclusion_towerNormOneHom`: tower transitivity and exactness of
  $1 \to R_{L/M}^1\mathbb{G}_m(M) \to R_{L/K}^1\mathbb{G}_m(K) \to R_{M/K}^1\mathbb{G}_m(K)$.
- `PaperLib.Algebra.normUnits_unitsMap_algEquiv`,
  `PaperLib.Algebra.instMulDistribMulActionAlgEquivNormOneSubgroup`,
  `PaperLib.Algebra.mul_inv_unitsMap_algEquiv_mem_normOneSubgroup`: $\mathrm{Aut}_K(L)$-invariance,
  multiplicative distributive action on `PaperLib.Algebra.normOneSubgroup`, and Hilbert-90
  coboundaries.
- `PaperLib.Algebra.nonempty_normUnitFiber_iff`,
  `PaperLib.Algebra.instMulActionNormOneSubgroupNormUnitFiber`,
  `PaperLib.Algebra.instIsPretransitiveNormOneSubgroupNormUnitFiber`,
  `PaperLib.Algebra.existsUnique_smul_eq_normUnitFiber`: simply transitive norm-fiber torsors.
- `PaperLib.Algebra.norm_eq_mul_pow_finrank_and_ne_zero_iff`,
  `PaperLib.Algebra.exists_norm_eq_mul_pow_finrank_ne_zero_iff`: projective norm-cone homogenization
  over finite field extensions.
- `PaperLib.Algebra.complexUnitI_mem_normOneSubgroup`,
  `PaperLib.Algebra.complexCayleyUnit_mem_normOneSubgroup`,
  `PaperLib.Algebra.neg_one_notMem_range_normUnits_real_complex`,
  `PaperLib.Algebra.not_surjective_normUnits_real_complex`,
  `PaperLib.Algebra.nontrivial_normOneSubgroup_real_complex`,
  `PaperLib.Algebra.nontrivial_normCokernel_real_complex`: circle torus and norm cokernel
  calculations for $\mathbb{C} / \mathbb{R}$.

## References

- P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Cambridge Studies in
  Advanced Mathematics **101**, Cambridge University Press, 2006,
  doi:10.1017/cbo9780511607219.
- J.-P. Serre, *Corps locaux*, 2nd ed., Publications de l'Université de Nancago, Hermann, Paris,
  1968, MR354618.
- J.-P. Serre, *Galois Cohomology*, Springer, 1997, doi:10.1007/978-3-642-59141-9.
- R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  Colloquium Publications **56**, American Mathematical Society, 2008, doi:10.1090/coll/056,
  MR2427530.
* Ján Mináč, Tung T. Nguyen, Nguyen Duy Tân, *Sums of units in finite rings and applications to
  Cayley graphs*, arXiv:2607.00404 (2026) (source licensed under CC BY 4.0).

## Tags

normic torus, norm cokernel, Hilbert 90, Galois invariance, norm fiber torsor
-/

public section

namespace PaperLib.Algebra

/-! ### Normic torus, norm cokernel, and finite-free unit criterion -/

section NormUnitsAndNormOneSubgroup

variable (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]

/-- The normic torus `ker(TauCeti.Algebra.normUnits K (S := L) : Lˣ →* Kˣ)` of units of `L` with
`K`-norm `1`. -/
@[expose]
noncomputable def normOneSubgroup : Subgroup Lˣ :=
  (TauCeti.Algebra.normUnits K (S := L)).ker

/-- Definitional unfolding of `PaperLib.Algebra.normOneSubgroup K L` as the kernel of
`TauCeti.Algebra.normUnits`. -/
@[grind =]
lemma normOneSubgroup_eq_ker :
    normOneSubgroup K L = (TauCeti.Algebra.normUnits K (S := L)).ker := rfl

/-- A unit `u : Lˣ` belongs to `PaperLib.Algebra.normOneSubgroup K L` iff
`Algebra.norm K (u : L) = 1`. -/
@[simp, grind =]
lemma mem_normOneSubgroup_iff {u : Lˣ} :
    u ∈ normOneSubgroup K L ↔ Algebra.norm K (u : L) = 1 := by
  simp only [normOneSubgroup, MonoidHom.mem_ker, Units.ext_iff,
    TauCeti.Algebra.coe_normUnits, Units.val_one]

/-- The norm cokernel group `Kˣ ⧸ (TauCeti.Algebra.normUnits K (S := L)).range` of base units
modulo norms from `Lˣ`. -/
@[expose]
def normCokernel : Type _ :=
  Kˣ ⧸ (TauCeti.Algebra.normUnits K (S := L)).range

/-- Commutative group structure on `PaperLib.Algebra.normCokernel K L`. -/
noncomputable instance instCommGroupNormCokernel : CommGroup (normCokernel K L) :=
  QuotientGroup.Quotient.commGroup (TauCeti.Algebra.normUnits K (S := L)).range

/-- First-isomorphism equivalence
`Lˣ ⧸ normOneSubgroup K L ≃* (TauCeti.Algebra.normUnits K (S := L)).range`. -/
@[expose]
noncomputable def normOneQuotientEquivRange :
    Lˣ ⧸ normOneSubgroup K L ≃* (TauCeti.Algebra.normUnits K (S := L)).range :=
  QuotientGroup.quotientKerEquivRange (TauCeti.Algebra.normUnits K (S := L))

/-- Underlying unit of `PaperLib.Algebra.normOneQuotientEquivRange K L` on a quotient class. -/
@[simp, grind =]
lemma normOneQuotientEquivRange_mk (u : Lˣ) :
    ((normOneQuotientEquivRange K L (QuotientGroup.mk u) :
      (TauCeti.Algebra.normUnits K (S := L)).range) : Kˣ) =
      TauCeti.Algebra.normUnits K u := rfl

/-- Evaluation of `(PaperLib.Algebra.normOneQuotientEquivRange K L).symm` on an element in the norm
range. -/
@[simp, grind =]
lemma normOneQuotientEquivRange_symm_apply (u : Lˣ) :
    (normOneQuotientEquivRange K L).symm ⟨TauCeti.Algebra.normUnits K u, ⟨u, rfl⟩⟩ =
      QuotientGroup.mk u := by
  apply (normOneQuotientEquivRange K L).injective
  rw [MulEquiv.apply_symm_apply]
  rfl

variable [Module.Free K L]

/-- Every element of `normCokernel K L` for a free `K`-algebra `L` has exponent dividing
`Module.finrank K L`. -/
@[simp, grind =]
theorem normCokernel_pow_finrank_eq_one (q : normCokernel K L) :
    q ^ Module.finrank K L = 1 := by
  let q' : Kˣ ⧸ (TauCeti.Algebra.normUnits K (S := L)).range := q
  suffices h : q' ^ Module.finrank K L = 1 from h
  induction q' using Quotient.inductionOn with
  | h u =>
    rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).mpr
      (TauCeti.Algebra.pow_finrank_mem_range_normUnits K u)

variable [Module.Finite K L]

/-- Finite-free unit criterion: `x : L` is a unit in `L` iff `Algebra.norm K x` is a unit in `K`. -/
theorem isUnit_iff_isUnit_norm (x : L) : IsUnit x ↔ IsUnit (Algebra.norm K x) := by
  refine ⟨fun h ↦ h.map (Algebra.norm K), fun h ↦ ?_⟩
  rw [Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det] at h
  obtain ⟨u, hu⟩ := h
  have h1 : (u.val * u.inv) 1 = 1 := by simp
  rw [hu] at h1
  exact IsUnit.of_mul_eq_one (u.inv 1) h1

end NormUnitsAndNormOneSubgroup

/-! ### Tower exact sequence -/

section TowerExactSequence

variable (K M L : Type*) [CommRing K] [CommRing M] [CommRing L]
  [Algebra K M] [Algebra M L] [Algebra K L] [IsScalarTower K M L]
  [Module.Free K M] [Module.Free M L]

/-- Transitivity of `TauCeti.Algebra.normUnits` along a free algebra tower `K → M → L`. -/
theorem normUnits_comp :
    (TauCeti.Algebra.normUnits K (S := M)).comp (TauCeti.Algebra.normUnits M (S := L)) =
      TauCeti.Algebra.normUnits K (S := L) := by
  ext u
  simp [Algebra.norm_norm]

/-- Pointwise transitivity of `TauCeti.Algebra.normUnits` along a free tower `K → M → L`. -/
@[scoped simp, scoped grind =]
lemma normUnits_apply_normUnits (u : Lˣ) :
    TauCeti.Algebra.normUnits K (TauCeti.Algebra.normUnits M u) =
      TauCeti.Algebra.normUnits K u :=
  DFunLike.congr_fun (normUnits_comp K M L) u

/-- Inclusion `normOneSubgroup M L ≤ normOneSubgroup K L` along a free algebra tower `K → M → L`. -/
theorem normOneSubgroup_le_of_tower : normOneSubgroup M L ≤ normOneSubgroup K L := by
  intro u hu
  have h1 : TauCeti.Algebra.normUnits M u = 1 := hu
  rw [normOneSubgroup_eq_ker, MonoidHom.mem_ker, ← normUnits_apply_normUnits K M L u, h1, map_one]

variable {K M L} in
/-- Applying `TauCeti.Algebra.normUnits M` maps `normOneSubgroup K L` into
`normOneSubgroup K M`. -/
lemma normUnits_mem_normOneSubgroup_of_tower {u : Lˣ} (hu : u ∈ normOneSubgroup K L) :
    TauCeti.Algebra.normUnits M u ∈ normOneSubgroup K M := by
  have h1 : TauCeti.Algebra.normUnits K u = 1 := hu
  rw [normOneSubgroup_eq_ker, MonoidHom.mem_ker, normUnits_apply_normUnits K M L u, h1]

/-- Canonical restriction homomorphism `normOneSubgroup K L →* normOneSubgroup K M` in a tower. -/
@[expose]
noncomputable def towerNormOneHom : normOneSubgroup K L →* normOneSubgroup K M where
  toFun u := ⟨TauCeti.Algebra.normUnits M u.val, normUnits_mem_normOneSubgroup_of_tower u.property⟩
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

variable {K M L} in
/-- Underlying unit of `PaperLib.Algebra.towerNormOneHom K M L u` in `Mˣ`. -/
@[simp, grind =]
lemma val_towerNormOneHom (u : normOneSubgroup K L) :
    (towerNormOneHom K M L u : Mˣ) = TauCeti.Algebra.normUnits M u.val := rfl

variable {K M L} in
/-- Kernel characterization `u ∈ (towerNormOneHom K M L).ker ↔ u.1 ∈ normOneSubgroup M L`. -/
@[grind =]
theorem mem_ker_towerNormOneHom_iff {u : normOneSubgroup K L} :
    u ∈ (towerNormOneHom K M L).ker ↔ u.val ∈ normOneSubgroup M L := by
  simp [Subtype.ext_iff, Units.ext_iff]

/-- Subgroup equality `(towerNormOneHom K M L).ker = (Subgroup.inclusion ...).range`. -/
theorem ker_towerNormOneHom :
    (towerNormOneHom K M L).ker =
      (Subgroup.inclusion (normOneSubgroup_le_of_tower K M L)).range := by
  ext u
  rw [mem_ker_towerNormOneHom_iff, MonoidHom.mem_range]
  exact ⟨fun hu ↦ ⟨⟨u.val, hu⟩, rfl⟩, fun ⟨v, hv⟩ ↦ hv ▸ v.property⟩

/-- Multiplicative exactness (`Function.MulExact`) of the normic torus sequence
`normOneSubgroup M L →* normOneSubgroup K L →* normOneSubgroup K M`. -/
theorem mulExact_inclusion_towerNormOneHom :
    Function.MulExact (Subgroup.inclusion (normOneSubgroup_le_of_tower K M L))
      (towerNormOneHom K M L) := fun u ↦ by
  rw [← MonoidHom.mem_ker, ker_towerNormOneHom]
  rfl

end TowerExactSequence

/-! ### Galois invariance and Hilbert-90 coboundaries -/

section GaloisInvariance

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]

/-- `Aut_K(L)`-invariance of `TauCeti.Algebra.normUnits`. -/
@[scoped simp, scoped grind =]
lemma normUnits_unitsMap_algEquiv (σ : L ≃ₐ[K] L) (u : Lˣ) :
    TauCeti.Algebra.normUnits K (Units.map ((σ : L →+* L) : L →* L) u) =
      TauCeti.Algebra.normUnits K u := by
  ext
  simp [Algebra.norm_eq_of_algEquiv]

/-- Every `K`-algebra automorphism `σ : L ≃ₐ[K] L` preserves
`PaperLib.Algebra.normOneSubgroup K L`. -/
lemma unitsMap_algEquiv_mem_normOneSubgroup (σ : L ≃ₐ[K] L) {u : Lˣ}
    (hu : u ∈ normOneSubgroup K L) :
    Units.map σ.toAlgHom.toMonoidHom u ∈ normOneSubgroup K L := by
  rw [mem_normOneSubgroup_iff] at hu ⊢
  simpa [Algebra.norm_eq_of_algEquiv] using hu

variable (K L) in
/-- Multiplicative group action of `L ≃ₐ[K] L` on `PaperLib.Algebra.normOneSubgroup K L`. -/
noncomputable instance instMulDistribMulActionAlgEquivNormOneSubgroup :
    MulDistribMulAction (L ≃ₐ[K] L) (normOneSubgroup K L) where
  smul σ u := ⟨Units.map σ.toAlgHom.toMonoidHom u.val,
    unitsMap_algEquiv_mem_normOneSubgroup σ u.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl
  smul_mul σ u v := Subtype.ext (map_mul (Units.map σ.toAlgHom.toMonoidHom) u.val v.val)
  smul_one σ := Subtype.ext (map_one (Units.map σ.toAlgHom.toMonoidHom))

/-- Underlying element of `L` for the action of `σ : L ≃ₐ[K] L` on
`PaperLib.Algebra.normOneSubgroup K L`. -/
@[simp, grind =]
lemma val_algEquiv_smul_normOneSubgroup (σ : L ≃ₐ[K] L) (u : normOneSubgroup K L) :
    (((σ • u : normOneSubgroup K L) : Lˣ) : L) = σ (u.val : L) := rfl

/-- Hilbert-90 coboundary property: `u * (Units.map σ.toAlgHom.toMonoidHom u)⁻¹` lies in
`PaperLib.Algebra.normOneSubgroup K L` for all `u : Lˣ` and `σ : L ≃ₐ[K] L`. -/
theorem mul_inv_unitsMap_algEquiv_mem_normOneSubgroup (σ : L ≃ₐ[K] L) (u : Lˣ) :
    u * (Units.map σ.toAlgHom.toMonoidHom u)⁻¹ ∈ normOneSubgroup K L := by
  have hσ : TauCeti.Algebra.normUnits K (Units.map σ.toAlgHom.toMonoidHom u) =
      TauCeti.Algebra.normUnits K u := normUnits_unitsMap_algEquiv σ u
  rw [normOneSubgroup_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]

end GaloisInvariance

/-! ### Norm fiber torsors and projective norm-cone homogenization -/

section NormUnitFiberTorsorAndHomogenization

/-- The unit norm fiber `{u : Lˣ // TauCeti.Algebra.normUnits K u = c}` above `c : Kˣ`. -/
@[expose]
def NormUnitFiber (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] (c : Kˣ) : Type _ :=
  {u : Lˣ // TauCeti.Algebra.normUnits K u = c}

/-- `NormUnitFiber K L c` is nonempty iff `c ∈ (TauCeti.Algebra.normUnits K (S := L)).range`. -/
@[grind =]
theorem nonempty_normUnitFiber_iff (K L : Type*) [CommRing K] [CommRing L] [Algebra K L]
    (c : Kˣ) :
    Nonempty (NormUnitFiber K L c) ↔ c ∈ (TauCeti.Algebra.normUnits K (S := L)).range :=
  ⟨fun ⟨⟨u, hu⟩⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨⟨u, hu⟩⟩⟩

/-- Left multiplication action of `normOneSubgroup K L` on `NormUnitFiber K L c`. -/
noncomputable instance instMulActionNormOneSubgroupNormUnitFiber
    (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] (c : Kˣ) :
    MulAction (normOneSubgroup K L) (NormUnitFiber K L c) where
  smul g x := ⟨g.val * x.val, by
    have hg : TauCeti.Algebra.normUnits K g.val = 1 := g.property
    rw [map_mul, hg, one_mul, x.property]⟩
  one_smul x := Subtype.ext (one_mul x.val)
  mul_smul g₁ g₂ x := Subtype.ext (mul_assoc g₁.val g₂.val x.val)

/-- Underlying unit of `g • x` for the action of `PaperLib.Algebra.normOneSubgroup K L` on
`PaperLib.Algebra.NormUnitFiber K L c`. -/
@[simp, grind =]
lemma val_smul_normUnitFiber {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {c : Kˣ}
    (g : normOneSubgroup K L) (x : NormUnitFiber K L c) : (g • x).val = g.val * x.val := rfl

/-- Pretransitivity of `normOneSubgroup K L` acting on `NormUnitFiber K L c`. -/
instance instIsPretransitiveNormOneSubgroupNormUnitFiber
    (K L : Type*) [CommRing K] [CommRing L] [Algebra K L] (c : Kˣ) :
    MulAction.IsPretransitive (normOneSubgroup K L) (NormUnitFiber K L c) where
  exists_smul_eq x y :=
    ⟨⟨y.val * x.val⁻¹, by
      rw [normOneSubgroup_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, y.property, x.property,
        mul_inv_cancel]⟩,
      Subtype.ext (inv_mul_cancel_right y.val x.val)⟩

/-- Simply transitive torsor property: for any `x, y : NormUnitFiber K L c`, there exists a unique
`g : normOneSubgroup K L` such that `g • x = y`. -/
theorem existsUnique_smul_eq_normUnitFiber {K L : Type*} [CommRing K] [CommRing L] [Algebra K L]
    {c : Kˣ} (x y : NormUnitFiber K L c) :
    ∃! g : normOneSubgroup K L, g • x = y := by
  refine ⟨⟨y.val * x.val⁻¹, ?_⟩, Subtype.ext (inv_mul_cancel_right y.val x.val), fun g hg ↦ ?_⟩
  · rw [normOneSubgroup_eq_ker, MonoidHom.mem_ker, map_mul, map_inv, y.property, x.property,
    mul_inv_cancel]
  · exact Subtype.ext (eq_mul_inv_of_mul_eq (congr_arg Subtype.val hg))

/-- Over a finite field extension `L / K`, `N_{L/K}(x) = a * t ^ [L : K] ∧ (x, t) ≠ 0` iff
`t ≠ 0 ∧ N_{L/K}(t⁻¹ • x) = a`. -/
theorem norm_eq_mul_pow_finrank_and_ne_zero_iff (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (a : K) (p : L × K) :
    Algebra.norm K p.1 = a * p.2 ^ Module.finrank K L ∧ p ≠ 0 ↔
      p.2 ≠ 0 ∧ Algebra.norm K (p.2⁻¹ • p.1) = a := by
  rcases p with ⟨x, t⟩
  have hd : 0 < Module.finrank K L := Module.finrank_pos
  constructor
  · rintro ⟨hp, hne⟩
    dsimp only at hp ⊢
    have ht : t ≠ 0 := fun ht0 ↦ by
      subst ht0
      rw [zero_pow hd.ne', mul_zero, Algebra.norm_eq_zero_iff] at hp
      exact hne (Prod.ext hp rfl)
    refine ⟨ht, ?_⟩
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hp, inv_pow, mul_comm _ (a * _),
      mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  · rintro ⟨ht, hN⟩
    dsimp only at ht hN ⊢
    refine ⟨?_, fun h ↦ ht (congr_arg Prod.snd h)⟩
    rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, inv_pow] at hN
    calc Algebra.norm K x
        = t ^ Module.finrank K L * ((t ^ Module.finrank K L)⁻¹ * Algebra.norm K x) := by
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), one_mul]
      _ = a * t ^ Module.finrank K L := by rw [hN, mul_comm]

/-- Solvability equivalence between the homogenized norm cone `N_{L/K}(x) = a * t ^ [L : K]` on
`(L × K) \ {0}` and the affine norm equation `N_{L/K}(w) = a` over a finite field extension. -/
theorem exists_norm_eq_mul_pow_finrank_ne_zero_iff (K L : Type*) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] (a : K) :
    (∃ p : L × K, Algebra.norm K p.1 = a * p.2 ^ Module.finrank K L ∧ p ≠ 0) ↔
      ∃ w : L, Algebra.norm K w = a := by
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.2⁻¹ • p.1, ((norm_eq_mul_pow_finrank_and_ne_zero_iff K L a p).mp hp).2⟩,
    fun ⟨w, hw⟩ ↦ ⟨(w, 1), ?_⟩⟩
  rw [norm_eq_mul_pow_finrank_and_ne_zero_iff K L a (w, 1)]
  exact ⟨one_ne_zero, by simpa only [inv_one, one_smul] using hw⟩

end NormUnitFiberTorsorAndHomogenization

/-! ### Real-complex circle torus examples -/

section ComplexNormicTorusWitness

/-- The imaginary unit `Complex.I` packaged as an element of `ℂˣ`. -/
@[expose]
def complexUnitI : ℂˣ where
  val := Complex.I
  inv := -Complex.I
  val_inv := by simp
  inv_val := by simp

/-- Underlying complex number of `PaperLib.Algebra.complexUnitI` is `Complex.I`. -/
@[simp, grind =]
lemma val_complexUnitI : (complexUnitI : ℂ) = Complex.I := rfl

/-- `complexUnitI` belongs to `normOneSubgroup ℝ ℂ`. -/
theorem complexUnitI_mem_normOneSubgroup : complexUnitI ∈ normOneSubgroup ℝ ℂ := by
  rw [mem_normOneSubgroup_iff, val_complexUnitI, Algebra.norm_complex_apply, Complex.normSq_I]

/-- Nontriviality of the circle torus `normOneSubgroup ℝ ℂ`, witnessed by `1 ≠ i`. -/
instance nontrivial_normOneSubgroup_real_complex : Nontrivial (normOneSubgroup ℝ ℂ) :=
  ⟨(1 : normOneSubgroup ℝ ℂ), ⟨complexUnitI, complexUnitI_mem_normOneSubgroup⟩, fun h ↦ by
    have h1 : (1 : ℂ) = Complex.I := congr_arg (fun u : normOneSubgroup ℝ ℂ ↦ (u.val : ℂ)) h
    have him := congr_arg Complex.im h1
    simp at him⟩

private lemma one_add_mul_I_ne_zero (t : ℝ) : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have hre : ((1 : ℂ) + (t : ℂ) * Complex.I).re = 0 := by rw [h, Complex.zero_re]
  simp at hre

private lemma one_sub_mul_I_ne_zero (t : ℝ) : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
  have hre : ((1 : ℂ) - (t : ℂ) * Complex.I).re = 0 := by rw [h, Complex.zero_re]
  simp at hre

/-- Rational Cayley unit `(1 - t * I) / (1 + t * I) ∈ ℂˣ` for `t : ℝ`. -/
@[expose]
noncomputable def complexCayleyUnit (t : ℝ) : ℂˣ where
  val := ((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I)
  inv := ((1 : ℂ) + (t : ℂ) * Complex.I) / ((1 : ℂ) - (t : ℂ) * Complex.I)
  val_inv := by
    rw [div_mul_div_cancel₀ (one_add_mul_I_ne_zero t), div_self (one_sub_mul_I_ne_zero t)]
  inv_val := by
    rw [div_mul_div_cancel₀ (one_sub_mul_I_ne_zero t), div_self (one_add_mul_I_ne_zero t)]

/-- Underlying complex number of `PaperLib.Algebra.complexCayleyUnit t`. -/
@[simp, grind =]
lemma val_complexCayleyUnit (t : ℝ) :
    (complexCayleyUnit t : ℂ) =
      ((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 : ℂ) + (t : ℂ) * Complex.I) := rfl

/-- Every rational Cayley unit `(1 - t * I) / (1 + t * I)` lies in `normOneSubgroup ℝ ℂ`. -/
theorem complexCayleyUnit_mem_normOneSubgroup (t : ℝ) :
    complexCayleyUnit t ∈ normOneSubgroup ℝ ℂ := by
  rw [mem_normOneSubgroup_iff, val_complexCayleyUnit, Algebra.norm_complex_apply, map_div₀]
  have hpos : (0 : ℝ) < 1 + t * t := add_pos_of_pos_of_nonneg zero_lt_one (mul_self_nonneg t)
  have hnum : Complex.normSq ((1 : ℂ) - (t : ℂ) * Complex.I) = 1 + t * t := by
    simp [Complex.normSq_apply]
  have hden : Complex.normSq ((1 : ℂ) + (t : ℂ) * Complex.I) = 1 + t * t := by
    simp [Complex.normSq_apply]
  rw [hnum, hden, div_self hpos.ne']

/-- `-1 : ℝˣ` does not belong to `(TauCeti.Algebra.normUnits ℝ (S := ℂ)).range`. -/
theorem neg_one_notMem_range_normUnits_real_complex :
    (-1 : ℝˣ) ∉ (TauCeti.Algebra.normUnits ℝ (S := ℂ)).range := by
  intro h
  have hpos : (-1 : ℝˣ) ∈ Units.posSubgroup ℝ :=
    TauCeti.normGroup_real_complex ▸ TauCeti.mem_normGroup_iff_exists_normUnits.mpr h
  rw [Units.mem_posSubgroup] at hpos
  norm_num at hpos

/-- `TauCeti.Algebra.normUnits ℝ (S := ℂ)` is not surjective. -/
theorem not_surjective_normUnits_real_complex :
    ¬ Function.Surjective (TauCeti.Algebra.normUnits ℝ (S := ℂ)) := fun hsurj ↦
  neg_one_notMem_range_normUnits_real_complex (hsurj (-1))

/-- Nontriviality of `normCokernel ℝ ℂ`, witnessed by `1` and `QuotientGroup.mk (-1 : ℝˣ)`. -/
instance nontrivial_normCokernel_real_complex : Nontrivial (normCokernel ℝ ℂ) :=
  ⟨(1 : normCokernel ℝ ℂ), QuotientGroup.mk (-1 : ℝˣ), fun h ↦
    neg_one_notMem_range_normUnits_real_complex
      ((QuotientGroup.eq_one_iff (-1 : ℝˣ)).mp h.symm)⟩

end ComplexNormicTorusWitness

end PaperLib.Algebra
