module

public import PaperLib.GroupTheory.ArithmeticLattice.Congruence
public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.Defs
public import PaperLib.Topology.SurfaceMappingClass.SymplecticGeneration
public import Mathlib.GroupTheory.Torsion

import PaperLib.Topology.SurfaceMappingClass.AlexanderSeam
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

/-!
# Homological Torelli, Symplectic Congruence Subgroups, Minkowski, and Serre Rigidity

This module defines the basepoint-independent homological Torelli subgroup $\mathcal{I}(X)$ of a
path-connected space $X$, develops principal level-$\ell$ congruence subgroups of
$\mathrm{Sp}_{2m}(\mathbb{Z})$ on top of the $\mathrm{GL}_d(\mathbb{Z})$ congruence and Minkowski
torsion-freeness infrastructure in `PaperLib.GroupTheory.ArithmeticLattice.Congruence`, proves
symplectic Minkowski torsion-freeness at level $\ell \ge 3$ together with sharpness at $\ell = 2$,
and establishes Serre's finite-subgroup rigidity and virtual torsion-freeness for homomorphisms into
$\mathrm{Sp}_{2m}(\mathbb{Z})$ with torsion-free Torelli kernel:

0. **Homological Torelli subgroup**:
   - `Homeomorph.MappingClassGroup.homologicalTorelliSubgroup`: the normal kernel
     $\mathcal{I}(X) = \ker(\rho^{\mathrm{ab}}_{x_0}) \trianglelefteq \mathrm{Mod}^\pm(X)$ of the
     abelianized Hurewicz action on a path-connected space $X$, proved independent of $x_0 \in X$
     (`homologicalTorelliSubgroup_eq`) and illustrated on $S^1$
     (`homologicalTorelliSubgroup_circle_eq_bot`,
     `one_mem_and_mk_conjHomeomorph_notMem_homologicalTorelliSubgroup`).
1. **Symplectic principal congruence subgroups**:
   - `TauCeti.GLSymplecticFin.modHom`: entrywise modulo-$\ell$ reduction
     $\pi_\ell : \mathrm{Sp}_{2m}(\mathbb{Z}) \to \mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})$.
   - `TauCeti.GLSymplecticFin.principalCongruenceSubgroup`: the principal level-$\ell$ congruence
     subgroup $\Gamma_{2m}(\ell) = \ker(\pi_\ell)$ of $\mathrm{Sp}_{2m}(\mathbb{Z})$, bridged to
     `Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod` via
     `principalCongruenceSubgroup_eq_comap_subtype`, with entrywise divisibility characterization
     $\ell \mid (A_{i j} - \delta_{i j})$, normality, level-divisibility antitonicity,
     least-common-multiple intersections, and finite-index / quotient-cardinality divisibility and
     bounds for $\ell \ne 0$.
2. **Symplectic Minkowski torsion-freeness and level-$2$ sharpness**:
   - `TauCeti.GLSymplecticFin.eq_one_of_isOfFinOrder_of_mem_principalCongruenceSubgroup` and
     `TauCeti.GLSymplecticFin.isMulTorsionFree_principalCongruenceSubgroup`: torsion-freeness of
     $\Gamma_{2m}(\ell)$ for $\ell \ge 3$, deduced from
     `Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder` and
     contrasted with level-$2$ sharpness in positive rank
     (`neg_one_mem_principalCongruenceSubgroup_two`,
     `orderOf_neg_one_principalCongruenceSubgroup_two`,
     `not_isMulTorsionFree_principalCongruenceSubgroup_two`).
3. **Serre finite-subgroup rigidity**:
   - For any group homomorphism $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ whose Torelli subgroup
     `torelliSubgroup ρ` is torsion-free (`IsMulTorsionFree (torelliSubgroup ρ)`) and any
     $\ell \ge 3$, the level-$\ell$ preimage $G[\ell] = \rho^{-1}(\Gamma_{2m}(\ell))$ is normal,
     torsion-free, and of finite index dividing and bounded by
     $|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$, and every finite subgroup $K \le G$ embeds
     injectively into $\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})$ with
     $|K| \mid |\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$.

## Main declarations

* `Homeomorph.MappingClassGroup.homologicalTorelliSubgroup`,
  `Homeomorph.MappingClassGroup.homologicalTorelliSubgroup_eq`,
  `Homeomorph.MappingClassGroup.homologicalTorelliSubgroup_circle_eq_bot`,
  `Homeomorph.MappingClassGroup.one_mem_and_mk_conjHomeomorph_notMem_homologicalTorelliSubgroup`
* `TauCeti.GLSymplecticFin.modHom`,
  `TauCeti.GLSymplecticFin.principalCongruenceSubgroup`,
  `TauCeti.GLSymplecticFin.principalCongruenceSubgroup_eq_comap_subtype`,
  `TauCeti.GLSymplecticFin.mem_principalCongruenceSubgroup_iff_dvd`,
  `TauCeti.GLSymplecticFin.index_principalCongruenceSubgroup_dvd_card`,
  `TauCeti.GLSymplecticFin.index_principalCongruenceSubgroup_le_card`
* `TauCeti.GLSymplecticFin.eq_one_of_isOfFinOrder_of_mem_principalCongruenceSubgroup`,
  `TauCeti.GLSymplecticFin.isMulTorsionFree_principalCongruenceSubgroup`,
  `TauCeti.GLSymplecticFin.neg_one_mem_principalCongruenceSubgroup_two`,
  `TauCeti.GLSymplecticFin.orderOf_neg_one_principalCongruenceSubgroup_two`,
  `TauCeti.GLSymplecticFin.not_isMulTorsionFree_principalCongruenceSubgroup_two`
* `TauCeti.GLSymplecticFin.isMulTorsionFree_comap_principalCongruenceSubgroup`,
  `TauCeti.GLSymplecticFin.injective_domRestrict_modHom_comp_of_finite`,
  `TauCeti.GLSymplecticFin.card_subgroup_dvd_card_zmod_of_isMulTorsionFree_torelliSubgroup`
-/

@[expose] public section

open Matrix

/-! ### 0. Homological Torelli subgroup and basepoint independence -/

namespace Homeomorph.MappingClassGroup

section PathConnected

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]

/-- The **homological Torelli subgroup** $\mathcal{I}(X) \trianglelefteq \mathrm{Mod}^\pm(X)$ of a
path-connected topological space `X` at basepoint `x₀`, defined as the kernel of the abelianized
Hurewicz representation `toAbelianizationAut x₀` (and independent of `x₀` by
`homologicalTorelliSubgroup_eq`). -/
noncomputable def homologicalTorelliSubgroup (x₀ : X) : Subgroup (MappingClassGroup X) :=
  (toAbelianizationAut x₀).ker

/-- Definitional unfolding of `homologicalTorelliSubgroup x₀`. -/
theorem homologicalTorelliSubgroup_def (x₀ : X) :
    homologicalTorelliSubgroup x₀ = (toAbelianizationAut x₀).ker := rfl

/-- Compatibility of `homologicalTorelliSubgroup` with `MonoidHom.torelliSubgroup`. -/
theorem homologicalTorelliSubgroup_eq_torelliSubgroup (x₀ : X) :
    homologicalTorelliSubgroup x₀ = (toAbelianizationAut x₀).torelliSubgroup := rfl

/-- Membership criterion for `homologicalTorelliSubgroup x₀`. -/
@[simp, grind =]
theorem mem_homologicalTorelliSubgroup_iff {x₀ : X} {x : MappingClassGroup X} :
    x ∈ homologicalTorelliSubgroup x₀ ↔ toAbelianizationAut x₀ x = 1 := Iff.rfl

/-- The homological Torelli subgroup of `MappingClassGroup X` is normal. -/
instance instNormalHomologicalTorelliSubgroup (x₀ : X) :
    (homologicalTorelliSubgroup x₀).Normal :=
  (toAbelianizationAut x₀).normal_ker

/-- Basepoint independence of the homological Torelli subgroup $\mathcal{I}(X)$ across any two
points `x₀ x₁ : X` of a path-connected space `X`. -/
theorem homologicalTorelliSubgroup_eq (x₀ x₁ : X) :
    homologicalTorelliSubgroup x₀ = homologicalTorelliSubgroup x₁ := by
  ext x
  rw [mem_homologicalTorelliSubgroup_iff, mem_homologicalTorelliSubgroup_iff,
    ← congr_abelianizationMulEquivOfPathConnected_toAbelianizationAut x₀ x₁ x]
  let e := MulAut.congr (FundamentalGroup.abelianizationMulEquivOfPathConnected x₀ x₁)
  exact (map_eq_one_iff e e.injective).symm

end PathConnected

section CircleWitness

private lemma abelianizationMulEquivOfPathConnected_abelianizationMap_eq_mapOfEq
    {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (f : C(X, X)) {x y : X}
    (hf : f x = y) (c : Group.Abelianization (FundamentalGroup X x)) :
    FundamentalGroup.abelianizationMulEquivOfPathConnected (f x) y
      (FundamentalGroup.abelianizationMap f x c) =
      FundamentalGroup.abelianizationMapOfEq f hf c := by
  subst hf
  simp

/-- Complex conjugation `[Circle.conjHomeomorph]` does not belong to the homological Torelli
subgroup of `Circle` at any basepoint `z : Circle`. -/
theorem mk_conjHomeomorph_notMem_homologicalTorelliSubgroup (z : Circle) :
    mk Circle.conjHomeomorph ∉ homologicalTorelliSubgroup z := by
  rw [homologicalTorelliSubgroup_eq z (1 : Circle), mem_homologicalTorelliSubgroup_iff]
  intro hmem
  let g₀ : FundamentalGroup Circle 1 :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)
  have h1 := DFunLike.congr_fun hmem (Group.Abelianization.of g₀)
  have hconj1 : Circle.conjHomeomorph.toContinuousMap 1 = 1 := by simp
  rw [toAbelianizationAut_mk_apply, MulAut.one_apply,
    abelianizationMulEquivOfPathConnected_abelianizationMap_eq_mapOfEq _ hconj1,
    FundamentalGroup.abelianizationMapOfEq_of] at h1
  let φ : Group.Abelianization (FundamentalGroup Circle 1) →* Multiplicative ℤ :=
    Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom
  have hφ := congrArg φ h1
  have hφ_of (w : FundamentalGroup Circle 1) :
      φ (Group.Abelianization.of w) = Circle.fundamentalGroupMulEquiv 1 w := by
    simp [φ]
  rw [hφ_of, hφ_of] at hφ
  let γ₁ : Path (1 : Circle) 1 :=
    (Circle.expLoop.map Circle.conjHomeomorph.toContinuousMap.continuous).cast
      hconj1.symm hconj1.symm
  have hmap : FundamentalGroup.mapOfEq Circle.conjHomeomorph.toContinuousMap hconj1 g₀ =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) := by
    rw [FundamentalGroup.mapOfEq_apply, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
  rw [hmap, Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_expLoop] at hφ
  have hdeg : Circle.degree γ₁ = -1 := by
    have hcongr : Circle.degree γ₁ =
        Circle.degree (Circle.expLoop.map Circle.conjHomeomorph.toContinuousMap.continuous) :=
      Circle.degree_congr γ₁
        (Circle.expLoop.map Circle.conjHomeomorph.toContinuousMap.continuous) (fun _ ↦ rfl)
    rw [hcongr,
      ContinuousMap.degree_map_eq_circleDegree_mul Circle.conjHomeomorph.toContinuousMap,
      ContinuousMap.circleDegree_conjHomeomorph, Circle.degree_expLoop]
    ring
  rw [hdeg] at hφ
  exact absurd (Multiplicative.ofAdd.injective hφ) (by decide)

/-- On `Circle`, the homological Torelli subgroup $\mathcal{I}(S^1)$ is trivial at every
basepoint `z : Circle`. -/
@[simp]
theorem homologicalTorelliSubgroup_circle_eq_bot (z : Circle) :
    homologicalTorelliSubgroup z = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun x hx ↦ ?_
  obtain ⟨h, rfl⟩ := mk_surjective Circle x
  rcases Int.units_eq_one_or (circleOrientationHom h) with h1 | hneg
  · exact mk_eq_one_iff.mpr
      (mem_isotopyIdentitySubgroup_iff.mp (mem_isotopyIdentitySubgroup_circle_iff.mpr h1))
  · have heq : mk h = mk Circle.conjHomeomorph := by
      apply mappingClassGroupCircleMulEquiv.injective
      rw [mappingClassGroupCircleMulEquiv_mk, hneg,
        mappingClassGroupCircleMulEquiv_mk_conjHomeomorph]
    rw [heq] at hx
    exact False.elim (mk_conjHomeomorph_notMem_homologicalTorelliSubgroup z hx)

/-- Positive and negative `[Nontrivial]` membership witnesses on `Circle` for
`Homeomorph.MappingClassGroup.homologicalTorelliSubgroup`. -/
theorem one_mem_and_mk_conjHomeomorph_notMem_homologicalTorelliSubgroup (z : Circle) :
    (1 : MappingClassGroup Circle) ∈ homologicalTorelliSubgroup z ∧
      mk Circle.conjHomeomorph ∉ homologicalTorelliSubgroup z :=
  ⟨one_mem _, mk_conjHomeomorph_notMem_homologicalTorelliSubgroup z⟩

end CircleWitness

end Homeomorph.MappingClassGroup

/-! ### 1. Symplectic principal congruence subgroups -/

namespace TauCeti.GLSymplecticFin

/-- Entrywise modulo-$\ell$ reduction homomorphism
$\pi_\ell : \mathrm{Sp}_{2m}(\mathbb{Z}) \to \mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})$. -/
def modHom (m ℓ : ℕ) : GLSymplecticFin m ℤ →* GLSymplecticFin m (ZMod ℓ) :=
  GLSymplecticFin.map m ℤ (Int.castRingHom (ZMod ℓ))

/-- `modHom m ℓ` agrees with `GLSymplecticFin.map m ℤ (Int.castRingHom (ZMod ℓ))`. -/
theorem modHom_eq_map (m ℓ : ℕ) :
    modHom m ℓ = GLSymplecticFin.map m ℤ (Int.castRingHom (ZMod ℓ)) := rfl

/-- Entrywise modulo-$\ell$ reduction formula for `modHom m ℓ`. -/
@[simp, grind =]
theorem coe_modHom_apply (m ℓ : ℕ) (A : GLSymplecticFin m ℤ) (i j : Fin (m + m)) :
    (((modHom m ℓ A : GLSymplecticFin m (ZMod ℓ)) : GL (Fin (m + m)) (ZMod ℓ)) :
        Matrix (Fin (m + m)) (Fin (m + m)) (ZMod ℓ)) i j =
      ((((A : GLSymplecticFin m ℤ) : GL (Fin (m + m)) ℤ) :
        Matrix (Fin (m + m)) (Fin (m + m)) ℤ) i j : ZMod ℓ) := by
  rw [modHom_eq_map, coe_map]; simp [Matrix.GeneralLinearGroup.map_apply]

/-- The **principal level-$\ell$ symplectic congruence subgroup**
$\Gamma_{2m}(\ell) = \ker(\pi_\ell) \trianglelefteq \mathrm{Sp}_{2m}(\mathbb{Z})$. -/
def principalCongruenceSubgroup (m ℓ : ℕ) : Subgroup (GLSymplecticFin m ℤ) := (modHom m ℓ).ker

/-- Definitional unfolding of `principalCongruenceSubgroup m ℓ`. -/
lemma principalCongruenceSubgroup_def (m ℓ : ℕ) :
    principalCongruenceSubgroup m ℓ = (modHom m ℓ).ker := rfl

/-- Membership criterion for `principalCongruenceSubgroup m ℓ`. -/
@[simp, grind =]
theorem mem_principalCongruenceSubgroup_iff {m ℓ : ℕ} {A : GLSymplecticFin m ℤ} :
    A ∈ principalCongruenceSubgroup m ℓ ↔ modHom m ℓ A = 1 := Iff.rfl

/-- `principalCongruenceSubgroup m ℓ` is the preimage of
`Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin (m + m)) ℓ` under the inclusion
$\mathrm{Sp}_{2m}(\mathbb{Z}) \hookrightarrow \mathrm{GL}_{2m}(\mathbb{Z})$. -/
theorem principalCongruenceSubgroup_eq_comap_subtype (m ℓ : ℕ) :
    principalCongruenceSubgroup m ℓ =
      (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod (Fin (m + m)) ℓ).comap
        (GLSymplecticFin m ℤ).subtype := by
  ext A
  rw [mem_principalCongruenceSubgroup_iff, Subgroup.mem_comap, Subgroup.coe_subtype,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_def, MonoidHom.mem_ker, modHom_eq_map,
    ← Subtype.coe_inj, coe_map, OneMemClass.coe_one]

/-- Entrywise divisibility characterization of $\Gamma_{2m}(\ell)$: $A \in \Gamma_{2m}(\ell)$ if
and only if $\ell \mid (A_{i j} - \delta_{i j})$ in $\mathbb{Z}$ for all $i, j$. -/
theorem mem_principalCongruenceSubgroup_iff_dvd {m ℓ : ℕ} {A : GLSymplecticFin m ℤ} :
    A ∈ principalCongruenceSubgroup m ℓ ↔
      ∀ i j, (ℓ : ℤ) ∣
        ((((A : GL (Fin (m + m)) ℤ) : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) i j) -
          (1 : Matrix (Fin (m + m)) (Fin (m + m)) ℤ) i j) := by
  rw [principalCongruenceSubgroup_eq_comap_subtype, Subgroup.mem_comap, Subgroup.coe_subtype,
    Matrix.GeneralLinearGroup.mem_principalCongruenceSubgroupZMod_iff_dvd]

/-- Every principal symplectic congruence subgroup $\Gamma_{2m}(\ell)$ is normal in
$\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
instance instNormalPrincipalCongruenceSubgroup (m ℓ : ℕ) :
    (principalCongruenceSubgroup m ℓ).Normal := (modHom m ℓ).normal_ker

/-- At level `1`, the principal congruence subgroup equals `⊤`. -/
@[simp]
theorem principalCongruenceSubgroup_one (m : ℕ) : principalCongruenceSubgroup m 1 = ⊤ := by
  rw [principalCongruenceSubgroup_eq_comap_subtype,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_one, Subgroup.comap_top]

/-- At level `0`, the principal congruence subgroup equals `⊥`. -/
@[simp]
theorem principalCongruenceSubgroup_zero (m : ℕ) : principalCongruenceSubgroup m 0 = ⊥ := by
  rw [principalCongruenceSubgroup_eq_comap_subtype,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_zero]; ext A; simp

/-- Divisibility of levels $\ell_1 \mid \ell_2$ reverses inclusion of symplectic principal
congruence subgroups: $\Gamma_{2m}(\ell_2) \le \Gamma_{2m}(\ell_1)$. -/
theorem principalCongruenceSubgroup_anti_of_dvd {m ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ∣ ℓ₂) :
    principalCongruenceSubgroup m ℓ₂ ≤ principalCongruenceSubgroup m ℓ₁ := by
  rw [principalCongruenceSubgroup_eq_comap_subtype, principalCongruenceSubgroup_eq_comap_subtype]
  exact Subgroup.comap_mono
    (Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_anti_of_dvd h)

/-- The level-$\mathrm{lcm}(\ell_1, \ell_2)$ congruence subgroup is the infimum of the
level-$\ell_1$ and level-$\ell_2$ congruence subgroups. -/
@[simp]
theorem principalCongruenceSubgroup_lcm (m ℓ₁ ℓ₂ : ℕ) :
    principalCongruenceSubgroup m (Nat.lcm ℓ₁ ℓ₂) =
      principalCongruenceSubgroup m ℓ₁ ⊓ principalCongruenceSubgroup m ℓ₂ := by
  rw [principalCongruenceSubgroup_eq_comap_subtype, principalCongruenceSubgroup_eq_comap_subtype,
    principalCongruenceSubgroup_eq_comap_subtype,
    Matrix.GeneralLinearGroup.principalCongruenceSubgroupZMod_lcm, Subgroup.comap_inf]

/-- Canonical injective group homomorphism from $\mathrm{Sp}_{2m}(\mathbb{Z}) / \Gamma_{2m}(\ell)$
into $\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})$. -/
def quotientPrincipalCongruenceToMod (m ℓ : ℕ) :
    GLSymplecticFin m ℤ ⧸ principalCongruenceSubgroup m ℓ →* GLSymplecticFin m (ZMod ℓ) :=
  QuotientGroup.kerLift (modHom m ℓ)

/-- Evaluation of `quotientPrincipalCongruenceToMod m ℓ` on a quotient class. -/
@[simp]
theorem quotientPrincipalCongruenceToMod_mk (m ℓ : ℕ) (A : GLSymplecticFin m ℤ) :
    quotientPrincipalCongruenceToMod m ℓ (QuotientGroup.mk A) = modHom m ℓ A := rfl

/-- The quotient homomorphism `quotientPrincipalCongruenceToMod m ℓ` from
$\mathrm{Sp}_{2m}(\mathbb{Z}) / \Gamma_{2m}(\ell)$ into
$\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})$ is injective. -/
theorem injective_quotientPrincipalCongruenceToMod (m ℓ : ℕ) :
    Function.Injective (quotientPrincipalCongruenceToMod m ℓ) :=
  QuotientGroup.kerLift_injective (modHom m ℓ)

/-- For every nonzero level $\ell$, $\Gamma_{2m}(\ell)$ has finite index in
$\mathrm{Sp}_{2m}(\mathbb{Z})$. -/
instance instFiniteIndexPrincipalCongruenceSubgroup (m ℓ : ℕ) [NeZero ℓ] :
    (principalCongruenceSubgroup m ℓ).FiniteIndex := Subgroup.finiteIndex_ker (modHom m ℓ)

/-- The index $[\mathrm{Sp}_{2m}(\mathbb{Z}) : \Gamma_{2m}(\ell)]$ divides
$|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem index_principalCongruenceSubgroup_dvd_card (m ℓ : ℕ) :
    (principalCongruenceSubgroup m ℓ).index ∣ Nat.card (GLSymplecticFin m (ZMod ℓ)) := by
  rw [principalCongruenceSubgroup_def, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card (modHom m ℓ).range

/-- For every nonzero level $\ell$, the index $[\mathrm{Sp}_{2m}(\mathbb{Z}) : \Gamma_{2m}(\ell)]$
is at most $|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem index_principalCongruenceSubgroup_le_card (m ℓ : ℕ) [NeZero ℓ] :
    (principalCongruenceSubgroup m ℓ).index ≤ Nat.card (GLSymplecticFin m (ZMod ℓ)) :=
  Nat.le_of_dvd Nat.card_pos (index_principalCongruenceSubgroup_dvd_card m ℓ)

/-! ### 2. Symplectic congruence torsion-freeness, level-$2$ sharpness, and Serre rigidity -/

/-- For $\ell \ge 3$, every torsion element in $\Gamma_{2m}(\ell) \le \mathrm{Sp}_{2m}(\mathbb{Z})$
is trivial. -/
theorem eq_one_of_isOfFinOrder_of_mem_principalCongruenceSubgroup {m ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {A : GLSymplecticFin m ℤ} (hcong : A ∈ principalCongruenceSubgroup m ℓ)
    (hfin : IsOfFinOrder A) : A = 1 := by
  apply Subtype.ext
  refine Matrix.GeneralLinearGroup.eq_one_of_mem_principalCongruenceSubgroupZMod_of_isOfFinOrder
    hℓ ?_ ((GLSymplecticFin m ℤ).subtype.isOfFinOrder hfin)
  rwa [principalCongruenceSubgroup_eq_comap_subtype, Subgroup.mem_comap] at hcong

/-- **Symplectic Minkowski torsion-freeness theorem**: for every $m \ge 0$ and every $\ell \ge 3$,
the principal level-$\ell$ symplectic congruence subgroup $\Gamma_{2m}(\ell)$ is torsion-free. -/
theorem isMulTorsionFree_principalCongruenceSubgroup (m : ℕ) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree (principalCongruenceSubgroup m ℓ) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ hg1 (Subtype.ext ?_)
  exact eq_one_of_isOfFinOrder_of_mem_principalCongruenceSubgroup hℓ g.property
    ((principalCongruenceSubgroup m ℓ).subtype.isOfFinOrder hfin)

/-- Negation on `GLSymplecticFin m R` induced by scalar negation in $\mathrm{GL}_{2m}(R)$. -/
instance instHasDistribNegGLSymplecticFin (m : ℕ) (R : Type*) [CommRing R] :
    HasDistribNeg (GLSymplecticFin m R) :=
  let hneg : ∀ g : GLSymplecticFin m R, (-g.val : GL (Fin (m + m)) R) ∈ GLSymplecticFin m R :=
    fun g ↦ GLSymplecticFin.mem_iff.mpr (by simpa using GLSymplecticFin.mem_iff.mp g.property)
  { neg g := ⟨-g.val, hneg g⟩
    neg_neg g := Subtype.ext (neg_neg g.val)
    neg_mul g h := Subtype.ext (neg_mul g.val h.val)
    mul_neg g h := Subtype.ext (mul_neg g.val h.val) }

/-- Underlying `GL (Fin (m + m)) R` matrix of `-g` in `GLSymplecticFin m R`. -/
@[simp, grind =]
theorem coe_neg_glSymplecticFin (m : ℕ) {R : Type*} [CommRing R] (g : GLSymplecticFin m R) :
    ((-g : GLSymplecticFin m R) : GL (Fin (m + m)) R) = -(g : GL (Fin (m + m)) R) := rfl

/-- At level $\ell = 2$, the central involution $-1 = -I_{2m}$ belongs to $\Gamma_{2m}(2)$ for
every $m \ge 0$. -/
theorem neg_one_mem_principalCongruenceSubgroup_two (m : ℕ) :
    (-1 : GLSymplecticFin m ℤ) ∈ principalCongruenceSubgroup m 2 := by
  refine mem_principalCongruenceSubgroup_iff_dvd.mpr fun i j ↦ ?_
  rw [coe_neg_glSymplecticFin]
  by_cases hij : i = j
  · subst hij; exact ⟨-1, by simp⟩
  · simp [hij]

/-- Distributive negation on $\Gamma_{2m}(2)$, making `-1 : principalCongruenceSubgroup m 2`
well-typed. -/
instance instHasDistribNegPrincipalCongruenceSubgroupTwo (m : ℕ) :
    HasDistribNeg (principalCongruenceSubgroup m 2) :=
  let hneg : ∀ g : principalCongruenceSubgroup m 2,
      (-g.val : GLSymplecticFin m ℤ) ∈ principalCongruenceSubgroup m 2 := fun g ↦ by
    rw [← neg_one_mul]; exact mul_mem (neg_one_mem_principalCongruenceSubgroup_two m) g.property
  { neg g := ⟨-g.val, hneg g⟩
    neg_neg g := Subtype.ext (neg_neg g.val)
    neg_mul g h := Subtype.ext (neg_mul g.val h.val)
    mul_neg g h := Subtype.ext (mul_neg g.val h.val) }

/-- Underlying `GLSymplecticFin m ℤ` element of `-g` in `principalCongruenceSubgroup m 2`. -/
@[simp, grind =]
theorem coe_neg_principalCongruenceSubgroup_two (m : ℕ) (g : principalCongruenceSubgroup m 2) :
    ((-g : principalCongruenceSubgroup m 2) : GLSymplecticFin m ℤ) = -(g : GLSymplecticFin m ℤ) :=
  rfl

/-- In positive rank $m + 1 \ge 1$, the central involution $-1$ is nontrivial in
$\mathrm{Sp}_{2(m+1)}(\mathbb{Z})$. -/
theorem neg_one_ne_one_glSymplecticFin (m : ℕ) :
    (-1 : GLSymplecticFin (m + 1) ℤ) ≠ 1 := by
  intro h
  have h00 := congrArg (fun g : GLSymplecticFin (m + 1) ℤ ↦
    (((g : GL (Fin ((m + 1) + (m + 1))) ℤ) :
      Matrix (Fin ((m + 1) + (m + 1))) (Fin ((m + 1) + (m + 1))) ℤ) 0 0)) h
  norm_num [coe_neg_glSymplecticFin] at h00

/-- In positive rank $m + 1 \ge 1$, the central involution $-1$ is nontrivial in
$\Gamma_{2(m+1)}(2)$. -/
theorem neg_one_ne_one_principalCongruenceSubgroup_two (m : ℕ) :
    (-1 : principalCongruenceSubgroup (m + 1) 2) ≠ 1 :=
  fun h ↦ neg_one_ne_one_glSymplecticFin m (congrArg Subtype.val h)

/-- In positive rank $m + 1 \ge 1$, $-1$ has exact multiplicative order $2$ in
$\mathrm{Sp}_{2(m+1)}(\mathbb{Z})$. -/
theorem orderOf_neg_one_glSymplecticFin (m : ℕ) :
    orderOf (-1 : GLSymplecticFin (m + 1) ℤ) = 2 :=
  orderOf_eq_prime (by simp) (neg_one_ne_one_glSymplecticFin m)

/-- In positive rank $m + 1 \ge 1$, $-1$ has exact multiplicative order $2$ in
$\Gamma_{2(m+1)}(2)$. -/
theorem orderOf_neg_one_principalCongruenceSubgroup_two (m : ℕ) :
    orderOf (-1 : principalCongruenceSubgroup (m + 1) 2) = 2 :=
  orderOf_eq_prime (by simp) (neg_one_ne_one_principalCongruenceSubgroup_two m)

/-- **Sharpness of $\ell \ge 3$ in Minkowski's symplectic theorem**: for every $m \ge 0$, the
level-$2$ principal symplectic congruence subgroup $\Gamma_{2(m+1)}(2)$ is not torsion-free. -/
theorem not_isMulTorsionFree_principalCongruenceSubgroup_two (m : ℕ) :
    ¬ IsMulTorsionFree (principalCongruenceSubgroup (m + 1) 2) := fun htf ↦ by
  have hle := htf.orderOf_le_one (-1 : principalCongruenceSubgroup (m + 1) 2)
  rw [orderOf_neg_one_principalCongruenceSubgroup_two] at hle
  omega

section SerreRigidity

variable {G : Type*} [Group G] {m : ℕ} (ρ : G →* GLSymplecticFin m ℤ)

/-- The level-$\ell$ congruence preimage $G[\ell] = \rho^{-1}(\Gamma_{2m}(\ell)) \trianglelefteq G$
of a symplectic representation $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ equals
$\ker(\pi_\ell \circ \rho)$. -/
theorem comap_principalCongruenceSubgroup_eq_ker (ℓ : ℕ) :
    (principalCongruenceSubgroup m ℓ).comap ρ = ((modHom m ℓ).comp ρ).ker := rfl

/-- For every level $\ell$, $\rho^{-1}(\Gamma_{2m}(\ell))$ is normal in $G$. -/
instance instNormalComapPrincipalCongruenceSubgroup (ℓ : ℕ) :
    ((principalCongruenceSubgroup m ℓ).comap ρ).Normal := Subgroup.normal_comap ρ

/-- For every nonzero level $\ell$, $\rho^{-1}(\Gamma_{2m}(\ell))$ has finite index in $G$. -/
instance instFiniteIndexComapPrincipalCongruenceSubgroup (ℓ : ℕ) [NeZero ℓ] :
    ((principalCongruenceSubgroup m ℓ).comap ρ).FiniteIndex := by
  rw [comap_principalCongruenceSubgroup_eq_ker]
  exact Subgroup.finiteIndex_ker ((modHom m ℓ).comp ρ)

/-- The index $[G : \rho^{-1}(\Gamma_{2m}(\ell))]$ divides
$|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem index_comap_principalCongruenceSubgroup_dvd_card (ℓ : ℕ) :
    ((principalCongruenceSubgroup m ℓ).comap ρ).index ∣
      Nat.card (GLSymplecticFin m (ZMod ℓ)) := by
  rw [comap_principalCongruenceSubgroup_eq_ker, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card ((modHom m ℓ).comp ρ).range

/-- For every nonzero level $\ell$, $[G : \rho^{-1}(\Gamma_{2m}(\ell))] \le
|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem index_comap_principalCongruenceSubgroup_le_card (ℓ : ℕ) [NeZero ℓ] :
    ((principalCongruenceSubgroup m ℓ).comap ρ).index ≤
      Nat.card (GLSymplecticFin m (ZMod ℓ)) :=
  Nat.le_of_dvd Nat.card_pos (index_comap_principalCongruenceSubgroup_dvd_card ρ ℓ)

variable {ρ}

/-- **Serre virtual torsion-freeness**: if $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ has
torsion-free Torelli subgroup $\ker(\rho)$, then for every $\ell \ge 3$ any finite-order element in
$\rho^{-1}(\Gamma_{2m}(\ell))$ is trivial. -/
theorem eq_one_of_isOfFinOrder_of_mem_comap_principalCongruenceSubgroup
    (htf : IsMulTorsionFree (torelliSubgroup ρ)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {g : G} (hg : g ∈ (principalCongruenceSubgroup m ℓ).comap ρ) (hfin : IsOfFinOrder g) :
    g = 1 := by
  have hρg : ρ g = 1 :=
    eq_one_of_isOfFinOrder_of_mem_principalCongruenceSubgroup hℓ hg (ρ.isOfFinOrder hfin)
  have hg_ker : g ∈ torelliSubgroup ρ := mem_torelliSubgroup_iff.mpr hρg
  have hfin_ker : IsOfFinOrder (⟨g, hg_ker⟩ : torelliSubgroup ρ) := by
    rw [isOfFinOrder_iff_pow_eq_one] at hfin ⊢
    obtain ⟨n, hn0, hn⟩ := hfin
    exact ⟨n, hn0, Subtype.ext (by simpa using hn)⟩
  by_contra hg1
  exact not_isOfFinOrder_of_isMulTorsionFree (fun h ↦ hg1 (congrArg Subtype.val h)) hfin_ker

/-- **Serre virtual torsion-freeness** (subgroup form): if
$\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ has torsion-free Torelli subgroup, then for every
$\ell \ge 3$ the normal finite-index level-$\ell$ subgroup $\rho^{-1}(\Gamma_{2m}(\ell))$ is
torsion-free. -/
theorem isMulTorsionFree_comap_principalCongruenceSubgroup
    (htf : IsMulTorsionFree (torelliSubgroup ρ)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    IsMulTorsionFree ((principalCongruenceSubgroup m ℓ).comap ρ) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg1 hfin ↦ hg1 (Subtype.ext ?_)
  exact eq_one_of_isOfFinOrder_of_mem_comap_principalCongruenceSubgroup htf hℓ g.property
    (((principalCongruenceSubgroup m ℓ).comap ρ).subtype.isOfFinOrder hfin)

/-- **Serre finite-subgroup rigidity** (injectivity): if $\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$
has torsion-free Torelli subgroup and $\ell \ge 3$, then for every finite subgroup $K \le G$ the
restricted modulo-$\ell$ representation
$((\pi_\ell \circ \rho)|_K : K \to \mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z}))$ is injective. -/
theorem injective_domRestrict_modHom_comp_of_finite
    (htf : IsMulTorsionFree (torelliSubgroup ρ)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (K : Subgroup G) [Finite K] :
    Function.Injective (((modHom m ℓ).comp ρ).domRestrict K) := by
  intro x y hxy
  apply Subtype.ext
  apply inv_mul_eq_one.mp
  have hmem : (x : G)⁻¹ * (y : G) ∈ (principalCongruenceSubgroup m ℓ).comap ρ := by
    rw [comap_principalCongruenceSubgroup_eq_ker, MonoidHom.mem_ker, map_mul, map_inv,
      ← MonoidHom.domRestrict_apply ((modHom m ℓ).comp ρ) K x,
      ← MonoidHom.domRestrict_apply ((modHom m ℓ).comp ρ) K y, hxy, inv_mul_cancel]
  have hfin : IsOfFinOrder ((x : G)⁻¹ * (y : G)) :=
    K.subtype.isOfFinOrder (isOfFinOrder_of_finite (x⁻¹ * y : K))
  exact eq_one_of_isOfFinOrder_of_mem_comap_principalCongruenceSubgroup htf hℓ hmem hfin

/-- **Serre finite-subgroup rigidity** (cardinality divisibility): if
$\rho : G \to \mathrm{Sp}_{2m}(\mathbb{Z})$ has torsion-free Torelli subgroup and $\ell \ge 3$,
then the order of every finite subgroup $K \le G$ divides
$|\mathrm{Sp}_{2m}(\mathbb{Z}/\ell\mathbb{Z})|$. -/
theorem card_subgroup_dvd_card_zmod_of_isMulTorsionFree_torelliSubgroup
    (htf : IsMulTorsionFree (torelliSubgroup ρ)) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (K : Subgroup G) [Finite K] :
    Nat.card K ∣ Nat.card (GLSymplecticFin m (ZMod ℓ)) :=
  Subgroup.card_dvd_of_injective _ (injective_domRestrict_modHom_comp_of_finite htf hℓ K)

end SerreRigidity

end TauCeti.GLSymplecticFin

end
