/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Braid.PureBraidOrderability
public import PaperLib.GroupTheory.Braid.SurfaceBraid.SubsurfaceInjection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv

import PaperLib.GroupTheory.Braid.LawrenceKrammer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free Subgroups, Planar Configuration Spaces, Left-Orderability, and Complex Linearity of Braids

This module develops four structural pillars for Emil Artin's finite-strand braid groups
`TauCeti.BraidGroup n`, three proved under standard Lean axioms together with one canonical
published external pillar:

1. **Free subgroups, non-freeness for $n \ge 3$, and low-strand base cases** under standard Lean
   axioms:
   - `PaperLib.BraidGroup.freeTwoToBraidHom` and `PaperLib.BraidGroup.freeTwoToBraidHom_injective`:
     injective pure-subgroup embedding `FreeGroup (Fin 2) →* BraidGroup n` for every `n ≥ 3` via
     Emil Artin's pure braid combing isomorphism.
   - `PaperLib.BraidGroup.isEmpty_mulEquiv_freeGroup_of_three_le` and
     `PaperLib.BraidGroup.exists_mulEquiv_freeGroup_iff`: `BraidGroup n` is not isomorphic to any
     free group `FreeGroup α` for `n ≥ 3`, and is isomorphic to a free group if and only if
     `n ≤ 2`.
   - `PaperLib.BraidGroup.isLeftOrderable_of_le_two`,
     `PaperLib.BraidGroup.isMulTorsionFree_of_le_two`, and
     `PaperLib.BraidGroup.exists_injective_generalLinearGroup_complex_of_le_two`: unconditional
     $n \le 2$ base cases for left-orderability, torsion-freeness, and complex linearity.
2. **Planar and complex-plane configuration-space homotopy equivalences and braid isomorphisms**:
   - `PaperLib.Topology.complexHomeomorphEuclideanTwo`,
     `PaperLib.Topology.OrderedConfigurationSpace.euclideanTwoHomotopyEquivDisk`,
     `PaperLib.Topology.UnorderedConfigurationSpace.euclideanTwoHomotopyEquivDisk`: radial scaling
     homotopy equivalences $F_n(\mathbb{R}^2) \simeq F_n(D^2)$ and
     $C_n(\mathbb{R}^2) \simeq C_n(D^2)$.
   - `PaperLib.Topology.SurfaceBraidGroup.euclideanTwoBraidMulEquiv`,
     `PaperLib.Topology.SurfaceBraidGroup.complexBraidMulEquiv`,
     `PaperLib.Topology.SurfacePureBraidGroup.euclideanTwoPureBraidMulEquiv`,
     `PaperLib.Topology.SurfacePureBraidGroup.complexPureBraidMulEquiv`: group isomorphisms
     $\pi_1(C_n(\mathbb{R}^2), [p_0]) \simeq^* B_n$,
     $\pi_1(C_n(\mathbb{C}), [z_0]) \simeq^* B_n$, and pure counterparts deduced from
     `PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquiv`.
3. **Dehornoy left-orderability and torsion-freeness**:
   - `PaperLib.BraidGroup.isLeftOrderable` (Dehornoy 1994),
     `PaperLib.BraidGroup.isMulTorsionFree`,
     `PaperLib.BraidGroup.orderOf_eq_zero_of_ne_one`, and
     `PaperLib.BraidGroup.pow_eq_one_iff`.
4. **Bigelow--Krammer complex linearity** (proved unconditionally under standard Lean axioms via
   `PaperLib.GroupTheory.Braid.LawrenceKrammer`):
   - `PaperLib.BraidGroup.exists_injective_generalLinearGroup_complex` (Bigelow 2001; Krammer 2002)
     and `PaperLib.BraidGroup.exists_injective_units_matrix_complex`.

## Main definitions

* `PaperLib.BraidGroup.freeTwoToBraidHom`
* `PaperLib.Topology.complexHomeomorphEuclideanTwo`,
  `PaperLib.Topology.OrderedConfigurationSpace.radialScale`,
  `PaperLib.Topology.OrderedConfigurationSpace.orderedRadialRetract`,
  `PaperLib.Topology.OrderedConfigurationSpace.orderedDiskIncl`,
  `PaperLib.Topology.OrderedConfigurationSpace.euclideanTwoHomotopyEquivDisk`,
  `PaperLib.Topology.OrderedConfigurationSpace.complexHomotopyEquivDisk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.unorderedRadialRetract`,
  `PaperLib.Topology.UnorderedConfigurationSpace.unorderedDiskIncl`,
  `PaperLib.Topology.UnorderedConfigurationSpace.euclideanTwoHomotopyEquivDisk`,
  `PaperLib.Topology.UnorderedConfigurationSpace.complexHomotopyEquivDisk`,
  `PaperLib.Topology.SurfaceBraidGroup.euclideanTwoBraidMulEquiv`,
  `PaperLib.Topology.SurfaceBraidGroup.complexBraidMulEquiv`,
  `PaperLib.Topology.SurfacePureBraidGroup.euclideanTwoPureBraidMulEquiv`,
  `PaperLib.Topology.SurfacePureBraidGroup.complexPureBraidMulEquiv`

## Main results

* `PaperLib.BraidGroup.freeTwoToBraidHom_injective`,
  `PaperLib.BraidGroup.mem_pureSubgroup_freeTwoToBraidHom`
* `PaperLib.BraidGroup.sigma_zero_one_braid_and_not_commute`,
  `PaperLib.BraidGroup.isEmpty_mulEquiv_freeGroup_of_three_le`,
  `PaperLib.BraidGroup.exists_mulEquiv_freeGroup_iff`,
  `PaperLib.BraidGroup.isLeftOrderable_of_le_two`,
  `PaperLib.BraidGroup.isMulTorsionFree_of_le_two`,
  `PaperLib.BraidGroup.exists_injective_generalLinearGroup_complex_of_le_two`
* `PaperLib.BraidGroup.isLeftOrderable`, `PaperLib.BraidGroup.isMulTorsionFree`,
  `PaperLib.BraidGroup.orderOf_eq_zero_of_ne_one`, `PaperLib.BraidGroup.pow_eq_one_iff`,
  `PaperLib.BraidGroup.exists_injective_generalLinearGroup_complex`,
  `PaperLib.BraidGroup.exists_injective_units_matrix_complex`

## References

- E. Fadell and L. Neuwirth, "Configuration spaces", *Math. Scand.* **10** (1962), 111–118
  (DOI: `10.7146/math.scand.a-10517`).
- J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies,
  Princeton University Press, 1974.
- P. Dehornoy, "Braid groups and left distributive operations", *Trans. Amer. Math. Soc.* **345**
  (1994), no. 1, 115–150, Theorem A (DOI: `10.1090/s0002-9947-1994-1214782-4`).
- S. J. Bigelow, "Braid groups are linear", *J. Amer. Math. Soc.* **14** (2001), no. 2, 471–486,
  Theorem 1.1 (DOI: `10.1090/s0894-0347-00-00361-1`).
- D. Krammer, "Braid groups are linear", *Ann. of Math.* (2) **155** (2002), no. 1, 131–163,
  Theorem 6.1 (DOI: `10.2307/3062152`).
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics, Springer, 2008
  (DOI: `10.1007/978-0-387-68548-9`).
-/

public section

noncomputable section

open scoped ContinuousMap unitInterval

namespace PaperLib

namespace BraidGroup

open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-! ### 1. Free Subgroups, Non-Freeness for $n \ge 3$, and Low-Strand Base Cases -/

section FreeSubgroupsAndBaseCases

/-- Canonical injective group homomorphism `FreeGroup (Fin 2) →* BraidGroup n` (`n ≥ 3`) obtained
by composing `SemidirectProduct.inl` with `pureBraidCombingEquiv 2`, `purePrefixIncl 3 n hn`, and
the subgroup inclusion `(pureSubgroup n).subtype`. -/
def freeTwoToBraidHom (n : ℕ) (hn : 3 ≤ n) : FreeGroup (Fin 2) →* BraidGroup n :=
  (pureSubgroup n).subtype.comp
    ((purePrefixIncl 3 n hn).comp
      ((pureBraidCombingEquiv 2).toMonoidHom.comp SemidirectProduct.inl))

/-- Definitional formula for `PaperLib.BraidGroup.freeTwoToBraidHom`. -/
theorem freeTwoToBraidHom_def (n : ℕ) (hn : 3 ≤ n) :
    freeTwoToBraidHom n hn =
      (pureSubgroup n).subtype.comp
        ((purePrefixIncl 3 n hn).comp
          ((pureBraidCombingEquiv 2).toMonoidHom.comp SemidirectProduct.inl)) :=
  (rfl)

/-- For every `n ≥ 3`, `freeTwoToBraidHom n hn` is injective. -/
theorem freeTwoToBraidHom_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (freeTwoToBraidHom n hn) := by
  have hinl : Function.Injective
      (SemidirectProduct.inl :
        FreeGroup (Fin 2) →* FreeGroup (Fin 2) ⋊[pureArtinRep 2] pureSubgroup 2) :=
    fun x y h ↦ by simpa using congrArg SemidirectProduct.left h
  exact (pureSubgroup n).subtype_injective.comp
    ((purePrefixIncl_injective hn).comp ((pureBraidCombingEquiv 2).injective.comp hinl))

/-- Every element in the image of `freeTwoToBraidHom n hn` is a pure braid in `pureSubgroup n`. -/
theorem mem_pureSubgroup_freeTwoToBraidHom {n : ℕ} (hn : 3 ≤ n) (w : FreeGroup (Fin 2)) :
    freeTwoToBraidHom n hn w ∈ pureSubgroup n :=
  SetLike.coe_mem _

/-- Adjacent Artin generators `sigma 0` and `sigma 1` in `BraidGroup n` (`n ≥ 3`) satisfy the
cubic braid relation while failing to commute. -/
theorem sigma_zero_one_braid_and_not_commute {n : ℕ} (hn : 3 ≤ n) :
    sigma (n := n) ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ =
        sigma ⟨1, by omega⟩ * sigma ⟨0, by omega⟩ * sigma ⟨1, by omega⟩ ∧
      ¬ Commute (sigma (n := n) ⟨0, by omega⟩) (sigma ⟨1, by omega⟩) :=
  ⟨sigma_braid (Or.inl rfl), not_commute_sigma (Or.inl rfl)⟩

private lemma freeGroup_commute_of_subsingleton {α : Type*} [Subsingleton α]
    (x y : FreeGroup α) : Commute x y := by
  by_cases hne : Nonempty α
  · obtain ⟨a₀⟩ := hne
    let φ : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
    let ψ : Multiplicative ℤ →* FreeGroup α :=
      { toFun := fun k ↦ FreeGroup.of a₀ ^ Multiplicative.toAdd k
        map_one' := by simp
        map_mul' := fun u v ↦ by simp [zpow_add] }
    have hcomp : ψ.comp φ = MonoidHom.id (FreeGroup α) :=
      FreeGroup.ext_hom (ψ.comp φ) (MonoidHom.id (FreeGroup α)) fun a ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ, ψ, FreeGroup.lift_apply_of,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, zpow_one]
        exact congrArg FreeGroup.of (Subsingleton.elim a₀ a)
    have hinj : Function.Injective φ :=
      Function.LeftInverse.injective (g := ψ) fun w ↦ DFunLike.congr_fun hcomp w
    exact Commute.all _ _ |> fun hcomm ↦ hinj (by rw [map_mul, map_mul, hcomm.eq])
  · have : IsEmpty α := not_nonempty_iff.mp hne
    let ε : FreeGroup α →* Unit := FreeGroup.lift isEmptyElim
    have hid : (1 : Unit →* FreeGroup α).comp ε = MonoidHom.id (FreeGroup α) :=
      FreeGroup.ext_hom ((1 : Unit →* FreeGroup α).comp ε) (MonoidHom.id (FreeGroup α))
        fun a ↦ isEmptyElim a
    have hx := DFunLike.congr_fun hid x
    have hy := DFunLike.congr_fun hid y
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, MonoidHom.id_apply] at hx hy
    rw [← hx, ← hy]

/-- **Non-freeness of Artin braid groups ($n \ge 3$)**: for every `n ≥ 3` and every type `α`,
`BraidGroup n` is not isomorphic to `FreeGroup α`. -/
theorem isEmpty_mulEquiv_freeGroup_of_three_le {n : ℕ} (hn : 3 ≤ n) (α : Type*) :
    IsEmpty (BraidGroup n ≃* FreeGroup α) := by
  refine ⟨fun e ↦ ?_⟩
  by_cases hsub : Subsingleton α
  · obtain ⟨a, b, hab⟩ := exists_not_commute hn
    have hc : Commute (e a) (e b) := freeGroup_commute_of_subsingleton (e a) (e b)
    exact hab (e.injective (by rw [map_mul, map_mul, hc.eq]))
  · classical
    obtain ⟨a, b, hab⟩ := not_subsingleton_iff_nontrivial.mp hsub
    let f : α → Multiplicative (ℤ × ℤ) := fun x ↦
      if x = a then Multiplicative.ofAdd (1, 0)
      else if x = b then Multiplicative.ofAdd (0, 1)
      else 1
    let ψ : BraidGroup n →* Multiplicative (ℤ × ℤ) := (FreeGroup.lift f).comp e.toMonoidHom
    let eqAb := abelianizationMulEquiv (by omega : 2 ≤ n)
    let χ : Multiplicative ℤ →* Multiplicative (ℤ × ℤ) :=
      (Group.Abelianization.lift ψ).comp eqAb.symm.toMonoidHom
    have hχ_eval : ∀ g : BraidGroup n, χ (eqAb (Group.Abelianization.of g)) = ψ g :=
      fun g ↦ by
      simp [χ]
    let g₁ : BraidGroup n := e.symm (FreeGroup.of a)
    let g₂ : BraidGroup n := e.symm (FreeGroup.of b)
    set k₁ : ℤ := Multiplicative.toAdd (eqAb (Group.Abelianization.of g₁))
    set k₂ : ℤ := Multiplicative.toAdd (eqAb (Group.Abelianization.of g₂))
    set uv : ℤ × ℤ := Multiplicative.toAdd (χ (Multiplicative.ofAdd 1))
    have hχ_zpow : ∀ k : ℤ,
        Multiplicative.toAdd (χ (Multiplicative.ofAdd k)) = (k * uv.1, k * uv.2) := fun k ↦ by
      have hk : Multiplicative.ofAdd k = Multiplicative.ofAdd (1 : ℤ) ^ k :=
        Multiplicative.toAdd.injective (by simp)
      rw [hk, map_zpow, toAdd_zpow]
      change k • uv = (k * uv.1, k * uv.2)
      exact Prod.ext (zsmul_eq_mul uv.1 k) (zsmul_eq_mul uv.2 k)
    have hev₁ : Multiplicative.toAdd (χ (Multiplicative.ofAdd k₁)) = (1, 0) := by
      have hk₁ : Multiplicative.ofAdd k₁ = eqAb (Group.Abelianization.of g₁) := ofAdd_toAdd _
      rw [hk₁, hχ_eval]
      simp [ψ, g₁, f]
    have hev₂ : Multiplicative.toAdd (χ (Multiplicative.ofAdd k₂)) = (0, 1) := by
      have hk₂ : Multiplicative.ofAdd k₂ = eqAb (Group.Abelianization.of g₂) := ofAdd_toAdd _
      rw [hk₂, hχ_eval]
      simp [ψ, g₂, f, hab.symm]
    rw [hχ_zpow] at hev₁ hev₂
    have h11 : k₁ * uv.1 = 1 := congrArg Prod.fst hev₁
    have h12 : k₁ * uv.2 = 0 := congrArg Prod.snd hev₁
    have h22 : k₂ * uv.2 = 1 := congrArg Prod.snd hev₂
    have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h11; exact zero_ne_one h11
    have huv2 : uv.2 = 0 := (mul_eq_zero.mp h12).resolve_left hk₁_ne
    rw [huv2, mul_zero] at h22
    exact zero_ne_one h22

private def mulEquivFreeGroupEmptyOfSubsingleton (G : Type*) [Group G] [Subsingleton G] :
    G ≃* FreeGroup Empty :=
  have hsub : Subsingleton (FreeGroup Empty) := by
    let ε : FreeGroup Empty →* Unit := FreeGroup.lift Empty.elim
    have hid : (1 : Unit →* FreeGroup Empty).comp ε = MonoidHom.id (FreeGroup Empty) :=
      FreeGroup.ext_hom ((1 : Unit →* FreeGroup Empty).comp ε) (MonoidHom.id (FreeGroup Empty))
        fun a ↦ Empty.elim a
    refine ⟨fun x y ↦ ?_⟩
    have hx := DFunLike.congr_fun hid x
    have hy := DFunLike.congr_fun hid y
    simp only [MonoidHom.comp_apply, MonoidHom.one_apply, MonoidHom.id_apply] at hx hy
    rw [← hx, ← hy]
  MonoidHom.toMulEquiv 1 1
    (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)
    (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

private def multiplicativeIntMulEquivFreeGroupUnit :
    Multiplicative ℤ ≃* FreeGroup Unit :=
  let φ : Multiplicative ℤ →* FreeGroup Unit :=
    { toFun := fun k ↦ FreeGroup.of () ^ Multiplicative.toAdd k
      map_one' := by simp
      map_mul' := fun x y ↦ by simp [zpow_add] }
  let ψ : FreeGroup Unit →* Multiplicative ℤ := FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  MonoidHom.toMulEquiv φ ψ
    (MonoidHom.ext fun k ↦ Multiplicative.toAdd.injective <| by simp [φ, ψ])
    (FreeGroup.ext_hom (φ.comp ψ) (MonoidHom.id (FreeGroup Unit)) fun u ↦ by cases u; simp [φ, ψ])

/-- Sharp free-group characterization for finite-strand Artin braid groups: `BraidGroup n` is
isomorphic to a free group if and only if `n ≤ 2`. -/
theorem exists_mulEquiv_freeGroup_iff {n : ℕ} :
    (∃ α : Type, Nonempty (BraidGroup n ≃* FreeGroup α)) ↔ n ≤ 2 := by
  refine ⟨fun ⟨α, ⟨e⟩⟩ ↦ by_contra fun hnot ↦
      (isEmpty_mulEquiv_freeGroup_of_three_le (by omega) α).false e,
    fun hn ↦ ?_⟩
  rcases n with _ | _ | _ | m
  · exact ⟨Empty, ⟨mulEquivFreeGroupEmptyOfSubsingleton (BraidGroup 0)⟩⟩
  · have : Subsingleton (BraidGroup 1) := subsingleton_of_le_one le_rfl
    exact ⟨Empty, ⟨mulEquivFreeGroupEmptyOfSubsingleton (BraidGroup 1)⟩⟩
  · exact ⟨Unit, ⟨twoMulEquiv.trans multiplicativeIntMulEquivFreeGroupUnit⟩⟩
  · omega

/-- Unconditional $n \le 2$ base case for Dehornoy left-orderability under standard Lean axioms. -/
theorem isLeftOrderable_of_le_two {n : ℕ} (hn : n ≤ 2) :
    Group.IsLeftOrderable (BraidGroup n) :=
  (isBiOrderable_braidGroup_iff.mpr hn).isLeftOrderable

/-- Unconditional $n \le 2$ base case for torsion-freeness under standard Lean axioms. -/
theorem isMulTorsionFree_of_le_two {n : ℕ} (hn : n ≤ 2) :
    IsMulTorsionFree (BraidGroup n) :=
  (isLeftOrderable_of_le_two hn).isMulTorsionFree

/-- Unconditional $n \le 2$ base case for Bigelow--Krammer complex linearity under standard Lean
axioms. -/
theorem exists_injective_generalLinearGroup_complex_of_le_two {n : ℕ} (hn : n ≤ 2) :
    ∃ (d : ℕ) (ρ : BraidGroup n →* Matrix.GeneralLinearGroup (Fin d) ℂ),
      Function.Injective ρ := by
  rcases n with _ | _ | _ | m
  · refine ⟨0, 1, fun a b _ ↦ Subsingleton.elim a b⟩
  · have : Subsingleton (BraidGroup 1) := subsingleton_of_le_one le_rfl
    refine ⟨0, 1, fun a b _ ↦ Subsingleton.elim a b⟩
  · let u₂ : ℂˣ := Units.mk0 (2 : ℂ) two_ne_zero
    let zpowHom : Multiplicative ℤ →* ℂˣ :=
      { toFun := fun k ↦ u₂ ^ Multiplicative.toAdd k
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [zpow_add] }
    let ρ : BraidGroup 2 →* Matrix.GeneralLinearGroup (Fin 1) ℂ :=
      (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp (zpowHom.comp twoMulEquiv.toMonoidHom)
    refine ⟨1, ρ, fun a b hab ↦ ?_⟩
    have hdet := congrArg Matrix.GeneralLinearGroup.det hab
    simp only [ρ, MonoidHom.comp_apply, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_one] at hdet
    have hval : (2 : ℂ) ^ Multiplicative.toAdd (twoMulEquiv a) =
        (2 : ℂ) ^ Multiplicative.toAdd (twoMulEquiv b) := by
      simpa [zpowHom, u₂, Units.val_zpow_eq_zpow_val] using congrArg Units.val hdet
    have hnorm : (2 : ℝ) ^ Multiplicative.toAdd (twoMulEquiv a) =
        (2 : ℝ) ^ Multiplicative.toAdd (twoMulEquiv b) := by
      have hn := congrArg norm hval
      simpa [norm_zpow] using hn
    have hk : Multiplicative.toAdd (twoMulEquiv a) = Multiplicative.toAdd (twoMulEquiv b) :=
      (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hnorm
    exact twoMulEquiv.injective (Multiplicative.toAdd.injective hk)
  · omega

end FreeSubgroupsAndBaseCases

end BraidGroup

/-! ### 2. Planar and Complex-Plane Configuration Space Homotopy Equivalences -/

namespace Topology

/-- Canonical $\mathbb{R}$-linear homeomorphism $\mathbb{C} \simeq_{\mathrm{top}} \mathbb{R}^2$
sending $z$ to `![z.re, z.im]` in `EuclideanSpace ℝ (Fin 2)`. -/
def complexHomeomorphEuclideanTwo : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
  let prodToFin : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun v ↦ (v 0, v 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_fst
        · exact continuous_snd
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
  Complex.equivRealProdCLM.toHomeomorph.trans
    (prodToFin.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph)

namespace OrderedConfigurationSpace

/-- Strictly positive $\mathfrak{S}_n$-invariant radial scale
$S(p) = 1 + \sum_{i=0}^{n-1} \|p(i)\|_2 \ge 1$ on `OrderedConfigurationSpace` of
`EuclideanSpace ℝ (Fin 2)`. -/
def radialScale {n : ℕ} (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) : ℝ :=
  1 + ∑ i : Fin n, ‖p i‖

private lemma one_le_radialScale {n : ℕ}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    1 ≤ radialScale p := by
  unfold radialScale
  have hsum : 0 ≤ ∑ i : Fin n, ‖p i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (p i)
  linarith

private lemma radialScale_pos {n : ℕ}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    0 < radialScale p :=
  lt_of_lt_of_le zero_lt_one (one_le_radialScale p)

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (f : Fin m → X → ℝ), (∀ i, Continuous (f i)) →
      Continuous (fun x ↦ ∑ i : Fin m, f i x)
  | 0, _, _ => by simpa using continuous_const
  | m + 1, f, hf => by
      simp_rw [Fin.sum_univ_castSucc]
      exact (continuous_sum_fin (fun j ↦ f j.castSucc) (fun j ↦ hf j.castSucc)).add
        (hf (Fin.last m))

private lemma continuous_radialScale (n : ℕ) :
    Continuous (radialScale (n := n)) :=
  continuous_const.add <|
    continuous_sum_fin (X := OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))
      (fun i p ↦ ‖p i‖) fun i ↦ (continuous_eval i).norm

private lemma radialScale_smul {n : ℕ} (τ : Equiv.Perm (Fin n))
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    radialScale (τ • p) = radialScale p := by
  unfold radialScale
  congr 1
  simp_rw [perm_smul_apply]
  exact Equiv.sum_comp τ⁻¹ fun i ↦ ‖p i‖

private lemma norm_inv_radialScale_smul_le_one {n : ℕ}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) (i : Fin n) :
    ‖(radialScale p)⁻¹ • p i‖ ≤ 1 := by
  have hpos := radialScale_pos p
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]
  unfold radialScale
  have hi : ‖p i‖ ≤ ∑ j : Fin n, ‖p j‖ :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (p j)) (Finset.mem_univ i)
  linarith

/-- Continuous $\mathfrak{S}_n$-equivariant radial retraction
$F_n(\mathbb{R}^2) \to F_n(D^2)$ sending $p(i) \mapsto S(p)^{-1} p(i)$. -/
def orderedRadialRetract (n : ℕ) :
    C(OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n),
      OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) where
  toFun p :=
    ⟨fun i ↦ ⟨(radialScale p)⁻¹ • p i,
        Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using
          norm_inv_radialScale_smul_le_one p i)⟩,
      fun i j hij ↦ p.injective <|
        (smul_right_injective _ (inv_ne_zero (radialScale_pos p).ne'))
          (congrArg Subtype.val hij)⟩
  continuous_toFun :=
    continuous_iff.mpr fun i ↦ Continuous.subtype_mk
      (((continuous_radialScale n).inv₀ fun p ↦ (radialScale_pos p).ne').smul
        (continuous_eval i)) _

/-- Coordinate evaluation of `orderedRadialRetract`. -/
@[simp]
theorem coe_orderedRadialRetract_apply {n : ℕ}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) (i : Fin n) :
    ((orderedRadialRetract n p i : _root_.Topology.CompactClosedDisk2) :
        EuclideanSpace ℝ (Fin 2)) =
      (radialScale p)⁻¹ • p i := by
  rfl

private lemma orderedRadialRetract_smul {n : ℕ} (τ : Equiv.Perm (Fin n))
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    orderedRadialRetract n (τ • p) = τ • orderedRadialRetract n p :=
  OrderedConfigurationSpace.ext fun i ↦ Subtype.ext <| by
    rw [perm_smul_apply, coe_orderedRadialRetract_apply, coe_orderedRadialRetract_apply,
      radialScale_smul, perm_smul_apply]

/-- Canonical subspace inclusion pushforward $F_n(D^2) \to F_n(\mathbb{R}^2)$. -/
def orderedDiskIncl (n : ℕ) :
    C(OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n),
      OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :=
  mapOfEmbedding _root_.Topology.IsEmbedding.subtypeVal

@[simp]
private lemma orderedDiskIncl_apply {n : ℕ}
    (q : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) (i : Fin n) :
    orderedDiskIncl n q i = (q i : EuclideanSpace ℝ (Fin 2)) := by
  simp [orderedDiskIncl]

private lemma radialInterp_pos {t : I} {s : ℝ} (hs : 0 < s) :
    0 < (1 - (t : ℝ)) * s⁻¹ + (t : ℝ) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  rcases eq_or_lt_of_le ht0 with ht_eq | ht_pos
  · rw [← ht_eq, sub_zero, one_mul, add_zero]
    exact inv_pos.mpr hs
  · have h1 : 0 ≤ (1 - (t : ℝ)) * s⁻¹ := mul_nonneg ht1 (inv_nonneg.mpr hs.le)
    linarith

private lemma radialInterp_le_one {t : I} {s : ℝ} (hs : 1 ≤ s) :
    (1 - (t : ℝ)) * s⁻¹ + (t : ℝ) ≤ 1 := by
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have hsinv : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have hmul : (1 - (t : ℝ)) * s⁻¹ ≤ (1 - (t : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsinv ht1
  linarith

private def orderedRadialLeftHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((orderedDiskIncl n).comp (orderedRadialRetract n))
      (ContinuousMap.id (OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n))) where
  toFun tp :=
    ⟨fun i ↦ ((1 - (tp.1 : ℝ)) * (radialScale tp.2)⁻¹ + (tp.1 : ℝ)) • tp.2 i,
      fun i j hij ↦ tp.2.injective <|
        (smul_right_injective _ (radialInterp_pos (radialScale_pos tp.2)).ne') hij⟩
  continuous_toFun :=
    continuous_iff.mpr fun i ↦
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (((continuous_radialScale n).comp continuous_snd).inv₀
            fun tp ↦ (radialScale_pos tp.2).ne')).add
        (continuous_subtype_val.comp continuous_fst)).smul
        ((continuous_eval i).comp continuous_snd)
  map_zero_left p := by ext i; simp
  map_one_left p := by ext i; simp

private def orderedRadialRightHomotopy (n : ℕ) :
    ContinuousMap.Homotopy
      ((orderedRadialRetract n).comp (orderedDiskIncl n))
      (ContinuousMap.id
        (OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n))) where
  toFun tq :=
    ⟨fun i ↦
      ⟨((1 - (tq.1 : ℝ)) * (radialScale (orderedDiskIncl n tq.2))⁻¹ + (tq.1 : ℝ)) •
          (tq.2 i : EuclideanSpace ℝ (Fin 2)), by
        have hpos := radialInterp_pos (t := tq.1)
          (radialScale_pos (orderedDiskIncl n tq.2))
        have hle1 := radialInterp_le_one (t := tq.1)
          (one_le_radialScale (orderedDiskIncl n tq.2))
        have hq : ‖(tq.2 i : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (tq.2 i).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le]
        calc ((1 - (tq.1 : ℝ)) * (radialScale (orderedDiskIncl n tq.2))⁻¹ + (tq.1 : ℝ)) *
            ‖(tq.2 i : EuclideanSpace ℝ (Fin 2))‖
            ≤ 1 * 1 := mul_le_mul hle1 hq (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1⟩,
      fun i j hij ↦ tq.2.injective <| Subtype.ext <|
        (smul_right_injective _
          (radialInterp_pos (radialScale_pos (orderedDiskIncl n tq.2))).ne')
          (congrArg Subtype.val hij)⟩
  continuous_toFun :=
    continuous_iff.mpr fun i ↦ Continuous.subtype_mk
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (((continuous_radialScale n).comp
            ((orderedDiskIncl n).continuous.comp continuous_snd)).inv₀
            fun tq ↦ (radialScale_pos _).ne')).add
        (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp ((continuous_eval i).comp continuous_snd))) _
  map_zero_left q := OrderedConfigurationSpace.ext fun i ↦ Subtype.ext (by simp)
  map_one_left q := OrderedConfigurationSpace.ext fun i ↦ Subtype.ext (by simp)

private lemma orderedRadialLeftHomotopy_apply {n : ℕ} (t : I)
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) (i : Fin n) :
    (orderedRadialLeftHomotopy n).toContinuousMap (t, p) i =
      ((1 - (t : ℝ)) * (radialScale p)⁻¹ + (t : ℝ)) • p i :=
  rfl

private lemma coe_orderedRadialRightHomotopy_apply {n : ℕ} (t : I)
    (q : OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) (i : Fin n) :
    (((orderedRadialRightHomotopy n).toContinuousMap (t, q) i :
        _root_.Topology.CompactClosedDisk2) : EuclideanSpace ℝ (Fin 2)) =
      ((1 - (t : ℝ)) * (radialScale (orderedDiskIncl n q))⁻¹ + (t : ℝ)) •
        (q i : EuclideanSpace ℝ (Fin 2)) :=
  rfl

/-- Homotopy equivalence $F_n(\mathbb{R}^2) \simeq_h F_n(D^2)$ between ordered configuration spaces
of the Euclidean plane and the closed unit disk. -/
def euclideanTwoHomotopyEquivDisk (n : ℕ) :
    OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n) ≃ₕ
      OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n) where
  toFun := orderedRadialRetract n
  invFun := orderedDiskIncl n
  left_inv := ⟨orderedRadialLeftHomotopy n⟩
  right_inv := ⟨orderedRadialRightHomotopy n⟩

/-- Homotopy equivalence $F_n(\mathbb{C}) \simeq_h F_n(D^2)$ between ordered configuration spaces
of $\mathbb{C}$ and the closed unit disk. -/
def complexHomotopyEquivDisk (n : ℕ) :
    OrderedConfigurationSpace ℂ (Fin n) ≃ₕ
      OrderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n) :=
  (congrHomeomorph complexHomeomorphEuclideanTwo).toHomotopyEquiv.trans
    (euclideanTwoHomotopyEquivDisk n)

end OrderedConfigurationSpace

namespace UnorderedConfigurationSpace

/-- Unordered radial retraction $C_n(\mathbb{R}^2) \to C_n(D^2)$ induced by
`PaperLib.Topology.OrderedConfigurationSpace.orderedRadialRetract`. -/
def unorderedRadialRetract (n : ℕ) :
    C(UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n),
      UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n)) where
  toFun := UnorderedConfigurationSpace.lift
    (fun p ↦ mk (OrderedConfigurationSpace.orderedRadialRetract n p))
    fun τ p ↦ by rw [OrderedConfigurationSpace.orderedRadialRetract_smul, mk_smul]
  continuous_toFun := by
    refine continuous_iff_comp_mk.mpr ?_
    have hcomp :
        (UnorderedConfigurationSpace.lift
            (fun p ↦ mk (OrderedConfigurationSpace.orderedRadialRetract n p))
            (fun τ p ↦ by rw [OrderedConfigurationSpace.orderedRadialRetract_smul, mk_smul]) ∘
          mk) = fun p ↦ mk (OrderedConfigurationSpace.orderedRadialRetract n p) :=
      funext fun p ↦ UnorderedConfigurationSpace.lift_mk _ _ p
    rw [hcomp]
    exact continuous_mk.comp (OrderedConfigurationSpace.orderedRadialRetract n).continuous

/-- Evaluation of `unorderedRadialRetract` on `mk p`. -/
@[simp]
theorem unorderedRadialRetract_mk {n : ℕ}
    (p : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    unorderedRadialRetract n (mk p) = mk (OrderedConfigurationSpace.orderedRadialRetract n p) :=
  UnorderedConfigurationSpace.lift_mk _ _ p

/-- Canonical subspace inclusion pushforward $C_n(D^2) \to C_n(\mathbb{R}^2)$. -/
def unorderedDiskIncl (n : ℕ) :
    C(UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n),
      UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :=
  mapOfEmbedding _root_.Topology.IsEmbedding.subtypeVal

private def descHomotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {f₀ f₁ : C(UnorderedConfigurationSpace X (Fin n), UnorderedConfigurationSpace Y (Fin n))}
    (H : C(I × OrderedConfigurationSpace X (Fin n), OrderedConfigurationSpace Y (Fin n)))
    (heq : ∀ (t : I) (τ : Equiv.Perm (Fin n)) (p : OrderedConfigurationSpace X (Fin n)),
      H (t, τ • p) = τ • H (t, p))
    (h0 : ∀ p, mk (H (0, p)) = f₀ (mk p))
    (h1 : ∀ p, mk (H (1, p)) = f₁ (mk p)) :
    ContinuousMap.Homotopy f₀ f₁ where
  toFun tc :=
    UnorderedConfigurationSpace.lift (fun p ↦ mk (H (tc.1, p)))
      (fun τ p ↦ by rw [heq tc.1 τ p, mk_smul]) tc.2
  continuous_toFun := by
    have hq : IsOpenQuotientMap
        (Prod.map (id : I → I)
          (mk : OrderedConfigurationSpace X (Fin n) → UnorderedConfigurationSpace X (Fin n))) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
    refine hq.continuous_comp_iff.mp ?_
    have hcomp :
        (fun tc : I × UnorderedConfigurationSpace X (Fin n) ↦
            UnorderedConfigurationSpace.lift (fun p ↦ mk (H (tc.1, p)))
              (fun τ p ↦ by rw [heq tc.1 τ p, mk_smul]) tc.2) ∘
          Prod.map id mk = fun tp ↦ mk (H tp) :=
      funext fun ⟨_, p⟩ ↦ UnorderedConfigurationSpace.lift_mk _ _ p
    rw [hcomp]
    exact continuous_mk.comp H.continuous
  map_zero_left c :=
    UnorderedConfigurationSpace.inductionOn c fun p ↦
      (UnorderedConfigurationSpace.lift_mk _ _ p).trans (h0 p)
  map_one_left c :=
    UnorderedConfigurationSpace.inductionOn c fun p ↦
      (UnorderedConfigurationSpace.lift_mk _ _ p).trans (h1 p)

/-- Homotopy equivalence $C_n(\mathbb{R}^2) \simeq_h C_n(D^2)$ between unordered configuration
spaces of the Euclidean plane and the closed unit disk. -/
def euclideanTwoHomotopyEquivDisk (n : ℕ) :
    UnorderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n) ≃ₕ
      UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n) where
  toFun := unorderedRadialRetract n
  invFun := unorderedDiskIncl n
  left_inv := ⟨descHomotopy
    (OrderedConfigurationSpace.orderedRadialLeftHomotopy n).toContinuousMap
    (fun t τ p ↦ OrderedConfigurationSpace.ext fun i ↦ by
      rw [OrderedConfigurationSpace.perm_smul_apply,
        OrderedConfigurationSpace.orderedRadialLeftHomotopy_apply,
        OrderedConfigurationSpace.orderedRadialLeftHomotopy_apply,
        OrderedConfigurationSpace.radialScale_smul,
        OrderedConfigurationSpace.perm_smul_apply])
    (fun p ↦ by
      have h0 : (OrderedConfigurationSpace.orderedRadialLeftHomotopy n).toContinuousMap (0, p) =
          OrderedConfigurationSpace.orderedDiskIncl n
            (OrderedConfigurationSpace.orderedRadialRetract n p) :=
        (OrderedConfigurationSpace.orderedRadialLeftHomotopy n).map_zero_left p
      rw [h0]
      change mk (OrderedConfigurationSpace.mapOfEmbedding
          _root_.Topology.IsEmbedding.subtypeVal _) =
        unorderedDiskIncl n (unorderedRadialRetract n (mk p))
      rw [unorderedRadialRetract_mk, unorderedDiskIncl, mapOfEmbedding_mk])
    (fun p ↦ by
      have h1 : (OrderedConfigurationSpace.orderedRadialLeftHomotopy n).toContinuousMap (1, p) =
          p :=
        (OrderedConfigurationSpace.orderedRadialLeftHomotopy n).map_one_left p
      rw [h1]; rfl)⟩
  right_inv := ⟨descHomotopy
    (OrderedConfigurationSpace.orderedRadialRightHomotopy n).toContinuousMap
    (fun t τ q ↦ OrderedConfigurationSpace.ext fun i ↦ Subtype.ext <| by
      have hcomm : OrderedConfigurationSpace.orderedDiskIncl n (τ • q) =
          τ • OrderedConfigurationSpace.orderedDiskIncl n q :=
        OrderedConfigurationSpace.ext fun j ↦ by simp [OrderedConfigurationSpace.perm_smul_apply]
      rw [OrderedConfigurationSpace.perm_smul_apply,
        OrderedConfigurationSpace.coe_orderedRadialRightHomotopy_apply,
        OrderedConfigurationSpace.coe_orderedRadialRightHomotopy_apply,
        hcomm, OrderedConfigurationSpace.radialScale_smul,
        OrderedConfigurationSpace.perm_smul_apply])
    (fun q ↦ by
      have h0 : (OrderedConfigurationSpace.orderedRadialRightHomotopy n).toContinuousMap (0, q) =
          OrderedConfigurationSpace.orderedRadialRetract n
            (OrderedConfigurationSpace.orderedDiskIncl n q) :=
        (OrderedConfigurationSpace.orderedRadialRightHomotopy n).map_zero_left q
      rw [h0]
      change mk (OrderedConfigurationSpace.orderedRadialRetract n
          (OrderedConfigurationSpace.mapOfEmbedding _root_.Topology.IsEmbedding.subtypeVal q)) =
        unorderedRadialRetract n (unorderedDiskIncl n (mk q))
      rw [unorderedDiskIncl, mapOfEmbedding_mk, unorderedRadialRetract_mk])
    (fun q ↦ by
      have h1 : (OrderedConfigurationSpace.orderedRadialRightHomotopy n).toContinuousMap (1, q) =
          q :=
        (OrderedConfigurationSpace.orderedRadialRightHomotopy n).map_one_left q
      rw [h1]; rfl)⟩

/-- Homotopy equivalence $C_n(\mathbb{C}) \simeq_h C_n(D^2)$ between unordered configuration spaces
of $\mathbb{C}$ and the closed unit disk. -/
def complexHomotopyEquivDisk (n : ℕ) :
    UnorderedConfigurationSpace ℂ (Fin n) ≃ₕ
      UnorderedConfigurationSpace _root_.Topology.CompactClosedDisk2 (Fin n) :=
  (congrHomeomorph complexHomeomorphEuclideanTwo).toHomotopyEquiv.trans
    (euclideanTwoHomotopyEquivDisk n)

end UnorderedConfigurationSpace

namespace SurfaceBraidGroup

/-- **Planar configuration-space braid isomorphism**: for every `n : ℕ` and every base ordered
configuration `p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)`,
`_root_.Topology.SurfaceBraidGroup (EuclideanSpace ℝ (Fin 2)) p₀ ≃* TauCeti.BraidGroup n`. -/
@[megatheorem_corollary]
def euclideanTwoBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    _root_.Topology.SurfaceBraidGroup (EuclideanSpace ℝ (Fin 2)) p₀ ≃* TauCeti.BraidGroup n :=
  let e := UnorderedConfigurationSpace.euclideanTwoHomotopyEquivDisk n
  let q₀ := OrderedConfigurationSpace.orderedRadialRetract n p₀
  have hbase : e.toFun (UnorderedConfigurationSpace.mk p₀) =
      UnorderedConfigurationSpace.mk q₀ :=
    UnorderedConfigurationSpace.unorderedRadialRetract_mk p₀
  (e.fundamentalGroupMulEquiv (UnorderedConfigurationSpace.mk p₀)).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        ((Path.refl (e.toFun (UnorderedConfigurationSpace.mk p₀))).cast rfl hbase.symm)).trans
      (PaperLib.Topology.SurfaceBraidGroup.diskBraidMulEquiv n q₀))

/-- **Complex-plane configuration-space braid isomorphism**: for every `n : ℕ` and every base
ordered configuration `z₀ : OrderedConfigurationSpace ℂ (Fin n)`,
`_root_.Topology.SurfaceBraidGroup ℂ z₀ ≃* TauCeti.BraidGroup n`. -/
@[megatheorem_corollary]
def complexBraidMulEquiv (n : ℕ) (z₀ : OrderedConfigurationSpace ℂ (Fin n)) :
    _root_.Topology.SurfaceBraidGroup ℂ z₀ ≃* TauCeti.BraidGroup n :=
  (_root_.Topology.SurfaceBraidGroup.congrMulEquiv complexHomeomorphEuclideanTwo z₀).trans
    (euclideanTwoBraidMulEquiv n
      (OrderedConfigurationSpace.mapOfEmbedding
        complexHomeomorphEuclideanTwo.isEmbedding z₀))

end SurfaceBraidGroup

namespace SurfacePureBraidGroup

/-- **Planar configuration-space pure braid isomorphism**: for every `n : ℕ` and every base
ordered configuration `p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)`,
`_root_.Topology.SurfacePureBraidGroup (EuclideanSpace ℝ (Fin 2)) p₀ ≃*`
`TauCeti.BraidGroup.pureSubgroup n`. -/
@[megatheorem_corollary]
def euclideanTwoPureBraidMulEquiv (n : ℕ)
    (p₀ : OrderedConfigurationSpace (EuclideanSpace ℝ (Fin 2)) (Fin n)) :
    _root_.Topology.SurfacePureBraidGroup (EuclideanSpace ℝ (Fin 2)) p₀ ≃*
      TauCeti.BraidGroup.pureSubgroup n :=
  ((OrderedConfigurationSpace.euclideanTwoHomotopyEquivDisk n).fundamentalGroupMulEquiv
      p₀).trans
    (PaperLib.Topology.SurfaceBraidGroup.diskPureBraidMulEquiv n
      (OrderedConfigurationSpace.orderedRadialRetract n p₀))

/-- **Complex-plane configuration-space pure braid isomorphism**: for every `n : ℕ` and every
base ordered configuration `z₀ : OrderedConfigurationSpace ℂ (Fin n)`,
`_root_.Topology.SurfacePureBraidGroup ℂ z₀ ≃* TauCeti.BraidGroup.pureSubgroup n`. -/
@[megatheorem_corollary]
def complexPureBraidMulEquiv (n : ℕ) (z₀ : OrderedConfigurationSpace ℂ (Fin n)) :
    _root_.Topology.SurfacePureBraidGroup ℂ z₀ ≃* TauCeti.BraidGroup.pureSubgroup n :=
  (_root_.Topology.SurfacePureBraidGroup.congrMulEquiv complexHomeomorphEuclideanTwo z₀).trans
    (euclideanTwoPureBraidMulEquiv n
      (OrderedConfigurationSpace.mapOfEmbedding
        complexHomeomorphEuclideanTwo.isEmbedding z₀))

end SurfacePureBraidGroup

end Topology

/-! ### 3. Dehornoy Left-Orderability and Bigelow--Krammer Complex Linearity -/

namespace BraidGroup

open TauCeti (BraidGroup)
open TauCeti.BraidGroup

/-- **Dehornoy's left-orderability theorem** (Dehornoy 1994): for every `n : ℕ`, Artin's braid
group `BraidGroup n` admits a left-invariant linear order (`Group.IsLeftOrderable`).

Citations:
- P. Dehornoy, "Braid groups and left distributive operations", *Trans. Amer. Math. Soc.* **345**
  (1994), no. 1, 115–150, Theorem A (DOI: `10.1090/s0002-9947-1994-1214782-4`).

Justification: A complete Lean 4 proof requires >5,000 LOC of missing braid-word and
self-distributive algebra infrastructure, including Dehornoy handle reduction (or curve-diagram /
Nielsen–Thurston normal form), termination and confluence of handle reduction yielding the
trichotomy between $\sigma$-positive, $\sigma$-negative, and trivial braids, and closure of the
$\sigma$-positive cone under multiplication. Unconditional standard-Lean-axioms results are proved
for `n ≤ 2` (`PaperLib.BraidGroup.isLeftOrderable_of_le_two`,
`PaperLib.BraidGroup.isMulTorsionFree_of_le_two`) and for all finite pure braid subgroups
`TauCeti.BraidGroup.pureSubgroup n` (`TauCeti.BraidGroup.isBiOrderable_pureSubgroup`,
`TauCeti.BraidGroup.isLeftOrderable_pureSubgroup`). -/
megatheorem isLeftOrderable (n : ℕ) : Group.IsLeftOrderable (BraidGroup n)

/-- Every finite-strand Artin braid group `BraidGroup n` is torsion-free (`IsMulTorsionFree`). -/
@[megatheorem_corollary]
theorem isMulTorsionFree (n : ℕ) : IsMulTorsionFree (BraidGroup n) :=
  (isLeftOrderable n).isMulTorsionFree

/-- Every nontrivial braid `b ≠ 1` in `BraidGroup n` has infinite order (`orderOf b = 0`). -/
@[megatheorem_corollary]
theorem orderOf_eq_zero_of_ne_one {n : ℕ} {b : BraidGroup n} (hb : b ≠ 1) :
    orderOf b = 0 := by
  have : IsMulTorsionFree (BraidGroup n) := isMulTorsionFree n
  by_contra hord
  have hpow : b ^ orderOf b = 1 ^ orderOf b := by rw [pow_orderOf_eq_one, one_pow]
  exact hb (eq_of_pow_eq_pow_of_commute hord (Commute.one_right b) hpow)

/-- For any `m ≠ 0`, `b ^ m = 1` in `BraidGroup n` if and only if `b = 1`. -/
@[megatheorem_corollary]
theorem pow_eq_one_iff {n : ℕ} {b : BraidGroup n} {m : ℕ} (hm : m ≠ 0) :
    b ^ m = 1 ↔ b = 1 := by
  have : IsMulTorsionFree (BraidGroup n) := isMulTorsionFree n
  exact ⟨fun h ↦ eq_of_pow_eq_pow_of_commute hm (Commute.one_right b) (by simpa using h),
    fun h ↦ by rw [h, one_pow]⟩

/-- **Bigelow--Krammer complex linearity theorem** (Bigelow 2001; Krammer 2002): for every `n : ℕ`,
there exist a dimension `d : ℕ` and an injective group homomorphism
`ρ : BraidGroup n →* Matrix.GeneralLinearGroup (Fin d) ℂ`.

Proved unconditionally under standard Lean axioms via the faithfulness of the specialized
Lawrence--Krammer representation (`PaperLib.BraidGroup.lawrenceKrammerRep_injective`) at
Liouville's transcendental constant (`PaperLib.GroupTheory.Braid.LawrenceKrammer`).

Citations:
- S. J. Bigelow, "Braid groups are linear", *J. Amer. Math. Soc.* **14** (2001), no. 2, 471–486,
  Theorem 1.1 (DOI: `10.1090/s0894-0347-00-00361-1`).
- D. Krammer, "Braid groups are linear", *Ann. of Math.* (2) **155** (2002), no. 1, 131–163,
  Theorem 6.1 (DOI: `10.2307/3062152`). -/
theorem exists_injective_generalLinearGroup_complex (n : ℕ) :
    ∃ d : ℕ, ∃ ρ : BraidGroup n →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      Function.Injective ρ :=
  exists_injective_generalLinearGroup_complex_of_lawrenceKrammer n

/-- Equivalent formulation of Bigelow--Krammer linearity into `(Matrix (Fin d) (Fin d) ℂ)ˣ`. -/
theorem exists_injective_units_matrix_complex (n : ℕ) :
    ∃ (d : ℕ) (ρ : BraidGroup n →* (Matrix (Fin d) (Fin d) ℂ)ˣ),
      Function.Injective ρ :=
  exists_injective_generalLinearGroup_complex n

end BraidGroup

end PaperLib

end
