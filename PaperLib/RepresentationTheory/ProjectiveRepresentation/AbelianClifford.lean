module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.FiniteAbelian
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.OuterTensor
public import Mathlib.Data.Nat.Prime.Defs

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Data.ZMod.Two
import TauCeti.RingTheory.Semisimple.HomDimension
import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Abelian Clifford Restriction of Projective Representations

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.{FiniteAbelian,OuterTensor}`,
this module develops the Clifford restriction theory of irreducible projective representations of
finite abelian groups along arbitrary subgroups `H ≤ G`:

1. **Radical containment and uniform Clifford decomposition**:
   `ProjectiveRep.subgroupOf_skewPairingRadical_le` and
   `ProjectiveRep.exists_abelian_clifford_restriction` proving that restricting an irreducible
   `α`-projective representation of `G` (`(|G| : k) ≠ 0`, `k` algebraically closed) to `H ≤ G`
   splits uniformly into `k_count = [R_β : R_α ∩ H]` pairwise inequivalent `G`-conjugates of an
   irreducible `β`-constituent `σ₀` (`β = α|_{H × H}`), with `dim V = e * k_count * d_H` and
   `e ^ 2 * k_count * [R_α : R_α ∩ H] = [G : H]`.
2. **Irreducibility, prime-index, and prime-square-index specializations**:
   `ProjectiveRep.abelian_restriction_isIrreducible_iff`,
   `ProjectiveRep.abelian_restriction_of_prime_index`, and
   `ProjectiveRep.abelian_restriction_of_prime_sq_index`.
3. **Domain-authentic `[Nontrivial]` witnesses over `ℂ`**: realizations of all prime and
   prime-square restriction branches on `KleinFour`, `KleinFour × Multiplicative (ZMod 2)`, and
   `KleinFour × KleinFour`.

## Main declarations

* `ProjectiveRep.instIsFactorSetSubtype`, `ProjectiveRep.subgroupOf_skewPairingRadical_le`,
  `ProjectiveRep.exists_abelian_clifford_restriction`.
* `ProjectiveRep.abelian_restriction_isIrreducible_iff`,
  `ProjectiveRep.abelian_restriction_of_prime_index`,
  `ProjectiveRep.abelian_restriction_of_prime_sq_index`.
* `ProjectiveRep.exists_nontrivial_kleinPauli_finiteAbelian_complex`,
  `ProjectiveRep.exists_nontrivial_abelian_clifford_prime_sq_branches_complex`.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProjectiveRep

open TauCeti

/-! ### 1. Private Helpers and Subgroup Factor Set Restriction -/

section Helpers
private theorem isScalarTower_toTwistedModule {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
    IsScalarTower k (twistedMonoidAlgebra k G α) V :=
  let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
  IsScalarTower.of_algebraMap_smul fun c v ↦ by
    rw [hρ.toTwistedModule_smul, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]

private theorem smulCommClass_toTwistedModule {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
    SMulCommClass (twistedMonoidAlgebra k G α) k V :=
  let _ := hρ.isFactorSet; let _ := hρ.toTwistedModule
  let _ := isScalarTower_toTwistedModule hρ
  ⟨fun a c v ↦ by
    rw [← algebraMap_smul (twistedMonoidAlgebra k G α) c v, ← mul_smul,
      ← Algebra.commutes c a, mul_smul, algebraMap_smul]⟩


private def idealAlgHom (k : Type*) {A : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (I : Submodule A A) : A →ₐ[k] Module.End k I where
  toFun a :=
    { toFun v := a • v
      map_add' x y := smul_add a x y
      map_smul' c x := Subtype.ext <| by
        change a * (c • x.val) = c • (a * x.val); exact mul_smul_comm c a x.val }
  map_one' := LinearMap.ext fun x ↦ one_smul A x
  map_mul' a b := LinearMap.ext fun x ↦ mul_smul a b x
  map_zero' := LinearMap.ext fun x ↦ zero_smul A x
  map_add' a b := LinearMap.ext fun x ↦ add_smul a b x
  commutes' c := LinearMap.ext fun x ↦ Subtype.ext <| by
    change algebraMap k A c * x.val = c • x.val; exact (Algebra.smul_def c x.val).symm

private noncomputable def idealProjectiveRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) : G → (I ≃ₗ[k] I) :=
  projectiveRepOfAlgHom (idealAlgHom k I)

private theorem isProjectiveRep_idealProjectiveRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) :
    IsProjectiveRep (idealProjectiveRep I) α :=
  isProjectiveRep_projectiveRepOfAlgHom (idealAlgHom k I)

private theorem idealProjectiveRep_apply {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) (g : G) (v : I) :
    idealProjectiveRep I g v = idealAlgHom k I (TwistedMonoidAlgebra.of g) v :=
  projectiveRepOfAlgHom_apply (idealAlgHom k I) g v

private theorem isIrreducible_ideal_aux {k G A : Type*} [Field k] [Ring A] [Algebra k A]
    (b : Module.Basis G k A) (I : Submodule A A) [hI : IsSimpleModule A I] (U : Submodule k I)
    (hU : ∀ (g : G) (u : I), u ∈ U → b g • u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  let U' : Submodule A I :=
    { carrier := U, zero_mem' := U.zero_mem', add_mem' := U.add_mem', smul_mem' := fun a {u} hu ↦ by
        let φ : A →ₗ[k] I :=
          { toFun x := x • u, map_add' x y := add_smul x y u,
            map_smul' r x := by rw [smul_assoc, RingHom.id_apply] }
        change φ a ∈ U
        rw [← b.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine U.sum_mem fun g _ ↦ ?_; rw [map_smul]
        exact U.smul_mem _ (hU g u hu) }
  rcases (isSimpleModule_iff A I).mp hI |>.eq_bot_or_eq_top U' with hbot | htop
  · left; exact SetLike.coe_injective (by simpa [U'] using congrArg SetLike.coe hbot)
  · right; exact SetLike.coe_injective (by simpa [U'] using congrArg SetLike.coe htop)

private theorem isIrreducibleProjectiveRep_idealProjectiveRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α))
    [hI : IsSimpleModule (twistedMonoidAlgebra k G α) I] :
    IsIrreducibleProjectiveRep (idealProjectiveRep I) := by
  have _ := IsSimpleModule.nontrivial (twistedMonoidAlgebra k G α) I
  refine isIrreducibleProjectiveRep_iff.mpr ⟨inferInstance, fun U hU ↦
    isIrreducible_ideal_aux (TwistedMonoidAlgebra.basis k G α) I U fun g u hu ↦ ?_⟩
  rw [TwistedMonoidAlgebra.basis_apply]
  have hmem := isProjectiveSubmodule_iff.mp hU g u hu
  rw [idealProjectiveRep, projectiveRepOfAlgHom_apply] at hmem
  exact hmem


end Helpers

section AbelianClifford

/-- Restricting a normalized factor set `α` on `G` to a subgroup `H ≤ G` yields a normalized
factor set on `H`. -/
scoped instance instIsFactorSetSubtype {k G : Type*} [CommSemiring k] [Group G]
    (H : Subgroup G) (α : G → G → kˣ) [IsFactorSet α] :
    IsFactorSet (fun x y : H ↦ α x y) :=
  IsFactorSet.comp H.subtype α

/-- **Radical containment under restriction**: for any subgroup `H ≤ G` of an abelian group `G`,
`(skewPairingRadical α).subgroupOf H ≤ skewPairingRadical (fun x y : H ↦ α x y)`. -/
theorem subgroupOf_skewPairingRadical_le {k G : Type*} [CommSemiring k] [CommGroup G]
    (α : G → G → kˣ) [IsFactorSet α] (H : Subgroup G) :
    (skewPairingRadical α).subgroupOf H ≤ skewPairingRadical (fun x y : H ↦ α x y) := by
  intro x hx; rw [mem_skewPairingRadical]; intro y
  have h := mem_skewPairingRadical.mp (Subgroup.mem_subgroupOf.mp hx) (y : G)
  rw [skewPairing_def] at h ⊢; exact h

section RestrictionDecomp

private def orthoRadicalSubgroup {k G : Type*} [CommSemiring k] [CommGroup G]
    (α : G → G → kˣ) [IsFactorSet α] (H : Subgroup G) : Subgroup G where
  carrier := {x : G | ∀ r : H, r ∈ skewPairingRadical (fun a b : H ↦ α a b) → skewPairing α r x = 1}
  mul_mem' {x y} hx hy r hr := by rw [skewPairing_mul_right, hx r hr, hy r hr, mul_one]
  one_mem' r _ := skewPairing_one_right r.val
  inv_mem' {x} hx r hr := by rw [skewPairing_inv_right, hx r hr, inv_one]

private theorem mem_orthoRadicalSubgroup {k G : Type*} [CommSemiring k] [CommGroup G]
    {α : G → G → kˣ} [IsFactorSet α] {H : Subgroup G} {x : G} :
    x ∈ orthoRadicalSubgroup α H ↔
      ∀ r : H, r ∈ skewPairingRadical (fun a b : H ↦ α a b) → skewPairing α r x = 1 :=
  Iff.rfl

private theorem conjProjectiveRep_commGroup_intertwines
    {k G V : Type*} [CommSemiring k] [CommGroup G] [AddCommMonoid V] [Module k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α)
    (H : Subgroup G) (g : G) (x : H) (v : V) :
    ρ g (conjProjectiveRep α (fun h : H ↦ ρ h) g x v) = ρ (x : G) (ρ g v) := by
  let _ := hρ.isFactorSet
  have hx' : (⟨g⁻¹ * (x : G) * g, Subgroup.Normal.conj_mem' inferInstance x.val x.property g⟩ : H)
      = x := by
    ext; simp [mul_comm g⁻¹ (x : G), mul_assoc]
  have hscal : conjProjectiveScalar α g (x : G) * α g (x : G) = α (x : G) g := by
    rw [conjProjectiveScalar_eq_mul_inv, show g⁻¹ * (x : G) * g = (x : G) by
        rw [mul_comm g⁻¹ (x : G), mul_assoc, inv_mul_cancel, mul_one], inv_mul_cancel_right]
  rw [conjProjectiveRep_apply, hx', map_smul, hρ.mul_apply g (x : G) v,
    hρ.mul_apply (x : G) g v, mul_comm g (x : G), smul_smul, ← Units.val_mul, hscal]

private theorem conjProjectiveRep_commGroup_radical_apply_of_unit
    {k G V : Type*} [CommRing k] [CommGroup G] {α : G → G → kˣ} [IsFactorSet α]
    (H : Subgroup G) [AddCommMonoid V] [Module k V] {σ₀ : H → V ≃ₗ[k] V} (g : G) {r : H}
    {u₀ : kˣ} (hu₀ : ∀ w : V, σ₀ r w = (u₀ : k) • w) (v : V) :
    conjProjectiveRep α σ₀ g r v = ((skewPairing α (r : G) g * u₀ : kˣ) : k) • v := by
  have hr' : (⟨g⁻¹ * (r : G) * g, Subgroup.Normal.conj_mem' inferInstance r.val r.property g⟩ : H)
      = r := by
    ext; simp [mul_comm g⁻¹ (r : G), mul_assoc]
  have hsc : conjProjectiveScalar α g (r : G) = skewPairing α (r : G) g := by
    rw [conjProjectiveScalar_eq_mul_inv, show g⁻¹ * (r : G) * g = (r : G) by
      rw [mul_comm g⁻¹ (r : G), mul_assoc, inv_mul_cancel, mul_one], skewPairing_def]
  rw [conjProjectiveRep_apply, hr', hsc, hu₀ v, smul_smul, ← Units.val_mul]

private theorem isLinearlyProjectiveEquiv_conjProjectiveRep_iff_mem_ortho
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {σ₀ : H → V ≃ₗ[k] V} (hσ₀ : IsProjectiveRep σ₀ (fun x y : H ↦ α x y))
    (hirr₀ : IsIrreducibleProjectiveRep σ₀) (g₁ g₂ : G) :
    IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ g₁) (conjProjectiveRep α σ₀ g₂) ↔
      g₁⁻¹ * g₂ ∈ orthoRadicalSubgroup α H := by
  have h₁ := isProjectiveRep_conjProjectiveRep hσ₀ g₁
  have h₂ := isProjectiveRep_conjProjectiveRep hσ₀ g₂
  have hirr₁ := (isIrreducibleProjectiveRep_conjProjectiveRep_iff α σ₀ g₁).mpr hirr₀
  have hirr₂ := (isIrreducibleProjectiveRep_conjProjectiveRep_iff α σ₀ g₂).mpr hirr₀
  rw [isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical h₁ hirr₁ h₂ hirr₂,
    mem_orthoRadicalSubgroup]
  refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
  · obtain ⟨u, hu₁, hu₂⟩ := h r hr
    obtain ⟨u₀, hu₀, -⟩ := existsUnique_unit_smul_of_mem_skewPairingRadical hσ₀ hirr₀ hr
    let _ := hirr₀.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have h1 := hu₁ v₀; have h2 := hu₂ v₀
    rw [conjProjectiveRep_commGroup_radical_apply_of_unit H g₁ hu₀ v₀] at h1
    rw [conjProjectiveRep_commGroup_radical_apply_of_unit H g₂ hu₀ v₀] at h2
    have hpair := mul_right_cancel (Units.ext (smul_left_injective k hv₀ (h1.trans h2.symm)))
    rw [skewPairing_mul_right, skewPairing_inv_right, ← hpair, inv_mul_cancel]
  · obtain ⟨u₀, hu₀, -⟩ := existsUnique_unit_smul_of_mem_skewPairingRadical hσ₀ hirr₀ hr
    have hpair : skewPairing α (r : G) g₁ = skewPairing α (r : G) g₂ := by
      have hr_h := h r hr
      rw [skewPairing_mul_right, skewPairing_inv_right, inv_mul_eq_one] at hr_h; exact hr_h
    refine ⟨skewPairing α (r : G) g₁ * u₀,
      fun v ↦ conjProjectiveRep_commGroup_radical_apply_of_unit H g₁ hu₀ v,
      fun v ↦ by rw [conjProjectiveRep_commGroup_radical_apply_of_unit H g₂ hu₀ v, ← hpair]⟩

private theorem index_orthoRadicalSubgroup_eq_relIndex
    {k G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (H : Subgroup G) (hchar : (Nat.card G : k) ≠ 0) :
    (orthoRadicalSubgroup α H).index =
      ((skewPairingRadical α).subgroupOf H).relIndex (skewPairingRadical fun x y : H ↦ α x y) := by
  let β : H → H → kˣ := fun x y ↦ α x y
  let Rβ := skewPairingRadical β; let RαH := ((skewPairingRadical α).subgroupOf H).subgroupOf Rβ
  let K := orthoRadicalSubgroup α H
  have hcharR : (Nat.card (Rβ ⧸ RαH) : k) ≠ 0 := by
    have hdvd : Nat.card (Rβ ⧸ RαH) ∣ Nat.card G :=
      (Subgroup.index_eq_card RαH).symm ▸ (Subgroup.index_dvd_card (H := RαH)).trans
        ((Subgroup.card_subgroup_dvd_card Rβ).trans (Subgroup.card_subgroup_dvd_card H))
    intro h0; obtain ⟨m, hm⟩ := hdvd; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
  have hcharK : (Nat.card (G ⧸ K) : k) ≠ 0 := by
    have hdvd : Nat.card (G ⧸ K) ∣ Nat.card G :=
      (Subgroup.index_eq_card K).symm ▸ Subgroup.index_dvd_card (H := K)
    intro h0; obtain ⟨m, hm⟩ := hdvd; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
  let Φ : G →* ((Rβ ⧸ RαH) →* kˣ) :=
    { toFun g := QuotientGroup.lift RαH
        { toFun r := skewPairing α r.val.val g, map_one' := skewPairing_one_left g,
          map_mul' r₁ r₂ := skewPairing_mul_left α r₁.val.val r₂.val.val g }
        fun r hr ↦ by
          change skewPairing α r.val.val g = 1; have hr' : r.val.val ∈ skewPairingRadical α := hr
          rw [skewPairing_swap, mem_skewPairingRadical.mp hr' g, inv_one]
      map_one' := by ext r; simp
      map_mul' g₁ g₂ := by ext r; simp [skewPairing_mul_right] }
  have hkerΦ : Φ.ker = K := by
    ext g; simp only [MonoidHom.mem_ker, DFunLike.ext_iff, MonoidHom.one_apply, Φ]
    refine ⟨fun hg r hr ↦ by simpa using hg (QuotientGroup.mk ⟨r, hr⟩), fun hg q ↦ ?_⟩
    induction q using QuotientGroup.induction_on with | H r => simpa using hg r.val r.property
  have hle₁ : K.index ≤ ((skewPairingRadical α).subgroupOf H).relIndex Rβ := by
    rw [← hkerΦ, Subgroup.index_eq_card, Subgroup.relIndex, Subgroup.index_eq_card,
      ← natCard_monoidHom_units_eq_card hcharR]
    exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective Φ)
  let Ψ : Rβ →* ((G ⧸ K) →* kˣ) :=
    { toFun r := QuotientGroup.lift K
        { toFun g := skewPairing α r.val.val g, map_one' := skewPairing_one_right r.val.val,
          map_mul' g₁ g₂ := skewPairing_mul_right α r.val.val g₁ g₂ }
        fun g hg ↦ hg r.val r.property
      map_one' := by ext g; simp
      map_mul' r₁ r₂ := MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        change skewPairing α (r₁.val.val * r₂.val.val) g =
            skewPairing α r₁.val.val g * skewPairing α r₂.val.val g
        exact skewPairing_mul_left α r₁.val.val r₂.val.val g }
  have hkerΨ : Ψ.ker = RαH := by
    ext r; rw [MonoidHom.mem_ker, DFunLike.ext_iff, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, mem_skewPairingRadical]
    refine ⟨fun hr g ↦ ?_, fun hr q ↦ ?_⟩
    · have hg : skewPairing α r.val.val g = 1 := hr (QuotientGroup.mk g)
      rw [skewPairing_swap] at hg
      exact inv_eq_one.mp hg
    · induction q using QuotientGroup.induction_on with | H g =>
        change skewPairing α r.val.val g = 1; rw [skewPairing_swap, hr g, inv_one]
  have hle₂ : ((skewPairingRadical α).subgroupOf H).relIndex Rβ ≤ K.index := by
    have hcardR : Nat.card (Rβ ⧸ Ψ.ker) = ((skewPairingRadical α).subgroupOf H).relIndex Rβ := by
      rw [hkerΨ, Subgroup.relIndex, Subgroup.index_eq_card]
    rw [← hcardR, Subgroup.index_eq_card K, ← natCard_monoidHom_units_eq_card hcharK]
    exact Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective Ψ)
  exact le_antisymm hle₁ hle₂

private def idealLinearMapOfBasisIntertwining {k G A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    (b : Module.Basis G k A) (S : Submodule A A) (f : S →ₗ[k] V)
    (hint : ∀ (g : G) (s : S), f (b g • s) = b g • f s) :
    S →ₗ[A] V where
  toFun := f
  map_add' := f.map_add
  map_smul' a s := by
    let L₁ : A →ₗ[k] V :=
      { toFun x := f (x • s),
        map_add' x y := by rw [add_smul, f.map_add],
        map_smul' r x := by rw [smul_assoc, f.map_smul, RingHom.id_apply] }
    let L₂ : A →ₗ[k] V :=
      { toFun x := x • f s,
        map_add' x y := add_smul x y (f s),
        map_smul' r x := by rw [smul_assoc, RingHom.id_apply] }
    have heqL : L₁ = L₂ := b.ext fun g ↦ hint g s
    exact LinearMap.congr_fun heqL a

private noncomputable def idealLinearMapEquivIntertwiningAux {k G A V : Type*} [Field k]
    [Ring A] [Algebra k A] [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] [SMulCommClass A k V] (b : Module.Basis G k A)
    (S : Submodule A A) (ρS : G → S ≃ₗ[k] S) (ρV : G → V ≃ₗ[k] V)
    (hS : ∀ (g : G) (s : S), ρS g s = b g • s) (hV : ∀ (g : G) (v : V), ρV g v = b g • v) :
    (S →ₗ[A] V) ≃ₗ[k] projectiveIntertwiningSubmodule ρS ρV where
  toFun f := ⟨f.restrictScalars k, mem_projectiveIntertwiningSubmodule.mpr <|
    isProjectiveIntertwining_iff.mpr fun g s ↦ by
      change f (ρS g s) = ρV g (f s); rw [hS g s, hV g (f s), f.map_smul]⟩
  invFun f := idealLinearMapOfBasisIntertwining b S f.val fun g s ↦ by
    have hint := isProjectiveIntertwining_iff.mp
        (mem_projectiveIntertwiningSubmodule.mp f.property) g s
    rw [← hS g s, ← hV g (f.val s)]; exact hint
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def idealLinearMapEquivIntertwining
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {α : G → G → kˣ} [IsFactorSet α]
    (S : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α))
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α) :
    let _ := hρ.toTwistedModule; let _ := smulCommClass_toTwistedModule hρ
    (S →ₗ[twistedMonoidAlgebra k G α] V) ≃ₗ[k]
      projectiveIntertwiningSubmodule (idealProjectiveRep S) ρ :=
  let _ := hρ.toTwistedModule
  let _ := isScalarTower_toTwistedModule hρ
  let _ := smulCommClass_toTwistedModule hρ
  idealLinearMapEquivIntertwiningAux (TwistedMonoidAlgebra.basis k G α) S (idealProjectiveRep S) ρ
    (fun g s ↦ by
      rw [idealProjectiveRep, projectiveRepOfAlgHom_apply, TwistedMonoidAlgebra.basis_apply]; rfl)
    (fun g v ↦ by
      rw [TwistedMonoidAlgebra.basis_apply, hρ.toTwistedModule_smul, hρ.toAlgHom_of]; rfl)

private noncomputable def projectiveIntertwiningSubmoduleCongrLeft
    {k G V₁ V₂ V₃ : Type*} [CommSemiring k] [AddCommMonoid V₁] [Module k V₁]
    [AddCommMonoid V₂] [Module k V₂] [AddCommMonoid V₃] [Module k V₃]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {ρ₃ : G → V₃ ≃ₗ[k] V₃}
    (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    projectiveIntertwiningSubmodule ρ₁ ρ₃ ≃ₗ[k] projectiveIntertwiningSubmodule ρ₂ ρ₃ where
  toFun f := ⟨f.val.comp (e.symm.toLinearEquiv : V₂ →ₗ[k] V₁),
    mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun g v ↦ by
      have hf := isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp f.property)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ProjectiveLinearEquiv.coe_toLinearEquiv]
      rw [e.symm.map_apply, hf g]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  invFun f := ⟨f.val.comp (e.toLinearEquiv : V₁ →ₗ[k] V₂),
    mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun g v ↦ by
      have hf := isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp f.property)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ProjectiveLinearEquiv.coe_toLinearEquiv]
      rw [e.map_apply, hf g]⟩
  left_inv f := Subtype.ext (LinearMap.ext fun x ↦ congrArg f.val (e.symm_apply_apply x))
  right_inv f := Subtype.ext (LinearMap.ext fun x ↦ congrArg f.val (e.apply_symm_apply x))

private noncomputable def projectiveIntertwiningEndEquiv
    {k G V₁ V₂ : Type*} [CommSemiring k] [AddCommMonoid V₁] [Module k V₁]
    [AddCommMonoid V₂] [Module k V₂] {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    projectiveIntertwiningSubmodule ρ₁ ρ₂ ≃ₗ[k] projectiveIntertwiningEndSubalgebra ρ₁ where
  toFun f := ⟨(e.symm.toLinearEquiv : V₂ →ₗ[k] V₁).comp f.val,
    mem_projectiveIntertwiningEndSubalgebra.mpr <| isProjectiveIntertwining_iff.mpr fun g v ↦ by
      have hf := isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp f.property)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ProjectiveLinearEquiv.coe_toLinearEquiv]
      rw [hf g, e.symm.map_apply]⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
  invFun f := ⟨(e.toLinearEquiv : V₁ →ₗ[k] V₂).comp f.val,
    mem_projectiveIntertwiningSubmodule.mpr <| isProjectiveIntertwining_iff.mpr fun g v ↦ by
      have hf := isProjectiveIntertwining_iff.mp
          (mem_projectiveIntertwiningEndSubalgebra.mp f.property)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ProjectiveLinearEquiv.coe_toLinearEquiv]
      rw [hf g, e.map_apply]⟩
  left_inv f := Subtype.ext (LinearMap.ext fun x ↦ by
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ProjectiveLinearEquiv.coe_toLinearEquiv]
    exact e.apply_symm_apply (f.val x))
  right_inv f := Subtype.ext (LinearMap.ext fun x ↦ by
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        ProjectiveLinearEquiv.coe_toLinearEquiv]
    exact e.symm_apply_apply (f.val x))

private noncomputable def projectiveIntertwiningPiEquiv
    {k G V₁ ι : Type*} {V₂ : ι → Type*} [CommSemiring k] [AddCommMonoid V₁] [Module k V₁]
    [∀ i, AddCommMonoid (V₂ i)] [∀ i, Module k (V₂ i)]
    (ρ₁ : G → V₁ ≃ₗ[k] V₁) (ρ₂ : ∀ i, G → V₂ i ≃ₗ[k] V₂ i) :
    projectiveIntertwiningSubmodule ρ₁ (fun g ↦ LinearEquiv.piCongrRight fun i ↦ ρ₂ i g) ≃ₗ[k]
      (∀ i : ι, projectiveIntertwiningSubmodule ρ₁ (ρ₂ i)) where
  toFun f i := ⟨(LinearMap.proj i).comp f.val, mem_projectiveIntertwiningSubmodule.mpr <|
    isProjectiveIntertwining_iff.mpr fun h s ↦
      congrFun (isProjectiveIntertwining_iff.mp
          (mem_projectiveIntertwiningSubmodule.mp f.property) h s) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ⟨LinearMap.pi fun i ↦ (φ i).val, mem_projectiveIntertwiningSubmodule.mpr <|
    isProjectiveIntertwining_iff.mpr fun h s ↦ funext fun i ↦
      isProjectiveIntertwining_iff.mp (mem_projectiveIntertwiningSubmodule.mp (φ i).property) h s⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem isIrreducibleProjectiveRep_subrep_of_simpleSubmodule
    {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} [IsFactorSet α] (hρ : IsProjectiveRep ρ α)
    (W₀_B : @Submodule (twistedMonoidAlgebra k G α) V _ _ hρ.toTwistedModule)
    (hW₀_B : let _ := hρ.toTwistedModule; IsSimpleModule (twistedMonoidAlgebra k G α) W₀_B) :
    IsIrreducibleProjectiveRep (projectiveSubrep hρ
        (hρ.twistedSubmoduleOrderIso W₀_B).property) := by
  let _ := hρ.toTwistedModule
  let W₀ : Submodule k V := (hρ.twistedSubmoduleOrderIso W₀_B).val
  have hW₀ : IsProjectiveSubmodule ρ W₀ := (hρ.twistedSubmoduleOrderIso W₀_B).property
  have hatom :=
    (hρ.twistedSubmoduleOrderIso.isAtom_iff W₀_B).mpr (isSimpleModule_iff_isAtom.mp hW₀_B)
  have hne : W₀ ≠ ⊥ := fun hbot ↦ hatom.1 (Subtype.ext hbot)
  refine isIrreducibleProjectiveRep_iff.mpr ⟨Submodule.nontrivial_iff_ne_bot.mpr hne, fun U hU ↦ ?_⟩
  have hU' : IsProjectiveSubmodule ρ (U.map W₀.subtype) := by
    rw [isProjectiveSubmodule_iff]; rintro g _ ⟨u, hu, rfl⟩
    exact ⟨projectiveSubrep hρ hW₀ g u, isProjectiveSubmodule_iff.mp hU g u hu,
      by rw [Submodule.coe_subtype, coe_projectiveSubrep_apply]⟩
  rcases hatom.le_iff.mp (show (⟨U.map W₀.subtype, hU'⟩ :
      {W : Submodule k V // IsProjectiveSubmodule ρ W}) ≤ hρ.twistedSubmoduleOrderIso W₀_B from
      Submodule.map_subtype_le W₀ U) with hbot | heq
  · left; rw [eq_bot_iff]; intro u hu; apply Subtype.ext
    simpa using (eq_bot_iff.mp (congrArg Subtype.val hbot)) ⟨u, hu, rfl⟩
  · right; exact Submodule.eq_top_iff'.mpr fun u ↦ by
      have hW_eq : U.map W₀.subtype = W₀ := congrArg Subtype.val heq
      have hu : (u : V) ∈ U.map W₀.subtype := hW_eq.symm ▸ u.property
      obtain ⟨y, hy, hyu⟩ := Submodule.mem_map.mp hu
      have hyeq : y = u := Subtype.ext (by simpa using hyu); exact hyeq ▸ hy

private theorem finrank_intertwining_eq_one_of_equiv
    {k G V₁ V₂ : Type*} [Field k] [IsAlgClosed k] [AddCommGroup V₁] [Module k V₁]
    [Module.Finite k V₁] [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (e : ProjectiveLinearEquiv ρ₁ ρ₂) :
    Module.finrank k (projectiveIntertwiningSubmodule ρ₁ ρ₂) = 1 := by
  rw [(projectiveIntertwiningEndEquiv e).finrank_eq,
    ← h₁.endSubalgebraAlgEquiv.toLinearEquiv.finrank_eq, Module.finrank_self]

private theorem finrank_intertwining_eq_zero_of_not_equiv
    {k G V₁ V₂ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂}
    (h₁ : IsIrreducibleProjectiveRep ρ₁) (h₂ : IsIrreducibleProjectiveRep ρ₂)
    (hne : ¬ IsLinearlyProjectiveEquiv ρ₁ ρ₂) :
    Module.finrank k (projectiveIntertwiningSubmodule ρ₁ ρ₂) = 0 := by
  rw [Module.finrank_zero_iff]
  exact not_nontrivial_iff_subsingleton.mp fun _ ↦ hne <| by
    obtain ⟨⟨f, hf⟩, hf0⟩ := exists_ne (0 : projectiveIntertwiningSubmodule ρ₁ ρ₂)
    exact isLinearlyProjectiveEquiv_iff.mpr ⟨h₁.projectiveLinearEquivOfNeZero h₂
      (mem_projectiveIntertwiningSubmodule.mp hf) fun h0 ↦ hf0 (Subtype.ext h0)⟩

private theorem finrank_idealHom_eq_sum_intertwining
    {k G ι : Type*} [Field k] [Group G] {α : G → G → kˣ} [IsFactorSet α] [Fintype ι]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] [∀ i, Module.Finite k (W i)]
    (S : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) [Module.Finite k S]
    (σ : ∀ i, G → W i ≃ₗ[k] W i) (hσ : ∀ i, IsProjectiveRep (σ i) α) :
    let ρM : G → (∀ i, W i) ≃ₗ[k] (∀ i, W i) := fun g ↦ LinearEquiv.piCongrRight fun i ↦ σ i g
    let hρM : IsProjectiveRep ρM α := IsProjectiveRep.pi hσ
    let _ := hρM.toTwistedModule; let _ := smulCommClass_toTwistedModule hρM
    Module.finrank k (S →ₗ[twistedMonoidAlgebra k G α] (∀ i, W i)) =
      ∑ i : ι, Module.finrank k (projectiveIntertwiningSubmodule (idealProjectiveRep S) (σ i)) := by
  intro ρM hρM _ _; have _ := isScalarTower_toTwistedModule hρM
  have _ : ∀ i : ι,
      Module.Finite k (projectiveIntertwiningSubmodule (idealProjectiveRep S) (σ i)) :=
    fun _ ↦ inferInstance
  rw [(idealLinearMapEquivIntertwining S hρM).finrank_eq,
    (projectiveIntertwiningPiEquiv (idealProjectiveRep S) σ).finrank_eq, Module.finrank_pi_fintype]

private noncomputable def conjIntertwiningEquiv
    {k G V W₀ : Type*} [CommRing k] [CommGroup G] [AddCommGroup V] [Module k V]
    [AddCommGroup W₀] [Module k W₀] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) (H : Subgroup G) (σ₀ : H → W₀ ≃ₗ[k] W₀) (x : G) :
    projectiveIntertwiningSubmodule σ₀ (fun h : H ↦ ρ h) ≃ₗ[k]
      projectiveIntertwiningSubmodule (conjProjectiveRep α σ₀ x) (fun h : H ↦ ρ h) :=
  let ρH : H → V ≃ₗ[k] V := fun h ↦ ρ h
  let hx_eqv : ProjectiveLinearEquiv (conjProjectiveRep α ρH x) ρH :=
    { toLinearEquiv := ρ x, map_apply' h v := conjProjectiveRep_commGroup_intertwines hρ H x h v }
  { toFun f := ⟨(ρ x : V →ₗ[k] V).comp f.val, mem_projectiveIntertwiningSubmodule.mpr <|
      isProjectiveIntertwining_iff.mpr fun h w ↦ by
        have hf := isProjectiveIntertwining_iff.mp
            (mem_projectiveIntertwiningSubmodule.mp f.property)
        have hx' : (⟨x⁻¹ * (h : G) * x,
            Subgroup.Normal.conj_mem' inferInstance h.val h.property x⟩ : H) = h := by
          ext; simp [mul_comm x⁻¹ (h : G), mul_assoc]
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        calc ρ x (f.val (conjProjectiveRep α σ₀ x h w))
            = ρ x ((conjProjectiveScalar α x h : k) • f.val (σ₀ h w)) := by
              rw [conjProjectiveRep_apply, hx', map_smul]
          _ = ρ x ((conjProjectiveScalar α x h : k) • ρH h (f.val w)) := by rw [hf h w]
          _ = ρ x (conjProjectiveRep α ρH x h (f.val w)) := by rw [conjProjectiveRep_apply, hx']
          _ = ρH h (ρ x (f.val w)) := hx_eqv.map_apply h (f.val w)⟩
    map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
    map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ by simp)
    invFun f := ⟨((ρ x).symm : V →ₗ[k] V).comp f.val, mem_projectiveIntertwiningSubmodule.mpr <|
      isProjectiveIntertwining_iff.mpr fun h w ↦ by
        have hf := isProjectiveIntertwining_iff.mp
            (mem_projectiveIntertwiningSubmodule.mp f.property)
        have hx' : (⟨x⁻¹ * (h : G) * x,
            Subgroup.Normal.conj_mem' inferInstance h.val h.property x⟩ : H) = h := by
          ext; simp [mul_comm x⁻¹ (h : G), mul_assoc]
        apply (ρ x).injective; dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hfx := hf h w; rw [conjProjectiveRep_apply, hx', f.val.map_smul] at hfx
        have hint := (conjProjectiveRep_commGroup_intertwines hρ H x h ((ρ x).symm (f.val w))).symm
        rw [conjProjectiveRep_apply, hx', map_smul, (ρ x).apply_symm_apply] at hint
        have heq := congrArg (fun z : V ↦ (((conjProjectiveScalar α x h)⁻¹ : kˣ) : k) • z)
          (hfx.trans hint)
        simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at heq
        rwa [(ρ x).apply_symm_apply]⟩
    left_inv f := Subtype.ext (LinearMap.ext fun _ ↦ (ρ x).symm_apply_apply _)
    right_inv f := Subtype.ext (LinearMap.ext fun _ ↦ (ρ x).apply_symm_apply _) }

private lemma finrank_intertwining_orbit_sum
    {k G V W₀ S : Type*} [Field k] [IsAlgClosed k] [Group G] {H : Subgroup G} [H.Normal]
    [AddCommGroup V] [Module k V]
    [AddCommGroup W₀] [Module k W₀] [Module.Finite k W₀]
    [AddCommGroup S] [Module k S] [Module.Finite k S]
    {α : G → G → kˣ} {e k_count : ℕ} (g : Fin k_count → G)
    (ρS : H → S ≃ₗ[k] S) (σ₀ : H → W₀ ≃ₗ[k] W₀) (ρH : H → V ≃ₗ[k] V)
    (hirrS : IsIrreducibleProjectiveRep ρS) (hirr₀ : IsIrreducibleProjectiveRep σ₀)
    (hg_distinct : ∀ j₁ j₂ : Fin k_count, j₁ ≠ j₂ →
      ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
        (conjProjectiveRep α σ₀ (g j₂)))
    (hmult_x : ∀ x : G,
      Module.finrank k (projectiveIntertwiningSubmodule (conjProjectiveRep α σ₀ x) ρH) = e)
    (j₀ : Fin k_count) (hj₀ : IsLinearlyProjectiveEquiv ρS (conjProjectiveRep α σ₀ (g j₀))) :
    Module.finrank k (projectiveIntertwiningSubmodule ρS ρH) =
      ∑ p : Fin e × Fin k_count,
        Module.finrank k (projectiveIntertwiningSubmodule ρS (conjProjectiveRep α σ₀ (g p.2))) := by
  obtain ⟨eqv⟩ := isLinearlyProjectiveEquiv_iff.mp hj₀
  have hV_eq : Module.finrank k (projectiveIntertwiningSubmodule ρS ρH) = e :=
    (projectiveIntertwiningSubmoduleCongrLeft eqv).finrank_eq.trans (hmult_x (g j₀))
  have hterm (j : Fin k_count) :
      Module.finrank k (projectiveIntertwiningSubmodule ρS (conjProjectiveRep α σ₀ (g j))) =
        if j = j₀ then 1 else 0 := by
    by_cases hp : j = j₀
    · subst hp; simp only [ite_true]; exact finrank_intertwining_eq_one_of_equiv hirrS eqv
    · simp only [hp, ite_false]
      exact finrank_intertwining_eq_zero_of_not_equiv hirrS
        ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α σ₀ (g j)).mpr hirr₀)
        fun h ↦ hg_distinct j₀ j (Ne.symm hp) (hj₀.symm.trans h)
  have hsum : ∑ p : Fin e × Fin k_count,
      Module.finrank k (projectiveIntertwiningSubmodule ρS (conjProjectiveRep α σ₀ (g p.2))) =
        e := by
    simp_rw [hterm, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  exact hV_eq.trans hsum.symm

private lemma exists_hom_ne_zero_of_iSup_eq_top
    {k A : Type*} [Field k] [Ring A] [Algebra k A] (S : Submodule A A) (V : Type*)
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] [SMulCommClass A k V]
    [Module.Finite k S] [Module.Finite k V]
    [IsSemisimpleModule A S] [IsSemisimpleModule A V]
    {ι : Type*} (T : ι → Submodule k V) (hT : (⨆ i, T i) = ⊤)
    (hpos : 0 < Module.finrank k (S →ₗ[A] V)) :
    ∃ (φ : V →ₗ[A] S) (i : ι) (w : V), w ∈ T i ∧ φ w ≠ 0 := by
  have hpos' : 0 < Module.finrank k (V →ₗ[A] S) := by
    rwa [← finrank_linearMap_comm_of_isSemisimpleModule (k := k) (A := A) S V]
  have hex : ∃ φ : V →ₗ[A] S, φ ≠ 0 := by
    by_contra! h0
    have _ : Subsingleton (V →ₗ[A] S) := ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩
    exact hpos'.ne' Module.finrank_zero_of_subsingleton
  obtain ⟨φ, hφ0⟩ := hex
  by_contra! hall
  let K : Submodule k V :=
    { carrier := {v : V | φ v = 0}
      zero_mem' := map_zero φ
      add_mem' ha hb := by change φ (_ + _) = 0; rw [map_add, ha, hb, add_zero]
      smul_mem' c v hv := by
        change φ (c • v) = 0; rw [← algebraMap_smul A c v, φ.map_smul, hv, smul_zero] }
  have hTK : (⨆ i, T i) ≤ K := iSup_le fun i w hw ↦ hall φ i w hw
  rw [hT, top_le_iff] at hTK
  exact hφ0 (LinearMap.ext fun v ↦ (hTK ▸ (Submodule.mem_top : v ∈ ⊤) : v ∈ K))

private def submoduleLinearMapComp {k A V W₀ : Type*} [Field k] [Ring A] [Algebra k A]
    (S : Submodule A A) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [AddCommGroup W₀] [Module k W₀] (f : W₀ →ₗ[k] V) (φ : V →ₗ[A] S) : W₀ →ₗ[k] S where
  toFun u := φ (f u)
  map_add' _ _ := by rw [f.map_add, φ.map_add]
  map_smul' c u := by
    rw [f.map_smul, ← algebraMap_smul A c, φ.map_smul, algebraMap_smul]; rfl

private lemma idealAlgHom_map_smul (k : Type*) {A V : Type*} [CommSemiring k] [Ring A] [Algebra k A]
    (S : Submodule A A) [AddCommGroup V] [Module A V]
    (φ : V →ₗ[A] S) (a : A) (v : V) :
    φ (a • v) = idealAlgHom k S a (φ v) :=
  φ.map_smul a v

private lemma exists_conjProjectiveRep_equiv_ideal
    {k G V : Type*} [Field k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α)
    {W₀ : Submodule k V} (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀)
    (hirr_σ₀ : IsIrreducibleProjectiveRep (projectiveSubrep (hρ.comp H.subtype) hW₀))
    (hU_top : (⨆ x : G, W₀.map (ρ x : V →ₗ[k] V)) = ⊤)
    (hcharH : (Nat.card H : k) ≠ 0)
    (S : Submodule (twistedMonoidAlgebra k H (fun x y : H ↦ α x y))
      (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)))
    [IsSimpleModule (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) S]
    (hpos : 0 < Module.finrank k (projectiveIntertwiningSubmodule (idealProjectiveRep S)
      (fun h : H ↦ ρ h))) :
    ∃ x : G, IsLinearlyProjectiveEquiv
      (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) x)
      (idealProjectiveRep S) := by
  have hρH : IsProjectiveRep (fun h : H ↦ ρ h) (fun x y : H ↦ α x y) := hρ.comp H.subtype
  let σ₀ := projectiveSubrep hρH hW₀
  let ρH : H → V ≃ₗ[k] V := fun h ↦ ρ h
  let ρS := idealProjectiveRep S
  have hirrS := isIrreducibleProjectiveRep_idealProjectiveRep S
  let _ := hρH.toTwistedModule
  have _ : IsScalarTower k (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) V :=
    isScalarTower_toTwistedModule hρH
  have _ : SMulCommClass (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) k V :=
    smulCommClass_toTwistedModule hρH
  have _ : IsSemisimpleModule (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) V :=
    hρH.isSemisimpleModule_toTwistedModule hcharH
  have _ : Module.Finite k S :=
    Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  have hhomV : Module.finrank k (S →ₗ[twistedMonoidAlgebra k H (fun x y : H ↦ α x y)] V) =
      Module.finrank k (projectiveIntertwiningSubmodule ρS ρH) :=
    (idealLinearMapEquivIntertwining S hρH).finrank_eq
  obtain ⟨φ, x, _, hmem, hφx⟩ := exists_hom_ne_zero_of_iSup_eq_top S V
    (fun x : G ↦ W₀.map (ρ x : V →ₗ[k] V)) hU_top (hhomV ▸ hpos)
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hmem
  let mapX : W₀ →ₗ[k] S := submoduleLinearMapComp S ((ρ x : V →ₗ[k] V).comp W₀.subtype) φ
  have hmapX_int : IsProjectiveIntertwining (conjProjectiveRep α σ₀ x) ρS mapX := by
    rw [isProjectiveIntertwining_iff]; intro h u
    have hx' : (⟨x⁻¹ * (h : G) * x,
        Subgroup.Normal.conj_mem' inferInstance h.val h.property x⟩ : H) = h := by
      ext; simp [mul_comm x⁻¹ (h : G), mul_assoc]
    have hint := conjProjectiveRep_commGroup_intertwines hρ H x h (u : V)
    have hcoe : ((σ₀ h u : W₀) : V) = ρH h (u : V) := coe_projectiveSubrep_apply hρH hW₀ h u
    have hstep : ρ x (conjProjectiveRep α σ₀ x h u) = ρH h (ρ x u) := by
      rw [conjProjectiveRep_apply, hx', SetLike.val_smul, hcoe, map_smul]
      simpa [conjProjectiveRep_apply, hx'] using hint
    have hsm1 : (TwistedMonoidAlgebra.of h :
        twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) • ρ x u = ρH h (ρ x u) := by
      rw [hρH.toTwistedModule_smul, hρH.toAlgHom_of]; rfl
    change φ (ρ x (conjProjectiveRep α σ₀ x h u)) = ρS h (φ (ρ x u))
    rw [hstep, ← hsm1, idealAlgHom_map_smul k S φ]
    exact (idealProjectiveRep_apply S h (φ (ρ x u))).symm
  exact ⟨x, isLinearlyProjectiveEquiv_iff.mpr ⟨((isIrreducibleProjectiveRep_conjProjectiveRep_iff
    α σ₀ x).mpr hirr_σ₀).projectiveLinearEquivOfNeZero hirrS hmapX_int
    (fun h0 ↦ hφx (LinearMap.congr_fun h0 ⟨w, hw⟩))⟩⟩

private lemma finrank_idealHom_eq_of_orbit_span
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α)
    {W₀ : Submodule k V} (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀)
    (hirr_σ₀ : IsIrreducibleProjectiveRep (projectiveSubrep (hρ.comp H.subtype) hW₀))
    (hU_top : (⨆ x : G, W₀.map (ρ x : V →ₗ[k] V)) = ⊤)
    {e k_count : ℕ} (eK : Fin k_count ≃ (G ⧸ orthoRadicalSubgroup α H))
    (g : Fin k_count → G) (hg_def : ∀ j, g j = Quotient.out (eK j))
    (hg_distinct : ∀ j₁ j₂ : Fin k_count, j₁ ≠ j₂ →
      ¬ IsLinearlyProjectiveEquiv
        (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g j₁))
        (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g j₂)))
    (hmult_x : ∀ x : G, Module.finrank k (projectiveIntertwiningSubmodule
      (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) x)
      (fun h : H ↦ ρ h)) = e)
    (hcharH : (Nat.card H : k) ≠ 0)
    (S : Submodule (twistedMonoidAlgebra k H (fun x y : H ↦ α x y))
      (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)))
    [IsSimpleModule (twistedMonoidAlgebra k H (fun x y : H ↦ α x y)) S] :
    let hρH : IsProjectiveRep (fun h : H ↦ ρ h) (fun x y : H ↦ α x y) := hρ.comp H.subtype
    let σ₀ := projectiveSubrep hρH hW₀
    let hσ₀ : IsProjectiveRep σ₀ (fun x y : H ↦ α x y) := hρH.subrep hW₀
    let hρ₂ : IsProjectiveRep
        (fun h : H ↦ LinearEquiv.piCongrRight fun p : Fin e × Fin k_count ↦
          conjProjectiveRep α σ₀ (g p.2) h) (fun x y : H ↦ α x y) :=
      IsProjectiveRep.pi fun p ↦ isProjectiveRep_conjProjectiveRep hσ₀ (g p.2)
    let _ := hρH.toTwistedModule; let _ := smulCommClass_toTwistedModule hρH
    let _ := hρ₂.toTwistedModule; let _ := smulCommClass_toTwistedModule hρ₂
    Module.finrank k (S →ₗ[twistedMonoidAlgebra k H (fun x y : H ↦ α x y)] V) =
      Module.finrank k (S →ₗ[twistedMonoidAlgebra k H (fun x y : H ↦ α x y)]
        (Fin e × Fin k_count → W₀)) := by
  classical
  intro hρH σ₀ hσ₀ hρ₂ _ _ _ _
  let B := twistedMonoidAlgebra k H (fun x y : H ↦ α x y)
  let ρH : H → V ≃ₗ[k] V := fun h ↦ ρ h
  have _ : Module.Finite k W₀ :=
    Module.Finite.of_injective (W₀.subtype.restrictScalars k) Subtype.val_injective
  have _ : Module.Finite k S :=
    Module.Finite.of_injective (S.subtype.restrictScalars k) Subtype.val_injective
  let ρS := idealProjectiveRep S
  have hirrS := isIrreducibleProjectiveRep_idealProjectiveRep S
  have hhomV : Module.finrank k (S →ₗ[B] V) =
      Module.finrank k (projectiveIntertwiningSubmodule ρS ρH) :=
    (idealLinearMapEquivIntertwining S hρH).finrank_eq
  have hhomM₂ := finrank_idealHom_eq_sum_intertwining S
    (fun p : Fin e × Fin k_count ↦ conjProjectiveRep α σ₀ (g p.2))
    (fun p ↦ isProjectiveRep_conjProjectiveRep hσ₀ (g p.2))
  rw [hhomV, hhomM₂]
  by_cases hex : ∃ j₀ : Fin k_count, IsLinearlyProjectiveEquiv ρS (conjProjectiveRep α σ₀ (g j₀))
  · obtain ⟨j₀, hj₀⟩ := hex
    exact finrank_intertwining_orbit_sum g ρS σ₀ ρH hirrS hirr_σ₀ hg_distinct hmult_x j₀ hj₀
  · push Not at hex
    have hsum0 : (∑ p : Fin e × Fin k_count, Module.finrank k
        (projectiveIntertwiningSubmodule (idealProjectiveRep S)
          (conjProjectiveRep α σ₀ (g p.2)))) = 0 :=
      Finset.sum_eq_zero fun p _ ↦
        finrank_intertwining_eq_zero_of_not_equiv hirrS
          ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α σ₀ (g p.2)).mpr hirr_σ₀) (hex p.2)
    rw [hsum0]
    by_contra hpos
    obtain ⟨x, heqvX⟩ :=
      exists_conjProjectiveRep_equiv_ideal H hρ hW₀ hirr_σ₀ hU_top hcharH S
        (Nat.pos_of_ne_zero hpos)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k_count, (x : G ⧸ orthoRadicalSubgroup α H) = eK j₀ := by
      obtain ⟨j₀, hj₀⟩ := eK.surjective (QuotientGroup.mk x); exact ⟨j₀, hj₀.symm⟩
    have hmemK : x⁻¹ * g j₀ ∈ orthoRadicalSubgroup α H := by
      rw [← QuotientGroup.eq]; simpa [hg_def, QuotientGroup.out_eq'] using hj₀
    exact hex j₀ (heqvX.symm.trans
      ((isLinearlyProjectiveEquiv_conjProjectiveRep_iff_mem_ortho H hσ₀ hirr_σ₀ x (g j₀)).mpr
        hmemK))

/-- **Abelian Clifford Restriction Theorem**: restricting a finite-dimensional irreducible
`α`-projective representation `ρ` of a finite abelian group `G` (over an algebraically closed field
`k` with `(Nat.card G : k) ≠ 0`) to any subgroup `H ≤ G` yields a uniform-multiplicity direct-sum
decomposition into `k_count` pairwise inequivalent `G`-conjugates of an irreducible `β`-constituent
`σ₀` (`β = α|_{H × H}`) satisfying `finrank k V = e * k_count * d_H`,
`k_count = [R_β : R_α ∩ H]`, and `e ^ 2 * k_count * [R_α : R_α ∩ H] = H.index`. -/
theorem exists_abelian_clifford_restriction
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G) (hchar : (Nat.card G : k) ≠ 0)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ) :
    let β : H → H → kˣ := fun x y ↦ α x y
    ∃ (e k_count d_H : ℕ) (W₀ : Submodule k V)
      (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀) (g : Fin k_count → G),
      let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
      0 < e ∧ 0 < k_count ∧ 0 < d_H ∧
        IsProjectiveRep σ₀ β ∧ IsIrreducibleProjectiveRep σ₀ ∧
        Module.finrank k W₀ = d_H ∧ d_H ^ 2 = (skewPairingRadical β).index ∧
        (∀ j₁ j₂ : Fin k_count, j₁ ≠ j₂ →
          ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
            (conjProjectiveRep α σ₀ (g j₂))) ∧
        IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
          (fun h : H ↦ LinearEquiv.piCongrRight fun p : Fin e × Fin k_count ↦
            conjProjectiveRep α σ₀ (g p.2) h) ∧
        Module.finrank k V = e * k_count * d_H ∧
        k_count = ((skewPairingRadical α).subgroupOf H).relIndex (skewPairingRadical β) ∧
        e ^ 2 * k_count * (skewPairingRadical α ⊓ H).relIndex (skewPairingRadical α) =
          H.index := by
  classical
  let β : H → H → kˣ := fun x y ↦ α x y; let B := twistedMonoidAlgebra k H β
  let ρH : H → V ≃ₗ[k] V := fun h ↦ ρ h; have hρH : IsProjectiveRep ρH β := hρ.comp H.subtype
  let _ := hρH.toTwistedModule
  have _ : IsScalarTower k B V := isScalarTower_toTwistedModule hρH
  have _ : SMulCommClass B k V := smulCommClass_toTwistedModule hρH
  have hcharH : (Nat.card H : k) ≠ 0 := by
    obtain ⟨m, hm⟩ := Subgroup.card_subgroup_dvd_card H
    intro h0; apply hchar; rw [hm, Nat.cast_mul, h0, zero_mul]
  have _ : IsSemisimpleRing B := TwistedMonoidAlgebra.isSemisimpleRing β hcharH
  have _ : IsSemisimpleModule B V := hρH.isSemisimpleModule_toTwistedModule hcharH
  have _ : Module.Finite k B := Module.Finite.of_basis (TwistedMonoidAlgebra.basis k H β)
  have _ : Module.Finite B V := Module.Finite.of_restrictScalars_finite k B V
  obtain ⟨m, T, eT, hT⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp B V
  have hm_pos : 0 < m := by
    by_contra hm0; have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0; subst hm_zero
    let _ := hirr.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (eT.injective (Subsingleton.elim _ _))
  let W₀_B : Submodule B V := T ⟨0, hm_pos⟩
  let W₀ : Submodule k V := (hρH.twistedSubmoduleOrderIso W₀_B).val
  have hW₀ : IsProjectiveSubmodule ρH W₀ := (hρH.twistedSubmoduleOrderIso W₀_B).property
  let σ₀ := projectiveSubrep hρH hW₀; have hσ₀ : IsProjectiveRep σ₀ β := hρH.subrep hW₀
  have hirr_σ₀ : IsIrreducibleProjectiveRep σ₀ :=
    isIrreducibleProjectiveRep_subrep_of_simpleSubmodule hρH W₀_B (hT ⟨0, hm_pos⟩)
  let _ : Module.Finite k W₀ :=
    Module.Finite.of_injective (W₀.subtype.restrictScalars k) Subtype.val_injective
  let d_H : ℕ := Module.finrank k W₀
  have hd_H_pos : 0 < d_H := let _ := hirr_σ₀.nontrivial; Module.finrank_pos
  have hd_H_sq : d_H ^ 2 = (skewPairingRadical β).index :=
    finrank_sq_eq_index_skewPairingRadical hσ₀ hirr_σ₀
  let K := orthoRadicalSubgroup α H; let k_count : ℕ := K.index
  have hk_pos : 0 < k_count := Subgroup.index_pos
  have hk_rel : k_count = ((skewPairingRadical α).subgroupOf H).relIndex (skewPairingRadical β) :=
    index_orthoRadicalSubgroup_eq_relIndex α H hchar
  let eK : Fin k_count ≃ (G ⧸ K) :=
    (Fin.castOrderIso (show k_count = Nat.card (G ⧸ K) from
      Subgroup.index_eq_card K)).toEquiv.trans (Finite.equivFin (G ⧸ K)).symm
  let g : Fin k_count → G := fun j ↦ Quotient.out (eK j)
  have hg_distinct : ∀ j₁ j₂ : Fin k_count, j₁ ≠ j₂ →
      ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
        (conjProjectiveRep α σ₀ (g j₂)) := fun j₁ j₂ hj heq ↦ by
    rw [isLinearlyProjectiveEquiv_conjProjectiveRep_iff_mem_ortho H hσ₀ hirr_σ₀,
      ← QuotientGroup.eq] at heq
    exact hj (eK.injective (by simpa [g, QuotientGroup.out_eq'] using heq))
  let e : ℕ := Module.finrank k (projectiveIntertwiningSubmodule σ₀ ρH)
  have he_pos : 0 < e := by
    have hsub_ne : (⟨W₀.subtype, mem_projectiveIntertwiningSubmodule.mpr <|
        isProjectiveIntertwining_iff.mpr fun h w ↦ by
          change ((σ₀ h w : W₀) : V) = ρH h (w : V); exact coe_projectiveSubrep_apply hρH hW₀ h w⟩ :
        projectiveIntertwiningSubmodule σ₀ ρH) ≠ 0 := fun h0 ↦ by
      let _ := hirr_σ₀.nontrivial; obtain ⟨w, hw⟩ := exists_ne (0 : W₀)
      exact hw (Subtype.ext (by simpa using LinearMap.congr_fun (congrArg Subtype.val h0) w))
    have : Nontrivial (projectiveIntertwiningSubmodule σ₀ ρH) := ⟨_, 0, hsub_ne⟩
    exact Module.finrank_pos
  have hmult_x (x : G) :
      Module.finrank k (projectiveIntertwiningSubmodule (conjProjectiveRep α σ₀ x) ρH) = e :=
    (conjIntertwiningEquiv hρ H σ₀ x).finrank_eq.symm
  let U : Submodule k V := ⨆ x : G, W₀.map (ρ x : V →ₗ[k] V)
  have hU_top : U = ⊤ := by
    have hU_inv : IsProjectiveSubmodule ρ U := by
      rw [isProjectiveSubmodule_iff]; intro y v hv
      have hy : (U.map (ρ y : V →ₗ[k] V)) ≤ U := by
        simp only [U, Submodule.map_iSup, iSup_le_iff]; intro x; rw [← Submodule.map_comp]
        refine le_trans ?_ (le_iSup (fun z : G ↦ W₀.map (ρ z : V →ₗ[k] V)) (y * x))
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨(α y x : k) • w, W₀.smul_mem _ hw, by simp [hρ.mul_apply y x w, map_smul]⟩
      exact hy (Submodule.mem_map.mpr ⟨v, hv, rfl⟩)
    have hU_ne : U ≠ ⊥ := fun hbot ↦ by
      have hW0_le : W₀ ≤ U := by
        simpa [hρ.map_one] using le_iSup (fun x : G ↦ W₀.map (ρ x : V →ₗ[k] V)) 1
      rw [hbot, le_bot_iff] at hW0_le
      let _ := hirr_σ₀.nontrivial; obtain ⟨w, hw⟩ := exists_ne (0 : W₀)
      exact hw (Subtype.ext ((Submodule.mem_bot k).mp (hW0_le ▸ w.property)))
    exact (hirr.eq_bot_or_eq_top hU_inv).resolve_left hU_ne
  let M₂ := Fin e × Fin k_count → W₀
  let ρ₂ : H → (M₂ ≃ₗ[k] M₂) := fun h ↦
    LinearEquiv.piCongrRight fun p : Fin e × Fin k_count ↦ conjProjectiveRep α σ₀ (g p.2) h
  have hρ₂ : IsProjectiveRep ρ₂ β :=
    IsProjectiveRep.pi fun p ↦ isProjectiveRep_conjProjectiveRep hσ₀ (g p.2)
  let _ := hρ₂.toTwistedModule
  have _ : IsScalarTower k B M₂ := isScalarTower_toTwistedModule hρ₂
  have _ : SMulCommClass B k M₂ := smulCommClass_toTwistedModule hρ₂
  have hS_equiv : ∀ (S : Submodule B B) [IsSimpleModule B S],
      Module.finrank k (S →ₗ[B] V) = Module.finrank k (S →ₗ[B] M₂) := fun S _ ↦
    finrank_idealHom_eq_of_orbit_span H hρ hW₀ hirr_σ₀ hU_top eK g (fun _ ↦ rfl)
      hg_distinct hmult_x hcharH S
  have _ : Module.Finite B M₂ := Module.Finite.of_restrictScalars_finite k B M₂
  obtain ⟨eB⟩ := nonempty_linearEquiv_of_finrank_linearMap_eq (k := k) (A := B) (M := V) (P := M₂)
    hS_equiv
  let eLin : V ≃ₗ[k] M₂ := eB.restrictScalars k
  have hequiv : IsLinearlyProjectiveEquiv ρH ρ₂ := by
    refine isLinearlyProjectiveEquiv_iff.mpr ⟨{ toLinearEquiv := eLin, map_apply' h v := ?_ }⟩
    simpa [eLin, hρH.toTwistedModule_smul, hρH.toAlgHom_of,
      hρ₂.toTwistedModule_smul, hρ₂.toAlgHom_of] using eB.map_smul (TwistedMonoidAlgebra.of h : B) v
  have hfin_V : Module.finrank k V = e * k_count * d_H := by
    rw [eLin.finrank_eq, Module.finrank_pi_fintype]; simp [d_H, mul_assoc]
  have hidx_eq : e ^ 2 * k_count * (skewPairingRadical α ⊓ H).relIndex (skewPairingRadical α) =
      H.index := by
    let Rα := skewPairingRadical α; let Rβ := skewPairingRadical β
    have hinf_eq : (Rα ⊓ H).relIndex H = (Rα.subgroupOf H).index := by
      rw [Subgroup.relIndex, Subgroup.inf_subgroupOf_right]
    have hsub_idx : (Rα.subgroupOf H).index = k_count * Rβ.index := by
      rw [hk_rel]; exact (Subgroup.relIndex_mul_index (subgroupOf_skewPairingRadical_le α H)).symm
    have hRα_idx : Rα.index = (e * k_count * d_H) ^ 2 := by
      rw [← hfin_V, finrank_sq_eq_index_skewPairingRadical hρ hirr]
    apply Nat.mul_left_cancel (Nat.mul_pos hk_pos (pow_pos hd_H_pos 2))
    calc (k_count * d_H ^ 2) * (e ^ 2 * k_count * (Rα ⊓ H).relIndex Rα)
        = (Rα ⊓ H).relIndex Rα * (e * k_count * d_H) ^ 2 := by ring
      _ = (Rα ⊓ H).index := by rw [← hRα_idx, Subgroup.relIndex_mul_index inf_le_left]
      _ = (Rα ⊓ H).relIndex H * H.index := (Subgroup.relIndex_mul_index inf_le_right).symm
      _ = (k_count * d_H ^ 2) * H.index := by rw [hinf_eq, hsub_idx, hd_H_sq]
  exact ⟨e, k_count, d_H, W₀, hW₀, g, he_pos, hk_pos, hd_H_pos, hσ₀, hirr_σ₀, rfl, hd_H_sq,
    hg_distinct, hequiv, hfin_V, hk_rel, hidx_eq⟩

end RestrictionDecomp

section IndexSpecializations

private theorem isLinearlyProjectiveEquiv_pi_congrIndex
    {k G W₀ : Type*} [CommSemiring k] [AddCommMonoid W₀] [Module k W₀]
    {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (σ : ι₂ → G → W₀ ≃ₗ[k] W₀) :
    IsLinearlyProjectiveEquiv
      (fun g ↦ LinearEquiv.piCongrRight fun i : ι₁ ↦ σ (e i) g)
      (fun g ↦ LinearEquiv.piCongrRight fun j : ι₂ ↦ σ j g) :=
  isLinearlyProjectiveEquiv_iff.mpr ⟨{
    toLinearEquiv := {
      toFun := fun f j ↦ f (e.symm j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun f i ↦ f (e i), left_inv := fun _ ↦ funext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp },
    map_apply' g f := funext fun j ↦ by
      change (σ (e (e.symm j)) g) (f (e.symm j)) = (σ j g) (f (e.symm j)); simp }⟩

private theorem isLinearlyProjectiveEquiv_pi_fin_one_prod
    {k G W₀ : Type*} [CommSemiring k] [AddCommMonoid W₀] [Module k W₀]
    {m : ℕ} (σ : Fin m → G → W₀ ≃ₗ[k] W₀) :
    IsLinearlyProjectiveEquiv
      (fun g ↦ LinearEquiv.piCongrRight fun p : Fin 1 × Fin m ↦ σ p.2 g)
      (fun g ↦ LinearEquiv.piCongrRight fun j : Fin m ↦ σ j g) :=
  isLinearlyProjectiveEquiv_pi_congrIndex ⟨Prod.snd, fun j ↦ (0, j),
    fun ⟨i, _⟩ ↦ Prod.ext (Fin.eq_zero i).symm rfl, fun _ ↦ rfl⟩ σ

private theorem isLinearlyProjectiveEquiv_pi_fin_prod_one
    {k G W₀ : Type*} [CommSemiring k] [AddCommMonoid W₀] [Module k W₀]
    {m : ℕ} (σ : Fin m → G → W₀ ≃ₗ[k] W₀) :
    IsLinearlyProjectiveEquiv
      (fun g ↦ LinearEquiv.piCongrRight fun p : Fin m × Fin 1 ↦ σ p.1 g)
      (fun g ↦ LinearEquiv.piCongrRight fun i : Fin m ↦ σ i g) :=
  isLinearlyProjectiveEquiv_pi_congrIndex ⟨Prod.fst, fun i ↦ (i, 0),
    fun ⟨_, j⟩ ↦ Prod.ext rfl (Fin.eq_zero j).symm, fun _ ↦ rfl⟩ σ

private theorem isLinearlyProjectiveEquiv_pi_fin_one_const
    {k G W₀ : Type*} [CommSemiring k] [AddCommMonoid W₀] [Module k W₀]
    (σ : Fin 1 → G → W₀ ≃ₗ[k] W₀) :
    IsLinearlyProjectiveEquiv
      (fun g ↦ LinearEquiv.piCongrRight fun p : Fin 1 × Fin 1 ↦ σ p.2 g) (σ 0) :=
  isLinearlyProjectiveEquiv_iff.mpr ⟨{
    toLinearEquiv := {
      toFun := fun f ↦ f (0, 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun w _ ↦ w,
      left_inv := fun _ ↦ funext fun ⟨i, j⟩ ↦ by rw [Fin.eq_zero i, Fin.eq_zero j],
      right_inv := fun _ ↦ rfl },
    map_apply' g f := by change (σ (0 : Fin 1) g) (f (0, 0)) = σ 0 g (f (0, 0)); rfl }⟩

private theorem isLinearlyProjectiveEquiv_pi_cast
    {k G₁ G₂ W₀ : Type*} [CommSemiring k] [AddCommMonoid W₀] [Module k W₀]
    {m n : ℕ} (h : m = n) (g : Fin m → G₁) (σ : G₁ → G₂ → W₀ ≃ₗ[k] W₀) :
    IsLinearlyProjectiveEquiv
      (fun x ↦ LinearEquiv.piCongrRight fun j : Fin m ↦ σ (g j) x)
      (fun x ↦ LinearEquiv.piCongrRight fun j : Fin n ↦ σ (g (j.cast h.symm)) x) :=
  isLinearlyProjectiveEquiv_iff.mpr ⟨{
    toLinearEquiv := {
      toFun := fun f j ↦ f (j.cast h.symm), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun f j ↦ f (j.cast h),
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
    map_apply' _ _ := rfl }⟩

/-- **Abelian restriction irreducibility criterion**: restricting an irreducible `α`-projective
representation `ρ` of a finite abelian group `G` (over an algebraically closed field `k` with
`(Nat.card G : k) ≠ 0`) to a subgroup `H ≤ G` remains irreducible if and only if
`(skewPairingRadical α).index = (skewPairingRadical (fun x y : H ↦ α x y)).index`. -/
theorem abelian_restriction_isIrreducible_iff
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G) (hchar : (Nat.card G : k) ≠ 0)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ) :
    IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) ↔
      (skewPairingRadical α).index = (skewPairingRadical (fun x y : H ↦ α x y)).index := by
  constructor
  · intro hirrH
    exact (finrank_sq_eq_index_skewPairingRadical hρ hirr).symm.trans
      (finrank_sq_eq_index_skewPairingRadical (hρ.comp H.subtype) hirrH)
  · intro hidx
    obtain ⟨e, k_count, d_H, W₀, hW₀, g, _, _, hd_pos, _, hirr_σ₀, _, hd_sq,
        _, hequiv, hfin_V, _, _⟩ := exists_abelian_clifford_restriction H hchar hρ hirr
    have hsq : (e * k_count * d_H) ^ 2 = d_H ^ 2 := by
      rw [← hfin_V, finrank_sq_eq_index_skewPairingRadical hρ hirr, hidx, hd_sq]
    obtain ⟨rfl, rfl⟩ := mul_eq_one.mp (Nat.eq_of_mul_eq_mul_right hd_pos
      (by simpa [one_mul] using Nat.pow_left_injective (by decide : 2 ≠ 0) hsq))
    exact (hequiv.trans (isLinearlyProjectiveEquiv_pi_fin_one_const
      (fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀)
        (g j)))).isIrreducibleProjectiveRep_iff.mpr
      ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g 0)).mpr hirr_σ₀)

/-- **Prime-index abelian Clifford dichotomy**: if `Nat.Prime H.index`, then restricting a
finite-dimensional irreducible `α`-projective representation of `G` to `H` either stays
irreducible (with matching radical indices) or splits with multiplicity `1` into `H.index`
pairwise inequivalent irreducible `α|_{H × H}`-constituents of dimension
`d_H = finrank k V / H.index`. -/
theorem abelian_restriction_of_prime_index
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G) (hchar : (Nat.card G : k) ≠ 0)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ)
    (hp : Nat.Prime H.index) :
    (IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) ∧
      (skewPairingRadical α).index = (skewPairingRadical (fun x y : H ↦ α x y)).index) ∨
    (∃ (d_H : ℕ) (W₀ : Submodule k V) (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀)
      (g : Fin H.index → G),
      let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
      0 < d_H ∧ IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧ IsIrreducibleProjectiveRep σ₀ ∧
        Module.finrank k W₀ = d_H ∧ d_H ^ 2 = (skewPairingRadical (fun x y : H ↦ α x y)).index ∧
        Module.finrank k V = H.index * d_H ∧
        (∀ j₁ j₂ : Fin H.index, j₁ ≠ j₂ →
          ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
            (conjProjectiveRep α σ₀ (g j₂))) ∧
        IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
          (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin H.index ↦
            conjProjectiveRep α σ₀ (g j) h)) := by
  obtain ⟨e, k_count, d_H, W₀, hW₀, g, _, _, hd_pos, hσ₀, hirr_σ₀, hdimW, hd_sq,
      hg_dist, hequiv, hfin_V, _, hidx_eq⟩ := exists_abelian_clifford_restriction H hchar hρ hirr
  have he_dvd : e ^ 2 ∣ H.index :=
    ⟨k_count * (skewPairingRadical α ⊓ H).relIndex (skewPairingRadical α),
      by simpa [mul_assoc] using hidx_eq.symm⟩
  have he_eq_one : e = 1 := by
    rcases hp.eq_one_or_self_of_dvd e (dvd_trans (dvd_pow_self e (by decide : 2 ≠ 0)) he_dvd)
      with h1 | rfl
    · exact h1
    · exfalso; have hgt : H.index < H.index ^ 2 := by
        rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt
      have hle : H.index ^ 2 ≤ H.index := Nat.le_of_dvd hp.pos he_dvd; omega
  subst he_eq_one
  have hk_dvd : k_count ∣ H.index :=
    ⟨(skewPairingRadical α ⊓ H).relIndex (skewPairingRadical α), by simpa using hidx_eq.symm⟩
  rcases hp.eq_one_or_self_of_dvd k_count hk_dvd with rfl | rfl
  · left
    have hirrH : IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) :=
      (hequiv.trans (isLinearlyProjectiveEquiv_pi_fin_one_const
        (fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀)
          (g j)))).isIrreducibleProjectiveRep_iff.mpr
        ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g 0)).mpr hirr_σ₀)
    exact ⟨hirrH, (abelian_restriction_isIrreducible_iff H hchar hρ hirr).mp hirrH⟩
  · right; refine ⟨d_H, W₀, hW₀, g, hd_pos, hσ₀, hirr_σ₀, hdimW, hd_sq, ?_, hg_dist, ?_⟩
    · simpa [one_mul] using hfin_V
    · exact hequiv.trans (isLinearlyProjectiveEquiv_pi_fin_one_prod
        (fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g j)))

/-- **Prime-square-index abelian Clifford trichotomy**: if `H.index = p ^ 2` with `Nat.Prime p`,
restricting a finite-dimensional irreducible `α`-projective representation of `G` to `H` falls
into exactly one of three regimes for an irreducible `α|_{H × H}`-constituent `σ₀` of dimension
`d_H`: irreducible (`finrank k V = d_H`), multiplicity-`1` splitting (`finrank k V = p ^ 2 * d_H`),
or intermediate dimension (`finrank k V = p * d_H`, either `p` copies of `σ₀` when `R_α ≤ H` or
`p` distinct conjugates when `¬ R_α ≤ H`). -/
theorem abelian_restriction_of_prime_sq_index
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    {α : G → G → kˣ} [IsFactorSet α] (H : Subgroup G) (hchar : (Nat.card G : k) ≠ 0)
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : G → V ≃ₗ[k] V} (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ)
    {p : ℕ} (hp : Nat.Prime p) (hidx : H.index = p ^ 2) :
    ∃ (d_H : ℕ) (W₀ : Submodule k V) (hW₀ : IsProjectiveSubmodule (fun h : H ↦ ρ h) W₀),
      let σ₀ := projectiveSubrep (hρ.comp H.subtype) hW₀
      0 < d_H ∧ IsProjectiveRep σ₀ (fun x y : H ↦ α x y) ∧ IsIrreducibleProjectiveRep σ₀ ∧
        Module.finrank k W₀ = d_H ∧ d_H ^ 2 = (skewPairingRadical (fun x y : H ↦ α x y)).index ∧
        ((IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) ∧ Module.finrank k V = d_H ∧
            (skewPairingRadical α).index = (skewPairingRadical (fun x y : H ↦ α x y)).index) ∨
          (Module.finrank k V = p ^ 2 * d_H ∧ ∃ g : Fin (p ^ 2) → G,
            (∀ j₁ j₂ : Fin (p ^ 2), j₁ ≠ j₂ →
              ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
                (conjProjectiveRep α σ₀ (g j₂))) ∧
            IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
              (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin (p ^ 2) ↦
                conjProjectiveRep α σ₀ (g j) h)) ∨
          (Module.finrank k V = p * d_H ∧
            ((skewPairingRadical α ≤ H ∧
              IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin p ↦ σ₀ h)) ∨
            (¬ skewPairingRadical α ≤ H ∧ ∃ g : Fin p → G,
              (∀ j₁ j₂ : Fin p, j₁ ≠ j₂ →
                ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α σ₀ (g j₁))
                  (conjProjectiveRep α σ₀ (g j₂))) ∧
              IsLinearlyProjectiveEquiv (fun h : H ↦ ρ h)
                (fun h : H ↦ LinearEquiv.piCongrRight fun j : Fin p ↦
                  conjProjectiveRep α σ₀ (g j) h))))) := by
  obtain ⟨e, k_count, d_H, W₀, hW₀, g, _, _, hd_pos, hσ₀, hirr_σ₀, hdimW, hd_sq,
      hg_dist, hequiv, hfin_V, hk_rel, hidx_eq⟩ :=
    exists_abelian_clifford_restriction H hchar hρ hirr
  let r := (skewPairingRadical α ⊓ H).relIndex (skewPairingRadical α)
  have hr_eq : e ^ 2 * k_count * r = p ^ 2 := hidx_eq.trans hidx
  have hr_one_iff : r = 1 ↔ skewPairingRadical α ≤ H := by
    rw [Subgroup.relIndex_eq_one]; exact ⟨fun h ↦ h.trans inf_le_right, fun h ↦ le_inf le_rfl h⟩
  refine ⟨d_H, W₀, hW₀, hd_pos, hσ₀, hirr_σ₀, hdimW, hd_sq, ?_⟩
  have he_dvd : e ∣ p :=
    (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
      ⟨k_count * r, by simpa [mul_assoc] using hr_eq.symm⟩
  rcases hp.eq_one_or_self_of_dvd e he_dvd with he1 | hep
  · subst he1; have hkr : k_count * r = p ^ 2 := by simpa using hr_eq
    rcases (Nat.dvd_prime_pow hp).mp ⟨r, hkr.symm⟩ with ⟨t, _, hk_pow⟩
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht_cases with rfl | rfl | rfl
    · simp only [pow_zero] at hk_pow
      let g' : Fin 1 → G := fun j ↦ g (j.cast hk_pow.symm)
      have heq1 : IsLinearlyProjectiveEquiv
          (fun h : H ↦ LinearEquiv.piCongrRight fun q : Fin 1 × Fin k_count ↦
            conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g q.2) h)
          (fun h : H ↦ LinearEquiv.piCongrRight fun q : Fin 1 × Fin 1 ↦
            conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g' q.2) h) :=
        isLinearlyProjectiveEquiv_iff.mpr ⟨{
          toLinearEquiv := {
            toFun := fun f q ↦ f (q.1, q.2.cast hk_pow.symm), map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl, invFun := fun f q ↦ f (q.1, q.2.cast hk_pow),
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
          map_apply' _ _ := rfl }⟩
      have hirrH : IsIrreducibleProjectiveRep (fun h : H ↦ ρ h) :=
        (hequiv.trans (heq1.trans (isLinearlyProjectiveEquiv_pi_fin_one_const
          (fun j ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀)
            (g' j))))).isIrreducibleProjectiveRep_iff.mpr
          ((isIrreducibleProjectiveRep_conjProjectiveRep_iff α _ (g' 0)).mpr hirr_σ₀)
      left; rw [hk_pow, one_mul, one_mul] at hfin_V
      exact ⟨hirrH, hfin_V, (abelian_restriction_isIrreducible_iff H hchar hρ hirr).mp hirrH⟩
    · simp only [pow_one] at hk_pow
      have hr_val : r = p := by apply Nat.mul_left_cancel hp.pos; simpa [sq, hk_pow] using hkr
      have hnot_le : ¬ skewPairingRadical α ≤ H := by
        rw [← hr_one_iff, hr_val]; exact hp.ne_one
      let g' : Fin p → G := fun j ↦ g (j.cast hk_pow.symm)
      right; right; rw [hk_pow, one_mul] at hfin_V
      refine ⟨hfin_V, Or.inr ⟨hnot_le, g', fun j₁ j₂ hne ↦ hg_dist _ _
        (fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq))), ?_⟩⟩
      exact hequiv.trans ((isLinearlyProjectiveEquiv_pi_fin_one_prod _).trans
        (isLinearlyProjectiveEquiv_pi_cast hk_pow g
          (fun x h ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) x h)))
    · let g' : Fin (p ^ 2) → G := fun j ↦ g (j.cast hk_pow.symm)
      right; left; rw [hk_pow, one_mul] at hfin_V
      refine ⟨hfin_V, g', fun j₁ j₂ hne ↦ hg_dist _ _
        (fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq))), ?_⟩
      exact hequiv.trans ((isLinearlyProjectiveEquiv_pi_fin_one_prod _).trans
        (isLinearlyProjectiveEquiv_pi_cast hk_pow g
          (fun x h ↦ conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) x h)))
  · rcases hep with rfl
    have hkr_one : k_count * r = 1 := by
      apply Nat.mul_left_cancel (pow_pos hp.pos 2); simpa [mul_assoc] using hr_eq
    obtain ⟨hk1, hr1⟩ := mul_eq_one.mp hkr_one
    have hle : skewPairingRadical α ≤ H := hr_one_iff.mp hr1
    have hK_top : orthoRadicalSubgroup α H = ⊤ := by
      rw [← Subgroup.index_eq_one, index_orthoRadicalSubgroup_eq_relIndex α H hchar, ← hk_rel, hk1]
    let g0 : G := g ⟨0, by omega⟩
    have heqv_g0 : IsLinearlyProjectiveEquiv
        (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) g0)
        (projectiveSubrep (hρ.comp H.subtype) hW₀) := by
      conv_rhs => rw [← conjProjectiveRep_one (α := α) (projectiveSubrep (hρ.comp H.subtype) hW₀)]
      rw [isLinearlyProjectiveEquiv_conjProjectiveRep_iff_mem_ortho H hσ₀ hirr_σ₀, hK_top]
      exact Subgroup.mem_top _
    obtain ⟨eqv0⟩ := isLinearlyProjectiveEquiv_iff.mp heqv_g0
    have _ : Subsingleton (Fin k_count) := hk1 ▸ (inferInstance : Subsingleton (Fin 1))
    have hcast : IsLinearlyProjectiveEquiv
        (fun h : H ↦ LinearEquiv.piCongrRight fun q : Fin e × Fin k_count ↦
          conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) (g q.2) h)
        (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin e × Fin 1 ↦
          conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) g0 h) :=
      isLinearlyProjectiveEquiv_iff.mpr ⟨{
        toLinearEquiv := {
          toFun := fun f q ↦ f (q.1, q.2.cast hk1.symm), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl, invFun := fun f q ↦ f (q.1, q.2.cast hk1),
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
        map_apply' h f := funext fun q ↦ by
          simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
            LinearEquiv.piCongrRight_apply]
          dsimp only [g0]
          exact congrArg (fun j ↦ (conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀)
            (g j) h) (f (q.1, q.2.cast hk1.symm))) (Subsingleton.elim _ _) }⟩
    have hstep : IsLinearlyProjectiveEquiv
        (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin e ↦
          conjProjectiveRep α (projectiveSubrep (hρ.comp H.subtype) hW₀) g0 h)
        (fun h : H ↦ LinearEquiv.piCongrRight fun _ : Fin e ↦
          projectiveSubrep (hρ.comp H.subtype) hW₀ h) :=
      isLinearlyProjectiveEquiv_iff.mpr ⟨{
        toLinearEquiv := LinearEquiv.piCongrRight fun _ ↦ eqv0.toLinearEquiv
        map_apply' h f := funext fun i ↦ eqv0.map_apply h (f i) }⟩
    right; right; rw [hk1, mul_one] at hfin_V
    exact ⟨hfin_V, Or.inl ⟨hle, hequiv.trans (hcast.trans
      ((isLinearlyProjectiveEquiv_pi_fin_prod_one _).trans hstep))⟩⟩

end IndexSpecializations

end AbelianClifford

/-! ### 4. Domain-Authentic `[Nontrivial]` Witnesses over `ℂ` -/

section Witnesses

open scoped TensorProduct

private theorem kleinFour_card : Nat.card KleinFour = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

private theorem kleinFirstSubgroup_card : Nat.card kleinFirstSubgroup = 2 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_kleinFirstSubgroup),
    Nat.card_eq_fintype_card]; decide

private theorem kleinFirstSubgroup_index : kleinFirstSubgroup.index = 2 := by
  have hmul := kleinFirstSubgroup.card_mul_index
  rw [kleinFirstSubgroup_card, kleinFour_card] at hmul; omega

/-- **Witness 1 (`KleinFour` Pauli degree, simplicity, and index-`2` Clifford splitting)**:
over `ℂ`,
`kleinPauliRep ℂ` realizes `kleinFourCocycle ℂ` with `finrank ℂ (ℂ × ℂ) = 2`,
`2 ^ 2 = (skewPairingRadical (kleinFourCocycle ℂ)).index`, a single simple module class in
`ℂ_α[KleinFour]`, and its index-`2` restriction to `kleinFirstSubgroup` is reducible and splits
into two inequivalent `1`-dimensional representations. -/
theorem exists_nontrivial_kleinPauli_finiteAbelian_complex :
    Nontrivial (ℂ × ℂ) ∧ Module.finrank ℂ (ℂ × ℂ) = 2 ∧
      Module.finrank ℂ (ℂ × ℂ) ^ 2 = (skewPairingRadical (kleinFourCocycle ℂ)).index ∧
      Subsingleton (SimpleSubmoduleClasses
        (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))
        (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))) ∧
      kleinFirstSubgroup.index = 2 ∧
      ¬ IsIrreducibleProjectiveRep (fun h : kleinFirstSubgroup ↦ kleinPauliRep ℂ h) ∧
      ∃ (d_H : ℕ) (W₀ : Submodule ℂ (ℂ × ℂ))
        (hW₀ : IsProjectiveSubmodule (fun h : kleinFirstSubgroup ↦ kleinPauliRep ℂ h) W₀)
        (g : Fin 2 → KleinFour),
        let σ₀ := projectiveSubrep ((isProjectiveRep_kleinPauliRep ℂ).comp
          kleinFirstSubgroup.subtype) hW₀
        d_H = 1 ∧ Module.finrank ℂ W₀ = d_H ∧
          (∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ →
            ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep (kleinFourCocycle ℂ) σ₀ (g j₁))
              (conjProjectiveRep (kleinFourCocycle ℂ) σ₀ (g j₂))) ∧
          IsLinearlyProjectiveEquiv (fun h : kleinFirstSubgroup ↦ kleinPauliRep ℂ h)
            (fun h : kleinFirstSubgroup ↦ LinearEquiv.piCongrRight fun j : Fin 2 ↦
              conjProjectiveRep (kleinFourCocycle ℂ) σ₀ (g j) h) := by
  have hirr := isIrreducibleProjectiveRep_kleinPauliRep (by simp : ringChar ℂ ≠ 2)
  have hchar : (Nat.card KleinFour : ℂ) ≠ 0 := by rw [kleinFour_card]; norm_num
  have hrad : skewPairingRadical (kleinFourCocycle ℂ) = ⊥ :=
    skewPairingRadical_kleinFourCocycle (by simp : ringChar ℂ ≠ 2)
  have hrad_sub :
      skewPairingRadical (fun x y : kleinFirstSubgroup ↦ kleinFourCocycle ℂ x y) = ⊤ := by
    ext ⟨x, hx⟩; rw [mem_skewPairingRadical]
    refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ ⟨y, hy⟩ ↦ ?_⟩
    simp only [skewPairing_def, kleinFourCocycle_def]
    rw [mem_kleinFirstSubgroup.mp hx, mem_kleinFirstSubgroup.mp hy]; simp
  have hnot_irr : ¬ IsIrreducibleProjectiveRep
      (fun h : kleinFirstSubgroup ↦ kleinPauliRep ℂ h) := by
    rw [abelian_restriction_isIrreducible_iff kleinFirstSubgroup hchar
      (isProjectiveRep_kleinPauliRep ℂ) hirr, hrad, hrad_sub, Subgroup.index_bot,
      Subgroup.index_top, kleinFour_card]
    decide
  rcases abelian_restriction_of_prime_index kleinFirstSubgroup hchar
      (isProjectiveRep_kleinPauliRep ℂ) hirr (kleinFirstSubgroup_index.symm ▸ Nat.prime_two) with
    ⟨hbad, _⟩ | ⟨d_H, W₀, hW₀, g, _, _, _, hdimW, _, hfin, hg_dist, heqv⟩
  · exact (hnot_irr hbad).elim
  · let g' : Fin 2 → KleinFour := fun j ↦ g (j.cast kleinFirstSubgroup_index.symm)
    have hfin2 : Module.finrank ℂ (ℂ × ℂ) = 2 := by simp
    have hd1 : d_H = 1 := by rw [hfin2, kleinFirstSubgroup_index] at hfin; omega
    refine ⟨inferInstance, hfin2,
      finrank_sq_eq_index_skewPairingRadical (isProjectiveRep_kleinPauliRep ℂ) hirr,
      (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff (kleinFourCocycle ℂ) hchar).mpr
        hrad, kleinFirstSubgroup_index, hnot_irr, d_H, W₀, hW₀, g', hd1, hdimW,
      fun j₁ j₂ hne ↦ hg_dist _ _ (fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq))),
      heqv.trans (isLinearlyProjectiveEquiv_pi_cast kleinFirstSubgroup_index g (fun x h ↦
        conjProjectiveRep (kleinFourCocycle ℂ) (projectiveSubrep
          ((isProjectiveRep_kleinPauliRep ℂ).comp kleinFirstSubgroup.subtype) hW₀) x h))⟩

/-- **Witness 2 (Prime and prime-square Clifford restriction regimes over `ℂ`)**:
exhibits all prime-index (`KleinFour × {1}`) and prime-square-index (`{1} × ZMod 2`,
`kleinFirstSubgroup × {1}`, and `kleinFirstSubgroup × kleinFirstSubgroup` on the outer tensor
square of `kleinPauliRep ℂ`) regimes. -/
theorem exists_nontrivial_abelian_clifford_prime_sq_branches_complex :
    let G₁ := KleinFour × Multiplicative (ZMod 2)
    let fst₁ := MonoidHom.fst KleinFour (Multiplicative (ZMod 2))
    let α₁ : G₁ → G₁ → ℂˣ := fun p q ↦ kleinFourCocycle ℂ (fst₁ p) (fst₁ q)
    let _ : IsFactorSet α₁ := IsFactorSet.comp fst₁ (kleinFourCocycle ℂ)
    let ρ₁ : G₁ → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) := fun p ↦ kleinPauliRep ℂ (fst₁ p)
    let H₀ : Subgroup G₁ := Subgroup.prod ⊤ ⊥; let H_mul : Subgroup G₁ := Subgroup.prod ⊥ ⊤
    let H_split : Subgroup G₁ := Subgroup.prod kleinFirstSubgroup ⊥
    let G₂ := KleinFour × KleinFour
    let α₂ := outerTensorFactorSet (kleinFourCocycle ℂ) (kleinFourCocycle ℂ)
    let ρ₂ := outerTensorProjectiveRep (kleinPauliRep ℂ) (kleinPauliRep ℂ)
    let H_four : Subgroup G₂ := Subgroup.prod kleinFirstSubgroup kleinFirstSubgroup
    IsProjectiveRep ρ₁ α₁ ∧ IsIrreducibleProjectiveRep ρ₁ ∧
      H₀.index = 2 ∧ IsIrreducibleProjectiveRep (fun h : H₀ ↦ ρ₁ h) ∧
      H_mul.index = 2 ^ 2 ∧ skewPairingRadical α₁ ≤ H_mul ∧
      Module.finrank ℂ (ℂ × ℂ) = 2 * 1 ∧
      IsLinearlyProjectiveEquiv (fun h : H_mul ↦ ρ₁ h)
        (fun _ : H_mul ↦ LinearEquiv.piCongrRight fun _ : Fin 2 ↦ LinearEquiv.refl ℂ ℂ) ∧
      H_split.index = 2 ^ 2 ∧ ¬ skewPairingRadical α₁ ≤ H_split ∧
      (∃ (W₀ : Submodule ℂ (ℂ × ℂ))
        (hW₀ : IsProjectiveSubmodule (fun h : H_split ↦ ρ₁ h) W₀) (g : Fin 2 → G₁),
        let σ₀ := projectiveSubrep
          (((isProjectiveRep_kleinPauliRep ℂ).comp fst₁).comp H_split.subtype) hW₀
        Module.finrank ℂ W₀ = 1 ∧
          (∀ j₁ j₂ : Fin 2, j₁ ≠ j₂ →
            ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α₁ σ₀ (g j₁))
              (conjProjectiveRep α₁ σ₀ (g j₂))) ∧
          IsLinearlyProjectiveEquiv (fun h : H_split ↦ ρ₁ h)
            (fun h : H_split ↦ LinearEquiv.piCongrRight fun j : Fin 2 ↦
              conjProjectiveRep α₁ σ₀ (g j) h)) ∧
      IsProjectiveRep ρ₂ α₂ ∧ IsIrreducibleProjectiveRep ρ₂ ∧
      H_four.index = 2 ^ 2 ∧ Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) = 2 ^ 2 * 1 ∧
      (∃ (W₀ : Submodule ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)))
        (hW₀ : IsProjectiveSubmodule (fun h : H_four ↦ ρ₂ h) W₀) (g : Fin (2 ^ 2) → G₂),
        let σ₀ := projectiveSubrep (((isProjectiveRep_kleinPauliRep ℂ).outerTensor
          (isProjectiveRep_kleinPauliRep ℂ)).comp H_four.subtype) hW₀
        Module.finrank ℂ W₀ = 1 ∧
          (∀ j₁ j₂ : Fin (2 ^ 2), j₁ ≠ j₂ →
            ¬ IsLinearlyProjectiveEquiv (conjProjectiveRep α₂ σ₀ (g j₁))
              (conjProjectiveRep α₂ σ₀ (g j₂))) ∧
          IsLinearlyProjectiveEquiv (fun h : H_four ↦ ρ₂ h)
            (fun h : H_four ↦ LinearEquiv.piCongrRight fun j : Fin (2 ^ 2) ↦
              conjProjectiveRep α₂ σ₀ (g j) h)) := by
  let G₁ := KleinFour × Multiplicative (ZMod 2)
  let fst₁ := MonoidHom.fst KleinFour (Multiplicative (ZMod 2))
  let α₁ : G₁ → G₁ → ℂˣ := fun p q ↦ kleinFourCocycle ℂ (fst₁ p) (fst₁ q)
  let _ : IsFactorSet α₁ := IsFactorSet.comp fst₁ (kleinFourCocycle ℂ)
  let ρ₁ : G₁ → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) := fun p ↦ kleinPauliRep ℂ (fst₁ p)
  let H₀ : Subgroup G₁ := Subgroup.prod ⊤ ⊥; let H_mul : Subgroup G₁ := Subgroup.prod ⊥ ⊤
  let H_split : Subgroup G₁ := Subgroup.prod kleinFirstSubgroup ⊥
  have hρ₁ : IsProjectiveRep ρ₁ α₁ := (isProjectiveRep_kleinPauliRep ℂ).comp fst₁
  have hirr_klein := isIrreducibleProjectiveRep_kleinPauliRep (by simp : ringChar ℂ ≠ 2)
  have hirr₁ : IsIrreducibleProjectiveRep ρ₁ :=
    (isIrreducibleProjectiveRep_comp_iff fst₁ Prod.fst_surjective _).mpr hirr_klein
  have hcardZ2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hchar₁ : (Nat.card G₁ : ℂ) ≠ 0 := by rw [Nat.card_prod, kleinFour_card, hcardZ2]; norm_num
  have hrad_klein : skewPairingRadical (kleinFourCocycle ℂ) = ⊥ :=
    skewPairingRadical_kleinFourCocycle (by simp : ringChar ℂ ≠ 2)
  have hrad₁ : skewPairingRadical α₁ = H_mul := by
    ext ⟨x, z⟩; rw [mem_skewPairingRadical]
    refine ⟨fun h ↦ ⟨?_, trivial⟩, fun hx ⟨y, w⟩ ↦ ?_⟩
    · have hx' : x ∈ skewPairingRadical (kleinFourCocycle ℂ) := by
        rw [mem_skewPairingRadical]; intro y; simpa [skewPairing_def, α₁, fst₁] using h (y, 1)
      rwa [hrad_klein, Subgroup.mem_bot] at hx'
    · have hx1 : x = 1 := Subgroup.mem_bot.mp hx.1
      rw [hx1]; change skewPairing α₁ (y, w) (1, z) = 1; rw [skewPairing_def]
      simp [α₁, fst₁, (inferInstance : IsFactorSet (kleinFourCocycle ℂ)).one_left,
        (inferInstance : IsFactorSet (kleinFourCocycle ℂ)).one_right]
  have hidx_split : H_split.index = 2 ^ 2 := by
    rw [Subgroup.index_prod, kleinFirstSubgroup_index, Subgroup.index_bot, hcardZ2]; norm_num
  have hnot_le_split : ¬ skewPairingRadical α₁ ≤ H_split := fun hle ↦ by
    rw [hrad₁] at hle
    have hmem : ((1 : KleinFour), Multiplicative.ofAdd (1 : ZMod 2)) ∈ H_split :=
      hle (x := ((1 : KleinFour), Multiplicative.ofAdd (1 : ZMod 2)))
        ⟨Subgroup.mem_bot.mpr rfl, trivial⟩
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (Subgroup.mem_bot.mp hmem.2)
  have hfin2 : Module.finrank ℂ (ℂ × ℂ) = 2 * 1 := by simp
  let G₂ := KleinFour × KleinFour
  let α₂ := outerTensorFactorSet (kleinFourCocycle ℂ) (kleinFourCocycle ℂ)
  let ρ₂ := outerTensorProjectiveRep (kleinPauliRep ℂ) (kleinPauliRep ℂ)
  let H_four : Subgroup G₂ := Subgroup.prod kleinFirstSubgroup kleinFirstSubgroup
  have hρ₂ : IsProjectiveRep ρ₂ α₂ :=
    (isProjectiveRep_kleinPauliRep ℂ).outerTensor (isProjectiveRep_kleinPauliRep ℂ)
  have hirr₂ : IsIrreducibleProjectiveRep ρ₂ :=
    isIrreducibleProjectiveRep_outerTensorProjectiveRep
      (isProjectiveRep_kleinPauliRep ℂ) (isProjectiveRep_kleinPauliRep ℂ) hirr_klein hirr_klein
  have hchar₂ : (Nat.card G₂ : ℂ) ≠ 0 := by rw [Nat.card_prod, kleinFour_card]; norm_num
  have hidx_four : H_four.index = 2 ^ 2 := by
    rw [Subgroup.index_prod, kleinFirstSubgroup_index]; norm_num
  have hfin4 : Module.finrank ℂ ((ℂ × ℂ) ⊗[ℂ] (ℂ × ℂ)) = 2 ^ 2 * 1 := by
    simp [Module.finrank_tensorProduct]
  refine ⟨hρ₁, hirr₁,
    by rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, hcardZ2, one_mul],
    (isIrreducibleProjectiveRep_comp_iff (fst₁.comp H₀.subtype)
      (fun x ↦ ⟨⟨(x, 1), trivial, rfl⟩, rfl⟩) (kleinPauliRep ℂ)).mpr hirr_klein,
    by rw [Subgroup.index_prod, Subgroup.index_bot, Subgroup.index_top, kleinFour_card]; norm_num,
    hrad₁.le, hfin2, isLinearlyProjectiveEquiv_iff.mpr ⟨{
      toLinearEquiv :=
        { toFun p i := if i = 0 then p.1 else p.2,
          map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl,
          map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl,
          invFun f := (f 0, f 1), left_inv _ := rfl,
          right_inv f := funext fun i ↦ by fin_cases i <;> rfl },
      map_apply' h p := by have hp1 : h.val.1 = 1 := h.property.1; ext i; simp [hp1] }⟩,
    hidx_split, hnot_le_split, ?_, hρ₂, hirr₂, hidx_four, hfin4, ?_⟩
  · obtain ⟨d_H, W₀, hW₀, _, _, _, hdimW, hd_sq, hcases⟩ :=
      abelian_restriction_of_prime_sq_index H_split hchar₁ hρ₁ hirr₁ Nat.prime_two hidx_split
    have hrad_split : skewPairingRadical (fun x y : H_split ↦ α₁ x y) = ⊤ := by
      ext ⟨⟨x, z⟩, hx, _⟩; rw [mem_skewPairingRadical]
      refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ ⟨⟨y, w⟩, hy, _⟩ ↦ ?_⟩
      simp only [α₁, fst₁, MonoidHom.coe_fst, skewPairing_def, kleinFourCocycle_def]
      rw [mem_kleinFirstSubgroup.mp hx, mem_kleinFirstSubgroup.mp hy]; simp
    have hd1 : d_H = 1 := (Nat.pow_eq_one.mp (hd_sq.trans
      (by rw [hrad_split, Subgroup.index_top]))).resolve_right (by decide)
    rcases hcases with ⟨_, hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, ⟨hle, _⟩ | ⟨_, g, hg_dist, heqv⟩⟩
    · rw [hfin2, hd1] at hbad; omega
    · rw [hfin2, hd1] at hbad; omega
    · exact (hnot_le_split hle).elim
    · exact ⟨W₀, hW₀, g, hd1 ▸ hdimW, hg_dist, heqv⟩
  · obtain ⟨d_H, W₀, hW₀, _, _, _, hdimW, hd_sq, hcases⟩ :=
      abelian_restriction_of_prime_sq_index H_four hchar₂ hρ₂ hirr₂ Nat.prime_two hidx_four
    have hrad_four : skewPairingRadical (fun x y : H_four ↦ α₂ x y) = ⊤ := by
      ext ⟨⟨x₁, x₂⟩, hx₁, hx₂⟩; rw [mem_skewPairingRadical]
      refine ⟨fun _ ↦ Subgroup.mem_top _, fun _ ⟨⟨y₁, y₂⟩, hy₁, hy₂⟩ ↦ ?_⟩
      simp only [α₂, outerTensorFactorSet_def, skewPairing_def, kleinFourCocycle_def]
      rw [mem_kleinFirstSubgroup.mp hx₁, mem_kleinFirstSubgroup.mp hx₂,
        mem_kleinFirstSubgroup.mp hy₁, mem_kleinFirstSubgroup.mp hy₂]; simp
    have hd1 : d_H = 1 := (Nat.pow_eq_one.mp (hd_sq.trans
      (by rw [hrad_four, Subgroup.index_top]))).resolve_right (by decide)
    rcases hcases with ⟨_, hbad, _⟩ | ⟨_, g, hg_dist, heqv⟩ | ⟨hbad, _⟩
    · rw [hfin4, hd1] at hbad; omega
    · exact ⟨W₀, hW₀, g, hd1 ▸ hdimW, hg_dist, heqv⟩
    · rw [hfin4, hd1] at hbad; omega

end Witnesses


end ProjectiveRep
