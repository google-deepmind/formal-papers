module

public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Induction
public import TauCeti.RingTheory.Semisimple.RegularIsotypicComponent

import PaperLib.RepresentationTheory.ProjectiveRepresentation.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.Matrix.Pi
import TauCeti.Algebra.Subalgebra.Center.Basic
import TauCeti.Algebra.Subalgebra.Center.DividedCommutator
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks
import TauCeti.RingTheory.Semisimple.Wedderburn.Presentation

/-!
# Finite Abelian Projective Representations, Degrees, and Central-Scalar Classification

Building on `PaperLib.RepresentationTheory.ProjectiveRepresentation.Induction`, this module
develops the structure of twisted group algebras and irreducible projective representations of
finite abelian groups:

1. **Center and radical**: `of g ∈ Z(k_α[G]) ↔ g ∈ R_α`, spanning `Z(k_α[G])` over domains, and
   `dim_k Z(k_α[G]) = |R_α|` for finite `G`.
2. **Dimension and classification of finite abelian irreps**: over algebraically closed `k`,
   irreps act by unique unit scalars on `R_α`, map coset representatives of `R_α` to linearly
   independent operators, satisfy `(dim V)^2 = [G : R_α]` in arbitrary characteristic, and are
   classified up to linear projective equivalence by their scalar character on `R_α`.
3. **Simple module enumeration and central type**: when `(|G| : k) ≠ 0`, `k_α[G]` has `|R_α|`
   simple module isomorphism classes, giving `|Hom(M, kˣ)| = |M|` and uniqueness of the simple
   module class (central type) iff `R_α = ⊥` (equivalently `IsSimpleRing k_α[G]`).
4. **Domain-authentic `[Nontrivial]` witness over `ℂ`**: degree, central-type uniqueness, and
   character cardinality on `KleinFour`.

## Main declarations

* `TauCeti.TwistedMonoidAlgebra.of_mem_center_iff_mem_skewPairingRadical`,
  `TauCeti.TwistedMonoidAlgebra.span_of_skewPairingRadical_eq_center`,
  `TauCeti.TwistedMonoidAlgebra.finrank_center_commGroup`,
  `TauCeti.TwistedMonoidAlgebra.exists_simple_ideal`.
* `ProjectiveRep.existsUnique_unit_smul_of_mem_skewPairingRadical`,
  `ProjectiveRep.linearIndependent_on_transversal_skewPairingRadical`,
  `ProjectiveRep.finrank_sq_eq_index_skewPairingRadical`,
  `ProjectiveRep.finrank_eq_of_commGroup`,
  `ProjectiveRep.isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical`,
  `ProjectiveRep.exists_isIrreducibleProjectiveRep_finite`,
  `ProjectiveRep.natCard_simpleSubmoduleClasses_twistedMonoidAlgebra`,
  `ProjectiveRep.natCard_monoidHom_units_eq_card`,
  `ProjectiveRep.subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff`,
  `ProjectiveRep.subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff_isSimpleRing`.
* `ProjectiveRep.exists_nontrivial_kleinPauli_degree_and_centralType_complex`.

## References

* Sumana Hatui, *On Projective representations of direct product of groups*, arXiv:2311.11049
  (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Center and Radical of Abelian Twisted Group Algebras -/

namespace TauCeti.TwistedMonoidAlgebra
/-- On an abelian group `G`, `TwistedMonoidAlgebra.of g` belongs to the center of
`twistedMonoidAlgebra k G α` if and only if `g ∈ skewPairingRadical α`. -/
theorem of_mem_center_iff_mem_skewPairingRadical {k G : Type*} [CommSemiring k] [CommGroup G]
    {α : G → G → kˣ} [IsFactorSet α] (g : G) :
    (of g : twistedMonoidAlgebra k G α) ∈ Subalgebra.center k (twistedMonoidAlgebra k G α) ↔
      g ∈ skewPairingRadical α := by
  rw [Subalgebra.mem_center_iff, mem_skewPairingRadical]
  refine ⟨fun h x ↦ ?_, fun h a ↦ ?_⟩
  · rw [skewPairing_def, mul_inv_eq_one]
    exact (commute_of_iff_of_commute (k := k) (α := α) (Commute.all x g)).mp (h (of x))
  · have hof (x : G) : (of x : twistedMonoidAlgebra k G α) * of g = of g * of x :=
      (commute_of_iff_of_commute (k := k) (α := α) (Commute.all x g)).mpr <| by
        rw [← mul_inv_eq_one, ← skewPairing_def]; exact h x
    exact DFunLike.congr_fun ((basis k G α).ext fun x ↦ by simpa using hof x :
      LinearMap.mulRight k (of g : twistedMonoidAlgebra k G α) = LinearMap.mulLeft k (of g)) a

/-- Over an integral domain `k` and an abelian group `G`, the twisted basis vectors indexed by
`skewPairingRadical α` span `Subalgebra.center k (twistedMonoidAlgebra k G α)`. -/
theorem span_of_skewPairingRadical_eq_center (k G : Type*) [CommRing k] [IsDomain k] [CommGroup G]
    (α : G → G → kˣ) [IsFactorSet α] :
    Submodule.span k
        (Set.range fun r : skewPairingRadical α ↦ (of r.val : twistedMonoidAlgebra k G α)) =
      Subalgebra.toSubmodule (Subalgebra.center k (twistedMonoidAlgebra k G α)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨r, rfl⟩
    exact (of_mem_center_iff_mem_skewPairingRadical r.val).mpr r.property
  · intro z hz
    rw [← (basis k G α).linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun g hg ↦ Submodule.smul_mem _ _ ?_
    have hreg : IsAlphaRegular α g := by
      by_contra hnot
      exact Finsupp.mem_support_iff.mp hg
        (basis_repr_eq_zero_of_mem_center_of_not_isAlphaRegular hz hnot)
    exact Submodule.subset_span ⟨⟨g, mem_skewPairingRadical_iff_isAlphaRegular.mpr hreg⟩,
      by dsimp only; rw [basis_apply]⟩

/-- **Center dimension of a finite abelian twisted group algebra**: over an integral domain `k` and
finite abelian group `G`, `Module.finrank k (Subalgebra.center k (twistedMonoidAlgebra k G α))`
equals `Nat.card (skewPairingRadical α)`. -/
theorem finrank_center_commGroup (k G : Type*) [CommRing k] [IsDomain k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] :
    Module.finrank k (Subalgebra.center k (twistedMonoidAlgebra k G α)) =
      Nat.card (skewPairingRadical α) := by
  classical
  have hcard :
      Nat.card (skewPairingRadical α) = Nat.card {q : ConjClasses G // IsAlphaRegularClass α q} :=
    Nat.card_congr <| Equiv.ofBijective
      (fun g ↦ ⟨ConjClasses.mk g.val,
        (isAlphaRegularClass_mk_iff g.val).mpr
            (mem_skewPairingRadical_iff_isAlphaRegular.mp g.property)⟩)
      ⟨fun g₁ g₂ hq ↦ Subtype.ext <| by
        obtain ⟨c, hc⟩ := isConj_iff.mp
          (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val hq))
        rwa [mul_comm c g₁.val, mul_inv_cancel_right] at hc,
       fun ⟨q, hq⟩ ↦ by
        obtain ⟨g, rfl⟩ := ConjClasses.exists_rep q
        exact ⟨⟨g, mem_skewPairingRadical_iff_isAlphaRegular.mpr
          ((isAlphaRegularClass_mk_iff g).mp hq)⟩, rfl⟩⟩
  exact (finrank_center k G α).trans hcard.symm


end TauCeti.TwistedMonoidAlgebra

namespace ProjectiveRep

open TauCeti

/-! ### 2. Dimension and Classification of Finite Abelian Irreducible Representations -/

section AbelianIrreps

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

/-- Over an algebraically closed field `k`, every element `r ∈ skewPairingRadical α` acts on a
finite-dimensional irreducible `α`-projective representation of an abelian group `G` as
multiplication by a unique unit scalar `u : kˣ`. -/
theorem existsUnique_unit_smul_of_mem_skewPairingRadical
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ)
    {r : G} (hr : r ∈ (let _ := hρ.isFactorSet; skewPairingRadical α)) :
    ∃! u : kˣ, ∀ v : V, ρ r v = (u : k) • v := by
  let _ := hρ.isFactorSet
  have hint : IsProjectiveIntertwining ρ ρ (ρ r : V →ₗ[k] V) := by
    rw [isProjectiveIntertwining_iff]; intro x v
    have hα : α x r = α r x := by
      rw [← mul_inv_eq_one, ← skewPairing_def]; exact mem_skewPairingRadical.mp hr x
    change ρ r (ρ x v) = ρ x (ρ r v); rw [hρ.mul_apply r x v, hρ.mul_apply x r v, mul_comm r x, hα]
  obtain ⟨c, hc, hc_uniq⟩ := hirr.existsUnique_eq_smul_id hint
  have hc_ne : c ≠ 0 := by
    rintro rfl; let _ := hirr.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    exact hv₀ ((ρ r).injective (by simpa using LinearMap.congr_fun hc v₀))
  exact ⟨Units.mk0 c hc_ne, fun v ↦ by simpa using LinearMap.congr_fun hc v,
    fun u hu ↦ Units.ext (hc_uniq (u : k) (LinearMap.ext hu))⟩

private theorem projectiveConjEnd_of_commGroup {k G V : Type*} [Field k] [CommGroup G]
    [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) (x g : G) :
    projectiveConjEnd ρ x (ρ g : Module.End k V) =
      (skewPairing α x g : k) • (ρ g : Module.End k V) := by
  let _ := hρ.isFactorSet; refine LinearMap.ext fun v ↦ ?_
  rw [projectiveConjEnd_apply, LinearMap.smul_apply]
  change ρ x (ρ g ((ρ x).symm v)) = (skewPairing α x g : k) • ρ g v
  set w : V := (ρ x).symm v; have hwx : ρ x w = v := (ρ x).apply_symm_apply v
  have hmul₂ := hρ.mul_apply g x w; rw [mul_comm g x] at hmul₂
  have hunit : (α x g : k) • ρ (x * g) w =
      ((skewPairing α x g : kˣ) : k) • (α g x : k) • ρ (x * g) w := by
    rw [smul_smul, ← Units.val_mul, skewPairing_def, inv_mul_cancel_right]
  rw [hρ.mul_apply x g w, hunit, ← hmul₂, hwx]

/-- Distinct coset representatives of `skewPairingRadical α` act on an irreducible `α`-projective
representation of an abelian group `G` by `k`-linearly independent operators in `Module.End k V`. -/
theorem linearIndependent_on_transversal_skewPairingRadical
    {k G V : Type*} [Field k] [CommGroup G] [AddCommGroup V] [Module k V]
    {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ} (hρ : IsProjectiveRep ρ α)
    (hirr : IsIrreducibleProjectiveRep ρ) {ι : Type*} (t : ι → G)
    (ht : Function.Injective
      (fun i ↦ QuotientGroup.mk (s := let _ := hρ.isFactorSet; skewPairingRadical α) (t i))) :
    LinearIndependent k (fun i ↦ (ρ (t i) : Module.End k V)) := by
  classical
  let _ := hρ.isFactorSet; let _ := hirr.nontrivial; rw [linearIndependent_iff']; intro s c hsum
  suffices hzero : ∀ n : ℕ, ∀ s : Finset ι, ∀ c : ι → k, s.card = n → s.Nonempty →
      (∀ i ∈ s, c i ≠ 0) → (∑ i ∈ s, c i • (ρ (t i) : Module.End k V)) = 0 → False by
    intro i hi; by_contra hci; let s' := s.filter (fun j ↦ c j ≠ 0)
    have hsum' : ∑ j ∈ s', c j • (ρ (t j) : Module.End k V) = 0 := by
      rw [← hsum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hcj : c j = 0 <;> simp [hcj]
    exact hzero s'.card s' c rfl ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
      (fun j hj ↦ (Finset.mem_filter.mp hj).2) hsum'
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s c hcard ⟨i₀, hi₀⟩ hcne hsum_s
    rcases (s.erase i₀).eq_empty_or_nonempty with hemp | ⟨i₁, hi₁⟩
    · have hs_eq : s = {i₀} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj ↦ by
        by_contra hne; exact Finset.notMem_empty j (hemp ▸ Finset.mem_erase.mpr ⟨hne, hj⟩)⟩
      rw [hs_eq, Finset.sum_singleton] at hsum_s
      obtain ⟨v, hv⟩ := exists_ne (0 : V); have hv0 := LinearMap.congr_fun hsum_s v
      rw [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_zero] at hv0
      exact hv0.elim (hcne i₀ hi₀) fun hρ0 ↦ hv ((ρ (t i₀)).injective (by simpa using hρ0))
    · have hnotrad : (t i₀)⁻¹ * t i₁ ∉ skewPairingRadical α := by
        rw [← QuotientGroup.eq]; exact fun h ↦ (Finset.mem_erase.mp hi₁).1 (ht h).symm
      rw [mem_skewPairingRadical] at hnotrad; push Not at hnotrad; obtain ⟨x, hx⟩ := hnotrad
      have hx_ne : skewPairing α x (t i₁) ≠ skewPairing α x (t i₀) := fun heq ↦ hx <| by
        rw [skewPairing_mul_right, skewPairing_inv_right, heq, inv_mul_cancel]
      let L : Module.End k V →ₗ[k] Module.End k V :=
        (projectiveConjEnd ρ x).toLinearMap - (skewPairing α x (t i₀) : k) • LinearMap.id
      let c' : ι → k := fun i ↦ c i * ((skewPairing α x (t i) : k) - (skewPairing α x (t i₀) : k))
      let s' := (s.erase i₀).filter (fun i ↦ c' i ≠ 0)
      have hLs : ∑ i ∈ s', c' i • (ρ (t i) : Module.End k V) = 0 := by
        have h0 : L (∑ i ∈ s, c i • (ρ (t i) : Module.End k V)) = 0 := by rw [hsum_s, map_zero]
        rw [map_sum] at h0
        have hterm (i : ι) : L (c i • (ρ (t i) : Module.End k V)) =
            c' i • (ρ (t i) : Module.End k V) := by
          rw [map_smul, LinearMap.sub_apply, AlgEquiv.toLinearMap_apply, LinearMap.smul_apply,
            LinearMap.id_apply, projectiveConjEnd_of_commGroup hρ x (t i), smul_sub, smul_smul,
            smul_smul, ← sub_smul, ← mul_sub]
        simp_rw [hterm] at h0
        rw [← Finset.add_sum_erase s _ hi₀, show c' i₀ = 0 by simp [c'], zero_smul, zero_add] at h0
        rw [← h0, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hci : c' i = 0 <;> simp [hci]
      have hc'i₁ : c' i₁ ≠ 0 := mul_ne_zero (hcne i₁ (Finset.mem_erase.mp hi₁).2)
        (sub_ne_zero.mpr fun hval ↦ hx_ne (Units.ext hval))
      exact ih s'.card
        (hcard ▸ (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem hi₀)) s' c' rfl
        ⟨i₁, Finset.mem_filter.mpr ⟨hi₁, hc'i₁⟩⟩ (fun j hj ↦ (Finset.mem_filter.mp hj).2) hLs

private theorem eq_smul_section_of_mem_skewPairingRadical {k G V : Type*} [Field k] [CommGroup G]
    [AddCommGroup V] [Module k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) {s_q g : G} (u : kˣ) (hu : ∀ v : V, ρ (s_q⁻¹ * g) v = (u : k) • v) :
    (ρ g : Module.End k V) = (((α s_q (s_q⁻¹ * g))⁻¹ * u : kˣ) : k) • (ρ s_q : Module.End k V) := by
  let r : G := s_q⁻¹ * g; ext v; have hmul := hρ.mul_apply s_q r v
  rw [mul_inv_cancel_left s_q g, hu v, map_smul] at hmul
  have hmul' := congrArg (fun z : V ↦ (((α s_q r)⁻¹ : kˣ) : k) • z) hmul
  simp_rw [smul_smul, ← Units.val_mul] at hmul'
  rw [inv_mul_cancel, Units.val_one, one_smul] at hmul'; rw [LinearMap.smul_apply]
  change ρ g v = (((α s_q r)⁻¹ * u : kˣ) : k) • ρ s_q v; rw [hmul']

/-- **Abelian projective degree formula**: over an algebraically closed field `k`, any
finite-dimensional irreducible `α`-projective representation of a finite abelian group `G`
satisfies `Module.finrank k V ^ 2 = (skewPairingRadical α).index` (in arbitrary characteristic). -/
theorem finrank_sq_eq_index_skewPairingRadical
    {k G V : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    [AddCommGroup V] [Module k V] [Module.Finite k V] {ρ : G → V ≃ₗ[k] V} {α : G → G → kˣ}
    (hρ : IsProjectiveRep ρ α) (hirr : IsIrreducibleProjectiveRep ρ) :
    Module.finrank k V ^ 2 = (let _ := hρ.isFactorSet; skewPairingRadical α).index := by
  classical
  let _ := hρ.isFactorSet
  let _ : Fintype (G ⧸ skewPairingRadical α) := Fintype.ofFinite (G ⧸ skewPairingRadical α)
  let s : (G ⧸ skewPairingRadical α) → G := Quotient.out
  have hs_inj : Function.Injective (fun q ↦ QuotientGroup.mk (s := skewPairingRadical α) (s q)) :=
    fun q₁ q₂ hq ↦ by simpa [s, QuotientGroup.out_eq'] using hq
  have hlower : (skewPairingRadical α).index ≤ Module.finrank k V ^ 2 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, sq, ← Module.finrank_linearMap k k V V]
    exact (linearIndependent_on_transversal_skewPairingRadical hρ hirr s
      hs_inj).fintype_card_le_finrank
  have hspan : Submodule.span k (Set.range fun q ↦ (ρ (s q) : Module.End k V)) = ⊤ := by
    rw [Submodule.eq_top_iff']; intro T; obtain ⟨a, rfl⟩ := toAlgHom_surjective hρ hirr T
    rw [← (TwistedMonoidAlgebra.basis k G α).linearCombination_repr a,
      Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun g _ ↦ ?_; rw [TwistedMonoidAlgebra.basis_apply, map_smul,
      hρ.toAlgHom_of]; refine Submodule.smul_mem _ _ ?_
    let q : G ⧸ skewPairingRadical α := QuotientGroup.mk g
    have hr : (s q)⁻¹ * g ∈ skewPairingRadical α := by
      rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' q
    obtain ⟨u, hu, -⟩ := existsUnique_unit_smul_of_mem_skewPairingRadical hρ hirr hr
    rw [eq_smul_section_of_mem_skewPairingRadical hρ u hu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hupper : Module.finrank k V ^ 2 ≤ (skewPairingRadical α).index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card, sq, ← Module.finrank_linearMap k k V V]
    exact finrank_le_of_span_eq_top hspan
  exact le_antisymm hupper hlower

/-- **Uniqueness of irreducible degree**: over an algebraically closed field `k`, any two
finite-dimensional irreducible `α`-projective representations of a finite abelian group `G` have
the same `k`-dimension. -/
theorem finrank_eq_of_commGroup
    {k G V₁ V₂ : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂] [Module.Finite k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {α : G → G → kˣ}
    (h₁ : IsProjectiveRep ρ₁ α) (hirr₁ : IsIrreducibleProjectiveRep ρ₁)
    (h₂ : IsProjectiveRep ρ₂ α) (hirr₂ : IsIrreducibleProjectiveRep ρ₂) :
    Module.finrank k V₁ = Module.finrank k V₂ :=
  Nat.pow_left_injective (by decide : 2 ≠ 0) <|
    (finrank_sq_eq_index_skewPairingRadical h₁ hirr₁).trans
      (finrank_sq_eq_index_skewPairingRadical h₂ hirr₂).symm

private theorem toAlgHom_eq_linearCombination_proj {k G W : Type*} [Field k] [CommGroup G]
    [AddCommGroup W] [Module k W] {α : G → G → kˣ} {ρ : G → W ≃ₗ[k] W} (hρ : IsProjectiveRep ρ α)
    (s : (let _ := hρ.isFactorSet; G ⧸ skewPairingRadical α) → G) (u : G → kˣ)
    (hact : ∀ (g : G) (v : W),
      ρ ((s (let _ := hρ.isFactorSet; QuotientGroup.mk g))⁻¹ * g) v = (u g : k) • v) :
    let _ := hρ.isFactorSet
    let proj : twistedMonoidAlgebra k G α →ₗ[k] ((G ⧸ skewPairingRadical α) →₀ k) :=
      (TwistedMonoidAlgebra.basis k G α).constr k fun g ↦ Finsupp.single (QuotientGroup.mk g)
        (((α (s (QuotientGroup.mk g)) ((s (QuotientGroup.mk g))⁻¹ * g))⁻¹ * u g : kˣ) : k)
    hρ.toAlgHom.toLinearMap =
      (Finsupp.linearCombination k (fun q ↦ (ρ (s q) : Module.End k W))).comp proj := by
  let _ := hρ.isFactorSet
  exact (TwistedMonoidAlgebra.basis k G α).ext fun g ↦ by
    rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply, TwistedMonoidAlgebra.basis_apply,
      TwistedMonoidAlgebra.constr_of, Finsupp.linearCombination_single, hρ.toAlgHom_of]
    exact eq_smul_section_of_mem_skewPairingRadical hρ (u g) (hact g)

/-- **Central-scalar classification of finite abelian irreps**: over an algebraically closed field
`k` (in arbitrary characteristic), two finite-dimensional irreducible `α`-projective representations
`ρ₁, ρ₂` of a finite abelian group `G` are linearly projectively equivalent if and only if they act
by the same scalars on `skewPairingRadical α`. -/
theorem isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical
    {k G V₁ V₂ : Type*} [Field k] [IsAlgClosed k] [CommGroup G]
    [AddCommGroup V₁] [Module k V₁] [Module.Finite k V₁]
    [AddCommGroup V₂] [Module k V₂]
    {ρ₁ : G → V₁ ≃ₗ[k] V₁} {ρ₂ : G → V₂ ≃ₗ[k] V₂} {α : G → G → kˣ}
    (h₁ : IsProjectiveRep ρ₁ α) (hirr₁ : IsIrreducibleProjectiveRep ρ₁)
    (h₂ : IsProjectiveRep ρ₂ α) (hirr₂ : IsIrreducibleProjectiveRep ρ₂) :
    IsLinearlyProjectiveEquiv ρ₁ ρ₂ ↔
      ∀ r ∈ (let _ := h₁.isFactorSet; skewPairingRadical α), ∃ u : kˣ,
        (∀ v₁ : V₁, ρ₁ r v₁ = (u : k) • v₁) ∧ (∀ v₂ : V₂, ρ₂ r v₂ = (u : k) • v₂) := by
  classical
  let _ := h₁.isFactorSet; constructor
  · intro heq r hr; obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heq
    obtain ⟨u, hu, -⟩ := existsUnique_unit_smul_of_mem_skewPairingRadical h₁ hirr₁ hr
    refine ⟨u, hu, fun v₂ ↦ ?_⟩
    calc ρ₂ r v₂ = ρ₂ r (e (e.symm v₂)) := by simp
      _ = e (ρ₁ r (e.symm v₂)) := (e.map_apply r (e.symm v₂)).symm
      _ = (u : k) • v₂ := by rw [hu, map_smul, e.apply_symm_apply]
  · intro hscal
    let A := twistedMonoidAlgebra k G α; let Q := G ⧸ skewPairingRadical α
    let s : Q → G := Quotient.out
    have hs_inj : Function.Injective (fun q ↦ QuotientGroup.mk (s := skewPairingRadical α) (s q)) :=
      fun q₁ q₂ hq ↦ by simpa [s, QuotientGroup.out_eq'] using hq
    have hli₁ := linearIndependent_on_transversal_skewPairingRadical h₁ hirr₁ s hs_inj
    have hli₂ := linearIndependent_on_transversal_skewPairingRadical h₂ hirr₂ s hs_inj
    have hrad (g : G) : (s (QuotientGroup.mk g))⁻¹ * g ∈ skewPairingRadical α := by
      rw [← QuotientGroup.eq]; exact QuotientGroup.out_eq' (QuotientGroup.mk g)
    let u₀ (g : G) : kˣ := Classical.choose (hscal _ (hrad g))
    let proj : A →ₗ[k] (Q →₀ k) := (TwistedMonoidAlgebra.basis k G α).constr k fun g ↦
      Finsupp.single (QuotientGroup.mk g)
        (((α (s (QuotientGroup.mk g)) ((s (QuotientGroup.mk g))⁻¹ * g))⁻¹ * u₀ g : kˣ) : k)
    have hfactor₁ := toAlgHom_eq_linearCombination_proj h₁ s u₀ fun g ↦
      (Classical.choose_spec (hscal _ (hrad g))).1
    have hfactor₂ := toAlgHom_eq_linearCombination_proj h₂ s u₀ fun g ↦
      (Classical.choose_spec (hscal _ (hrad g))).2
    have hker_eq : ∀ a : A, h₁.toAlgHom a = 0 ↔ h₂.toAlgHom a = 0 := fun a ↦ by
      have ha₁ := LinearMap.congr_fun hfactor₁ a; have ha₂ := LinearMap.congr_fun hfactor₂ a
      rw [AlgHom.toLinearMap_apply, LinearMap.comp_apply] at ha₁ ha₂; rw [ha₁, ha₂]
      exact ⟨fun h ↦ by rw [linearIndependent_iff.mp hli₁ (proj a) h, map_zero],
        fun h ↦ by rw [linearIndependent_iff.mp hli₂ (proj a) h, map_zero]⟩
    have hsurj₁ := toAlgHom_surjective h₁ hirr₁
    let θFun : Module.End k V₁ → Module.End k V₂ :=
      fun T ↦ h₂.toAlgHom (Classical.choose (hsurj₁ T))
    have hθ_of (a : A) : θFun (h₁.toAlgHom a) = h₂.toAlgHom a := by
      have ha₂ := (hker_eq (Classical.choose (hsurj₁ (h₁.toAlgHom a)) - a)).mp (by
        rw [map_sub, Classical.choose_spec (hsurj₁ (h₁.toAlgHom a)), sub_self])
      rw [map_sub, sub_eq_zero] at ha₂
      exact ha₂
    let θ : Module.End k V₁ →ₐ[k] Module.End k V₂ :=
      { toFun := θFun, map_one' := by rw [← map_one h₁.toAlgHom, hθ_of, map_one]
        map_mul' T₁ T₂ := by
          obtain ⟨a₁, rfl⟩ := hsurj₁ T₁; obtain ⟨a₂, rfl⟩ := hsurj₁ T₂
          rw [← map_mul h₁.toAlgHom, hθ_of, hθ_of, hθ_of, map_mul]
        map_zero' := by rw [← map_zero h₁.toAlgHom, hθ_of, map_zero]
        map_add' T₁ T₂ := by
          obtain ⟨a₁, rfl⟩ := hsurj₁ T₁; obtain ⟨a₂, rfl⟩ := hsurj₁ T₂
          rw [← map_add h₁.toAlgHom, hθ_of, hθ_of, hθ_of, map_add]
        commutes' c := by rw [← h₁.toAlgHom.commutes c, hθ_of, h₂.toAlgHom.commutes c] }
    have hθ_rho (g : G) : θ (ρ₁ g : Module.End k V₁) = (ρ₂ g : Module.End k V₂) := by
      change θFun (ρ₁ g : Module.End k V₁) = (ρ₂ g : Module.End k V₂)
      rw [← h₁.toAlgHom_of g, hθ_of, h₂.toAlgHom_of g]
    let _ := hirr₁.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V₁)
    obtain ⟨φ₀, hφ₀⟩ := Module.Projective.exists_dual_ne_zero k hv₀
    let ψ : Module.Dual k V₁ := (φ₀ v₀)⁻¹ • φ₀
    have hψ : ψ v₀ = 1 := by simp [ψ, inv_mul_cancel₀ hφ₀]
    let P₁ : Module.End k V₁ := ψ.smulRight v₀
    have hP₁_sq : P₁ * P₁ = P₁ := by ext x; simp [P₁, mul_apply_eq_comp, hψ]
    have hP₁_ne : P₁ ≠ 0 := fun h0 ↦ hv₀ (by
      have hv : P₁ v₀ = 0 := by simp [h0]
      simpa [P₁, hψ] using hv)
    have hθP₁_ne : θ P₁ ≠ 0 := fun h0 ↦ by
      obtain ⟨a, ha⟩ := hsurj₁ P₁; rw [← ha] at h0
      exact hP₁_ne (ha ▸ (hker_eq a).mpr (by simpa [θ, θFun, hθ_of] using h0))
    obtain ⟨w₂, hw₂⟩ : ∃ w₂ : V₂, θ P₁ w₂ ≠ 0 := by by_contra! h; exact hθP₁_ne (LinearMap.ext h)
    let f : V₁ →ₗ[k] V₂ :=
      { toFun x := θ (ψ.smulRight x) (θ P₁ w₂)
        map_add' x y := by
          rw [show ψ.smulRight (x + y) = ψ.smulRight x + ψ.smulRight y from by
            ext z; simp [smul_add], map_add, LinearMap.add_apply]
        map_smul' c x := by
          rw [show ψ.smulRight (c • x) = c • ψ.smulRight x from by
            ext z; simp [smul_smul, mul_comm], map_smul, LinearMap.smul_apply, RingHom.id_apply] }
    have hf_ne : f ≠ 0 := fun h0 ↦ hw₂ (by
      have hf0 := LinearMap.congr_fun h0 v₀; change (θ P₁ * θ P₁) w₂ = 0 at hf0
      rwa [← map_mul, hP₁_sq] at hf0)
    have hf_int : IsProjectiveIntertwining ρ₁ ρ₂ f := by
      rw [isProjectiveIntertwining_iff]; intro g x
      have hcomp : (ρ₁ g : Module.End k V₁) * ψ.smulRight x = ψ.smulRight (ρ₁ g x) := by
        ext z; simp [mul_apply_eq_comp]
      change θ (ψ.smulRight (ρ₁ g x)) (θ P₁ w₂) =
        (ρ₂ g : Module.End k V₂) (θ (ψ.smulRight x) (θ P₁ w₂))
      rw [← hcomp, map_mul, hθ_rho g]; rfl
    exact isLinearlyProjectiveEquiv_iff.mpr ⟨hirr₁.projectiveLinearEquivOfNeZero hirr₂ hf_int hf_ne⟩

private instance instSMulCommClassTwistedIdeal {k G : Type*} [CommSemiring k] [Monoid G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) :
    SMulCommClass (twistedMonoidAlgebra k G α) k I :=
  ⟨fun a c x ↦ by
    rw [← algebraMap_smul (twistedMonoidAlgebra k G α) c x,
      ← algebraMap_smul (twistedMonoidAlgebra k G α) c (a • x),
      ← mul_smul, ← mul_smul, Algebra.commutes]⟩

private noncomputable def idealProjectiveRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) : G → (I ≃ₗ[k] I) :=
  projectiveRepOfAlgHom (Algebra.lsmul (A := twistedMonoidAlgebra k G α) k k I)

private theorem isProjectiveRep_idealProjectiveRep {k G : Type*} [Field k] [Group G]
    {α : G → G → kˣ} [IsFactorSet α]
    (I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) :
    IsProjectiveRep (idealProjectiveRep I) α :=
  isProjectiveRep_projectiveRepOfAlgHom (Algebra.lsmul (A := twistedMonoidAlgebra k G α) k k I)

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

private theorem ideal_existsUnique_unit_smul {k M : Type*} [Field k] [IsAlgClosed k] [CommGroup M]
    [Finite M] (I : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ)))
    [IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I] (m : M) :
    ∃! u : kˣ, ∀ v : I, idealProjectiveRep I m v = (u : k) • v :=
  have _ : Module.Finite k (twistedMonoidAlgebra k M (1 : M → M → kˣ)) :=
    Module.Finite.of_basis (TwistedMonoidAlgebra.basis k M 1)
  have _ : Module.Finite k I :=
    Module.Finite.of_injective (I.subtype.restrictScalars k) Subtype.val_injective
  existsUnique_unit_smul_of_mem_skewPairingRadical
    (isProjectiveRep_idealProjectiveRep I) (isIrreducibleProjectiveRep_idealProjectiveRep I)
    (by rw [skewPairingRadical_trivial]; exact Subgroup.mem_top m)

private noncomputable def idealChar {k M : Type*} [Field k] [IsAlgClosed k] [CommGroup M]
    [Finite M] (I : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ)))
    [IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I] : M →* kˣ :=
  { toFun m := Classical.choose (ideal_existsUnique_unit_smul I m)
    map_one' := ((Classical.choose_spec (ideal_existsUnique_unit_smul I 1)).2 1 fun v ↦ by
      simp [(isProjectiveRep_idealProjectiveRep I).map_one, LinearEquiv.one_eq_refl]).symm
    map_mul' m₁ m₂ := ((Classical.choose_spec (ideal_existsUnique_unit_smul I (m₁ * m₂))).2
      (Classical.choose (ideal_existsUnique_unit_smul I m₁) *
        Classical.choose (ideal_existsUnique_unit_smul I m₂)) fun v ↦ by
      have hm := (isProjectiveRep_idealProjectiveRep I).mul_apply m₁ m₂ v
      simp only [Pi.one_apply, Units.val_one, one_smul] at hm
      rw [← hm, (Classical.choose_spec (ideal_existsUnique_unit_smul I m₂)).1 v,
        LinearEquiv.map_smul, (Classical.choose_spec (ideal_existsUnique_unit_smul I m₁)).1 v,
        smul_smul, mul_comm, Units.val_mul]).symm }

private theorem idealChar_apply {k M : Type*} [Field k] [IsAlgClosed k] [CommGroup M]
    [Finite M] (I : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ)))
    [IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I] (m : M) (v : I) :
    idealProjectiveRep I m v = (idealChar I m : k) • v :=
  (Classical.choose_spec (ideal_existsUnique_unit_smul I m)).1 v

private theorem idealChar_eq_of_linearEquiv {k M : Type*} [Field k] [IsAlgClosed k] [CommGroup M]
    [Finite M] (I₁ I₂ : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ)))
    [IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I₁]
    [IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I₂]
    (h : Nonempty (I₁ ≃ₗ[twistedMonoidAlgebra k M (1 : M → M → kˣ)] I₂)) :
    idealChar I₁ = idealChar I₂ := by
  obtain ⟨e⟩ := h; have _ := IsSimpleModule.nontrivial (twistedMonoidAlgebra k M 1) I₁
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : I₁); ext m
  have hsm := e.map_smul (TwistedMonoidAlgebra.of m) v₀
  change e ((Algebra.lsmul (A := twistedMonoidAlgebra k M 1) k k I₁)
      (TwistedMonoidAlgebra.of m) v₀) =
    (Algebra.lsmul (A := twistedMonoidAlgebra k M 1) k k I₂)
      (TwistedMonoidAlgebra.of m) (e v₀) at hsm
  rw [← projectiveRepOfAlgHom_apply, ← projectiveRepOfAlgHom_apply] at hsm
  change e (idealProjectiveRep I₁ m v₀) = idealProjectiveRep I₂ m (e v₀) at hsm
  rw [idealChar_apply I₁ m v₀, idealChar_apply I₂ m (e v₀), ← algebraMap_smul
    (twistedMonoidAlgebra k M 1) (idealChar I₁ m : k) v₀, e.map_smul, algebraMap_smul] at hsm
  exact smul_left_injective k (fun h0 ↦ hv₀ (e.injective (h0.trans e.map_zero.symm))) hsm

private theorem exists_simple_ideal_with_idealChar_aux {k M : Type*} [Field k]
    [CommGroup M] {A : Type*} [Ring A] [Algebra k A]
    (χ : M →* kˣ) (evalχ : A →ₐ[k] k) (gen : M → A) (hgen : ∀ m, evalχ (gen m) = (χ m : k))
    (hss : IsSemisimpleRing A) :
    ∃ (I : Submodule A A) (_ : IsSimpleModule A I) (v₀ : I),
      v₀ ≠ 0 ∧ ∀ m : M, (Algebra.lsmul (A := A) k k I) (gen m) v₀ = (χ m : k) • v₀ := by
  let _ := hss
  let mχ : Ideal A :=
    { carrier := {a | evalχ a = 0}, zero_mem' := map_zero evalχ,
      add_mem' {a b} ha hb := by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, add_zero],
      smul_mem' c {a} ha := by
        simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢; rw [map_mul, ha, mul_zero] }
  have hmχ_coatom : IsCoatom mχ := by
    refine ⟨fun htop ↦ one_ne_zero (α := k) ?_, fun J hlt ↦ Submodule.eq_top_iff'.mpr fun x ↦ ?_⟩
    · have h1 : (1 : A) ∈ mχ := htop ▸ Submodule.mem_top
      change evalχ 1 = 0 at h1; rwa [map_one] at h1
    · obtain ⟨a, haJ, ham⟩ := exists_mem_notMem_of_lt hlt
      have hdiff : 1 - (evalχ a)⁻¹ • a ∈ mχ := by
        change evalχ (1 - (evalχ a)⁻¹ • a) = 0
        rw [map_sub, map_one, map_smul, smul_eq_mul, inv_mul_cancel₀ ham, sub_self]
      have h1 : (1 : A) ∈ J := by
        simpa [Algebra.smul_def] using
          J.add_mem (hlt.le hdiff) (J.smul_mem (algebraMap k A (evalχ a)⁻¹) haJ)
      simpa using J.smul_mem x h1
  have _ : IsSimpleModule A (A ⧸ mχ) := isSimpleModule_iff_isCoatom.mpr hmχ_coatom
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule A (A ⧸ mχ)
  have hI : IsSimpleModule A I := IsSimpleModule.congr e.symm
  let q₁ : A ⧸ mχ := Submodule.Quotient.mk 1
  let v₀ : I := e q₁
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ one_ne_zero (α := k) <| by
    have h1 : q₁ = 0 := e.injective (h0.trans e.map_zero.symm)
    rw [Submodule.Quotient.mk_eq_zero] at h1; change evalχ 1 = 0 at h1; rwa [map_one] at h1
  refine ⟨I, hI, v₀, hv₀, fun m ↦ ?_⟩
  let om : A := gen m
  let cm : A := algebraMap k A (χ m : k)
  have hsm : e (om • q₁) = om • v₀ := e.map_smul om q₁
  have hsm2 : e (cm • q₁) = (χ m : k) • v₀ := by
    rw [e.map_smul cm q₁]; exact algebraMap_smul A (χ m : k) v₀
  have hq_eq : om • q₁ = cm • q₁ := by
    change Submodule.Quotient.mk (om * 1) = Submodule.Quotient.mk (cm * 1)
    rw [Submodule.Quotient.eq, mul_one, mul_one]
    change evalχ (om - cm) = 0
    rw [map_sub, hgen m, evalχ.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact hsm.symm.trans ((congrArg e hq_eq).trans hsm2)

private theorem exists_simple_ideal_with_idealChar {k M : Type*} [Field k] [IsAlgClosed k]
    [CommGroup M] [Finite M] (hchar : (Nat.card M : k) ≠ 0) (χ : M →* kˣ) :
    ∃ (I : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
        (twistedMonoidAlgebra k M (1 : M → M → kˣ)))
      (_ : IsSimpleModule (twistedMonoidAlgebra k M (1 : M → M → kˣ)) I), idealChar I = χ := by
  let evalχ : twistedMonoidAlgebra k M (1 : M → M → kˣ) →ₐ[k] k :=
    TwistedMonoidAlgebra.lift (fun m ↦ (χ m : k)) (by simp) fun _ _ ↦ by simp [map_mul]
  obtain ⟨I, hI, v₀, hv₀, hv_smul⟩ := exists_simple_ideal_with_idealChar_aux χ
    evalχ (fun m ↦ TwistedMonoidAlgebra.of m) (fun m ↦ by simp [evalχ])
    (TwistedMonoidAlgebra.isSemisimpleRing 1 hchar)
  refine ⟨I, hI, ?_⟩; ext m
  have h1 : idealProjectiveRep I m v₀ = (χ m : k) • v₀ := by
    rw [idealProjectiveRep, projectiveRepOfAlgHom_apply]
    exact hv_smul m
  exact smul_left_injective k hv₀ ((idealChar_apply I m v₀).symm.trans h1)


end AbelianIrreps
end ProjectiveRep

namespace TauCeti.TwistedMonoidAlgebra

/-- Over a field `k` with `(Nat.card G : k) ≠ 0`, the semisimple twisted group algebra
`twistedMonoidAlgebra k G α` admits a simple left ideal. -/
theorem exists_simple_ideal {k G : Type*} [Field k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    ∃ I : Submodule (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α),
      IsSimpleModule (twistedMonoidAlgebra k G α) I := by
  have _ : IsSemisimpleRing (twistedMonoidAlgebra k G α) := isSemisimpleRing α hchar
  have _ : Nontrivial (twistedMonoidAlgebra k G α) := ⟨1, 0, fun h10 ↦ one_ne_zero (α := k) <| by
    have h := congrArg (fun z : twistedMonoidAlgebra k G α ↦ ((basis k G α).repr z) 1) h10
    rw [← of_one (α := α), basis_repr_of_self, LinearEquiv.map_zero] at h
    simp at h⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (twistedMonoidAlgebra k G α)
  have _ : IsSimpleModule (twistedMonoidAlgebra k G α) ((twistedMonoidAlgebra k G α) ⧸ m) :=
    isSimpleModule_iff_isCoatom.mpr hm.out
  obtain ⟨I, ⟨e⟩⟩ := IsSemisimpleRing.exists_linearEquiv_ideal_of_isSimpleModule
    (twistedMonoidAlgebra k G α) ((twistedMonoidAlgebra k G α) ⧸ m)
  exact ⟨I, IsSimpleModule.congr e.symm⟩

end TauCeti.TwistedMonoidAlgebra

namespace ProjectiveRep

open TauCeti

section AbelianSimpleCount

/-- **Existence of a finite-dimensional irreducible projective representation**: for any finite
group `G`, field `k` with `(Nat.card G : k) ≠ 0`, and normalized factor set `α`, there exists a
finite-dimensional irreducible `α`-projective representation of `G` on `Fin d → k`. -/
theorem exists_isIrreducibleProjectiveRep_finite {k G : Type*} [Field k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    ∃ (d : ℕ) (ρ : G → (Fin d → k) ≃ₗ[k] (Fin d → k)),
      IsProjectiveRep ρ α ∧ IsIrreducibleProjectiveRep ρ := by
  obtain ⟨I, hI⟩ := TwistedMonoidAlgebra.exists_simple_ideal α hchar; let _ := hI
  have _ : Module.Finite k (twistedMonoidAlgebra k G α) :=
    Module.Finite.of_basis (TwistedMonoidAlgebra.basis k G α)
  have _ : Module.Finite k I :=
    Module.Finite.of_injective (I.subtype.restrictScalars k) Subtype.val_injective
  let eI : I ≃ₗ[k] (Fin (Module.finrank k I) → k) := (Module.finBasis k I).equivFun
  let lsm : twistedMonoidAlgebra k G α →ₐ[k] Module.End k I :=
    Algebra.lsmul (A := twistedMonoidAlgebra k G α) k k I
  let φ : twistedMonoidAlgebra k G α →ₐ[k] Module.End k (Fin (Module.finrank k I) → k) :=
    (eI.conjAlgEquiv k).toAlgHom.comp lsm
  let ρ : G → (Fin (Module.finrank k I) → k) ≃ₗ[k] (Fin (Module.finrank k I) → k) :=
    projectiveRepOfAlgHom φ
  have hmap (g : G) (v : I) : eI (idealProjectiveRep I g v) = ρ g (eI v) := by
    have h1 : idealProjectiveRep I g v = lsm (TwistedMonoidAlgebra.of g) v := by
      rw [idealProjectiveRep, projectiveRepOfAlgHom_apply]
    have h2 : ρ g (eI v) = φ (TwistedMonoidAlgebra.of g) (eI v) :=
      projectiveRepOfAlgHom_apply φ g (eI v)
    rw [h1, h2]
    change eI (lsm (TwistedMonoidAlgebra.of g) v) =
      (eI.conjAlgEquiv k (lsm (TwistedMonoidAlgebra.of g))) (eI v)
    rw [LinearEquiv.conjAlgEquiv_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have heqv : IsLinearlyProjectiveEquiv (idealProjectiveRep I) ρ :=
    isLinearlyProjectiveEquiv_iff.mpr ⟨{ toLinearEquiv := eI, map_apply' := hmap }⟩
  exact ⟨Module.finrank k I, ρ, isProjectiveRep_projectiveRepOfAlgHom φ,
    heqv.isIrreducibleProjectiveRep_iff.mp (isIrreducibleProjectiveRep_idealProjectiveRep I)⟩

/-- **Counting simple modules of a finite abelian twisted group algebra**: over an algebraically
closed field `k` with `(Nat.card G : k) ≠ 0`, the number of isomorphism classes of simple
`k_α[G]`-modules equals `Nat.card (skewPairingRadical α)`. -/
theorem natCard_simpleSubmoduleClasses_twistedMonoidAlgebra
    {k G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    Nat.card (SimpleSubmoduleClasses (twistedMonoidAlgebra k G α) (twistedMonoidAlgebra k G α)) =
      Nat.card (skewPairingRadical α) := by
  let A := twistedMonoidAlgebra k G α
  have _ : IsSemisimpleRing A := TwistedMonoidAlgebra.isSemisimpleRing α hchar
  have _ : Module.Finite k A := Module.Finite.of_basis (TwistedMonoidAlgebra.basis k G α)
  let P := IsSemisimpleRing.splitWedderburnAlgebraPresentation k A
  have _ : ∀ i : Fin P.blockCount, Nonempty (Fin (P.degree i)) := fun i ↦
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (P.degree i))⟩⟩
  have _ (i : Fin P.blockCount) :
      IsSimpleRing (Matrix (Fin (P.degree i)) (Fin (P.degree i)) k) := IsSimpleRing.matrix _ _
  have hcard₁ : Nat.card (SimpleSubmoduleClasses A A) = P.blockCount := by
    simpa [Nat.card_fin] using RingEquiv.card_simpleSubmoduleClasses_eq_of_pi P.equiv.toRingEquiv
  have hZ : Subalgebra.center k A ≃ₐ[k] (Fin P.blockCount → k) :=
    (Subalgebra.centerCongr P.equiv).trans (centerPiMatrixAlgEquiv k P.degree)
  have hcard₂ : Module.finrank k (Subalgebra.center k A) = P.blockCount := by
    rw [hZ.toLinearEquiv.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  exact hcard₁.trans (hcard₂.symm.trans (TwistedMonoidAlgebra.finrank_center_commGroup k G α))

private def linearEquivIdealOfBasisEquivariant {k M A : Type*} [Field k] [Ring A] [Algebra k A]
    (b : Module.Basis M k A) {I₁ I₂ : Submodule A A} (e : I₁ ≃ₗ[k] I₂)
    (h : ∀ (m : M) (v : I₁),
      e ((Algebra.lsmul (A := A) k k I₁) (b m) v) = (Algebra.lsmul (A := A) k k I₂) (b m) (e v)) :
    I₁ ≃ₗ[A] I₂ :=
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add, map_smul' a v := by
      let L₁ : A →ₗ[k] I₂ :=
        { toFun x := e (x • v),
          map_add' x y := by rw [add_smul, e.map_add],
          map_smul' r x := by rw [smul_assoc, e.map_smul, RingHom.id_apply] }
      let L₂ : A →ₗ[k] I₂ :=
        { toFun x := x • (e v),
          map_add' x y := add_smul x y (e v),
          map_smul' r x := by rw [smul_assoc, RingHom.id_apply] }
      have hL : L₁ = L₂ := b.ext fun m ↦ h m v
      exact LinearMap.congr_fun hL a }

private noncomputable def equivIdealOfProjectiveEquiv {k M : Type*} [Field k] [CommGroup M]
    {I₁ I₂ : Submodule (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ))}
    (e : ProjectiveLinearEquiv (idealProjectiveRep I₁) (idealProjectiveRep I₂)) :
    I₁ ≃ₗ[twistedMonoidAlgebra k M (1 : M → M → kˣ)] I₂ :=
  linearEquivIdealOfBasisEquivariant (TwistedMonoidAlgebra.basis k M 1) e.toLinearEquiv fun m v ↦ by
    rw [TwistedMonoidAlgebra.basis_apply]
    have hmap := e.map_apply m v
    dsimp only [idealProjectiveRep] at hmap
    rw [projectiveRepOfAlgHom_apply, projectiveRepOfAlgHom_apply] at hmap
    exact hmap

/-- **Dual cardinality of a finite abelian group**: over an algebraically closed field `k` whose
characteristic does not divide `|M|`, `Nat.card (M →* kˣ) = Nat.card M`. -/
theorem natCard_monoidHom_units_eq_card {k M : Type*} [Field k] [IsAlgClosed k] [CommGroup M]
    [Finite M] (hchar : (Nat.card M : k) ≠ 0) :
    Nat.card (M →* kˣ) = Nat.card M := by
  classical
  have _ : IsSemisimpleRing (twistedMonoidAlgebra k M (1 : M → M → kˣ)) :=
    TwistedMonoidAlgebra.isSemisimpleRing 1 hchar
  have _ : Module.Finite k (twistedMonoidAlgebra k M (1 : M → M → kˣ)) :=
    Module.Finite.of_basis (TwistedMonoidAlgebra.basis k M 1)
  let toHom : SimpleSubmoduleClasses (twistedMonoidAlgebra k M (1 : M → M → kˣ))
      (twistedMonoidAlgebra k M (1 : M → M → kˣ)) → (M →* kˣ) :=
    SimpleSubmoduleClasses.lift (fun I _ ↦ idealChar I) idealChar_eq_of_linearEquiv
  have hinj : Function.Injective toHom := by
    refine SimpleSubmoduleClasses.ind fun I₁ _ ↦ SimpleSubmoduleClasses.ind fun I₂ _ heq ↦ ?_
    dsimp only [toHom] at heq
    rw [SimpleSubmoduleClasses.lift_mk, SimpleSubmoduleClasses.lift_mk] at heq
    have _ : Module.Finite k I₁ :=
      Module.Finite.of_injective (I₁.subtype.restrictScalars k) Subtype.val_injective
    have _ : Module.Finite k I₂ :=
      Module.Finite.of_injective (I₂.subtype.restrictScalars k) Subtype.val_injective
    have heqv : IsLinearlyProjectiveEquiv (idealProjectiveRep I₁) (idealProjectiveRep I₂) := by
      rw [isLinearlyProjectiveEquiv_iff_forall_mem_skewPairingRadical
        (isProjectiveRep_idealProjectiveRep I₁) (isIrreducibleProjectiveRep_idealProjectiveRep I₁)
        (isProjectiveRep_idealProjectiveRep I₂) (isIrreducibleProjectiveRep_idealProjectiveRep I₂)]
      intro r _; exact ⟨idealChar I₁ r, fun v₁ ↦ idealChar_apply I₁ r v₁,
        fun v₂ ↦ by rw [heq]; exact idealChar_apply I₂ r v₂⟩
    obtain ⟨e⟩ := isLinearlyProjectiveEquiv_iff.mp heqv
    exact SimpleSubmoduleClasses.mk_eq_mk_iff.mpr ⟨equivIdealOfProjectiveEquiv e⟩
  have hsurj : Function.Surjective toHom := fun χ ↦ by
    obtain ⟨I, _, hI⟩ := exists_simple_ideal_with_idealChar hchar χ
    exact ⟨SimpleSubmoduleClasses.mk I, by simpa [toHom] using hI⟩
  have hcard_eq := Nat.card_congr (Equiv.ofBijective toHom ⟨hinj, hsurj⟩)
  simpa [skewPairingRadical_trivial] using
    hcard_eq.symm.trans (natCard_simpleSubmoduleClasses_twistedMonoidAlgebra 1 hchar)

/-- **Unique irreducible projective representation criterion**: over an algebraically closed field
`k` with `(Nat.card G : k) ≠ 0`, `twistedMonoidAlgebra k G α` has a unique simple module class if
and only if `skewPairingRadical α = ⊥`. -/
theorem subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff
    {k G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    Subsingleton (SimpleSubmoduleClasses (twistedMonoidAlgebra k G α)
        (twistedMonoidAlgebra k G α)) ↔ skewPairingRadical α = ⊥ := by
  let A := twistedMonoidAlgebra k G α
  have _ : IsSemisimpleRing A := TwistedMonoidAlgebra.isSemisimpleRing α hchar
  have _ : Finite (SimpleSubmoduleClasses A A) := inferInstance
  have hcard := natCard_simpleSubmoduleClasses_twistedMonoidAlgebra α hchar
  rw [← Subgroup.card_eq_one, ← hcard, Nat.card_eq_one_iff_unique]
  refine ⟨fun hsub ↦ ⟨hsub, ?_⟩, fun h ↦ h.1⟩
  obtain ⟨I, hI⟩ := TwistedMonoidAlgebra.exists_simple_ideal α hchar
  exact ⟨@SimpleSubmoduleClasses.mk A _ A _ _ I hI⟩

/-- Equivalent simple-ring characterization of uniqueness of simple `k_α[G]`-module classes. -/
theorem subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff_isSimpleRing
    {k G : Type*} [Field k] [IsAlgClosed k] [CommGroup G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (hchar : (Nat.card G : k) ≠ 0) :
    Subsingleton (SimpleSubmoduleClasses (twistedMonoidAlgebra k G α)
        (twistedMonoidAlgebra k G α)) ↔ IsSimpleRing (twistedMonoidAlgebra k G α) :=
  (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff α hchar).trans
    TwistedMonoidAlgebra.isSimpleRing_iff_skewPairingRadical_eq_bot.symm

end AbelianSimpleCount


/-! ### 3. Domain-Authentic `[Nontrivial]` Witness over `ℂ` -/

section Witnesses

/-- **Witness (`KleinFour` Pauli degree, central-type simplicity, and character count)**: over `ℂ`,
`kleinPauliRep ℂ` realizes `kleinFourCocycle ℂ` with `finrank ℂ (ℂ × ℂ) = 2`,
`2 ^ 2 = (skewPairingRadical (kleinFourCocycle ℂ)).index`, a unique simple module class in
`ℂ_α[KleinFour]` (central type), and `Nat.card (KleinFour →* ℂˣ) = 4`. -/
theorem exists_nontrivial_kleinPauli_degree_and_centralType_complex :
    Nontrivial (ℂ × ℂ) ∧ Module.finrank ℂ (ℂ × ℂ) = 2 ∧
      Module.finrank ℂ (ℂ × ℂ) ^ 2 = (skewPairingRadical (kleinFourCocycle ℂ)).index ∧
      Subsingleton (SimpleSubmoduleClasses
        (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))
        (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))) ∧
      IsSimpleRing (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) ∧
      Nat.card (KleinFour →* ℂˣ) = 4 := by
  have hirr := isIrreducibleProjectiveRep_kleinPauliRep (by simp : ringChar ℂ ≠ 2)
  have hcard : Nat.card KleinFour = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have hchar : (Nat.card KleinFour : ℂ) ≠ 0 := by rw [hcard]; norm_num
  have hrad : skewPairingRadical (kleinFourCocycle ℂ) = ⊥ :=
    skewPairingRadical_kleinFourCocycle (by simp : ringChar ℂ ≠ 2)
  have hsub : Subsingleton (SimpleSubmoduleClasses
      (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))
      (twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ))) :=
    (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff
      (kleinFourCocycle ℂ) hchar).mpr hrad
  refine ⟨inferInstance, by simp,
    finrank_sq_eq_index_skewPairingRadical (isProjectiveRep_kleinPauliRep ℂ) hirr, hsub,
    (subsingleton_simpleSubmoduleClasses_twistedMonoidAlgebra_iff_isSimpleRing
      (kleinFourCocycle ℂ) hchar).mp hsub,
    (natCard_monoidHom_units_eq_card hchar).trans hcard⟩

end Witnesses

end ProjectiveRep
