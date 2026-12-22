module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.GroupTheory.Index.Basic
import TauCeti.RepresentationTheory.FiniteIndex
import TauCeti.RepresentationTheory.Induction.Basic
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

/-!
# Relative Trace Maps, Relative Projectivity, and Higman's Criterion

This module develops Higman's theory of relative trace maps and relatively projective
representations for a subgroup `H ≤ G` over a commutative ring `k` in `Rep k G`:

- For a finite-index subgroup `H ≤ G`, the relative trace map `Rep.relTrace H` sends any
  `H`-equivariant morphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N` to the `G`-equivariant
  morphism `m ↦ ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m))`, independent of the choice
  of left transversal (`Rep.relTrace_eq_sum_of_bijective`), `Hom_G`-bimodule linear
  (`Rep.relTrace_res_comp`, `Rep.relTrace_comp_res`), equal to `H.index • h` on restrictions of
  `G`-morphisms (`Rep.relTrace_res`, `Rep.relTrace_id`), and transitive along finite-index subgroup
  towers `K ≤ H ≤ G` (`Rep.relTrace_relTrace`).
- For an arbitrary subgroup `H ≤ G` (with no finiteness hypothesis), `Rep.IsRelProjective H M`
  asserts that the induction-restriction counit `(Rep.indResAdjunction k H.subtype).counit.app M`
  splits in `Rep k G`. Part (A) of Higman's criterion (`Rep.isRelProjective_tfae_of_subgroup`)
  proves the equivalence of counit splitting, being a retract of an induced representation
  `Rep.ind H.subtype A`, and the `H`-split lifting property.
- When `[H.FiniteIndex]`, Part (B) of Higman's criterion (`Rep.isRelProjective_tfae`) extends
  these equivalences to retraction of the restriction-coinduction unit
  `(Rep.resCoindAdjunction k H.subtype).unit.app M` and Higman's trace identity
  `∃ φ, Rep.relTrace H φ = 𝟙 M`.
- Structural closure laws (`Rep.isRelProjective_top`, `Rep.isRelProjective_ind`,
  `Rep.IsRelProjective.mono`, `Rep.IsRelProjective.of_retract`, `Rep.IsRelProjective.of_iso`,
  `Rep.isRelProjective_congr`, `Rep.IsRelProjective.biprod`), the invertible-index relative Maschke
  principle (`Rep.isRelProjective_of_isUnit_index`), Sylow `p`-subgroup relative projectivity over
  fields of characteristic `p` (`Rep.isRelProjective_sylow`), and nontrivial modular separation
  witnesses over `ZMod 2` (`Rep.isRelProjective_bot_leftRegular_zmod_two`,
  `Rep.not_isRelProjective_bot_trivial_zmod_two`).

## Main declarations

- `Rep.relTrace`, `Rep.relTrace_eq_sum_of_bijective`, `Rep.relTrace_eq_sum_rightRel`,
  `Rep.relTrace_res_comp`, `Rep.relTrace_comp_res`, `Rep.relTrace_res`, `Rep.relTrace_id`,
  `Rep.resSubgroupOf`, `Rep.relTrace_relTrace`: relative trace map on equivariant homomorphisms,
  transversal independence, `Hom_G`-bimodule laws, index scaling on `G`-morphisms, and tower
  transitivity.
- `Rep.IsRelProjective`, `Rep.isRelProjective_iff_exists_retract_ind`,
  `Rep.isRelProjective_iff_forall_lifting`, `Rep.isRelProjective_tfae_of_subgroup`: relative
  `H`-projectivity and Part (A) of Higman's criterion for arbitrary subgroups.
- `Rep.isRelProjective_iff_exists_retraction_coind`,
  `Rep.isRelProjective_iff_exists_relTrace_eq_id`, `Rep.isRelProjective_tfae`: Part (B) of
  Higman's criterion for finite-index subgroups via coinduction unit splitting and relative trace
  identities.
- `Rep.isRelProjective_top`, `Rep.isRelProjective_ind`, `Rep.IsRelProjective.mono`,
  `Rep.IsRelProjective.of_retract`, `Rep.IsRelProjective.of_iso`, `Rep.isRelProjective_congr`,
  `Rep.IsRelProjective.biprod`, `Rep.isRelProjective_of_isUnit_index`,
  `Rep.isRelProjective_sylow`: closure properties, relative Maschke theorem, and Sylow
  `p`-projectivity.
- `Rep.isRelProjective_bot_leftRegular_zmod_two`, `Rep.exists_nontrivial_isRelProjective_bot`,
  `Rep.not_isRelProjective_bot_trivial_zmod_two`, `Rep.exists_nontrivial_not_isRelProjective_bot`:
  nontrivial positive and negative modular separation witnesses at `H = ⊥`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Rep

universe u v w

noncomputable section

section RelTrace

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Each coset summand `N.ρ t (φ.hom (M.ρ t⁻¹ m))` of the relative trace depends only on the left
coset `(t : G ⧸ H)` whenever `φ` is `H`-equivariant. -/
private lemma relTrace_summand_congr {H : Subgroup G} {M N : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) {t₁ t₂ : G}
    (ht : (t₁ : G ⧸ H) = (t₂ : G ⧸ H)) (m : M) :
    N.ρ t₁ (φ.hom (M.ρ t₁⁻¹ m)) = N.ρ t₂ (φ.hom (M.ρ t₂⁻¹ m)) := by
  let s : H := ⟨t₁⁻¹ * t₂, QuotientGroup.eq.mp ht⟩
  have ht₂ : t₂ = t₁ * (s : G) := by simp [s]
  have hcomm := Rep.hom_comm_apply φ s⁻¹ (M.ρ t₁⁻¹ m)
  simp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, InvMemClass.coe_inv] at hcomm
  rw [ht₂, mul_inv_rev, map_mul N.ρ, mul_apply_eq_comp, map_mul M.ρ, mul_apply_eq_comp, hcomm,
    ← mul_apply_eq_comp (N.ρ (s : G)), ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- For a finite-index subgroup `H ≤ G` and representations `M, N : Rep k G`, the relative trace
map `Tr_H^G` averages an `H`-equivariant morphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N`
over a left transversal of `G ⧸ H` via `m ↦ ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m))`
to produce a `G`-equivariant morphism `M ⟶ N`. -/
def relTrace (H : Subgroup G) [H.FiniteIndex] {M N : Rep.{w} k G} :
    (Rep.res H.subtype M ⟶ Rep.res H.subtype N) →ₗ[k] (M ⟶ N) := by
  let := H.fintypeQuotientOfFiniteIndex
  refine
    { toFun := fun φ ↦ Rep.ofHom
        { toFun := fun m ↦ ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m))
          map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun r x ↦ by simp [Finset.smul_sum]
          isIntertwining' := fun g ↦ by
            ext m
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, map_sum]
            refine Fintype.sum_bijective (g⁻¹ • ·) (MulAction.bijective g⁻¹) _ _ fun q ↦ ?_
            have hq : ((g * (g⁻¹ • q).out : G) : G ⧸ H) = (q.out : G ⧸ H) := by
              rw [← QuotientGroup.mk_out_smul, smul_inv_smul, QuotientGroup.out_eq']
            calc N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ (M.ρ g m)))
                = N.ρ (g * (g⁻¹ • q).out)
                    (φ.hom (M.ρ (g * (g⁻¹ • q).out)⁻¹ (M.ρ g m))) :=
                  (relTrace_summand_congr φ hq (M.ρ g m)).symm
              _ = N.ρ g (N.ρ (g⁻¹ • q).out (φ.hom (M.ρ ((g⁻¹ • q).out : G)⁻¹ m))) := by
                  rw [mul_inv_rev, map_mul N.ρ, mul_apply_eq_comp, map_mul M.ρ, mul_apply_eq_comp,
                    ← mul_apply_eq_comp (M.ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one,
                    one_apply_eq_self] }
      map_add' := fun φ ψ ↦ by
        ext m
        simp [Rep.add_hom, Finset.sum_add_distrib]
      map_smul' := fun r φ ↦ by
        ext m
        simp [Rep.smul_hom, Finset.smul_sum] }

/-- Definitional characterization of `Rep.relTrace` on elements using the canonical quotient
fintype structure of a finite-index subgroup. -/
theorem relTrace_def (H : Subgroup G) [H.FiniteIndex] {M N : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (m : M) :
    let := H.fintypeQuotientOfFiniteIndex
    (relTrace H φ).hom m = ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m)) :=
  rfl

/-- Pointwise evaluation of `Rep.relTrace H φ` as a finite sum over left cosets `G ⧸ H`. -/
@[simp, grind =]
theorem relTrace_hom_apply (H : Subgroup G) [H.FiniteIndex] {M N : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (m : M) :
    (relTrace H φ).hom m = @Finset.sum (G ⧸ H) N.V _
      (@Finset.univ (G ⧸ H) H.fintypeQuotientOfFiniteIndex)
      (fun q ↦ N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m))) :=
  rfl

/-- Transversal independence of `Rep.relTrace`: for any finite index type `ι` and map `t : ι → G`
inducing a bijection `i ↦ (t i : G ⧸ H)` onto the left cosets `G ⧸ H`, `relTrace H φ` evaluates to
`∑ i : ι, N.ρ (t i) (φ.hom (M.ρ (t i)⁻¹ m))`. -/
theorem relTrace_eq_sum_of_bijective {ι : Type*} (H : Subgroup G) [H.FiniteIndex] [Fintype ι]
    (t : ι → G) (ht : Function.Bijective fun i ↦ (t i : G ⧸ H)) {M N : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (m : M) :
    (relTrace H φ).hom m = ∑ i : ι, N.ρ (t i) (φ.hom (M.ρ (t i)⁻¹ m)) := by
  let := H.fintypeQuotientOfFiniteIndex
  change ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m)) = _
  refine (Fintype.sum_bijective (fun i ↦ (t i : G ⧸ H)) ht _ _ fun i ↦ ?_).symm
  exact relTrace_summand_congr φ (QuotientGroup.out_eq' (t i : G ⧸ H)).symm m

/-- Evaluation of `Rep.relTrace H` summed over right cosets `H \ G` via inverted
representatives `q.out⁻¹`. -/
theorem relTrace_eq_sum_rightRel (H : Subgroup G) [H.FiniteIndex]
    [Fintype (Quotient (QuotientGroup.rightRel H))] {M N : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (m : M) :
    (relTrace H φ).hom m =
      ∑ q : Quotient (QuotientGroup.rightRel H), N.ρ q.out⁻¹ (φ.hom (M.ρ q.out m)) := by
  have hbij : Function.Bijective
      (fun q : Quotient (QuotientGroup.rightRel H) ↦ ((q.out⁻¹ : G) : G ⧸ H)) :=
    (funext fun q ↦ QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply (H := H) q) ▸
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).bijective
  rw [relTrace_eq_sum_of_bijective H _ hbij]
  exact Finset.sum_congr rfl fun q _ ↦ by simp only [inv_inv]

/-- Right `Hom_G`-linearity of the relative trace: precomposing `φ` with the restriction of a
`G`-morphism `f : M' ⟶ M` pulls `f` outside `Rep.relTrace H`. -/
theorem relTrace_res_comp (H : Subgroup G) [H.FiniteIndex] {M' M N : Rep.{w} k G}
    (f : M' ⟶ M) (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) :
    relTrace H ((Rep.resFunctor H.subtype).map f ≫ φ) = f ≫ relTrace H φ := by
  let := H.fintypeQuotientOfFiniteIndex
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m' ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  change ∑ q : G ⧸ H, N.ρ q.out (φ.hom (f.hom (M'.ρ (q.out : G)⁻¹ m'))) =
    ∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ (f.hom m')))
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Rep.hom_comm_apply f (q.out : G)⁻¹ m']

/-- Left `Hom_G`-linearity of the relative trace: postcomposing `φ` with the restriction of a
`G`-morphism `g : N ⟶ N'` pulls `g` outside `Rep.relTrace H`. -/
theorem relTrace_comp_res (H : Subgroup G) [H.FiniteIndex] {M N N' : Rep.{w} k G}
    (φ : Rep.res H.subtype M ⟶ Rep.res H.subtype N) (g : N ⟶ N') :
    relTrace H (φ ≫ (Rep.resFunctor H.subtype).map g) = relTrace H φ ≫ g := by
  let := H.fintypeQuotientOfFiniteIndex
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  change ∑ q : G ⧸ H, N'.ρ q.out (g.hom (φ.hom (M.ρ (q.out : G)⁻¹ m))) =
    g.hom (∑ q : G ⧸ H, N.ρ q.out (φ.hom (M.ρ (q.out : G)⁻¹ m)))
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact (Rep.hom_comm_apply g q.out (φ.hom (M.ρ (q.out : G)⁻¹ m))).symm

/-- On the restriction of a `G`-equivariant morphism `h : M ⟶ N`, the relative trace multiplies
`h` by the subgroup index `H.index`. -/
@[simp, grind =]
theorem relTrace_res (H : Subgroup G) [H.FiniteIndex] {M N : Rep.{w} k G} (h : M ⟶ N) :
    relTrace H ((Rep.resFunctor H.subtype).map h) = H.index • h := by
  let := H.fintypeQuotientOfFiniteIndex
  rw [← Nat.cast_smul_eq_nsmul k]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  change ∑ q : G ⧸ H, N.ρ q.out (h.hom (M.ρ (q.out : G)⁻¹ m)) = (H.index : k) • h.hom m
  rw [Nat.cast_smul_eq_nsmul]
  have hterm (q : G ⧸ H) : N.ρ q.out (h.hom (M.ρ (q.out : G)⁻¹ m)) = h.hom m := by
    rw [Rep.hom_comm_apply h (q.out : G)⁻¹ m, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel,
      map_one, one_apply_eq_self]
  simp [hterm, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

/-- The relative trace of the identity endomorphism of `Rep.res H.subtype M` is `H.index • 𝟙 M`. -/
@[simp]
theorem relTrace_id (H : Subgroup G) [H.FiniteIndex] (M : Rep.{w} k G) :
    relTrace H (𝟙 (Rep.res H.subtype M)) = H.index • 𝟙 M := by
  have hid : 𝟙 (Rep.res H.subtype M) = (Rep.resFunctor H.subtype).map (𝟙 M) :=
    ((Rep.resFunctor H.subtype).map_id M).symm
  rw [hid, relTrace_res]

/-- Transport a `K`-equivariant morphism `ψ : Rep.res K.subtype M ⟶ Rep.res K.subtype N` along an
inclusion `hKH : K ≤ H` to a `(K.subgroupOf H)`-equivariant morphism between the iterated
restrictions `Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M)` and
`Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype N)`. -/
def resSubgroupOf {K H : Subgroup G} (hKH : K ≤ H) {M N : Rep.{w} k G}
    (ψ : Rep.res K.subtype M ⟶ Rep.res K.subtype N) :
    Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype M) ⟶
      Rep.res (K.subgroupOf H).subtype (Rep.res H.subtype N) :=
  Rep.ofHom ⟨ψ.hom.toLinearMap, fun x ↦ by
    ext m
    exact Rep.hom_comm_apply ψ (Subgroup.subgroupOfEquivOfLe hKH x) m⟩

/-- Definitional characterization of `Rep.resSubgroupOf` on underlying linear maps. -/
theorem resSubgroupOf_def {K H : Subgroup G} (hKH : K ≤ H) {M N : Rep.{w} k G}
    (ψ : Rep.res K.subtype M ⟶ Rep.res K.subtype N) :
    (resSubgroupOf hKH ψ).hom.toLinearMap = ψ.hom.toLinearMap :=
  rfl

/-- Pointwise evaluation of `Rep.resSubgroupOf hKH ψ` agrees with `ψ.hom`. -/
@[simp, grind =]
theorem resSubgroupOf_hom_apply {K H : Subgroup G} (hKH : K ≤ H) {M N : Rep.{w} k G}
    (ψ : Rep.res K.subtype M ⟶ Rep.res K.subtype N) (m : M) :
    @DFunLike.coe (Representation.IntertwiningMap
        ((M.ρ.comp H.subtype).comp (K.subgroupOf H).subtype)
        ((N.ρ.comp H.subtype).comp (K.subgroupOf H).subtype))
      _ _ _ (resSubgroupOf hKH ψ).hom m = ψ.hom m :=
  rfl

/-- Tower transitivity of the relative trace: for `K ≤ H ≤ G` with `[H.FiniteIndex]` and
`[(K.subgroupOf H).FiniteIndex]`, applying `Rep.relTrace (K.subgroupOf H)` followed by
`Rep.relTrace H` equals `Rep.relTrace K`. -/
theorem relTrace_relTrace {K H : Subgroup G} (hKH : K ≤ H) [H.FiniteIndex]
    [(K.subgroupOf H).FiniteIndex] {M N : Rep.{w} k G}
    (ψ : Rep.res K.subtype M ⟶ Rep.res K.subtype N) :
    relTrace H (relTrace (K.subgroupOf H) (resSubgroupOf hKH ψ)) =
      @relTrace k G _ _ K (Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H) M N ψ := by
  let : K.FiniteIndex := Subgroup.finiteIndex_of_finiteIndex_subgroupOf K H
  let := H.fintypeQuotientOfFiniteIndex
  let := (K.subgroupOf H).fintypeQuotientOfFiniteIndex
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  rw [relTrace_eq_sum_of_bijective K _ (Subgroup.mk_out_mul_out_bijective hKH),
    Fintype.sum_prod_type, relTrace_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [relTrace_def, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hval : (resSubgroupOf hKH ψ).hom ((M.ρ (q.out : G)⁻¹) ((M.ρ (p.out : G)⁻¹) m)) =
      ψ.hom ((M.ρ (q.out : G)⁻¹) ((M.ρ (p.out : G)⁻¹) m)) := rfl
  simp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype, InvMemClass.coe_inv, hval,
    mul_inv_rev, map_mul, mul_apply_eq_comp]

end RelTrace

section HigmanCriterion

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- For an arbitrary subgroup `H ≤ G` (without finiteness assumptions), a representation
`M : Rep k G` is relatively `H`-projective if the counit
`ε_M : Rep.ind H.subtype (Rep.res H.subtype M) ⟶ M` of `Rep.indResAdjunction k H.subtype` admits a
`G`-equivariant section `σ` satisfying `σ ≫ ε_M = 𝟙 M`. -/
def IsRelProjective (H : Subgroup G) (M : Rep.{max u v w} k G) : Prop :=
  ∃ σ : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M),
    σ ≫ (Rep.indResAdjunction k H.subtype).counit.app M = 𝟙 M

/-- Definitional unfolding of `Rep.IsRelProjective`. -/
theorem isRelProjective_def (H : Subgroup G) (M : Rep.{max u v w} k G) :
    M.IsRelProjective H =
      ∃ σ : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M),
        σ ≫ (Rep.indResAdjunction k H.subtype).counit.app M = 𝟙 M :=
  rfl

/-- Equivalence unfolding `Rep.IsRelProjective` to existence of a section of the
induction-restriction counit. -/
@[simp, grind =]
theorem isRelProjective_iff {H : Subgroup G} {M : Rep.{max u v w} k G} :
    M.IsRelProjective H ↔
      ∃ σ : M ⟶ Rep.ind H.subtype (Rep.res H.subtype M),
        σ ≫ (Rep.indResAdjunction k H.subtype).counit.app M = 𝟙 M :=
  Iff.rfl

/-- Frobenius-reciprocity lifting for a retract of an induced representation `Rep.ind H.subtype A`
along any morphism `p : X ⟶ Y` whose restriction to `H` admits an `H`-equivariant section. -/
private lemma exists_lift_of_retract_ind {H : Subgroup G} {M : Rep.{max u v w} k G}
    {A : Rep.{max u v w} k H} (i : M ⟶ Rep.ind H.subtype A) (r : Rep.ind H.subtype A ⟶ M)
    (hir : i ≫ r = 𝟙 M) {X Y : Rep.{max u v w} k G} (p : X ⟶ Y) (f : M ⟶ Y)
    (hp : ∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
      sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) :
    ∃ g : M ⟶ X, g ≫ p = f := by
  obtain ⟨sH, hsH⟩ := hp
  let adj := Rep.indResAdjunction.{max u v w} k H.subtype
  let φY : A ⟶ Rep.res H.subtype Y := (adj.homEquiv A Y) (r ≫ f)
  let gInd : Rep.ind H.subtype A ⟶ X := (adj.homEquiv A X).symm (φY ≫ sH)
  refine ⟨i ≫ gInd, ?_⟩
  have hInd : gInd ≫ p = r ≫ f := by
    apply (adj.homEquiv A Y).injective
    have hnat := Adjunction.homEquiv_naturality_right adj gInd p
    have hnat' : (adj.homEquiv A Y) (gInd ≫ p) =
        (adj.homEquiv A X) gInd ≫ (Rep.resFunctor H.subtype).map p := hnat
    rw [hnat']
    change (adj.homEquiv A X) ((adj.homEquiv A X).symm (φY ≫ sH)) ≫
      (Rep.resFunctor H.subtype).map p = φY
    rw [Equiv.apply_symm_apply, Category.assoc, hsH, Category.comp_id]
  rw [Category.assoc, hInd, ← Category.assoc, hir, Category.id_comp]

/-- The `H`-split lifting property implies relative `H`-projectivity by lifting `𝟙 M` across the
induction-restriction counit, whose restriction to `H` splits via the adjunction unit. -/
private lemma isRelProjective_of_forall_lifting {H : Subgroup G} {M : Rep.{max u v w} k G}
    (hlift : ∀ {X Y : Rep.{max u v w} k G} (p : X ⟶ Y) (f : M ⟶ Y),
      (∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
        sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) →
      ∃ g : M ⟶ X, g ≫ p = f) :
    M.IsRelProjective H := by
  let adj := Rep.indResAdjunction.{max u v w} k H.subtype
  exact hlift (adj.counit.app M) (𝟙 M)
    ⟨adj.unit.app (Rep.res H.subtype M), adj.right_triangle_components M⟩

/-- Part (A), `(1) ↔ (2)` of Higman's criterion: for any subgroup `H ≤ G`, `M` is relatively
`H`-projective if and only if `M` is a retract in `Rep k G` of `Rep.ind H.subtype A` for some
`A : Rep k H`. -/
theorem isRelProjective_iff_exists_retract_ind {H : Subgroup G} {M : Rep.{max u v w} k G} :
    M.IsRelProjective H ↔
      ∃ (A : Rep.{max u v w} k H) (i : M ⟶ Rep.ind H.subtype A) (r : Rep.ind H.subtype A ⟶ M),
        i ≫ r = 𝟙 M := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨Rep.res H.subtype M, σ, (Rep.indResAdjunction k H.subtype).counit.app M, hσ⟩
  · rintro ⟨A, i, r, hir⟩
    exact isRelProjective_of_forall_lifting fun p f hp ↦ exists_lift_of_retract_ind i r hir p f hp

/-- Part (A), `(1) ↔ (3)` of Higman's criterion: for any subgroup `H ≤ G`, `M` is relatively
`H`-projective if and only if every `G`-morphism `f : M ⟶ Y` lifts across every `G`-morphism
`p : X ⟶ Y` whose restriction to `H` admits an `H`-equivariant section. -/
theorem isRelProjective_iff_forall_lifting {H : Subgroup G} {M : Rep.{max u v w} k G} :
    M.IsRelProjective H ↔
      ∀ ⦃X Y : Rep.{max u v w} k G⦄ (p : X ⟶ Y) (f : M ⟶ Y),
        (∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
          sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) →
        ∃ g : M ⟶ X, g ≫ p = f := by
  constructor
  · rintro ⟨σ, hσ⟩ X Y p f hp
    exact exists_lift_of_retract_ind σ ((Rep.indResAdjunction k H.subtype).counit.app M) hσ p f hp
  · intro hlift
    exact isRelProjective_of_forall_lifting fun p f hp ↦ hlift p f hp

/-- Part (A), `(2) ↔ (3)` of Higman's criterion: being a retract of an induced representation from
`H` is equivalent to the `H`-split lifting property. -/
theorem exists_retract_ind_iff_forall_lifting {H : Subgroup G} {M : Rep.{max u v w} k G} :
    (∃ (A : Rep.{max u v w} k H) (i : M ⟶ Rep.ind H.subtype A) (r : Rep.ind H.subtype A ⟶ M),
      i ≫ r = 𝟙 M) ↔
      ∀ ⦃X Y : Rep.{max u v w} k G⦄ (p : X ⟶ Y) (f : M ⟶ Y),
        (∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
          sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) →
        ∃ g : M ⟶ X, g ≫ p = f :=
  isRelProjective_iff_exists_retract_ind.symm.trans isRelProjective_iff_forall_lifting

/-- **Higman's Criterion, Part (A)** (arbitrary subgroup `H ≤ G`): the following three conditions
are equivalent for `M : Rep k G`:
1. `M` is relatively `H`-projective (`M.IsRelProjective H`);
2. `M` is a retract of `Rep.ind H.subtype A` for some `A : Rep k H`;
3. `M` satisfies the `H`-split lifting property against all `G`-morphisms whose restriction to `H`
   admits an `H`-equivariant section. -/
theorem isRelProjective_tfae_of_subgroup (H : Subgroup G) (M : Rep.{max u v w} k G) :
    List.TFAE
      [M.IsRelProjective H,
       ∃ (A : Rep.{max u v w} k H) (i : M ⟶ Rep.ind H.subtype A) (r : Rep.ind H.subtype A ⟶ M),
         i ≫ r = 𝟙 M,
       ∀ ⦃X Y : Rep.{max u v w} k G⦄ (p : X ⟶ Y) (f : M ⟶ Y),
         (∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
           sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) →
         ∃ g : M ⟶ X, g ≫ p = f] := by
  tfae_have 1 ↔ 2 := isRelProjective_iff_exists_retract_ind
  tfae_have 1 ↔ 3 := isRelProjective_iff_forall_lifting
  tfae_finish

/-- `(1) → (5)` in Part (B) of Higman's criterion: for `[H.FiniteIndex]`, a splitting of the
induction-restriction counit produces an `H`-endomorphism `φ` with `relTrace H φ = 𝟙 M`. -/
private lemma exists_relTrace_eq_id_of_isRelProjective {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G} (hM : M.IsRelProjective H) :
    ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨σ, hσ⟩ := hM
  let M' : Rep.{max w u v} k G := M
  let θ := Rep.indCoindIso.{max w u v} (Rep.res H.subtype M')
  let v₀ := (Rep.resCoindAdjunction.{max u w} k H.subtype).counit.app (Rep.res H.subtype M)
  let ψ : Rep.res H.subtype M ⟶ Rep.res H.subtype M :=
    (Rep.resFunctor H.subtype).map (σ ≫ θ.hom) ≫ v₀
  refine ⟨ψ, Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))⟩
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  rw [relTrace_eq_sum_rightRel H]
  have hval (g : G) : ψ.hom (M.ρ g m) = ((σ ≫ θ.hom).hom m).val g := by
    have hv : ψ.hom (M.ρ g m) = ((σ ≫ θ.hom).hom (M.ρ g m)).val 1 := rfl
    have hcomm := congrArg (fun f : Rep.coind H.subtype (Rep.res H.subtype M) ↦ f.val 1)
      (Rep.hom_comm_apply (σ ≫ θ.hom) g m)
    have hcoind : (((Rep.coind H.subtype (Rep.res H.subtype M)).ρ g) ((σ ≫ θ.hom).hom m)).val 1 =
        ((σ ≫ θ.hom).hom m).val g := by
      change ((σ ≫ θ.hom).hom m).val (1 * g) = _
      rw [one_mul]
    exact hv.trans (hcomm.trans hcoind)
  simp_rw [hval]
  rw [← Subgroup.coindResAdjunction_counit_app_hom_apply H M' ((σ ≫ θ.hom).hom m)]
  have hcounit : (σ ≫ θ.hom) ≫ (Rep.coindResAdjunction.{w, u, v} k H).counit.app M' = 𝟙 M := by
    rw [Category.assoc, Rep.coindResAdjunction_counit_app, ← Category.assoc θ.hom, θ.hom_inv_id,
      Category.id_comp]
    exact hσ
  exact congrArg (fun f : M ⟶ M ↦ f.hom m) hcounit

/-- `(5) → (4)` in Part (B) of Higman's criterion: an `H`-endomorphism `φ` satisfying
`relTrace H φ = 𝟙 M` yields a retraction `π` of the coinduction unit. -/
private lemma exists_retraction_coind_of_exists_relTrace_eq_id {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G}
    (h : ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M) :
    ∃ π : Rep.coind H.subtype (Rep.res H.subtype M) ⟶ M,
      (Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫ π = 𝟙 M := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨φ, hφ⟩ := h
  let M' : Rep.{max w u v} k G := M
  refine ⟨(Rep.coindFunctor k H.subtype).map φ ≫
    (Rep.coindResAdjunction.{w, u, v} k H).counit.app M', ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  rw [Subgroup.coindResAdjunction_counit_app_hom_apply H M']
  have htr := congrArg (fun f : M ⟶ M ↦ f.hom m) hφ
  rw [relTrace_eq_sum_rightRel H] at htr
  exact htr

/-- `(4) → (5)` in Part (B) of Higman's criterion: a retraction `π` of the coinduction unit yields
an `H`-endomorphism `φ` satisfying `relTrace H φ = 𝟙 M`. -/
private lemma exists_relTrace_eq_id_of_exists_retraction_coind {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G}
    (h : ∃ π : Rep.coind H.subtype (Rep.res H.subtype M) ⟶ M,
      (Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫ π = 𝟙 M) :
    ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨π, hπ⟩ := h
  let M' : Rep.{max w u v} k G := M
  let θ := Rep.indCoindIso.{max w u v} (Rep.res H.subtype M')
  let u₀ := (Rep.indResAdjunction k H.subtype).unit.app (Rep.res H.subtype M)
  let ι₁ : Rep.res H.subtype M ⟶ Rep.res H.subtype (Rep.coind H.subtype (Rep.res H.subtype M)) :=
    u₀ ≫ (Rep.resFunctor H.subtype).map θ.hom
  refine ⟨ι₁ ≫ (Rep.resFunctor H.subtype).map π,
    Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))⟩
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_id,
    Representation.IntertwiningMap.id_apply]
  rw [relTrace_eq_sum_rightRel H]
  have hdecomp : (((Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M).hom m :
      Rep.coind H.subtype (Rep.res H.subtype M)) =
      ∑ q : Quotient (QuotientGroup.rightRel H),
        (Rep.coind H.subtype (Rep.res H.subtype M)).ρ q.out⁻¹ (ι₁.hom (M.ρ q.out m)) := by
    refine Subtype.ext (funext fun g ↦ ?_)
    simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    change M.ρ g m = ∑ q : Quotient (QuotientGroup.rightRel H),
      (ι₁.hom (M.ρ q.out m)).val (g * q.out⁻¹)
    have hι (y : M) (x : G) : (ι₁.hom y).val x =
        Rep.indToCoindAux (Rep.res H.subtype M') 1 y x := by
      have h1 : ι₁.hom y =
          θ.hom.hom (Representation.IndV.mk H.subtype (Rep.res H.subtype M').ρ 1 y) := rfl
      rw [h1, Rep.indCoindIso_hom_hom_apply]
      exact congrFun (TauCeti.indToCoind_mk (A := Rep.res H.subtype M') 1 y) x
    simp_rw [hι]
    rw [Finset.sum_eq_single (Quotient.mk (QuotientGroup.rightRel H) g)]
    · set c := Quotient.mk (QuotientGroup.rightRel H) g
      obtain ⟨s, hs, hsg⟩ := Subgroup.exists_mul_out_eq H g
      have hrel_g : g * c.out⁻¹ = (⟨s, hs⟩ : H) * (1 : G) := by
        calc g * c.out⁻¹ = (s * c.out) * c.out⁻¹ := by rw [← hsg]
          _ = s * 1 := by group
      rw [hrel_g, Rep.indToCoindAux_mul_snd, Rep.indToCoindAux_self]
      change M.ρ g m = M.ρ s (M.ρ c.out m)
      rw [← mul_apply_eq_comp, ← map_mul, hsg]
    · intro q _ hq
      refine Rep.indToCoindAux_of_not_rel (A := Rep.res H.subtype M') 1 (g * q.out⁻¹)
        (show Rep.res H.subtype M' from M.ρ q.out m) fun hr ↦ hq ?_
      rcases hr with ⟨s, hs⟩
      have hs' : (s : G) * 1 = g * q.out⁻¹ := hs
      refine (Quotient.out_eq q).symm.trans (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_))
      rw [← hs', mul_one]
      exact s.property
    · simp
  have hπm := congrArg (fun f : M ⟶ M ↦ f.hom m) hπ
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at hπm
  rw [hdecomp, map_sum] at hπm
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans hπm
  exact (Rep.hom_comm_apply π q.out⁻¹ (ι₁.hom (M.ρ q.out m))).symm

/-- `(5) → (1)` in Part (B) of Higman's criterion: an `H`-endomorphism `φ` with
`relTrace H φ = 𝟙 M` constructs a section of `(Rep.indResAdjunction k H.subtype).counit.app M`. -/
private lemma isRelProjective_of_exists_relTrace_eq_id {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G}
    (h : ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M) :
    M.IsRelProjective H := by
  classical
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨φ, hφ⟩ := h
  let M' : Rep.{max w u v} k G := M
  let θ := Rep.indCoindIso.{max w u v} (Rep.res H.subtype M')
  refine ⟨(Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫
    (Rep.coindFunctor k H.subtype).map φ ≫ θ.inv, ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun m ↦ ?_))
  simp only [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  change ((Rep.coindResAdjunction.{w, u, v} k H).counit.app M').hom
    (((Rep.coindFunctor k H.subtype).map φ).hom
      (((Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M).hom m)) = _
  rw [Subgroup.coindResAdjunction_counit_app_hom_apply H M']
  have htr := congrArg (fun f : M ⟶ M ↦ f.hom m) hφ
  rw [relTrace_eq_sum_rightRel H] at htr
  exact htr

/-- Part (B), `(1) ↔ (4)` of Higman's criterion: for a finite-index subgroup `H ≤ G`, `M` is
relatively `H`-projective if and only if the coinduction unit
`(Rep.resCoindAdjunction k H.subtype).unit.app M` admits a `G`-equivariant retraction. -/
theorem isRelProjective_iff_exists_retraction_coind {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G} :
    M.IsRelProjective H ↔
      ∃ π : Rep.coind H.subtype (Rep.res H.subtype M) ⟶ M,
        (Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫ π = 𝟙 M :=
  ⟨fun hM ↦ exists_retraction_coind_of_exists_relTrace_eq_id
      (exists_relTrace_eq_id_of_isRelProjective hM),
   fun hπ ↦ isRelProjective_of_exists_relTrace_eq_id
      (exists_relTrace_eq_id_of_exists_retraction_coind hπ)⟩

/-- Part (B), `(1) ↔ (5)` of Higman's criterion (**Higman's trace identity**): for a finite-index
subgroup `H ≤ G`, `M` is relatively `H`-projective if and only if there exists an `H`-equivariant
endomorphism `φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M` with `relTrace H φ = 𝟙 M`. -/
theorem isRelProjective_iff_exists_relTrace_eq_id {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G} :
    M.IsRelProjective H ↔
      ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M :=
  ⟨exists_relTrace_eq_id_of_isRelProjective, isRelProjective_of_exists_relTrace_eq_id⟩

/-- Part (B), `(4) ↔ (5)` of Higman's criterion: for a finite-index subgroup `H ≤ G`, splitting of
the coinduction unit is equivalent to the existence of `φ` with `relTrace H φ = 𝟙 M`. -/
theorem exists_retraction_coind_iff_exists_relTrace_eq_id {H : Subgroup G} [H.FiniteIndex]
    {M : Rep.{max u v w} k G} :
    (∃ π : Rep.coind H.subtype (Rep.res H.subtype M) ⟶ M,
      (Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫ π = 𝟙 M) ↔
      ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M :=
  ⟨exists_relTrace_eq_id_of_exists_retraction_coind,
   exists_retraction_coind_of_exists_relTrace_eq_id⟩

/-- **Higman's Criterion, Part (B)** (finite-index subgroup `H ≤ G`): the following five conditions
are equivalent for `M : Rep k G`:
1. `M` is relatively `H`-projective (`M.IsRelProjective H`);
2. `M` is a retract of `Rep.ind H.subtype A` for some `A : Rep k H`;
3. `M` satisfies the `H`-split lifting property;
4. The unit `(Rep.resCoindAdjunction k H.subtype).unit.app M` admits a retraction in `Rep k G`;
5. There exists an `H`-endomorphism `φ` of `Rep.res H.subtype M` with `relTrace H φ = 𝟙 M`. -/
theorem isRelProjective_tfae (H : Subgroup G) [H.FiniteIndex] (M : Rep.{max u v w} k G) :
    List.TFAE
      [M.IsRelProjective H,
       ∃ (A : Rep.{max u v w} k H) (i : M ⟶ Rep.ind H.subtype A) (r : Rep.ind H.subtype A ⟶ M),
         i ≫ r = 𝟙 M,
       ∀ ⦃X Y : Rep.{max u v w} k G⦄ (p : X ⟶ Y) (f : M ⟶ Y),
         (∃ sH : Rep.res H.subtype Y ⟶ Rep.res H.subtype X,
           sH ≫ (Rep.resFunctor H.subtype).map p = 𝟙 (Rep.res H.subtype Y)) →
         ∃ g : M ⟶ X, g ≫ p = f,
       ∃ π : Rep.coind H.subtype (Rep.res H.subtype M) ⟶ M,
         (Rep.resCoindAdjunction.{max u w} k H.subtype).unit.app M ≫ π = 𝟙 M,
       ∃ φ : Rep.res H.subtype M ⟶ Rep.res H.subtype M, relTrace H φ = 𝟙 M] := by
  tfae_have 1 ↔ 2 := isRelProjective_iff_exists_retract_ind
  tfae_have 1 ↔ 3 := isRelProjective_iff_forall_lifting
  tfae_have 1 ↔ 4 := isRelProjective_iff_exists_retraction_coind
  tfae_have 1 ↔ 5 := isRelProjective_iff_exists_relTrace_eq_id
  tfae_finish

end HigmanCriterion

section ClosureAndMaschke

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

/-- Every representation `M : Rep k G` is relatively `⊤`-projective. -/
theorem isRelProjective_top (M : Rep.{max u v w} k G) : M.IsRelProjective ⊤ := by
  rw [isRelProjective_iff_forall_lifting]
  intro X Y p f ⟨sT, hsT⟩
  have hsurj : Function.Surjective (⊤ : Subgroup G).subtype :=
    fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  let sG : Y ⟶ X := Rep.liftHomOfSurj (⊤ : Subgroup G).subtype hsurj sT
  refine ⟨f ≫ sG, ?_⟩
  rw [Category.assoc]
  have hsG : sG ≫ p = 𝟙 Y := by
    refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
    have hlin := congrArg (fun φ : Rep.res (⊤ : Subgroup G).subtype Y ⟶
      Rep.res (⊤ : Subgroup G).subtype Y ↦ φ.hom.toLinearMap) hsT
    exact hlin
  rw [hsG, Category.comp_id]

/-- Every induced representation `Rep.ind H.subtype A` is relatively `H`-projective. -/
theorem isRelProjective_ind (H : Subgroup G) (A : Rep.{max u v w} k H) :
    (Rep.ind H.subtype A).IsRelProjective H :=
  isRelProjective_iff_exists_retract_ind.mpr ⟨A, 𝟙 _, 𝟙 _, Category.id_comp _⟩

/-- Subgroup monotonicity of relative projectivity: if `K ≤ H ≤ G` (with no finiteness assumptions
on `K` or `H`) and `M` is relatively `K`-projective, then `M` is relatively `H`-projective. -/
theorem IsRelProjective.mono {K H : Subgroup G} (hKH : K ≤ H) {M : Rep.{max u v w} k G}
    (hM : M.IsRelProjective K) : M.IsRelProjective H := by
  rw [isRelProjective_iff_forall_lifting] at hM ⊢
  intro X Y p f ⟨sH, hsH⟩
  refine hM p f ⟨Rep.ofHom ⟨sH.hom.toLinearMap, fun x ↦ by
    ext y
    exact Rep.hom_comm_apply sH ⟨x.val, hKH x.property⟩ y⟩, ?_⟩
  refine Rep.hom_ext (Representation.IntertwiningMap.ext ?_)
  have hlin := congrArg (fun φ : Rep.res H.subtype Y ⟶
    Rep.res H.subtype Y ↦ φ.hom.toLinearMap) hsH
  exact hlin

/-- Relative `H`-projectivity is inherited by retracts in `Rep k G`. -/
theorem IsRelProjective.of_retract {H : Subgroup G} {M N : Rep.{max u v w} k G}
    (i : M ⟶ N) (r : N ⟶ M) (hir : i ≫ r = 𝟙 M) (hN : N.IsRelProjective H) :
    M.IsRelProjective H := by
  obtain ⟨A, iN, rN, hN_ret⟩ := isRelProjective_iff_exists_retract_ind.mp hN
  refine isRelProjective_iff_exists_retract_ind.mpr ⟨A, i ≫ iN, rN ≫ r, ?_⟩
  rw [Category.assoc, ← Category.assoc iN, hN_ret, Category.id_comp, hir]

/-- Relative `H`-projectivity is preserved along isomorphisms in `Rep k G`. -/
theorem IsRelProjective.of_iso {H : Subgroup G} {M N : Rep.{max u v w} k G}
    (e : M ≅ N) (hM : M.IsRelProjective H) : N.IsRelProjective H :=
  hM.of_retract e.inv e.hom e.inv_hom_id

/-- Isomorphic representations in `Rep k G` have the same relative `H`-projectivity. -/
theorem isRelProjective_congr {H : Subgroup G} {M N : Rep.{max u v w} k G} (e : M ≅ N) :
    M.IsRelProjective H ↔ N.IsRelProjective H :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Binary biproducts (direct sums) of relatively `H`-projective representations in `Rep k G` are
relatively `H`-projective. -/
theorem IsRelProjective.biprod {H : Subgroup G} {M N : Rep.{max u v w} k G}
    (hM : M.IsRelProjective H) (hN : N.IsRelProjective H) :
    (M ⊞ N).IsRelProjective H := by
  rw [isRelProjective_iff_forall_lifting] at hM hN ⊢
  intro X Y p f hp
  obtain ⟨gM, hgM⟩ := hM p (Limits.biprod.inl ≫ f) hp
  obtain ⟨gN, hgN⟩ := hN p (Limits.biprod.inr ≫ f) hp
  refine ⟨Limits.biprod.desc gM gN, Limits.biprod.hom_ext' _ _ ?_ ?_⟩
  · rw [← Category.assoc, Limits.biprod.inl_desc, hgM]
  · rw [← Category.assoc, Limits.biprod.inr_desc, hgN]

/-- **Invertible-index relative Maschke principle**: if `H ≤ G` has finite index and `(H.index : k)`
is a unit in `k`, then every representation `M : Rep k G` is relatively `H`-projective. -/
theorem isRelProjective_of_isUnit_index (H : Subgroup G) [H.FiniteIndex]
    (hH : IsUnit (H.index : k)) (M : Rep.{max u v w} k G) :
    M.IsRelProjective H := by
  obtain ⟨u, hu⟩ := hH
  refine isRelProjective_iff_exists_relTrace_eq_id.mpr ⟨(↑u⁻¹ : k) • 𝟙 (Rep.res H.subtype M), ?_⟩
  rw [map_smul, relTrace_id, ← Nat.cast_smul_eq_nsmul k, smul_smul, ← hu, Units.inv_mul, one_smul]

end ClosureAndMaschke

section SylowProjectivity

variable {k : Type u} {G : Type v} {p : ℕ} [Field k] [CharP k p] [Fact p.Prime]
  [Group G] [Finite G]

/-- **Sylow `p`-subgroup relative projectivity**: over a field `k` of prime characteristic `p`,
every representation `M : Rep k G` of a finite group `G` is relatively `P`-projective for any Sylow
`p`-subgroup `P : Sylow p G`. -/
theorem isRelProjective_sylow (P : Sylow p G) (M : Rep.{max u v w} k G) :
    M.IsRelProjective P.toSubgroup := by
  refine isRelProjective_of_isUnit_index P.toSubgroup (Ne.isUnit ?_) M
  rw [Ne, CharP.cast_eq_zero_iff k p]
  exact P.not_dvd_index

end SylowProjectivity

section Separation

/-- Positive modular separation witness: the regular representation of the cyclic group of order
`2` (`Multiplicative (ZMod 2)`) over `ZMod 2` is relatively `⊥`-projective. -/
theorem isRelProjective_bot_leftRegular_zmod_two :
    (Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2))).IsRelProjective ⊥ :=
  (isRelProjective_ind ⊥
    (Rep.trivial (ZMod 2) (⊥ : Subgroup (Multiplicative (ZMod 2))) (ZMod 2))).of_iso
    Rep.indBotIsoLeftRegular

/-- Nontrivial positive witness: there exists a nontrivial representation of
`Multiplicative (ZMod 2)` over `ZMod 2` that is relatively `⊥`-projective. -/
theorem exists_nontrivial_isRelProjective_bot :
    ∃ M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ M.IsRelProjective ⊥ :=
  ⟨Rep.leftRegular (ZMod 2) (Multiplicative (ZMod 2)), inferInstance,
    isRelProjective_bot_leftRegular_zmod_two⟩

/-- Negative modular separation witness: the one-dimensional trivial representation of
`Multiplicative (ZMod 2)` over `ZMod 2` is not relatively `⊥`-projective. -/
theorem not_isRelProjective_bot_trivial_zmod_two :
    ¬ (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).IsRelProjective ⊥ := by
  intro h
  obtain ⟨φ, hφ⟩ := isRelProjective_iff_exists_relTrace_eq_id.mp h
  have h1 := congrArg (fun f ↦ f.hom (1 : ZMod 2)) hφ
  simp only [Rep.hom_id, Representation.IntertwiningMap.id_apply] at h1
  have ht : Function.Bijective (fun g : Multiplicative (ZMod 2) ↦
      (g : Multiplicative (ZMod 2) ⧸ (⊥ : Subgroup (Multiplicative (ZMod 2))))) := by
    refine ⟨fun x y hxy ↦ ?_, QuotientGroup.mk_surjective⟩
    simpa [QuotientGroup.eq, Subgroup.mem_bot, mul_eq_one_iff_inv_eq] using hxy
  rw [relTrace_eq_sum_of_bijective ⊥ (fun g ↦ g) ht] at h1
  have hsum : ∑ g : Multiplicative (ZMod 2),
      (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).ρ g
        (φ.hom ((Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).ρ g⁻¹ (1 : ZMod 2))) =
      2 • φ.hom (1 : ZMod 2) := by
    change ∑ _ : Multiplicative (ZMod 2), φ.hom (1 : ZMod 2) = 2 • φ.hom (1 : ZMod 2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
  rw [hsum, ← Nat.cast_smul_eq_nsmul (ZMod 2)] at h1
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, zero_smul] at h1
  exact zero_ne_one h1

/-- Nontrivial negative witness: there exists a nontrivial representation of
`Multiplicative (ZMod 2)` over `ZMod 2` that is not relatively `⊥`-projective. -/
theorem exists_nontrivial_not_isRelProjective_bot :
    ∃ M : Rep.{0} (ZMod 2) (Multiplicative (ZMod 2)),
      Nontrivial M.V ∧ ¬ M.IsRelProjective ⊥ :=
  ⟨Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2), inferInstance,
    not_isRelProjective_bot_trivial_zmod_two⟩

end Separation

end

end Rep
