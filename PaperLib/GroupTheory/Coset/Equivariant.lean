module

public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.Perm.FinThree.Basic
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equivariant Coset Functoriality, Normalizer Weyl Automorphisms, and Product Decompositions

This module develops equivariant functoriality, automorphism classification, and indexed product
decompositions for left-coset spaces `G ⧸ H` of arbitrary (not necessarily normal or finite-index)
subgroups `H ≤ G`:

1. **Covariant equivariant coset maps (`Subgroup.quotientMap`)**: the `f`-equivariant map
   `G ⧸ H →ₑ[f] G' ⧸ K` along `f : G →* G'` when `H ≤ K.comap f`, together with its identity,
   composition, `Subgroup.quotientMapOfLE`, and `QuotientGroup.map` compatibility laws.
2. **Injectivity, surjectivity, kernel-absorption descent, and non-normal congruence**:
   `Subgroup.quotientMap_injective_iff`, `Subgroup.quotientMap_surjective_iff`,
   `Subgroup.quotientMap_bijective_iff`, `Subgroup.quotientEquivOfComapEq`, surjective
   kernel-absorption descent `Subgroup.quotientEquivMapOfSurjective` when `f.ker ≤ H` without
   normality of `H`, and non-normal isomorphism congruence `Subgroup.quotientCongr`.
3. **Classification of `G`-equivariant coset maps**
   **(`Subgroup.equivariantQuotientHomEquivFixedPoints`)**: conjugation characterizations of
   `H`-fixed cosets in `G ⧸ K`, the evaluation bijection
   `(G ⧸ H →[G] G ⧸ K) ≃ MulAction.fixedPoints H (G ⧸ K)`, surjectivity and normalizer injectivity
   of `Subgroup.rightCosetEndo`, and bijectivity when `[Finite H]`.
4. **Weyl group isomorphism (`Subgroup.weylCentralizerMulEquiv`)**: canonical group isomorphism
   `N_G(H) ⧸ H ≃* C_{Sym(G ⧸ H)}(λ_H(G))` sending `n H` to right translation by `n⁻¹`, inverse
   characterization, and centralizer cardinality `H.relIndex N_G(H)`.
5. **Indexed product decomposition (`QuotientGroup.piEquiv`, `QuotientGroup.piMulEquiv`)**:
   equivariant bijection `((i : ι) → G i) ⧸ Subgroup.pi Set.univ H ≃ ((i : ι) → G i ⧸ H i)`,
   quotient group isomorphism when `[∀ i, (H i).Normal]`, and unconditional natural-number index
   multiplicativity `Subgroup.index_pi_univ` over `[Fintype ι]`.
6. **Concrete `[Nontrivial]` witnesses**: Weyl centralizer contrasts on `Equiv.Perm (Fin 3)` and an
   infinite-index surjective non-injective `G`-equivariant endomorphism on `TauCeti.AffineGroup ℚ`.

## Main declarations

- `Subgroup.quotientMap`, `AddSubgroup.quotientMap`, `Subgroup.quotientMap_mk`,
  `Subgroup.quotientMap_one`, `Subgroup.quotientMap_id`, `Subgroup.quotientMap_comp`,
  `Subgroup.quotientMap_id_eq_quotientMapOfLE`, `Subgroup.coe_quotientMap_eq_quotientGroupMap`.
- `Subgroup.quotientMap_injective_iff`, `Subgroup.quotientMap_surjective_iff`,
  `Subgroup.quotientMap_surjective_of_surjective`, `Subgroup.quotientMap_bijective_iff`,
  `Subgroup.quotientEquivOfComapEq`, `Subgroup.comap_map_eq_self_of_ker_le`,
  `Subgroup.quotientEquivMapOfSurjective`, `Subgroup.quotientCongr`.
- `Subgroup.mk_mem_fixedPoints_iff_le_map_conj`,
  `Subgroup.mk_mem_fixedPoints_iff_map_conj_inv_le`, `Subgroup.mk_mem_fixedPoints_iff`,
  `Subgroup.equivariantQuotientHomEquivFixedPoints`, `Subgroup.rightCosetEndo`,
  `Subgroup.rightCosetEndo_surjective`, `Subgroup.rightCosetEndo_injective_iff`,
  `Subgroup.rightCosetEndo_bijective_iff`, `Subgroup.bijective_of_equivariantEndo_of_finite`.
- `Subgroup.weylCentralizerMulEquiv`, `Subgroup.coe_weylCentralizerMulEquiv_apply_mk_apply`,
  `Subgroup.weylCentralizerMulEquiv_symm_apply`, `Subgroup.card_centralizer_range_toPerm_quotient`.
- `QuotientGroup.piEquiv`, `QuotientAddGroup.piEquiv`, `Subgroup.instNormalPi`,
  `QuotientGroup.piMulEquiv`, `QuotientAddGroup.piAddEquiv`, `Subgroup.index_pi_univ`.
- `Subgroup.subsingleton_centralizer_toPerm_closure_swap_fin_three`,
  `Subgroup.card_centralizer_toPerm_alternatingGroup_fin_three`,
  `Subgroup.ratAffineIntSubgroup`, `Subgroup.ratAffineHalfEndo`,
  `Subgroup.surjective_and_not_injective_ratAffineHalfEndo`,
  `Subgroup.exists_surjective_not_injective_equivariantEndo`.
-/

public section

open scoped Pointwise

namespace Subgroup

/-! ### 1. Covariant equivariant coset maps along group homomorphisms -/

section CovariantMap

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- Given `f : G →* G'` and subgroups `H ≤ G`, `K ≤ G'` with `H ≤ K.comap f`, the covariant
`f`-equivariant coset map `G ⧸ H →ₑ[f] G' ⧸ K` sending `(g : G ⧸ H)` to `(f g : G' ⧸ K)`. -/
@[to_additive
/-- Given `f : G →+ G'` and additive subgroups `H ≤ G`, `K ≤ G'` with `H ≤ K.comap f`, the
covariant `f`-equivariant coset map `G ⧸ H →ₑ[f] G' ⧸ K` sending `(g : G ⧸ H)` to
`(f g : G' ⧸ K)`. -/]
def quotientMap (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (h : H ≤ K.comap f) : G ⧸ H →ₑ[f] G' ⧸ K where
  toFun := Quotient.map' f fun a b hab ↦ QuotientGroup.leftRel_apply.mpr <| by
    simpa only [mem_comap, map_mul, map_inv] using h (QuotientGroup.leftRel_apply.mp hab)
  map_smul' x q := Quotient.inductionOn q fun g ↦ by
    change QuotientGroup.mk (f (x * g)) = f x • QuotientGroup.mk (f g)
    rw [map_mul, MulAction.Quotient.smul_mk, smul_eq_mul]

@[to_additive]
theorem quotientMap_def (f : G →* G') {H : Subgroup G} {K : Subgroup G'} (h : H ≤ K.comap f) :
    (quotientMap f h : G ⧸ H → G' ⧸ K) = Quotient.map' f fun a b hab ↦
      QuotientGroup.leftRel_apply.mpr <| by
        simpa only [mem_comap, map_mul, map_inv] using h (QuotientGroup.leftRel_apply.mp hab) :=
  (rfl)

@[to_additive (attr := simp, grind =)]
theorem quotientMap_mk (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (h : H ≤ K.comap f) (g : G) :
    quotientMap f h (g : G ⧸ H) = (f g : G' ⧸ K) := (rfl)

/-- `Subgroup.quotientMap` sends the base coset `(1 : G)` modulo `H` to `(1 : G')` modulo `K`. -/
@[to_additive]
theorem quotientMap_one (f : G →* G') {H : Subgroup G} {K : Subgroup G'} (h : H ≤ K.comap f) :
    quotientMap f h ((1 : G) : G ⧸ H) = ((1 : G') : G' ⧸ K) := by rw [quotientMap_mk, map_one]

@[to_additive (attr := simp)]
theorem quotientMap_id_apply {H : Subgroup G}
    (h : H ≤ H.comap (MonoidHom.id G) := (comap_id H).ge) (q : G ⧸ H) :
    quotientMap (MonoidHom.id G) h q = q := Quotient.inductionOn q fun _ ↦ rfl

/-- Along `MonoidHom.id G`, `Subgroup.quotientMap` equals `MulActionHom.id G` up to `ofEq`. -/
@[to_additive (attr := simp)]
theorem quotientMap_id {H : Subgroup G} (h : H ≤ H.comap (MonoidHom.id G) := (comap_id H).ge) :
    (quotientMap (MonoidHom.id G) h).ofEq MonoidHom.coe_id = MulActionHom.id G :=
  MulActionHom.ext (quotientMap_id_apply h)

/-- The underlying function of `Subgroup.quotientMap (MonoidHom.id G)` on `G ⧸ H` is `id`. -/
@[to_additive]
theorem coe_quotientMap_id {H : Subgroup G} (h : H ≤ H.comap (MonoidHom.id G) := (comap_id H).ge) :
    (quotientMap (MonoidHom.id G) h : G ⧸ H → G ⧸ H) = id := funext (quotientMap_id_apply h)

/-- Functoriality of `Subgroup.quotientMap` under composition of group homomorphisms. -/
@[to_additive]
theorem quotientMap_comp (f' : G' →* G'') (f : G →* G')
    {H : Subgroup G} {K : Subgroup G'} {L : Subgroup G''}
    (hK : K ≤ L.comap f') (hH : H ≤ K.comap f)
    (hHL : H ≤ L.comap (f'.comp f) :=
      hH.trans ((comap_mono hK).trans_eq (comap_comap L f' f))) :
    (quotientMap f' hK).comp (quotientMap f hH) (κ := ⟨(MonoidHom.coe_comp f' f).symm⟩) =
      quotientMap (f'.comp f) hHL :=
  MulActionHom.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

@[to_additive (attr := simp)]
theorem quotientMap_comp_apply (f' : G' →* G'') (f : G →* G')
    {H : Subgroup G} {K : Subgroup G'} {L : Subgroup G''}
    (hK : K ≤ L.comap f') (hH : H ≤ K.comap f)
    (hHL : H ≤ L.comap (f'.comp f) :=
      hH.trans ((comap_mono hK).trans_eq (comap_comap L f' f))) (q : G ⧸ H) :
    quotientMap f' hK (quotientMap f hH q) = quotientMap (f'.comp f) hHL q :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- Specializing `Subgroup.quotientMap` to `MonoidHom.id G` recovers `Subgroup.quotientMapOfLE`. -/
@[to_additive]
theorem quotientMap_id_eq_quotientMapOfLE {H K : Subgroup G} (hHK : H ≤ K)
    (h : H ≤ K.comap (MonoidHom.id G) := hHK.trans_eq (comap_id K).symm) :
    (quotientMap (MonoidHom.id G) h : G ⧸ H → G ⧸ K) = quotientMapOfLE hHK :=
  funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- When `H` and `K` are normal, `Subgroup.quotientMap f h` agrees with `QuotientGroup.map`. -/
@[to_additive]
theorem coe_quotientMap_eq_quotientGroupMap (f : G →* G')
    {H : Subgroup G} {K : Subgroup G'} [H.Normal] [K.Normal] (h : H ≤ K.comap f) :
    (quotientMap f h : G ⧸ H → G' ⧸ K) = QuotientGroup.map H K f h :=
  funext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

end CovariantMap

/-! ### 2. Injectivity, surjectivity, kernel-absorption descent, and non-normal congruence -/

section InjSurjDescent

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- `Subgroup.quotientMap f h : G ⧸ H →ₑ[f] G' ⧸ K` is injective iff `K.comap f = H`. -/
@[to_additive]
theorem quotientMap_injective_iff (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (h : H ≤ K.comap f) : Function.Injective (quotientMap f h) ↔ K.comap f = H := by
  refine ⟨fun hinj ↦ le_antisymm (fun x hx ↦ ?_) h, fun heq q₁ q₂ ↦ ?_⟩
  · have hmk : quotientMap f h (x : G ⧸ H) = quotientMap f h ((1 : G) : G ⧸ H) := by
      rw [quotientMap_mk, quotientMap_mk, map_one, QuotientGroup.eq, mul_one, inv_mem_iff]
      exact hx
    simpa only [QuotientGroup.eq, inv_one, one_mul] using (hinj hmk).symm
  · refine Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ ?_
    rw [quotientMap_mk, quotientMap_mk, QuotientGroup.eq, ← map_inv, ← map_mul, ← mem_comap,
      heq, ← QuotientGroup.eq] at hxy
    exact hxy

/-- `Subgroup.quotientMap f h : G ⧸ H →ₑ[f] G' ⧸ K` is surjective iff
`(f.range : Set G') * (K : Set G') = Set.univ`. -/
@[to_additive]
theorem quotientMap_surjective_iff (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (h : H ≤ K.comap f) :
    Function.Surjective (quotientMap f h) ↔ (f.range : Set G') * (K : Set G') = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  refine ⟨fun hsurj y ↦ ?_, fun hmul q ↦ ?_⟩
  · obtain ⟨q, hq⟩ := hsurj (y : G' ⧸ K)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [quotientMap_mk, QuotientGroup.eq] at hq
    exact Set.mem_mul.mpr ⟨f g, ⟨g, rfl⟩, (f g)⁻¹ * y, hq, mul_inv_cancel_left (f g) y⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨_, ⟨g, rfl⟩, k, hk, hy⟩ := Set.mem_mul.mp (hmul y)
    refine ⟨(g : G ⧸ H), ?_⟩
    rw [← hy, quotientMap_mk, QuotientGroup.eq, inv_mul_cancel_left]; exact hk

/-- Surjectivity of `f : G →* G'` implies surjectivity of `Subgroup.quotientMap f h`. -/
@[to_additive]
theorem quotientMap_surjective_of_surjective {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} {K : Subgroup G'} (h : H ≤ K.comap f) :
    Function.Surjective (quotientMap f h) := fun q ↦ by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨(g : G ⧸ H), rfl⟩

/-- `Subgroup.quotientMap f h` is bijective iff `K.comap f = H` and
`(f.range : Set G') * (K : Set G') = Set.univ`. -/
@[to_additive]
theorem quotientMap_bijective_iff (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (h : H ≤ K.comap f) :
    Function.Bijective (quotientMap f h) ↔
      K.comap f = H ∧ (f.range : Set G') * (K : Set G') = Set.univ :=
  and_congr (quotientMap_injective_iff f h) (quotientMap_surjective_iff f h)

/-- Equivalence `G ⧸ H ≃ G' ⧸ K` induced by `f : G →* G'` when `K.comap f = H` and
`(f.range : Set G') * (K : Set G') = Set.univ`. -/
@[to_additive
/-- Equivalence `G ⧸ H ≃ G' ⧸ K` induced by `f : G →+ G'` when `K.comap f = H` and
`(f.range : Set G') + (K : Set G') = Set.univ`. -/]
noncomputable def quotientEquivOfComapEq (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (hcomap : K.comap f = H) (hmul : (f.range : Set G') * (K : Set G') = Set.univ) :
    G ⧸ H ≃ G' ⧸ K :=
  Equiv.ofBijective (quotientMap f hcomap.ge)
    ((quotientMap_bijective_iff f hcomap.ge).mpr ⟨hcomap, hmul⟩)

@[to_additive]
theorem quotientEquivOfComapEq_def (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (hcomap : K.comap f = H) (hmul : (f.range : Set G') * (K : Set G') = Set.univ) :
    quotientEquivOfComapEq f hcomap hmul = Equiv.ofBijective (quotientMap f hcomap.ge)
      ((quotientMap_bijective_iff f hcomap.ge).mpr ⟨hcomap, hmul⟩) := (rfl)

@[to_additive (attr := simp)]
theorem quotientEquivOfComapEq_mk (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (hcomap : K.comap f = H) (hmul : (f.range : Set G') * (K : Set G') = Set.univ) (g : G) :
    quotientEquivOfComapEq f hcomap hmul (g : G ⧸ H) = (f g : G' ⧸ K) := (rfl)

/-- `Subgroup.quotientEquivOfComapEq` is `f`-equivariant for the left group actions. -/
@[to_additive]
theorem quotientEquivOfComapEq_smul (f : G →* G') {H : Subgroup G} {K : Subgroup G'}
    (hcomap : K.comap f = H) (hmul : (f.range : Set G') * (K : Set G') = Set.univ)
    (x : G) (q : G ⧸ H) :
    quotientEquivOfComapEq f hcomap hmul (x • q) =
      f x • quotientEquivOfComapEq f hcomap hmul q :=
  map_smulₛₗ (quotientMap f hcomap.ge) x q

/-- Under `K.comap f = H` and `(f.range : Set G') * (K : Set G') = Set.univ`, indices coincide. -/
@[to_additive]
theorem index_eq_of_comap_eq_of_range_mul_eq_univ (f : G →* G') {H : Subgroup G}
    {K : Subgroup G'} (hcomap : K.comap f = H)
    (hmul : (f.range : Set G') * (K : Set G') = Set.univ) : H.index = K.index :=
  Nat.card_congr (quotientEquivOfComapEq f hcomap hmul)

/-- Kernel absorption for subgroup images: if `f.ker ≤ H`, then `(H.map f).comap f = H`. -/
@[to_additive]
theorem comap_map_eq_self_of_ker_le {f : G →* G'} {H : Subgroup G} (hker : f.ker ≤ H) :
    (H.map f).comap f = H := by rw [comap_map_eq, sup_eq_left]; exact hker

/-- Surjective kernel-absorption descent without normality: if `f : G →* G'` is surjective and
`f.ker ≤ H`, then `Subgroup.quotientMap` induces a bijection `G ⧸ H ≃ G' ⧸ H.map f`. -/
@[to_additive
/-- Surjective kernel-absorption descent for additive subgroups: if `f : G →+ G'` is surjective and
`f.ker ≤ H`, then `AddSubgroup.quotientMap` induces `G ⧸ H ≃ G' ⧸ H.map f`. -/]
noncomputable def quotientEquivMapOfSurjective {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) : G ⧸ H ≃ G' ⧸ H.map f :=
  Equiv.ofBijective (quotientMap f (le_comap_map f H))
    ⟨(quotientMap_injective_iff f (le_comap_map f H)).mpr (comap_map_eq_self_of_ker_le hker),
      quotientMap_surjective_of_surjective hf (le_comap_map f H)⟩

@[to_additive]
theorem quotientEquivMapOfSurjective_def {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) :
    quotientEquivMapOfSurjective hf hker = Equiv.ofBijective (quotientMap f (le_comap_map f H))
      ⟨(quotientMap_injective_iff f (le_comap_map f H)).mpr (comap_map_eq_self_of_ker_le hker),
        quotientMap_surjective_of_surjective hf (le_comap_map f H)⟩ := (rfl)

@[to_additive (attr := simp)]
theorem quotientEquivMapOfSurjective_mk {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) (g : G) :
    quotientEquivMapOfSurjective hf hker (g : G ⧸ H) = (f g : G' ⧸ H.map f) := (rfl)

@[to_additive (attr := simp)]
theorem quotientEquivMapOfSurjective_symm_mk {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) (g : G) :
    (quotientEquivMapOfSurjective hf hker).symm (f g : G' ⧸ H.map f) = (g : G ⧸ H) :=
  (quotientEquivMapOfSurjective hf hker).symm_apply_apply (g : G ⧸ H)

/-- `Subgroup.quotientEquivMapOfSurjective` is `f`-equivariant. -/
@[to_additive]
theorem quotientEquivMapOfSurjective_smul {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) (x : G) (q : G ⧸ H) :
    quotientEquivMapOfSurjective hf hker (x • q) =
      f x • quotientEquivMapOfSurjective hf hker q :=
  map_smulₛₗ (quotientMap f (le_comap_map f H)) x q

/-- If `f : G →* G'` is surjective and `f.ker ≤ H`, then `(H.map f).index = H.index`. -/
@[to_additive]
theorem index_map_eq_of_surjective_of_ker_le {f : G →* G'} (hf : Function.Surjective f)
    {H : Subgroup G} (hker : f.ker ≤ H) : (H.map f).index = H.index :=
  Nat.card_congr (quotientEquivMapOfSurjective hf hker).symm

/-- Non-normal coset congruence: any group isomorphism `e : G ≃* G'` carrying `H` onto `K`
(`H.map e = K`) induces a constructive `e`-equivariant bijection `G ⧸ H ≃ G' ⧸ K`. -/
@[to_additive
/-- Non-normal additive coset congruence: any additive group isomorphism `e : G ≃+ G'` carrying `H`
onto `K` (`H.map e = K`) induces a constructive `e`-equivariant bijection `G ⧸ H ≃ G' ⧸ K`. -/]
def quotientCongr (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) : G ⧸ H ≃ G' ⧸ K where
  toFun := quotientMap (e : G →* G') (he ▸ H.le_comap_map (e : G →* G'))
  invFun := quotientMap (e.symm : G' →* G) (he ▸ (H.map_equiv_eq_comap_symm e).le)
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change ((e.symm (e g) : G) : G ⧸ H) = (g : G ⧸ H); rw [e.symm_apply_apply]
  right_inv q := Quotient.inductionOn q fun y ↦ by
    change ((e (e.symm y) : G') : G' ⧸ K) = (y : G' ⧸ K); rw [e.apply_symm_apply]

@[to_additive]
theorem quotientCongr_def (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) :
    (quotientCongr e he : G ⧸ H → G' ⧸ K) =
      quotientMap (e : G →* G') (he ▸ H.le_comap_map (e : G →* G')) := (rfl)

@[to_additive (attr := simp)]
theorem quotientCongr_mk (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) (g : G) :
    quotientCongr e he (g : G ⧸ H) = (e g : G' ⧸ K) := (rfl)

/-- The inverse of `Subgroup.quotientCongr e he` sends `y K` to `e.symm y H`. -/
@[to_additive]
theorem quotientCongr_symm_mk (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) (y : G') :
    (quotientCongr e he).symm (y : G' ⧸ K) = (e.symm y : G ⧸ H) := (rfl)

@[to_additive (attr := simp)]
theorem quotientCongr_symm (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) :
    (quotientCongr e he).symm = quotientCongr e.symm ((map_symm_eq_iff_map_eq H).mpr he) := (rfl)

@[to_additive (attr := simp)]
theorem quotientCongr_refl {H : Subgroup G}
    (he : H.map (MulEquiv.refl G : G →* G) = H := map_id H) :
    quotientCongr (MulEquiv.refl G) he = Equiv.refl (G ⧸ H) :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- Transitivity of `Subgroup.quotientCongr` along a composite of group isomorphisms. -/
@[to_additive]
theorem quotientCongr_trans (e : G ≃* G') (e' : G' ≃* G'')
    {H : Subgroup G} {K : Subgroup G'} {L : Subgroup G''}
    (he : H.map (e : G →* G') = K) (he' : K.map (e' : G' →* G'') = L)
    (hee' : H.map (e.trans e' : G →* G'') = L := by
      rw [← MulEquiv.coe_monoidHom_trans, ← map_map, he, he']) :
    (quotientCongr e he).trans (quotientCongr e' he') = quotientCongr (e.trans e') hee' :=
  Equiv.ext fun q ↦ Quotient.inductionOn q fun _ ↦ rfl

/-- `Subgroup.quotientCongr e he` is `e`-equivariant for the left group actions. -/
@[to_additive]
theorem quotientCongr_smul (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) (g : G) (q : G ⧸ H) :
    quotientCongr e he (g • q) = e g • quotientCongr e he q :=
  map_smulₛₗ (quotientMap (e : G →* G') (he ▸ H.le_comap_map (e : G →* G'))) g q

/-- Any group isomorphism `e : G ≃* G'` carrying `H` onto `K` gives `K.index = H.index`. -/
@[to_additive]
theorem index_eq_of_mulEquiv_map_eq (e : G ≃* G') {H : Subgroup G} {K : Subgroup G'}
    (he : H.map (e : G →* G') = K) : K.index = H.index :=
  Nat.card_congr (quotientCongr e he).symm

end InjSurjDescent

/-! ### 3. Classification of `G`-equivariant coset maps `G ⧸ H →[G] G ⧸ K` -/

section EquivariantHom

variable {G : Type*} [Group G]

/-- A left coset `(a : G ⧸ K)` is fixed by `H` iff `∀ h ∈ H, a⁻¹ * h * a ∈ K`. -/
@[to_additive]
theorem mk_mem_fixedPoints_iff {H K : Subgroup G} {a : G} :
    (a : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔ ∀ h ∈ H, a⁻¹ * h * a ∈ K := by
  rw [MulAction.mem_fixedPoints]
  refine ⟨fun h x hx ↦ ?_, fun h ⟨x, hx⟩ ↦ ?_⟩
  · have hfix : (⟨x, hx⟩ : H) • (a : G ⧸ K) = (a : G ⧸ K) := h ⟨x, hx⟩
    change ((x * a : G) : G ⧸ K) = (a : G ⧸ K) at hfix
    rw [QuotientGroup.eq] at hfix
    have hinv : ((x * a)⁻¹ * a)⁻¹ = a⁻¹ * x * a := by group
    exact hinv ▸ inv_mem hfix
  · change ((x * a : G) : G ⧸ K) = (a : G ⧸ K)
    rw [QuotientGroup.eq]
    have hinv : (a⁻¹ * x * a)⁻¹ = (x * a)⁻¹ * a := by group
    exact hinv ▸ inv_mem (h x hx)

/-- `(a : G ⧸ K)` is `H`-fixed iff `H.map (MulAut.conj a⁻¹).toMonoidHom ≤ K`. -/
theorem mk_mem_fixedPoints_iff_map_conj_inv_le {H K : Subgroup G} {a : G} :
    (a : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔
      H.map (MulAut.conj a⁻¹).toMonoidHom ≤ K := by
  rw [mk_mem_fixedPoints_iff, map_le_iff_le_comap]
  exact ⟨fun h x hx ↦ by simpa [MulAut.conj_apply] using h x hx,
    fun h x hx ↦ by simpa [MulAut.conj_apply] using h hx⟩

/-- `(a : G ⧸ K)` is `H`-fixed iff `H ≤ K.map (MulAut.conj a).toMonoidHom`. -/
theorem mk_mem_fixedPoints_iff_le_map_conj {H K : Subgroup G} {a : G} :
    (a : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔
      H ≤ K.map (MulAut.conj a).toMonoidHom := by
  rw [mk_mem_fixedPoints_iff]
  refine ⟨fun h x hx ↦ ⟨a⁻¹ * x * a, h x hx, by simp [MulAut.conj_apply, mul_assoc]⟩,
    fun h x hx ↦ ?_⟩
  obtain ⟨k, hk, hxk⟩ := h hx
  have hk_eq : a⁻¹ * x * a = k := by
    simpa [MulAut.conj_apply, mul_assoc] using congrArg (fun z ↦ a⁻¹ * z * a) hxk.symm
  exact hk_eq ▸ hk

/-- Evaluation at `((1 : G) : G ⧸ H)` gives an explicit bijection between `G`-equivariant maps
`G ⧸ H →[G] G ⧸ K` and `MulAction.fixedPoints H (G ⧸ K)`, with inverse `q ↦ (g H ↦ g • q)`. -/
@[to_additive
/-- Evaluation at `((0 : G) : G ⧸ H)` gives an explicit bijection between `G`-equivariant maps
`G ⧸ H →[G] G ⧸ K` and `AddAction.fixedPoints H (G ⧸ K)`. -/]
def equivariantQuotientHomEquivFixedPoints (H K : Subgroup G) :
    (G ⧸ H →[G] G ⧸ K) ≃ MulAction.fixedPoints H (G ⧸ K) where
  toFun φ := ⟨φ ((1 : G) : G ⧸ H), fun ⟨h, hh⟩ ↦ by
    have hh1 : h • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
      change ((h * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
      rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]; exact hh
    change h • φ ((1 : G) : G ⧸ H) = φ ((1 : G) : G ⧸ H)
    rw [← map_smul, hh1]⟩
  invFun q :=
    { toFun := fun p ↦ Quotient.liftOn' p (fun g ↦ g • q.val) fun g₁ g₂ hg ↦ by
        have hfix : (g₁⁻¹ * g₂) • q.val = q.val :=
          q.property ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hg⟩
        calc
          g₁ • q.val = g₁ • ((g₁⁻¹ * g₂) • q.val) := by rw [hfix]
          _ = g₂ • q.val := by rw [← mul_smul, mul_inv_cancel_left]
      map_smul' := fun x p ↦ Quotient.inductionOn p fun g ↦ mul_smul x g q.val }
  left_inv φ := MulActionHom.ext fun p ↦ Quotient.inductionOn p fun g ↦ by
    change g • φ ((1 : G) : G ⧸ H) = φ (g : G ⧸ H)
    rw [← map_smul]; change φ ((g * 1 : G) : G ⧸ H) = φ (g : G ⧸ H); rw [mul_one]
  right_inv q := Subtype.ext (one_smul G q.val)

@[to_additive (attr := simp)]
theorem coe_equivariantQuotientHomEquivFixedPoints_apply (H K : Subgroup G)
    (φ : G ⧸ H →[G] G ⧸ K) :
    (equivariantQuotientHomEquivFixedPoints H K φ : G ⧸ K) = φ ((1 : G) : G ⧸ H) := (rfl)

@[to_additive (attr := simp)]
theorem equivariantQuotientHomEquivFixedPoints_symm_apply_mk (H K : Subgroup G)
    (q : MulAction.fixedPoints H (G ⧸ K)) (g : G) :
    (equivariantQuotientHomEquivFixedPoints H K).symm q (g : G ⧸ H) = g • (q : G ⧸ K) := (rfl)

/-- For `a : G` with `∀ h ∈ H, a⁻¹ * h * a ∈ H`, right multiplication on coset representatives
defines a `G`-equivariant endomorphism `(g : G ⧸ H) ↦ ((g * a : G) : G ⧸ H)`. -/
@[to_additive
/-- For `a : G` with `∀ h ∈ H, -a + h + a ∈ H`, right translation on coset representatives defines
a `G`-equivariant endomorphism `(g : G ⧸ H) ↦ ((g + a : G) : G ⧸ H)`. -/]
def rightCosetEndo (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) :
    G ⧸ H →[G] G ⧸ H :=
  (equivariantQuotientHomEquivFixedPoints H H).symm ⟨(a : G ⧸ H), mk_mem_fixedPoints_iff.mpr ha⟩

@[to_additive]
theorem rightCosetEndo_def (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) :
    rightCosetEndo H a ha = (equivariantQuotientHomEquivFixedPoints H H).symm
      ⟨(a : G ⧸ H), mk_mem_fixedPoints_iff.mpr ha⟩ := (rfl)

@[to_additive (attr := simp, grind =)]
theorem rightCosetEndo_mk (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) (g : G) :
    rightCosetEndo H a ha (g : G ⧸ H) = ((g * a : G) : G ⧸ H) := (rfl)

/-- Every right-translation `G`-equivariant endomorphism `Subgroup.rightCosetEndo` is surjective. -/
@[to_additive]
theorem rightCosetEndo_surjective (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) :
    Function.Surjective (rightCosetEndo H a ha) := fun q ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨((g * a⁻¹ : G) : G ⧸ H), by rw [rightCosetEndo_mk, inv_mul_cancel_right]⟩

/-- `Subgroup.rightCosetEndo H a ha` is injective iff `a ∈ Subgroup.normalizer (H : Set G)`. -/
@[to_additive]
theorem rightCosetEndo_injective_iff (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) :
    Function.Injective (rightCosetEndo H a ha) ↔ a ∈ normalizer (H : Set G) := by
  rw [mem_normalizer_iff]
  refine ⟨fun hinj h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩, fun hnorm q₁ q₂ ↦ ?_⟩
  · have hmk : rightCosetEndo H a ha ((a * h * a⁻¹ : G) : G ⧸ H) =
        rightCosetEndo H a ha ((1 : G) : G ⧸ H) := by
      rw [rightCosetEndo_mk, rightCosetEndo_mk, inv_mul_cancel_right, one_mul, QuotientGroup.eq]
      have hid : (a * h)⁻¹ * a = h⁻¹ * a⁻¹ * a := by group
      rw [hid, inv_mul_cancel_right]; exact inv_mem hh
    simpa only [QuotientGroup.eq, inv_one, one_mul] using (hinj hmk).symm
  · have hmem := ha (a * h * a⁻¹) hh
    have hid : a⁻¹ * (a * h * a⁻¹) * a = h := by group
    exact hid ▸ hmem
  · refine Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ h12 ↦ ?_
    rw [rightCosetEndo_mk, rightCosetEndo_mk, QuotientGroup.eq] at h12
    rw [QuotientGroup.eq]
    have hconj : a * ((g₁ * a)⁻¹ * (g₂ * a)) * a⁻¹ = g₁⁻¹ * g₂ := by group
    exact hconj ▸ (hnorm ((g₁ * a)⁻¹ * (g₂ * a))).mp h12

/-- `Subgroup.rightCosetEndo H a ha` is bijective iff `a ∈ Subgroup.normalizer (H : Set G)`. -/
@[to_additive]
theorem rightCosetEndo_bijective_iff (H : Subgroup G) (a : G) (ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H) :
    Function.Bijective (rightCosetEndo H a ha) ↔ a ∈ normalizer (H : Set G) :=
  ⟨fun hbij ↦ (rightCosetEndo_injective_iff H a ha).mp hbij.1,
    fun hnorm ↦ ⟨(rightCosetEndo_injective_iff H a ha).mpr hnorm,
      rightCosetEndo_surjective H a ha⟩⟩

/-- When `H` is finite, every `G`-equivariant endomorphism `φ : G ⧸ H →[G] G ⧸ H` is bijective. -/
@[to_additive]
theorem bijective_of_equivariantEndo_of_finite {H : Subgroup G} [Finite H]
    (φ : G ⧸ H →[G] G ⧸ H) : Function.Bijective φ := by
  let q := equivariantQuotientHomEquivFixedPoints H H φ
  obtain ⟨a, ha_eq⟩ := QuotientGroup.mk_surjective (q : G ⧸ H)
  have ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H := mk_mem_fixedPoints_iff.mp (ha_eq.symm ▸ q.property)
  have hφ : φ = rightCosetEndo H a ha := (equivariantQuotientHomEquivFixedPoints H H).injective
    (Subtype.ext (by rw [rightCosetEndo_def, Equiv.apply_symm_apply]; exact ha_eq.symm))
  rw [hφ, rightCosetEndo_bijective_iff, mem_normalizer_iff]
  let f : H → H := fun h ↦ ⟨a⁻¹ * (h : G) * a, ha (h : G) h.property⟩
  have hf_surj : Function.Surjective f := Finite.surjective_of_injective fun h₁ h₂ heq ↦
    Subtype.ext <| by
      have hval : a⁻¹ * (h₁ : G) * a = a⁻¹ * (h₂ : G) * a := congrArg Subtype.val heq
      calc
        (h₁ : G) = a * (a⁻¹ * (h₁ : G) * a) * a⁻¹ := by group
        _ = a * (a⁻¹ * (h₂ : G) * a) * a⁻¹ := by rw [hval]
        _ = (h₂ : G) := by group
  refine fun h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hf_surj ⟨h, hh⟩
    have hk_val : a⁻¹ * (k : G) * a = h := congrArg Subtype.val hk
    have h_eq : a * h * a⁻¹ = (k : G) := by rw [← hk_val]; group
    exact h_eq ▸ k.property
  · have hmem := ha (a * h * a⁻¹) hh
    have hid : a⁻¹ * (a * h * a⁻¹) * a = h := by group
    exact hid ▸ hmem

end EquivariantHom

/-! ### 4. Weyl group isomorphism `N_G(H) / H ≃* C_{Sym(G/H)}(λ_H(G))` -/

section WeylCentralizer

variable {G : Type*} [Group G]

private def normalizerPerm (H : Subgroup G) (n : normalizer (H : Set G)) : Equiv.Perm (G ⧸ H) where
  toFun := Quotient.map' (fun g ↦ g * (n : G)⁻¹) fun g₁ g₂ hg ↦ by
    rw [QuotientGroup.leftRel_apply] at hg ⊢
    have hconj : (g₁ * (n : G)⁻¹)⁻¹ * (g₂ * (n : G)⁻¹) = (n : G) * (g₁⁻¹ * g₂) * (n : G)⁻¹ := by
      group
    exact hconj ▸ (mem_normalizer_iff.mp n.property (g₁⁻¹ * g₂)).mp hg
  invFun := Quotient.map' (fun g ↦ g * (n : G)) fun g₁ g₂ hg ↦ by
    rw [QuotientGroup.leftRel_apply] at hg ⊢
    have hconj : (n : G) * ((g₁ * (n : G))⁻¹ * (g₂ * (n : G))) * (n : G)⁻¹ = g₁⁻¹ * g₂ := by group
    exact (mem_normalizer_iff.mp n.property _).mpr (hconj ▸ hg)
  left_inv q := Quotient.inductionOn q fun g ↦ by
    change ((g * (n : G)⁻¹ * (n : G) : G) : G ⧸ H) = (g : G ⧸ H); rw [inv_mul_cancel_right]
  right_inv q := Quotient.inductionOn q fun g ↦ by
    change ((g * (n : G) * (n : G)⁻¹ : G) : G ⧸ H) = (g : G ⧸ H); rw [mul_inv_cancel_right]

private theorem normalizerPerm_mem_centralizer (H : Subgroup G) (n : normalizer (H : Set G)) :
    normalizerPerm H n ∈ centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H))) := by
  rw [mem_centralizer_iff]
  rintro _ ⟨g, rfl⟩
  ext q; refine Quotient.inductionOn q fun x ↦ ?_
  change ((g * (x * (n : G)⁻¹) : G) : G ⧸ H) = ((g * x * (n : G)⁻¹ : G) : G ⧸ H); rw [mul_assoc]

private def normalizerToCentralizerHom (H : Subgroup G) :
    normalizer (H : Set G) →*
      centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H))) where
  toFun n := ⟨normalizerPerm H n, normalizerPerm_mem_centralizer H n⟩
  map_one' := by
    ext q; refine Quotient.inductionOn q fun g ↦ ?_
    change ((g * (1 : G)⁻¹ : G) : G ⧸ H) = (g : G ⧸ H); rw [inv_one, mul_one]
  map_mul' n₁ n₂ := by
    ext q; refine Quotient.inductionOn q fun g ↦ ?_
    change ((g * ((n₁ : G) * (n₂ : G))⁻¹ : G) : G ⧸ H) =
      ((g * (n₂ : G)⁻¹ * (n₁ : G)⁻¹ : G) : G ⧸ H)
    rw [mul_inv_rev, mul_assoc]

private theorem ker_normalizerToCentralizerHom (H : Subgroup G) :
    (normalizerToCentralizerHom H).ker = H.subgroupOf (normalizer (H : Set G)) := by
  ext n
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Equiv.Perm.ext_iff, mem_subgroupOf]
  refine ⟨fun h ↦ ?_, fun hn q ↦ ?_⟩
  · have h1 : normalizerPerm H n ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := h ((1 : G) : G ⧸ H)
    change (((1 : G) * (n : G)⁻¹ : G) : G ⧸ H) = ((1 : G) : G ⧸ H) at h1
    rwa [one_mul, QuotientGroup.eq, inv_inv, mul_one] at h1
  · refine Quotient.inductionOn q fun g ↦ ?_
    change ((g * (n : G)⁻¹ : G) : G ⧸ H) = (g : G ⧸ H)
    rw [QuotientGroup.eq]
    have hid : (g * (n : G)⁻¹)⁻¹ * g = (n : G) := by group
    rwa [hid]

private def centralizerToEquivariantHom (H : Subgroup G)
    (σ : centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H)))) : G ⧸ H →[G] G ⧸ H where
  toFun := (σ : Equiv.Perm (G ⧸ H))
  map_smul' g q := (Equiv.Perm.ext_iff.mp (mem_centralizer_iff.mp σ.property _ ⟨g, rfl⟩) q).symm

private theorem surjective_normalizerToCentralizerHom (H : Subgroup G) :
    Function.Surjective (normalizerToCentralizerHom H) := fun σ ↦ by
  let φ : G ⧸ H →[G] G ⧸ H := centralizerToEquivariantHom H σ
  let q := equivariantQuotientHomEquivFixedPoints H H φ
  obtain ⟨a, ha_eq⟩ := QuotientGroup.mk_surjective (q : G ⧸ H)
  have ha : ∀ h ∈ H, a⁻¹ * h * a ∈ H := mk_mem_fixedPoints_iff.mp (ha_eq.symm ▸ q.property)
  have hφ : φ = rightCosetEndo H a ha := (equivariantQuotientHomEquivFixedPoints H H).injective
    (Subtype.ext (by rw [rightCosetEndo_def, Equiv.apply_symm_apply]; exact ha_eq.symm))
  have ha_norm : a ∈ normalizer (H : Set G) :=
    (rightCosetEndo_bijective_iff H a ha).mp (hφ ▸ (σ : Equiv.Perm (G ⧸ H)).bijective)
  refine ⟨⟨a⁻¹, inv_mem ha_norm⟩, Subtype.ext <| Equiv.Perm.ext fun p ↦ ?_⟩
  refine Quotient.inductionOn p fun g ↦ ?_
  change ((g * (a⁻¹)⁻¹ : G) : G ⧸ H) = φ (g : G ⧸ H)
  rw [inv_inv, hφ, rightCosetEndo_mk]

/-- **Weyl group isomorphism for equivariant coset automorphisms**: right translation by inverses
identifies the Weyl group `N_G(H) ⧸ H` (`normalizer (H : Set G) ⧸ H.subgroupOf (normalizer H)`)
isomorphically with `centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H)))`. -/
noncomputable def weylCentralizerMulEquiv (H : Subgroup G) :
    normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G)) ≃*
      centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H))) :=
  QuotientGroup.liftEquiv (H.subgroupOf (normalizer (H : Set G)))
    (surjective_normalizerToCentralizerHom H) (ker_normalizerToCentralizerHom H).symm

@[simp]
theorem coe_weylCentralizerMulEquiv_apply_mk_apply (H : Subgroup G)
    (n : normalizer (H : Set G)) (g : G) :
    (weylCentralizerMulEquiv H
        (n : normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G))) :
        Equiv.Perm (G ⧸ H)) (g : G ⧸ H) = ((g * (n : G)⁻¹ : G) : G ⧸ H) := (rfl)

/-- The inverse of `Subgroup.weylCentralizerMulEquiv H` sends any centralizing permutation `σ` with
`σ (1 : G ⧸ H) = (a : G ⧸ H)` (`a ∈ N_G(H)`) to the Weyl class of `a⁻¹`. -/
theorem weylCentralizerMulEquiv_symm_apply (H : Subgroup G)
    (σ : centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H))))
    (a : normalizer (H : Set G))
    (ha : (σ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H) = ((a : G) : G ⧸ H)) :
    (weylCentralizerMulEquiv H).symm σ =
      ((a⁻¹ : normalizer (H : Set G)) :
        normalizer (H : Set G) ⧸ H.subgroupOf (normalizer (H : Set G))) := by
  apply (weylCentralizerMulEquiv H).injective
  rw [MulEquiv.apply_symm_apply]
  ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [coe_weylCentralizerMulEquiv_apply_mk_apply, Subgroup.coe_inv, inv_inv]
  have hcomm := map_smul (centralizerToEquivariantHom H σ) g ((1 : G) : G ⧸ H)
  change (σ : Equiv.Perm (G ⧸ H)) ((g * 1 : G) : G ⧸ H) =
    g • (σ : Equiv.Perm (G ⧸ H)) ((1 : G) : G ⧸ H) at hcomm
  rwa [mul_one, ha, MulAction.Quotient.smul_coe, smul_eq_mul] at hcomm

/-- The natural-number cardinality of the centralizer of `λ_H(G)` in `Equiv.Perm (G ⧸ H)` equals
`H.relIndex (normalizer (H : Set G))`. -/
theorem card_centralizer_range_toPerm_quotient (H : Subgroup G) :
    Nat.card (centralizer (Set.range (MulAction.toPerm (α := G) (β := G ⧸ H)))) =
      H.relIndex (normalizer (H : Set G)) :=
  Nat.card_congr (weylCentralizerMulEquiv H).toEquiv.symm

end WeylCentralizer

/-! ### 5. Normal product instance and indexed product decomposition -/

/-- A coordinatewise product `Subgroup.pi s H` of normal subgroups is normal in `(i : ι) → G i`. -/
@[to_additive
/-- A coordinatewise product `AddSubgroup.pi s H` of normal additive subgroups is normal in
`(i : ι) → G i`. -/]
instance instNormalPi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (s : Set ι) (H : ∀ i, Subgroup (G i)) [hN : ∀ i, (H i).Normal] :
    (Subgroup.pi s H).Normal where
  conj_mem x hx g := by
    rw [Subgroup.mem_pi] at hx ⊢
    exact fun i hi ↦ (hN i).conj_mem (x i) (hx i hi) (g i)

end Subgroup

namespace QuotientGroup

section Pi

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Coordinatewise projection induces an equivariant bijection between
`((i : ι) → G i) ⧸ Subgroup.pi Set.univ H` and `(i : ι) → G i ⧸ H i` without normality of `H i`. -/
@[to_additive
/-- Coordinatewise projection induces an equivariant bijection between
`((i : ι) → G i) ⧸ AddSubgroup.pi Set.univ H` and `(i : ι) → G i ⧸ H i`. -/]
noncomputable def piEquiv (H : ∀ i, Subgroup (G i)) :
    ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H ≃ ((i : ι) → G i ⧸ H i) where
  toFun p := Quotient.liftOn' p (fun g i ↦ (g i : G i ⧸ H i)) fun x y hxy ↦ funext fun i ↦
    QuotientGroup.eq.mpr
      (((Subgroup.mem_pi Set.univ).mp (QuotientGroup.leftRel_apply.mp hxy)) i (Set.mem_univ i))
  invFun q := (((fun i ↦ (q i).out) : (i : ι) → G i) : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H)
  left_inv p := Quotient.inductionOn p fun g ↦ Quotient.sound' <| by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_pi]
    exact fun i _ ↦
      QuotientGroup.leftRel_apply.mp (Quotient.exact' (QuotientGroup.out_eq' (g i : G i ⧸ H i)))
  right_inv q := funext fun i ↦ QuotientGroup.out_eq' (q i)

@[to_additive]
theorem piEquiv_def (H : ∀ i, Subgroup (G i)) :
    (piEquiv H : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H → ((i : ι) → G i ⧸ H i)) =
      fun p ↦ Quotient.liftOn' p (fun g i ↦ (g i : G i ⧸ H i)) fun x y hxy ↦ by
        funext i
        exact QuotientGroup.eq.mpr
          (((Subgroup.mem_pi Set.univ).mp (QuotientGroup.leftRel_apply.mp hxy)) i
            (Set.mem_univ i)) := (rfl)

@[to_additive (attr := simp)]
theorem piEquiv_apply_mk (H : ∀ i, Subgroup (G i)) (g : (i : ι) → G i) :
    piEquiv H (g : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) = fun i ↦ (g i : G i ⧸ H i) := (rfl)

@[to_additive (attr := simp)]
theorem piEquiv_symm_apply (H : ∀ i, Subgroup (G i)) (q : (i : ι) → G i ⧸ H i) :
    (piEquiv H).symm q = (((fun i ↦ (q i).out) : (i : ι) → G i) :
      ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) := (rfl)

/-- The inverse of `QuotientGroup.piEquiv H` sends a tuple of cosets `fun i ↦ g i H i` to the
coset of `g` modulo `Subgroup.pi Set.univ H`. -/
@[to_additive]
theorem piEquiv_symm_apply_mk (H : ∀ i, Subgroup (G i)) (g : (i : ι) → G i) :
    (piEquiv H).symm (fun i ↦ (g i : G i ⧸ H i)) =
      (g : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) :=
  (piEquiv H).symm_apply_apply (g : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H)

/-- `QuotientGroup.piEquiv H` is equivariant with respect to the coordinatewise left action. -/
@[to_additive]
theorem piEquiv_smul (H : ∀ i, Subgroup (G i)) (x : (i : ι) → G i)
    (q : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) :
    piEquiv H (x • q) = fun i ↦ x i • piEquiv H q i :=
  Quotient.inductionOn q fun _ ↦ rfl

/-- When each `H i` is normal in `G i`, coordinatewise projection gives a canonical group
isomorphism `((i : ι) → G i) ⧸ Subgroup.pi Set.univ H ≃* ((i : ι) → G i ⧸ H i)`. -/
@[to_additive
/-- When each `H i` is normal in `G i`, coordinatewise projection gives a canonical additive group
isomorphism `((i : ι) → G i) ⧸ AddSubgroup.pi Set.univ H ≃+ ((i : ι) → G i ⧸ H i)`. -/]
noncomputable def piMulEquiv (H : ∀ i, Subgroup (G i)) [∀ i, (H i).Normal] :
    ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H ≃* ((i : ι) → G i ⧸ H i) where
  __ := piEquiv H
  map_mul' q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ rfl

@[to_additive]
theorem piMulEquiv_def (H : ∀ i, Subgroup (G i)) [∀ i, (H i).Normal] :
    (piMulEquiv H).toEquiv = piEquiv H := (rfl)

@[to_additive (attr := simp)]
theorem piMulEquiv_apply_mk (H : ∀ i, Subgroup (G i)) [∀ i, (H i).Normal] (g : (i : ι) → G i) :
    piMulEquiv H (g : ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) = fun i ↦ (g i : G i ⧸ H i) := (rfl)

@[to_additive (attr := simp)]
theorem piMulEquiv_symm_apply (H : ∀ i, Subgroup (G i)) [∀ i, (H i).Normal]
    (q : (i : ι) → G i ⧸ H i) :
    (piMulEquiv H).symm q = (((fun i ↦ (q i).out) : (i : ι) → G i) :
      ((i : ι) → G i) ⧸ Subgroup.pi Set.univ H) := (rfl)

end Pi

end QuotientGroup

namespace Subgroup

/-- Over any finite index type `ι`, `(Subgroup.pi Set.univ H).index = ∏ i, (H i).index`
unconditionally in `ℕ` (vanishing on both sides whenever some factor has infinite index). -/
@[to_additive]
theorem index_pi_univ {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    (H : ∀ i, Subgroup (G i)) : (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [index, ← Nat.card_pi]; exact Nat.card_congr (QuotientGroup.piEquiv H)

/-! ### 6. Concrete finite Weyl contrasts and infinite-index affine coset witnesses -/

end Subgroup

namespace TauCeti

/-- The rational affine group `TauCeti.AffineGroup ℚ` (`ℚ ⋊ ℚˣ`) is nontrivial. -/
instance instNontrivialAffineGroupRat : Nontrivial (AffineGroup ℚ) :=
  ⟨SemidirectProduct.inl (Multiplicative.ofAdd (0 : ℚ)),
   SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℚ)),
   fun h ↦ zero_ne_one (congrArg (fun g : AffineGroup ℚ ↦ g.left.toAdd) h)⟩

end TauCeti

namespace Subgroup

section Witnesses

private theorem closure_swap_zero_one_eq_stabilizer_two :
    closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))) =
      MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) := by
  have hswap : Equiv.swap (0 : Fin 3) 1 = Equiv.swap ((2 : Fin 3) + 1) ((2 : Fin 3) + 2) := by
    decide
  rw [hswap, TauCeti.stabilizer_perm_fin_three_eq_zpowers, zpowers_eq_closure]

/-- In `Equiv.Perm (Fin 3)`, the two-element transposition subgroup `⟨(0 1)⟩` has index `3`. -/
theorem index_closure_swap_zero_one_fin_three :
    (closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))).index = 3 := by
  rw [closure_swap_zero_one_eq_stabilizer_two]
  have hcard := TauCeti.card_stabilizer_perm_fin_three (2 : Fin 3)
  have hsix : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hmul := index_mul_card (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3))
  rw [hcard, hsix] at hmul; omega

/-- In `Equiv.Perm (Fin 3)`, the transposition subgroup `⟨(0 1)⟩` is self-normalizing. -/
theorem normalizer_closure_swap_zero_one_fin_three :
    normalizer
      (closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))) :
        Set (Equiv.Perm (Fin 3))) =
    closure {Equiv.swap (0 : Fin 3) 1} := by
  rw [closure_swap_zero_one_eq_stabilizer_two]
  ext σ; rw [mem_normalizer_iff]
  simp_rw [TauCeti.mem_stabilizer_perm_fin_three_iff (2 : Fin 3)]
  revert σ; decide

/-- Finite self-normalizing Weyl witness on `Equiv.Perm (Fin 3)`: for `H = ⟨(0 1)⟩`, the centralizer
of `λ_H(S_3)` in `Equiv.Perm (S_3 ⧸ H)` is a `Subsingleton`. -/
theorem subsingleton_centralizer_toPerm_closure_swap_fin_three :
    Subsingleton
      (centralizer
        (Set.range
          (MulAction.toPerm (α := Equiv.Perm (Fin 3))
            (β := Equiv.Perm (Fin 3) ⧸
              closure ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))))))) := by
  refine (Nat.card_eq_one_iff_unique.mp ?_).1
  rw [card_centralizer_range_toPerm_quotient, normalizer_closure_swap_zero_one_fin_three,
    relIndex_self]

/-- Finite normal Weyl witness on `Equiv.Perm (Fin 3)`: for `A_3 = alternatingGroup (Fin 3)`, the
centralizer of `λ_{A_3}(S_3)` in `Equiv.Perm (S_3 ⧸ A_3)` has order `2`. -/
theorem card_centralizer_toPerm_alternatingGroup_fin_three :
    Nat.card
      (centralizer
        (Set.range
          (MulAction.toPerm (α := Equiv.Perm (Fin 3))
            (β := Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3))))) = 2 := by
  rw [card_centralizer_range_toPerm_quotient, normalizer_eq_top, relIndex_top_right]
  have hcard := TauCeti.card_alternatingGroup_fin_three
  have hsix : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have hmul := index_mul_card (alternatingGroup (Fin 3))
  rw [hcard, hsix] at hmul; omega

/-- The integer-translation subgroup `{1} × ℤ ≤ ℚˣ ⋉ ℚ` inside `TauCeti.AffineGroup ℚ`. -/
def ratAffineIntSubgroup : Subgroup (TauCeti.AffineGroup ℚ) where
  carrier := {g | g.right = 1 ∧ ∃ n : ℤ, g.left.toAdd = (n : ℚ)}
  one_mem' := ⟨rfl, 0, by simp⟩
  mul_mem' {x y} := fun ⟨hx1, m, hxm⟩ ⟨hy1, n, hyn⟩ ↦
    ⟨by rw [SemidirectProduct.mul_right, hx1, hy1, mul_one], m + n, by
      rw [SemidirectProduct.mul_left, toAdd_mul, TauCeti.affineAction_apply_toAdd, hx1,
        Units.val_one, one_mul, hxm, hyn, Int.cast_add]⟩
  inv_mem' {x} := fun ⟨hx1, m, hxm⟩ ↦
    ⟨by rw [SemidirectProduct.inv_right, hx1, inv_one], -m, by
      rw [SemidirectProduct.inv_left, hx1, inv_one, map_one, MulAut.one_apply, toAdd_inv, hxm,
        Int.cast_neg]⟩

/-- Underlying carrier set of `Subgroup.ratAffineIntSubgroup`. -/
theorem coe_ratAffineIntSubgroup :
    (ratAffineIntSubgroup : Set (TauCeti.AffineGroup ℚ)) =
      {g | g.right = 1 ∧ ∃ n : ℤ, g.left.toAdd = (n : ℚ)} := (rfl)

@[simp, grind =]
theorem mem_ratAffineIntSubgroup_iff {g : TauCeti.AffineGroup ℚ} :
    g ∈ ratAffineIntSubgroup ↔ g.right = 1 ∧ ∃ n : ℤ, g.left.toAdd = (n : ℚ) := Iff.rfl

/-- `Subgroup.ratAffineIntSubgroup` has infinite index (`index = 0`) in `TauCeti.AffineGroup ℚ`. -/
theorem ratAffineIntSubgroup_index_eq_zero : ratAffineIntSubgroup.index = 0 := by
  have hinj : Function.Injective
      (fun k : ℕ ↦ ((SemidirectProduct.inr (Units.mk0 ((k : ℚ) + 1) (by positivity)) :
        TauCeti.AffineGroup ℚ) : TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup)) := by
    intro i j hij
    rw [QuotientGroup.eq, ← map_inv, ← map_mul, mem_ratAffineIntSubgroup_iff] at hij
    have hu := (inv_mul_eq_one.mp hij.1).symm
    have hq : (j : ℚ) + 1 = (i : ℚ) + 1 := congrArg Units.val hu
    exact Nat.cast_inj.mp (by linarith : (i : ℚ) = (j : ℚ))
  have : Infinite (TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup) := Infinite.of_injective _ hinj
  exact Nat.card_eq_zero_of_infinite

/-- The scaling element `a = (1/2, 0)` in `TauCeti.AffineGroup ℚ`. -/
def ratAffineHalf : TauCeti.AffineGroup ℚ :=
  SemidirectProduct.inr (Units.mk0 (1 / 2 : ℚ) (by norm_num))

theorem ratAffineHalf_def :
    ratAffineHalf = SemidirectProduct.inr (Units.mk0 (1 / 2 : ℚ) (by norm_num)) := (rfl)

/-- Conjugation by `Subgroup.ratAffineHalf⁻¹` maps `Subgroup.ratAffineIntSubgroup` into itself. -/
theorem ratAffineHalf_conj_mem :
    ∀ h ∈ ratAffineIntSubgroup, ratAffineHalf⁻¹ * h * ratAffineHalf ∈ ratAffineIntSubgroup := by
  intro h ⟨hright, n, hleft⟩
  rw [mem_ratAffineIntSubgroup_iff]
  have hprod : ratAffineHalf⁻¹ * h * ratAffineHalf =
      ⟨(TauCeti.affineAction ℚ (Units.mk0 (1 / 2 : ℚ) (by norm_num))⁻¹) h.left, 1⟩ := by
    ext <;> simp [ratAffineHalf_def, hright]
  rw [hprod]
  refine ⟨rfl, 2 * n, ?_⟩
  change (TauCeti.affineAction ℚ (Units.mk0 (1 / 2 : ℚ) (by norm_num))⁻¹ h.left).toAdd =
    ((2 * n : ℤ) : ℚ)
  rw [TauCeti.affineAction_apply_toAdd, hleft, Units.val_inv_eq_inv_val, Units.val_mk0,
    Int.cast_mul, Int.cast_ofNat]
  ring

/-- `Subgroup.ratAffineHalf` does not normalize `Subgroup.ratAffineIntSubgroup`. -/
theorem ratAffineHalf_not_mem_normalizer :
    ratAffineHalf ∉ normalizer (ratAffineIntSubgroup : Set (TauCeti.AffineGroup ℚ)) := by
  rw [mem_normalizer_iff]
  intro hnorm
  have hconj := (hnorm (SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℚ)))).mp ⟨rfl, 1, by simp⟩
  rcases (mem_ratAffineIntSubgroup_iff.mp hconj).2 with ⟨n, hn⟩
  have hval : (ratAffineHalf * SemidirectProduct.inl (Multiplicative.ofAdd (1 : ℚ)) *
      ratAffineHalf⁻¹).left.toAdd = (1 / 2 : ℚ) := by
    simp [ratAffineHalf_def, TauCeti.affineAction_apply_toAdd]
  rw [hval] at hn
  have h2 : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * (n : ℚ) = 1)
  omega

/-- The `G`-equivariant coset endomorphism `g H ↦ (g a) H` on
`TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup` induced by `a = (1/2, 0)`. -/
def ratAffineHalfEndo :
    TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup →[TauCeti.AffineGroup ℚ]
      TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup :=
  rightCosetEndo ratAffineIntSubgroup ratAffineHalf ratAffineHalf_conj_mem

theorem ratAffineHalfEndo_def :
    ratAffineHalfEndo = rightCosetEndo ratAffineIntSubgroup ratAffineHalf ratAffineHalf_conj_mem :=
  (rfl)

@[simp]
theorem ratAffineHalfEndo_mk (g : TauCeti.AffineGroup ℚ) :
    ratAffineHalfEndo (g : TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup) =
      ((g * ratAffineHalf : TauCeti.AffineGroup ℚ) :
        TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup) := (rfl)

/-- `Subgroup.ratAffineHalfEndo` is surjective yet fails to be injective on the infinite-index coset
space `TauCeti.AffineGroup ℚ ⧸ ratAffineIntSubgroup`. -/
theorem surjective_and_not_injective_ratAffineHalfEndo :
    Function.Surjective ratAffineHalfEndo ∧ ¬ Function.Injective ratAffineHalfEndo :=
  ⟨rightCosetEndo_surjective ratAffineIntSubgroup ratAffineHalf ratAffineHalf_conj_mem,
   fun hinj ↦ ratAffineHalf_not_mem_normalizer
     ((rightCosetEndo_injective_iff ratAffineIntSubgroup ratAffineHalf ratAffineHalf_conj_mem).mp
       hinj)⟩

/-- Concrete `[Nontrivial]` infinite-index witness showing that `[Finite H]` in
`Subgroup.bijective_of_equivariantEndo_of_finite` is indispensable: there exist a nontrivial group
`G`, an infinite-index subgroup `H ≤ G`, and a `G`-equivariant endomorphism
`φ : G ⧸ H →[G] G ⧸ H` satisfying `Function.Surjective φ ∧ ¬ Function.Injective φ`. -/
theorem exists_surjective_not_injective_equivariantEndo :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (H : Subgroup G)
      (φ : G ⧸ H →[G] G ⧸ H),
      H.index = 0 ∧ Function.Surjective φ ∧ ¬ Function.Injective φ :=
  ⟨TauCeti.AffineGroup ℚ, inferInstance, inferInstance, ratAffineIntSubgroup, ratAffineHalfEndo,
   ratAffineIntSubgroup_index_eq_zero,
   surjective_and_not_injective_ratAffineHalfEndo.1,
   surjective_and_not_injective_ratAffineHalfEndo.2⟩

end Witnesses

end Subgroup
