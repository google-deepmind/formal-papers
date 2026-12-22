module

public import PaperLib.GroupTheory.PGroup.Extraspecial

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Central-Product Functoriality and Iterated Central Powers

Functoriality, commutativity, associativity, and center computation for central products
`Group.CentralProduct`, together with the iterated central power construction `Group.centralPow`
($H^{\circ k}$) along a prime-order center.

## Main declarations

* `Group.mulEquiv_eq_of_natCard_eq_two`: uniqueness of isomorphisms between order-$2$ groups.
* `Group.centerEquivOfMulEquiv`, `Group.coe_centerEquivOfMulEquiv_apply`,
  `Group.coe_centerEquivOfMulEquiv_symm_apply`, `Group.centerMulEquivOfCardEqPrime`:
  canonical center isomorphisms.
* `Group.CentralProduct.congr`, `Group.CentralProduct.congr_mkHom`,
  `Group.CentralProduct.congrCenter`, `Group.CentralProduct.congrCenter_mkHom`,
  `Group.CentralProduct.congrCenterOfCardEqTwo`, `Group.CentralProduct.comm`,
  `Group.CentralProduct.comm_mkHom`, `Group.CentralProduct.center_eq_map_inl`,
  `Group.CentralProduct.natCard_center`, `Group.CentralProduct.centerInlEquiv`,
  `Group.CentralProduct.coe_centerInlEquiv_apply`, `Group.CentralProduct.centerInrEquiv`,
  `Group.CentralProduct.coe_centerInrEquiv_apply`, `Group.CentralProduct.assoc`:
  functoriality, commutativity, associativity, and center identification for central products.
* `Group.centralPow`, `Group.centralPow.instGroup`, `Group.centralPow.instFinite`,
  `Group.centralPow.zeroMulEquiv`, `Group.centralPow.oneMulEquiv`,
  `Group.centralPow.natCard_center`, `Group.centralPow.succMulEquiv`,
  `Group.centralPow.isExtraspecialPGroup`, `Group.centralPow.natCard_zero`,
  `Group.centralPow.natCard_mul_prime_pow`, `Group.centralPow.natCard`,
  `Group.centralPow.natCard_of_card_eq_prime_cube`:
  iterated central powers $H^{\circ k}$ along prime-order centers.

## References

* Mihai-Silviu Lazorec, *A set theoretic version of equations on groups*, arXiv:2603.27026
  (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement

universe u

private lemma map_center_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    (Subgroup.center G).map e.toMonoidHom = Subgroup.center G' := by
  ext y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ g'
    rw [← e.apply_symm_apply g', ← map_mul, ← map_mul, hx (e.symm g')]
  · intro hy
    refine ⟨e.symm y, fun g ↦ e.injective ?_, e.apply_symm_apply y⟩
    rw [map_mul, map_mul, e.apply_symm_apply, hy (e g)]

namespace Group

/-- Any two group isomorphisms between groups of cardinality $2$ are equal. -/
theorem mulEquiv_eq_of_natCard_eq_two {A B : Type*} [Group A] [Group B]
    (hA : Nat.card A = 2) (hB : Nat.card B = 2) (θ₁ θ₂ : A ≃* B) : θ₁ = θ₂ := by
  classical
  have _ : Finite A := Nat.finite_of_card_ne_zero (by omega)
  have _ : Finite B := Nat.finite_of_card_ne_zero (by omega)
  have _ : Fintype B := Fintype.ofFinite B
  have _ : Nontrivial B := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, hb⟩ := exists_ne (1 : B)
  have hB_eq : ∀ y : B, y = 1 ∨ y = b := fun y ↦ by
    have hsub : ({1, b} : Finset B).card = 2 := Finset.card_pair hb.symm
    have huniv : ({1, b} : Finset B) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [hsub, ← Nat.card_eq_fintype_card, hB])
    have hy : y ∈ ({1, b} : Finset B) := huniv ▸ Finset.mem_univ y
    simpa [Finset.mem_insert, Finset.mem_singleton] using hy
  ext a
  by_cases ha : a = 1
  · subst ha; simp
  · have h1 : θ₁ a ≠ 1 := fun h ↦ ha (θ₁.injective (h.trans (map_one θ₁).symm))
    have h2 : θ₂ a ≠ 1 := fun h ↦ ha (θ₂.injective (h.trans (map_one θ₂).symm))
    rcases hB_eq (θ₁ a) with h | h <;> [exact absurd h h1; skip]
    rcases hB_eq (θ₂ a) with h' | h' <;> [exact absurd h' h2; exact h.trans h'.symm]

/-- Center isomorphism $Z(G) \simeq_* Z(G')$ induced by a group isomorphism $e : G \simeq_* G'$.
-/
def centerEquivOfMulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    ↥(Subgroup.center G) ≃* ↥(Subgroup.center G') where
  toFun z := ⟨e z.val, Subgroup.mem_center_iff.mpr fun g' ↦ by
    rw [← e.apply_symm_apply g', ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property]⟩
  invFun w := ⟨e.symm w.val, Subgroup.mem_center_iff.mpr fun g ↦ e.injective <| by
    rw [map_mul, map_mul, e.apply_symm_apply, Subgroup.mem_center_iff.mp w.property]⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv w := Subtype.ext (e.apply_symm_apply w.val)
  map_mul' a b := Subtype.ext (map_mul e a.val b.val)

@[simp, grind =]
theorem coe_centerEquivOfMulEquiv_apply {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (z : Subgroup.center G) : (centerEquivOfMulEquiv e z : G') = e z.val := by
  rw [centerEquivOfMulEquiv]; rfl

@[simp, grind =]
theorem coe_centerEquivOfMulEquiv_symm_apply {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (w : Subgroup.center G') : ((centerEquivOfMulEquiv e).symm w : G) = e.symm w.val := by
  rw [centerEquivOfMulEquiv]; rfl

/-- Canonical isomorphism between two centers of prime order $p$ via chosen generators. -/
noncomputable def centerMulEquivOfCardEqPrime {p : ℕ} [Fact p.Prime]
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (h₁ : Nat.card ↥(Subgroup.center G₁) = p)
    (h₂ : Nat.card ↥(Subgroup.center G₂) = p) :
    ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  have hp : p.Prime := Fact.out
  have _ : Finite ↥(Subgroup.center G₁) := Nat.finite_of_card_ne_zero (h₁ ▸ hp.ne_zero)
  have _ : Finite ↥(Subgroup.center G₂) := Nat.finite_of_card_ne_zero (h₂ ▸ hp.ne_zero)
  have _ : Nontrivial ↥(Subgroup.center G₁) :=
    Finite.one_lt_card_iff_nontrivial.mp (h₁.symm ▸ hp.one_lt)
  have _ : Nontrivial ↥(Subgroup.center G₂) :=
    Finite.one_lt_card_iff_nontrivial.mp (h₂.symm ▸ hp.one_lt)
  let g₁ := Classical.choose (exists_ne (1 : Subgroup.center G₁))
  let hg₁ : g₁ ≠ 1 := Classical.choose_spec (exists_ne (1 : Subgroup.center G₁))
  let g₂ := Classical.choose (exists_ne (1 : Subgroup.center G₂))
  let hg₂ : g₂ ≠ 1 := Classical.choose_spec (exists_ne (1 : Subgroup.center G₂))
  have hord₁ : orderOf g₁ = p :=
    orderOf_eq_prime (by rw [← h₁]; exact pow_card_eq_one') hg₁
  have hord₂ : orderOf g₂ = p :=
    orderOf_eq_prime (by rw [← h₂]; exact pow_card_eq_one') hg₂
  have hgen₁ : ∀ x : ↥(Subgroup.center G₁), x ∈ Subgroup.zpowers g₁ := fun x ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers g₁)
      (by rw [Nat.card_zpowers, hord₁, h₁])).symm ▸ Subgroup.mem_top x
  have hgen₂ : ∀ x : ↥(Subgroup.center G₂), x ∈ Subgroup.zpowers g₂ := fun x ↦
    (Subgroup.eq_top_of_card_eq (Subgroup.zpowers g₂)
      (by rw [Nat.card_zpowers, hord₂, h₂])).symm ▸ Subgroup.mem_top x
  (zmodMulEquivOfGenerator hgen₁ h₁).symm.trans (zmodMulEquivOfGenerator hgen₂ h₂)

namespace CentralProduct

/-- Functorial isomorphism of central products induced by compatible factor isomorphisms. -/
noncomputable def congr {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂']
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {Z₁' : Subgroup G₁'} {Z₂' : Subgroup G₂'}
    {hZ₁ : Z₁ ≤ Subgroup.center G₁} {hZ₂ : Z₂ ≤ Subgroup.center G₂}
    {hZ₁' : Z₁' ≤ Subgroup.center G₁'} {hZ₂' : Z₂' ≤ Subgroup.center G₂'}
    {θ : Z₁ ≃* Z₂} {θ' : Z₁' ≃* Z₂'}
    (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (hmap₁ : Z₁.map e₁.toMonoidHom = Z₁')
    (hcompat : ∀ z : Z₁,
      e₂ (θ z : G₂) = (θ' ⟨e₁ z, hmap₁ ▸ ⟨z, z.property, rfl⟩⟩ : G₂')) :
    CentralProduct hZ₁ hZ₂ θ ≃* CentralProduct hZ₁' hZ₂' θ' := by
  let g : G₁ × G₂ ≃* G₁' × G₂' := MulEquiv.prodCongr e₁ e₂
  let pull (z' : Z₁') : Z₁ := ⟨e₁.symm z', by
    have hz' : (z' : G₁') ∈ Z₁.map e₁.toMonoidHom := by rw [hmap₁]; exact z'.property
    obtain ⟨w, hw, hwe⟩ := hz'
    rwa [← hwe, MulEquiv.coe_toMonoidHom, e₁.symm_apply_apply]⟩
  have hcompat' : ∀ z' : Z₁', e₂.symm (θ' z' : G₂') = (θ (pull z') : G₂) := fun z' ↦ by
    have hz' : (z' : G₁') ∈ Z₁.map e₁.toMonoidHom := by rw [hmap₁]; exact z'.property
    obtain ⟨z, hz, hze⟩ := hz'
    rw [show pull z' = ⟨z, hz⟩ from Subtype.ext (by simp [pull, ← hze])]
    apply e₂.injective; rw [e₂.apply_symm_apply]
    have hsub : z' = ⟨e₁ z, hmap₁ ▸ ⟨z, hz, rfl⟩⟩ := Subtype.ext hze.symm
    exact (congrArg (fun u : Z₁' ↦ (θ' u : G₂')) hsub).trans (hcompat ⟨z, hz⟩).symm
  have hmap : (Subgroup.centralProductDiag hZ₁ hZ₂ θ).map g.toMonoidHom =
      Subgroup.centralProductDiag hZ₁' hZ₂' θ' := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_map, Subgroup.mem_centralProductDiag_iff, MulEquiv.coe_toMonoidHom, g]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hxy⟩
      have hz' : (e₁ z : G₁') ∈ Z₁' := by rw [← hmap₁]; exact ⟨z, z.property, rfl⟩
      have hfst : e₁ z = x := congrArg Prod.fst hxy
      have hsnd : e₂ (θ z : G₂)⁻¹ = y := congrArg Prod.snd hxy
      refine ⟨⟨e₁ z, hz'⟩, Prod.ext ?_ ?_⟩
      · exact hfst
      · change (θ' ⟨e₁ z, hz'⟩ : G₂')⁻¹ = y
        rw [← hsnd, map_inv, hcompat z]
    · rintro ⟨z', hxy⟩
      have hfst : (z' : G₁') = x := congrArg Prod.fst hxy
      have hsnd : (θ' z' : G₂')⁻¹ = y := congrArg Prod.snd hxy
      refine ⟨(pull z', (θ (pull z') : G₂)⁻¹), ⟨pull z', rfl⟩, Prod.ext ?_ ?_⟩
      · change e₁ (e₁.symm z') = x; rw [e₁.apply_symm_apply, hfst]
      · change e₂ (θ (pull z') : G₂)⁻¹ = y; rw [map_inv, ← hcompat' z', e₂.apply_symm_apply, hsnd]
  exact QuotientGroup.congr _ _ g hmap

@[simp, grind =]
theorem congr_mkHom {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂']
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {Z₁' : Subgroup G₁'} {Z₂' : Subgroup G₂'}
    {hZ₁ : Z₁ ≤ Subgroup.center G₁} {hZ₂ : Z₂ ≤ Subgroup.center G₂}
    {hZ₁' : Z₁' ≤ Subgroup.center G₁'} {hZ₂' : Z₂' ≤ Subgroup.center G₂'}
    {θ : Z₁ ≃* Z₂} {θ' : Z₁' ≃* Z₂'}
    (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (hmap₁ : Z₁.map e₁.toMonoidHom = Z₁')
    (hcompat : ∀ z : Z₁,
      e₂ (θ z : G₂) = (θ' ⟨e₁ z, hmap₁ ▸ ⟨z, z.property, rfl⟩⟩ : G₂'))
    (p : G₁ × G₂) :
    congr e₁ e₂ hmap₁ hcompat (mkHom hZ₁ hZ₂ θ p) =
      mkHom hZ₁' hZ₂' θ' (e₁ p.1, e₂ p.2) := by
  rw [congr, mkHom_def, mkHom_def]
  exact QuotientGroup.congr_mk' _ _ _ _ p

/-- Functorial isomorphism of full-center central products induced by compatible factor
isomorphisms. -/
noncomputable def congrCenter {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂]
    [Group G₁'] [Group G₂'] {θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)}
    {θ' : ↥(Subgroup.center G₁') ≃* ↥(Subgroup.center G₂')}
    (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (hcompat : ∀ z : Subgroup.center G₁,
      e₂ (θ z : G₂) = (θ' (centerEquivOfMulEquiv e₁ z) : G₂')) :
    CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ ≃*
      CentralProduct (le_refl (Subgroup.center G₁')) (le_refl (Subgroup.center G₂')) θ' :=
  congr e₁ e₂ (map_center_mulEquiv e₁) fun z ↦
    (hcompat z).trans (congrArg (fun u ↦ (θ' u : G₂')) (Subtype.ext rfl))

@[simp, grind =]
theorem congrCenter_mkHom {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂]
    [Group G₁'] [Group G₂'] {θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)}
    {θ' : ↥(Subgroup.center G₁') ≃* ↥(Subgroup.center G₂')}
    (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (hcompat : ∀ z : Subgroup.center G₁,
      e₂ (θ z : G₂) = (θ' (centerEquivOfMulEquiv e₁ z) : G₂'))
    (p : G₁ × G₂) :
    congrCenter e₁ e₂ hcompat (mkHom (le_refl _) (le_refl _) θ p) =
      mkHom (le_refl _) (le_refl _) θ' (e₁ p.1, e₂ p.2) := by
  rw [congrCenter, congr_mkHom]

/-- Any pair of factor isomorphisms induces an isomorphism between full-center central products
when the centers have order $2$. -/
noncomputable def congrCenterOfCardEqTwo {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂]
    [Group G₁'] [Group G₂'] {θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)}
    {θ' : ↥(Subgroup.center G₁') ≃* ↥(Subgroup.center G₂')}
    (h₁ : Nat.card ↥(Subgroup.center G₁') = 2)
    (h₂ : Nat.card ↥(Subgroup.center G₂') = 2)
    (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂') :
    CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ ≃*
      CentralProduct (le_refl (Subgroup.center G₁')) (le_refl (Subgroup.center G₂')) θ' :=
  have h₁₀ : Nat.card ↥(Subgroup.center G₁) = 2 :=
    (Nat.card_congr (centerEquivOfMulEquiv e₁).toEquiv).trans h₁
  congrCenter e₁ e₂ fun z ↦ by
    let θc : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂') :=
      (centerEquivOfMulEquiv e₁).trans θ'
    let θd : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂') :=
      θ.trans (centerEquivOfMulEquiv e₂)
    have heq : θd = θc := mulEquiv_eq_of_natCard_eq_two h₁₀ h₂ θd θc
    exact congrArg Subtype.val (DFunLike.congr_fun heq z)

/-- Commutativity of central products: $G_1 \circ_\theta G_2 \simeq_* G_2 \circ_{\theta^{-1}} G_1$.
-/
def comm {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    CentralProduct hZ₁ hZ₂ θ ≃* CentralProduct hZ₂ hZ₁ θ.symm := by
  let e : G₁ × G₂ ≃* G₂ × G₁ :=
    { toEquiv := Equiv.prodComm G₁ G₂, map_mul' := fun _ _ ↦ rfl }
  have hmap : (Subgroup.centralProductDiag hZ₁ hZ₂ θ).map e.toMonoidHom =
      Subgroup.centralProductDiag hZ₂ hZ₁ θ.symm := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_map, Subgroup.mem_centralProductDiag_iff, MulEquiv.coe_toMonoidHom, e]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hxy⟩
      have hx : (θ z : G₂)⁻¹ = x := congrArg Prod.fst hxy
      have hy : (z : G₁) = y := congrArg Prod.snd hxy
      refine ⟨(θ z)⁻¹, Prod.ext hx ?_⟩
      simp [← hy]
    · rintro ⟨w, hxy⟩
      have hx : (w : G₂) = x := congrArg Prod.fst hxy
      have hy : (θ.symm w : G₁)⁻¹ = y := congrArg Prod.snd hxy
      refine ⟨((θ.symm w : G₁)⁻¹, (w : G₂)), ⟨(θ.symm w)⁻¹, Prod.ext rfl ?_⟩,
        Prod.ext hx hy⟩
      simp
  exact QuotientGroup.congr _ _ e hmap

@[simp, grind =]
theorem comm_mkHom {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (p : G₁ × G₂) :
    comm hZ₁ hZ₂ θ (mkHom hZ₁ hZ₂ θ p) = mkHom hZ₂ hZ₁ θ.symm (p.2, p.1) := by
  rw [comm, mkHom_def, mkHom_def]
  rfl

private lemma mkHom_eq_inl_mul_inr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} (hZ₁ : Z₁ ≤ Subgroup.center G₁)
    (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) (a : G₁) (b : G₂) :
    mkHom hZ₁ hZ₂ θ (a, b) = inl hZ₁ hZ₂ θ a * inr hZ₁ hZ₂ θ b := by
  rw [inl_apply, inr_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

/-- The center of a full-center central product $G_1 \circ_\theta G_2$ equals $\iota_1(Z(G_1))$. -/
theorem center_eq_map_inl {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ) =
      (Subgroup.center G₁).map (inl (le_refl _) (le_refl _) θ) := by
  let π := mkHom (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let ι₁ := inl (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let ι₂ := inr (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ
  let C := (Subgroup.center G₁).map ι₁
  have hmap_prod : ((Subgroup.center G₁).prod (Subgroup.center G₂)).map π = C := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨z₁, z₂⟩, ⟨hz₁, hz₂⟩, rfl⟩
      change π (z₁, z₂) ∈ C; rw [mkHom_eq_inl_mul_inr]
      have hι₂ : ι₂ z₂ = ι₁ (θ.symm ⟨z₂, hz₂⟩ : G₁) := by
        simpa [ι₁, ι₂] using
          (inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ (θ.symm ⟨z₂, hz₂⟩)).symm
      exact hι₂ ▸ mul_mem ⟨z₁, hz₁, rfl⟩ ⟨_, (θ.symm ⟨z₂, hz₂⟩).property, rfl⟩
    · rintro _ ⟨z₁, hz₁, rfl⟩
      exact ⟨(z₁, 1), ⟨hz₁, one_mem _⟩, by change π (z₁, 1) = ι₁ z₁; rw [inl_apply]⟩
  refine le_antisymm ?_ ?_
  · intro q hq; obtain ⟨⟨g₁, g₂⟩, rfl⟩ := mkHom_surjective _ _ θ q
    have hg₁ : g₁ ∈ Subgroup.center G₁ := Subgroup.mem_center_iff.mpr fun x₁ ↦ by
      have h1 : ⁅π (g₁, g₂), ι₁ x₁⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq (ι₁ x₁)).symm
      rw [inl_apply, ← map_commutatorElement, show ⁅(g₁, g₂), (x₁, (1 : G₂))⁆ = (⁅g₁, x₁⁆, 1) from
        Prod.ext rfl (commutatorElement_one_right g₂), ← inl_apply] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp
        ((injective_iff_map_eq_one ι₁).mp (inl_injective _ _ θ) _ h1)).symm
    have hg₂ : g₂ ∈ Subgroup.center G₂ := Subgroup.mem_center_iff.mpr fun x₂ ↦ by
      have h1 : ⁅π (g₁, g₂), ι₂ x₂⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hq (ι₂ x₂)).symm
      rw [inr_apply, ← map_commutatorElement, show ⁅(g₁, g₂), ((1 : G₁), x₂)⁆ = (1, ⁅g₂, x₂⁆) from
        Prod.ext (commutatorElement_one_right g₁) rfl, ← inr_apply] at h1
      exact (commutatorElement_eq_one_iff_mul_comm.mp
        ((injective_iff_map_eq_one ι₂).mp (inr_injective _ _ θ) _ h1)).symm
    change π (g₁, g₂) ∈ C; rw [← hmap_prod]; exact ⟨(g₁, g₂), ⟨hg₁, hg₂⟩, rfl⟩
  · rintro _ ⟨z₁, hz₁, rfl⟩; refine Subgroup.mem_center_iff.mpr fun q ↦ by
      obtain ⟨⟨x₁, x₂⟩, rfl⟩ := mkHom_surjective _ _ θ q
      change π (x₁, x₂) * ι₁ z₁ = ι₁ z₁ * π (x₁, x₂); rw [mkHom_eq_inl_mul_inr]
      exact ((Commute.map (Subgroup.mem_center_iff.mp hz₁ x₁) ι₁).mul_left
        (commute_inl_inr _ _ θ z₁ x₂).symm).eq

/-- Unconditional center cardinality $|Z(G_1 \circ_\theta G_2)| = |Z(G_1)|$ for full-center
central products. -/
theorem natCard_center {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    Nat.card ↥(Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ)) = Nat.card ↥(Subgroup.center G₁) := by
  rw [center_eq_map_inl]
  exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (inl_injective _ _ θ)).toEquiv).symm

/-- Canonical isomorphism $Z(G_1) \simeq_* Z(G_1 \circ_\theta G_2)$ induced by `inl`. -/
noncomputable def centerInlEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    ↥(Subgroup.center G₁) ≃*
      ↥(Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
        (le_refl (Subgroup.center G₂)) θ)) :=
  (Subgroup.equivMapOfInjective (Subgroup.center G₁) (inl (le_refl _) (le_refl _) θ)
    (inl_injective _ _ θ)).trans (MulEquiv.subgroupCongr (center_eq_map_inl θ).symm)

@[simp, grind =]
theorem coe_centerInlEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) (z : Subgroup.center G₁) :
    (centerInlEquiv θ z : CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ) = inl (le_refl _) (le_refl _) θ z := by
  simp [centerInlEquiv]

/-- Canonical isomorphism $Z(G_2) \simeq_* Z(G_1 \circ_\theta G_2)$ induced by `inr`. -/
noncomputable def centerInrEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) :
    ↥(Subgroup.center G₂) ≃*
      ↥(Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
        (le_refl (Subgroup.center G₂)) θ)) :=
  θ.symm.trans (centerInlEquiv θ)

@[simp, grind =]
theorem coe_centerInrEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂)) (z : Subgroup.center G₂) :
    (centerInrEquiv θ z : CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ) = inr (le_refl _) (le_refl _) θ z := by
  rw [centerInrEquiv, MulEquiv.trans_apply, coe_centerInlEquiv_apply]
  simpa using inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ (θ.symm z)

private def prodMulHom {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* C) (g : B →* C) (hc : ∀ a b, Commute (f a) (g b)) : A × B →* C where
  toFun p := f p.1 * g p.2
  map_one' := by simp
  map_mul' a b := by
    change f (a.1 * b.1) * g (a.2 * b.2) = (f a.1 * g a.2) * (f b.1 * g b.2)
    rw [map_mul, map_mul, mul_assoc (f a.1), ← mul_assoc (f b.1), (hc b.1 a.2).eq,
      mul_assoc (g a.2), ← mul_assoc]

/-- Associativity of central products $(G_1 \circ G_2) \circ G_3 \simeq_* G_1 \circ (G_2 \circ G_3)$
when the central identifications commute. -/
noncomputable def assoc {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    (θ₁₂ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂))
    (θ₂₃ : ↥(Subgroup.center G₂) ≃* ↥(Subgroup.center G₃))
    (θL : ↥(Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ₁₂)) ≃* ↥(Subgroup.center G₃))
    (θR : ↥(Subgroup.center G₁) ≃*
      ↥(Subgroup.center (CentralProduct (le_refl (Subgroup.center G₂))
        (le_refl (Subgroup.center G₃)) θ₂₃)))
    (hL : ∀ z : Subgroup.center G₁, θL (centerInlEquiv θ₁₂ z) = θ₂₃ (θ₁₂ z))
    (hR : ∀ z : Subgroup.center G₁, θR z = centerInlEquiv θ₂₃ (θ₁₂ z)) :
    CentralProduct (le_refl (Subgroup.center (CentralProduct (le_refl (Subgroup.center G₁))
      (le_refl (Subgroup.center G₂)) θ₁₂))) (le_refl (Subgroup.center G₃)) θL ≃*
      CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center
        (CentralProduct (le_refl (Subgroup.center G₂)) (le_refl (Subgroup.center G₃)) θ₂₃)))
        θR := by
  let P₁₂ := CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ₁₂
  let P₂₃ := CentralProduct (le_refl (Subgroup.center G₂)) (le_refl (Subgroup.center G₃)) θ₂₃
  let PL := CentralProduct (le_refl (Subgroup.center P₁₂)) (le_refl (Subgroup.center G₃)) θL
  let PR := CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center P₂₃)) θR
  let ιL₁ : G₁ →* PR := inl (le_refl _) (le_refl _) θR
  let ιL₂ : G₂ →* PR := (inr (le_refl _) (le_refl _) θR).comp (inl (le_refl _) (le_refl _) θ₂₃)
  let ιL₃ : G₃ →* PR := (inr (le_refl _) (le_refl _) θR).comp (inr (le_refl _) (le_refl _) θ₂₃)
  let φ₁₂₀ := prodMulHom ιL₁ ιL₂ fun g₁ g₂ ↦ commute_inl_inr _ _ θR g₁ _
  have hker₁₂ : Subgroup.centralProductDiag (le_refl _) (le_refl _) θ₁₂ ≤ φ₁₂₀.ker := by
    intro p hp; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hp
    have hzR := inl_coe_eq_inr_theta (le_refl _) (le_refl _) θR z
    rw [hR z, coe_centerInlEquiv_apply] at hzR
    change ιL₁ z.val * ιL₂ (θ₁₂ z : G₂)⁻¹ = 1
    dsimp only [ιL₂]; rw [MonoidHom.comp_apply, hzR, map_inv, map_inv, mul_inv_cancel]
  let φ₁₂ : P₁₂ →* PR := QuotientGroup.lift _ φ₁₂₀ hker₁₂
  have hφ₁₂_mk (g₁ g₂) : φ₁₂ (mkHom (le_refl _) (le_refl _) θ₁₂ (g₁, g₂)) = ιL₁ g₁ * ιL₂ g₂ := by
    rw [mkHom_def]; rfl
  let φL₀ := prodMulHom φ₁₂ ιL₃ fun x g₃ ↦ by
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := mkHom_surjective _ _ θ₁₂ x; rw [hφ₁₂_mk]
    exact (commute_inl_inr _ _ θR g₁ _).mul_left
      ((commute_inl_inr _ _ θ₂₃ g₂ g₃).map (inr (le_refl _) (le_refl _) θR))
  have hkerL : Subgroup.centralProductDiag (le_refl _) (le_refl _) θL ≤ φL₀.ker := by
    intro p hp; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hp
    obtain ⟨z₁, rfl⟩ := (centerInlEquiv θ₁₂).surjective z
    have h1 : φ₁₂ (centerInlEquiv θ₁₂ z₁ : P₁₂) = ιL₂ (θ₁₂ z₁ : G₂) := by
      rw [coe_centerInlEquiv_apply, inl_apply, hφ₁₂_mk, map_one, mul_one]
      have h := inl_coe_eq_inr_theta (le_refl _) (le_refl _) θR z₁
      rwa [hR z₁, coe_centerInlEquiv_apply] at h
    have h2 : ιL₂ (θ₁₂ z₁ : G₂) = ιL₃ (θ₂₃ (θ₁₂ z₁) : G₃) := congrArg
      (inr (le_refl _) (le_refl _) θR) (inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ₂₃ (θ₁₂ z₁))
    change φ₁₂ _ * ιL₃ (θL (centerInlEquiv θ₁₂ z₁) : G₃)⁻¹ = 1
    rw [h1, h2, hL z₁, map_inv, mul_inv_cancel]
  let F : PL →* PR := QuotientGroup.lift _ φL₀ hkerL
  have hF_mk (x g₃) : F (mkHom (le_refl _) (le_refl _) θL (x, g₃)) = φ₁₂ x * ιL₃ g₃ := by
    rw [mkHom_def]; rfl
  let ιR₁ : G₁ →* PL := (inl (le_refl _) (le_refl _) θL).comp (inl (le_refl _) (le_refl _) θ₁₂)
  let ιR₂ : G₂ →* PL := (inl (le_refl _) (le_refl _) θL).comp (inr (le_refl _) (le_refl _) θ₁₂)
  let ιR₃ : G₃ →* PL := inr (le_refl _) (le_refl _) θL
  let ψ₂₃₀ := prodMulHom ιR₂ ιR₃ fun g₂ g₃ ↦ commute_inl_inr _ _ θL _ g₃
  have hker₂₃ : Subgroup.centralProductDiag (le_refl _) (le_refl _) θ₂₃ ≤ ψ₂₃₀.ker := by
    intro p hp; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hp
    let z₁ := θ₁₂.symm z
    have h12 : ιR₂ z.val = ιR₁ z₁.val := by
      have h := inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ₁₂ z₁
      rw [θ₁₂.apply_symm_apply] at h; exact (congrArg (inl (le_refl _) (le_refl _) θL) h).symm
    have h13 : ιR₁ z₁.val = ιR₃ (θ₂₃ z : G₃) := by
      have h := inl_coe_eq_inr_theta (le_refl _) (le_refl _) θL (centerInlEquiv θ₁₂ z₁)
      rwa [coe_centerInlEquiv_apply, hL z₁, θ₁₂.apply_symm_apply] at h
    change ιR₂ z.val * ιR₃ (θ₂₃ z : G₃)⁻¹ = 1; rw [h12, h13, map_inv, mul_inv_cancel]
  let ψ₂₃ : P₂₃ →* PL := QuotientGroup.lift _ ψ₂₃₀ hker₂₃
  have hψ₂₃_mk (g₂ g₃) : ψ₂₃ (mkHom (le_refl _) (le_refl _) θ₂₃ (g₂, g₃)) = ιR₂ g₂ * ιR₃ g₃ := by
    rw [mkHom_def]; rfl
  let ψR₀ := prodMulHom ιR₁ ψ₂₃ fun g₁ y ↦ by
    obtain ⟨⟨g₂, g₃⟩, rfl⟩ := mkHom_surjective _ _ θ₂₃ y; rw [hψ₂₃_mk]
    exact ((commute_inl_inr _ _ θ₁₂ g₁ g₂).map (inl (le_refl _) (le_refl _) θL)).mul_right
      (commute_inl_inr _ _ θL _ g₃)
  have hkerR : Subgroup.centralProductDiag (le_refl _) (le_refl _) θR ≤ ψR₀.ker := by
    intro p hp; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp hp
    have h12 : ιR₁ z.val = ιR₂ (θ₁₂ z : G₂) :=
      congrArg (inl (le_refl _) (le_refl _) θL) (inl_coe_eq_inr_theta (le_refl _) (le_refl _) θ₁₂ z)
    have hR2 : ψ₂₃ (θR z : P₂₃) = ιR₂ (θ₁₂ z : G₂) := by
      rw [hR z, coe_centerInlEquiv_apply, inl_apply, hψ₂₃_mk, map_one, mul_one]
    change ιR₁ z.val * ψ₂₃ (θR z : P₂₃)⁻¹ = 1; rw [h12, map_inv, hR2, mul_inv_cancel]
  let G : PR →* PL := QuotientGroup.lift _ ψR₀ hkerR
  have hG_mk (g₁ y) : G (mkHom (le_refl _) (le_refl _) θR (g₁, y)) = ιR₁ g₁ * ψ₂₃ y := by
    rw [mkHom_def]; rfl
  have hGF : ∀ x : PL, G (F x) = x := fun x ↦ by
    obtain ⟨⟨x₁₂, g₃⟩, rfl⟩ := mkHom_surjective _ _ θL x
    obtain ⟨⟨g₁, g₂⟩, rfl⟩ := mkHom_surjective _ _ θ₁₂ x₁₂
    rw [hF_mk, hφ₁₂_mk, map_mul, map_mul]
    have h1 : G (ιL₁ g₁) = ιR₁ g₁ := by dsimp only [ιL₁]; rw [inl_apply, hG_mk, map_one, mul_one]
    have h2 : G (ιL₂ g₂) = ιR₂ g₂ := by
      dsimp only [ιL₂]
      simp only [MonoidHom.comp_apply, inr_apply, inl_apply, hG_mk, hψ₂₃_mk, map_one, one_mul,
        mul_one]
    have h3 : G (ιL₃ g₃) = ιR₃ g₃ := by
      dsimp only [ιL₃]
      simp only [MonoidHom.comp_apply, inr_apply, inr_apply, hG_mk, hψ₂₃_mk, map_one, one_mul]
    rw [h1, h2, h3, show ιR₁ g₁ * ιR₂ g₂ = inl (le_refl _) (le_refl _) θL
      (mkHom (le_refl _) (le_refl _) θ₁₂ (g₁, g₂)) by
        rw [mkHom_eq_inl_mul_inr, map_mul]; rfl, ← mkHom_eq_inl_mul_inr]
  have hFG : ∀ y : PR, F (G y) = y := fun y ↦ by
    obtain ⟨⟨g₁, y₂₃⟩, rfl⟩ := mkHom_surjective _ _ θR y
    obtain ⟨⟨g₂, g₃⟩, rfl⟩ := mkHom_surjective _ _ θ₂₃ y₂₃
    rw [hG_mk, hψ₂₃_mk, map_mul, map_mul]
    have h1 : F (ιR₁ g₁) = ιL₁ g₁ := by
      dsimp only [ιR₁]
      simp only [MonoidHom.comp_apply, inl_apply, inl_apply, hF_mk, hφ₁₂_mk, map_one, mul_one]
    have h2 : F (ιR₂ g₂) = ιL₂ g₂ := by
      dsimp only [ιR₂]
      simp only [MonoidHom.comp_apply, inl_apply, inr_apply, hF_mk, hφ₁₂_mk, map_one, one_mul,
        mul_one]
    have h3 : F (ιR₃ g₃) = ιL₃ g₃ := by dsimp only [ιR₃]; rw [inr_apply, hF_mk, map_one, one_mul]
    rw [h1, h2, h3, show ιL₂ g₂ * ιL₃ g₃ = inr (le_refl _) (le_refl _) θR
      (mkHom (le_refl _) (le_refl _) θ₂₃ (g₂, g₃)) by
        rw [mkHom_eq_inl_mul_inr, map_mul]; rfl, ← mkHom_eq_inl_mul_inr]
  exact ⟨⟨F, G, hGF, hFG⟩, F.map_mul⟩

end CentralProduct

/-! ### Iterated Central Powers $H^{\circ k}$ -/

private structure CentralPowCell (p : ℕ) : Type (u + 1) where
  carrier : Type u
  group : Group carrier
  cardCenter : Nat.card ↥(@Subgroup.center carrier group) = p

private noncomputable def centralPowPosAux (H : Type u) [Group H] (p : ℕ) [Fact p.Prime]
    (hZ : Nat.card ↥(Subgroup.center H) = p) : ℕ → CentralPowCell.{u} p
  | 0 => ⟨H, inferInstance, hZ⟩
  | m + 1 =>
      let prev := centralPowPosAux H p hZ m
      let _ : Group prev.carrier := prev.group
      let θ := centerMulEquivOfCardEqPrime prev.cardCenter hZ
      ⟨CentralProduct (le_refl _) (le_refl _) θ, inferInstance,
        (CentralProduct.natCard_center θ).trans prev.cardCenter⟩

private noncomputable def centralPowAux (H : Type u) [Group H] (p : ℕ) [Fact p.Prime]
    (hZ : Nat.card ↥(Subgroup.center H) = p) : ℕ → Σ α : Type u, Group α
  | 0 => ⟨PUnit.{u + 1}, inferInstance⟩
  | m + 1 =>
      let cell := centralPowPosAux H p hZ m
      ⟨cell.carrier, cell.group⟩

private lemma centralPowPosAux_finite (H : Type u) [Group H] [Finite H] (p : ℕ) [Fact p.Prime]
    (hZ : Nat.card ↥(Subgroup.center H) = p) :
    ∀ m : ℕ, let _ := (centralPowPosAux H p hZ m).group;
      Finite (centralPowPosAux H p hZ m).carrier
  | 0 => by change Finite H; infer_instance
  | m + 1 => by
      let prev := centralPowPosAux H p hZ m
      let _ : Group prev.carrier := prev.group
      have _ : Finite prev.carrier := centralPowPosAux_finite H p hZ m
      change Finite (CentralProduct (le_refl _) (le_refl _) _)
      infer_instance

/-- Iterated central product $H^{\circ k}$ along the prime-order center $Z(H)$ of cardinality $p$:
`PUnit` at $k = 0$, $H$ at $k = 1$, and $H^{\circ m} \circ H$ at $k = m + 1$. -/
def centralPow (H : Type u) [Group H] (p : ℕ) [Fact p.Prime]
    (hZ : Nat.card ↥(Subgroup.center H) = p) (k : ℕ) : Type u :=
  (centralPowAux H p hZ k).1

namespace centralPow

variable (H : Type u) [Group H] (p : ℕ) [Fact p.Prime]
  (hZ : Nat.card ↥(Subgroup.center H) = p)

private def equivCell (k : ℕ) : centralPow H p hZ k ≃ (centralPowAux H p hZ k).1 := Equiv.refl _

/-- Canonical `Group` instance on `Group.centralPow H p hZ k`. -/
@[no_expose]
noncomputable instance instGroup (k : ℕ) : Group (centralPow H p hZ k) :=
  (centralPowAux H p hZ k).2

private noncomputable def mulEquivCell (k : ℕ) :
    let _ := (centralPowAux H p hZ k).2
    centralPow H p hZ k ≃* (centralPowAux H p hZ k).1 :=
  let _ := (centralPowAux H p hZ k).2
  { toEquiv := equivCell H p hZ k, map_mul' := fun _ _ ↦ rfl }

/-- Canonical `Finite` instance on `Group.centralPow H p hZ k` when `H` is finite. -/
instance instFinite [Finite H] : ∀ k : ℕ, Finite (centralPow H p hZ k)
  | 0 =>
      let _ : Finite PUnit.{u + 1} := inferInstance
      Finite.of_equiv PUnit.{u + 1} (equivCell H p hZ 0).symm
  | m + 1 =>
      have _ := centralPowPosAux_finite H p hZ m
      Finite.of_equiv (centralPowPosAux H p hZ m).carrier (equivCell H p hZ (m + 1)).symm

/-- Identification `Group.centralPow H p hZ 0 ≃* PUnit.{u + 1}`. -/
noncomputable def zeroMulEquiv : centralPow H p hZ 0 ≃* PUnit.{u + 1} :=
  mulEquivCell H p hZ 0

/-- Identification `Group.centralPow H p hZ 1 ≃* H`. -/
noncomputable def oneMulEquiv : centralPow H p hZ 1 ≃* H :=
  mulEquivCell H p hZ 1

/-- For every $k \ge 1$, the center of `Group.centralPow H p hZ k` has prime cardinality $p$. -/
theorem natCard_center {k : ℕ} (hk : 1 ≤ k) :
    Nat.card ↥(Subgroup.center (centralPow H p hZ k)) = p := by
  cases k with
  | zero => omega
  | succ m => exact (centralPowPosAux H p hZ m).cardCenter

/-- Inductive central-product decomposition
`Group.centralPow H p hZ (k + 1) ≃* CentralProduct (centralPow H p hZ k) H` for $k \ge 1$. -/
noncomputable def succMulEquiv {k : ℕ} (hk : 1 ≤ k) :
    centralPow H p hZ (k + 1) ≃*
      CentralProduct (le_refl (Subgroup.center (centralPow H p hZ k)))
        (le_refl (Subgroup.center H))
        (centerMulEquivOfCardEqPrime (natCard_center H p hZ hk) hZ) := by
  cases k with
  | zero => omega
  | succ m =>
      let prev := centralPowPosAux H p hZ m
      let _ : Group prev.carrier := prev.group
      let θ := centerMulEquivOfCardEqPrime prev.cardCenter hZ
      let e₁ : centralPow H p hZ (m + 1) ≃* prev.carrier :=
        { toEquiv := equivCell H p hZ (m + 1), map_mul' := fun _ _ ↦ rfl }
      let e₂ : centralPow H p hZ (m + 2) ≃* CentralProduct (le_refl _) (le_refl _) θ :=
        { toEquiv := equivCell H p hZ (m + 2), map_mul' := fun _ _ ↦ rfl }
      exact e₂.trans (CentralProduct.congrCenter e₁.symm (MulEquiv.refl H) fun z ↦ rfl)

/-- If $H$ is a finite extraspecial $p$-group, then every `Group.centralPow H p hZ k` ($k \ge 1$)
is an extraspecial $p$-group. -/
theorem isExtraspecialPGroup [Finite H] (hH : IsExtraspecialPGroup p H)
    {k : ℕ} (hk : 1 ≤ k) : IsExtraspecialPGroup p (centralPow H p hZ k) := by
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => exact hH.of_mulEquiv (oneMulEquiv H p hZ).symm
      | succ r =>
          have hprev := ih (by omega)
          exact (CentralProduct.isExtraspecialPGroup hprev hH
            (centerMulEquivOfCardEqPrime (natCard_center H p hZ (by omega)) hZ)).of_mulEquiv
            (succMulEquiv H p hZ (by omega)).symm

/-- `Group.centralPow H p hZ 0` has cardinality $1$. -/
theorem natCard_zero : Nat.card (centralPow H p hZ 0) = 1 := by
  rw [Nat.card_congr (zeroMulEquiv H p hZ).toEquiv, Nat.card_unique]

/-- Cardinality identity $|H^{\circ k}| \cdot p^{k - 1} = |H|^k$ for $k \ge 1$. -/
theorem natCard_mul_prime_pow {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (centralPow H p hZ k) * p ^ (k - 1) = Nat.card H ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp [Nat.card_congr (oneMulEquiv H p hZ).toEquiv]
      | succ r =>
          have hm1 : 1 ≤ r + 1 := by omega
          have hcp := CentralProduct.natCard_centralProduct_mul_natCard
            (le_refl (Subgroup.center (centralPow H p hZ (r + 1))))
            (le_refl (Subgroup.center H))
            (centerMulEquivOfCardEqPrime (natCard_center H p hZ hm1) hZ)
          rw [natCard_center H p hZ hm1,
            ← Nat.card_congr (succMulEquiv H p hZ hm1).toEquiv] at hcp
          calc Nat.card (centralPow H p hZ (r + 2)) * p ^ (r + 2 - 1)
              = (Nat.card (centralPow H p hZ (r + 2)) * p) * p ^ (r + 1 - 1) := by
                  rw [show r + 2 - 1 = (r + 1 - 1) + 1 by omega, pow_succ]; ring
            _ = (Nat.card (centralPow H p hZ (r + 1)) * p ^ (r + 1 - 1)) * Nat.card H := by
                  rw [hcp]; ring
            _ = Nat.card H ^ (r + 2) := by rw [ih hm1, ← pow_succ]

/-- When $|H| = p^{2m+1}$ (as for any finite extraspecial $p$-group $H$),
$|H^{\circ k}| = p^{2mk+1}$ for every $k \ge 1$. -/
theorem natCard {m : ℕ} (hHm : Nat.card H = p ^ (2 * m + 1)) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (centralPow H p hZ k) = p ^ (2 * m * k + 1) := by
  have hp : p.Prime := Fact.out
  have hmul := natCard_mul_prime_pow H p hZ hk; rw [hHm, ← pow_mul] at hmul
  refine Nat.mul_right_cancel (pow_pos hp.pos _) (hmul.trans ?_)
  rw [← pow_add]; congr 1
  cases k with
  | zero => omega
  | succ r => simp only [Nat.add_sub_cancel]; ring

/-- When $|H| = p^3$, $|H^{\circ k}| = p^{2k+1}$ for every $k \ge 1$. -/
theorem natCard_of_card_eq_prime_cube (hH3 : Nat.card H = p ^ 3) {k : ℕ} (hk : 1 ≤ k) :
    Nat.card (centralPow H p hZ k) = p ^ (2 * k + 1) := by
  simpa using natCard H p hZ (m := 1) (by simpa using hH3) hk

end centralPow
end Group
