module

public import TauCeti.GroupTheory.SemidirectProduct

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.GroupTheory.QuotientGroup.MulAut

import Mathlib.Data.ZMod.Basic

/-!
# The Group Holomorph

For a group $G$, the **holomorph** $\mathrm{Hol}(G) = G \rtimes \mathrm{Aut}(G)$ is the external
semidirect product of $G$ with its automorphism group $\mathrm{Aut}(G)$ acting naturally on $G$.
An element $(g, \alpha) \in \mathrm{Hol}(G)$ acts faithfully and transitively on the underlying
carrier $G$ by Cayley-affine transformations $x \mapsto g \cdot \alpha(x)$. Under the resulting
permutation representation `Holomorph.toPerm`, $\mathrm{Hol}(G)$ embeds onto the normalizer of the
left regular subgroup in $\mathrm{Sym}(G)$, while $g \mapsto (g^{-1}, \mathrm{conj}(g))$ embeds $G$
as the opposing right regular subgroup commuting elementwise with left translations.

We establish the semidirect decomposition into `Holomorph.translationSubgroup` and
`Holomorph.autSubgroup`, construct the explicit computable isomorphism
`Holomorph.mulEquivNormalizer` onto the normalizer of `Holomorph.leftRegSubgroup` in
`Equiv.Perm G`, characterize the center of $\mathrm{Hol}(G)$, and develop functoriality under group
isomorphisms (`Holomorph.congr`) and quotients by characteristic subgroups
(`Holomorph.mapQuotient`). Finally, we give concrete nontrivial witnesses showing that the center
of $\mathrm{Hol}(G)$ can equal either $\top$ or $\bot$ on nontrivial groups.

## Main declarations

* `SemidirectProduct.mk_cardinal`, `SemidirectProduct.card_fintype`: set-theoretic cardinal
  and `Fintype` cardinality of semidirect products.
* `Holomorph`, `Holomorph.cardinalMk_eq`, `Holomorph.card_eq`, `Holomorph.card_pos`: the group
  holomorph $G \rtimes \mathrm{Aut}(G)$ and its set-theoretic, natural, and finite cardinalities.
* `Holomorph.instMulAction`, `Holomorph.instFaithfulSMul`, `Holomorph.instIsPretransitive`: the
  faithful transitive Cayley-affine action of $\mathrm{Hol}(G)$ on $G$.
* `Holomorph.toPerm`: the injective permutation representation
  $\mathrm{Hol}(G) \to \mathrm{Sym}(G)$.
* `Holomorph.translationSubgroup`, `Holomorph.autSubgroup`,
  `Holomorph.isComplement'_translationSubgroup_autSubgroup`: the canonical normal translation
  subgroup and complementary automorphism stabilizer of $1 \in G$.
* `Holomorph.rightRegHom`, `Holomorph.translationSubgroup_inf_range_rightRegHom`: the opposing
  right-regular embedding $g \mapsto (g^{-1}, \mathrm{conj}(g))$ and its intersection with left
  translations at $Z(G)$.
* `Holomorph.leftRegSubgroup`, `Holomorph.range_toPerm_eq_normalizer`,
  `Holomorph.mulEquivNormalizer`: realization of $\mathrm{Hol}(G)$ as the normalizer of the left
  regular subgroup in $\mathrm{Sym}(G)$.
* `Holomorph.mem_center_iff`, `Holomorph.left_mem_center_of_mem_center`,
  `Holomorph.center_eq_bot_of_center_eq_bot`: characterization of $Z(\mathrm{Hol}(G))$.
* `Holomorph.congr`, `Holomorph.mapQuotient`: functoriality under group isomorphisms and
  homomorphisms induced by characteristic quotients.
* `Holomorph.center_holomorph_multiplicative_zmod_two`,
  `Holomorph.center_holomorph_multiplicative_zmod_three`: nontrivial witnesses with
  $Z(\mathrm{Hol}(\mathbb{Z}/2\mathbb{Z})) = \top$ and
  $Z(\mathrm{Hol}(\mathbb{Z}/3\mathbb{Z})) = \bot$.

## Source correspondence

* `sec:holomorph-structure` — Semidirect product structure, cardinality, Cayley-affine action,
  complementary subgroups, and opposing right-regular embedding.
* `def:group-holomorph` — `Holomorph`, `Holomorph.instMulAction`, `Holomorph.toPerm`,
  `Holomorph.translationSubgroup`, `Holomorph.autSubgroup`.
* `thm:holomorph-cayley-normalizer` — `SemidirectProduct.mk_cardinal`,
  `SemidirectProduct.card_fintype`, `Holomorph.cardinalMk_eq`, `Holomorph.card_eq`,
  `Holomorph.card_pos`, `Holomorph.instFaithfulSMul`, `Holomorph.toPerm_injective`,
  `Holomorph.leftRegSubgroup`, `Holomorph.range_toPerm_eq_normalizer`,
  `Holomorph.mulEquivNormalizer`, `Holomorph.rightRegHom`,
  `Holomorph.translationSubgroup_inf_range_rightRegHom`.
* `thm:holomorph-center-and-functoriality` — `Holomorph.mem_center_iff`,
  `Holomorph.left_mem_center_of_mem_center`, `Holomorph.center_eq_bot_of_center_eq_bot`,
  `Holomorph.congr`, `Holomorph.mapQuotient`, `Holomorph.mem_ker_mapQuotient_iff`.
* `ex:holomorph-center-witnesses` — `Holomorph.center_holomorph_multiplicative_zmod_two`,
  `Holomorph.center_holomorph_multiplicative_zmod_three`.
* `rem:holomorph-centralizer-and-quotient` — contextual remarks on `Holomorph.rightRegHom`,
  `Holomorph.leftRegSubgroup`, `Holomorph.translationSubgroup`, and `Holomorph.mapQuotient`.
-/

public section

namespace SemidirectProduct

section Nontrivial

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- A semidirect product with a nontrivial normal factor is nontrivial. -/
instance instNontrivialLeft [Nontrivial N] : Nontrivial (N ⋊[φ] G) :=
  equivProd.nontrivial

/-- A semidirect product with a nontrivial acting factor is nontrivial. -/
instance instNontrivialRight [Nontrivial G] : Nontrivial (N ⋊[φ] G) :=
  equivProd.nontrivial

end Nontrivial

section Cardinal

universe u v

variable {N : Type u} {G : Type v} [Group N] [Group G] {φ : G →* MulAut N}

/-- The cardinal of a semidirect product is the product of the lifted cardinals of its factors. -/
@[simp]
theorem mk_cardinal :
    Cardinal.mk (N ⋊[φ] G) =
      Cardinal.lift.{v} (Cardinal.mk N) * Cardinal.lift.{u} (Cardinal.mk G) := by
  rw [← Cardinal.mk_prod]
  exact Cardinal.mk_congr equivProd

end Cardinal

section Fintype

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- The `Fintype` cardinality of a semidirect product is the product of the cardinalities of its
factors. -/
@[simp]
theorem card_fintype [Fintype N] [Fintype G] :
    Fintype.card (N ⋊[φ] G) = Fintype.card N * Fintype.card G := by
  rw [← Fintype.card_prod]
  exact Fintype.card_congr equivProd

end Fintype

end SemidirectProduct

/-- The **holomorph** $\mathrm{Hol}(G) = G \rtimes \mathrm{Aut}(G)$ of a group `G`, realized as
the external semidirect product of `G` with its automorphism group `MulAut G` acting via the
identity homomorphism. -/
abbrev Holomorph (G : Type*) [Group G] : Type _ :=
  G ⋊[MonoidHom.id (MulAut G)] MulAut G

namespace Holomorph

section Basic

variable {G : Type*} [Group G]

/-- The left coordinate of a product in `Holomorph G` is `a.left * a.right b.left`. -/
theorem mul_left (a b : Holomorph G) : (a * b).left = a.left * a.right b.left := by
  rfl

/-- The left coordinate of an inverse in `Holomorph G` is `a.right⁻¹ a.left⁻¹`. -/
theorem inv_left (a : Holomorph G) : a⁻¹.left = a.right⁻¹ a.left⁻¹ := by
  rfl

/-- The cardinal of `Holomorph G` is `|G| * |Aut(G)|`. -/
theorem cardinalMk_eq : Cardinal.mk (Holomorph G) = Cardinal.mk G * Cardinal.mk (MulAut G) := by
  simp

/-- The natural cardinality of `Holomorph G` is `|G| * |Aut(G)|`. -/
theorem card_eq : Nat.card (Holomorph G) = Nat.card G * Nat.card (MulAut G) :=
  SemidirectProduct.card

/-! ### Cayley-affine action and permutation representation -/

/-- The Cayley-affine left action of `Holomorph G` on `G`, given by `z • x = z.left * z.right x`. -/
instance instSMul : SMul (Holomorph G) G where
  smul z x := z.left * z.right x

/-- An element `z` of `Holomorph G` acts on `x : G` by `z.left * z.right x`. -/
theorem smul_def (z : Holomorph G) (x : G) : z • x = z.left * z.right x := by
  rfl

@[simp, grind =]
theorem inl_smul (g x : G) : (SemidirectProduct.inl g : Holomorph G) • x = g * x := by
  simp [smul_def]

@[simp, grind =]
theorem inr_smul (α : MulAut G) (x : G) :
    (SemidirectProduct.inr α : Holomorph G) • x = α x := by
  simp [smul_def]

/-- The Cayley-affine action makes `G` a left `MulAction` of `Holomorph G`. -/
instance instMulAction : MulAction (Holomorph G) G where
  one_smul x := by simp [smul_def]
  mul_smul z w x := by simp [smul_def, mul_assoc]

/-- The Cayley-affine action of `Holomorph G` on `G` is faithful: an element `(g, α)` is uniquely
determined by its value `g` at `1` together with the values `g * α x`. -/
instance instFaithfulSMul : FaithfulSMul (Holomorph G) G where
  eq_of_smul_eq_smul {z w} h := by
    have h1 : z.left = w.left := by simpa [smul_def] using h 1
    refine SemidirectProduct.ext h1 (MulEquiv.ext fun x ↦ ?_)
    have hx := h x
    simp only [smul_def, h1, mul_right_inj] at hx
    exact hx

/-- The Cayley-affine action of `Holomorph G` on `G` is transitive, since left translations
already act transitively on `G`. -/
instance instIsPretransitive : MulAction.IsPretransitive (Holomorph G) G where
  exists_smul_eq x y :=
    ⟨SemidirectProduct.inl (y * x⁻¹), by rw [inl_smul, inv_mul_cancel_right]⟩

/-- The permutation representation `Holomorph G →* Equiv.Perm G` induced by the Cayley-affine
action on `G`. -/
def toPerm : Holomorph G →* Equiv.Perm G :=
  MulAction.toPermHom (Holomorph G) G

/-- Definitional unfolding of `Holomorph.toPerm`. -/
theorem toPerm_def : toPerm (G := G) = MulAction.toPermHom (Holomorph G) G := by
  rfl

@[simp, grind =]
theorem toPerm_apply (z : Holomorph G) (x : G) : toPerm z x = z.left * z.right x := by
  rfl

@[simp, grind =]
theorem toPerm_symm_apply (z : Holomorph G) (x : G) :
    (toPerm z).symm x = z.right.symm (z.left⁻¹ * x) := by
  rw [Equiv.symm_apply_eq, toPerm_apply, MulEquiv.apply_symm_apply, mul_inv_cancel_left]

/-- The Cayley-affine permutation representation of `Holomorph G` in `Equiv.Perm G` is injective. -/
theorem toPerm_injective : Function.Injective (toPerm (G := G)) :=
  MulAction.toPerm_injective

@[simp, grind =]
theorem orderOf_toPerm (z : Holomorph G) : orderOf (toPerm z) = orderOf z :=
  orderOf_injective toPerm toPerm_injective z

@[simp]
theorem toPerm_inl (g : G) :
    toPerm (SemidirectProduct.inl g : Holomorph G) = Equiv.mulLeft g := by
  ext x
  simp

@[simp]
theorem toPerm_inr (α : MulAut G) :
    toPerm (SemidirectProduct.inr α : Holomorph G) = MulAut.toPerm G α := by
  ext x
  simp only [toPerm_apply, SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul]
  rfl

end Basic

section Finite

variable {G : Type*} [Group G] [Finite G]

/-- For a finite group `G`, the natural cardinality of `Holomorph G` is strictly positive. -/
theorem card_pos : 0 < Nat.card (Holomorph G) :=
  Nat.card_pos

end Finite

/-! ### Canonical complementary subgroups -/

section SubgroupsExplicit

variable (G : Type*) [Group G]

/-- The canonical normal subgroup of left translations in `Holomorph G`, defined as the range of
`SemidirectProduct.inl : G →* Holomorph G`. -/
def translationSubgroup : Subgroup (Holomorph G) :=
  (SemidirectProduct.inl : G →* Holomorph G).range

/-- Definitional unfolding of `Holomorph.translationSubgroup`. -/
theorem translationSubgroup_def :
    translationSubgroup G = (SemidirectProduct.inl : G →* Holomorph G).range := by
  rfl

/-- The subgroup of automorphisms fixing `1` in `Holomorph G`, defined as the range of
`SemidirectProduct.inr : MulAut G →* Holomorph G`. -/
def autSubgroup : Subgroup (Holomorph G) :=
  (SemidirectProduct.inr : MulAut G →* Holomorph G).range

/-- Definitional unfolding of `Holomorph.autSubgroup`. -/
theorem autSubgroup_def :
    autSubgroup G = (SemidirectProduct.inr : MulAut G →* Holomorph G).range := by
  rfl

end SubgroupsExplicit

section SubgroupsImplicit

variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_translationSubgroup_iff (z : Holomorph G) :
    z ∈ translationSubgroup G ↔ z.right = 1 := by
  rw [translationSubgroup_def, SemidirectProduct.range_inl_eq_ker_rightHom]
  rfl

/-- The translation subgroup `translationSubgroup G` is normal in `Holomorph G`. -/
instance instNormalTranslationSubgroup : (translationSubgroup G).Normal := by
  rw [translationSubgroup_def, SemidirectProduct.range_inl_eq_ker_rightHom]
  infer_instance

/-- The translation subgroup of `Holomorph G` has the same natural cardinality as `G`. -/
theorem card_translationSubgroup : Nat.card (translationSubgroup G) = Nat.card G :=
  Nat.card_congr
    (MonoidHom.ofInjective (f := (SemidirectProduct.inl : G →* Holomorph G))
      SemidirectProduct.inl_injective).toEquiv.symm

@[simp, grind =]
theorem mem_autSubgroup_iff (z : Holomorph G) :
    z ∈ autSubgroup G ↔ z.left = 1 := by
  constructor
  · rintro ⟨α, rfl⟩
    rfl
  · intro hz
    exact ⟨z.right, SemidirectProduct.ext hz.symm rfl⟩

/-- The automorphism subgroup of `Holomorph G` has the same natural cardinality as `MulAut G`. -/
theorem card_autSubgroup : Nat.card (autSubgroup G) = Nat.card (MulAut G) :=
  Nat.card_congr
    (MonoidHom.ofInjective (f := (SemidirectProduct.inr : MulAut G →* Holomorph G))
      SemidirectProduct.inr_injective).toEquiv.symm

/-- The translation subgroup and automorphism subgroup of `Holomorph G` are complementary. -/
theorem isComplement'_translationSubgroup_autSubgroup :
    (translationSubgroup G).IsComplement' (autSubgroup G) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro z hzT hzA
    exact SemidirectProduct.ext ((mem_autSubgroup_iff z).mp hzA)
      ((mem_translationSubgroup_iff z).mp hzT)
  · rw [Set.eq_univ_iff_forall]
    intro z
    rw [Set.mem_mul]
    exact ⟨SemidirectProduct.inl z.left, ⟨z.left, rfl⟩,
      SemidirectProduct.inr z.right, ⟨z.right, rfl⟩,
      SemidirectProduct.inl_left_mul_inr_right z⟩

/-- The point stabilizer of `1 : G` under the Cayley-affine action of `Holomorph G` is the
automorphism subgroup `autSubgroup G`. -/
theorem stabilizer_one : MulAction.stabilizer (Holomorph G) (1 : G) = autSubgroup G := by
  ext z
  simp [MulAction.mem_stabilizer_iff, smul_def]

end SubgroupsImplicit

/-! ### Opposing right-regular embedding -/

section RightRegularExplicit

variable (G : Type*) [Group G]

/-- The opposing right-regular group homomorphism `G →* Holomorph G` sending `g` to
`⟨g⁻¹, MulAut.conj g⟩`, whose induced permutation on `G` is right multiplication by `g⁻¹`. -/
def rightRegHom : G →* Holomorph G where
  toFun g := ⟨g⁻¹, MulAut.conj g⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [mul_assoc]

end RightRegularExplicit

section RightRegularImplicit

variable {G : Type*} [Group G]

/-- Definitional unfolding of `Holomorph.rightRegHom`. -/
theorem rightRegHom_def (g : G) : rightRegHom G g = ⟨g⁻¹, MulAut.conj g⟩ := by
  rfl

@[simp, grind =]
theorem rightRegHom_left (g : G) : (rightRegHom G g).left = g⁻¹ := by
  rfl

@[simp, grind =]
theorem rightRegHom_right (g : G) : (rightRegHom G g).right = MulAut.conj g := by
  rfl

@[simp, grind =]
theorem toPerm_rightRegHom (g : G) : toPerm (rightRegHom G g) = Equiv.mulRight g⁻¹ := by
  ext x
  simp [mul_assoc]

/-- Evaluation of the permutation `toPerm (rightRegHom G g)` at `x : G` gives `x * g⁻¹`. -/
@[grind =]
theorem toPerm_rightRegHom_apply (g x : G) : toPerm (rightRegHom G g) x = x * g⁻¹ := by
  simp

/-- The right-regular homomorphism `rightRegHom G : G →* Holomorph G` is injective. -/
theorem rightRegHom_injective : Function.Injective (rightRegHom G) := by
  intro a b hab
  have hleft : a⁻¹ = b⁻¹ := congrArg SemidirectProduct.left hab
  exact inv_inj.mp hleft

/-- Every left translation in `Holomorph G` commutes with every element in the image of
`rightRegHom G`. -/
theorem commute_inl_rightRegHom (a b : G) :
    Commute (SemidirectProduct.inl a : Holomorph G) (rightRegHom G b) := by
  rw [commute_iff_eq]
  ext <;> simp [mul_assoc]

/-- The intersection of the left translation subgroup and the range of the opposing right-regular
embedding in `Holomorph G` is the image of the center of `G` under `SemidirectProduct.inl`. -/
theorem translationSubgroup_inf_range_rightRegHom :
    translationSubgroup G ⊓ (rightRegHom G).range =
      (Subgroup.center G).map SemidirectProduct.inl := by
  ext z
  simp only [Subgroup.mem_inf, mem_translationSubgroup_iff, MonoidHom.mem_range, Subgroup.mem_map]
  constructor
  · rintro ⟨hz, g, rfl⟩
    have hg : MulAut.conj g = 1 := hz
    refine ⟨g⁻¹, Subgroup.mem_center_iff.mpr fun h ↦ ?_, ?_⟩
    · have hconj : g * h * g⁻¹ = h := by
        simpa [MulAut.conj_apply] using DFunLike.congr_fun hg h
      calc
        h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) := by simp [mul_assoc]
        _ = g⁻¹ * h := by rw [hconj]
    · exact SemidirectProduct.ext rfl hg.symm
  · rintro ⟨c, hc, rfl⟩
    refine ⟨rfl, c⁻¹, ?_⟩
    have hconj : MulAut.conj c⁻¹ = 1 := by
      ext x
      simp only [MulAut.conj_apply, inv_inv, MulAut.one_apply]
      rw [mul_assoc, Subgroup.mem_center_iff.mp hc x, inv_mul_cancel_left]
    exact SemidirectProduct.ext (inv_inv c) hconj

end RightRegularImplicit

/-! ### Normalizer of the left regular subgroup in `Equiv.Perm G` -/

section NormalizerExplicit

variable (G : Type*) [Group G]

/-- The left regular subgroup of `Equiv.Perm G`, defined as the range of the left regular
permutation representation `MulAction.toPermHom G G`. -/
def leftRegSubgroup : Subgroup (Equiv.Perm G) :=
  (MulAction.toPermHom G G).range

/-- Definitional unfolding of `Holomorph.leftRegSubgroup`. -/
theorem leftRegSubgroup_def : leftRegSubgroup G = (MulAction.toPermHom G G).range := by
  rfl

end NormalizerExplicit

section NormalizerImplicit

variable {G : Type*} [Group G]

@[simp, grind =]
theorem mem_leftRegSubgroup_iff (π : Equiv.Perm G) :
    π ∈ leftRegSubgroup G ↔ ∃ g : G, Equiv.mulLeft g = π := by
  rw [leftRegSubgroup_def, MonoidHom.mem_range]
  refine exists_congr fun g ↦ ?_
  rw [Equiv.Perm.ext_iff, Equiv.Perm.ext_iff]
  rfl

private lemma toPerm_conj_mulLeft (z : Holomorph G) (g : G) :
    toPerm z * Equiv.mulLeft g * (toPerm z)⁻¹ =
      Equiv.mulLeft (z.left * z.right g * z.left⁻¹) := by
  ext y
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, mul_assoc]

private lemma toPerm_mem_normalizer (z : Holomorph G) :
    toPerm z ∈ Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro τ
  constructor
  · rintro ⟨g, rfl⟩
    exact (mem_leftRegSubgroup_iff _).mpr
      ⟨z.left * z.right g * z.left⁻¹, (toPerm_conj_mulLeft z g).symm⟩
  · intro hconj
    rcases (mem_leftRegSubgroup_iff _).mp hconj with ⟨g, hg⟩
    have hback := toPerm_conj_mulLeft z⁻¹ g
    rw [map_inv, inv_inv] at hback
    refine (mem_leftRegSubgroup_iff _).mpr ⟨z⁻¹.left * z⁻¹.right g * z⁻¹.left⁻¹, ?_⟩
    calc
      Equiv.mulLeft (z⁻¹.left * z⁻¹.right g * z⁻¹.left⁻¹)
          = (toPerm z)⁻¹ * Equiv.mulLeft g * toPerm z := hback.symm
      _ = (toPerm z)⁻¹ * (toPerm z * τ * (toPerm z)⁻¹) * toPerm z := by rw [hg]
      _ = τ := by simp [mul_assoc]

/-- Constructive extraction of the automorphism component `(π 1)⁻¹ * π (·)` from a permutation `π`
normalizing the left regular subgroup of `G`. -/
private def normalizerAut
    (π : Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G))) : MulAut G where
  toFun x := ((π : Equiv.Perm G) 1)⁻¹ * (π : Equiv.Perm G) x
  invFun y := (π : Equiv.Perm G).symm ((π : Equiv.Perm G) 1 * y)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    have hnorm := (Subgroup.mem_normalizer_iff.mp π.property (Equiv.mulLeft x)).mp
      ((mem_leftRegSubgroup_iff _).mpr ⟨x, rfl⟩)
    rcases (mem_leftRegSubgroup_iff _).mp hnorm with ⟨g, hg⟩
    have h1 : g * (π : Equiv.Perm G) 1 = (π : Equiv.Perm G) x := by
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
        Equiv.Perm.ext_iff.mp hg ((π : Equiv.Perm G) 1)
    have hy : g * (π : Equiv.Perm G) y = (π : Equiv.Perm G) (x * y) := by
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using
        Equiv.Perm.ext_iff.mp hg ((π : Equiv.Perm G) y)
    have hg_eq : g = (π : Equiv.Perm G) x * ((π : Equiv.Perm G) 1)⁻¹ :=
      eq_mul_inv_of_mul_eq h1
    rw [← hy, hg_eq]
    simp [mul_assoc]

@[simp]
private lemma normalizerAut_apply
    (π : Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G))) (x : G) :
    normalizerAut π x = ((π : Equiv.Perm G) 1)⁻¹ * (π : Equiv.Perm G) x :=
  rfl

/-- The image of `Holomorph G` under `toPerm` in `Equiv.Perm G` is precisely the normalizer of the
left regular subgroup `leftRegSubgroup G`. -/
theorem range_toPerm_eq_normalizer :
    (toPerm (G := G)).range = Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) := by
  ext π
  constructor
  · rintro ⟨z, rfl⟩
    exact toPerm_mem_normalizer z
  · intro hπ
    refine ⟨⟨π 1, normalizerAut ⟨π, hπ⟩⟩, ?_⟩
    ext x
    rw [toPerm_apply, normalizerAut_apply, mul_inv_cancel_left]

end NormalizerImplicit

section MulEquivNormalizer

/-- Explicit computable group isomorphism between `Holomorph G` and the normalizer of the left
regular subgroup in `Equiv.Perm G`, sending `z` to `toPerm z` and reconstructing `(g, α)` from a
normalizing permutation `π` via `g = π 1` and `α x = (π 1)⁻¹ * π x`. -/
def mulEquivNormalizer (G : Type*) [Group G] :
    Holomorph G ≃* Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G)) where
  toFun z := ⟨toPerm z, toPerm_mem_normalizer z⟩
  invFun π := ⟨(π : Equiv.Perm G) 1, normalizerAut π⟩
  left_inv z := by
    refine SemidirectProduct.ext ?_ (MulEquiv.ext fun x ↦ ?_)
    · simp
    · simp
  right_inv π := by
    apply Subtype.ext
    ext x
    exact (toPerm_apply _ x).trans (by rw [normalizerAut_apply, mul_inv_cancel_left])
  map_mul' z w := Subtype.ext (map_mul toPerm z w)

@[simp]
theorem coe_mulEquivNormalizer_apply {G : Type*} [Group G] (z : Holomorph G) :
    (mulEquivNormalizer G z : Equiv.Perm G) = toPerm z := by
  rfl

@[simp]
theorem mulEquivNormalizer_symm_left {G : Type*} [Group G]
    (π : Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G))) :
    ((mulEquivNormalizer G).symm π).left = (π : Equiv.Perm G) 1 := by
  rfl

@[simp]
theorem mulEquivNormalizer_symm_right_apply {G : Type*} [Group G]
    (π : Subgroup.normalizer (leftRegSubgroup G : Set (Equiv.Perm G))) (x : G) :
    ((mulEquivNormalizer G).symm π).right x =
      ((π : Equiv.Perm G) 1)⁻¹ * (π : Equiv.Perm G) x := by
  rfl

end MulEquivNormalizer

/-! ### Center of the holomorph -/

section Center

variable {G : Type*} [Group G]

private lemma mem_center_of_fixed_by_mulAut {g : G} (hfix : ∀ β : MulAut G, β g = g) :
    g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  have hconj := hfix (MulAut.conj x⁻¹)
  simp only [MulAut.conj_apply, inv_inv] at hconj
  calc
    x * g = x * (x⁻¹ * g * x) := by rw [hconj]
    _ = g * x := by simp [mul_assoc]

/-- An element `w` of `Holomorph G` belongs to the center `Subgroup.center (Holomorph G)` if and
only if its automorphism component is trivial (`w.right = 1`) and its translation component
`w.left` is fixed by every automorphism in `MulAut G`. -/
theorem mem_center_iff (w : Holomorph G) :
    w ∈ Subgroup.center (Holomorph G) ↔ w.right = 1 ∧ ∀ β : MulAut G, β w.left = w.left := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hw
    have hfix : ∀ β : MulAut G, β w.left = w.left := fun β ↦ by
      have hβ := congrArg SemidirectProduct.left (hw (SemidirectProduct.inr β))
      simpa using hβ
    have hc : w.left ∈ Subgroup.center G := mem_center_of_fixed_by_mulAut hfix
    refine ⟨MulEquiv.ext fun g ↦ ?_, hfix⟩
    have hg := congrArg SemidirectProduct.left (hw (SemidirectProduct.inl g))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      MonoidHom.id_apply, MulAut.one_apply] at hg
    rw [Subgroup.mem_center_iff.mp hc g] at hg
    exact mul_left_cancel hg.symm
  · rintro ⟨hr, hfix⟩ z
    have hc : w.left ∈ Subgroup.center G := mem_center_of_fixed_by_mulAut hfix
    ext
    · simp only [SemidirectProduct.mul_left, MonoidHom.id_apply, hfix z.right, hr,
        MulAut.one_apply]
      exact Subgroup.mem_center_iff.mp hc z.left
    · simp [hr]

/-- If `w` lies in the center of `Holomorph G`, then its translation coordinate `w.left` lies in
the center of `G`. -/
theorem left_mem_center_of_mem_center {w : Holomorph G} (hw : w ∈ Subgroup.center (Holomorph G)) :
    w.left ∈ Subgroup.center G :=
  mem_center_of_fixed_by_mulAut ((mem_center_iff w).mp hw).2

/-- If `G` has trivial center, then `Holomorph G` also has trivial center. -/
theorem center_eq_bot_of_center_eq_bot (hZ : Subgroup.center G = ⊥) :
    Subgroup.center (Holomorph G) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  have hl : w.left = 1 := by
    have hmem := left_mem_center_of_mem_center hw
    rwa [hZ, Subgroup.mem_bot] at hmem
  exact SemidirectProduct.ext hl ((mem_center_iff w).mp hw).1

end Center

/-! ### Functoriality under group isomorphisms -/

section Congr

/-- A group isomorphism `e : G ≃* H` induces a canonical group isomorphism
`Holomorph G ≃* Holomorph H` acting by `e` on translations and by conjugation `MulAut.congr e` on
automorphisms. -/
def congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) : Holomorph G ≃* Holomorph H :=
  SemidirectProduct.congr e (MulAut.congr e) fun α ↦ by
    ext x
    simp

/-- Definitional unfolding of `Holomorph.congr`. -/
theorem congr_def {G H : Type*} [Group G] [Group H] (e : G ≃* H) (z : Holomorph G) :
    congr e z = ⟨e z.left, MulAut.congr e z.right⟩ := by
  rfl

@[simp, grind =]
theorem congr_left {G H : Type*} [Group G] [Group H] (e : G ≃* H) (z : Holomorph G) :
    (congr e z).left = e z.left := by
  rfl

@[simp, grind =]
theorem congr_right {G H : Type*} [Group G] [Group H] (e : G ≃* H) (z : Holomorph G) :
    (congr e z).right = MulAut.congr e z.right := by
  rfl

@[simp, grind =]
theorem congr_inl {G H : Type*} [Group G] [Group H] (e : G ≃* H) (g : G) :
    congr e (SemidirectProduct.inl g : Holomorph G) = SemidirectProduct.inl (e g) := by
  ext <;> simp

@[simp, grind =]
theorem congr_inr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (α : MulAut G) :
    congr e (SemidirectProduct.inr α : Holomorph G) =
      SemidirectProduct.inr (MulAut.congr e α) := by
  ext <;> simp

@[simp]
theorem congr_refl {G : Type*} [Group G] :
    congr (MulEquiv.refl G) = MulEquiv.refl (Holomorph G) := by
  apply MulEquiv.ext
  intro z
  exact SemidirectProduct.ext rfl (MulEquiv.ext fun _ ↦ rfl)

@[simp]
theorem congr_trans {G H K : Type*} [Group G] [Group H] [Group K] (e₁ : G ≃* H) (e₂ : H ≃* K) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  apply MulEquiv.ext
  intro z
  exact SemidirectProduct.ext rfl (MulEquiv.ext fun x ↦ by simp [MulAut.congr])

@[simp]
theorem congr_symm {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (congr e).symm = congr e.symm := by
  apply MulEquiv.ext
  intro z
  unfold congr
  ext <;> simp [MulAut.congr]

end Congr

/-! ### Quotient homomorphisms along characteristic subgroups -/

section MapQuotient

variable {G : Type*} [Group G] (N : Subgroup G) [N.Characteristic]

/-- A characteristic subgroup `N` of `G` induces a canonical group homomorphism
`Holomorph G →* Holomorph (G ⧸ N)` combining the quotient projection `G →* G ⧸ N` with the
induced automorphism map `MulAut.mapQuotient N : MulAut G →* MulAut (G ⧸ N)`. -/
def mapQuotient : Holomorph G →* Holomorph (G ⧸ N) :=
  SemidirectProduct.map (QuotientGroup.mk' N) (MulAut.mapQuotient N) fun α ↦ by
    ext x
    simp

/-- Definitional unfolding of `Holomorph.mapQuotient`. -/
theorem mapQuotient_def (w : Holomorph G) :
    mapQuotient N w = ⟨(w.left : G ⧸ N), MulAut.mapQuotient N w.right⟩ := by
  rfl

@[simp, grind =]
theorem mapQuotient_left (w : Holomorph G) :
    (mapQuotient N w).left = (w.left : G ⧸ N) := by
  rfl

@[simp, grind =]
theorem mapQuotient_right (w : Holomorph G) :
    (mapQuotient N w).right = MulAut.mapQuotient N w.right := by
  rfl

@[simp, grind =]
theorem mapQuotient_inl (g : G) :
    mapQuotient N (SemidirectProduct.inl g : Holomorph G) =
      SemidirectProduct.inl (g : G ⧸ N) := by
  ext <;> simp

@[simp, grind =]
theorem mapQuotient_inr (α : MulAut G) :
    mapQuotient N (SemidirectProduct.inr α : Holomorph G) =
      SemidirectProduct.inr (MulAut.mapQuotient N α) := by
  ext <;> simp

/-- An element `w` of `Holomorph G` lies in the kernel of `mapQuotient N` if and only if its
translation coordinate lies in `N` and its automorphism coordinate acts trivially on every coset in
`G ⧸ N`. -/
theorem mem_ker_mapQuotient_iff (w : Holomorph G) :
    w ∈ (mapQuotient N).ker ↔ w.left ∈ N ∧ ∀ x : G, (w.right x : G ⧸ N) = x := by
  rw [MonoidHom.mem_ker, SemidirectProduct.ext_iff, mapQuotient_left, mapQuotient_right,
    SemidirectProduct.one_left, SemidirectProduct.one_right, QuotientGroup.eq_one_iff,
    ← MonoidHom.mem_ker, MulAut.mem_ker_mapQuotient_iff]

end MapQuotient

/-! ### Concrete nontrivial witnesses for the center of the holomorph -/

section Witnesses

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

/-- For the nontrivial cyclic group `Multiplicative (ZMod 2)` of order `2`, the holomorph is
abelian and its center is the entire nontrivial group `⊤`. -/
theorem center_holomorph_multiplicative_zmod_two :
    Subgroup.center (Holomorph (Multiplicative (ZMod 2))) = ⊤ := by
  have hsub : ∀ β : MulAut (Multiplicative (ZMod 2)), β = 1 := fun β ↦ by
    ext x
    rcases zmod_two_eq_zero_or_one x.toAdd with hx0 | hx1
    · have hx_one : x = 1 := Multiplicative.ext hx0
      simp [hx_one]
    · have hx_ne : x ≠ 1 := fun h1 ↦
        one_ne_zero (hx1.symm.trans (congrArg Multiplicative.toAdd h1))
      have hβ_ne : β x ≠ 1 := fun h1 ↦ hx_ne (β.injective (h1.trans (map_one β).symm))
      rcases zmod_two_eq_zero_or_one (β x).toAdd with h0 | h1
      · exact absurd (Multiplicative.ext h0) hβ_ne
      · exact Multiplicative.ext (h1.trans hx1.symm)
  rw [eq_top_iff]
  intro w _
  rw [mem_center_iff]
  refine ⟨hsub w.right, fun β ↦ ?_⟩
  rw [hsub β, MulAut.one_apply]

/-- For the cyclic group `Multiplicative (ZMod 3)` of order `3`, inversion is a fixed-point-free
automorphism on nonidentity elements, so the center of `Holomorph (Multiplicative (ZMod 3))` is
trivial (`⊥`). -/
theorem center_holomorph_multiplicative_zmod_three :
    Subgroup.center (Holomorph (Multiplicative (ZMod 3))) = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rcases (mem_center_iff w).mp hw with ⟨hr, hfix⟩
  have hinv := hfix (AddEquiv.neg (ZMod 3)).toMultiplicative
  have hneg : -w.left.toAdd = w.left.toAdd := congrArg Multiplicative.toAdd hinv
  have htwo : w.left.toAdd + w.left.toAdd = 0 := by
    calc
      w.left.toAdd + w.left.toAdd = -w.left.toAdd + w.left.toAdd := by rw [hneg]
      _ = 0 := neg_add_cancel w.left.toAdd
  have hthree : w.left.toAdd + w.left.toAdd + w.left.toAdd = 0 := by
    have h3 : ((3 : ℕ) : ZMod 3) * w.left.toAdd = 0 := by
      rw [ZMod.natCast_self, zero_mul]
    have hcast : (3 : ZMod 3) = 1 + 1 + 1 := rfl
    rw [Nat.cast_ofNat, hcast, add_mul, add_mul, one_mul] at h3
    exact h3
  have hzero : w.left.toAdd = 0 := by
    rw [htwo, zero_add] at hthree
    exact hthree
  exact SemidirectProduct.ext (Multiplicative.ext hzero) hr

end Witnesses

end Holomorph

end
