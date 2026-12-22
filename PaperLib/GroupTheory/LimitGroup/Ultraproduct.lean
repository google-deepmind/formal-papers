module

public import PaperLib.FieldTheory.IsRealClosed.Ultraproduct
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.GroupTheory.LimitGroup.TwoGenerator
public import TauCeti.GroupTheory.LimitGroup.UniversalTheory

import PaperLib.GroupTheory.LimitGroup.Baumslag
import Mathlib.SetTheory.Cardinal.Free

/-!
# Reduced Products, Ultrapower Embeddings, Local Full Residual Freeness, and Universally Free Groups

This module develops filter reduced products and ultraproducts of groups on `Filter.Product`,
ultralimit convergence in the Cantor space `TauCeti.LimitGroup.MarkedGroup n` of `n`-marked groups,
the ultraproduct and countable nonprincipal ultrapower characterizations of limit groups, local
full residual freeness (`TauCeti.LimitGroup.IsLocallyFullyResiduallyFree`) and its separation from
residual freeness via `Multiplicative ℚ`, Remeslennikov's universally free (`∀`-free) groups
(`TauCeti.LimitGroup.IsUniversallyFree`), and the unified Champetier–Guirardel equivalence theorem
(incorporating Benjamin Baumslag's criterion alongside the topological, universal-theoretic, and
ultraproduct characterizations).

## Main declarations

- `Filter.Product.instGroup`, `Filter.Product.mkMonoidHom`: coordinatewise group structure and
  surjective quotient homomorphism `((i : ι) → G i) →* F.Product G` on dependent filter products.
- `TauCeti.LimitGroup.IsLocallyFullyResiduallyFree`, `TauCeti.LimitGroup.IsUniversallyFree`:
  locally fully residually free groups and Remeslennikov's universally free (`∀`-free) groups.
- `TauCeti.LimitGroup.lift_product_eq`, `TauCeti.LimitGroup.mem_ofMarking_product_ker_iff`,
  `TauCeti.LimitGroup.tendsto_ofMarking_ultrafilter`: ultralimit convergence in `MarkedGroup n`.
- `TauCeti.LimitGroup.isLimitGroup_of_injective_ultraproduct`,
  `TauCeti.LimitGroup.IsLimitGroup.exists_injective_ultrapower_nat`: ultraproduct sufficiency and
  countable nonprincipal `F₂^ℕ / U` ultrapower embedding for limit groups.
- `TauCeti.LimitGroup.isLocallyFullyResiduallyFree_tfae`,
  `TauCeti.LimitGroup.isLocallyFullyResiduallyFree_multiplicative_rat`,
  `TauCeti.LimitGroup.not_isResiduallyFree_multiplicative_rat`: three-way local characterization
  and rational separation witness `Multiplicative ℚ`.
- `TauCeti.LimitGroup.IsResiduallyFree.isUniversallyFree_iff`,
  `TauCeti.LimitGroup.isUniversallyFree_of_isFreeGroup`,
  `TauCeti.LimitGroup.isUniversallyFree_iff_isLimitGroup_and_not_isMulCommutative`,
  `TauCeti.LimitGroup.isLimitGroup_champetier_guirardel_tfae`: Remeslennikov's theorems and the
  seven-way Champetier–Guirardel equivalence theorem.
-/

public section

open Filter Topology FirstOrder FirstOrder.Language
open scoped commutatorElement

/-! ### Group structure on dependent filter products -/

namespace Filter.Product

section Group

variable {ι : Type*} {F : Filter ι} {G : ι → Type*} [∀ i, Group (G i)]

/-- Group structure on the dependent filter product `F.Product G = ∏ i, G i / F`. -/
instance instGroup : Group (F.Product G) where
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun x y z ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (mul_assoc x y z)
  one_mul a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (one_mul x)
  mul_one a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (mul_one x)
  npow n x := x ^ n
  npow_zero a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (pow_zero x)
  npow_succ n a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (pow_succ x n)
  div_eq_mul_inv a b := Quotient.inductionOn₂ a b fun x y ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (div_eq_mul_inv x y)
  zpow z x := x ^ z
  zpow_zero' a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (DivInvMonoid.zpow_zero' x)
  zpow_succ' n a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (DivInvMonoid.zpow_succ' n x)
  zpow_neg' n a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (DivInvMonoid.zpow_neg' n x)
  inv_mul_cancel a := Quotient.inductionOn a fun x ↦
    congrArg (fun f : (i : ι) → G i ↦ (f : F.Product G)) (inv_mul_cancel x)

variable (F G) in
/-- Canonical quotient group homomorphism `∏ i, G i →* ∏ i, G i / F`. -/
def mkMonoidHom : ((i : ι) → G i) →* F.Product G where
  toFun x := (x : F.Product G)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional formula for `Filter.Product.mkMonoidHom`. -/
theorem mkMonoidHom_def :
    mkMonoidHom F G =
      { toFun := fun x ↦ (x : F.Product G), map_one' := rfl, map_mul' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Applying `Filter.Product.mkMonoidHom` sends a tuple `x` to its equivalence class in
`F.Product G`. -/
theorem mkMonoidHom_apply (x : (i : ι) → G i) : mkMonoidHom F G x = (x : F.Product G) := (rfl)

/-- The canonical quotient homomorphism onto `F.Product G` is surjective. -/
theorem mkMonoidHom_surjective : Function.Surjective (mkMonoidHom F G) := Quotient.mk''_surjective

/-- Two coordinate tuples map to equal elements under `mkMonoidHom F G` iff they agree
`F`-eventually. -/
@[simp, grind =]
theorem mkMonoidHom_eq_iff {x y : (i : ι) → G i} :
    mkMonoidHom F G x = mkMonoidHom F G y ↔ ∀ᶠ i in F, x i = y i :=
  Quotient.eq''

/-- A coordinate tuple lies in the kernel of `mkMonoidHom F G` iff its entries equal `1`
`F`-eventually. -/
@[simp, grind =]
theorem mkMonoidHom_eq_one_iff {x : (i : ι) → G i} :
    mkMonoidHom F G x = 1 ↔ ∀ᶠ i in F, x i = 1 :=
  Quotient.eq''

end Group

end Filter.Product

namespace TauCeti.LimitGroup

open MarkedGroup

attribute [local instance] TauCeti.Group.structureOfGroup

/-! ### Local full residual freeness and universally free groups -/

section Definitions

variable (G : Type*) [Group G]

/-- A group `G` is *locally fully residually free* if every finitely generated subgroup of `G` is
fully residually free (equivalently, is a limit group). -/
class IsLocallyFullyResiduallyFree : Prop where
  /-- Every finitely generated subgroup of `G` is fully residually free. -/
  isFullyResiduallyFree_subgroup : ∀ (H : Subgroup G) [Group.FG H], IsFullyResiduallyFree H

/-- A group `G` is *universally free* (`∀`-free) if it satisfies the exact same universal
first-order sentences in the language of groups (without constants) as `FreeGroup (Fin 2)`. -/
class IsUniversallyFree : Prop where
  /-- Universal group sentences hold in `G` if and only if they hold in `FreeGroup (Fin 2)`. -/
  realize_iff_of_isUniversal :
    ∀ {σ : Language.group.Sentence}, σ.IsUniversal → (G ⊨ σ ↔ FreeGroup (Fin 2) ⊨ σ)

variable {G}

/-- Characterization of locally fully residually free groups via finitely generated subgroups. -/
@[simp, grind =]
theorem isLocallyFullyResiduallyFree_iff :
    IsLocallyFullyResiduallyFree G ↔ ∀ (H : Subgroup G) [Group.FG H], IsFullyResiduallyFree H :=
  ⟨fun h ↦ h.isFullyResiduallyFree_subgroup, fun h ↦ ⟨h⟩⟩

/-- A group is locally fully residually free if and only if every finitely generated subgroup is a
limit group. -/
theorem isLocallyFullyResiduallyFree_iff_forall_fg_isLimitGroup :
    IsLocallyFullyResiduallyFree G ↔ ∀ (H : Subgroup G) [Group.FG H], IsLimitGroup H := by
  rw [isLocallyFullyResiduallyFree_iff]
  exact ⟨fun h H _ ↦ (h H).isLimitGroup, fun h H _ ↦ (h H).isFullyResiduallyFree⟩

/-- Characterization of universally free groups via universal group sentences. -/
@[simp, grind =]
theorem isUniversallyFree_iff :
    IsUniversallyFree G ↔
      ∀ σ : Language.group.Sentence, σ.IsUniversal → (G ⊨ σ ↔ FreeGroup (Fin 2) ⊨ σ) :=
  ⟨fun h _ hσ ↦ h.realize_iff_of_isUniversal hσ, fun h ↦ ⟨fun hσ ↦ h _ hσ⟩⟩

/-- Every fully residually free group is locally fully residually free. -/
theorem IsFullyResiduallyFree.isLocallyFullyResiduallyFree (h : IsFullyResiduallyFree G) :
    IsLocallyFullyResiduallyFree G := ⟨fun H _ ↦ h.of_injective H.subtype_injective⟩

/-- Every limit group is locally fully residually free. -/
theorem IsLimitGroup.isLocallyFullyResiduallyFree (h : IsLimitGroup G) :
    IsLocallyFullyResiduallyFree G := h.isFullyResiduallyFree.isLocallyFullyResiduallyFree

/-- A finitely generated locally fully residually free group is a limit group. -/
theorem IsLocallyFullyResiduallyFree.isLimitGroup [Group.FG G]
    (h : IsLocallyFullyResiduallyFree G) : IsLimitGroup G := by
  let eTop : G ≃* (⊤ : Subgroup G) := Subgroup.topEquiv.symm
  have htopFG : Group.FG (⊤ : Subgroup G) :=
    Group.fg_of_surjective (f := eTop.toMonoidHom) eTop.surjective
  have htop : IsFullyResiduallyFree (⊤ : Subgroup G) := h.isFullyResiduallyFree_subgroup ⊤
  exact (htop.of_injective (f := eTop.toMonoidHom) eTop.injective).isLimitGroup

/-- For finitely generated groups, local full residual freeness coincides with being a limit
group. -/
theorem isLocallyFullyResiduallyFree_iff_isLimitGroup_of_fg [Group.FG G] :
    IsLocallyFullyResiduallyFree G ↔ IsLimitGroup G :=
  ⟨fun h ↦ h.isLimitGroup, fun h ↦ h.isLocallyFullyResiduallyFree⟩

/-- Local full residual freeness passes along injective group homomorphisms. -/
theorem IsLocallyFullyResiduallyFree.of_injective {H : Type*} [Group H]
    (h : IsLocallyFullyResiduallyFree G) {f : H →* G} (hf : Function.Injective f) :
    IsLocallyFullyResiduallyFree H := by
  refine ⟨fun K _ ↦ ?_⟩
  have hmapFG : Group.FG (K.map f) :=
    Group.fg_of_surjective (f := f.subgroupMap K) (f.subgroupMap_surjective K)
  exact (h.isFullyResiduallyFree_subgroup (K.map f)).of_injective
    (f := f.subgroupMap K) (fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy)))

/-- Isomorphism invariance of `IsLocallyFullyResiduallyFree`. -/
theorem MulEquiv.isLocallyFullyResiduallyFree_iff {H : Type*} [Group H] (e : G ≃* H) :
    IsLocallyFullyResiduallyFree G ↔ IsLocallyFullyResiduallyFree H :=
  ⟨fun h ↦ h.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
   fun h ↦ h.of_injective (f := e.toMonoidHom) e.injective⟩

/-- Isomorphism invariance of `IsUniversallyFree`. -/
theorem MulEquiv.isUniversallyFree_iff {H : Type*} [Group H] (e : G ≃* H) :
    IsUniversallyFree G ↔ IsUniversallyFree H := by
  simp only [TauCeti.LimitGroup.isUniversallyFree_iff]
  exact forall₂_congr fun σ _ ↦ by rw [e.realize_sentence_iff σ]

end Definitions

/-! ### Word evaluation and ultralimit convergence in spaces of marked groups -/

section UltralimitMarkings

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {n : ℕ}

/-- Evaluating a free-group word `w ∈ FreeGroup (Fin n)` on a coordinatewise tuple in a filter
reduced product `F.Product G` computes the equivalence class of coordinatewise evaluations. -/
theorem lift_product_eq (F : Filter ι) (S : ∀ i, Fin n → G i) (w : FreeGroup (Fin n)) :
    FreeGroup.lift (fun j ↦ Filter.Product.mkMonoidHom F G (fun i ↦ S i j)) w =
      Filter.Product.mkMonoidHom F G (fun i ↦ FreeGroup.lift (S i) w) := by
  have hhom :
      FreeGroup.lift (fun j ↦ Filter.Product.mkMonoidHom F G (fun i ↦ S i j)) =
        (Filter.Product.mkMonoidHom F G).comp
          (MonoidHom.pi fun i ↦ FreeGroup.lift (S i)) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  exact DFunLike.congr_fun hhom w

/-- A word `w ∈ FreeGroup (Fin n)` belongs to the marking kernel of a coordinatewise tuple in
`F.Product G` if and only if `{i | w ∈ (ofMarking (S i)).ker} ∈ F`. -/
theorem mem_ofMarking_product_ker_iff (F : Filter ι) (S : ∀ i, Fin n → G i)
    (w : FreeGroup (Fin n)) :
    w ∈ (ofMarking (fun j ↦ Filter.Product.mkMonoidHom F G (fun i ↦ S i j))).ker ↔
      ∀ᶠ i in F, w ∈ (ofMarking (S i)).ker := by
  rw [mem_ofMarking_ker, lift_product_eq, Filter.Product.mkMonoidHom_eq_one_iff]
  simp only [mem_ofMarking_ker]

/-- Along any ultrafilter `U` on `ι`, the coordinate markings `i ↦ ofMarking (S i)` converge in the
Cantor space `MarkedGroup n` to the marking of the ultraproduct tuple. -/
theorem tendsto_ofMarking_ultrafilter (U : Ultrafilter ι) (S : ∀ i, Fin n → G i) :
    Tendsto (fun i ↦ ofMarking (S i)) (U : Filter ι)
      (𝓝 (ofMarking
        (fun j ↦ Filter.Product.mkMonoidHom (U : Filter ι) G (fun i ↦ S i j)))) := by
  rw [tendsto_nhds_iff]
  intro w
  by_cases hw :
      w ∈ (ofMarking (fun j ↦ Filter.Product.mkMonoidHom (U : Filter ι) G (fun i ↦ S i j))).ker
  · exact ((mem_ofMarking_product_ker_iff (U : Filter ι) S w).1 hw).mono
      fun _ hi ↦ iff_of_true hi hw
  · have hnot : ¬ ∀ᶠ i in (U : Filter ι), w ∈ (ofMarking (S i)).ker :=
      mt (mem_ofMarking_product_ker_iff (U : Filter ι) S w).2 hw
    have hcompl : ∀ᶠ i in (U : Filter ι), w ∉ (ofMarking (S i)).ker := by
      rwa [Ultrafilter.eventually_not]
    exact hcompl.mono fun _ hi ↦ iff_of_false hi hw

end UltralimitMarkings

/-! ### Ultraproduct and countable ultrapower characterizations -/

section UltraproductCharacterization

/-- Every finitely generated group admitting an injective homomorphism into an ultraproduct of free
groups is a limit group. -/
theorem isLimitGroup_of_injective_ultraproduct {G : Type*} [Group G] [Group.FG G]
    {ι : Type*} (U : Ultrafilter ι) (F : ι → Type*) [∀ i, Group (F i)]
    [∀ i, IsFreeGroup (F i)] {ψ : G →* (U : Filter ι).Product F}
    (hψ : Function.Injective ψ) : IsLimitGroup G := by
  obtain ⟨n, S, hS⟩ := Group.fg_iff_exists_fin_generating_family.1 ‹Group.FG G›
  refine isLimitGroup_def.2 ⟨n, S, hS, ?_⟩
  choose coord hcoord using fun j : Fin n ↦
    Filter.Product.mkMonoidHom_surjective (F := (U : Filter ι)) (G := F) (ψ (S j))
  let S_i : ∀ i, Fin n → F i := fun i j ↦ coord j i
  have hψS :
      (ψ ∘ S) = fun j ↦ Filter.Product.mkMonoidHom (U : Filter ι) F (fun i ↦ S_i i j) := by
    funext j
    exact (hcoord j).symm
  rw [← ofMarking_comp hψ S, hψS]
  exact mem_closure_of_tendsto (b := (U : Filter ι)) (tendsto_ofMarking_ultrafilter U S_i)
    (Eventually.of_forall fun i ↦ ofMarking_mem_freeMarkings (S_i i))

/-- Every limit group embeds into the countable ultrapower `(FreeGroup (Fin 2))^ℕ / U` for *every*
nonprincipal ultrafilter `U` on `ℕ` (every ultrafilter refining `Filter.atTop`). -/
theorem IsLimitGroup.exists_injective_ultrapower_nat {G : Type*} [Group G] (hG : IsLimitGroup G)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ Φ : G →* (U : Filter ℕ).Product (fun _ : ℕ ↦ FreeGroup (Fin 2)),
      Function.Injective Φ := by
  classical
  obtain ⟨n, S, hS, -⟩ := isLimitGroup_def.1 hG
  have hsurj_lift : Function.Surjective (FreeGroup.lift S) :=
    FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hS
  obtain ⟨e, he⟩ := exists_surjective_nat (FreeGroup (Fin n))
  let W : ℕ → Finset (FreeGroup (Fin n)) := fun k ↦ (Finset.range (k + 1)).image e
  let T : ℕ → Finset G := fun k ↦ ((W k).image (FreeGroup.lift S)).filter (· ≠ 1)
  have hFRF := hG.isFullyResiduallyFree
  choose φ hφ using fun k : ℕ ↦
    isFullyResiduallyFree_iff_fin_two.1 hFRF (T k) (fun _ hg ↦ (Finset.mem_filter.1 hg).2)
  let Φ : G →* (U : Filter ℕ).Product (fun _ : ℕ ↦ FreeGroup (Fin 2)) :=
    (Filter.Product.mkMonoidHom (U : Filter ℕ) (fun _ : ℕ ↦ FreeGroup (Fin 2))).comp
      (MonoidHom.pi φ)
  refine ⟨Φ, (injective_iff_map_eq_one Φ).2 fun g hg ↦ ?_⟩
  by_contra hg1
  obtain ⟨w, rfl⟩ := hsurj_lift g
  obtain ⟨k₀, rfl⟩ := he w
  have hev_ne : ∀ᶠ k in (U : Filter ℕ), φ k (FreeGroup.lift S (e k₀)) ≠ 1 := by
    refine hU (eventually_ge_atTop k₀ |>.mono fun k hk ↦ hφ k _ ?_)
    refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ ?_, hg1⟩
    exact Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hev_eq : ∀ᶠ k in (U : Filter ℕ), φ k (FreeGroup.lift S (e k₀)) = 1 :=
    Filter.Product.mkMonoidHom_eq_one_iff.1 hg
  obtain ⟨_, hne, heq⟩ := (hev_ne.and hev_eq).exists
  exact hne heq

/-- If a locally fully residually free group `G` fails a universal group sentence `σ`, some
finitely generated subgroup of `G` also fails `σ`, so every universal sentence holding in
`FreeGroup (Fin 2)` holds in `G`. -/
theorem IsLocallyFullyResiduallyFree.realize_of_isUniversal {G : Type*} [Group G]
    (hG : IsLocallyFullyResiduallyFree G) {σ : Language.group.Sentence}
    (hσ : σ.IsUniversal) (hF : FreeGroup (Fin 2) ⊨ σ) : G ⊨ σ :=
  Language.group.realize_of_isUniversal_of_forall_closure hσ fun s ↦
    have : Group.FG (Subgroup.closure (s : Set G)) :=
      (Subgroup.fg_iff _).2 ⟨s, rfl, s.finite_toSet⟩
    (hG.isFullyResiduallyFree_subgroup _).realize_of_isUniversal hσ hF

/-- Any group `G` satisfying every universal sentence of the group language that holds in
`FreeGroup (Fin 2)` embeds into an ultrapower `(FreeGroup (Fin 2))^I / U` over an index set `I` in
the same universe as `G`. -/
theorem exists_injective_ultrapower_of_forall_isUniversal.{u} {G : Type u} [Group G]
    (hG : ∀ σ : Language.group.Sentence, σ.IsUniversal → FreeGroup (Fin 2) ⊨ σ → G ⊨ σ) :
    ∃ (I : Type u) (U : Ultrafilter I)
      (Φ : G →* (U : Filter I).Product (fun _ : I ↦ FreeGroup (Fin 2))),
      Function.Injective Φ := by
  classical
  let MulRel : Type u := {t : G × G × G // t.1 * t.2.1 = t.2.2}
  let NeOne : Type u := {g : G // g ≠ 1}
  let I : Type u := Finset MulRel × Finset NeOne
  have hsol (idx : I) :
      ∃ θ : G → FreeGroup (Fin 2),
        (∀ t ∈ idx.1, θ t.val.1 * θ t.val.2.1 = θ t.val.2.2) ∧
          (∀ d ∈ idx.2, θ d.val ≠ 1) := by
    let Xset : Finset G :=
      idx.1.biUnion (fun t ↦ {t.val.1, t.val.2.1, t.val.2.2}) ∪ idx.2.image Subtype.val
    let n := Xset.card
    let eqv : Xset ≃ Fin n := Xset.equivFin
    let S_G : Fin n → G := fun j ↦ (eqv.symm j).val
    let idxOf : ∀ x (hx : x ∈ Xset), Fin n := fun x hx ↦ eqv ⟨x, hx⟩
    have hS_G (x : G) (hx : x ∈ Xset) : S_G (idxOf x hx) = x := by
      simp [S_G, idxOf]
    have hmemX {t : MulRel} (ht : t ∈ idx.1) :
        t.val.1 ∈ Xset ∧ t.val.2.1 ∈ Xset ∧ t.val.2.2 ∈ Xset :=
      ⟨Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩),
       Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩),
       Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, ht, by simp⟩)⟩
    let eqWord : ∀ t ∈ idx.1, FreeGroup (Fin n) := fun t ht ↦
      FreeGroup.of (idxOf t.val.1 (hmemX ht).1) * FreeGroup.of (idxOf t.val.2.1 (hmemX ht).2.1) *
        (FreeGroup.of (idxOf t.val.2.2 (hmemX ht).2.2))⁻¹
    let ineqWord : ∀ d ∈ idx.2, FreeGroup (Fin n) := fun d hd ↦
      have hdX : d.val ∈ Xset := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
      FreeGroup.of (idxOf d.val hdX)
    let E : Finset (FreeGroup (Fin n)) := idx.1.attach.image fun ⟨t, ht⟩ ↦ eqWord t ht
    let D : Finset (FreeGroup (Fin n)) := idx.2.attach.image fun ⟨d, hd⟩ ↦ ineqWord d hd
    have hG_not : ¬ G ⊨ group.noSolutionSentence E D := by
      rw [group.realize_noSolutionSentence, not_not]
      refine ⟨S_G, ?_, ?_⟩
      · intro w hw
        obtain ⟨⟨t, ht⟩, -, rfl⟩ := Finset.mem_image.1 hw
        simp only [eqWord, map_mul, map_inv, FreeGroup.lift_apply_of, hS_G, t.property,
            mul_inv_cancel]
      · intro w hw
        obtain ⟨⟨d, hd⟩, -, rfl⟩ := Finset.mem_image.1 hw
        simp only [ineqWord, FreeGroup.lift_apply_of, hS_G]
        exact d.property
    have hF_not := mt (hG _ (group.isUniversal_noSolutionSentence E D)) hG_not
    rw [group.realize_noSolutionSentence, not_not] at hF_not
    obtain ⟨T, hTE, hTD⟩ := hF_not
    let θ₀ : G → FreeGroup (Fin 2) := fun x ↦ if hx : x ∈ Xset then T (idxOf x hx) else 1
    refine ⟨θ₀, ?_, ?_⟩
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := hmemX ht
      have heq := hTE (eqWord t ht) (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨t, ht⟩))
      simp only [eqWord, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one] at heq
      simpa only [θ₀, dite_eq_left h1, dite_eq_left h2, dite_eq_left h3] using heq
    · intro d hd
      have hdX : d.val ∈ Xset := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd)
      have hne := hTD (ineqWord d hd) (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨d, hd⟩))
      simp only [ineqWord, FreeGroup.lift_apply_of] at hne
      simpa only [θ₀, dite_eq_left hdX] using hne
  choose θ hθ_mul hθ_ne using hsol
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter I)
  let mkP := Filter.Product.mkMonoidHom (U : Filter I) (fun _ : I ↦ FreeGroup (Fin 2))
  let Φ : G →* (U : Filter I).Product (fun _ : I ↦ FreeGroup (Fin 2)) :=
    { toFun := fun g ↦ mkP (fun idx ↦ θ idx g)
      map_one' := by
        rw [Filter.Product.mkMonoidHom_eq_one_iff]
        let t₁ : MulRel := ⟨(1, 1, 1), one_mul 1⟩
        refine hU (eventually_ge_atTop (({t₁}, ∅) : I) |>.mono fun idx hidx ↦ ?_)
        have h11 : θ idx 1 * θ idx 1 = θ idx 1 :=
          hθ_mul idx t₁ (hidx.1 (Finset.mem_singleton_self t₁))
        exact mul_right_cancel (h11.trans (one_mul (θ idx 1)).symm)
      map_mul' := fun x y ↦ by
        rw [← map_mul mkP, Filter.Product.mkMonoidHom_eq_iff]
        let txy : MulRel := ⟨(x, y, x * y), rfl⟩
        refine hU (eventually_ge_atTop (({txy}, ∅) : I) |>.mono fun idx hidx ↦ ?_)
        exact (hθ_mul idx txy (hidx.1 (Finset.mem_singleton_self txy))).symm }
  refine ⟨I, U, Φ, (injective_iff_map_eq_one Φ).2 fun g hg ↦ ?_⟩
  by_contra hg1
  let dg : NeOne := ⟨g, hg1⟩
  have hev_ne : ∀ᶠ idx : I in (U : Filter I), θ idx g ≠ 1 :=
    hU (eventually_ge_atTop ((∅, {dg}) : I) |>.mono fun idx hidx ↦
      hθ_ne idx dg (hidx.2 (Finset.mem_singleton_self dg)))
  have hev_eq : ∀ᶠ idx : I in (U : Filter I), θ idx g = 1 :=
    Filter.Product.mkMonoidHom_eq_one_iff.1 hg
  obtain ⟨_, hne, heq⟩ := (hev_ne.and hev_eq).exists
  exact hne heq

/-- **Three-way characterization of locally fully residually free groups.** For an arbitrary group
`G : Type u` (not assumed finitely generated), the following are equivalent:
1. `G` is locally fully residually free (every finitely generated subgroup of `G` is a limit group);
2. `G` satisfies every universal sentence of the language of groups that holds in
   `FreeGroup (Fin 2)`;
3. `G` embeds into an ultrapower `(FreeGroup (Fin 2))^I / U` for some index type `I : Type u` and
   ultrafilter `U` on `I`. -/
theorem isLocallyFullyResiduallyFree_tfae.{u} (G : Type u) [Group G] :
    List.TFAE
      [IsLocallyFullyResiduallyFree G,
       ∀ σ : Language.group.Sentence, σ.IsUniversal → FreeGroup (Fin 2) ⊨ σ → G ⊨ σ,
       ∃ (I : Type u) (U : Ultrafilter I)
         (Φ : G →* (U : Filter I).Product (fun _ : I ↦ FreeGroup (Fin 2))),
         Function.Injective Φ] := by
  tfae_have 1 → 2 := fun h _ hσ hF ↦ h.realize_of_isUniversal hσ hF
  tfae_have 2 → 3 := exists_injective_ultrapower_of_forall_isUniversal
  tfae_have 3 → 1 := by
    rintro ⟨I, U, Φ, hΦ⟩
    refine isLocallyFullyResiduallyFree_iff_forall_fg_isLimitGroup.2 fun H _ ↦ ?_
    exact isLimitGroup_of_injective_ultraproduct U (fun _ ↦ FreeGroup (Fin 2))
      (ψ := Φ.comp H.subtype) (hΦ.comp H.subtype_injective)
  tfae_finish

/-- A group is locally fully residually free if and only if it satisfies every universal sentence of
the group language holding in `FreeGroup (Fin 2)`. -/
theorem isLocallyFullyResiduallyFree_iff_forall_isUniversal {G : Type*} [Group G] :
    IsLocallyFullyResiduallyFree G ↔
      ∀ σ : Language.group.Sentence, σ.IsUniversal → FreeGroup (Fin 2) ⊨ σ → G ⊨ σ :=
  ⟨fun h _ hσ hF ↦ h.realize_of_isUniversal hσ hF, fun h ↦ by
    obtain ⟨I, U, Φ, hΦ⟩ := exists_injective_ultrapower_of_forall_isUniversal h
    refine isLocallyFullyResiduallyFree_iff_forall_fg_isLimitGroup.2 fun H _ ↦ ?_
    exact isLimitGroup_of_injective_ultraproduct U (fun _ ↦ FreeGroup (Fin 2))
      (ψ := Φ.comp H.subtype) (hΦ.comp H.subtype_injective)⟩

/-- A group `G : Type u` is locally fully residually free if and only if it embeds into an
ultrapower of `FreeGroup (Fin 2)` indexed in `Type u`. -/
theorem isLocallyFullyResiduallyFree_iff_exists_injective_ultrapower.{u} (G : Type u) [Group G] :
    IsLocallyFullyResiduallyFree G ↔
      ∃ (I : Type u) (U : Ultrafilter I)
        (Φ : G →* (U : Filter I).Product (fun _ : I ↦ FreeGroup (Fin 2))),
        Function.Injective Φ :=
  ⟨fun h ↦ exists_injective_ultrapower_of_forall_isUniversal
      (isLocallyFullyResiduallyFree_iff_forall_isUniversal.1 h),
   fun ⟨_, U, Φ, hΦ⟩ ↦ isLocallyFullyResiduallyFree_iff_forall_fg_isLimitGroup.2 fun H _ ↦
      isLimitGroup_of_injective_ultraproduct U (fun _ ↦ FreeGroup (Fin 2))
        (ψ := Φ.comp H.subtype) (hΦ.comp H.subtype_injective)⟩

/-! ### Rational numbers: locally fully residually free yet not residually free -/

/-- The additive group of rational numbers (`Multiplicative ℚ`) is locally fully residually free:
clearing denominators embeds every finitely generated subgroup into `Multiplicative ℤ ≃* F₁`. -/
theorem isLocallyFullyResiduallyFree_multiplicative_rat :
    IsLocallyFullyResiduallyFree (Multiplicative ℚ) := by
  classical
  refine ⟨fun H _ ↦ ?_⟩
  obtain ⟨S, hS, hSfin⟩ := Group.fg_iff.1 ‹Group.FG H›
  let Sfin : Finset H := hSfin.toFinset
  let D : ℕ := ∏ x ∈ Sfin, (Multiplicative.toAdd (x : Multiplicative ℚ)).den
  have hDpos : 0 < D := Finset.prod_pos fun _ _ ↦ Rat.den_pos _
  have hD_int (x : H) (hx : x ∈ S) :
      ∃ z : ℤ, (D : ℚ) * Multiplicative.toAdd (x : Multiplicative ℚ) = z := by
    let q : ℚ := Multiplicative.toAdd (x : Multiplicative ℚ)
    have hxfin : x ∈ Sfin := hSfin.mem_toFinset.2 hx
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem
      (fun y : H ↦ (Multiplicative.toAdd (y : Multiplicative ℚ)).den) hxfin
    refine ⟨q.num * m, ?_⟩
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
    have hD_eq : D = q.den * m := hm
    calc (D : ℚ) * q
        = (q.den : ℚ) * (m : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            rw [hD_eq, Nat.cast_mul, Rat.num_div_den]
      _ = (m : ℚ) * ((q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ))) := by ring
      _ = (m : ℚ) * (q.num : ℚ) := by rw [mul_div_cancel₀ _ hden_ne]
      _ = ((q.num * (m : ℤ) : ℤ) : ℚ) := by push_cast; ring
  have hmem_int : ∀ x : H, ∃ z : ℤ, (D : ℚ) * Multiplicative.toAdd (x : Multiplicative ℚ) = z := by
    intro x
    have hx : x ∈ Subgroup.closure S := hS.symm ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (fun y hy ↦ hD_int y hy) ⟨0, by simp⟩ ?_ ?_ hx
    · rintro a b _ _ ⟨za, hza⟩ ⟨zb, hzb⟩
      refine ⟨za + zb, ?_⟩
      simp only [Subgroup.coe_mul, toAdd_mul, mul_add, hza, hzb, Int.cast_add]
    · rintro a _ ⟨za, hza⟩
      refine ⟨-za, ?_⟩
      simp only [Subgroup.coe_inv, toAdd_inv, mul_neg, hza, Int.cast_neg]
  choose zf hzf using hmem_int
  let ψ : H →* Multiplicative ℤ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (zf x)
      map_one' := by
        apply congrArg Multiplicative.ofAdd
        exact Int.cast_injective (α := ℚ) (by simpa using (hzf 1).symm)
      map_mul' := fun a b ↦ by
        rw [← ofAdd_add]
        apply congrArg Multiplicative.ofAdd
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_add, ← hzf a, ← hzf b, ← mul_add]
        simpa [mul_add] using (hzf (a * b)).symm }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have hz : (zf a : ℚ) = (zf b : ℚ) := congrArg Int.cast (Multiplicative.ofAdd.injective hab)
    rw [← hzf a, ← hzf b] at hz
    have hq := mul_left_cancel₀ (Nat.cast_ne_zero.2 hDpos.ne') hz
    exact Subtype.ext (Multiplicative.toAdd.injective hq)
  have hZ_FRF : IsFullyResiduallyFree (Multiplicative ℤ) :=
    (isFullyResiduallyFree_of_isFreeGroup (G := FreeGroup Unit)).of_injective
      (f := FreeGroup.mulEquivIntOfUnique.symm.toMonoidHom)
      FreeGroup.mulEquivIntOfUnique.symm.injective
  exact hZ_FRF.of_injective hψ_inj

/-- Every group homomorphism from `Multiplicative ℚ` into any free group is trivial. -/
theorem eq_one_of_monoidHom_multiplicative_rat_freeGroup {F : Type*} [Group F] [IsFreeGroup F]
    (φ : Multiplicative ℚ →* F) (x : Multiplicative ℚ) : φ x = 1 := by
  by_contra hx
  have hFRF : IsResiduallyFree F := isFullyResiduallyFree_of_isFreeGroup.isResiduallyFree
  obtain ⟨_, k, -, -, -, hmax⟩ := hFRF.exists_maximalRoot hx
  let q : ℚ := Multiplicative.toAdd x
  let y : Multiplicative ℚ := Multiplicative.ofAdd (q / (k + 1 : ℕ))
  have hy_pow : y ^ (k + 1) = x := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
      mul_div_cancel₀ q (Nat.cast_ne_zero.2 (Nat.succ_ne_zero k))]
  have hφ_pow : (φ y) ^ (k + 1) = φ x := by
    rw [← map_pow, hy_pow]
  have hle : k + 1 ≤ k := hmax (φ y) (k + 1) hφ_pow
  omega

/-- `Multiplicative ℚ` is not residually free (separating `IsLocallyFullyResiduallyFree` from
`IsResiduallyFree`). -/
theorem not_isResiduallyFree_multiplicative_rat : ¬ IsResiduallyFree (Multiplicative ℚ) := fun h ↦
  let ⟨_, φ, hφ⟩ := isResiduallyFree_def.1 h (.ofAdd (1 : ℚ)) (by simp)
  hφ (eq_one_of_monoidHom_multiplicative_rat_freeGroup φ _)

end UltraproductCharacterization

/-! ### Remeslennikov's universally free groups and Champetier–Guirardel equivalences -/

section UniversallyFreeAndEquivalences

/-- The universal commutativity sentence `∀ x ∀ y, x * y = y * x` in `Language.group`. -/
private noncomputable def commSentence : Language.group.Sentence :=
  Language.group.noSolutionSentence (n := 2) ∅
    {⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆}

private lemma isUniversal_commSentence : commSentence.IsUniversal :=
  Language.group.isUniversal_noSolutionSentence _ _

private lemma realize_commSentence_iff {G : Type*} [Group G] :
    G ⊨ commSentence ↔ IsMulCommutative G := by
  rw [commSentence, Language.group.realize_noSolutionSentence]
  simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and,
    Finset.mem_singleton, forall_eq, map_commutatorElement, ne_eq,
    commutatorElement_eq_one_iff_commute, not_exists, Classical.not_not]
  refine ⟨fun h ↦ ⟨⟨fun a b ↦ ?_⟩⟩, fun h x ↦ (commute_iff_eq _ _).2 (mul_comm' _ _)⟩
  simpa using (h ![a, b]).eq

private lemma not_realize_commSentence_freeGroup_fin_two :
    ¬ FreeGroup (Fin 2) ⊨ commSentence := fun h ↦
  not_subsingleton (Fin 2)
    (FreeGroup.isMulCommutative_iff_subsingleton.1 (realize_commSentence_iff.1 h))

/-- Every universally free group is nonabelian. -/
theorem IsUniversallyFree.not_isMulCommutative {G : Type*} [Group G] (hG : IsUniversallyFree G) :
    ¬ IsMulCommutative G := by
  rw [← realize_commSentence_iff, hG.realize_iff_of_isUniversal isUniversal_commSentence]
  exact not_realize_commSentence_freeGroup_fin_two

/-- Every universally free group is locally fully residually free. -/
theorem IsUniversallyFree.isLocallyFullyResiduallyFree {G : Type*} [Group G]
    (hG : IsUniversallyFree G) : IsLocallyFullyResiduallyFree G :=
  isLocallyFullyResiduallyFree_iff_forall_isUniversal.2
    fun _ hσ hF ↦ (hG.realize_iff_of_isUniversal hσ).2 hF

/-- **Remeslennikov's characterization for residually free groups.** A residually free group `G` is
universally free (`Th_∀(G) = Th_∀(F₂)`) if and only if `G` is locally fully residually free and
nonabelian. -/
theorem IsResiduallyFree.isUniversallyFree_iff {G : Type*} [Group G] (hRF : IsResiduallyFree G) :
    IsUniversallyFree G ↔ IsLocallyFullyResiduallyFree G ∧ ¬ IsMulCommutative G := by
  refine ⟨fun h ↦ ⟨h.isLocallyFullyResiduallyFree, h.not_isMulCommutative⟩, ?_⟩
  rintro ⟨hloc, hnonab⟩
  exact ⟨fun hσ ↦
    ⟨hRF.realize_freeGroup_of_isUniversal hnonab hσ,
     hloc.realize_of_isUniversal hσ⟩⟩

/-- Every nonabelian free group `F` of arbitrary rank is universally free. -/
theorem isUniversallyFree_of_isFreeGroup {F : Type*} [Group F] [IsFreeGroup F]
    (hF : ¬ IsMulCommutative F) : IsUniversallyFree F := by
  have hFRF : IsFullyResiduallyFree F := isFullyResiduallyFree_of_isFreeGroup
  exact (hFRF.isResiduallyFree.isUniversallyFree_iff).2 ⟨hFRF.isLocallyFullyResiduallyFree, hF⟩

/-- For any alphabet `α` with at least two distinct elements, `FreeGroup α` is universally free. -/
theorem isUniversallyFree_freeGroup {α : Type*} [Nontrivial α] :
    IsUniversallyFree (FreeGroup α) :=
  isUniversallyFree_of_isFreeGroup fun hcomm ↦
    not_subsingleton α (FreeGroup.isMulCommutative_iff_subsingleton.1 hcomm)

/-- **Remeslennikov's theorem for finitely generated groups.** A finitely generated group is
universally free if and only if it is a nonabelian limit group. -/
theorem isUniversallyFree_iff_isLimitGroup_and_not_isMulCommutative {G : Type*} [Group G]
    [Group.FG G] :
    IsUniversallyFree G ↔ IsLimitGroup G ∧ ¬ IsMulCommutative G := by
  refine ⟨fun h ↦ ⟨h.isLocallyFullyResiduallyFree.isLimitGroup, h.not_isMulCommutative⟩, ?_⟩
  rintro ⟨hlim, hnonab⟩
  exact (hlim.isFullyResiduallyFree.isResiduallyFree.isUniversallyFree_iff).2
    ⟨hlim.isLocallyFullyResiduallyFree, hnonab⟩

/-- `ℤ²` (`Multiplicative (Fin 2 → ℤ)`) is a limit group that is *not* universally free. -/
theorem not_isUniversallyFree_multiplicative_fin_two_int :
    IsLimitGroup (Multiplicative (Fin 2 → ℤ)) ∧
      ¬ IsUniversallyFree (Multiplicative (Fin 2 → ℤ)) :=
  ⟨isLimitGroup_multiplicative_fin_two_int,
   fun h ↦ h.not_isMulCommutative inferInstance⟩

/-- **Champetier–Guirardel seven-way equivalence theorem.** For any group `G : Type u`, the
following seven conditions are equivalent:
1. `G` is a limit group;
2. `G` is finitely generated and fully residually free;
3. `G` is finitely generated, residually free, and commutative transitive;
4. `G` is finitely generated, residually free, and CSA;
5. `G` is finitely generated and satisfies every universal group sentence holding in `F₂`;
6. `G` is finitely generated and embeds into the countable ultrapower `F₂^ℕ / U` for every
   nonprincipal ultrafilter `U` on `ℕ`;
7. `G` is finitely generated and embeds into an ultraproduct `∏ i, F^(i) / U` of free groups over
   some index set `I : Type u` and ultrafilter `U` on `I`. -/
theorem isLimitGroup_champetier_guirardel_tfae.{u} (G : Type u) [Group G] :
    List.TFAE
      [IsLimitGroup G,
       Group.FG G ∧ IsFullyResiduallyFree G,
       Group.FG G ∧ IsResiduallyFree G ∧ Group.IsCommTransitive G,
       Group.FG G ∧ IsResiduallyFree G ∧ Group.IsCSA G,
       Group.FG G ∧
         ∀ σ : Language.group.Sentence, σ.IsUniversal → FreeGroup (Fin 2) ⊨ σ → G ⊨ σ,
       Group.FG G ∧
         ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
           ∃ Φ : G →* (U : Filter ℕ).Product (fun _ : ℕ ↦ FreeGroup (Fin 2)),
             Function.Injective Φ,
       Group.FG G ∧
         ∃ (I : Type u) (U : Ultrafilter I) (F : I → Type u) (_ : ∀ i, Group (F i))
           (_ : ∀ i, IsFreeGroup (F i)) (Φ : G →* (U : Filter I).Product F),
           Function.Injective Φ] := by
  tfae_have 1 → 2 := isLimitGroup_iff_isFullyResiduallyFree.1
  tfae_have 2 → 3 := fun ⟨hFG, hFRF⟩ ↦ ⟨hFG, hFRF.isResiduallyFree, hFRF.isCommTransitive⟩
  tfae_have 3 → 4 := fun ⟨hFG, hRF, hCT⟩ ↦
    ⟨hFG, hRF, hRF.isCSA_of_isCommTransitive hCT⟩
  tfae_have 4 → 2 := fun ⟨hFG, hRF, hCSA⟩ ↦
    ⟨hFG, hRF.isFullyResiduallyFree_of_isCSA hCSA⟩
  tfae_have 1 ↔ 5 := isLimitGroup_iff_forall_isUniversal
  tfae_have 1 → 6 := fun hlim ↦ ⟨hlim.fg, fun U hU ↦ hlim.exists_injective_ultrapower_nat U hU⟩
  tfae_have 6 → 7 := by
    rintro ⟨hFG, h6⟩
    obtain ⟨U₀, hU₀⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    obtain ⟨Φ₀, hΦ₀⟩ := h6 U₀ hU₀
    let I : Type u := ULift.{u} ℕ
    let U : Ultrafilter I := U₀.map Equiv.ulift.symm
    let F : I → Type u := fun _ ↦ FreeGroup (ULift.{u} (Fin 2))
    let eF : FreeGroup (Fin 2) ≃* FreeGroup (ULift.{u} (Fin 2)) :=
      FreeGroup.freeGroupCongr Equiv.ulift.symm
    let liftMap :
        (U₀ : Filter ℕ).Product (fun _ : ℕ ↦ FreeGroup (Fin 2)) →*
          (U : Filter I).Product F :=
      { toFun := Quotient.map (fun f idx ↦ eF (f idx.down)) fun f₁ f₂ hf ↦ by
          change {idx : I | eF (f₁ idx.down) = eF (f₂ idx.down)} ∈ (U : Filter I)
          simp only [eF.injective.eq_iff, Ultrafilter.mem_coe, U, Ultrafilter.mem_map]
          exact hf
        map_one' := rfl
        map_mul' := fun a b ↦
          Quotient.inductionOn₂ a b fun x y ↦
            congrArg (fun g : (i : I) → F i ↦ (g : (U : Filter I).Product F))
              (funext fun idx ↦ map_mul eF (x idx.down) (y idx.down)) }
    have hlift_inj : Function.Injective liftMap := by
      refine (injective_iff_map_eq_one liftMap).2 fun q hq ↦ ?_
      obtain ⟨x, rfl⟩ := Filter.Product.mkMonoidHom_surjective q
      rw [Filter.Product.mkMonoidHom_eq_one_iff]
      have hq_mk :
          Filter.Product.mkMonoidHom (U : Filter I) F (fun idx ↦ eF (x idx.down)) = 1 := hq
      have hq' : {idx : I | eF (x idx.down) = 1} ∈ (U : Filter I) :=
        Filter.Product.mkMonoidHom_eq_one_iff.1 hq_mk
      simp only [map_eq_one_iff eF eF.injective, Ultrafilter.mem_coe, U, Ultrafilter.mem_map] at hq'
      exact hq'
    exact ⟨hFG, I, U, F, inferInstance, inferInstance, liftMap.comp Φ₀, hlift_inj.comp hΦ₀⟩
  tfae_have 7 → 1 := by
    rintro ⟨hFG, I, U, F, hgrp, hfree, Φ, hΦ⟩
    exact isLimitGroup_of_injective_ultraproduct U F hΦ
  tfae_have 2 → 1 := isLimitGroup_iff_isFullyResiduallyFree.2
  tfae_finish

/-- On nontrivial groups, `IsLocallyFullyResiduallyFree` is neither vacuous nor tautological:
`Multiplicative ℚ` satisfies it while `Multiplicative (ZMod 2)` does not. -/
theorem not_isLocallyFullyResiduallyFree_multiplicative_zmod_two :
    ¬ IsLocallyFullyResiduallyFree (Multiplicative (ZMod 2)) := fun h ↦
  not_isResiduallyFree_of_finite h.isLimitGroup.isFullyResiduallyFree.isResiduallyFree

end UniversallyFreeAndEquivalences

end TauCeti.LimitGroup
