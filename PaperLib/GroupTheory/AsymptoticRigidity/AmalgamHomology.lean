module

public import PaperLib.GroupTheory.Abelianization.Transfer
public import PaperLib.GroupTheory.FreeGroup.SchreierRank
public import PaperLib.GroupTheory.Pushout.Amalgamated
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.GroupTheory.FreeGroup.Abelianization.Basic

import PaperLib.GroupTheory.Subgroup.Simple
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Group Amalgams, Schreier Rank Thresholds, and Mayer--Vietoris Rational Homology

Universal group amalgams `Group.IsGroupAmalgam` on `Group.IsPushoutSquare`, concrete subgroup
amalgamated free products $F_1 *_{G_1 \cong_\phi G_2} F_2$ (`Subgroup.AmalgamatedProduct`),
Schreier rank thresholds and finite-index equality for subgroups of non-abelian free groups with
the index-$3$, rank-$4$ boundary kernel in `FreeGroup (Fin 2)`, the unconditional abelianized
restriction-transfer power identity, rational first homology $H_1(G; \mathbb{Q}) =
\mathbb{Q} \otimes_{\mathbb{Z}} G^{\mathrm{ab}}$ with finite-index transfer surjectivity, the
rational Mayer--Vietoris exact sequence for universal pushout squares of groups, and second rational
homology dimension formulas for free-group amalgams and infinite simple groups.

## Main declarations

- `Group.IsGroupAmalgam`, `Group.IsGroupAmalgam.congr_apex`, `Group.IsGroupAmalgam.congr_iff`,
  `Group.isGroupAmalgam_pushoutI`: universal group amalgams and isomorphism invariance.
- `Subgroup.AmalgamFactor`, `Subgroup.amalgamSpan`, `Subgroup.AmalgamatedProduct`,
  `Subgroup.amalgamInl`, `Subgroup.amalgamInr`, `Subgroup.amalgamInl_injective`,
  `Subgroup.amalgamInr_injective`, `Subgroup.sup_range_amalgamInl_amalgamInr`,
  `Subgroup.isGroupAmalgam_amalgamatedProduct`, `Group.IsGroupAmalgam.of_mulEquiv`,
  `Group.exists_nontrivial_isGroupAmalgam`, `Group.exists_nontrivial_not_isGroupAmalgam`: concrete
  amalgamated free products along $\phi : G_1 \simeq^* G_2$ and `[Nontrivial]` witnesses.
- `IsFreeGroup.rank_subgroup_gt_two_mul_of_four_le_index`, `IsFreeGroup.index_eq_of_mulEquiv`,
  `Group.f2ModThreeHom`, `Group.f2ModThreeKer`, `Group.index_f2ModThreeKer`,
  `Group.rank_f2ModThreeKer`: Schreier rank bound $\mathrm{rank}(G) > 2\,\mathrm{rank}(F)$, index
  equality for isomorphic subgroups of non-abelian free groups, and the index-$3$, rank-$4$
  boundary kernel in `FreeGroup (Fin 2)`.
- `Abelianization.map_subtype_comp_transfer`, `Group.RatAbelianization`,
  `Group.ratAbelianizationElem`, `Group.ratAbelianizationMap`,
  `Group.ratAbelianizationLinearEquiv`, `Group.ratAbelianizationDualEquiv`,
  `Group.surjective_ratAbelianizationMap_subtype`: abelianized transfer power identity, rational
  first homology $H_1(G; \mathbb{Q})$, and finite-index transfer surjectivity.
- `Group.amalgamHomPullbackSubmodule`, `Group.amalgamHomPullbackLinearEquiv`,
  `Group.mayerVietorisMap`, `Group.AmalgamSecondRatHomology`, `Group.mayerVietorisSumMap`,
  `Group.surjective_mayerVietorisSumMap`, `Group.ker_mayerVietorisSumMap_eq_range`: rational
  Mayer--Vietoris exactness for universal pushout squares of groups.
- `Group.freeGroupBasisRatAbelianization`, `Group.instModuleFiniteRatAbelianizationOfFG`,
  `Group.moduleFinite_ratAbelianization_of_isFreeGroup`,
  `Group.finrank_ratAbelianization_of_isFreeGroup`, `Group.finrank_amalgamSecondRatHomology_ge`,
  `Group.exists_ne_zero_mem_amalgamSecondRatHomology_of_rank_gt`,
  `Group.finrank_amalgamSecondRatHomology_eq_of_subsingleton_ratAbelianization`,
  `Group.subsingleton_ratAbelianization_of_commutator_eq_top`,
  `Group.commutator_eq_top_of_infinite_of_isSimpleGroup`: free-group rational homology basis,
  second rational homology dimension formulas, and perfection of infinite simple groups.
-/

@[expose] public section

section GroupAmalgamPredicates

universe w

namespace Group

section Basic

variable {G₀ G₁ G₂ Γ : Type*} [Group G₀] [Group G₁] [Group G₂] [Group Γ]

/-- A group square $(\iota_1, \iota_2, j_1, j_2)$ is a **group amalgam** (at target universe $w$)
if both span homomorphisms $\iota_1$ and $\iota_2$ are injective and the square is a universal
pushout square of groups (`Group.IsPushoutSquare`). -/
def IsGroupAmalgam (ι₁ : G₀ →* G₁) (ι₂ : G₀ →* G₂) (j₁ : G₁ →* Γ) (j₂ : G₂ →* Γ) : Prop :=
  Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ IsPushoutSquare.{w} ι₁ ι₂ j₁ j₂

/-- Unfolding identity for `Group.IsGroupAmalgam`. -/
lemma isGroupAmalgam_def (ι₁ : G₀ →* G₁) (ι₂ : G₀ →* G₂) (j₁ : G₁ →* Γ) (j₂ : G₂ →* Γ) :
    IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂ =
      (Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ IsPushoutSquare.{w} ι₁ ι₂ j₁ j₂) := rfl

/-- Characterization of `Group.IsGroupAmalgam`. -/
@[simp, grind =] lemma isGroupAmalgam_iff (ι₁ : G₀ →* G₁) (ι₂ : G₀ →* G₂)
    (j₁ : G₁ →* Γ) (j₂ : G₂ →* Γ) :
    IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂ ↔
      Function.Injective ι₁ ∧ Function.Injective ι₂ ∧ IsPushoutSquare.{w} ι₁ ι₂ j₁ j₂ := Iff.rfl

/-- The left span homomorphism of a `Group.IsGroupAmalgam` is injective. -/
lemma IsGroupAmalgam.injective_left {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ}
    {j₂ : G₂ →* Γ} (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) : Function.Injective ι₁ := h.1

/-- The right span homomorphism of a `Group.IsGroupAmalgam` is injective. -/
lemma IsGroupAmalgam.injective_right {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ}
    {j₂ : G₂ →* Γ} (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) : Function.Injective ι₂ := h.2.1

/-- The underlying square of a `Group.IsGroupAmalgam` is a `Group.IsPushoutSquare`. -/
lemma IsGroupAmalgam.isPushoutSquare {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ}
    {j₂ : G₂ →* Γ} (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) : IsPushoutSquare.{w} ι₁ ι₂ j₁ j₂ := h.2.2

/-- The underlying square of a `Group.IsGroupAmalgam` commutes. -/
lemma IsGroupAmalgam.isCommutingSquare {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ}
    {j₂ : G₂ →* Γ} (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) : ι₁.IsCommutingSquare ι₂ j₁ j₂ :=
  h.isPushoutSquare.isCommutingSquare

/-- Symmetry of `Group.IsGroupAmalgam` upon swapping the two factors. -/
theorem IsGroupAmalgam.symm {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ}
    {j₂ : G₂ →* Γ} (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) : IsGroupAmalgam.{w} ι₂ ι₁ j₂ j₁ :=
  ⟨h.injective_right, h.injective_left, h.isPushoutSquare.symm⟩

/-- Transport of `Group.IsGroupAmalgam` along an apex isomorphism $\psi : \Gamma \simeq^* \Gamma'$
commuting with the cocone homomorphisms. -/
theorem IsGroupAmalgam.congr_apex {Γ' : Type*} [Group Γ'] {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂}
    {j₁ : G₁ →* Γ} {j₂ : G₂ →* Γ} {j₁' : G₁ →* Γ'} {j₂' : G₂ →* Γ'}
    (h : IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂) (ψ : Γ ≃* Γ')
    (hj₁ : ψ.toMonoidHom.comp j₁ = j₁') (hj₂ : ψ.toMonoidHom.comp j₂ = j₂') :
    IsGroupAmalgam.{w} ι₁ ι₂ j₁' j₂' :=
  ⟨h.injective_left, h.injective_right,
    h.isPushoutSquare.of_mulEquiv (e₀ := MulEquiv.refl G₀) (e₁ := MulEquiv.refl G₁)
      (e₂ := MulEquiv.refl G₂) (e := ψ)
      ((MonoidHom.id_comp ι₁).trans (MonoidHom.comp_id ι₁).symm)
      ((MonoidHom.id_comp ι₂).trans (MonoidHom.comp_id ι₂).symm)
      (hj₁.trans (MonoidHom.comp_id j₁').symm) (hj₂.trans (MonoidHom.comp_id j₂').symm)⟩

end Basic

section Congruence

private lemma injective_congr_of_mulEquiv {A B A' B' : Type*}
    [MulOneClass A] [MulOneClass B] [MulOneClass A'] [MulOneClass B']
    {f : A →* B} {f' : A' →* B'} {eA : A ≃* A'} {eB : B ≃* B'}
    (h : (eB : B →* B').comp f = f'.comp (eA : A →* A')) :
    Function.Injective f ↔ Function.Injective f' := by
  rw [← EquivLike.comp_injective f eB,
    show (eB ∘ f : A → B') = f' ∘ eA from DFunLike.ext'_iff.mp h,
    EquivLike.injective_comp]

variable {G₀ G₁ G₂ Γ G₀' G₁' G₂' Γ' : Type*} [Group G₀] [Group G₁] [Group G₂] [Group Γ]
  [Group G₀'] [Group G₁'] [Group G₂'] [Group Γ']

/-- Equivalence of `Group.IsGroupAmalgam` across compatible vertex group isomorphisms. -/
theorem IsGroupAmalgam.congr_iff {ι₁ : G₀ →* G₁} {ι₂ : G₀ →* G₂} {j₁ : G₁ →* Γ} {j₂ : G₂ →* Γ}
    {ι₁' : G₀' →* G₁'} {ι₂' : G₀' →* G₂'} {j₁' : G₁' →* Γ'} {j₂' : G₂' →* Γ'}
    {e₀ : G₀ ≃* G₀'} {e₁ : G₁ ≃* G₁'} {e₂ : G₂ ≃* G₂'} {e : Γ ≃* Γ'}
    (hι₁ : (e₁ : G₁ →* G₁').comp ι₁ = ι₁'.comp (e₀ : G₀ →* G₀'))
    (hι₂ : (e₂ : G₂ →* G₂').comp ι₂ = ι₂'.comp (e₀ : G₀ →* G₀'))
    (hj₁ : (e : Γ →* Γ').comp j₁ = j₁'.comp (e₁ : G₁ →* G₁'))
    (hj₂ : (e : Γ →* Γ').comp j₂ = j₂'.comp (e₂ : G₂ →* G₂')) :
    IsGroupAmalgam.{w} ι₁ ι₂ j₁ j₂ ↔ IsGroupAmalgam.{w} ι₁' ι₂' j₁' j₂' := by
  rw [isGroupAmalgam_iff, isGroupAmalgam_iff, injective_congr_of_mulEquiv hι₁,
    injective_congr_of_mulEquiv hι₂, IsPushoutSquare.congr_iff hι₁ hι₂ hj₁ hj₂]

end Congruence

/-- For any `Bool`-indexed span $\varphi : \forall b : \mathrm{Bool},\, G_0 \to^* G(b)$ of injective
group homomorphisms, the canonical `Monoid.PushoutI` square is a `Group.IsGroupAmalgam`. -/
theorem isGroupAmalgam_pushoutI {G₀ : Type*} {G : Bool → Type*} [Group G₀]
    [∀ b, Group (G b)] {φ : ∀ b : Bool, G₀ →* G b} (hφ : ∀ b, Function.Injective (φ b)) :
    IsGroupAmalgam.{w} (φ false) (φ true)
      (Monoid.PushoutI.of (φ := φ) false) (Monoid.PushoutI.of (φ := φ) true) :=
  ⟨hφ false, hφ true, isPushoutSquare_pushoutI φ⟩

end Group

end GroupAmalgamPredicates

section SubgroupAmalgamatedProduct

universe w

namespace Subgroup

/-- `Bool`-indexed factor carrier selecting $F_1$ at `Bool.false` and $F_2$ at `Bool.true`. -/
def AmalgamFactor (F₁ F₂ : Type w) : Bool → Type w
  | false => F₁
  | true => F₂

/-- Unfolding identity for `Subgroup.AmalgamFactor`. -/
lemma amalgamFactor_def (F₁ F₂ : Type w) (b : Bool) :
    AmalgamFactor F₁ F₂ b = Bool.casesOn b F₁ F₂ := by cases b <;> rfl

/-- The `false` branch of `Subgroup.AmalgamFactor F₁ F₂` is `F₁`. -/
@[simp, grind =] lemma amalgamFactor_false (F₁ F₂ : Type w) : AmalgamFactor F₁ F₂ false = F₁ := rfl

/-- The `true` branch of `Subgroup.AmalgamFactor F₁ F₂` is `F₂`. -/
@[simp, grind =] lemma amalgamFactor_true (F₁ F₂ : Type w) : AmalgamFactor F₁ F₂ true = F₂ := rfl

variable {F₁ F₂ : Type w} [Group F₁] [Group F₂]

/-- Group structure on each branch of `Subgroup.AmalgamFactor`. -/
@[instance_reducible] instance instGroupAmalgamFactor : ∀ b : Bool, Group (AmalgamFactor F₁ F₂ b)
  | false => ‹Group F₁›
  | true => ‹Group F₂›

variable {G₁ : Subgroup F₁} {G₂ : Subgroup F₂}

/-- `Bool`-indexed span mapping $G_1$ into $F_1$ via `Subgroup.subtype` at `Bool.false` and
$G_2.\mathrm{subtype} \circ \phi$ at `Bool.true`. -/
def amalgamSpan (ϕ : G₁ ≃* G₂) : ∀ b : Bool, G₁ →* AmalgamFactor F₁ F₂ b
  | false => G₁.subtype
  | true => G₂.subtype.comp ϕ.toMonoidHom

/-- Unfolding identity for `Subgroup.amalgamSpan`. -/
lemma amalgamSpan_def (ϕ : G₁ ≃* G₂) (b : Bool) :
    amalgamSpan (F₁ := F₁) (F₂ := F₂) ϕ b = Bool.rec (motive := fun c ↦ G₁ →* AmalgamFactor F₁ F₂ c)
      G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) b := by cases b <;> rfl

/-- The `false` branch of `Subgroup.amalgamSpan` is `G₁.subtype`. -/
@[simp, grind =] lemma amalgamSpan_false (ϕ : G₁ ≃* G₂) : amalgamSpan ϕ false = G₁.subtype := rfl

/-- The `true` branch of `Subgroup.amalgamSpan` is `G₂.subtype.comp ϕ.toMonoidHom`. -/
@[simp, grind =] lemma amalgamSpan_true (ϕ : G₁ ≃* G₂) :
    amalgamSpan ϕ true = G₂.subtype.comp ϕ.toMonoidHom := rfl

/-- Both branches of `Subgroup.amalgamSpan` are injective group homomorphisms. -/
theorem injective_amalgamSpan (ϕ : G₁ ≃* G₂) : ∀ b : Bool, Function.Injective (amalgamSpan ϕ b)
  | false => G₁.subtype_injective
  | true => G₂.subtype_injective.comp ϕ.injective

variable (F₁ F₂ G₁ G₂) in
/-- Concrete amalgamated free product $F_1 *_{G_1 \cong_\phi G_2} F_2$ via `Monoid.PushoutI`. -/
def AmalgamatedProduct (ϕ : G₁ ≃* G₂) : Type w := Monoid.PushoutI (amalgamSpan ϕ)

/-- Unfolding identity for `Subgroup.AmalgamatedProduct`. -/
lemma amalgamatedProduct_def (ϕ : G₁ ≃* G₂) :
    AmalgamatedProduct F₁ F₂ G₁ G₂ ϕ = Monoid.PushoutI (amalgamSpan ϕ) := rfl

/-- Group structure on `Subgroup.AmalgamatedProduct`. -/
@[instance_reducible]
instance instGroupAmalgamatedProduct (ϕ : G₁ ≃* G₂) : Group (AmalgamatedProduct F₁ F₂ G₁ G₂ ϕ) :=
  inferInstanceAs (Group (Monoid.PushoutI (amalgamSpan ϕ)))

/-- Canonical left factor homomorphism $j_1 : F_1 \to^* F_1 *_{G_1 \cong_\phi G_2} F_2$. -/
def amalgamInl (ϕ : G₁ ≃* G₂) : F₁ →* AmalgamatedProduct F₁ F₂ G₁ G₂ ϕ :=
  Monoid.PushoutI.of (G := AmalgamFactor F₁ F₂) (φ := amalgamSpan ϕ) false

/-- Unfolding identity for `Subgroup.amalgamInl`. -/
lemma amalgamInl_def (ϕ : G₁ ≃* G₂) :
    amalgamInl ϕ = Monoid.PushoutI.of (G := AmalgamFactor F₁ F₂) (φ := amalgamSpan ϕ) false := rfl

/-- Canonical right factor homomorphism $j_2 : F_2 \to^* F_1 *_{G_1 \cong_\phi G_2} F_2$. -/
def amalgamInr (ϕ : G₁ ≃* G₂) : F₂ →* AmalgamatedProduct F₁ F₂ G₁ G₂ ϕ :=
  Monoid.PushoutI.of (G := AmalgamFactor F₁ F₂) (φ := amalgamSpan ϕ) true

/-- Unfolding identity for `Subgroup.amalgamInr`. -/
lemma amalgamInr_def (ϕ : G₁ ≃* G₂) :
    amalgamInr ϕ = Monoid.PushoutI.of (G := AmalgamFactor F₁ F₂) (φ := amalgamSpan ϕ) true := rfl

/-- Injectivity of the left factor inclusion `Subgroup.amalgamInl`. -/
theorem amalgamInl_injective (ϕ : G₁ ≃* G₂) : Function.Injective (amalgamInl ϕ) :=
  Monoid.PushoutI.of_injective (injective_amalgamSpan ϕ) false

/-- Injectivity of the right factor inclusion `Subgroup.amalgamInr`. -/
theorem amalgamInr_injective (ϕ : G₁ ≃* G₂) : Function.Injective (amalgamInr ϕ) :=
  Monoid.PushoutI.of_injective (injective_amalgamSpan ϕ) true

/-- Equality cancellation for the injective left factor inclusion `Subgroup.amalgamInl`. -/
@[simp] lemma amalgamInl_inj (ϕ : G₁ ≃* G₂) {x y : F₁} :
    amalgamInl ϕ x = amalgamInl ϕ y ↔ x = y := (amalgamInl_injective ϕ).eq_iff

/-- Equality cancellation for the injective right factor inclusion `Subgroup.amalgamInr`. -/
@[simp] lemma amalgamInr_inj (ϕ : G₁ ≃* G₂) {x y : F₂} :
    amalgamInr ϕ x = amalgamInr ϕ y ↔ x = y := (amalgamInr_injective ϕ).eq_iff

/-- `Subgroup.amalgamInl` maps an element to `1` iff it is `1`. -/
@[simp] lemma amalgamInl_eq_one (ϕ : G₁ ≃* G₂) {x : F₁} :
    amalgamInl ϕ x = 1 ↔ x = 1 := map_eq_one_iff (amalgamInl ϕ) (amalgamInl_injective ϕ)

/-- `Subgroup.amalgamInr` maps an element to `1` iff it is `1`. -/
@[simp] lemma amalgamInr_eq_one (ϕ : G₁ ≃* G₂) {x : F₂} :
    amalgamInr ϕ x = 1 ↔ x = 1 := map_eq_one_iff (amalgamInr ϕ) (amalgamInr_injective ϕ)

/-- Amalgamation relation identifying `x : G₁` in the left factor with `ϕ x : G₂` in the right. -/
@[simp, grind =] lemma amalgamInl_subtype_eq_amalgamInr (ϕ : G₁ ≃* G₂) (x : G₁) :
    amalgamInl ϕ (x : F₁) = amalgamInr ϕ (ϕ x : F₂) :=
  (Monoid.PushoutI.of_apply_eq_base (amalgamSpan ϕ) false x).trans
    (Monoid.PushoutI.of_apply_eq_base (amalgamSpan ϕ) true x).symm

/-- Images of `Subgroup.amalgamInl` and `Subgroup.amalgamInr` generate the amalgamated product. -/
@[simp] lemma sup_range_amalgamInl_amalgamInr (ϕ : G₁ ≃* G₂) :
    (amalgamInl ϕ).range ⊔ (amalgamInr ϕ).range = ⊤ :=
  Monoid.PushoutI.sup_range_of_eq_top (G := AmalgamFactor F₁ F₂) (amalgamSpan ϕ)

/-- `Subgroup.AmalgamatedProduct` forms a `Group.IsGroupAmalgam` in every target universe $u$. -/
theorem isGroupAmalgam_amalgamatedProduct.{u} (ϕ : G₁ ≃* G₂) :
    Group.IsGroupAmalgam.{u} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom)
      (amalgamInl ϕ) (amalgamInr ϕ) :=
  Group.isGroupAmalgam_pushoutI (G := AmalgamFactor F₁ F₂) (injective_amalgamSpan ϕ)

end Subgroup

namespace Group

/-- Any isomorphism $\psi : F_1 *_{G_1 \cong_\phi G_2} F_2 \simeq^* \Gamma$ commuting with
`amalgamInl` and `amalgamInr` yields `Group.IsGroupAmalgam` in every target universe $v$. -/
theorem IsGroupAmalgam.of_mulEquiv.{v} {F₁ F₂ : Type w} [Group F₁] [Group F₂]
    {Γ : Type*} [Group Γ] {G₁ : Subgroup F₁} {G₂ : Subgroup F₂} {ϕ : G₁ ≃* G₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (ψ : Subgroup.AmalgamatedProduct F₁ F₂ G₁ G₂ ϕ ≃* Γ)
    (hj₁ : ψ.toMonoidHom.comp (Subgroup.amalgamInl ϕ) = j₁)
    (hj₂ : ψ.toMonoidHom.comp (Subgroup.amalgamInr ϕ) = j₂) :
    IsGroupAmalgam.{v} G₁.subtype (G₂.subtype.comp ϕ.toMonoidHom) j₁ j₂ :=
  (Subgroup.isGroupAmalgam_amalgamatedProduct ϕ).congr_apex ψ hj₁ hj₂

/-- Non-vacuity witness for `Group.IsGroupAmalgam` on $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$. -/
theorem exists_nontrivial_isGroupAmalgam :
    ∃ (G₀ G₁ G₂ Γ : Type) (_ : Group G₀) (_ : Group G₁) (_ : Group G₂) (_ : Group Γ)
      (_ : Nontrivial G₀) (_ : Nontrivial G₁) (_ : Nontrivial G₂) (_ : Nontrivial Γ)
      (ι₁ : G₀ →* G₁) (ι₂ : G₀ →* G₂) (j₁ : G₁ →* Γ) (j₂ : G₂ →* Γ),
      IsGroupAmalgam.{0} ι₁ ι₂ j₁ j₂ := by
  let H : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  have hH : Nontrivial H := ⟨⟨1, ⟨Multiplicative.ofAdd (2 : ℤ), Subgroup.mem_zpowers _⟩, by decide⟩⟩
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  let Γ := Subgroup.AmalgamatedProduct (Multiplicative ℤ) (Multiplicative ℤ) H H (MulEquiv.refl H)
  exact ⟨H, Multiplicative ℤ, Multiplicative ℤ, Γ, inferInstance, inferInstance, inferInstance,
    inferInstance, hH, hZ, hZ, Function.Injective.nontrivial (Subgroup.amalgamInl_injective _),
    H.subtype, H.subtype.comp (MulEquiv.refl H).toMonoidHom, Subgroup.amalgamInl (MulEquiv.refl H),
    Subgroup.amalgamInr (MulEquiv.refl H), Subgroup.isGroupAmalgam_amalgamatedProduct _⟩

/-- Non-tautology witness for `Group.IsGroupAmalgam` on `[Nontrivial]` groups. -/
theorem exists_nontrivial_not_isGroupAmalgam :
    ∃ (G₀ G₁ G₂ Γ : Type) (_ : Group G₀) (_ : Group G₁) (_ : Group G₂) (_ : Group Γ)
      (_ : Nontrivial G₀) (_ : Nontrivial G₁) (_ : Nontrivial G₂) (_ : Nontrivial Γ)
      (ι₁ : G₀ →* G₁) (ι₂ : G₀ →* G₂) (j₁ : G₁ →* Γ) (j₂ : G₂ →* Γ),
      ι₁.IsCommutingSquare ι₂ j₁ j₂ ∧ ¬ IsGroupAmalgam.{0} ι₁ ι₂ j₁ j₂ := by
  have hZ : Nontrivial (Multiplicative ℤ) :=
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩
  refine ⟨Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ, Multiplicative ℤ,
    inferInstance, inferInstance, inferInstance, inferInstance, hZ, hZ, hZ, hZ,
    powMonoidHom 2, powMonoidHom 2, MonoidHom.id _, MonoidHom.id _,
    MonoidHom.isCommutingSquare_powTwo_id (Multiplicative ℤ), fun h ↦ ?_⟩
  exact not_isPushoutSquare_powTwo_id h.isPushoutSquare

end Group

end SubgroupAmalgamatedProduct

section SchreierAmalgamRank

universe u

namespace IsFreeGroup

/-- Whenever $F$ is a finitely generated free group of rank $\mathrm{rank}(F) \ge 2$ and $G \le F$
is a subgroup of finite index $[F : G] \ge 4$, $\mathrm{rank}(G) > 2\,\mathrm{rank}(F)$. -/
theorem rank_subgroup_gt_two_mul_of_four_le_index {F : Type u} [Group F] [IsFreeGroup F]
    [Group.FG F] (G : Subgroup F) [G.FiniteIndex] (hf : 2 ≤ Group.rank F) (hd : 4 ≤ G.index) :
    2 * Group.rank F < Group.rank G := by
  have hrank := rank_subgroup_eq_of_pos G (by omega)
  rw [Group.reducedRank_def] at hrank
  have hge := Nat.mul_le_mul_right (Group.rank F - 1) hd; omega

/-- If $F$ is a finitely generated non-abelian free group ($\mathrm{rank}(F) \ge 2$) and
$G_1, G_2 \le F$ are isomorphic finite-index subgroups, then $[F : G_1] = [F : G_2]$. -/
theorem index_eq_of_mulEquiv {F : Type u} [Group F] [IsFreeGroup F] [Group.FG F]
    {G₁ G₂ : Subgroup F} [G₁.FiniteIndex] [G₂.FiniteIndex]
    (hf : 2 ≤ Group.rank F) (ϕ : G₁ ≃* G₂) : G₁.index = G₂.index := by
  have h1 := reducedRankInt_subgroup_eq G₁
  have h2 := reducedRankInt_subgroup_eq G₂
  rw [Group.reducedRankInt_congr ϕ] at h1
  have hne : Group.reducedRankInt F ≠ 0 := by rw [Group.reducedRankInt_def]; omega
  exact Int.ofNat.inj (mul_right_cancel₀ hne (h1.symm.trans h2))

end IsFreeGroup

namespace Group

/-- Homomorphism $\pi_0 : F_2 \to^* \mathrm{Multiplicative}(\mathrm{ZMod}\ 3)$ on generator `0`. -/
def f2ModThreeHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 3) :=
  FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd (1 : ZMod 3) else 1

/-- Unfolding identity for `Group.f2ModThreeHom`. -/
lemma f2ModThreeHom_def : f2ModThreeHom =
    FreeGroup.lift fun i : Fin 2 ↦ if i = 0 then Multiplicative.ofAdd (1 : ZMod 3) else 1 := rfl

/-- `Group.f2ModThreeHom` sends generator `0` to `Multiplicative.ofAdd (1 : ZMod 3)`. -/
@[simp, grind =] lemma f2ModThreeHom_of_zero :
    f2ModThreeHom (FreeGroup.of 0) = Multiplicative.ofAdd (1 : ZMod 3) := by simp [f2ModThreeHom]

/-- `Group.f2ModThreeHom` sends generator `1` to `1`. -/
@[simp, grind =] lemma f2ModThreeHom_of_one : f2ModThreeHom (FreeGroup.of 1) = 1 := by
  simp [f2ModThreeHom]

/-- Surjectivity of `Group.f2ModThreeHom` onto `Multiplicative (ZMod 3)`. -/
theorem surjective_f2ModThreeHom : Function.Surjective f2ModThreeHom := fun y ↦
  ⟨FreeGroup.of 0 ^ y.toAdd.val, by
    rw [map_pow, f2ModThreeHom_of_zero]
    exact Multiplicative.toAdd.injective (by simp [toAdd_pow, toAdd_ofAdd])⟩

/-- Explicit index-$3$ normal subgroup $\ker(\pi_0) \le \mathrm{FreeGroup}(\mathrm{Fin}\ 2)$. -/
def f2ModThreeKer : Subgroup (FreeGroup (Fin 2)) := f2ModThreeHom.ker

/-- Unfolding identity for `Group.f2ModThreeKer`. -/
lemma f2ModThreeKer_def : f2ModThreeKer = f2ModThreeHom.ker := rfl

/-- Membership characterization for `Group.f2ModThreeKer`. -/
@[simp, grind =] lemma mem_f2ModThreeKer_iff (w : FreeGroup (Fin 2)) :
    w ∈ f2ModThreeKer ↔ f2ModThreeHom w = 1 := Iff.rfl

/-- `Group.f2ModThreeKer` has exact index $3$ in `FreeGroup (Fin 2)`. -/
@[simp, grind =] theorem index_f2ModThreeKer : f2ModThreeKer.index = 3 := by
  rw [f2ModThreeKer_def, Subgroup.index_ker,
    MonoidHom.range_eq_top_of_surjective _ surjective_f2ModThreeHom]
  have e : (⊤ : Subgroup (Multiplicative (ZMod 3))) ≃ Multiplicative (ZMod 3) := Equiv.Set.univ _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- `Group.f2ModThreeKer` has finite index in `FreeGroup (Fin 2)`. -/
instance instFiniteIndexF2ModThreeKer : f2ModThreeKer.FiniteIndex :=
  ⟨by rw [index_f2ModThreeKer]; decide⟩

/-- At $\mathrm{rank}(F_2) = 2$ and $[F_2 : \ker(\pi_0)] = 3$, `f2ModThreeKer` has rank $4$. -/
@[simp, grind =] theorem rank_f2ModThreeKer : Group.rank f2ModThreeKer = 4 := by
  have hpos : 1 ≤ Group.rank (FreeGroup (Fin 2)) := by
    rw [FreeGroup.rank_eq_card, Nat.card_fin]; decide
  rw [IsFreeGroup.rank_subgroup_eq_of_pos f2ModThreeKer hpos, index_f2ModThreeKer,
    FreeGroup.reducedRank_eq_card_sub_one, Nat.card_fin]

end Group

end SchreierAmalgamRank

section RationalAbelianizationFunctoriality

open scoped TensorProduct

namespace Abelianization

/-- **Unconditional restriction-transfer power identity**: for any group $G$ and finite-index
subgroup $H \le G$, `(Group.Abelianization.map H.subtype).comp (Group.Abelianization.transfer H)`
equals `powMonoidHom H.index` on `Group.Abelianization G`. -/
@[simp] theorem map_subtype_comp_transfer {G : Type*} [Group G] (H : Subgroup G) [H.FiniteIndex] :
    (Group.Abelianization.map H.subtype).comp (Group.Abelianization.transfer H) =
      powMonoidHom H.index :=
  MonoidHom.ext (Group.Abelianization.map_subtype_transfer H)

end Abelianization

namespace Group

/-- Rational first homology $\mathbb{Q} \otimes_{\mathbb{Z}} G^{\mathrm{ab}}$ of a group $G$. -/
abbrev RatAbelianization (G : Type*) [Group G] : Type _ := ℚ ⊗[ℤ] Additive (Group.Abelianization G)

/-- Pure rational homology element $q \otimes [g] \in H_1(G; \mathbb{Q})$. -/
def ratAbelianizationElem {G : Type*} [Group G] (q : ℚ) (g : G) : RatAbelianization G :=
  q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g)

/-- Unfolding identity for `Group.ratAbelianizationElem`. -/
lemma ratAbelianizationElem_def {G : Type*} [Group G] (q : ℚ) (g : G) :
    ratAbelianizationElem q g = q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g) := rfl

/-- The identity element maps to `0` under `Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationElem_one {G : Type*} [Group G] (q : ℚ) :
    ratAbelianizationElem q (1 : G) = 0 := by simp [ratAbelianizationElem]

/-- Scaling by `0 : ℚ` gives `0` in `Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationElem_zero_left {G : Type*} [Group G] (g : G) :
    ratAbelianizationElem 0 g = 0 := by simp [ratAbelianizationElem]

/-- `Group.ratAbelianizationElem q` sends group products to sums in $H_1(G; \mathbb{Q})$. -/
@[simp, grind =] lemma ratAbelianizationElem_mul {G : Type*} [Group G] (q : ℚ) (g₁ g₂ : G) :
    ratAbelianizationElem q (g₁ * g₂) =
      ratAbelianizationElem q g₁ + ratAbelianizationElem q g₂ := by
  rw [ratAbelianizationElem_def, map_mul, ofMul_mul, TensorProduct.tmul_add]; rfl

/-- `Group.ratAbelianizationElem q` sends group inverses to negations in $H_1(G; \mathbb{Q})$. -/
@[simp, grind =] lemma ratAbelianizationElem_inv {G : Type*} [Group G] (q : ℚ) (g : G) :
    ratAbelianizationElem q g⁻¹ = -ratAbelianizationElem q g := by
  rw [ratAbelianizationElem_def, map_inv, ofMul_inv, TensorProduct.tmul_neg]; rfl

/-- Rational scalar multiplication on `Group.ratAbelianizationElem` multiplies the coefficient. -/
@[simp, grind =] lemma smul_ratAbelianizationElem {G : Type*} [Group G] (c q : ℚ) (g : G) :
    c • ratAbelianizationElem q g = ratAbelianizationElem (c * q) g := by
  rw [ratAbelianizationElem_def, ratAbelianizationElem_def, TensorProduct.smul_tmul', smul_eq_mul]

/-- Natural-number powers scale the rational coefficient of `Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationElem_pow {G : Type*} [Group G] (q : ℚ) (g : G) (n : ℕ) :
    ratAbelianizationElem q (g ^ n) = ratAbelianizationElem ((n : ℚ) * q) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ratAbelianizationElem q (g ^ (n + 1))
        = (n : ℚ) • ratAbelianizationElem q g + (1 : ℚ) • ratAbelianizationElem q g := by
          rw [pow_succ, ratAbelianizationElem_mul, ih, smul_ratAbelianizationElem, one_smul]
      _ = ratAbelianizationElem ((↑(n + 1) : ℚ) * q) g := by
          rw [← add_smul, smul_ratAbelianizationElem, Nat.cast_succ]

/-- Integer powers scale the rational coefficient of `Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationElem_zpow {G : Type*} [Group G] (q : ℚ) (g : G) (n : ℤ) :
    ratAbelianizationElem q (g ^ n) = ratAbelianizationElem ((n : ℚ) * q) g := by
  cases n with
  | ofNat n => simp
  | negSucc n =>
    rw [zpow_negSucc, ratAbelianizationElem_inv, ratAbelianizationElem_pow, Int.cast_negSucc,
      neg_mul, ← neg_one_smul ℚ (ratAbelianizationElem _ g), smul_ratAbelianizationElem,
      neg_one_mul]

/-- Two $\mathbb{Q}$-linear maps out of `Group.RatAbelianization` $G$ are equal if they agree on
`Group.ratAbelianizationElem` $1\ g$ for every $g \in G$. -/
theorem ratAbelianization_hom_ext {G M : Type*} [Group G] [AddCommGroup M] [Module ℚ M]
    {f₁ f₂ : RatAbelianization G →ₗ[ℚ] M}
    (h : ∀ g : G, f₁ (ratAbelianizationElem 1 g) = f₂ (ratAbelianizationElem 1 g)) : f₁ = f₂ := by
  refine LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun q a ↦ ?_)
    (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv])
  obtain ⟨g, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
  have hq : q ⊗ₜ[ℤ] Additive.ofMul (Group.Abelianization.of g) = q • ratAbelianizationElem 1 g := by
    rw [smul_ratAbelianizationElem, mul_one, ratAbelianizationElem_def]
  rw [hq, map_smul, map_smul, h]

/-- Induced $\mathbb{Q}$-linear map $f_* : H_1(G; \mathbb{Q}) \to H_1(H; \mathbb{Q})$. -/
def ratAbelianizationMap {G H : Type*} [Group G] [Group H] (f : G →* H) :
    RatAbelianization G →ₗ[ℚ] RatAbelianization H :=
  LinearMap.baseChange ℚ (Group.Abelianization.map f).toAdditive.toIntLinearMap

/-- Unfolding identity for `Group.ratAbelianizationMap`. -/
lemma ratAbelianizationMap_def {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ratAbelianizationMap f =
      LinearMap.baseChange ℚ (Group.Abelianization.map f).toAdditive.toIntLinearMap := rfl

/-- Action of `Group.ratAbelianizationMap f` on pure elements `Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationMap_elem {G H : Type*} [Group G] [Group H]
    (f : G →* H) (q : ℚ) (g : G) :
    ratAbelianizationMap f (ratAbelianizationElem q g) = ratAbelianizationElem q (f g) := rfl

/-- `Group.ratAbelianizationMap` sends the identity homomorphism to `LinearMap.id`. -/
@[simp, grind =] lemma ratAbelianizationMap_id (G : Type*) [Group G] :
    ratAbelianizationMap (MonoidHom.id G) = LinearMap.id := ratAbelianization_hom_ext fun _ ↦ rfl

/-- `Group.ratAbelianizationMap` sends the trivial homomorphism to `0`. -/
@[simp, grind =] lemma ratAbelianizationMap_one (G H : Type*) [Group G] [Group H] :
    ratAbelianizationMap (1 : G →* H) = 0 := ratAbelianization_hom_ext fun _ ↦ by simp

/-- Functoriality of `Group.ratAbelianizationMap` with respect to homomorphism composition. -/
@[simp, grind =] lemma ratAbelianizationMap_comp {G H K : Type*} [Group G] [Group H] [Group K]
    (g : H →* K) (f : G →* H) :
    ratAbelianizationMap (g.comp f) = (ratAbelianizationMap g).comp (ratAbelianizationMap f) :=
  ratAbelianization_hom_ext fun _ ↦ rfl

private lemma ratAbelianizationMap_surjective {G H : Type*} [Group G] [Group H]
    {f : G →* H} (hf : Function.Surjective f) : Function.Surjective (ratAbelianizationMap f) := by
  intro z; induction z using TensorProduct.inductionOn with
  | tmul q a =>
    obtain ⟨h, rfl⟩ := Group.Abelianization.exists_eq_ofMul_of a
    obtain ⟨g, rfl⟩ := hf h; exact ⟨ratAbelianizationElem q g, rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u₁, rfl⟩ := ih₁; obtain ⟨u₂, rfl⟩ := ih₂; exact ⟨u₁ + u₂, map_add _ u₁ u₂⟩

/-- Induced $\mathbb{Q}$-linear isomorphism $e_* : H_1(G; \mathbb{Q}) \simeqₗ[\mathbb{Q}]
H_1(H; \mathbb{Q})$. -/
def ratAbelianizationLinearEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    RatAbelianization G ≃ₗ[ℚ] RatAbelianization H :=
  LinearEquiv.ofLinearMap (ratAbelianizationMap e.toMonoidHom)
    (ratAbelianizationMap e.symm.toMonoidHom)
    (by rw [← ratAbelianizationMap_comp,
      (MonoidHom.ext e.apply_symm_apply : e.toMonoidHom.comp e.symm.toMonoidHom = .id H),
      ratAbelianizationMap_id])
    (by rw [← ratAbelianizationMap_comp,
      (MonoidHom.ext e.symm_apply_apply : e.symm.toMonoidHom.comp e.toMonoidHom = .id G),
      ratAbelianizationMap_id])

/-- The underlying linear map of `Group.ratAbelianizationLinearEquiv e` is
`Group.ratAbelianizationMap e.toMonoidHom`. -/
lemma ratAbelianizationLinearEquiv_def {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (ratAbelianizationLinearEquiv e).toLinearMap = ratAbelianizationMap e.toMonoidHom := rfl

/-- Evaluation of `Group.ratAbelianizationLinearEquiv e` via `Group.ratAbelianizationMap`. -/
@[simp, grind =] lemma ratAbelianizationLinearEquiv_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (z : RatAbelianization G) :
    ratAbelianizationLinearEquiv e z = ratAbelianizationMap e.toMonoidHom z := rfl

/-- Evaluation of `(Group.ratAbelianizationLinearEquiv e).symm` via
`Group.ratAbelianizationMap e.symm.toMonoidHom`. -/
@[simp, grind =] lemma ratAbelianizationLinearEquiv_symm_apply {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (w : RatAbelianization H) :
    (ratAbelianizationLinearEquiv e).symm w = ratAbelianizationMap e.symm.toMonoidHom w := rfl

/-- `Group.ratAbelianizationLinearEquiv` sends `MulEquiv.refl` to `LinearEquiv.refl`. -/
@[simp] lemma ratAbelianizationLinearEquiv_refl (G : Type*) [Group G] :
    ratAbelianizationLinearEquiv (MulEquiv.refl G) =
      LinearEquiv.refl ℚ (RatAbelianization G) := by ext z; simp

/-- `Group.ratAbelianizationLinearEquiv` preserves transitivity of group isomorphisms. -/
@[simp] lemma ratAbelianizationLinearEquiv_trans {G H K : Type*} [Group G] [Group H] [Group K]
    (e₁ : G ≃* H) (e₂ : H ≃* K) :
    ratAbelianizationLinearEquiv (e₁.trans e₂) =
      (ratAbelianizationLinearEquiv e₁).trans (ratAbelianizationLinearEquiv e₂) := by ext z; simp

/-- Universal-coefficient equivalence `Module.Dual ℚ (RatAbelianization G) ≃ₗ[ℚ]
(Additive G →+ ℚ)`. -/
noncomputable def ratAbelianizationDualEquiv (G : Type*) [Group G] :
    Module.Dual ℚ (RatAbelianization G) ≃ₗ[ℚ] (Additive G →+ ℚ) where
  toFun φ := AddMonoidHom.mk' (fun x ↦ φ (ratAbelianizationElem 1 x.toMul))
    fun x y ↦ by rw [toMul_add, ratAbelianizationElem_mul, map_add]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦ q • (AddMonoidHom.mk' (fun a : Additive (Group.Abelianization G) ↦
          Multiplicative.toAdd (Group.Abelianization.lift ψ.toMultiplicativeRight a.toMul))
        fun x y ↦ by rw [toMul_add, map_mul, toAdd_mul]).toIntLinearMap
      map_add' := fun q₁ q₂ ↦ by ext a; exact add_smul q₁ q₂ _
      map_smul' := fun c q ↦ by ext a; exact mul_smul c q _ }
  left_inv φ := ratAbelianization_hom_ext fun _ ↦ by simp [ratAbelianizationElem_def]
  right_inv ψ := by
    ext x; cases x using Additive.rec with | ofMul g => simp [ratAbelianizationElem_def]

/-- Unfolding identity for `Group.ratAbelianizationDualEquiv`. -/
lemma ratAbelianizationDualEquiv_def (G : Type*) [Group G]
    (φ : Module.Dual ℚ (RatAbelianization G)) : ratAbelianizationDualEquiv G φ =
      AddMonoidHom.mk' (fun x ↦ φ (ratAbelianizationElem 1 x.toMul))
        (fun x y ↦ by rw [toMul_add, ratAbelianizationElem_mul, map_add]) := rfl

/-- Evaluation of `Group.ratAbelianizationDualEquiv` on `Additive.ofMul g`. -/
@[simp, grind =] lemma ratAbelianizationDualEquiv_apply (G : Type*) [Group G]
    (φ : Module.Dual ℚ (RatAbelianization G)) (g : G) :
    ratAbelianizationDualEquiv G φ (Additive.ofMul g) = φ (ratAbelianizationElem 1 g) := rfl

/-- Evaluation of `(Group.ratAbelianizationDualEquiv G).symm` on pure elements
`Group.ratAbelianizationElem`. -/
@[simp, grind =] lemma ratAbelianizationDualEquiv_symm_elem (G : Type*) [Group G]
    (ψ : Additive G →+ ℚ) (q : ℚ) (g : G) :
    (ratAbelianizationDualEquiv G).symm ψ (ratAbelianizationElem q g) = q * ψ (Additive.ofMul g) :=
  by simp [ratAbelianizationDualEquiv, ratAbelianizationElem_def]

/-- Inclusion of a finite-index subgroup $H \le G$ induces a surjective $\mathbb{Q}$-linear map on
rational first homology $H_1(H; \mathbb{Q}) \twoheadrightarrow H_1(G; \mathbb{Q})$. -/
theorem surjective_ratAbelianizationMap_subtype {G : Type*} [Group G] (H : Subgroup G)
    [H.FiniteIndex] : Function.Surjective (ratAbelianizationMap H.subtype) := by
  let tr : RatAbelianization G →ₗ[ℚ] RatAbelianization H :=
    (H.index : ℚ)⁻¹ • LinearMap.baseChange ℚ
      (Abelianization.transfer H).toAdditive.toIntLinearMap
  have hne : (H.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.FiniteIndex.index_ne_zero
  have hcomp : (ratAbelianizationMap H.subtype).comp tr = LinearMap.id :=
    ratAbelianization_hom_ext fun g ↦ by
      obtain ⟨h, hh⟩ : ∃ h : H, Group.Abelianization.of h =
          Abelianization.transfer H (Group.Abelianization.of g) :=
            QuotientGroup.mk'_surjective _ _
      have heval : tr (ratAbelianizationElem 1 g) = ratAbelianizationElem (H.index : ℚ)⁻¹ h := by
        dsimp only [tr]; rw [ratAbelianizationElem_def, LinearMap.smul_apply,
          LinearMap.baseChange_tmul]
        change (H.index : ℚ)⁻¹ • ((1 : ℚ) ⊗ₜ[ℤ]
          Additive.ofMul (Abelianization.transfer H (Group.Abelianization.of g))) = _
        rw [← hh, ← ratAbelianizationElem_def, smul_ratAbelianizationElem, mul_one]
      have hsub : ratAbelianizationElem (H.index : ℚ)⁻¹ (H.subtype h) =
          ratAbelianizationElem (H.index : ℚ)⁻¹ (g ^ H.index) := by
        have hpow : Group.Abelianization.map H.subtype (Group.Abelianization.of h) =
            Group.Abelianization.of (g ^ H.index) := by
              rw [hh, Group.Abelianization.map_subtype_transfer]; simp
        rw [ratAbelianizationElem_def, ratAbelianizationElem_def]
        change (H.index : ℚ)⁻¹ ⊗ₜ[ℤ]
          Additive.ofMul (Group.Abelianization.map H.subtype (Group.Abelianization.of h)) =
            _; rw [hpow]
      rw [LinearMap.comp_apply, heval, ratAbelianizationMap_elem, hsub,
        ratAbelianizationElem_pow, mul_inv_cancel₀ hne, LinearMap.id_apply]
  exact Function.RightInverse.surjective fun z ↦ LinearMap.congr_fun hcomp z

end Group

end RationalAbelianizationFunctoriality

section MayerVietorisExactSequence

open scoped TensorProduct

namespace Group

variable {G F₁ F₂ Γ : Type*} [Group G] [Group F₁] [Group F₂] [Group Γ]

/-- Subspace of pairs $(u_1, u_2)$ satisfying $u_1 \circ \iota_1^{\mathrm{add}} =
u_2 \circ \iota_2^{\mathrm{add}}$. -/
def amalgamHomPullbackSubmodule (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    Submodule ℚ ((Additive F₁ →+ ℚ) × (Additive F₂ →+ ℚ)) where
  carrier := {p | p.1.comp ι₁.toAdditive = p.2.comp ι₂.toAdditive}
  zero_mem' := rfl
  add_mem' {p q} hp hq := by
    ext x; exact congr_arg₂ (· + ·) (DFunLike.congr_fun hp x) (DFunLike.congr_fun hq x)
  smul_mem' c {p} hp := by ext x; exact congr_arg (c • ·) (DFunLike.congr_fun hp x)

/-- Unfolding identity for the carrier of `Group.amalgamHomPullbackSubmodule`. -/
lemma amalgamHomPullbackSubmodule_def (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    (amalgamHomPullbackSubmodule ι₁ ι₂ : Set ((Additive F₁ →+ ℚ) × (Additive F₂ →+ ℚ))) =
      {p | p.1.comp ι₁.toAdditive = p.2.comp ι₂.toAdditive} := rfl

/-- Membership characterization for `Group.amalgamHomPullbackSubmodule`. -/
@[simp, grind =] lemma mem_amalgamHomPullbackSubmodule_iff {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {p : (Additive F₁ →+ ℚ) × (Additive F₂ →+ ℚ)} : p ∈ amalgamHomPullbackSubmodule ι₁ ι₂ ↔
      p.1.comp ι₁.toAdditive = p.2.comp ι₂.toAdditive := Iff.rfl

/-- Restriction along $(j_1, j_2)$ gives $(\mathrm{Additive}\ \Gamma \to+ \mathbb{Q})
\simeqₗ[\mathbb{Q}] \mathrm{amalgamHomPullbackSubmodule}\ \iota_1\ \iota_2$ for a pushout square. -/
noncomputable def amalgamHomPullbackLinearEquiv {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂) :
    (Additive Γ →+ ℚ) ≃ₗ[ℚ] amalgamHomPullbackSubmodule ι₁ ι₂ where
  toFun u := ⟨(u.comp j₁.toAdditive, u.comp j₂.toAdditive), by
    rw [mem_amalgamHomPullbackSubmodule_iff]; ext x; cases x using Additive.rec with
    | ofMul g => exact congrArg (fun γ ↦ u (Additive.ofMul γ)) (hpush.isCommutingSquare.apply_eq g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := (hpush.desc p.val.1.toMultiplicativeRight p.val.2.toMultiplicativeRight
    (MonoidHom.isCommutingSquare_iff_forall _ _ _ _ |>.mpr fun g ↦ Multiplicative.toAdd.injective
      (DFunLike.congr_fun (mem_amalgamHomPullbackSubmodule_iff.mp p.property)
        (Additive.ofMul g)))).toAdditiveLeft
  left_inv u := by
    have hcomm : ι₁.IsCommutingSquare ι₂ (u.comp j₁.toAdditive).toMultiplicativeRight
        (u.comp j₂.toAdditive).toMultiplicativeRight :=
      MonoidHom.isCommutingSquare_iff_forall _ _ _ _ |>.mpr fun g ↦ Multiplicative.toAdd.injective
        (congrArg (fun γ ↦ u (Additive.ofMul γ)) (hpush.isCommutingSquare.apply_eq g))
    have heq := hpush.eq_desc_of_comp_eq hcomm (Φ := u.toMultiplicativeRight) rfl rfl
    ext x; cases x using Additive.rec with | ofMul γ =>
    exact congrArg (fun Φ : Γ →* Multiplicative ℚ ↦ Multiplicative.toAdd (Φ γ)) heq.symm
  right_inv p := by
    have hcomm : ι₁.IsCommutingSquare ι₂ p.val.1.toMultiplicativeRight
        p.val.2.toMultiplicativeRight :=
      MonoidHom.isCommutingSquare_iff_forall _ _ _ _ |>.mpr fun g ↦ Multiplicative.toAdd.injective
        (DFunLike.congr_fun (mem_amalgamHomPullbackSubmodule_iff.mp p.property) (Additive.ofMul g))
    apply Subtype.ext; refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) (DFunLike.ext _ _ fun x ↦ ?_)
    · cases x using Additive.rec with | ofMul x₁ =>
      exact congrArg Multiplicative.toAdd
        (hpush.desc_apply_left p.val.1.toMultiplicativeRight p.val.2.toMultiplicativeRight hcomm x₁)
    · cases x using Additive.rec with | ofMul x₂ =>
      exact congrArg Multiplicative.toAdd
        (hpush.desc_apply_right p.val.1.toMultiplicativeRight p.val.2.toMultiplicativeRight hcomm
            x₂)

/-- Underlying pair of `Group.amalgamHomPullbackLinearEquiv hpush u`. -/
@[simp, grind =] lemma amalgamHomPullbackLinearEquiv_apply_val {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂)
    (u : Additive Γ →+ ℚ) : (amalgamHomPullbackLinearEquiv hpush u).val =
      (u.comp j₁.toAdditive, u.comp j₂.toAdditive) := rfl

/-- Composing `(Group.amalgamHomPullbackLinearEquiv hpush).symm p` with `j₁` recovers `p.1.1`. -/
@[simp, grind =] lemma comp_left_amalgamHomPullbackLinearEquiv_symm {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂)
    (p : amalgamHomPullbackSubmodule ι₁ ι₂) :
    ((amalgamHomPullbackLinearEquiv hpush).symm p).comp j₁.toAdditive = p.val.1 :=
  congrArg (fun q : amalgamHomPullbackSubmodule ι₁ ι₂ ↦ q.val.1)
    ((amalgamHomPullbackLinearEquiv hpush).apply_symm_apply p)

/-- Composing `(Group.amalgamHomPullbackLinearEquiv hpush).symm p` with `j₂` recovers `p.1.2`. -/
@[simp, grind =] lemma comp_right_amalgamHomPullbackLinearEquiv_symm {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂)
    (p : amalgamHomPullbackSubmodule ι₁ ι₂) :
    ((amalgamHomPullbackLinearEquiv hpush).symm p).comp j₂.toAdditive = p.val.2 :=
  congrArg (fun q : amalgamHomPullbackSubmodule ι₁ ι₂ ↦ q.val.2)
    ((amalgamHomPullbackLinearEquiv hpush).apply_symm_apply p)

/-- Mayer--Vietoris difference map $(\iota_{1*}, -\iota_{2*})$ from $H_1(G; \mathbb{Q})$ to
$H_1(F_1; \mathbb{Q}) \times H_1(F_2; \mathbb{Q})$. -/
def mayerVietorisMap (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    RatAbelianization G →ₗ[ℚ] RatAbelianization F₁ × RatAbelianization F₂ :=
  LinearMap.prod (ratAbelianizationMap ι₁) (-ratAbelianizationMap ι₂)

/-- Unfolding identity for `Group.mayerVietorisMap`. -/
lemma mayerVietorisMap_def (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    mayerVietorisMap ι₁ ι₂ =
      LinearMap.prod (ratAbelianizationMap ι₁) (-ratAbelianizationMap ι₂) := rfl

/-- Evaluation of `Group.mayerVietorisMap` on an element of $H_1(G; \mathbb{Q})$. -/
@[simp, grind =] lemma mayerVietorisMap_apply (ι₁ : G →* F₁) (ι₂ : G →* F₂)
    (z : RatAbelianization G) :
    mayerVietorisMap ι₁ ι₂ z = (ratAbelianizationMap ι₁ z, -ratAbelianizationMap ι₂ z) := rfl

/-- Second rational homology kernel $\ker(\iota_{1*}, -\iota_{2*}) \le H_1(G; \mathbb{Q})$. -/
def AmalgamSecondRatHomology (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    Submodule ℚ (RatAbelianization G) := LinearMap.ker (mayerVietorisMap ι₁ ι₂)

/-- Unfolding identity for `Group.AmalgamSecondRatHomology`. -/
lemma amalgamSecondRatHomology_def (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    AmalgamSecondRatHomology ι₁ ι₂ = LinearMap.ker (mayerVietorisMap ι₁ ι₂) := rfl

/-- Membership characterization for `Group.AmalgamSecondRatHomology`. -/
@[simp, grind =] lemma mem_amalgamSecondRatHomology_iff {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {z : RatAbelianization G} : z ∈ AmalgamSecondRatHomology ι₁ ι₂ ↔
      ratAbelianizationMap ι₁ z = 0 ∧ ratAbelianizationMap ι₂ z = 0 := by
  rw [amalgamSecondRatHomology_def, LinearMap.mem_ker, mayerVietorisMap_apply, Prod.mk_eq_zero,
    neg_eq_zero]

/-- Mayer--Vietoris sum map $j_{1*} + j_{2*}$ into $H_1(\Gamma; \mathbb{Q})$. -/
def mayerVietorisSumMap (j₁ : F₁ →* Γ) (j₂ : F₂ →* Γ) :
    RatAbelianization F₁ × RatAbelianization F₂ →ₗ[ℚ] RatAbelianization Γ :=
  (ratAbelianizationMap j₁).coprod (ratAbelianizationMap j₂)

/-- Unfolding identity for `Group.mayerVietorisSumMap`. -/
lemma mayerVietorisSumMap_def (j₁ : F₁ →* Γ) (j₂ : F₂ →* Γ) :
    mayerVietorisSumMap j₁ j₂ = (ratAbelianizationMap j₁).coprod (ratAbelianizationMap j₂) := rfl

/-- Evaluation of `Group.mayerVietorisSumMap` on a pair in
$H_1(F_1; \mathbb{Q}) \times H_1(F_2; \mathbb{Q})$. -/
@[simp, grind =] lemma mayerVietorisSumMap_apply (j₁ : F₁ →* Γ) (j₂ : F₂ →* Γ)
    (p : RatAbelianization F₁ × RatAbelianization F₂) :
    mayerVietorisSumMap j₁ j₂ p = ratAbelianizationMap j₁ p.1 + ratAbelianizationMap j₂ p.2 := rfl

private lemma ratAbelianizationDual_comp_map_eq {F : Type*} [Group F]
    {V : Type*} [AddCommGroup V] [Module ℚ V] (j : F →* Γ) (u : Additive Γ →+ ℚ)
    (ψ : Module.Dual ℚ V) (ι : RatAbelianization F →ₗ[ℚ] V)
    (hu : u.comp j.toAdditive = ratAbelianizationDualEquiv F (ψ.comp ι))
    (z : RatAbelianization F) :
    (ratAbelianizationDualEquiv Γ).symm u (ratAbelianizationMap j z) = ψ (ι z) :=
  LinearMap.congr_fun
    (f := ((ratAbelianizationDualEquiv Γ).symm u).comp (ratAbelianizationMap j)) (g := ψ.comp ι)
    (ratAbelianization_hom_ext fun x ↦ by
      have hx : u (Additive.ofMul (j x)) =
          ratAbelianizationDualEquiv F (ψ.comp ι) (Additive.ofMul x) :=
        DFunLike.congr_fun hu (Additive.ofMul x)
      rw [LinearMap.comp_apply, ratAbelianizationMap_elem, ratAbelianizationDualEquiv_symm_elem,
        one_mul, hx, ratAbelianizationDualEquiv_apply, LinearMap.comp_apply]) z

/-- Surjectivity of $(j_{1*} + j_{2*}) : H_1(F_1; \mathbb{Q}) \times H_1(F_2; \mathbb{Q})
\twoheadrightarrow H_1(\Gamma; \mathbb{Q})$ for any universal pushout square of groups. -/
theorem surjective_mayerVietorisSumMap {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂) :
    Function.Surjective (mayerVietorisSumMap j₁ j₂) := by
  refine LinearMap.dualMap_injective_iff.mp fun φ₁ φ₂ hφ ↦
    (ratAbelianizationDualEquiv Γ).injective ((amalgamHomPullbackLinearEquiv hpush).injective
      (Subtype.ext ?_))
  rw [amalgamHomPullbackLinearEquiv_apply_val, amalgamHomPullbackLinearEquiv_apply_val]
  refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) (DFunLike.ext _ _ fun x ↦ ?_)
  · cases x using Additive.rec with | ofMul x₁ =>
    change ratAbelianizationDualEquiv Γ φ₁ (Additive.ofMul (j₁ x₁)) =
      ratAbelianizationDualEquiv Γ φ₂ (Additive.ofMul (j₁ x₁))
    simpa only [LinearMap.dualMap_apply, mayerVietorisSumMap_apply, ratAbelianizationMap_elem,
      map_zero, add_zero, ratAbelianizationDualEquiv_apply] using
      LinearMap.congr_fun hφ (ratAbelianizationElem 1 x₁, 0)
  · cases x using Additive.rec with | ofMul x₂ =>
    change ratAbelianizationDualEquiv Γ φ₁ (Additive.ofMul (j₂ x₂)) =
      ratAbelianizationDualEquiv Γ φ₂ (Additive.ofMul (j₂ x₂))
    simpa only [LinearMap.dualMap_apply, mayerVietorisSumMap_apply, ratAbelianizationMap_elem,
      map_zero, zero_add, ratAbelianizationDualEquiv_apply] using
      LinearMap.congr_fun hφ (0, ratAbelianizationElem 1 x₂)

/-- Exactness $\ker(j_{1*} + j_{2*}) = \mathrm{range}(\iota_{1*}, -\iota_{2*})$ in rational first
homology for any universal pushout square of groups. -/
theorem ker_mayerVietorisSumMap_eq_range {ι₁ : G →* F₁} {ι₂ : G →* F₂}
    {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ} (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂) :
    LinearMap.ker (mayerVietorisSumMap j₁ j₂) = LinearMap.range (mayerVietorisMap ι₁ ι₂) := by
  refine le_antisymm (fun p hp ↦ ?_) ?_
  · by_contra hnot
    obtain ⟨ψ, hψ_p, hψ_range⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let u₁ := ratAbelianizationDualEquiv F₁ (ψ.comp (LinearMap.inl ℚ _ _))
    let u₂ := ratAbelianizationDualEquiv F₂ (ψ.comp (LinearMap.inr ℚ _ _))
    have hcompat : (u₁, u₂) ∈ amalgamHomPullbackSubmodule ι₁ ι₂ := by
      rw [mem_amalgamHomPullbackSubmodule_iff]; ext x; cases x using Additive.rec with | ofMul g =>
      have hmem : ψ (mayerVietorisMap ι₁ ι₂ (ratAbelianizationElem 1 g)) ∈ (⊥ : Submodule ℚ ℚ) :=
        hψ_range ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
      have h0 : ψ (ratAbelianizationElem 1 (ι₁ g), -ratAbelianizationElem 1 (ι₂ g)) = 0 :=
        (Submodule.mem_bot ℚ).mp hmem
      have hsplit : (ratAbelianizationElem 1 (ι₁ g), -ratAbelianizationElem 1 (ι₂ g)) =
          (ratAbelianizationElem 1 (ι₁ g), 0) - (0, ratAbelianizationElem 1 (ι₂ g)) := by simp
      rw [hsplit, map_sub, sub_eq_zero] at h0
      change u₁ (Additive.ofMul (ι₁ g)) = u₂ (Additive.ofMul (ι₂ g))
      simpa only [u₁, u₂, ratAbelianizationDualEquiv_apply, LinearMap.comp_apply,
        LinearMap.inl_apply, LinearMap.inr_apply] using h0
    let u := (amalgamHomPullbackLinearEquiv hpush).symm ⟨(u₁, u₂), hcompat⟩
    let φ := (ratAbelianizationDualEquiv Γ).symm u
    have hφ_comp : φ.comp (mayerVietorisSumMap j₁ j₂) = ψ := LinearMap.ext fun ⟨z₁, z₂⟩ ↦ by
      have h1 := ratAbelianizationDual_comp_map_eq j₁ u ψ (LinearMap.inl ℚ _ _)
        (comp_left_amalgamHomPullbackLinearEquiv_symm hpush ⟨(u₁, u₂), hcompat⟩) z₁
      have h2 := ratAbelianizationDual_comp_map_eq j₂ u ψ (LinearMap.inr ℚ _ _)
        (comp_right_amalgamHomPullbackLinearEquiv_symm hpush ⟨(u₁, u₂), hcompat⟩) z₂
      have hsum : (z₁, z₂) = (z₁, 0) + (0, z₂) := by simp
      rw [LinearMap.comp_apply, mayerVietorisSumMap_apply, map_add, h1, h2]
      exact (map_add ψ (z₁, 0) (0, z₂)).symm.trans (congrArg ψ hsum.symm)
    exact hψ_p (by rw [← hφ_comp, LinearMap.comp_apply, LinearMap.mem_ker.mp hp, map_zero])
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, mayerVietorisMap_apply, mayerVietorisSumMap_apply, map_neg,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ratAbelianizationMap_comp,
      ← ratAbelianizationMap_comp, hpush.w, add_neg_cancel]

end Group

end MayerVietorisExactSequence

section FreeAmalgamHomology

open scoped TensorProduct

namespace Group

/-- Canonical $\mathbb{Q}$-basis of $H_1(F; \mathbb{Q})$ associated to a `FreeGroupBasis` of $F$. -/
noncomputable def freeGroupBasisRatAbelianization {F : Type*} [Group F] {ι : Type*}
    (b : FreeGroupBasis ι F) : Module.Basis ι ℚ (RatAbelianization F) :=
  b.abelianizationBasis.baseChange ℚ

/-- Unfolding identity for `Group.freeGroupBasisRatAbelianization`. -/
lemma freeGroupBasisRatAbelianization_def {F : Type*} [Group F] {ι : Type*}
    (b : FreeGroupBasis ι F) :
    freeGroupBasisRatAbelianization b = b.abelianizationBasis.baseChange ℚ := rfl

/-- Evaluation of `Group.freeGroupBasisRatAbelianization b` on an index `i` gives
`Group.ratAbelianizationElem 1 (b i)`. -/
@[simp, grind =] lemma freeGroupBasisRatAbelianization_apply {F : Type*} [Group F] {ι : Type*}
    (b : FreeGroupBasis ι F) (i : ι) :
    freeGroupBasisRatAbelianization b i = ratAbelianizationElem 1 (b i) := by
  rw [freeGroupBasisRatAbelianization_def, ratAbelianizationElem_def, Module.Basis.baseChange_apply,
    FreeGroupBasis.abelianizationBasis_apply]

/-- Rational first homology $H_1(G; \mathbb{Q})$ of a finitely generated group $G$ is finite. -/
instance instModuleFiniteRatAbelianizationOfFG (G : Type*) [Group G] [Group.FG G] :
    Module.Finite ℚ (RatAbelianization G) := by
  obtain ⟨S, hS : Finite S, f, hf⟩ :=
    Group.fg_iff_exists_freeGroup_hom_surjective.mp ‹Group.FG G›
  have hFree : Module.Finite ℚ (RatAbelianization (FreeGroup S)) :=
    Module.Finite.of_basis (freeGroupBasisRatAbelianization (FreeGroupBasis.ofFreeGroup S))
  exact Module.Finite.of_surjective (ratAbelianizationMap f) (ratAbelianizationMap_surjective hf)

/-- Finite-dimensionality of $H_1(F; \mathbb{Q})$ for a finitely generated free group $F$. -/
theorem moduleFinite_ratAbelianization_of_isFreeGroup (F : Type*) [Group F] [IsFreeGroup F]
    [Group.FG F] : Module.Finite ℚ (RatAbelianization F) := by
  have : Finite (IsFreeGroup.Generators F) := IsFreeGroup.finite_generators
  exact Module.Finite.of_basis (freeGroupBasisRatAbelianization (IsFreeGroup.basis F))

/-- Dimension formula $\dim_{\mathbb{Q}} H_1(F; \mathbb{Q}) = \mathrm{rank}(F)$ for free $F$. -/
theorem finrank_ratAbelianization_of_isFreeGroup (F : Type*) [Group F] [IsFreeGroup F]
    [Group.FG F] : Module.finrank ℚ (RatAbelianization F) = Group.rank F := by
  have : Finite (IsFreeGroup.Generators F) := IsFreeGroup.finite_generators
  have := Fintype.ofFinite (IsFreeGroup.Generators F)
  rw [Module.finrank_eq_card_basis (freeGroupBasisRatAbelianization (IsFreeGroup.basis F)),
    IsFreeGroup.rank_eq_card_generators F, Nat.card_eq_fintype_card]

private lemma finrank_range_mayerVietorisMap_add {G F₁ F₂ : Type*} [Group G] [IsFreeGroup G]
    [Group.FG G] [Group F₁] [Group F₂] (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    Module.finrank ℚ (LinearMap.range (mayerVietorisMap ι₁ ι₂)) +
      Module.finrank ℚ (AmalgamSecondRatHomology ι₁ ι₂) = Group.rank G := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (mayerVietorisMap ι₁ ι₂)
  rwa [← amalgamSecondRatHomology_def, finrank_ratAbelianization_of_isFreeGroup] at hrn

section FreeFactors

variable {G F₁ F₂ : Type*} [Group G] [IsFreeGroup G] [Group.FG G] [Group F₁] [IsFreeGroup F₁]
  [Group.FG F₁] [Group F₂] [IsFreeGroup F₂] [Group.FG F₂]

/-- Rank-nullity lower bound $\dim_{\mathbb{Q}} \ker(\iota_{1*}, -\iota_{2*}) \ge
\mathrm{rank}(G) - (\mathrm{rank}(F_1) + \mathrm{rank}(F_2))$ for finitely generated free groups. -/
theorem finrank_amalgamSecondRatHomology_ge (ι₁ : G →* F₁) (ι₂ : G →* F₂) :
    Group.rank G - (Group.rank F₁ + Group.rank F₂) ≤
      Module.finrank ℚ (AmalgamSecondRatHomology ι₁ ι₂) := by
  have hrn := finrank_range_mayerVietorisMap_add ι₁ ι₂
  have hle : Module.finrank ℚ (LinearMap.range (mayerVietorisMap ι₁ ι₂)) ≤
      Group.rank F₁ + Group.rank F₂ :=
    (Submodule.finrank_le _).trans_eq (by
      rw [Module.finrank_prod, finrank_ratAbelianization_of_isFreeGroup,
        finrank_ratAbelianization_of_isFreeGroup])
  omega

/-- Whenever $\mathrm{rank}(G) > \mathrm{rank}(F_1) + \mathrm{rank}(F_2)$ for finitely generated
free groups $G, F_1, F_2$, `Group.AmalgamSecondRatHomology` $\iota_1\ \iota_2$ is nontrivial. -/
theorem exists_ne_zero_mem_amalgamSecondRatHomology_of_rank_gt (ι₁ : G →* F₁) (ι₂ : G →* F₂)
    (hgt : Group.rank F₁ + Group.rank F₂ < Group.rank G) :
    ∃ z : RatAbelianization G, z ≠ 0 ∧ z ∈ AmalgamSecondRatHomology ι₁ ι₂ := by
  have hle := finrank_amalgamSecondRatHomology_ge ι₁ ι₂
  have hpos : 0 < Module.finrank ℚ (AmalgamSecondRatHomology ι₁ ι₂) := by omega
  have : Nontrivial (AmalgamSecondRatHomology ι₁ ι₂) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z, hz⟩ := exists_ne (0 : AmalgamSecondRatHomology ι₁ ι₂)
  exact ⟨z.val, Subtype.coe_ne_coe.mpr hz, z.property⟩

/-- Exact rational homology dimension formula for any universal pushout square of finitely
generated free groups whose apex $\Gamma$ has `Subsingleton` `Group.RatAbelianization`:
$\dim_{\mathbb{Q}} H_2(\Gamma; \mathbb{Q}) + (\mathrm{rank}(F_1) + \mathrm{rank}(F_2)) =
\mathrm{rank}(G)$. -/
theorem finrank_amalgamSecondRatHomology_eq_of_subsingleton_ratAbelianization
    {Γ : Type*} [Group Γ] {ι₁ : G →* F₁} {ι₂ : G →* F₂} {j₁ : F₁ →* Γ} {j₂ : F₂ →* Γ}
    (hpush : IsPushoutSquare.{0} ι₁ ι₂ j₁ j₂) [Subsingleton (RatAbelianization Γ)] :
    Module.finrank ℚ (AmalgamSecondRatHomology ι₁ ι₂) +
      (Group.rank F₁ + Group.rank F₂) = Group.rank G := by
  have hker_top : LinearMap.ker (mayerVietorisSumMap j₁ j₂) = ⊤ :=
    top_unique fun _ _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ 0)
  have hrange_top : LinearMap.range (mayerVietorisMap ι₁ ι₂) = ⊤ :=
    (ker_mayerVietorisSumMap_eq_range hpush).symm.trans hker_top
  have hrn := finrank_range_mayerVietorisMap_add ι₁ ι₂
  rw [hrange_top, finrank_top, Module.finrank_prod, finrank_ratAbelianization_of_isFreeGroup,
    finrank_ratAbelianization_of_isFreeGroup] at hrn
  omega

end FreeFactors

end Group

end FreeAmalgamHomology

section SimpleGroupAbelianization

open scoped TensorProduct commutatorElement

namespace Group

/-- Every perfect group $\Gamma$ ($[\Gamma, \Gamma] = \top$) has trivial `RatAbelianization`. -/
theorem subsingleton_ratAbelianization_of_commutator_eq_top {Γ : Type*} [Group Γ]
    (hperf : commutator Γ = ⊤) : Subsingleton (RatAbelianization Γ) := by
  have : Subsingleton (Group.Abelianization Γ) := subsingleton_iff_forall_eq 1 |>.mpr fun x ↦ by
    obtain ⟨a, rfl⟩ : ∃ a : Γ, Group.Abelianization.of a = x := QuotientGroup.mk'_surjective _ x
    exact Group.Abelianization.of_eq_one_iff.mpr (hperf ▸ Subgroup.mem_top a)
  have : Subsingleton (Additive (Group.Abelianization Γ)) := inferInstance
  refine subsingleton_iff_forall_eq 0 |>.mpr fun z ↦
    TensorProduct.inductionOn z (fun q a ↦ ?_) (fun _ _ hu hv ↦ by rw [hu, hv, add_zero])
  rw [Subsingleton.elim a 0, TensorProduct.tmul_zero]

/-- Every infinite simple group $\Gamma$ is perfect ($[\Gamma, \Gamma] = \top$). -/
theorem commutator_eq_top_of_infinite_of_isSimpleGroup (Γ : Type*) [Group Γ] [Infinite Γ]
    [IsSimpleGroup Γ] : commutator Γ = ⊤ := by
  rcases IsSimpleGroup.commutative_or_perfect_center_eq_bot Γ with
    ⟨_, hfin, _, _⟩ | ⟨_, hperf, _, _⟩
  · exact False.elim (not_finite Γ)
  · exact hperf.commutator_eq_top

end Group

end SimpleGroupAbelianization
