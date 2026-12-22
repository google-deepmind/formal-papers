module

public import PaperLib.Algebra.Universal.DuallyBrouwerian
public import PaperLib.Algebra.Universal.Polynomial

/-!
# Factor Congruences, Direct Product Decompositions, and Kollár's Semidegeneracy Theorems

Factor congruence pairs (`Congruence.IsFactorPair`), projection kernels (`Congruence.fstKer`,
`Congruence.sndKer`), product congruences (`Congruence.prod`, `Congruence.pi`), direct product
decompositions (`Congruence.IsFactorPair.quotientProdEquiv`), isomorphism transport, Boolean and
compact factor congruences (`HasBooleanFactorCongruences`, `HasCompactFactorCongruences`), the
Chang–Jónsson–Tarski / Fraser–Horn theorem, János Kollár's three-way semidegeneracy theorem
(`IsSemidegenerateClass`, `HasZeroOneTerms`), and separating varieties (`mulZeroOneVariety`,
`majorityVariety`, `BoolXor`).

## Main declarations

- `Congruence.IsFactorPair`, `Congruence.IsFactorCongruence`, `Congruence.factorCongruenceSet`,
  `Congruence.fstKer`, `Congruence.sndKer`, `Congruence.prod`, `Congruence.pi`,
  `Congruence.quotientProdHom`, `Congruence.IsFactorPair.quotientProdEquiv`.
- `Equiv.congruenceOrderIso_relComp_iff`, `Equiv.permutes_congruenceOrderIso_iff`,
  `Equiv.isFactorPair_congruenceOrderIso_iff`, `Equiv.isFactorCongruence_congruenceOrderIso_iff`.
- `HasBooleanFactorCongruences`, `HasBooleanFactorCongruencesClass`,
  `HasBooleanFactorCongruences.factorPair_unique`,
  `HasBooleanFactorCongruences.factorBooleanAlgebra`,
  `hasBooleanFactorCongruences_of_isDistribLattice`, `HasCompactFactorCongruences`,
  `HasCompactFactorCongruencesClass`,
  `IsEquationalVariety.hasCompactFactorCongruencesClass_iff_forall_isCompactElement_fstKer`.
- `IsSemidegenerateClass`, `IsZeroOneTerms`, `HasZeroOneTerms`,
  `IsEquationalVariety.isSemidegenerateClass_iff_forall_isCompactElement_top`,
  `IsEquationalVariety.isSemidegenerateClass_iff_hasZeroOneTerms`,
  `IsEquationalVariety.isSemidegenerateClass_tfae`,
  `HasCompactFactorCongruencesClass.hasZeroOneTerms`.
- `mulZeroOneLanguage`, `mulZeroOneVariety`, `majorityLanguage`, `BoolMaj`, `majorityVariety`.
-/

@[expose] public section

universe u v w w'
open CategoryTheory (Bundled)
open PaperLib (IsDistribLattice)

namespace FirstOrder.Language
/-! ### Factor Congruence Pairs, Product Congruences, and Direct Product Decompositions -/
namespace Congruence
section FactorPairs
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {θ θ' : L.Congruence M}
/-- `(θ, θ')` is a *factor congruence pair* on `M` if `θ ⊓ θ' = ⊥` and `∀ x y, θ.relComp θ' x y`. -/
def IsFactorPair (θ θ' : L.Congruence M) : Prop := θ ⊓ θ' = ⊥ ∧ ∀ x y : M, θ.relComp θ' x y

/-- Definitional unfolding of `IsFactorPair θ θ'`. -/
theorem isFactorPair_def (θ θ' : L.Congruence M) :
    IsFactorPair θ θ' = (θ ⊓ θ' = ⊥ ∧ ∀ x y : M, θ.relComp θ' x y) := rfl

/-- Characterization of a factor congruence pair `IsFactorPair θ θ'`. -/
@[simp, grind =] theorem isFactorPair_iff :
    IsFactorPair θ θ' ↔ θ ⊓ θ' = ⊥ ∧ ∀ x y : M, θ.relComp θ' x y := Iff.rfl

private lemma IsFactorPair.eq_of_rel (h : IsFactorPair θ θ') {x y : M} (h₁ : θ x y) (h₂ : θ' x y) :
    x = y := by have hinf : (θ ⊓ θ') x y := ⟨h₁, h₂⟩; rwa [h.1, bot_rel] at hinf

/-- Symmetry of factor congruence pairs: if `(θ, θ')` is a factor pair, so is `(θ', θ)`. -/
theorem IsFactorPair.symm (h : IsFactorPair θ θ') : IsFactorPair θ' θ :=
  ⟨inf_comm θ' θ ▸ h.1, fun x y ↦ let ⟨z, hyz, hzx⟩ := h.2 y x; ⟨z, θ'.symm hzx, θ.symm hyz⟩⟩

/-- Components of a factor congruence pair permute. -/
theorem IsFactorPair.permutes (h : IsFactorPair θ θ') : θ.Permutes θ' :=
  permutes_iff.mpr fun x y ↦ ⟨fun _ ↦ h.symm.2 x y, fun _ ↦ h.2 x y⟩

/-- Lattice join `θ ⊔ θ' = ⊤` of a factor congruence pair. -/
theorem IsFactorPair.sup_eq_top (h : IsFactorPair θ θ') : θ ⊔ θ' = ⊤ :=
  ext fun x y ↦ ⟨fun _ ↦ trivial,
    fun _ ↦ (permutes_iff_sup_eq_relComp.mp h.permutes x y).mpr (h.2 x y)⟩

/-- `(θ, θ')` is a factor pair iff `θ ⊓ θ' = ⊥`, `θ ⊔ θ' = ⊤`, and `θ.Permutes θ'`. -/
theorem isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes :
    IsFactorPair θ θ' ↔ θ ⊓ θ' = ⊥ ∧ θ ⊔ θ' = ⊤ ∧ θ.Permutes θ' :=
  ⟨fun h ↦ ⟨h.1, h.sup_eq_top, h.permutes⟩, fun ⟨hi, hs, hp⟩ ↦ ⟨hi, fun x y ↦ by
    rw [← permutes_iff_sup_eq_relComp.mp hp, hs]; exact top_rel x y⟩⟩

/-- Existence and uniqueness of the `(θ, θ')`-mediating element for every `(x, y)` in `M`. -/
theorem IsFactorPair.existsUnique_rel (h : IsFactorPair θ θ') (x y : M) :
    ∃! z : M, θ x z ∧ θ' z y :=
  let ⟨z, hxz, hzy⟩ := h.2 x y; ⟨z, ⟨hxz, hzy⟩, fun _ ⟨hxz', hz'y⟩ ↦
    h.eq_of_rel (θ.trans (θ.symm hxz') hxz) (θ'.trans hz'y (θ'.symm hzy))⟩

/-- `(⊥, ⊤)` is a factor congruence pair on every `L`-structure `M`. -/
theorem isFactorPair_bot_top : IsFactorPair (⊥ : L.Congruence M) (⊤ : L.Congruence M) :=
  ⟨bot_inf_eq _, fun x _ ↦ ⟨x, rfl, trivial⟩⟩

/-- `(⊤, ⊥)` is a factor congruence pair on every `L`-structure `M`. -/
theorem isFactorPair_top_bot : IsFactorPair (⊤ : L.Congruence M) (⊥ : L.Congruence M) :=
  isFactorPair_bot_top.symm

/-- `θ` is a *factor congruence* on `M` if `(θ, θ')` is a factor pair for some `θ'`. -/
def IsFactorCongruence (θ : L.Congruence M) : Prop := ∃ θ' : L.Congruence M, IsFactorPair θ θ'

/-- Definitional unfolding of `θ.IsFactorCongruence`. -/
theorem isFactorCongruence_def (θ : L.Congruence M) :
    θ.IsFactorCongruence = ∃ θ' : L.Congruence M, IsFactorPair θ θ' := rfl

/-- Characterization of a factor congruence via existence of a complementary factor congruence. -/
@[simp, grind =] theorem isFactorCongruence_iff :
    θ.IsFactorCongruence ↔ ∃ θ' : L.Congruence M, IsFactorPair θ θ' := Iff.rfl

/-- `⊥` is a factor congruence on every `L`-structure `M`. -/
theorem isFactorCongruence_bot : (⊥ : L.Congruence M).IsFactorCongruence :=
  ⟨⊤, isFactorPair_bot_top⟩

/-- `⊤` is a factor congruence on every `L`-structure `M`. -/
theorem isFactorCongruence_top : (⊤ : L.Congruence M).IsFactorCongruence :=
  ⟨⊥, isFactorPair_top_bot⟩

variable (L M) in
/-- Set `\mathrm{FC}(M)` of all factor congruences on an `L`-structure `M`. -/
def factorCongruenceSet : Set (L.Congruence M) := {c | c.IsFactorCongruence}

variable (L M) in
/-- Definitional unfolding of `factorCongruenceSet L M`. -/
theorem factorCongruenceSet_def : factorCongruenceSet L M = {c | c.IsFactorCongruence} := rfl

/-- Membership characterization of `factorCongruenceSet L M`. -/
@[simp, grind =] theorem mem_factorCongruenceSet_iff :
    θ ∈ factorCongruenceSet L M ↔ θ.IsFactorCongruence := Iff.rfl
end FactorPairs
section ProductCongruences
/-- Kernel congruence `ker (Hom.fst L M N)` of the first projection on `M × N`. -/
def fstKer (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N] :
    L.Congruence (M × N) := ker (Hom.fst L M N)
section ProjKer
variable (L : Language.{u, v}) (M : Type w) (N : Type w') [L.Structure M] [L.Structure N]
/-- Definitional unfolding of `fstKer L M N`. -/
theorem fstKer_def : fstKer L M N = ker (Hom.fst L M N) := rfl

/-- Kernel congruence `ker (Hom.snd L M N)` of the second projection on `M × N`. -/
def sndKer : L.Congruence (M × N) := ker (Hom.snd L M N)

/-- Definitional unfolding of `sndKer L M N`. -/
theorem sndKer_def : sndKer L M N = ker (Hom.snd L M N) := rfl

/-- On any binary direct product `M × N`, `(fstKer L M N, sndKer L M N)` is a factor pair. -/
theorem isFactorPair_fstKer_sndKer : IsFactorPair (fstKer L M N) (sndKer L M N) :=
  ⟨ext fun _ _ ↦ Prod.ext_iff.symm, fun p q ↦ ⟨(p.1, q.2), rfl, rfl⟩⟩
end ProjKer
/-- Pointwise relation characterization of `fstKer L M N`: `p` and `q` have equal first
coordinates. -/
@[simp, grind =] theorem fstKer_rel {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {p q : M × N} : fstKer L M N p q ↔ p.1 = q.1 := Iff.rfl

/-- Pointwise relation characterization of `sndKer L M N`: `p` and `q` have equal second
coordinates. -/
@[simp, grind =] theorem sndKer_rel {L : Language.{u, v}} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {p q : M × N} : sndKer L M N p q ↔ p.2 = q.2 := Iff.rfl

private lemma isFactorPair_comap_fstKer_sndKer {L : Language.{u, v}} {M : Type w} {B₁ B₂ : Type*}
    [L.Structure M] [L.Structure B₁] [L.Structure B₂] (e : M ≃[L] B₁ × B₂) :
    IsFactorPair ((fstKer L B₁ B₂).comap e.toHom) ((sndKer L B₁ B₂).comap e.toHom) := by
  refine ⟨?_, fun x y ↦ ⟨e.symm ((e x).1, (e y).2), by simp, by simp⟩⟩
  ext x y; simp only [inf_rel, comap_rel, Equiv.coe_toHom, fstKer_rel, sndKer_rel, bot_rel]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ e.injective (Prod.ext h₁ h₂), fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
section BinaryProd
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- Componentwise binary product congruence `α × β` on `M × N`. -/
def prod (α : L.Congruence M) (β : L.Congruence N) : L.Congruence (M × N) :=
  α.comap (Hom.fst L M N) ⊓ β.comap (Hom.snd L M N)

/-- Definitional unfolding of the binary product congruence `α.prod β`. -/
theorem prod_def (α : L.Congruence M) (β : L.Congruence N) :
    α.prod β = α.comap (Hom.fst L M N) ⊓ β.comap (Hom.snd L M N) := rfl

/-- Pointwise relation characterization of the binary product congruence `α.prod β`. -/
@[simp, grind =] theorem prod_rel (α : L.Congruence M) (β : L.Congruence N) {p q : M × N} :
    α.prod β p q ↔ α p.1 q.1 ∧ β p.2 q.2 := Iff.rfl

/-- Binary product of equality congruences `⊥` on `M` and `N` is `⊥` on `M × N`. -/
@[simp] theorem bot_prod_bot : (⊥ : L.Congruence M).prod (⊥ : L.Congruence N) = ⊥ :=
  ext fun _ _ ↦ Prod.ext_iff.symm

/-- Binary product of universal congruences `⊤` on `M` and `N` is `⊤` on `M × N`. -/
@[simp] theorem top_prod_top : (⊤ : L.Congruence M).prod (⊤ : L.Congruence N) = ⊤ :=
  ext fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial⟩⟩

/-- Binary product congruence `⊥ × ⊤` equals `fstKer L M N`. -/
theorem bot_prod_top_eq_fstKer : (⊥ : L.Congruence M).prod (⊤ : L.Congruence N) = fstKer L M N := by
  ext _ _; simp

/-- Binary product congruence `⊤ × ⊥` equals `sndKer L M N`. -/
theorem top_prod_bot_eq_sndKer : (⊤ : L.Congruence M).prod (⊥ : L.Congruence N) = sndKer L M N := by
  ext _ _; simp

/-- Binary product congruences commute with binary meets `⊓`. -/
theorem prod_inf_prod (α₁ α₂ : L.Congruence M) (β₁ β₂ : L.Congruence N) :
    α₁.prod β₁ ⊓ α₂.prod β₂ = (α₁ ⊓ α₂).prod (β₁ ⊓ β₂) := by ext _ _; simp [and_and_and_comm]

private lemma sup_rel_of_map_prod {P : Type*} [L.Structure P] {α₁ α₂ : L.Congruence M}
    {β₁ β₂ : L.Congruence N} {γ₁ γ₂ : L.Congruence P} (f : P → M × N) {c₁ c₂ : P}
    (hγ : (γ₁ ⊔ γ₂) c₁ c₂) (h₁ : ∀ u v, γ₁ u v → (α₁.prod β₁) (f u) (f v))
    (h₂ : ∀ u v, γ₂ u v → (α₂.prod β₂) (f u) (f v)) :
    (α₁.prod β₁ ⊔ α₂.prod β₂) (f c₁) (f c₂) := by
  let δ := α₁.prod β₁ ⊔ α₂.prod β₂; have hrt := sup_rel_iff_reflTransGen.mp hγ; clear hγ
  induction hrt with
  | refl => exact δ.refl _
  | tail _ huv ih =>
    exact huv.elim (fun h ↦ δ.trans ih (le_sup_left (a := α₁.prod β₁) (h₁ _ _ h)))
      fun h ↦ δ.trans ih (le_sup_right (b := α₂.prod β₂) (h₂ _ _ h))

/-- Binary product congruences commute with binary joins `⊔`. -/
theorem prod_sup_prod (α₁ α₂ : L.Congruence M) (β₁ β₂ : L.Congruence N) :
    α₁.prod β₁ ⊔ α₂.prod β₂ = (α₁ ⊔ α₂).prod (β₁ ⊔ β₂) := by
  refine le_antisymm (sup_le (fun _ _ h ↦ ⟨le_sup_left (a := α₁) h.1, le_sup_left (a := β₁) h.2⟩)
    fun _ _ h ↦ ⟨le_sup_right (b := α₂) h.1, le_sup_right (b := β₂) h.2⟩) ?_
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hboth; obtain ⟨hα, hβ⟩ := (prod_rel (α₁ ⊔ α₂) (β₁ ⊔ β₂)).mp hboth
  exact (α₁.prod β₁ ⊔ α₂.prod β₂).trans
    (sup_rel_of_map_prod (fun a ↦ (a, b₁)) hα (fun _ _ h ↦ ⟨h, β₁.refl b₁⟩)
      (fun _ _ h ↦ ⟨h, β₂.refl b₁⟩))
    (sup_rel_of_map_prod (fun b ↦ (a₂, b)) hβ (fun _ _ h ↦ ⟨α₁.refl a₂, h⟩)
      (fun _ _ h ↦ ⟨α₂.refl a₂, h⟩))

/-- Coordinatewise product of factor congruence pairs on `M` and `N` is a factor pair on `M × N`. -/
theorem IsFactorPair.prod {α α' : L.Congruence M} {β β' : L.Congruence N}
    (hα : IsFactorPair α α') (hβ : IsFactorPair β β') : IsFactorPair (α.prod β) (α'.prod β') :=
  ⟨by rw [prod_inf_prod, hα.1, hβ.1, bot_prod_bot],
   fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ let ⟨mA, hA₁, hA₂⟩ := hα.2 a₁ a₂
     let ⟨mB, hB₁, hB₂⟩ := hβ.2 b₁ b₂; ⟨(mA, mB), ⟨hA₁, hB₁⟩, ⟨hA₂, hB₂⟩⟩⟩
end BinaryProd
section IndexedPi
variable {L : Language.{u, v}} {ι : Type*} {A : ι → Type*} [∀ i, L.Structure (A i)]
/-- Coordinatewise indexed product congruence `⨅ i, (θ i).comap (Hom.proj L A i)` on `∀ i, A i`. -/
def pi (θ : ∀ i, L.Congruence (A i)) : L.Congruence (∀ i, A i) := ⨅ i, (θ i).comap (Hom.proj L A i)

/-- Definitional unfolding of the indexed product congruence `pi θ`. -/
theorem pi_def (θ : ∀ i, L.Congruence (A i)) : pi θ = ⨅ i, (θ i).comap (Hom.proj L A i) := rfl

/-- Pointwise relation characterization of the indexed product congruence `pi θ`. -/
@[simp, grind =] theorem pi_rel (θ : ∀ i, L.Congruence (A i)) {x y : ∀ i, A i} :
    pi θ x y ↔ ∀ i, θ i (x i) (y i) := by simp [pi_def]

/-- Indexed product of equality congruences `⊥` is `⊥` on `∀ i, A i`. -/
@[simp] theorem pi_bot : pi (fun i ↦ (⊥ : L.Congruence (A i))) = ⊥ := by ext _ _; simp [funext_iff]

/-- Indexed product of universal congruences `⊤` is `⊤` on `∀ i, A i`. -/
@[simp] theorem pi_top : pi (fun i ↦ (⊤ : L.Congruence (A i))) = ⊤ := by ext _ _; simp

/-- Indexed product congruences commute with binary meets `⊓`. -/
theorem pi_inf_pi (θ₁ θ₂ : ∀ i, L.Congruence (A i)) :
    pi θ₁ ⊓ pi θ₂ = pi fun i ↦ θ₁ i ⊓ θ₂ i := by ext _ _; simp [forall_and]
end IndexedPi
end ProductCongruences
section ProductDecomposition
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Canonical diagonal quotient homomorphism `a ↦ (θ.quotMk a, θ'.quotMk a)`. -/
def quotientProdHom (θ θ' : L.Congruence M) : M →[L] θ.Quotient × θ'.Quotient :=
  θ.quotMk.prod θ'.quotMk

/-- Definitional unfolding of `quotientProdHom θ θ'`. -/
theorem quotientProdHom_def (θ θ' : L.Congruence M) :
    quotientProdHom θ θ' = θ.quotMk.prod θ'.quotMk := rfl

/-- Pointwise evaluation of `quotientProdHom θ θ'` on `a : M`. -/
@[simp, grind =] theorem quotientProdHom_apply (θ θ' : L.Congruence M) (a : M) :
    quotientProdHom θ θ' a = (θ.quotMk a, θ'.quotMk a) := rfl

/-- The kernel of `quotientProdHom θ θ'` is the congruence meet `θ ⊓ θ'`. -/
@[simp] theorem ker_quotientProdHom (θ θ' : L.Congruence M) :
    ker (quotientProdHom θ θ') = θ ⊓ θ' := by
  rw [quotientProdHom_def, ker_prod, ker_quotMk, ker_quotMk]

/-- Pulling back `fstKer` along `quotientProdHom θ θ'` recovers `θ`. -/
@[simp] theorem comap_fstKer_quotientProdHom (θ θ' : L.Congruence M) :
    (fstKer L θ.Quotient θ'.Quotient).comap (quotientProdHom θ θ') = θ := by ext _ _; simp

/-- Pulling back `sndKer` along `quotientProdHom θ θ'` recovers `θ'`. -/
@[simp] theorem comap_sndKer_quotientProdHom (θ θ' : L.Congruence M) :
    (sndKer L θ.Quotient θ'.Quotient).comap (quotientProdHom θ θ') = θ' := by ext _ _; simp

/-- `quotientProdHom θ θ'` is injective if and only if `θ ⊓ θ' = ⊥`. -/
theorem injective_quotientProdHom_iff {θ θ' : L.Congruence M} :
    Function.Injective (quotientProdHom θ θ') ↔ θ ⊓ θ' = ⊥ := by
  rw [← ker_eq_bot_iff, ker_quotientProdHom]

/-- `quotientProdHom θ θ'` is surjective if and only if `θ.relComp θ'` relates all pairs in `M`. -/
theorem surjective_quotientProdHom_iff {θ θ' : L.Congruence M} :
    Function.Surjective (quotientProdHom θ θ') ↔ ∀ x y : M, θ.relComp θ' x y := by
  refine ⟨fun hsurj x y ↦ ?_, fun hmid ⟨q₁, q₂⟩ ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hsurj (θ.quotMk x, θ'.quotMk y)
    exact ⟨z, θ.symm (quotMk_eq_iff.mp (congrArg Prod.fst hz)),
      quotMk_eq_iff.mp (congrArg Prod.snd hz)⟩
  · obtain ⟨x, rfl⟩ := θ.quotMk_surjective q₁; obtain ⟨y, rfl⟩ := θ'.quotMk_surjective q₂
    obtain ⟨z, hxz, hzy⟩ := hmid x y
    exact ⟨z, Prod.ext (quotMk_eq_iff.mpr (θ.symm hxz)) (quotMk_eq_iff.mpr hzy)⟩

/-- **Canonical Direct Product Decomposition Isomorphism**: over an algebraic language `L`, any
factor congruence pair `(θ, θ')` on `M` induces `M ≃[L] θ.Quotient × θ'.Quotient`. -/
noncomputable def IsFactorPair.quotientProdEquiv [L.IsAlgebraic] {θ θ' : L.Congruence M}
    (h : IsFactorPair θ θ') : M ≃[L] θ.Quotient × θ'.Quotient :=
  Equiv.ofBijective (quotientProdHom θ θ')
    ⟨injective_quotientProdHom_iff.mpr h.1, surjective_quotientProdHom_iff.mpr h.2⟩

/-- Definitional unfolding of `IsFactorPair.quotientProdEquiv`. -/
theorem IsFactorPair.quotientProdEquiv_def [L.IsAlgebraic] {θ θ' : L.Congruence M}
    (h : IsFactorPair θ θ') : h.quotientProdEquiv = Equiv.ofBijective (quotientProdHom θ θ')
      ⟨injective_quotientProdHom_iff.mpr h.1, surjective_quotientProdHom_iff.mpr h.2⟩ := rfl

/-- Pointwise evaluation of `h.quotientProdEquiv` on `a : M`. -/
@[simp, grind =] theorem IsFactorPair.quotientProdEquiv_apply [L.IsAlgebraic]
    {θ θ' : L.Congruence M} (h : IsFactorPair θ θ') (a : M) :
    h.quotientProdEquiv a = (θ.quotMk a, θ'.quotMk a) := rfl

/-- The underlying homomorphism of `h.quotientProdEquiv` is `quotientProdHom θ θ'`. -/
@[simp] theorem IsFactorPair.quotientProdEquiv_toHom [L.IsAlgebraic] {θ θ' : L.Congruence M}
    (h : IsFactorPair θ θ') : h.quotientProdEquiv.toHom = quotientProdHom θ θ' :=
  Hom.ext fun _ ↦ rfl

/-- Over an algebraic language `L`, `(θ, θ')` is a factor pair on `M` iff `(θ, θ')` is the pullback
of `(fstKer, sndKer)` along some `e : M ≃[L] B₁ × B₂` in the carrier universe. -/
theorem isFactorPair_iff_exists_prod_equiv [L.IsAlgebraic] {θ θ' : L.Congruence M} :
    IsFactorPair θ θ' ↔ ∃ (B₁ B₂ : Type w) (_ : L.Structure B₁) (_ : L.Structure B₂)
      (e : M ≃[L] B₁ × B₂), θ = (fstKer L B₁ B₂).comap e.toHom ∧
        θ' = (sndKer L B₁ B₂).comap e.toHom := by
  refine ⟨fun h ↦ ⟨θ.Quotient, θ'.Quotient, inferInstance, inferInstance, h.quotientProdEquiv,
    by simp, by simp⟩, ?_⟩
  rintro ⟨_, _, _, _, e, rfl, rfl⟩; exact isFactorPair_comap_fstKer_sndKer e
end ProductDecomposition
end Congruence
namespace Equiv
section CongruenceFactorTransport
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
/-- `Equiv.congruenceOrderIso` commutes with relational composition `Congruence.relComp`. -/
theorem congruenceOrderIso_relComp_iff (e : M ≃[L] N) {α β : L.Congruence M} {x y : N} :
    (e.congruenceOrderIso α).relComp (e.congruenceOrderIso β) x y ↔
      α.relComp β (e.symm x) (e.symm y) :=
  ⟨fun ⟨z, h₁, h₂⟩ ↦ ⟨e.symm z, h₁, h₂⟩,
   fun ⟨z, h₁, h₂⟩ ↦ ⟨e z, by simpa using h₁, by simpa using h₂⟩⟩

/-- `Equiv.congruenceOrderIso` preserves and reflects permutability of congruences. -/
@[grind =] theorem permutes_congruenceOrderIso_iff (e : M ≃[L] N) {α β : L.Congruence M} :
    (e.congruenceOrderIso α).Permutes (e.congruenceOrderIso β) ↔ α.Permutes β := by
  rw [Congruence.permutes_iff, Congruence.permutes_iff]
  refine ⟨fun h a₁ a₂ ↦ ?_, fun h b₁ b₂ ↦ ?_⟩
  · have hb := h (e a₁) (e a₂)
    rw [e.congruenceOrderIso_relComp_iff, e.congruenceOrderIso_relComp_iff] at hb; simpa using hb
  · rw [e.congruenceOrderIso_relComp_iff, e.congruenceOrderIso_relComp_iff]
    exact h (e.symm b₁) (e.symm b₂)

/-- `Equiv.congruenceOrderIso` preserves and reflects factor congruence pairs. -/
@[grind =] theorem isFactorPair_congruenceOrderIso_iff (e : M ≃[L] N) {θ θ' : L.Congruence M} :
    (e.congruenceOrderIso θ).IsFactorPair (e.congruenceOrderIso θ') ↔ θ.IsFactorPair θ' := by
  rw [Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes,
    Congruence.isFactorPair_iff_inf_eq_bot_and_sup_eq_top_and_permutes,
    ← e.congruenceOrderIso.map_inf, ← e.congruenceOrderIso.map_bot, e.congruenceOrderIso.eq_iff_eq,
    ← e.congruenceOrderIso.map_sup, ← e.congruenceOrderIso.map_top, e.congruenceOrderIso.eq_iff_eq,
    e.permutes_congruenceOrderIso_iff]

/-- `Equiv.congruenceOrderIso` preserves and reflects factor congruences. -/
@[grind =] theorem isFactorCongruence_congruenceOrderIso_iff (e : M ≃[L] N) {θ : L.Congruence M} :
    (e.congruenceOrderIso θ).IsFactorCongruence ↔ θ.IsFactorCongruence := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨e.congruenceOrderIso.symm ψ, ?_⟩,
    fun ⟨θ', h⟩ ↦ ⟨e.congruenceOrderIso θ', e.isFactorPair_congruenceOrderIso_iff.mpr h⟩⟩
  rwa [← e.isFactorPair_congruenceOrderIso_iff, e.congruenceOrderIso.apply_symm_apply]
end CongruenceFactorTransport
end Equiv
/-! ### Boolean Factor Congruences, Compact Factor Congruences, and Kollár's Theorems -/
section BooleanAndCompactFactor
/-- `M` has *Boolean factor congruences* if `IsFactorCongruence` is closed under `⊓` and `⊔` and
satisfies `θ₁ ⊓ (θ₂ ⊔ θ₃) = (θ₁ ⊓ θ₂) ⊔ (θ₁ ⊓ θ₃)` on factor congruences. -/
def HasBooleanFactorCongruences (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
    (a ⊓ b).IsFactorCongruence) ∧
  (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
    (a ⊔ b).IsFactorCongruence) ∧
  ∀ ⦃a b c : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence → c.IsFactorCongruence →
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)

/-- Definitional unfolding of `HasBooleanFactorCongruences L M`. -/
theorem hasBooleanFactorCongruences_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    HasBooleanFactorCongruences L M =
      ((∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
          (a ⊓ b).IsFactorCongruence) ∧
        (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
          (a ⊔ b).IsFactorCongruence) ∧
        ∀ ⦃a b c : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
          c.IsFactorCongruence → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) := rfl

/-- Characterization of `HasBooleanFactorCongruences L M` via sublattice closure and
distributivity. -/
@[grind =] theorem hasBooleanFactorCongruences_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : HasBooleanFactorCongruences L M ↔
      (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        (a ⊓ b).IsFactorCongruence) ∧
      (∀ ⦃a b : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        (a ⊔ b).IsFactorCongruence) ∧
      ∀ ⦃a b c : L.Congruence M⦄, a.IsFactorCongruence → b.IsFactorCongruence →
        c.IsFactorCongruence → a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := Iff.rfl

/-- A class `K` of bundled `L`-structures has *Boolean factor congruences* if every `A ∈ K` does. -/
def HasBooleanFactorCongruencesClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    Prop := ∀ A ∈ K, HasBooleanFactorCongruences L A

/-- Definitional unfolding of `HasBooleanFactorCongruencesClass K`. -/
theorem hasBooleanFactorCongruencesClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    HasBooleanFactorCongruencesClass K = ∀ A ∈ K, HasBooleanFactorCongruences L A := rfl

/-- Pointwise characterization of `HasBooleanFactorCongruencesClass K` across members `A ∈ K`. -/
@[grind =] theorem hasBooleanFactorCongruencesClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    HasBooleanFactorCongruencesClass K ↔ ∀ A ∈ K, HasBooleanFactorCongruences L A := Iff.rfl
section BooleanFactorAPI
variable {L : Language.{u, v}} {M : Type w} [L.Structure M]
/-- Under `HasBooleanFactorCongruences`, factor complements are unique. -/
theorem HasBooleanFactorCongruences.factorPair_unique (h : HasBooleanFactorCongruences L M)
    {θ θ₁ θ₂ : L.Congruence M} (h₁ : θ.IsFactorPair θ₁) (h₂ : θ.IsFactorPair θ₂) : θ₁ = θ₂ := by
  have hle : ∀ {c₁ c₂ : L.Congruence M}, θ.IsFactorPair c₁ → θ.IsFactorPair c₂ → c₁ ≤ c₂ := by
    intro c₁ c₂ hc₁ hc₂
    calc c₁ = c₁ ⊓ (θ ⊔ c₂) := by rw [hc₂.sup_eq_top, inf_top_eq]
      _ = (c₁ ⊓ θ) ⊔ (c₁ ⊓ c₂) := h.2.2 ⟨θ, hc₁.symm⟩ ⟨c₁, hc₁⟩ ⟨θ, hc₂.symm⟩
      _ ≤ c₂ := by rw [inf_comm c₁ θ, hc₁.1, bot_sup_eq]; exact inf_le_right
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- Canonical `BooleanAlgebra` on `{θ : L.Congruence M // θ.IsFactorCongruence}` when
`HasBooleanFactorCongruences L M` holds. -/
@[instance_reducible] noncomputable def HasBooleanFactorCongruences.factorBooleanAlgebra
    (h : HasBooleanFactorCongruences L M) :
    BooleanAlgebra {θ : L.Congruence M // θ.IsFactorCongruence} :=
  let lat : Lattice {θ : L.Congruence M // θ.IsFactorCongruence} :=
    { le := fun a b ↦ a.val ≤ b.val, lt := fun a b ↦ a.val < b.val, le_refl := fun a ↦ le_refl a.val
      le_trans := fun _ _ _ ↦ le_trans, lt_iff_le_not_ge := fun _ _ ↦ lt_iff_le_not_ge
      le_antisymm := fun _ _ h₁ h₂ ↦ Subtype.ext (le_antisymm h₁ h₂)
      sup := fun a b ↦ ⟨a.val ⊔ b.val, h.2.1 a.property b.property⟩, sup_le := fun _ _ _ ↦ sup_le
      le_sup_left := fun a b ↦ le_sup_left (a := a.val) (b := b.val)
      le_sup_right := fun a b ↦ le_sup_right (a := a.val) (b := b.val)
      inf := fun a b ↦ ⟨a.val ⊓ b.val, h.1 a.property b.property⟩, le_inf := fun _ _ _ ↦ le_inf
      inf_le_left := fun a b ↦ inf_le_left (a := a.val) (b := b.val)
      inf_le_right := fun a b ↦ inf_le_right (a := a.val) (b := b.val) }
  let dlat := @DistribLattice.ofInfSupLe _ lat fun a b c ↦
      (h.2.2 a.property b.property c.property).le
  { dlat with
    top := ⟨⊤, Congruence.isFactorCongruence_top⟩, bot := ⟨⊥, Congruence.isFactorCongruence_bot⟩
    compl := fun a ↦ ⟨a.property.choose, a.val, a.property.choose_spec.symm⟩
    le_top := fun a ↦ (le_top : a.val ≤ ⊤), bot_le := fun a ↦ (bot_le : ⊥ ≤ a.val)
    inf_compl_le_bot := fun a ↦ a.property.choose_spec.1.le
    top_le_sup_compl := fun a ↦ a.property.choose_spec.sup_eq_top.ge }

/-- De Morgan factor pair `(θ₁ ⊓ θ₂, θ₁' ⊔ θ₂')` under `HasBooleanFactorCongruences`. -/
theorem HasBooleanFactorCongruences.isFactorPair_inf_sup (h : HasBooleanFactorCongruences L M)
    {θ₁ θ₁' θ₂ θ₂' : L.Congruence M} (h₁ : θ₁.IsFactorPair θ₁') (h₂ : θ₂.IsFactorPair θ₂') :
    (θ₁ ⊓ θ₂).IsFactorPair (θ₁' ⊔ θ₂') := by
  let _ := h.factorBooleanAlgebra
  let a : {θ : L.Congruence M // θ.IsFactorCongruence} := ⟨θ₁, θ₁', h₁⟩
  let a' : {θ : L.Congruence M // θ.IsFactorCongruence} := ⟨θ₁', θ₁, h₁.symm⟩
  let b : {θ : L.Congruence M // θ.IsFactorCongruence} := ⟨θ₂, θ₂', h₂⟩
  let b' : {θ : L.Congruence M // θ.IsFactorCongruence} := ⟨θ₂', θ₂, h₂.symm⟩
  have hab : (a ⊓ b)ᶜ = a' ⊔ b' := by
    rw [compl_inf, Subtype.ext (h.factorPair_unique h₁ a.property.choose_spec : a'.val = (aᶜ).val),
      Subtype.ext (h.factorPair_unique h₂ b.property.choose_spec : b'.val = (bᶜ).val)]
  have hpair : (a ⊓ b).val.IsFactorPair ((a ⊓ b)ᶜ).val :=
      (a ⊓ b).property.choose_spec; rwa [hab] at hpair

/-- Dual De Morgan factor pair `(θ₁ ⊔ θ₂, θ₁' ⊓ θ₂')` under `HasBooleanFactorCongruences`. -/
theorem HasBooleanFactorCongruences.isFactorPair_sup_inf (h : HasBooleanFactorCongruences L M)
    {θ₁ θ₁' θ₂ θ₂' : L.Congruence M} (h₁ : θ₁.IsFactorPair θ₁') (h₂ : θ₂.IsFactorPair θ₂') :
    (θ₁ ⊔ θ₂).IsFactorPair (θ₁' ⊓ θ₂') := (h.isFactorPair_inf_sup h₁.symm h₂.symm).symm

/-- **Chang–Jónsson–Tarski / Fraser–Horn Theorem**: every congruence-distributive `L`-structure `M`
has Boolean factor congruences. -/
theorem hasBooleanFactorCongruences_of_isDistribLattice (h : IsDistribLattice (L.Congruence M)) :
    HasBooleanFactorCongruences L M := by
  let _ := h
  have hdecomp {θ θ' ψ : L.Congruence M} (hp : θ.IsFactorPair θ') {x m z : M}
      (hxm : θ x m) (hmz : θ' m z) (hxz : ψ x z) : ψ x m := by
    have hboth : ((ψ ⊔ θ) ⊓ (ψ ⊔ θ')) x m := ⟨le_sup_right (b := θ) hxm,
      (ψ ⊔ θ').trans (le_sup_left (a := ψ) hxz) (le_sup_right (b := θ') (θ'.symm hmz))⟩
    rwa [← IsDistribLattice.sup_inf_left, hp.1, sup_bot_eq] at hboth
  have hinf_pair {θ₁ θ₁' θ₂ θ₂' : L.Congruence M}
      (h₁ : θ₁.IsFactorPair θ₁') (h₂ : θ₂.IsFactorPair θ₂') :
      (θ₁ ⊓ θ₂).IsFactorPair (θ₁' ⊔ θ₂') := by
    refine ⟨?_, fun x z ↦ ?_⟩
    · rw [IsDistribLattice.inf_sup_left, inf_right_comm θ₁ θ₂ θ₁', inf_assoc θ₁ θ₂ θ₂', h₁.1, h₂.1]
      simp
    · obtain ⟨w, hxw, hwz⟩ := h₂.2 x z; obtain ⟨y, hxy, hyw⟩ := h₁.2 x w
      exact ⟨y, ⟨hxy, hdecomp h₁ hxy hyw hxw⟩,
        (θ₁' ⊔ θ₂').trans (le_sup_left (a := θ₁') hyw) (le_sup_right (b := θ₂') hwz)⟩
  exact ⟨fun _ _ ⟨θ₁', h₁⟩ ⟨θ₂', h₂⟩ ↦ ⟨θ₁' ⊔ θ₂', hinf_pair h₁ h₂⟩,
    fun _ _ ⟨θ₁', h₁⟩ ⟨θ₂', h₂⟩ ↦ ⟨θ₁' ⊓ θ₂', (hinf_pair h₁.symm h₂.symm).symm⟩,
    fun _ _ _ _ _ _ ↦ IsDistribLattice.inf_sup_left _ _ _⟩
end BooleanFactorAPI
/-- `M` has *compact factor congruences* if every factor congruence on `M` is compact. -/
def HasCompactFactorCongruences (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ θ : L.Congruence M, θ.IsFactorCongruence → IsCompactElement θ

/-- Definitional unfolding of `HasCompactFactorCongruences L M`. -/
theorem hasCompactFactorCongruences_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    HasCompactFactorCongruences L M =
      ∀ θ : L.Congruence M, θ.IsFactorCongruence → IsCompactElement θ := rfl

/-- Characterization of `HasCompactFactorCongruences L M` via compactness of all factor
congruences. -/
@[grind =] theorem hasCompactFactorCongruences_iff {L : Language.{u, v}} {M : Type w}
    [L.Structure M] : HasCompactFactorCongruences L M ↔
      ∀ θ : L.Congruence M, θ.IsFactorCongruence → IsCompactElement θ := Iff.rfl

/-- A class `K` of bundled `L`-structures has *compact factor congruences* if every `A ∈ K` does. -/
def HasCompactFactorCongruencesClass {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) :
    Prop := ∀ A ∈ K, HasCompactFactorCongruences L A

/-- Definitional unfolding of `HasCompactFactorCongruencesClass K`. -/
theorem hasCompactFactorCongruencesClass_def {L : Language.{u, v}}
    (K : Set (Bundled.{w} L.Structure)) :
    HasCompactFactorCongruencesClass K = ∀ A ∈ K, HasCompactFactorCongruences L A := rfl

/-- Pointwise characterization of `HasCompactFactorCongruencesClass K` across members `A ∈ K`. -/
@[grind =] theorem hasCompactFactorCongruencesClass_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} :
    HasCompactFactorCongruencesClass K ↔ ∀ A ∈ K, HasCompactFactorCongruences L A := Iff.rfl

/-- Every finite `L`-structure has compact factor congruences. -/
theorem hasCompactFactorCongruences_of_finite (L : Language.{u, v}) (M : Type w)
    [L.Structure M] [Finite M] : HasCompactFactorCongruences L M := by
  rintro θ -; cases nonempty_fintype M; classical
  exact Congruence.isCompactElement_iff_exists_finset.mpr
    ⟨Finset.univ.filter fun p : M × M ↦ θ p.1 p.2,
     le_antisymm (Congruence.conGenSet_le_iff.mpr fun p hp ↦ by simpa using hp)
       fun a b hab ↦ Congruence.le_conGenSet_of_mem (by simp [hab])⟩
namespace Equiv
section FactorClassTransfer
variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]
private lemma hasBooleanFactorCongruences_of_equiv (e : M ≃[L] N)
    (hM : HasBooleanFactorCongruences L M) : HasBooleanFactorCongruences L N := by
  let φ := e.symm.congruenceOrderIso
  refine ⟨fun _ _ h₁ h₂ ↦ ?_, fun _ _ h₁ h₂ ↦ ?_, fun _ _ _ h₁ h₂ h₃ ↦ ?_⟩ <;>
    rw [← e.symm.isFactorCongruence_congruenceOrderIso_iff] at *
  · exact φ.map_inf _ _ ▸ hM.1 h₁ h₂
  · exact φ.map_sup _ _ ▸ hM.2.1 h₁ h₂
  · rw [← φ.eq_iff_eq, φ.map_inf, φ.map_sup, φ.map_sup, φ.map_inf, φ.map_inf]
    exact hM.2.2 h₁ h₂ h₃

/-- `HasBooleanFactorCongruences` is invariant under `L`-isomorphisms. -/
theorem hasBooleanFactorCongruences_iff (e : M ≃[L] N) :
    HasBooleanFactorCongruences L M ↔ HasBooleanFactorCongruences L N :=
  ⟨hasBooleanFactorCongruences_of_equiv e, hasBooleanFactorCongruences_of_equiv e.symm⟩

/-- `HasCompactFactorCongruences` is invariant under `L`-isomorphisms. -/
theorem hasCompactFactorCongruences_iff (e : M ≃[L] N) :
    HasCompactFactorCongruences L M ↔ HasCompactFactorCongruences L N :=
  ⟨fun hM ψ hψ ↦ (PaperLib.OrderIso.isCompactElement_iff e.symm.congruenceOrderIso).mp
    (hM (e.symm.congruenceOrderIso ψ) (e.symm.isFactorCongruence_congruenceOrderIso_iff.mpr hψ)),
   fun hN θ hθ ↦ (PaperLib.OrderIso.isCompactElement_iff e.congruenceOrderIso).mp
    (hN (e.congruenceOrderIso θ) (e.isFactorCongruence_congruenceOrderIso_iff.mpr hθ))⟩
end FactorClassTransfer
end Equiv
namespace IsEquationalVariety
section ProjectionKernel
variable {L : Language.{u, v}} {V : Set (Bundled.{w} L.Structure)}
/-- **Projection-Kernel Characterization of Compact Factor Congruences**: over an algebraic
language `L`, an equational variety `V` has compact factor congruences iff `Congruence.fstKer L A B`
is compact in `L.Congruence (A × B)` for all `A, B ∈ V`. -/
theorem hasCompactFactorCongruencesClass_iff_forall_isCompactElement_fstKer
    [L.IsAlgebraic] (hV : IsEquationalVariety V) :
    HasCompactFactorCongruencesClass V ↔
      ∀ A ∈ V, ∀ B ∈ V, IsCompactElement (Congruence.fstKer L A B) := by
  refine ⟨fun h A hA B hB ↦ h _ (hV.prod_mem hA hB) (Congruence.fstKer L A B)
    ⟨Congruence.sndKer L A B, Congruence.isFactorPair_fstKer_sndKer L A B⟩,
    fun h A hA θ ⟨θ', hpair⟩ ↦ ?_⟩
  have heq : hpair.quotientProdEquiv.symm.congruenceOrderIso
      (Congruence.fstKer L θ.Quotient θ'.Quotient) = θ := by
    rw [Equiv.congruenceOrderIso_def, Equiv.symm_symm, hpair.quotientProdEquiv_toHom,
      Congruence.comap_fstKer_quotientProdHom]
  rw [← heq, PaperLib.OrderIso.isCompactElement_iff]
  exact h _ (hV.quotient_mem hA θ) _ (hV.quotient_mem hA θ')
end ProjectionKernel
end IsEquationalVariety
end BooleanAndCompactFactor
/-! ### Semidegenerate Classes, Zero-One Terms, and Kollár's Three-Way Theorem -/
section SemidegeneracyAndKollar
variable {L : Language.{u, v}}
/-- `K` is *semidegenerate* if no nontrivial `A ∈ K` contains a nonempty `Subsingleton`
`L`-substructure `S ≤ A`. -/
def IsSemidegenerateClass (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∀ A ∈ K, ∀ S : L.Substructure A, (S : Set A).Nonempty → Subsingleton S → Subsingleton A

/-- Definitional unfolding of `IsSemidegenerateClass K`. -/
theorem isSemidegenerateClass_def (K : Set (Bundled.{w} L.Structure)) : IsSemidegenerateClass K =
    ∀ A ∈ K, ∀ S : L.Substructure A, (S : Set A).Nonempty → Subsingleton S → Subsingleton A := rfl

/-- Characterization of `IsSemidegenerateClass K` via non-existence of nonempty singleton
substructures in nontrivial members `A ∈ K`. -/
@[grind =] theorem isSemidegenerateClass_iff {K : Set (Bundled.{w} L.Structure)} :
    IsSemidegenerateClass K ↔
      ∀ A ∈ K, ∀ S : L.Substructure A, (S : Set A).Nonempty → Subsingleton S → Subsingleton A :=
  Iff.rfl

/-- `z₀, z₁ : Fin l → L.Term Unit` form *unary zero-one terms* for `K` if in every `A ∈ K`,
equality of `z₀ i` and `z₁ i` at `w : A` for all `i` forces `x = y`. -/
def IsZeroOneTerms (K : Set (Bundled.{w} L.Structure)) {l : ℕ} (z₀ z₁ : Fin l → L.Term Unit) :
    Prop := ∀ A ∈ K, ∀ w x y : A,
  (∀ i, (z₀ i).realize (fun _ ↦ w) = (z₁ i).realize (fun _ ↦ w)) → x = y

/-- Definitional unfolding of `IsZeroOneTerms K z₀ z₁`. -/
theorem isZeroOneTerms_def (K : Set (Bundled.{w} L.Structure)) {l : ℕ}
    (z₀ z₁ : Fin l → L.Term Unit) : IsZeroOneTerms K z₀ z₁ = (∀ A ∈ K, ∀ w x y : A,
      (∀ i, (z₀ i).realize (fun _ ↦ w) = (z₁ i).realize (fun _ ↦ w)) → x = y) := rfl

/-- Pointwise characterization of unary zero-one terms `IsZeroOneTerms K z₀ z₁`. -/
@[grind =] theorem isZeroOneTerms_iff {K : Set (Bundled.{w} L.Structure)} {l : ℕ}
    {z₀ z₁ : Fin l → L.Term Unit} : IsZeroOneTerms K z₀ z₁ ↔ ∀ A ∈ K, ∀ w x y : A,
      (∀ i, (z₀ i).realize (fun _ ↦ w) = (z₁ i).realize (fun _ ↦ w)) → x = y := Iff.rfl

/-- `K` *admits unary zero-one terms* if `IsZeroOneTerms K z₀ z₁` holds for some `l, z₀, z₁`. -/
def HasZeroOneTerms (K : Set (Bundled.{w} L.Structure)) : Prop :=
  ∃ (l : ℕ) (z₀ z₁ : Fin l → L.Term Unit), IsZeroOneTerms K z₀ z₁

/-- Definitional unfolding of `HasZeroOneTerms K`. -/
theorem hasZeroOneTerms_def (K : Set (Bundled.{w} L.Structure)) :
    HasZeroOneTerms K = ∃ (l : ℕ) (z₀ z₁ : Fin l → L.Term Unit), IsZeroOneTerms K z₀ z₁ := rfl

/-- Existential characterization of `HasZeroOneTerms K`. -/
@[grind =] theorem hasZeroOneTerms_iff {K : Set (Bundled.{w} L.Structure)} :
    HasZeroOneTerms K ↔ ∃ (l : ℕ) (z₀ z₁ : Fin l → L.Term Unit), IsZeroOneTerms K z₀ z₁ := Iff.rfl

/-- Over any language `L` and universe `w`, every class admitting unary zero-one terms is
semidegenerate. -/
theorem HasZeroOneTerms.isSemidegenerateClass {K : Set (Bundled.{w} L.Structure)}
    (h : HasZeroOneTerms K) : IsSemidegenerateClass K := by
  rcases h with ⟨_, z₀, z₁, hz⟩; intro A hA S ⟨w, hw⟩ hS
  refine ⟨fun x y ↦ hz A hA w x y fun i ↦ ?_⟩
  have hsub : (z₀ i).realize (fun _ ↦ (⟨w, hw⟩ : S)) = (z₁ i).realize (fun _ ↦ (⟨w, hw⟩ : S)) :=
    Subsingleton.elim _ _
  exact (HomClass.realize_term S.subtype).trans
    ((congrArg S.subtype hsub).trans (HomClass.realize_term S.subtype).symm)

private lemma isCompactElement_top_of_hasZeroOneTerms {V : Set (Bundled.{w} L.Structure)}
    (h : HasZeroOneTerms V) (hV : IsEquationalVariety V) {M : Bundled.{w} L.Structure}
    (hM : M ∈ V) : IsCompactElement (⊤ : L.Congruence M) := by
  rcases h with ⟨l, z₀, z₁, hz⟩; by_cases hne : Nonempty M
  · rcases hne with ⟨c₀⟩
    let g : Fin l → M × M := fun i ↦ ((z₀ i).realize (fun _ ↦ c₀), (z₁ i).realize (fun _ ↦ c₀))
    let η : L.Congruence M := Congruence.conGenSet (Set.range g)
    have hη_top : (⊤ : L.Congruence M) = η := le_antisymm (fun a b _ ↦ η.quotMk_eq_iff.mp <|
      hz (Bundled.of (c := L.Structure) η.Quotient) (hV.quotient_mem hM η) (η.quotMk c₀)
        (η.quotMk a) (η.quotMk b) fun i ↦ (η.realize_term_quotMk (z₀ i) _).trans <|
          (η.quotMk_eq_iff.mpr (Congruence.le_conGenSet_of_mem ⟨i, rfl⟩)).trans
            (η.realize_term_quotMk (z₁ i) _).symm) le_top
    exact hη_top ▸ Congruence.isCompactElement_conGenSet_range g
  · have : IsEmpty M := not_nonempty_iff.mp hne
    exact Subsingleton.elim (⊤ : L.Congruence M) ⊥ ▸ IsCompactElement.bot

private lemma isSemidegenerateClass_of_forall_isCompactElement_top
    {V : Set (Bundled.{w} L.Structure)} (hV : IsEquationalVariety V)
    (htop : ∀ M ∈ V, IsCompactElement (⊤ : L.Congruence M)) : IsSemidegenerateClass V := by
  intro A hA S ⟨s₀, hs₀⟩ hS; let I : Type w := ULift.{w} ℕ
  let W : L.Substructure (I → A) :=
    { carrier := {f : I → A | ∃ N : ℕ, ∀ n : I, N ≤ n.down → f n = s₀}
      fun_mem := fun {k} fn x hx ↦ by
        choose b hb using hx; refine ⟨Finset.univ.sup b, fun n hn ↦ ?_⟩
        have hconst : (fun j : Fin k ↦ x j n) = fun _ : Fin k ↦ s₀ :=
          funext fun j ↦ hb j n ((Finset.le_sup (Finset.mem_univ j)).trans hn)
        have heqS : (⟨Structure.funMap fn (fun _ ↦ s₀), S.fun_mem fn _ fun _ ↦ hs₀⟩ : S) =
          ⟨s₀, hs₀⟩ := Subsingleton.elim _ _
        exact (congrArg (Structure.funMap fn) hconst).trans (congrArg Subtype.val heqS) }
  let Wb : Bundled.{w} L.Structure := Bundled.of (c := L.Structure) W
  obtain ⟨F, hF⟩ := Congruence.isCompactElement_iff_exists_finset.mp
    (htop Wb (hV.substructure_mem (hV.pi_mem fun _ : I ↦ hA) W))
  have hbound : ∀ p : F, ∃ N : ℕ, ∀ n : I, N ≤ n.down → p.val.1.val n = s₀ ∧ p.val.2.val n = s₀ :=
    fun p ↦ let ⟨N₁, hN₁⟩ := p.val.1.property; let ⟨N₂, hN₂⟩ := p.val.2.property
      ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ n ((le_max_left _ _).trans hn),
        hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  choose bF hbF using hbound; let N₀ : ℕ := F.attach.sup bF; let idx₀ : I := ULift.up N₀
  let ev : Wb →[L] A := (Hom.proj L (fun _ : I ↦ A) idx₀).comp W.subtype.toHom
  have hle_ker : Congruence.conGenSet (L := L) (↑F) ≤ Congruence.ker ev :=
    Congruence.conGenSet_le_iff.mpr fun p hp ↦ by
      obtain ⟨h₁, h₂⟩ := hbF ⟨p, hp⟩ idx₀ (Finset.le_sup (Finset.mem_attach F ⟨p, hp⟩))
      exact h₁.trans h₂.symm
  rw [hF] at hle_ker; refine ⟨fun x y ↦ ?_⟩; classical
  have hne : ∀ n : I, N₀ + 1 ≤ n.down → n ≠ idx₀ := fun n hn heq ↦ by
    have : n.down = N₀ := congrArg ULift.down heq; omega
  let mkW (a : A) : Wb := ⟨Function.update (fun _ : I ↦ s₀) idx₀ a, N₀ + 1,
    fun n hn ↦ Function.update_of_ne (hne n hn) a (fun _ : I ↦ s₀)⟩
  have hrel : (mkW x).val idx₀ = (mkW y).val idx₀ := hle_ker (Congruence.top_rel (mkW x) (mkW y))
  simpa [mkW] using hrel

/-- Every equational variety `V` with compact factor congruences is semidegenerate. -/
theorem HasCompactFactorCongruencesClass.isSemidegenerateClass {V : Set (Bundled.{w} L.Structure)}
    (h : HasCompactFactorCongruencesClass V) (hV : IsEquationalVariety V) :
    IsSemidegenerateClass V :=
  isSemidegenerateClass_of_forall_isCompactElement_top hV
    fun M hM ↦ h M hM ⊤ Congruence.isFactorCongruence_top

/-- Over any language `L`, the trivial variety `Set.univ` is not semidegenerate. -/
theorem not_isSemidegenerateClass_univ :
    ¬ IsSemidegenerateClass (Set.univ : Set (Bundled.{w} L.Structure)) := by
  intro hsemi
  let inst : L.Structure (ULift.{w} Bool) := ⟨fun _ _ ↦ ULift.up false, fun _ _ ↦ False⟩
  let A : Bundled.{w} L.Structure := ⟨ULift.{w} Bool, inst⟩
  let S : L.Substructure A := { carrier := {ULift.up false}, fun_mem := fun _ _ _ ↦ rfl }
  have hA := hsemi A (Set.mem_univ A) S ⟨ULift.up false, rfl⟩
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  exact Bool.false_ne_true (congrArg ULift.down (hA.elim (ULift.up false) (ULift.up true)))

/-- Over any language `L`, `Set.univ` does not have compact factor congruences. -/
theorem not_hasCompactFactorCongruencesClass_univ :
    ¬ HasCompactFactorCongruencesClass (Set.univ : Set (Bundled.{w} L.Structure)) :=
  fun h ↦ not_isSemidegenerateClass_univ (h.isSemidegenerateClass isEquationalVariety_univ)
section KollarAlgebraic
variable [L.IsAlgebraic] {V : Set (Bundled.{max u w} L.Structure)}
private lemma hasZeroOneTerms_of_isSemidegenerateClass (hV : IsEquationalVariety V)
    (hsemi : IsSemidegenerateClass V) : HasZeroOneTerms V := by
  let α₃ : Type (max u w) := ULift.{max u w} (Fin 3); let F := FreeAlgebra V α₃
  have hF_mem : Bundled.of (c := L.Structure) F ∈ V :=
    (Set.ext_iff.mp (isEquationalVariety_iff_eq_classHSP.mp hV) _).mpr
      (freeAlgebra_mem_classHSP V α₃)
  let w₀ : F := FreeAlgebra.iot V α₃ (ULift.up 0)
  let x₀ : F := FreeAlgebra.iot V α₃ (ULift.up 1)
  let y₀ : F := FreeAlgebra.iot V α₃ (ULift.up 2)
  let C : Set (L.Congruence F) := {ψ | ∃ r s : L.Term Unit,
    ψ = Congruence.principal (r.realize (fun _ ↦ w₀)) (s.realize (fun _ ↦ w₀))}
  let θ : L.Congruence F := sSup C
  let S : L.Substructure θ.Quotient :=
    { carrier := {θ.quotMk w₀}
      fun_mem := fun {m} fn xs hxs ↦ by
        rw [show xs = θ.quotMk ∘ fun _ : Fin m ↦ w₀ from funext hxs, ← θ.quotMk.map_fun fn _,
          Set.mem_singleton_iff, θ.quotMk_eq_iff]
        exact le_sSup (s := C) ⟨Term.func fn fun _ ↦ Term.var (), Term.var (), rfl⟩
          (Congruence.self_principal _ _) }
  have hQ_sub : Subsingleton θ.Quotient := hsemi _ (hV.quotient_mem hF_mem θ) S ⟨θ.quotMk w₀, rfl⟩
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  have hxy : Congruence.principal x₀ y₀ ≤ sSup C :=
    Congruence.principal_le_iff.mpr (θ.quotMk_eq_iff.mp (hQ_sub.elim (θ.quotMk x₀) (θ.quotMk y₀)))
  obtain ⟨t, htC, hle_sup⟩ :=
    (isCompactElement_iff_exists_le_sSup_of_le_sSup (Congruence.principal x₀ y₀)).mp
      (Congruence.isCompactElement_principal x₀ y₀) C hxy
  classical
  let e : Fin t.card ≃ t := t.equivFin.symm
  have hex : ∀ i : Fin t.card, ∃ p : L.Term Unit × L.Term Unit,
      (e i).val = Congruence.principal (p.1.realize (fun _ ↦ w₀)) (p.2.realize (fun _ ↦ w₀)) :=
    fun i ↦ let ⟨r, s, hrs⟩ := htC (e i).property; ⟨(r, s), hrs⟩
  choose p hp using hex
  refine ⟨t.card, fun i ↦ (p i).1, fun i ↦ (p i).2, fun A hA w x y hw ↦ ?_⟩
  let φ : F →[L] A := FreeAlgebra.liftOfMem hA
    fun idx ↦ match idx.down with | 0 => w | 1 => x | 2 => y
  have hsup_le : t.sup id ≤ Congruence.ker φ := Finset.sup_le_iff.mpr fun ψ hψ ↦ by
    let i : Fin t.card := e.symm ⟨ψ, hψ⟩
    have hψ_eq : ψ = (e i).val := congrArg Subtype.val (e.apply_symm_apply ⟨ψ, hψ⟩).symm
    rw [id_eq, hψ_eq, hp i, Congruence.principal_le_iff, Congruence.ker_rel,
      ← HomClass.realize_term φ, ← HomClass.realize_term φ,
      show φ ∘ (fun _ : Unit ↦ w₀) = fun _ : Unit ↦ w from funext fun _ ↦ rfl]; exact hw i
  exact (hle_sup.trans hsup_le) (Congruence.self_principal x₀ y₀)

/-- **Kollár's Compact-Top Theorem**: over an algebraic language `L`, an equational variety `V` in
universe `max u w` is semidegenerate iff `⊤ : L.Congruence M` is compact for every `M ∈ V`. -/
theorem IsEquationalVariety.isSemidegenerateClass_iff_forall_isCompactElement_top
    (hV : IsEquationalVariety V) :
    IsSemidegenerateClass V ↔ ∀ M ∈ V, IsCompactElement (⊤ : L.Congruence M) :=
  ⟨fun h M hM ↦ isCompactElement_top_of_hasZeroOneTerms
    (hasZeroOneTerms_of_isSemidegenerateClass hV h) hV (M := M) hM,
   isSemidegenerateClass_of_forall_isCompactElement_top hV⟩

/-- **Kollár's Zero-One Terms Theorem**: over an algebraic language `L`, an equational variety `V`
in universe `max u w` is semidegenerate iff `V` admits unary zero-one terms. -/
theorem IsEquationalVariety.isSemidegenerateClass_iff_hasZeroOneTerms
    (hV : IsEquationalVariety V) : IsSemidegenerateClass V ↔ HasZeroOneTerms V :=
  ⟨hasZeroOneTerms_of_isSemidegenerateClass hV, HasZeroOneTerms.isSemidegenerateClass⟩

/-- **Kollár's Three-Way Semidegeneracy Theorem**: over an algebraic language `L`, for any
equational variety `V` in universe `max u w`, `IsSemidegenerateClass V`,
`∀ M ∈ V, IsCompactElement (⊤ : L.Congruence M)`, and `HasZeroOneTerms V` are equivalent. -/
theorem IsEquationalVariety.isSemidegenerateClass_tfae (hV : IsEquationalVariety V) :
    List.TFAE [IsSemidegenerateClass V, ∀ M ∈ V, IsCompactElement (⊤ : L.Congruence M),
      HasZeroOneTerms V] := by
  tfae_have 1 ↔ 2 := hV.isSemidegenerateClass_iff_forall_isCompactElement_top
  tfae_have 1 ↔ 3 := hV.isSemidegenerateClass_iff_hasZeroOneTerms
  tfae_finish

/-- Over an algebraic language `L`, every equational variety `V` in universe `max u w` with compact
factor congruences admits unary zero-one terms. -/
theorem HasCompactFactorCongruencesClass.hasZeroOneTerms (h : HasCompactFactorCongruencesClass V)
    (hV : IsEquationalVariety V) : HasZeroOneTerms V :=
  hasZeroOneTerms_of_isSemidegenerateClass hV (h.isSemidegenerateClass hV)
end KollarAlgebraic
end SemidegeneracyAndKollar
/-! ### Concrete Reusable Variety and Structure Separation Witnesses -/
section ConcreteWitnesses
/-- Function symbols of `mulZeroOneLanguage`: nullary `zero`, `one` and binary `mul`. -/
inductive MulZeroOneFunctions : ℕ → Type
  /-- Nullary zero `0`. -/ | zero : MulZeroOneFunctions 0
  /-- Nullary unit `1`. -/ | one : MulZeroOneFunctions 0
  /-- Binary product `*`. -/ | mul : MulZeroOneFunctions 2

/-- Algebraic language `(·, 0, 1)` generated by binary `mul` and nullary `zero`, `one`. -/
def mulZeroOneLanguage : Language.{0, 0} := ⟨MulZeroOneFunctions, fun _ ↦ Empty⟩

/-- `mulZeroOneLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicMulZeroOneLanguage : mulZeroOneLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Nullary zero constant symbol of `mulZeroOneLanguage`. -/
abbrev mulZeroConst : mulZeroOneLanguage.Constants := MulZeroOneFunctions.zero

/-- Nullary unit constant symbol of `mulZeroOneLanguage`. -/
abbrev mulOneConst : mulZeroOneLanguage.Constants := MulZeroOneFunctions.one

/-- Binary multiplication symbol of `mulZeroOneLanguage`. -/
abbrev mulBinOp : mulZeroOneLanguage.Functions 2 := MulZeroOneFunctions.mul

/-- Canonical `mulZeroOneLanguage`-structure on `ℤ` with standard `(· * ·, 0, 1)`. -/
instance intMulZeroOneStructure : mulZeroOneLanguage.Structure ℤ where
  funMap {n} f x := match n, f with | 0, .zero => 0 | 0, .one => 1 | 2, .mul => x 0 * x 1
  RelMap {_} r _ := Empty.elim r

/-- Universe-lifted `mulZeroOneLanguage`-structure on `ULift.{w} ℤ`. -/
instance uliftIntMulZeroOneStructure : mulZeroOneLanguage.Structure (ULift.{w} ℤ) where
  funMap {n} f x :=
    match n, f with | 0, .zero => ⟨0⟩ | 0, .one => ⟨1⟩ | 2, .mul => ⟨(x 0).down * (x 1).down⟩
  RelMap {_} r _ := Empty.elim r

/-- Finitary equational axioms `{x * 0 ≈ 0, x * 1 ≈ x}` of `mulZeroOneVariety`. -/
def mulZeroOneEquations : Set mulZeroOneLanguage.FinEquation :=
  {⟨1, Term.func mulBinOp ![Term.var 0, mulZeroConst.term], mulZeroConst.term⟩,
   ⟨1, Term.func mulBinOp ![Term.var 0, mulOneConst.term], Term.var 0⟩}

/-- Definitional unfolding of `mulZeroOneEquations`. -/
theorem mulZeroOneEquations_def : mulZeroOneEquations =
    {⟨1, Term.func mulBinOp ![Term.var 0, mulZeroConst.term], mulZeroConst.term⟩,
     ⟨1, Term.func mulBinOp ![Term.var 0, mulOneConst.term], Term.var 0⟩} := rfl

/-- Equational variety `Mod(x * 0 ≈ 0, x * 1 ≈ x)` over `mulZeroOneLanguage` in universe `w`. -/
def mulZeroOneVariety : Set (Bundled.{w} mulZeroOneLanguage.Structure) :=
  modelsFinEquations mulZeroOneEquations

/-- Definitional unfolding of `mulZeroOneVariety`. -/
theorem mulZeroOneVariety_def : mulZeroOneVariety.{w} = modelsFinEquations mulZeroOneEquations :=
  rfl

/-- `mulZeroOneVariety` is an equational variety. -/
theorem isEquationalVariety_mulZeroOneVariety : IsEquationalVariety mulZeroOneVariety.{w} :=
  ⟨mulZeroOneEquations, rfl⟩

/-- `ULift.{w} ℤ` belongs to `mulZeroOneVariety`. -/
theorem uliftInt_mem_mulZeroOneVariety :
    Bundled.of (c := mulZeroOneLanguage.Structure) (ULift.{w} ℤ) ∈ mulZeroOneVariety.{w} := by
  rintro _ (rfl | rfl) v; exacts [ULift.ext (mul_zero (v 0).down), ULift.ext (mul_one (v 0).down)]

private lemma mulZeroOne_mul_zero {A : Bundled.{w} mulZeroOneLanguage.Structure}
    (hA : A ∈ mulZeroOneVariety) (a : A) :
    Structure.funMap mulBinOp ![a, (mulZeroConst : A)] = (mulZeroConst : A) := by
  have h := hA _ (.inl rfl) fun _ ↦ a; simp only [Term.realize_func, Term.realize_constants] at h
  exact (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> simp)).trans h

private lemma mulZeroOne_mul_one {A : Bundled.{w} mulZeroOneLanguage.Structure}
    (hA : A ∈ mulZeroOneVariety) (a : A) :
    Structure.funMap mulBinOp ![a, (mulOneConst : A)] = a := by
  have h := hA _ (.inr rfl) fun _ ↦ a; simp only [Term.realize_func, Term.realize_var] at h
  exact (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> simp)).trans h

/-- On any `A, B ∈ mulZeroOneVariety`, `fstKer` on `A × B` equals `principal (1, 0) (1, 1)`. -/
theorem fstKer_eq_principal_of_mem_mulZeroOneVariety
    {A : Bundled.{w} mulZeroOneLanguage.Structure} {B : Bundled.{w'} mulZeroOneLanguage.Structure}
    (hA : A ∈ mulZeroOneVariety) (hB : B ∈ mulZeroOneVariety) :
    Congruence.fstKer mulZeroOneLanguage A B =
      Congruence.principal ((mulOneConst : A), (mulZeroConst : B))
        ((mulOneConst : A), (mulOneConst : B)) := by
  let θ := Congruence.principal (L := mulZeroOneLanguage)
    ((mulOneConst : A), (mulZeroConst : B)) ((mulOneConst : A), (mulOneConst : B))
  refine le_antisymm ?_ (Congruence.principal_le_iff.mpr rfl)
  rintro ⟨a, b₁⟩ ⟨a₂, b₂⟩ (rfl : a = a₂)
  have hstep (b : B) : θ (a, (mulZeroConst : B)) (a, b) := by
    have hmul : θ (Structure.funMap mulBinOp ![(a, b), ((mulOneConst : A), (mulZeroConst : B))])
        (Structure.funMap mulBinOp ![(a, b), ((mulOneConst : A), (mulOneConst : B))]) := by
      refine θ.fun_equiv mulBinOp fun i ↦ ?_
      fin_cases i; exacts [θ.refl (a, b), Congruence.self_principal _ _]
    have hprod (x₁ x₂ : A) (y₁ y₂ : B) : Structure.funMap mulBinOp ![(x₁, y₁), (x₂, y₂)] =
        (Structure.funMap mulBinOp ![x₁, x₂], Structure.funMap mulBinOp ![y₁, y₂]) :=
      Prod.ext (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl))
        (congrArg (Structure.funMap mulBinOp) (funext fun i ↦ by fin_cases i <;> rfl))
    rwa [hprod, hprod, mulZeroOne_mul_one hA a, mulZeroOne_mul_zero hB b,
      mulZeroOne_mul_one hB b] at hmul
  exact θ.trans (θ.symm (hstep b₁)) (hstep b₂)

/-- `mulZeroOneVariety` has compact factor congruences in every universe `w`. -/
theorem hasCompactFactorCongruencesClass_mulZeroOneVariety :
    HasCompactFactorCongruencesClass mulZeroOneVariety.{w} := by
  have hV := isEquationalVariety_mulZeroOneVariety.{w}
  rw [hV.hasCompactFactorCongruencesClass_iff_forall_isCompactElement_fstKer]
  intro A hA B hB; rw [fstKer_eq_principal_of_mem_mulZeroOneVariety hA hB]
  exact Congruence.isCompactElement_principal _ _

/-- Arity assignment of `majorityLanguage`: `PUnit` at arity `3` and `Empty` elsewhere. -/
def majorityArity : ℕ → Type | 3 => PUnit | _ => Empty

/-- Algebraic language generated by a single ternary majority function symbol. -/
def majorityLanguage : Language.{0, 0} := ⟨majorityArity, fun _ ↦ Empty⟩

/-- `majorityLanguage` has no relation symbols and is therefore algebraic. -/
instance instIsAlgebraicMajorityLanguage : majorityLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Ternary majority operation symbol of `majorityLanguage`. -/
abbrev majOp : majorityLanguage.Functions 3 := PUnit.unit

/-- Two-element carrier equipping `Bool` with Boolean majority over `majorityLanguage`. -/
@[ext] structure BoolMaj : Type where
  /-- Construct an element of `BoolMaj` from `Bool`. -/ ofBool ::
  /-- Underlying Boolean value of `BoolMaj`. -/ toBool : Bool
  deriving DecidableEq
namespace BoolMaj
/-- `BoolMaj` has two distinct elements `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivial : Nontrivial BoolMaj :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolMaj.toBool h)⟩

/-- `majorityLanguage`-structure on `BoolMaj` interpreting `majOp` as Boolean majority. -/
instance instStructure : majorityLanguage.Structure BoolMaj where
  funMap {n} f x := match n, f with
    | 3, PUnit.unit => ⟨((x 0).toBool && (x 1).toBool) || ((x 1).toBool && (x 2).toBool) ||
        ((x 2).toBool && (x 0).toBool)⟩
  RelMap {_} r _ := Empty.elim r

/-- Universe-lifted `majorityLanguage`-structure on `ULift.{w} BoolMaj`. -/
instance instUliftStructure : majorityLanguage.Structure (ULift.{w} BoolMaj) where
  funMap {n} f x := match n, f with | 3, PUnit.unit => ⟨Structure.funMap majOp fun i ↦ (x i).down⟩
  RelMap {_} r _ := Empty.elim r
end BoolMaj
/-- Finitary equational axioms `{m(x, x, y) ≈ x, m(x, y, x) ≈ x, m(y, x, x) ≈ x}`. -/
def majorityEquations : Set majorityLanguage.FinEquation :=
  {⟨2, Term.func majOp ![Term.var 0, Term.var 0, Term.var 1], Term.var 0⟩,
   ⟨2, Term.func majOp ![Term.var 0, Term.var 1, Term.var 0], Term.var 0⟩,
   ⟨2, Term.func majOp ![Term.var 1, Term.var 0, Term.var 0], Term.var 0⟩}

/-- Definitional unfolding of `majorityEquations`. -/
theorem majorityEquations_def : majorityEquations =
    {⟨2, Term.func majOp ![Term.var 0, Term.var 0, Term.var 1], Term.var 0⟩,
     ⟨2, Term.func majOp ![Term.var 0, Term.var 1, Term.var 0], Term.var 0⟩,
     ⟨2, Term.func majOp ![Term.var 1, Term.var 0, Term.var 0], Term.var 0⟩} := rfl

/-- Equational variety `Mod(majorityEquations)` over `majorityLanguage` in universe `w`. -/
def majorityVariety : Set (Bundled.{w} majorityLanguage.Structure) :=
  modelsFinEquations majorityEquations

/-- Definitional unfolding of `majorityVariety`. -/
theorem majorityVariety_def : majorityVariety.{w} = modelsFinEquations majorityEquations := rfl

/-- `majorityVariety` is an equational variety. -/
theorem isEquationalVariety_majorityVariety : IsEquationalVariety majorityVariety.{w} :=
  ⟨majorityEquations, rfl⟩

/-- `ULift.{w} BoolMaj` belongs to `majorityVariety`. -/
theorem uliftBoolMaj_mem_majorityVariety :
    Bundled.of (c := majorityLanguage.Structure) (ULift.{w} BoolMaj) ∈ majorityVariety.{w} := by
  have h0 : ∀ a b : Bool, ((a && a) || (a && b) || (b && a)) = a := by decide
  have h1 : ∀ a b : Bool, ((a && b) || (b && a) || (a && a)) = a := by decide
  have h2 : ∀ a b : Bool, ((b && a) || (a && a) || (a && b)) = a := by decide
  rintro _ (rfl | rfl | rfl) v
  exacts [ULift.ext (BoolMaj.ext (h0 (v 0).down.toBool (v 1).down.toBool)),
    ULift.ext (BoolMaj.ext (h1 (v 0).down.toBool (v 1).down.toBool)),
    ULift.ext (BoolMaj.ext (h2 (v 0).down.toBool (v 1).down.toBool))]

private lemma isDistribLattice_congruence_of_mem_majorityVariety
    {A : Bundled.{w} majorityLanguage.Structure} (hA : A ∈ majorityVariety) :
    IsDistribLattice (majorityLanguage.Congruence A) := by
  refine IsDistribLattice.of_inf_sup_le fun α β γ x z ⟨hα, hβγ⟩ ↦ ?_
  let m (a b c : A) : A := Structure.funMap majOp ![a, b, c]
  have hm (t : Fin 3 → majorityLanguage.Term (Fin 2))
      (ht : ⟨2, Term.func majOp t, Term.var 0⟩ ∈ majorityEquations) (a b : A) (vals : Fin 3 → A)
      (hv : (fun i ↦ (t i).realize ![a, b]) = vals) : Structure.funMap majOp vals = a :=
    hv ▸ (hA ⟨2, Term.func majOp t, Term.var 0⟩ ht ![a, b] : _)
  have hm₁ (a b : A) : m a a b = a := hm _ (.inl rfl) a b _ (funext fun i ↦ by fin_cases i <;> rfl)
  have hm₂ (a b : A) : m a b a = a := hm _ (.inr (.inl rfl)) a b _
    (funext fun i ↦ by fin_cases i <;> rfl)
  have hm₃ (a b : A) : m b a a = a := hm _ (.inr (.inr rfl)) a b _
    (funext fun i ↦ by fin_cases i <;> rfl)
  let δ : majorityLanguage.Congruence A := (α ⊓ β) ⊔ (α ⊓ γ)
  have hcompat {θ : majorityLanguage.Congruence A} {a₁ a₂ b₁ b₂ c₁ c₂ : A}
      (h₁ : θ a₁ a₂) (h₂ : θ b₁ b₂) (h₃ : θ c₁ c₂) : θ (m a₁ b₁ c₁) (m a₂ b₂ c₂) :=
    θ.fun_equiv majOp fun i ↦ by fin_cases i <;> assumption
  have hα_mid (u : A) : α (m x u z) x := by
    have hc := hcompat (α.refl x) (α.refl u) (α.symm hα); rwa [hm₂ x u] at hc
  suffices hgoal : ∀ w : A, Relation.ReflTransGen (fun u v ↦ β u v ∨ γ u v) x w → δ x (m x w z) from
    hm₃ z x ▸ hgoal z (Congruence.sup_rel_iff_reflTransGen.mp hβγ)
  intro w hw; induction hw with
  | refl => rw [hm₁ x z]; exact δ.refl x
  | @tail u v _ huv ih =>
    have hα_uv : α (m x u z) (m x v z) := α.trans (hα_mid u) (α.symm (hα_mid v))
    rcases huv with hβ | hγ
    · exact δ.trans ih (le_sup_left (a := α ⊓ β) ⟨hα_uv, hcompat (β.refl x) hβ (β.refl z)⟩)
    · exact δ.trans ih (le_sup_right (b := α ⊓ γ) ⟨hα_uv, hcompat (γ.refl x) hγ (γ.refl z)⟩)

/-- `majorityVariety` has Boolean factor congruences in every universe `w`. -/
theorem hasBooleanFactorCongruencesClass_majorityVariety :
    HasBooleanFactorCongruencesClass majorityVariety.{w} :=
  fun _ hA ↦ hasBooleanFactorCongruences_of_isDistribLattice
    (isDistribLattice_congruence_of_mem_majorityVariety hA)

/-- `majorityVariety` is *not* semidegenerate in any universe `w`. -/
theorem not_isSemidegenerateClass_majorityVariety :
    ¬ IsSemidegenerateClass majorityVariety.{w} := by
  intro hsemi
  let A : Bundled.{w} majorityLanguage.Structure :=
    Bundled.of (c := majorityLanguage.Structure) (ULift.{w} BoolMaj)
  let S : majorityLanguage.Substructure A :=
    { carrier := {⟨⟨false⟩⟩}
      fun_mem := fun {n} f x hx ↦ by match n, f with | 3, PUnit.unit => rw [funext hx]; rfl }
  have hA := hsemi A uliftBoolMaj_mem_majorityVariety S ⟨⟨⟨false⟩⟩, rfl⟩
    ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ ↦ Subtype.ext (ha.trans hb.symm)⟩
  exact Bool.false_ne_true (congrArg (BoolMaj.toBool ∘ ULift.down) (hA.elim ⟨⟨false⟩⟩ ⟨⟨true⟩⟩))

/-- `majorityVariety` has Boolean factor congruences yet does *not* have compact factor
congruences. -/
theorem not_hasCompactFactorCongruencesClass_majorityVariety :
    ¬ HasCompactFactorCongruencesClass majorityVariety.{w} :=
  fun h ↦ not_isSemidegenerateClass_majorityVariety
    (h.isSemidegenerateClass isEquationalVariety_majorityVariety)

private lemma eq_bot_or_eq_top_congruence_boolXor (θ : binLanguage.Congruence BoolXor) :
    θ = ⊥ ∨ θ = ⊤ := by
  by_cases h01 : θ ⟨false⟩ ⟨true⟩
  · exact .inr <| Congruence.ext fun ⟨a⟩ ⟨b⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
      cases a <;> cases b; exacts [θ.refl _, h01, θ.symm h01, θ.refl _]⟩
  · have h10 : ¬ θ ⟨true⟩ ⟨false⟩ := fun h ↦ h01 (θ.symm h)
    exact .inl <| Congruence.ext fun ⟨a⟩ ⟨b⟩ ↦ by
      cases a <;> cases b <;> simp [BoolXor.ext_iff, θ.refl _, h01, h10]

/-- `BoolXor` has Boolean factor congruences (`\mathrm{FC}(BoolXor) = \{⊥, ⊤\}`). -/
theorem hasBooleanFactorCongruences_boolXor : HasBooleanFactorCongruences binLanguage BoolXor := by
  refine ⟨fun θ₁ θ₂ _ _ ↦ ?_, fun θ₁ θ₂ _ _ ↦ ?_, fun θ₁ _ _ _ _ _ ↦ ?_⟩
  · rcases eq_bot_or_eq_top_congruence_boolXor (θ₁ ⊓ θ₂) with h | h <;> rw [h]
    exacts [Congruence.isFactorCongruence_bot, Congruence.isFactorCongruence_top]
  · rcases eq_bot_or_eq_top_congruence_boolXor (θ₁ ⊔ θ₂) with h | h <;> rw [h]
    exacts [Congruence.isFactorCongruence_bot, Congruence.isFactorCongruence_top]
  · rcases eq_bot_or_eq_top_congruence_boolXor θ₁ with rfl | rfl <;> simp

/-- `BoolXor × BoolXor` is finite and therefore has compact factor congruences. -/
theorem hasCompactFactorCongruences_boolXor_prod :
    HasCompactFactorCongruences binLanguage (BoolXor × BoolXor) :=
  hasCompactFactorCongruences_of_finite binLanguage (BoolXor × BoolXor)

private lemma isFactorPair_fstKer_ker_boolXorAddHom :
    (Congruence.fstKer binLanguage BoolXor BoolXor).IsFactorPair
      (Congruence.ker boolXorAddHom) := by
  refine ⟨?_, fun ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩ ↦ ⟨(⟨a₁⟩, ⟨a₁ != (a₂ != b₂)⟩), rfl, ?_⟩⟩
  · ext ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩
    change (BoolXor.ofBool a₁ = BoolXor.ofBool a₂ ∧
        BoolXor.ofBool (a₁ != b₁) = BoolXor.ofBool (a₂ != b₂)) ↔
      (BoolXor.ofBool a₁, BoolXor.ofBool b₁) = (BoolXor.ofBool a₂, BoolXor.ofBool b₂)
    cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> decide
  · change BoolXor.ofBool (a₁ != (a₁ != (a₂ != b₂))) = BoolXor.ofBool (a₂ != b₂)
    cases a₁ <;> cases a₂ <;> cases b₂ <;> decide

/-- `BoolXor × BoolXor` has compact factor congruences yet fails `HasBooleanFactorCongruences`. -/
theorem not_hasBooleanFactorCongruences_boolXor_prod :
    ¬ HasBooleanFactorCongruences binLanguage (BoolXor × BoolXor) := by
  intro hbool
  have heq : Congruence.sndKer binLanguage BoolXor BoolXor = Congruence.ker boolXorAddHom :=
    hbool.factorPair_unique (Congruence.isFactorPair_fstKer_sndKer binLanguage BoolXor BoolXor)
      isFactorPair_fstKer_ker_boolXorAddHom
  have hrel : Congruence.ker boolXorAddHom (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨false⟩) := by
    rw [← heq]; rfl
  exact Bool.false_ne_true (congrArg BoolXor.toBool hrel)

/-- Congruence on `(ℕ, ∅)` identifying `{0, 1}` and leaving every `n ≥ 2` as a singleton class. -/
def emptyNatPairZeroOneCongruence : Language.empty.Congruence ℕ where
  toSetoid := ⟨fun x y ↦ x = y ∨ (x ≤ 1 ∧ y ≤ 1),
    ⟨fun _ ↦ .inl rfl, fun | .inl h => .inl h.symm | .inr ⟨hx, hy⟩ => .inr ⟨hy, hx⟩,
     fun | .inl rfl, h => h | h, .inl rfl => h | .inr ⟨hx, _⟩, .inr ⟨_, hz⟩ => .inr ⟨hx, hz⟩⟩⟩
  fun_equiv' {_} f := Empty.elim f

/-- Pointwise relation characterization of `emptyNatPairZeroOneCongruence`. -/
theorem emptyNatPairZeroOneCongruence_def (x y : ℕ) :
    emptyNatPairZeroOneCongruence x y ↔ x = y ∨ (x ≤ 1 ∧ y ≤ 1) := Iff.rfl

/-- `emptyNatPairZeroOneCongruence` is not a factor congruence on `(ℕ, ∅)`. -/
theorem not_isFactorCongruence_emptyNatPairZeroOneCongruence :
    ¬ emptyNatPairZeroOneCongruence.IsFactorCongruence := by
  rintro ⟨θ', hpair⟩
  obtain ⟨y₀, h2y₀, hy₀0⟩ := hpair.2 2 0; obtain ⟨y₁, h2y₁, hy₁1⟩ := hpair.2 2 1
  obtain rfl : 2 = y₀ := ((emptyNatPairZeroOneCongruence_def 2 y₀).mp h2y₀).resolve_right (by omega)
  obtain rfl : 2 = y₁ := ((emptyNatPairZeroOneCongruence_def 2 y₁).mp h2y₁).resolve_right (by omega)
  exact absurd (hpair.eq_of_rel (.inr ⟨by decide, by decide⟩) (θ'.trans (θ'.symm hy₀0) hy₁1))
    (by decide)

/-- Over `Language.empty`, `ℕ × ℕ` does not have compact factor congruences. -/
theorem not_hasCompactFactorCongruences_empty_nat_prod :
    ¬ HasCompactFactorCongruences Language.empty (ℕ × ℕ) := by
  intro h; obtain ⟨F, hF⟩ := Congruence.isCompactElement_iff_exists_finset.mp
    (h _ ⟨Congruence.sndKer Language.empty ℕ ℕ,
      Congruence.isFactorPair_fstKer_sndKer Language.empty ℕ ℕ⟩)
  let N : ℕ := F.sup fun p ↦ max p.1.2 p.2.2
  let ψ : Language.empty.Congruence (ℕ × ℕ) :=
    ⟨⟨fun x y ↦ x = y ∨ (x.1 = y.1 ∧ x.2 ≤ N ∧ y.2 ≤ N), ⟨fun _ ↦ .inl rfl,
      fun | .inl h => .inl h.symm | .inr ⟨h₁, h₂, h₃⟩ => .inr ⟨h₁.symm, h₃, h₂⟩,
      fun | .inl rfl, h => h | h, .inl rfl => h
          | .inr ⟨h₁, h₂, _⟩, .inr ⟨h₁', _, h₃'⟩ => .inr ⟨h₁.trans h₁', h₂, h₃'⟩⟩⟩,
     fun {_} f ↦ Empty.elim f⟩
  have hle : Congruence.conGenSet (L := Language.empty) (↑F) ≤ ψ :=
    Congruence.conGenSet_le_iff.mpr fun p hp ↦ by
      have hfst : Congruence.fstKer Language.empty ℕ ℕ p.1 p.2 :=
        hF ▸ Congruence.le_conGenSet_of_mem hp
      have hbd : max p.1.2 p.2.2 ≤ N :=
        Finset.le_sup (f := fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ max q.1.2 q.2.2) hp
      exact .inr ⟨hfst, (le_max_left _ _).trans hbd, (le_max_right _ _).trans hbd⟩
  rw [hF] at hle
  rcases hle (x := (0, 0)) (y := (0, N + 1)) rfl with heq | ⟨_, _, _⟩
  exacts [absurd (congrArg Prod.snd heq) (by omega), by omega]
end ConcreteWitnesses
end FirstOrder.Language
