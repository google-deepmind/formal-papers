module

public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Ideal

/-!
# MV-Filters, Negation Duality, Congruences, Generated Filters, and Filter Quotients

Develops implicative filters (`MVAlgebra.Filter`) on Chang's MV-algebras (`MVAlgebra`), dual to
`MVAlgebra.Ideal`: complete lattice (`⊤ = Set.univ`, `⊥ = {mvOne}`), `Order.Frame`, closure laws,
negation isomorphism `Filter.negEquivIdeal`, congruence correspondence
(`MVCongruence.orderIsoFilter`), generated/principal filters (`Filter.span`, `Filter.principal`,
`Filter.principal_sup`, `Filter.span_finset_eq_principal_foldr_mvInf`), functorial/proper/prime/
maximal filters and prime separation, filter quotients (`Filter.Quotient`,
`Filter.quotientLiftEquiv`, `Filter.quotientEquivIdealQuotient`), and witnesses on
`Set.Icc (0 : ℤ) 2`, `Bool`, and `Bool × Bool`.

## Main declarations

- `MVAlgebra.Filter`, `MVAlgebra.Filter.instCompleteLattice`, `MVAlgebra.Filter.instFrame`.
- `MVAlgebra.Filter.negEquivIdeal`, `MVCongruence.toFilter`, `MVAlgebra.Filter.toCongruence`,
  `MVCongruence.orderIsoFilter`.
- `MVAlgebra.Filter.span`, `MVAlgebra.Filter.principal`, `MVAlgebra.Filter.mem_principal_iff`,
  `MVAlgebra.Filter.principal_sup`, `MVAlgebra.Filter.mem_span_iff`,
  `MVAlgebra.Filter.span_finset_eq_principal_foldr_mvInf`.
- `MVAlgebra.Filter.comap`, `MVAlgebra.Filter.map`, `MVAlgebra.Filter.coker`,
  `MVAlgebra.Filter.IsProper`, `MVAlgebra.Filter.IsPrime`, `MVAlgebra.Filter.IsMaximal`,
  `MVAlgebra.Filter.isPrime_tfae`, `MVAlgebra.Filter.exists_isPrime_le_and_notMem`.
- `MVAlgebra.Filter.setoid`, `MVAlgebra.Filter.Quotient`, `MVAlgebra.Filter.quotientMk`,
  `MVAlgebra.Filter.quotientMkHom`, `MVAlgebra.Filter.quotientLift`,
  `MVAlgebra.Filter.quotientLiftEquiv`, `MVAlgebra.Filter.quotientEquivIdealQuotient`.
- `MVAlgebra.Filter.isMaximal_bot_icc_two_int`, `MVAlgebra.Filter.principal_mid_eq_top_icc_two_int`,
  `MVAlgebra.Filter.isMaximal_bot_bool`, `MVAlgebra.Filter.not_isProper_principal_false_bool`,
  `MVAlgebra.Filter.isProper_bot_prod_bool`, `MVAlgebra.Filter.not_isPrime_bot_prod_bool`.

## References

* Tommaso Flaminio, Sara Ugolini, *Encoding de Finetti's coherence within Lukasiewicz logic and
  MV-algebras*, arXiv:2303.06963 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MVAlgebra

/-! ### Section 1: MV-Filters, Complete Lattice, and Closure Calculus -/

/-- An *MV-filter* of an MV-algebra `A` is a subset containing `mvOne`, closed under `mvMul`, and
upward closed under `mvLe`. -/
structure Filter (A : Type*) [MVAlgebra A] where
  /-- Underlying subset of `A`. -/
  carrier : Set A
  /-- Top membership `mvOne ∈ carrier`. -/
  mvOne_mem' : mvOne ∈ carrier
  /-- Multiplicative closure under `mvMul`. -/
  mvMul_mem' : ∀ {x y : A}, x ∈ carrier → y ∈ carrier → mvMul x y ∈ carrier
  /-- Upward closure under `mvLe`. -/
  mem_of_mvLe' : ∀ {x y : A}, mvLe x y → x ∈ carrier → y ∈ carrier

namespace Filter
section CoreAndLattice
variable {A : Type*} [MVAlgebra A]

/-- `SetLike` instance for `MVAlgebra.Filter A`. -/
instance instSetLike : SetLike (Filter A) A :=
  ⟨Filter.carrier, fun F₁ F₂ h ↦ by cases F₁; cases F₂; congr⟩

/-- Inclusion partial order on `MVAlgebra.Filter A`. -/
instance instPartialOrder : PartialOrder (Filter A) := PartialOrder.ofSetLike (Filter A)

@[ext] lemma ext {F₁ F₂ : Filter A} (h : ∀ x : A, x ∈ F₁ ↔ x ∈ F₂) : F₁ = F₂ := SetLike.ext h

/-- Every `MVAlgebra.Filter A` contains `mvOne`. -/
lemma mvOne_mem (F : Filter A) : mvOne ∈ F := F.mvOne_mem'

/-- Every `MVAlgebra.Filter A` is closed under `mvMul`. -/
lemma mvMul_mem (F : Filter A) {x y : A} (hx : x ∈ F) (hy : y ∈ F) : mvMul x y ∈ F :=
  F.mvMul_mem' hx hy

/-- Every `MVAlgebra.Filter A` is upward closed under `mvLe`. -/
lemma mem_of_mvLe (F : Filter A) {x y : A} (hxy : mvLe x y) (hx : x ∈ F) : y ∈ F :=
  F.mem_of_mvLe' hxy hx

/-- Arbitrary infimum of `MVAlgebra.Filter A` by carrier intersection. -/
instance instInfSet : InfSet (Filter A) where
  sInf s := ⟨⋂ F ∈ s, (F : Set A), Set.mem_iInter₂.mpr fun F _ ↦ F.mvOne_mem,
    fun hx hy ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.mvMul_mem (Set.mem_iInter₂.mp hx F hF) (Set.mem_iInter₂.mp hy F hF),
    fun hxy hx ↦ Set.mem_iInter₂.mpr fun F hF ↦
      F.mem_of_mvLe hxy (Set.mem_iInter₂.mp hx F hF)⟩

@[simp, grind =] lemma mem_sInf {s : Set (Filter A)} {x : A} : x ∈ sInf s ↔ ∀ F ∈ s, x ∈ F :=
  Set.mem_iInter₂

@[simp, norm_cast] lemma coe_sInf (s : Set (Filter A)) :
    ((sInf s : Filter A) : Set A) = ⋂ F ∈ s, (F : Set A) := rfl

@[simp, grind =] lemma mem_iInf {ι : Sort*} {f : ι → Filter A} {x : A} :
    x ∈ (⨅ i, f i) ↔ ∀ i, x ∈ f i := by simp [iInf]

/-- Arbitrary supremum of `MVAlgebra.Filter A`. -/
instance instSupSet : SupSet (Filter A) where sSup s := sInf {G : Filter A | ∀ F ∈ s, F ≤ G}

/-- Top filter `Set.univ` of an `MVAlgebra A`. -/
instance instTop : Top (Filter A) where
  top := ⟨Set.univ, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Bottom filter `{mvOne}` of an `MVAlgebra A`. -/
instance instBot : Bot (Filter A) where
  bot := ⟨{mvOne}, rfl,
    fun hx hy ↦ by rw [Set.mem_singleton_iff] at hx hy ⊢; rw [hx, hy, mvMul_one],
    fun hxy hx ↦ by rw [Set.mem_singleton_iff] at hx ⊢; exact one_mvLe_iff.mp (hx ▸ hxy)⟩

/-- Complete lattice structure on `MVAlgebra.Filter A` (`⊤ = Set.univ`, `⊥ = {mvOne}`). -/
instance instCompleteLattice : CompleteLattice (Filter A) where
  toPartialOrder := instPartialOrder; toInfSet := instInfSet; toTop := instTop; toBot := instBot
  sup F₁ F₂ := sInf {G : Filter A | F₁ ≤ G ∧ F₂ ≤ G}
  inf F₁ F₂ := ⟨F₁ ∩ F₂, ⟨F₁.mvOne_mem, F₂.mvOne_mem⟩,
    fun hx hy ↦ ⟨F₁.mvMul_mem hx.1 hy.1, F₂.mvMul_mem hx.2 hy.2⟩,
    fun hxy hx ↦ ⟨F₁.mem_of_mvLe hxy hx.1, F₂.mem_of_mvLe hxy hx.2⟩⟩
  sSup := sSup
  le_sup_left _ _ _ hx := mem_sInf.mpr fun _ hG ↦ hG.1 hx
  le_sup_right _ _ _ hx := mem_sInf.mpr fun _ hG ↦ hG.2 hx
  sup_le _ _ G h₁ h₂ _ hx := mem_sInf.mp hx G ⟨h₁, h₂⟩
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ h₁ h₂ _ h := ⟨h₁ h, h₂ h⟩
  le_top _ _ _ := trivial
  bot_le F _ hx := by rw [Set.mem_singleton_iff.mp hx]; exact F.mvOne_mem
  isLUB_sSup _ := ⟨fun F hF _ hx ↦ mem_sInf.mpr fun _ hG ↦ hG F hF hx,
    fun G hG _ hx ↦ mem_sInf.mp hx G hG⟩
  isGLB_sInf _ := ⟨fun F hF _ hx ↦ mem_sInf.mp hx F hF,
    fun _ hG _ hx ↦ mem_sInf.mpr fun _ hF ↦ hG hF hx⟩

@[simp] lemma mem_top (x : A) : x ∈ (⊤ : Filter A) := trivial

@[simp, norm_cast] lemma coe_top : ((⊤ : Filter A) : Set A) = Set.univ := rfl

@[simp, grind =] lemma mem_bot {x : A} : x ∈ (⊥ : Filter A) ↔ x = mvOne := Set.mem_singleton_iff

@[simp, norm_cast] lemma coe_bot : ((⊥ : Filter A) : Set A) = {mvOne} := rfl

@[simp, grind =] lemma mem_inf {F₁ F₂ : Filter A} {x : A} : x ∈ F₁ ⊓ F₂ ↔ x ∈ F₁ ∧ x ∈ F₂ := Iff.rfl

@[simp, norm_cast] lemma coe_inf (F₁ F₂ : Filter A) :
    ((F₁ ⊓ F₂ : Filter A) : Set A) = (F₁ : Set A) ∩ (F₂ : Set A) := rfl

/-- Every MV-filter is closed under iterated multiplicative powers `mvPow`. -/
theorem mvPow_mem (F : Filter A) {x : A} (hx : x ∈ F) (n : ℕ) : mvPow x n ∈ F := by
  induction n with | zero => exact F.mvOne_mem | succ n ih => exact F.mvMul_mem ih hx

/-- Left join closure: `x ∈ F → mvSup x y ∈ F`. -/
theorem mvSup_mem_left (F : Filter A) {x : A} (hx : x ∈ F) (y : A) : mvSup x y ∈ F :=
  F.mem_of_mvLe (mvLe_mvSup_left x y) hx

/-- Right join closure: `y ∈ F → mvSup x y ∈ F`. -/
theorem mvSup_mem_right (F : Filter A) (x : A) {y : A} (hy : y ∈ F) : mvSup x y ∈ F :=
  F.mem_of_mvLe (mvLe_mvSup_right x y) hy

/-- Left `mvAdd` closure: `x ∈ F → mvAdd x y ∈ F`. -/
theorem mvAdd_mem_left (F : Filter A) {x : A} (hx : x ∈ F) (y : A) : mvAdd x y ∈ F :=
  F.mem_of_mvLe (mvLe_mvAdd_left x y) hx

/-- Right `mvAdd` closure: `y ∈ F → mvAdd x y ∈ F`. -/
theorem mvAdd_mem_right (F : Filter A) (x : A) {y : A} (hy : y ∈ F) : mvAdd x y ∈ F :=
  F.mem_of_mvLe (mvLe_mvAdd_right x y) hy

@[simp, grind =] theorem mvInf_mem_iff (F : Filter A) {x y : A} :
    mvInf x y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_mvLe (mvInf_le_left x y) h, F.mem_of_mvLe (mvInf_le_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ F.mem_of_mvLe (mvMul_le_mvInf x y) (F.mvMul_mem hx hy)⟩

@[simp, grind =] theorem mvMul_mem_iff (F : Filter A) {x y : A} :
    mvMul x y ∈ F ↔ x ∈ F ∧ y ∈ F :=
  ⟨fun h ↦ ⟨F.mem_of_mvLe (mvMul_le_left x y) h, F.mem_of_mvLe (mvMul_le_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ F.mvMul_mem hx hy⟩

/-- Modus ponens in an MV-filter: `x ∈ F → mvImp x y ∈ F → y ∈ F`. -/
theorem mem_of_mvImp_mem (F : Filter A) {x y : A} (hx : x ∈ F) (hxy : mvImp x y ∈ F) : y ∈ F :=
  F.mem_of_mvLe (mvInf_le_right x y) ((mvInf_eq_mvMul_mvImp x y).symm ▸ F.mvMul_mem hx hxy)

/-- Right weakening into an MV-filter: `y ∈ F → mvImp x y ∈ F`. -/
theorem mvImp_mem_of_mem_right (F : Filter A) (x : A) {y : A} (hy : y ∈ F) : mvImp x y ∈ F := by
  rw [mvImp_def]; exact F.mvAdd_mem_right (mvNeg x) hy

/-- Negative-antecedent implication in an MV-filter: `mvNeg x ∈ F → mvImp x y ∈ F`. -/
theorem mvImp_mem_of_mvNeg_mem (F : Filter A) {x : A} (hx : mvNeg x ∈ F) (y : A) :
    mvImp x y ∈ F := by rw [mvImp_def]; exact F.mvAdd_mem_left hx y

theorem mvImp_mem_iff_of_mem (F : Filter A) {x : A} (hx : x ∈ F) (y : A) :
    mvImp x y ∈ F ↔ y ∈ F := ⟨F.mem_of_mvImp_mem hx, F.mvImp_mem_of_mem_right x⟩

/-- Syllogism closure: `mvImp x y ∈ F → mvImp y z ∈ F → mvImp x z ∈ F`. -/
theorem mvImp_trans_mem (F : Filter A) {x y z : A} (hxy : mvImp x y ∈ F) (hyz : mvImp y z ∈ F) :
    mvImp x z ∈ F := by
  have hle := mvNeg_mvLe_mvNeg_iff.mpr (mvSub_triangle x y z)
  rw [mvNeg_mvAdd, mvNeg_mvSub, mvNeg_mvSub, mvNeg_mvSub] at hle
  exact F.mem_of_mvLe hle (F.mvMul_mem hxy hyz)

/-- Reflexivity implication membership: `mvImp x x ∈ F`. -/
theorem mvImp_self_mem (F : Filter A) (x : A) : mvImp x x ∈ F := by
  rw [mvImp_self]; exact F.mvOne_mem

/-- Contravariant closure for `mvNeg`: `mvLe y x → mvNeg x ∈ F → mvNeg y ∈ F`. -/
theorem mvNeg_mem_of_mvLe (F : Filter A) {x y : A} (hyx : mvLe y x) (hx : mvNeg x ∈ F) :
    mvNeg y ∈ F := F.mem_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr hyx) hx

/-- Negation of `mvZero` always belongs to `F`. -/
theorem mvNeg_mvZero_mem (F : Filter A) : mvNeg (mvZero : A) ∈ F := F.mvOne_mem

theorem mvNeg_mvSub_mem_iff (F : Filter A) {x y : A} :
    mvNeg (mvSub x y) ∈ F ↔ mvImp x y ∈ F := by rw [mvNeg_mvSub]

theorem mvNeg_mvDist_mem_iff (F : Filter A) {x y : A} :
    mvNeg (mvDist x y) ∈ F ↔ mvImp x y ∈ F ∧ mvImp y x ∈ F := by
  rw [mvDist_def, mvNeg_mvAdd, mvNeg_mvSub, mvNeg_mvSub, F.mvMul_mem_iff]

theorem eq_top_iff_mvZero_mem (F : Filter A) : F = ⊤ ↔ mvZero ∈ F :=
  ⟨fun h ↦ h ▸ mem_top mvZero,
   fun h0 ↦ ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ F.mem_of_mvLe (zero_mvLe x) h0⟩⟩

/-- If both `x` and `mvNeg x` belong to `F`, then `F = ⊤`. -/
theorem eq_top_of_mem_of_mvNeg_mem (F : Filter A) {x : A} (hx : x ∈ F) (hnx : mvNeg x ∈ F) :
    F = ⊤ := F.eq_top_iff_mvZero_mem.mpr (mvMul_mvNeg_self x ▸ F.mvMul_mem hx hnx)

end CoreAndLattice

/-! ### Section 2: Negation Isomorphism with MV-Ideals, Frame Structure, and Congruences -/

section NegationIsoAndFrame
variable {A : Type*} [MVAlgebra A]

/-- Negation order isomorphism `Filter A ≃o Ideal A` sending `F ↦ {x | mvNeg x ∈ F}`. -/
def negEquivIdeal : Filter A ≃o Ideal A where
  toFun F := ⟨{x : A | mvNeg x ∈ F}, F.mvOne_mem,
    fun hx hy ↦ by change mvNeg (mvAdd _ _) ∈ F; rw [mvNeg_mvAdd]; exact F.mvMul_mem hx hy,
    fun hyx hx ↦ F.mem_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr hyx) hx⟩
  invFun I := ⟨{x : A | mvNeg x ∈ I},
    by change mvNeg mvOne ∈ I; rw [mvNeg_one]; exact I.mvZero_mem,
    fun hx hy ↦ by change mvNeg (mvMul _ _) ∈ I; rw [mvNeg_mvMul]; exact I.mvAdd_mem hx hy,
    fun hxy hx ↦ I.mem_of_mvLe (mvNeg_mvLe_mvNeg_iff.mpr hxy) hx⟩
  left_inv F := ext fun x ↦ by change mvNeg (mvNeg x) ∈ F ↔ x ∈ F; rw [mvNeg_neg]
  right_inv I := Ideal.ext fun x ↦ by change mvNeg (mvNeg x) ∈ I ↔ x ∈ I; rw [mvNeg_neg]
  map_rel_iff' {F₁ F₂} := ⟨fun h x hx ↦ by
    have h' : mvNeg (mvNeg x) ∈ F₂ := h (x := mvNeg x) (by
      change mvNeg (mvNeg x) ∈ F₁; rwa [mvNeg_neg])
    rwa [mvNeg_neg] at h', fun h _ hx ↦ h hx⟩

lemma coe_negEquivIdeal (F : Filter A) : (negEquivIdeal F : Set A) = {x : A | mvNeg x ∈ F} := rfl

@[simp, grind =] lemma mem_negEquivIdeal {F : Filter A} {x : A} :
    x ∈ negEquivIdeal F ↔ mvNeg x ∈ F := Iff.rfl

@[simp, grind =] lemma mem_negEquivIdeal_symm {I : Ideal A} {x : A} :
    x ∈ negEquivIdeal.symm I ↔ mvNeg x ∈ I := Iff.rfl

/-- Negated membership in `negEquivIdeal F` reduces to membership in `F`. -/
@[grind =] theorem mvNeg_mem_negEquivIdeal {F : Filter A} {x : A} :
    mvNeg x ∈ negEquivIdeal F ↔ x ∈ F := by rw [mem_negEquivIdeal, mvNeg_neg]

/-- Negated membership in `negEquivIdeal.symm I` reduces to membership in `I`. -/
@[grind =] theorem mvNeg_mem_negEquivIdeal_symm {I : Ideal A} {x : A} :
    mvNeg x ∈ negEquivIdeal.symm I ↔ x ∈ I := by rw [mem_negEquivIdeal_symm, mvNeg_neg]

lemma negEquivIdeal_top : negEquivIdeal (⊤ : Filter A) = ⊤ := Ideal.ext fun _ ↦ Iff.rfl

lemma negEquivIdeal_bot : negEquivIdeal (⊥ : Filter A) = ⊥ := Ideal.ext fun x ↦ by
  rw [mem_negEquivIdeal, mem_bot, Ideal.mem_bot]
  exact ⟨fun h ↦ by have h' := congrArg mvNeg h; rwa [mvNeg_neg, mvNeg_one] at h',
    fun h ↦ by rw [h]; rfl⟩

lemma negEquivIdeal_symm_top : negEquivIdeal.symm (⊤ : Ideal A) = ⊤ := ext fun _ ↦ Iff.rfl

lemma negEquivIdeal_symm_bot : negEquivIdeal.symm (⊥ : Ideal A) = ⊥ :=
  negEquivIdeal.injective (by rw [negEquivIdeal.apply_symm_apply, negEquivIdeal_bot])

private lemma negEquivIdeal_map_sSup (s : Set (Filter A)) :
    negEquivIdeal (sSup s) = sSup (negEquivIdeal '' s) := by
  let e : Filter A ≃o Ideal A := negEquivIdeal
  refine le_antisymm ?_ (sSup_le fun _ ⟨F, hF, hEq⟩ ↦ hEq ▸ e.monotone (le_sSup hF))
  rw [← e.apply_symm_apply (sSup (e '' s)), e.le_iff_le]
  exact sSup_le fun F hF ↦ e.le_iff_le.mp (by rw [e.apply_symm_apply]; exact le_sSup ⟨F, hF, rfl⟩)

/-- Complete Heyting algebra (`Order.Frame`) structure on `MVAlgebra.Filter A`. -/
instance instFrame : Order.Frame (Filter A) :=
  let e : Filter A ≃o Ideal A := negEquivIdeal
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf F s := by
        rw [← e.le_iff_le, map_inf, negEquivIdeal_map_sSup]
        refine (inf_sSup_eq (a := e F) (s := e '' s)).le.trans (iSup₂_le fun _ h ↦ ?_)
        rcases h with ⟨G, hG, rfl⟩; rw [← map_inf]; exact e.monotone (le_biSup (F ⊓ ·) hG) }

end NegationIsoAndFrame
end Filter
end MVAlgebra

namespace MVCongruence
variable {A : Type*} [MVAlgebra A]

/-- One-class MV-filter `{x | (x, mvOne) ∈ c}` associated to an MV-congruence `c`. -/
def toFilter (c : MVCongruence A) : MVAlgebra.Filter A where
  carrier := {x : A | c.r x MVAlgebra.mvOne}
  mvOne_mem' := c.iseqv.refl MVAlgebra.mvOne
  mvMul_mem' {x y} hx hy := by
    have hmul : c.r (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg x) (MVAlgebra.mvNeg y)))
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg MVAlgebra.mvOne)
          (MVAlgebra.mvNeg MVAlgebra.mvOne))) := c.mvNeg' (c.mvAdd' (c.mvNeg' hx) (c.mvNeg' hy))
    rwa [← MVAlgebra.mvMul_def, MVAlgebra.mvNeg_one, MVAlgebra.mvAdd_zero,
      ← MVAlgebra.mvOne_def] at hmul
  mem_of_mvLe' {x y} hxy hx := by
    have h1 : c.r (MVAlgebra.mvImp x y) (MVAlgebra.mvImp MVAlgebra.mvOne y) := by
      rw [MVAlgebra.mvImp_def, MVAlgebra.mvImp_def]; exact c.mvAdd' (c.mvNeg' hx) (c.iseqv.refl y)
    rw [MVAlgebra.mvLe_iff_mvImp_eq_one.mp hxy, MVAlgebra.one_mvImp] at h1; exact c.iseqv.symm h1

@[simp, grind =] lemma mem_toFilter {c : MVCongruence A} {x : A} :
    x ∈ c.toFilter ↔ (x, MVAlgebra.mvOne) ∈ c := Iff.rfl

end MVCongruence

namespace MVAlgebra.Filter
section CongruenceAndQuotientCore
variable {A : Type*} [MVAlgebra A]

/-- Equivalence relation `x ~_F y ↔ mvImp x y ∈ F ∧ mvImp y x ∈ F` determined by `F`. -/
def setoid (F : Filter A) : Setoid A where
  r x y := mvImp x y ∈ F ∧ mvImp y x ∈ F
  iseqv := ⟨fun x ↦ ⟨F.mvImp_self_mem x, F.mvImp_self_mem x⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun hxy hyz ↦ ⟨F.mvImp_trans_mem hxy.1 hyz.1, F.mvImp_trans_mem hyz.2 hxy.2⟩⟩

@[simp] theorem setoid_rel_iff (F : Filter A) (x y : A) :
    F.setoid.r x y ↔ mvImp x y ∈ F ∧ mvImp y x ∈ F := Iff.rfl

/-- `F.setoid` coincides pointwise with the dual ideal setoid `(negEquivIdeal F).setoid`. -/
theorem setoid_rel_iff_negEquivIdeal (F : Filter A) (x y : A) :
    F.setoid.r x y ↔ (negEquivIdeal F).setoid.r x y := by
  rw [setoid_rel_iff, Ideal.setoid_rel_iff, mem_negEquivIdeal, F.mvNeg_mvDist_mem_iff]

/-- MV-congruence `{(x, y) | mvImp x y ∈ F ∧ mvImp y x ∈ F}` associated to an MV-filter `F`. -/
def toCongruence (F : Filter A) : MVCongruence A where
  toSetoid := F.setoid
  mvAdd' {x₁ y₁ x₂ y₂} hx hy := by
    have step : ∀ a b c d : A, mvImp a b ∈ F → mvImp c d ∈ F →
        mvImp (mvAdd a c) (mvAdd b d) ∈ F := fun a b c d hab hcd ↦ by
      have hle := mvNeg_mvLe_mvNeg_iff.mpr (mvSub_mvAdd_le a b c d)
      rw [mvNeg_mvAdd, mvNeg_mvSub, mvNeg_mvSub, mvNeg_mvSub] at hle
      exact F.mem_of_mvLe hle (F.mvMul_mem hab hcd)
    exact ⟨step x₁ y₁ x₂ y₂ hx.1 hy.1, step y₁ x₁ y₂ x₂ hx.2 hy.2⟩
  mvNeg' {x y} hxy := by
    have swap : ∀ a b : A, mvImp (mvNeg a) (mvNeg b) = mvImp b a := fun a b ↦ by
      rw [mvImp_def, mvNeg_neg, mvAdd_comm, ← mvImp_def]
    exact ⟨by rw [swap]; exact hxy.2, by rw [swap]; exact hxy.1⟩

/-- Membership in `F.toCongruence` unfolds to `mvImp x y ∈ F ∧ mvImp y x ∈ F`. -/
lemma mem_toCongruence {F : Filter A} {x y : A} :
    (x, y) ∈ F.toCongruence ↔ mvImp x y ∈ F ∧ mvImp y x ∈ F := Iff.rfl

@[simp] lemma toFilter_toCongruence (F : Filter A) : F.toCongruence.toFilter = F :=
  ext fun x ↦ by
    change mvImp x mvOne ∈ F ∧ mvImp mvOne x ∈ F ↔ x ∈ F
    rw [mvImp_one, one_mvImp, and_iff_right F.mvOne_mem]

end CongruenceAndQuotientCore
end MVAlgebra.Filter

namespace MVCongruence
variable {A : Type*} [MVAlgebra A]

private lemma mem_toFilter_mvImp_iff (c : MVCongruence A) (x y : A) :
    MVAlgebra.mvImp x y ∈ c.toFilter ↔ MVAlgebra.mvSub x y ∈ c.toIdeal := by
  rw [mem_toFilter, mem_iff, mem_toIdeal, mem_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := c.mvNeg' h; rwa [MVAlgebra.mvNeg_mvImp, MVAlgebra.mvNeg_one] at h'
  · have h' := c.mvNeg' h; rwa [MVAlgebra.mvNeg_mvSub, ← MVAlgebra.mvOne_def] at h'

@[simp] lemma toCongruence_toFilter (c : MVCongruence A) : c.toFilter.toCongruence = c :=
  ext fun x y ↦ by
    rw [MVAlgebra.Filter.mem_toCongruence, c.mem_toFilter_mvImp_iff, c.mem_toFilter_mvImp_iff,
      ← MVAlgebra.Ideal.mvDist_mem_iff, ← c.mem_iff_mvDist_mem_toIdeal]

/-- Inclusion-preserving order isomorphism between MV-congruences and MV-filters of `A`. -/
def orderIsoFilter : MVCongruence A ≃o MVAlgebra.Filter A where
  toFun := toFilter; invFun := MVAlgebra.Filter.toCongruence
  left_inv := toCongruence_toFilter; right_inv := MVAlgebra.Filter.toFilter_toCongruence
  map_rel_iff' {c₁ c₂} := by
    change c₁.toFilter ≤ c₂.toFilter ↔ c₁ ≤ c₂
    refine ⟨fun h ⟨x, y⟩ hp ↦ ?_, fun h x hx ↦ h (x := (x, MVAlgebra.mvOne)) hx⟩
    rw [← toCongruence_toFilter c₂, MVAlgebra.Filter.mem_toCongruence]
    rw [← toCongruence_toFilter c₁, MVAlgebra.Filter.mem_toCongruence] at hp; exact ⟨h hp.1, h hp.2⟩

@[simp, grind =] lemma orderIsoFilter_apply (c : MVCongruence A) :
    orderIsoFilter c = c.toFilter := rfl

@[simp, grind =] lemma orderIsoFilter_symm_apply (F : MVAlgebra.Filter A) :
    orderIsoFilter.symm F = F.toCongruence := rfl

end MVCongruence

/-! ### Section 3: Generated Filters and Principal Filters -/

namespace MVAlgebra.Filter
section SpanAndPrincipal
variable {A : Type*} [MVAlgebra A]

/-- MV-filter generated by a subset `S : Set A`. -/
def span (S : Set A) : Filter A := sInf {F : Filter A | S ⊆ F}

lemma span_def (S : Set A) : span S = sInf {F : Filter A | S ⊆ F} := rfl

/-- Every generating subset `S` is contained in `span S`. -/
lemma subset_span (S : Set A) : S ⊆ span S := fun _ hx ↦ mem_sInf.mpr fun _ hF ↦ hF hx

@[simp, grind =] lemma span_le {S : Set A} {F : Filter A} : span S ≤ F ↔ S ⊆ F :=
  ⟨fun h _ hx ↦ h (subset_span S hx), fun h _ hx ↦ mem_sInf.mp hx F h⟩

/-- Galois insertion between `Filter.span` and carrier coercion `SetLike.coe`. -/
def gi : GaloisInsertion (span : Set A → Filter A) SetLike.coe :=
  GaloisInsertion.monotoneIntro (fun _ _ h ↦ h) (fun _ _ h ↦ span_le.mpr (h.trans (subset_span _)))
    subset_span fun F ↦ le_antisymm (span_le.mpr Set.Subset.rfl) (subset_span (F : Set A))

@[simp] lemma span_empty : span (∅ : Set A) = ⊥ := gi.gc.l_bot

@[simp] lemma span_univ : span (Set.univ : Set A) = ⊤ := eq_top_iff.mpr (subset_span Set.univ)

@[simp] lemma span_eq_self (F : Filter A) : span (F : Set A) = F := gi.l_u_eq F

/-- `Filter.span` sends set unions to filter joins. -/
lemma span_union (S T : Set A) : span (S ∪ T) = span S ⊔ span T := gi.gc.l_sup

private lemma foldr_mvMul_append (l₁ l₂ : List A) :
    (l₁ ++ l₂).foldr mvMul mvOne = mvMul (l₁.foldr mvMul mvOne) (l₂.foldr mvMul mvOne) := by
  induction l₁ with | nil => simp [one_mvMul] | cons a l ih => simp [ih, mvMul_assoc]

/-- Constructive finite-product membership characterization of `Filter.span S`. -/
theorem mem_span_iff {S : Set A} {x : A} :
    x ∈ span S ↔ ∃ l : List A, (∀ a ∈ l, a ∈ S) ∧ mvLe (l.foldr mvMul mvOne) x := by
  let G : Filter A := ⟨{z : A | ∃ l : List A, (∀ a ∈ l, a ∈ S) ∧ mvLe (l.foldr mvMul mvOne) z},
    ⟨[], by simp, mvLe_refl mvOne⟩, fun ⟨l₁, hl₁, hx₁⟩ ⟨l₂, hl₂, hx₂⟩ ↦ ⟨l₁ ++ l₂,
      fun a ha ↦ (List.mem_append.mp ha).elim (hl₁ a) (hl₂ a),
      (foldr_mvMul_append l₁ l₂) ▸ mvMul_mono hx₁ hx₂⟩,
    fun hyx ⟨l, hl, hx⟩ ↦ ⟨l, hl, mvLe_trans hx hyx⟩⟩
  have hSG : S ⊆ G :=
    fun a ha ↦ ⟨[a], fun b hb ↦ (List.mem_singleton.mp hb) ▸ ha, by simp [mvLe_refl]⟩
  have hprod : ∀ ys : List A, (∀ a ∈ ys, a ∈ S) → ys.foldr mvMul mvOne ∈ span S := by
    intro ys; induction ys with
    | nil => exact fun _ ↦ (span S).mvOne_mem
    | cons a ys ih =>
      exact fun hys ↦ (span S).mvMul_mem (subset_span S (hys a List.mem_cons_self))
        (ih fun b hb ↦ hys b (List.mem_cons_of_mem a hb))
  exact SetLike.ext_iff.mp
    (le_antisymm (span_le.mpr hSG) fun _ ⟨l, hl, hz⟩ ↦ (span S).mem_of_mvLe hz (hprod l hl)) x

/-- Membership in a directed supremum of MV-filters reduces to membership in a single member. -/
theorem mem_sSup_of_directedOn {s : Set (Filter A)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : A} : x ∈ sSup s ↔ ∃ F ∈ s, x ∈ F := by
  let e : Filter A ≃o Ideal A := negEquivIdeal
  have hdir' : DirectedOn (· ≤ ·) (e '' s) := by
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩; obtain ⟨H, hH, hFH, hGH⟩ := hdir F hF G hG
    exact ⟨e H, ⟨H, hH, rfl⟩, e.monotone hFH, e.monotone hGH⟩
  rw [← mvNeg_mem_negEquivIdeal, negEquivIdeal_map_sSup,
    Ideal.mem_sSup_of_directedOn (hne.image e) hdir']
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact exists_congr fun F ↦ and_congr_right fun _ ↦ mvNeg_mem_negEquivIdeal

/-- Principal MV-filter generated by `a : A`: `{x : A | ∃ n : ℕ, mvLe (mvPow a n) x}`. -/
def principal (a : A) : Filter A :=
  ⟨{x : A | ∃ n : ℕ, mvLe (mvPow a n) x}, ⟨0, mvLe_refl mvOne⟩,
   fun ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, (mvPow_add a m n).symm ▸ mvMul_mono hm hn⟩,
   fun hxy ⟨n, hn⟩ ↦ ⟨n, mvLe_trans hn hxy⟩⟩

lemma principal_def (a : A) :
    (principal a : Set A) = {x : A | ∃ n : ℕ, mvLe (mvPow a n) x} := rfl

@[simp, grind =] theorem mem_principal_iff {a x : A} :
    x ∈ principal a ↔ ∃ n : ℕ, mvLe (mvPow a n) x := Iff.rfl

/-- Every element belongs to the principal filter it generates. -/
theorem mem_principal_self (a : A) : a ∈ principal a := ⟨1, (mvPow_one a).symm ▸ mvLe_refl a⟩

@[simp, grind =] theorem principal_le_iff {a : A} {F : Filter A} : principal a ≤ F ↔ a ∈ F :=
  ⟨fun h ↦ h (mem_principal_self a), fun ha _ ⟨n, hx⟩ ↦ F.mem_of_mvLe hx (F.mvPow_mem ha n)⟩

@[simp] theorem span_singleton (a : A) : span ({a} : Set A) = principal a :=
  le_antisymm (span_le.mpr (Set.singleton_subset_iff.mpr (mem_principal_self a)))
    (principal_le_iff.mpr (subset_span _ (Set.mem_singleton a)))

@[simp] theorem principal_mvOne : principal (mvOne : A) = ⊥ :=
  le_antisymm (principal_le_iff.mpr (mvOne_mem ⊥)) bot_le

@[simp] theorem principal_mvZero : principal (mvZero : A) = ⊤ :=
  eq_top_iff.mpr ((eq_top_iff_mvZero_mem _).mpr (mem_principal_self mvZero)).ge

@[simp] theorem negEquivIdeal_principal (a : A) :
    negEquivIdeal (principal a) = Ideal.principal (mvNeg a) := by
  refine Ideal.ext fun x ↦ ?_; rw [mem_negEquivIdeal, mem_principal_iff, Ideal.mem_principal_iff]
  exact exists_congr fun n ↦ by rw [← mvNeg_mvLe_mvNeg_iff, mvNeg_neg, mvNeg_mvPow]

@[simp] theorem negEquivIdeal_symm_principal (a : A) :
    negEquivIdeal.symm (Ideal.principal a) = principal (mvNeg a) :=
  negEquivIdeal.injective
    (by rw [negEquivIdeal.apply_symm_apply, negEquivIdeal_principal, mvNeg_neg])

/-- Join of principal filters: `principal a ⊔ principal b = principal (mvInf a b)`. -/
theorem principal_sup (a b : A) : principal a ⊔ principal b = principal (mvInf a b) := le_antisymm
  (sup_le (principal_le_iff.mpr ⟨1, (mvPow_one (mvInf a b)).symm ▸ mvInf_le_left a b⟩)
    (principal_le_iff.mpr ⟨1, (mvPow_one (mvInf a b)).symm ▸ mvInf_le_right a b⟩))
  (principal_le_iff.mpr ((principal a ⊔ principal b).mvInf_mem_iff.mpr
    ⟨(@le_sup_left (Filter A) _ _ _) (mem_principal_self a),
     (@le_sup_right (Filter A) _ _ _) (mem_principal_self b)⟩))

/-- Join of principal filters via `mvMul`: `principal a ⊔ principal b = principal (mvMul a b)`. -/
theorem principal_sup_eq_mvMul (a b : A) : principal a ⊔ principal b = principal (mvMul a b) :=
  le_antisymm
    (sup_le (principal_le_iff.mpr ⟨1, (mvPow_one (mvMul a b)).symm ▸ mvMul_le_left a b⟩)
      (principal_le_iff.mpr ⟨1, (mvPow_one (mvMul a b)).symm ▸ mvMul_le_right a b⟩))
    (principal_le_iff.mpr ((principal a ⊔ principal b).mvMul_mem
      ((@le_sup_left (Filter A) _ _ _) (mem_principal_self a))
      ((@le_sup_right (Filter A) _ _ _) (mem_principal_self b))))

/-- Meet of principal filters: `principal a ⊓ principal b = principal (mvSup a b)`. -/
theorem principal_inf (a b : A) : principal a ⊓ principal b = principal (mvSup a b) := by
  apply negEquivIdeal.injective
  rw [map_inf, negEquivIdeal_principal, negEquivIdeal_principal, negEquivIdeal_principal,
    Ideal.principal_inf, mvNeg_mvSup]

/-- Every element of `F ⊔ G` lies above `mvMul u v` for some `u ∈ F` and `v ∈ G`. -/
theorem mem_sup_iff {F G : Filter A} {x : A} :
    x ∈ F ⊔ G ↔ ∃ u ∈ F, ∃ v ∈ G, mvLe (mvMul u v) x := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu, v, hv, hle⟩ ↦ (F ⊔ G).mem_of_mvLe hle
    ((F ⊔ G).mvMul_mem ((@le_sup_left (Filter A) _ _ _) hu)
      ((@le_sup_right (Filter A) _ _ _) hv))⟩
  obtain ⟨l, hl, hxl⟩ := mem_span_iff.mp (by rwa [span_union, span_eq_self, span_eq_self] :
    x ∈ span ((F : Set A) ∪ G))
  suffices ∀ ys : List A, (∀ a ∈ ys, a ∈ (F : Set A) ∪ G) →
      ∃ u ∈ F, ∃ v ∈ G, ys.foldr mvMul mvOne = mvMul u v by
    obtain ⟨u, hu, v, hv, hprod⟩ := this l hl; exact ⟨u, hu, v, hv, hprod ▸ hxl⟩
  intro ys; induction ys with
  | nil => exact fun _ ↦ ⟨mvOne, F.mvOne_mem, mvOne, G.mvOne_mem, (mvMul_one mvOne).symm⟩
  | cons a ys ih =>
    intro hys; obtain ⟨u, hu, v, hv, heq⟩ := ih fun b hb ↦ hys b (List.mem_cons_of_mem a hb)
    rcases hys a List.mem_cons_self with haF | haG
    · exact ⟨mvMul a u, F.mvMul_mem haF hu, v, hv, by rw [List.foldr_cons, heq, mvMul_assoc]⟩
    · exact ⟨u, hu, mvMul a v, G.mvMul_mem haG hv,
        by rw [List.foldr_cons, heq, ← mvMul_assoc, mvMul_comm a u, mvMul_assoc]⟩

/-- Filter generated by a finite list `l : List A` is principal, generated by
`l.foldr mvInf mvOne`. -/
theorem span_list_eq_principal_foldr_mvInf (l : List A) :
    span {x : A | x ∈ l} = principal (l.foldr mvInf mvOne) := by
  induction l with
  | nil => have he : ({x : A | x ∈ ([] : List A)} : Set A) = ∅ := Set.ext fun _ ↦ by simp
           rw [he, span_empty, List.foldr_nil, principal_mvOne]
  | cons a l ih =>
    have hu : ({x : A | x ∈ a :: l} : Set A) = {a} ∪ {x : A | x ∈ l} := by ext x; simp
    rw [hu, span_union, span_singleton, ih, List.foldr_cons, principal_sup]

/-- Every finitely generated MV-filter is principal, generated by the finite meet of its
generators (sending the empty `Finset` to `mvOne`, hence `⊥`). -/
theorem span_finset_eq_principal_foldr_mvInf (s : Finset A) :
    span (s : Set A) = principal (s.toList.foldr mvInf mvOne) := by
  have hset : (s : Set A) = {x : A | x ∈ s.toList} := by ext x; simp [Finset.mem_toList]
  rw [hset, span_list_eq_principal_foldr_mvInf]

/-- On the empty `Finset`, `s.toList.foldr mvInf mvOne` reduces to `mvOne`. -/
theorem foldr_mvInf_toList_empty : ((∅ : Finset A).toList).foldr mvInf mvOne = mvOne := by simp

end SpanAndPrincipal

/-! ### Section 4: Functorial Filters, Proper/Prime/Maximal Filters, and Separation -/

section FunctorialFilters
variable {A B C : Type*} [MVAlgebra A] [MVAlgebra B] [MVAlgebra C]

/-- Preimage filter `f ⁻¹' G` along an MV-homomorphism `f : MVHom A B`. -/
def comap (f : MVHom A B) (G : Filter B) : Filter A :=
  ⟨f ⁻¹' G, by rw [Set.mem_preimage, f.map_mvOne]; exact G.mvOne_mem,
   fun hx hy ↦ by rw [Set.mem_preimage, f.map_mvMul]; exact G.mvMul_mem hx hy,
   fun hxy hx ↦ G.mem_of_mvLe (f.map_mvLe hxy) hx⟩

@[simp, grind =] lemma mem_comap {f : MVHom A B} {G : Filter B} {x : A} :
    x ∈ G.comap f ↔ f x ∈ G := Iff.rfl

lemma comap_def (f : MVHom A B) (G : Filter B) : (G.comap f : Set A) = f ⁻¹' G := rfl

@[simp] lemma comap_id (F : Filter A) : F.comap (MVHom.id A) = F := rfl

/-- Contravariant functoriality of `Filter.comap`. -/
lemma comap_comp (g : MVHom B C) (f : MVHom A B) (H : Filter C) :
    H.comap (g.comp f) = (H.comap g).comap f := rfl

@[simp] lemma comap_top (f : MVHom A B) : (⊤ : Filter B).comap f = ⊤ := rfl

/-- Preimage preserves binary meets of filters. -/
lemma comap_inf (f : MVHom A B) (G₁ G₂ : Filter B) :
    (G₁ ⊓ G₂).comap f = G₁.comap f ⊓ G₂.comap f := rfl

/-- `negEquivIdeal` commutes with `comap`. -/
theorem negEquivIdeal_comap (f : MVHom A B) (G : Filter B) :
    negEquivIdeal (G.comap f) = (negEquivIdeal G).comap f := Ideal.ext fun x ↦ by
  rw [mem_negEquivIdeal, mem_comap, Ideal.mem_comap, mem_negEquivIdeal, f.map_mvNeg]

/-- Generated image filter `span (f '' F)` along an MV-homomorphism `f : MVHom A B`. -/
def map (f : MVHom A B) (F : Filter A) : Filter B := span (f '' F)

lemma map_def (f : MVHom A B) (F : Filter A) : F.map f = span (f '' F) := rfl

/-- `(Filter.map f, Filter.comap f)` forms a Galois connection. -/
theorem gc_map_comap (f : MVHom A B) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ span_le.trans Set.image_subset_iff

@[simp] lemma map_id (F : Filter A) : F.map (MVHom.id A) = F := by
  rw [map_def, MVHom.coe_id, Set.image_id, span_eq_self]

/-- Covariant functoriality of `Filter.map`. -/
lemma map_comp (g : MVHom B C) (f : MVHom A B) (F : Filter A) :
    F.map (g.comp f) = (F.map f).map g := by
  refine le_antisymm ?_ ?_
  · rw [gc_map_comap, comap_comp]; exact (gc_map_comap f _ _).mp ((gc_map_comap g _ _).mp le_rfl)
  · rw [gc_map_comap, gc_map_comap, ← comap_comp]; exact (gc_map_comap (g.comp f)).le_u_l F

@[simp] lemma map_bot (f : MVHom A B) : (⊥ : Filter A).map f = ⊥ := (gc_map_comap f).l_bot

/-- Membership characterization for `F.map f`: `y ∈ F.map f ↔ ∃ x ∈ F, mvLe (f x) y`. -/
theorem mem_map_iff {f : MVHom A B} {F : Filter A} {y : B} :
    y ∈ F.map f ↔ ∃ x ∈ F, mvLe (f x) y := by
  rw [map_def, mem_span_iff]
  refine ⟨fun ⟨l, hl, hyl⟩ ↦ ?_, fun ⟨x, hxF, hxy⟩ ↦
    ⟨[f x], fun _ ha ↦ (List.mem_singleton.mp ha) ▸ ⟨x, hxF, rfl⟩, by simpa using hxy⟩⟩
  suffices ∀ ys : List B, (∀ b ∈ ys, b ∈ f '' F) → ∃ x ∈ F, ys.foldr mvMul mvOne = f x by
    obtain ⟨x, hxF, hxeq⟩ := this l hl; exact ⟨x, hxF, hxeq ▸ hyl⟩
  intro ys; induction ys with
  | nil => exact fun _ ↦ ⟨mvOne, F.mvOne_mem, f.map_mvOne.symm⟩
  | cons c ys ih =>
    intro hys; obtain ⟨x₁, hx₁, hcx₁⟩ := hys c List.mem_cons_self
    obtain ⟨x₂, hx₂, hx₂eq⟩ := ih fun d hd ↦ hys d (List.mem_cons_of_mem c hd)
    exact ⟨mvMul x₁ x₂, F.mvMul_mem hx₁ hx₂, by rw [List.foldr_cons, ← hcx₁, hx₂eq, f.map_mvMul]⟩

/-- Membership characterization for `F.map f` when `f` is surjective. -/
theorem mem_map_iff_of_surjective {f : MVHom A B} (hf : Function.Surjective f)
    {F : Filter A} {y : B} : y ∈ F.map f ↔ ∃ x ∈ F, f x = y := by
  rw [mem_map_iff]
  refine ⟨fun ⟨x, hxF, hxy⟩ ↦ ?_, fun ⟨x, hxF, hxy⟩ ↦ ⟨x, hxF, hxy ▸ mvLe_refl _⟩⟩
  obtain ⟨z, rfl⟩ := hf y; refine ⟨mvSup z x, F.mvSup_mem_right z hxF, ?_⟩
  rw [f.map_mvSup]; exact mvLe_antisymm (mvSup_le (mvLe_refl _) hxy) (mvLe_mvSup_left _ _)

/-- Cokernel filter `coker f = {x | f x = mvOne}` of an MV-homomorphism `f : MVHom A B`. -/
def coker (f : MVHom A B) : Filter A := (⊥ : Filter B).comap f

lemma coker_def (f : MVHom A B) : coker f = (⊥ : Filter B).comap f := rfl

@[simp, grind =] theorem mem_coker {f : MVHom A B} {x : A} : x ∈ coker f ↔ f x = mvOne := mem_bot

@[simp] lemma coker_id : coker (MVHom.id A) = ⊥ := rfl

@[simp] theorem negEquivIdeal_coker (f : MVHom A B) : negEquivIdeal (coker f) = Ideal.ker f :=
  Ideal.ext fun x ↦ by
    rw [mem_negEquivIdeal, mem_coker, Ideal.mem_ker, f.map_mvNeg]
    exact ⟨fun h ↦ by have h' := congrArg mvNeg h; rwa [mvNeg_neg, mvNeg_one] at h',
      fun h ↦ by rw [h]; rfl⟩

/-- An `MVHom f` is injective if and only if `coker f = ⊥`. -/
theorem coker_eq_bot_iff_injective (f : MVHom A B) : coker f = ⊥ ↔ Function.Injective f := by
  rw [← negEquivIdeal.injective.eq_iff, negEquivIdeal_coker, negEquivIdeal_bot,
    Ideal.ker_eq_bot_iff_injective]

end FunctorialFilters

section ProperPrimeMaximal
variable {A : Type*} [MVAlgebra A]

/-- Properness of an `MVAlgebra.Filter A` (`mvZero ∉ F`). -/
def IsProper (F : Filter A) : Prop := mvZero ∉ F

@[simp, grind =] lemma isProper_iff (F : Filter A) : F.IsProper ↔ mvZero ∉ F := Iff.rfl

theorem isProper_iff_ne_top (F : Filter A) : F.IsProper ↔ F ≠ ⊤ :=
  not_congr F.eq_top_iff_mvZero_mem.symm

/-- `⊤` is never proper. -/
theorem not_isProper_top : ¬ (⊤ : Filter A).IsProper := fun h ↦ h (mem_top mvZero)

theorem isProper_bot_iff_nontrivial : (⊥ : Filter A).IsProper ↔ Nontrivial A := by
  rw [isProper_iff, mem_bot, nontrivial_iff_mvOne_ne_mvZero, ne_comm]

theorem negEquivIdeal_isProper_iff (F : Filter A) : (negEquivIdeal F).IsProper ↔ F.IsProper := by
  rw [Ideal.isProper_iff, mem_negEquivIdeal, mvNeg_one, isProper_iff]

/-- Primality of an `MVAlgebra.Filter A`: `P ≠ ⊤` and `mvSup x y ∈ P → x ∈ P ∨ y ∈ P`. -/
def IsPrime (P : Filter A) : Prop := P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvSup x y ∈ P → x ∈ P ∨ y ∈ P

@[simp, grind =] lemma isPrime_iff (P : Filter A) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvSup x y ∈ P → x ∈ P ∨ y ∈ P := Iff.rfl

/-- Every prime filter is distinct from `⊤`. -/
theorem IsPrime.ne_top {P : Filter A} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- Every prime filter is proper. -/
theorem IsPrime.isProper {P : Filter A} (hP : P.IsPrime) : P.IsProper :=
  P.isProper_iff_ne_top.mpr hP.1

/-- Primality disjunction: `mvSup x y ∈ P → x ∈ P ∨ y ∈ P`. -/
theorem IsPrime.mem_or_mem {P : Filter A} (hP : P.IsPrime) {x y : A} (h : mvSup x y ∈ P) :
    x ∈ P ∨ y ∈ P := hP.2 h

/-- `⊤` is never prime. -/
theorem not_isPrime_top : ¬ (⊤ : Filter A).IsPrime := fun h ↦ h.ne_top rfl

theorem negEquivIdeal_isPrime_iff (P : Filter A) : (negEquivIdeal P).IsPrime ↔ P.IsPrime := by
  rw [Ideal.isPrime_iff, isPrime_iff]
  refine and_congr ?_ ⟨fun hp x y hxy ↦ ?_, fun hp x y hxy ↦ ?_⟩
  · rw [← negEquivIdeal_top]; exact negEquivIdeal.injective.ne_iff
  · have h' := hp (x := mvNeg x) (y := mvNeg y)
      (by rw [mem_negEquivIdeal, mvNeg_mvInf, mvNeg_neg, mvNeg_neg]; exact hxy)
    rwa [mem_negEquivIdeal, mem_negEquivIdeal, mvNeg_neg, mvNeg_neg] at h'
  · rw [mem_negEquivIdeal, mvNeg_mvInf] at hxy; exact hp hxy

/-- Preimage of a prime filter along an `MVHom` is prime. -/
theorem comap_isPrime {B : Type*} [MVAlgebra B] (f : MVHom A B) {P : Filter B} (hP : P.IsPrime) :
    (P.comap f).IsPrime := by
  refine ⟨fun htop ↦ hP.isProper ?_, fun x y hxy ↦ ?_⟩
  · have h0 : mvZero ∈ P.comap f := htop ▸ mem_top mvZero; rwa [mem_comap, f.map_mvZero] at h0
  · rw [mem_comap, f.map_mvSup] at hxy; exact hP.mem_or_mem hxy

/-- Maximality of an `MVAlgebra.Filter A`: `M ≠ ⊤` and `M < G → G = ⊤`. -/
def IsMaximal (M : Filter A) : Prop := M ≠ ⊤ ∧ ∀ ⦃G : Filter A⦄, M < G → G = ⊤

@[simp, grind =] lemma isMaximal_iff (M : Filter A) :
    M.IsMaximal ↔ M ≠ ⊤ ∧ ∀ ⦃G : Filter A⦄, M < G → G = ⊤ := Iff.rfl

/-- Every maximal filter is distinct from `⊤`. -/
theorem IsMaximal.ne_top {M : Filter A} (hM : M.IsMaximal) : M ≠ ⊤ := hM.1

/-- Every maximal filter is proper. -/
theorem IsMaximal.isProper {M : Filter A} (hM : M.IsMaximal) : M.IsProper :=
  M.isProper_iff_ne_top.mpr hM.1

/-- Any filter above a maximal filter `M` equals `M` or `⊤`. -/
theorem IsMaximal.eq_or_eq_top {M : Filter A} (hM : M.IsMaximal) {G : Filter A} (hMG : M ≤ G) :
    G = M ∨ G = ⊤ := (eq_or_lt_of_le hMG).imp Eq.symm (fun h ↦ hM.2 h)

/-- `⊤` is never maximal. -/
theorem not_isMaximal_top : ¬ (⊤ : Filter A).IsMaximal := fun h ↦ h.ne_top rfl

theorem negEquivIdeal_isMaximal_iff (M : Filter A) :
    (negEquivIdeal M).IsMaximal ↔ M.IsMaximal := by
  let e : Filter A ≃o Ideal A := negEquivIdeal; rw [Ideal.isMaximal_iff, isMaximal_iff]
  refine ⟨fun ⟨hne, hmax⟩ ↦ ⟨fun h ↦ hne (h ▸ negEquivIdeal_top), fun G hMG ↦ ?_⟩,
    fun ⟨hne, hmax⟩ ↦ ⟨fun h ↦ hne (e.injective (h.trans negEquivIdeal_top.symm)), fun J hMJ ↦ ?_⟩⟩
  · exact e.injective ((hmax (e.lt_iff_lt.mpr hMG)).trans negEquivIdeal_top.symm)
  · have hlt : M < e.symm J := by
      have h' := e.symm.lt_iff_lt.mpr hMJ; rwa [e.symm_apply_apply] at h'
    rw [← e.apply_symm_apply J, hmax hlt, negEquivIdeal_top]

/-- Every maximal filter is prime. -/
theorem IsMaximal.isPrime {M : Filter A} (hM : M.IsMaximal) : M.IsPrime :=
  (negEquivIdeal_isPrime_iff M).mp ((negEquivIdeal_isMaximal_iff M).mpr hM).isPrime

/-- Every proper filter is contained in a maximal filter. -/
theorem IsProper.exists_le_isMaximal {F : Filter A} (hF : F.IsProper) :
    ∃ M : Filter A, M.IsMaximal ∧ F ≤ M := by
  obtain ⟨K, hK, hFK⟩ := ((negEquivIdeal_isProper_iff F).mpr hF).exists_le_isMaximal
  exact ⟨negEquivIdeal.symm K,
    by rwa [← negEquivIdeal_isMaximal_iff, negEquivIdeal.apply_symm_apply],
    negEquivIdeal.le_iff_le.mp (by rwa [negEquivIdeal.apply_symm_apply])⟩

/-- **Prime Filter Separation**: for `a ∉ F`, there exists a prime filter `P ≥ F` with `a ∉ P`. -/
theorem exists_isPrime_le_and_notMem (F : Filter A) {a : A} (ha : a ∉ F) :
    ∃ P : Filter A, P.IsPrime ∧ F ≤ P ∧ a ∉ P := by
  obtain ⟨Q, _, hFQ, hnaQ⟩ :=
    (negEquivIdeal F).exists_isPrime_le_and_notMem (by rwa [mem_negEquivIdeal, mvNeg_neg])
  exact ⟨negEquivIdeal.symm Q, by rwa [← negEquivIdeal_isPrime_iff, negEquivIdeal.apply_symm_apply],
    negEquivIdeal.le_iff_le.mp (by rwa [negEquivIdeal.apply_symm_apply]),
    by rwa [mem_negEquivIdeal_symm]⟩

/-- Every MV-filter equals the intersection of all prime filters containing it. -/
theorem sInf_isPrime_ge_eq (F : Filter A) : sInf {P : Filter A | P.IsPrime ∧ F ≤ P} = F := by
  refine le_antisymm (fun x hx ↦ ?_) (le_sInf fun _ hP ↦ hP.2)
  by_contra hxF; obtain ⟨P, hP, hFP, hxP⟩ := F.exists_isPrime_le_and_notMem hxF
  exact hxP (mem_sInf.mp hx P ⟨hP, hFP⟩)

/-- The intersection of all prime filters of `A` is `⊥ = {mvOne}`. -/
theorem sInf_isPrime_eq_bot : sInf {P : Filter A | P.IsPrime} = (⊥ : Filter A) := by
  simpa using sInf_isPrime_ge_eq (⊥ : Filter A)

end ProperPrimeMaximal

/-! ### Section 5: Filter Quotients, Universal Property, and Canonical Ideal-Quotient Equivalence -/

section QuotientConstruction
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]

/-- Quotient carrier `A / F` modulo `F.setoid`. -/
def Quotient (F : Filter A) : Type _ := _root_.Quotient F.setoid

/-- Canonical projection `A → A / F`. -/
def quotientMk (F : Filter A) (x : A) : F.Quotient := _root_.Quotient.mk F.setoid x

lemma quotientMk_def (F : Filter A) (x : A) :
    F.quotientMk x = _root_.Quotient.mk F.setoid x := rfl

/-- The canonical projection `Filter.quotientMk F` is surjective. -/
theorem quotientMk_surjective (F : Filter A) : Function.Surjective F.quotientMk :=
  _root_.Quotient.mk_surjective

/-- Induction principle on `F.Quotient`. -/
@[elab_as_elim] theorem quotient_induction_on {F : Filter A} {motive : F.Quotient → Prop}
    (q : F.Quotient) (h : ∀ x : A, motive (F.quotientMk x)) : motive q :=
  _root_.Quotient.inductionOn q h

@[simp, grind =] theorem quotientMk_eq_iff (F : Filter A) {x y : A} :
    F.quotientMk x = F.quotientMk y ↔ mvImp x y ∈ F ∧ mvImp y x ∈ F :=
  @_root_.Quotient.eq A F.setoid x y

/-- Induced `MVAlgebra` structure on the quotient `F.Quotient`. -/
instance instMVAlgebraQuotient (F : Filter A) : MVAlgebra F.Quotient where
  mvAdd := _root_.Quotient.map₂ (sa := F.setoid) (sb := F.setoid) (sc := F.setoid) mvAdd
    fun _ _ hx _ _ hy ↦ F.toCongruence.mvAdd' hx hy
  mvNeg := _root_.Quotient.map (sa := F.setoid) (sb := F.setoid) mvNeg
    fun _ _ hxy ↦ F.toCongruence.mvNeg' hxy
  mvZero := F.quotientMk mvZero
  mvAdd_assoc q₁ q₂ q₃ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    quotient_induction_on q₃ fun z ↦ congrArg F.quotientMk (mvAdd_assoc x y z)
  mvAdd_comm q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    congrArg F.quotientMk (mvAdd_comm x y)
  mvAdd_zero q := quotient_induction_on q fun x ↦ congrArg F.quotientMk (mvAdd_zero x)
  mvNeg_neg q := quotient_induction_on q fun x ↦ congrArg F.quotientMk (mvNeg_neg x)
  mvAdd_neg_zero q := quotient_induction_on q fun x ↦ congrArg F.quotientMk (mvAdd_neg_zero x)
  lukasiewicz q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    congrArg F.quotientMk (lukasiewicz x y)

section WithFilter
variable (F : Filter A)

/-- Canonical surjective quotient MV-homomorphism `A → F.Quotient`. -/
def quotientMkHom : MVHom A F.Quotient := ⟨F.quotientMk, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[simp, grind =] lemma quotientMkHom_apply (x : A) : F.quotientMkHom x = F.quotientMk x := rfl

/-- The canonical quotient MV-homomorphism `F.quotientMkHom` is surjective. -/
theorem quotientMkHom_surjective : Function.Surjective F.quotientMkHom := F.quotientMk_surjective

@[simp, grind =] lemma quotientMk_mvZero : F.quotientMk mvZero = mvZero := rfl

@[simp, grind =] lemma quotientMk_mvOne : F.quotientMk mvOne = mvOne := rfl

@[simp, grind =] lemma quotientMk_mvNeg (x : A) :
    F.quotientMk (mvNeg x) = mvNeg (F.quotientMk x) := rfl

@[simp, grind =] lemma quotientMk_mvAdd (x y : A) :
    F.quotientMk (mvAdd x y) = mvAdd (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvMul (x y : A) :
    F.quotientMk (mvMul x y) = mvMul (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvSub (x y : A) :
    F.quotientMk (mvSub x y) = mvSub (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvImp (x y : A) :
    F.quotientMk (mvImp x y) = mvImp (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvSup (x y : A) :
    F.quotientMk (mvSup x y) = mvSup (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvInf (x y : A) :
    F.quotientMk (mvInf x y) = mvInf (F.quotientMk x) (F.quotientMk y) := rfl

@[simp, grind =] lemma quotientMk_mvPow (x : A) (n : ℕ) :
    F.quotientMk (mvPow x n) = mvPow (F.quotientMk x) n := F.quotientMkHom.map_mvPow x n

@[simp, grind =] theorem quotientMk_eq_one_iff {x : A} : F.quotientMk x = mvOne ↔ x ∈ F := by
  rw [← F.quotientMk_mvOne, F.quotientMk_eq_iff, mvImp_one, one_mvImp, and_iff_right F.mvOne_mem]

@[simp] theorem coker_quotientMkHom : coker F.quotientMkHom = F :=
  ext fun _ ↦ F.quotientMk_eq_one_iff

@[simp, grind =] theorem quotientMk_mvLe_iff {x y : A} :
    mvLe (F.quotientMk x) (F.quotientMk y) ↔ mvImp x y ∈ F := by
  rw [mvLe_iff_mvImp_eq_one, ← F.quotientMk_mvImp, F.quotientMk_eq_one_iff]

/-- The quotient `F.Quotient` is nontrivial if and only if `F` is proper. -/
theorem nontrivial_quotient_iff_isProper : Nontrivial F.Quotient ↔ F.IsProper := by
  rw [nontrivial_iff_mvOne_ne_mvZero, ← F.quotientMk_mvZero, ne_eq, eq_comm,
    F.quotientMk_eq_one_iff, isProper_iff]

/-- Universal quotient factorization descending `f : MVHom A B` with `F ≤ coker f`. -/
def quotientLift (f : MVHom A B) (hf : F ≤ coker f) : MVHom F.Quotient B where
  toFun := @_root_.Quotient.lift A B F.setoid f fun x y hxy ↦ by
    have h1 : f (mvImp x y) = mvOne := hf hxy.1; have h2 : f (mvImp y x) = mvOne := hf hxy.2
    rw [f.map_mvImp, ← mvLe_iff_mvImp_eq_one] at h1 h2; exact mvLe_antisymm h1 h2
  map_mvZero' := f.map_mvZero
  map_mvNeg' q := quotient_induction_on q fun x ↦ f.map_mvNeg x
  map_mvAdd' q₁ q₂ := quotient_induction_on q₁ fun x ↦ quotient_induction_on q₂ fun y ↦
    f.map_mvAdd x y

@[simp, grind =] lemma quotientLift_quotientMk (f : MVHom A B) (hf : F ≤ coker f) (x : A) :
    F.quotientLift f hf (F.quotientMk x) = f x := rfl

@[simp] lemma quotientLift_comp_quotientMkHom (f : MVHom A B) (hf : F ≤ coker f) :
    (F.quotientLift f hf).comp F.quotientMkHom = f := MVHom.ext fun _ ↦ rfl

/-- Uniqueness of the universal factorization out of `F.Quotient`. -/
theorem quotientLift_unique {f : MVHom A B} (hf : F ≤ coker f) {g : MVHom F.Quotient B}
    (hg : g.comp F.quotientMkHom = f) : g = F.quotientLift f hf := by
  ext q; induction q using quotient_induction_on with | _ x => exact DFunLike.congr_fun hg x

variable (B) in
/-- Universal mapping property of `F.Quotient`: homomorphisms out of `F.Quotient` correspond
bijectively to homomorphisms out of `A` sending `F` to `mvOne`. -/
def quotientLiftEquiv : {f : MVHom A B // F ≤ coker f} ≃ MVHom F.Quotient B :=
  ⟨fun f ↦ F.quotientLift f.val f.property,
   fun g ↦ ⟨g.comp F.quotientMkHom, fun x hx ↦ by
     rw [mem_coker, MVHom.comp_apply, quotientMkHom_apply, F.quotientMk_eq_one_iff.mpr hx,
       g.map_mvOne]⟩,
   fun f ↦ Subtype.ext (F.quotientLift_comp_quotientMkHom f.val f.property),
   fun g ↦ (F.quotientLift_unique _ rfl).symm⟩

@[simp, grind =] lemma quotientLiftEquiv_apply (f : {f : MVHom A B // F ≤ coker f}) :
    F.quotientLiftEquiv B f = F.quotientLift f.val f.property := rfl

@[simp, grind =] lemma coe_quotientLiftEquiv_symm_apply (g : MVHom F.Quotient B) :
    ((F.quotientLiftEquiv B).symm g : MVHom A B) = g.comp F.quotientMkHom := rfl

/-- Canonical MV-algebra isomorphism between `F.Quotient` and `(negEquivIdeal F).Quotient`. -/
def quotientEquivIdealQuotient : MVEquiv F.Quotient (negEquivIdeal F).Quotient :=
  let I := negEquivIdeal F
  let fwd : MVHom F.Quotient I.Quotient := F.quotientLift I.quotientMkHom fun x hx ↦ by
    rw [mem_coker, Ideal.quotientMkHom_apply, ← mvNeg_neg x, I.quotientMk_mvNeg,
      I.quotientMk_eq_zero_iff.mpr (mvNeg_mem_negEquivIdeal.mpr hx), ← mvOne_def]
  let bwd : MVHom I.Quotient F.Quotient := I.quotientLift F.quotientMkHom fun x hx ↦ by
    rw [Ideal.mem_ker, quotientMkHom_apply, ← mvNeg_neg x, F.quotientMk_mvNeg,
      F.quotientMk_eq_one_iff.mpr (mem_negEquivIdeal.mp hx), mvNeg_one]
  { toFun := fwd, invFun := bwd
    left_inv q := by induction q using F.quotient_induction_on with | _ x => rfl
    right_inv q := by induction q using Ideal.quotient_induction_on with | _ x => rfl
    map_mvZero' := fwd.map_mvZero, map_mvNeg' := fwd.map_mvNeg, map_mvAdd' := fwd.map_mvAdd }

@[simp, grind =] lemma quotientEquivIdealQuotient_quotientMk (x : A) :
    F.quotientEquivIdealQuotient (F.quotientMk x) = (negEquivIdeal F).quotientMk x := rfl

@[simp, grind =] lemma quotientEquivIdealQuotient_symm_quotientMk (x : A) :
    F.quotientEquivIdealQuotient.symm ((negEquivIdeal F).quotientMk x) = F.quotientMk x := rfl

end WithFilter
end QuotientConstruction

section PrimeQuotientCharacterizations
variable {A : Type*} [MVAlgebra A]

theorem isPrime_iff_of_mvSup_eq_one (P : Filter A) :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvSup x y = mvOne → x ∈ P ∨ y ∈ P := by
  rw [← negEquivIdeal_isPrime_iff, Ideal.isPrime_iff_of_mvInf_eq_zero]
  refine and_congr ?_ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · rw [← negEquivIdeal_top]; exact negEquivIdeal.injective.ne_iff
  · have h' := h (x := mvNeg x) (y := mvNeg y)
      (by have hn := congrArg mvNeg hxy; rwa [mvNeg_mvSup, mvNeg_one] at hn)
    rwa [mem_negEquivIdeal, mem_negEquivIdeal, mvNeg_neg, mvNeg_neg] at h'
  · rw [mem_negEquivIdeal, mem_negEquivIdeal]
    exact h (by have hn := congrArg mvNeg hxy; rwa [mvNeg_mvInf, ← mvOne_def] at hn)

theorem isPrime_iff_mvImp_mem_or (P : Filter A) :
    P.IsPrime ↔ P.IsProper ∧ ∀ x y : A, mvImp x y ∈ P ∨ mvImp y x ∈ P := by
  rw [← negEquivIdeal_isPrime_iff, Ideal.isPrime_iff_mvSub_mem_or, negEquivIdeal_isProper_iff]
  refine and_congr Iff.rfl (forall₂_congr fun x y ↦ ?_); simp only [mem_negEquivIdeal, mvNeg_mvSub]

/-- The quotient `P.Quotient` is an MV-chain if and only if `P` is a prime filter. -/
theorem isMVChain_quotient_iff_isPrime (P : Filter A) : IsMVChain P.Quotient ↔ P.IsPrime := by
  rw [isMVChain_iff, P.nontrivial_quotient_iff_isProper, P.isPrime_iff_mvImp_mem_or]
  refine and_congr_right fun _ ↦ ⟨fun htot x y ↦ ?_, fun hp q₁ q₂ ↦ ?_⟩
  · simpa only [quotientMk_mvLe_iff] using htot (P.quotientMk x) (P.quotientMk y)
  · induction q₁ using quotient_induction_on with | _ x =>
    induction q₂ using quotient_induction_on with | _ y =>
    simpa only [quotientMk_mvLe_iff] using hp x y

/-- Four-way `List.TFAE` characterization of prime MV-filters. -/
theorem isPrime_tfae (P : Filter A) :
    List.TFAE [P.IsPrime, P ≠ ⊤ ∧ ∀ ⦃x y : A⦄, mvSup x y = mvOne → x ∈ P ∨ y ∈ P,
      P.IsProper ∧ ∀ x y : A, mvImp x y ∈ P ∨ mvImp y x ∈ P, IsMVChain P.Quotient] := by
  tfae_have 1 ↔ 2 := P.isPrime_iff_of_mvSup_eq_one
  tfae_have 1 ↔ 3 := P.isPrime_iff_mvImp_mem_or
  tfae_have 4 ↔ 1 := P.isMVChain_quotient_iff_isPrime; tfae_finish

end PrimeQuotientCharacterizations
end Filter
end MVAlgebra

/-! ### Section 6: Positive and Negative Witnesses on Nontrivial MV-Algebras -/

namespace MVAlgebra.Filter
section Witnesses

/-- Positive witness: `⊥ = {mvOne}` is proper in `Set.Icc (0 : ℤ) 2` (`Ł₃`). -/
theorem isProper_bot_icc_two_int :
    (⊥ : Filter (Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val)).IsProper :=
  isProper_bot_iff_nontrivial.mpr inferInstance

/-- Positive witness: `⊥ = {mvOne}` is prime in `Set.Icc (0 : ℤ) 2` (`Ł₃`). -/
theorem isPrime_bot_icc_two_int :
    (⊥ : Filter (Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val)).IsPrime := by
  rw [isPrime_iff_mvImp_mem_or]; refine ⟨isProper_bot_icc_two_int, fun x y ↦ ?_⟩
  rcases isMVChain_icc_two_int.2 x y with h | h
  · exact Or.inl (mem_bot.mpr (mvLe_iff_mvImp_eq_one.mp h))
  · exact Or.inr (mem_bot.mpr (mvLe_iff_mvImp_eq_one.mp h))

/-- Positive witness: `⊥ = {mvOne}` is maximal in `Set.Icc (0 : ℤ) 2` (`Ł₃`). -/
theorem isMaximal_bot_icc_two_int :
    (⊥ : Filter (Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val)).IsMaximal := by
  rw [← negEquivIdeal_isMaximal_iff, negEquivIdeal_bot, ← isSimple_iff_isMaximal_bot,
    isSimple_iff_isArchimedean_and_isChain]
  exact ⟨isArchimedeanMV_icc_two_int, isMVChain_icc_two_int⟩

/-- Negative witness: the nonzero middle element `1` in `Set.Icc (0 : ℤ) 2` (`Ł₃`) generates
`⊤`. -/
theorem principal_mid_eq_top_icc_two_int :
    principal
        (⟨1, by decide, by decide⟩ : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val) =
      ⊤ := by
  refine (eq_top_iff_mvZero_mem _).mpr ?_
  have hpow :
      mvPow (⟨1, by decide, by decide⟩ : Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤
          g}).val) 2 =
        mvZero := by
    apply Subtype.ext; rw [mvPow_succ, mvPow_one, coe_mvMul_icc, coe_mvZero_icc]; decide
  exact hpow ▸ mvPow_mem (principal _) (mem_principal_self _) 2

/-- Negative witness: `principal 1` in `Set.Icc (0 : ℤ) 2` (`Ł₃`) is NOT proper. -/
theorem not_isProper_principal_mid_icc_two_int :
    ¬ (principal
        (⟨1, by decide, by decide⟩ :
          Set.Icc (0 : ℤ) (⟨2, by decide⟩ : {g : ℤ // 0 ≤ g}).val)).IsProper := by
  rw [principal_mid_eq_top_icc_two_int]; exact not_isProper_top

/-- Positive witness: `⊥ = {true}` is maximal in `Bool` (via `MVAlgebra.ofBooleanAlgebra Bool`). -/
theorem isMaximal_bot_bool :
    @IsMaximal Bool (ofBooleanAlgebra Bool)
      (@Bot.bot (@Filter Bool (ofBooleanAlgebra Bool))
        (@instCompleteLattice Bool (ofBooleanAlgebra Bool)).toBot) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  refine ⟨fun h ↦ ?_, fun G hG ↦ ?_⟩
  · have h0 : (mvZero : Bool) ∈ (⊥ : Filter Bool) := h ▸ mem_top mvZero
    rw [mem_bot, ofBooleanAlgebra_mvZero, mvOne_def, ofBooleanAlgebra_mvNeg,
      ofBooleanAlgebra_mvZero] at h0
    exact absurd h0 (by decide)
  · rw [eq_top_iff_mvZero_mem]
    have hex : ∃ b ∈ G, b ∉ (⊥ : Filter Bool) := by
      by_contra hall; push Not at hall; exact hG.not_ge hall
    obtain ⟨b, hbG, hb1⟩ := hex; rw [mem_bot] at hb1
    cases b with | false => exact hbG | true => exact absurd rfl hb1

/-- Positive witness: `⊥ = {true}` is prime in `Bool` (with `ofBooleanAlgebra Bool`). -/
theorem isPrime_bot_bool :
    @IsPrime Bool (ofBooleanAlgebra Bool)
      (@Bot.bot (@Filter Bool (ofBooleanAlgebra Bool))
        (@instCompleteLattice Bool (ofBooleanAlgebra Bool)).toBot) :=
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  isMaximal_bot_bool.isPrime

/-- Negative witness: `principal false = ⊤` in `Bool` (with `ofBooleanAlgebra Bool`) is NOT
proper. -/
theorem not_isProper_principal_false_bool :
    ¬ @IsProper Bool (ofBooleanAlgebra Bool) (@principal Bool (ofBooleanAlgebra Bool) false) := by
  let _ : MVAlgebra Bool := ofBooleanAlgebra Bool
  have hf : (false : Bool) = mvZero := rfl; rw [hf, principal_mvZero]; exact not_isProper_top

/-- Positive witness: `⊥` is a proper filter in `Bool × Bool` (with `ofBooleanAlgebra`). -/
theorem isProper_bot_prod_bool :
    @IsProper (Bool × Bool) (ofBooleanAlgebra (Bool × Bool))
      (@Bot.bot (@Filter (Bool × Bool) (ofBooleanAlgebra (Bool × Bool)))
        (@instCompleteLattice (Bool × Bool) (ofBooleanAlgebra (Bool × Bool))).toBot) :=
  let _ : MVAlgebra (Bool × Bool) := ofBooleanAlgebra (Bool × Bool)
  isProper_bot_iff_nontrivial.mpr inferInstance

/-- Negative witness separating properness from primality: `⊥` is proper in `Bool × Bool`, yet
NOT prime. -/
theorem not_isPrime_bot_prod_bool :
    ¬ @IsPrime (Bool × Bool) (ofBooleanAlgebra (Bool × Bool))
      (@Bot.bot (@Filter (Bool × Bool) (ofBooleanAlgebra (Bool × Bool)))
        (@instCompleteLattice (Bool × Bool) (ofBooleanAlgebra (Bool × Bool))).toBot) := by
  let _ : MVAlgebra (Bool × Bool) := ofBooleanAlgebra (Bool × Bool)
  intro hP
  have hsup : mvSup (true, false) (false, true) = mvOne := by
    rw [mvSup_def, ofBooleanAlgebra_mvAdd, ofBooleanAlgebra_mvNeg, ofBooleanAlgebra_mvAdd,
      ofBooleanAlgebra_mvNeg, mvOne_def, ofBooleanAlgebra_mvNeg, ofBooleanAlgebra_mvZero]; decide
  rcases hP.mem_or_mem (hsup ▸ mvOne_mem ⊥) with h1 | h2
  · rw [mem_bot] at h1; exact absurd (congrArg Prod.snd h1) (by decide)
  · rw [mem_bot] at h2; exact absurd (congrArg Prod.fst h2) (by decide)

end Witnesses
end MVAlgebra.Filter
