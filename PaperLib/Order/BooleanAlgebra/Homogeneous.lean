module

public import PaperLib.Order.BooleanAlgebra.FreeProduct
public import PaperLib.SetTheory.Cardinal.IdealSaturation

/-!
# Homogeneous Boolean Algebras

This module defines homogeneous Boolean algebras—Boolean algebras in which every nonzero principal
lower interval `[⊥, a]` (`Set.Iic a`, `a ≠ ⊥`) is order-isomorphic to the ambient algebra—and
establishes their basic structural properties, closure under binary free products and finite free
powers, and homogeneity of the quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$.

## Main declarations

- `BooleanAlgebra.IsHomogeneous`, `BooleanAlgebra.isHomogeneous_def`,
  `BooleanAlgebra.isHomogeneous_iff`, `OrderIso.isHomogeneous_iff`,
  `BooleanAlgebra.IsHomogeneous.orderIsoIic`: the homogeneity typeclass, order-isomorphism
  invariance, and chosen interval isomorphism `Set.Iic a ≃o B`.
- `BooleanAlgebra.isHomogeneous_of_subsingleton`, `BooleanAlgebra.isHomogeneous_bool`,
  `BooleanAlgebra.not_isHomogeneous_prod_bool`, `BooleanAlgebra.IsHomogeneous.isAtomless`,
  `BooleanAlgebra.IsHomogeneous.instIsAtomless`,
  `BooleanAlgebra.IsHomogeneous.orderIsoBool_of_nontrivial_finite`: trivial and finite
  separation witnesses, atomlessness of infinite homogeneous Boolean algebras, and
  characterization of nontrivial finite homogeneous Boolean algebras as `Bool`.
- `BooleanAlgebra.piIicOrderIso`: finite Peirce direct-product splitting
  `Set.Iic (Finset.univ.sup d) ≃o ∀ i : ι, Set.Iic (d i)` for a pairwise disjoint family `d`.
- `BooleanAlgebra.FreeProduct.isHomogeneous`, `BooleanAlgebra.FreeProduct.instIsHomogeneous`,
  `BooleanAlgebra.FreePower.isHomogeneous`, `BooleanAlgebra.FreePower.instIsHomogeneous`:
  closure of homogeneity under binary free products and finite free powers.
- `BooleanAlgebra.finiteIdeal_nat_isProper`, `BooleanAlgebra.nontrivial_pomegaFin`,
  `BooleanAlgebra.isAtomless_pomegaFin`, `BooleanAlgebra.infinite_pomegaFin`,
  `BooleanAlgebra.isHomogeneous_pomegaFin`, `BooleanAlgebra.exists_infinite_isHomogeneous`,
  `BooleanAlgebra.exists_nontrivial_finite_not_isHomogeneous`: nontriviality, atomlessness,
  infiniteness, and homogeneity of $\mathcal{P}(\omega)/\mathrm{fin}$, together with positive and
  negative domain witnesses.

## References

* Mario Jardón Santos, *A note on infinite partitions of free products of Boolean algebras*,
  arXiv:2202.13451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanAlgebra

/-! ### Definition, basic API, and isomorphism invariance -/

section Basic

/-- A Boolean algebra `B` is **homogeneous** if every nonzero principal lower interval `Set.Iic a`
(`a ≠ ⊥`) is order-isomorphic to `B`. -/
class IsHomogeneous (B : Type*) [BooleanAlgebra B] : Prop where
  /-- Every nonzero principal lower interval `Set.Iic a` is order-isomorphic to `B`. -/
  equiv_Iic : ∀ a : B, a ≠ ⊥ → Nonempty (Set.Iic a ≃o B)

/-- Definitional characterization of `BooleanAlgebra.IsHomogeneous`. -/
theorem isHomogeneous_def (B : Type*) [BooleanAlgebra B] :
    IsHomogeneous B ↔ ∀ a : B, a ≠ ⊥ → Nonempty (Set.Iic a ≃o B) :=
  ⟨fun h ↦ h.equiv_Iic, fun h ↦ ⟨h⟩⟩

/-- Equivalence characterization of `BooleanAlgebra.IsHomogeneous`. -/
@[simp, grind =]
theorem isHomogeneous_iff (B : Type*) [BooleanAlgebra B] :
    IsHomogeneous B ↔ ∀ a : B, a ≠ ⊥ → Nonempty (Set.Iic a ≃o B) :=
  ⟨fun h ↦ h.equiv_Iic, fun h ↦ ⟨h⟩⟩

private theorem isHomogeneous_of_orderIso {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) [IsHomogeneous A] : IsHomogeneous B := by
  refine ⟨fun b hb ↦ ?_⟩
  have ha : e.symm b ≠ ⊥ := fun h ↦ hb (e.symm.injective (h.trans (map_bot e.symm).symm))
  exact ⟨((e.symm.Iic b).trans (Classical.choice (IsHomogeneous.equiv_Iic (e.symm b) ha))).trans e⟩

/-- Homogeneity of Boolean algebras is invariant under order isomorphism. -/
theorem _root_.OrderIso.isHomogeneous_iff {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : A ≃o B) : IsHomogeneous A ↔ IsHomogeneous B :=
  ⟨fun _ ↦ isHomogeneous_of_orderIso e, fun _ ↦ isHomogeneous_of_orderIso e.symm⟩

/-- Chosen order isomorphism `Set.Iic a ≃o B` for a nonzero element `a ≠ ⊥` of a homogeneous
Boolean algebra `B`. -/
noncomputable def IsHomogeneous.orderIsoIic {B : Type*} [BooleanAlgebra B] [IsHomogeneous B]
    (a : B) (ha : a ≠ ⊥) : Set.Iic a ≃o B :=
  Classical.choice (IsHomogeneous.equiv_Iic a ha)

/-- Definitional formula for `IsHomogeneous.orderIsoIic`. -/
lemma IsHomogeneous.orderIsoIic_def {B : Type*} [BooleanAlgebra B] [IsHomogeneous B]
    (a : B) (ha : a ≠ ⊥) :
    IsHomogeneous.orderIsoIic a ha = Classical.choice (IsHomogeneous.equiv_Iic a ha) :=
  rfl

end Basic

/-! ### Structural properties and finite witnesses -/

section StructureAndWitnesses

/-- Every subsingleton (trivial) Boolean algebra is vacuously homogeneous. -/
theorem isHomogeneous_of_subsingleton {B : Type*} [BooleanAlgebra B] [Subsingleton B] :
    IsHomogeneous B :=
  ⟨fun a ha ↦ False.elim (ha (Subsingleton.elim a ⊥))⟩

/-- The two-element Boolean algebra `Bool` is homogeneous. -/
theorem isHomogeneous_bool : IsHomogeneous Bool := by
  refine ⟨fun a ha ↦ ?_⟩
  have htop : a = ⊤ := by cases a <;> simp_all [bot_eq_false, top_eq_true]
  subst htop
  exact ⟨{
    toFun := fun x ↦ x.val
    invFun := fun b ↦ ⟨b, OrderTop.le_top b⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    map_rel_iff' := Iff.rfl }⟩

/-- The four-element Boolean algebra `Bool × Bool` is not homogeneous, witnessed by
`(true, false)`. -/
theorem not_isHomogeneous_prod_bool : ¬ IsHomogeneous (Bool × Bool) := by
  intro h
  obtain ⟨e⟩ := IsHomogeneous.equiv_Iic ((true, false) : Bool × Bool) (by decide)
  have hmem : ∀ x : Set.Iic ((true, false) : Bool × Bool),
      x = ⟨(false, false), by decide⟩ ∨ x = ⟨(true, false), by decide⟩ := by
    rintro ⟨⟨b₁, b₂⟩, hb⟩
    cases b₁ <;> cases b₂
    · exact Or.inl rfl
    · exact False.elim (absurd hb (by decide))
    · exact Or.inr rfl
    · exact False.elim (absurd hb (by decide))
  let x₁ := e.symm (false, false)
  let x₂ := e.symm (true, false)
  let x₃ := e.symm (false, true)
  rcases hmem x₁ with h₁ | h₁ <;> rcases hmem x₂ with h₂ | h₂ <;>
    rcases hmem x₃ with h₃ | h₃ <;>
    first
    | exact absurd (e.symm.injective (h₁.trans h₂.symm)) (by decide)
    | exact absurd (e.symm.injective (h₁.trans h₃.symm)) (by decide)
    | exact absurd (e.symm.injective (h₂.trans h₃.symm)) (by decide)

/-- Every infinite homogeneous Boolean algebra is atomless. -/
theorem IsHomogeneous.isAtomless {B : Type*} [BooleanAlgebra B] [Infinite B] [IsHomogeneous B] :
    IsAtomless B := by
  classical
  rw [isAtomless_iff_isEmpty_atom]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_⟩
  let e := IsHomogeneous.orderIsoIic a ha.ne_bot
  have hinf : Infinite (Set.Iic a) := (Equiv.infinite_iff e.toEquiv).mpr inferInstance
  let f : Set.Iic a → Bool := fun x ↦ decide (x.val = a)
  have hfinj : Function.Injective f := fun x y hxy ↦ by
    rcases ha.le_iff.mp x.property with hx | hx <;> rcases ha.le_iff.mp y.property with hy | hy
    · exact Subtype.ext (hx.trans hy.symm)
    · have hfx : f x = false := decide_eq_false fun h ↦ ha.ne_bot (h.symm.trans hx)
      have hfy : f y = true := decide_eq_true hy
      exact False.elim (Bool.false_ne_true (hfx.symm.trans (hxy.trans hfy)))
    · have hfx : f x = true := decide_eq_true hx
      have hfy : f y = false := decide_eq_false fun h ↦ ha.ne_bot (h.symm.trans hy)
      exact False.elim (Bool.false_ne_true (hfy.symm.trans (hxy.symm.trans hfx)))
    · exact Subtype.ext (hx.trans hy.symm)
  have hfin : Finite (Set.Iic a) := Finite.of_injective f hfinj
  exact not_finite (Set.Iic a)

/-- Every infinite homogeneous Boolean algebra is atomless. -/
instance IsHomogeneous.instIsAtomless {B : Type*} [BooleanAlgebra B] [Infinite B]
    [IsHomogeneous B] : IsAtomless B :=
  IsHomogeneous.isAtomless

/-- Every nontrivial finite homogeneous Boolean algebra is order-isomorphic to `Bool`. -/
theorem IsHomogeneous.orderIsoBool_of_nontrivial_finite {B : Type*} [BooleanAlgebra B]
    [Nontrivial B] [Finite B] [IsHomogeneous B] : Nonempty (B ≃o Bool) := by
  classical
  obtain ⟨a, ha⟩ := IsAtomic.exists_atom (α := B)
  have hsimple : IsSimpleOrder (Set.Iic a) :=
    { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ha.ne_bot (congrArg Subtype.val h).symm⟩
      eq_bot_or_eq_top := fun x ↦ (ha.le_iff.mp x.property).imp Subtype.ext Subtype.ext }
  exact ⟨(IsHomogeneous.orderIsoIic a ha.ne_bot).symm.trans IsSimpleOrder.orderIsoBool⟩

end StructureAndWitnesses

/-! ### General finite Peirce splitting -/

section PeirceSplitting

/-- Finite Peirce direct-product splitting: if `d : ι → M` is pairwise disjoint on a finite
index type `ι`, then the principal lower interval `Set.Iic (Finset.univ.sup d)` is order-isomorphic
to `∀ i : ι, Set.Iic (d i)`. -/
def piIicOrderIso {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j)) :
    Set.Iic (Finset.univ.sup d) ≃o ∀ i : ι, Set.Iic (d i) where
  toFun x i := ⟨x.val ⊓ d i, inf_le_right⟩
  invFun f := ⟨Finset.univ.sup fun i ↦ (f i : M),
    Finset.sup_le fun i _ ↦ (f i).property.trans (Finset.le_sup (Finset.mem_univ i))⟩
  left_inv x := Subtype.ext <| by
    change Finset.univ.sup (fun i ↦ x.val ⊓ d i) = x.val
    rw [← Finset.sup_inf_distrib_left, inf_eq_left.mpr x.property]
  right_inv f := funext fun i ↦ Subtype.ext <| by
    classical
    change (Finset.univ.sup fun j ↦ (f j : M)) ⊓ d i = (f i : M)
    rw [Finset.sup_inf_distrib_right]
    refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) ?_
    · by_cases hij : j = i
      · subst hij; exact inf_le_left
      · exact ((hd hij).mono_left (f j).property).eq_bot.trans_le _root_.bot_le
    · exact (inf_eq_left.mpr (f i).property).symm.trans_le
        (Finset.le_sup (f := fun j ↦ (f j : M) ⊓ d i) (Finset.mem_univ i))
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h i ↦ inf_le_inf_right (d i) h⟩
    calc
      (x : M) = x.val ⊓ Finset.univ.sup d := (inf_eq_left.mpr x.property).symm
      _ = Finset.univ.sup (fun i ↦ x.val ⊓ d i) := Finset.sup_inf_distrib_left ..
      _ ≤ Finset.univ.sup (fun i ↦ y.val ⊓ d i) :=
        Finset.sup_le fun i _ ↦ (show x.val ⊓ d i ≤ y.val ⊓ d i from h i).trans
          (Finset.le_sup (f := fun j ↦ y.val ⊓ d j) (Finset.mem_univ i))
      _ = y.val ⊓ Finset.univ.sup d := (Finset.sup_inf_distrib_left ..).symm
      _ = (y : M) := inf_eq_left.mpr y.property

/-- Definitional formula for `BooleanAlgebra.piIicOrderIso`. -/
lemma piIicOrderIso_def {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j)) :
    (piIicOrderIso hd : Set.Iic (Finset.univ.sup d) → ∀ i : ι, Set.Iic (d i)) =
      fun x i ↦ ⟨x.val ⊓ d i, inf_le_right⟩ :=
  rfl

/-- Forward coordinate evaluation of `BooleanAlgebra.piIicOrderIso`. -/
@[grind =]
lemma piIicOrderIso_apply {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j))
    (x : Set.Iic (Finset.univ.sup d)) (i : ι) :
    piIicOrderIso hd x i = ⟨x.val ⊓ d i, inf_le_right⟩ :=
  rfl

/-- Coerced forward coordinate evaluation of `BooleanAlgebra.piIicOrderIso`. -/
@[simp, grind =]
lemma coe_piIicOrderIso_apply {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j))
    (x : Set.Iic (Finset.univ.sup d)) (i : ι) :
    (piIicOrderIso hd x i : M) = x.val ⊓ d i :=
  rfl

/-- Inverse evaluation of `BooleanAlgebra.piIicOrderIso`. -/
@[grind =]
lemma piIicOrderIso_symm_apply {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j)) (f : ∀ i : ι, Set.Iic (d i)) :
    (piIicOrderIso hd).symm f = ⟨Finset.univ.sup fun i ↦ (f i : M),
      Finset.sup_le fun i _ ↦ (f i).property.trans (Finset.le_sup (Finset.mem_univ i))⟩ :=
  rfl

/-- Coerced inverse evaluation of `BooleanAlgebra.piIicOrderIso`. -/
@[simp, grind =]
lemma coe_piIicOrderIso_symm_apply {M ι : Type*} [BooleanAlgebra M] [Fintype ι] {d : ι → M}
    (hd : Pairwise fun i j ↦ Disjoint (d i) (d j)) (f : ∀ i : ι, Set.Iic (d i)) :
    ((piIicOrderIso hd).symm f : M) = Finset.univ.sup fun i ↦ (f i : M) :=
  rfl

end PeirceSplitting

/-! ### Closure under free products and finite free powers -/

section FreeProductClosure

private def orderIsoPiCongrRight {ι : Type*} {α β : ι → Type*}
    [∀ i, LE (α i)] [∀ i, LE (β i)] (e : ∀ i, α i ≃o β i) : (∀ i, α i) ≃o ∀ i, β i where
  toFun f i := e i (f i)
  invFun g i := (e i).symm (g i)
  left_inv f := funext fun i ↦ (e i).symm_apply_apply (f i)
  right_inv g := funext fun i ↦ (e i).apply_symm_apply (g i)
  map_rel_iff' := forall_congr' fun i ↦ (e i).le_iff_le

private def orderIsoProdCongr {α₁ α₂ β₁ β₂ : Type*} [LE α₁] [LE α₂] [LE β₁] [LE β₂]
    (e₁ : α₁ ≃o β₁) (e₂ : α₂ ≃o β₂) : α₁ × α₂ ≃o β₁ × β₂ where
  toFun p := (e₁ p.1, e₂ p.2)
  invFun q := (e₁.symm q.1, e₂.symm q.2)
  left_inv p := Prod.ext (e₁.symm_apply_apply p.1) (e₂.symm_apply_apply p.2)
  right_inv q := Prod.ext (e₁.apply_symm_apply q.1) (e₂.apply_symm_apply q.2)
  map_rel_iff' := and_congr e₁.le_iff_le e₂.le_iff_le

private def orderIsoPiFinSucc (M : Type*) [Preorder M] (n : ℕ) :
    (Fin (n + 1) → M) ≃o M × (Fin n → M) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := Prod.ext rfl (by simp)
  map_rel_iff' {f g} := by
    change (f 0 ≤ g 0 ∧ ∀ i : Fin n, f i.succ ≤ g i.succ) ↔ ∀ i : Fin (n + 1), f i ≤ g i
    rw [Fin.forall_fin_succ]

private noncomputable def piFinSuccEquivSelfOrderIso {M : Type*} [Preorder M]
    (e₂ : M ≃o M × M) : ∀ n : ℕ, (Fin (n + 1) → M) ≃o M
  | 0 => OrderIso.funUnique (Fin 1) M
  | n + 1 =>
    ((orderIsoPiFinSucc M (n + 1)).trans
      (orderIsoProdCongr (OrderIso.refl M) (piFinSuccEquivSelfOrderIso e₂ n))).trans e₂.symm

/-- Binary free products preserve homogeneity: if `A` and `B` are homogeneous Boolean algebras,
then `FreeProduct A B` is homogeneous. -/
theorem FreeProduct.isHomogeneous {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsHomogeneous A] [IsHomogeneous B] : IsHomogeneous (FreeProduct A B) := by
  refine ⟨fun c hc ↦ ?_⟩
  obtain ⟨k, a, b, hne, hdisj, rfl⟩ := FreeProduct.exists_fin_disjoint_left_rect_eq c
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact False.elim (hc (by simp))
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let d : Fin (m + 1) → FreeProduct A B := fun i ↦ FreeProduct.rect (a i) (b i)
    have hd : Pairwise fun i j ↦ Disjoint (d i) (d j) :=
      fun i j hij ↦ FreeProduct.disjoint_rect_iff.mpr (Or.inl (hdisj hij))
    let eRect : ∀ i : Fin (m + 1), Set.Iic (d i) ≃o FreeProduct A B := fun i ↦
      (FreeProduct.restrictRectOrderIso (a i) (b i)).trans
        (FreeProduct.orderIso
          (IsHomogeneous.orderIsoIic (a i) (hne i).1)
          (IsHomogeneous.orderIsoIic (b i) (hne i).2))
    let eProd : Set.Iic (Finset.univ.sup d) ≃o (Fin (m + 1) → FreeProduct A B) :=
      (piIicOrderIso hd).trans (orderIsoPiCongrRight eRect)
    rcases m with _ | r
    · exact ⟨eProd.trans (OrderIso.funUnique (Fin 1) (FreeProduct A B))⟩
    · have h01 : Disjoint (a 0) (a 1) :=
        hdisj fun h ↦ Nat.zero_ne_one (by simpa using congrArg Fin.val h)
      have ha1_le : a 1 ≤ (a 0)ᶜ := le_compl_iff_disjoint_left.mpr h01
      have ha0c : (a 0)ᶜ ≠ ⊥ := fun hbot ↦
        (hne 1).1 (le_bot_iff.mp (ha1_le.trans_eq hbot))
      let x : FreeProduct A B := FreeProduct.inlHom (a 0)
      have hx_left : Set.Iic x ≃o FreeProduct A B :=
        (FreeProduct.restrictLeftOrderIso (a 0)).trans
          (FreeProduct.orderIso (IsHomogeneous.orderIsoIic (a 0) (hne 0).1) (OrderIso.refl B))
      have hx_compl_eq : Set.Iic xᶜ = Set.Iic (FreeProduct.inlHom (B := B) (a 0)ᶜ) :=
        congrArg Set.Iic (map_compl' (FreeProduct.inlHom (A := A) (B := B)) (a 0)).symm
      have hx_right : Set.Iic xᶜ ≃o FreeProduct A B :=
        ((Set.orderIsoOfEq _ _ hx_compl_eq).trans
          (FreeProduct.restrictLeftOrderIso (a 0)ᶜ)).trans
            (FreeProduct.orderIso (IsHomogeneous.orderIsoIic (a 0)ᶜ ha0c) (OrderIso.refl B))
      let e₂ : FreeProduct A B ≃o FreeProduct A B × FreeProduct A B :=
        (splitIicOrderIso x).trans (orderIsoProdCongr hx_left hx_right)
      exact ⟨eProd.trans (piFinSuccEquivSelfOrderIso e₂ (r + 1))⟩

/-- Binary free products preserve homogeneity. -/
instance FreeProduct.instIsHomogeneous {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    [IsHomogeneous A] [IsHomogeneous B] : IsHomogeneous (FreeProduct A B) :=
  FreeProduct.isHomogeneous

/-- Finite free powers preserve homogeneity: if `B` is homogeneous, then `FreePower B n` is
homogeneous for every `n : ℕ`. -/
theorem FreePower.isHomogeneous {B : Type*} [BooleanAlgebra B] [IsHomogeneous B] (n : ℕ) :
    IsHomogeneous (FreePower B n) := by
  induction n with
  | zero => exact (FreePower.zeroOrderIso B).isHomogeneous_iff.mpr isHomogeneous_bool
  | succ k ih =>
    have hprev : IsHomogeneous (FreePower B k) := ih
    exact (FreePower.succOrderIso B k).isHomogeneous_iff.mpr FreeProduct.isHomogeneous

/-- Finite free powers preserve homogeneity. -/
instance FreePower.instIsHomogeneous {B : Type*} [BooleanAlgebra B] [IsHomogeneous B] (n : ℕ) :
    IsHomogeneous (FreePower B n) :=
  FreePower.isHomogeneous n

end FreeProductClosure

/-! ### Homogeneity of $\mathcal{P}(\omega)/\mathrm{fin}$ and domain witnesses -/

section PomegaFin

/-- The Fréchet ideal `Order.Ideal.finiteIdeal ℕ` of finite subsets of `ℕ` is proper. -/
instance finiteIdeal_nat_isProper : (Order.Ideal.finiteIdeal ℕ).IsProper :=
  Order.Ideal.isProper_iff_top_notMem.mpr fun hmem ↦
    Set.infinite_univ ((Order.Ideal.mem_finiteIdeal_iff (⊤ : Set ℕ)).mp hmem)

/-- The quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$ is nontrivial. -/
theorem nontrivial_pomegaFin : Nontrivial (Order.Ideal.finiteIdeal ℕ).BooleanQuotient :=
  inferInstance

private theorem infinite_of_mkBooleanQuotient_ne_bot {S : Set ℕ}
    (hS : (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient S ≠ ⊥) : S.Infinite := fun hfin ↦
  hS ((Order.Ideal.mkBooleanQuotient_eq_bot_iff).mpr
    ((Order.Ideal.mem_finiteIdeal_iff S).mpr hfin))

/-- The quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$ is atomless. -/
theorem isAtomless_pomegaFin : IsAtomless (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨S, rfl⟩ := (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient_surjective a
  have hS_inf : S.Infinite := infinite_of_mkBooleanQuotient_ne_bot ha.ne'
  have hS_sub : Infinite S := hS_inf.to_subtype
  let e : ℕ ≃ S := (Nat.Subtype.orderIsoOfNat S).toEquiv
  let S₀ : Set ℕ := Set.range fun n : ℕ ↦ (e (2 * n) : ℕ)
  let S₁ : Set ℕ := Set.range fun n : ℕ ↦ (e (2 * n + 1) : ℕ)
  have hS₀_sub : S₀ ⊆ S := by rintro _ ⟨n, rfl⟩; exact (e (2 * n)).property
  have hS₁_sub : S₁ ⊆ S := by rintro _ ⟨n, rfl⟩; exact (e (2 * n + 1)).property
  have hS₀_inf : S₀.Infinite := Set.infinite_range_of_injective fun m n h ↦ by
    have heq := e.injective (Subtype.ext h)
    omega
  have hS₁_inf : S₁.Infinite := Set.infinite_range_of_injective fun m n h ↦ by
    have heq := e.injective (Subtype.ext h)
    omega
  have hdisj : Disjoint S₀ S₁ := Set.disjoint_left.mpr fun _ ⟨m, hm⟩ ⟨n, hn⟩ ↦ by
    have heq := e.injective (Subtype.ext (hm.trans hn.symm))
    omega
  let b := (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient S₀
  refine ⟨b, bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_of_le_of_ne ?_ ?_⟩
  · exact hS₀_inf ((Order.Ideal.mem_finiteIdeal_iff S₀).mp
      ((Order.Ideal.mkBooleanQuotient_eq_bot_iff).mp hbot))
  · rw [Order.Ideal.mkBooleanQuotient_le_iff, sdiff_eq_bot_iff.mpr hS₀_sub]
    exact (Order.Ideal.finiteIdeal ℕ).bot_mem
  · intro heq
    have hle : (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient S ≤
        (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient S₀ := heq.ge
    rw [Order.Ideal.mkBooleanQuotient_le_iff, Order.Ideal.mem_finiteIdeal_iff] at hle
    have hsub : S₁ ⊆ S \ S₀ := fun x hx ↦ ⟨hS₁_sub hx, fun hx₀ ↦ hdisj.notMem_of_mem_left hx₀ hx⟩
    exact hS₁_inf (hle.subset hsub)

/-- The quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$ is infinite. -/
theorem infinite_pomegaFin : Infinite (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  have hnontriv : Nontrivial (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := nontrivial_pomegaFin
  have hatomless : IsAtomless (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := isAtomless_pomegaFin
  exact inferInstance

/-- The quotient Boolean algebra $\mathcal{P}(\omega)/\mathrm{fin}$ is homogeneous. -/
theorem isHomogeneous_pomegaFin : IsHomogeneous (Order.Ideal.finiteIdeal ℕ).BooleanQuotient := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨S, rfl⟩ := (Order.Ideal.finiteIdeal ℕ).mkBooleanQuotient_surjective a
  let I := Order.Ideal.finiteIdeal ℕ
  have hS_inf : S.Infinite := infinite_of_mkBooleanQuotient_ne_bot ha
  have hS_sub : Infinite S := hS_inf.to_subtype
  let e : ℕ ≃ S := (Nat.Subtype.orderIsoOfNat S).toEquiv
  let f : ℕ → ℕ := Subtype.val ∘ e
  have hf_inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have hf_range : Set.range f = S := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨e.symm ⟨x, hx⟩, congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rintro ⟨n, rfl⟩
    exact (e n).property
  have hf_sub : ∀ X : Set ℕ, f '' X ⊆ S := fun X _ ⟨n, _, hn⟩ ↦ hn ▸ (e n).property
  let toHom : BoundedLatticeHom (Set ℕ) (Set.Iic (I.mkBooleanQuotient S)) :=
    { toFun := fun X ↦ ⟨I.mkBooleanQuotient (f '' X),
        Order.Ideal.mkBooleanQuotient_le_iff.mpr <| by
          rw [sdiff_eq_bot_iff.mpr (hf_sub X)]
          exact I.bot_mem⟩
      map_sup' := fun X Y ↦ Subtype.ext <| by
        change I.mkBooleanQuotient (f '' (X ∪ Y)) =
          I.mkBooleanQuotient (f '' X) ⊔ I.mkBooleanQuotient (f '' Y)
        rw [Set.image_union, ← map_sup]
      map_inf' := fun X Y ↦ Subtype.ext <| by
        change I.mkBooleanQuotient (f '' (X ∩ Y)) =
          I.mkBooleanQuotient (f '' X) ⊓ I.mkBooleanQuotient (f '' Y)
        rw [Set.image_inter hf_inj, ← map_inf]
      map_top' := Subtype.ext <| by
        change I.mkBooleanQuotient (f '' Set.univ) = I.mkBooleanQuotient S
        rw [Set.image_univ, hf_range]
      map_bot' := Subtype.ext <| by
        change I.mkBooleanQuotient (f '' ∅) = ⊥
        rw [Set.image_empty]
        exact map_bot I.mkBooleanQuotient }
  have toHom_vanish : ∀ X ∈ I, toHom X = ⊥ := fun X hX ↦ Subtype.ext <| by
    change I.mkBooleanQuotient (f '' X) = ⊥
    rw [Order.Ideal.mkBooleanQuotient_eq_bot_iff, Order.Ideal.mem_finiteIdeal_iff]
    exact ((Order.Ideal.mem_finiteIdeal_iff X).mp hX).image f
  let φ : BoundedLatticeHom I.BooleanQuotient (Set.Iic (I.mkBooleanQuotient S)) :=
    I.liftBooleanQuotient toHom toHom_vanish
  let preHom : BoundedLatticeHom (Set ℕ) I.BooleanQuotient :=
    { toFun := fun T ↦ I.mkBooleanQuotient (f ⁻¹' T)
      map_sup' := fun T₁ T₂ ↦ by
        change I.mkBooleanQuotient (f ⁻¹' (T₁ ∪ T₂)) =
          I.mkBooleanQuotient (f ⁻¹' T₁) ⊔ I.mkBooleanQuotient (f ⁻¹' T₂)
        rw [Set.preimage_union, ← map_sup]
      map_inf' := fun T₁ T₂ ↦ by
        change I.mkBooleanQuotient (f ⁻¹' (T₁ ∩ T₂)) =
          I.mkBooleanQuotient (f ⁻¹' T₁) ⊓ I.mkBooleanQuotient (f ⁻¹' T₂)
        rw [Set.preimage_inter, ← map_inf]
      map_top' := by
        change I.mkBooleanQuotient (f ⁻¹' Set.univ) = ⊤
        rw [Set.preimage_univ]
        exact map_top I.mkBooleanQuotient
      map_bot' := by
        change I.mkBooleanQuotient (f ⁻¹' ∅) = ⊥
        rw [Set.preimage_empty]
        exact map_bot I.mkBooleanQuotient }
  have preHom_vanish : ∀ T ∈ I, preHom T = ⊥ := fun T hT ↦ by
    change I.mkBooleanQuotient (f ⁻¹' T) = ⊥
    rw [Order.Ideal.mkBooleanQuotient_eq_bot_iff, Order.Ideal.mem_finiteIdeal_iff]
    exact ((Order.Ideal.mem_finiteIdeal_iff T).mp hT).preimage hf_inj.injOn
  let ψ : BoundedLatticeHom I.BooleanQuotient I.BooleanQuotient :=
    I.liftBooleanQuotient preHom preHom_vanish
  have hleft : ∀ q : I.BooleanQuotient, ψ (φ q).val = q :=
      Order.Ideal.BooleanQuotient.ind fun X ↦ by
    change ψ (I.liftBooleanQuotient toHom toHom_vanish (I.mkBooleanQuotient X)).val =
      I.mkBooleanQuotient X
    rw [Order.Ideal.liftBooleanQuotient_mk]
    change ψ (I.mkBooleanQuotient (f '' X)) = I.mkBooleanQuotient X
    rw [Order.Ideal.liftBooleanQuotient_mk]
    change I.mkBooleanQuotient (f ⁻¹' (f '' X)) = I.mkBooleanQuotient X
    rw [hf_inj.preimage_image]
  have hright : ∀ y : Set.Iic (I.mkBooleanQuotient S), φ (ψ y.val) = y := by
    rintro ⟨q, hq⟩
    induction q using Order.Ideal.BooleanQuotient.ind with | h T =>
    apply Subtype.ext
    change (φ (I.liftBooleanQuotient preHom preHom_vanish (I.mkBooleanQuotient T))).val =
      I.mkBooleanQuotient T
    rw [Order.Ideal.liftBooleanQuotient_mk]
    change (φ (I.mkBooleanQuotient (f ⁻¹' T))).val = I.mkBooleanQuotient T
    rw [Order.Ideal.liftBooleanQuotient_mk]
    change I.mkBooleanQuotient (f '' (f ⁻¹' T)) = I.mkBooleanQuotient T
    rw [Set.image_preimage_eq_inter_range, hf_range]
    rw [map_inf, inf_eq_left.mpr hq]
  exact ⟨{
    toFun := fun y ↦ ψ y.val
    invFun := φ
    left_inv := hright
    right_inv := hleft
    map_rel_iff' := fun {y₁ y₂} ↦
      ⟨fun h ↦ hright y₁ ▸ hright y₂ ▸ OrderHomClass.mono φ h,
        fun h ↦ OrderHomClass.mono ψ h⟩ }⟩

/-- Positive non-vacuity witness: $\mathcal{P}(\omega)/\mathrm{fin}$ is an infinite, atomless,
homogeneous Boolean algebra. -/
theorem exists_infinite_isHomogeneous :
    ∃ (B : Type) (_ : BooleanAlgebra B), Infinite B ∧ IsAtomless B ∧ IsHomogeneous B :=
  ⟨(Order.Ideal.finiteIdeal ℕ).BooleanQuotient, inferInstance,
    infinite_pomegaFin, isAtomless_pomegaFin, isHomogeneous_pomegaFin⟩

/-- Negative witness: `Bool × Bool` is a nontrivial finite Boolean algebra that is not
homogeneous. -/
theorem exists_nontrivial_finite_not_isHomogeneous :
    ∃ (B : Type) (_ : BooleanAlgebra B), Nontrivial B ∧ Finite B ∧ ¬ IsHomogeneous B :=
  ⟨Bool × Bool, inferInstance, inferInstance, inferInstance, not_isHomogeneous_prod_bool⟩

end PomegaFin

end BooleanAlgebra
