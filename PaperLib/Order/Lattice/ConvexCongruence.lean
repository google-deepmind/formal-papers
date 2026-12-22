module

public import PaperLib.Order.Lattice.OrdinalSum
public import PaperLib.Order.Lattice.PrimeCongruence
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Product Congruences, Convex Congruence Classes, and Congruence Pullbacks

This module develops binary and finite direct-product decompositions of lattice congruences and
prime congruence spectra, convex congruence classes together with Grätzer's unique filter–ideal
intersection theorem for nonempty order-convex sublattices, functorial congruence pullbacks along
lattice homomorphisms and glued ordinal sum homomorphisms, and two-valued bounded lattice
homomorphism kernels. It also re-exports `PaperLib.Order.Lattice.OrdinalSum` and
`PaperLib.Order.Lattice.PrimeCongruence`.

## Main declarations

- `LatticeCon.prodCon`, `LatticeCon.restrictProdLeft`, `LatticeCon.restrictProdRight`,
  `LatticeCon.prodOrderIso`, `LatticeCon.prodPrimeSpecEquiv`, `OrdinalSum.primeSpecEquiv`:
  product congruences, coordinate projections, $\mathrm{Con}(L) \times \mathrm{Con}(M) \simeq_o
  \mathrm{Con}(L \times M)$, and prime spectrum decompositions for $L \times M$ and $L \oplus M$.
- `LatticeCon.classSublattice`, `LatticeCon.nonempty_classSublattice`,
  `LatticeCon.ordConnected_classSublattice`, `Sublattice.upPFilter`, `Sublattice.downIdeal`,
  `Sublattice.upPFilter_inter_downIdeal`, `Sublattice.inter_eq_coe_iff`,
  `Sublattice.existsUnique_pfilter_ideal_inter`: nonempty order-convex congruence classes and
  Grätzer's unique filter–ideal representation $C = F \cap I$.
- `LatticeCon.comap`, `OrdinalSum.mapBoundedLatticeHom`,
  `OrdinalSum.comap_mapBoundedLatticeHom_conSum`, `OrdinalSum.ker_mapBoundedLatticeHom`:
  congruence pullbacks and functoriality of `OrdinalSum` on bounded lattice homomorphisms.
- `BoundedLatticeHom.comap_eq_ker_of_range_eq_pair_bot_top`,
  `BoundedLatticeHom.card_quotient_ker_of_range_eq_pair_bot_top`,
  `BoundedLatticeHom.natCard_quotient_ker_of_range_eq_pair_bot_top`,
  `BoundedLatticeHom.isPrime_ker_of_range_eq_pair_bot_top`,
  `BoundedLatticeHom.isCoatom_ker_of_range_eq_pair_bot_top`: pullbacks and prime coatom kernels of
  $\{\bot, \top\}$-valued bounded lattice homomorphisms.
- `Pi.infPrime_iff`, `LatticeCon.piCon`, `LatticeCon.restrictPi`, `LatticeCon.finPiOrderIso`:
  meet-primality in finite dependent products and $\prod_{i < n} \mathrm{Con}(L_i) \simeq_o
  \mathrm{Con}(\prod_{i < n} L_i)$.
-/

@[expose] public section

section ProductAndOrdinalSumPrimeCongruences

namespace LatticeCon

variable {L M : Type*} [Lattice L] [Lattice M]

/-- Product of two lattice congruences `α : LatticeCon L` and `β : LatticeCon M` on `L × M`. -/
def prodCon (α : LatticeCon L) (β : LatticeCon M) : LatticeCon (L × M) where
  r p q := α p.1 q.1 ∧ β p.2 q.2
  iseqv := ⟨fun p ↦ ⟨α.refl p.1, β.refl p.2⟩, fun h ↦ ⟨α.symm h.1, β.symm h.2⟩,
    fun h₁ h₂ ↦ ⟨α.trans h₁.1 h₂.1, β.trans h₁.2 h₂.2⟩⟩
  inf h₁ h₂ := ⟨α.inf h₁.1 h₂.1, β.inf h₁.2 h₂.2⟩
  sup h₁ h₂ := ⟨α.sup h₁.1 h₂.1, β.sup h₁.2 h₂.2⟩

/-- Underlying relation of `LatticeCon.prodCon`. -/
lemma prodCon_def (α : LatticeCon L) (β : LatticeCon M) :
    (prodCon α β : L × M → L × M → Prop) = fun p q ↦ α p.1 q.1 ∧ β p.2 q.2 := rfl

/-- Coordinatewise relation criterion for `LatticeCon.prodCon`. -/
@[simp, grind =]
lemma prodCon_apply (α : LatticeCon L) (β : LatticeCon M) (p q : L × M) :
    prodCon α β p q ↔ α p.1 q.1 ∧ β p.2 q.2 :=
  of_eq (congrFun₂ (prodCon_def α β) p q)

private lemma prod_fst_indep (θ : LatticeCon (L × M)) {a₁ a₂ : L} {b b' : M}
    (h : θ (a₁, b) (a₂, b)) : θ (a₁, b') (a₂, b') := by
  have h1 : θ (a₁, b ⊔ b') (a₂, b ⊔ b') := by
    have hsup := θ.sup h (θ.refl (a₁ ⊓ a₂, b'))
    rwa [Prod.mk_sup_mk, Prod.mk_sup_mk, sup_inf_self, inf_comm a₁ a₂, sup_inf_self] at hsup
  have hinf := θ.inf h1 (θ.refl (a₁ ⊔ a₂, b'))
  rwa [Prod.mk_inf_mk, Prod.mk_inf_mk, inf_sup_self, sup_comm a₁ a₂, inf_sup_self,
    inf_eq_right.mpr le_sup_right] at hinf

private lemma prod_snd_indep (θ : LatticeCon (L × M)) {a a' : L} {b₁ b₂ : M}
    (h : θ (a, b₁) (a, b₂)) : θ (a', b₁) (a', b₂) := by
  have h1 : θ (a ⊔ a', b₁) (a ⊔ a', b₂) := by
    have hsup := θ.sup h (θ.refl (a', b₁ ⊓ b₂))
    rwa [Prod.mk_sup_mk, Prod.mk_sup_mk, sup_inf_self, inf_comm b₁ b₂, sup_inf_self] at hsup
  have hinf := θ.inf h1 (θ.refl (a', b₁ ⊔ b₂))
  rwa [Prod.mk_inf_mk, Prod.mk_inf_mk, inf_eq_right.mpr le_sup_right, inf_sup_self,
    sup_comm b₁ b₂, inf_sup_self] at hinf

/-- First-factor projection of a lattice congruence on `L × M`. -/
def restrictProdLeft (θ : LatticeCon (L × M)) : LatticeCon L where
  r a₁ a₂ := ∀ b : M, θ (a₁, b) (a₂, b)
  iseqv := ⟨fun a b ↦ θ.refl (a, b), fun h b ↦ θ.symm (h b), fun h₁ h₂ b ↦ θ.trans (h₁ b) (h₂ b)⟩
  inf h₁ h₂ b := by simpa [Prod.mk_inf_mk, inf_idem] using θ.inf (h₁ b) (h₂ b)
  sup h₁ h₂ b := by simpa [Prod.mk_sup_mk, sup_idem] using θ.sup (h₁ b) (h₂ b)

/-- Second-factor projection of a lattice congruence on `L × M`. -/
def restrictProdRight (θ : LatticeCon (L × M)) : LatticeCon M where
  r b₁ b₂ := ∀ a : L, θ (a, b₁) (a, b₂)
  iseqv := ⟨fun b a ↦ θ.refl (a, b), fun h a ↦ θ.symm (h a), fun h₁ h₂ a ↦ θ.trans (h₁ a) (h₂ a)⟩
  inf h₁ h₂ a := by simpa [Prod.mk_inf_mk, inf_idem] using θ.inf (h₁ a) (h₂ a)
  sup h₁ h₂ a := by simpa [Prod.mk_sup_mk, sup_idem] using θ.sup (h₁ a) (h₂ a)

/-- Underlying relation of `LatticeCon.restrictProdLeft`. -/
lemma restrictProdLeft_def (θ : LatticeCon (L × M)) :
    (restrictProdLeft θ : L → L → Prop) = fun a₁ a₂ ↦ ∀ b : M, θ (a₁, b) (a₂, b) := rfl

/-- Relation criterion for `LatticeCon.restrictProdLeft`. -/
@[simp, grind =]
lemma restrictProdLeft_apply (θ : LatticeCon (L × M)) (a₁ a₂ : L) :
    restrictProdLeft θ a₁ a₂ ↔ ∀ b : M, θ (a₁, b) (a₂, b) :=
  of_eq (congrFun₂ (restrictProdLeft_def θ) a₁ a₂)

/-- Underlying relation of `LatticeCon.restrictProdRight`. -/
lemma restrictProdRight_def (θ : LatticeCon (L × M)) :
    (restrictProdRight θ : M → M → Prop) = fun b₁ b₂ ↦ ∀ a : L, θ (a, b₁) (a, b₂) := rfl

/-- Relation criterion for `LatticeCon.restrictProdRight`. -/
@[simp, grind =]
lemma restrictProdRight_apply (θ : LatticeCon (L × M)) (b₁ b₂ : M) :
    restrictProdRight θ b₁ b₂ ↔ ∀ a : L, θ (a, b₁) (a, b₂) :=
  of_eq (congrFun₂ (restrictProdRight_def θ) b₁ b₂)

section ProdNonempty

variable [Nonempty L] [Nonempty M]

variable (L M) in
/-- Canonical order isomorphism $\mathrm{Con}(L) \times \mathrm{Con}(M) \simeq_o
\mathrm{Con}(L \times M)$ for nonempty lattices `L` and `M`. -/
def prodOrderIso : LatticeCon L × LatticeCon M ≃o LatticeCon (L × M) where
  toFun p := prodCon p.1 p.2
  invFun θ := (restrictProdLeft θ, restrictProdRight θ)
  left_inv p := by
    obtain ⟨a₀⟩ := ‹Nonempty L›; obtain ⟨b₀⟩ := ‹Nonempty M›
    exact Prod.ext (LatticeCon.ext fun _ _ ↦ ⟨fun h ↦ (h b₀).1, fun h b ↦ ⟨h, p.2.refl b⟩⟩)
      (LatticeCon.ext fun _ _ ↦ ⟨fun h ↦ (h a₀).2, fun h a ↦ ⟨p.1.refl a, h⟩⟩)
  right_inv θ := LatticeCon.ext fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
    refine ⟨fun ⟨h₁, h₂⟩ ↦ θ.trans (h₁ p₂) (h₂ q₁), fun h ↦ ⟨fun b ↦ ?_, fun a ↦ ?_⟩⟩
    · have hinf := θ.inf h (θ.refl (p₁ ⊔ q₁, p₂ ⊓ q₂))
      have h₂1 : p₂ ⊓ (p₂ ⊓ q₂) = p₂ ⊓ q₂ := by rw [← inf_assoc, inf_idem]
      have h₂2 : q₂ ⊓ (p₂ ⊓ q₂) = p₂ ⊓ q₂ := by rw [inf_comm q₂, inf_assoc, inf_idem]
      rw [Prod.mk_inf_mk, Prod.mk_inf_mk, inf_sup_self, sup_comm p₁ q₁, inf_sup_self,
        h₂1, h₂2] at hinf
      exact prod_fst_indep θ hinf
    · have hinf := θ.inf h (θ.refl (p₁ ⊓ q₁, p₂ ⊔ q₂))
      have h₁1 : p₁ ⊓ (p₁ ⊓ q₁) = p₁ ⊓ q₁ := by rw [← inf_assoc, inf_idem]
      have h₁2 : q₁ ⊓ (p₁ ⊓ q₁) = p₁ ⊓ q₁ := by rw [inf_comm q₁, inf_assoc, inf_idem]
      rw [Prod.mk_inf_mk, Prod.mk_inf_mk, h₁1, h₁2, inf_sup_self, sup_comm p₂ q₂,
        inf_sup_self] at hinf
      exact prod_snd_indep θ hinf
  map_rel_iff' {p q} := by
    obtain ⟨a₀⟩ := ‹Nonempty L›; obtain ⟨b₀⟩ := ‹Nonempty M›
    refine ⟨fun h ↦ ⟨fun a₁ a₂ ha ↦ (h (x := (a₁, b₀)) (y := (a₂, b₀)) ⟨ha, p.2.refl b₀⟩).1,
      fun b₁ b₂ hb ↦ (h (x := (a₀, b₁)) (y := (a₀, b₂)) ⟨p.1.refl a₀, hb⟩).2⟩,
      fun ⟨h₁, h₂⟩ _ _ ⟨hx, hy⟩ ↦ ⟨h₁ hx, h₂ hy⟩⟩

/-- Underlying function of `LatticeCon.prodOrderIso` as `LatticeCon.prodCon`. -/
lemma prodOrderIso_def :
    (prodOrderIso L M : LatticeCon L × LatticeCon M → LatticeCon (L × M)) =
      fun p ↦ prodCon p.1 p.2 := rfl

/-- Forward evaluation of `LatticeCon.prodOrderIso` as `LatticeCon.prodCon`. -/
@[simp, grind =]
lemma prodOrderIso_apply (p : LatticeCon L × LatticeCon M) :
    prodOrderIso L M p = prodCon p.1 p.2 :=
  congrFun (prodOrderIso_def (L := L) (M := M)) p

/-- Inverse evaluation of `LatticeCon.prodOrderIso` via coordinate projections. -/
@[simp, grind =]
lemma prodOrderIso_symm_apply (θ : LatticeCon (L × M)) :
    (prodOrderIso L M).symm θ = (restrictProdLeft θ, restrictProdRight θ) := rfl

variable (L M) in
/-- Canonical bijection decomposing `LatticeCon.PrimeSpec` of `L × M` as a disjoint sum for
nonempty lattices `L` and `M`. -/
noncomputable def prodPrimeSpecEquiv : PrimeSpec L ⊕ PrimeSpec M ≃ PrimeSpec (L × M) :=
  (prodOrderIso L M).infPrimeSumEquiv

/-- Definitional equality expressing `LatticeCon.prodPrimeSpecEquiv` via
`OrderIso.infPrimeSumEquiv`. -/
lemma prodPrimeSpecEquiv_def :
    prodPrimeSpecEquiv L M = (prodOrderIso L M).infPrimeSumEquiv := rfl

/-- Evaluation of `LatticeCon.prodPrimeSpecEquiv` on `Sum.inl`. -/
@[simp, grind =]
lemma prodPrimeSpecEquiv_apply_inl (α : PrimeSpec L) :
    (prodPrimeSpecEquiv L M (Sum.inl α)).val = prodCon α.val ⊤ := by
        rw [prodPrimeSpecEquiv_def]; rfl

/-- Evaluation of `LatticeCon.prodPrimeSpecEquiv` on `Sum.inr`. -/
@[simp, grind =]
lemma prodPrimeSpecEquiv_apply_inr (β : PrimeSpec M) :
    (prodPrimeSpecEquiv L M (Sum.inr β)).val = prodCon ⊤ β.val := by
        rw [prodPrimeSpecEquiv_def]; rfl

/-- Inverse evaluation of `LatticeCon.prodPrimeSpecEquiv` on left-factor prime congruences. -/
@[simp, grind =]
lemma prodPrimeSpecEquiv_symm_apply_inl (α : PrimeSpec L)
    (h : (prodCon α.val (⊤ : LatticeCon M)).IsPrime) :
    (prodPrimeSpecEquiv L M).symm ⟨prodCon α.val ⊤, h⟩ = Sum.inl α :=
  (prodPrimeSpecEquiv L M).symm_apply_apply (Sum.inl α)

/-- Inverse evaluation of `LatticeCon.prodPrimeSpecEquiv` on right-factor prime congruences. -/
@[simp, grind =]
lemma prodPrimeSpecEquiv_symm_apply_inr (β : PrimeSpec M)
    (h : (prodCon (⊤ : LatticeCon L) β.val).IsPrime) :
    (prodPrimeSpecEquiv L M).symm ⟨prodCon ⊤ β.val, h⟩ = Sum.inr β :=
  (prodPrimeSpecEquiv L M).symm_apply_apply (Sum.inr β)

end ProdNonempty

end LatticeCon

namespace OrdinalSum

section PrimeSpec

variable {L M : Type*} [Lattice L] [OrderTop L] [Lattice M] [OrderBot M]

variable (L M) in
/-- Canonical bijection decomposing `LatticeCon.PrimeSpec` of `OrdinalSum L M` via
`OrdinalSum.conOrderIso`. -/
noncomputable def primeSpecEquiv :
    LatticeCon.PrimeSpec L ⊕ LatticeCon.PrimeSpec M ≃ LatticeCon.PrimeSpec (OrdinalSum L M) :=
  (conOrderIso L M).infPrimeSumEquiv

variable (L M) in
/-- Definitional equality expressing `OrdinalSum.primeSpecEquiv` via
`OrderIso.infPrimeSumEquiv`. -/
lemma primeSpecEquiv_def : primeSpecEquiv L M = (conOrderIso L M).infPrimeSumEquiv := rfl

/-- Evaluation of `OrdinalSum.primeSpecEquiv` on `Sum.inl`. -/
@[simp, grind =]
lemma primeSpecEquiv_apply_inl (α : LatticeCon.PrimeSpec L) :
    (primeSpecEquiv L M (Sum.inl α)).val = conSum α.val ⊤ := by rw [primeSpecEquiv_def]; rfl

/-- Evaluation of `OrdinalSum.primeSpecEquiv` on `Sum.inr`. -/
@[simp, grind =]
lemma primeSpecEquiv_apply_inr (β : LatticeCon.PrimeSpec M) :
    (primeSpecEquiv L M (Sum.inr β)).val = conSum ⊤ β.val := by rw [primeSpecEquiv_def]; rfl

/-- Inverse evaluation of `OrdinalSum.primeSpecEquiv` on lower-summand prime congruences. -/
@[simp, grind =]
lemma primeSpecEquiv_symm_apply_inl (α : LatticeCon.PrimeSpec L)
    (h : (conSum α.val (⊤ : LatticeCon M)).IsPrime) :
    (primeSpecEquiv L M).symm ⟨conSum α.val ⊤, h⟩ = Sum.inl α :=
  (primeSpecEquiv L M).symm_apply_apply (Sum.inl α)

/-- Inverse evaluation of `OrdinalSum.primeSpecEquiv` on upper-summand prime congruences. -/
@[simp, grind =]
lemma primeSpecEquiv_symm_apply_inr (β : LatticeCon.PrimeSpec M)
    (h : (conSum (⊤ : LatticeCon L) β.val).IsPrime) :
    (primeSpecEquiv L M).symm ⟨conSum ⊤ β.val, h⟩ = Sum.inr β :=
  (primeSpecEquiv L M).symm_apply_apply (Sum.inr β)

end PrimeSpec

end OrdinalSum

end ProductAndOrdinalSumPrimeCongruences

section ConvexCongruenceClasses

namespace LatticeCon

variable {L : Type*} [Lattice L]

/-- Equivalence class $\{y \in L \mid c(x, y)\}$ of `x : L` under `c : LatticeCon L` bundled as a
`Sublattice`. -/
def classSublattice (c : LatticeCon L) (x : L) : Sublattice L where
  carrier := {y : L | c x y}
  supClosed' _ hy _ hz := by simpa using c.sup hy hz
  infClosed' _ hy _ hz := by simpa using c.inf hy hz

/-- Carrier set of `LatticeCon.classSublattice`. -/
lemma coe_classSublattice (c : LatticeCon L) (x : L) :
    (c.classSublattice x : Set L) = {y : L | c x y} := rfl

/-- Membership in `LatticeCon.classSublattice` holds if and only if the elements are related by the
congruence. -/
@[simp, grind =]
theorem mem_classSublattice_iff (c : LatticeCon L) (x y : L) :
    y ∈ c.classSublattice x ↔ c x y :=
  Iff.rfl

/-- Every congruence class `LatticeCon.classSublattice` is nonempty. -/
theorem nonempty_classSublattice (c : LatticeCon L) (x : L) :
    (c.classSublattice x : Set L).Nonempty := ⟨x, c.refl x⟩

/-- Every congruence class `LatticeCon.classSublattice` is order-convex (`Set.OrdConnected`). -/
theorem ordConnected_classSublattice (c : LatticeCon L) (x : L) :
    (c.classSublattice x : Set L).OrdConnected := by
  refine ⟨fun a ha b hb z ⟨haz, hzb⟩ ↦ ?_⟩
  rw [SetLike.mem_coe, mem_classSublattice_iff] at ha hb ⊢
  have h1 : c (a ⊔ z) (b ⊔ z) := c.sup (c.trans (c.symm ha) hb) (c.refl z)
  rw [sup_eq_right.mpr haz, sup_eq_left.mpr hzb] at h1
  exact c.trans hb (c.symm h1)

end LatticeCon

namespace Sublattice

variable {L : Type*} [Lattice L]

/-- Upward closure $\{x \in L \mid \exists a \in C,\; a \le x\}$ of a nonempty `Sublattice` as an
`Order.PFilter`. -/
def upPFilter (C : Sublattice L) (hne : (C : Set L).Nonempty) : Order.PFilter L where
  dual :=
    { carrier := {x : Lᵒᵈ | ∃ a ∈ C, a ≤ OrderDual.ofDual x}
      lower' := fun {x y} (hxy : OrderDual.ofDual x ≤ OrderDual.ofDual y) ⟨a, ha, hax⟩ ↦
        ⟨a, ha, hax.trans hxy⟩
      nonempty' := ⟨OrderDual.toDual hne.some, hne.some, hne.some_mem, le_rfl⟩
      directed' := fun _ ⟨a₁, ha₁, h₁⟩ _ ⟨a₂, ha₂, h₂⟩ ↦
        ⟨OrderDual.toDual (a₁ ⊓ a₂), ⟨a₁ ⊓ a₂, C.inf_mem ha₁ ha₂, le_rfl⟩,
          inf_le_left.trans h₁, inf_le_right.trans h₂⟩ }

/-- Carrier set of `Sublattice.upPFilter` as `{x : L | ∃ a ∈ C, a ≤ x}`. -/
lemma upPFilter_def (C : Sublattice L) (hne : (C : Set L).Nonempty) :
    (C.upPFilter hne : Set L) = {x : L | ∃ a ∈ C, a ≤ x} := rfl

/-- Membership in `Sublattice.upPFilter C hne` holds if and only if `x` lies above some element of
`C`. -/
@[simp, grind =]
lemma mem_upPFilter_iff (C : Sublattice L) (hne : (C : Set L).Nonempty) (x : L) :
    x ∈ C.upPFilter hne ↔ ∃ a ∈ C, a ≤ x :=
  Set.ext_iff.mp (upPFilter_def C hne) x

/-- Downward closure $\{x \in L \mid \exists b \in C,\; x \le b\}$ of a nonempty `Sublattice` as an
`Order.Ideal`. -/
def downIdeal (C : Sublattice L) (hne : (C : Set L).Nonempty) : Order.Ideal L where
  carrier := {x : L | ∃ b ∈ C, x ≤ b}
  lower' := fun {_ _} hxy ⟨b, hb, hyb⟩ ↦ ⟨b, hb, hxy.trans hyb⟩
  nonempty' := ⟨hne.some, hne.some, hne.some_mem, le_rfl⟩
  directed' := fun _ ⟨b₁, hb₁, h₁⟩ _ ⟨b₂, hb₂, h₂⟩ ↦
    ⟨b₁ ⊔ b₂, ⟨b₁ ⊔ b₂, C.sup_mem hb₁ hb₂, le_rfl⟩,
      h₁.trans le_sup_left, h₂.trans le_sup_right⟩

/-- Carrier set of `Sublattice.downIdeal` as `{x : L | ∃ b ∈ C, x ≤ b}`. -/
lemma downIdeal_def (C : Sublattice L) (hne : (C : Set L).Nonempty) :
    (C.downIdeal hne : Set L) = {x : L | ∃ b ∈ C, x ≤ b} := rfl

/-- Membership in `Sublattice.downIdeal C hne` holds if and only if `x` lies below some element of
`C`. -/
@[simp, grind =]
lemma mem_downIdeal_iff (C : Sublattice L) (hne : (C : Set L).Nonempty) (x : L) :
    x ∈ C.downIdeal hne ↔ ∃ b ∈ C, x ≤ b :=
  Set.ext_iff.mp (downIdeal_def C hne) x

/-- Every nonempty order-convex sublattice `C` of a lattice `L` equals the intersection of its
upward closure filter `C.upPFilter hne` and downward closure ideal `C.downIdeal hne`. -/
theorem upPFilter_inter_downIdeal (C : Sublattice L) (hne : (C : Set L).Nonempty)
    (hconv : (C : Set L).OrdConnected) :
    ((C.upPFilter hne : Set L) ∩ (C.downIdeal hne : Set L)) = (C : Set L) := by
  ext x
  simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_upPFilter_iff, mem_downIdeal_iff]
  exact ⟨fun ⟨⟨a, ha, hax⟩, ⟨b, hb, hxb⟩⟩ ↦ hconv.out (C.inf_mem ha hb) (C.sup_mem ha hb)
    ⟨inf_le_left.trans hax, hxb.trans le_sup_right⟩,
    fun hx ↦ ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩⟩

/-- For a nonempty order-convex sublattice `C` of a lattice `L`, an `Order.PFilter` `F` and an
`Order.Ideal` `I` satisfy `(F : Set L) ∩ (I : Set L) = C` if and only if `F = C.upPFilter hne` and
`I = C.downIdeal hne`. -/
theorem inter_eq_coe_iff (C : Sublattice L) (hne : (C : Set L).Nonempty)
    (hconv : (C : Set L).OrdConnected) (F : Order.PFilter L) (I : Order.Ideal L) :
    ((F : Set L) ∩ (I : Set L)) = (C : Set L) ↔ F = C.upPFilter hne ∧ I = C.downIdeal hne := by
  constructor
  · intro hFI
    let c₀ : L := hne.some
    have hmem : ∀ z : L, z ∈ C ↔ z ∈ F ∧ z ∈ I := fun z ↦ by
      simpa [Set.mem_inter_iff] using (Set.ext_iff.mp hFI z).symm
    have hc₀' : c₀ ∈ F ∧ c₀ ∈ I := (hmem c₀).mp hne.some_mem
    refine ⟨SetLike.ext fun x ↦ ?_, SetLike.ext fun x ↦ ?_⟩
    · rw [mem_upPFilter_iff]
      exact ⟨fun hx ↦ ⟨x ⊓ c₀, (hmem (x ⊓ c₀)).mpr ⟨Order.PFilter.inf_mem hx hc₀'.1,
          I.lower inf_le_right hc₀'.2⟩, inf_le_left⟩,
        fun ⟨a, ha, hax⟩ ↦ Order.PFilter.mem_of_le hax ((hmem a).mp ha).1⟩
    · rw [mem_downIdeal_iff]
      exact ⟨fun hx ↦ ⟨x ⊔ c₀, (hmem (x ⊔ c₀)).mpr ⟨Order.PFilter.mem_of_le le_sup_right hc₀'.1,
          Order.Ideal.sup_mem hx hc₀'.2⟩, le_sup_left⟩,
        fun ⟨b, hb, hxb⟩ ↦ I.lower hxb ((hmem b).mp hb).2⟩
  · rintro ⟨rfl, rfl⟩
    exact C.upPFilter_inter_downIdeal hne hconv

/-- Grätzer's theorem: every nonempty order-convex sublattice of a lattice `L` admits a unique
representation as the intersection of an `Order.PFilter` and an `Order.Ideal`. -/
theorem existsUnique_pfilter_ideal_inter (C : Sublattice L) (hne : (C : Set L).Nonempty)
    (hconv : (C : Set L).OrdConnected) :
    ∃! p : Order.PFilter L × Order.Ideal L, ((p.1 : Set L) ∩ (p.2 : Set L)) = (C : Set L) :=
  ⟨(C.upPFilter hne, C.downIdeal hne), C.upPFilter_inter_downIdeal hne hconv,
    fun ⟨_, _⟩ hp ↦ Prod.ext_iff.mpr ((C.inter_eq_coe_iff hne hconv _ _).mp hp)⟩

end Sublattice

end ConvexCongruenceClasses

section ComapAndOrdinalSumMap

namespace LatticeCon

section ComapHomClass

variable {L M F : Type*} [Lattice L] [Lattice M] [FunLike F L M] [LatticeHomClass F L M]

/-- Pullback of a lattice congruence along any `LatticeHomClass` morphism. -/
def comap (f : F) (ψ : LatticeCon M) : LatticeCon L where
  r x y := ψ (f x) (f y)
  iseqv := ⟨fun x ↦ ψ.refl (f x), fun h ↦ ψ.symm h, fun h₁ h₂ ↦ ψ.trans h₁ h₂⟩
  inf h₁ h₂ := by rw [map_inf f, map_inf f]; exact ψ.inf h₁ h₂
  sup h₁ h₂ := by rw [map_sup f, map_sup f]; exact ψ.sup h₁ h₂

/-- Underlying relation of `LatticeCon.comap`. -/
lemma comap_def (f : F) (ψ : LatticeCon M) :
    (comap f ψ : L → L → Prop) = fun x y ↦ ψ (f x) (f y) := rfl

/-- Two elements are related by `LatticeCon.comap` along a lattice homomorphism if and only if
their images are related by the target congruence. -/
@[simp, grind =]
theorem comap_apply (f : F) (ψ : LatticeCon M) (x y : L) :
    comap f ψ x y ↔ ψ (f x) (f y) :=
  of_eq (congrFun₂ (comap_def f ψ) x y)

/-- Pulling back the bottom congruence `⊥` recovers `LatticeCon.ker`. -/
@[simp, grind =]
theorem comap_bot_eq_ker (f : F) : comap f ⊥ = LatticeCon.ker f := rfl

end ComapHomClass

/-- Pulling back a lattice congruence along `LatticeHom.id` leaves it unchanged. -/
@[simp, grind =]
lemma comap_id {L : Type*} [Lattice L] (ψ : LatticeCon L) : comap (LatticeHom.id L) ψ = ψ :=
  LatticeCon.ext fun _ _ ↦ Iff.rfl

/-- Congruence pullback `LatticeCon.comap` is contravariantly functorial under composition. -/
lemma comap_comp {L M N : Type*} [Lattice L] [Lattice M] [Lattice N] (g : LatticeHom M N)
    (f : LatticeHom L M) (ψ : LatticeCon N) : comap (g.comp f) ψ = comap f (comap g ψ) :=
  LatticeCon.ext fun _ _ ↦ Iff.rfl

end LatticeCon

namespace OrdinalSum

section MapBoundedHom

variable {L M L' M' : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]
  [Lattice L'] [BoundedOrder L'] [Lattice M'] [BoundedOrder M']

/-- Functorial action of `OrdinalSum` on a pair of `BoundedLatticeHom` maps, sending
`OrdinalSum.inl a` to `OrdinalSum.inl (f a)` and `OrdinalSum.inr b` to `OrdinalSum.inr (g b)`. -/
def mapBoundedLatticeHom (f : BoundedLatticeHom L L') (g : BoundedLatticeHom M M') :
    BoundedLatticeHom (OrdinalSum L M) (OrdinalSum L' M') where
  toFun := Quotient.lift (fun x ↦ match x with | Sum.inl a => inl (f a) | Sum.inr b => inr (g b))
    (by
      rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg (fun a ↦ inl (f a)) h
      · dsimp only; rw [h.1, h.2, map_top, map_bot, inl_top_eq_inr_bot]
      · dsimp only; rw [h.1, h.2, map_bot, map_top, inl_top_eq_inr_bot]
      · exact congrArg (fun b ↦ inr (g b)) h)
  map_sup' z w := by
    rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    exacts [(congrArg inl (map_sup f a₁ a₂)).trans (inl_sup_inl (f a₁) (f a₂)),
      inl_sup_inr (f a₁) (g b₂), inr_sup_inl (g b₁) (f a₂),
      (congrArg inr (map_sup g b₁ b₂)).trans (inr_sup_inr (g b₁) (g b₂))]
  map_inf' z w := by
    rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
      rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩
    exacts [(congrArg inl (map_inf f a₁ a₂)).trans (inl_inf_inl (f a₁) (f a₂)),
      inl_inf_inr (f a₁) (g b₂), inr_inf_inl (g b₁) (f a₂),
      (congrArg inr (map_inf g b₁ b₂)).trans (inr_inf_inr (g b₁) (g b₂))]
  map_top' := congrArg inr (map_top g)
  map_bot' := congrArg inl (map_bot f)

/-- Definitional unfolding of `OrdinalSum.mapBoundedLatticeHom` via `Quotient.liftOn`. -/
lemma mapBoundedLatticeHom_def (f : BoundedLatticeHom L L') (g : BoundedLatticeHom M M')
    (z : OrdinalSum L M) :
    mapBoundedLatticeHom f g z =
      Quotient.liftOn z (fun x ↦ match x with | Sum.inl a => inl (f a) | Sum.inr b => inr (g b))
        (by
          rintro (a₁ | b₁) (a₂ | b₂) h
          · exact congrArg (fun a ↦ inl (f a)) h
          · dsimp only; rw [h.1, h.2, map_top, map_bot, inl_top_eq_inr_bot]
          · dsimp only; rw [h.1, h.2, map_bot, map_top, inl_top_eq_inr_bot]
          · exact congrArg (fun b ↦ inr (g b)) h) := rfl

/-- Evaluation of `OrdinalSum.mapBoundedLatticeHom` on `OrdinalSum.inl`. -/
@[simp, grind =]
theorem mapBoundedLatticeHom_inl (f : BoundedLatticeHom L L') (g : BoundedLatticeHom M M')
    (a : L) : mapBoundedLatticeHom f g (inl a) = inl (f a) := by rw [mapBoundedLatticeHom_def]; rfl

/-- Evaluation of `OrdinalSum.mapBoundedLatticeHom` on `OrdinalSum.inr`. -/
@[simp, grind =]
theorem mapBoundedLatticeHom_inr (f : BoundedLatticeHom L L') (g : BoundedLatticeHom M M')
    (b : M) : mapBoundedLatticeHom f g (inr b) = inr (g b) := by rw [mapBoundedLatticeHom_def]; rfl

/-- Pullback of `OrdinalSum.conSum` along `OrdinalSum.mapBoundedLatticeHom` splits componentwise. -/
theorem comap_mapBoundedLatticeHom_conSum (f : BoundedLatticeHom L L')
    (g : BoundedLatticeHom M M') (β₁ : LatticeCon L') (β₂ : LatticeCon M') :
    LatticeCon.comap (mapBoundedLatticeHom f g) (conSum β₁ β₂) =
      conSum (LatticeCon.comap f β₁) (LatticeCon.comap g β₂) := by
  refine LatticeCon.ext fun z w ↦ ?_
  rcases eq_inl_or_eq_inr z with ⟨a₁, rfl⟩ | ⟨b₁, rfl⟩ <;>
    rcases eq_inl_or_eq_inr w with ⟨a₂, rfl⟩ | ⟨b₂, rfl⟩ <;> simp [map_top f, map_bot g]

/-- Congruence kernel of `OrdinalSum.mapBoundedLatticeHom` is the ordinal sum of the kernels. -/
theorem ker_mapBoundedLatticeHom (f : BoundedLatticeHom L L') (g : BoundedLatticeHom M M') :
    LatticeCon.ker (mapBoundedLatticeHom f g) =
      conSum (LatticeCon.ker f) (LatticeCon.ker g) := by
  have hbot : (⊥ : LatticeCon (OrdinalSum L' M')) = conSum ⊥ ⊥ :=
    ((conOrderIso L' M').map_bot).symm
  rw [← LatticeCon.comap_bot_eq_ker, hbot, comap_mapBoundedLatticeHom_conSum,
    LatticeCon.comap_bot_eq_ker, LatticeCon.comap_bot_eq_ker]

end MapBoundedHom

/-- `OrdinalSum.mapBoundedLatticeHom` maps the pair of identity homomorphisms to the identity. -/
@[simp, grind =]
lemma mapBoundedLatticeHom_id (L M : Type*) [Lattice L] [BoundedOrder L]
    [Lattice M] [BoundedOrder M] :
    mapBoundedLatticeHom (BoundedLatticeHom.id L) (BoundedLatticeHom.id M) =
      BoundedLatticeHom.id (OrdinalSum L M) := by
  ext z; rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

/-- `OrdinalSum.mapBoundedLatticeHom` preserves composition of bounded lattice homomorphisms. -/
lemma mapBoundedLatticeHom_comp {L₁ M₁ L₂ M₂ L₃ M₃ : Type*}
    [Lattice L₁] [BoundedOrder L₁] [Lattice M₁] [BoundedOrder M₁]
    [Lattice L₂] [BoundedOrder L₂] [Lattice M₂] [BoundedOrder M₂]
    [Lattice L₃] [BoundedOrder L₃] [Lattice M₃] [BoundedOrder M₃]
    (f₂ : BoundedLatticeHom L₂ L₃) (g₂ : BoundedLatticeHom M₂ M₃)
    (f₁ : BoundedLatticeHom L₁ L₂) (g₁ : BoundedLatticeHom M₁ M₂) :
    mapBoundedLatticeHom (f₂.comp f₁) (g₂.comp g₁) =
      (mapBoundedLatticeHom f₂ g₂).comp (mapBoundedLatticeHom f₁ g₁) := by
  ext z; rcases eq_inl_or_eq_inr z with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rfl

end OrdinalSum

end ComapAndOrdinalSumMap

section TwoValuedRange

namespace BoundedLatticeHom

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

/-- If a `BoundedLatticeHom` into a bounded lattice has range equal to `{⊥, ⊤}`, then the pullback
of every proper congruence `ψ ≠ ⊤` equals `LatticeCon.ker`. -/
theorem comap_eq_ker_of_range_eq_pair_bot_top (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) {ψ : LatticeCon M} (hψ : ψ ≠ ⊤) :
    LatticeCon.comap h ψ = LatticeCon.ker h := by
  have hbt : ¬ ψ ⊥ ⊤ := fun h01 ↦ hψ (LatticeCon.ext fun x y ↦ iff_of_true
    (ψ.trans (by simpa using ψ.symm (ψ.inf h01 (ψ.refl x)))
      (by simpa using ψ.inf h01 (ψ.refl y))) trivial)
  refine LatticeCon.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · have hx : h x ∈ ({⊥, ⊤} : Set M) := hrange ▸ Set.mem_range_self x
    have hy : h y ∈ ({⊥, ⊤} : Set M) := hrange ▸ Set.mem_range_self y
    rcases Set.mem_insert_iff.mp hx with hx0 | hx1 <;>
      rcases Set.mem_insert_iff.mp hy with hy0 | hy1
    · exact hx0.trans hy0.symm
    · rw [Set.mem_singleton_iff] at hy1; exact (hbt (hx0 ▸ hy1 ▸ hxy)).elim
    · rw [Set.mem_singleton_iff] at hx1; exact (hbt (ψ.symm (hx1 ▸ hy0 ▸ hxy))).elim
    · rw [Set.mem_singleton_iff] at hx1 hy1; exact hx1.trans hy1.symm
  · rw [LatticeCon.comap_apply, hxy]; exact ψ.refl (h y)

variable [Nontrivial M]

private noncomputable def quotientKerEquivBoolOfRangeEqPairBotTop (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) :
    (LatticeCon.ker h).Quotient ≃ Bool := by
  have h01 : (⊥ : M) ≠ ⊤ := bot_ne_top
  let decTop : ({⊥, ⊤} : Set M) → Bool := fun m ↦ @decide (m.val = ⊤) (Classical.propDecidable _)
  have heq_pair : ({⊥, ⊤} : Set M) ≃ Bool :=
    { toFun := decTop
      invFun := fun b ↦ if b then ⟨⊤, by simp⟩ else ⟨⊥, by simp⟩
      left_inv := fun ⟨m, hm⟩ ↦ by
        rcases Set.mem_insert_iff.mp hm with rfl | hm1
        · have hf : decTop ⟨⊥, hm⟩ = false :=
            @decide_eq_false_iff_not ((⊥ : M) = ⊤) (Classical.propDecidable _) |>.mpr h01
          exact Subtype.ext (by rw [hf]; rfl)
        · rw [Set.mem_singleton_iff] at hm1; subst hm1
          have ht : decTop ⟨⊤, hm⟩ = true :=
            @decide_eq_true_eq ((⊤ : M) = ⊤) (Classical.propDecidable _) |>.mpr rfl
          exact Subtype.ext (by rw [ht]; rfl)
      right_inv := fun b ↦ by
        cases b
        · exact @decide_eq_false_iff_not ((⊥ : M) = ⊤) (Classical.propDecidable _) |>.mpr h01
        · exact @decide_eq_true_eq ((⊤ : M) = ⊤) (Classical.propDecidable _) |>.mpr rfl }
  exact (LatticeCon.quotientKerOrderIsoRange h.toLatticeHom).toEquiv.trans
    (({ toFun := fun x ↦ ⟨x.val, hrange ▸ x.property⟩, invFun :=
        fun y ↦ ⟨y.val, hrange.symm ▸ y.property⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      Set.range (h : L → M) ≃ ({⊥, ⊤} : Set M)).trans heq_pair)

/-- Cardinality of `(LatticeCon.ker h).Quotient` is `2` whenever `Set.range h = {⊥, ⊤}` in a
nontrivial bounded lattice `M`. -/
theorem card_quotient_ker_of_range_eq_pair_bot_top (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) :
    Cardinal.mk (LatticeCon.ker h).Quotient = 2 :=
  (Cardinal.mk_congr ((quotientKerEquivBoolOfRangeEqPairBotTop h hrange).trans
    Equiv.ulift.symm)).trans (by simp)

/-- `Nat.card` of `(LatticeCon.ker h).Quotient` is `2` whenever `Set.range h = {⊥, ⊤}` in a
nontrivial bounded lattice `M`. -/
theorem natCard_quotient_ker_of_range_eq_pair_bot_top (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) :
    Nat.card (LatticeCon.ker h).Quotient = 2 :=
  (Nat.card_congr (quotientKerEquivBoolOfRangeEqPairBotTop h hrange)).trans (by simp)

/-- If `Set.range h = {⊥, ⊤}` in a nontrivial bounded lattice `M`, then `LatticeCon.ker h` is a
prime congruence. -/
theorem isPrime_ker_of_range_eq_pair_bot_top (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) :
    (LatticeCon.ker h).IsPrime :=
  LatticeCon.isPrime_of_card_quotient_eq_two (card_quotient_ker_of_range_eq_pair_bot_top h hrange)

/-- If `Set.range h = {⊥, ⊤}` in a nontrivial bounded lattice `M`, then `LatticeCon.ker h` is a
coatom of `LatticeCon L`. -/
theorem isCoatom_ker_of_range_eq_pair_bot_top (h : BoundedLatticeHom L M)
    (hrange : Set.range (h : L → M) = {⊥, ⊤}) :
    IsCoatom (LatticeCon.ker h) := by
  have h01 : (⊥ : M) ≠ ⊤ := bot_ne_top
  refine ⟨fun htop ↦ h01 (by
      have hbt : h ⊥ = h ⊤ := (LatticeCon.ext_iff.mp htop ⊥ ⊤).mpr trivial
      rwa [map_bot, map_top] at hbt), fun α hα ↦ ?_⟩
  obtain ⟨u, v, huv_α, huv_h⟩ : ∃ u v : L, α u v ∧ h u ≠ h v := by
    by_contra! hle; exact hα.not_ge fun x y hxy ↦ hle x y hxy
  have hu_mem : h u = ⊥ ∨ h u = ⊤ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hrange ▸ Set.mem_range_self u : h u ∈ ({⊥, ⊤} : Set M))
  have hv_mem : h v = ⊥ ∨ h v = ⊤ := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
      (hrange ▸ Set.mem_range_self v : h v ∈ ({⊥, ⊤} : Set M))
  have hbt_α : α ⊥ ⊤ := by
    rcases hu_mem with hu0 | hu1 <;> rcases hv_mem with hv0 | hv1
    · exact (huv_h (hu0.trans hv0.symm)).elim
    · exact α.trans (hα.le ((map_bot h).trans hu0.symm))
        (α.trans huv_α (hα.le (hv1.trans (map_top h).symm)))
    · exact α.trans (hα.le ((map_bot h).trans hv0.symm))
        (α.trans (α.symm huv_α) (hα.le (hu1.trans (map_top h).symm)))
    · exact (huv_h (hu1.trans hv1.symm)).elim
  ext x y
  simp only [LatticeCon.top_apply, iff_true]
  exact α.trans (by simpa using α.symm (α.inf hbt_α (α.refl x)))
    (by simpa using α.inf hbt_α (α.refl y))

end BoundedLatticeHom

end TwoValuedRange

section FiniteProductCongruences

/-- Meet-primality (`InfPrime`) in a finite dependent product of bounded-above meet-semilattices:
`f` satisfies `InfPrime` if and only if there exists an index `i` such that `f i` satisfies
`InfPrime` and `f j = ⊤` for all `j ≠ i`. -/
theorem Pi.infPrime_iff {ι : Type*} [Finite ι]
    {α : ι → Type*} [∀ i, SemilatticeInf (α i)] [∀ i, OrderTop (α i)] {f : ∀ i, α i} :
    InfPrime f ↔ ∃ i : ι, InfPrime (f i) ∧ ∀ j : ι, j ≠ i → f j = ⊤ := by
  classical
  cases nonempty_fintype ι
  constructor
  · intro hfp
    have hsplit : Finset.univ.inf (fun i : ι ↦ Function.update (⊤ : ∀ j, α j) i (f i)) ≤ f := by
      intro j
      have hle_fn : (Finset.univ.inf fun i : ι ↦ Function.update (⊤ : ∀ k, α k) i (f i)) ≤
          Function.update (⊤ : ∀ k, α k) j (f j) :=
        Finset.inf_le (Finset.mem_univ j)
      have hle : (Finset.univ.inf fun i : ι ↦ Function.update (⊤ : ∀ k, α k) i (f i)) j ≤
          Function.update (⊤ : ∀ k, α k) j (f j) j := hle_fn j
      rwa [Function.update_self] at hle
    obtain ⟨i, _, hi_le⟩ := hfp.finset_inf_le.mp hsplit
    have hj_top : ∀ j : ι, j ≠ i → f j = ⊤ := fun j hji ↦
      top_le_iff.mp (by simpa [Function.update_of_ne hji] using hi_le j)
    refine ⟨i, ⟨fun hm ↦ hfp.ne_top (funext fun j ↦ ?_), fun a b hab ↦ ?_⟩, hj_top⟩
    · by_cases hji : j = i
      · subst hji; exact top_le_iff.mp (hm le_top)
      · exact hj_top j hji
    · have hm : Function.update f i a ⊓ Function.update f i b ≤ f := fun j ↦ by
        by_cases hji : j = i
        · subst hji; simpa [Pi.inf_apply] using hab
        · simp [Pi.inf_apply, Function.update_of_ne hji]
      exact (hfp.2 hm).imp (fun h ↦ by simpa using h i) (fun h ↦ by simpa using h i)
  · rintro ⟨i, hfi, hj_top⟩
    rw [InfPrime, isMax_iff_eq_top]
    refine ⟨fun htop ↦ hfi.ne_top (congrFun htop i), fun g₁ g₂ hle ↦ ?_⟩
    refine (hfi.2 (hle i)).imp (fun h j ↦ ?_) (fun h j ↦ ?_)
    · by_cases hji : j = i; · exact hji ▸ h
      rw [hj_top j hji]; exact le_top
    · by_cases hji : j = i; · exact hji ▸ h
      rw [hj_top j hji]; exact le_top

namespace LatticeCon

/-- Coordinatewise product of a family of lattice congruences on `∀ i, L i`. -/
def piCon {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    (c : ∀ i, LatticeCon (L i)) : LatticeCon (∀ i, L i) where
  r f g := ∀ i, c i (f i) (g i)
  iseqv := ⟨fun f i ↦ (c i).refl (f i), fun h i ↦ (c i).symm (h i),
    fun h₁ h₂ i ↦ (c i).trans (h₁ i) (h₂ i)⟩
  inf h₁ h₂ i := (c i).inf (h₁ i) (h₂ i)
  sup h₁ h₂ i := (c i).sup (h₁ i) (h₂ i)

/-- Underlying relation of `LatticeCon.piCon`. -/
lemma piCon_def {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)] (c : ∀ i, LatticeCon (L i)) :
    (piCon c : (∀ i, L i) → (∀ i, L i) → Prop) = fun f g ↦ ∀ i, c i (f i) (g i) := rfl

/-- Coordinatewise relation criterion for `LatticeCon.piCon`. -/
@[simp, grind =]
lemma piCon_apply {ι : Type*} {L : ι → Type*} [∀ i, Lattice (L i)]
    (c : ∀ i, LatticeCon (L i)) (f g : ∀ i, L i) :
    piCon c f g ↔ ∀ i, c i (f i) (g i) :=
  of_eq (congrFun₂ (piCon_def c) f g)

section RestrictPi

variable {ι : Type*} [DecidableEq ι] {L : ι → Type*} [∀ i, Lattice (L i)]

private lemma update_inf_update (f : ∀ j, L j) (i : ι) (a b : L i) :
    Function.update f i a ⊓ Function.update f i b = Function.update f i (a ⊓ b) :=
  funext fun j ↦ by
    change Function.update f i a j ⊓ Function.update f i b j = Function.update f i (a ⊓ b) j
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

private lemma update_sup_update (f : ∀ j, L j) (i : ι) (a b : L i) :
    Function.update f i a ⊔ Function.update f i b = Function.update f i (a ⊔ b) :=
  funext fun j ↦ by
    change Function.update f i a j ⊔ Function.update f i b j = Function.update f i (a ⊔ b) j
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]

/-- Projection of a product congruence onto the `i`-th coordinate lattice `L i`. -/
def restrictPi (θ : LatticeCon (∀ i, L i)) (i : ι) : LatticeCon (L i) where
  r a b := ∀ f : ∀ j, L j, θ (Function.update f i a) (Function.update f i b)
  iseqv := ⟨fun _ _ ↦ θ.refl _, fun h f ↦ θ.symm (h f), fun h₁ h₂ f ↦ θ.trans (h₁ f) (h₂ f)⟩
  inf h₁ h₂ f := by have h := θ.inf (h₁ f) (h₂ f); rwa [update_inf_update, update_inf_update] at h
  sup h₁ h₂ f := by have h := θ.sup (h₁ f) (h₂ f); rwa [update_sup_update, update_sup_update] at h

/-- Underlying relation of `LatticeCon.restrictPi`. -/
lemma restrictPi_def (θ : LatticeCon (∀ i, L i)) (i : ι) :
    (restrictPi θ i : L i → L i → Prop) =
      fun a b ↦ ∀ f : ∀ j, L j, θ (Function.update f i a) (Function.update f i b) := rfl

/-- Relation criterion for `LatticeCon.restrictPi`. -/
@[simp, grind =]
lemma restrictPi_apply (θ : LatticeCon (∀ i, L i)) (i : ι) (a b : L i) :
    restrictPi θ i a b ↔ ∀ f : ∀ j, L j, θ (Function.update f i a) (Function.update f i b) :=
  of_eq (congrFun₂ (restrictPi_def θ i) a b)

private lemma pi_coord_indep (θ : LatticeCon (∀ i, L i)) (i : ι) {a b : L i} {f g : ∀ j, L j}
    (h : θ (Function.update f i a) (Function.update f i b)) :
    θ (Function.update g i a) (Function.update g i b) := by
  have h1 : θ (Function.update (f ⊔ g) i a) (Function.update (f ⊔ g) i b) := by
    have hsup := θ.sup h (θ.refl (Function.update g i (a ⊓ b)))
    have e1 : Function.update f i a ⊔ Function.update g i (a ⊓ b) =
        Function.update (f ⊔ g) i a := funext fun j ↦ by
      change Function.update f i a j ⊔ Function.update g i (a ⊓ b) j = _
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
    have e2 : Function.update f i b ⊔ Function.update g i (a ⊓ b) =
        Function.update (f ⊔ g) i b := funext fun j ↦ by
      change Function.update f i b j ⊔ Function.update g i (a ⊓ b) j = _
      by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, inf_comm a b]
    rwa [e1, e2] at hsup
  have hinf := θ.inf h1 (θ.refl (Function.update g i (a ⊔ b)))
  have e3 : Function.update (f ⊔ g) i a ⊓ Function.update g i (a ⊔ b) =
      Function.update g i a := funext fun j ↦ by
    change Function.update (f ⊔ g) i a j ⊓ Function.update g i (a ⊔ b) j = _
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  have e4 : Function.update (f ⊔ g) i b ⊓ Function.update g i (a ⊔ b) =
      Function.update g i b := funext fun j ↦ by
    change Function.update (f ⊔ g) i b j ⊓ Function.update g i (a ⊔ b) j = _
    by_cases hj : j = i <;> [subst hj; skip] <;> simp [*, sup_comm a b]
  rwa [e3, e4] at hinf

end RestrictPi

/-- Canonical order isomorphism $\prod_{i < n} \mathrm{Con}(L_i) \simeq_o
\mathrm{Con}(\prod_{i < n} L_i)$ for a `Fin`-indexed family of nonempty lattices. -/
def finPiOrderIso (n : ℕ) (L : Fin n → Type*) [∀ i, Lattice (L i)] [∀ i, Nonempty (L i)] :
    (∀ i : Fin n, LatticeCon (L i)) ≃o LatticeCon (∀ i : Fin n, L i) where
  toFun := piCon
  invFun θ i := restrictPi θ i
  left_inv c := funext fun i ↦ LatticeCon.ext fun a b ↦ by
    have f₀ : ∀ j : Fin n, L j := fun j ↦ Classical.choice inferInstance
    refine ⟨fun h ↦ by simpa using h f₀ i, fun h f j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; simpa using h
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact (c j).refl (f j)
  right_inv θ := LatticeCon.ext fun f g ↦ by
    refine ⟨fun h ↦ ?_, fun h i f' ↦ ?_⟩
    · have hchain : ∀ k : ℕ, k ≤ n →
          θ f (fun j : Fin n ↦ if (j : ℕ) < k then g j else f j) := by
        intro k
        induction k with
        | zero =>
          intro _
          have heq0 : (fun j : Fin n ↦ if (j : ℕ) < 0 then g j else f j) = f :=
            funext fun j ↦ ite_eq_right_iff.mpr fun hlt ↦ (Nat.not_lt_zero _ hlt).elim
          rw [heq0]; exact θ.refl f
        | succ m ih =>
          intro hk
          let step1 : ∀ j : Fin n, L j := fun j ↦ if (j : ℕ) < m then g j else f j
          let step2 : ∀ j : Fin n, L j := fun j ↦ if (j : ℕ) < m + 1 then g j else f j
          have hstep : step2 = Function.update step1 ⟨m, hk⟩ (g ⟨m, hk⟩) := by
            ext ⟨j, hj⟩
            by_cases hjm : j = m
            · subst j
              have hidx : (⟨m, hj⟩ : Fin n) = ⟨m, hk⟩ := rfl
              rw [hidx, Function.update_self]
              exact ite_eq_left_iff.mpr fun hnot ↦ (hnot (Nat.lt_succ_self m)).elim
            · have hne : (⟨j, hj⟩ : Fin n) ≠ ⟨m, hk⟩ := fun heq ↦ hjm (Fin.ext_iff.mp heq)
              rw [Function.update_of_ne hne]
              have hlt_iff : (j < m + 1) ↔ (j < m) :=
                ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hjm, Nat.lt_succ_of_lt⟩
              simp only [step2, step1, hlt_iff]
          have h1 : step1 = Function.update step1 ⟨m, hk⟩ (f ⟨m, hk⟩) := by
            ext ⟨j, hj⟩
            by_cases hjm : j = m
            · subst j; simp [step1]
            · have hne : (⟨j, hj⟩ : Fin n) ≠ ⟨m, hk⟩ := fun heq ↦ hjm (Fin.ext_iff.mp heq)
              rw [Function.update_of_ne hne]
          have hrel : θ step1 step2 := by rw [hstep]; simpa [← h1] using h ⟨m, hk⟩ step1
          exact θ.trans (ih (Nat.le_of_succ_le hk)) hrel
      have hfull := hchain n le_rfl
      have heq_g : (fun j : Fin n ↦ if (j : ℕ) < n then g j else f j) = g :=
        funext fun j ↦ ite_eq_left_iff.mpr fun hnot ↦ (hnot j.isLt).elim
      rwa [heq_g] at hfull
    · let u : ∀ j, L j := Function.update (f ⊓ g) i (f i ⊔ g i)
      have hinf := θ.inf h (θ.refl u)
      have eu1 : f ⊓ u = Function.update (f ⊓ g) i (f i) := funext fun j ↦ by
        change f j ⊓ u j = Function.update (f ⊓ g) i (f i) j
        by_cases hj : j = i
        · subst hj; simp [u]
        · change f j ⊓ Function.update (f ⊓ g) i (f i ⊔ g i) j =
            Function.update (f ⊓ g) i (f i) j
          rw [Function.update_of_ne hj, Function.update_of_ne hj, Pi.inf_apply,
            ← inf_assoc, inf_idem]
      have eu2 : g ⊓ u = Function.update (f ⊓ g) i (g i) := funext fun j ↦ by
        change g j ⊓ u j = Function.update (f ⊓ g) i (g i) j
        by_cases hj : j = i
        · subst hj; simp [u, sup_comm (f j) (g j)]
        · change g j ⊓ Function.update (f ⊓ g) i (f i ⊔ g i) j =
            Function.update (f ⊓ g) i (g i) j
          rw [Function.update_of_ne hj, Function.update_of_ne hj, Pi.inf_apply,
            inf_comm (g j), inf_assoc, inf_idem]
      rw [eu1, eu2] at hinf
      exact pi_coord_indep θ i hinf
  map_rel_iff' {c₁ c₂} := by
    have f₀ : ∀ j : Fin n, L j := fun j ↦ Classical.choice inferInstance
    refine ⟨fun h i a b hab ↦ ?_, fun h f g hfg i ↦ h i (hfg i)⟩
    have hup : piCon c₁ (Function.update f₀ i a) (Function.update f₀ i b) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hab
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]; exact (c₁ j).refl (f₀ j)
    simpa using h hup i

/-- Underlying function of `LatticeCon.finPiOrderIso` as `LatticeCon.piCon`. -/
lemma finPiOrderIso_def (n : ℕ) (L : Fin n → Type*) [∀ i, Lattice (L i)] [∀ i, Nonempty (L i)] :
    (finPiOrderIso n L : (∀ i : Fin n, LatticeCon (L i)) → LatticeCon (∀ i : Fin n, L i)) =
      piCon := rfl

/-- Forward evaluation of `LatticeCon.finPiOrderIso` as `LatticeCon.piCon`. -/
@[simp, grind =]
lemma finPiOrderIso_apply {n : ℕ} {L : Fin n → Type*}
    [∀ i, Lattice (L i)] [∀ i, Nonempty (L i)] (c : ∀ i : Fin n, LatticeCon (L i)) :
    finPiOrderIso n L c = piCon c :=
  congrFun (finPiOrderIso_def n L) c

/-- Inverse evaluation of `LatticeCon.finPiOrderIso` via `LatticeCon.restrictPi`. -/
@[simp, grind =]
lemma finPiOrderIso_symm_apply {n : ℕ} {L : Fin n → Type*} [∀ i, Lattice (L i)]
    [∀ i, Nonempty (L i)] (θ : LatticeCon (∀ i : Fin n, L i)) (i : Fin n) :
    (finPiOrderIso n L).symm θ i = restrictPi θ i := rfl

end LatticeCon

end FiniteProductCongruences

section ConvexCongruenceWitnesses

/-- Non-vacuity witness: a proper nonempty order-convex sublattice on `OrdinalSum Bool Bool`. -/
theorem Sublattice.exists_nonempty_ordConnected :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (C : Sublattice L),
      (C : Set L).Nonempty ∧ (C : Set L).OrdConnected ∧ (C : Set L) ≠ Set.univ := by
  refine ⟨OrdinalSum Bool Bool, inferInstance, inferInstance,
    (OrdinalSum.conSum ⊤ ⊥).classSublattice ⊥,
    LatticeCon.nonempty_classSublattice _ _, LatticeCon.ordConnected_classSublattice _ _, ?_⟩
  intro huniv
  have hmem : (OrdinalSum.inr true : OrdinalSum Bool Bool) ∈
      ((OrdinalSum.conSum (⊤ : LatticeCon Bool) (⊥ : LatticeCon Bool)).classSublattice ⊥ :
        Set (OrdinalSum Bool Bool)) := huniv.symm ▸ Set.mem_univ _
  rw [SetLike.mem_coe, LatticeCon.mem_classSublattice_iff, OrdinalSum.bot_eq_inl,
    OrdinalSum.conSum_inl_inr] at hmem
  exact Bool.false_ne_true hmem.2

/-- Non-tautology witness: the two-element sublattice `{⊥, ⊤}` of `OrdinalSum Bool Bool` is
nonempty but not order-convex. -/
theorem Sublattice.exists_nonempty_not_ordConnected :
    ∃ (L : Type) (_ : Nontrivial L) (_ : Lattice L) (C : Sublattice L),
      (C : Set L).Nonempty ∧ ¬ (C : Set L).OrdConnected := by
  let C : Sublattice (OrdinalSum Bool Bool) :=
    { carrier := {⊥, ⊤}
      supClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp
      infClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp }
  refine ⟨OrdinalSum Bool Bool, inferInstance, inferInstance, C, ⟨⊥, Or.inl rfl⟩, fun hconv ↦ ?_⟩
  have hmid : (OrdinalSum.inl true : OrdinalSum Bool Bool) ∈
      ({⊥, ⊤} : Set (OrdinalSum Bool Bool)) :=
    hconv.out (x := ⊥) (Or.inl rfl) (y := ⊤) (Or.inr rfl) ⟨bot_le, le_top⟩
  rcases Set.mem_insert_iff.mp hmid with hbot | htop
  · rw [OrdinalSum.bot_eq_inl, OrdinalSum.inl_inj] at hbot; exact Bool.false_ne_true hbot.symm
  · rw [Set.mem_singleton_iff, OrdinalSum.top_eq_inr, OrdinalSum.inl_eq_inr_iff] at htop
    exact top_ne_bot htop.2

/-- Non-vacuity witness for two-valued bounded lattice homomorphisms on nontrivial carriers. -/
theorem BoundedLatticeHom.exists_range_eq_pair_bot_top :
    ∃ (L M : Type) (_ : Nontrivial L) (_ : Lattice L) (_ : BoundedOrder L)
      (_ : Nontrivial M) (_ : Lattice M) (_ : BoundedOrder M) (h : BoundedLatticeHom L M),
      Set.range (h : L → M) = {⊥, ⊤} ∧ (LatticeCon.ker h).IsPrime := by
  let h : BoundedLatticeHom (Bool × Bool) Bool :=
    { toFun := Prod.fst, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl,
      map_top' := rfl, map_bot' := rfl }
  have hrange : Set.range (h : Bool × Bool → Bool) = {⊥, ⊤} := by
    ext b; cases b
    exacts [iff_of_true ⟨(false, false), rfl⟩ (Or.inl rfl),
      iff_of_true ⟨(true, true), rfl⟩ (Or.inr rfl)]
  exact ⟨Bool × Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h, hrange, isPrime_ker_of_range_eq_pair_bot_top h hrange⟩

end ConvexCongruenceWitnesses
