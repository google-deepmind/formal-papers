module

public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import PaperLib.GroupTheory.Semigroup.StrongSemilattice
public import Mathlib.Order.UpperLower.Basic

/-!
# Semilattices as Inverse Semigroups, Munn's Monoid $\Sigma(E)$, and Munn's Representation

This module develops the order-theoretic side of inverse semigroup theory on top of
`PaperLib.GroupTheory.Semigroup.InversePremorphism` and
`PaperLib.GroupTheory.Semigroup.StrongSemilattice`:

1. **Meet-semilattices as commutative idempotent inverse semigroups**
   (`Semigroup.InfSemigroup`, `InverseSemigroup.semilatticeInfOfAllIdempotent`):
   for the canonical semilattice inverse semigroup `Semigroup.InfSemigroup E`, the natural partial
   order recovers `≤` and lower sets match semigroup ideals; conversely, any inverse semigroup in
   which all elements are idempotent carries a canonical `SemilatticeInf` structure under
   `NaturalLE` and multiplication.
2. **Munn's inverse subsemigroup $\Sigma(E)$** (`InverseSemigroup.PartialPerm.IsOrderIdealIso`,
   `InverseSemigroup.semilatticePartialIso`): order isomorphisms between order ideals (lower
   sets) of a preorder `E`, bundled as an `InverseSubsemigroup (PartialPerm E)ᵐᵒᵖ`, with point
   evaluation and meet preservation on meet-semilattices, closure under joins of compatible
   families, and closure under restriction to order ideals.
3. **Munn's representation $\delta : S \to \Sigma(E(S))$** (`InverseSemigroup.munnPEquiv`,
   `InverseSemigroup.munnPartialPerm`, `InverseSemigroup.munnRepHom`): conjugation action of an
   inverse semigroup `S` on its idempotent semilattice `Semigroup.IdempotentPoset S` by order
   isomorphisms between principal ideals.
4. **O'Carroll's codirectedness criterion**
   (`InverseSemigroup.isCodirected_and_dom_nonempty_iff_restrict_dom_nonempty`): equivalence
   between downward-directedness with globally nonempty domains and nonempty domains after
   restriction to a downward-directed generating order ideal.
5. **Concrete `[Nontrivial]` witnesses**: positive and negative witnesses for
   `PartialPerm.IsOrderIdealIso` on `ℕ`, and nontrivial action witnesses for `munnRepHom` on
   `Semigroup.InfSemigroup Bool` and `PartialPerm ℕ`.

## Main declarations

- `InverseSemigroup.naturalLE_infSemigroup_iff`,
  `InverseSemigroup.isLowerSet_iff_isSemigroupIdeal`,
  `InverseSemigroup.semilatticeInfOfAllIdempotent`.
- `InverseSemigroup.PartialPerm.IsOrderIdealIso`,
  `InverseSemigroup.semilatticePartialIso`,
  `InverseSemigroup.PartialPerm.applyOfMemDom`,
  `InverseSemigroup.PartialPerm.symmApplyOfMemRan`,
  `InverseSemigroup.PartialPerm.IsOrderIdealIso.applyOfMemDom_inf`,
  `InverseSemigroup.PartialPerm.IsOrderIdealIso.toOrderIso`,
  `InverseSemigroup.PartialPerm.IsOrderIdealIso.sSup_of_isCompatibleSet`,
  `InverseSemigroup.sSup_mem_semilatticePartialIso`,
  `InverseSemigroup.PartialPerm.IsOrderIdealIso.restrictSet`,
  `InverseSemigroup.restrictSetOp_mem_semilatticePartialIso`.
- `InverseSemigroup.munnPEquiv`, `InverseSemigroup.munnPartialPerm`,
  `InverseSemigroup.munnRepHom`, `InverseSemigroup.munnRepHom_dom`,
  `InverseSemigroup.munnRepHom_ran`, `InverseSemigroup.munnRepHom_star`,
  `InverseSemigroup.munnRepHom_idempotent`, `InverseSemigroup.munnRepHom_apply`.
- `InverseSemigroup.isCodirected_and_dom_nonempty_iff_restrict_dom_nonempty`.
-/

public section

namespace InverseSemigroup

/-! ### 1. Meet-Semilattices as Commutative Idempotent Inverse Semigroups -/

section InfSemigroupSection

/-- The natural partial order on `Semigroup.InfSemigroup E` coincides with the original order `≤`
on `E`. -/
@[grind =]
theorem naturalLE_infSemigroup_iff {E : Type*} [SemilatticeInf E] {a b : E} :
    NaturalLE (⟨a⟩ : Semigroup.InfSemigroup E) ⟨b⟩ ↔ a ≤ b := by
  rw [naturalLE_iff, Semigroup.InfSemigroup.star_eq, Semigroup.InfSemigroup.ext_iff,
    Semigroup.InfSemigroup.mul_val, Semigroup.InfSemigroup.mul_val,
    inf_assoc, inf_idem, inf_comm, eq_comm, inf_eq_left]

/-- A subset of a meet-semilattice `E` is a lower set (order ideal) if and only if it is closed
under meets with arbitrary elements of `E` (a semigroup ideal). -/
theorem isLowerSet_iff_isSemigroupIdeal {E : Type*} [SemilatticeInf E] {I : Set E} :
    IsLowerSet I ↔ ∀ ⦃e : E⦄, e ∈ I → ∀ x : E, x ⊓ e ∈ I :=
  ⟨fun hI _ he _ ↦ hI inf_le_right he,
    fun h _ b hba ha ↦ (inf_eq_left.mpr hba) ▸ h ha b⟩

/-- Any inverse semigroup in which every element is idempotent forms a meet-semilattice under
the natural partial order `NaturalLE` and semigroup multiplication. -/
@[expose, instance_reducible]
def semilatticeInfOfAllIdempotent {S : Type*} [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) : SemilatticeInf S where
  le := NaturalLE
  le_refl := NaturalLE.refl
  le_trans _ _ _ := NaturalLE.trans
  le_antisymm _ _ := NaturalLE.antisymm
  inf := (· * ·)
  inf_le_left a b := (exists_mul_idempotent_iff (a * b) a).mp ⟨b, hE b, rfl⟩
  inf_le_right a b := (exists_idempotent_mul_iff (a * b) b).mp ⟨a, hE a, rfl⟩
  le_inf a _ _ hab hac := by
    simpa only [mem_idempotents_iff.mp (hE a)] using hab.mul_mono hac

@[simp, grind =]
theorem semilatticeInfOfAllIdempotent_le_iff {S : Type*} [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) {a b : S} :
    @LE.le S (semilatticeInfOfAllIdempotent hE).toLE a b ↔ NaturalLE a b := Iff.rfl

@[simp, grind =]
theorem semilatticeInfOfAllIdempotent_inf_eq {S : Type*} [InverseSemigroup S]
    (hE : ∀ s : S, s ∈ idempotents S) (a b : S) :
    @Min.min S (semilatticeInfOfAllIdempotent hE).toMin a b = a * b := rfl

end InfSemigroupSection

/-! ### 2. Munn's Inverse Monoid $\Sigma(E)$ of Order-Ideal Isomorphisms -/

namespace PartialPerm

section PointEvaluationAndOne
variable {X : Type*}

/-- The multiplicative identity `1 : PartialPerm X` equals the full identity
`partialId Set.univ`. -/
theorem one_eq_partialId_univ : (1 : PartialPerm X) = partialId Set.univ := by
  rw [Pseudogroup.one_eq_sSup_idempotents]
  refine le_antisymm ?_
    (Pseudogroup.le_sSup_of_isCompatibleSet isCompatibleSet_idempotents
      (partialId_mem_idempotents Set.univ))
  refine Pseudogroup.sSup_le_of_isCompatibleSet isCompatibleSet_idempotents fun e he ↦ ?_
  rw [mem_idempotents_iff_eq_partialId.mp he, partialId_le_partialId_iff]
  exact Set.subset_univ _

/-- Evaluate a partial bijection `f : PartialPerm X` at a point `x` belonging to its domain. -/
@[expose] def applyOfMemDom (f : PartialPerm X) {x : X} (hx : x ∈ f.dom) : X :=
  (f.toPEquiv x).get hx

lemma applyOfMemDom_def (f : PartialPerm X) {x : X} (hx : x ∈ f.dom) :
    f.applyOfMemDom hx = (f.toPEquiv x).get hx := rfl

/-- Graph membership of `f.applyOfMemDom hx` in `f.toPEquiv x`. -/
theorem applyOfMemDom_mem (f : PartialPerm X) {x : X} (hx : x ∈ f.dom) :
    f.applyOfMemDom hx ∈ f.toPEquiv x :=
  Option.mem_def.mpr (Option.some_get (show (f.toPEquiv x).isSome = true from hx)).symm

/-- `f.applyOfMemDom hx` equals any value `y` satisfying `y ∈ f.toPEquiv x`. -/
theorem applyOfMemDom_eq_of_mem (f : PartialPerm X) {x y : X} (hx : x ∈ f.dom)
    (hy : y ∈ f.toPEquiv x) : f.applyOfMemDom hx = y :=
  Option.some.inj ((Option.mem_def.mp (f.applyOfMemDom_mem hx)).symm.trans (Option.mem_def.mp hy))

/-- The value `f.applyOfMemDom hx` belongs to the range `f.ran`. -/
theorem applyOfMemDom_mem_ran (f : PartialPerm X) {x : X} (hx : x ∈ f.dom) :
    f.applyOfMemDom hx ∈ f.ran := mem_ran_iff.mpr ⟨x, f.applyOfMemDom_mem hx⟩

/-- Evaluate the inverse partial bijection `star f` at a point `y` belonging to `f.ran`. -/
@[expose] def symmApplyOfMemRan (f : PartialPerm X) {y : X} (hy : y ∈ f.ran) : X :=
  (star f).applyOfMemDom (dom_star f ▸ hy)

lemma symmApplyOfMemRan_def (f : PartialPerm X) {y : X} (hy : y ∈ f.ran) :
    f.symmApplyOfMemRan hy = (star f).applyOfMemDom (dom_star f ▸ hy) := rfl

/-- `f` sends `f.symmApplyOfMemRan hy` back to `y`. -/
theorem symmApplyOfMemRan_mem (f : PartialPerm X) {y : X} (hy : y ∈ f.ran) :
    y ∈ f.toPEquiv (f.symmApplyOfMemRan hy) :=
  (PEquiv.mem_iff_mem f.toPEquiv).mp ((star f).applyOfMemDom_mem (dom_star f ▸ hy))

/-- `f.symmApplyOfMemRan hy` equals any preimage `x` satisfying `y ∈ f.toPEquiv x`. -/
theorem symmApplyOfMemRan_eq_of_mem (f : PartialPerm X) {x y : X} (hy : y ∈ f.ran)
    (hx : y ∈ f.toPEquiv x) : f.symmApplyOfMemRan hy = x :=
  f.toPEquiv.inj (f.symmApplyOfMemRan_mem hy) hx

/-- The value `f.symmApplyOfMemRan hy` belongs to the domain `f.dom`. -/
theorem symmApplyOfMemRan_mem_dom (f : PartialPerm X) {y : X} (hy : y ∈ f.ran) :
    f.symmApplyOfMemRan hy ∈ f.dom := mem_dom_iff.mpr ⟨y, f.symmApplyOfMemRan_mem hy⟩

@[simp, grind =]
theorem applyOfMemDom_symmApplyOfMemRan (f : PartialPerm X) {y : X} (hy : y ∈ f.ran) :
    f.applyOfMemDom (f.symmApplyOfMemRan_mem_dom hy) = y :=
  f.applyOfMemDom_eq_of_mem (f.symmApplyOfMemRan_mem_dom hy) (f.symmApplyOfMemRan_mem hy)

@[simp, grind =]
theorem symmApplyOfMemRan_applyOfMemDom (f : PartialPerm X) {x : X} (hx : x ∈ f.dom) :
    f.symmApplyOfMemRan (f.applyOfMemDom_mem_ran hx) = x :=
  f.symmApplyOfMemRan_eq_of_mem (f.applyOfMemDom_mem_ran hx) (f.applyOfMemDom_mem hx)
end PointEvaluationAndOne

section OrderIdealIso
variable {E : Type*} [Preorder E]

/-- A partial bijection $f \in \mathcal{I}(E)$ on a preorder $E$ is an *order-ideal isomorphism*
if its domain and range are lower sets (order ideals) and $f$ preserves and reflects `≤`. -/
@[expose] def IsOrderIdealIso (f : PartialPerm E) : Prop :=
  IsLowerSet f.dom ∧ IsLowerSet f.ran ∧
    ∀ ⦃x y x' y' : E⦄, x' ∈ f.toPEquiv x → y' ∈ f.toPEquiv y → (x ≤ y ↔ x' ≤ y')

lemma isOrderIdealIso_def (f : PartialPerm E) :
    f.IsOrderIdealIso =
      (IsLowerSet f.dom ∧ IsLowerSet f.ran ∧
        ∀ ⦃x y x' y' : E⦄,
          x' ∈ f.toPEquiv x → y' ∈ f.toPEquiv y → (x ≤ y ↔ x' ≤ y')) := rfl

@[grind =]
theorem isOrderIdealIso_iff {f : PartialPerm E} :
    f.IsOrderIdealIso ↔
      IsLowerSet f.dom ∧ IsLowerSet f.ran ∧
        ∀ ⦃x y x' y' : E⦄,
          x' ∈ f.toPEquiv x → y' ∈ f.toPEquiv y → (x ≤ y ↔ x' ≤ y') := Iff.rfl

lemma IsOrderIdealIso.isLowerSet_dom {f : PartialPerm E} (hf : f.IsOrderIdealIso) :
    IsLowerSet f.dom := hf.1

lemma IsOrderIdealIso.isLowerSet_ran {f : PartialPerm E} (hf : f.IsOrderIdealIso) :
    IsLowerSet f.ran := hf.2.1

lemma IsOrderIdealIso.le_iff {f : PartialPerm E} (hf : f.IsOrderIdealIso)
    {x y x' y' : E} (hx : x' ∈ f.toPEquiv x) (hy : y' ∈ f.toPEquiv y) :
    x ≤ y ↔ x' ≤ y' := hf.2.2 hx hy

/-- Order-ideal isomorphisms are closed under partial inversion `star`. -/
theorem IsOrderIdealIso.star {f : PartialPerm E} (hf : f.IsOrderIdealIso) :
    (star f).IsOrderIdealIso := by
  refine ⟨by rw [dom_star]; exact hf.isLowerSet_ran,
    by rw [ran_star]; exact hf.isLowerSet_dom, ?_⟩
  intro x y x' y' hx hy
  exact (hf.le_iff ((PEquiv.mem_iff_mem f.toPEquiv).mp hx)
    ((PEquiv.mem_iff_mem f.toPEquiv).mp hy)).symm

/-- Order-ideal isomorphisms are closed under composition in `PartialPerm E`. -/
theorem IsOrderIdealIso.mul {f g : PartialPerm E}
    (hf : f.IsOrderIdealIso) (hg : g.IsOrderIdealIso) :
    (f * g).IsOrderIdealIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba ha
    rcases mem_dom_mul_iff.mp ha with ⟨y, hay, hy_dom⟩
    have hb_dom : b ∈ f.dom := hf.isLowerSet_dom hba (mem_dom_iff.mpr ⟨y, hay⟩)
    rcases mem_dom_iff.mp hb_dom with ⟨x, hbx⟩
    exact mem_dom_mul_iff.mpr ⟨x, hbx, hg.isLowerSet_dom ((hf.le_iff hbx hay).mp hba) hy_dom⟩
  · intro a b hba ha
    rcases mem_ran_mul_iff.mp ha with ⟨y, hy_ran, hya⟩
    have hb_ran : b ∈ g.ran := hg.isLowerSet_ran hba (mem_ran_iff.mpr ⟨y, hya⟩)
    rcases mem_ran_iff.mp hb_ran with ⟨x, hxb⟩
    exact mem_ran_mul_iff.mpr ⟨x, hf.isLowerSet_ran ((hg.le_iff hxb hya).mpr hba) hy_ran, hxb⟩
  · intro x y x'' y'' hx hy
    rcases (PEquiv.mem_trans f.toPEquiv g.toPEquiv x x'').mp hx with ⟨x', hx', hx''⟩
    rcases (PEquiv.mem_trans f.toPEquiv g.toPEquiv y y'').mp hy with ⟨y', hy', hy''⟩
    exact (hf.le_iff hx' hy').trans (hg.le_iff hx'' hy'')

/-- The partial identity supported on any lower set is an order-ideal isomorphism. -/
theorem IsOrderIdealIso.partialId_of_isLowerSet {A : Set E} (hA : IsLowerSet A) :
    (partialId A).IsOrderIdealIso := by
  refine ⟨by rw [dom_partialId]; exact hA, by rw [ran_partialId]; exact hA, ?_⟩
  intro x y x' y' hx hy
  obtain ⟨_, rfl⟩ := mem_toPEquiv_partialId_iff.mp hx
  obtain ⟨_, rfl⟩ := mem_toPEquiv_partialId_iff.mp hy
  exact Iff.rfl

/-- The identity partial bijection `1 : PartialPerm E` is an order-ideal isomorphism. -/
theorem IsOrderIdealIso.one : (1 : PartialPerm E).IsOrderIdealIso :=
  one_eq_partialId_univ ▸ IsOrderIdealIso.partialId_of_isLowerSet isLowerSet_univ

/-- Pointwise order preservation and reflection for `applyOfMemDom` on an order-ideal
isomorphism. -/
theorem IsOrderIdealIso.applyOfMemDom_le_iff {f : PartialPerm E} (hf : f.IsOrderIdealIso)
    {x y : E} (hx : x ∈ f.dom) (hy : y ∈ f.dom) :
    f.applyOfMemDom hx ≤ f.applyOfMemDom hy ↔ x ≤ y :=
  (hf.le_iff (f.applyOfMemDom_mem hx) (f.applyOfMemDom_mem hy)).symm

/-- Monotonicity of `applyOfMemDom` on an order-ideal isomorphism. -/
theorem IsOrderIdealIso.applyOfMemDom_mono {f : PartialPerm E} (hf : f.IsOrderIdealIso)
    {x y : E} (hx : x ∈ f.dom) (hy : y ∈ f.dom) (hxy : x ≤ y) :
    f.applyOfMemDom hx ≤ f.applyOfMemDom hy :=
  (hf.applyOfMemDom_le_iff hx hy).mpr hxy

/-- Bundled order isomorphism `f.dom ≃o f.ran` associated to an order-ideal isomorphism `f`. -/
@[expose] def IsOrderIdealIso.toOrderIso {f : PartialPerm E} (hf : f.IsOrderIdealIso) :
    f.dom ≃o f.ran where
  toFun x := ⟨f.applyOfMemDom x.property, f.applyOfMemDom_mem_ran x.property⟩
  invFun y := ⟨f.symmApplyOfMemRan y.property, f.symmApplyOfMemRan_mem_dom y.property⟩
  left_inv x := Subtype.ext (f.symmApplyOfMemRan_applyOfMemDom x.property)
  right_inv y := Subtype.ext (f.applyOfMemDom_symmApplyOfMemRan y.property)
  map_rel_iff' := hf.applyOfMemDom_le_iff _ _

@[simp, grind =] lemma IsOrderIdealIso.toOrderIso_apply_val {f : PartialPerm E}
    (hf : f.IsOrderIdealIso) (x : f.dom) : (hf.toOrderIso x : E) = f.applyOfMemDom x.property := rfl

@[simp, grind =] lemma IsOrderIdealIso.toOrderIso_symm_apply_val {f : PartialPerm E}
    (hf : f.IsOrderIdealIso) (y : f.ran) :
    (hf.toOrderIso.symm y : E) = f.symmApplyOfMemRan y.property := rfl

/-- Order-ideal isomorphisms on a preorder are closed under joins of compatible sets in
`PartialPerm E`. -/
theorem IsOrderIdealIso.sSup_of_isCompatibleSet {U : Set (PartialPerm E)}
    (hU : IsCompatibleSet U) (hU_iso : ∀ f ∈ U, f.IsOrderIdealIso) :
    (sSup U).IsOrderIdealIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba ha
    rcases mem_dom_iff.mp ha with ⟨y, hy⟩
    rcases (mem_sSup_iff_of_isCompatibleSet hU a y).mp hy with ⟨f, hfU, hfa⟩
    have hb_dom : b ∈ f.dom := (hU_iso f hfU).isLowerSet_dom hba (mem_dom_iff.mpr ⟨y, hfa⟩)
    rcases mem_dom_iff.mp hb_dom with ⟨x, hfx⟩
    exact mem_dom_iff.mpr ⟨x, (mem_sSup_iff_of_isCompatibleSet hU b x).mpr ⟨f, hfU, hfx⟩⟩
  · intro a b hba ha
    rcases mem_ran_iff.mp ha with ⟨x, hx⟩
    rcases (mem_sSup_iff_of_isCompatibleSet hU x a).mp hx with ⟨f, hfU, hfa⟩
    have hb_ran : b ∈ f.ran := (hU_iso f hfU).isLowerSet_ran hba (mem_ran_iff.mpr ⟨x, hfa⟩)
    rcases mem_ran_iff.mp hb_ran with ⟨w, hfw⟩
    exact mem_ran_iff.mpr ⟨w, (mem_sSup_iff_of_isCompatibleSet hU w b).mpr ⟨f, hfU, hfw⟩⟩
  · intro x y x' y' hx' hy'
    rcases (mem_sSup_iff_of_isCompatibleSet hU x x').mp hx' with ⟨f, hfU, hfx⟩
    rcases (mem_sSup_iff_of_isCompatibleSet hU y y').mp hy' with ⟨g, hgU, hgy⟩
    constructor
    · intro hxy
      have hxg : x ∈ g.dom := (hU_iso g hgU).isLowerSet_dom hxy (mem_dom_iff.mpr ⟨y', hgy⟩)
      rcases mem_dom_iff.mp hxg with ⟨x'', hgx⟩
      have hgx_sup : x'' ∈ (sSup U).toPEquiv x :=
        (mem_sSup_iff_of_isCompatibleSet hU x x'').mpr ⟨g, hgU, hgx⟩
      have hxx : x' = x'' :=
        Option.some.inj ((Option.mem_def.mp hx').symm.trans (Option.mem_def.mp hgx_sup))
      exact ((hU_iso g hgU).le_iff (hxx ▸ hgx) hgy).mp hxy
    · intro hx'y'
      have hx'g : x' ∈ g.ran := (hU_iso g hgU).isLowerSet_ran hx'y' (mem_ran_iff.mpr ⟨y, hgy⟩)
      rcases mem_ran_iff.mp hx'g with ⟨x'', hgx⟩
      have hgx_sup : x' ∈ (sSup U).toPEquiv x'' :=
        (mem_sSup_iff_of_isCompatibleSet hU x'' x').mpr ⟨g, hgU, hgx⟩
      have hxx : x = x'' := (sSup U).toPEquiv.inj hx' hgx_sup
      exact ((hU_iso g hgU).le_iff (hxx ▸ hgx) hgy).mpr hx'y'

/-- Restricting an order-ideal isomorphism `f : PartialPerm E` to a lower set `Y : Set E`
produces an order-ideal isomorphism on `Y`. -/
theorem IsOrderIdealIso.restrictSet {f : PartialPerm E} (hf : f.IsOrderIdealIso)
    {Y : Set E} (hY : IsLowerSet Y) : (restrictSet Y f).IsOrderIdealIso := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba ha
    rcases mem_dom_iff.mp ha with ⟨y', hy'⟩
    have hay' : (y' : E) ∈ f.toPEquiv (a : E) := (mem_restrictSet_iff Y f).mp hy'
    have hb_dom : (b : E) ∈ f.dom := hf.isLowerSet_dom hba (mem_dom_iff.mpr ⟨y', hay'⟩)
    rcases mem_dom_iff.mp hb_dom with ⟨x', hbx'⟩
    have hx'Y : x' ∈ Y := hY ((hf.le_iff hbx' hay').mp hba) y'.property
    exact mem_dom_iff.mpr ⟨⟨x', hx'Y⟩, (mem_restrictSet_iff Y f).mpr hbx'⟩
  · intro a b hba ha
    rcases mem_ran_iff.mp ha with ⟨x, hx⟩
    have hxa : (a : E) ∈ f.toPEquiv (x : E) := (mem_restrictSet_iff Y f).mp hx
    have hb_ran : (b : E) ∈ f.ran := hf.isLowerSet_ran hba (mem_ran_iff.mpr ⟨x, hxa⟩)
    rcases mem_ran_iff.mp hb_ran with ⟨w, hwb⟩
    have hwY : w ∈ Y := hY ((hf.le_iff hwb hxa).mpr hba) x.property
    exact mem_ran_iff.mpr ⟨⟨w, hwY⟩, (mem_restrictSet_iff Y f).mpr hwb⟩
  · intro x y x' y' hx' hy'
    exact hf.le_iff ((mem_restrictSet_iff Y f).mp hx') ((mem_restrictSet_iff Y f).mp hy')
end OrderIdealIso

/-- On a meet-semilattice `E`, every order-ideal isomorphism preserves binary meets on its
domain. -/
theorem IsOrderIdealIso.applyOfMemDom_inf {E : Type*} [SemilatticeInf E]
    {f : PartialPerm E} (hf : f.IsOrderIdealIso) {x y : E}
    (hx : x ∈ f.dom) (hy : y ∈ f.dom) :
    f.applyOfMemDom (hf.isLowerSet_dom (inf_le_left (b := y)) hx) =
      f.applyOfMemDom hx ⊓ f.applyOfMemDom hy := by
  have hxy : x ⊓ y ∈ f.dom := hf.isLowerSet_dom inf_le_left hx
  refine le_antisymm
    (le_inf (hf.applyOfMemDom_mono hxy hx inf_le_left)
      (hf.applyOfMemDom_mono hxy hy inf_le_right)) ?_
  have hz_ran : f.applyOfMemDom hx ⊓ f.applyOfMemDom hy ∈ f.ran :=
    hf.isLowerSet_ran inf_le_left (f.applyOfMemDom_mem_ran hx)
  set w := f.symmApplyOfMemRan hz_ran
  have hw_dom : w ∈ f.dom := f.symmApplyOfMemRan_mem_dom hz_ran
  have hfw : f.applyOfMemDom hw_dom = f.applyOfMemDom hx ⊓ f.applyOfMemDom hy :=
    f.applyOfMemDom_symmApplyOfMemRan hz_ran
  have hwx : w ≤ x := (hf.applyOfMemDom_le_iff hw_dom hx).mp (hfw ▸ inf_le_left)
  have hwy : w ≤ y := (hf.applyOfMemDom_le_iff hw_dom hy).mp (hfw ▸ inf_le_right)
  exact hfw ▸ hf.applyOfMemDom_mono hw_dom hxy (le_inf hwx hwy)

end PartialPerm

section SemilatticePartialIso

/-- Munn's inverse subsemigroup $\Sigma(E) \subseteq \mathcal{I}(E)^{\mathrm{op}}$ consisting of
all order isomorphisms between order ideals of a preorder `E`. -/
@[expose] def semilatticePartialIso (E : Type*) [Preorder E] :
    InverseSubsemigroup (PartialPerm E)ᵐᵒᵖ where
  carrier := {f : (PartialPerm E)ᵐᵒᵖ | f.unop.IsOrderIdealIso}
  mul_mem' _ _ hf hg := hg.mul hf
  star_mem' _ hf := hf.star

lemma coe_semilatticePartialIso (E : Type*) [Preorder E] :
    (semilatticePartialIso E : Set (PartialPerm E)ᵐᵒᵖ) =
      {f : (PartialPerm E)ᵐᵒᵖ | f.unop.IsOrderIdealIso} := rfl

section SemilatticePartialIsoAPI
variable {E : Type*} [Preorder E]
@[simp, grind =] theorem mem_semilatticePartialIso_iff {f : (PartialPerm E)ᵐᵒᵖ} :
    f ∈ semilatticePartialIso E ↔ f.unop.IsOrderIdealIso := Iff.rfl

/-- The multiplicative identity of `(PartialPerm E)ᵐᵒᵖ` belongs to
`semilatticePartialIso E`. -/
theorem one_mem_semilatticePartialIso :
    (1 : (PartialPerm E)ᵐᵒᵖ) ∈ semilatticePartialIso E := PartialPerm.IsOrderIdealIso.one

/-- The domain of any element of `semilatticePartialIso E` is a lower set. -/
theorem semilatticePartialIso_isLowerSet_dom (f : semilatticePartialIso E) :
    IsLowerSet f.val.unop.dom := f.property.isLowerSet_dom

/-- The range of any element of `semilatticePartialIso E` is a lower set. -/
theorem semilatticePartialIso_isLowerSet_ran (f : semilatticePartialIso E) :
    IsLowerSet f.val.unop.ran := f.property.isLowerSet_ran

/-- Any element of `semilatticePartialIso E` preserves and reflects `≤` on its graph. -/
theorem semilatticePartialIso_le_iff (f : semilatticePartialIso E)
    {x y x' y' : E} (hx : x' ∈ f.val.unop.toPEquiv x) (hy : y' ∈ f.val.unop.toPEquiv y) :
    x ≤ y ↔ x' ≤ y' := f.property.le_iff hx hy

/-- `semilatticePartialIso E` is closed under joins of compatible subsets in
`(PartialPerm E)ᵐᵒᵖ`. -/
theorem sSup_mem_semilatticePartialIso {U : Set (PartialPerm E)ᵐᵒᵖ}
    (hU : IsCompatibleSet U) (hU_sub : U ⊆ semilatticePartialIso E) :
    sSup U ∈ semilatticePartialIso E := by
  rw [mem_semilatticePartialIso_iff, PartialPerm.unop_sSup_mulOpposite]
  exact PartialPerm.IsOrderIdealIso.sSup_of_isCompatibleSet
    (isCompatibleSet_unop_image_iff.mpr hU)
    (by rintro _ ⟨f, hfU, rfl⟩; exact hU_sub hfU)

/-- Restricting an element of `semilatticePartialIso E` to a lower set `Y : Set E` yields an
element of `semilatticePartialIso Y`. -/
theorem restrictSetOp_mem_semilatticePartialIso {Y : Set E} (hY : IsLowerSet Y)
    {f : (PartialPerm E)ᵐᵒᵖ} (hf : f ∈ semilatticePartialIso E) :
    PartialPerm.restrictSetOp Y f ∈ semilatticePartialIso Y := hf.restrictSet hY
end SemilatticePartialIsoAPI

end SemilatticePartialIso

/-! ### 3. The Munn Representation $\delta : S \to \Sigma(E(S))$ -/

section MunnRepresentation

section MunnPartialPerm
variable {S : Type*} [InverseSemigroup S]

/-- Conjugating an idempotent $e \in E(S)$ on the left by $s \in S$ yields an idempotent
$s e s^*$. -/
theorem conj_idempotent_isIdempotentElem (s : S) (e : Semigroup.IdempotentPoset S) :
    IsIdempotentElem (s * e.val * star s) := by
  have h := conj_mem_idempotents (star s) (mem_idempotents_iff_isIdempotentElem.mpr e.isIdempotent)
  rw [star_star] at h
  exact mem_idempotents_iff_isIdempotentElem.mp h

/-- Conjugating an idempotent $f \in E(S)$ by $s^* (\cdot) s$ yields an idempotent $s^* f s$. -/
theorem star_conj_idempotent_isIdempotentElem (s : S) (f : Semigroup.IdempotentPoset S) :
    IsIdempotentElem (star s * f.val * s) :=
  mem_idempotents_iff_isIdempotentElem.mp
    (conj_mem_idempotents s (mem_idempotents_iff_isIdempotentElem.mpr f.isIdempotent))

private lemma conj_le_mul_star_self (s : S) {e : Semigroup.IdempotentPoset S}
    (he : e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩) :
    (⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩ :
        Semigroup.IdempotentPoset S) ≤
      ⟨s * star s, mul_star_self_mem_idempotents s⟩ := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left] at he ⊢
  calc (s * e.val * star s) * (s * star s)
      = s * (e.val * (star s * s)) * star s := by simp only [mul_assoc]
    _ = s * e.val * star s := by rw [he]

private lemma star_conj_le_star_mul_self (s : S) {f : Semigroup.IdempotentPoset S}
    (hf : f ≤ ⟨s * star s, mul_star_self_mem_idempotents s⟩) :
    (⟨star s * f.val * s, star_conj_idempotent_isIdempotentElem s f⟩ :
        Semigroup.IdempotentPoset S) ≤
      ⟨star s * s, star_mul_self_mem_idempotents s⟩ := by
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left] at hf ⊢
  calc (star s * f.val * s) * (star s * s)
      = star s * (f.val * (s * star s)) * s := by simp only [mul_assoc]
    _ = star s * f.val * s := by rw [hf]

/-- Munn partial equivalence $\delta_s$ on `Semigroup.IdempotentPoset S`, mapping
$e \le s^* s$ to $s e s^* \le s s^*$. -/
noncomputable def munnPEquiv (s : S) :
    Semigroup.IdempotentPoset S ≃. Semigroup.IdempotentPoset S where
  toFun e :=
    have := Classical.propDecidable (e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩)
    if e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩ then
      some ⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩
    else none
  invFun f :=
    have := Classical.propDecidable (f ≤ ⟨s * star s, mul_star_self_mem_idempotents s⟩)
    if f ≤ ⟨s * star s, mul_star_self_mem_idempotents s⟩ then
      some ⟨star s * f.val * s, star_conj_idempotent_isIdempotentElem s f⟩
    else none
  inv e f := by
    classical
    simp only
    constructor <;> intro h <;> split_ifs at h with hd <;> rcases h with ⟨⟩
    · have hle := star_conj_le_star_mul_self s hd
      simp only [hle, ↓reduceIte, Option.some.injEq]
      ext
      have hfd := Semigroup.IdempotentPoset.le_iff.mp hd
      calc s * (star s * f.val * s) * star s
          = ((s * star s) * f.val) * (s * star s) := by simp only [mul_assoc]
        _ = f.val := by rw [hfd.2, hfd.1]
    · have hle := conj_le_mul_star_self s hd
      simp only [hle, ↓reduceIte, Option.some.injEq]
      ext
      have hed := Semigroup.IdempotentPoset.le_iff.mp hd
      calc star s * (s * e.val * star s) * s
          = ((star s * s) * e.val) * (star s * s) := by simp only [mul_assoc]
        _ = e.val := by rw [hed.2, hed.1]

/-- Evaluation of `munnPEquiv s` at `e` equals `some f` iff $e \le s^* s$ and $f = s e s^*$. -/
theorem munnPEquiv_eq_some_iff {s : S} {e f : Semigroup.IdempotentPoset S} :
    munnPEquiv s e = some f ↔
      e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ∧ f.val = s * e.val * star s := by
  classical
  change (munnPEquiv s).toFun e = some f ↔ _
  dsimp only [munnPEquiv]
  split_ifs with he
  · simp only [Option.some.injEq, he, true_and, Semigroup.IdempotentPoset.ext_iff, eq_comm]
  · simp only [he, false_and]

@[grind =] theorem mem_munnPEquiv_iff {s : S} {e f : Semigroup.IdempotentPoset S} :
    f ∈ munnPEquiv s e ↔
      e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩ ∧ f.val = s * e.val * star s :=
  munnPEquiv_eq_some_iff

@[simp] theorem munnPEquiv_apply_of_le {s : S} {e : Semigroup.IdempotentPoset S}
    (he : e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩) :
    munnPEquiv s e = some ⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩ :=
  munnPEquiv_eq_some_iff.mpr ⟨he, rfl⟩

/-- The Munn partial bijection $\delta_s \in \mathcal{I}(E(S))$ associated to `s : S`. -/
@[expose] noncomputable def munnPartialPerm (s : S) : PartialPerm (Semigroup.IdempotentPoset S) :=
  ⟨munnPEquiv s⟩

lemma munnPartialPerm_def (s : S) : munnPartialPerm s = ⟨munnPEquiv s⟩ := rfl

@[simp, grind =] lemma toPEquiv_munnPartialPerm (s : S) :
    (munnPartialPerm s).toPEquiv = munnPEquiv s := rfl

@[simp, grind =] theorem dom_munnPartialPerm (s : S) :
    (munnPartialPerm s).dom = Set.Iic ⟨star s * s, star_mul_self_mem_idempotents s⟩ :=
  Set.ext fun e ↦ by
    simp only [PartialPerm.mem_dom_iff, toPEquiv_munnPartialPerm, mem_munnPEquiv_iff, Set.mem_Iic]
    exact ⟨fun ⟨_, he, _⟩ ↦ he,
      fun he ↦ ⟨⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩, he, rfl⟩⟩

@[simp, grind =] theorem ran_munnPartialPerm (s : S) :
    (munnPartialPerm s).ran = Set.Iic ⟨s * star s, mul_star_self_mem_idempotents s⟩ :=
  Set.ext fun f ↦ by
    simp only [PartialPerm.mem_ran_iff, toPEquiv_munnPartialPerm, mem_munnPEquiv_iff, Set.mem_Iic]
    refine ⟨fun ⟨e, he, hfv⟩ ↦ ?_, fun hf ↦ ?_⟩
    · exact (Semigroup.IdempotentPoset.ext hfv :
        f = ⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩) ▸
          conj_le_mul_star_self s he
    · refine ⟨⟨star s * f.val * s, star_conj_idempotent_isIdempotentElem s f⟩,
        star_conj_le_star_mul_self s hf, ?_⟩
      have hfd := Semigroup.IdempotentPoset.le_iff.mp hf
      calc f.val = ((s * star s) * f.val) * (s * star s) := by rw [hfd.2, hfd.1]
        _ = s * (star s * f.val * s) * star s := by simp only [mul_assoc]

/-- Each Munn partial bijection `munnPartialPerm s` is an order-ideal isomorphism on
`Semigroup.IdempotentPoset S`. -/
theorem isOrderIdealIso_munnPartialPerm (s : S) :
    (munnPartialPerm s).IsOrderIdealIso := by
  refine ⟨by rw [dom_munnPartialPerm]; exact IsLowerSet.Iic _,
    by rw [ran_munnPartialPerm]; exact IsLowerSet.Iic _, ?_⟩
  intro e f e' f' he' hf'
  rcases mem_munnPEquiv_iff.mp he' with ⟨he, he'v⟩
  rcases mem_munnPEquiv_iff.mp hf' with ⟨hf, hf'v⟩
  have hed := Semigroup.IdempotentPoset.le_iff.mp he
  have hfd := Semigroup.IdempotentPoset.le_iff.mp hf
  constructor
  · intro hef
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left] at hef ⊢
    calc e'.val * f'.val = (s * e.val * star s) * (s * f.val * star s) := by rw [he'v, hf'v]
      _ = s * (e.val * (star s * s)) * f.val * star s := by simp only [mul_assoc]
      _ = s * (e.val * f.val) * star s := by rw [hed.1]; simp only [mul_assoc]
      _ = e'.val := by rw [hef, he'v]
  · intro he'f'
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left] at he'f' ⊢
    have he_rec : star s * e'.val * s = e.val := by
      calc star s * e'.val * s = ((star s * s) * e.val) * (star s * s) := by
            rw [he'v]; simp only [mul_assoc]
        _ = e.val := by rw [hed.2, hed.1]
    have hf_rec : star s * f'.val * s = f.val := by
      calc star s * f'.val * s = ((star s * s) * f.val) * (star s * s) := by
            rw [hf'v]; simp only [mul_assoc]
        _ = f.val := by rw [hfd.2, hfd.1]
    have he'_eq : e' = ⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩ :=
      Semigroup.IdempotentPoset.ext he'v
    have he'_le : e'.val * (s * star s) = e'.val :=
      Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp (he'_eq ▸ conj_le_mul_star_self s he)
    calc e.val * f.val = star s * (e'.val * (s * star s)) * f'.val * s := by
          rw [← he_rec, ← hf_rec]; simp only [mul_assoc]
      _ = star s * (e'.val * f'.val) * s := by rw [he'_le]; simp only [mul_assoc]
      _ = e.val := by rw [he'f', he_rec]

/-- Anti-multiplicativity of `munnPartialPerm` in `PartialPerm (Semigroup.IdempotentPoset S)`. -/
theorem munnPartialPerm_mul (s t : S) :
    munnPartialPerm (s * t) = munnPartialPerm t * munnPartialPerm s := by
  refine PartialPerm.ext_mem_iff fun e g ↦ ?_
  simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans, toPEquiv_munnPartialPerm,
    mem_munnPEquiv_iff]
  constructor
  · rintro ⟨he_st, hgv⟩
    have he_st_eq : e.val * (star t * (star s * s) * t) = e.val := by
      simpa only [star_mul, mul_assoc] using
        Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp he_st
    have he_t : e ≤ ⟨star t * t, star_mul_self_mem_idempotents t⟩ := by
      rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
      calc e.val * (star t * t)
          = (e.val * (star t * (star s * s) * t)) * (star t * t) := by rw [he_st_eq]
        _ = e.val * (star t * (star s * s) * (t * star t * t)) := by simp only [mul_assoc]
        _ = e.val := by rw [InverseSemigroup.mul_star_mul_self t, he_st_eq]
    refine ⟨⟨t * e.val * star t, conj_idempotent_isIdempotentElem t e⟩,
      ⟨he_t, rfl⟩, ?_, ?_⟩
    · rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
      calc (t * e.val * star t) * (star s * s)
          = (t * (e.val * (star t * (star s * s) * t)) * star t) * (star s * s) := by
            rw [he_st_eq]
        _ = t * e.val * star t * ((star s * s) * ((t * star t) * (star s * s))) := by
            simp only [mul_assoc]
        _ = t * e.val * star t * (((star s * s) * (star s * s)) * (t * star t)) := by
            rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents t)
              (star_mul_self_mem_idempotents s)]; simp only [mul_assoc]
        _ = t * (e.val * (star t * (star s * s) * t)) * star t := by
            rw [mem_idempotents_iff.mp (star_mul_self_mem_idempotents s)]; simp only [mul_assoc]
        _ = t * e.val * star t := by rw [he_st_eq]
    · simpa only [star_mul, mul_assoc] using hgv
  · rintro ⟨f, ⟨he_t, hfv⟩, hf_s, hgv⟩
    have het := Semigroup.IdempotentPoset.le_iff.mp he_t
    have hfs := Semigroup.IdempotentPoset.le_iff_mul_eq_left.mp hf_s
    refine ⟨?_, by rw [hgv, hfv]; simp only [star_mul, mul_assoc]⟩
    rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    calc e.val * (star (s * t) * (s * t))
        = ((star t * t) * e.val) * (star t * (star s * s) * t) := by
          rw [het.2]; simp only [star_mul, mul_assoc]
      _ = star t * ((t * e.val * star t) * (star s * s)) * t := by simp only [mul_assoc]
      _ = star t * f.val * t := by rw [← hfv, hfs]
      _ = ((star t * t) * e.val) * (star t * t) := by rw [hfv]; simp only [mul_assoc]
      _ = e.val := by rw [het.2, het.1]
end MunnPartialPerm

/-- The **Munn representation** $\delta : S \to_{\mathrm{n}*} \Sigma(E(S))$ mapping each $s \in S$
to conjugation by $s$ on the idempotent semilattice `Semigroup.IdempotentPoset S`. -/
@[expose] noncomputable def munnRepHom (S : Type*) [InverseSemigroup S] :
    S →ₙ* semilatticePartialIso (Semigroup.IdempotentPoset S) where
  toFun s := ⟨MulOpposite.op (munnPartialPerm s), isOrderIdealIso_munnPartialPerm s⟩
  map_mul' s t := Subtype.ext (MulOpposite.unop_injective (munnPartialPerm_mul s t))

section MunnRepHomAPI
variable {S : Type*} [InverseSemigroup S]
lemma munnRepHom_def (s : S) :
    munnRepHom S s =
      ⟨MulOpposite.op (munnPartialPerm s), isOrderIdealIso_munnPartialPerm s⟩ := rfl

@[simp, grind =] lemma unop_coe_munnRepHom (s : S) :
    (munnRepHom S s).val.unop = munnPartialPerm s := rfl

/-- The domain of `(munnRepHom S s).1.unop` is the principal ideal $\downarrow (s^* s)$. -/
theorem munnRepHom_dom (s : S) :
    (munnRepHom S s).val.unop.dom = Set.Iic ⟨star s * s, star_mul_self_mem_idempotents s⟩ :=
  dom_munnPartialPerm s

/-- The range of `(munnRepHom S s).1.unop` is the principal ideal $\downarrow (s s^*)$. -/
theorem munnRepHom_ran (s : S) :
    (munnRepHom S s).val.unop.ran = Set.Iic ⟨s * star s, mul_star_self_mem_idempotents s⟩ :=
  ran_munnPartialPerm s

/-- The Munn representation preserves `star`. -/
@[simp, grind =] theorem munnRepHom_star (s : S) :
    munnRepHom S (star s) = star (munnRepHom S s) := map_star (munnRepHom S) s

/-- On an idempotent $e \in E(S)$, the Munn representation acts as the partial identity on the
principal ideal $\downarrow e$. -/
theorem munnRepHom_idempotent {e : S} (he : e ∈ idempotents S) :
    (munnRepHom S e).val = MulOpposite.op (PartialPerm.partialId (Set.Iic ⟨e, he⟩)) := by
  refine MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun a b ↦ ?_)
  rw [unop_coe_munnRepHom, toPEquiv_munnPartialPerm, mem_munnPEquiv_iff,
    MulOpposite.unop_op, PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_Iic]
  have hee : (⟨star e * e, star_mul_self_mem_idempotents e⟩ : Semigroup.IdempotentPoset S) =
      ⟨e, he⟩ := Semigroup.IdempotentPoset.ext <| by
    dsimp only; rw [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he]
  rw [hee]
  constructor
  · rintro ⟨ha, hbv⟩
    have had := Semigroup.IdempotentPoset.le_iff.mp ha
    exact ⟨ha, Semigroup.IdempotentPoset.ext
      (by rw [hbv, star_eq_self_of_mem_idempotents he, had.2, had.1])⟩
  · rintro ⟨ha, rfl⟩
    have had := Semigroup.IdempotentPoset.le_iff.mp ha
    exact ⟨ha, by rw [star_eq_self_of_mem_idempotents he, had.2, had.1]⟩

/-- Evaluation of `(munnRepHom S s).1.unop` on an idempotent $e \le s^* s$. -/
theorem munnRepHom_apply (s : S) {e : Semigroup.IdempotentPoset S}
    (he : e ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩) :
    (munnRepHom S s).val.unop.toPEquiv e =
      some ⟨s * e.val * star s, conj_idempotent_isIdempotentElem s e⟩ :=
  munnPEquiv_apply_of_le he
end MunnRepHomAPI

end MunnRepresentation

/-! ### 4. O'Carroll's Codirectedness Criterion for Order-Ideal Actions -/

section OCarrollCodirectedness

/-- **O'Carroll's codirectedness criterion**: for an action `φ : T →ₙ* semilatticePartialIso X`
of an inverse semigroup `T` on a preorder `X` and a downward-directed order ideal `Y ⊆ X`
generating `X` under `T`, the preorder `X` is downward-directed (`IsCodirectedOrder X`) with
every `φ t` having nonempty domain if and only if the restriction of every `φ t` to `Y` has
nonempty domain. -/
theorem isCodirected_and_dom_nonempty_iff_restrict_dom_nonempty
    {T : Type*} [InverseSemigroup T] {X : Type*} [Preorder X]
    (φ : T →ₙ* semilatticePartialIso X) {Y : Set X} (hY : IsLowerSet Y)
    (hY_dir : DirectedOn (· ≥ ·) Y)
    (hTY : ∀ x : X, ∃ t : T, ∃ y ∈ Y, x ∈ (φ t).val.unop.toPEquiv y) :
    (IsCodirectedOrder X ∧ ∀ t : T, (φ t).val.unop.dom.Nonempty) ↔
      ∀ t : T, (PartialPerm.restrictSet Y (φ t).val.unop).dom.Nonempty := by
  constructor
  · rintro ⟨hdir, hdom⟩ t
    rcases hdom t with ⟨x, hx⟩
    rcases hTY x with ⟨_, y, hyY, _⟩
    rcases exists_le_le x y with ⟨z, hzx, hzy⟩
    have hz_dom : z ∈ (φ t).val.unop.dom := (φ t).property.isLowerSet_dom hzx hx
    have hzY : z ∈ Y := hY hzy hyY
    set w₀ := (φ t).val.unop.applyOfMemDom hz_dom
    have hw₀_mem : w₀ ∈ (φ t).val.unop.toPEquiv z := (φ t).val.unop.applyOfMemDom_mem hz_dom
    rcases exists_le_le w₀ y with ⟨w, hww₀, hwy⟩
    have hw_ran : w ∈ (φ t).val.unop.ran :=
      (φ t).property.isLowerSet_ran hww₀ (PartialPerm.mem_ran_iff.mpr ⟨z, hw₀_mem⟩)
    have hwY : w ∈ Y := hY hwy hyY
    set z' := (φ t).val.unop.symmApplyOfMemRan hw_ran
    have hz'_mem : w ∈ (φ t).val.unop.toPEquiv z' := (φ t).val.unop.symmApplyOfMemRan_mem hw_ran
    have hz'Y : z' ∈ Y := hY (((φ t).property.le_iff hz'_mem hw₀_mem).mpr hww₀) hzY
    exact ⟨⟨z', hz'Y⟩, PartialPerm.mem_dom_iff.mpr
      ⟨⟨w, hwY⟩, (PartialPerm.mem_restrictSet_iff Y (φ t).val.unop).mpr hz'_mem⟩⟩
  · intro hres
    refine ⟨⟨fun x₁ x₂ ↦ ?_⟩, fun t ↦ ?_⟩
    · rcases hTY x₁ with ⟨t₁, y₁, hy₁Y, hx₁⟩
      rcases hTY x₂ with ⟨t₂, y₂, hy₂Y, hx₂⟩
      rcases hres (star t₂ * t₁) with ⟨z, hz_dom⟩
      rcases PartialPerm.mem_dom_iff.mp hz_dom with ⟨w, hw_res⟩
      have hw_prod : (w : X) ∈ (φ (star t₂ * t₁)).val.unop.toPEquiv (z : X) :=
        (PartialPerm.mem_restrictSet_iff Y (φ (star t₂ * t₁)).val.unop).mp hw_res
      have hφ_prod : (φ (star t₂ * t₁)).val = star (φ t₂).val * (φ t₁).val := by
        rw [map_mul, map_star, InverseSubsemigroup.coe_mul, InverseSubsemigroup.coe_star]
      rw [hφ_prod, PartialPerm.mem_unop_mul_iff] at hw_prod
      rcases hw_prod with ⟨u, hu₁, hu₂'⟩
      have hu₂ : u ∈ (φ t₂).val.unop.toPEquiv (w : X) := by
        rw [MulOpposite.unop_star, PartialPerm.toPEquiv_star] at hu₂'
        exact (PEquiv.mem_iff_mem (φ t₂).val.unop.toPEquiv).mp hu₂'
      rcases hY_dir y₁ hy₁Y z.val z.property with ⟨a, haY, hay₁, haz⟩
      have ha_dom : a ∈ (φ t₁).val.unop.dom :=
        (φ t₁).property.isLowerSet_dom haz (PartialPerm.mem_dom_iff.mpr ⟨u, hu₁⟩)
      rcases PartialPerm.mem_dom_iff.mp ha_dom with ⟨u', hu'⟩
      have hu'x₁ : u' ≤ x₁ := ((φ t₁).property.le_iff hu' hx₁).mp hay₁
      have hu'u : u' ≤ u := ((φ t₁).property.le_iff hu' hu₁).mp haz
      have hu'_ran : u' ∈ (φ t₂).val.unop.ran :=
        (φ t₂).property.isLowerSet_ran hu'u (PartialPerm.mem_ran_iff.mpr ⟨w.val, hu₂⟩)
      rcases PartialPerm.mem_ran_iff.mp hu'_ran with ⟨b, hb⟩
      have hbY : b ∈ Y := hY (((φ t₂).property.le_iff hb hu₂).mpr hu'u) w.property
      rcases hY_dir b hbY y₂ hy₂Y with ⟨c, _, hcb, hcy₂⟩
      have hc_dom : c ∈ (φ t₂).val.unop.dom :=
        (φ t₂).property.isLowerSet_dom hcy₂ (PartialPerm.mem_dom_iff.mpr ⟨x₂, hx₂⟩)
      rcases PartialPerm.mem_dom_iff.mp hc_dom with ⟨x, hx⟩
      exact ⟨x, (((φ t₂).property.le_iff hx hb).mp hcb).trans hu'x₁,
        ((φ t₂).property.le_iff hx hx₂).mp hcy₂⟩
    · rcases hres t with ⟨y, hy_dom⟩
      rcases PartialPerm.mem_dom_iff.mp hy_dom with ⟨y', hy'⟩
      exact ⟨y.val, PartialPerm.mem_dom_iff.mpr
        ⟨y'.val, (PartialPerm.mem_restrictSet_iff Y (φ t).val.unop).mp hy'⟩⟩

end OCarrollCodirectedness

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness on `ℕ`: `partialId (Set.Iic 1)` is an order-ideal
isomorphism. -/
theorem PartialPerm.isOrderIdealIso_partialId_Iic_one :
    (PartialPerm.partialId (Set.Iic (1 : ℕ))).IsOrderIdealIso :=
  PartialPerm.IsOrderIdealIso.partialId_of_isLowerSet (IsLowerSet.Iic (1 : ℕ))

/-- Negative `[Nontrivial]` witness on `ℕ`: `partialId {1}` is not an order-ideal isomorphism
because `{1}` is not a lower set in `ℕ`. -/
theorem PartialPerm.not_isOrderIdealIso_partialId_singleton_one :
    ¬ (PartialPerm.partialId ({1} : Set ℕ)).IsOrderIdealIso := by
  intro h
  have h1 : (1 : ℕ) ∈ (PartialPerm.partialId ({1} : Set ℕ)).dom := by
    simp only [PartialPerm.dom_partialId, Set.mem_singleton_iff]
  have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := by
    simpa only [PartialPerm.dom_partialId] using h.isLowerSet_dom (Nat.zero_le 1) h1
  exact absurd h0 (by decide)

/-- Positive `[Nontrivial]` witness for `munnRepHom` on `Semigroup.InfSemigroup Bool`: the images
of `false` and `true` under the Munn representation are distinct. -/
theorem munnRepHom_infSemigroup_bool_ne :
    munnRepHom (Semigroup.InfSemigroup Bool) ⟨false⟩ ≠
      munnRepHom (Semigroup.InfSemigroup Bool) ⟨true⟩ := by
  intro h
  have hdom : (munnRepHom (Semigroup.InfSemigroup Bool) ⟨false⟩).val.unop.dom =
      (munnRepHom (Semigroup.InfSemigroup Bool) ⟨true⟩).val.unop.dom := by rw [h]
  let t : Semigroup.IdempotentPoset (Semigroup.InfSemigroup Bool) :=
    ⟨⟨true⟩, Semigroup.InfSemigroup.mem_idempotents _⟩
  have ht_mem : t ∈ (munnRepHom (Semigroup.InfSemigroup Bool) ⟨true⟩).val.unop.dom := by
    rw [munnRepHom_dom, Set.mem_Iic, Semigroup.IdempotentPoset.le_iff_mul_eq_left]; rfl
  rw [← hdom, munnRepHom_dom, Set.mem_Iic, Semigroup.IdempotentPoset.le_iff_mul_eq_left] at ht_mem
  exact absurd (congrArg Semigroup.InfSemigroup.val ht_mem) (by decide)

/-- Positive `[Nontrivial]` witness for `munnRepHom` on `PartialPerm ℕ`: the shift `shift01`
transports the idempotent `id1` to `id0`. -/
theorem munnRepHom_partialPerm_shift01_id1 :
    (⟨PartialPerm.id0, PartialPerm.id0_mem_idempotents⟩ :
        Semigroup.IdempotentPoset (PartialPerm ℕ)) ∈
      (munnRepHom (PartialPerm ℕ) PartialPerm.shift01).val.unop.toPEquiv
        ⟨PartialPerm.id1, PartialPerm.id1_mem_idempotents⟩ := by
  rw [unop_coe_munnRepHom, toPEquiv_munnPartialPerm, mem_munnPEquiv_iff]
  have hsmul : star PartialPerm.shift01 * PartialPerm.shift01 = PartialPerm.id1 := by
    rw [PartialPerm.star_shift01]; exact PartialPerm.ext (PEquiv.single_trans_single 1 0 1)
  have hconj : PartialPerm.shift01 * PartialPerm.id1 * star PartialPerm.shift01 =
      PartialPerm.id0 := by
    rw [PartialPerm.star_shift01]
    have h1 : PartialPerm.shift01 * PartialPerm.id1 = PartialPerm.shift01 :=
      PartialPerm.ext (PEquiv.single_trans_single 0 1 1)
    rw [h1]; exact PartialPerm.ext (PEquiv.single_trans_single 0 1 0)
  refine ⟨?_, hconj.symm⟩
  rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]; dsimp only; rw [hsmul]
  exact PartialPerm.id1_mem_idempotents

end NontrivialWitnesses

end InverseSemigroup
