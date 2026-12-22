module

public import PaperLib.RingTheory.NonUnitalSubring.Idealizer
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.GroupTheory.CommutingProbability

/-!
# Commuting and Product-Zero Probabilities in Non-Unital Rings and Lie Rings

This module develops commuting probability and product-zero probability infrastructure for
associative non-unital rings and Lie rings, together with the underlying additive centralizer,
bracket-range, and annihilator index dualities:

1. **Non-unital associative-to-Lie bridge** (`PaperLib.LieRing.ofNonUnitalRing`): equips any
   `NonUnitalRing R` with a `LieRing R` structure under the commutator bracket
   `⁅x, y⁆ = x * y - y * x`, generalizing `_root_.LieRing.ofAssociativeRing` from unital rings to
   non-unital rings (`PaperLib.LieRing.ofNonUnitalRing_bracket`,
   `PaperLib.LieRing.lie_eq_zero_iff_commute`).
2. **Lie-ring centralizers and bracket-range index duality** (`PaperLib.LieRing.centralizer`,
   `PaperLib.LieRing.bracketLeftHom`, `PaperLib.LieRing.bracketRange`): defines the additive
   centralizer subgroup $C_L(S) = \{y \in L \mid \forall x \in S,\, [x, y] = 0\}$, establishes its
   lattice and additive-closure properties, proves `PaperLib.LieRing.quotientCentralizerAddEquiv`
   and `(centralizer {a}).index = Nat.card (bracketRange a)`, shows that `centralizer {a}`
   stabilizes `bracketRange a` (`PaperLib.LieRing.lie_mem_bracketRange_of_mem_centralizer`), and
   proves `(centralizer (bracketRange a : Set L)).index ≤ M * M ^ M` whenever
   `(centralizer {a}).FiniteIndex` and `(centralizer {a}).index ≤ M`
   (`PaperLib.LieRing.finiteIndex_centralizer_bracketRange`,
   `PaperLib.LieRing.index_centralizer_bracketRange_le`).
3. **Associative-ring annihilator-index and principal-product duality**
   (`PaperLib.Ring.mulRightHom`, `PaperLib.Ring.mulRightRange`, `PaperLib.Ring.mulLeftHom`,
   `PaperLib.Ring.mulLeftRange`): identifies the quotients
   $R / \mathrm{ann}_{\mathrm{R}}(\{a\}) \cong aR$ and
   $R / \mathrm{ann}_{\mathrm{L}}(\{a\}) \cong Ra$
   (`PaperLib.Ring.quotientRightAnnihilatorAddEquiv`,
   `PaperLib.Ring.quotientLeftAnnihilatorAddEquiv`), proving
   `PaperLib.Ring.index_rightAnnihilator_singleton` and
   `PaperLib.Ring.index_leftAnnihilator_singleton`.
4. **Commuting probability of Lie rings and associative bridges** (`PaperLib.LieRing.commProb`):
   defines
   $\mathrm{cp}_{\mathrm{Lie}}(L) = |\{(x, y) \in L^2 \mid [x, y] = 0\}| / |L|^2 \in \mathbb{Q}$,
   establishes positivity, upper bound $1$, characterization of $\mathrm{cp}_{\mathrm{Lie}}(L) = 1$
   by `IsLieAbelian L`, product multiplicativity, `LieEquiv` invariance, fiberwise centralizer
   counting, and agreement with Mathlib's `_root_.commProb` on any `NonUnitalRing R`
   (`PaperLib.Ring.commProb_eq_lieRing_commProb`,
   `PaperLib.Ring.commProb_eq_card_lie_eq_zero_div`).
5. **Zero rings and product-zero probability** (`PaperLib.Ring.IsZeroRing`,
   `PaperLib.Ring.zeroProb`): defines zero rings ($xy = 0$ for all $x, y$) and product-zero
   probability
   $\mathrm{zp}(R) = |\{(x, y) \in R^2 \mid xy = 0\}| / |R|^2 \in \mathbb{Q}$, proves positivity,
   upper bound $1$, characterization of $\mathrm{zp}(R) = 1$ by `PaperLib.Ring.IsZeroRing R`,
   product and opposite invariance, `MulEquiv` and `RingEquiv` invariance,
   `PaperLib.LieRing.zeroProb_commutatorRing`, and fiberwise right/left annihilator counting
   formulas.
6. **Concrete finite ring and matrix witnesses**: evaluates
   $\mathrm{zp}(\mathbb{Z}/4\mathbb{Z}) = 1/2$, constructs the nontrivial finite zero ring
   `PaperLib.Matrix.strictlyUpperTriangular2ZMod2` of strictly upper-triangular $2 \times 2$
   matrices over $\mathbb{F}_2$ with $\mathrm{zp} = 1$, and proves
   $0 < \mathrm{zp}(M_2(\mathbb{F}_2)) < 1$ and $0 < \mathrm{cp}(M_2(\mathbb{F}_2)) < 1$.

## Main declarations

- `PaperLib.LieRing.ofNonUnitalRing`, `PaperLib.LieRing.ofNonUnitalRing_bracket`,
  `PaperLib.LieRing.lie_eq_zero_iff_commute`.
- `PaperLib.LieRing.centralizer`, `PaperLib.LieRing.centralizer_def`,
  `PaperLib.LieRing.mem_centralizer_iff`, `PaperLib.LieRing.mem_centralizer_singleton_iff`,
  `PaperLib.LieRing.mem_centralizer_singleton_iff'`, `PaperLib.LieRing.centralizer_empty`,
  `PaperLib.LieRing.centralizer_singleton_zero`, `PaperLib.LieRing.centralizer_union`,
  `PaperLib.LieRing.centralizer_iUnion`, `PaperLib.LieRing.centralizer_anti`,
  `PaperLib.LieRing.centralizer_closure`, `PaperLib.LieRing.lie_mem_centralizer`.
- `PaperLib.LieRing.bracketLeftHom`, `PaperLib.LieRing.bracketLeftHom_def`,
  `PaperLib.LieRing.bracketLeftHom_apply`, `PaperLib.LieRing.bracketRange`,
  `PaperLib.LieRing.bracketRange_def`, `PaperLib.LieRing.coe_bracketRange`,
  `PaperLib.LieRing.mem_bracketRange_iff`, `PaperLib.LieRing.ker_bracketLeftHom`,
  `PaperLib.LieRing.quotientCentralizerAddEquiv`,
  `PaperLib.LieRing.quotientCentralizerAddEquiv_mk`, `PaperLib.LieRing.index_centralizer_singleton`,
  `PaperLib.LieRing.finiteIndex_centralizer_singleton_iff`,
  `PaperLib.LieRing.lie_mem_bracketRange_of_mem_centralizer`,
  `PaperLib.LieRing.relIndex_centralizer_bracketRange_le`,
  `PaperLib.LieRing.finiteIndex_centralizer_bracketRange`,
  `PaperLib.LieRing.index_centralizer_bracketRange_le_self`,
  `PaperLib.LieRing.index_centralizer_bracketRange_le`.
- `PaperLib.Ring.mulRightHom`, `PaperLib.Ring.mulRightHom_def`, `PaperLib.Ring.mulRightHom_apply`,
  `PaperLib.Ring.mulRightRange`, `PaperLib.Ring.mulRightRange_def`,
  `PaperLib.Ring.coe_mulRightRange`, `PaperLib.Ring.mem_mulRightRange_iff`,
  `PaperLib.Ring.ker_mulRightHom`, `PaperLib.Ring.quotientRightAnnihilatorAddEquiv`,
  `PaperLib.Ring.quotientRightAnnihilatorAddEquiv_mk`,
  `PaperLib.Ring.index_rightAnnihilator_singleton`,
  `PaperLib.Ring.finiteIndex_rightAnnihilator_singleton_iff`, `PaperLib.Ring.mulLeftHom`,
  `PaperLib.Ring.mulLeftHom_def`, `PaperLib.Ring.mulLeftHom_apply`, `PaperLib.Ring.mulLeftRange`,
  `PaperLib.Ring.mulLeftRange_def`, `PaperLib.Ring.coe_mulLeftRange`,
  `PaperLib.Ring.mem_mulLeftRange_iff`, `PaperLib.Ring.ker_mulLeftHom`,
  `PaperLib.Ring.quotientLeftAnnihilatorAddEquiv`,
  `PaperLib.Ring.quotientLeftAnnihilatorAddEquiv_mk`,
  `PaperLib.Ring.index_leftAnnihilator_singleton`,
  `PaperLib.Ring.finiteIndex_leftAnnihilator_singleton_iff`.
- `PaperLib.LieRing.commProb`, `PaperLib.LieRing.commProb_def`,
  `PaperLib.LieRing.commProb_eq_zero_of_infinite`, `PaperLib.LieRing.commProb_nonneg`,
  `PaperLib.LieRing.commProb_pos`, `PaperLib.LieRing.commProb_le_one`,
  `PaperLib.LieRing.commProb_eq_one_iff`, `PaperLib.LieRing.commProb_eq_one`,
  `PaperLib.LieRing.commProb_prod`, `PaperLib.LieEquiv.commProb_eq`,
  `PaperLib.LieRing.card_commutingPairs_eq_sum_card_centralizer`,
  `PaperLib.LieRing.card_sq_mul_commProb_eq_sum_card_centralizer`,
  `PaperLib.Ring.commProb_eq_lieRing_commProb`,
  `PaperLib.Ring.commProb_eq_card_lie_eq_zero_div`.
- `PaperLib.Ring.IsZeroRing`, `PaperLib.Ring.isZeroRing_iff`, `PaperLib.Ring.zeroProb`,
  `PaperLib.Ring.zeroProb_def`, `PaperLib.Ring.zeroProb_eq_zero_of_infinite`,
  `PaperLib.Ring.zeroProb_nonneg`, `PaperLib.Ring.zeroProb_pos`, `PaperLib.Ring.zeroProb_le_one`,
  `PaperLib.Ring.zeroProb_eq_one_iff`, `PaperLib.Ring.zeroProb_eq_one`,
  `PaperLib.Ring.zeroProb_prod`, `PaperLib.MulEquiv.isZeroRing_iff`,
  `PaperLib.MulEquiv.zeroProb_eq`, `PaperLib.RingEquiv.isZeroRing_iff`,
  `PaperLib.RingEquiv.zeroProb_eq`, `PaperLib.Ring.zeroProb_mulOpposite`,
  `PaperLib.LieRing.zeroProb_commutatorRing`,
  `PaperLib.Ring.card_mulEqZeroPairs_eq_sum_card_rightAnnihilator`,
  `PaperLib.Ring.card_sq_mul_zeroProb_eq_sum_card_rightAnnihilator`,
  `PaperLib.Ring.card_mulEqZeroPairs_eq_sum_card_leftAnnihilator`,
  `PaperLib.Ring.card_sq_mul_zeroProb_eq_sum_card_leftAnnihilator`.
- `PaperLib.ZMod.not_isZeroRing_four`, `PaperLib.ZMod.zeroProb_four`,
  `PaperLib.Matrix.strictlyUpperTriangular2ZMod2`,
  `PaperLib.Matrix.coe_strictlyUpperTriangular2ZMod2`,
  `PaperLib.Matrix.mem_strictlyUpperTriangular2ZMod2_iff`,
  `PaperLib.Matrix.finite_strictlyUpperTriangular2ZMod2`,
  `PaperLib.Matrix.card_strictlyUpperTriangular2ZMod2`,
  `PaperLib.Matrix.zeroProb_strictlyUpperTriangular2ZMod2`,
  `PaperLib.Matrix.not_isMulCommutative_fin_two_zmod_two`,
  `PaperLib.Matrix.not_isZeroRing_fin_two_zmod_two`,
  `PaperLib.Matrix.zeroProb_fin_two_zmod_two_mem_Ioo`,
  `PaperLib.Matrix.commProb_fin_two_zmod_two_mem_Ioo`.

## References

* Pavel Shumyatsky, Matteo Vannacci, *Commuting and product-zero probability in finite rings*,
  arXiv:2307.12633 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open scoped BigOperators MulOpposite

private lemma natCard_subtype_eq_iff {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} = Nat.card α ↔ ∀ x : α, P x := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h x ↦ ?_, fun hall ↦ by simp [hall]⟩
  have huniv : Finset.univ.filter P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2

/-! ### 1. Non-unital associative-to-Lie bridge -/

namespace LieRing

section OfNonUnitalRing

/-- Every associative non-unital ring `R` carries a canonical `LieRing` structure with commutator
bracket `⁅x, y⁆ = x * y - y * x`, generalizing `_root_.LieRing.ofAssociativeRing` from `Ring` to
`NonUnitalRing`. -/
@[expose, instance_reducible]
def ofNonUnitalRing (R : Type*) [NonUnitalRing R] : _root_.LieRing R where
  add_lie _ _ _ := by simp only [_root_.Ring.lie_def, right_distrib, left_distrib]; abel
  lie_add _ _ _ := by simp only [_root_.Ring.lie_def, right_distrib, left_distrib]; abel
  lie_self _ := by simp only [_root_.Ring.lie_def, sub_self]
  leibniz_lie _ _ _ := by
    simp only [_root_.Ring.lie_def, mul_sub_left_distrib, mul_sub_right_distrib, mul_assoc]; abel

/-- In an associative non-unital ring `R`, the bracket `⁅x, y⁆` equals `x * y - y * x`. -/
theorem ofNonUnitalRing_bracket {R : Type*} [NonUnitalRing R] (x y : R) :
    ⁅x, y⁆ = x * y - y * x := rfl

/-- Two elements of an associative non-unital ring `R` have vanishing commutator bracket if and
only if they commute multiplicatively. -/
theorem lie_eq_zero_iff_commute {R : Type*} [NonUnitalRing R] {x y : R} :
    ⁅x, y⁆ = 0 ↔ Commute x y :=
  commute_iff_lie_eq.symm

end OfNonUnitalRing

/-! ### 2. Lie-ring centralizers and bracket-range index duality -/

section Centralizer

variable {L : Type*} [_root_.LieRing L]

/-- The additive centralizer subgroup $C_L(S) = \{y \in L \mid \forall x \in S,\, [x, y] = 0\}$
of a subset $S \subseteq L$ in a Lie ring $L$. -/
@[expose] def centralizer (S : Set L) : AddSubgroup L where
  carrier := {y : L | ∀ x ∈ S, ⁅x, y⁆ = 0}
  zero_mem' x _ := lie_zero x
  add_mem' {y₁ y₂} h₁ h₂ x hx := by rw [lie_add, h₁ x hx, h₂ x hx, add_zero]
  neg_mem' {y} hy x hx := by rw [lie_neg, hy x hx, neg_zero]

/-- Carrier unfolding of `PaperLib.LieRing.centralizer S`. -/
theorem centralizer_def (S : Set L) :
    (centralizer S : Set L) = {y : L | ∀ x ∈ S, ⁅x, y⁆ = 0} := rfl

/-- Membership in `PaperLib.LieRing.centralizer S`: `y ∈ centralizer S` iff `⁅x, y⁆ = 0` for all
`x ∈ S`. -/
theorem mem_centralizer_iff {S : Set L} {y : L} :
    y ∈ centralizer S ↔ ∀ x ∈ S, ⁅x, y⁆ = 0 := Iff.rfl

/-- Membership in the singleton centralizer `PaperLib.LieRing.centralizer {a}` via
`⁅a, y⁆ = 0`. -/
theorem mem_centralizer_singleton_iff {a y : L} :
    y ∈ centralizer ({a} : Set L) ↔ ⁅a, y⁆ = 0 := by simp [mem_centralizer_iff]

/-- Skew-symmetric membership characterization for `PaperLib.LieRing.centralizer {a}` via
`⁅y, a⁆ = 0`. -/
theorem mem_centralizer_singleton_iff' {a y : L} :
    y ∈ centralizer ({a} : Set L) ↔ ⁅y, a⁆ = 0 := by
  rw [mem_centralizer_singleton_iff, ← lie_skew y a, neg_eq_zero]

/-- The centralizer of the empty subset of a Lie ring is `⊤`. -/
@[simp] theorem centralizer_empty : centralizer (∅ : Set L) = ⊤ := by
  ext y; simp [mem_centralizer_iff]

/-- The centralizer of `{0}` in a Lie ring is `⊤`. -/
@[simp] theorem centralizer_singleton_zero : centralizer ({0} : Set L) = ⊤ := by
  ext y; simp [mem_centralizer_iff]

/-- `PaperLib.LieRing.centralizer` turns binary set unions into additive subgroup meets. -/
theorem centralizer_union (S T : Set L) :
    centralizer (S ∪ T) = centralizer S ⊓ centralizer T := by
  ext y
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

/-- `PaperLib.LieRing.centralizer` turns arbitrary indexed unions into indexed infima. -/
theorem centralizer_iUnion {ι : Sort*} (S : ι → Set L) :
    centralizer (⋃ i, S i) = ⨅ i, centralizer (S i) := by
  ext y
  simp only [mem_centralizer_iff, Set.mem_iUnion, AddSubgroup.mem_iInf, forall_exists_index]
  exact ⟨fun h i x hx ↦ h x i hx, fun h x i hx ↦ h i x hx⟩

/-- `PaperLib.LieRing.centralizer` reverses subset inclusion. -/
theorem centralizer_anti {S T : Set L} (hST : S ⊆ T) :
    centralizer T ≤ centralizer S := fun _ hy x hx ↦ hy x (hST hx)

/-- Passing from a subset `S` to the additive subgroup `AddSubgroup.closure S` it generates leaves
`PaperLib.LieRing.centralizer` unchanged. -/
@[simp] theorem centralizer_closure (S : Set L) :
    centralizer (AddSubgroup.closure S : Set L) = centralizer S := by
  refine le_antisymm (centralizer_anti AddSubgroup.subset_closure) fun y hy x hx ↦ ?_
  rw [SetLike.mem_coe] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem z hz => exact hy z hz
  | zero => exact zero_lie y
  | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
  | neg u _ hu => rw [neg_lie, hu, neg_zero]

/-- `PaperLib.LieRing.centralizer S` is closed under the Lie bracket (by the Jacobi identity):
if `y₁, y₂ ∈ centralizer S`, then `⁅y₁, y₂⁆ ∈ centralizer S`. -/
theorem lie_mem_centralizer {S : Set L} {y₁ y₂ : L}
    (h₁ : y₁ ∈ centralizer S) (h₂ : y₂ ∈ centralizer S) :
    ⁅y₁, y₂⁆ ∈ centralizer S := by
  rw [mem_centralizer_iff] at h₁ h₂ ⊢
  intro x hx
  rw [leibniz_lie x y₁ y₂, h₁ x hx, h₂ x hx, zero_lie, lie_zero, add_zero]

/-- The additive group endomorphism `x ↦ ⁅x, a⁆` induced by bracketing on the right with `a : L`. -/
@[expose] def bracketLeftHom (a : L) : L →+ L where
  toFun x := ⁅x, a⁆
  map_zero' := zero_lie a
  map_add' x y := add_lie x y a

/-- Unfolding equation for `PaperLib.LieRing.bracketLeftHom`. -/
theorem bracketLeftHom_def (a : L) :
    bracketLeftHom a =
      { toFun := fun x ↦ ⁅x, a⁆, map_zero' := zero_lie a, map_add' := fun x y ↦ add_lie x y a } :=
  rfl

/-- Evaluation of `PaperLib.LieRing.bracketLeftHom a` at `x : L`. -/
@[simp, grind =] theorem bracketLeftHom_apply (a x : L) : bracketLeftHom a x = ⁅x, a⁆ := rfl

/-- The principal bracket range $[L, a] = \{[x, a] \mid x \in L\}$ as an additive subgroup of
`L`. -/
@[expose] def bracketRange (a : L) : AddSubgroup L := (bracketLeftHom a).range

/-- Unfolding equation expressing `PaperLib.LieRing.bracketRange a` as
`(bracketLeftHom a).range`. -/
theorem bracketRange_def (a : L) : bracketRange a = (bracketLeftHom a).range := rfl

/-- Carrier set of `PaperLib.LieRing.bracketRange a`. -/
@[simp, norm_cast] theorem coe_bracketRange (a : L) :
    (bracketRange a : Set L) = {z : L | ∃ x : L, ⁅x, a⁆ = z} := rfl

/-- An element `z : L` belongs to `PaperLib.LieRing.bracketRange a` iff `∃ x : L, ⁅x, a⁆ = z`. -/
theorem mem_bracketRange_iff {a z : L} :
    z ∈ bracketRange a ↔ ∃ x : L, ⁅x, a⁆ = z := Iff.rfl

/-- The kernel of `PaperLib.LieRing.bracketLeftHom a` is `PaperLib.LieRing.centralizer {a}`. -/
theorem ker_bracketLeftHom (a : L) :
    (bracketLeftHom a).ker = centralizer ({a} : Set L) := by
  ext x; rw [AddMonoidHom.mem_ker, bracketLeftHom_apply, mem_centralizer_singleton_iff']

/-- Canonical additive group isomorphism `(L ⧸ centralizer {a}) ≃+ bracketRange a` induced by
`x ↦ ⁅x, a⁆`. -/
@[expose] noncomputable def quotientCentralizerAddEquiv (a : L) :
    (L ⧸ centralizer ({a} : Set L)) ≃+ bracketRange a :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_bracketLeftHom a).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (bracketLeftHom a))

/-- Evaluation of `PaperLib.LieRing.quotientCentralizerAddEquiv` on a coset
`QuotientAddGroup.mk x`. -/
@[simp] theorem quotientCentralizerAddEquiv_mk (a x : L) :
    quotientCentralizerAddEquiv a (QuotientAddGroup.mk x) = ⟨⁅x, a⁆, x, rfl⟩ := rfl

/-- The additive index of `PaperLib.LieRing.centralizer {a}` in `L` equals
`Nat.card (bracketRange a)`. -/
theorem index_centralizer_singleton (a : L) :
    (centralizer ({a} : Set L)).index = Nat.card (bracketRange a) :=
  Nat.card_congr (quotientCentralizerAddEquiv a).toEquiv

/-- `PaperLib.LieRing.centralizer {a}` has finite index in `L` if and only if `bracketRange a` is
finite. -/
theorem finiteIndex_centralizer_singleton_iff (a : L) :
    (centralizer ({a} : Set L)).FiniteIndex ↔ Finite (bracketRange a) :=
  (centralizer ({a} : Set L)).finiteIndex_iff_finite_quotient.trans
    (quotientCentralizerAddEquiv a).toEquiv.finite_iff

/-- Adjoint stabilization of `bracketRange a` by `centralizer {a}`: if `c ∈ centralizer {a}` and
`z ∈ bracketRange a`, then `⁅c, z⁆ ∈ bracketRange a`. -/
theorem lie_mem_bracketRange_of_mem_centralizer {a c z : L}
    (hc : c ∈ centralizer ({a} : Set L)) (hz : z ∈ bracketRange a) :
    ⁅c, z⁆ ∈ bracketRange a := by
  obtain ⟨x, rfl⟩ := mem_bracketRange_iff.mp hz
  have hca : ⁅c, a⁆ = 0 := mem_centralizer_singleton_iff'.mp hc
  exact mem_bracketRange_iff.mpr ⟨⁅c, x⁆, by rw [leibniz_lie c x a, hca, lie_zero, add_zero]⟩

private def centralizerBracketActionMap (a : L)
    (c : centralizer ({a} : Set L)) (v : bracketRange a) : bracketRange a :=
  ⟨⁅(c : L), (v : L)⁆, lie_mem_bracketRange_of_mem_centralizer c.property v.property⟩

private def quotientCentralizerToBracketEndo (a : L) :
    (centralizer ({a} : Set L) ⧸
        (centralizer (bracketRange a : Set L)).addSubgroupOf (centralizer ({a} : Set L))) →
      (bracketRange a → bracketRange a) :=
  Quotient.lift (centralizerBracketActionMap a) fun c₁ c₂ hrel ↦ by
    have hmem : -c₁ + c₂ ∈
        (centralizer (bracketRange a : Set L)).addSubgroupOf (centralizer ({a} : Set L)) :=
      QuotientAddGroup.leftRel_apply.mp hrel
    ext ⟨z, hz⟩
    have hz0 : ⁅z, -(c₁ : L) + (c₂ : L)⁆ = 0 :=
      mem_centralizer_iff.mp (AddSubgroup.mem_addSubgroupOf.mp hmem) z hz
    rw [lie_add, lie_neg, neg_add_eq_zero] at hz0
    change ⁅(c₁ : L), z⁆ = ⁅(c₂ : L), z⁆
    rw [← lie_skew (c₁ : L) z, ← lie_skew (c₂ : L) z, hz0]

private lemma injective_quotientCentralizerToBracketEndo (a : L) :
    Function.Injective (quotientCentralizerToBracketEndo a) := by
  refine Quotient.ind₂ fun c₁ c₂ h ↦ Quotient.sound (QuotientAddGroup.leftRel_apply.mpr ?_)
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add, AddSubgroup.coe_neg, mem_centralizer_iff]
  intro z hz
  have hv := congrArg (fun f ↦ (f ⟨z, hz⟩ : L)) h
  change ⁅(c₁ : L), z⁆ = ⁅(c₂ : L), z⁆ at hv
  rw [lie_add, lie_neg, lie_skew, hv, ← lie_skew z (c₂ : L), add_neg_cancel]

/-- When `centralizer {a}` has finite index $k = [L : C_L(\{a\})]$ in `L`, the relative index of
`centralizer (bracketRange a)` in `centralizer {a}` is at most $k^k$. -/
theorem relIndex_centralizer_bracketRange_le (a : L)
    [(centralizer ({a} : Set L)).FiniteIndex] :
    (centralizer (bracketRange a : Set L)).relIndex (centralizer ({a} : Set L)) ≤
      (centralizer ({a} : Set L)).index ^ (centralizer ({a} : Set L)).index := by
  classical
  have hfinB : Finite (bracketRange a) :=
    (finiteIndex_centralizer_singleton_iff a).mp inferInstance
  let _ := Fintype.ofFinite (bracketRange a)
  have hle :
      Nat.card (centralizer ({a} : Set L) ⧸
        (centralizer (bracketRange a : Set L)).addSubgroupOf (centralizer ({a} : Set L))) ≤
        Nat.card (bracketRange a → bracketRange a) :=
    Nat.card_le_card_of_injective (quotientCentralizerToBracketEndo a)
      (injective_quotientCentralizerToBracketEndo a)
  have hpi : Nat.card (bracketRange a → bracketRange a) =
      Nat.card (bracketRange a) ^ Nat.card (bracketRange a) := by
    rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card, index_centralizer_singleton, ← hpi]
  exact hle

/-- If `centralizer {a}` has finite index in `L`, then `centralizer (bracketRange a)` also has
finite index in `L`. -/
theorem finiteIndex_centralizer_bracketRange (a : L)
    [hC : (centralizer ({a} : Set L)).FiniteIndex] :
    (centralizer (bracketRange a : Set L)).FiniteIndex := by
  have hfinB : Finite (bracketRange a) :=
    (finiteIndex_centralizer_singleton_iff a).mp hC
  have hfinQ :
      Finite (centralizer ({a} : Set L) ⧸
        (centralizer (bracketRange a : Set L)).addSubgroupOf (centralizer ({a} : Set L))) :=
    Finite.of_injective (quotientCentralizerToBracketEndo a)
      (injective_quotientCentralizerToBracketEndo a)
  have hrel_ne : (centralizer (bracketRange a : Set L)).relIndex (centralizer ({a} : Set L)) ≠ 0 :=
    (@AddSubgroup.finiteIndex_of_finite_quotient _ _ _ hfinQ).index_ne_zero
  have hinf_fin : (centralizer (bracketRange a : Set L) ⊓ centralizer ({a} : Set L)).FiniteIndex :=
    ⟨by
      rw [AddSubgroup.index_inf]
      exact mul_ne_zero hrel_ne hC.index_ne_zero⟩
  exact @AddSubgroup.finiteIndex_of_le _ _ _ _ hinf_fin inf_le_left

/-- When `centralizer {a}` has finite index $k = [L : C_L(\{a\})]$ in `L`, the index of
`centralizer (bracketRange a)` in `L` is at most $k \cdot k^k$. -/
theorem index_centralizer_bracketRange_le_self (a : L)
    [hC : (centralizer ({a} : Set L)).FiniteIndex] :
    (centralizer (bracketRange a : Set L)).index ≤
      (centralizer ({a} : Set L)).index *
        (centralizer ({a} : Set L)).index ^ (centralizer ({a} : Set L)).index := by
  have hfinD : (centralizer (bracketRange a : Set L)).FiniteIndex :=
    finiteIndex_centralizer_bracketRange a
  have hinf_fin : (centralizer (bracketRange a : Set L) ⊓ centralizer ({a} : Set L)).FiniteIndex :=
    inferInstance
  have hle_inf :
      (centralizer (bracketRange a : Set L)).index ≤
        (centralizer (bracketRange a : Set L) ⊓ centralizer ({a} : Set L)).index :=
    @AddSubgroup.index_antitone _ _ _ _ inf_le_left hinf_fin
  calc (centralizer (bracketRange a : Set L)).index
      ≤ (centralizer (bracketRange a : Set L) ⊓ centralizer ({a} : Set L)).index := hle_inf
    _ = (centralizer (bracketRange a : Set L)).relIndex (centralizer ({a} : Set L)) *
          (centralizer ({a} : Set L)).index := AddSubgroup.index_inf
    _ = (centralizer ({a} : Set L)).index *
          (centralizer (bracketRange a : Set L)).relIndex (centralizer ({a} : Set L)) :=
        mul_comm _ _
    _ ≤ (centralizer ({a} : Set L)).index *
          (centralizer ({a} : Set L)).index ^ (centralizer ({a} : Set L)).index :=
        Nat.mul_le_mul_left _ (relIndex_centralizer_bracketRange_le a)

/-- If `centralizer {a}` has finite index in `L` bounded above by `M`, then
`centralizer (bracketRange a)` has index at most `M * M ^ M` in `L`. -/
theorem index_centralizer_bracketRange_le {a : L} {M : ℕ}
    [hC : (centralizer ({a} : Set L)).FiniteIndex]
    (hM : (centralizer ({a} : Set L)).index ≤ M) :
    (centralizer (bracketRange a : Set L)).index ≤ M * M ^ M := by
  have hk_pos : 0 < (centralizer ({a} : Set L)).index := hC.index_ne_zero.bot_lt
  have hM_pos : 0 < M := lt_of_lt_of_le hk_pos hM
  have hpow : (centralizer ({a} : Set L)).index ^ (centralizer ({a} : Set L)).index ≤ M ^ M :=
    (Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right hM_pos hM)
  exact (index_centralizer_bracketRange_le_self a).trans (Nat.mul_le_mul hM hpow)

end Centralizer

end LieRing

/-! ### 3. Associative-ring annihilator-index and principal-product duality -/

namespace Ring

section AnnihilatorIndexDuality

variable {R : Type*} [NonUnitalRing R]

/-- Additive group endomorphism `r ↦ a * r` (Mathlib's `AddMonoidHom.mulLeft a`), named for its
right-multiple image `aR` and right-annihilator kernel. -/
@[expose] def mulRightHom (a : R) : R →+ R where
  toFun r := a * r
  map_zero' := mul_zero a
  map_add' x y := mul_add a x y

/-- Unfolding equation for `PaperLib.Ring.mulRightHom`. -/
theorem mulRightHom_def (a : R) :
    mulRightHom a =
      { toFun := fun r ↦ a * r, map_zero' := mul_zero a, map_add' := fun x y ↦ mul_add a x y } :=
  rfl

/-- Evaluation of `PaperLib.Ring.mulRightHom a` at `r : R`. -/
@[simp, grind =] theorem mulRightHom_apply (a r : R) : mulRightHom a r = a * r := rfl

/-- The principal right-multiple additive subgroup $aR = \{a r \mid r \in R\}$ of `R`. -/
@[expose] def mulRightRange (a : R) : AddSubgroup R := (mulRightHom a).range

/-- Unfolding equation expressing `PaperLib.Ring.mulRightRange a` as `(mulRightHom a).range`. -/
theorem mulRightRange_def (a : R) : mulRightRange a = (mulRightHom a).range := rfl

/-- Carrier set of `PaperLib.Ring.mulRightRange a`. -/
@[simp, norm_cast] theorem coe_mulRightRange (a : R) :
    (mulRightRange a : Set R) = {z : R | ∃ r : R, a * r = z} := rfl

/-- An element `z : R` belongs to `PaperLib.Ring.mulRightRange a` iff `∃ r : R, a * r = z`. -/
theorem mem_mulRightRange_iff {a z : R} :
    z ∈ mulRightRange a ↔ ∃ r : R, a * r = z := Iff.rfl

/-- The kernel of `PaperLib.Ring.mulRightHom a` is the underlying additive subgroup of
`NonUnitalSubring.rightAnnihilator {a}`. -/
theorem ker_mulRightHom (a : R) :
    (mulRightHom a).ker = (NonUnitalSubring.rightAnnihilator ({a} : Set R)).toAddSubgroup := by
  ext r; simp [NonUnitalSubring.mem_rightAnnihilator_iff]

/-- Canonical additive group isomorphism
`(R ⧸ (NonUnitalSubring.rightAnnihilator {a}).toAddSubgroup) ≃+ mulRightRange a`
sending the coset of `r` to `a * r`. -/
@[expose] noncomputable def quotientRightAnnihilatorAddEquiv (a : R) :
    (R ⧸ (NonUnitalSubring.rightAnnihilator ({a} : Set R)).toAddSubgroup) ≃+ mulRightRange a :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_mulRightHom a).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (mulRightHom a))

/-- Evaluation of `PaperLib.Ring.quotientRightAnnihilatorAddEquiv` on a coset
`QuotientAddGroup.mk r`. -/
@[simp] theorem quotientRightAnnihilatorAddEquiv_mk (a r : R) :
    quotientRightAnnihilatorAddEquiv a (QuotientAddGroup.mk r) = ⟨a * r, r, rfl⟩ := rfl

/-- The additive index of `NonUnitalSubring.rightAnnihilator {a}` in `R` equals
`Nat.card (mulRightRange a)`. -/
theorem index_rightAnnihilator_singleton (a : R) :
    (NonUnitalSubring.rightAnnihilator ({a} : Set R)).toAddSubgroup.index =
      Nat.card (mulRightRange a) :=
  Nat.card_congr (quotientRightAnnihilatorAddEquiv a).toEquiv

/-- `NonUnitalSubring.rightAnnihilator {a}` has finite additive index in `R` if and only if
`mulRightRange a` is finite. -/
theorem finiteIndex_rightAnnihilator_singleton_iff (a : R) :
    (NonUnitalSubring.rightAnnihilator ({a} : Set R)).toAddSubgroup.FiniteIndex ↔
      Finite (mulRightRange a) :=
  AddSubgroup.finiteIndex_iff_finite_quotient.trans
    (quotientRightAnnihilatorAddEquiv a).toEquiv.finite_iff

/-- Additive group endomorphism `r ↦ r * a` (Mathlib's `AddMonoidHom.mulRight a`), named for its
left-multiple image `Ra` and left-annihilator kernel. -/
@[expose] def mulLeftHom (a : R) : R →+ R where
  toFun r := r * a
  map_zero' := zero_mul a
  map_add' x y := add_mul x y a

/-- Unfolding equation for `PaperLib.Ring.mulLeftHom`. -/
theorem mulLeftHom_def (a : R) :
    mulLeftHom a =
      { toFun := fun r ↦ r * a, map_zero' := zero_mul a, map_add' := fun x y ↦ add_mul x y a } :=
  rfl

/-- Evaluation of `PaperLib.Ring.mulLeftHom a` at `r : R`. -/
@[simp, grind =] theorem mulLeftHom_apply (a r : R) : mulLeftHom a r = r * a := rfl

/-- The principal left-multiple additive subgroup $Ra = \{r a \mid r \in R\}$ of `R`. -/
@[expose] def mulLeftRange (a : R) : AddSubgroup R := (mulLeftHom a).range

/-- Unfolding equation expressing `PaperLib.Ring.mulLeftRange a` as `(mulLeftHom a).range`. -/
theorem mulLeftRange_def (a : R) : mulLeftRange a = (mulLeftHom a).range := rfl

/-- Carrier set of `PaperLib.Ring.mulLeftRange a`. -/
@[simp, norm_cast] theorem coe_mulLeftRange (a : R) :
    (mulLeftRange a : Set R) = {z : R | ∃ r : R, r * a = z} := rfl

/-- An element `z : R` belongs to `PaperLib.Ring.mulLeftRange a` iff `∃ r : R, r * a = z`. -/
theorem mem_mulLeftRange_iff {a z : R} :
    z ∈ mulLeftRange a ↔ ∃ r : R, r * a = z := Iff.rfl

/-- The kernel of `PaperLib.Ring.mulLeftHom a` is the underlying additive subgroup of
`NonUnitalSubring.leftAnnihilator {a}`. -/
theorem ker_mulLeftHom (a : R) :
    (mulLeftHom a).ker = (NonUnitalSubring.leftAnnihilator ({a} : Set R)).toAddSubgroup := by
  ext r; simp [NonUnitalSubring.mem_leftAnnihilator_iff]

/-- Canonical additive group isomorphism
`(R ⧸ (NonUnitalSubring.leftAnnihilator {a}).toAddSubgroup) ≃+ mulLeftRange a`
sending the coset of `r` to `r * a`. -/
@[expose] noncomputable def quotientLeftAnnihilatorAddEquiv (a : R) :
    (R ⧸ (NonUnitalSubring.leftAnnihilator ({a} : Set R)).toAddSubgroup) ≃+ mulLeftRange a :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_mulLeftHom a).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (mulLeftHom a))

/-- Evaluation of `PaperLib.Ring.quotientLeftAnnihilatorAddEquiv` on a coset
`QuotientAddGroup.mk r`. -/
@[simp] theorem quotientLeftAnnihilatorAddEquiv_mk (a r : R) :
    quotientLeftAnnihilatorAddEquiv a (QuotientAddGroup.mk r) = ⟨r * a, r, rfl⟩ := rfl

/-- The additive index of `NonUnitalSubring.leftAnnihilator {a}` in `R` equals
`Nat.card (mulLeftRange a)`. -/
theorem index_leftAnnihilator_singleton (a : R) :
    (NonUnitalSubring.leftAnnihilator ({a} : Set R)).toAddSubgroup.index =
      Nat.card (mulLeftRange a) :=
  Nat.card_congr (quotientLeftAnnihilatorAddEquiv a).toEquiv

/-- `NonUnitalSubring.leftAnnihilator {a}` has finite additive index in `R` if and only if
`mulLeftRange a` is finite. -/
theorem finiteIndex_leftAnnihilator_singleton_iff (a : R) :
    (NonUnitalSubring.leftAnnihilator ({a} : Set R)).toAddSubgroup.FiniteIndex ↔
      Finite (mulLeftRange a) :=
  AddSubgroup.finiteIndex_iff_finite_quotient.trans
    (quotientLeftAnnihilatorAddEquiv a).toEquiv.finite_iff

end AnnihilatorIndexDuality

end Ring

/-! ### 4. Commuting probability of Lie rings and associative bridges -/

namespace LieRing

section CommProbBasic

/-- The commuting probability of a type `L` equipped with a bracket and zero, defined as the
fraction of pairs `(x, y) : L × L` satisfying `⁅x, y⁆ = 0` (and `0` when `L` is infinite). -/
@[expose] noncomputable def commProb (L : Type*) [Bracket L L] [Zero L] : ℚ :=
  Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } / (Nat.card L : ℚ) ^ 2

/-- Definitional unfolding of `PaperLib.LieRing.commProb`. -/
theorem commProb_def (L : Type*) [Bracket L L] [Zero L] :
    commProb L = Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } / (Nat.card L : ℚ) ^ 2 := rfl

/-- On an infinite type `L`, `PaperLib.LieRing.commProb L = 0`. -/
@[simp] theorem commProb_eq_zero_of_infinite {L : Type*} [Bracket L L] [Zero L] [Infinite L] :
    commProb L = 0 := by
  rw [commProb_def, Nat.card_eq_zero_of_infinite (α := L), Nat.cast_zero, zero_pow two_ne_zero,
    div_zero]

/-- `PaperLib.LieRing.commProb L` is always nonnegative. -/
theorem commProb_nonneg {L : Type*} [Bracket L L] [Zero L] : 0 ≤ commProb L :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- On any finite type `L` with a bracket and zero, `PaperLib.LieRing.commProb L ≤ 1`. -/
theorem commProb_le_one {L : Type*} [Bracket L L] [Zero L] [Finite L] : commProb L ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sq_nonneg (Nat.card L : ℚ))
  norm_cast; rw [sq, ← Nat.card_prod]; exact Finite.card_subtype_le _

end CommProbBasic

section CommProbLieRing

/-- On any finite Lie ring `L`, `0 < PaperLib.LieRing.commProb L`. -/
theorem commProb_pos {L : Type*} [_root_.LieRing L] [Finite L] : 0 < commProb L :=
  div_pos (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨(0, 0), lie_zero 0⟩⟩))
    (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)

/-- A finite Lie ring `L` satisfies `PaperLib.LieRing.commProb L = 1` if and only if `L` is
abelian (`IsLieAbelian L`). -/
theorem commProb_eq_one_iff {L : Type*} [_root_.LieRing L] [Finite L] :
    commProb L = 1 ↔ IsLieAbelian L := by
  have hden : ((Nat.card L : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  rw [commProb_def, div_eq_one_iff_eq hden, ← Nat.cast_pow, sq, ← Nat.card_prod, Nat.cast_inj,
    natCard_subtype_eq_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ h (x, y)⟩, fun h p ↦ trivial_lie_zero L L p.1 p.2⟩

/-- Every finite abelian Lie ring has commuting probability `1`. -/
theorem commProb_eq_one {L : Type*} [_root_.LieRing L] [Finite L] [IsLieAbelian L] :
    commProb L = 1 :=
  commProb_eq_one_iff.mpr ‹_›

/-- `PaperLib.LieRing.commProb` is multiplicative under direct products of Lie rings. -/
theorem commProb_prod (L₁ L₂ : Type*) [_root_.LieRing L₁] [_root_.LieRing L₂] :
    commProb (L₁ × L₂) = commProb L₁ * commProb L₂ := by
  simp_rw [commProb_def, div_mul_div_comm, Nat.card_prod, Nat.cast_mul, mul_pow, ← Nat.cast_mul,
    ← Nat.card_prod, LieAlgebra.Prod.bracket_apply, Prod.mk_eq_zero]
  congr 2
  exact Nat.card_congr
    ⟨fun x ↦ ⟨⟨⟨x.val.1.1, x.val.2.1⟩, x.property.1⟩, ⟨⟨x.val.1.2, x.val.2.2⟩, x.property.2⟩⟩,
      fun x ↦ ⟨⟨⟨x.1.val.1, x.2.val.1⟩, ⟨x.1.val.2, x.2.val.2⟩⟩, ⟨x.1.property, x.2.property⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

end CommProbLieRing

section CommProbFiberwise

variable {L : Type*} [_root_.LieRing L] [Fintype L]

/-- Fiberwise centralizer decomposition for the number of commuting pairs in a finite Lie ring `L`:
`Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } = ∑ x : L, Nat.card (centralizer {x})`. -/
theorem card_commutingPairs_eq_sum_card_centralizer :
    Nat.card { p : L × L // ⁅p.1, p.2⁆ = 0 } =
      ∑ x : L, Nat.card (centralizer ({x} : Set L)) := by
  have heqv : { p : L × L // ⁅p.1, p.2⁆ = 0 } ≃ Σ x : L, centralizer ({x} : Set L) :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, mem_centralizer_singleton_iff.mpr p.property⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.val), mem_centralizer_singleton_iff.mp q.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]

/-- Fiberwise centralizer formula for `PaperLib.LieRing.commProb` on a finite Lie ring `L`:
`(Nat.card L : ℚ) ^ 2 * commProb L = ∑ x : L, (Nat.card (centralizer {x}) : ℚ)`. -/
theorem card_sq_mul_commProb_eq_sum_card_centralizer :
    (Nat.card L : ℚ) ^ 2 * commProb L =
      ∑ x : L, (Nat.card (centralizer ({x} : Set L)) : ℚ) := by
  have hden : ((Nat.card L : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [commProb_def, mul_div_cancel₀ _ hden, card_commutingPairs_eq_sum_card_centralizer,
    Nat.cast_sum]

end CommProbFiberwise

end LieRing

namespace LieEquiv

/-- Isomorphic Lie algebras have equal `PaperLib.LieRing.commProb`. -/
theorem commProb_eq {R L₁ L₂ : Type*} [CommRing R] [_root_.LieRing L₁] [_root_.LieRing L₂]
    [LieAlgebra R L₁] [LieAlgebra R L₂] (e : L₁ ≃ₗ⁅R⁆ L₂) :
    LieRing.commProb L₁ = LieRing.commProb L₂ := by
  have hnum : Nat.card { p : L₁ × L₁ // ⁅p.1, p.2⁆ = 0 } =
      Nat.card { q : L₂ × L₂ // ⁅q.1, q.2⁆ = 0 } := by
    refine Nat.card_congr ((Equiv.prodCongr e.toLinearEquiv.toEquiv
      e.toLinearEquiv.toEquiv).subtypeEquiv fun p ↦ ?_)
    change ⁅p.1, p.2⁆ = 0 ↔ ⁅e p.1, e p.2⁆ = 0
    rw [← e.map_lie, ← map_zero e]
    exact e.injective.eq_iff.symm
  rw [LieRing.commProb_def, LieRing.commProb_def, hnum,
    Nat.card_congr e.toLinearEquiv.toEquiv]

end LieEquiv

namespace Ring

/-- On an associative non-unital ring `R`, `PaperLib.LieRing.commProb R` (with respect to the ring
commutator bracket `⁅x, y⁆ = x * y - y * x`) coincides with Mathlib's multiplicative commuting
probability `_root_.commProb R`. -/
theorem commProb_eq_lieRing_commProb (R : Type*) [NonUnitalRing R] :
    LieRing.commProb R = _root_.commProb R := by
  rw [LieRing.commProb_def, _root_.commProb_def]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ LieRing.lie_eq_zero_iff_commute)

/-- On an associative non-unital ring `R`, `_root_.commProb R` equals the ratio of pairs with
vanishing commutator bracket `⁅p.1, p.2⁆ = 0` to `(Nat.card R : ℚ) ^ 2`. -/
theorem commProb_eq_card_lie_eq_zero_div (R : Type*) [NonUnitalRing R] :
    _root_.commProb R = Nat.card { p : R × R // ⁅p.1, p.2⁆ = 0 } / (Nat.card R : ℚ) ^ 2 :=
  (commProb_eq_lieRing_commProb R).symm

end Ring

/-!
### 5. Product-zero probability (`PaperLib.Ring.zeroProb`) and zero rings
(`PaperLib.Ring.IsZeroRing`)
-/

namespace Ring

/-- A multiplicative type with zero `R` is a *zero ring* (trivial-multiplication magma) if every
product `x * y` equals `0`. -/
class IsZeroRing (R : Type*) [Mul R] [Zero R] : Prop where
  /-- Every product of two elements vanishes. -/
  mul_eq_zero (x y : R) : x * y = 0

/-- Elementwise characterization of `PaperLib.Ring.IsZeroRing R`. -/
theorem isZeroRing_iff {R : Type*} [Mul R] [Zero R] :
    IsZeroRing R ↔ ∀ x y : R, x * y = 0 :=
  ⟨fun h ↦ h.mul_eq_zero, fun h ↦ ⟨h⟩⟩

section ZeroProbBasic

/-- The product-zero probability of a type `R` equipped with multiplication and zero, defined as
the fraction of pairs `(x, y) : R × R` satisfying `x * y = 0` (and `0` when `R` is infinite). -/
@[expose] noncomputable def zeroProb (R : Type*) [Mul R] [Zero R] : ℚ :=
  Nat.card { p : R × R // p.1 * p.2 = 0 } / (Nat.card R : ℚ) ^ 2

/-- Definitional unfolding of `PaperLib.Ring.zeroProb`. -/
theorem zeroProb_def (R : Type*) [Mul R] [Zero R] :
    zeroProb R = Nat.card { p : R × R // p.1 * p.2 = 0 } / (Nat.card R : ℚ) ^ 2 := rfl

/-- On an infinite type `R`, `PaperLib.Ring.zeroProb R = 0`. -/
@[simp] theorem zeroProb_eq_zero_of_infinite {R : Type*} [Mul R] [Zero R] [Infinite R] :
    zeroProb R = 0 := by
  rw [zeroProb_def, Nat.card_eq_zero_of_infinite (α := R), Nat.cast_zero, zero_pow two_ne_zero,
    div_zero]

/-- `PaperLib.Ring.zeroProb R` is always nonnegative. -/
theorem zeroProb_nonneg {R : Type*} [Mul R] [Zero R] : 0 ≤ zeroProb R :=
  div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- On any finite `MulZeroClass R`, `0 < PaperLib.Ring.zeroProb R` (witnessed by `0 * 0 = 0`). -/
theorem zeroProb_pos {R : Type*} [MulZeroClass R] [Finite R] : 0 < zeroProb R :=
  div_pos (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨(0, 0), zero_mul 0⟩⟩))
    (pow_pos (Nat.cast_pos.mpr Finite.card_pos) 2)

/-- On any finite type `R` with multiplication and zero, `PaperLib.Ring.zeroProb R ≤ 1`. -/
theorem zeroProb_le_one {R : Type*} [Mul R] [Zero R] [Finite R] : zeroProb R ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (sq_nonneg (Nat.card R : ℚ))
  norm_cast; rw [sq, ← Nat.card_prod]; exact Finite.card_subtype_le _

/-- On any finite type `R` with multiplication and zero, `PaperLib.Ring.zeroProb R = 1` if and
only if `PaperLib.Ring.IsZeroRing R`. -/
theorem zeroProb_eq_one_iff {R : Type*} [Mul R] [Zero R] [Finite R] :
    zeroProb R = 1 ↔ IsZeroRing R := by
  have hne : Nonempty R := ⟨0⟩
  have hden : ((Nat.card R : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
  rw [zeroProb_def, div_eq_one_iff_eq hden, ← Nat.cast_pow, sq, ← Nat.card_prod, Nat.cast_inj,
    natCard_subtype_eq_iff, isZeroRing_iff]
  exact ⟨fun h x y ↦ h (x, y), fun h p ↦ h p.1 p.2⟩

/-- Every finite zero ring `R` satisfies `PaperLib.Ring.zeroProb R = 1`. -/
theorem zeroProb_eq_one {R : Type*} [Mul R] [Zero R] [Finite R] [hR : IsZeroRing R] :
    zeroProb R = 1 :=
  zeroProb_eq_one_iff.mpr hR

/-- `PaperLib.Ring.zeroProb` is multiplicative under direct products. -/
theorem zeroProb_prod (R S : Type*) [Mul R] [Zero R] [Mul S] [Zero S] :
    zeroProb (R × S) = zeroProb R * zeroProb S := by
  simp_rw [zeroProb_def, div_mul_div_comm, Nat.card_prod, Nat.cast_mul, mul_pow, ← Nat.cast_mul,
    ← Nat.card_prod, Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, Prod.fst_zero, Prod.snd_zero]
  congr 2
  exact Nat.card_congr
    ⟨fun x ↦ ⟨⟨⟨x.val.1.1, x.val.2.1⟩, x.property.1⟩, ⟨⟨x.val.1.2, x.val.2.2⟩, x.property.2⟩⟩,
      fun x ↦ ⟨⟨⟨x.1.val.1, x.2.val.1⟩, ⟨x.1.val.2, x.2.val.2⟩⟩, ⟨x.1.property, x.2.property⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Passing to the opposite multiplication `Rᵐᵒᵖ` leaves `PaperLib.Ring.zeroProb` unchanged. -/
@[simp]
theorem zeroProb_mulOpposite (R : Type*) [Mul R] [Zero R] :
    zeroProb Rᵐᵒᵖ = zeroProb R := by
  have hnum : Nat.card { p : Rᵐᵒᵖ × Rᵐᵒᵖ // p.1 * p.2 = 0 } =
      Nat.card { q : R × R // q.1 * q.2 = 0 } := by
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨(p.val.2.unop, p.val.1.unop), ?_⟩
        invFun := fun q ↦ ⟨(MulOpposite.op q.val.2, MulOpposite.op q.val.1), ?_⟩
        left_inv := fun _ ↦ Subtype.ext (Prod.ext (MulOpposite.op_unop _) (MulOpposite.op_unop _))
        right_inv := fun _ ↦
          Subtype.ext (Prod.ext (MulOpposite.unop_op _) (MulOpposite.unop_op _)) }
    · rw [← MulOpposite.unop_mul, p.property, MulOpposite.unop_zero]
    · rw [← MulOpposite.op_mul, q.property, MulOpposite.op_zero]
  rw [zeroProb_def, zeroProb_def, hnum, Nat.card_congr MulOpposite.opEquiv.symm]

end ZeroProbBasic

section ZeroProbFiberwise

variable {R : Type*} [NonUnitalRing R] [Fintype R]

/-- Fiberwise right-annihilator decomposition for the number of zero-product pairs in a finite
associative non-unital ring `R`:
`Nat.card { p : R × R // p.1 * p.2 = 0 } = ∑ x : R, Nat.card (rightAnnihilator {x})`. -/
theorem card_mulEqZeroPairs_eq_sum_card_rightAnnihilator :
    Nat.card { p : R × R // p.1 * p.2 = 0 } =
      ∑ x : R, Nat.card (NonUnitalSubring.rightAnnihilator ({x} : Set R)) := by
  have heqv : { p : R × R // p.1 * p.2 = 0 } ≃
      Σ x : R, NonUnitalSubring.rightAnnihilator ({x} : Set R) :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2,
        NonUnitalSubring.mem_rightAnnihilator_iff.mpr fun _ hz ↦
          (Set.mem_singleton_iff.mp hz) ▸ p.property⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.val),
        NonUnitalSubring.mem_rightAnnihilator_iff.mp q.2.property q.1 (Set.mem_singleton q.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]

/-- Fiberwise right-annihilator formula for `PaperLib.Ring.zeroProb` on a finite associative
non-unital ring `R`:
`(Nat.card R : ℚ) ^ 2 * zeroProb R = ∑ x : R, (Nat.card (rightAnnihilator {x}) : ℚ)`. -/
theorem card_sq_mul_zeroProb_eq_sum_card_rightAnnihilator :
    (Nat.card R : ℚ) ^ 2 * zeroProb R =
      ∑ x : R, (Nat.card (NonUnitalSubring.rightAnnihilator ({x} : Set R)) : ℚ) := by
  have hden : ((Nat.card R : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [zeroProb_def, mul_div_cancel₀ _ hden, card_mulEqZeroPairs_eq_sum_card_rightAnnihilator,
    Nat.cast_sum]

/-- Fiberwise left-annihilator decomposition for the number of zero-product pairs in a finite
associative non-unital ring `R`:
`Nat.card { p : R × R // p.1 * p.2 = 0 } = ∑ y : R, Nat.card (leftAnnihilator {y})`. -/
theorem card_mulEqZeroPairs_eq_sum_card_leftAnnihilator :
    Nat.card { p : R × R // p.1 * p.2 = 0 } =
      ∑ y : R, Nat.card (NonUnitalSubring.leftAnnihilator ({y} : Set R)) := by
  have heqv : { p : R × R // p.1 * p.2 = 0 } ≃
      Σ y : R, NonUnitalSubring.leftAnnihilator ({y} : Set R) :=
    { toFun := fun p ↦ ⟨p.val.2, ⟨p.val.1,
        NonUnitalSubring.mem_leftAnnihilator_iff.mpr fun _ hz ↦
          (Set.mem_singleton_iff.mp hz) ▸ p.property⟩⟩
      invFun := fun q ↦ ⟨(q.2.val, q.1),
        NonUnitalSubring.mem_leftAnnihilator_iff.mp q.2.property q.1 (Set.mem_singleton q.1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr heqv, Nat.card_sigma]

/-- Fiberwise left-annihilator formula for `PaperLib.Ring.zeroProb` on a finite associative
non-unital ring `R`:
`(Nat.card R : ℚ) ^ 2 * zeroProb R = ∑ y : R, (Nat.card (leftAnnihilator {y}) : ℚ)`. -/
theorem card_sq_mul_zeroProb_eq_sum_card_leftAnnihilator :
    (Nat.card R : ℚ) ^ 2 * zeroProb R =
      ∑ y : R, (Nat.card (NonUnitalSubring.leftAnnihilator ({y} : Set R)) : ℚ) := by
  have hden : ((Nat.card R : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [zeroProb_def, mul_div_cancel₀ _ hden, card_mulEqZeroPairs_eq_sum_card_leftAnnihilator,
    Nat.cast_sum]

end ZeroProbFiberwise

end Ring

namespace MulEquiv

private lemma map_zero_of_mulZeroClass {R S : Type*} [MulZeroClass R] [MulZeroClass S]
    (e : R ≃* S) : e 0 = 0 := by
  calc e 0 = e (0 * e.symm 0) := by rw [zero_mul]
    _ = e 0 * e (e.symm 0) := map_mul e _ _
    _ = 0 := by rw [e.apply_symm_apply, mul_zero]

/-- Multiplicative equivalences between `MulZeroClass` structures preserve
`PaperLib.Ring.IsZeroRing`. -/
theorem isZeroRing_iff {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Ring.IsZeroRing R ↔ Ring.IsZeroRing S := by
  rw [Ring.isZeroRing_iff, Ring.isZeroRing_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, h, map_zero_of_mulZeroClass]
  · exact e.injective (by rw [map_mul, h, map_zero_of_mulZeroClass])

/-- Multiplicative equivalences between `MulZeroClass` structures preserve
`PaperLib.Ring.zeroProb`. -/
theorem zeroProb_eq {R S : Type*} [MulZeroClass R] [MulZeroClass S] (e : R ≃* S) :
    Ring.zeroProb R = Ring.zeroProb S := by
  have hnum : Nat.card { p : R × R // p.1 * p.2 = 0 } =
      Nat.card { q : S × S // q.1 * q.2 = 0 } := by
    refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun p ↦ ?_)
    change p.1 * p.2 = 0 ↔ e p.1 * e p.2 = 0
    rw [← map_mul, ← map_zero_of_mulZeroClass e, e.injective.eq_iff]
  rw [Ring.zeroProb_def, Ring.zeroProb_def, hnum, Nat.card_congr e.toEquiv]

end MulEquiv

namespace RingEquiv

/-- Ring equivalences between additive-zero magmas preserve `PaperLib.Ring.IsZeroRing`. -/
theorem isZeroRing_iff {R S : Type*} [Mul R] [AddZeroClass R] [Mul S] [AddZeroClass S]
    (e : R ≃+* S) : Ring.IsZeroRing R ↔ Ring.IsZeroRing S := by
  rw [Ring.isZeroRing_iff, Ring.isZeroRing_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, ← map_mul, h, map_zero]
  · exact e.injective (by rw [map_mul, h, map_zero])

/-- Ring equivalences between additive-zero magmas preserve `PaperLib.Ring.zeroProb`. -/
theorem zeroProb_eq {R S : Type*} [Mul R] [AddZeroClass R] [Mul S] [AddZeroClass S]
    (e : R ≃+* S) : Ring.zeroProb R = Ring.zeroProb S := by
  have hnum : Nat.card { p : R × R // p.1 * p.2 = 0 } =
      Nat.card { q : S × S // q.1 * q.2 = 0 } := by
    refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun p ↦ ?_)
    change p.1 * p.2 = 0 ↔ e p.1 * e p.2 = 0
    rw [← map_mul, ← map_zero e, e.injective.eq_iff]
  rw [Ring.zeroProb_def, Ring.zeroProb_def, hnum, Nat.card_congr e.toEquiv]

end RingEquiv

namespace LieRing

/-- The product-zero probability of `CommutatorRing L` (whose multiplication is the Lie bracket on
`L`) coincides with `PaperLib.LieRing.commProb L`. -/
@[simp] theorem zeroProb_commutatorRing (L : Type*) [_root_.LieRing L] :
    Ring.zeroProb (CommutatorRing L) = commProb L := rfl

end LieRing

/-! ### 6. Concrete finite modular and matrix ring witnesses -/

namespace ZMod

/-- `ZMod 4` is not a zero ring since `1 * 1 = 1 ≠ 0`. -/
theorem not_isZeroRing_four : ¬ Ring.IsZeroRing (_root_.ZMod 4) := by
  intro h
  have h11 : (1 : _root_.ZMod 4) * 1 = 0 := Ring.IsZeroRing.mul_eq_zero 1 1
  revert h11; decide

/-- The product-zero probability of `ZMod 4` equals `1 / 2` ($8$ zero-product pairs out of $16$). -/
theorem zeroProb_four : Ring.zeroProb (_root_.ZMod 4) = 1 / 2 := by
  rw [Ring.zeroProb_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hnum : Fintype.card { p : _root_.ZMod 4 × _root_.ZMod 4 // p.1 * p.2 = 0 } = 8 := by decide
  have hden : Fintype.card (_root_.ZMod 4) = 4 := _root_.ZMod.card 4
  rw [hnum, hden]; norm_num

end ZMod

namespace Matrix

/-- The non-unital subring $N_2(\mathbb{F}_2) \subseteq M_2(\mathbb{F}_2)$ of strictly
upper-triangular $2 \times 2$ matrices over `ZMod 2`. -/
@[expose] def strictlyUpperTriangular2ZMod2 :
    NonUnitalSubring (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) where
  carrier := {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {M N} hM hN :=
    ⟨by rw [_root_.Matrix.add_apply, hM.1, hN.1, add_zero],
      by rw [_root_.Matrix.add_apply, hM.2.1, hN.2.1, add_zero],
      by rw [_root_.Matrix.add_apply, hM.2.2, hN.2.2, add_zero]⟩
  neg_mem' {M} hM :=
    ⟨by rw [_root_.Matrix.neg_apply, hM.1, neg_zero],
      by rw [_root_.Matrix.neg_apply, hM.2.1, neg_zero],
      by rw [_root_.Matrix.neg_apply, hM.2.2, neg_zero]⟩
  mul_mem' {M N} hM hN :=
    ⟨by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_two, hM.1, hN.2.1, zero_mul, mul_zero,
          add_zero],
      by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_two, hM.2.1, hM.2.2, zero_mul, zero_mul,
          add_zero],
      by
        rw [_root_.Matrix.mul_apply, Fin.sum_univ_two, hM.2.1, hM.2.2, zero_mul, zero_mul,
          add_zero]⟩

/-- Carrier set of `PaperLib.Matrix.strictlyUpperTriangular2ZMod2`. -/
@[simp, norm_cast] theorem coe_strictlyUpperTriangular2ZMod2 :
    (strictlyUpperTriangular2ZMod2 :
      Set (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2))) =
      {M | M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0} := rfl

/-- Membership characterization for `PaperLib.Matrix.strictlyUpperTriangular2ZMod2`. -/
@[grind =] theorem mem_strictlyUpperTriangular2ZMod2_iff
    {M : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)} :
    M ∈ strictlyUpperTriangular2ZMod2 ↔ M 0 0 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 0 := Iff.rfl

/-- `PaperLib.Matrix.strictlyUpperTriangular2ZMod2` is finite. -/
theorem finite_strictlyUpperTriangular2ZMod2 : Finite strictlyUpperTriangular2ZMod2 :=
  inferInstance

/-- `PaperLib.Matrix.strictlyUpperTriangular2ZMod2` is a nontrivial non-unital ring
($E_{0,1} \ne 0$). -/
@[expose] instance instNontrivialStrictlyUpperTriangular2ZMod2 :
    Nontrivial strictlyUpperTriangular2ZMod2 := by
  refine ⟨⟨0, ⟨_root_.Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : _root_.ZMod 2), ?_⟩, fun h ↦ ?_⟩⟩
  · rw [mem_strictlyUpperTriangular2ZMod2_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp
  · have h01 := congrFun (congrFun (Subtype.ext_iff.mp h) 0) 1; simp at h01

/-- Every product of two strictly upper-triangular $2 \times 2$ matrices over `ZMod 2` vanishes. -/
@[expose] instance instIsZeroRingStrictlyUpperTriangular2ZMod2 :
    Ring.IsZeroRing strictlyUpperTriangular2ZMod2 where
  mul_eq_zero M N := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [_root_.Matrix.mul_apply, Fin.sum_univ_two, M.property.1, M.property.2.1, M.property.2.2,
        N.property.1, N.property.2.1, N.property.2.2]

/-- `PaperLib.Matrix.strictlyUpperTriangular2ZMod2` has cardinality `2` (isomorphic to `ZMod 2` via
the `(0, 1)` entry). -/
theorem card_strictlyUpperTriangular2ZMod2 :
    Nat.card strictlyUpperTriangular2ZMod2 = 2 := by
  have heqv : strictlyUpperTriangular2ZMod2 ≃ _root_.ZMod 2 :=
    { toFun := fun M ↦ M.val 0 1
      invFun := fun b ↦ ⟨_root_.Matrix.single 0 1 b, by
        rw [mem_strictlyUpperTriangular2ZMod2_iff]; refine ⟨?_, ?_, ?_⟩ <;> simp⟩
      left_inv := fun M ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M.property.1, M.property.2.1, M.property.2.2]
      right_inv := fun b ↦ by simp }
  rw [Nat.card_congr heqv, Nat.card_zmod]

/-- Being a finite zero ring, `PaperLib.Matrix.strictlyUpperTriangular2ZMod2` has product-zero
probability `1`. -/
theorem zeroProb_strictlyUpperTriangular2ZMod2 :
    Ring.zeroProb strictlyUpperTriangular2ZMod2 = 1 :=
  Ring.zeroProb_eq_one

/-- The $2 \times 2$ matrix ring `Matrix (Fin 2) (Fin 2) (ZMod 2)` is non-commutative. -/
theorem not_isMulCommutative_fin_two_zmod_two :
    ¬ IsMulCommutative (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) := by
  intro h
  let e01 : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2) := _root_.Matrix.single 0 1 1
  let e10 : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2) := _root_.Matrix.single 1 0 1
  have hcomm : e01 * e10 = e10 * e01 := mul_comm' e01 e10
  have h00 : (e01 * e10) 0 0 = (e10 * e01) 0 0 := congrFun (congrFun hcomm 0) 0
  simp [e01, e10] at h00

/-- `Matrix (Fin 2) (Fin 2) (ZMod 2)` is not a zero ring since `1 * 1 = 1 ≠ 0`. -/
theorem not_isZeroRing_fin_two_zmod_two :
    ¬ Ring.IsZeroRing (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) := by
  intro h
  have h11 : (1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) * 1 = 0 :=
    Ring.IsZeroRing.mul_eq_zero 1 1
  rw [mul_one] at h11
  have h00 := congrFun (congrFun h11 0) 0; simp at h00

/-- The product-zero probability of `Matrix (Fin 2) (Fin 2) (ZMod 2)` lies strictly between `0`
and `1`. -/
theorem zeroProb_fin_two_zmod_two_mem_Ioo :
    0 < Ring.zeroProb (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) ∧
      Ring.zeroProb (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) < 1 :=
  ⟨Ring.zeroProb_pos,
    lt_of_le_of_ne Ring.zeroProb_le_one
      (mt Ring.zeroProb_eq_one_iff.mp not_isZeroRing_fin_two_zmod_two)⟩

/-- The commuting probability of `Matrix (Fin 2) (Fin 2) (ZMod 2)` lies strictly between `0` and
`1`. -/
theorem commProb_fin_two_zmod_two_mem_Ioo :
    0 < _root_.commProb (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) ∧
      _root_.commProb (_root_.Matrix (Fin 2) (Fin 2) (_root_.ZMod 2)) < 1 :=
  ⟨_root_.commProb_pos _,
    lt_of_le_of_ne (_root_.commProb_le_one _)
      (mt _root_.commProb_eq_one_iff.mp not_isMulCommutative_fin_two_zmod_two)⟩

end Matrix

end PaperLib
