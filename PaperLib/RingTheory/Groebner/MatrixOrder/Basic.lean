module

public import PaperLib.RingTheory.Groebner.UniversalBasis
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Data.Finsupp.MonomialOrder.Weight
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Multiplicative, Global, and Matrix Monomial Orders

Order-theoretic and matrix-realization infrastructure for monomial orders on `σ →₀ ℕ`:

1. `MonomialOrder.comapEquiv` pulls back a `MonomialOrder` along `τ ≃ σ`, and
   `MonomialOrder.exists_int_weight_on_finset` realizes finite comparisons via positive weights.
2. `IsMultiplicativeMonomialOrder` and `IsGlobalMonomialOrder` bridge to `MonomialOrder` via
   `MonomialOrder.toLT`, `MonomialOrder.ofGlobalMonomialOrder`, and
   `MonomialOrder.ofGlobalMonomialOrderOnSyn`.
3. `matrixMonomialLT M` compares via `toLex (M *ᵥ a) < toLex (M *ᵥ b)`, giving a multiplicative
   order when `M.mulVec` is injective (`IsUnit M.det`) and a global order iff
   `IsMatrixColumnFirstNonzeroPos M`.
4. `IsMultiplicativeMonomialOrder.exists_int_weight_on_finset` realizes finite comparisons of any
   multiplicative order by signed integer weights via Tucker's theorem.
5. `Fin 2` witnesses separate global, multiplicative non-global, and singular matrices.

## Main declarations

- `MonomialOrder.comapEquiv`, `MonomialOrder.comapEquiv_le_iff`,
  `MonomialOrder.comapEquiv_lt_iff`, `MonomialOrder.exists_int_weight_on_finset`
- `IsMultiplicativeMonomialOrder`, `IsGlobalMonomialOrder`, `MonomialOrder.toLT`,
  `MonomialOrder.ofGlobalMonomialOrder`, `MonomialOrder.ofGlobalMonomialOrder_lt_iff`,
  `MonomialOrder.ofGlobalMonomialOrder_le_iff`, `MonomialOrder.ofGlobalMonomialOrderOnSyn`,
  `MonomialOrder.ofGlobalMonomialOrderOnSyn_eq_self`, `IsGlobalMonomialOrder.wellFounded`
- `matrixMonomialLT`, `matrixMonomialLT_iff`, `matrixMonomialLT_iff_exists_row`,
  `isMultiplicativeMonomialOrder_matrixMonomialLT`, `matrixMonomialLT_neg_iff`,
  `IsMatrixColumnFirstNonzeroPos`, `isMatrixColumnFirstNonzeroPos_iff`,
  `isGlobalMonomialOrder_matrixMonomialLT_iff`
- `IsMultiplicativeMonomialOrder.exists_int_weight_on_finset`
- `matrixUpperTriangularFinTwo`, `matrixNonGlobalFinTwo`,
  `isGlobalMonomialOrder_matrixMonomialLT_upperTriangularFinTwo`,
  `not_isGlobalMonomialOrder_matrixMonomialLT_nonGlobalFinTwo`,
  `not_isMultiplicativeMonomialOrder_matrixMonomialLT_zero_fin_two`,
  `exists_nontrivial_matrixMonomialLT_separation`
-/

universe u v w

open scoped MonomialOrder

/-! ### 1. Monomial order relabeling and positive weight realization -/

@[expose] public section

namespace MonomialOrder

/-- Pull a monomial order `m` on `σ` back along an equivalence `e : τ ≃ σ` of variables. -/
noncomputable def comapEquiv {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ)
    (e : τ ≃ σ) : MonomialOrder.{v, w} τ where
  syn := m.syn
  addCommMonoidSyn := m.addCommMonoidSyn
  linearOrderSyn := m.linearOrderSyn
  isOrderedAddMonoid_syn := m.isOrderedAddMonoid_syn
  toSyn := (Finsupp.domCongr e).trans m.toSyn
  toSyn_monotone a b hab := m.toSyn_monotone fun i ↦ by
    simpa [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using hab (e.symm i)
  wellFoundedLT_syn := m.wellFoundedLT_syn

/-- The additive synonym equivalence of `MonomialOrder.comapEquiv m e`. -/
lemma comapEquiv_toSyn {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ) (e : τ ≃ σ) :
    (comapEquiv m e).toSyn = (Finsupp.domCongr e).trans m.toSyn :=
  rfl

@[simp, grind =]
lemma comapEquiv_le_iff {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ) (e : τ ≃ σ)
    {a b : τ →₀ ℕ} : a ≼[comapEquiv m e] b ↔ a.mapDomain e ≼[m] b.mapDomain e := by
  change m.toSyn (Finsupp.domCongr e a) ≤ m.toSyn (Finsupp.domCongr e b) ↔ _
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

@[simp, grind =]
lemma comapEquiv_lt_iff {σ : Type u} {τ : Type v} (m : MonomialOrder.{u, w} σ) (e : τ ≃ σ)
    {a b : τ →₀ ℕ} : a ≺[comapEquiv m e] b ↔ a.mapDomain e ≺[m] b.mapDomain e := by
  change m.toSyn (Finsupp.domCongr e a) < m.toSyn (Finsupp.domCongr e b) ↔ _
  simp only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain]

/-- Pulling back a monomial order along `Equiv.refl` recovers the original order. -/
@[simp]
lemma comapEquiv_refl {σ : Type u} (m : MonomialOrder.{u, w} σ) :
    comapEquiv m (Equiv.refl σ) = m := by
  rcases m with ⟨syn, acm, lo, oam, toSyn, mono, wf⟩
  dsimp only [comapEquiv]; congr 1; ext x; simp

/-- Any monomial order `m` agrees on a finite set `N` with a strictly positive integer weight. -/
theorem exists_int_weight_on_finset {σ : Type*} (m : MonomialOrder σ)
    (N : Finset (σ →₀ ℕ)) :
    ∃ z : σ → ℤ, (∀ i, 0 < z i) ∧
      ∀ a ∈ N, ∀ b ∈ N, a ≺[m] b ↔ Finsupp.weight z a < Finsupp.weight z b := by
  obtain ⟨w, hw, hlt⟩ := m.exists_pos_weight_lt_iff_lt N.finite_toSet
  have hcast (a : σ →₀ ℕ) :
      Finsupp.weight (fun i ↦ (w i : ℤ)) a = (Finsupp.weight w a : ℤ) := by
    simp [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine ⟨fun i ↦ (w i : ℤ), fun i ↦ Nat.cast_pos.2 (hw i), fun a ha b hb ↦ ?_⟩
  rw [hlt a ha b hb, hcast a, hcast b, Int.ofNat_lt]

end MonomialOrder

/-! ### 2. Multiplicative and global monomial orders -/

/-- A multiplicative monomial order on `σ →₀ ℕ`: a strict total order compatible with
addition on the right (hence also on the left by commutativity). -/
class IsMultiplicativeMonomialOrder {σ : Type*}
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) : Prop extends
    IsStrictTotalOrder (σ →₀ ℕ) lt where
  /-- Compatibility with right addition of exponent vectors. -/
  add_lt_add_right : ∀ {a b : σ →₀ ℕ}, lt a b → ∀ c : σ →₀ ℕ, lt (a + c) (b + c)

/-- Equivalent characterization of `IsMultiplicativeMonomialOrder`. -/
theorem isMultiplicativeMonomialOrder_iff {σ : Type*}
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) :
    IsMultiplicativeMonomialOrder lt ↔
      IsStrictTotalOrder (σ →₀ ℕ) lt ∧
        ∀ {a b : σ →₀ ℕ}, lt a b → ∀ c : σ →₀ ℕ, lt (a + c) (b + c) :=
  ⟨fun h ↦ ⟨h.toIsStrictTotalOrder, h.add_lt_add_right⟩,
    fun ⟨_, hadd⟩ ↦ { add_lt_add_right := hadd }⟩

namespace IsMultiplicativeMonomialOrder

section Helpers

variable {σ : Type*} {lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
  [IsMultiplicativeMonomialOrder lt]

/-- Compatibility with left addition of exponent vectors. -/
theorem add_lt_add_left {a b : σ →₀ ℕ} (h : lt a b) (c : σ →₀ ℕ) :
    lt (c + a) (c + b) := by
  rw [add_comm c a, add_comm c b]; exact add_lt_add_right h c

/-- Adding two strict comparisons preserves strictness. -/
theorem add_lt_add {a₁ b₁ a₂ b₂ : σ →₀ ℕ}
    (h₁ : lt a₁ b₁) (h₂ : lt a₂ b₂) : lt (a₁ + a₂) (b₁ + b₂) :=
  trans_of lt (add_lt_add_right h₁ a₂) (add_lt_add_left h₂ b₁)

/-- Weak comparison `a = b ∨ lt a b` holds if and only if `¬ lt b a`. -/
theorem le_iff {a b : σ →₀ ℕ} : a = b ∨ lt a b ↔ ¬ lt b a :=
  ⟨fun h hba ↦ h.elim (fun heq ↦ irrefl_of lt b (heq ▸ hba))
    (fun hab ↦ asymm_of lt hab hba),
    fun hnba ↦ (trichotomous_of lt a b).elim Or.inr
      fun h ↦ h.elim Or.inl fun hba ↦ absurd hba hnba⟩

/-- Strict comparison `lt a b` holds if and only if `¬ (b = a ∨ lt b a)`. -/
theorem lt_iff_not_ge {a b : σ →₀ ℕ} : lt a b ↔ ¬ (b = a ∨ lt b a) := by
  rw [le_iff, not_not]

/-- Scaling a strict comparison by a nonzero natural number preserves strictness. -/
theorem nsmul_lt_nsmul_right {a b : σ →₀ ℕ} (h : lt a b) {k : ℕ} (hk : k ≠ 0) :
    lt (k • a) (k • b) := by
  induction k with
  | zero => exact absurd rfl hk
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using h
    · rw [succ_nsmul, succ_nsmul]; exact add_lt_add (ih hn) h

private lemma nsmul_le_nsmul_right {a b : σ →₀ ℕ} (h : a = b ∨ lt a b) (k : ℕ) :
    k • a = k • b ∨ lt (k • a) (k • b) := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact Or.inl (by simp)
  · exact h.elim (fun heq ↦ Or.inl (congrArg _ heq))
      fun hlt ↦ Or.inr (nsmul_lt_nsmul_right hlt hk)

private lemma sum_le_sum_of_le {ι : Type*} (s : Finset ι) {f g : ι → σ →₀ ℕ}
    (h : ∀ j ∈ s, f j = g j ∨ lt (f j) (g j)) :
    ∑ j ∈ s, f j = ∑ j ∈ s, g j ∨ lt (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
    rcases h j (Finset.mem_insert_self j s) with hj | hj <;>
      rcases ih (fun k hk ↦ h k (Finset.mem_insert_of_mem hk)) with hs | hs
    · exact Or.inl (by rw [hj, hs])
    · exact Or.inr (hj ▸ add_lt_add_left hs (f j))
    · exact Or.inr (hs ▸ add_lt_add_right hj (∑ k ∈ s, f k))
    · exact Or.inr (add_lt_add hj hs)

private lemma sum_lt_sum_of_lt {ι : Type*} (s : Finset ι) {f g : ι → σ →₀ ℕ}
    (h : ∀ j ∈ s, f j = g j ∨ lt (f j) (g j)) {k : ι} (hk : k ∈ s) (hlt : lt (f k) (g k)) :
    lt (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  classical
  rw [← Finset.add_sum_erase s f hk, ← Finset.add_sum_erase s g hk]
  rcases sum_le_sum_of_le (s.erase k) fun j hj ↦ h j (Finset.erase_subset k s hj) with heq | hrest
  · exact heq ▸ add_lt_add_right hlt (∑ j ∈ s.erase k, g j)
  · exact add_lt_add hlt hrest

end Helpers

end IsMultiplicativeMonomialOrder

/-- A global monomial order on `σ →₀ ℕ`: a multiplicative monomial order in which `0` lies
strictly below every nonzero exponent vector. -/
class IsGlobalMonomialOrder {σ : Type*}
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) : Prop extends
    IsMultiplicativeMonomialOrder lt where
  /-- Every nonzero exponent vector lies strictly above `0`. -/
  zero_lt : ∀ a : σ →₀ ℕ, a ≠ 0 → lt 0 a

/-- Equivalent characterization of `IsGlobalMonomialOrder`. -/
theorem isGlobalMonomialOrder_iff {σ : Type*} (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) :
    IsGlobalMonomialOrder lt ↔
      IsMultiplicativeMonomialOrder lt ∧ ∀ a : σ →₀ ℕ, a ≠ 0 → lt 0 a :=
  ⟨fun h ↦ ⟨h.toIsMultiplicativeMonomialOrder, h.zero_lt⟩,
    fun ⟨_, hz⟩ ↦ { zero_lt := hz }⟩

/-- A multiplicative monomial order is global iff `lt 0 (Finsupp.single i 1)` for all `i`. -/
theorem isGlobalMonomialOrder_iff_forall_single_pos {σ : Type*}
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt] :
    IsGlobalMonomialOrder lt ↔ ∀ i : σ, lt 0 (Finsupp.single i 1) := by
  refine ⟨fun h i ↦ h.zero_lt (Finsupp.single i 1) (Finsupp.single_ne_zero.2 one_ne_zero),
    fun h ↦ ⟨fun a ha ↦ ?_⟩⟩
  induction a using Finsupp.induction with
  | zero => exact absurd rfl ha
  | single_add i k b _ hk ih =>
    have hs : lt 0 (Finsupp.single i k) := by
      simpa using IsMultiplicativeMonomialOrder.nsmul_lt_nsmul_right (h i) hk
    rcases eq_or_ne b 0 with rfl | hb0
    · simpa using hs
    · simpa using IsMultiplicativeMonomialOrder.add_lt_add hs (ih hb0)

namespace MonomialOrder

/-- Strict comparison `(· ≺[m] ·)` on `σ →₀ ℕ` induced by `m : MonomialOrder σ`. -/
def toLT {σ : Type*} (m : MonomialOrder σ) (a b : σ →₀ ℕ) : Prop := a ≺[m] b

@[simp, grind =]
lemma toLT_iff {σ : Type*} (m : MonomialOrder σ) (a b : σ →₀ ℕ) :
    m.toLT a b ↔ a ≺[m] b :=
  Iff.rfl

/-- Every Mathlib `MonomialOrder σ` induces an `IsGlobalMonomialOrder` on `σ →₀ ℕ`. -/
instance isGlobalMonomialOrder_toLT {σ : Type*} (m : MonomialOrder σ) :
    IsGlobalMonomialOrder m.toLT where
  irrefl _ := lt_irrefl _
  trans _ _ _ := lt_trans
  trichotomous a b hab hba :=
    m.toSyn.injective (Std.Trichotomous.trichotomous (m.toSyn a) (m.toSyn b) hab hba)
  add_lt_add_right {a b} h c := by
    rw [toLT_iff, map_add, map_add]; exact add_lt_add_left h (m.toSyn c)
  zero_lt a ha := by
    rw [toLT_iff, map_zero, m.toSyn_lt_iff_ne_zero, ne_eq, m.toSyn_eq_zero_iff]; exact ha

/-- Construct a `MonomialOrder σ` from a global order `lt` on finite `σ`, reusing `m.syn` and
`m.toSyn` of an existing `m : MonomialOrder σ`. -/
noncomputable def ofGlobalMonomialOrderOnSyn {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] : MonomialOrder.{u, w} σ :=
  let r : m.syn → m.syn → Prop := fun x y ↦ lt (m.toSyn.symm x) (m.toSyn.symm y)
  let instLO : LinearOrder m.syn :=
    @linearOrderOfSTO m.syn r (InvImage.isStrictTotalOrder m.toSyn.symm.injective)
      (Classical.decRel r)
  let instOrd : @IsOrderedAddMonoid m.syn m.addCommMonoidSyn
      instLO.toPartialOrder.toPreorder :=
    { add_le_add_left := fun x y hxy z ↦ by
        rcases (hxy : x = y ∨ r x y) with rfl | hlt
        · exact Or.inl rfl
        · refine Or.inr ?_
          change lt (m.toSyn.symm (x + z)) (m.toSyn.symm (y + z))
          rw [map_add, map_add]
          exact IsMultiplicativeMonomialOrder.add_lt_add_right hlt (m.toSyn.symm z) }
  let h0 : ∀ a : σ →₀ ℕ, @LE.le m.syn instLO.toLE 0 (m.toSyn a) := fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl (map_zero m.toSyn).symm
    · refine Or.inr ?_
      change lt (m.toSyn.symm 0) (m.toSyn.symm (m.toSyn a))
      rw [map_zero, m.toSyn.symm_apply_apply]; exact IsGlobalMonomialOrder.zero_lt a ha0
  @ofAddEquiv σ m.syn _ m.addCommMonoidSyn instLO instOrd m.toSyn h0

@[simp, grind =]
lemma ofGlobalMonomialOrderOnSyn_lt_iff {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] {a b : σ →₀ ℕ} :
    a ≺[ofGlobalMonomialOrderOnSyn m lt] b ↔ lt a b := by
  change lt (m.toSyn.symm (m.toSyn a)) (m.toSyn.symm (m.toSyn b)) ↔ lt a b
  rw [m.toSyn.symm_apply_apply, m.toSyn.symm_apply_apply]

@[simp, grind =]
lemma ofGlobalMonomialOrderOnSyn_le_iff {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] {a b : σ →₀ ℕ} :
    a ≼[ofGlobalMonomialOrderOnSyn m lt] b ↔ a = b ∨ lt a b := by
  change m.toSyn a = m.toSyn b ∨
      lt (m.toSyn.symm (m.toSyn a)) (m.toSyn.symm (m.toSyn b)) ↔ a = b ∨ lt a b
  rw [m.toSyn.injective.eq_iff, m.toSyn.symm_apply_apply, m.toSyn.symm_apply_apply]

private lemma ofGlobalMonomialOrderOnSyn_eq_of_iff_same {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) {lt₁ lt₂ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsGlobalMonomialOrder lt₁] [IsGlobalMonomialOrder lt₂]
    (h : ∀ a b, lt₁ a b ↔ lt₂ a b) :
    ofGlobalMonomialOrderOnSyn m lt₁ = ofGlobalMonomialOrderOnSyn m lt₂ := by
  dsimp only [ofGlobalMonomialOrderOnSyn]; rw [@ofAddEquiv_def, @ofAddEquiv_def]
  congr 1; exact LinearOrder.ext_lt fun x y ↦ h (m.toSyn.symm x) (m.toSyn.symm y)

/-- If `lt` agrees pointwise with `(· ≺[m] ·)`, then `ofGlobalMonomialOrderOnSyn m lt = m`. -/
theorem ofGlobalMonomialOrderOnSyn_eq_of_iff {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] (hlt : ∀ a b, lt a b ↔ a ≺[m] b) :
    ofGlobalMonomialOrderOnSyn m lt = m := by
  rcases m with ⟨syn, acm, lo, oam, toSyn, mono, wf⟩
  dsimp only [ofGlobalMonomialOrderOnSyn]; rw [@ofAddEquiv_def]; congr 1
  refine LinearOrder.ext_lt fun x y ↦ ?_
  change lt (toSyn.symm x) (toSyn.symm y) ↔ x < y
  rw [hlt, toSyn.apply_symm_apply, toSyn.apply_symm_apply]

/-- Roundtrip equality for `MonomialOrder.ofGlobalMonomialOrderOnSyn` on `m.toLT`. -/
@[simp]
theorem ofGlobalMonomialOrderOnSyn_eq_self {σ : Type u} [Finite σ]
    (m : MonomialOrder.{u, w} σ) : ofGlobalMonomialOrderOnSyn m m.toLT = m :=
  ofGlobalMonomialOrderOnSyn_eq_of_iff m m.toLT fun _ _ ↦ Iff.rfl

/-- Construct a `MonomialOrder σ` from a global multiplicative monomial order `lt` on finite
variables `σ` via `MonomialOrder.ofAddEquiv` (Dickson's lemma). -/
noncomputable def ofGlobalMonomialOrder {σ : Type u} [Finite σ]
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt] :
    MonomialOrder.{u, u} σ :=
  ofGlobalMonomialOrderOnSyn (Classical.arbitrary (MonomialOrder.{u, u} σ)) lt

@[simp, grind =]
lemma ofGlobalMonomialOrder_lt_iff {σ : Type u} [Finite σ]
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] {a b : σ →₀ ℕ} :
    a ≺[ofGlobalMonomialOrder lt] b ↔ lt a b :=
  ofGlobalMonomialOrderOnSyn_lt_iff (Classical.arbitrary (MonomialOrder.{u, u} σ)) lt

@[simp, grind =]
lemma ofGlobalMonomialOrder_le_iff {σ : Type u} [Finite σ]
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    [IsGlobalMonomialOrder lt] {a b : σ →₀ ℕ} :
    a ≼[ofGlobalMonomialOrder lt] b ↔ a = b ∨ lt a b :=
  ofGlobalMonomialOrderOnSyn_le_iff (Classical.arbitrary (MonomialOrder.{u, u} σ)) lt

/-- Two global monomial orders with the same strict comparison yield equal `MonomialOrder`s. -/
theorem ofGlobalMonomialOrder_eq_of_iff {σ : Type u} [Finite σ]
    {lt₁ lt₂ : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop}
    [IsGlobalMonomialOrder lt₁] [IsGlobalMonomialOrder lt₂]
    (h : ∀ a b, lt₁ a b ↔ lt₂ a b) :
    ofGlobalMonomialOrder lt₁ = ofGlobalMonomialOrder lt₂ :=
  ofGlobalMonomialOrderOnSyn_eq_of_iff_same (Classical.arbitrary (MonomialOrder.{u, u} σ)) h

end MonomialOrder

/-- On finitely many variables, every global multiplicative monomial order is well-founded. -/
theorem IsGlobalMonomialOrder.wellFounded {σ : Type u} [Finite σ]
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsGlobalMonomialOrder lt] :
    WellFounded lt := by
  have hwf : WellFounded (fun a b : σ →₀ ℕ ↦
      a ≺[MonomialOrder.ofGlobalMonomialOrder lt] b) :=
    InvImage.wf (MonomialOrder.ofGlobalMonomialOrder lt).toSyn wellFounded_lt
  simpa only [MonomialOrder.ofGlobalMonomialOrder_lt_iff] using hwf

/-! ### 3. Matrix monomial orderings and the column positivity criterion -/

section MatrixOrder

private lemma mulVec_natCast_add {n : Type*} [Fintype n] (M : Matrix n n ℝ) (a c : n →₀ ℕ) :
    M.mulVec (fun j ↦ ((a + c) j : ℝ)) =
      M.mulVec (fun j ↦ (a j : ℝ)) + M.mulVec (fun j ↦ (c j : ℝ)) := by
  have hfun :
      (fun j : n ↦ ((a + c) j : ℝ)) = (fun j ↦ (a j : ℝ)) + fun j ↦ (c j : ℝ) := by
    ext j; simp [Nat.cast_add]
  rw [hfun, Matrix.mulVec_add]

private lemma mulVec_natCast_single {n : Type*} [Fintype n] (M : Matrix n n ℝ) (j : n) :
    M.mulVec (fun t ↦ ((Finsupp.single j 1 t : ℕ) : ℝ)) = fun i ↦ M i j := by
  classical
  have hfun : (fun t : n ↦ ((Finsupp.single j 1 t : ℕ) : ℝ)) = Pi.single j (1 : ℝ) :=
    funext fun t ↦ by rcases eq_or_ne t j with rfl | htj <;> simp [*]
  ext i; rw [hfun, Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl

variable {n : Type*} [LinearOrder n] [Fintype n]

/-- Strict monomial ordering `<_M` induced by a real matrix `M : Matrix n n ℝ`: `a <_M b` iff
`M *ᵥ a < M *ᵥ b` in the lexicographical order on `n → ℝ`. -/
def matrixMonomialLT (M : Matrix n n ℝ) (a b : n →₀ ℕ) : Prop :=
  toLex (M.mulVec fun j ↦ (a j : ℝ)) < toLex (M.mulVec fun j ↦ (b j : ℝ))

/-- Equivalent lexicographic vector characterization of `matrixMonomialLT`. -/
lemma matrixMonomialLT_iff (M : Matrix n n ℝ) (a b : n →₀ ℕ) :
    matrixMonomialLT M a b ↔
      toLex (M.mulVec fun j ↦ (a j : ℝ)) < toLex (M.mulVec fun j ↦ (b j : ℝ)) :=
  Iff.rfl

/-- Row-wise characterization of `matrixMonomialLT`. -/
lemma matrixMonomialLT_iff_exists_row (M : Matrix n n ℝ) (a b : n →₀ ℕ) :
    matrixMonomialLT M a b ↔
      ∃ i : n,
        (∀ k < i, M.mulVec (fun j ↦ (a j : ℝ)) k = M.mulVec (fun j ↦ (b j : ℝ)) k) ∧
          M.mulVec (fun j ↦ (a j : ℝ)) i < M.mulVec (fun j ↦ (b j : ℝ)) i :=
  Iff.rfl

/-- Negating the matrix `M` reverses `matrixMonomialLT M`. -/
@[simp, grind =]
theorem matrixMonomialLT_neg_iff (M : Matrix n n ℝ) (a b : n →₀ ℕ) :
    matrixMonomialLT (-M) a b ↔ matrixMonomialLT M b a := by
  simp only [matrixMonomialLT_iff_exists_row, Matrix.neg_mulVec, Pi.neg_apply, neg_inj,
    neg_lt_neg_iff]
  exact exists_congr fun i ↦ and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ eq_comm

/-- If `M.mulVec` is injective, `matrixMonomialLT M` is a multiplicative monomial order. -/
theorem isMultiplicativeMonomialOrder_matrixMonomialLT_of_mulVec_injective
    {M : Matrix n n ℝ} (hM : Function.Injective M.mulVec) :
    IsMultiplicativeMonomialOrder (matrixMonomialLT M) where
  irrefl a := lt_irrefl (toLex (M.mulVec fun j ↦ (a j : ℝ)))
  trans _ _ _ := lt_trans
  trichotomous a b hab hba := by
    have heq := Std.Trichotomous.trichotomous (toLex (M.mulVec fun j ↦ (a j : ℝ)))
      (toLex (M.mulVec fun j ↦ (b j : ℝ))) hab hba
    ext j; exact Nat.cast_injective (R := ℝ) (congrFun (hM (congrArg ofLex heq)) j)
  add_lt_add_right {a b} hab c := by
    obtain ⟨i, hi, hlt⟩ := (matrixMonomialLT_iff_exists_row M a b).1 hab
    refine (matrixMonomialLT_iff_exists_row M (a + c) (b + c)).2 ⟨i, fun k hk ↦ ?_, ?_⟩
    · simp only [mulVec_natCast_add, Pi.add_apply, hi k hk]
    · simp only [mulVec_natCast_add, Pi.add_apply, add_lt_add_iff_right, hlt]

/-- Any invertible real matrix `M` (`IsUnit M.det`) defines a multiplicative monomial order. -/
theorem isMultiplicativeMonomialOrder_matrixMonomialLT
    {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsMultiplicativeMonomialOrder (matrixMonomialLT M) :=
  isMultiplicativeMonomialOrder_matrixMonomialLT_of_mulVec_injective
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 hM))

end MatrixOrder

/-- A matrix `M : Matrix n n ℝ` satisfies `IsMatrixColumnFirstNonzeroPos M` if the first nonzero
entry in every column of `M` is strictly positive. -/
def IsMatrixColumnFirstNonzeroPos {n : Type*} [LinearOrder n] (M : Matrix n n ℝ) : Prop :=
  ∀ j : n, ∃ i : n, (∀ k < i, M k j = 0) ∧ 0 < M i j

/-- Equivalent column-wise characterization of `IsMatrixColumnFirstNonzeroPos`. -/
lemma isMatrixColumnFirstNonzeroPos_iff {n : Type*} [LinearOrder n] (M : Matrix n n ℝ) :
    IsMatrixColumnFirstNonzeroPos M ↔
      ∀ j : n, ∃ i : n, (∀ k < i, M k j = 0) ∧ 0 < M i j :=
  Iff.rfl

private lemma matrixMonomialLT_zero_single_iff {n : Type*} [LinearOrder n] [Fintype n]
    (M : Matrix n n ℝ) (j : n) :
    matrixMonomialLT M 0 (Finsupp.single j 1) ↔
      ∃ i : n, (∀ k < i, M k j = 0) ∧ 0 < M i j := by
  rw [matrixMonomialLT_iff_exists_row]
  simp only [FunLike.coe_zero, Pi.zero_apply, Nat.cast_zero, ← Pi.zero_def, Matrix.mulVec_zero,
    mulVec_natCast_single]
  exact exists_congr fun i ↦ and_congr_left fun _ ↦ forall₂_congr fun _ _ ↦ eq_comm

/-- If `M.mulVec` is injective, `matrixMonomialLT M` is global iff every column's first nonzero
entry is positive. -/
theorem isGlobalMonomialOrder_matrixMonomialLT_iff_of_mulVec_injective
    {n : Type*} [LinearOrder n] [Fintype n] {M : Matrix n n ℝ}
    (hM : Function.Injective M.mulVec) :
    IsGlobalMonomialOrder (matrixMonomialLT M) ↔ IsMatrixColumnFirstNonzeroPos M := by
  have := isMultiplicativeMonomialOrder_matrixMonomialLT_of_mulVec_injective hM
  rw [isGlobalMonomialOrder_iff_forall_single_pos, isMatrixColumnFirstNonzeroPos_iff]
  exact forall_congr' fun j ↦ matrixMonomialLT_zero_single_iff M j

/-- An invertible matrix `M` defines a global monomial order iff the first nonzero entry in every
column of `M` is strictly positive. -/
theorem isGlobalMonomialOrder_matrixMonomialLT_iff
    {n : Type*} [LinearOrder n] [Fintype n] {M : Matrix n n ℝ} (hM : IsUnit M.det) :
    IsGlobalMonomialOrder (matrixMonomialLT M) ↔ IsMatrixColumnFirstNonzeroPos M :=
  isGlobalMonomialOrder_matrixMonomialLT_iff_of_mulVec_injective
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 hM))

/-! ### 4. Signed integer weight realization on finite sets -/

private theorem exists_addMonoidHom_lt_of_mult {σ ι : Type*} [Finite ι]
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt]
    {a b : ι → σ →₀ ℕ} (h : ∀ j, lt (a j) (b j)) (s : Finset σ)
    (has : ∀ j, (a j).support ⊆ s) (hbs : ∀ j, (b j).support ⊆ s) :
    ∃ μ : (s → ℤ) →+ ℤ,
      ∀ j, μ (fun i ↦ (a j i : ℤ)) < μ (fun i ↦ (b j i : ℤ)) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, μ, hsum, -, hpos⟩ :=
    TauCeti.exists_nat_sum_nsmul_eq_zero_and_forall_coeff_add_dual_pos
      fun j ↦ (fun i : s ↦ (b j i : ℤ)) - fun i : s ↦ (a j i : ℤ)
  have heq : ∑ j, x j • a j = ∑ j, x j • b j := by
    ext t
    simp only [sum_apply, smul_apply, smul_eq_mul]
    by_cases ht : t ∈ s
    · have hrow := congrFun hsum ⟨t, ht⟩
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply] at hrow
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, nsmul_eq_mul] at hrow
      exact_mod_cast hrow.symm
    · simp [Finsupp.notMem_support_iff.1 fun hmem ↦ ht (has _ hmem),
        Finsupp.notMem_support_iff.1 fun hmem ↦ ht (hbs _ hmem)]
  have hx : x = 0 := by
    by_contra hne
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hlt := IsMultiplicativeMonomialOrder.sum_lt_sum_of_lt (lt := lt) Finset.univ
      (fun j _ ↦ IsMultiplicativeMonomialOrder.nsmul_le_nsmul_right (Or.inr (h j)) (x j))
      (Finset.mem_univ k) (IsMultiplicativeMonomialOrder.nsmul_lt_nsmul_right (h k) hk)
    rw [heq] at hlt; exact irrefl_of lt _ hlt
  exact ⟨μ, fun j ↦ by simpa [hx, map_sub] using hpos j⟩

private lemma int_weight_eq_of_support_subset {σ : Type*} [DecidableEq σ] {s : Finset σ}
    (μ : (s → ℤ) →+ ℤ) {w : σ → ℤ} (hμ : ∀ i : s, μ (Pi.single i 1) = w i)
    {a : σ →₀ ℕ} (ha : a.support ⊆ s) : Finsupp.weight w a = μ fun i ↦ (a i : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_of_support_subset a ha _ (by simp),
    ← Finset.sum_coe_sort s]
  conv_rhs => rw [← Finset.univ_sum_single fun i : s ↦ (a i : ℤ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : (Pi.single i (a i : ℤ) : s → ℤ) = a i • Pi.single i 1 := by
    rw [← Pi.single_smul', Nat.smul_one_eq_cast]
  rw [hc, map_nsmul, hμ]

/-- **Signed weight realization on a finite set of monomials.** Any multiplicative order `lt`
agrees on a finite set `N` with `Finsupp.weight w` for some `w : σ → ℤ` satisfying `0 < w i`
when `lt 0 (single i 1)` and `w i < 0` when `lt (single i 1) 0`. -/
theorem IsMultiplicativeMonomialOrder.exists_int_weight_on_finset {σ : Type*}
    (lt : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) [IsMultiplicativeMonomialOrder lt]
    (N : Finset (σ →₀ ℕ)) :
    ∃ w : σ → ℤ,
      (∀ a ∈ N, ∀ b ∈ N, lt a b ↔ Finsupp.weight w a < Finsupp.weight w b) ∧
      (∀ i, lt 0 (Finsupp.single i 1) → 0 < w i) ∧
      (∀ i, lt (Finsupp.single i 1) 0 → w i < 0) := by
  classical
  let s : Finset σ := N.biUnion Finsupp.support
  have hsub {c : σ →₀ ℕ} (hc : c ∈ N) : c.support ⊆ s :=
    fun _ hi ↦ Finset.mem_biUnion.2 ⟨c, hc, hi⟩
  let a₀ : s → σ →₀ ℕ := fun i ↦
    if lt 0 (Finsupp.single (i : σ) 1) then 0 else Finsupp.single i 1
  let b₀ : s → σ →₀ ℕ := fun i ↦
    if lt 0 (Finsupp.single (i : σ) 1) then Finsupp.single i 1 else 0
  have hsingle_lt (i : s) : lt (a₀ i) (b₀ i) := by
    dsimp only [a₀, b₀]; split_ifs with hpos
    · exact hpos
    · rcases trichotomous_of lt 0 (Finsupp.single (i : σ) 1) with h | h | h
      · exact absurd h hpos
      · exact absurd h.symm (Finsupp.single_ne_zero.2 one_ne_zero)
      · exact h
  have hsupp_a0 (i : s) : (a₀ i).support ⊆ s := by dsimp only [a₀]; split_ifs <;> simp [i.property]
  have hsupp_b0 (i : s) : (b₀ i).support ⊆ s := by dsimp only [b₀]; split_ifs <;> simp [i.property]
  obtain ⟨μ, hμ⟩ := exists_addMonoidHom_lt_of_mult lt
    (a := Sum.elim (fun p : {p : N × N // lt p.1.val p.2.val} ↦ (p.val.1 : σ →₀ ℕ)) a₀)
    (b := Sum.elim (fun p : {p : N × N // lt p.1.val p.2.val} ↦ (p.val.2 : σ →₀ ℕ)) b₀)
    (fun k ↦ k.rec (fun p ↦ p.property) hsingle_lt) s
    (fun k ↦ k.rec (fun p ↦ hsub p.val.1.property) hsupp_a0)
    (fun k ↦ k.rec (fun p ↦ hsub p.val.2.property) hsupp_b0)
  let w : σ → ℤ := fun i ↦
    if hi : i ∈ s then μ (Pi.single ⟨i, hi⟩ 1)
    else if lt 0 (Finsupp.single i 1) then 1 else -1
  have hμw (i : s) : μ (Pi.single i 1) = w i := by simp [w, i.property]
  have hsingle_vec (i : s) :
      (fun j : s ↦ ((Finsupp.single (i : σ) 1 j : ℕ) : ℤ)) = Pi.single i 1 := by
    ext j; rcases eq_or_ne j i with rfl | hji
    · simp
    · simp [hji, Finsupp.single_eq_of_ne (Subtype.coe_ne_coe.2 hji)]
  refine ⟨w, fun a ha b hb ↦ ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩, ?_, ?_⟩
  · have hlt_μ := hμ (Sum.inl ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩)
    rw [int_weight_eq_of_support_subset μ hμw (hsub ha),
      int_weight_eq_of_support_subset μ hμw (hsub hb)]
    simpa only [Sum.elim_inl] using hlt_μ
  · rcases trichotomous_of lt a b with h | rfl | h
    · exact h
    · exact absurd rfl hab.ne
    · have hlt_μ := hμ (Sum.inl ⟨(⟨b, hb⟩, ⟨a, ha⟩), h⟩)
      simp only [Sum.elim_inl] at hlt_μ
      rw [int_weight_eq_of_support_subset μ hμw (hsub ha),
        int_weight_eq_of_support_subset μ hμw (hsub hb)] at hab
      exact absurd hlt_μ hab.not_gt
  · intro i hi; dsimp only [w]; split_ifs with his
    · simpa only [Sum.elim_inr, a₀, b₀, hi, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply,
        Nat.cast_zero, ← Pi.zero_def, map_zero, hsingle_vec ⟨i, his⟩]
        using hμ (Sum.inr ⟨i, his⟩)
    · exact one_pos
  · intro i hi; have hnot : ¬ lt 0 (Finsupp.single i 1) := asymm_of lt hi
    dsimp only [w]; split_ifs with his
    · simpa only [Sum.elim_inr, a₀, b₀, hnot, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply,
        Nat.cast_zero, ← Pi.zero_def, map_zero, hsingle_vec ⟨i, his⟩]
        using hμ (Sum.inr ⟨i, his⟩)
    · norm_num

/-! ### 5. Non-vacuity and non-tautology witnesses on `Fin 2` -/

section Witnesses

/-- Upper-triangular matrix `((1, 1), (0, 1))` on `Fin 2` inducing a global monomial order. -/
def matrixUpperTriangularFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then 1 else 0

/-- Positive witness: `matrixMonomialLT matrixUpperTriangularFinTwo` is global on `Fin 2`. -/
theorem isGlobalMonomialOrder_matrixMonomialLT_upperTriangularFinTwo :
    IsGlobalMonomialOrder (matrixMonomialLT matrixUpperTriangularFinTwo) := by
  have hdet : IsUnit matrixUpperTriangularFinTwo.det := by
    rw [Matrix.det_fin_two]; simp [matrixUpperTriangularFinTwo]
  refine (isGlobalMonomialOrder_matrixMonomialLT_iff hdet).2 fun j ↦ ?_
  refine ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero k), ?_⟩
  simp [matrixUpperTriangularFinTwo]

/-- Invertible upper-triangular matrix `((1, -1), (0, 1))` on `Fin 2` defining a non-global
multiplicative monomial order. -/
def matrixNonGlobalFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = j then 1 else 0

private lemma isUnit_det_matrixNonGlobalFinTwo : IsUnit matrixNonGlobalFinTwo.det := by
  rw [Matrix.det_fin_two]; simp [matrixNonGlobalFinTwo]

/-- `matrixMonomialLT matrixNonGlobalFinTwo` is a multiplicative monomial order on `Fin 2`. -/
theorem isMultiplicativeMonomialOrder_matrixMonomialLT_nonGlobalFinTwo :
    IsMultiplicativeMonomialOrder (matrixMonomialLT matrixNonGlobalFinTwo) :=
  isMultiplicativeMonomialOrder_matrixMonomialLT isUnit_det_matrixNonGlobalFinTwo

/-- Negative witness: `matrixMonomialLT matrixNonGlobalFinTwo` is multiplicative yet not
global. -/
theorem not_isGlobalMonomialOrder_matrixMonomialLT_nonGlobalFinTwo :
    ¬ IsGlobalMonomialOrder (matrixMonomialLT matrixNonGlobalFinTwo) := by
  rw [isGlobalMonomialOrder_matrixMonomialLT_iff isUnit_det_matrixNonGlobalFinTwo]
  intro h; obtain ⟨i, hi0, hipos⟩ := h 1; fin_cases i
  · simp [matrixNonGlobalFinTwo] at hipos; linarith
  · have h0 := hi0 0 Fin.zero_lt_one; simp [matrixNonGlobalFinTwo] at h0

/-- Negative witness: the zero matrix on `Fin 2` fails to induce a multiplicative monomial
order. -/
theorem not_isMultiplicativeMonomialOrder_matrixMonomialLT_zero_fin_two :
    ¬ IsMultiplicativeMonomialOrder (matrixMonomialLT (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  intro h
  rcases trichotomous_of (matrixMonomialLT (0 : Matrix (Fin 2) (Fin 2) ℝ))
      0 (Finsupp.single 0 1) with hlt | heq | hgt
  · obtain ⟨i, -, hi⟩ := (matrixMonomialLT_iff_exists_row _ _ _).1 hlt; simp at hi
  · exact Finsupp.single_ne_zero.2 one_ne_zero heq.symm
  · obtain ⟨i, -, hi⟩ := (matrixMonomialLT_iff_exists_row _ _ _).1 hgt; simp at hi

/-- The zero matrix on `Fin 2` fails `IsMatrixColumnFirstNonzeroPos`. -/
theorem not_isMatrixColumnFirstNonzeroPos_zero_fin_two :
    ¬ IsMatrixColumnFirstNonzeroPos (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h; obtain ⟨i, -, hi⟩ := h 0; simp at hi

/-- Combined `[Nontrivial]` separation witness on `Fin 2` exhibiting a global matrix order, a
multiplicative non-global matrix order, and a singular non-multiplicative matrix. -/
theorem exists_nontrivial_matrixMonomialLT_separation :
    Nontrivial (Fin 2) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ, IsGlobalMonomialOrder (matrixMonomialLT M)) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        IsMultiplicativeMonomialOrder (matrixMonomialLT M) ∧
        ¬ IsGlobalMonomialOrder (matrixMonomialLT M)) ∧
      (∃ M : Matrix (Fin 2) (Fin 2) ℝ,
        ¬ IsMultiplicativeMonomialOrder (matrixMonomialLT M)) :=
  ⟨inferInstance,
    ⟨matrixUpperTriangularFinTwo, isGlobalMonomialOrder_matrixMonomialLT_upperTriangularFinTwo⟩,
    ⟨matrixNonGlobalFinTwo, isMultiplicativeMonomialOrder_matrixMonomialLT_nonGlobalFinTwo,
      not_isGlobalMonomialOrder_matrixMonomialLT_nonGlobalFinTwo⟩,
    ⟨0, not_isMultiplicativeMonomialOrder_matrixMonomialLT_zero_fin_two⟩⟩

end Witnesses

end
