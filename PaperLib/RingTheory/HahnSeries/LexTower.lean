module

public import Mathlib.RingTheory.Derivation.DifferentialRing
public import Mathlib.RingTheory.HahnSeries.Lex
public import Mathlib.RingTheory.HahnSeries.Summable
public import TauCeti.RingTheory.HahnSeries.Derivation
public import TauCeti.RingTheory.HahnSeries.EmbDomain

/-!
# Lexicographic Hahn Series Uncurrying, Twisted Derivations, and Directed Field Towers

This module develops the general algebraic, order-theoretic, and differential infrastructure for
iterated lexicographic Hahn series extensions and directed `ℕ`-indexed towers of linearly ordered
differential fields:

1. **Lexicographic ordered abelian group product (`HahnSeries.LexAddPair`)**: a self-contained
   ordered additive commutative group `LexAddPair Γ₁ Γ₂` carrying componentwise group operations
   and lexicographic linear order, canonical left/right ordered embeddings, a characterization of
   strict upper bounds by the right factor (`forall_lt_inr_iff`), and a fiberwise `Set.IsPWO`
   criterion (`isPWO_of_fst_and_fiber`).
2. **Ordered Hahn series (`LexHahnSeries`), uncurrying, and twisted derivations**:
   - `LexHahnSeries Γ R` bundling `R⟦Γ⟧` with its lexicographic linear order so `Field`,
     `LinearOrder`, `IsStrictOrderedRing`, `Algebra R`, and `Derivation R` coexist on one carrier;
   - `lexUncurryAlgEquiv : R⟦LexAddPair Γ₁ Γ₂⟧ ≃ₐ[R] (R⟦Γ₂⟧)⟦Γ₁⟧` identifying Hahn series over a
     lexicographic product with iterated Hahn series, together with leading-term and positivity
     formulas;
   - `coeffwiseDerivation`, `twistedSeriesDerivation`, and `lexExtDerivation`, extending a base
     derivation `d` and an additive weight `w : Γ₁ →+ S` to `S⟦Γ₁⟧` and `R⟦LexAddPair Γ₁ Γ₂⟧`,
     together with the universal logarithmic-derivative valuation bound
     `0 ≤ (twistedSeriesDerivation d w F / F).orderTop` over any coefficient field `S`.
3. **Directed `ℕ`-towers of ordered `R`-algebra fields (`HahnSeries.NatOrderedFieldChain`)**:
   parameterized by the stage family `obj : ℕ → Type*`, providing the colimit ordered `R`-algebra
   field `C.Colimit`, canonical strictly monotone embeddings `C.of n`, untwisted derivation lifts
   (`liftDerivation`), and multiplier-twisted derivation lifts (`constEndo`,
   `liftTwistedDerivation`).

## Main declarations

* `HahnSeries.LexAddPair`, `HahnSeries.LexAddPair.inrOrderAddMonoidHom`,
  `HahnSeries.LexAddPair.forall_lt_inr_iff`, `HahnSeries.LexAddPair.isPWO_of_fst_and_fiber`
* `HahnSeries.LexHahnSeries`, `HahnSeries.LexHahnSeries.embDomainAlgHom`,
  `HahnSeries.lexUncurryAlgEquiv`, `HahnSeries.coeffwiseDerivation`,
  `HahnSeries.twistedSeriesDerivation`, `HahnSeries.zero_le_orderTop_twistedSeriesDerivation_div`,
  `HahnSeries.lexExtDerivation`
* `HahnSeries.NatOrderedFieldChain`, `HahnSeries.NatOrderedFieldChain.Colimit`,
  `HahnSeries.NatOrderedFieldChain.liftDerivation`,
  `HahnSeries.NatOrderedFieldChain.constEndo`,
  `HahnSeries.NatOrderedFieldChain.liftTwistedDerivation`

## References

* Stéphane Fischler, *Linear independence of odd zeta values using Siegel's lemma*,
  arXiv:2109.10136 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace HahnSeries

/-! ### 1. Lexicographic ordered abelian group product -/

/-- Lexicographic product of two types `Γ₁` and `Γ₂`, equipped with componentwise additive group
operations and lexicographic order (`fst` compared before `snd`). -/
@[ext]
structure LexAddPair (Γ₁ Γ₂ : Type*) where
  /-- First (outer, dominant) coordinate. -/
  fst : Γ₁
  /-- Second (inner, subordinate) coordinate. -/
  snd : Γ₂

namespace LexAddPair

section Group

variable {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]

instance : AddCommGroup (LexAddPair Γ₁ Γ₂) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.fst + q.fst, p.snd + q.snd⟩
  neg p := ⟨-p.fst, -p.snd⟩
  sub p q := ⟨p.fst - q.fst, p.snd - q.snd⟩
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  zsmul z p := ⟨z • p.fst, z • p.snd⟩
  add_assoc p q r := by ext <;> exact add_assoc _ _ _
  zero_add p := by ext <;> exact zero_add _
  add_zero p := by ext <;> exact add_zero _
  nsmul_zero p := by ext <;> exact zero_nsmul _
  nsmul_succ n p := by ext <;> exact succ_nsmul _ n
  sub_eq_add_neg p q := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' p := by ext <;> exact zero_zsmul _
  zsmul_succ' n p := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n p := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel p := by ext <;> exact neg_add_cancel _
  add_comm p q := by ext <;> exact add_comm _ _

@[simp] theorem fst_zero : (0 : LexAddPair Γ₁ Γ₂).fst = 0 := by rfl

@[simp] theorem snd_zero : (0 : LexAddPair Γ₁ Γ₂).snd = 0 := by rfl

@[simp] theorem fst_add (p q : LexAddPair Γ₁ Γ₂) : (p + q).fst = p.fst + q.fst := by rfl

@[simp] theorem snd_add (p q : LexAddPair Γ₁ Γ₂) : (p + q).snd = p.snd + q.snd := by rfl

@[simp] theorem fst_neg (p : LexAddPair Γ₁ Γ₂) : (-p).fst = -p.fst := by rfl

@[simp] theorem snd_neg (p : LexAddPair Γ₁ Γ₂) : (-p).snd = -p.snd := by rfl

@[simp] theorem fst_sub (p q : LexAddPair Γ₁ Γ₂) : (p - q).fst = p.fst - q.fst := by rfl

@[simp] theorem snd_sub (p q : LexAddPair Γ₁ Γ₂) : (p - q).snd = p.snd - q.snd := by rfl

/-- Left coordinate additive homomorphism `g₁ ↦ ⟨g₁, 0⟩`. -/
def inl : Γ₁ →+ LexAddPair Γ₁ Γ₂ where
  toFun g₁ := ⟨g₁, 0⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Right coordinate additive homomorphism `g₂ ↦ ⟨0, g₂⟩`. -/
def inr : Γ₂ →+ LexAddPair Γ₁ Γ₂ where
  toFun g₂ := ⟨0, g₂⟩
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

@[simp] theorem fst_inl (g₁ : Γ₁) : (inl g₁ : LexAddPair Γ₁ Γ₂).fst = g₁ := by rfl

@[simp] theorem snd_inl (g₁ : Γ₁) : (inl g₁ : LexAddPair Γ₁ Γ₂).snd = 0 := by rfl

@[simp] theorem fst_inr (g₂ : Γ₂) : (inr g₂ : LexAddPair Γ₁ Γ₂).fst = 0 := by rfl

@[simp] theorem snd_inr (g₂ : Γ₂) : (inr g₂ : LexAddPair Γ₁ Γ₂).snd = g₂ := by rfl

theorem inr_injective : Function.Injective (inr : Γ₂ →+ LexAddPair Γ₁ Γ₂) :=
  fun _ _ h ↦ congrArg snd h

end Group

section Order

variable {Γ₁ Γ₂ : Type*}

noncomputable instance [LinearOrder Γ₁] [LinearOrder Γ₂] : LinearOrder (LexAddPair Γ₁ Γ₂) :=
  let f : LexAddPair Γ₁ Γ₂ → Γ₁ ×ₗ Γ₂ := fun p ↦ toLex (p.fst, p.snd)
  let hf : Function.Injective f := fun p q h ↦ by
    have hpq : (p.fst, p.snd) = (q.fst, q.snd) := congrArg ofLex h
    cases p; cases q; cases hpq; rfl
  { PartialOrder.lift f hf with
    le_total := fun p q ↦ le_total (α := Γ₁ ×ₗ Γ₂) (f p) (f q)
    toDecidableLE := Classical.decRel _ }

/-- Strict inequality in `LexAddPair Γ₁ Γ₂` is lexicographic comparison of `fst` then `snd`. -/
theorem lt_iff [LinearOrder Γ₁] [LinearOrder Γ₂] {p q : LexAddPair Γ₁ Γ₂} :
    p < q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd < q.snd :=
  Prod.Lex.lt_iff (x := toLex (p.fst, p.snd)) (y := toLex (q.fst, q.snd))

/-- Non-strict inequality in `LexAddPair Γ₁ Γ₂` is lexicographic comparison of `fst` then `snd`. -/
theorem le_iff [LinearOrder Γ₁] [LinearOrder Γ₂] {p q : LexAddPair Γ₁ Γ₂} :
    p ≤ q ↔ p.fst < q.fst ∨ p.fst = q.fst ∧ p.snd ≤ q.snd :=
  Prod.Lex.le_iff (x := toLex (p.fst, p.snd)) (y := toLex (q.fst, q.snd))

instance [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂] :
    IsOrderedAddMonoid (LexAddPair Γ₁ Γ₂) where
  add_le_add_left p q hpq r := by
    rw [le_iff] at hpq ⊢
    rcases hpq with hlt | ⟨heq, hle⟩
    · exact Or.inl (by simpa using add_lt_add_right hlt r.fst)
    · exact Or.inr ⟨by simp [heq], by simpa using add_le_add_right hle r.snd⟩

instance [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂] :
    IsOrderedCancelAddMonoid (LexAddPair Γ₁ Γ₂) where
  le_of_add_le_add_left a b c h := by
    simpa using add_le_add_left h (-a)

/-- Right coordinate embedding `g₂ ↦ ⟨0, g₂⟩` as an `OrderAddMonoidHom`. -/
def inrOrderAddMonoidHom [AddCommGroup Γ₁] [LinearOrder Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] :
    Γ₂ →+o LexAddPair Γ₁ Γ₂ where
  __ := inr
  monotone' _ _ hab := le_iff.mpr (Or.inr ⟨rfl, hab⟩)

/-- Right coordinate embedding `g₂ ↦ ⟨0, g₂⟩` as an `OrderEmbedding`. -/
def inrOrderEmbedding [AddCommGroup Γ₁] [LinearOrder Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂] :
    Γ₂ ↪o LexAddPair Γ₁ Γ₂ where
  toFun := inr
  inj' := inr_injective
  map_rel_iff' := by
    intro a b
    change (inr a : LexAddPair Γ₁ Γ₂) ≤ inr b ↔ a ≤ b
    simp [le_iff]

@[simp] theorem coe_inrOrderAddMonoidHom [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] :
    ⇑(inrOrderAddMonoidHom : Γ₂ →+o LexAddPair Γ₁ Γ₂) = (inr : Γ₂ →+ LexAddPair Γ₁ Γ₂) := by rfl

@[simp] theorem coe_inrOrderEmbedding [AddCommGroup Γ₁] [LinearOrder Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] :
    ⇑(inrOrderEmbedding : Γ₂ ↪o LexAddPair Γ₁ Γ₂) = (inr : Γ₂ →+ LexAddPair Γ₁ Γ₂) := by rfl

/-- `p : LexAddPair Γ₁ Γ₂` is strictly below every `inr g₂` iff `p.fst < 0`. -/
theorem forall_lt_inr_iff [AddCommGroup Γ₁] [LinearOrder Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂]
    {p : LexAddPair Γ₁ Γ₂} : (∀ g₂ : Γ₂, p < inr g₂) ↔ p.fst < 0 := by
  refine ⟨fun h ↦ ?_, fun h g₂ ↦ lt_iff.mpr (Or.inl h)⟩
  rcases lt_iff.mp (h p.snd) with hlt | ⟨_, hlt⟩
  · simpa using hlt
  · exact (lt_irrefl p.snd hlt).elim

/-- Fiberwise criterion for `Set.IsPWO` in `LexAddPair Γ₁ Γ₂`. -/
theorem isPWO_of_fst_and_fiber [LinearOrder Γ₁] [LinearOrder Γ₂] {S : Set (LexAddPair Γ₁ Γ₂)}
    (h₁ : (fst '' S).IsPWO) (h₂ : ∀ g₁ : Γ₁, {g₂ : Γ₂ | (⟨g₁, g₂⟩ : LexAddPair Γ₁ Γ₂) ∈ S}.IsPWO) :
    S.IsPWO := by
  rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
  intro p hp
  obtain ⟨g, hg⟩ := h₁.exists_monotone_subseq fun n ↦ ⟨p n, hp n, rfl⟩
  by_cases hconst : ∀ n : ℕ, (p (g n)).fst = (p (g 0)).fst
  · obtain ⟨m, n, hmn, hle⟩ := (h₂ (p (g 0)).fst).exists_lt fun k ↦ by
      change (⟨(p (g 0)).fst, (p (g k)).snd⟩ : LexAddPair Γ₁ Γ₂) ∈ S
      rw [← hconst k]; exact hp (g k)
    exact ⟨g m, g n, g.strictMono hmn, le_iff.mpr (Or.inr ⟨by rw [hconst m, hconst n], hle⟩)⟩
  · obtain ⟨n, hn⟩ := not_forall.mp hconst
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [h0])
    exact ⟨g 0, g n, g.strictMono hn0,
      le_iff.mpr (Or.inl (lt_of_le_of_ne (hg (Nat.zero_le n)) (Ne.symm hn)))⟩

end Order
end LexAddPair

/-! ### 2. Ordered Hahn series carrier, lexicographic uncurrying, and twisted derivations -/

/-- Convert an injective `OrderAddMonoidHom` between linearly ordered groups to an
`OrderEmbedding`. -/
def orderEmbeddingOfInjectiveOrderAddMonoidHom {Γ₁ Γ₂ : Type*}
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂]
    (σ : Γ₁ →+o Γ₂) (hσ : Function.Injective σ) : Γ₁ ↪o Γ₂ :=
  OrderEmbedding.ofStrictMono σ ((OrderHomClass.mono σ).strictMono_of_injective hσ)

@[simp] theorem coe_orderEmbeddingOfInjectiveOrderAddMonoidHom {Γ₁ Γ₂ : Type*}
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [AddCommGroup Γ₂] [LinearOrder Γ₂]
    (σ : Γ₁ →+o Γ₂) (hσ : Function.Injective σ) :
    ⇑(orderEmbeddingOfInjectiveOrderAddMonoidHom σ hσ) = σ := by rfl

/-- Extending the exponent domain along an injective `OrderAddMonoidHom` maps `orderTop` via `σ`. -/
theorem orderTop_embDomainOrderAddMonoidHom {Γ₁ Γ₂ R : Type*}
    [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
    [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂] [CommSemiring R]
    (σ : Γ₁ →+o Γ₂) (hσ : Function.Injective σ) (x : R⟦Γ₁⟧) :
    (embDomainAlgHom (R := R) (A := R) σ.toAddMonoidHom hσ
      (fun _ _ ↦ ((OrderHomClass.mono σ).strictMono_of_injective hσ).le_iff_le) x).orderTop =
      x.orderTop.map σ := by
  let e : Γ₁ ↪o Γ₂ := orderEmbeddingOfInjectiveOrderAddMonoidHom σ hσ
  change (embDomain e x).orderTop = x.orderTop.map σ
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr hx)
    rw [← hg, WithTop.map_coe]
    refine orderTop_eq_of_le ?_ fun b hb ↦ ?_
    · rw [support_embDomain]; exact ⟨g, coeff_orderTop_ne hg.symm, rfl⟩
    · rw [support_embDomain] at hb
      rcases hb with ⟨a, ha, rfl⟩
      exact OrderHomClass.mono σ (WithTop.coe_le_coe.mp (hg ▸ orderTop_le_of_coeff_ne_zero ha))

/-- Wrapper bundling a Hahn series `R⟦Γ⟧` with its lexicographic linear order so that `Field`,
`LinearOrder`, `IsStrictOrderedRing`, `Algebra R`, and `Derivation R` live on a single type. -/
@[ext]
structure LexHahnSeries (Γ R : Type*) [PartialOrder Γ] [Zero R] where
  /-- Underlying Hahn series in `R⟦Γ⟧`. -/
  toSeries : R⟦Γ⟧

namespace LexHahnSeries

section AlgebraAndOrder

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

noncomputable instance [CommRing R] : CommRing (LexHahnSeries Γ R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.toSeries + y.toSeries⟩
  neg x := ⟨-x.toSeries⟩
  sub x y := ⟨x.toSeries - y.toSeries⟩
  mul x y := ⟨x.toSeries * y.toSeries⟩
  nsmul n x := ⟨n • x.toSeries⟩
  zsmul z x := ⟨z • x.toSeries⟩
  npow n x := ⟨x.toSeries ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ n _ := by ext1; exact succ_nsmul _ n
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' n _ := by ext1; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext1; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  mul_assoc _ _ _ := by ext1; exact mul_assoc _ _ _
  one_mul _ := by ext1; exact one_mul _
  mul_one _ := by ext1; exact mul_one _
  npow_zero _ := by ext1; exact pow_zero _
  npow_succ n _ := by ext1; exact pow_succ _ n
  left_distrib _ _ _ := by ext1; exact left_distrib _ _ _
  right_distrib _ _ _ := by ext1; exact right_distrib _ _ _
  zero_mul _ := by ext1; exact zero_mul _
  mul_zero _ := by ext1; exact mul_zero _
  mul_comm _ _ := by ext1; exact mul_comm _ _
  natCast_zero := by ext1; exact Nat.cast_zero
  natCast_succ n := by ext1; exact Nat.cast_succ n
  intCast_ofNat n := by ext1; exact Int.cast_natCast n
  intCast_negSucc n := by ext1; exact Int.cast_negSucc n

@[simp] theorem toSeries_zero [CommRing R] : (0 : LexHahnSeries Γ R).toSeries = 0 := by rfl

@[simp] theorem toSeries_one [CommRing R] : (1 : LexHahnSeries Γ R).toSeries = 1 := by rfl

@[simp] theorem toSeries_add [CommRing R] (x y : LexHahnSeries Γ R) :
    (x + y).toSeries = x.toSeries + y.toSeries := by rfl

@[simp] theorem toSeries_neg [CommRing R] (x : LexHahnSeries Γ R) :
    (-x).toSeries = -x.toSeries := by rfl

@[simp] theorem toSeries_sub [CommRing R] (x y : LexHahnSeries Γ R) :
    (x - y).toSeries = x.toSeries - y.toSeries := by rfl

@[simp] theorem toSeries_mul [CommRing R] (x y : LexHahnSeries Γ R) :
    (x * y).toSeries = x.toSeries * y.toSeries := by rfl

@[simp] theorem toSeries_pow [CommRing R] (x : LexHahnSeries Γ R) (n : ℕ) :
    (x ^ n).toSeries = x.toSeries ^ n := by rfl

noncomputable instance [Field R] : Field (LexHahnSeries Γ R) where
  inv x := ⟨x.toSeries⁻¹⟩
  div x y := ⟨x.toSeries / y.toSeries⟩
  zpow z x := ⟨x.toSeries ^ z⟩
  nnqsmul q x := ⟨q • x.toSeries⟩
  qsmul q x := ⟨q • x.toSeries⟩
  nnratCast q := ⟨q⟩
  ratCast q := ⟨q⟩
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg toSeries h)⟩
  mul_inv_cancel x hx := by
    ext1
    exact mul_inv_cancel₀ (fun h0 ↦ hx (by ext1; exact h0))
  inv_zero := by ext1; exact inv_zero
  div_eq_mul_inv _ _ := by ext1; exact div_eq_mul_inv _ _
  zpow_zero' _ := by ext1; exact zpow_zero _
  zpow_succ' n _ := by ext1; exact DivInvMonoid.zpow_succ' n _
  zpow_neg' n _ := by ext1; exact DivInvMonoid.zpow_neg' n _
  nnratCast_def q := by ext1; exact NNRat.cast_def q
  ratCast_def q := by ext1; exact Rat.cast_def q
  nnqsmul_def q x := by ext1; exact NNRat.smul_def q x.toSeries
  qsmul_def q x := by ext1; exact Rat.smul_def q x.toSeries

@[simp] theorem toSeries_inv [Field R] (x : LexHahnSeries Γ R) :
    (x⁻¹).toSeries = x.toSeries⁻¹ := by rfl

@[simp] theorem toSeries_div [Field R] (x y : LexHahnSeries Γ R) :
    (x / y).toSeries = x.toSeries / y.toSeries := by rfl

noncomputable instance [CommRing R] : Algebra R (LexHahnSeries Γ R) :=
  RingHom.toAlgebra
    { toFun r := ⟨C r⟩
      map_one' := by ext1; exact C_one
      map_mul' r s := by ext1; exact map_mul C r s
      map_zero' := by ext1; exact C_zero
      map_add' r s := by ext1; exact map_add C r s }

@[simp] theorem toSeries_algebraMap [CommRing R] (r : R) :
    (algebraMap R (LexHahnSeries Γ R) r).toSeries = C r := by rfl

@[simp] theorem toSeries_smul [CommRing R] (r : R) (x : LexHahnSeries Γ R) :
    (r • x).toSeries = r • x.toSeries := by
  rw [Algebra.smul_def, toSeries_mul, toSeries_algebraMap, C_mul_eq_smul]

noncomputable instance [CommRing R] [LinearOrder R] : LinearOrder (LexHahnSeries Γ R) :=
  let f : LexHahnSeries Γ R → Lex (R⟦Γ⟧) := fun x ↦ toLex x.toSeries
  let hf : Function.Injective f := fun x y h ↦ by
    cases x; cases y; cases congrArg ofLex h; rfl
  { PartialOrder.lift f hf with
    le_total := fun x y ↦ le_total (f x) (f y)
    toDecidableLE := Classical.decRel _ }

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem lt_iff_toLex [CommRing R] [LinearOrder R] {x y : LexHahnSeries Γ R} :
    x < y ↔ (toLex x.toSeries : Lex (R⟦Γ⟧)) < toLex y.toSeries := by rfl

omit [AddCommGroup Γ] [IsOrderedAddMonoid Γ] in
theorem le_iff_toLex [CommRing R] [LinearOrder R] {x y : LexHahnSeries Γ R} :
    x ≤ y ↔ (toLex x.toSeries : Lex (R⟦Γ⟧)) ≤ toLex y.toSeries := by rfl

noncomputable instance [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsOrderedAddMonoid (LexHahnSeries Γ R) where
  add_le_add_left x y hxy z := by
    rw [le_iff_toLex, toSeries_add, toSeries_add]
    exact add_le_add_left (α := Lex (R⟦Γ⟧)) (le_iff_toLex.mp hxy) (toLex z.toSeries)

noncomputable instance [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    ZeroLEOneClass (LexHahnSeries Γ R) where
  zero_le_one := le_iff_toLex.mpr (zero_le_one (α := Lex (R⟦Γ⟧)))

noncomputable instance [CommRing R] [Nontrivial R] : Nontrivial (LexHahnSeries Γ R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg toSeries h)⟩⟩

noncomputable instance [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsStrictOrderedRing (LexHahnSeries Γ R) :=
  IsStrictOrderedRing.of_mul_pos fun x y hx hy ↦ by
    rw [lt_iff_toLex, toSeries_mul]
    exact mul_pos (α := Lex (R⟦Γ⟧)) (lt_iff_toLex.mp hx) (lt_iff_toLex.mp hy)

/-- Positivity of `x : LexHahnSeries Γ R` is equivalent to positivity of its leading coefficient. -/
theorem pos_iff_leadingCoeff_pos [CommRing R] [LinearOrder R] {x : LexHahnSeries Γ R} :
    0 < x ↔ 0 < x.toSeries.leadingCoeff := by
  rw [lt_iff_toLex, toSeries_zero, toLex_zero, ← leadingCoeff_pos_iff, ofLex_toLex]

/-- Domain extension along an injective `OrderAddMonoidHom` `σ : Γ →+o Γ'` as an `R`-algebra
homomorphism `LexHahnSeries Γ R →ₐ[R] LexHahnSeries Γ' R`. -/
noncomputable def embDomainAlgHom {Γ' : Type*}
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [CommRing R]
    (σ : Γ →+o Γ') (hσ : Function.Injective σ) :
    LexHahnSeries Γ R →ₐ[R] LexHahnSeries Γ' R :=
  let φ := HahnSeries.embDomainAlgHom (R := R) (A := R) σ.toAddMonoidHom hσ
    (fun _ _ ↦ ((OrderHomClass.mono σ).strictMono_of_injective hσ).le_iff_le)
  { toFun x := ⟨φ x.toSeries⟩
    map_one' := by ext1; exact map_one φ
    map_mul' x y := by ext1; exact map_mul φ x.toSeries y.toSeries
    map_zero' := by ext1; exact map_zero φ
    map_add' x y := by ext1; exact map_add φ x.toSeries y.toSeries
    commutes' r := by
      ext1; rw [toSeries_algebraMap, toSeries_algebraMap]; exact embDomainRingHom_C }

@[simp] theorem toSeries_embDomainAlgHom {Γ' : Type*}
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [CommRing R]
    (σ : Γ →+o Γ') (hσ : Function.Injective σ) (x : LexHahnSeries Γ R) :
    (embDomainAlgHom σ hσ x).toSeries =
      embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom σ hσ) x.toSeries := by
  change embDomain ⟨⟨σ.toAddMonoidHom, hσ⟩, _⟩ x.toSeries =
    embDomain (orderEmbeddingOfInjectiveOrderAddMonoidHom σ hσ) x.toSeries
  rfl

/-- `LexHahnSeries.embDomainAlgHom` is strictly order-preserving. -/
theorem embDomainAlgHom_strictMono {Γ' : Type*}
    [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [CommRing R] [LinearOrder R]
    (σ : Γ →+o Γ') (hσ : Function.Injective σ) :
    StrictMono (embDomainAlgHom (R := R) σ hσ) := by
  intro x y hxy
  rw [lt_iff_toLex] at hxy ⊢
  rw [toSeries_embDomainAlgHom, toSeries_embDomainAlgHom]
  exact (embDomainOrderEmbedding
    (orderEmbeddingOfInjectiveOrderAddMonoidHom σ hσ)).strictMono hxy

/-- Lift an `R`-derivation on `R⟦Γ⟧` to `LexHahnSeries Γ R`. -/
noncomputable def liftDerivation [CommRing R] (d : Derivation R (R⟦Γ⟧) (R⟦Γ⟧)) :
    Derivation R (LexHahnSeries Γ R) (LexHahnSeries Γ R) where
  toFun x := ⟨d x.toSeries⟩
  map_add' x y := by ext1; exact map_add d x.toSeries y.toSeries
  map_smul' r x := by
    ext1; simp only [RingHom.id_apply, toSeries_smul]; exact d.map_smul r x.toSeries
  map_one_eq_zero' := by ext1; exact d.map_one_eq_zero
  leibniz' x y := by
    ext1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, toSeries_mul, toSeries_add,
      Derivation.leibniz]

@[simp]
theorem toSeries_liftDerivation [CommRing R] (d : Derivation R (R⟦Γ⟧) (R⟦Γ⟧))
    (x : LexHahnSeries Γ R) :
    (liftDerivation d x).toSeries = d x.toSeries := by rfl

end AlgebraAndOrder

end LexHahnSeries

section LexUncurryAndDeriv

variable {Γ₁ Γ₂ R : Type*}

private lemma isPWO_fiber_support [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) (g₁ : Γ₁) :
    {g₂ : Γ₂ | f.coeff ⟨g₁, g₂⟩ ≠ 0}.IsPWO := by
  rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
  intro s hs
  obtain ⟨m, n, hmn, hle⟩ := f.isPWO_support.exists_lt (f := fun k ↦ ⟨g₁, s k⟩) hs
  refine ⟨m, n, hmn, ?_⟩
  rcases LexAddPair.le_iff.mp hle with hlt | ⟨_, hle₂⟩
  · exact (lt_irrefl g₁ hlt).elim
  · exact hle₂

/-- Fiber Hahn series at `g₁ : Γ₁` associated to `f : R⟦LexAddPair Γ₁ Γ₂⟧`. -/
def lexUncurryFiber [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) (g₁ : Γ₁) : R⟦Γ₂⟧ where
  coeff g₂ := f.coeff ⟨g₁, g₂⟩
  isPWO_support' := isPWO_fiber_support f g₁

@[simp]
theorem coeff_lexUncurryFiber [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) (g₁ : Γ₁) (g₂ : Γ₂) :
    (lexUncurryFiber f g₁).coeff g₂ = f.coeff ⟨g₁, g₂⟩ := by rfl

private lemma isPWO_outer_support [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) :
    {g₁ : Γ₁ | lexUncurryFiber f g₁ ≠ 0}.IsPWO := by
  have himg : (LexAddPair.fst '' f.support).IsPWO :=
    f.isPWO_support.image_of_monotone (f := LexAddPair.fst) fun p q hpq ↦ by
      rcases LexAddPair.le_iff.mp hpq with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
  refine himg.mono fun g₁ hg₁ ↦ ?_
  rcases support_nonempty_iff.mpr hg₁ with ⟨g₂, hg₂⟩
  exact ⟨⟨g₁, g₂⟩, hg₂, rfl⟩

/-- Uncurrying map `R⟦LexAddPair Γ₁ Γ₂⟧ → (R⟦Γ₂⟧)⟦Γ₁⟧`. -/
def lexUncurry [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) : (R⟦Γ₂⟧)⟦Γ₁⟧ where
  coeff g₁ := lexUncurryFiber f g₁
  isPWO_support' := isPWO_outer_support f

@[simp]
theorem coeff_lexUncurry [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (f : R⟦LexAddPair Γ₁ Γ₂⟧) (g₁ : Γ₁) (g₂ : Γ₂) :
    ((lexUncurry f).coeff g₁).coeff g₂ = f.coeff ⟨g₁, g₂⟩ := by rfl

private lemma isPWO_curry_support [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (F : (R⟦Γ₂⟧)⟦Γ₁⟧) :
    {p : LexAddPair Γ₁ Γ₂ | (F.coeff p.fst).coeff p.snd ≠ 0}.IsPWO := by
  refine LexAddPair.isPWO_of_fst_and_fiber ?_ ?_
  · refine F.isPWO_support.mono ?_
    rintro _ ⟨p, hp, rfl⟩ h0
    change (F.coeff p.fst).coeff p.snd ≠ 0 at hp
    rw [h0, coeff_zero] at hp
    exact hp rfl
  · intro g₁
    exact (F.coeff g₁).isPWO_support

/-- Currying map `(R⟦Γ₂⟧)⟦Γ₁⟧ → R⟦LexAddPair Γ₁ Γ₂⟧` inverse to `lexUncurry`. -/
def lexCurry [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (F : (R⟦Γ₂⟧)⟦Γ₁⟧) : R⟦LexAddPair Γ₁ Γ₂⟧ where
  coeff p := (F.coeff p.fst).coeff p.snd
  isPWO_support' := isPWO_curry_support F

@[simp]
theorem coeff_lexCurry [LinearOrder Γ₁] [LinearOrder Γ₂] [Zero R]
    (F : (R⟦Γ₂⟧)⟦Γ₁⟧) (p : LexAddPair Γ₁ Γ₂) :
    (lexCurry F).coeff p = (F.coeff p.fst).coeff p.snd := by rfl

variable [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
  [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]

/-- Canonical `R`-algebra isomorphism `R⟦LexAddPair Γ₁ Γ₂⟧ ≃ₐ[R] (R⟦Γ₂⟧)⟦Γ₁⟧`. -/
noncomputable def lexUncurryAlgEquiv [CommRing R] :
    R⟦LexAddPair Γ₁ Γ₂⟧ ≃ₐ[R] (R⟦Γ₂⟧)⟦Γ₁⟧ where
  toFun := lexUncurry
  invFun := lexCurry
  left_inv f := by ext ⟨g₁, g₂⟩; simp
  right_inv F := by ext g₁ g₂; simp
  map_add' f g := by ext g₁ g₂; simp
  map_mul' f g := by
    ext g₁ g₂
    rw [coeff_lexUncurry, coeff_mul, coeff_mul, ← coeff.addMonoidHom_apply, map_sum]
    simp only [coeff.addMonoidHom_apply, coeff_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun uv _ ↦ ⟨(uv.1.fst, uv.2.fst), (uv.1.snd, uv.2.snd)⟩)
      ?_ ?_ ?_ ?_
    · intro uv huv
      rcases Finset.mem_antidiagonal.mp huv with ⟨hu, hv, hadd⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr ⟨?_, ?_, ?_⟩,
        Finset.mem_antidiagonal.mpr ⟨hu, hv, congrArg LexAddPair.snd hadd⟩⟩
      · intro h0; exact hu (by simpa using congrArg (fun z : R⟦Γ₂⟧ ↦ z.coeff uv.1.snd) h0)
      · intro h0; exact hv (by simpa using congrArg (fun z : R⟦Γ₂⟧ ↦ z.coeff uv.2.snd) h0)
      · exact congrArg LexAddPair.fst hadd
    · intro u₁ _ u₂ _ heq
      have h1 : (u₁.1.fst, u₁.2.fst) = (u₂.1.fst, u₂.2.fst) := congrArg Sigma.fst heq
      have h2 : u₁.1.snd = u₂.1.snd ∧ u₁.2.snd = u₂.2.snd := by
        cases u₁ with | mk a₁ b₁ =>
        cases u₂ with | mk a₂ b₂ =>
        cases a₁; cases b₁; cases a₂; cases b₂; cases heq; exact ⟨rfl, rfl⟩
      exact Prod.ext (LexAddPair.ext (congrArg Prod.fst h1) h2.1)
        (LexAddPair.ext (congrArg Prod.snd h1) h2.2)
    · intro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨houter, hinner⟩
      rcases Finset.mem_antidiagonal.mp houter with ⟨_, _, hsum₁⟩
      rcases Finset.mem_antidiagonal.mp hinner with ⟨ha₂, hb₂, hsum₂⟩
      exact ⟨(⟨a₁, a₂⟩, ⟨b₁, b₂⟩),
        Finset.mem_antidiagonal.mpr ⟨ha₂, hb₂, LexAddPair.ext hsum₁ hsum₂⟩, rfl⟩
    · intro _ _; rfl
  map_smul' r f := by
    ext g₁ g₂
    simp [coeff_lexUncurry]

@[simp]
theorem coeff_lexUncurryAlgEquiv [CommRing R] (f : R⟦LexAddPair Γ₁ Γ₂⟧) (g₁ : Γ₁) (g₂ : Γ₂) :
    ((lexUncurryAlgEquiv f).coeff g₁).coeff g₂ = f.coeff ⟨g₁, g₂⟩ := by rfl

@[simp] theorem coeff_lexUncurryAlgEquiv_symm [CommRing R] (F : (R⟦Γ₂⟧)⟦Γ₁⟧)
    (p : LexAddPair Γ₁ Γ₂) :
    (lexUncurryAlgEquiv.symm F).coeff p = (F.coeff p.fst).coeff p.snd := by rfl

@[simp] theorem lexUncurryAlgEquiv_single [CommRing R] (g₁ : Γ₁) (g₂ : Γ₂) (r : R) :
    lexUncurryAlgEquiv (single (⟨g₁, g₂⟩ : LexAddPair Γ₁ Γ₂) r) = single g₁ (single g₂ r) := by
  ext a₁ a₂
  rw [coeff_lexUncurryAlgEquiv]
  by_cases h₁ : a₁ = g₁ <;> by_cases h₂ : a₂ = g₂
  · subst h₁; subst h₂; simp
  · subst h₁
    have hp : (⟨a₁, a₂⟩ : LexAddPair Γ₁ Γ₂) ≠ ⟨a₁, g₂⟩ := fun h ↦ h₂ (congrArg LexAddPair.snd h)
    rw [coeff_single_of_ne hp, coeff_single_same, coeff_single_of_ne h₂]
  · have hp : (⟨a₁, a₂⟩ : LexAddPair Γ₁ Γ₂) ≠ ⟨g₁, g₂⟩ := fun h ↦ h₁ (congrArg LexAddPair.fst h)
    rw [coeff_single_of_ne hp, coeff_single_of_ne h₁, coeff_zero]
  · have hp : (⟨a₁, a₂⟩ : LexAddPair Γ₁ Γ₂) ≠ ⟨g₁, g₂⟩ := fun h ↦ h₁ (congrArg LexAddPair.fst h)
    rw [coeff_single_of_ne hp, coeff_single_of_ne h₁, coeff_zero]

@[simp] theorem lexUncurryAlgEquiv_embDomain_inr [CommRing R] (x : R⟦Γ₂⟧) :
    lexUncurryAlgEquiv (embDomain (LexAddPair.inrOrderEmbedding (Γ₁ := Γ₁) (Γ₂ := Γ₂)) x) =
      C x := by
  ext g₁ g₂
  rw [coeff_lexUncurryAlgEquiv]
  by_cases hg₁ : g₁ = 0
  · subst hg₁
    have heq : (⟨0, g₂⟩ : LexAddPair Γ₁ Γ₂) = LexAddPair.inrOrderEmbedding g₂ := rfl
    rw [heq, embDomain_coeff (f := LexAddPair.inrOrderEmbedding), C_apply, coeff_single_same]
  · have hnot : (⟨g₁, g₂⟩ : LexAddPair Γ₁ Γ₂) ∉ Set.range LexAddPair.inrOrderEmbedding := by
      rintro ⟨b, hb⟩; exact hg₁ (congrArg LexAddPair.fst hb).symm
    rw [embDomain_of_notMem_range hnot, C_apply, coeff_single_of_ne hg₁, coeff_zero]

/-- Leading exponent and leading coefficient of `f : R⟦LexAddPair Γ₁ Γ₂⟧` from `lexUncurry`. -/
theorem orderTop_and_leadingCoeff_of_lexUncurry [CommRing R] {f : R⟦LexAddPair Γ₁ Γ₂⟧}
    (hf : f ≠ 0) :
    let F : (R⟦Γ₂⟧)⟦Γ₁⟧ := lexUncurryAlgEquiv f
    let β₀ : Γ₁ := F.order
    let f₀ : R⟦Γ₂⟧ := F.coeff β₀
    f.orderTop = WithTop.some ⟨β₀, f₀.order⟩ ∧ f.leadingCoeff = f₀.leadingCoeff := by
  intro F β₀ f₀
  have h0eq : lexUncurryAlgEquiv (0 : R⟦LexAddPair Γ₁ Γ₂⟧) = 0 := by
    ext g₁ g₂; rw [coeff_lexUncurryAlgEquiv, coeff_zero, coeff_zero, coeff_zero]
  have hF : F ≠ 0 := fun h0 ↦ hf (lexUncurryAlgEquiv.injective (h0.trans h0eq.symm))
  have hf₀ : f₀ ≠ 0 := coeff_order_eq_zero.not.mpr hF
  have hord : f.orderTop = WithTop.some ⟨β₀, f₀.order⟩ := by
    refine orderTop_eq_of_le ?_ fun q hq ↦ ?_
    · change f.coeff ⟨β₀, f₀.order⟩ ≠ 0
      rw [← coeff_lexUncurryAlgEquiv]; exact coeff_order_eq_zero.not.mpr hf₀
    · rw [LexAddPair.le_iff]
      have hFq : F.coeff q.fst ≠ 0 := fun h0 ↦ hq <| by
        change f.coeff ⟨q.fst, q.snd⟩ = 0; rw [← coeff_lexUncurryAlgEquiv, h0, coeff_zero]
      have hβle : β₀ ≤ q.fst := by
        have htop : F.orderTop ≤ q.fst := orderTop_le_of_coeff_ne_zero hFq
        rwa [← order_eq_orderTop_of_ne_zero hF, WithTop.coe_le_coe] at htop
      rcases hβle.lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        have hq₂ : f₀.coeff q.snd ≠ 0 := fun h0 ↦ hq <| by
          change f.coeff ⟨q.fst, q.snd⟩ = 0; rw [← coeff_lexUncurryAlgEquiv, ← heq]; exact h0
        have htop₂ : f₀.orderTop ≤ q.snd := orderTop_le_of_coeff_ne_zero hq₂
        rwa [← order_eq_orderTop_of_ne_zero hf₀, WithTop.coe_le_coe] at htop₂
  refine ⟨hord, ?_⟩
  have htop : f.orderTop ≠ ⊤ := orderTop_ne_top.mpr hf
  have huntop : f.orderTop.untop htop = ⟨β₀, f₀.order⟩ := (WithTop.untop_eq_iff htop).mpr hord
  rw [leadingCoeff_of_ne_zero hf, huntop, ← coeff_lexUncurryAlgEquiv, leadingCoeff_of_ne_zero hf₀]
  congr 1
  exact ((WithTop.untop_eq_iff (orderTop_ne_top.mpr hf₀)).mpr
    (order_eq_orderTop_of_ne_zero hf₀).symm).symm

/-- Positivity of `toLex f` in `Lex (R⟦LexAddPair Γ₁ Γ₂⟧)` is equivalent to positivity of the
outer leading fiber `toLex ((lexUncurryAlgEquiv f).coeff (lexUncurryAlgEquiv f).order)` in
`Lex (R⟦Γ₂⟧)` together with `f ≠ 0`. -/
theorem lex_pos_iff_of_lexUncurry [CommRing R] [LinearOrder R] {f : R⟦LexAddPair Γ₁ Γ₂⟧} :
    0 < (toLex f : Lex (R⟦LexAddPair Γ₁ Γ₂⟧)) ↔
      f ≠ 0 ∧ 0 < (toLex ((lexUncurryAlgEquiv f).coeff (lexUncurryAlgEquiv f).order) :
        Lex (R⟦Γ₂⟧)) := by
  rw [← leadingCoeff_pos_iff, ← leadingCoeff_pos_iff]
  simp only [ofLex_toLex]
  by_cases hf : f = 0
  · subst hf
    simp only [leadingCoeff_zero, lt_self_iff_false, ne_eq, not_true_eq_false, false_and]
  · rw [(orderTop_and_leadingCoeff_of_lexUncurry hf).2]
    simp [hf]

end LexUncurryAndDeriv

section TwistedDeriv

variable {Γ₁ R S : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]

/-- Coefficientwise lift of an `R`-derivation `d : Derivation R S S` to Hahn series `S⟦Γ₁⟧`. -/
noncomputable def coeffwiseDerivation [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) : Derivation R (S⟦Γ₁⟧) (S⟦Γ₁⟧) where
  toFun F :=
    { coeff g := d (F.coeff g)
      isPWO_support' := F.isPWO_support.mono fun g hg h0 ↦ hg (by simp [h0]) }
  map_add' F G := by ext g; simp
  map_smul' r F := by ext g; simp
  map_one_eq_zero' := by
    ext g
    by_cases hg : g = 0 <;> simp [coeff_one, hg]
  leibniz' F G := by
    have hsub : ∀ H : S⟦Γ₁⟧,
        ({ coeff := fun g ↦ d (H.coeff g)
           isPWO_support' := H.isPWO_support.mono fun g hg h0 ↦ hg (by simp [h0]) } :
          S⟦Γ₁⟧).support ⊆ H.support :=
      fun H g hg h0 ↦ hg (by simp [h0])
    ext g
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, coeff_add]
    change d ((F * G).coeff g) = _
    rw [coeff_mul, map_sum,
      coeff_mul_right' G.isPWO_support (hsub G), mul_comm G,
      coeff_mul_left' F.isPWO_support (hsub F), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp only [Derivation.leibniz, smul_eq_mul]
    ring

@[simp]
theorem coeff_coeffwiseDerivation [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (F : S⟦Γ₁⟧) (g : Γ₁) :
    (coeffwiseDerivation d F).coeff g = d (F.coeff g) := by rfl

theorem support_coeffwiseDerivation_subset [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (F : S⟦Γ₁⟧) :
    (coeffwiseDerivation d F).support ⊆ F.support :=
  fun _ hg h0 ↦ hg (by simp [h0])

/-- Twisted Hahn series derivation `coeffwiseDerivation d + (weightDerivation w).restrictScalars R`
on `S⟦Γ₁⟧`, sending `∑ f_g t^g` to `∑ (d f_g + w g * f_g) t^g`. -/
noncomputable def twistedSeriesDerivation [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (w : Γ₁ →+ S) : Derivation R (S⟦Γ₁⟧) (S⟦Γ₁⟧) :=
  coeffwiseDerivation d + (weightDerivation w).restrictScalars R

@[simp]
theorem coeff_twistedSeriesDerivation [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (w : Γ₁ →+ S) (F : S⟦Γ₁⟧) (g : Γ₁) :
    (twistedSeriesDerivation d w F).coeff g = d (F.coeff g) + w g * F.coeff g := by
  simp [twistedSeriesDerivation]

theorem support_twistedSeriesDerivation_subset [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (w : Γ₁ →+ S) (F : S⟦Γ₁⟧) :
    (twistedSeriesDerivation d w F).support ⊆ F.support := by
  intro g hg h0
  apply hg
  simp [h0]

theorem twistedSeriesDerivation_C [CommRing R] [CommRing S] [Algebra R S]
    (d : Derivation R S S) (w : Γ₁ →+ S) (s : S) :
    twistedSeriesDerivation d w (C s : S⟦Γ₁⟧) = C (d s) := by
  ext g
  by_cases hg : g = 0
  · subst hg; simp
  · simp [C_apply, coeff_single_of_ne hg]

/-- Universal logarithmic-derivative valuation bound for `twistedSeriesDerivation`: over any
coefficient field `S`, for every nonzero Hahn series `F : S⟦Γ₁⟧`, the logarithmic derivative
`twistedSeriesDerivation d w F / F` has non-negative `Γ₁`-order (`0 ≤ orderTop`). -/
theorem zero_le_orderTop_twistedSeriesDerivation_div [CommRing R] [Field S] [Algebra R S]
    (d : Derivation R S S) (w : Γ₁ →+ S) {F : S⟦Γ₁⟧} (hF : F ≠ 0) :
    0 ≤ (twistedSeriesDerivation d w F / F).orderTop := by
  let β := F.order
  let G : S⟦Γ₁⟧ := single (-β) (1 : S) * F
  have hFG : F = single β (1 : S) * G := by
    simp [G, ← mul_assoc, single_mul_single]
  have hG0 : G ≠ 0 := fun h0 ↦ hF (by rw [hFG, h0, mul_zero])
  have hGord : G.orderTop = 0 := by
    refine orderTop_eq_of_le ?_ fun g hg ↦ ?_
    · change (single (-β) (1 : S) * F).coeff 0 ≠ 0
      rw [coeff_single_mul, one_mul, zero_sub, neg_neg]
      exact coeff_order_eq_zero.not.mpr hF
    · by_contra! hlt
      apply hg
      change (single (-β) (1 : S) * F).coeff g = 0
      rw [coeff_single_mul, one_mul, sub_neg_eq_add]
      refine coeff_eq_zero_of_lt_orderTop ?_
      rw [← order_eq_orderTop_of_ne_zero hF, WithTop.coe_lt_coe]
      have hlt' := add_lt_add_left hlt β
      rwa [zero_add] at hlt'
  have hG_order : G.order = 0 := by
    apply WithTop.coe_injective
    rw [order_eq_orderTop_of_ne_zero hG0, hGord, WithTop.coe_zero]
  have hGinv_ord : 0 ≤ (G⁻¹).orderTop := by
    have hinv0 : G⁻¹ ≠ 0 := inv_ne_zero hG0
    rw [← order_eq_orderTop_of_ne_zero hinv0, ← WithTop.coe_zero, WithTop.coe_le_coe]
    have hmul : (G * G⁻¹).order = G.order + (G⁻¹).order := order_mul hG0 hinv0
    rw [mul_inv_cancel₀ hG0, order_one, hG_order, zero_add] at hmul
    exact le_of_eq hmul
  have hDG_ord : 0 ≤ (twistedSeriesDerivation d w G).orderTop := by
    by_cases h0 : twistedSeriesDerivation d w G = 0
    · simp [h0]
    · obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr h0)
      rw [← hg]
      have hmem : g ∈ G.support :=
        support_twistedSeriesDerivation_subset d w G (coeff_orderTop_ne hg.symm)
      simpa [hGord] using orderTop_le_of_coeff_ne_zero hmem
  have hsingle_deriv : twistedSeriesDerivation d w (single β (1 : S)) = single β (w β) := by
    ext g
    by_cases hg : g = β
    · subst hg; simp
    · simp [coeff_single_of_ne hg]
  have hdiv :
      twistedSeriesDerivation d w F / F =
        C (w β) + twistedSeriesDerivation d w G * G⁻¹ := by
    have hF_deriv :
        twistedSeriesDerivation d w F =
          single β (1 : S) * (C (w β) * G + twistedSeriesDerivation d w G) := by
      conv_lhs => rw [hFG]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hsingle_deriv]
      have hw : G * single β (w β) = single β (1 : S) * (C (w β) * G) := by
        have hc : C (w β) * single β (1 : S) = single β (w β) := by
          rw [C_apply, single_mul_single, zero_add, mul_one]
        rw [← hc]
        ring
      rw [hw]
      ring
    have hs0 : (single β (1 : S) : S⟦Γ₁⟧) ≠ 0 := single_ne_zero one_ne_zero
    rw [hF_deriv, div_eq_mul_inv, hFG, mul_inv_rev]
    calc
      single β (1 : S) * (C (w β) * G + twistedSeriesDerivation d w G) *
          (G⁻¹ * (single β (1 : S))⁻¹)
        = (single β (1 : S) * (single β (1 : S))⁻¹) *
            ((C (w β) * G + twistedSeriesDerivation d w G) * G⁻¹) := by ring
      _ = C (w β) * (G * G⁻¹) + twistedSeriesDerivation d w G * G⁻¹ := by
        rw [mul_inv_cancel₀ hs0, one_mul, add_mul, mul_assoc]
      _ = C (w β) + twistedSeriesDerivation d w G * G⁻¹ := by
        rw [mul_inv_cancel₀ hG0, mul_one]
  rw [hdiv]
  refine le_trans ?_ min_orderTop_le_orderTop_add
  refine le_min ?_ ?_
  · by_cases hw0 : w β = 0
    · simp [hw0]
    · rw [C_apply, orderTop_single hw0, WithTop.coe_zero]
  · exact le_trans (add_nonneg hDG_ord hGinv_ord) orderTop_add_le_mul

end TwistedDeriv

section LexExtDeriv

variable {Γ₁ Γ₂ R : Type*} [AddCommGroup Γ₁] [LinearOrder Γ₁] [IsOrderedAddMonoid Γ₁]
  [AddCommGroup Γ₂] [LinearOrder Γ₂] [IsOrderedAddMonoid Γ₂]

/-- Lexicographic extension of an `R`-derivation `d` on `R⟦Γ₂⟧` and a weight map `w : Γ₁ →+ R⟦Γ₂⟧`
to `R⟦LexAddPair Γ₁ Γ₂⟧` via `lexUncurryAlgEquiv`. -/
noncomputable def lexExtDerivation [CommRing R]
    (d : Derivation R (R⟦Γ₂⟧) (R⟦Γ₂⟧)) (w : Γ₁ →+ R⟦Γ₂⟧) :
    Derivation R (R⟦LexAddPair Γ₁ Γ₂⟧) (R⟦LexAddPair Γ₁ Γ₂⟧) :=
  let D : (R⟦Γ₂⟧)⟦Γ₁⟧ →ₗ[R] (R⟦Γ₂⟧)⟦Γ₁⟧ := (twistedSeriesDerivation d w).toLinearMap
  let L : R⟦LexAddPair Γ₁ Γ₂⟧ →ₗ[R] R⟦LexAddPair Γ₁ Γ₂⟧ :=
    lexUncurryAlgEquiv.symm.toLinearMap.comp (D.comp lexUncurryAlgEquiv.toLinearMap)
  { toLinearMap := L
    map_one_eq_zero' := by
      have h0eq : lexUncurryAlgEquiv (0 : R⟦LexAddPair Γ₁ Γ₂⟧) = 0 := by
        ext g₁ g₂; rw [coeff_lexUncurryAlgEquiv, coeff_zero, coeff_zero, coeff_zero]
      have h1eq : lexUncurryAlgEquiv (1 : R⟦LexAddPair Γ₁ Γ₂⟧) = 1 :=
        map_one (lexUncurryAlgEquiv (Γ₁ := Γ₁) (Γ₂ := Γ₂) (R := R)).toRingEquiv
      apply lexUncurryAlgEquiv.injective
      change lexUncurryAlgEquiv (lexUncurryAlgEquiv.symm
        (twistedSeriesDerivation d w (lexUncurryAlgEquiv 1))) = lexUncurryAlgEquiv 0
      rw [lexUncurryAlgEquiv.apply_symm_apply, h1eq, Derivation.map_one_eq_zero, h0eq]
    leibniz' f g := by
      apply lexUncurryAlgEquiv.injective
      change lexUncurryAlgEquiv (lexUncurryAlgEquiv.symm
        (twistedSeriesDerivation d w (lexUncurryAlgEquiv (f * g)))) =
        lexUncurryAlgEquiv (f • L g + g • L f)
      rw [lexUncurryAlgEquiv.apply_symm_apply, map_mul, Derivation.leibniz,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      dsimp only [L, D]
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        lexUncurryAlgEquiv.apply_symm_apply]
      rfl }

@[simp] theorem lexUncurryAlgEquiv_lexExtDerivation [CommRing R]
    (d : Derivation R (R⟦Γ₂⟧) (R⟦Γ₂⟧)) (w : Γ₁ →+ R⟦Γ₂⟧) (f : R⟦LexAddPair Γ₁ Γ₂⟧) :
    lexUncurryAlgEquiv (lexExtDerivation d w f) =
      twistedSeriesDerivation d w (lexUncurryAlgEquiv f) := by
  exact lexUncurryAlgEquiv.apply_symm_apply _

/-- `lexExtDerivation d w` extends `d` along the right-factor embedding `LexAddPair.inr`. -/
@[simp] theorem lexExtDerivation_embDomain_inr [CommRing R]
    (d : Derivation R (R⟦Γ₂⟧) (R⟦Γ₂⟧)) (w : Γ₁ →+ R⟦Γ₂⟧) (x : R⟦Γ₂⟧) :
    lexExtDerivation d w (embDomain (LexAddPair.inrOrderEmbedding (Γ₁ := Γ₁) (Γ₂ := Γ₂)) x) =
      embDomain (LexAddPair.inrOrderEmbedding (Γ₁ := Γ₁) (Γ₂ := Γ₂)) (d x) := by
  apply lexUncurryAlgEquiv.injective
  rw [lexUncurryAlgEquiv_lexExtDerivation, lexUncurryAlgEquiv_embDomain_inr,
    twistedSeriesDerivation_C, lexUncurryAlgEquiv_embDomain_inr]

/-- Concrete non-vacuity witness on `ℚ⟦LexAddPair ℤ ℤ⟧`: the uncurried monomial at `⟨1, -1⟩` is
distinct from `1`. -/
theorem lexUncurry_single_ne_one :
    lexUncurryAlgEquiv (single (⟨(1 : ℤ), (-1 : ℤ)⟩ : LexAddPair ℤ ℤ) (1 : ℚ)) ≠ 1 := by
  intro h
  have hc := congrArg (fun F : (ℚ⟦ℤ⟧)⟦ℤ⟧ ↦ (F.coeff 1).coeff (-1)) h
  simp at hc

end LexExtDeriv

/-! ### 3. Directed `ℕ`-towers of linearly ordered `R`-algebra fields -/

/-- A directed `ℕ`-indexed tower of linearly ordered `R`-algebra fields `(obj n)_{n ∈ ℕ}`
connected by strictly monotone `R`-algebra homomorphisms. -/
structure NatOrderedFieldChain (R : Type*) [CommRing R] (obj : ℕ → Type*)
    [∀ n, Field (obj n)] [∀ n, LinearOrder (obj n)]
    [∀ n, IsStrictOrderedRing (obj n)] [∀ n, Algebra R (obj n)] where
  /-- One-step `R`-algebra transition map `obj n →ₐ[R] obj (n + 1)`. -/
  step : ∀ n, obj n →ₐ[R] obj (n + 1)
  /-- Each transition map is strictly order-preserving. -/
  step_strictMono : ∀ n, StrictMono (step n)

namespace NatOrderedFieldChain

variable {R : Type*} [CommRing R] {obj : ℕ → Type*}
  [∀ n, Field (obj n)] [∀ n, LinearOrder (obj n)]
  [∀ n, IsStrictOrderedRing (obj n)] [∀ n, Algebra R (obj n)]
  (C : NatOrderedFieldChain R obj)

/-- Multi-step `R`-algebra transition map `obj m →ₐ[R] obj n` along `h : m ≤ n`, defined by
recursion on `n`. -/
def transStep : ∀ {m n : ℕ}, m ≤ n → (obj m →ₐ[R] obj n)
  | m, 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ AlgHom.id R (obj m)
  | m, k + 1, h =>
    if hmk : m = k + 1 then
      hmk ▸ AlgHom.id R (obj m)
    else
      (C.step k).comp (transStep (Nat.le_of_lt_succ (lt_of_le_of_ne h hmk)))

@[simp]
theorem transStep_self {m : ℕ} (h : m ≤ m) (x : obj m) :
    C.transStep h x = x := by
  cases m <;> simp [transStep]

theorem transStep_of_le_succ {m k : ℕ} (hmk : m ≤ k) (h : m ≤ k + 1) (x : obj m) :
    C.transStep h x = C.step k (C.transStep hmk x) := by
  have hne : m ≠ k + 1 := by omega
  simp [transStep, hne]

@[simp]
theorem transStep_succ {m k : ℕ} (h : m ≤ k) (x : obj m) :
    C.transStep (Nat.le_succ_of_le h) x = C.step k (C.transStep h x) :=
  C.transStep_of_le_succ h (Nat.le_succ_of_le h) x

theorem transStep_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (x : obj a) :
    C.transStep hbc (C.transStep hab x) = C.transStep (hab.trans hbc) x := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := Nat.eq_zero_of_le_zero hbc
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ k ih =>
    by_cases hbk : b = k + 1
    · subst hbk; simp
    · have hbk' : b ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hbc hbk)
      rw [C.transStep_of_le_succ hbk' hbc,
        C.transStep_of_le_succ (hab.trans hbk') (hab.trans hbc), ih hbk']

theorem transStep_strictMono {a b : ℕ} (hab : a ≤ b) :
    StrictMono (C.transStep hab) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    intro x y hxy; simpa using hxy
  | succ k ih =>
    by_cases hak : a = k + 1
    · subst hak; intro x y hxy; simpa using hxy
    · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
      intro x y hxy
      rw [C.transStep_of_le_succ hak' hab, C.transStep_of_le_succ hak' hab]
      exact C.step_strictMono k (ih hak' hxy)

theorem transStep_injective {a b : ℕ} (hab : a ≤ b) :
    Function.Injective (C.transStep hab) :=
  (C.transStep_strictMono hab).injective

/-- Directed colimit equivalence relation on `Σ n : ℕ, obj n`. -/
def Rel (p q : Σ n : ℕ, obj n) : Prop :=
  C.transStep (Nat.le_max_left p.1 q.1) p.2 = C.transStep (Nat.le_max_right p.1 q.1) q.2

theorem rel_iff_exists {p q : Σ n : ℕ, obj n} :
    C.Rel p q ↔ ∃ (N : ℕ) (hp : p.1 ≤ N) (hq : q.1 ≤ N),
      C.transStep hp p.2 = C.transStep hq q.2 := by
  refine ⟨fun h ↦ ⟨max p.1 q.1, Nat.le_max_left _ _, Nat.le_max_right _ _, h⟩, ?_⟩
  rintro ⟨N, hp, hq, heq⟩
  let M := max (max p.1 q.1) N
  have hM₁ : max p.1 q.1 ≤ M := Nat.le_max_left _ _
  have hM₂ : N ≤ M := Nat.le_max_right _ _
  apply C.transStep_injective hM₁
  rw [C.transStep_comp (Nat.le_max_left p.1 q.1) hM₁,
    C.transStep_comp (Nat.le_max_right p.1 q.1) hM₁,
    ← C.transStep_comp hp hM₂, ← C.transStep_comp hq hM₂, heq]

/-- Directed colimit `Setoid` on `Σ n : ℕ, obj n`. -/
def colimitSetoid : Setoid (Σ n : ℕ, obj n) where
  r := C.Rel
  iseqv :=
    { refl p := by simp [Rel]
      symm {p q} h := by
        rcases C.rel_iff_exists.mp h with ⟨N, hp, hq, heq⟩
        exact C.rel_iff_exists.mpr ⟨N, hq, hp, heq.symm⟩
      trans {p q s} h₁ h₂ := by
        rcases C.rel_iff_exists.mp h₁ with ⟨N₁, hp₁, hq₁, heq₁⟩
        rcases C.rel_iff_exists.mp h₂ with ⟨N₂, hq₂, hs₂, heq₂⟩
        refine C.rel_iff_exists.mpr
          ⟨max N₁ N₂, hp₁.trans (Nat.le_max_left _ _), hs₂.trans (Nat.le_max_right _ _), ?_⟩
        rw [← C.transStep_comp hp₁ (Nat.le_max_left N₁ N₂), heq₁,
          C.transStep_comp hq₁ (Nat.le_max_left N₁ N₂),
          ← C.transStep_comp hq₂ (Nat.le_max_right N₁ N₂), heq₂,
          C.transStep_comp hs₂ (Nat.le_max_right N₁ N₂)] }

/-- The directed colimit carrier `varinjlim_n obj n` of a `NatOrderedFieldChain`. -/
@[ext]
structure Colimit where
  /-- Underlying quotient element in `Quotient C.colimitSetoid`. -/
  toQuot : Quotient C.colimitSetoid

/-- Stage constructor into `C.Colimit`. -/
def mkColim (n : ℕ) (x : obj n) : C.Colimit :=
  ⟨Quotient.mk C.colimitSetoid ⟨n, x⟩⟩

private lemma mkColim_eq_iff {m n : ℕ} {x : obj m} {y : obj n} :
    C.mkColim m x = C.mkColim n y ↔
      C.transStep (Nat.le_max_left m n) x = C.transStep (Nat.le_max_right m n) y := by
  rw [Colimit.ext_iff]
  exact Quotient.eq (r := C.colimitSetoid)

private lemma mkColim_transStep {m n : ℕ} (h : m ≤ n) (x : obj m) :
    C.mkColim n (C.transStep h x) = C.mkColim m x := by
  rw [mkColim_eq_iff]
  exact (C.rel_iff_exists (p := ⟨n, C.transStep h x⟩) (q := ⟨m, x⟩)).mpr
    ⟨n, le_refl n, h, C.transStep_self (le_refl n) (C.transStep h x)⟩

private lemma exists_common_rep (a : C.Colimit) :
    ∃ (n : ℕ) (x : obj n), a = C.mkColim n x := by
  rcases a with ⟨q⟩
  refine Quotient.inductionOn q fun ⟨n, x⟩ ↦ ⟨n, x, rfl⟩

private lemma exists_common_rep₂ (a b : C.Colimit) :
    ∃ (N : ℕ) (x y : obj N), a = C.mkColim N x ∧ b = C.mkColim N y := by
  rcases a with ⟨qa⟩
  rcases b with ⟨qb⟩
  refine Quotient.inductionOn₂ qa qb fun ⟨m, x⟩ ⟨n, y⟩ ↦ ?_
  refine ⟨max m n, C.transStep (Nat.le_max_left m n) x,
    C.transStep (Nat.le_max_right m n) y, ?_, ?_⟩
  · exact (C.mkColim_transStep (Nat.le_max_left m n) x).symm
  · exact (C.mkColim_transStep (Nat.le_max_right m n) y).symm

private lemma exists_common_rep₃ (a b c : C.Colimit) :
    ∃ (N : ℕ) (x y z : obj N),
      a = C.mkColim N x ∧ b = C.mkColim N y ∧ c = C.mkColim N z := by
  obtain ⟨N₁, x₁, y₁, rfl, rfl⟩ := C.exists_common_rep₂ a b
  obtain ⟨m, z, rfl⟩ := C.exists_common_rep c
  refine ⟨max N₁ m, C.transStep (Nat.le_max_left N₁ m) x₁,
    C.transStep (Nat.le_max_left N₁ m) y₁, C.transStep (Nat.le_max_right N₁ m) z, ?_, ?_, ?_⟩
  · exact (C.mkColim_transStep (Nat.le_max_left N₁ m) x₁).symm
  · exact (C.mkColim_transStep (Nat.le_max_left N₁ m) y₁).symm
  · exact (C.mkColim_transStep (Nat.le_max_right N₁ m) z).symm

instance : Zero C.Colimit := ⟨C.mkColim 0 0⟩

instance : One C.Colimit := ⟨C.mkColim 0 1⟩

/-- Addition on `C.Colimit` lifted from stages. -/
noncomputable def colimAdd (a b : C.Colimit) : C.Colimit :=
  ⟨Quotient.map₂ (sa := C.colimitSetoid) (sb := C.colimitSetoid) (sc := C.colimitSetoid)
    (fun p q ↦ (⟨max p.1 q.1,
      C.transStep (Nat.le_max_left p.1 q.1) p.2 +
        C.transStep (Nat.le_max_right p.1 q.1) q.2⟩ : Σ n : ℕ, obj n))
    (fun p₁ p₂ hp q₁ q₂ hq ↦ by
      rcases C.rel_iff_exists.mp hp with ⟨N₁, hp₁, hp₂, heqp⟩
      rcases C.rel_iff_exists.mp hq with ⟨N₂, hq₁, hq₂, heqq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max N₁ N₂)
      have hL : max p₁.1 q₁.1 ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hR : max p₂.1 q₂.1 ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hN₁ : N₁ ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN₂ : N₂ ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      refine C.rel_iff_exists.mpr ⟨M, hL, hR, ?_⟩
      simp only [map_add, C.transStep_comp]
      rw [← C.transStep_comp hp₁ hN₁, heqp, C.transStep_comp hp₂ hN₁,
        ← C.transStep_comp hq₁ hN₂, heqq, C.transStep_comp hq₂ hN₂])
    a.toQuot b.toQuot⟩

/-- Negation on `C.Colimit` lifted from stages. -/
noncomputable def colimNeg (a : C.Colimit) : C.Colimit :=
  ⟨Quotient.map (sa := C.colimitSetoid) (sb := C.colimitSetoid)
    (fun p ↦ (⟨p.1, -p.2⟩ : Σ n : ℕ, obj n))
    (fun p₁ p₂ hp ↦ by
      rcases C.rel_iff_exists.mp hp with ⟨N, hp₁, hp₂, heq⟩
      exact C.rel_iff_exists.mpr ⟨N, hp₁, hp₂, by simp [heq]⟩)
    a.toQuot⟩

/-- Multiplication on `C.Colimit` lifted from stages. -/
noncomputable def colimMul (a b : C.Colimit) : C.Colimit :=
  ⟨Quotient.map₂ (sa := C.colimitSetoid) (sb := C.colimitSetoid) (sc := C.colimitSetoid)
    (fun p q ↦ (⟨max p.1 q.1,
      C.transStep (Nat.le_max_left p.1 q.1) p.2 *
        C.transStep (Nat.le_max_right p.1 q.1) q.2⟩ : Σ n : ℕ, obj n))
    (fun p₁ p₂ hp q₁ q₂ hq ↦ by
      rcases C.rel_iff_exists.mp hp with ⟨N₁, hp₁, hp₂, heqp⟩
      rcases C.rel_iff_exists.mp hq with ⟨N₂, hq₁, hq₂, heqq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max N₁ N₂)
      have hL : max p₁.1 q₁.1 ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hR : max p₂.1 q₂.1 ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hN₁ : N₁ ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN₂ : N₂ ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      refine C.rel_iff_exists.mpr ⟨M, hL, hR, ?_⟩
      simp only [map_mul, C.transStep_comp]
      rw [← C.transStep_comp hp₁ hN₁, heqp, C.transStep_comp hp₂ hN₁,
        ← C.transStep_comp hq₁ hN₂, heqq, C.transStep_comp hq₂ hN₂])
    a.toQuot b.toQuot⟩

/-- Multiplicative inverse on `C.Colimit` lifted from stages. -/
noncomputable def colimInv (a : C.Colimit) : C.Colimit :=
  ⟨Quotient.map (sa := C.colimitSetoid) (sb := C.colimitSetoid)
    (fun p ↦ (⟨p.1, p.2⁻¹⟩ : Σ n : ℕ, obj n))
    (fun p₁ p₂ hp ↦ by
      rcases C.rel_iff_exists.mp hp with ⟨N, hp₁, hp₂, heq⟩
      refine C.rel_iff_exists.mpr ⟨N, hp₁, hp₂, ?_⟩
      change (C.transStep hp₁).toRingHom p₁.2⁻¹ = (C.transStep hp₂).toRingHom p₂.2⁻¹
      rw [map_inv₀, map_inv₀]; exact congrArg Inv.inv heq)
    a.toQuot⟩

noncomputable instance : Add C.Colimit := ⟨C.colimAdd⟩

noncomputable instance : Neg C.Colimit := ⟨C.colimNeg⟩

noncomputable instance : Mul C.Colimit := ⟨C.colimMul⟩

noncomputable instance : Inv C.Colimit := ⟨C.colimInv⟩

private lemma mkColim_zero (n : ℕ) : C.mkColim n 0 = 0 := by
  change C.mkColim n 0 = C.mkColim 0 0; simpa using C.mkColim_transStep (Nat.zero_le n) 0

private lemma mkColim_one (n : ℕ) : C.mkColim n 1 = 1 := by
  change C.mkColim n 1 = C.mkColim 0 1; simpa using C.mkColim_transStep (Nat.zero_le n) 1

private lemma mkColim_add (n : ℕ) (x y : obj n) :
    C.mkColim n x + C.mkColim n y = C.mkColim n (x + y) := by
  have heq : C.mkColim n x + C.mkColim n y = C.mkColim (max n n)
      (C.transStep (Nat.le_max_left n n) x + C.transStep (Nat.le_max_right n n) y) := by rfl
  rw [heq, mkColim_eq_iff]
  refine (C.rel_iff_exists (p := ⟨max n n, _⟩) (q := ⟨n, x + y⟩)).mpr
    ⟨n, le_of_eq (Nat.max_self n), le_refl n, ?_⟩
  simp [C.transStep_comp]

private lemma mkColim_neg (n : ℕ) (x : obj n) :
    -C.mkColim n x = C.mkColim n (-x) := rfl

private lemma mkColim_mul (n : ℕ) (x y : obj n) :
    C.mkColim n x * C.mkColim n y = C.mkColim n (x * y) := by
  have heq : C.mkColim n x * C.mkColim n y = C.mkColim (max n n)
      (C.transStep (Nat.le_max_left n n) x * C.transStep (Nat.le_max_right n n) y) := by rfl
  rw [heq, mkColim_eq_iff]
  refine (C.rel_iff_exists (p := ⟨max n n, _⟩) (q := ⟨n, x * y⟩)).mpr
    ⟨n, le_of_eq (Nat.max_self n), le_refl n, ?_⟩
  simp [C.transStep_comp]

private lemma mkColim_inv (n : ℕ) (x : obj n) :
    (C.mkColim n x)⁻¹ = C.mkColim n x⁻¹ := rfl

noncomputable instance : CommRing C.Colimit where
  add_assoc a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    simp only [mkColim_add, add_assoc]
  zero_add a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a; rw [← C.mkColim_zero n, mkColim_add, zero_add]
  add_zero a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a; rw [← C.mkColim_zero n, mkColim_add, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a
    rw [mkColim_neg, mkColim_add, neg_add_cancel, mkColim_zero]
  add_comm a b := by
    obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_common_rep₂ a b; rw [mkColim_add, mkColim_add, add_comm]
  mul_assoc a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    simp only [mkColim_mul, mul_assoc]
  one_mul a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a; rw [← C.mkColim_one n, mkColim_mul, one_mul]
  mul_one a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a; rw [← C.mkColim_one n, mkColim_mul, mul_one]
  left_distrib a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    simp only [mkColim_add, mkColim_mul, mul_add]
  right_distrib a b c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    simp only [mkColim_add, mkColim_mul, add_mul]
  zero_mul a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a
    rw [← C.mkColim_zero n, mkColim_mul, zero_mul, mkColim_zero]
  mul_zero a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a
    rw [← C.mkColim_zero n, mkColim_mul, mul_zero, mkColim_zero]
  mul_comm a b := by
    obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_common_rep₂ a b; rw [mkColim_mul, mkColim_mul, mul_comm]

noncomputable instance : Field C.Colimit where
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    change C.mkColim 0 0 = C.mkColim 0 1 at h
    rw [mkColim_eq_iff] at h; simp at h⟩
  mul_inv_cancel a ha := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a
    have hx : x ≠ 0 := fun h0 ↦ ha (by rw [h0]; exact C.mkColim_zero n)
    rw [mkColim_inv, mkColim_mul, mul_inv_cancel₀ hx, mkColim_one]
  inv_zero := by change (C.mkColim 0 0)⁻¹ = C.mkColim 0 0; rw [mkColim_inv, inv_zero]
  nnqsmul := _
  qsmul := _

/-- Order relation on `C.Colimit` lifted from stages. -/
def colimLE (a b : C.Colimit) : Prop :=
  Quotient.lift₂ (s₁ := C.colimitSetoid) (s₂ := C.colimitSetoid)
    (fun p q ↦ C.transStep (Nat.le_max_left p.1 q.1) p.2 ≤
      C.transStep (Nat.le_max_right p.1 q.1) q.2)
    (fun p₁ q₁ p₂ q₂ hp hq ↦ propext <| by
      rcases C.rel_iff_exists.mp hp with ⟨N₁, hp₁, hp₂, heqp⟩
      rcases C.rel_iff_exists.mp hq with ⟨N₂, hq₁, hq₂, heqq⟩
      let M := max (max (max p₁.1 q₁.1) (max p₂.1 q₂.1)) (max N₁ N₂)
      have hL : max p₁.1 q₁.1 ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      have hR : max p₂.1 q₂.1 ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      have hN₁ : N₁ ≤ M := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN₂ : N₂ ≤ M := le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      rw [← (C.transStep_strictMono hL).le_iff_le, ← (C.transStep_strictMono hR).le_iff_le]
      simp only [C.transStep_comp]
      rw [← C.transStep_comp hp₁ hN₁, heqp, C.transStep_comp hp₂ hN₁,
        ← C.transStep_comp hq₁ hN₂, heqq, C.transStep_comp hq₂ hN₂])
    a.toQuot b.toQuot

instance : LE C.Colimit := ⟨C.colimLE⟩

private lemma mkColim_le_mkColim_iff (n : ℕ) (x y : obj n) :
    C.mkColim n x ≤ C.mkColim n y ↔ x ≤ y := by
  change C.transStep (Nat.le_max_left n n) x ≤ C.transStep (Nat.le_max_right n n) y ↔ x ≤ y
  have hmax : max n n = n := Nat.max_self n
  rw [← (C.transStep_strictMono (le_of_eq hmax)).le_iff_le, C.transStep_comp, C.transStep_comp]
  rw [C.transStep_self, C.transStep_self]

noncomputable instance : LinearOrder C.Colimit where
  le_refl a := by
    obtain ⟨n, x, rfl⟩ := C.exists_common_rep a; exact (C.mkColim_le_mkColim_iff n x x).mpr le_rfl
  le_trans a b c hab hbc := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    exact (C.mkColim_le_mkColim_iff N x z).mpr <|
      le_trans ((C.mkColim_le_mkColim_iff N x y).mp hab) ((C.mkColim_le_mkColim_iff N y z).mp hbc)
  le_antisymm a b hab hba := by
    obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_common_rep₂ a b
    rw [le_antisymm ((C.mkColim_le_mkColim_iff N x y).mp hab)
      ((C.mkColim_le_mkColim_iff N y x).mp hba)]
  le_total a b := by
    obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_common_rep₂ a b
    rcases le_total x y with h | h
    · exact Or.inl ((C.mkColim_le_mkColim_iff N x y).mpr h)
    · exact Or.inr ((C.mkColim_le_mkColim_iff N y x).mpr h)
  toDecidableLE := Classical.decRel _

private lemma mkColim_lt_mkColim_iff (n : ℕ) (x y : obj n) :
    C.mkColim n x < C.mkColim n y ↔ x < y := by
  rw [lt_iff_le_not_ge, C.mkColim_le_mkColim_iff, C.mkColim_le_mkColim_iff, ← lt_iff_le_not_ge]

noncomputable instance : IsOrderedAddMonoid C.Colimit where
  add_le_add_left a b hab c := by
    obtain ⟨N, x, y, z, rfl, rfl, rfl⟩ := C.exists_common_rep₃ a b c
    rw [mkColim_add, mkColim_add, C.mkColim_le_mkColim_iff]
    exact add_le_add_left ((C.mkColim_le_mkColim_iff N x y).mp hab) z

noncomputable instance : ZeroLEOneClass C.Colimit where
  zero_le_one := by
    change C.mkColim 0 0 ≤ C.mkColim 0 1
    exact (C.mkColim_le_mkColim_iff 0 0 1).mpr zero_le_one

noncomputable instance : IsStrictOrderedRing C.Colimit :=
  IsStrictOrderedRing.of_mul_pos fun a b ha hb ↦ by
    obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_common_rep₂ a b
    rw [← C.mkColim_zero N] at ha hb ⊢
    rw [mkColim_mul, C.mkColim_lt_mkColim_iff]
    exact mul_pos ((C.mkColim_lt_mkColim_iff N 0 x).mp ha)
      ((C.mkColim_lt_mkColim_iff N 0 y).mp hb)

/-- Canonical `R`-algebra structure on `C.Colimit` factoring through stage `0`. -/
noncomputable instance : Algebra R C.Colimit :=
  RingHom.toAlgebra
    { toFun r := C.mkColim 0 (algebraMap R (obj 0) r)
      map_one' := by simp [mkColim_one]
      map_mul' r s := by simp [mkColim_mul]
      map_zero' := by simp [mkColim_zero]
      map_add' r s := by simp [mkColim_add] }

/-- Canonical stage embedding `C.of n : obj n →ₐ[R] C.Colimit`. -/
noncomputable def of (n : ℕ) : obj n →ₐ[R] C.Colimit where
  toFun x := C.mkColim n x
  map_one' := C.mkColim_one n
  map_mul' x y := (C.mkColim_mul n x y).symm
  map_zero' := C.mkColim_zero n
  map_add' x y := (C.mkColim_add n x y).symm
  commutes' r := by
    change C.mkColim n (algebraMap R (obj n) r) = C.mkColim 0 (algebraMap R (obj 0) r)
    rw [← AlgHom.commutes (C.transStep (Nat.zero_le n)) r]
    exact C.mkColim_transStep (Nat.zero_le n) _

/-- `C.of n` is strictly order-preserving. -/
theorem of_strictMono (n : ℕ) : StrictMono (C.of n) :=
  fun x y hxy ↦ (C.mkColim_lt_mkColim_iff n x y).mpr hxy

@[simp] theorem of_step (n : ℕ) (x : obj n) : C.of (n + 1) (C.step n x) = C.of n x := by
  change C.mkColim (n + 1) (C.step n x) = C.mkColim n x
  simpa using C.mkColim_transStep (Nat.le_succ n) x

@[simp] theorem of_transStep {m n : ℕ} (h : m ≤ n) (x : obj m) :
    C.of n (C.transStep h x) = C.of m x :=
  C.mkColim_transStep h x

/-- Every element of `C.Colimit` lies in the image of `C.of n` for some `n : ℕ`. -/
theorem exists_of (z : C.Colimit) : ∃ (n : ℕ) (x : obj n), z = C.of n x :=
  C.exists_common_rep z

/-- Every pair of elements of `C.Colimit` admits representatives at a common stage `N : ℕ`. -/
theorem exists_of₂ (a b : C.Colimit) :
    ∃ (N : ℕ) (x y : obj N), a = C.of N x ∧ b = C.of N y :=
  C.exists_common_rep₂ a b

/-- Untwisted lift of compatible stage `R`-derivations `d n` to `C.Colimit`. -/
noncomputable def liftDerivation (d : ∀ n, Derivation R (obj n) (obj n))
    (hcomm : ∀ n (x : obj n), C.step n (d n x) = d (n + 1) (C.step n x)) :
    Derivation R C.Colimit C.Colimit :=
  have htrans : ∀ {a b : ℕ} (hab : a ≤ b) (x : obj a),
      C.transStep hab (d a x) = d b (C.transStep hab x) := by
    intro a b hab x
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
    | succ k ih =>
      by_cases hak : a = k + 1
      · subst hak; simp
      · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
        rw [C.transStep_of_le_succ hak' hab, C.transStep_of_le_succ hak' hab, ih hak', hcomm]
  let toFun : C.Colimit → C.Colimit := fun a ↦
    ⟨Quotient.map (sa := C.colimitSetoid) (sb := C.colimitSetoid)
      (fun p ↦ (⟨p.1, d p.1 p.2⟩ : Σ n : ℕ, obj n))
      (fun p₁ p₂ hp ↦ by
        rcases C.rel_iff_exists.mp hp with ⟨N, hp₁, hp₂, heq⟩
        refine C.rel_iff_exists.mpr ⟨N, hp₁, hp₂, ?_⟩
        rw [htrans hp₁, htrans hp₂, heq])
      a.toQuot⟩
  have happly : ∀ n (x : obj n), toFun (C.of n x) = C.of n (d n x) := fun _ _ ↦ rfl
  { toFun := toFun
    map_add' a b := by
      obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_of₂ a b
      rw [← map_add, happly N (x + y), map_add, map_add, happly N x, happly N y]
    map_smul' r a := by
      obtain ⟨N, x, rfl⟩ := C.exists_of a
      simp only [RingHom.id_apply, Algebra.smul_def]
      rw [← AlgHom.commutes (C.of N) r, ← map_mul, happly N _, ← Algebra.smul_def,
        d N |>.map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, happly N x]
    map_one_eq_zero' := by
      change toFun 1 = 0
      rw [← map_one (C.of 0), happly 0 1, Derivation.map_one_eq_zero, map_zero]
    leibniz' a b := by
      change toFun (a * b) = a • toFun b + b • toFun a
      obtain ⟨N, x, y, rfl, rfl⟩ := C.exists_of₂ a b
      rw [← map_mul, happly N (x * y), Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
        map_mul, map_mul, happly N x, happly N y]
      simp [smul_eq_mul] }

@[simp] theorem liftDerivation_of (d : ∀ n, Derivation R (obj n) (obj n))
    (hcomm : ∀ n (x : obj n), C.step n (d n x) = d (n + 1) (C.step n x))
    (n : ℕ) (x : obj n) :
    C.liftDerivation d hcomm (C.of n x) = C.of n (d n x) := by
  change (C.liftDerivation d hcomm).toFun (C.of n x) = C.of n (d n x)
  rfl

/-- Constant-object `NatOrderedFieldChain` generated by iterating `σ : E →ₐ[R] E`. -/
def constEndo {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E] [Algebra R E]
    (σ : E →ₐ[R] E) (hσ : StrictMono σ) : NatOrderedFieldChain R (fun _ ↦ E) where
  step _ := σ
  step_strictMono _ := hσ

@[simp] theorem constEndo_step {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ) (k : ℕ) :
    (constEndo σ hσ).step k = σ := by rfl

/-- Iterated prefix product `∏_{m < k} (of m x₀)` in `(constEndo σ hσ).Colimit`. -/
noncomputable def chainPrefixProd {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ) (x₀ : E) :
    ℕ → (constEndo σ hσ).Colimit
  | 0 => 1
  | k + 1 => chainPrefixProd σ hσ x₀ k * (constEndo σ hσ).of k x₀

@[simp] theorem chainPrefixProd_zero {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ) (x₀ : E) :
    chainPrefixProd σ hσ x₀ 0 = 1 := by rfl

@[simp] theorem chainPrefixProd_succ {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ) (x₀ : E) (k : ℕ) :
    chainPrefixProd σ hσ x₀ (k + 1) =
      chainPrefixProd σ hσ x₀ k * (constEndo σ hσ).of k x₀ := by rfl

theorem chainPrefixProd_pos {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
    [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ) {x₀ : E} (hx₀ : 0 < x₀) :
    ∀ k : ℕ, 0 < chainPrefixProd σ hσ x₀ k
  | 0 => zero_lt_one
  | k + 1 => mul_pos (chainPrefixProd_pos σ hσ hx₀ k)
      (by simpa using (constEndo σ hσ).of_strictMono k hx₀)

/-- Multiplier-twisted derivation lift on `(constEndo σ hσ).Colimit`. -/
noncomputable def liftTwistedDerivation {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ)
    (d : Derivation R E E) {x₀ : E} (hx₀ : 0 < x₀)
    (htwist : ∀ f : E, d (σ f) = σ x₀ * σ (d f)) :
    Derivation R (constEndo σ hσ).Colimit (constEndo σ hσ).Colimit :=
  let Dstage : ∀ k : ℕ, E → (constEndo σ hσ).Colimit :=
    fun k f ↦ (chainPrefixProd σ hσ x₀ k)⁻¹ * (constEndo σ hσ).of k (d f)
  have hstep : ∀ k (f : E), Dstage (k + 1) (σ f) = Dstage k f := by
    intro k f
    have hpos : (constEndo σ hσ).of k x₀ ≠ 0 :=
      ne_of_gt (by simpa using (constEndo σ hσ).of_strictMono k hx₀)
    have hof_x₀ : (constEndo σ hσ).of (k + 1) (σ x₀) = (constEndo σ hσ).of k x₀ :=
      (constEndo σ hσ).of_step k x₀
    have hof_df : (constEndo σ hσ).of (k + 1) (σ (d f)) = (constEndo σ hσ).of k (d f) :=
      (constEndo σ hσ).of_step k (d f)
    dsimp only [Dstage]
    rw [chainPrefixProd_succ, htwist, map_mul, hof_x₀, hof_df, mul_inv_rev]
    calc
      (((constEndo σ hσ).of k x₀)⁻¹ * (chainPrefixProd σ hσ x₀ k)⁻¹) *
          ((constEndo σ hσ).of k x₀ * (constEndo σ hσ).of k (d f))
        = (chainPrefixProd σ hσ x₀ k)⁻¹ *
            (((constEndo σ hσ).of k x₀)⁻¹ * (constEndo σ hσ).of k x₀) *
            (constEndo σ hσ).of k (d f) := by ring
      _ = (chainPrefixProd σ hσ x₀ k)⁻¹ * (constEndo σ hσ).of k (d f) := by
          rw [inv_mul_cancel₀ hpos, mul_one]
  have htrans : ∀ {a b : ℕ} (hab : a ≤ b) (f : E),
      Dstage b ((constEndo σ hσ).transStep hab f) = Dstage a f := by
    intro a b hab f
    induction b with
    | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
    | succ k ih =>
      by_cases hak : a = k + 1
      · subst hak; simp
      · have hak' : a ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hab hak)
        rw [(constEndo σ hσ).transStep_of_le_succ hak' hab]
        exact (hstep k _).trans (ih hak')
  let toFun : (constEndo σ hσ).Colimit → (constEndo σ hσ).Colimit := fun a ↦
    Quotient.lift (s := (constEndo σ hσ).colimitSetoid) (fun p ↦ Dstage p.1 p.2)
      (fun p₁ p₂ hp ↦ by
        rcases (constEndo σ hσ).rel_iff_exists.mp hp with ⟨N, hp₁, hp₂, heq⟩
        rw [← htrans hp₁ p₁.2, ← htrans hp₂ p₂.2, heq])
      a.toQuot
  have happly : ∀ k (f : E), toFun ((constEndo σ hσ).of k f) = Dstage k f := fun _ _ ↦ rfl
  { toFun := toFun
    map_add' a b := by
      obtain ⟨N, x, y, rfl, rfl⟩ := (constEndo σ hσ).exists_of₂ a b
      rw [← map_add, happly N (x + y), happly N x, happly N y]
      simp [Dstage, map_add, mul_add]
    map_smul' r a := by
      obtain ⟨N, x, rfl⟩ := (constEndo σ hσ).exists_of a
      simp only [RingHom.id_apply, Algebra.smul_def]
      rw [← AlgHom.commutes ((constEndo σ hσ).of N) r, ← map_mul, happly N _, happly N x]
      dsimp only [Dstage]
      rw [← Algebra.smul_def, d.map_smul, Algebra.smul_def, map_mul, AlgHom.commutes]
      ring
    map_one_eq_zero' := by
      change toFun 1 = 0
      rw [← map_one ((constEndo σ hσ).of 0), happly 0 1]
      simp [Dstage]
    leibniz' a b := by
      change toFun (a * b) = a • toFun b + b • toFun a
      obtain ⟨N, x, y, rfl, rfl⟩ := (constEndo σ hσ).exists_of₂ a b
      rw [← map_mul, happly N (x * y), happly N x, happly N y]
      simp only [Dstage, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      ring }

@[simp] theorem liftTwistedDerivation_of {E : Type*} [Field E] [LinearOrder E]
    [IsStrictOrderedRing E] [Algebra R E] (σ : E →ₐ[R] E) (hσ : StrictMono σ)
    (d : Derivation R E E) {x₀ : E} (hx₀ : 0 < x₀)
    (htwist : ∀ f : E, d (σ f) = σ x₀ * σ (d f)) (k : ℕ) (f : E) :
    liftTwistedDerivation σ hσ d hx₀ htwist ((constEndo σ hσ).of k f) =
      (chainPrefixProd σ hσ x₀ k)⁻¹ * (constEndo σ hσ).of k (d f) := by
  change (liftTwistedDerivation σ hσ d hx₀ htwist).toFun ((constEndo σ hσ).of k f) = _
  rfl

end NatOrderedFieldChain

end HahnSeries
