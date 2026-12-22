module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Sigma
public import Mathlib.Order.Types.Arithmetic

import PaperLib.Order.Hom.SigmaLex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Order.CountableDenseLinearOrder

import all Mathlib.Order.Types.Arithmetic

/-!
# Scattered Linear Orders, Order-Type Operations, and Hausdorff's Dense-Sum Representation

A linear order `α` is *scattered* (`PaperLib.Order.IsScattered α`) if there exists no order
embedding `ℚ ↪o α` (equivalently, no subset `s : Set α` is order-isomorphic to `ℚ`). This module
develops the foundational theory of scattered linear orders, order-type duality and indexed
lexicographic sums on `OrderType`, Cantor's order-type characterization of `η = OrderType.type ℚ`
(exposing `PaperLib.OrderType.eta_def` and `PaperLib.OrderType.theta_def` via
`import all Mathlib.Order.Types.Arithmetic`), and Hausdorff's dense-sum condensation theorem.

## Main definitions

- `PaperLib.Order.IsScattered`: scattered linear orders admitting no order embedding `ℚ ↪o α`.
- `PaperLib.Order.ScatteredIntervalRel`, `PaperLib.Order.scatteredCondensationSetoid`,
  `PaperLib.Order.ScatteredCondensation`, `PaperLib.Order.ScatteredCondensation.Fiber`,
  `PaperLib.Order.hausdorffDenseSumIso`: Hausdorff's scattered-interval condensation quotient and
  the explicit order isomorphism `L ≃o Σₗ c : ScatteredCondensation L, c.Fiber`.
- `PaperLib.OrderType.dual`, `PaperLib.OrderType.omegaStar`, `PaperLib.OrderType.zeta`,
  `PaperLib.OrderType.sum`, `PaperLib.OrderType.IsScattered`: order-type reversal involution,
  `ω*`, `ζ = ω* + ω`, indexed lexicographic sums, and scattered order types.

## Main results

- `PaperLib.Order.isScattered_def`, `PaperLib.Order.isScattered_iff`,
  `PaperLib.Order.isScattered_iff_forall_set_isEmpty_orderIso`,
  `PaperLib.Order.isScattered_iff_forall_nontrivial_not_denselyOrdered`,
  `PaperLib.Order.isScattered_tfae`: equivalence of the rational-embedding, rational-suborder, and
  no-nontrivial-dense-suborder characterizations.
- `PaperLib.Order.IsScattered.of_orderEmbedding`, `PaperLib.Order.OrderIso.isScattered_iff`,
  `PaperLib.Order.instIsScatteredOrderDual`, `PaperLib.Order.instIsScatteredSubtype`,
  `PaperLib.Order.IsScattered.subset`, `PaperLib.Order.instIsScatteredOfWellFoundedLT`,
  `PaperLib.Order.instIsScatteredOfWellFoundedGT`, `PaperLib.Order.instIsScatteredOfFinite`,
  `PaperLib.Order.instIsScatteredSigmaLex`, `PaperLib.Order.instIsScatteredSumLex`,
  `PaperLib.Order.isScattered_union`, `PaperLib.Order.instIsScatteredUnion`: closure properties of
  scatteredness.
- `PaperLib.Order.instIsScatteredNat`, `PaperLib.Order.instIsScatteredNatDual`,
  `PaperLib.Order.instIsScatteredInt`, `PaperLib.Order.not_isScattered_rat`,
  `PaperLib.Order.not_isScattered_real`: scattered and non-scattered witnesses.
- `PaperLib.OrderType.eta_def`, `PaperLib.OrderType.theta_def`, `PaperLib.OrderType.type_int`,
  `PaperLib.OrderType.isScattered_iff_not_eta_le`, `PaperLib.OrderType.type_eq_lift_eta_iff`,
  `PaperLib.OrderType.exists_denselyOrdered_sum_isScattered`: definitional bridges for `η` and `θ`,
  `type ℤ = ζ`, Cantor's characterization of `lift.{u} η`, and the `OrderType` dense-sum theorem.

## References

- F. Hausdorff, *Grundzüge einer Theorie der geordneten Mengen*, Math. Ann. 65 (1908), 435–505,
  doi:10.1007/bf01451165.
- G. Cantor, *Beiträge zur Begründung der transfiniten Mengenlehre*, Math. Ann. 46 (1895),
  481–512, doi:10.1007/bf02124929.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press, New York,
  1982, doi:10.1016/s0079-8169(08)x6040-4.
- T. Jech, *Set Theory*, The Third Millennium Edition, Springer Monographs in Mathematics,
  Springer, Berlin, 2003, doi:10.1007/3-540-44761-x.
-/

public section

universe u v

/-! ### Private rational-interval and integer-decomposition helpers -/

section PrivateHelpers

private noncomputable def ratIsoIoo {a b : ℚ} (hab : a < b) : ℚ ≃o ↥(Set.Ioo a b) :=
  have : Nonempty ↥(Set.Ioo a b) := let ⟨m, hm⟩ := exists_between hab; ⟨⟨m, hm⟩⟩
  have : DenselyOrdered ↥(Set.Ioo a b) :=
    ⟨fun x y hxy ↦ let ⟨z, hxz, hzy⟩ := exists_between (Subtype.coe_lt_coe.mpr hxy)
      ⟨⟨z, x.property.1.trans hxz, hzy.trans y.property.2⟩, hxz, hzy⟩⟩
  have : NoMinOrder ↥(Set.Ioo a b) :=
    ⟨fun x ↦ let ⟨z, haz, hzx⟩ :=
        exists_between x.property.1; ⟨⟨z, haz, hzx.trans x.property.2⟩, hzx⟩⟩
  have : NoMaxOrder ↥(Set.Ioo a b) :=
    ⟨fun x ↦ let ⟨z, hxz, hzb⟩ :=
        exists_between x.property.2; ⟨⟨z, x.property.1.trans hxz, hzb⟩, hxz⟩⟩
  Classical.choice (Order.iso_of_countable_dense (α := ℚ) (β := ↥(Set.Ioo a b)))

private def intOrderIsoNatDualSumLexNat : ℤ ≃o ℕᵒᵈ ⊕ₗ ℕ where
  toFun z :=
    if 0 ≤ z then toLex (Sum.inr z.toNat)
    else toLex (Sum.inl (OrderDual.toDual (-z - 1).toNat))
  invFun s :=
    match ofLex s with
    | Sum.inl n => -((OrderDual.ofDual n : ℕ) : ℤ) - 1
    | Sum.inr n => (n : ℤ)
  left_inv z := by
    by_cases hz : 0 ≤ z
    · simp only [hz, ↓reduceIte, ofLex_toLex, Int.toNat_of_nonneg hz]
    · have hz' : 0 ≤ -z - 1 := by omega
      simp only [hz, ↓reduceIte, ofLex_toLex, OrderDual.ofDual_toDual]
      have hcast : ((-z - 1).toNat : ℤ) = -z - 1 := Int.toNat_of_nonneg hz'
      omega
  right_inv s := by
    induction s using Lex.rec with | h s =>
    rcases s with n | n
    · dsimp only [ofLex_toLex]
      have hk : ¬ (0 ≤ -((OrderDual.ofDual n : ℕ) : ℤ) - 1) := by omega
      simp only [hk, ↓reduceIte]
      congr 2; apply OrderDual.ext; rw [OrderDual.ofDual_toDual]; omega
    · dsimp only [ofLex_toLex]
      have hn : 0 ≤ (n : ℤ) := Nat.cast_nonneg n
      simp only [hn, ↓reduceIte, Int.toNat_natCast]
  map_rel_iff' {z₁ z₂} := by
    change (if 0 ≤ z₁ then toLex (Sum.inr z₁.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₁ - 1).toNat))) ≤
      (if 0 ≤ z₂ then toLex (Sum.inr z₂.toNat)
        else toLex (Sum.inl (OrderDual.toDual (-z₂ - 1).toNat))) ↔ z₁ ≤ z₂
    by_cases h₁ : 0 ≤ z₁ <;> by_cases h₂ : 0 ≤ z₂
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inr_le_inr_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.not_inr_le_inl, false_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inr, true_iff]; omega
    · simp only [h₁, h₂, ↓reduceIte, Sum.Lex.inl_le_inl_iff, OrderDual.toDual_le_toDual]; omega

private def finTwoOrderIsoBool : Fin 2 ≃o Bool where
  toFun i := decide (i.val = 1)
  invFun b := bif b then 1 else 0
  left_inv := fun ⟨v, hv⟩ ↦ by ext; rcases v with _ | _ | v <;> first | rfl | omega
  right_inv b := by cases b <;> rfl
  map_rel_iff' := fun {i₁ i₂} ↦ by
    obtain ⟨v₁, hv₁⟩ := i₁; obtain ⟨v₂, hv₂⟩ := i₂
    change decide (v₁ = 1) ≤ decide (v₂ = 1) ↔ (⟨v₁, hv₁⟩ : Fin 2) ≤ ⟨v₂, hv₂⟩
    rw [Fin.mk_le_mk]
    rcases v₁ with _ | _ | v₁ <;> rcases v₂ with _ | _ | v₂ <;> first | decide | omega

private lemma sigmaLex_mk_le_mk_iff {ι : Type*} {α : ι → Type*} [Preorder ι] [∀ i, LE (α i)]
    {i : ι} {x₁ x₂ : α i} :
    (toLex ⟨i, x₁⟩ : Σₗ j, α j) ≤ toLex ⟨i, x₂⟩ ↔ x₁ ≤ x₂ := by
  rw [Sigma.Lex.le_def]
  refine ⟨?_, fun h ↦ Or.inr ⟨rfl, h⟩⟩
  rintro (hlt | ⟨heq, hle⟩)
  · exact (lt_irrefl i hlt).elim
  · have hrfl : heq = rfl := rfl; rwa [hrfl] at hle

private lemma sigmaLex_mk_le_mk_iff_of_ne {ι : Type*} {α : ι → Type*} [LT ι] [∀ i, LE (α i)]
    {i₁ i₂ : ι} (hi : i₁ ≠ i₂) {x₁ : α i₁} {x₂ : α i₂} :
    (toLex ⟨i₁, x₁⟩ : Σₗ j, α j) ≤ toLex ⟨i₂, x₂⟩ ↔ i₁ < i₂ := by
  rw [Sigma.Lex.le_def]
  exact ⟨fun h ↦ h.resolve_right fun ⟨heq, _⟩ ↦ hi heq, Or.inl⟩

private def sigmaLexDualOrderIso {ι : Type v} {α : ι → Type u} [Preorder ι]
    [∀ i, Preorder (α i)] :
    (Σₗ i : ι, α i)ᵒᵈ ≃o Σₗ i : ιᵒᵈ, (α (OrderDual.ofDual i))ᵒᵈ where
  toFun p :=
    toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual p)).1,
      OrderDual.toDual (ofLex (OrderDual.ofDual p)).2⟩
  invFun q :=
    OrderDual.toDual (toLex ⟨OrderDual.ofDual (ofLex q).1, OrderDual.ofDual (ofLex q).2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {p₁ p₂} := by
    induction h₁ : OrderDual.ofDual p₁ using Lex.rec with | h q₁ =>
    induction h₂ : OrderDual.ofDual p₂ using Lex.rec with | h q₂ =>
    obtain ⟨i₁, x₁⟩ := q₁; obtain ⟨i₂, x₂⟩ := q₂
    have hp₁ : p₁ = OrderDual.toDual (toLex ⟨i₁, x₁⟩) := by rw [← h₁, OrderDual.toDual_ofDual]
    have hp₂ : p₂ = OrderDual.toDual (toLex ⟨i₂, x₂⟩) := by rw [← h₂, OrderDual.toDual_ofDual]
    subst hp₁ hp₂
    let β : ιᵒᵈ → Type u := fun i ↦ (α (OrderDual.ofDual i))ᵒᵈ
    by_cases hi : i₁ = i₂
    · subst hi
      exact (sigmaLex_mk_le_mk_iff (α := β) (i := OrderDual.toDual i₁)).trans
        (OrderDual.toDual_le_toDual.trans sigmaLex_mk_le_mk_iff.symm)
    · have hdual : OrderDual.toDual i₁ ≠ OrderDual.toDual i₂ := OrderDual.toDual.injective.ne hi
      exact (sigmaLex_mk_le_mk_iff_of_ne (α := β) hdual).trans
        (OrderDual.toDual_lt_toDual.trans (sigmaLex_mk_le_mk_iff_of_ne (Ne.symm hi)).symm)

private lemma sigmaLex_snd_cast_lt {ι : Type*} {α : ι → Type*} [Preorder ι]
    [∀ i, Preorder (α i)] {p₁ p₂ : Σₗ i, α i} {i₀ : ι}
    (h₁ : (ofLex p₁).1 = i₀) (h₂ : (ofLex p₂).1 = i₀) (hlt : p₁ < p₂) :
    h₁ ▸ (ofLex p₁).2 < h₂ ▸ (ofLex p₂).2 := by
  induction p₁ using Lex.rec with | h p₁ =>
  induction p₂ using Lex.rec with | h p₂ =>
  obtain ⟨j₁, x₁⟩ := p₁; obtain ⟨j₂, x₂⟩ := p₂
  change j₁ = i₀ at h₁; change j₂ = i₀ at h₂; subst h₁ h₂
  rcases Sigma.Lex.lt_def.mp hlt with hjlt | ⟨hjeq, hxlt⟩
  · exact (lt_irrefl _ hjlt).elim
  · have hrfl : hjeq = rfl := rfl; rwa [hrfl] at hxlt

end PrivateHelpers

namespace PaperLib.Order

/-! ### Scattered linear orders and closure properties -/

/-- A linear order `α` is *scattered* if there exists no order embedding from `ℚ` into `α`. -/
class IsScattered (α : Type*) [LinearOrder α] : Prop where
  /-- A scattered linear order admits no order embedding `ℚ ↪o α`. -/
  isEmpty_rat_orderEmbedding : IsEmpty (ℚ ↪o α)

/-- Definitional expansion of `PaperLib.Order.IsScattered`. -/
theorem isScattered_def (α : Type*) [LinearOrder α] : IsScattered α ↔ IsEmpty (ℚ ↪o α) :=
  ⟨fun h ↦ h.isEmpty_rat_orderEmbedding, fun h ↦ ⟨h⟩⟩

/-- A linear order `α` is scattered if and only if `ℚ ↪o α` is empty. -/
@[grind =]
theorem isScattered_iff {α : Type*} [LinearOrder α] : IsScattered α ↔ IsEmpty (ℚ ↪o α) :=
  isScattered_def α

/-- A linear order is scattered if and only if none of its subsets is order-isomorphic to `ℚ`. -/
theorem isScattered_iff_forall_set_isEmpty_orderIso {α : Type*} [LinearOrder α] :
    IsScattered α ↔ ∀ s : Set α, IsEmpty (↥s ≃o ℚ) where
  mp h s := ⟨fun e ↦ h.isEmpty_rat_orderEmbedding.false
    (e.symm.toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ s)))⟩
  mpr h := ⟨⟨fun f ↦ (h (Set.range f)).false f.orderIso.symm⟩⟩

/-- A linear order is scattered if and only if no subset containing at least two elements is
densely ordered in its induced order. -/
theorem isScattered_iff_forall_nontrivial_not_denselyOrdered {α : Type*} [LinearOrder α] :
    IsScattered α ↔ ∀ s : Set α, s.Nontrivial → ¬ DenselyOrdered ↥s where
  mp h s hs _ := by
    obtain ⟨a, ha, b, hb, hab⟩ := hs
    have : Nontrivial ↥s := ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, fun heq ↦ hab (congrArg Subtype.val heq)⟩⟩
    obtain ⟨φ⟩ := _root_.Order.embedding_from_countable_to_dense (α := ℚ) (β := ↥s)
    exact h.isEmpty_rat_orderEmbedding.false (φ.trans (OrderEmbedding.subtype (· ∈ s)))
  mpr h := ⟨⟨fun f ↦ by
    have hne : (Set.range f).Nontrivial :=
      ⟨f 0, ⟨0, rfl⟩, f 1, ⟨1, rfl⟩, f.injective.ne zero_ne_one⟩
    refine h (Set.range f) hne ⟨fun x y hxy ↦ ?_⟩
    let e : ℚ ≃o ↥(Set.range f) := f.orderIso
    obtain ⟨q, hxq, hqy⟩ := exists_between (e.symm.lt_iff_lt.mpr hxy)
    exact ⟨e q, e.symm_apply_lt.mp hxq, e.lt_symm_apply.mp hqy⟩⟩⟩

/-- Four-way equivalence of scatteredness, absence of rational order embeddings, absence of
rational suborders, and absence of nontrivial densely ordered suborders. -/
theorem isScattered_tfae (α : Type*) [LinearOrder α] :
    List.TFAE [IsScattered α, IsEmpty (ℚ ↪o α), ∀ s : Set α, IsEmpty (↥s ≃o ℚ),
      ∀ s : Set α, s.Nontrivial → ¬ DenselyOrdered ↥s] := by
  refine List.tfae_of_forall (b := IsScattered α) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rfl
  · exact isScattered_iff.symm
  · exact isScattered_iff_forall_set_isEmpty_orderIso.symm
  · exact isScattered_iff_forall_nontrivial_not_denselyOrdered.symm

/-- Scatteredness pulls back along any order embedding. -/
theorem IsScattered.of_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    [hβ : IsScattered β] (f : α ↪o β) : IsScattered α :=
  ⟨⟨fun g ↦ hβ.isEmpty_rat_orderEmbedding.false (g.trans f)⟩⟩

/-- Order-isomorphic linear orders are simultaneously scattered or non-scattered. -/
theorem OrderIso.isScattered_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : IsScattered α ↔ IsScattered β :=
  ⟨fun _ ↦ IsScattered.of_orderEmbedding e.symm.toOrderEmbedding,
    fun _ ↦ IsScattered.of_orderEmbedding e.toOrderEmbedding⟩

/-- The dual linear order `αᵒᵈ` of a scattered linear order `α` is scattered. -/
instance instIsScatteredOrderDual {α : Type*} [LinearOrder α] [hα : IsScattered α] :
    IsScattered αᵒᵈ :=
  ⟨⟨fun f ↦ hα.isEmpty_rat_orderEmbedding.false <|
    OrderEmbedding.ofStrictMono (fun q ↦ OrderDual.ofDual (f (-q))) fun _ _ hlt ↦
      OrderDual.ofDual_lt_ofDual.mpr (f.strictMono (neg_lt_neg hlt))⟩⟩

/-- Every subset `s : Set α` of a scattered linear order `α` is scattered in its induced order. -/
instance instIsScatteredSubtype {α : Type*} [LinearOrder α] [IsScattered α] (s : Set α) :
    IsScattered ↥s :=
  IsScattered.of_orderEmbedding (OrderEmbedding.subtype (· ∈ s))

/-- Any subset of a scattered subset in a linear order is scattered. -/
theorem IsScattered.subset {α : Type*} [LinearOrder α] {s t : Set α} (ht : IsScattered ↥t)
    (hst : s ⊆ t) : IsScattered ↥s :=
  IsScattered.of_orderEmbedding (hβ := ht)
    (OrderEmbedding.ofStrictMono (Set.inclusion hst) fun _ _ h ↦ h)

/-- Every linear order whose strict `<` relation is well-founded (every well-order) is
scattered. -/
instance instIsScatteredOfWellFoundedLT {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    IsScattered α := by
  refine ⟨⟨fun f ↦ ?_⟩⟩
  have hwf : WellFounded (fun m n : ℕ ↦ f (-(m : ℚ)) < f (-(n : ℚ))) :=
    InvImage.wf (fun n : ℕ ↦ f (-(n : ℚ))) wellFounded_lt
  obtain ⟨n, -, hn⟩ := hwf.has_min Set.univ ⟨0, trivial⟩
  exact hn (n + 1) trivial (f.strictMono (neg_lt_neg (Nat.cast_lt.mpr (Nat.lt_succ_self n))))

/-- Every linear order whose reverse strict `>` relation is well-founded is scattered. -/
instance instIsScatteredOfWellFoundedGT {α : Type*} [LinearOrder α] [WellFoundedGT α] :
    IsScattered α := by
  have : IsScattered αᵒᵈ := instIsScatteredOfWellFoundedLT
  exact (OrderIso.isScattered_iff (_root_.OrderIso.dualDual α)).mpr inferInstance

/-- Every finite linear order is scattered. -/
instance instIsScatteredOfFinite {α : Type*} [LinearOrder α] [Finite α] : IsScattered α :=
  instIsScatteredOfWellFoundedLT

/-- An indexed lexicographic sum `Σₗ i, α i` of scattered linear orders over a scattered index
linear order `ι` is scattered. -/
instance instIsScatteredSigmaLex {ι : Type*} {α : ι → Type*} [LinearOrder ι]
    [∀ i, LinearOrder (α i)] [hι : IsScattered ι] [hα : ∀ i, IsScattered (α i)] :
    IsScattered (Σₗ i, α i) := by
  refine ⟨⟨fun φ ↦ ?_⟩⟩
  let π : (Σₗ i, α i) → ι := fun p ↦ (ofLex p).1
  have hπ : Monotone π := fun _ _ hle ↦
    (Sigma.Lex.le_def.mp hle).elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le
  by_cases hconst : ∃ a b : ℚ, a < b ∧ π (φ a) = π (φ b)
  · obtain ⟨a, b, hab, heq⟩ := hconst
    let i₀ : ι := π (φ a)
    have hmem : ∀ q : ↥(Set.Ioo a b), (ofLex (φ q.val)).1 = i₀ := fun q ↦
      le_antisymm ((hπ (φ.monotone q.property.2.le)).trans_eq heq.symm) (hπ
          (φ.monotone q.property.1.le))
    let ψ : ↥(Set.Ioo a b) ↪o α i₀ :=
      OrderEmbedding.ofStrictMono (fun q ↦ hmem q ▸ (ofLex (φ q.val)).2) fun q₁ q₂ hlt ↦
        sigmaLex_snd_cast_lt (hmem q₁) (hmem q₂) (φ.strictMono (Subtype.coe_lt_coe.mpr hlt))
    exact (hα i₀).isEmpty_rat_orderEmbedding.false ((ratIsoIoo hab).toOrderEmbedding.trans ψ)
  · push Not at hconst
    exact hι.isEmpty_rat_orderEmbedding.false <|
      OrderEmbedding.ofStrictMono (fun q ↦ π (φ q)) fun a b hab ↦
        lt_of_le_of_ne (hπ (φ.monotone hab.le)) (hconst a b hab)

/-- The binary lexicographic sum `α ⊕ₗ β` of two scattered linear orders is scattered. -/
instance instIsScatteredSumLex {α β : Type*} [LinearOrder α] [LinearOrder β]
    [hα : IsScattered α] [hβ : IsScattered β] : IsScattered (α ⊕ₗ β) := by
  refine ⟨⟨fun φ ↦ ?_⟩⟩
  by_cases hinr : ∃ q₀ : ℚ, ∃ b₀ : β, φ q₀ = toLex (Sum.inr b₀)
  · obtain ⟨q₀, b₀, hq₀⟩ := hinr
    have hall : ∀ q : ↥(Set.Ioo q₀ (q₀ + 1)), ∃ b : β, φ q.val = toLex (Sum.inr b) := fun q ↦ by
      have hlt : toLex (Sum.inr b₀) < φ q.val := hq₀ ▸ φ.strictMono q.property.1
      induction hφ : φ q.val using Lex.rec with | h s =>
      rcases s with a | b
      · rw [hφ] at hlt; exact (Sum.Lex.not_inr_le_inl hlt.le).elim
      · exact ⟨b, rfl⟩
    let ψ : ↥(Set.Ioo q₀ (q₀ + 1)) ↪o β :=
      OrderEmbedding.ofStrictMono (fun q ↦ Classical.choose (hall q)) fun q₁ q₂ hlt ↦ by
        have hφlt : φ q₁.val < φ q₂.val := φ.strictMono (Subtype.coe_lt_coe.mpr hlt)
        rwa [Classical.choose_spec (hall q₁), Classical.choose_spec (hall q₂),
          Sum.Lex.inr_lt_inr_iff] at hφlt
    exact hβ.isEmpty_rat_orderEmbedding.false
      ((ratIsoIoo (lt_add_one q₀)).toOrderEmbedding.trans ψ)
  · have hall : ∀ q : ℚ, ∃ a : α, φ q = toLex (Sum.inl a) := fun q ↦ by
      induction hφ : φ q using Lex.rec with | h s =>
      rcases s with a | b
      · exact ⟨a, rfl⟩
      · exact (hinr ⟨q, b, hφ⟩).elim
    let ψ : ℚ ↪o α :=
      OrderEmbedding.ofStrictMono (fun q ↦ Classical.choose (hall q)) fun q₁ q₂ hlt ↦ by
        have hφlt : φ q₁ < φ q₂ := φ.strictMono hlt
        rwa [Classical.choose_spec (hall q₁), Classical.choose_spec (hall q₂),
          Sum.Lex.inl_lt_inl_iff] at hφlt
    exact hα.isEmpty_rat_orderEmbedding.false ψ

/-- The union `s ∪ t` of two scattered subsets of a linear order is scattered. -/
theorem isScattered_union {α : Type*} [LinearOrder α] {s t : Set α}
    (hs : IsScattered ↥s) (ht : IsScattered ↥t) : IsScattered ↥(s ∪ t) := by
  refine ⟨⟨fun φ ↦ ?_⟩⟩
  let A : Set ℚ := {q : ℚ | (φ q).val ∈ s}
  by_cases hdisj : ∃ a b : ℚ, a < b ∧ Disjoint (Set.Ioo a b) A
  · obtain ⟨a, b, hab, hdisj⟩ := hdisj
    let ψ : ↥(Set.Ioo a b) ↪o ↥t :=
      OrderEmbedding.ofStrictMono
        (fun q ↦ ⟨(φ q.val).val, (φ q.val).property.resolve_left
            (Set.disjoint_left.mp hdisj q.property)⟩)
        fun q₁ q₂ hlt ↦ Subtype.coe_lt_coe.mp (φ.strictMono (Subtype.coe_lt_coe.mpr hlt))
    exact ht.isEmpty_rat_orderEmbedding.false ((ratIsoIoo hab).toOrderEmbedding.trans ψ)
  · have hmeet : ∀ a b : ℚ, a < b → ∃ c ∈ Set.Ioo a b, c ∈ A := fun a b hab ↦
      Set.not_disjoint_iff.mp fun hd ↦ hdisj ⟨a, b, hab, hd⟩
    obtain ⟨c₀, -, hc₀⟩ := hmeet 0 1 zero_lt_one
    have : Nonempty ↥A := ⟨⟨c₀, hc₀⟩⟩
    have : DenselyOrdered ↥A :=
      ⟨fun x y hxy ↦ let ⟨c, hc, hcA⟩ := hmeet x.val y.val (Subtype.coe_lt_coe.mpr hxy)
        ⟨⟨c, hcA⟩, hc.1, hc.2⟩⟩
    have : NoMinOrder ↥A :=
      ⟨fun x ↦ let ⟨c, hc, hcA⟩ := hmeet (x.val - 1) x.val (sub_one_lt x.val); ⟨⟨c, hcA⟩, hc.2⟩⟩
    have : NoMaxOrder ↥A :=
      ⟨fun x ↦ let ⟨c, hc, hcA⟩ := hmeet x.val (x.val + 1) (lt_add_one x.val); ⟨⟨c, hcA⟩, hc.1⟩⟩
    obtain ⟨e⟩ := _root_.Order.iso_of_countable_dense (α := ℚ) (β := ↥A)
    let ψ : ↥A ↪o ↥s :=
      OrderEmbedding.ofStrictMono (fun q ↦ ⟨(φ q.val).val, q.property⟩) fun q₁ q₂ hlt ↦
        Subtype.coe_lt_coe.mp (φ.strictMono (Subtype.coe_lt_coe.mpr hlt))
    exact hs.isEmpty_rat_orderEmbedding.false (e.toOrderEmbedding.trans ψ)

/-- Typeclass instance for scatteredness of a binary union of scattered subsets. -/
instance instIsScatteredUnion {α : Type*} [LinearOrder α] (s t : Set α)
    [hs : IsScattered ↥s] [ht : IsScattered ↥t] : IsScattered ↥(s ∪ t) :=
  isScattered_union hs ht

/-- The natural numbers `ℕ` form a scattered linear order. -/
instance instIsScatteredNat : IsScattered ℕ := instIsScatteredOfWellFoundedLT

/-- The reverse-ordered natural numbers `ℕᵒᵈ` form a scattered linear order. -/
instance instIsScatteredNatDual : IsScattered ℕᵒᵈ := inferInstance

/-- The integers `ℤ` form a nontrivial scattered linear order. -/
instance instIsScatteredInt : IsScattered ℤ :=
  (OrderIso.isScattered_iff intOrderIsoNatDualSumLexNat.symm).mp inferInstance

/-- The rational numbers `ℚ` are not scattered. -/
theorem not_isScattered_rat : ¬ IsScattered ℚ :=
  fun h ↦ h.isEmpty_rat_orderEmbedding.false (_root_.OrderIso.refl ℚ).toOrderEmbedding

/-- The real numbers `ℝ` are not scattered. -/
theorem not_isScattered_real : ¬ IsScattered ℝ :=
  fun h ↦ h.isEmpty_rat_orderEmbedding.false Rat.castOrderEmbedding

/-! ### Hausdorff's scattered-interval condensation and dense-sum representation -/

/-- Two elements `x, y : L` of a linear order satisfy Hausdorff's scattered-interval relation when
the unordered closed interval `Set.uIcc x y` is scattered. -/
def ScatteredIntervalRel (L : Type u) [LinearOrder L] (x y : L) : Prop :=
  IsScattered ↥(Set.uIcc x y)

/-- Definitional expansion of `PaperLib.Order.ScatteredIntervalRel`. -/
theorem scatteredIntervalRel_def (L : Type u) [LinearOrder L] (x y : L) :
    ScatteredIntervalRel L x y ↔ IsScattered ↥(Set.uIcc x y) := Iff.rfl

/-- `PaperLib.Order.ScatteredIntervalRel L x y` holds iff `↥(Set.uIcc x y)` is scattered. -/
@[simp, grind =]
theorem scatteredIntervalRel_iff {L : Type u} [LinearOrder L] {x y : L} :
    ScatteredIntervalRel L x y ↔ IsScattered ↥(Set.uIcc x y) := Iff.rfl

/-- When `x ≤ y`, `PaperLib.Order.ScatteredIntervalRel L x y` holds iff `Set.Icc x y` is
scattered. -/
theorem scatteredIntervalRel_iff_Icc {L : Type u} [LinearOrder L] {x y : L} (hxy : x ≤ y) :
    ScatteredIntervalRel L x y ↔ IsScattered ↥(Set.Icc x y) := by
  rw [scatteredIntervalRel_iff, Set.uIcc_of_le hxy]

/-- `PaperLib.Order.ScatteredIntervalRel L` is reflexive. -/
theorem scatteredIntervalRel_refl (L : Type u) [LinearOrder L] (x : L) :
    ScatteredIntervalRel L x x := by
  rw [scatteredIntervalRel_iff, Set.uIcc_self]; infer_instance

/-- `PaperLib.Order.ScatteredIntervalRel L` is symmetric. -/
theorem scatteredIntervalRel_symm {L : Type u} [LinearOrder L] {x y : L}
    (h : ScatteredIntervalRel L x y) : ScatteredIntervalRel L y x := by
  rwa [scatteredIntervalRel_iff, Set.uIcc_comm]

/-- Symmetry of `PaperLib.Order.ScatteredIntervalRel L` as a biconditional. -/
theorem scatteredIntervalRel_comm {L : Type u} [LinearOrder L] {x y : L} :
    ScatteredIntervalRel L x y ↔ ScatteredIntervalRel L y x :=
  ⟨scatteredIntervalRel_symm, scatteredIntervalRel_symm⟩

/-- `PaperLib.Order.ScatteredIntervalRel L` is transitive. -/
theorem scatteredIntervalRel_trans {L : Type u} [LinearOrder L] {x y z : L}
    (hxy : ScatteredIntervalRel L x y) (hyz : ScatteredIntervalRel L y z) :
    ScatteredIntervalRel L x z :=
  (isScattered_union hxy hyz).subset Set.uIcc_subset_uIcc_union_uIcc

/-- Every equivalence class `{y : L | ScatteredIntervalRel L x y}` is order-convex in `L`. -/
theorem ordConnected_scatteredIntervalRel (L : Type u) [LinearOrder L] (x : L) :
    Set.OrdConnected {y : L | ScatteredIntervalRel L x y} := by
  refine ⟨fun a ha b hb z hz ↦ ?_⟩
  have hab := scatteredIntervalRel_trans (scatteredIntervalRel_symm ha) hb
  have haz := (scatteredIntervalRel_iff_Icc hz.1).mpr <|
    ((scatteredIntervalRel_iff_Icc (hz.1.trans hz.2)).mp hab).subset
      (Set.Icc_subset_Icc_right hz.2)
  exact scatteredIntervalRel_trans ha haz

/-- Congruence of `x ≤ y ∨ ScatteredIntervalRel L x y` across `ScatteredIntervalRel L`. -/
theorem scatteredIntervalRel_le_or_congr {L : Type u} [LinearOrder L] {x₁ x₂ y₁ y₂ : L}
    (hx : ScatteredIntervalRel L x₁ x₂) (hy : ScatteredIntervalRel L y₁ y₂)
    (h : x₁ ≤ y₁ ∨ ScatteredIntervalRel L x₁ y₁) :
    x₂ ≤ y₂ ∨ ScatteredIntervalRel L x₂ y₂ := by
  rcases h with hle | hrel
  · by_cases hle₂ : x₂ ≤ y₂
    · exact Or.inl hle₂
    · have hgt : y₂ < x₂ := lt_of_not_ge hle₂
      by_cases hy₁x₂ : y₁ ≤ x₂
      · have hy₁mem := (ordConnected_scatteredIntervalRel L x₁).out
          (scatteredIntervalRel_refl L x₁) hx ⟨hle, hy₁x₂⟩
        exact Or.inr (scatteredIntervalRel_trans (scatteredIntervalRel_symm hx)
          (scatteredIntervalRel_trans hy₁mem hy))
      · have hx₂mem := (ordConnected_scatteredIntervalRel L y₁).out
          hy (scatteredIntervalRel_refl L y₁) ⟨hgt.le, (lt_of_not_ge hy₁x₂).le⟩
        exact Or.inr (scatteredIntervalRel_trans (scatteredIntervalRel_symm hx₂mem) hy)
  · exact Or.inr (scatteredIntervalRel_trans (scatteredIntervalRel_symm hx)
      (scatteredIntervalRel_trans hrel hy))

/-- The setoid on a linear order `L` induced by `PaperLib.Order.ScatteredIntervalRel L`. -/
@[instance_reducible]
def scatteredCondensationSetoid (L : Type u) [LinearOrder L] : Setoid L where
  r := ScatteredIntervalRel L
  iseqv := ⟨scatteredIntervalRel_refl L, scatteredIntervalRel_symm, scatteredIntervalRel_trans⟩

/-- Definitional relation of `PaperLib.Order.scatteredCondensationSetoid`. -/
theorem scatteredCondensationSetoid_def (L : Type u) [LinearOrder L] (x y : L) :
    (scatteredCondensationSetoid L).r x y ↔ ScatteredIntervalRel L x y := Iff.rfl

/-- Equivalence in `PaperLib.Order.scatteredCondensationSetoid L` reduces to
`PaperLib.Order.ScatteredIntervalRel`. -/
@[simp, grind =]
theorem scatteredCondensationSetoid_rel {L : Type u} [LinearOrder L] {x y : L} :
    (scatteredCondensationSetoid L).r x y ↔ ScatteredIntervalRel L x y := Iff.rfl

/-- Hausdorff's scattered condensation quotient `L / ~` of a linear order `L` by the convex
equivalence relation `x ~ y ↔ Set.uIcc x y` is scattered. -/
@[expose]
def ScatteredCondensation (L : Type u) [LinearOrder L] : Type u :=
  Quotient (scatteredCondensationSetoid L)

/-- The canonical quotient linear order on `PaperLib.Order.ScatteredCondensation L`. -/
noncomputable instance instLinearOrderScatteredCondensation (L : Type u) [LinearOrder L] :
    LinearOrder (ScatteredCondensation L) where
  le c₁ c₂ :=
    Quotient.liftOn₂ c₁ c₂ (fun x y ↦ x ≤ y ∨ ScatteredIntervalRel L x y) fun _ _ _ _ hx hy ↦
      have hx' := scatteredCondensationSetoid_rel.mp hx
      have hy' := scatteredCondensationSetoid_rel.mp hy
      propext ⟨scatteredIntervalRel_le_or_congr hx' hy',
        scatteredIntervalRel_le_or_congr (scatteredIntervalRel_symm hx')
          (scatteredIntervalRel_symm hy')⟩
  le_refl c := Quotient.inductionOn c fun _ ↦ Or.inl le_rfl
  le_trans c₁ c₂ c₃ := Quotient.inductionOn₃ c₁ c₂ c₃ fun x _ z hxy hyz ↦ by
    rcases hxy with hle₁ | hrel₁
    · rcases hyz with hle₂ | hrel₂
      · exact Or.inl (hle₁.trans hle₂)
      · exact scatteredIntervalRel_le_or_congr (scatteredIntervalRel_refl L x) hrel₂ (Or.inl hle₁)
    · exact scatteredIntervalRel_le_or_congr (scatteredIntervalRel_symm hrel₁)
        (scatteredIntervalRel_refl L z) hyz
  le_antisymm c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun x _ hxy hyx ↦ Quotient.sound <| by
    rcases hxy with hle₁ | hrel₁
    · rcases hyx with hle₂ | hrel₂
      · exact le_antisymm hle₁ hle₂ ▸ scatteredIntervalRel_refl L x
      · exact scatteredIntervalRel_symm hrel₂
    · exact hrel₁
  le_total c₁ c₂ := Quotient.inductionOn₂ c₁ c₂ fun x y ↦ (le_total x y).imp Or.inl Or.inl
  toDecidableLE := Classical.decRel _

namespace ScatteredCondensation

section QuotientAPI

variable {L : Type u} [LinearOrder L]

/-- Canonical quotient projection from `L` to `PaperLib.Order.ScatteredCondensation L`. -/
@[expose]
def mk (x : L) : ScatteredCondensation L := Quotient.mk (scatteredCondensationSetoid L) x

/-- Quotient induction for `PaperLib.Order.ScatteredCondensation L`. -/
@[elab_as_elim]
theorem inductionOn {motive : ScatteredCondensation L → Prop} (c : ScatteredCondensation L)
    (h : ∀ x : L, motive (mk x)) : motive c := Quotient.inductionOn c h

/-- Binary quotient induction for `PaperLib.Order.ScatteredCondensation L`. -/
@[elab_as_elim]
theorem inductionOn₂ {motive : ScatteredCondensation L → ScatteredCondensation L → Prop}
    (c₁ c₂ : ScatteredCondensation L) (h : ∀ x y : L, motive (mk x) (mk y)) : motive c₁ c₂ :=
  Quotient.inductionOn₂ c₁ c₂ h

/-- Two elements have the same condensation class iff the closed interval between them is
scattered. -/
@[simp, grind =]
theorem mk_eq_mk_iff {x y : L} : mk x = mk y ↔ ScatteredIntervalRel L x y := Quotient.eq

/-- Quotient comparison `mk x ≤ mk y` holds iff `x ≤ y` or `x` and `y` lie in the same scattered
condensation class. -/
@[simp, grind =]
theorem mk_le_mk_iff {x y : L} : mk x ≤ mk y ↔ x ≤ y ∨ ScatteredIntervalRel L x y := Iff.rfl

/-- Strict quotient comparison `mk x < mk y` holds iff `x < y` and `Set.uIcc x y` is not
scattered. -/
@[simp, grind =]
theorem mk_lt_mk_iff {x y : L} : mk x < mk y ↔ x < y ∧ ¬ ScatteredIntervalRel L x y := by
  rw [lt_iff_le_not_ge, mk_le_mk_iff, mk_le_mk_iff]
  refine ⟨?_, fun ⟨hlt, hn⟩ ↦ ⟨Or.inl hlt.le, fun h ↦
    h.elim (not_le_of_gt hlt) (fun hyx ↦ hn (scatteredIntervalRel_symm hyx))⟩⟩
  rintro ⟨hxy, hnyx⟩
  have hn : ¬ ScatteredIntervalRel L x y := fun hrel ↦
    hnyx (Or.inr (scatteredIntervalRel_symm hrel))
  exact ⟨lt_of_le_of_ne (hxy.resolve_right hn) (fun heq ↦ hn (heq ▸ scatteredIntervalRel_refl L x)),
    hn⟩

/-- The fiber of `PaperLib.Order.ScatteredCondensation L` over `c`, consisting of all `x : L` with
`⟦x⟧ = c`. -/
abbrev Fiber (c : ScatteredCondensation L) : Type u := {x : L // mk x = c}

/-- Definitional expansion of `PaperLib.Order.ScatteredCondensation.Fiber`. -/
theorem fiber_def (c : ScatteredCondensation L) :
    c.Fiber = {x : L // (⟦x⟧ : ScatteredCondensation L) = c} := rfl

/-- Every condensation fiber `c.Fiber` is nonempty. -/
instance instNonemptyFiber (c : ScatteredCondensation L) : Nonempty c.Fiber :=
  inductionOn c fun x ↦ ⟨⟨x, rfl⟩⟩

/-- Every condensation fiber `c.Fiber` is a scattered linear order. -/
instance instIsScatteredFiber (c : ScatteredCondensation L) : IsScattered c.Fiber := by
  refine ⟨⟨fun φ ↦ ?_⟩⟩
  let a : L := (φ 0).val; let b : L := (φ 1).val
  have hab_rel : ScatteredIntervalRel L a b :=
      mk_eq_mk_iff.mp ((φ 0).property.trans (φ 1).property.symm)
  have hab_lt : a < b := Subtype.coe_lt_coe.mpr (φ.strictMono zero_lt_one)
  have hIcc : IsScattered ↥(Set.Icc a b) := (scatteredIntervalRel_iff_Icc hab_lt.le).mp hab_rel
  let ψ : ↥(Set.Ioo (0 : ℚ) 1) ↪o ↥(Set.Icc a b) :=
    OrderEmbedding.ofStrictMono
      (fun q ↦ ⟨(φ q.val).val, (Subtype.coe_lt_coe.mpr (φ.strictMono q.property.1)).le,
        (Subtype.coe_lt_coe.mpr (φ.strictMono q.property.2)).le⟩)
      fun q₁ q₂ hlt ↦ Subtype.coe_lt_coe.mp (φ.strictMono (Subtype.coe_lt_coe.mpr hlt))
  exact hIcc.isEmpty_rat_orderEmbedding.false
    ((ratIsoIoo zero_lt_one).toOrderEmbedding.trans ψ)

end QuotientAPI

end ScatteredCondensation

/-- The condensation quotient `PaperLib.Order.ScatteredCondensation L` of any linear order `L` is
densely ordered. -/
instance instDenselyOrderedScatteredCondensation (L : Type u) [LinearOrder L] :
    DenselyOrdered (ScatteredCondensation L) where
  dense c₁ c₂ := ScatteredCondensation.inductionOn₂ c₁ c₂ fun x y hlt ↦ by
    obtain ⟨hxy, hn⟩ := ScatteredCondensation.mk_lt_mk_iff.mp hlt
    by_contra! hno
    let sx : Set L := {z : L | ScatteredCondensation.mk z = ScatteredCondensation.mk x}
    let sy : Set L := {z : L | ScatteredCondensation.mk z = ScatteredCondensation.mk y}
    have hsx := ScatteredCondensation.instIsScatteredFiber (ScatteredCondensation.mk x)
    have hsy := ScatteredCondensation.instIsScatteredFiber (ScatteredCondensation.mk y)
    have hsub : Set.Icc x y ⊆ sx ∪ sy := fun z hz ↦
      (eq_or_lt_of_le (ScatteredCondensation.mk_le_mk_iff.mpr (Or.inl hz.1))).imp Eq.symm
        fun hxlt ↦ le_antisymm (ScatteredCondensation.mk_le_mk_iff.mpr (Or.inl hz.2))
          (hno (ScatteredCondensation.mk z) hxlt)
    exact hn ((scatteredIntervalRel_iff_Icc hxy.le).mpr
      ((isScattered_union hsx hsy).subset hsub))

private lemma condensation_fiber_rec_le {L : Type u} [LinearOrder L]
    {c₁ c₂ : ScatteredCondensation L} (h : c₁ = c₂) (u : c₁.Fiber) (v : c₂.Fiber) :
    (h.rec u : c₂.Fiber) ≤ v ↔ u.val ≤ v.val := by subst h; exact Subtype.mk_le_mk

/-- **Hausdorff's Dense-Sum Representation**: every linear order `L` is canonically
order-isomorphic to the lexicographic sum `Σₗ c : ScatteredCondensation L, c.Fiber` of nonempty
scattered fibers indexed by the densely ordered quotient `ScatteredCondensation L`. -/
@[expose]
def hausdorffDenseSumIso (L : Type u) [LinearOrder L] :
    L ≃o Σₗ c : ScatteredCondensation L, c.Fiber where
  toFun x := toLex ⟨ScatteredCondensation.mk x, ⟨x, rfl⟩⟩
  invFun p := (ofLex p).2.val
  left_inv _ := rfl
  right_inv p := by induction p using Lex.rec with | h p => obtain ⟨c, ⟨x, rfl⟩⟩ := p; rfl
  map_rel_iff' {x y} := by
    let pair (z : L) : Σ c : ScatteredCondensation L, c.Fiber :=
      ⟨ScatteredCondensation.mk z, ⟨z, rfl⟩⟩
    change toLex (pair x) ≤ toLex (pair y) ↔ x ≤ y
    by_cases hrel : ScatteredIntervalRel L x y
    · have heq := ScatteredCondensation.mk_eq_mk_iff.mpr hrel
      rw [Sigma.Lex.le_def]
      refine ⟨?_, fun hle ↦ Or.inr ⟨heq, (condensation_fiber_rec_le heq _ _).mpr hle⟩⟩
      rintro (hlt | ⟨h, hle⟩)
      · exact ((ScatteredCondensation.mk_lt_mk_iff.mp hlt).2 hrel).elim
      · exact (condensation_fiber_rec_le h _ _).mp hle
    · have hne : ScatteredCondensation.mk x ≠ ScatteredCondensation.mk y :=
        mt ScatteredCondensation.mk_eq_mk_iff.mp hrel
      refine (sigmaLex_mk_le_mk_iff_of_ne (α := ScatteredCondensation.Fiber) hne).trans ?_
      rw [ScatteredCondensation.mk_lt_mk_iff]
      exact ⟨fun h ↦ h.1.le, fun hle ↦
        ⟨lt_of_le_of_ne hle (fun hxy ↦ hrel (hxy ▸ scatteredIntervalRel_refl L x)), hrel⟩⟩

/-- Definitional expansion of `PaperLib.Order.hausdorffDenseSumIso`. -/
theorem hausdorffDenseSumIso_def (L : Type u) [LinearOrder L] (x : L) :
    hausdorffDenseSumIso L x =
      toLex (⟨ScatteredCondensation.mk x, ⟨x, rfl⟩⟩ :
        Σ c : ScatteredCondensation L, c.Fiber) := rfl

/-- Forward evaluation of `PaperLib.Order.hausdorffDenseSumIso` sends `x` to its condensation class
and fiber witness. -/
@[simp, grind =]
theorem hausdorffDenseSumIso_apply {L : Type u} [LinearOrder L] (x : L) :
    hausdorffDenseSumIso L x =
      toLex (⟨ScatteredCondensation.mk x, ⟨x, rfl⟩⟩ :
        Σ c : ScatteredCondensation L, c.Fiber) := rfl

/-- Inverse evaluation of `PaperLib.Order.hausdorffDenseSumIso` forgets the condensation fiber
wrapper. -/
@[simp, grind =]
theorem hausdorffDenseSumIso_symm_apply {L : Type u} [LinearOrder L]
    (c : ScatteredCondensation L) (x : c.Fiber) :
    (hausdorffDenseSumIso L).symm (toLex ⟨c, x⟩) = x.val := rfl

end PaperLib.Order

/-! ### Order-type reversal, `ω*`, `ζ`, indexed sums, and scattered order types -/

namespace PaperLib.OrderType

open _root_.OrderType
open PaperLib

noncomputable section

/-- Definitional characterization of `OrderType.eta` as `OrderType.type ℚ`. -/
theorem eta_def : eta = type ℚ := by rfl

/-- Definitional characterization of `OrderType.theta` as `OrderType.type ℝ`. -/
theorem theta_def : theta = type ℝ := by rfl

private def dualFun (o : OrderType.{u}) : OrderType.{u} :=
  o.liftOn (fun α _ ↦ type αᵒᵈ) fun _ _ _ _ h ↦ type_congr (type_eq_type.mp h).some.dual

private lemma dualFun_involutive (o : OrderType.{u}) : dualFun (dualFun o) = o :=
  inductionOn o fun _ _ ↦ by dsimp only [dualFun]; rw [liftOn_type, liftOn_type]; rfl

/-- Order-type reversal `o ↦ dual o`, sending `type α` to `type αᵒᵈ` as an involutive equivalence
`OrderType.{u} ≃ OrderType.{u}`. -/
def dual : OrderType.{u} ≃ OrderType.{u} where
  toFun := dualFun
  invFun := dualFun
  left_inv := dualFun_involutive
  right_inv := dualFun_involutive

/-- Definitional characterization of `PaperLib.OrderType.dual` via `OrderType.liftOn`. -/
theorem dual_def (o : OrderType.{u}) :
    dual o = o.liftOn (fun α _ ↦ type αᵒᵈ)
      (fun _ _ _ _ h ↦ type_congr (type_eq_type.mp h).some.dual) := by rfl

/-- Reversing the order type of `α` yields `OrderType.type αᵒᵈ`. -/
@[simp, grind =]
theorem dual_type (α : Type u) [LinearOrder α] : dual (type α) = type αᵒᵈ := liftOn_type _ _

/-- `PaperLib.OrderType.dual` is self-inverse as an equivalence. -/
@[simp]
theorem dual_symm_eq :
    (dual : OrderType.{u} ≃ OrderType.{u}).symm = dual := by rfl

/-- Applying `PaperLib.OrderType.dual` twice recovers the original order type. -/
@[simp, grind =]
theorem dual_dual (o : OrderType.{u}) : dual (dual o) = o := dual.left_inv o

/-- The reverse of `0 : OrderType` is `0`. -/
@[simp, grind =]
theorem dual_zero : dual (0 : OrderType.{u}) = 0 := by
  have : IsEmpty PEmpty.{u + 1}ᵒᵈ := OrderDual.ofDual.isEmpty
  rw [← type_of_isEmpty (α := PEmpty.{u + 1}), dual_type, type_of_isEmpty, type_of_isEmpty]

/-- The reverse of `1 : OrderType` is `1`. -/
@[simp, grind =]
theorem dual_one : dual (1 : OrderType.{u}) = 1 := by
  rw [← type_of_unique (α := PUnit.{u + 1}), dual_type, type_of_unique, type_of_unique]

/-- Order-type reversal reverses the order of binary lexicographic addition:
`dual (o₁ + o₂) = dual o₂ + dual o₁`. -/
theorem dual_add (o₁ o₂ : OrderType.{u}) : dual (o₁ + o₂) = dual o₂ + dual o₁ :=
  inductionOn₂ o₁ o₂ fun α _ β _ ↦ by
    rw [← type_lex_sum, dual_type, dual_type, dual_type, ← type_lex_sum]
    exact (OrderIso.sumLexDualAntidistrib α β).type_congr

/-- Order-type reversal preserves cardinality. -/
@[simp, grind =]
theorem card_dual (o : OrderType.{u}) : (dual o).card = o.card :=
  inductionOn o fun _ _ ↦ by
    rw [dual_type, card_type, card_type]; exact Cardinal.mk_congr OrderDual.ofDual

/-- Order-type reversal commutes with universe lifting. -/
@[simp, grind =]
theorem lift_dual (o : OrderType.{v}) : dual (lift.{u} o) = lift.{u} (dual o) :=
  inductionOn o fun _ _ ↦ by
    rw [← type_ulift, dual_type, dual_type, ← type_ulift]
    exact ((OrderIso.dual ULift.orderIso).trans ULift.orderIso.symm).type_congr

/-- Order-type reversal preserves the embeddability preorder `≤`. -/
@[simp]
theorem dual_le_dual_iff {o₁ o₂ : OrderType.{u}} : dual o₁ ≤ dual o₂ ↔ o₁ ≤ o₂ :=
  inductionOn₂ o₁ o₂ fun _ _ _ _ ↦ by
    rw [dual_type, dual_type, type_le_type_iff, type_le_type_iff]
    exact ⟨fun ⟨f⟩ ↦ ⟨f.dual⟩, fun ⟨f⟩ ↦ ⟨f.dual⟩⟩

/-- Canonical `AddMonoidWithOne` structure on `OrderType.{u}`. -/
scoped instance instAddMonoidWithOne : AddMonoidWithOne OrderType.{u} where

private lemma one_add_natCast (n : ℕ) : 1 + (n : OrderType.{u}) = (n : OrderType.{u}) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, ih]

/-- Finite order types `(n : OrderType)` are fixed by `PaperLib.OrderType.dual`. -/
@[simp, grind =]
theorem dual_natCast (n : ℕ) : dual (n : OrderType.{u}) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, dual_add, dual_one, ih, one_add_natCast]

/-- Universe lifting distributes over binary addition of order types. -/
@[simp, grind =]
theorem lift_add (o₁ o₂ : OrderType.{v}) : lift.{u} (o₁ + o₂) = lift.{u} o₁ + lift.{u} o₂ :=
  inductionOn₂ o₁ o₂ fun _ _ _ _ ↦ by
    rw [← type_lex_sum, ← type_ulift, ← type_ulift, ← type_ulift, ← type_lex_sum]
    exact (ULift.orderIso.trans
      (OrderIso.sumLexCongr ULift.orderIso.symm ULift.orderIso.symm)).type_congr

/-- Universe lifting preserves `0 : OrderType`. -/
@[simp, grind =]
theorem lift_zero : lift.{u} (0 : OrderType.{v}) = 0 := by
  rw [← type_of_isEmpty (α := PEmpty.{v + 1}), ← type_ulift, type_of_isEmpty]

/-- Universe lifting preserves `1 : OrderType`. -/
@[simp, grind =]
theorem lift_one : lift.{u} (1 : OrderType.{v}) = 1 := by
  rw [← type_of_unique (α := PUnit.{v + 1}), ← type_ulift, type_of_unique]

/-- Universe lifting preserves finite natural-number order types. -/
@[simp, grind =]
theorem lift_natCast (n : ℕ) : lift.{u} (n : OrderType.{v}) = n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, lift_add, ih, lift_one, Nat.cast_succ]

/-- Universe lifting fixes `OrderType.omega0`. -/
@[simp, grind =]
theorem lift_omega0 : lift.{u} (omega0 : OrderType.{v}) = omega0 := by
  rw [omega0, lift_lift, omega0]

/-- The cardinality of `OrderType.omega0` is `ℵ₀`. -/
@[simp, grind =]
theorem card_omega0 : (omega0 : OrderType.{u}).card = Cardinal.aleph0 := by
  rw [omega0, ← type_ulift, card_type, Cardinal.mk_uLift, Cardinal.mk_nat,
    Cardinal.lift_aleph0]

/-- The reverse-natural order type `ω* = dual ω`, representing `ℕᵒᵈ`. -/
@[expose]
def omegaStar : OrderType.{u} := dual omega0

/-- Definitional expansion of `PaperLib.OrderType.omegaStar`. -/
theorem omegaStar_def : (omegaStar : OrderType.{u}) = dual omega0 := rfl

/-- The order type of `ℕᵒᵈ` is `PaperLib.OrderType.omegaStar`. -/
@[simp, grind =]
theorem type_nat_dual : type ℕᵒᵈ = omegaStar := by rw [omegaStar_def, ← type_nat, dual_type]

/-- Reversing `OrderType.omega0` gives `PaperLib.OrderType.omegaStar`. -/
@[simp, grind =]
theorem dual_omega0 : dual (omega0 : OrderType.{u}) = omegaStar := rfl

/-- Reversing `PaperLib.OrderType.omegaStar` gives `OrderType.omega0`. -/
@[simp, grind =]
theorem dual_omegaStar : dual (omegaStar : OrderType.{u}) = omega0 := by
  rw [omegaStar_def, dual_dual]

/-- Universe lifting fixes `PaperLib.OrderType.omegaStar`. -/
@[simp, grind =]
theorem lift_omegaStar : lift.{u} (omegaStar : OrderType.{v}) = omegaStar := by
  rw [omegaStar_def.{v}, omegaStar_def.{max v u}, ← lift_dual, lift_omega0]

/-- The cardinality of `PaperLib.OrderType.omegaStar` is `ℵ₀`. -/
@[simp, grind =]
theorem card_omegaStar : (omegaStar : OrderType.{u}).card = Cardinal.aleph0 := by
  rw [omegaStar_def, card_dual, card_omega0]

/-- The integer order type `ζ = ω* + ω`, representing `ℤ`. -/
@[expose]
def zeta : OrderType.{u} := omegaStar + omega0

/-- Definitional expansion of `PaperLib.OrderType.zeta`. -/
theorem zeta_def : (zeta : OrderType.{u}) = omegaStar + omega0 := rfl

/-- The order type of `ℤ` is `PaperLib.OrderType.zeta`. -/
@[simp, grind =]
theorem type_int : type ℤ = zeta := by
  rw [intOrderIsoNatDualSumLexNat.type_congr, type_lex_sum, type_nat_dual, type_nat, zeta_def]

/-- Universe lifting fixes `PaperLib.OrderType.zeta`. -/
@[simp, grind =]
theorem lift_zeta : lift.{u} (zeta : OrderType.{v}) = zeta := by
  rw [zeta_def, lift_add, lift_omegaStar, lift_omega0, ← zeta_def]

/-- Universe-lifted order type of `ℤ` equals `PaperLib.OrderType.zeta`. -/
theorem lift_type_int : lift.{u} (type ℤ) = (zeta : OrderType.{u}) := by rw [type_int, lift_zeta]

/-- `PaperLib.OrderType.zeta` is self-dual under order reversal. -/
@[simp, grind =]
theorem dual_zeta : dual (zeta : OrderType.{u}) = zeta := by
  rw [zeta_def, dual_add, dual_omega0, dual_omegaStar, ← zeta_def]

/-- The cardinality of `PaperLib.OrderType.zeta` is `ℵ₀`. -/
@[simp, grind =]
theorem card_zeta : (zeta : OrderType.{u}).card = Cardinal.aleph0 := by
  have hcard_int : Cardinal.mk ℤ = Cardinal.aleph0 :=
    le_antisymm
      (Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective (Encodable.encode_injective (α := ℤ)))
      (Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective fun _ _ h ↦ Int.ofNat_inj.mp h)
  rw [← lift_type_int, ← type_ulift, card_type, Cardinal.mk_uLift, hcard_int,
    Cardinal.lift_aleph0]

/-- Indexed lexicographic sum `∑_{i ∈ ι} f i` of a family `f : ι → OrderType.{u}` over an index
linear order `ι`. -/
@[expose]
def sum {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) : OrderType.{max v u} :=
  type (Σₗ i : ι, (f i).ToType)

/-- Definitional expansion of `PaperLib.OrderType.sum`. -/
theorem sum_def {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    sum f = type (Σₗ i : ι, (f i).ToType) := rfl

/-- Evaluating `PaperLib.OrderType.sum` on a family of `OrderType.type (L i)` gives
`type (Σₗ i, L i)`. -/
@[simp]
theorem sum_type {ι : Type v} [LinearOrder ι] (L : ι → Type u) [∀ i, LinearOrder (L i)] :
    sum (fun i : ι ↦ type (L i)) = type (Σₗ i : ι, L i) := by
  rw [sum_def]
  have hfib : ∀ i : ι, Nonempty ((type (L i)).ToType ≃o L i) :=
    fun i ↦ type_eq_type.mp (type_toType (type (L i)))
  exact (OrderIso.sigmaLexCongr (OrderIso.refl ι) fun i ↦ Classical.choice (hfib i)).type_congr

/-- Congruence of `PaperLib.OrderType.sum` across an index order isomorphism `e : ι₁ ≃o ι₂` and
pointwise fiber equalities `hf : ∀ i, f₁ i = f₂ (e i)`. -/
theorem sum_congr {ι₁ ι₂ : Type v} [LinearOrder ι₁] [LinearOrder ι₂]
    {f₁ : ι₁ → OrderType.{u}} {f₂ : ι₂ → OrderType.{u}}
    (e : ι₁ ≃o ι₂) (hf : ∀ i, f₁ i = f₂ (e i)) : sum f₁ = sum f₂ := by
  rw [sum_def, sum_def]
  have hfib : ∀ i : ι₁, Nonempty ((f₁ i).ToType ≃o (f₂ (e i)).ToType) := fun i ↦
    type_eq_type.mp (by rw [type_toType, type_toType, hf i])
  exact (OrderIso.sigmaLexCongr e fun i ↦ Classical.choice (hfib i)).type_congr

/-- An indexed sum over an empty index chain is `0`. -/
@[simp, grind =]
theorem sum_of_isEmpty {ι : Type v} [LinearOrder ι] [IsEmpty ι] (f : ι → OrderType.{u}) :
    sum f = 0 := by
  rw [sum_def]
  have : IsEmpty (Σₗ i : ι, (f i).ToType) := ⟨fun p ↦ isEmptyElim (ofLex p).1⟩
  exact type_of_isEmpty

/-- An indexed sum over a singleton index chain lifts its unique value. -/
@[simp, grind =]
theorem sum_unique {ι : Type v} [LinearOrder ι] [Unique ι] (f : ι → OrderType.{u}) :
    sum f = lift.{v} (f default) := by
  rw [sum_def, ← type_toType (f default), ← type_ulift]
  exact ((OrderIso.uniqueSigmaLex (fun i : ι ↦ (f i).ToType)).trans
    ULift.orderIso.symm).type_congr

/-- The empty `Fin 0`-indexed sum of order types equals `0`. -/
theorem sum_fin_zero (f : Fin 0 → OrderType.{u}) : sum f = 0 := sum_of_isEmpty f

/-- A `Fin 1`-indexed sum of order types evaluates to `f 0`. -/
theorem sum_fin_one (f : Fin 1 → OrderType.{u}) : sum f = f 0 := by
  rw [sum_unique, lift_uzero]; rfl

/-- A `Fin 2`-indexed sum of order types equals the binary sum `f 0 + f 1`. -/
theorem sum_fin_two (f : Fin 2 → OrderType.{u}) : sum f = f 0 + f 1 := by
  let g : Bool → OrderType.{u} := fun b ↦ bif b then f 1 else f 0
  have hg : sum f = sum g :=
    sum_congr finTwoOrderIsoBool fun ⟨v, hv⟩ ↦ by rcases v with _ | _ | v <;> first | rfl | omega
  rw [hg, sum_def, (OrderIso.boolSigmaLexSumLex (fun b ↦ (g b).ToType)).type_congr, type_lex_sum]
  dsimp only [g, Bool.cond_false, Bool.cond_true]; rw [type_toType, type_toType]

/-- Order-type reversal distributes over `PaperLib.OrderType.sum` by reversing both the index
linear order and each fiber order type. -/
theorem dual_sum {ι : Type v} [LinearOrder ι] (f : ι → OrderType.{u}) :
    dual (sum f) = sum (fun i : ιᵒᵈ ↦ dual (f (OrderDual.ofDual i))) := by
  have hf : (fun i : ιᵒᵈ ↦ dual (f (OrderDual.ofDual i))) =
      fun i : ιᵒᵈ ↦ type ((f (OrderDual.ofDual i)).ToType)ᵒᵈ :=
    funext fun _ ↦ by rw [← dual_type, type_toType]
  rw [sum_def, dual_type, hf, sum_type]
  exact sigmaLexDualOrderIso.type_congr

/-- An order type `o` is *scattered* when its canonical carrier `o.ToType` is scattered. -/
@[expose]
def IsScattered (o : OrderType.{u}) : Prop := Order.IsScattered o.ToType

/-- Definitional expansion of `PaperLib.OrderType.IsScattered`. -/
theorem isScattered_def (o : OrderType.{u}) : IsScattered o ↔ Order.IsScattered o.ToType := Iff.rfl

/-- Characterization of `PaperLib.OrderType.IsScattered` via `o.ToType`. -/
@[grind =]
theorem isScattered_iff_toType {o : OrderType.{u}} :
    IsScattered o ↔ Order.IsScattered o.ToType := Iff.rfl

/-- `OrderType.type α` is scattered if and only if `α` is scattered. -/
@[grind =]
theorem isScattered_type {α : Type u} [LinearOrder α] :
    IsScattered (type α) ↔ Order.IsScattered α := by
  rw [isScattered_def]
  exact Order.OrderIso.isScattered_iff (type_eq_type.mp (type_toType (type α))).some

/-- An order type `o : OrderType.{u}` is scattered if and only if `lift.{u} η ≤ o` fails. -/
theorem isScattered_iff_not_eta_le {o : OrderType.{u}} :
    IsScattered o ↔ ¬ lift.{u} eta ≤ o := by
  induction o using inductionOn with | H α =>
  rw [isScattered_type, Order.isScattered_iff, eta_def, ← type_ulift, type_le_type_iff]
  exact ⟨fun h ⟨f⟩ ↦ h.false (ULift.orderIso.symm.toOrderEmbedding.trans f),
    fun h ↦ ⟨fun f ↦ h ⟨ULift.orderIso.toOrderEmbedding.trans f⟩⟩⟩

/-- Universe lifting preserves scatteredness of order types. -/
@[grind =]
theorem isScattered_lift {o : OrderType.{v}} : IsScattered (lift.{u} o) ↔ IsScattered o := by
  induction o using inductionOn with | H α =>
  rw [← type_ulift, isScattered_type, isScattered_type,
    Order.OrderIso.isScattered_iff ULift.orderIso]

/-- The empty order type `0` is scattered. -/
@[simp high]
theorem isScattered_zero : IsScattered (0 : OrderType.{u}) := by
  rw [← type_of_isEmpty (α := PEmpty.{u + 1}), isScattered_type]; infer_instance

/-- The singleton order type `1` is scattered. -/
@[simp high]
theorem isScattered_one : IsScattered (1 : OrderType.{u}) := by
  rw [← type_of_unique (α := PUnit.{u + 1}), isScattered_type]; infer_instance

/-- Binary addition of scattered order types preserves scatteredness. -/
theorem IsScattered.add {o₁ : OrderType.{u}} {o₂ : OrderType.{v}}
    (h₁ : IsScattered o₁) (h₂ : IsScattered o₂) : IsScattered.{max u v} (o₁ + o₂) := by
  induction o₁ using inductionOn with | H α =>
  induction o₂ using inductionOn with | H β =>
  rw [isScattered_type] at h₁ h₂; rw [← type_lex_sum, isScattered_type]; infer_instance

/-- Every finite order type `(n : OrderType)` is scattered. -/
@[simp high]
theorem isScattered_natCast (n : ℕ) : IsScattered (n : OrderType.{u}) := by
  induction n with
  | zero => exact isScattered_zero
  | succ n ih => rw [Nat.cast_succ]; exact ih.add isScattered_one

/-- The natural-number order type `ω` is scattered. -/
@[simp high]
theorem isScattered_omega0 : IsScattered (omega0 : OrderType.{u}) := by
  rw [omega0, isScattered_lift, isScattered_type]; infer_instance

/-- The reverse-natural order type `ω*` is scattered. -/
@[simp high]
theorem isScattered_omegaStar : IsScattered (omegaStar : OrderType.{u}) := by
  rw [omegaStar_def, ← type_toType omega0, dual_type, isScattered_type]
  have : Order.IsScattered (omega0 : OrderType.{u}).ToType := isScattered_omega0
  infer_instance

/-- The integer order type `ζ` is scattered. -/
@[simp high]
theorem isScattered_zeta : IsScattered (zeta : OrderType.{u}) := by
  rw [← lift_type_int, isScattered_lift, isScattered_type]; infer_instance

/-- The rational order type `η` is not scattered. -/
@[simp high]
theorem not_isScattered_eta_uzero : ¬ IsScattered eta := by
  rw [eta_def, isScattered_type]; exact Order.not_isScattered_rat

/-- The lifted rational order type `lift.{u} η` is not scattered. -/
theorem not_isScattered_eta : ¬ IsScattered (lift.{u} eta) := by
  rw [isScattered_lift]; exact not_isScattered_eta_uzero

/-- The continuum order type `θ` is not scattered. -/
@[simp high]
theorem not_isScattered_theta : ¬ IsScattered theta := by
  rw [theta_def, isScattered_type]; exact Order.not_isScattered_real

/-- Scatteredness of order types is downward closed under `≤`. -/
theorem IsScattered.of_le {o₁ o₂ : OrderType.{u}} (ho₂ : IsScattered o₂) (hle : o₁ ≤ o₂) :
    IsScattered o₁ := by
  induction o₁, o₂ using inductionOn₂ with | H α β =>
  rw [isScattered_type] at ho₂ ⊢
  exact Order.IsScattered.of_orderEmbedding (type_le_type_iff.mp hle).some

/-- Order-type reversal preserves scatteredness. -/
theorem IsScattered.dual {o : OrderType.{u}} (h : IsScattered o) : IsScattered (dual o) := by
  induction o using inductionOn with | H α =>
  rw [isScattered_type] at h; rw [dual_type, isScattered_type]; infer_instance

/-- `dual o` is scattered if and only if `o` is scattered. -/
@[grind =]
theorem isScattered_dual {o : OrderType.{u}} : IsScattered (dual o) ↔ IsScattered o :=
  ⟨fun h ↦ dual_dual o ▸ h.dual, IsScattered.dual⟩

/-- Indexed lexicographic sums of scattered order types over a scattered index order are
scattered. -/
theorem IsScattered.sum {ι : Type v} [LinearOrder ι] [Order.IsScattered ι]
    {f : ι → OrderType.{u}} (hf : ∀ i, IsScattered (f i)) : IsScattered (sum f) := by
  rw [sum_def, isScattered_type]
  have : ∀ i, Order.IsScattered (f i).ToType := hf
  infer_instance

/-- **Cantor's characterization of `η`**: a linear order `α : Type u` has order type `lift.{u} η`
if and only if `α` is countable, densely ordered, without minimum or maximum element, and
nonempty. -/
theorem type_eq_lift_eta_iff {α : Type u} [LinearOrder α] :
    type α = lift.{u} eta ↔
      Countable α ∧ DenselyOrdered α ∧ NoMinOrder α ∧ NoMaxOrder α ∧ Nonempty α := by
  have heq : type α = lift.{u} eta ↔ Nonempty (α ≃o ℚ) := by
    rw [eta_def, ← type_ulift, type_eq_type]
    exact ⟨fun ⟨e⟩ ↦ ⟨e.trans ULift.orderIso⟩, fun ⟨e⟩ ↦ ⟨e.trans ULift.orderIso.symm⟩⟩
  rw [heq]
  refine ⟨fun ⟨e⟩ ↦ ?_,
    fun ⟨_, _, _, _, _⟩ ↦ _root_.Order.iso_of_countable_dense (α := α) (β := ℚ)⟩
  refine ⟨e.toEquiv.countable_iff.mpr inferInstance, ?_,
    ⟨fun x ↦ ⟨e.symm (e x - 1), e.symm_apply_lt.mpr (sub_one_lt (e x))⟩⟩,
    ⟨fun x ↦ ⟨e.symm (e x + 1), e.lt_symm_apply.mpr (lt_add_one (e x))⟩⟩, ⟨e.symm 0⟩⟩
  refine ⟨fun x y hxy ↦ ?_⟩
  obtain ⟨q, hxq, hqy⟩ := exists_between (e.lt_iff_lt.mpr hxy)
  exact ⟨e.symm q, e.lt_symm_apply.mpr hxq, e.symm_apply_lt.mpr hqy⟩

/-- Canonical dense-sum decomposition of an order type `o` over
`PaperLib.Order.ScatteredCondensation o.ToType`. -/
theorem eq_sum_scatteredCondensation (o : OrderType.{u}) :
    o = sum (fun c : Order.ScatteredCondensation o.ToType ↦ type c.Fiber) := by
  rw [sum_type, ← (Order.hausdorffDenseSumIso o.ToType).type_congr, type_toType]

/-- **Order-type form of Hausdorff's Dense-Sum Representation**: every order type `o` is a
lexicographic sum `sum f` over a densely ordered linear order `ι` of nonzero scattered order types
`f i`. -/
theorem exists_denselyOrdered_sum_isScattered (o : OrderType.{u}) :
    ∃ (ι : Type u) (inst : LinearOrder ι),
      @DenselyOrdered ι inst.toLT ∧
        ∃ f : ι → OrderType.{u},
          (∀ i, f i ≠ 0) ∧ (∀ i, IsScattered (f i)) ∧ o = @sum ι inst f :=
  ⟨Order.ScatteredCondensation o.ToType, inferInstance, inferInstance,
    fun c ↦ type c.Fiber, fun _ ↦ type_ne_zero, fun _ ↦ isScattered_type.mpr inferInstance,
    eq_sum_scatteredCondensation o⟩

end

end PaperLib.OrderType
