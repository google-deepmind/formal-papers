/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Scattered
public import Mathlib.SetTheory.Cardinal.Regular
import PaperLib.SetTheory.Ordinal.SeriesSum

/-!
# Ordinals, regular cardinals and Laver's classes `Cls α β`

The ordinal and cardinal toolkit used in Laver's proof of Fraïssé's conjecture, and the class
`Cls α β` of σ-scattered linear orders `L` into which neither the reverse of the initial
ordinal of `α` nor the initial ordinal of `β` embeds (Laver 1971, Cor. 3.4).

Contents:
* well-orders versus `Ordinal.ToType` (`wellOrder_iso_toType`, `not_emb_iff_typeLT_lt`, ...);
* regular cardinals: boundedness of small sets, tails, cofinal subsets;
* Laver 3.2(ii): if a regular `κ` embeds into an ordered sum, it embeds into the index order
  or into a summand, and its reverse form (both private auxiliary lemmas);
* the closure properties of `Cls α β` (Laver 3.2(i),(ii)).

The general ordinal facts are auxiliary to the proof of Laver's theorem; those not needed in
other modules of this development are private. A well-foundedness instance for lexicographic
sums of well-orders, taken from `Ordinal.isWellOrderSigmaLex`, is provided as a scoped instance.

## Main declarations

- `PaperLib.Order.Laver.Cls`, `PaperLib.Order.Laver.Cls.sigma`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- T. Jech, *Set Theory*, The Third Millennium Edition, Springer, Berlin, 2003.
-/

public section

universe u v w

namespace PaperLib.Order.Laver


open Cardinal Ordinal _root_.Order

/-! ## Well-foundedness of lexicographic sums -/

/-- A lexicographic sum of well-orders over a well-order is well-ordered (from
`Ordinal.isWellOrderSigmaLex`). -/
scoped instance instWellFoundedLTSigmaLex {I : Type*} [LinearOrder I] [WellFoundedLT I]
    (A : I → Type*) [∀ i, LinearOrder (A i)] [∀ i, WellFoundedLT (A i)] :
    WellFoundedLT (Σₗ i, A i) :=
  Ordinal.isWellOrderSigmaLex.wf

/-! ## Ordinals and well-orders -/

section

variable {κ : Cardinal.{u}}

/-- The initial segment `o.ToType` embeds into a well-order `W` iff `o ≤ typeLT W`. -/
private theorem emb_iff_le_typeLT (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}} :
    Emb o.ToType W ↔ o ≤ typeLT W := by
  constructor
  · rintro ⟨f⟩
    have := f.ltEmbedding.ordinal_type_le
    rwa [type_toType] at this
  · intro h
    rw [← type_toType o, type_le_iff'] at h
    obtain ⟨f⟩ := h
    exact ⟨OrderEmbedding.ofStrictMono f (fun a b hab ↦ f.map_rel_iff.2 hab)⟩

/-- `o.ToType` embeds into `o'.ToType` iff `o ≤ o'`. -/
private theorem emb_toType_iff {o o' : Ordinal.{u}} : Emb o.ToType o'.ToType ↔ o ≤ o' := by
  rw [emb_iff_le_typeLT, type_toType]

/-- Every well-order is isomorphic to `ToType` of its order type. -/
theorem wellOrder_iso_toType (W : Type u) [LinearOrder W] [WellFoundedLT W] :
    Nonempty (W ≃o (typeLT W).ToType) := by
  have h := (type_toType (typeLT W)).symm
  rw [type_eq] at h
  obtain ⟨e⟩ := h
  exact ⟨OrderIso.ofRelIsoLT e⟩

/-- If `o.ToType` does not embed into a well-order `W`, then `typeLT W < o`. -/
theorem typeLT_lt_of_not_emb (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}}
    (h : ¬ Emb o.ToType W) : typeLT W < o := by
  by_contra h'
  exact h ((emb_iff_le_typeLT W).2 (not_lt.1 h'))

/-- Neither the initial ordinal of `κ` nor its reverse embeds into an order of cardinality `< κ`. -/
theorem not_emb_ord_of_mk_lt (L : Type u) [LinearOrder L] {κ : Cardinal.{u}} (h : #L < κ) :
    ¬ Emb κ.ord.ToType L ∧ ¬ Emb (κ.ord.ToType)ᵒᵈ L := by
  constructor
  · rintro ⟨f⟩
    have := Cardinal.mk_le_of_injective f.injective
    rw [mk_ord_toType] at this
    exact absurd h (not_lt.2 this)
  · rintro ⟨f⟩
    have := Cardinal.mk_le_of_injective f.injective
    change #(κ.ord.ToType) ≤ #L at this
    rw [mk_ord_toType] at this
    exact absurd h (not_lt.2 this)

private theorem mk_Iio_lt_aux {κ : Cardinal.{u}} (x : κ.ord.ToType) : #(Set.Iio x) < κ := by
  have := Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, type_toType])
  rwa [mk_ord_toType] at this

private theorem typeLT_eq_of_mk {κ : Cardinal.{u}} (W : Type u) [LinearOrder W] [WellFoundedLT W]
    (h1 : typeLT W ≤ κ.ord) (h2 : κ ≤ #W) : typeLT W = κ.ord := by
  refine le_antisymm h1 ?_
  calc κ.ord ≤ (#W).ord := Cardinal.ord_le_ord.2 h2
    _ ≤ typeLT W := ord_le_type _

/-- Every final segment of the initial ordinal of an infinite cardinal `κ` is isomorphic to it. -/
theorem toType_ord_tail (hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) :
    Nonempty (Set.Ici x ≃o κ.ord.ToType) := by
  have hI : typeLT (Set.Ici x) = κ.ord := by
    refine typeLT_eq_of_mk _ ?_ ?_
    · have := type_set_le (Set.Ici x)
      rwa [type_toType] at this
    · by_contra hlt
      rw [not_le] at hlt
      have h1 := mk_Iio_lt_aux x
      have h2 : #(Set.univ : Set κ.ord.ToType) ≤ #(Set.Iio x) + #(Set.Ici x) := by
        rw [← Set.Iio_union_Ici (a := x)]
        exact Cardinal.mk_union_le _ _
      rw [mk_univ, mk_ord_toType] at h2
      exact absurd (h2.trans_lt (Cardinal.add_lt_of_lt hκ h1 hlt)) (lt_irrefl _)
  obtain ⟨e⟩ := wellOrder_iso_toType (Set.Ici x)
  rw [hI] at e
  exact ⟨e⟩

/-- For regular `κ`, every subset of the initial ordinal of `κ` of cardinality `< κ` is bounded. -/
theorem bounded_of_mk_lt (hκ : κ.IsRegular) (s : Set κ.ord.ToType) (hs : #s < κ) :
    ∃ y, ∀ x ∈ s, x < y := by
  by_contra hne
  push Not at hne
  have hc : IsCofinal s := fun y ↦ by
    obtain ⟨x, hx, h⟩ := hne y
    exact ⟨x, hx, h⟩
  have := Order.cof_le hc
  rw [cof_toType, hκ.cof_ord] at this
  exact absurd hs (not_lt.2 this)

/-- Every linear order has a cofinal well-ordered subset. -/
theorem exists_wellOrdered_cofinal (L : Type u) [LinearOrder L] :
    ∃ C : Set L, IsCofinal C ∧ WellFoundedLT C := by
  let r := WellOrderingRel (α := L)
  refine ⟨{x | ∀ y, r y x → y < x}, ?_, ?_⟩
  · intro x
    have hne : {y : L | x ≤ y}.Nonempty := ⟨x, le_rfl⟩
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (WellOrderingRel.isWellOrder (α := L)).wf _ hne
    refine ⟨m, fun y hy ↦ ?_, hm⟩
    have : y ∉ {y : L | x ≤ y} := fun h ↦ hmin y h hy
    simp only [Set.mem_ofPred_eq, not_le] at this
    exact this.trans_le hm
  · refine (Subrelation.wf ?_ (InvImage.wf (fun c : {x | ∀ y, r y x → y < x} ↦ c.val)
      (WellOrderingRel.isWellOrder (α := L)).wf))
    intro a b hab
    rcases trichotomous_of r a.val b.val with h | h | h
    · exact h
    · exact absurd (Subtype.ext h ▸ hab) (lt_irrefl _)
    · exact absurd hab (not_lt.2 (a.property b.val h).le)

/-- The shape of an ordinal: zero, a successor, a limit of smaller cofinality, or the initial
ordinal of a regular cardinal. -/
private theorem ordinal_cases (o : Ordinal.{u}) :
    o = 0 ∨ (∃ o', o = Order.succ o') ∨ (IsSuccLimit o ∧ (o.cof).ord < o) ∨
    (∃ κ : Cardinal.{u}, κ.IsRegular ∧ o = κ.ord) := by
  rcases zero_or_succ_or_isSuccLimit o with h | ⟨o', h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨o', h.symm⟩)
  · rcases (ord_cof_le o).lt_or_eq with h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨o.cof, isRegular_cof h, h'.symm⟩))

/-- A linear order is the lexicographic sum of the fibres of a monotone map. -/
private noncomputable def isoSigmaFiber {W I : Type*} [LinearOrder W] [LinearOrder I] (p : W → I)
    (hp : Monotone p) : (Σₗ i, {w // p w = i}) ≃o W :=
  StrictMono.orderIsoOfSurjective (fun x ↦ (ofLex x).2.val)
    (by
      rintro ⟨i, a, ha⟩ ⟨j, b, hb⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · by_contra hba
        rw [not_lt] at hba
        have : p b ≤ p a := hp hba
        rw [ha, hb] at this
        exact absurd h (not_lt.2 this)
      · exact h)
    (fun w ↦ ⟨toLex ⟨p w, w, rfl⟩, rfl⟩)

/-- Lexicographic sums respect blockwise order isomorphisms. -/
private noncomputable def sigmaLexCongr {I : Type*} [LinearOrder I] {A B : I → Type*}
    [∀ i, LinearOrder (A i)] [∀ i, LinearOrder (B i)] (e : ∀ i, A i ≃o B i) :
    (Σₗ i, A i) ≃o (Σₗ i, B i) :=
  StrictMono.orderIsoOfSurjective (fun x ↦ toLex ⟨(ofLex x).1, e _ (ofLex x).2⟩)
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ ((e _).strictMono h))
    (by
      rintro ⟨i, b⟩
      exact ⟨toLex ⟨i, (e i).symm b⟩,
        congrArg (fun z ↦ toLex (⟨i, z⟩ : Σ i, B i)) ((e i).apply_symm_apply b)⟩)

/-- A limit ordinal of smaller cofinality is a sum, indexed by its cofinality, of smaller ordinals.
-/
theorem toType_split_cof (o : Ordinal.{u}) (hlim : IsSuccLimit o) (_hcof : (o.cof).ord < o) :
    ∃ s : (o.cof).ord.ToType → Ordinal.{u}, (∀ ξ, s ξ < o) ∧
      Nonempty (o.ToType ≃o Σₗ ξ : (o.cof).ord.ToType, (s ξ).ToType) := by
  have : NoMaxOrder o.ToType :=
    isSuccPrelimit_type_lt_iff.1 (by rw [type_toType]; exact hlim.isSuccPrelimit)
  obtain ⟨S, hS, hSc⟩ := Order.exists_cof_eq o.ToType
  rw [cof_toType] at hSc
  have hcard : #(o.cof).ord.ToType = #S := by rw [mk_ord_toType, hSc]
  obtain ⟨e⟩ := Cardinal.eq.1 hcard
  let g : (o.cof).ord.ToType → o.ToType := fun ξ ↦ (e ξ).val
  have hg : ∀ a, ∃ ξ, a < g ξ := by
    intro a
    obtain ⟨b, hab⟩ := exists_gt a
    obtain ⟨t, ht, hbt⟩ := hS b
    refine ⟨e.symm ⟨t, ht⟩, ?_⟩
    simp only [g, Equiv.apply_symm_apply]
    exact hab.trans_le hbt
  let p : o.ToType → (o.cof).ord.ToType := fun a ↦
    wellFounded_lt.min {ξ | a < g ξ} (hg a)
  have hpg : ∀ a, a < g (p a) := fun a ↦ wellFounded_lt.min_mem {ξ | a < g ξ} (hg a)
  have hp : Monotone p := by
    intro a b hab
    exact WellFoundedLT.min_le (hab.trans_lt (hpg b))
  let F : (o.cof).ord.ToType → Type u := fun ξ ↦ {a // p a = ξ}
  refine ⟨fun ξ ↦ typeLT (F ξ), ?_, ?_⟩
  · intro ξ
    have h1 : typeLT (F ξ) ≤ typeLT (Set.Iio (g ξ)) :=
      (OrderEmbedding.ofStrictMono (fun a : F ξ ↦ (⟨a.val, by
          have := hpg a.val; rw [a.property] at this; exact this⟩ : Set.Iio (g ξ)))
        (fun a b h ↦ h)).ltEmbedding.ordinal_type_le
    rw [type_Iio_lt] at h1
    exact h1.trans_lt (typein_lt_self _)
  · exact ⟨(isoSigmaFiber p hp).symm.trans
      (sigmaLexCongr (fun ξ ↦ (wellOrder_iso_toType (F ξ)).some))⟩

/-- A well-order all of whose initial segments have cardinality `< κ` has order type at most
`κ.ord`. -/
private theorem typeLT_le_ord_of_mk_Iio (S : Type u) [LinearOrder S] [WellFoundedLT S]
    (h : ∀ s : S, #(Set.Iio s) < κ) : typeLT S ≤ κ.ord := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨s, hs⟩ := typein_surj (α := S) (· < ·) hc
  have h1 : (typein (α := S) (· < ·) s).card = #{y // y < s} := card_typein s
  rw [hs, card_ord] at h1
  exact absurd (h s) (by rw [h1]; exact lt_irrefl _)

/-- Replacing each point of the regular initial ordinal `κ.ord` by a nonempty finite block does not
change the order type. -/
theorem typeLT_sigma_fin_regular (hκ : κ.IsRegular) (W : Type u) [LinearOrder W]
    [WellFoundedLT W] (hW : typeLT W = κ.ord) (n : W → ℕ) (hn : ∀ x, 0 < n x) :
    typeLT (Σₗ x : W, ULift.{u} (Fin (n x))) = κ.ord := by
  refine le_antisymm ?_ ?_
  · apply typeLT_le_ord_of_mk_Iio
    intro s
    have hWc : #W = κ := by rw [← card_type (α := W) (· < ·), hW, card_ord]
    have hIic : #(Set.Iic (ofLex s).1) < κ := by
      rw [← Set.insert_Iio]
      refine mk_insert_le.trans_lt
        (add_lt_of_lt hκ.aleph0_le ?_ (one_lt_aleph0.trans_le hκ.aleph0_le))
      have := Cardinal.mk_Iio_lt (ofLex s).1 (by rw [hWc, hW])
      rwa [hWc] at this
    let g : Set.Iio s → Σ y : Set.Iic (ofLex s).1, ULift.{u} (Fin (n y.val)) := fun p ↦
      ⟨⟨(ofLex p.val).1, by
        have hp := p.property
        obtain ⟨a, b⟩ := s
        obtain ⟨⟨c, d⟩, _⟩ := p
        rcases hp with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact h.le
        · exact le_rfl⟩, (ofLex p.val).2⟩
    have hg : Function.Injective g := by
      intro p q h
      have h1 : (ofLex p.val).1 = (ofLex q.val).1 := congrArg (fun z ↦ z.1.val) h
      have h2 := (Sigma.mk.inj h).2
      apply Subtype.ext
      exact (Sigma.ext h1 h2 : ofLex p.val = ofLex q.val)
    refine (mk_le_of_injective hg).trans_lt ?_
    rw [mk_sigma]
    exact sum_lt_of_isRegular hκ hIic (fun i ↦ (mk_lt_aleph0 _).trans_le hκ.aleph0_le)
  · rw [← hW]
    exact (OrderEmbedding.ofStrictMono
      (fun x : W ↦ toLex (⟨x, ⟨⟨0, hn x⟩⟩⟩ : Σ x, ULift.{u} (Fin (n x))))
      (fun a b h ↦ Sigma.Lex.left _ _ h)).ltEmbedding.ordinal_type_le

/-- For infinite `β`, the order type of `o ×ₗ Fin k` stays below `β.ord` when `o < β.ord`. -/
private theorem typeLT_prod_fin_lt {β : Cardinal.{u}} (hβ : ℵ₀ ≤ β) {o : Ordinal.{u}}
    (ho : o < β.ord) (k : ℕ) : typeLT (o.ToType ×ₗ ULift.{u} (Fin k)) < β.ord := by
  rw [lt_ord, card_type]
  have : #(o.ToType ×ₗ ULift.{u} (Fin k)) = #o.ToType * #(ULift.{u} (Fin k)) := by
    change #(o.ToType × ULift.{u} (Fin k)) = _
    rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  rw [this]
  refine mul_lt_of_lt hβ ?_ ?_
  · rw [mk_toType]; exact lt_ord.1 ho
  · exact (mk_lt_aleph0 _).trans_le hβ

/-- A cofinal subset of a regular initial ordinal has full order type. -/
private theorem typeLT_of_cofinal_aux (hκ : κ.IsRegular) (C : Set κ.ord.ToType) (hC : IsCofinal C) :
    typeLT C = κ.ord := by
  refine le_antisymm ?_ ?_
  · have := type_set_le C
    rwa [type_toType] at this
  · have h2 : κ ≤ #C := by
      by_contra h
      obtain ⟨y, hy⟩ := bounded_of_mk_lt hκ C (not_le.1 h)
      obtain ⟨c, hc, hyc⟩ := hC y
      exact absurd (hy c hc) (not_lt.2 hyc)
    exact (Cardinal.ord_le_ord.2 h2).trans (ord_le_type _)

/-- A subset of an ordered sum lying within one block embeds into that block. -/
private theorem emb_of_subset_block {M : Type*} [LinearOrder M] {A : M → Type*}
    [∀ x, LinearOrder (A x)] (T : Set (Σₗ x, A x)) (x : M) (hT : ∀ z ∈ T, (ofLex z).1 = x) :
    Emb T (A x) := by
  have hex : ∀ z : T, ∃ a : A x, blockEmb A x a = z.val := by
    rintro ⟨⟨i, a⟩, hz⟩
    have := hT _ hz
    simp only [ofLex] at this
    subst this
    exact ⟨a, rfl⟩
  choose h hh using hex
  refine Emb.ofStrictMono h (fun z w hzw ↦ ?_)
  rw [← (blockEmb A x).lt_iff_lt, hh, hh]
  exact hzw

/-- Laver 3.2(ii): if the initial ordinal of a regular `κ` embeds into an ordered sum, it embeds
into the index order or into a summand. -/
private theorem emb_regular_sigma (hκ : κ.IsRegular) {M : Type u} [LinearOrder M] {A : M → Type u}
    [∀ x, LinearOrder (A x)] (h : Emb κ.ord.ToType (Σₗ x, A x)) :
    Emb κ.ord.ToType M ∨ ∃ x, Emb κ.ord.ToType (A x) := by
  obtain ⟨f⟩ := h
  let π : κ.ord.ToType → M := fun k ↦ (ofLex (f k)).1
  have hπ : Monotone π := by
    intro a b hab
    rcases hab.lt_or_eq with hab | hab
    · rcases Sigma.lex_iff.1 (f.strictMono hab) with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    · rw [hab]
  by_cases hc : ∃ x, IsCofinal {k | π k = x}
  · obtain ⟨x, hx⟩ := hc
    right
    refine ⟨x, ?_⟩
    have h1 : Emb κ.ord.ToType {k | π k = x} := by
      rw [emb_iff_le_typeLT, typeLT_of_cofinal_aux hκ _ hx]
    refine h1.trans ?_
    have h2 : Emb {k | π k = x} (f '' {k | π k = x}) :=
      Emb.ofStrictMono (fun k ↦ ⟨f k.val, k.val, k.property, rfl⟩) (fun a b hab ↦ f.strictMono hab)
    refine h2.trans (emb_of_subset_block _ x ?_)
    rintro _ ⟨k, hk, rfl⟩
    exact hk
  · left
    push Not at hc
    have hb : ∀ x, ∃ b, ∀ k, π k = x → k < b := by
      intro x
      have := hc x
      simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at this
      obtain ⟨y, hy⟩ := this
      exact ⟨y, fun k hk ↦ hy k hk⟩
    choose b hbk using hb
    let R := Set.range π
    have hne : ∀ m : R, {k | π k = m.val}.Nonempty := by
      rintro ⟨m, k, rfl⟩
      exact ⟨k, rfl⟩
    let σ : R → κ.ord.ToType := fun m ↦ wellFounded_lt.min _ (hne m)
    have hσ : StrictMono σ := by
      intro m m' hmm
      by_contra hle
      rw [not_lt] at hle
      have := hπ hle
      have e1 : π (σ m) = m.val := wellFounded_lt.min_mem _ (hne m)
      have e2 : π (σ m') = m'.val := wellFounded_lt.min_mem _ (hne m')
      rw [e1, e2] at this
      exact absurd hmm (not_lt.2 this)
    have : WellFoundedLT R :=
      Subrelation.wf (fun {a b} hab ↦ hσ hab) (InvImage.wf σ wellFounded_lt)
    have hR : κ ≤ #R := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨y, hy⟩ := bounded_of_mk_lt hκ (Set.range fun m : R ↦ b m.val)
        (mk_range_le.trans_lt hlt)
      have h1 := hbk (π y) y rfl
      have h2 := hy (b (π y)) ⟨⟨π y, y, rfl⟩, rfl⟩
      exact absurd (h1.trans h2) (lt_irrefl _)
    have h1 : Emb κ.ord.ToType R := by
      rw [emb_iff_le_typeLT]
      exact (Cardinal.ord_le_ord.2 hR).trans (ord_le_type _)
    exact h1.trans ⟨OrderEmbedding.subtype _⟩

/-- The reverse of an ordered sum is the reversed sum of the reversed blocks. -/
noncomputable def sigmaLexDual {M : Type*} [LinearOrder M] (A : M → Type*)
    [∀ x, LinearOrder (A x)] : (Σₗ x : Mᵒᵈ, (A (OrderDual.ofDual x))ᵒᵈ) ≃o (Σₗ x, A x)ᵒᵈ :=
  StrictMono.orderIsoOfSurjective
    (fun z ↦ OrderDual.toDual (toLex (⟨OrderDual.ofDual (ofLex z).1,
      OrderDual.ofDual (ofLex z).2⟩ : Σ x, A x)))
    (by
      rintro ⟨i, a⟩ ⟨j, b⟩ h
      rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Sigma.Lex.left _ _ h
      · exact Sigma.Lex.right _ _ h)
    (by
      intro z
      exact ⟨toLex ⟨OrderDual.toDual (ofLex (OrderDual.ofDual z)).1,
        OrderDual.toDual (ofLex (OrderDual.ofDual z)).2⟩, rfl⟩)

/-- Reverse form of Laver 3.2(ii) for the reversed initial ordinal of a regular `κ`. -/
private theorem emb_regular_sigma_dual (hκ : κ.IsRegular) {M : Type u} [LinearOrder M]
    {A : M → Type u} [∀ x, LinearOrder (A x)] (h : Emb (κ.ord.ToType)ᵒᵈ (Σₗ x, A x)) :
    Emb (κ.ord.ToType)ᵒᵈ M ∨ ∃ x, Emb (κ.ord.ToType)ᵒᵈ (A x) := by
  have h' : Emb κ.ord.ToType (Σₗ x : Mᵒᵈ, (A (OrderDual.ofDual x))ᵒᵈ) :=
    (emb_dual_left.1 h).trans (Emb.ofIso (sigmaLexDual A).symm)
  rcases emb_regular_sigma hκ h' with h1 | ⟨x, h1⟩
  · exact Or.inl (emb_dual_right.1 h1)
  · exact Or.inr ⟨OrderDual.ofDual x, emb_dual_right.1 h1⟩

end

/-! ## The classes `Cls α β` -/

/-- Laver's class (Cor. 3.4) of σ-scattered orders into which neither the reverse of the
initial ordinal of `α` nor the initial ordinal of `β` embeds. -/
@[expose] def Cls (α β : Cardinal.{u}) (L : Type u) [LinearOrder L] : Prop :=
  IsSigmaScattered L ∧ ¬ Emb (α.ord.ToType)ᵒᵈ L ∧ ¬ Emb β.ord.ToType L

section

variable {α β γ δ κ : Cardinal.{u}} {L L' : Type u} [LinearOrder L] [LinearOrder L']

/-- `Cls α β` is closed under embeddability. -/
theorem Cls.of_emb (h : Emb L L') (h' : Cls α β L') : Cls α β L :=
  ⟨h'.1.of_orderEmbedding h.some, fun h₁ ↦ h'.2.1 (h₁.trans h), fun h₂ ↦ h'.2.2 (h₂.trans h)⟩

/-- `Cls α β` is invariant under order isomorphism. -/
theorem Cls.of_iso (e : L ≃o L') : Cls α β L ↔ Cls α β L' :=
  ⟨fun h ↦ h.of_emb (Emb.ofIso e.symm), fun h ↦ h.of_emb (Emb.ofIso e)⟩

/-- `Cls α β` is monotone in `α` and `β`. -/
theorem Cls.mono (hα : α ≤ γ) (hβ : β ≤ δ) : Cls α β L → Cls γ δ L := by
  intro h
  refine ⟨h.1, fun e ↦ h.2.1 ?_, fun e ↦ h.2.2 ?_⟩
  · exact (emb_toType_iff.2 (Cardinal.ord_le_ord.2 hα)).dual.trans e
  · exact (emb_toType_iff.2 (Cardinal.ord_le_ord.2 hβ)).trans e

/-- Reversal swaps the roles of `α` and `β` in `Cls α β`. -/
theorem Cls.dual : Cls α β L → Cls β α Lᵒᵈ := fun h ↦
  ⟨(isSigmaScattered_orderDual_iff L).2 h.1,
    fun e ↦ h.2.2 (emb_dual_iff.1 e), fun e ↦ h.2.1 (emb_dual_right.1 e)⟩

/-- Finite orders lie in `Cls α β` for infinite `α`, `β`. -/
theorem cls_of_finite (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) [Finite L] : Cls α β L :=
  ⟨.of_isSigmaWellOrdered (.of_countable L),
    (not_emb_ord_of_mk_lt L ((mk_lt_aleph0 L).trans_le hα)).2,
    (not_emb_ord_of_mk_lt L ((mk_lt_aleph0 L).trans_le hβ)).1⟩

/-- Every σ-scattered order lies in `Cls κ κ` for the regular cardinal `κ = (max #L ℵ₀)⁺`. -/
theorem cls_succ (L : Type u) [LinearOrder L] (h : IsSigmaScattered L) :
    let κ := Order.succ (max #L ℵ₀); κ.IsRegular ∧ ℵ₀ < κ ∧ Cls κ κ L := by
  intro κ
  have hL : #L < κ := (le_max_left _ _).trans_lt (Order.lt_succ _)
  exact ⟨isRegular_succ (le_max_right _ _), (le_max_right _ _).trans_lt (Order.lt_succ _),
    h, (not_emb_ord_of_mk_lt L hL).2, (not_emb_ord_of_mk_lt L hL).1⟩

/-- Laver 3.2(i),(ii): `Cls α β` is closed under `Cls α β`-indexed sums (α, β regular). -/
theorem Cls.sigma (hα : α.IsRegular) (hβ : β.IsRegular) {M : Type u} [LinearOrder M]
    {A : M → Type u} [∀ x, LinearOrder (A x)] (hM : Cls α β M) (hA : ∀ x, Cls α β (A x)) :
    Cls α β (Σₗ x, A x) := by
  refine ⟨hM.1.sigmaLex (fun x ↦ (hA x).1), fun e ↦ ?_, fun e ↦ ?_⟩
  · rcases emb_regular_sigma_dual hα e with h | ⟨x, h⟩
    · exact hM.2.1 h
    · exact (hA x).2.1 h
  · rcases emb_regular_sigma hβ e with h | ⟨x, h⟩
    · exact hM.2.2 h
    · exact (hA x).2.2 h

/-! ### Further API -/

/-- `Cls α β` is closed under lexicographic products with a finite order. -/
theorem Cls.prodLex_fin (hα : α.IsRegular) (hβ : β.IsRegular) {M : Type u} [LinearOrder M]
    (hM : Cls α β M) (k : ℕ) : Cls α β (M ×ₗ ULift.{u} (Fin k)) := by
  let e : (Σₗ _ : M, ULift.{u} (Fin k)) ≃o (M ×ₗ ULift.{u} (Fin k)) :=
    StrictMono.orderIsoOfSurjective (fun z ↦ toLex ((ofLex z).1, (ofLex z).2))
      (by
        rintro ⟨i, a⟩ ⟨j, b⟩ h
        rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Prod.Lex.left _ _ h
        · exact Prod.Lex.right _ h)
      (fun z ↦ ⟨toLex ⟨(ofLex z).1, (ofLex z).2⟩, rfl⟩)
  refine (Cls.of_iso e).1 (Cls.sigma hα hβ hM (fun _ ↦ cls_of_finite hα.aleph0_le hβ.aleph0_le))

/-- Initial segments of the initial ordinal of `κ` have cardinality `< κ`. -/
theorem mk_Iio_lt (_hκ : ℵ₀ ≤ κ) (x : κ.ord.ToType) : #(Set.Iio x) < κ :=
  mk_Iio_lt_aux x

/-- A cofinal subset of the initial ordinal of a regular `κ` has order type `κ.ord`. -/
private theorem typeLT_of_cofinal (hκ : κ.IsRegular) (C : Set κ.ord.ToType) (hC : IsCofinal C) :
    typeLT C = κ.ord :=
  typeLT_of_cofinal_aux hκ C hC

/-- A subset of the initial ordinal of a regular `κ` is bounded or of order type `κ.ord`. -/
theorem bounded_or_cofinal (hκ : κ.IsRegular) (C : Set κ.ord.ToType) :
    (∃ y, ∀ x ∈ C, x < y) ∨ typeLT C = κ.ord := by
  by_cases hC : IsCofinal C
  · exact Or.inr (typeLT_of_cofinal hκ C hC)
  · left
    simp only [IsCofinal, not_forall, not_exists, not_and, not_le] at hC
    obtain ⟨y, hy⟩ := hC
    exact ⟨y, hy⟩

/-- `o.ToType` does not embed into a well-order `W` iff `typeLT W < o`. -/
theorem not_emb_iff_typeLT_lt (W : Type u) [LinearOrder W] [WellFoundedLT W] {o : Ordinal.{u}} :
    ¬ Emb o.ToType W ↔ typeLT W < o := by
  rw [emb_iff_le_typeLT, not_le]

end

end PaperLib.Order.Laver
