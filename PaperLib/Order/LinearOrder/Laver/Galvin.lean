/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.Hausdorff
public import PaperLib.Order.LinearOrder.Laver.Ordinals

/-!
# The Galvin embedding theorem

A linear order `S` is `Rich α β` if every nonempty open interval of `S` embeds the reverse
`o*` of every ordinal `o < α.ord` and every ordinal `o < β.ord`. The *Galvin embedding
theorem* (`galvin_embed`): every σ-scattered order into which neither the reversed initial
ordinal of `α` nor the initial ordinal of `β` embeds (the class `Cls α β`) embeds into every
nontrivial rich order. This is the universality property of Galvin's order types `η_{αβ}` used
in Laver's proof of Fraïssé's conjecture (Laver 1971, 3.3–3.5), formulated without
constructing these order types.

Contents:
* `Rich`, its basic properties, and `rich_of_regular` (richness need only be checked at regular
  cardinals);
* `GapProp`: every cut of the image is witnessed by a nondegenerate gap in `S`;
* `galvin_scattered`: the scattered case, by induction on Hausdorff's hierarchy;
* `galvin_embed`: the σ-scattered case, by an ω-step extension along a countable cover by
  scattered sets.

## Main declarations

- `PaperLib.Order.Laver.Rich`, `PaperLib.Order.Laver.GapProp`.
- `PaperLib.Order.Laver.galvin_scattered`, `PaperLib.Order.Laver.galvin_embed`.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open Cardinal Ordinal _root_.Order

section

variable {α β : Cardinal.{u}} {S : Type u} [LinearOrder S]

/-- Every open interval embeds all `o*` (`o < α.ord`) and all `o` (`o < β.ord`). -/
@[expose] def Rich (α β : Cardinal.{u}) (S : Type u) [LinearOrder S] : Prop :=
  ∀ x y : S, x < y → (∀ o < α.ord, Emb (o.ToType)ᵒᵈ (Set.Ioo x y)) ∧
    (∀ o < β.ord, Emb o.ToType (Set.Ioo x y))

/-- A rich order (with `β` infinite) is densely ordered. -/
theorem Rich.denselyOrdered (hβ : ℵ₀ ≤ β) (h : Rich α β S) : DenselyOrdered S := by
  constructor
  intro x y hxy
  have h1 : (1 : Ordinal.{u}) < β.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_one]; exact one_lt_aleph0.trans_le hβ
  obtain ⟨f⟩ := (h x y hxy).2 1 h1
  have : Nonempty (1 : Ordinal.{u}).ToType := Ordinal.nonempty_toType_iff.2 one_ne_zero
  obtain ⟨z, hz1, hz2⟩ := f (Classical.arbitrary _)
  exact ⟨z, hz1, hz2⟩

/-- Every convex subset of a rich order is rich. -/
theorem Rich.ordConnected (h : Rich α β S) (K : Set S) (hK : K.OrdConnected) : Rich α β K := by
  intro x y hxy
  have hxy' : x.val < y.val := hxy
  have key : ∀ (X : Type u) [LinearOrder X], Emb X (Set.Ioo x.val y.val) → Emb X (Set.Ioo x y) := by
    intro X _ ⟨f⟩
    refine Emb.ofStrictMono
        (fun t ↦ ⟨⟨(f t).val, hK.out x.property y.property ⟨(f t).property.1.le,
            (f t).property.2.le⟩⟩,
      (f t).property.1, (f t).property.2⟩) ?_
    intro a b hab
    exact f.strictMono hab
  exact ⟨fun o ho ↦ key _ ((h _ _ hxy').1 o ho), fun o ho ↦ key _ ((h _ _ hxy').2 o ho)⟩

private theorem emb_ioo_of_dual {X : Type u} [LinearOrder X] {a b : S}
    (h : Emb X (Set.Ioo (OrderDual.toDual b) (OrderDual.toDual a))) : Emb Xᵒᵈ (Set.Ioo a b) := by
  obtain ⟨f⟩ := h
  refine Emb.ofStrictMono (fun t ↦ ⟨OrderDual.ofDual (f (OrderDual.ofDual t)).val,
    (f (OrderDual.ofDual t)).property.2, (f (OrderDual.ofDual t)).property.1⟩) ?_
  intro s t hst
  exact f.strictMono (show OrderDual.ofDual t < OrderDual.ofDual s from hst)

private theorem emb_ioo_to_dual {X : Type u} [LinearOrder X] {a b : S}
    (h : Emb Xᵒᵈ (Set.Ioo a b)) : Emb X (Set.Ioo (OrderDual.toDual b) (OrderDual.toDual a)) := by
  obtain ⟨f⟩ := h
  refine Emb.ofStrictMono (fun t ↦ ⟨OrderDual.toDual (f (OrderDual.toDual t)).val,
    (f (OrderDual.toDual t)).property.2, (f (OrderDual.toDual t)).property.1⟩) ?_
  intro s t hst
  exact f.strictMono (show OrderDual.toDual t < OrderDual.toDual s from hst)

private theorem sigma_strictMono' {W : Type u} [LinearOrder W] {A : W → Type u}
    [∀ w, LinearOrder (A w)] (p q : W → S) (hpq : ∀ w w', w < w' → q w < p w')
    (F : ∀ w, A w → S) (hF : ∀ w, StrictMono (F w)) (hFr : ∀ w x, p w < F w x ∧ F w x < q w) :
    StrictMono (fun z : Σₗ w, A w ↦ F (ofLex z).1 (ofLex z).2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact (hFr i a).2.trans ((hpq _ _ h).trans (hFr j b).1)
  · exact hF _ h

private theorem rich_aux [DenselyOrdered S] {β : Cardinal.{u}}
    (h : ∀ x y : S, x < y → ∀ κ : Cardinal.{u}, κ.IsRegular → κ < β →
      Emb κ.ord.ToType (Set.Ioo x y)) :
    ∀ o : Ordinal.{u}, o < β.ord → ∀ x y : S, x < y → Emb o.ToType (Set.Ioo x y) := by
  intro o
  induction o using WellFoundedLT.induction with
  | _ o ih =>
  intro ho x y hxy
  rcases isEmpty_or_nonempty o.ToType with hE | hNE
  · exact Emb.of_isEmpty
  by_cases hmax : ∃ m : o.ToType, ∀ t, t ≤ m
  · obtain ⟨m, hm⟩ := hmax
    obtain ⟨z, hxz, hzy⟩ := exists_between hxy
    have hlt : typeLT (Set.Iio m) < o := by
      rw [type_Iio_lt]; exact typein_lt_self m
    obtain ⟨e⟩ := wellOrder_iso_toType (Set.Iio m)
    obtain ⟨g⟩ := ih _ hlt (hlt.trans ho) x z hxz
    classical
    refine Emb.ofStrictMono (fun t ↦ if ht : t < m then
      ⟨(g (e ⟨t, ht⟩)).val, (g (e ⟨t, ht⟩)).property.1, (g (e ⟨t, ht⟩)).property.2.trans hzy⟩
      else ⟨z, hxz, hzy⟩) ?_
    intro s t hst
    have hs : s < m := hst.trans_le (hm t)
    by_cases ht : t < m
    · simp only [hs, ht, ↓reduceDIte, Subtype.mk_lt_mk]
      exact g.strictMono (e.strictMono (show (⟨s, hs⟩ : Set.Iio m) < ⟨t, ht⟩ from hst))
    · simp only [hs, ht, ↓reduceDIte, Subtype.mk_lt_mk]
      exact (g _).property.2
  · push Not at hmax
    have : NoMaxOrder o.ToType := ⟨fun m ↦ by
      obtain ⟨t, ht⟩ := hmax m
      exact ⟨t, ht⟩⟩
    have hlim : IsSuccLimit o := by
      rw [isSuccLimit_iff]
      refine ⟨Ordinal.nonempty_toType_iff.1 hNE, ?_⟩
      have := isSuccPrelimit_type_lt_iff.2 this
      rwa [type_toType] at this
    have hc : (o.cof).IsRegular := isRegular_cof hlim
    have hcβ : o.cof < β := by
      rw [← Cardinal.ord_lt_ord]; exact (ord_cof_le o).trans_lt ho
    rcases (ord_cof_le o).lt_or_eq with hlt | heq
    · obtain ⟨s, hs, ⟨iso⟩⟩ := toType_split_cof o hlim hlt
      have hT := typeLT_sigma_fin_regular hc (o.cof).ord.ToType (type_toType _) (fun _ ↦ 2)
        (fun _ ↦ two_pos)
      obtain ⟨e2⟩ := wellOrder_iso_toType (Σₗ ξ : (o.cof).ord.ToType, ULift.{u} (Fin 2))
      rw [hT] at e2
      obtain ⟨E⟩ := (Emb.ofIso e2).trans (h x y hxy _ hc hcβ)
      let p : (o.cof).ord.ToType → S := fun ξ ↦ (E (toLex ⟨ξ, ⟨0⟩⟩)).val
      let q : (o.cof).ord.ToType → S := fun ξ ↦ (E (toLex ⟨ξ, ⟨1⟩⟩)).val
      have hpq : ∀ ξ, p ξ < q ξ := fun ξ ↦
        E.strictMono (Sigma.Lex.right _ _ (show (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩ from
          (show (0 : Fin 2) < 1 by decide)))
      have hqp : ∀ ξ ξ', ξ < ξ' → q ξ < p ξ' := fun ξ ξ' h' ↦ E.strictMono (Sigma.Lex.left _ _ h')
      have hG : ∀ ξ, Emb (s ξ).ToType (Set.Ioo (p ξ) (q ξ)) := fun ξ ↦
        ih _ (hs ξ) ((hs ξ).trans ho) _ _ (hpq ξ)
      let G : ∀ ξ, (s ξ).ToType ↪o Set.Ioo (p ξ) (q ξ) := fun ξ ↦ (hG ξ).some
      have hmono := sigma_strictMono' p q hqp (fun ξ t ↦ (G ξ t).val)
        (fun ξ ↦ (G ξ).strictMono) (fun ξ t ↦ (G ξ t).property)
      refine (Emb.ofIso iso).trans (Emb.ofStrictMono (fun z ↦ ⟨(G (ofLex z).1 (ofLex z).2).val,
        (E (toLex ⟨(ofLex z).1, ⟨0⟩⟩)).property.1.trans (G _ _).property.1,
        (G _ _).property.2.trans (E (toLex ⟨(ofLex z).1, ⟨1⟩⟩)).property.2⟩) ?_)
      intro z w hzw
      exact hmono hzw
    · have := h x y hxy _ hc hcβ
      rwa [heq] at this

/-- Richness need only be checked at regular cardinals. -/
theorem rich_of_regular [DenselyOrdered S] (_hα : ℵ₀ ≤ α) (_hβ : ℵ₀ ≤ β)
    (h : ∀ x y : S, x < y →
      (∀ κ : Cardinal.{u}, κ.IsRegular → κ < α → Emb (κ.ord.ToType)ᵒᵈ (Set.Ioo x y)) ∧
      (∀ κ : Cardinal.{u}, κ.IsRegular → κ < β → Emb κ.ord.ToType (Set.Ioo x y))) :
    Rich α β S := by
  intro x y hxy
  refine ⟨fun o ho ↦ ?_, fun o ho ↦
    rich_aux (fun x y hxy κ hκ hκβ ↦ (h x y hxy).2 κ hκ hκβ) o ho x y hxy⟩
  refine emb_ioo_of_dual (rich_aux (S := Sᵒᵈ) (β := α) (fun x y hxy κ hκ hκα ↦ ?_) o ho
    (OrderDual.toDual y) (OrderDual.toDual x) hxy)
  exact emb_ioo_to_dual (S := S) (a := OrderDual.ofDual y) (b := OrderDual.ofDual x)
    ((h (OrderDual.ofDual y) (OrderDual.ofDual x) hxy).1 κ hκ hκα)

/-- The "Dedekind cut" property of a map `f : B → S` into `(a, b)`: every lower set of `B`
is separated from its complement by a nondegenerate gap `(u, v)` inside `(a, b)`. -/
@[expose] def GapProp {B S : Type u} [LinearOrder B] [LinearOrder S] (a b : S) (f : B → S) : Prop :=
  ∀ D : Set B, IsLowerSet D → ∃ u v, a < u ∧ u < v ∧ v < b ∧ (∀ x ∈ D, f x < u) ∧
    ∀ x ∉ D, v < f x

private theorem sigma_strictMono {W : Type u} [LinearOrder W] {A : W → Type u}
    [∀ w, LinearOrder (A w)] (p q : W → S)
    (hpq : ∀ w w', w < w' → Nonempty (A w) → Nonempty (A w') → q w < p w')
    (F : ∀ w, A w → S) (hF : ∀ w, StrictMono (F w)) (hFr : ∀ w x, p w < F w x ∧ F w x < q w) :
    StrictMono (fun z : Σₗ w, A w ↦ F (ofLex z).1 (ofLex z).2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · exact (hFr i a).2.trans ((hpq _ _ h ⟨a⟩ ⟨b⟩).trans (hFr j b).1)
  · exact hF _ h

private theorem emb_of_mk_lt {I : Type u} [LinearOrder I] (hR : ∀ o < β.ord, Emb o.ToType I)
    (X : Type u) [LinearOrder X] [WellFoundedLT X] (hX : #X < β) : Emb X I := by
  have : typeLT X < β.ord := by rw [lt_ord, card_type]; exact hX
  obtain ⟨e⟩ := wellOrder_iso_toType X
  exact (Emb.ofIso e).trans (hR _ this)

private theorem rich_dual_ord (h : Rich α β S) :
    ∀ x y : Sᵒᵈ, x < y → ∀ o < α.ord, Emb o.ToType (Set.Ioo x y) := by
  intro x y hxy o ho
  obtain ⟨f⟩ := (h (OrderDual.ofDual y) (OrderDual.ofDual x) hxy).1 o ho
  refine Emb.ofStrictMono (fun t ↦ ⟨OrderDual.toDual (f (OrderDual.toDual t)).val,
    (f (OrderDual.toDual t)).property.2, (f (OrderDual.toDual t)).property.1⟩) ?_
  intro s t hst
  exact f.strictMono (show OrderDual.toDual t < OrderDual.toDual s from hst)

/-- The gap property is invariant under precomposition with an order isomorphism. -/
theorem GapProp.comp_iso {B B' : Type u} [LinearOrder B] [LinearOrder B'] {a b : S}
    {f : B → S} (h : GapProp a b f) (e : B' ≃o B) : GapProp a b (f ∘ e) := by
  intro D hD
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h {y | e.symm y ∈ D} (by
    intro x y hxy hy
    exact hD (e.symm.monotone hxy) hy)
  refine ⟨u, v, h1, h2, h3, fun x hx ↦ h4 _ (by simpa using hx),
    fun x hx ↦ h5 _ (by simpa using hx)⟩

/-- The gap property passes to the reversed orders. -/
theorem GapProp.dual {B : Type u} [LinearOrder B] {a b : S} {f : B → S} (h : GapProp a b f) :
    GapProp (OrderDual.toDual b) (OrderDual.toDual a)
      (fun x : Bᵒᵈ ↦ OrderDual.toDual (f (OrderDual.ofDual x))) := by
  intro D hD
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h {x | OrderDual.toDual x ∉ D} (by
    intro x y hyx hx hy
    exact hx (hD (show OrderDual.toDual x ≤ OrderDual.toDual y from hyx) hy))
  refine ⟨OrderDual.toDual v, OrderDual.toDual u, h3, h2, h1, fun x hx ↦ h5 _ ?_,
    fun x hx ↦ h4 _ ?_⟩
  · simpa using hx
  · simpa using hx

/-- The gap property for the reversed orders yields the gap property. -/
theorem GapProp.of_dual {B : Type u} [LinearOrder B] {a b : S} {f : Bᵒᵈ → Sᵒᵈ}
    (h : GapProp (OrderDual.toDual b) (OrderDual.toDual a) f) :
    GapProp a b (fun x : B ↦ OrderDual.ofDual (f (OrderDual.toDual x))) := by
  intro D hD
  obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := h {x | OrderDual.ofDual x ∉ D} (by
    intro x y hyx hx hy
    exact hx (hD (show OrderDual.ofDual x ≤ OrderDual.ofDual y from hyx) hy))
  refine ⟨OrderDual.ofDual v, OrderDual.ofDual u, h3, h2, h1, fun x hx ↦ h5 _ ?_,
    fun x hx ↦ h4 _ ?_⟩
  · simpa using hx
  · simpa using hx

private theorem galvin_wsum [DenselyOrdered S] (hβ : ℵ₀ ≤ β)
    (hR : ∀ x y : S, x < y → ∀ o < β.ord, Emb o.ToType (Set.Ioo x y))
    {W : Type u} [LinearOrder W] [WellFoundedLT W] (A : W → Type u) [∀ w, LinearOrder (A w)]
    (hAβ : ¬ Emb β.ord.ToType (Σₗ w, A w))
    (ih : ∀ w, ∀ a b : S, a < b →
      ∃ f : A w → S, StrictMono f ∧ (∀ x, a < f x ∧ f x < b) ∧ GapProp a b f)
    {a b : S} (hab : a < b) :
    ∃ f : (Σₗ w, A w) → S, StrictMono f ∧ (∀ x, a < f x ∧ f x < b) ∧ GapProp a b f := by
  classical
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  let W' := {w : W // Nonempty (A w)}
  have hW'e : Emb W' (Σₗ w, A w) := by
    refine Emb.ofStrictMono (fun w ↦ toLex ⟨w.val, w.property.some⟩) ?_
    intro w w' h
    exact Sigma.Lex.left _ _ h
  have hW'1 : #W' < β := by
    have := typeLT_lt_of_not_emb W' (fun h ↦ hAβ (h.trans hW'e))
    rwa [lt_ord, card_type] at this
  have hW' : #(Σₗ w : W', ULift.{u} (Fin 2)) < β := by
    change #(Σ w : W', ULift.{u} (Fin 2)) < β
    rw [mk_sigma]
    simp only [mk_fintype, Fintype.card_ulift, Fintype.card_fin, sum_const, Cardinal.lift_id]
    exact mul_lt_of_lt hβ hW'1 (natCast_lt_aleph0.trans_le hβ)
  obtain ⟨E⟩ := emb_of_mk_lt (hR a c hac) _ hW'
  let p : W' → S := fun w ↦ (E (toLex ⟨w, ⟨0⟩⟩)).val
  let q : W' → S := fun w ↦ (E (toLex ⟨w, ⟨1⟩⟩)).val
  have hpq : ∀ w, p w < q w := fun w ↦
    E.strictMono (Sigma.Lex.right _ _ (show (⟨0⟩ : ULift.{u} (Fin 2)) < ⟨1⟩ from
      (show (0 : Fin 2) < 1 by decide)))
  have hqp : ∀ w w', w < w' → q w < p w' := fun w w' h ↦ E.strictMono (Sigma.Lex.left _ _ h)
  have hpa : ∀ w, a < p w := fun w ↦ (E _).property.1
  have hqc : ∀ w, q w < c := fun w ↦ (E _).property.2
  let P : W → S := fun w ↦ if h : Nonempty (A w) then p ⟨w, h⟩ else a
  let Q : W → S := fun w ↦ if h : Nonempty (A w) then q ⟨w, h⟩ else b
  have hP : ∀ w (x : A w), P w = p ⟨w, ⟨x⟩⟩ := fun w x ↦
    dite_eq_left_of_eq_true (eq_true (⟨x⟩ : Nonempty (A w)))
  have hQ : ∀ w (x : A w), Q w = q ⟨w, ⟨x⟩⟩ := fun w x ↦
    dite_eq_left_of_eq_true (eq_true (⟨x⟩ : Nonempty (A w)))
  have hPQ : ∀ w, P w < Q w := by
    intro w
    by_cases h : Nonempty (A w)
    · obtain ⟨x⟩ := h
      rw [hP w x, hQ w x]; exact hpq _
    · simp only [P, Q, h]; exact hab
  choose F hF hFr hFg using fun w ↦ ih w (P w) (Q w) (hPQ w)
  have hsep : ∀ w w', w < w' → Nonempty (A w) → Nonempty (A w') → Q w < P w' := by
    rintro w w' h ⟨x⟩ ⟨y⟩
    rw [hQ w x, hP w' y]; exact hqp _ _ h
  refine ⟨fun z ↦ F (ofLex z).1 (ofLex z).2, sigma_strictMono P Q hsep F hF hFr, ?_, ?_⟩
  · rintro ⟨w, x⟩
    refine ⟨?_, ?_⟩
    · have := (hFr w x).1
      rw [hP w x] at this
      exact (hpa _).trans this
    · have := (hFr w x).2
      rw [hQ w x] at this
      exact this.trans ((hqc _).trans hcb)
  · intro D hD
    by_cases hall : ∀ z, z ∈ D
    · refine ⟨c, d, hac, hcd, hdb, ?_, fun z hz ↦ absurd (hall z) hz⟩
      rintro ⟨w, x⟩ _
      have := (hFr w x).2
      rw [hQ w x] at this
      exact this.trans (hqc _)
    push Not at hall
    have hne : {w : W | ∃ x : A w, toLex (⟨w, x⟩ : Σ w, A w) ∉ D}.Nonempty := by
      obtain ⟨⟨w, x⟩, hz⟩ := hall
      exact ⟨w, x, hz⟩
    obtain ⟨w0, ⟨x0, hx0⟩, hmin⟩ : ∃ w0 ∈ {w : W | ∃ x : A w, toLex (⟨w, x⟩ : Σ w, A w) ∉ D},
        ∀ w ∈ {w : W | ∃ x : A w, toLex (⟨w, x⟩ : Σ w, A w) ∉ D}, ¬ w < w0 :=
      ⟨_, wellFounded_lt.min_mem _ hne, fun w hw ↦ wellFounded_lt.not_lt_min _ hw⟩
    obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := hFg w0 {x | toLex (⟨w0, x⟩ : Σ w, A w) ∈ D} (by
      intro x y hyx hx
      rcases hyx.lt_or_eq with h | h
      · exact hD (show toLex (⟨w0, y⟩ : Σ w, A w) < toLex ⟨w0, x⟩ from Sigma.Lex.right _ _ h).le hx
      · rw [h]; exact hx)
    refine ⟨u, v, ?_, h2, ?_, ?_, ?_⟩
    · rw [hP w0 x0] at h1; exact (hpa _).trans h1
    · rw [hQ w0 x0] at h3; exact h3.trans ((hqc _).trans hcb)
    · rintro ⟨w, x⟩ hz
      rcases lt_trichotomy w w0 with h | rfl | h
      · have := (hFr w x).2
        exact this.trans ((hsep w w0 h ⟨x⟩ ⟨x0⟩).trans h1)
      · exact h4 x hz
      · exact absurd (hD (show toLex (⟨w0, x0⟩ : Σ w, A w) < toLex ⟨w, x⟩ from
          Sigma.Lex.left _ _ h).le hz) hx0
    · rintro ⟨w, x⟩ hz
      rcases lt_trichotomy w w0 with h | rfl | h
      · exact absurd h (hmin w ⟨x, hz⟩)
      · exact h5 x hz
      · exact h3.trans ((hsep w0 w h ⟨x0⟩ ⟨x⟩).trans (hFr w x).1)

private noncomputable def sigmaLexDual' {M : Type*} [LinearOrder M] (A : M → Type*)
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

private theorem galvin_hs (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) (hS : Rich α β S) (L : LinOrd.{u})
    (hL : HS L) :
    ¬ Emb (α.ord.ToType)ᵒᵈ L → ¬ Emb β.ord.ToType L → ∀ a b : S, a < b →
    ∃ f : L → S, StrictMono f ∧ (∀ x, a < f x ∧ f x < b) ∧ GapProp a b f := by
  have hdense : DenselyOrdered S := hS.denselyOrdered hβ
  induction hL with
  | sub L hL =>
    intro _ _ a b hab
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    obtain ⟨c, hmc, hcb⟩ := exists_between hmb
    obtain ⟨d, hcd, hdb⟩ := exists_between hcb
    obtain ⟨u, hau, hum⟩ := exists_between ham
    obtain ⟨v, huv, hvm⟩ := exists_between hum
    refine ⟨fun _ ↦ m, fun x y hxy ↦ absurd (hL.elim x y) hxy.ne, fun _ ↦ ⟨ham, hmb⟩, ?_⟩
    intro D _
    by_cases hall : ∀ z, z ∈ D
    · exact ⟨c, d, ham.trans hmc, hcd, hdb, fun _ _ ↦ hmc, fun z hz ↦ absurd (hall z) hz⟩
    · push Not at hall
      obtain ⟨z0, hz0⟩ := hall
      exact ⟨u, v, hau, huv, hvm.trans hmb, fun z hz ↦ absurd (hL.elim z z0 ▸ hz) hz0,
        fun _ _ ↦ hvm⟩
  | iso e _ ih =>
    intro h1 h2 a b hab
    obtain ⟨f, hf, hfr, hfg⟩ := ih (fun h ↦ h1 (h.trans (Emb.ofIso e)))
      (fun h ↦ h2 (h.trans (Emb.ofIso e))) a b hab
    exact ⟨f ∘ e.symm, hf.comp e.symm.strictMono, fun x ↦ hfr _, hfg.comp_iso e.symm⟩
  | wsum W A _ ih =>
    intro h1 h2 a b hab
    refine galvin_wsum (A := fun w ↦ (A w : Type u)) hβ (fun x y hxy ↦ (hS x y hxy).2) h2
      (fun w ↦ ih w (fun h ↦ h1 (h.trans (emb_block (A := fun w ↦ (A w : Type u)) w)))
        (fun h ↦ h2 (h.trans (emb_block (A := fun w ↦ (A w : Type u)) w)))) hab
  | rsum W A _ ih =>
    intro h1 h2 a b hab
    have hα' : ¬ Emb α.ord.ToType (Σₗ w : Wᵒᵈ, (A (OrderDual.ofDual w) : Type u)ᵒᵈ) := by
      intro h
      exact h1 (emb_dual_right.1 (h.trans (Emb.ofIso (sigmaLexDual' (fun w ↦ (A w : Type u))))))
    have ih' : ∀ w : Wᵒᵈ, ∀ a b : Sᵒᵈ, a < b → ∃ f : (A (OrderDual.ofDual w) : Type u)ᵒᵈ → Sᵒᵈ,
        StrictMono f ∧ (∀ x, a < f x ∧ f x < b) ∧ GapProp a b f := by
      intro w a b hab
      obtain ⟨f, hf, hfr, hfg⟩ := ih (OrderDual.ofDual w)
        (fun h ↦ h1 (h.trans (emb_block (A := fun w ↦ (A w : Type u)) _)))
        (fun h ↦ h2 (h.trans (emb_block (A := fun w ↦ (A w : Type u)) _)))
        (OrderDual.ofDual b) (OrderDual.ofDual a) hab
      refine ⟨fun x ↦ OrderDual.toDual (f (OrderDual.ofDual x)), fun x y hxy ↦ hf hxy,
        fun x ↦ ⟨(hfr _).2, (hfr _).1⟩, hfg.dual⟩
    obtain ⟨f, hf, hfr, hfg⟩ := galvin_wsum (S := Sᵒᵈ) (W := Wᵒᵈ)
      (A := fun w ↦ (A (OrderDual.ofDual w) : Type u)ᵒᵈ) hα (rich_dual_ord hS) hα' ih'
      (a := OrderDual.toDual b) (b := OrderDual.toDual a) hab
    let e := sigmaLexDual' (fun w ↦ (A w : Type u))
    have hg : StrictMono (f ∘ e.symm) := hf.comp e.symm.strictMono
    refine ⟨fun x ↦ OrderDual.ofDual ((f ∘ e.symm) (OrderDual.toDual x)), ?_, ?_,
      GapProp.of_dual (hfg.comp_iso e.symm)⟩
    · intro x y hxy
      exact hg (show OrderDual.toDual y < OrderDual.toDual x from hxy)
    · intro x
      exact ⟨(hfr _).2, (hfr _).1⟩

/-- The Galvin embedding theorem, scattered case. -/
theorem galvin_scattered (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) (hS : Rich α β S) {a b : S} (hab : a < b)
    (B : Type u) [LinearOrder B] (hB : IsScattered B) (hBα : ¬ Emb (α.ord.ToType)ᵒᵈ B)
    (hBβ : ¬ Emb β.ord.ToType B) :
    ∃ f : B → S, StrictMono f ∧ (∀ x, a < f x ∧ f x < b) ∧ GapProp a b f :=
  galvin_hs hα hβ hS (LinOrd.of B) (hausdorff B hB) hBα hBβ a b hab

/-- `D` is a cut (lower set) of `A`. -/
private def IsCut {M : Type u} [LinearOrder M] (A D : Set M) : Prop :=
  D ⊆ A ∧ ∀ x ∈ D, ∀ y ∈ A, y ≤ x → y ∈ D

/-- The invariant of the ω-step construction in `galvin_embed`. -/
private def GInv {M : Type u} [LinearOrder M] (A : Set M) (f : M → S) : Prop :=
  StrictMonoOn f A ∧ ∀ D, IsCut A D →
    ∃ u v, u < v ∧ (∀ x ∈ D, f x < u) ∧ ∀ x ∈ A, x ∉ D → v < f x

private theorem exists_mem_diff_of_ne {M : Type u} {s t : Set M} (h : s ⊆ t) (hne : s ≠ t) :
    ∃ y ∈ t, y ∉ s :=
  Set.exists_of_ssubset (h.ssubset_of_ne hne)

private theorem galvin_step (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) (hS : Rich α β S) [Nonempty S]
    {M : Type u} [LinearOrder M]
    (hMα : ¬ Emb (α.ord.ToType)ᵒᵈ M) (hMβ : ¬ Emb β.ord.ToType M)
    (A N : Set M) (hN : IsScattered N) (f : M → S) (hf : GInv A f) :
    ∃ f' : M → S, GInv (A ∪ N) f' ∧ Set.EqOn f f' A := by
  classical
  obtain ⟨hfm, hfg⟩ := hf
  have hgap : ∀ D : Set M, ∃ p : S × S, IsCut A D → p.1 < p.2 ∧ (∀ x ∈ D, f x < p.1) ∧
      ∀ x ∈ A, x ∉ D → p.2 < f x := by
    intro D
    by_cases hD : IsCut A D
    · obtain ⟨u, v, h⟩ := hfg D hD
      exact ⟨(u, v), fun _ ↦ h⟩
    · exact ⟨(Classical.arbitrary S, Classical.arbitrary S), fun h ↦ absurd h hD⟩
  choose p hp using hgap
  let cut : M → Set M := fun x ↦ {y | y ∈ A ∧ y < x}
  have hcut : ∀ x, IsCut A (cut x) := fun x ↦
    ⟨fun y hy ↦ hy.1, fun y hy z hz hzy ↦ ⟨hz, hzy.trans_lt hy.2⟩⟩
  let B : Set M → Set M := fun D ↦ {x | x ∈ N ∧ x ∉ A ∧ cut x = D}
  have hg : ∀ D : Set M, ∃ g : M → S, IsCut A D → StrictMonoOn g (B D) ∧
      (∀ x ∈ B D, (p D).1 < g x ∧ g x < (p D).2) ∧
      GapProp (p D).1 (p D).2 (fun x : B D ↦ g x.val) := by
    intro D
    by_cases hD : IsCut A D
    · have hBM : Emb (B D) M := ⟨OrderEmbedding.subtype _⟩
      obtain ⟨g0, hg0, hg0r, hg0g⟩ := galvin_scattered hα hβ hS (hp D hD).1 (B D)
        (IsScattered.of_orderEmbedding (hβ := hN)
          (OrderEmbedding.ofStrictMono (fun x : B D ↦ (⟨x.val, x.property.1⟩ : N)) (fun _ _ h ↦ h)))
        (fun h ↦ hMα (h.trans hBM)) (fun h ↦ hMβ (h.trans hBM))
      refine ⟨fun x ↦ if hx : x ∈ B D then g0 ⟨x, hx⟩ else (p D).1, fun _ ↦ ⟨?_, ?_, ?_⟩⟩
      · intro x hx y hy hxy
        simp only [hx, hy, ↓reduceDIte]
        exact hg0 (show (⟨x, hx⟩ : B D) < ⟨y, hy⟩ from hxy)
      · intro x hx
        simp only [hx, ↓reduceDIte]
        exact hg0r _
      · have : (fun x : B D ↦ (fun x ↦ if hx : x ∈ B D then g0 ⟨x, hx⟩ else (p D).1) x.val) =
            g0 := by
          funext x
          simp only [x.property, ↓reduceDIte]
        rw [this]
        exact hg0g
    · exact ⟨fun _ ↦ Classical.arbitrary S, fun h ↦ absurd h hD⟩
  choose g hg using hg
  let f' : M → S := fun x ↦ if x ∈ A then f x else g (cut x) x
  have hfA : ∀ x ∈ A, f' x = f x := fun x hx ↦ by simp only [f', hx, ↓reduceIte]
  have hfN : ∀ x, x ∉ A → f' x = g (cut x) x := fun x hx ↦ by simp only [f', hx, ↓reduceIte]
  have hBx : ∀ x ∈ N, x ∉ A → x ∈ B (cut x) := fun x hxN hxA ↦ ⟨hxN, hxA, rfl⟩
  -- bounds for new points
  have hnew : ∀ x ∈ N, x ∉ A → (p (cut x)).1 < f' x ∧ f' x < (p (cut x)).2 := by
    intro x hxN hxA
    rw [hfN x hxA]
    exact (hg (cut x) (hcut x)).2.1 x (hBx x hxN hxA)
  have hlo : ∀ x, ∀ y ∈ cut x, f y < (p (cut x)).1 := fun x y hy ↦
    (hp (cut x) (hcut x)).2.1 y hy
  have hhi : ∀ x, ∀ y ∈ A, y ∉ cut x → (p (cut x)).2 < f y := fun x y hyA hy ↦
    (hp (cut x) (hcut x)).2.2 y hyA hy
  refine ⟨f', ⟨?_, ?_⟩, fun x hx ↦ (hfA x hx).symm⟩
  · -- strict monotonicity
    intro x hx y hy hxy
    by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
    · rw [hfA x hxA, hfA y hyA]; exact hfm hxA hyA hxy
    · have hyN : y ∈ N := hy.resolve_left hyA
      rw [hfA x hxA]
      exact (hlo y x ⟨hxA, hxy⟩).trans (hnew y hyN hyA).1
    · have hxN : x ∈ N := hx.resolve_left hxA
      rw [hfA y hyA]
      exact (hnew x hxN hxA).2.trans (hhi x y hyA (fun h ↦ absurd h.2 (not_lt.2 hxy.le)))
    · have hxN : x ∈ N := hx.resolve_left hxA
      have hyN : y ∈ N := hy.resolve_left hyA
      by_cases hc : cut x = cut y
      · rw [hfN x hxA, hfN y hyA, ← hc]
        exact (hg (cut x) (hcut x)).1 (hBx x hxN hxA) ⟨hyN, hyA, hc.symm⟩ hxy
      · have hsub : cut x ⊆ cut y := fun z hz ↦ ⟨hz.1, hz.2.trans hxy⟩
        obtain ⟨z, hz, hzx⟩ := exists_mem_diff_of_ne hsub hc
        exact (hnew x hxN hxA).2.trans ((hhi x z hz.1 hzx).trans
          ((hlo y z hz).trans (hnew y hyN hyA).1))
  · -- the gap invariant
    intro D' hD'
    let D := D' ∩ A
    have hD : IsCut A D := ⟨fun x hx ↦ hx.2, fun x hx y hyA hyx ↦
      ⟨hD'.2 x hx.1 y (Or.inl hyA) hyx, hyA⟩⟩
    obtain ⟨hpD1, hpD2, hpD3⟩ := hp D hD
    obtain ⟨-, -, hgD⟩ := hg D hD
    obtain ⟨u', v', h1, h2, h3, h4, h5⟩ := hgD {z : B D | z.val ∈ D'} (by
      intro z w hwz hz
      exact hD'.2 z.val hz w.val (Or.inr w.property.1) hwz)
    refine ⟨u', v', h2, ?_, ?_⟩
    · intro x hx
      have hxAN := hD'.1 hx
      by_cases hxA : x ∈ A
      · rw [hfA x hxA]; exact (hpD2 x ⟨hx, hxA⟩).trans h1
      · have hxN : x ∈ N := hxAN.resolve_left hxA
        by_cases hc : cut x = D
        · rw [hfN x hxA, hc]
          exact h4 ⟨x, hxN, hxA, hc⟩ hx
        · have hsub : cut x ⊆ D := fun y hy ↦
            ⟨hD'.2 x hx y (Or.inl hy.1) hy.2.le, hy.1⟩
          obtain ⟨y, hy, hyx⟩ := exists_mem_diff_of_ne hsub hc
          exact (hnew x hxN hxA).2.trans ((hhi x y hy.2 hyx).trans ((hpD2 y hy).trans h1))
    · intro x hxAN hx
      by_cases hxA : x ∈ A
      · rw [hfA x hxA]; exact h3.trans (hpD3 x hxA (fun h ↦ hx h.1))
      · have hxN : x ∈ N := hxAN.resolve_left hxA
        by_cases hc : cut x = D
        · rw [hfN x hxA, hc]
          exact h5 ⟨x, hxN, hxA, hc⟩ hx
        · have hsub : D ⊆ cut x := by
            intro y hy
            refine ⟨hy.2, ?_⟩
            by_contra hxy
            exact hx (hD'.2 y hy.1 x hxAN (not_lt.1 hxy))
          obtain ⟨y, hy, hyD⟩ := exists_mem_diff_of_ne hsub (Ne.symm hc)
          exact h3.trans ((hpD3 y hy.1 hyD).trans ((hlo x y hy).trans (hnew x hxN hxA).1))

/-- The Galvin embedding theorem: every `Cls α β` order embeds into every nontrivial rich
order (the universality of Galvin's types `η_{αβ}`, Laver 3.3/3.4). -/
theorem galvin_embed (hα : ℵ₀ ≤ α) (hβ : ℵ₀ ≤ β) (hS : Rich α β S) [Nontrivial S]
    (M : Type u) [LinearOrder M] (hM : Cls α β M) : Emb M S := by
  classical
  obtain ⟨Sn, hSn, hSc⟩ := hM.1
  obtain ⟨s0, s1, hs⟩ := exists_pair_lt S
  let A : ℕ → Set M := fun n ↦ {x | ∃ k < n, x ∈ Sn k}
  have hA0 : A 0 = ∅ := by
    ext x; simp [A]
  have hAs : ∀ n, A (n + 1) = A n ∪ Sn n := by
    intro n; ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_union, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro ⟨k, hk | rfl, hx⟩
      · exact Or.inl ⟨k, hk, hx⟩
      · exact Or.inr hx
    · rintro (⟨k, hk, hx⟩ | hx)
      · exact ⟨k, Or.inl hk, hx⟩
      · exact ⟨n, Or.inr rfl, hx⟩
  have hAmono : ∀ n m, n ≤ m → A n ⊆ A m := fun n m h x ⟨k, hk, hx⟩ ↦
    ⟨k, hk.trans_le h, hx⟩
  have hcov : ∀ x, ∃ n, x ∈ A n := by
    intro x
    have : x ∈ ⋃ n, Sn n := hSn ▸ Set.mem_univ x
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 this
    exact ⟨k + 1, k, Nat.lt_succ_self k, hk⟩
  have step : ∀ n (f : M → S), GInv (A n) f →
      ∃ f' : M → S, GInv (A (n + 1)) f' ∧ Set.EqOn f f' (A n) := by
    intro n f hf
    rw [hAs]
    exact galvin_step hα hβ hS hM.2.1 hM.2.2 (A n) (Sn n) (hSc n) f hf
  have base : GInv (A 0) (fun _ ↦ s0) := by
    rw [hA0]
    refine ⟨fun x hx ↦ absurd hx (Set.notMem_empty x), fun D hD ↦ ⟨s0, s1, hs, ?_, ?_⟩⟩
    · intro x hx; exact absurd (hD.1 hx) (Set.notMem_empty x)
    · intro x hx; exact absurd hx (Set.notMem_empty x)
  choose F hF1 hF2 using step
  let seq : (n : ℕ) → {f : M → S // GInv (A n) f} := fun n ↦
    Nat.rec ⟨fun _ ↦ s0, base⟩ (fun n q ↦ ⟨F n q.val q.property, hF1 n q.val q.property⟩) n
  have hseq : ∀ n, Set.EqOn (seq n).val (seq (n + 1)).val (A n) := fun n ↦ hF2 n _ _
  have hseq' : ∀ n m, n ≤ m → Set.EqOn (seq n).val (seq m).val (A n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro x hx
      exact (ih hx).trans (hseq m (hAmono n m hnm hx))
  choose N hN using hcov
  refine Emb.ofStrictMono (fun x ↦ (seq (N x)).val x) ?_
  intro x y hxy
  have hx' := hseq' (N x) (max (N x) (N y)) (le_max_left _ _) (hN x)
  have hy' := hseq' (N y) (max (N x) (N y)) (le_max_right _ _) (hN y)
  simp only [hx', hy']
  exact (seq (max (N x) (N y))).property.1 (hAmono _ _ (le_max_left _ _) (hN x))
    (hAmono _ _ (le_max_right _ _) (hN y)) hxy

end

end PaperLib.Order.Laver
