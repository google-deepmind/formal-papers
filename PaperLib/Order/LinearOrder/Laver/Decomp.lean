/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import PaperLib.Order.LinearOrder.Laver.HClass
public import PaperLib.Order.LinearOrder.Laver.Condense
public import PaperLib.Order.LinearOrder.Laver.Codes.Defs
public import PaperLib.Order.WellQuasiOrder.BetterQuasiOrder.Basic

/-!
# Laver's decomposition theorem

Laver's Theorem 4.5: if `Q` is well-quasi-ordered and `Φ` is a `Q`-labelled linear order in
`Cls α β` (σ-scattered, omitting `α*` and `β`, with `α, β` regular uncountable), then `Φ` is a
sum, indexed by a member of the hierarchy `HCls α β`, of members of Laver's class `𝒦(Q)`
(`InK`).

The proof is by well-quasi-order induction on the set of labels of `Φ` (`wqo_set_induction`)
combined with a condensation argument, where a set is good if it decomposes as an
`HCls α β`-indexed sum of members of `𝒦(Q)`. If there is more than one condensation class, the
order `J` of classes is dense and lies in `Cls α β`, and:

* `J` is `Rich α β`; otherwise `exists_shuf_of_not_rich` and the shuffle clause of `HCls`
  would merge two distinct classes;
* every label of `Φ` is dominated in every open interval of classes; otherwise the induction
  hypothesis applies;
* by Galvin's embedding theorem (`galvin_embed`), every `Cls α β` order labelled from the
  labels of `Φ` embeds into `Φ`, so `Φ ∈ 𝒦(Q)` by `realizes_universal`.

## Main declarations

- `PaperLib.Order.Laver.decomp`: Laver's Theorem 4.5.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
-/

public section

universe u v w

namespace PaperLib.Order.Laver

open BQO Cardinal QLO

section Cond

variable {L : Type u} [LinearOrder L] (Good : Set L → Prop) (hG : GoodSys Good)

/-- The class of a point. -/
private def mkC (x : L) : Classes Good hG := Quotient.mk (crelSetoid Good hG) x

private theorem mkC_out (c : Classes Good hG) : mkC Good hG (Quotient.out c) = c :=
  Quotient.out_eq c

private theorem mkC_eq_iff {x y : L} : mkC Good hG x = mkC Good hG y ↔ CRel Good x y :=
  ⟨Quotient.exact, fun h ↦ Quotient.sound (s := crelSetoid Good hG) h⟩

omit [LinearOrder L] in
private theorem crel_mono' [LinearOrder L] {x y a b : L} (h : CRel Good x y)
    (ha : a ∈ Set.uIcc x y) (hb : b ∈ Set.uIcc x y) : CRel Good a b :=
  fun K hK hc ↦ h K (hK.trans (Set.uIcc_subset_uIcc ha hb)) hc

private theorem mkC_le {x y : L} (h : x ≤ y) : mkC Good hG x ≤ mkC Good hG y := by
  rw [Classes.le_iff_out]
  have hax : CRel Good (Quotient.out (mkC Good hG x)) x :=
    (mkC_eq_iff Good hG).1 (mkC_out Good hG _)
  have hby : CRel Good (Quotient.out (mkC Good hG y)) y :=
    (mkC_eq_iff Good hG).1 (mkC_out Good hG _)
  by_contra hlt
  push Not at hlt
  have heq := crel_equivalence Good hG
  have hxy : CRel Good x y := by
    rcases le_or_gt x (Quotient.out (mkC Good hG y)) with hxb | hbx
    · have hxb' : CRel Good x (Quotient.out (mkC Good hG y)) :=
        crel_mono' Good hax Set.right_mem_uIcc (Set.mem_uIcc.2 (Or.inr ⟨hxb, hlt.le⟩))
      exact heq.trans hxb' hby
    · have hbx' : CRel Good (Quotient.out (mkC Good hG y)) x :=
        crel_mono' Good hby Set.left_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hbx.le, h⟩))
      exact heq.trans (heq.symm hbx') hby
  rw [(mkC_eq_iff Good hG).2 hxy] at hlt
  exact lt_irrefl _ hlt

private theorem lt_of_mkC_lt {x y : L} (h : mkC Good hG x < mkC Good hG y) : x < y := by
  by_contra hle
  push Not at hle
  exact absurd h (not_lt.2 (mkC_le Good hG hle))

private theorem mkC_eq_of_between {a b z : L} {c : Classes Good hG} (ha : mkC Good hG a = c)
    (hb : mkC Good hG b = c) (haz : a ≤ z) (hzb : z ≤ b) : mkC Good hG z = c :=
  le_antisymm (hb ▸ mkC_le Good hG hzb) (ha ▸ mkC_le Good hG haz)

end Cond

section Aux

variable {Q : Type w} [Preorder Q] {α β : Cardinal.{u}}

/-- `Φ` is (labelled-isomorphic to) an `HCls α β`-indexed sum of members of `𝒦(Q)`. -/
private def HDec (α β : Cardinal.{u}) (Φ : QLO.{u} Q) : Prop :=
  ∃ (S : LinOrd.{u}) (X : S → QLO.{u} Q), HCls α β S ∧ (∀ s, InK (X s)) ∧
    QLO.LIso Φ (QLO.sum S X)

private theorem hdec_of_liso {Φ Ψ : QLO.{u} Q} (h : QLO.LIso Φ Ψ) (hΨ : HDec α β Ψ) :
    HDec α β Φ := by
  obtain ⟨S, X, hS, hX, he⟩ := hΨ
  exact ⟨S, X, hS, hX, h.trans he⟩

private theorem hdec_of_subsingleton {Φ : QLO.{u} Q} (h : Subsingleton Φ.carrier) :
    HDec α β Φ :=
  ⟨LinOrd.of Φ.carrier, fun x ↦ QLO.pt (Φ.lab x), HCls.sub _ h,
    fun _ ↦ ⟨.leaf _, realizes_pt _⟩, QLO.liso_sum_pt Φ⟩

private theorem punit_subsingleton : Subsingleton (LinOrd.of PUnit.{u + 1} : LinOrd.{u}) :=
  ⟨fun a b ↦ Subsingleton.elim (α := PUnit.{u + 1}) a b⟩

private theorem hdec_of_inK {Φ : QLO.{u} Q} (h : InK Φ) : HDec α β Φ :=
  ⟨LinOrd.of PUnit.{u + 1}, fun _ ↦ Φ, HCls.sub _ punit_subsingleton, fun _ ↦ h,
    (QLO.sum_subsingleton (I := PUnit.{u + 1}) PUnit.unit (fun _ ↦ Φ)).symm⟩

private theorem hcls_of_unit {S : Type u} [LinearOrder S]
    (h : HCls α β (LinOrd.of (Σₗ _ : S, ((LinOrd.of PUnit.{u + 1} : LinOrd.{u}) : Type u)))) :
    HCls α β (LinOrd.of S) := by
  refine HCls.iso (S := LinOrd.of (Σₗ _ : S, ((LinOrd.of PUnit.{u + 1} : LinOrd.{u}) : Type u)))
    (S' := LinOrd.of S) (StrictMono.orderIsoOfSurjective (fun z ↦ (ofLex z).1) ?_ ?_) h
  · rintro ⟨i, a⟩ ⟨j, b⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact h
    · exact (h.ne (Subsingleton.elim (α := PUnit.{u + 1}) _ _)).elim
  · intro s
    exact ⟨toLex ⟨s, PUnit.unit⟩, rfl⟩

private theorem hdec_sum (W : Type u) [LinearOrder W] (hW : HCls α β (LinOrd.of W))
    (Ψ : W → QLO.{u} Q) (hΨ : ∀ w, HDec α β (Ψ w)) : HDec α β (QLO.sum W Ψ) := by
  choose S X hS hX he using hΨ
  refine ⟨LinOrd.of (Σₗ w, S w), fun z ↦ X (ofLex z).1 (ofLex z).2,
    HCls.sigma (S := LinOrd.of W) hW S hS, fun z ↦ hX _ _, ?_⟩
  exact (QLO.sum_congr_liso he).trans (QLO.sum_assoc (J := fun w ↦ S w) X).symm

private theorem hcls_fin (hβ : ℵ₀ ≤ β) (n : ℕ) : HCls α β (LinOrd.of (ULift.{u} (Fin n))) := by
  refine hcls_of_unit (HCls.wellOrder _ ?_ _ (fun _ ↦ HCls.sub _ punit_subsingleton))
  exact (not_emb_ord_of_mk_lt _ ((mk_lt_aleph0 _).trans_le hβ)).1

omit [Preorder Q] in
private theorem add_empty_liso' (A : QLO.{u} Q) : QLO.LIso (QLO.add A QLO.empty) A := by
  refine QLO.LIso.symm ⟨StrictMono.orderIsoOfSurjective
    (fun a ↦ (toLex (Sum.inl a) : (QLO.add A QLO.empty).carrier))
    (fun a b h ↦ Sum.Lex.inl_lt_inl_iff.2 h) ?_, fun _ ↦ rfl⟩
  rintro (a | x)
  · exact ⟨a, rfl⟩
  · exact PEmpty.elim x

private theorem hdec_add (hβ : ℵ₀ ≤ β) {A B : QLO.{u} Q} (hA : HDec α β A) (hB : HDec α β B) :
    HDec α β (QLO.add A B) := by
  have e : QLO.LIso (QLO.add A B) (QLO.lsum [A, B]) :=
    QLO.LIso.add (QLO.LIso.refl A) (add_empty_liso' B).symm
  refine hdec_of_liso (e.trans (QLO.sum_ulift_fin_liso [A, B]).symm)
    (hdec_sum _ (hcls_fin hβ _) _ ?_)
  rintro ⟨⟨_ | _ | n, hn⟩⟩
  · exact hA
  · exact hB
  · simp at hn

/-- The good sets of the condensation in Laver's proof of Thm 4.5. -/
private def GoodD (α β : Cardinal.{u}) (Φ : QLO.{u} Q) (K : Set Φ.carrier) : Prop :=
  HDec α β (Φ.restrict K)

private theorem goodSys_goodD (hβ : ℵ₀ ≤ β) (Φ : QLO.{u} Q) (hΦ : Cls α β Φ.carrier) :
    GoodSys (GoodD α β Φ) where
  empty := hdec_of_subsingleton ⟨fun x ↦ x.property.elim⟩
  single x := hdec_of_subsingleton ⟨fun a b ↦ Subtype.ext (a.property.trans b.property.symm)⟩
  union K₁ K₂ h₁ h₂ hK := hdec_of_liso (QLO.restrict_union hK) (hdec_add hβ h₁ h₂)
  wsum W _ _ P hne hG hord := by
    refine hdec_of_liso (QLO.restrict_iUnion_blocks Φ P hord) (hdec_sum W ?_ _ hG)
    refine hcls_of_unit (HCls.wellOrder W ?_ _ (fun _ ↦ HCls.sub _ punit_subsingleton))
    rintro ⟨e⟩
    apply hΦ.2.2
    choose x hx using hne
    exact ⟨e.trans (OrderEmbedding.ofStrictMono x
      (fun w w' h ↦ hord w w' h _ (hx w) _ (hx w')))⟩
  rsum W _ _ P hne hG hord := by
    refine hdec_of_liso (QLO.restrict_iUnion_blocks Φ P hord) (hdec_sum W ?_ _ hG)
    refine hcls_of_unit (HCls.revWellOrder W ?_ _ (fun _ ↦ HCls.sub _ punit_subsingleton))
    rintro ⟨e⟩
    apply hΦ.2.1
    choose x hx using hne
    exact ⟨e.trans (OrderEmbedding.ofStrictMono x
      (fun w w' h ↦ hord w w' h _ (hx w) _ (hx w')))⟩

/-- The inductive step of Laver's Thm 4.5 (one label set `R`, wqo induction hypothesis `IH`). -/
private theorem hdec_step (hα : α.IsRegular) (hβ : β.IsRegular) (hα₀ : ℵ₀ < α) (hβ₀ : ℵ₀ < β)
    (R : Set Q)
    (IH : ∀ r ∈ R, ∀ Ψ : QLO.{u} Q, Cls α β Ψ.carrier → Set.range Ψ.lab ⊆ {q ∈ R | ¬ r ≤ q} →
      HDec α β Ψ)
    (Φ : QLO.{u} Q) (hΦ : Cls α β Φ.carrier) (hR : Set.range Φ.lab ⊆ R) : HDec α β Φ := by
  classical
  have hG : GoodSys (GoodD α β Φ) := goodSys_goodD hβ₀.le Φ hΦ
  by_cases hsub : Subsingleton (Classes (GoodD α β Φ) hG)
  · exact hdec_of_liso (QLO.liso_restrict_univ Φ).symm
      (good_univ_of_subsingleton (GoodD α β Φ) hG hsub)
  rw [not_subsingleton_iff_nontrivial] at hsub
  apply hdec_of_inK
  have hJ : Cls α β (Classes (GoodD α β Φ) hG) := Cls.of_emb (emb_classes _ hG) hΦ
  -- Claim (ii): every label of `Φ` is dominated in every open interval of classes.
  have claim2 : ∀ q ∈ Set.range Φ.lab, ∀ c₁ c₂ : Classes (GoodD α β Φ) hG, c₁ < c₂ →
      ∃ z : Φ.carrier, c₁ < mkC _ hG z ∧ mkC _ hG z < c₂ ∧ q ≤ Φ.lab z := by
    intro q hq c₁ c₂ h12
    by_contra hno
    push Not at hno
    obtain ⟨d₁, h1, h1'⟩ := exists_between h12
    obtain ⟨d₂, h2, h2'⟩ := exists_between h1'
    have hd : (Quotient.out d₁ : Φ.carrier) ≤ Quotient.out d₂ :=
      le_of_lt ((Classes.lt_iff_out _).1 h2)
    have hcrel : CRel (GoodD α β Φ) (Quotient.out d₁) (Quotient.out d₂) := by
      intro K hK _
      rw [Set.uIcc_of_le hd] at hK
      refine IH q (hR hq) (Φ.restrict K) (Cls.of_emb ⟨OrderEmbedding.subtype _⟩ hΦ) ?_
      rintro _ ⟨y, rfl⟩
      refine ⟨hR ⟨y.val, rfl⟩, hno y.val ?_ ?_⟩
      · have h3 := mkC_le _ hG (hK y.property).1
        rw [mkC_out] at h3
        exact h1.trans_le h3
      · have h3 := mkC_le _ hG (hK y.property).2
        rw [mkC_out] at h3
        exact h3.trans_lt h2'
    have := (mkC_eq_iff _ hG).2 hcrel
    rw [mkC_out, mkC_out] at this
    exact h2.ne this
  -- Claim (i): the class order is rich.
  have claim1 : Rich α β (Classes (GoodD α β Φ) hG) := by
    by_contra hnr
    obtain ⟨x', y', hxy, γ, δ, hγ, hδ, hne, hsh⟩ := exists_shuf_of_not_rich hα hβ hα₀ hβ₀ _ hJ hnr
    obtain ⟨c₁, hx1, h1y⟩ := exists_between hxy
    obtain ⟨c₂, h12, h2y⟩ := exists_between h1y
    have hd : (Quotient.out c₁ : Φ.carrier) ≤ Quotient.out c₂ :=
      le_of_lt ((Classes.lt_iff_out _).1 h12)
    have hcrel : CRel (GoodD α β Φ) (Quotient.out c₁) (Quotient.out c₂) := by
      intro K hK hKc
      rw [Set.uIcc_of_le hd] at hK
      let C : Set (Classes (GoodD α β Φ) hG) := mkC _ hG '' K
      let P : C → Set Φ.carrier := fun c ↦ {y | y ∈ K ∧ mkC _ hG y = c.val}
      have hKU : K = ⋃ c, P c := by
        ext y
        simp only [Set.mem_iUnion]
        constructor
        · intro hy
          exact ⟨⟨_, y, hy, rfl⟩, hy, rfl⟩
        · rintro ⟨c, hy, -⟩
          exact hy
      have hord : ∀ c c' : C, c < c' → ∀ y ∈ P c, ∀ y' ∈ P c', y < y' := by
        intro c c' hcc' y hy y' hy'
        apply lt_of_mkC_lt _ hG
        rw [hy.2, hy'.2]
        exact hcc'
      have hPgood : ∀ c, GoodD α β Φ (P c) := by
        intro c
        refine good_of_crel _ hG _ ⟨fun a ha b hb z hz ↦ ⟨hKc.out ha.1 hb.1 hz,
          mkC_eq_of_between _ hG ha.2 hb.2 hz.1 hz.2⟩⟩ ?_
        intro a ha b hb
        exact (mkC_eq_iff _ hG).1 (ha.2.trans hb.2.symm)
      have hmem : ∀ c : C, x' < c.val ∧ c.val < y' := by
        rintro ⟨_, y, hy, rfl⟩
        have h3 := mkC_le _ hG (hK hy).1
        have h4 := mkC_le _ hG (hK hy).2
        rw [mkC_out] at h3 h4
        exact ⟨hx1.trans_le h3, h4.trans_lt h2y⟩
      have hCemb : Emb C (Set.Ioo x' y') :=
        Emb.ofStrictMono (fun c ↦ (⟨c.val, hmem c⟩ : Set.Ioo x' y')) (fun _ _ h ↦ h)
      have hCh : HCls α β (LinOrd.of C) :=
        hcls_of_unit (HCls.shuf γ δ hγ hδ hne (LinOrd.of C) (hsh.of_emb hCemb) _
          (fun _ ↦ HCls.sub _ punit_subsingleton))
      have e : QLO.LIso (Φ.restrict K) (Φ.restrict (⋃ c, P c)) := by
        rw [← hKU]
        exact QLO.LIso.refl _
      exact hdec_of_liso (e.trans (QLO.restrict_iUnion_blocks Φ P hord)) (hdec_sum C hCh _ hPgood)
    have := (mkC_eq_iff _ hG).2 hcrel
    rw [mkC_out, mkC_out] at this
    exact h12.ne this
  -- Universality: every `Cls α β` order labelled from the range of `Φ` embeds into `Φ`.
  refine ⟨_, realizes_universal Φ hα₀ hβ₀ hΦ (fun N hN hNl ↦ ?_)⟩
  have hN2 := Cls.prodLex_fin hα hβ hN 2
  obtain ⟨f⟩ := galvin_embed hα₀.le hβ₀.le claim1 _ hN2
  have hf : ∀ m, f (toLex (m, ⟨0⟩)) < f (toLex (m, ⟨1⟩)) := fun m ↦
    f.strictMono (Prod.Lex.right _ (show (0 : Fin 2) < 1 by decide))
  choose z hz1 hz2 hz3 using fun m ↦ claim2 (N.lab m) (hNl m) _ _ (hf m)
  have hz : StrictMono z := by
    intro m m' hmm'
    have h1 : f (toLex (m, ⟨1⟩)) < f (toLex (m', ⟨0⟩)) := f.strictMono (Prod.Lex.left _ _ hmm')
    exact lt_of_mkC_lt _ hG ((hz2 m).trans (h1.trans (hz1 m')))
  exact ⟨OrderEmbedding.ofStrictMono z hz, hz3⟩

end Aux


/-- Laver Thm 4.5 (decomposition into an `HCls`-indexed sum of members of `𝒦(Q)`). -/
theorem decomp {Q : Type w} [Preorder Q] (hQ : WellQuasiOrdered (α := Q) (· ≤ ·))
    {α β : Cardinal.{u}} (hα : α.IsRegular) (hβ : β.IsRegular) (hα₀ : ℵ₀ < α) (hβ₀ : ℵ₀ < β)
    (Φ : QLO.{u} Q) (hΦ : Cls α β Φ.carrier) :
    ∃ (S : LinOrd.{u}) (X : S → QLO.{u} Q), HCls α β S ∧ (∀ s, InK (X s)) ∧
      QLO.LIso Φ (QLO.sum S X) := by
  refine wqo_set_induction hQ (fun R ↦ ∀ Ψ : QLO.{u} Q, Cls α β Ψ.carrier →
    Set.range Ψ.lab ⊆ R → HDec α β Ψ) (fun R IH ↦ ?_) Set.univ Φ hΦ (Set.subset_univ _)
  exact fun Ψ hΨ hR ↦ hdec_step hα hβ hα₀ hβ₀ R IH Ψ hΨ hR

end PaperLib.Order.Laver
