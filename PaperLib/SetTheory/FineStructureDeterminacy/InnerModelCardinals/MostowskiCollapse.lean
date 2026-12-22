module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# Internal Mostowski Collapse, Gödel Pairing, and Cardinal Regularity in ZF/ZFC Models

Internal Mostowski well-order collapse, Hartogs-based successor specification, Gödel pairing,
covering injections, and regularity of successor cardinals (under standard Lean axioms) inside
arbitrary transitive `ZF` and `ZFC` model classes `M : ZFClass.{u}` (with specialized wrappers for
transitive inner models `M.IsInnerModelZFC`):

1. **Internal Mostowski collapse**: every internal well-ordered set `(B, R)` in `M` is
   order-isomorphic in `M` to a unique von Neumann ordinal `ξ.toZFSet ∈ M`
   (`PaperLib.ZFClass.IsZFModel.exists_ord_relIso`), and every subset `Y ∈ M` of `α.toZFSet`
   collapses under `∈` to some `τ ≤ α` (`PaperLib.ZFClass.IsZFModel.exists_ord_relIso_eps`).
2. **Cardinal injections, successor specification, and limit cardinals**: restriction and product
   combinators for internal injections (`PaperLib.ZFClass.IsZFModel.zfInj_restrict`,
   `PaperLib.ZFClass.IsZFModel.zfProdInj_of_injs`), absence of smaller ordinal injections from an
   `M`-cardinal (`PaperLib.ZFClass.IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal`),
   cardinal bijection (`PaperLib.ZFClass.IsZFModel.exists_isInnerModelCardinal_bij`), cardinal
   successor specification (`PaperLib.ZFClass.IsZFModel.innerModelOrdSucc_spec`), injections below
   cardinal successors (`PaperLib.ZFClass.IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc`),
   and limit-ordinality of infinite `M`-cardinals
   (`PaperLib.ZFClass.IsZFModel.isSuccLimit_of_isInnerModelCardinal`).
3. **Gödel pairing, covering injections, and regularity of successor cardinals**: every infinite
   `M`-cardinal admits an internal pairing injection `κ × κ ↪ κ`
   (`PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self`), fibered covers yield internal
   injections under Choice (`PaperLib.ZFClass.IsZFCModel.exists_isZFInjection_of_cov`), and every
   successor cardinal `(μ^+)^M` of an infinite `M`-cardinal `μ` (in particular `(ω^+)^M`) is regular
   in `M` (`PaperLib.ZFClass.IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc`).

## Main results

* `PaperLib.ZFClass.IsZFModel.exists_ord_relIso`,
  `PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso`
* `PaperLib.ZFClass.IsZFModel.exists_ord_relIso_eps`,
  `PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso_eps`
* `PaperLib.ZFClass.IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal`,
  `PaperLib.ZFClass.IsInnerModelZFC.not_exists_isZFInjection_of_isInnerModelCardinal`
* `PaperLib.ZFClass.IsZFModel.exists_isInnerModelCardinal_bij`,
  `PaperLib.ZFClass.IsInnerModelZFC.exists_isInnerModelCardinal_bij`
* `PaperLib.ZFClass.IsZFModel.zfInj_restrict`, `PaperLib.ZFClass.IsZFModel.zfProdInj_of_injs`
* `PaperLib.ZFClass.IsZFModel.innerModelOrdSucc_spec`
* `PaperLib.ZFClass.IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc`,
  `PaperLib.ZFClass.IsInnerModelZFC.exists_isZFInjection_of_lt_innerModelOrdSucc`
* `PaperLib.ZFClass.IsZFModel.isSuccLimit_of_isInnerModelCardinal`,
  `PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal`
* `PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self`
* `PaperLib.ZFClass.IsZFCModel.exists_isZFInjection_of_cov`
* `PaperLib.ZFClass.IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc`
* `PaperLib.ZFClass.IsZFModel.omega0_lt_innerModelOrdSucc_omega0`,
  `PaperLib.ZFClass.IsZFModel.isInnerModelCardinal_innerModelOrdSucc_omega0`,
  `PaperLib.ZFClass.IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc_omega0`

## References

* K. J. Devlin, *Constructibility*, Perspectives in Mathematical Logic, Springer-Verlag, Berlin,
  1984, DOI `10.1007/978-3-662-21723-8`.
* K. Gödel, *The Consistency of the Continuum Hypothesis*, Annals of Mathematics Studies, no. 3,
  Princeton University Press, Princeton, NJ, 1940, DOI `10.1515/9781400881635`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 2003, DOI `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* K. Kunen, *Set Theory: An Introduction to Independence Proofs*, Studies in Logic and the
  Foundations of Mathematics, vol. 102, North-Holland, Amsterdam, 1980,
  DOI `10.1016/s0049-237x(08)x7037-5`, ISBN `978-0-444-85401-8`.
-/

public section

universe u

open Order Ordinal ZFClass
open scoped Cardinal

namespace PaperLib.ZFClass

section InternalHelpers

private lemma isZFModel_omega0_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel) :
    Ordinal.omega0.toZFSet ∈ M :=
  ZFSet.omega_eq_toZFSet_omega0 ▸ hM.isRudimentaryClosed.omega_mem

private lemma isZFModel_toZFSet_mem_of_le {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M) (hβα : β ≤ α) : β.toZFSet ∈ M := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact hα
  · exact hM.isTransitiveClass.mem_of_mem hα (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)

private lemma isZFModel_add_one_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} (hα : α.toZFSet ∈ M) : (α + 1).toZFSet ∈ M := by
  rw [Ordinal.toZFSet_add_one]
  exact hM.isRudimentaryClosed.insert_mem hα hα

private lemma isZFModel_dom_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B f : ZFSet.{u}} (hfM : f ∈ M) (hf : ZFSet.IsFunc A B f) : A ∈ M := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  have hEq : A = f.sUnion.sUnion.sep (fun a ↦ ∃ b : M, ZFSet.pair a b.val ∈ f) := by
    ext a
    rw [ZFSet.mem_sep]
    exact ⟨fun ha ↦ let ⟨b, hab, _⟩ := hf.2 a ha
        ⟨ZFSet.mem_sUnion.mpr ⟨{a}, ZFSet.mem_sUnion.mpr ⟨_, hab, ZFSet.mem_insert _ _⟩,
            ZFSet.mem_singleton.mpr rfl⟩,
          ⟨b, ZFSet.pair_right_mem htr (htr.mem_of_mem hfM hab)⟩, hab⟩,
      fun ⟨_, _, hab⟩ ↦ (ZFSet.pair_mem_prod.mp (hf.1 hab)).1⟩
  rw [hEq]
  exact (IsClassDefinable.congr (fun xs ↦ by simp only [Matrix.cons_val_zero,
    Matrix.cons_val_one]) <|
    IsClassDefinable.ex (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 1 0)).sep_mem
    htr hM.satisfiesComprehension (hrud.sUnion_mem (hrud.sUnion_mem hfM))

private lemma isZFModel_zfComp_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B C f g : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M)
    (hfM : f ∈ M) (hgM : g ∈ M) (hf : f ⊆ A.prod B) : ZFSet.zfComp A C f g ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦ let h1' := ZFSet.pair_mem_prod.mp (hf h1)
      ⟨⟨a, htr.mem_of_mem hAM h1'.1⟩, ⟨b, htr.mem_of_mem hBM h1'.2⟩,
        ⟨c, ZFSet.pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1, h2⟩,
      fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.val, b.val, c.val, hp, h1, h2⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      (((isClassDefinable_isPair htr).relabel ![2, 0, 3]).and
      ((isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 2 1).and
        (isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 1 0)))))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hCM)

private lemma isZFModel_zfInv_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M) : ZFSet.zfInv B A f ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨b, a, hp, h1⟩ ↦ ⟨⟨b, ZFSet.pair_left_mem htr (hp ▸ (xs 0).property)⟩,
      ⟨a, ZFSet.pair_right_mem htr (hp ▸ (xs 0).property)⟩, hp, h1⟩,
      fun ⟨b, a, hp, h1⟩ ↦ ⟨b.val, a.val, hp, h1⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
      (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1)))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hBM hAM)

private lemma isZFModel_zfId_mem_and_bij {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A : ZFSet.{u}} (hAM : A ∈ M) : ∃ idA ∈ M, ZFSet.IsZFBijection A A idA := by
  let htr := hM.isTransitiveClass
  let idA := (A.prod A).sep (fun p ↦ ∃ u ∈ A, p = ZFSet.pair u u)
  have hidM : idA ∈ M := (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, htr.mem_of_mem hAM hu⟩, hu, hp⟩,
      fun ⟨u, hu, hp⟩ ↦ ⟨u.val, hu, hp⟩⟩) <|
    IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨A, hAM⟩).and
      ((isClassDefinable_isPair htr).relabel ![0, 0, 1]))).sep_mem htr
      hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hAM)
  refine ⟨idA, hidM, ⟨ZFSet.sep_subset, fun x hx ↦
    ⟨x, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hx⟩, x, hx, rfl⟩, fun _ hy ↦
      let ⟨h1, h2⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp hy).2.choose_spec.2
      h2.trans h1.symm⟩⟩,
    fun _ _ _ _ _ h1 h2 ↦
      let ⟨e1, ey1⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp h1).2.choose_spec.2
      let ⟨e2, ey2⟩ := ZFSet.pair_injective (ZFSet.mem_sep.mp h2).2.choose_spec.2
      e1.trans (ey1.symm.trans (ey2.trans e2.symm)),
    fun y hy ↦ ⟨y, hy, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hy, hy⟩, y, hy, rfl⟩⟩⟩

private lemma isOrdinal_sUnion {A : ZFSet.{u}} (h : ∀ z ∈ A, z.IsOrdinal) :
    A.sUnion.IsOrdinal := by
  rw [ZFSet.isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨fun u hu v hvu ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨α, hαA, huα⟩ := ZFSet.mem_sUnion.mp hu
    exact ZFSet.mem_sUnion.mpr ⟨α, hαA, (h α hαA).isTransitive.mem_trans hvu huα⟩
  · obtain ⟨α, hαA, huα⟩ := ZFSet.mem_sUnion.mp hu
    exact ((h α hαA).mem huα).isTransitive

private lemma mem_omega0_succ {u : ZFSet.{u}} (hu : u ∈ Ordinal.omega0.toZFSet) :
    insert u u ∈ Ordinal.omega0.toZFSet :=
  let ⟨_, hn, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hu
  let ⟨k, hk⟩ := Ordinal.lt_omega0.mp hn
  hEq ▸ hk ▸ (Ordinal.toZFSet_add_one _).symm ▸
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.lt_omega0.mpr ⟨k + 1, by push_cast; rfl⟩)

private lemma insert_self_inj_of_isOrdinal {u₁ u₂ : ZFSet.{u}} (h₁ : u₁.IsOrdinal)
    (h₂ : u₂.IsOrdinal) (h : insert u₁ u₁ = insert u₂ u₂) : u₁ = u₂ := by
  rw [← h₁.toZFSet_rank_eq, ← h₂.toZFSet_rank_eq, ← Ordinal.toZFSet_add_one,
    ← Ordinal.toZFSet_add_one] at h
  rw [← h₁.toZFSet_rank_eq, ← h₂.toZFSet_rank_eq]
  exact congrArg Ordinal.toZFSet (Order.succ_injective
    (by simpa [Order.succ_eq_add_one] using Ordinal.toZFSet_injective h))

private lemma omega0_le_of_isZFBijection {α θ : Ordinal.{u}} {e : ZFSet.{u}}
    (hω : Ordinal.omega0 ≤ α) (he : ZFSet.IsZFBijection θ.toZFSet α.toZFSet e) :
    Ordinal.omega0 ≤ θ := by
  by_contra! hlt; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
  exact (by simp [Cardinal.natCast_lt_aleph0] : (n : Ordinal.{u}).toZFSet.card < ℵ₀).not_ge <|
    (by simpa using Ordinal.card_le_card hω : ℵ₀ ≤ α.toZFSet.card).trans_eq
      (ZFSet.card_eq_of_isZFBijection he).symm

end InternalHelpers

section MostowskiAndCardinals

/-- Internal Mostowski collapse: every well-order `(B, R)` inside a transitive $\mathrm{ZF}$ model
`M` is order-isomorphic in `M` to a unique von Neumann ordinal `ξ.toZFSet ∈ M`. -/
theorem IsZFModel.exists_ord_relIso {M : ZFClass.{u}} (hM : M.IsZFModel)
    {B R : ZFSet.{u}} (hBM : B ∈ M) (hRM : R ∈ M)
    (hwo : IsWellOrder B (fun x y : B ↦ ZFSet.pair x.val y.val ∈ R)) :
    ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R := by
  let htr := hM.isTransitiveClass; let hcomp := hM.satisfiesComprehension
  let hrud := hM.isRudimentaryClosed
  let r : B → B → Prop := fun x y ↦ ZFSet.pair x.val y.val ∈ R
  have : IsWellOrder B r := hwo
  have htrR : ∀ {x y z : B}, r x y → r y z → r x z := fun h1 h2 ↦ trans_of r h1 h2
  have htriR : ∀ x y : B, r x y ∨ x = y ∨ r y x := trichotomous_of r
  let seg : ZFSet.{u} → ZFSet.{u} := fun b ↦ B.sep (fun x ↦ ZFSet.pair x b ∈ R)
  have hsegM : ∀ b ∈ M, seg b ∈ M := fun b hbM ↦
    ((isClassDefinable_pairMem_const htr ⟨R, hRM⟩ 1 0).fix ⟨b, hbM⟩).sep_mem htr hcomp hBM
  have hrestrict : ∀ {g : ZFSet.{u}} {η ζ : Ordinal.{u}} {b a : ZFSet.{u}},
      b ∈ B → a ∈ seg b → ζ < η → ZFSet.IsZFOrdRelIso g η.toZFSet (seg b) R →
      ZFSet.pair ζ.toZFSet a ∈ g →
      ZFSet.IsZFOrdRelIso (g.sep (fun p ↦ ∃ u ∈ ζ.toZFSet, ∃ v ∈ seg a, p = ZFSet.pair u v))
        ζ.toZFSet (seg a) R := by
    intro g η ζ b a hbB haSeg hζη hg hζa
    have hζm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη
    have hltη : ∀ {u}, u ∈ ζ.toZFSet → u ∈ η.toZFSet := fun hu ↦
      (ZFSet.isOrdinal_toZFSet η).isTransitive.mem_trans hu hζm
    have hsegSub : ∀ {v}, v ∈ seg a → v ∈ seg b := fun hv ↦ ZFSet.mem_sep.mpr
      ⟨(ZFSet.mem_sep.mp hv).1, htrR (x := ⟨_, (ZFSet.mem_sep.mp hv).1⟩)
        (y := ⟨a, (ZFSet.mem_sep.mp haSeg).1⟩) (z := ⟨b, hbB⟩)
        (ZFSet.mem_sep.mp hv).2 (ZFSet.mem_sep.mp haSeg).2⟩
    refine ⟨ZFSet.isOrdinal_toZFSet ζ,
      ⟨fun p hp ↦ let ⟨_, u, hu, v, hv, hpeq⟩ := ZFSet.mem_sep.mp hp
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩, fun u hu ↦
        let ⟨v, huv, hvuniq⟩ := hg.2.1.2 u (hltη hu)
        let hvSeg := (ZFSet.pair_mem_prod.mp (hg.2.1.1 huv)).2
        ⟨v, ZFSet.mem_sep.mpr ⟨huv, u, hu, v, ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hvSeg).1,
          (hg.2.2.2 u (hltη hu) ζ.toZFSet hζm v hvSeg a haSeg huv hζa).mp hu⟩, rfl⟩,
          fun w hw ↦ hvuniq w (ZFSet.mem_sep.mp hw).1⟩⟩,
      fun v hv ↦ let ⟨u, huη, huv⟩ := hg.2.2.1 v (hsegSub hv)
        let huζ := (hg.2.2.2 u huη ζ.toZFSet hζm v (hsegSub hv) a haSeg huv hζa).mpr
          (ZFSet.mem_sep.mp hv).2
        ⟨u, huζ, ZFSet.mem_sep.mpr ⟨huv, u, huζ, v, hv, rfl⟩⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ hg.2.2.2 u₁ (hltη hu₁) u₂ (hltη hu₂) v₁ (hsegSub hv₁)
        v₂ (hsegSub hv₂) (ZFSet.mem_sep.mp h1).1 (ZFSet.mem_sep.mp h2).1⟩
  have hstep : ∀ A ∈ M, A ⊆ B → (∀ a ∈ A, ∀ x ∈ B, ZFSet.pair x a ∈ R → x ∈ A) →
      (∀ a ∈ A, ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M,
        ZFSet.IsZFOrdRelIso f ξ.toZFSet (seg a) R) →
      ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet A R := by
    intro A hAM hAB hdown hih
    have hdefSeg : M.IsClassDefinable 2 (fun xs ↦ ∀ w : M, w.val ∈ (xs 1).val ↔
        w.val ∈ B ∧ ZFSet.pair w.val (xs 0).val ∈ R) :=
      IsClassDefinable.congr (fun xs ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
        ((IsClassDefinable.of_mem_const 0 ⟨B, hBM⟩).and
          (isClassDefinable_pairMem_const htr ⟨R, hRM⟩ 0 1)))
    have hdefP : M.IsClassDefinable 2 (fun xs ↦ ∃ s ξ f : M,
        (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val (xs 0).val ∈ R) ∧
        ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧ (xs 1).val = ZFSet.pair ξ.val (xs 0).val) :=
      IsClassDefinable.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex ((hdefSeg.relabel ![3, 2]).and
        (((((isClassDefinable_isZFOrdRelIso htr).relabel ![1, 2, 3, 0]).fix ⟨R, hRM⟩).relabel
          ![0, 1, 2]).and ((isClassDefinable_isPair htr).relabel ![1, 3, 4])))))
    have hsegEq : ∀ a s : M, (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val a.val ∈ R) ↔
        s.val = seg a.val := fun a s ↦ ⟨fun h ↦ ZFSet.ext fun w ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hw ↦ (h ⟨w, htr.mem_of_mem s.property hw⟩).mp hw,
        fun hw ↦ (h ⟨w, htr.mem_of_mem hBM hw.1⟩).mpr hw⟩, fun h w ↦ by simp [h, seg]⟩
    have huniq : ∀ a : M, a.val ∈ A → ∃! p : M, ∃ s ξ f : M,
        (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val a.val ∈ R) ∧
        ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧ p.val = ZFSet.pair ξ.val a.val := fun a ha ↦ by
      obtain ⟨ξ, hξM, g, hgM, hg⟩ := hih a.val ha
      refine ⟨⟨_, hrud.pair_mem hξM a.property⟩,
        ⟨⟨_, hsegM a.val a.property⟩, ⟨_, hξM⟩, ⟨g, hgM⟩, (hsegEq a _).mpr rfl, hg, rfl⟩,
        fun p ⟨s, _, g', hs, hg', hp⟩ ↦ ?_⟩
      rw [(hsegEq a s).mp hs] at hg'; exact Subtype.ext (by dsimp only; rw [hp, (hg'.unique hg).1])
    obtain ⟨F, hFM, hF⟩ := hdefP.replacement hM.satisfiesReplacement hAM huniq
    have hFmem : ∀ x y, ZFSet.pair x y ∈ F ↔ ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ g ∈ M,
        y ∈ A ∧ x = ξ.toZFSet ∧ ZFSet.IsZFOrdRelIso g ξ.toZFSet (seg y) R := fun x y ↦ by
      rw [hF]
      refine ⟨fun ⟨_, a, haA, s, ξ, g, hs, hg, hp⟩ ↦ ?_,
        fun ⟨ξ, hξM, g, hgM, hyA, hx, hg⟩ ↦
          ⟨hx ▸ hrud.pair_mem hξM (htr.mem_of_mem hAM hyA), ⟨y, htr.mem_of_mem hAM hyA⟩, hyA,
            ⟨_, hsegM y (htr.mem_of_mem hAM hyA)⟩, ⟨_, hξM⟩, ⟨g, hgM⟩,
            (hsegEq _ _).mpr rfl, hg, by simp [hx]⟩⟩
      obtain ⟨hxEq, hyEq⟩ := ZFSet.pair_injective hp; have hξEq := hg.1.toZFSet_rank_eq
      rw [(hsegEq a s).mp hs, ← hξEq] at hg
      exact ⟨ξ.val.rank, hξEq.symm ▸ ξ.property, g.val, g.property, hyEq ▸ haA, hxEq.trans
          hξEq.symm, hyEq ▸ hg⟩
    have hfwd : ∀ a ∈ A, ∀ b ∈ A, ∀ ξ η : Ordinal.{u}, ∀ fa fb : ZFSet.{u},
        ZFSet.IsZFOrdRelIso fa ξ.toZFSet (seg a) R →
        ZFSet.IsZFOrdRelIso fb η.toZFSet (seg b) R → ZFSet.pair a b ∈ R → ξ < η :=
      fun a haA b hbA _ _ _ _ hia hib hab ↦ by
        have haSeg : a ∈ seg b := ZFSet.mem_sep.mpr ⟨hAB haA, hab⟩
        obtain ⟨x, hxη, hxa⟩ := hib.2.2.1 a haSeg
        obtain ⟨ζ, hζη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hxη
        exact (Ordinal.toZFSet_injective
          (hia.unique (hrestrict (hAB hbA) haSeg hζη hib hxa)).1) ▸ hζη
    have hmon : ∀ a ∈ A, ∀ b ∈ A, ∀ ξ η : Ordinal.{u}, ∀ fa fb : ZFSet.{u},
        ZFSet.IsZFOrdRelIso fa ξ.toZFSet (seg a) R →
        ZFSet.IsZFOrdRelIso fb η.toZFSet (seg b) R → (ZFSet.pair a b ∈ R ↔ ξ < η) :=
      fun a haA b hbA ξ η fa fb hia hib ↦ ⟨hfwd a haA b hbA ξ η fa fb hia hib, fun hlt ↦ by
        rcases htriR ⟨a, hAB haA⟩ ⟨b, hAB hbA⟩ with hab | heq | hba
        · exact hab
        · have habEq : a = b := congrArg Subtype.val heq
          subst habEq
          exact (lt_irrefl ξ (Ordinal.toZFSet_injective (hia.unique hib).1 ▸ hlt)).elim
        · exact (lt_asymm hlt (hfwd b hbA a haA η ξ fb fa hib hia hba)).elim⟩
    have hdownOrd : ∀ ξ η : Ordinal.{u}, η < ξ → (∃ y, ZFSet.pair ξ.toZFSet y ∈ F) →
        ∃ z, ZFSet.pair η.toZFSet z ∈ F := fun ξ η hηξ ⟨y, hyF⟩ ↦ by
      obtain ⟨ξ', _, g, _, hyA, hξEq, hg⟩ := (hFmem _ _).mp hyF
      obtain rfl : ξ' = ξ := Ordinal.toZFSet_injective hξEq.symm
      obtain ⟨z, hηz, _⟩ := hg.2.1.2 η.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ)
      have hzSeg := (ZFSet.pair_mem_prod.mp (hg.2.1.1 hηz)).2
      have hzA := hdown y hyA z (ZFSet.mem_sep.mp hzSeg).1 (ZFSet.mem_sep.mp hzSeg).2
      obtain ⟨ζ, hζM, fz, hfzM, hfz⟩ := hih z hzA
      have hEq : ζ = η :=
        Ordinal.toZFSet_injective (hfz.unique (hrestrict (hAB hyA) hzSeg hηξ hg hηz)).1
      exact ⟨z, (hFmem _ _).mpr ⟨η, hEq ▸ hζM, fz, hfzM, hzA, rfl, hEq ▸ hfz⟩⟩
    have hexOut : {α : Ordinal.{u} | ¬ ∃ y, ZFSet.pair α.toZFSet y ∈ F}.Nonempty :=
      ⟨F.rank, fun ⟨_, hy⟩ ↦ by
        have hlt := ((ZFSet.rank_lt_of_mem (ZFSet.mem_singleton.mpr rfl)).trans
          (ZFSet.rank_lt_of_mem (ZFSet.mem_insert_iff.mpr (Or.inl rfl)))).trans
          (ZFSet.rank_lt_of_mem hy)
        simp at hlt⟩
    let δ : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) _ hexOut
    have hδNot : ¬ ∃ y, ZFSet.pair δ.toZFSet y ∈ F := WellFounded.min_mem _ _ hexOut
    have hδMem : ∀ α : Ordinal.{u}, (∃ y, ZFSet.pair α.toZFSet y ∈ F) ↔ α < δ := fun α ↦
      ⟨fun h ↦ lt_of_not_ge fun hge ↦
        (eq_or_lt_of_le hge).elim (fun e ↦ hδNot (e ▸ h)) fun hlt ↦ hδNot (hdownOrd α δ hlt h),
       fun h ↦ by_contra fun hnot ↦ WellFounded.not_lt_min _ _ hnot h⟩
    have hIso : ZFSet.IsZFOrdRelIso F δ.toZFSet A R := by
      refine ⟨ZFSet.isOrdinal_toZFSet δ,
        ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩, fun y hy ↦ ?_, fun _ _ _ _ y₁ _ y₂ _ h1 h2 ↦ ?_⟩
      · obtain ⟨_, a, haA, s, ξ, g, hs, hg, rfl⟩ := (hF p).mp hp
        have hξEq := hg.1.toZFSet_rank_eq
        rw [(hsegEq a s).mp hs, ← hξEq] at hg
        exact ZFSet.pair_mem_prod.mpr ⟨hξEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((hδMem _).mp ⟨a.val,
              (hFmem _ _).mpr ⟨_, hξEq.symm ▸ ξ.property, g.val, g.property, haA, rfl, hg⟩⟩),
          haA⟩
      · obtain ⟨α, hαδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨y, hyF⟩ := (hδMem α).mpr hαδ
        refine ⟨y, hyF, fun y₂ hy₂F ↦ ?_⟩
        obtain ⟨ξ₁, _, f₁, _, hy₁, hx₁, hi₁⟩ := (hFmem _ _).mp hyF
        obtain ⟨ξ₂, _, f₂, _, hy₂, hx₂, hi₂⟩ := (hFmem _ _).mp hy₂F
        obtain rfl : ξ₁ = ξ₂ := Ordinal.toZFSet_injective (hx₁.symm.trans hx₂)
        rcases htriR ⟨y₂, hAB hy₂⟩ ⟨y, hAB hy₁⟩ with hlt | heq | hgt
        · exact ((lt_irrefl ξ₁) ((hmon y₂ hy₂ y hy₁ ξ₁ ξ₁ f₂ f₁ hi₂ hi₁).mp hlt)).elim
        · exact congrArg Subtype.val heq
        · exact ((lt_irrefl ξ₁) ((hmon y hy₁ y₂ hy₂ ξ₁ ξ₁ f₁ f₂ hi₁ hi₂).mp hgt)).elim
      · obtain ⟨ξ, hξM, g, hgM, hg⟩ := hih y hy
        have hmem : ZFSet.pair ξ.toZFSet y ∈ F := (hFmem _ _).mpr ⟨ξ, hξM, g, hgM, hy, rfl, hg⟩
        exact ⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hδMem ξ).mp ⟨y, hmem⟩), hmem⟩
      · obtain ⟨ξ₁, _, f₁, _, hy₁, hx₁', hi₁⟩ := (hFmem _ _).mp h1
        obtain ⟨ξ₂, _, f₂, _, hy₂, hx₂', hi₂⟩ := (hFmem _ _).mp h2
        rw [hx₁', hx₂', Ordinal.toZFSet_mem_toZFSet_iff]
        exact (hmon y₁ hy₁ y₂ hy₂ ξ₁ ξ₂ f₁ f₂ hi₁ hi₂).symm
    exact ⟨δ, isZFModel_dom_mem hM hFM hIso.2.1, F, hFM, hIso⟩
  exact hstep B hBM (fun _ h ↦ h) (fun _ _ _ hx _ ↦ hx) fun a ha ↦
    hwo.wf.induction (⟨a, ha⟩ : B) fun x ih ↦
      hstep (seg x.val) (hsegM x.val (htr.mem_of_mem hBM x.property)) (fun _ h ↦
          (ZFSet.mem_sep.mp h).1)
        (fun y hy z hz hzy ↦ ZFSet.mem_sep.mpr ⟨hz, htrR (x := ⟨z, hz⟩)
          (y := ⟨y, (ZFSet.mem_sep.mp hy).1⟩) (z := x) hzy (ZFSet.mem_sep.mp hy).2⟩)
        (fun y hy ↦ ih ⟨y, (ZFSet.mem_sep.mp hy).1⟩ (ZFSet.mem_sep.mp hy).2)

/-- Internal Mostowski collapse: every well-order `(B, R)` inside a $\mathrm{ZFC}$ inner model `M`
is order-isomorphic in `M` to a unique von Neumann ordinal `ξ.toZFSet`. -/
theorem IsInnerModelZFC.exists_ord_relIso {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {B R : ZFSet.{u}} (hBM : B ∈ M) (hRM : R ∈ M)
    (hwo : IsWellOrder B (fun x y : B ↦ ZFSet.pair x.val y.val ∈ R)) :
    ∃ ξ : Ordinal.{u}, ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R :=
  let ⟨ξ, _, f, hfM, hf⟩ := IsZFModel.exists_ord_relIso hM.isInnerModel.isZFModel hBM hRM hwo
  ⟨ξ, f, hfM, hf⟩

/-- Every subset `Y ⊆ α.toZFSet` belonging to a transitive $\mathrm{ZF}$ model `M` collapses in `M`
under membership to a von Neumann ordinal `τ.toZFSet ∈ M` with `τ ≤ α`. -/
theorem IsZFModel.exists_ord_relIso_eps {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} {Y : ZFSet.{u}} (hYM : Y ∈ M) (hY : Y ⊆ α.toZFSet) :
    ∃ τ ≤ α, τ.toZFSet ∈ M ∧ ∃ k ∈ M, ZFSet.IsZFOrdRelIso k τ.toZFSet Y
      ((Y.prod Y).sep (fun p ↦ ∃ u ∈ Y, ∃ v ∈ Y, p = ZFSet.pair u v ∧ u ∈ v)) := by
  let htr := hM.isTransitiveClass
  let E := (Y.prod Y).sep (fun p ↦ ∃ u ∈ Y, ∃ v ∈ Y, p = ZFSet.pair u v ∧ u ∈ v)
  have hEM : E ∈ M := (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨u, hu, v, hv, hp, huv⟩ ↦ ⟨⟨u, htr.mem_of_mem hYM hu⟩, hu,
      ⟨v, htr.mem_of_mem hYM hv⟩, hv, hp, huv⟩, fun ⟨u, hu, v, hv, hp, huv⟩ ↦
        ⟨u.val, hu, v.val, hv, hp, huv⟩⟩) <|
    IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨Y, hYM⟩).and
      (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨Y, hYM⟩).and
        (((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
          (IsClassDefinable.of_mem 1 0)))))).sep_mem htr
      hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hYM hYM)
  have hEmem : ∀ x y, x ∈ Y → y ∈ Y → (ZFSet.pair x y ∈ E ↔ x ∈ y) := fun x y hx hy ↦ by
    simp only [E, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    exact ⟨fun ⟨_, _, _, _, _, hp, huv⟩ ↦ let ⟨h1, h2⟩ := ZFSet.pair_injective hp; h1 ▸ h2 ▸ huv,
      fun h ↦ ⟨⟨hx, hy⟩, x, hx, y, hy, rfl, h⟩⟩
  have hwo : IsWellOrder Y (fun x y : Y ↦ ZFSet.pair x.val y.val ∈ E) := by
    have hlt : ∀ x y : Y, ZFSet.pair x.val y.val ∈ E ↔ x.val.rank < y.val.rank := fun x y ↦ by
      rw [hEmem _ _ x.property y.property, ← Ordinal.toZFSet_mem_toZFSet_iff,
        ((ZFSet.isOrdinal_toZFSet α).mem (hY x.property)).toZFSet_rank_eq,
        ((ZFSet.isOrdinal_toZFSet α).mem (hY y.property)).toZFSet_rank_eq]
    exact @IsWellOrder.mk _ _ ⟨fun x y hxy hyx ↦ Subtype.ext <| by
      rw [← ((ZFSet.isOrdinal_toZFSet α).mem (hY x.property)).toZFSet_rank_eq,
        ← ((ZFSet.isOrdinal_toZFSet α).mem (hY y.property)).toZFSet_rank_eq, le_antisymm
        (not_lt.mp fun h ↦ hyx ((hlt y x).mpr h)) (not_lt.mp fun h ↦ hxy ((hlt x y).mpr h))]⟩
      (Subrelation.wf (r := InvImage (· < ·) (fun x : Y ↦ x.val.rank))
        (fun h ↦ (hlt _ _).mp h) (InvImage.wf _ wellFounded_lt))
  obtain ⟨τ, hτM, k, hkM, hk⟩ := IsZFModel.exists_ord_relIso hM hYM hEM hwo
  have hle : ∀ β < τ, ∀ y, ZFSet.pair β.toZFSet y ∈ k → β ≤ y.rank := fun β ↦ by
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβτ y hβy; refine le_of_forall_lt fun γ hγβ ↦ ?_
      obtain ⟨z, hγz, _⟩ := hk.2.1.2 γ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβτ))
      have hzY := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hγz)).2
      have hyY := (ZFSet.pair_mem_prod.mp (hk.2.1.1 hβy)).2
      exact (ih γ hγβ (hγβ.trans hβτ) z hγz).trans_lt <| ZFSet.rank_lt_of_mem <|
        (hEmem _ _ hzY hyY).mp <| (hk.2.2.2 _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans hβτ))
          _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβτ) z hzY y hyY hγz hβy).mp
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hγβ)
  refine ⟨τ, le_of_forall_lt fun β hβτ ↦ ?_, hτM, k, hkM, hk⟩
  obtain ⟨y, hβy, _⟩ := hk.2.1.2 β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβτ)
  exact (hle β hβτ y hβy).trans_lt
    (by simpa using ZFSet.rank_lt_of_mem (hY (ZFSet.pair_mem_prod.mp (hk.2.1.1 hβy)).2))

/-- Every subset `Y ∈ M` of a von Neumann ordinal `α.toZFSet` collapses in `M` under the
membership relation to a von Neumann ordinal `τ.toZFSet` with `τ ≤ α`. -/
theorem IsInnerModelZFC.exists_ord_relIso_eps {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    {α : Ordinal.{u}} {Y : ZFSet.{u}} (hYM : Y ∈ M) (hY : Y ⊆ α.toZFSet) :
    ∃ τ ≤ α, ∃ k ∈ M, ZFSet.IsZFOrdRelIso k τ.toZFSet Y
      ((Y.prod Y).sep (fun p ↦ ∃ u ∈ Y, ∃ v ∈ Y, p = ZFSet.pair u v ∧ u ∈ v)) :=
  let ⟨τ, hτα, _, k, hkM, hk⟩ :=
    IsZFModel.exists_ord_relIso_eps hM.isInnerModel.isZFModel hYM hY
  ⟨τ, hτα, k, hkM, hk⟩

/-- No `M`-cardinal `κ` admits a set-theoretic injection inside a transitive $\mathrm{ZF}$ model
`M` into a strictly smaller ordinal `α < κ`. -/
theorem IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ α : Ordinal.{u}} (hκ : M.IsInnerModelCardinal κ) (hα : α < κ) :
    ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet α.toZFSet f := by
  rintro ⟨f, hfM, hf⟩; let htr := hM.isTransitiveClass
  have hκM := hκ.1; have hαM := isZFModel_toZFSet_mem_of_le hM hκM hα.le
  let Y := α.toZFSet.sep (fun y ↦ ∃ x ∈ κ.toZFSet, ZFSet.pair x y ∈ f)
  have hYM : Y ∈ M := (IsClassDefinable.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨x, hx, hp⟩ ↦ ⟨⟨x, htr.mem_of_mem hκM hx⟩, hx, hp⟩,
      fun ⟨x, hx, hp⟩ ↦ ⟨x.val, hx, hp⟩⟩) <|
    IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨_, hκM⟩).and
      (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1))).sep_mem htr
      hM.satisfiesComprehension hαM
  obtain ⟨τ, hτα, hτM, k, hkM, hk⟩ :=
    IsZFModel.exists_ord_relIso_eps hM hYM (fun _ h ↦ (ZFSet.mem_sep.mp h).1)
  have hfBij : ZFSet.IsZFBijection κ.toZFSet Y f :=
    ⟨⟨fun p hp ↦ let ⟨a, ha, b, hb, hpeq⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_sep.mpr ⟨hb, a, ha, hpeq ▸ hp⟩⟩, hf.1.2⟩,
      hf.2, fun y hy ↦ let ⟨_, x, hx, hxy⟩ := ZFSet.mem_sep.mp hy; ⟨x, hx, hxy⟩⟩
  exact hκ.2 τ (hτα.trans_lt hα) ⟨ZFSet.zfComp τ.toZFSet κ.toZFSet k (ZFSet.zfInv Y κ.toZFSet f),
    isZFModel_zfComp_mem hM hτM hYM hκM hkM (isZFModel_zfInv_mem hM hκM hYM hfM) hk.2.1.1,
    ZFSet.zfComp_isZFBijection hk.isZFBijection (ZFSet.zfInv_isZFBijection hfBij)⟩

/-- No `M`-cardinal `κ` admits a set-theoretic injection inside `M` into a strictly smaller ordinal
`α < κ`. -/
theorem IsInnerModelZFC.not_exists_isZFInjection_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {κ α : Ordinal.{u}} (hκ : M.IsInnerModelCardinal κ) (hα : α < κ) :
    ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet α.toZFSet f :=
  IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal hM.isInnerModel.isZFModel hκ hα

/-- Every ordinal `γ` in a transitive $\mathrm{ZF}$ model `M` (`γ.toZFSet ∈ M`) is bijective
inside `M` with some `M`-cardinal `θ ≤ γ`. -/
theorem IsZFModel.exists_isInnerModelCardinal_bij {M : ZFClass.{u}} (hM : M.IsZFModel)
    {γ : Ordinal.{u}} (hγM : γ.toZFSet ∈ M) :
    ∃ θ ≤ γ, M.IsInnerModelCardinal θ ∧
      ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e := by
  obtain ⟨idγ, hidM, hidBij⟩ := isZFModel_zfId_mem_and_bij hM hγM
  let S : Set Ordinal.{u} :=
    {θ : Ordinal.{u} | ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e}
  have hidMem : γ ∈ S := ⟨idγ, hidM, hidBij⟩
  let θ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hidMem⟩
  obtain ⟨e, heM, he⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hidMem⟩
  have hθγ : θ ≤ γ := not_lt.mp fun h ↦ WellFounded.not_lt_min _ S hidMem h
  have hθM := isZFModel_toZFSet_mem_of_le hM hγM hθγ
  exact ⟨θ, hθγ, ⟨hθM, fun η hηθ ⟨g, hgM, hg⟩ ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
      ⟨ZFSet.zfComp η.toZFSet γ.toZFSet g e,
        isZFModel_zfComp_mem hM (isZFModel_toZFSet_mem_of_le hM hθM hηθ.le) hθM hγM hgM heM hg.1.1,
        ZFSet.zfComp_isZFBijection hg he⟩ hηθ⟩, e, heM, he⟩

/-- Every ordinal `γ` is bijective inside `M` with some `M`-cardinal `θ ≤ γ`. -/
theorem IsInnerModelZFC.exists_isInnerModelCardinal_bij {M : ZFClass.{u}} (hM : M.IsInnerModelZFC)
    (γ : Ordinal.{u}) : ∃ θ ≤ γ, M.IsInnerModelCardinal θ ∧
      ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e :=
  IsZFModel.exists_isInnerModelCardinal_bij hM.isInnerModel.isZFModel
    (hM.isInnerModel.toZFSet_mem γ)

/-- Restriction of an internal injection `f : A' ↪ B` in `M` to a subset `A ⊆ A'` in `M`. -/
theorem IsZFModel.zfInj_restrict {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A A' B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M)
    (hsub : A ⊆ A') (hf : ZFSet.IsZFInjection A' B f) :
    ∃ g ∈ M, ZFSet.IsZFInjection A B g :=
  ⟨(A.prod B).sep (· ∈ f),
    (IsClassDefinable.of_mem_const 0 ⟨f, hfM⟩).sep_mem hM.isTransitiveClass
      hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hBM),
    ⟨ZFSet.sep_subset, fun a ha ↦ let ⟨b, hab, hu⟩ := hf.1.2 a (hsub ha)
      ⟨b, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.pair_mem_prod.mp (hf.1.1 hab)).2⟩,
        hab⟩, fun b' hb' ↦ hu b' (ZFSet.mem_sep.mp hb').2⟩⟩,
    fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦
      hf.2 a₁ (hsub ha₁) a₂ (hsub ha₂) b (ZFSet.mem_sep.mp h1).2 (ZFSet.mem_sep.mp h2).2⟩

/-- Given internal injections `f₁ : A ↪ C`, `f₂ : B ↪ C`, and a pairing injection `π : C × C ↪ C`
in `M`, constructs an internal injection `A × B ↪ C` in `M`. -/
theorem IsZFModel.zfProdInj_of_injs {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B C : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hCM : C ∈ M)
    {f₁ f₂ π : ZFSet.{u}} (hf₁M : f₁ ∈ M) (hf₂M : f₂ ∈ M) (hπM : π ∈ M)
    (hf₁ : ZFSet.IsZFInjection A C f₁) (hf₂ : ZFSet.IsZFInjection B C f₂)
    (hπ : ZFSet.IsZFInjection (C.prod C) C π) :
    ∃ ψ ∈ M, ZFSet.IsZFInjection (A.prod B) C ψ := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let ψ := ((A.prod B).prod C).sep fun p ↦ ∃ x y a b w q1 q2 : M,
    q1.val = ZFSet.pair x.val y.val ∧ q2.val = ZFSet.pair a.val b.val ∧
    ZFSet.pair x.val a.val ∈ f₁ ∧ ZFSet.pair y.val b.val ∈ f₂ ∧
    ZFSet.pair q2.val w.val ∈ π ∧ p = ZFSet.pair q1.val w.val
  have hψM : ψ ∈ M := (IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex <|
      ((isClassDefinable_isPair htr).relabel ![6, 5, 1]).and <|
      ((isClassDefinable_isPair htr).relabel ![4, 3, 0]).and <|
      (isClassDefinable_pairMem_const htr ⟨f₁, hf₁M⟩ 6 4).and <|
      (isClassDefinable_pairMem_const htr ⟨f₂, hf₂M⟩ 5 3).and <|
      (isClassDefinable_pairMem_const htr ⟨π, hπM⟩ 0 2).and <|
      (isClassDefinable_isPair htr).relabel ![1, 2, 7]))))))).sep_mem htr
    hM.satisfiesComprehension (hrud.prod_mem (hrud.prod_mem hAM hBM) hCM)
  refine ⟨ψ, hψM, ⟨ZFSet.sep_subset, fun q hq ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hq
    obtain ⟨a, hxa, _⟩ := hf₁.1.2 x hx; obtain ⟨b, hyb, _⟩ := hf₂.1.2 y hy
    have haC := (ZFSet.pair_mem_prod.mp (hf₁.1.1 hxa)).2
    have hbC := (ZFSet.pair_mem_prod.mp (hf₂.1.1 hyb)).2
    obtain ⟨w, habw, _⟩ := hπ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨haC, hbC⟩)
    have hwC := (ZFSet.pair_mem_prod.mp (hπ.1.1 habw)).2
    have hxM := htr.mem_of_mem hAM hx; have hyM := htr.mem_of_mem hBM hy
    have haM := htr.mem_of_mem hCM haC; have hbM := htr.mem_of_mem hCM hbC
    refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hq, hwC⟩,
      ⟨x, hxM⟩, ⟨y, hyM⟩, ⟨a, haM⟩, ⟨b, hbM⟩, ⟨w, htr.mem_of_mem hCM hwC⟩,
      ⟨_, hrud.pair_mem hxM hyM⟩, ⟨_, hrud.pair_mem haM hbM⟩,
      rfl, rfl, hxa, hyb, habw, rfl⟩, fun w' hw' ↦ ?_⟩
    obtain ⟨_, _, _, a', b', _, _, _, hq1, hq2, hxa', hyb', hqw', hp⟩ := ZFSet.mem_sep.mp hw'
    obtain ⟨eq1, ew⟩ := ZFSet.pair_injective hp
    obtain ⟨ex, ey⟩ := ZFSet.pair_injective (eq1.trans hq1)
    have haEq := (hf₁.1.2 x hx).unique (ex ▸ hxa') hxa
    have hbEq := (hf₂.1.2 y hy).unique (ey ▸ hyb') hyb
    rw [hq2, haEq, hbEq] at hqw'
    exact ew.trans ((hπ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨haC, hbC⟩)).unique hqw' habw)
  · obtain ⟨_, x₁, y₁, a₁, b₁, _, _, _, hq1₁, hq2₁, h1x, h1y, hπ₁, hp₁⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂, y₂, a₂, b₂, _, _, _, hq1₂, hq2₂, h2x, h2y, hπ₂, hp₂⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨eq₁, ew₁⟩ := ZFSet.pair_injective hp₁
    obtain ⟨eq₂, ew₂⟩ := ZFSet.pair_injective hp₂
    obtain ⟨ea, eb⟩ := ZFSet.pair_injective (hq2₁.symm.trans <|
      (hπ.2 _ (hq2₁ ▸ ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hf₁.1.1 h1x)).2,
          (ZFSet.pair_mem_prod.mp (hf₂.1.1 h1y)).2⟩) _
        (hq2₂ ▸ ZFSet.pair_mem_prod.mpr ⟨(ZFSet.pair_mem_prod.mp (hf₁.1.1 h2x)).2,
          (ZFSet.pair_mem_prod.mp (hf₂.1.1 h2y)).2⟩) _ hπ₁
        (ew₁.symm.trans ew₂ ▸ hπ₂)).trans hq2₂)
    have hxEq := hf₁.2 _ (ZFSet.pair_mem_prod.mp (hf₁.1.1 h1x)).1 _
      (ZFSet.pair_mem_prod.mp (hf₁.1.1 h2x)).1 _ h1x (ea ▸ h2x)
    have hyEq := hf₂.2 _ (ZFSet.pair_mem_prod.mp (hf₂.1.1 h1y)).1 _
      (ZFSet.pair_mem_prod.mp (hf₂.1.1 h2y)).1 _ h1y (eb ▸ h2y)
    rw [eq₁, eq₂, hq1₁, hq1₂, hxEq, hyEq]

private lemma isZFModel_exists_hartogs_ord {M : ZFClass.{u}} (hM : M.IsZFModel)
    {S : ZFSet.{u}} (hSM : S ∈ M) :
    ∃ η : Ordinal.{u}, η.toZFSet ∈ M ∧ ¬ ∃ f ∈ M, ZFSet.IsZFInjection η.toZFSet S f := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let hcomp := hM.satisfiesComprehension
  let W := (S.powerset.sep (· ∈ M)).prod ((S.prod S).powerset.sep (· ∈ M))
  have hWM : W ∈ M := hrud.prod_mem (hM.satisfiesPowerset S hSM)
    (hM.satisfiesPowerset (S.prod S) (hrud.prod_mem hSM hSM))
  let HartogsRel : M → M → Prop := fun w ξ ↦
    (∃ A R f : M, w.val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val A.val R.val) ∨
    ((¬ ∃ A R f η : M, w.val = ZFSet.pair A.val R.val ∧
        ZFSet.IsZFOrdRelIso f.val η.val A.val R.val) ∧
      ξ.val = ∅)
  have hdIso := isClassDefinable_isZFOrdRelIso htr
  have hdPair := isClassDefinable_isPair htr
  have hdHas : M.IsClassDefinable 1 (fun xs ↦ ∃ A R f η : M,
      (xs 0).val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val η.val A.val R.val) :=
    IsClassDefinable.congr (fun _ ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      ((hdPair.relabel ![3, 2, 4]).and (hdIso.relabel ![1, 0, 3, 2])))))
  have hdH : M.IsClassDefinable 2 (fun xs ↦ HartogsRel (xs 0) (xs 1)) :=
    IsClassDefinable.congr (fun _ ↦ by
      simp only [HartogsRel, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]) <|
    (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      ((hdPair.relabel ![2, 1, 3]).and (hdIso.relabel ![0, 4, 2, 1]))))).or
      ((hdHas.relabel ![0]).not.and (IsClassDefinable.of_const_eq 1 ⟨∅, hrud.empty_mem⟩))
  have huniq : ∀ w : M, w.val ∈ W → ∃! ξ : M, HartogsRel w ξ := fun w _ ↦ by
    by_cases h : ∃ A R f η : M, w.val = ZFSet.pair A.val R.val ∧
        ZFSet.IsZFOrdRelIso f.val η.val A.val R.val
    · obtain ⟨A, R, f, η, hw, hiso⟩ := h
      refine ⟨η, .inl ⟨A, R, f, hw, hiso⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A', R', f', hw', hiso'⟩ | ⟨hno, _⟩
      · obtain ⟨hA, hR⟩ := ZFSet.pair_injective (hw.symm.trans hw')
        rw [← hA, ← hR] at hiso'; exact Subtype.ext (hiso'.unique hiso).1
      · exact (hno ⟨A, R, f, η, hw, hiso⟩).elim
    · refine ⟨⟨∅, hrud.empty_mem⟩, .inr ⟨h, rfl⟩, fun ξ hξ ↦ ?_⟩
      rcases hξ with ⟨A, R, f, hw, hiso⟩ | ⟨_, h0⟩
      · exact (h ⟨A, R, f, ξ, hw, hiso⟩).elim
      · exact Subtype.ext h0
  obtain ⟨H, hHM, hH⟩ := hdH.replacement hM.satisfiesReplacement hWM huniq
  have hHord : ∀ z ∈ H, z.IsOrdinal := fun z hz ↦ by
    obtain ⟨_, _, _, hrel⟩ := (hH z).mp hz
    rcases hrel with ⟨_, _, _, _, hiso⟩ | ⟨_, rfl⟩
    · exact hiso.1
    · exact Ordinal.toZFSet_zero ▸ ZFSet.isOrdinal_toZFSet 0
  let U := H.sUnion
  have hUM : U ∈ M := hrud.sUnion_mem hHM
  have hUord : U.IsOrdinal := isOrdinal_sUnion hHord
  let η : Ordinal.{u} := U.rank + 1
  have hηM : η.toZFSet ∈ M := isZFModel_add_one_toZFSet_mem hM (hUord.toZFSet_rank_eq.symm ▸ hUM)
  refine ⟨η, hηM, ?_⟩
  rintro ⟨g, hgM, hg⟩
  let A := S.sep (fun s ↦ ∃ α : M, α.val ∈ η.toZFSet ∧ ZFSet.pair α.val s ∈ g)
  have hAM : A ∈ M := (IsClassDefinable.congr (fun _ ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]) <|
    IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨_, hηM⟩).and
      (isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 0 1))).sep_mem htr hcomp hSM
  let R := (S.prod S).sep (fun p ↦ ∃ a b α β : M,
    p = ZFSet.pair a.val b.val ∧ α.val ∈ η.toZFSet ∧ β.val ∈ η.toZFSet ∧ α.val ∈ β.val ∧
    ZFSet.pair α.val a.val ∈ g ∧ ZFSet.pair β.val b.val ∈ g)
  have hRM : R ∈ M := (IsClassDefinable.congr (fun _ ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex <|
      (hdPair.relabel ![3, 2, 4]).and <| (IsClassDefinable.of_mem_const 1 ⟨_, hηM⟩).and <|
      (IsClassDefinable.of_mem_const 0 ⟨_, hηM⟩).and <| (IsClassDefinable.of_mem 1 0).and <|
      (isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 1 3).and
      (isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 0 2))))).sep_mem htr hcomp
      (hrud.prod_mem hSM hSM)
  have hgIso : ZFSet.IsZFOrdRelIso g η.toZFSet A R := by
    refine ⟨ZFSet.isOrdinal_toZFSet η, ⟨fun p hp ↦ ?_, hg.1.2⟩,
      fun _ hv ↦ let ⟨_, u, hu, huv⟩ := ZFSet.mem_sep.mp hv; ⟨u.val, hu, huv⟩,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
    · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.mem_sep.mpr
        ⟨hv, ⟨u, htr.mem_of_mem hηM hu⟩, hu, hp⟩⟩
    · rw [ZFSet.mem_sep]
      exact ⟨fun hlt ↦ ⟨ZFSet.pair_mem_prod.mpr
          ⟨(ZFSet.mem_sep.mp hv₁).1, (ZFSet.mem_sep.mp hv₂).1⟩,
          ⟨v₁, htr.mem_of_mem hAM hv₁⟩, ⟨v₂, htr.mem_of_mem hAM hv₂⟩,
          ⟨u₁, htr.mem_of_mem hηM hu₁⟩, ⟨u₂, htr.mem_of_mem hηM hu₂⟩,
          rfl, hu₁, hu₂, hlt, h1, h2⟩,
        fun ⟨_, a, b, α', β', hp, hα', hβ', hlt, ha, hb⟩ ↦ by
          obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
          exact (hg.2 α'.val hα' u₁ hu₁ a.val ha h1) ▸ (hg.2 β'.val hβ' u₂ hu₂ b.val hb h2) ▸ hlt⟩
  have hηH : η.toZFSet ∈ H := (hH η.toZFSet).mpr
    ⟨hηM, ⟨ZFSet.pair A R, hrud.pair_mem hAM hRM⟩, ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hAM⟩,
         ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr ZFSet.sep_subset, hRM⟩⟩,
      .inl ⟨⟨A, hAM⟩, ⟨R, hRM⟩, ⟨g, hgM⟩, rfl, hgIso⟩⟩
  exact ZFSet.mem_irrefl U (by
    have h := ZFSet.mem_sUnion.mpr
      ⟨η.toZFSet, hηH, Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one U.rank)⟩
    rwa [hUord.toZFSet_rank_eq] at h)

/-- Specification of the relativized cardinal successor `M.innerModelOrdSucc α`: for any
`α.toZFSet ∈ M`, it is the least inner-model cardinal of `M` strictly exceeding `α`. -/
theorem IsZFModel.innerModelOrdSucc_spec {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Ordinal.{u}} (hαM : α.toZFSet ∈ M) :
    α < M.innerModelOrdSucc α ∧ M.IsInnerModelCardinal (M.innerModelOrdSucc α) ∧
      ∀ γ, α < γ → M.IsInnerModelCardinal γ → M.innerModelOrdSucc α ≤ γ := by
  obtain ⟨η, hηM, hno⟩ := isZFModel_exists_hartogs_ord hM hαM
  obtain ⟨θ, _, hθC, e, heM, he⟩ := IsZFModel.exists_isInnerModelCardinal_bij hM hηM
  have hαθ : α < θ := by
    by_contra! hθα
    have hinv := ZFSet.zfInv_isZFBijection he
    refine hno ⟨ZFSet.zfInv η.toZFSet θ.toZFSet e, isZFModel_zfInv_mem hM hθC.1 hηM heM,
      ⟨fun p hp ↦ ?_, hinv.1.2⟩, hinv.2.1⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hinv.1.1 hp)
    obtain ⟨γ, hγθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hv
    exact ZFSet.pair_mem_prod.mpr
      ⟨hu, Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγθ.trans_le hθα)⟩
  have hne : {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ}.Nonempty := ⟨θ, hαθ, hθC⟩
  rw [innerModelOrdSucc_eq_sInf hne]
  exact ⟨(csInf_mem hne).1, (csInf_mem hne).2, fun _ h1 h2 ↦ csInf_le' ⟨h1, h2⟩⟩

/-- Every ordinal `β < (α^+)^M` injects internally inside a transitive $\mathrm{ZF}$ model `M`
into `α` when `α.toZFSet ∈ M`. -/
theorem IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α β : Ordinal.{u}} (hαM : α.toZFSet ∈ M) (hβ : β < M.innerModelOrdSucc α) :
    ∃ f ∈ M, ZFSet.IsZFInjection β.toZFSet α.toZFSet f := by
  have hspec := IsZFModel.innerModelOrdSucc_spec hM hαM
  have hβM := isZFModel_toZFSet_mem_of_le hM hspec.2.1.1 hβ.le
  obtain ⟨θ, hθβ, hθC, e, heM, he⟩ := IsZFModel.exists_isInnerModelCardinal_bij hM hβM
  have hθα : θ ≤ α := by
    by_contra! hlt
    exact hβ.not_ge ((hspec.2.2 θ hlt hθC).trans hθβ)
  have hinv := ZFSet.zfInv_isZFBijection he
  exact ⟨ZFSet.zfInv β.toZFSet θ.toZFSet e, isZFModel_zfInv_mem hM hθC.1 hβM heM,
    ⟨fun p hp ↦ let ⟨u, hu, v, hv, hpeq⟩ := ZFSet.mem_prod.mp (hinv.1.1 hp)
      let ⟨γ, hγ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hv
      hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (hγ.trans_le hθα)⟩, hinv.1.2⟩, hinv.2.1⟩

/-- Every ordinal `β < (α^+)^M` admits a set-theoretic injection inside `M` into `α`. -/
theorem IsInnerModelZFC.exists_isZFInjection_of_lt_innerModelOrdSucc {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {α β : Ordinal.{u}} (hβ : β < M.innerModelOrdSucc α) :
    ∃ f ∈ M, ZFSet.IsZFInjection β.toZFSet α.toZFSet f :=
  IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc hM.isInnerModel.isZFModel
    (hM.isInnerModel.toZFSet_mem α) hβ

/-- Every infinite `M`-cardinal inside a transitive $\mathrm{ZF}$ model `M` is a limit ordinal. -/
theorem IsZFModel.isSuccLimit_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hM : M.IsZFModel) {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ)
    (hκ : M.IsInnerModelCardinal κ) : Order.IsSuccLimit κ := by
  refine ⟨fun h0 ↦ (Ordinal.omega0_pos.trans_le hω).ne' (isMin_iff_eq_bot.mp h0), fun γ hγ ↦ ?_⟩
  have hκEq : κ = γ + 1 := by rw [← hγ.succ_eq, Order.succ_eq_add_one]
  have hωγ : Ordinal.omega0 ≤ γ := by
    by_contra! hlt; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact (Ordinal.lt_omega0.mpr ⟨n + 1, by push_cast; rfl⟩).not_ge (hκEq ▸ hω)
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have hκM := hκ.1
  have hγM := isZFModel_toZFSet_mem_of_le hM hκM (hκEq ▸ le_of_lt (lt_add_one γ))
  have hωM := isZFModel_omega0_toZFSet_mem hM
  let f := (κ.toZFSet.prod γ.toZFSet).sep (fun p ↦ p = ZFSet.pair γ.toZFSet ∅ ∨
    (∃ u : M, u.val ∈ Ordinal.omega0.toZFSet ∧ ∃ s : M, s.val = insert u.val u.val ∧
      p = ZFSet.pair u.val s.val) ∨
    (∃ u : M, u.val ∈ γ.toZFSet ∧ u.val ∉ Ordinal.omega0.toZFSet ∧ p = ZFSet.pair u.val u.val))
  have hfM : f ∈ M := (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact or_congr_left (by simp [Subtype.ext_iff])) <|
    ((IsClassDefinable.of_const_eq 0 ⟨_, hrud.pair_mem hγM hrud.empty_mem⟩).or <|
      (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨_, hωM⟩).and
        (IsClassDefinable.ex (((isClassDefinable_isInsert htr).relabel ![1, 1, 0]).and
          ((isClassDefinable_isPair htr).relabel ![1, 0, 2]))))).or <|
      IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨_, hγM⟩).and
        ((IsClassDefinable.of_mem_const 0 ⟨_, hωM⟩).not.and
          ((isClassDefinable_isPair htr).relabel ![0, 0, 1]))))).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hκM hγM)
  have h0om : (∅ : ZFSet.{u}) ∈ Ordinal.omega0.toZFSet :=
    Ordinal.toZFSet_zero ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have hom_sub : ∀ {u}, u ∈ Ordinal.omega0.toZFSet → u ∈ γ.toZFSet := fun hu ↦
    let ⟨m, hm, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
    e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (hm.trans_le hωγ)
  have hγnOm : γ.toZFSet ∉ Ordinal.omega0.toZFSet := fun h ↦
    (Ordinal.toZFSet_mem_toZFSet_iff.mp h).not_ge hωγ
  have hfMem : ∀ a b, ZFSet.pair a b ∈ f ↔ (a = γ.toZFSet ∧ b = ∅) ∨
      (a ∈ Ordinal.omega0.toZFSet ∧ b = insert a a) ∨
      (a ∈ γ.toZFSet ∧ a ∉ Ordinal.omega0.toZFSet ∧ b = a) := fun a b ↦ by
    simp only [f, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases h with h | ⟨u, hu, _, hs, h⟩ | ⟨u, hu, hno, h⟩
      · exact Or.inl (ZFSet.pair_injective h)
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h; exact Or.inr (Or.inl ⟨hu, hs⟩)
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h; exact Or.inr (Or.inr ⟨hu, hno, rfl⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨hu, rfl⟩ | ⟨hu, hno, rfl⟩
      · exact ⟨⟨hκEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one γ), hom_sub h0om⟩,
          Or.inl rfl⟩
      · have huM := htr.mem_of_mem hωM hu
        exact ⟨⟨hκEq ▸ Ordinal.toZFSet_add_one γ ▸ ZFSet.mem_insert_of_mem _ (hom_sub hu),
          hom_sub (mem_omega0_succ hu)⟩, Or.inr (Or.inl ⟨⟨a, huM⟩, hu,
          ⟨_, hrud.insert_mem huM huM⟩, rfl, rfl⟩)⟩
      · exact ⟨⟨hκEq ▸ Ordinal.toZFSet_add_one γ ▸ ZFSet.mem_insert_of_mem _ hu, hu⟩,
          Or.inr (Or.inr ⟨⟨b, htr.mem_of_mem hγM hu⟩, hu, hno, rfl⟩)⟩
  refine IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal hM hκ (hκEq ▸ lt_add_one γ)
    ⟨f, hfM, ⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun x hx ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
  · rcases (by simpa [hκEq, Ordinal.toZFSet_add_one] using hx : x = γ.toZFSet ∨ x ∈ γ.toZFSet) with
      rfl | hxγ
    · exact ⟨∅, (hfMem _ _).mpr (Or.inl ⟨rfl, rfl⟩), fun _ hy ↦
        (hfMem _ _).mp hy |>.elim (·.2) (·.elim (fun h ↦ (hγnOm h.1).elim)
          fun h ↦ (ZFSet.mem_irrefl _ h.1).elim)⟩
    · by_cases hxo : x ∈ Ordinal.omega0.toZFSet
      · exact ⟨insert x x, (hfMem _ _).mpr (Or.inr (Or.inl ⟨hxo, rfl⟩)), fun _ hy ↦
          (hfMem _ _).mp hy |>.elim (fun h ↦ (hγnOm (h.1 ▸ hxo)).elim)
            (·.elim (·.2) fun h ↦ (h.2.1 hxo).elim)⟩
      · exact ⟨x, (hfMem _ _).mpr (Or.inr (Or.inr ⟨hxγ, hxo, rfl⟩)), fun _ hy ↦
          (hfMem _ _).mp hy |>.elim (fun h ↦ (ZFSet.mem_irrefl _ (h.1 ▸ hxγ)).elim)
            (·.elim (fun h ↦ (hxo h.1).elim) (·.2.2))⟩
  · have hne0 : ∀ u : ZFSet.{u}, insert u u ≠ ∅ := fun u h ↦
      ZFSet.notMem_empty u (h ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl))
    rcases (hfMem _ _).mp h1 with ⟨rfl, rfl⟩ | ⟨hu₁, rfl⟩ | ⟨_, hno₁, rfl⟩ <;>
    rcases (hfMem _ _).mp h2 with ⟨rfl, h⟩ | ⟨hu₂, h⟩ | ⟨_, hno₂, h⟩
    · rfl
    · exact (hne0 _ h.symm).elim
    · exact (hno₂ (h ▸ h0om)).elim
    · exact (hne0 _ h).elim
    · exact insert_self_inj_of_isOrdinal ((ZFSet.isOrdinal_toZFSet _).mem hu₁)
        ((ZFSet.isOrdinal_toZFSet _).mem hu₂) h
    · exact (hno₂ (h ▸ mem_omega0_succ hu₁)).elim
    · exact (hno₁ (h.symm ▸ h0om)).elim
    · exact (hno₁ (h.symm ▸ mem_omega0_succ hu₂)).elim
    · exact h

/-- Every infinite `M`-cardinal inside a transitive inner model `M` of $\mathrm{ZFC}$ is a limit
ordinal. -/
theorem IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ)
    (hκ : M.IsInnerModelCardinal κ) : Order.IsSuccLimit κ :=
  IsZFModel.isSuccLimit_of_isInnerModelCardinal hM.isInnerModel.isZFModel hω hκ

/-- **Gödel Pairing Theorem** inside any transitive `ZF` model `M`: every infinite inner-model
cardinal `κ ≥ ω` in `M` admits an internal injection `κ × κ ↪ κ` in `M`. -/
theorem IsZFModel.exists_isZFInjection_prod_self {M : ZFClass.{u}} (hM : M.IsZFModel)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ π ∈ M, ZFSet.IsZFInjection (κ.toZFSet.prod κ.toZFSet) κ.toZFSet π := by
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    let htr := hM.isTransitiveClass
    let hrud := hM.isRudimentaryClosed
    have hκM := hκ.1
    let P := κ.toZFSet.prod κ.toZFSet
    have hPM : P ∈ M := hrud.prod_mem hκM hκM
    let mlt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop :=
      fun a₁ b₁ a₂ b₂ ↦ (a₁ ∈ a₂ ∨ a₁ ∈ b₂) ∧ (b₁ ∈ a₂ ∨ b₁ ∈ b₂)
    let glt : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop :=
      fun a₁ b₁ a₂ b₂ ↦ mlt a₁ b₁ a₂ b₂ ∨
        (¬ mlt a₁ b₁ a₂ b₂ ∧ ¬ mlt a₂ b₂ a₁ b₁ ∧ (a₁ ∈ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ b₂)))
    have hkp : M.IsClassDefinable 5 (fun xs ↦ (xs 4).val =
        ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val)
        (ZFSet.pair (xs 2).val (xs 3).val)) :=
      IsClassDefinable.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 0).property (xs 1).property⟩,
            ⟨_, hrud.pair_mem (xs 2).property (xs 3).property⟩, rfl, rfl, h⟩,
          fun ⟨_, _, h1, h2, h3⟩ ↦ by rw [h3, h1, h2]⟩) <|
      IsClassDefinable.ex (IsClassDefinable.ex (((isClassDefinable_isPair htr).relabel ![2, 3,
        1]).and
        (((isClassDefinable_isPair htr).relabel ![4, 5, 0]).and
          ((isClassDefinable_isPair htr).relabel ![1, 0, 6]))))
    let R := (P.prod P).sep (fun q ↦ ∃ a₁ b₁ a₂ b₂ : M,
      a₁.val ∈ κ.toZFSet ∧ b₁.val ∈ κ.toZFSet ∧ a₂.val ∈ κ.toZFSet ∧ b₂.val ∈ κ.toZFSet ∧
      q = ZFSet.pair (ZFSet.pair a₁.val b₁.val) (ZFSet.pair a₂.val b₂.val) ∧
      glt a₁.val b₁.val a₂.val b₂.val)
    have hRM : R ∈ M := by
      have hmlt : M.IsClassDefinable 4 (fun xs ↦ mlt (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
        ((IsClassDefinable.of_mem 0 2).or (IsClassDefinable.of_mem 0 3)).and
          ((IsClassDefinable.of_mem 1 2).or (IsClassDefinable.of_mem 1 3))
      have hglt : M.IsClassDefinable 4 (fun xs ↦ glt (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
        IsClassDefinable.congr (fun xs ↦ by simp [glt, Function.comp_apply, Subtype.ext_iff]) <|
        hmlt.or (hmlt.not.and ((hmlt.relabel ![2, 3, 0, 1]).not.and
          ((IsClassDefinable.of_mem 0 2).or
            ((IsClassDefinable.of_eq 0 2).and (IsClassDefinable.of_mem 1 3)))))
      exact (IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
        IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex <|
          (IsClassDefinable.of_mem_const 3 ⟨_, hκM⟩).and <|
          (IsClassDefinable.of_mem_const 2 ⟨_, hκM⟩).and <|
          (IsClassDefinable.of_mem_const 1 ⟨_, hκM⟩).and <|
          (IsClassDefinable.of_mem_const 0 ⟨_, hκM⟩).and <|
          (hkp.relabel ![3, 2, 1, 0, 4]).and (hglt.relabel ![3, 2, 1, 0]))))).sep_mem htr
        hM.satisfiesComprehension (hrud.prod_mem hPM hPM)
    classical
    let key : ZFSet.{u} → Ordinal.{u} ×ₗ Ordinal.{u} ×ₗ Ordinal.{u} := fun p ↦
      if h : ∃ a b, p = ZFSet.pair a b then
        toLex (max (Classical.choose h).rank (Classical.choose (Classical.choose_spec h)).rank,
          toLex ((Classical.choose h).rank, (Classical.choose (Classical.choose_spec h)).rank))
      else toLex (0, toLex (0, 0))
    have hkey : ∀ a b,
        key (ZFSet.pair a b) = toLex (max a.rank b.rank, toLex (a.rank, b.rank)) := fun a b ↦ by
      have hex : ∃ x y, ZFSet.pair a b = ZFSet.pair x y := ⟨a, b, rfl⟩
      simp only [key, hex, ↓reduceDIte]
      obtain ⟨h1, h2⟩ := ZFSet.pair_injective (Classical.choose_spec (Classical.choose_spec hex))
      rw [congrArg ZFSet.rank h1.symm, congrArg ZFSet.rank h2.symm]
    have hltκ : ∀ u v, u ∈ κ.toZFSet → v ∈ κ.toZFSet → (u ∈ v ↔ u.rank < v.rank) :=
      fun u v hu hv ↦ by
        rw [← Ordinal.toZFSet_mem_toZFSet_iff,
          ((ZFSet.isOrdinal_toZFSet κ).mem hu).toZFSet_rank_eq,
          ((ZFSet.isOrdinal_toZFSet κ).mem hv).toZFSet_rank_eq]
    have hRiff : ∀ p₁ p₂ : P, ZFSet.pair p₁.val p₂.val ∈ R ↔ key p₁.val < key p₂.val :=
        fun p₁ p₂ ↦ by
      obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := ZFSet.mem_prod.mp p₁.property
      obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ := ZFSet.mem_prod.mp p₂.property
      have hmlt_iff : ∀ x₁ y₁ x₂ y₂, x₁ ∈ κ.toZFSet → y₁ ∈ κ.toZFSet →
          x₂ ∈ κ.toZFSet → y₂ ∈ κ.toZFSet →
          (mlt x₁ y₁ x₂ y₂ ↔ max x₁.rank y₁.rank < max x₂.rank y₂.rank) :=
        fun x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ↦ by
          rw [max_lt_iff, lt_max_iff, lt_max_iff]
          simp only [mlt, hltκ _ _ hx₁ hx₂, hltκ _ _ hx₁ hy₂,
            hltκ _ _ hy₁ hx₂, hltκ _ _ hy₁ hy₂]
      have hglt_iff :
          glt a₁ b₁ a₂ b₂ ↔ key (ZFSet.pair a₁ b₁) < key (ZFSet.pair a₂ b₂) := by
        have heq : a₁ = a₂ ↔ a₁.rank = a₂.rank := ⟨congrArg ZFSet.rank, fun h ↦ by
          rw [← ((ZFSet.isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
            ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq, h]⟩
        rw [hkey, hkey, Prod.Lex.lt_iff, Prod.Lex.lt_iff]
        simp only [glt, hmlt_iff _ _ _ _ ha₁ hb₁ ha₂ hb₂,
          hmlt_iff _ _ _ _ ha₂ hb₂ ha₁ hb₁,
          hltκ _ _ ha₁ ha₂, hltκ _ _ hb₁ hb₂, heq, ofLex_toLex, not_lt]
        exact or_congr_right
          (and_assoc.symm.trans (and_congr_left fun _ ↦ and_comm.trans le_antisymm_iff.symm))
      rw [hp₁, hp₂, hglt_iff.symm]; simp only [R, ZFSet.mem_sep]
      exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, hpeq, hg⟩ ↦
        let ⟨e1, e2⟩ := ZFSet.pair_injective hpeq
        let ⟨ea1, eb1⟩ := ZFSet.pair_injective e1
        let ⟨ea2, eb2⟩ := ZFSet.pair_injective e2
        ea1 ▸ eb1 ▸ ea2 ▸ eb2 ▸ hg, fun hg ↦
        ⟨ZFSet.pair_mem_prod.mpr ⟨hp₁ ▸ p₁.property, hp₂ ▸ p₂.property⟩,
          ⟨a₁, htr.mem_of_mem hκM ha₁⟩, ⟨b₁, htr.mem_of_mem hκM hb₁⟩,
          ⟨a₂, htr.mem_of_mem hκM ha₂⟩, ⟨b₂, htr.mem_of_mem hκM hb₂⟩,
          ha₁, hb₁, ha₂, hb₂, rfl, hg⟩⟩
    have hwo : IsWellOrder P (fun p₁ p₂ : P ↦ ZFSet.pair p₁.val p₂.val ∈ R) :=
      @IsWellOrder.mk _ _ ⟨fun p₁ p₂ h1 h2 ↦ Subtype.ext <| by
        have hEq : key p₁.val = key p₂.val := le_antisymm
          (not_lt.mp fun h ↦ h2 ((hRiff p₂ p₁).mpr h))
          (not_lt.mp fun h ↦ h1 ((hRiff p₁ p₂).mpr h))
        obtain ⟨a₁, ha₁, b₁, hb₁, hp₁⟩ := ZFSet.mem_prod.mp p₁.property
        obtain ⟨a₂, ha₂, b₂, hb₂, hp₂⟩ := ZFSet.mem_prod.mp p₂.property
        rw [hp₁, hp₂, hkey, hkey] at hEq
        have haEq : a₁.rank = a₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).1) hEq
        have hbEq : b₁.rank = b₂.rank := congrArg (fun t ↦ (ofLex (ofLex t).2).2) hEq
        rw [hp₁, hp₂, ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₁).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem ha₂).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem hb₁).toZFSet_rank_eq,
          ← ((ZFSet.isOrdinal_toZFSet κ).mem hb₂).toZFSet_rank_eq, haEq, hbEq]⟩
        (Subrelation.wf (r := InvImage (· < ·) (fun p : P ↦ key p.val))
          (fun h ↦ (hRiff _ _).mp h) (InvImage.wf _ wellFounded_lt))
    obtain ⟨ξ, hξM, e, heM, he⟩ := IsZFModel.exists_ord_relIso hM hPM hRM hwo
    have hξle : ξ ≤ κ := by
      by_contra! hκξ
      obtain ⟨q, hκq, _⟩ := he.2.1.2 κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
      have hqP := (ZFSet.pair_mem_prod.mp (he.2.1.1 hκq)).2
      obtain ⟨a, ha, b, hb, hqEq⟩ := ZFSet.mem_prod.mp hqP
      let δ : Ordinal.{u} := max a.rank b.rank + 1
      have hδκ : δ < κ := (IsZFModel.isSuccLimit_of_isInnerModelCardinal hM hω hκ).succ_lt
        (max_lt (by simpa using ZFSet.rank_lt_of_mem ha) (by simpa using ZFSet.rank_lt_of_mem hb))
      have hδM := isZFModel_toZFSet_mem_of_le hM hκM hδκ.le
      have htrξ : ∀ {u}, u ∈ κ.toZFSet → u ∈ ξ.toZFSet := fun hu ↦
        (ZFSet.isOrdinal_toZFSet ξ).isTransitive.mem_trans hu
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ)
      have heDom : ∀ u ∈ κ.toZFSet, ∃ x ∈ δ.toZFSet, ∃ y ∈ δ.toZFSet,
          ZFSet.pair u (ZFSet.pair x y) ∈ e := fun u hu ↦ by
        obtain ⟨v, huv, _⟩ := he.2.1.2 u (htrξ hu)
        have hvP := (ZFSet.pair_mem_prod.mp (he.2.1.1 huv)).2
        have hltK : key v < key q := (hRiff ⟨v, hvP⟩ ⟨q, hqP⟩).mp <| (he.2.2.2 u (htrξ hu)
          κ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hκξ) v hvP q hqP huv hκq).mp hu
        obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hvP
        rw [hqEq, hkey, hkey, Prod.Lex.lt_iff] at hltK
        have hmle := hltK.elim le_of_lt fun ⟨h, _⟩ ↦ le_of_eq h
        exact ⟨x, ((ZFSet.isOrdinal_toZFSet κ).mem hx).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_left _ _).trans hmle |>.trans_lt (lt_add_one _)),
          y, ((ZFSet.isOrdinal_toZFSet κ).mem hy).toZFSet_rank_eq ▸
            Ordinal.toZFSet_mem_toZFSet_iff.mpr
              ((le_max_right _ _).trans hmle |>.trans_lt (lt_add_one _)), huv⟩
      by_cases hδom : δ < Ordinal.omega0
      · have hδf : δ.toZFSet.card < ℵ₀ := let ⟨n, e⟩ := Ordinal.lt_omega0.mp hδom
          by rw [e]; simp [Cardinal.natCast_lt_aleph0]
        have hle : κ.toZFSet.card ≤ δ.toZFSet.card * δ.toZFSet.card := by
          rw [← Cardinal.lift_le.{u + 1}, Cardinal.lift_mul, ← ZFSet.cardinalMk_coe_sort,
            ← ZFSet.cardinalMk_coe_sort]
          simpa only [Cardinal.mk_prod, Cardinal.lift_id] using Cardinal.mk_le_of_injective
            (f := fun u : κ.toZFSet ↦
              ((⟨(heDom u.val u.property).choose, (heDom u.val u.property).choose_spec.1⟩,
                ⟨(heDom u.val u.property).choose_spec.2.choose,
                  (heDom u.val u.property).choose_spec.2.choose_spec.1⟩) : δ.toZFSet × δ.toZFSet))
            fun u₁ u₂ hEq ↦ Subtype.ext <|
              he.isZFBijection.2.1 u₁.val (htrξ u₁.property) u₂.val (htrξ u₂.property)
                _ (heDom u₁.val u₁.property).choose_spec.2.choose_spec.2
                ((congrArg₂ ZFSet.pair (congrArg (fun t ↦ t.1.val) hEq)
                  (congrArg (fun t ↦ t.2.val) hEq)) ▸
                    (heDom u₂.val u₂.property).choose_spec.2.choose_spec.2)
        exact (hle.trans_lt (Cardinal.mul_lt_aleph0 hδf hδf)).not_ge
          (by simpa using Ordinal.card_le_card hω : ℵ₀ ≤ κ.toZFSet.card)
      · obtain ⟨θ, hθδ, hθC, g, hgM, hg⟩ := IsZFModel.exists_isInnerModelCardinal_bij hM hδM
        have hθM := hθC.1
        have hθom : Ordinal.omega0 ≤ θ := omega0_le_of_isZFBijection (not_lt.mp hδom) hg
        obtain ⟨πθ, hπθM, hπθ⟩ := ih θ (hθδ.trans_lt hδκ) hθom hθC
        have hginvM := isZFModel_zfInv_mem hM hθM hδM hgM
        have hginv := (ZFSet.zfInv_isZFBijection hg).isZFInjection
        obtain ⟨ψ, hψM, hψ⟩ :=
          IsZFModel.zfProdInj_of_injs hM hδM hδM hθM hginvM hginvM hπθM hginv hginv hπθ
        let e' := (κ.toZFSet.prod (δ.toZFSet.prod δ.toZFSet)).sep (· ∈ e)
        have he'M : e' ∈ M := (IsClassDefinable.of_mem_const 0 ⟨e, heM⟩).sep_mem htr
          hM.satisfiesComprehension (hrud.prod_mem hκM (hrud.prod_mem hδM hδM))
        have he'Inj : ZFSet.IsZFInjection κ.toZFSet (δ.toZFSet.prod δ.toZFSet) e' :=
          ⟨⟨ZFSet.sep_subset, fun u hu ↦ let ⟨x, hx, y, hy, huxy⟩ := heDom u hu
            ⟨ZFSet.pair x y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
              ⟨hu, ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩, huxy⟩, fun v hv ↦
              (he.2.1.2 u (htrξ hu)).unique (ZFSet.mem_sep.mp hv).2 huxy⟩⟩,
            fun u₁ hu₁ u₂ hu₂ v h1 h2 ↦ he.isZFBijection.2.1 u₁ (htrξ hu₁) u₂ (htrξ hu₂) v
              (ZFSet.mem_sep.mp h1).2 (ZFSet.mem_sep.mp h2).2⟩
        exact IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal hM hκ
          (hθδ.trans_lt hδκ) ⟨ZFSet.zfComp κ.toZFSet θ.toZFSet e' ψ,
            isZFModel_zfComp_mem hM hκM (hrud.prod_mem hδM hδM) hθM he'M hψM he'Inj.1.1,
            ZFSet.zfComp_isZFInjection he'Inj hψ⟩
    have hinv := ZFSet.zfInv_isZFBijection he.isZFBijection
    exact ⟨ZFSet.zfInv P ξ.toZFSet e, isZFModel_zfInv_mem hM hξM hPM heM,
      ⟨fun p hp ↦ let ⟨u, hu, v, hv, hpeq⟩ := ZFSet.mem_prod.mp (hinv.1.1 hp)
        let ⟨γ, hγ, e⟩ := Ordinal.mem_toZFSet_iff.mp hv
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          (hγ.trans_le hξle)⟩, hinv.1.2⟩, hinv.2.1⟩

/-- Covering-injection lemma in `M`: if `A ∈ M` is covered by `γ`-many fibers in `Cov` each
injecting into `μ` in `M`, then `A` injects internally into `γ × μ`. -/
theorem IsZFCModel.exists_isZFInjection_of_cov {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {γ μ : Ordinal.{u}} {A Cov : ZFSet.{u}}
    (hγM : γ.toZFSet ∈ M) (hAM : A ∈ M) (hμM : μ.toZFSet ∈ M) (hCovM : Cov ∈ M)
    (hcov : ∀ y ∈ A, ∃ a ∈ γ.toZFSet, ZFSet.pair a y ∈ Cov)
    (hinj : ∀ a ∈ γ.toZFSet,
      ∃ g ∈ M, ZFSet.IsZFInjection (A.sep fun y ↦ ZFSet.pair a y ∈ Cov) μ.toZFSet g) :
    ∃ Φ ∈ M, ZFSet.IsZFInjection A (γ.toZFSet.prod μ.toZFSet) Φ := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let Ptot := (A.prod μ.toZFSet).powerset.sep (· ∈ M)
  have hPtotM : Ptot ∈ M := hZF.satisfiesPowerset _ (hrud.prod_mem hAM hμM)
  let fiber : ZFSet.{u} → ZFSet.{u} := fun a ↦ A.sep fun y ↦ ZFSet.pair a y ∈ Cov
  have hfiberM : ∀ a : M, fiber a.val ∈ M := fun a ↦
    ((isClassDefinable_pairMem_const (n := 2) htr ⟨Cov, hCovM⟩ 0 1).fix a).sep_mem htr hcomp hAM
  let injSet : ZFSet.{u} → ZFSet.{u} := fun a ↦ (({a} : ZFSet.{u}).prod Ptot).sep fun p ↦
    ∃ g s : M, g.val ∈ Ptot ∧ (∀ y : M, y.val ∈ s.val ↔ y.val ∈ A ∧ ZFSet.pair a y.val ∈ Cov) ∧
      p = ZFSet.pair a g.val ∧ ZFSet.IsZFInjection s.val μ.toZFSet g.val
  have hdefItem : M.IsClassDefinable 2 (fun xs ↦ ∃ g s : M, g.val ∈ Ptot ∧
      (∀ y : M, y.val ∈ s.val ↔ y.val ∈ A ∧ ZFSet.pair (xs 0).val y.val ∈ Cov) ∧
      (xs 1).val = ZFSet.pair (xs 0).val g.val ∧ ZFSet.IsZFInjection s.val μ.toZFSet g.val) :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    IsClassDefinable.ex (IsClassDefinable.ex <|
      (IsClassDefinable.of_mem_const 1 ⟨Ptot, hPtotM⟩).and <|
      (IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).iff
        ((IsClassDefinable.of_mem_const 0 ⟨A, hAM⟩).and
          (isClassDefinable_pairMem_const htr ⟨Cov, hCovM⟩ 3 0)))).and <|
      ((isClassDefinable_isPair htr).relabel ![2, 1, 3]).and <|
      (((isClassDefinable_isZFInjection htr).relabel ![1, 0, 2]).fix ⟨_, hμM⟩).relabel ![0, 1])
  have hinjSetM : ∀ a : M, injSet a.val ∈ M := fun a ↦
    (hdefItem.fix a).sep_mem htr hcomp (hrud.prod_mem (hrud.singleton_mem a.property) hPtotM)
  have hdefX : M.IsClassDefinable 2 (fun xs ↦ ∀ p : M, p.val ∈ (xs 1).val ↔
      ∃ g s : M, g.val ∈ Ptot ∧
      (∀ y : M, y.val ∈ s.val ↔ y.val ∈ A ∧ ZFSet.pair (xs 0).val y.val ∈ Cov) ∧
      p.val = ZFSet.pair (xs 0).val g.val ∧ ZFSet.IsZFInjection s.val μ.toZFSet g.val) :=
    IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff (hdefItem.relabel ![1, 0]))
  have hXeq : ∀ (a s : M), (∀ p : M, p.val ∈ s.val ↔ ∃ g s₀ : M, g.val ∈ Ptot ∧
      (∀ y : M, y.val ∈ s₀.val ↔ y.val ∈ A ∧ ZFSet.pair a.val y.val ∈ Cov) ∧
      p.val = ZFSet.pair a.val g.val ∧ ZFSet.IsZFInjection s₀.val μ.toZFSet g.val) ↔
      s.val = injSet a.val := fun a s ↦
    ⟨fun hs ↦ ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hp ↦ let ⟨g, s₀, h1, h2, h3, h4⟩ := (hs ⟨p, htr.mem_of_mem s.property hp⟩).mp hp
        ⟨(show p = _ from h3).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h1⟩,
          g, s₀, h1, h2, h3, h4⟩, fun ⟨_, g, s₀, h1, h2, h3, h4⟩ ↦
        (hs ⟨p, h3 ▸ hrud.pair_mem a.property g.property⟩).mpr ⟨g, s₀, h1, h2, h3, h4⟩⟩, fun hEq p
            ↦ by
      rw [hEq, ZFSet.mem_sep]
      exact ⟨(·.2), fun ⟨g, s₀, h1, h2, h3, h4⟩ ↦ ⟨h3 ▸ ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_singleton.mpr rfl, h1⟩, g, s₀, h1, h2, h3, h4⟩⟩⟩
  obtain ⟨X, hXM, hX⟩ := hdefX.replacement hZF.satisfiesReplacement hγM fun a _ ↦
    ⟨⟨_, hinjSetM a⟩, (hXeq a _).mpr rfl, fun s hs ↦ Subtype.ext ((hXeq a s).mp hs)⟩
  have hEmptyNotX : (∅ : ZFSet.{u}) ∉ X := fun h0 ↦ by
    obtain ⟨_, a, ha, haEq⟩ := (hX ∅).mp h0
    obtain ⟨g, hgM, hg⟩ := hinj a.val ha
    have hgP : g ∈ Ptot := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun p hp ↦
      let ⟨u, hu, v, hv, e⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      e ▸ ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sep.mp hu).1, hv⟩, hgM⟩
    have h0Eq : (∅ : ZFSet.{u}) = injSet a.val := (hXeq a ⟨∅, hrud.empty_mem⟩).mp haEq
    exact ZFSet.notMem_empty (ZFSet.pair a.val g) (h0Eq.symm ▸
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hgP⟩,
        ⟨g, hgM⟩, ⟨fiber a.val, hfiberM a⟩, hgP,
        fun _ ↦ by dsimp only [fiber]; exact ZFSet.mem_sep, rfl, hg⟩)
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice X hXM hEmptyNotX
  let Q := γ.toZFSet.prod μ.toZFSet
  let Φ := (A.prod Q).sep fun p ↦ ∃ y a s g v : M, y.val ∈ A ∧ a.val ∈ γ.toZFSet ∧
    ZFSet.pair a.val y.val ∈ Cov ∧ (∀ a' : M, a'.val ∈ a.val → ZFSet.pair a'.val y.val ∉ Cov) ∧
    s.val ∈ X ∧ ZFSet.pair s.val (ZFSet.pair a.val g.val) ∈ ch ∧ ZFSet.pair y.val v.val ∈ g.val ∧
    p = ZFSet.pair y.val (ZFSet.pair a.val v.val)
  have hΦM : Φ ∈ M := by
    have hchp : M.IsClassDefinable 3
        (fun xs ↦ ZFSet.pair (xs 0).val (ZFSet.pair (xs 1).val (xs 2).val) ∈ ch) :=
      IsClassDefinable.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 1).property
            (xs 2).property⟩, rfl, h⟩, fun ⟨_, q, h⟩ ↦ q ▸ h⟩) <|
      IsClassDefinable.ex (((isClassDefinable_isPair htr).relabel ![2, 3, 0]).and
        (isClassDefinable_pairMem_const htr ⟨ch, hchM⟩ 1 0))
    have hp3 : M.IsClassDefinable 4 (fun xs ↦
        (xs 3).val = ZFSet.pair (xs 0).val (ZFSet.pair (xs 1).val (xs 2).val)) :=
      IsClassDefinable.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨fun h ↦ ⟨⟨_, hrud.pair_mem (xs 1).property
            (xs 2).property⟩, rfl, h⟩, fun ⟨_, q, h⟩ ↦ q ▸ h⟩) <|
      IsClassDefinable.ex (((isClassDefinable_isPair htr).relabel ![2, 3, 0]).and
        ((isClassDefinable_isPair htr).relabel ![1, 0, 4]))
    exact (IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
        (IsClassDefinable.ex <|
        (IsClassDefinable.of_mem_const 4 ⟨A, hAM⟩).and <|
        (IsClassDefinable.of_mem_const 3 ⟨_, hγM⟩).and <|
        (isClassDefinable_pairMem_const htr ⟨Cov, hCovM⟩ 3 4).and <|
        (IsClassDefinable.all ((IsClassDefinable.of_mem 0 4).imp
          (isClassDefinable_pairMem_const htr ⟨Cov, hCovM⟩ 0 5).not)).and <|
        (IsClassDefinable.of_mem_const 2 ⟨X, hXM⟩).and <|
        (hchp.relabel ![2, 3, 1]).and <|
        ((isClassDefinable_pairMem htr).relabel ![4, 0, 1]).and <|
        (hp3.relabel ![4, 3, 0, 5])))))).sep_mem htr hcomp
      (hrud.prod_mem hAM (hrud.prod_mem hγM hμM))
  have hchUniq : ∀ {a s g}, a ∈ γ.toZFSet → s ∈ X → ZFSet.pair s (ZFSet.pair a g) ∈ ch →
      s = injSet a ∧ ZFSet.IsZFInjection (fiber a) μ.toZFSet g := fun {a s g} _ hs hsch ↦ by
    have hmem := hchMem s hs _ hsch
    obtain ⟨_, a', _, hEq⟩ := (hX s).mp hs
    have hsEq : s = injSet a'.val := (hXeq a' ⟨s, htr.mem_of_mem hXM hs⟩).mp hEq
    rw [hsEq, ZFSet.mem_sep] at hmem
    obtain ⟨_, g', s₀, _, hs₀, hpEq, hg'Inj⟩ := hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq
    have hs₀Eq : s₀.val = fiber a'.val := ZFSet.ext fun y ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hy ↦ (hs₀ ⟨y, htr.mem_of_mem s₀.property hy⟩).mp hy,
        fun hy ↦ (hs₀ ⟨y, htr.mem_of_mem hAM hy.1⟩).mpr hy⟩
    exact ⟨hsEq, hs₀Eq ▸ hg'Inj⟩
  refine ⟨Φ, hΦM, ⟨ZFSet.sep_subset, fun y hy ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
  · let S : Set Ordinal.{u} := {ξ | ξ < γ ∧ ZFSet.pair ξ.toZFSet y ∈ Cov}
    have hne : S.Nonempty := let ⟨a, ha, hay⟩ := hcov y hy
      let ⟨ξ, hξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha; ⟨ξ, hξ, e ▸ hay⟩
    let ξ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hne
    obtain ⟨hξγ, hξy⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hne
    have hξm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξγ
    have hξM := isZFModel_toZFSet_mem_of_le hZF hγM hξγ.le
    have hsX : injSet ξ.toZFSet ∈ X := (hX _).mpr ⟨hinjSetM ⟨_, hξM⟩, ⟨_, hξM⟩, hξm,
      (hXeq ⟨_, hξM⟩ ⟨_, hinjSetM ⟨_, hξM⟩⟩).mpr rfl⟩
    obtain ⟨p0, hp0, _⟩ := hchF.2 (injSet ξ.toZFSet) hsX
    obtain ⟨_, g, s₀, _, hs₀, rfl, hgInj⟩ := ZFSet.mem_sep.mp (hchMem _ hsX _ hp0)
    have hs₀Eq : s₀.val = fiber ξ.toZFSet := ZFSet.ext fun z ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hz ↦ (hs₀ ⟨z, htr.mem_of_mem s₀.property hz⟩).mp hz,
        fun hz ↦ (hs₀ ⟨z, htr.mem_of_mem hAM hz.1⟩).mpr hz⟩
    rw [hs₀Eq] at hgInj
    have hyS : y ∈ fiber ξ.toZFSet := ZFSet.mem_sep.mpr ⟨hy, hξy⟩
    obtain ⟨v, hyv, _⟩ := hgInj.1.2 y hyS
    have hvμ := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hyv)).2
    have hmin : ∀ a' : M, a'.val ∈ ξ.toZFSet → ZFSet.pair a'.val y ∉ Cov := fun a' ha' hcov' ↦
      let ⟨η, hηξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha'
      WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
        ⟨hηξ.trans hξγ, e ▸ hcov'⟩ hηξ
    refine ⟨ZFSet.pair ξ.toZFSet v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨hy, ZFSet.pair_mem_prod.mpr ⟨hξm, hvμ⟩⟩, ⟨y, htr.mem_of_mem hAM hy⟩, ⟨_, hξM⟩,
      ⟨_, hinjSetM ⟨_, hξM⟩⟩, g, ⟨v, htr.mem_of_mem hμM hvμ⟩,
      hy, hξm, hξy, hmin, hsX, hp0, hyv, rfl⟩, fun q hq ↦ ?_⟩
    obtain ⟨_, _, a', s', g', _, _, ha', ha'y, hmin', hs', ha'g', hyv', hpEq⟩ :=
      ZFSet.mem_sep.mp hq
    obtain ⟨hyEq, hqEq⟩ := ZFSet.pair_injective hpEq
    rw [← hyEq] at ha'y hmin' hyv'
    have haEq : a'.val = ξ.toZFSet := by
      obtain ⟨η, _, ha'Eq⟩ := Ordinal.mem_toZFSet_iff.mp ha'
      rcases lt_trichotomy η ξ with hlt | rfl | hgt
      · exact (hmin a' (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) ha'y).elim
      · exact ha'Eq.symm
      · exact (hmin' ⟨_, hξM⟩ (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hξy).elim
    have hs'Eq := (hchUniq ha' hs' ha'g').1
    rw [haEq] at hs'Eq ha'g'
    have hgEq : g'.val = g.val :=
      (ZFSet.pair_injective ((hchF.2 _ hsX).unique (hs'Eq ▸ ha'g') hp0)).2
    rw [hgEq] at hyv'
    rw [hqEq, haEq, (hgInj.1.2 y hyS).unique hyv' hyv]
  · obtain ⟨_, y₁', a₁, s₁, _, v₁, hy₁, ha₁, hcov₁, _, hs₁, hch₁, hv₁, hp1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, y₂', a₂, s₂, _, _, hy₂, _, hcov₂, _, hs₂, hch₂, hv₂, hp2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨ey1, eq1⟩ := ZFSet.pair_injective hp1
    obtain ⟨ey2, eq2⟩ := ZFSet.pair_injective hp2
    obtain ⟨haEq, hvEq⟩ := ZFSet.pair_injective (eq1.symm.trans eq2)
    obtain ⟨hs1Eq, hg1Inj⟩ := hchUniq ha₁ hs₁ hch₁
    have hsEq := hs1Eq.trans (haEq ▸ (hchUniq (haEq ▸ ha₁) hs₂ hch₂).1.symm)
    have hgEq := (ZFSet.pair_injective ((hchF.2 s₁.val hs₁).unique hch₁ (hsEq ▸ hch₂))).2
    rw [ey1, ey2]
    exact hg1Inj.2 y₁'.val (ZFSet.mem_sep.mpr ⟨hy₁, hcov₁⟩)
      y₂'.val (ZFSet.mem_sep.mpr ⟨hy₂, haEq ▸ hcov₂⟩) v₁.val hv₁ (hvEq ▸ hgEq ▸ hv₂)

/-- In any transitive `ZFC` model `M`, the cardinal successor `M.innerModelOrdSucc μ` of any
infinite cardinal `μ` of `M` is a regular cardinal of `M`. -/
theorem IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc {M : ZFClass.{u}}
    (hM : M.IsZFCModel) {μ : Ordinal.{u}} (hω : Ordinal.omega0 ≤ μ)
    (hμ : M.IsInnerModelCardinal μ) :
    M.IsInnerModelRegularCardinal (M.innerModelOrdSucc μ) := by
  let hZF := hM.isZFModel
  let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed
  have hμM := hμ.1
  let lam := M.innerModelOrdSucc μ
  have hspec := IsZFModel.innerModelOrdSucc_spec hZF hμM
  have hμlam : μ < lam := hspec.1
  have hlamCard : M.IsInnerModelCardinal lam := hspec.2.1
  have hlamM : lam.toZFSet ∈ M := hlamCard.1
  have hlamLim := IsZFModel.isSuccLimit_of_isInnerModelCardinal hZF (hω.trans hμlam.le) hlamCard
  refine ⟨hω.trans hμlam.le, hlamCard, fun γ hγlam ⟨f, hfM, hff, hcof⟩ ↦ ?_⟩
  have hγM := isZFModel_toZFSet_mem_of_le hZF hlamM hγlam.le
  obtain ⟨h, hhM, hh⟩ := IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc hZF hμM hγlam
  obtain ⟨π, hπM, hπ⟩ := IsZFModel.exists_isZFInjection_prod_self hZF hω hμ
  let Cov := (γ.toZFSet.prod lam.toZFSet).sep fun q ↦ ∃ a b c : M,
    q = ZFSet.pair a.val b.val ∧ ZFSet.pair a.val c.val ∈ f ∧ (b.val = c.val ∨ b.val ∈ c.val)
  have hCovM : Cov ∈ M := (IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      (((isClassDefinable_isPair htr).relabel ![2, 1, 3]).and <|
      (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 2 0).and <|
      (IsClassDefinable.of_eq 1 0).or (IsClassDefinable.of_mem 1 0))))).sep_mem htr
    hZF.satisfiesComprehension (hrud.prod_mem hγM hlamM)
  obtain ⟨Φ, hΦM, hΦ⟩ := IsZFCModel.exists_isZFInjection_of_cov hM hγM hlamM hμM hCovM
    (fun b hb ↦ let ⟨a, ha, c, hc, hac, hbc⟩ := hcof b hb
      ⟨a, ha, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩,
        ⟨a, htr.mem_of_mem hγM ha⟩, ⟨b, htr.mem_of_mem hlamM hb⟩,
        ⟨c, htr.mem_of_mem hlamM hc⟩, rfl, hac, hbc⟩⟩)
    (fun a ha ↦ by
      obtain ⟨c, hac, _⟩ := hff.2 a ha
      obtain ⟨β, hβlam, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hff.1 hac)).2
      obtain ⟨g, hgM, hg⟩ :=
        IsZFModel.exists_isZFInjection_of_lt_innerModelOrdSucc hZF hμM (hlamLim.succ_lt hβlam)
      have hEq : (lam.toZFSet.sep fun y ↦ ZFSet.pair a y ∈ Cov) = (β + 1).toZFSet := by
        ext y; simp only [Cov, ZFSet.mem_sep, ZFSet.pair_mem_prod, Ordinal.toZFSet_add_one,
          ZFSet.mem_insert_iff]
        refine ⟨fun ⟨_, _, a', y', c', hp, ha'c', hy'⟩ ↦ ?_, fun hy ↦ ?_⟩
        · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hp
          exact (hff.2 a'.val ha).unique ha'c' hac ▸ hy'
        · have hyLam : y ∈ lam.toZFSet := hy.elim (· ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam)
            fun hm ↦ (ZFSet.isOrdinal_toZFSet lam).isTransitive.mem_trans hm
              (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβlam)
          exact ⟨hyLam, ⟨ha, hyLam⟩, ⟨a, htr.mem_of_mem hγM ha⟩, ⟨y, htr.mem_of_mem hlamM hyLam⟩,
            ⟨_, isZFModel_toZFSet_mem_of_le hZF hlamM hβlam.le⟩, rfl, hac, hy⟩
      exact ⟨g, hgM, hEq ▸ hg⟩)
  obtain ⟨idμ, hidμM, hidμBij⟩ := isZFModel_zfId_mem_and_bij hZF hμM
  obtain ⟨ψ, hψM, hψ⟩ := IsZFModel.zfProdInj_of_injs hZF hγM hμM hμM hhM hidμM hπM hh
    hidμBij.isZFInjection hπ
  exact IsZFModel.not_exists_isZFInjection_of_isInnerModelCardinal hZF hlamCard hμlam
    ⟨ZFSet.zfComp lam.toZFSet μ.toZFSet Φ ψ,
      isZFModel_zfComp_mem hZF hlamM (hrud.prod_mem hγM hμM) hμM hΦM hψM hΦ.1.1,
      ZFSet.zfComp_isZFInjection hΦ hψ⟩

/-- The cardinal successor `M.innerModelOrdSucc Ordinal.omega0` strictly exceeds `ω` inside any
transitive $\mathrm{ZF}$ model `M`. -/
theorem IsZFModel.omega0_lt_innerModelOrdSucc_omega0 {M : ZFClass.{u}} (hM : M.IsZFModel) :
    Ordinal.omega0 < M.innerModelOrdSucc Ordinal.omega0 :=
  (IsZFModel.innerModelOrdSucc_spec hM (isZFModel_omega0_toZFSet_mem hM)).1

/-- `M.innerModelOrdSucc Ordinal.omega0` is an inner-model cardinal of any transitive
$\mathrm{ZF}$ model `M`. -/
theorem IsZFModel.isInnerModelCardinal_innerModelOrdSucc_omega0 {M : ZFClass.{u}}
    (hM : M.IsZFModel) : M.IsInnerModelCardinal (M.innerModelOrdSucc Ordinal.omega0) :=
  (IsZFModel.innerModelOrdSucc_spec hM (isZFModel_omega0_toZFSet_mem hM)).2.1

/-- `M.innerModelOrdSucc Ordinal.omega0` is a regular cardinal of any transitive $\mathrm{ZFC}$
model `M`. -/
theorem IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc_omega0 {M : ZFClass.{u}}
    (hM : M.IsZFCModel) : M.IsInnerModelRegularCardinal (M.innerModelOrdSucc Ordinal.omega0) :=
  IsZFCModel.isInnerModelRegularCardinal_innerModelOrdSucc hM le_rfl
    (by
      simpa [Cardinal.ord_aleph0] using
        isInnerModelCardinal_ord (M := M) (ℵ₀ : Cardinal.{u})
          (by simpa [Cardinal.ord_aleph0] using isZFModel_omega0_toZFSet_mem hM.isZFModel))

end MostowskiAndCardinals

end PaperLib.ZFClass
