module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelRecursion

/-!
# Internal Well-Ordering, Hartogs Ordinal, and Cardinal Successors in Transitive ZFC Models

Internal well-ordering and basic cardinal theory (under standard Lean axioms) inside arbitrary
transitive $\mathrm{ZF}$- and $\mathrm{ZFC}$-model classes `M : ZFClass.{u}`:

1. **Internal Mostowski collapse**: `IsZFModel.exists_ord_relIso_internal` and
   `IsZFModel.stExst_ord_relIso` (yielding `ξ.toZFSet ∈ M` automatically).
2. **Hartogs ordinal, relational choice, and Zermelo well-ordering**:
   `IsZFModel.exists_hartogs`, `IsZFCModel.exists_choice_func`, `IsZFCModel.exists_wellOrder`.
3. **Internal cardinals, Cantor–Bernstein, and cardinal successors**:
   `IsZFModel.stNot_exists_isZFInjection_of_isInnerModelCrdnal`,
   `IsZFCModel.exists_isInnerModelCardinal_bij`, `IsZFCModel.cantorBernstein`,
   `IsZFModel.stInnrModelOrdSucc_spc`, `IsZFModel.modelOmegaOne_spec`,
   `IsZFCModel.hasModelCCC_iff_countable`.

## Main declarations

- `ZFClass.IsZFModel.exists_ord_relIso_internal`, `ZFClass.IsZFModel.stExst_ord_relIso`.
- `ZFClass.IsZFModel.exists_hartogs`, `ZFClass.IsZFCModel.exists_choice_func`,
  `ZFClass.IsZFCModel.exists_wellOrder`.
- `ZFClass.IsZFCModel.cantorBernstein`, `ZFClass.IsZFModel.stInnrModelOrdSucc_spc`,
  `ZFClass.IsZFModel.modelOmegaOne_spec`, `ZFClass.IsZFCModel.hasModelCCC_iff_countable`.
-/

@[expose] public section

universe u

open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFClass

section WellOrderCore

variable {M : ZFClass.{u}}

/-! ### 1. Internal Mostowski Collapse -/

/-- Internal Mostowski collapse: any internally well-ordered set `(B, R)` inside a transitive
`ZF`-model class `M` is order-isomorphic in `M` to a von Neumann ordinal `ξ.toZFSet ∈ M`. -/
theorem IsZFModel.exists_ord_relIso_internal (hZF : M.IsZFModel) {B R : ZFSet.{u}}
    (hBM : B ∈ M) (hRM : R ∈ M)
    (htrR : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B,
      ZFSet.pair x y ∈ R → ZFSet.pair y z ∈ R → ZFSet.pair x z ∈ R)
    (htriR : ∀ x ∈ B, ∀ y ∈ B, ZFSet.pair x y ∈ R ∨ x = y ∨ ZFSet.pair y x ∈ R)
    (hwfR : ∀ S ∈ M, S ⊆ B → (∃ x, x ∈ S) → ∃ m ∈ S, ∀ y ∈ S, ZFSet.pair y m ∉ R) :
    ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let seg : ZFSet.{u} → ZFSet.{u} := fun b ↦ B.sep (fun x ↦ ZFSet.pair x b ∈ R)
  have hsegM : ∀ b ∈ M, seg b ∈ M := fun b hbM ↦
    ((stDef_pairMem_const htr ⟨R, hRM⟩ 1 0).fix ⟨b, hbM⟩).sep_mem htr hcomp hBM
  have hdefSeg : M.StDef 2 (fun xs ↦ ∀ w : M, w.val ∈ (xs 1).val ↔
      w.val ∈ B ∧ ZFSet.pair w.val (xs 0).val ∈ R) :=
    StDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    StDef.all ((StDef.of_mem 0 2).iff ((StDef.of_mem_const 0 ⟨B, hBM⟩).and
      (stDef_pairMem_const htr ⟨R, hRM⟩ 0 1)))
  have hsegEq : ∀ a s : M, (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val a.val ∈ R) ↔
      s.val = seg a.val := fun a s ↦ ⟨fun h ↦ ZFSet.ext fun w ↦ by
    rw [ZFSet.mem_sep]
    exact ⟨fun hw ↦ (h ⟨w, htr.mem_of_mem s.property hw⟩).mp hw,
      fun hw ↦ (h ⟨w, htr.mem_of_mem hBM hw.1⟩).mpr hw⟩, fun h w ↦ by simp [h, seg]⟩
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
      ⟨(ZFSet.mem_sep.mp hv).1, htrR _ (ZFSet.mem_sep.mp hv).1 a (ZFSet.mem_sep.mp haSeg).1
        b hbB (ZFSet.mem_sep.mp hv).2 (ZFSet.mem_sep.mp haSeg).2⟩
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
      (∀ a ∈ A, ∃ ξ : Ordinal.{u}, ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet (seg a) R) →
      ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet A R := by
    intro A hAM hAB hdown hih
    have hdefP : M.StDef 2 (fun xs ↦ ∃ s ξ f : M,
        (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val (xs 0).val ∈ R) ∧
        ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧ (xs 1).val = ZFSet.pair ξ.val (xs 0).val) :=
      StDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex ((hdefSeg.relabel ![3, 2]).and
        (((((isDef_isOrdRelIso htr).relabel ![1, 2, 3, 0]).fix ⟨R, hRM⟩).relabel
          ![0, 1, 2]).and ((isDef_isPair htr).relabel ![1, 3, 4])))))
    have huniq : ∀ a : M, a.val ∈ A → ∃! p : M, ∃ s ξ f : M,
        (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val a.val ∈ R) ∧
        ZFSet.IsZFOrdRelIso f.val ξ.val s.val R ∧ p.val = ZFSet.pair ξ.val a.val := fun a ha ↦ by
      obtain ⟨ξ, g, hgM, hg⟩ := hih a.val ha
      have hξM : ξ.toZFSet ∈ M := ZFSet.isFunc_iff_dom hg.2.1 ▸ hZF.stDmMem hgM
      refine ⟨⟨_, hrud.pair_mem hξM a.property⟩,
        ⟨⟨_, hsegM a.val a.property⟩, ⟨_, hξM⟩, ⟨g, hgM⟩, (hsegEq a _).mpr rfl, hg, rfl⟩,
        fun p ⟨s, _, g', hs, hg', hp⟩ ↦ ?_⟩
      rw [(hsegEq a s).mp hs] at hg'
      exact Subtype.ext (by dsimp only; rw [hp, (hg'.unique hg).1])
    obtain ⟨F, hFM, hF⟩ := hdefP.replacement hZF.satisfiesReplacement hAM huniq
    have hFmem : ∀ x y, ZFSet.pair x y ∈ F ↔ ∃ ξ : Ordinal.{u}, ∃ g ∈ M,
        y ∈ A ∧ x = ξ.toZFSet ∧ ZFSet.IsZFOrdRelIso g ξ.toZFSet (seg y) R := fun x y ↦ by
      rw [hF]
      refine ⟨fun ⟨_, a, haA, s, ξ, g, hs, hg, hp⟩ ↦ ?_, fun ⟨ξ, g, hgM, hyA, hx, hg⟩ ↦ ?_⟩
      · obtain ⟨hxEq, hyEq⟩ := ZFSet.pair_injective hp; have hξEq := hg.1.toZFSet_rank_eq
        rw [(hsegEq a s).mp hs, ← hξEq] at hg
        exact ⟨ξ.val.rank, g.val, g.property, hyEq ▸ haA, hxEq.trans hξEq.symm, hyEq ▸ hg⟩
      · have hξM : ξ.toZFSet ∈ M := ZFSet.isFunc_iff_dom hg.2.1 ▸ hZF.stDmMem hgM
        exact ⟨hx ▸ hrud.pair_mem hξM (htr.mem_of_mem hAM hyA), ⟨y, htr.mem_of_mem hAM hyA⟩,
          hyA, ⟨_, hsegM y (htr.mem_of_mem hAM hyA)⟩, ⟨_, hξM⟩, ⟨g, hgM⟩,
          (hsegEq _ _).mpr rfl, hg, by simp [hx]⟩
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
        rcases htriR a (hAB haA) b (hAB hbA) with hab | rfl | hba
        · exact hab
        · exact (lt_irrefl ξ (Ordinal.toZFSet_injective (hia.unique hib).1 ▸ hlt)).elim
        · exact (lt_asymm hlt (hfwd b hbA a haA η ξ fb fa hib hia hba)).elim⟩
    have hdownOrd : ∀ ξ η : Ordinal.{u}, η < ξ → (∃ y, ZFSet.pair ξ.toZFSet y ∈ F) →
        ∃ z, ZFSet.pair η.toZFSet z ∈ F := fun ξ η hηξ ⟨y, hyF⟩ ↦ by
      obtain ⟨ξ', g, _, hyA, hξEq, hg⟩ := (hFmem _ _).mp hyF
      obtain rfl : ξ' = ξ := Ordinal.toZFSet_injective hξEq.symm
      obtain ⟨z, hηz, _⟩ := hg.2.1.2 η.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ)
      have hzSeg := (ZFSet.pair_mem_prod.mp (hg.2.1.1 hηz)).2
      have hzA := hdown y hyA z (ZFSet.mem_sep.mp hzSeg).1 (ZFSet.mem_sep.mp hzSeg).2
      obtain ⟨ζ, fz, hfzM, hfz⟩ := hih z hzA
      exact ⟨z, (hFmem _ _).mpr ⟨η, fz, hfzM, hzA, rfl,
        Ordinal.toZFSet_injective (hfz.unique (hrestrict (hAB hyA) hzSeg hηξ hg hηz)).1 ▸ hfz⟩⟩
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
      · obtain ⟨_, a, haA, s, ξ, g, hs, hg, rfl⟩ := (hF p).mp hp; have hξEq := hg.1.toZFSet_rank_eq
        rw [(hsegEq a s).mp hs, ← hξEq] at hg
        exact ZFSet.pair_mem_prod.mpr ⟨hξEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
          ((hδMem _).mp ⟨a.val, (hFmem _ _).mpr ⟨_, g.val, g.property, haA, rfl, hg⟩⟩), haA⟩
      · obtain ⟨α, hαδ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
        obtain ⟨y, hyF⟩ := (hδMem α).mpr hαδ
        refine ⟨y, hyF, fun y₂ hy₂F ↦ ?_⟩
        obtain ⟨ξ₁, f₁, _, hy₁, hx₁, hi₁⟩ := (hFmem _ _).mp hyF
        obtain ⟨ξ₂, f₂, _, hy₂, hx₂, hi₂⟩ := (hFmem _ _).mp hy₂F
        obtain rfl : ξ₁ = ξ₂ := Ordinal.toZFSet_injective (hx₁.symm.trans hx₂)
        rcases htriR y₂ (hAB hy₂) y (hAB hy₁) with hlt | heq | hgt
        · exact ((lt_irrefl ξ₁) ((hmon y₂ hy₂ y hy₁ ξ₁ ξ₁ f₂ f₁ hi₂ hi₁).mp hlt)).elim
        · exact heq
        · exact ((lt_irrefl ξ₁) ((hmon y hy₁ y₂ hy₂ ξ₁ ξ₁ f₁ f₂ hi₁ hi₂).mp hgt)).elim
      · obtain ⟨ξ, g, hgM, hg⟩ := hih y hy
        have hmem : ZFSet.pair ξ.toZFSet y ∈ F := (hFmem _ _).mpr ⟨ξ, g, hgM, hy, rfl, hg⟩
        exact ⟨ξ.toZFSet, Ordinal.toZFSet_mem_toZFSet_iff.mpr ((hδMem ξ).mp ⟨y, hmem⟩), hmem⟩
      · obtain ⟨ξ₁, f₁, _, hy₁, hx₁', hi₁⟩ := (hFmem _ _).mp h1
        obtain ⟨ξ₂, f₂, _, hy₂, hx₂', hi₂⟩ := (hFmem _ _).mp h2
        rw [hx₁', hx₂', Ordinal.toZFSet_mem_toZFSet_iff]
        exact (hmon y₁ hy₁ y₂ hy₂ ξ₁ ξ₂ f₁ f₂ hi₁ hi₂).symm
    exact ⟨δ, ZFSet.isFunc_iff_dom hIso.2.1 ▸ hZF.stDmMem hFM, F, hFM, hIso⟩
  have hdefHasIso : M.StDef 1 (fun xs ↦ ∃ s ξ f : M,
      (∀ w : M, w.val ∈ s.val ↔ w.val ∈ B ∧ ZFSet.pair w.val (xs 0).val ∈ R) ∧
      ZFSet.IsZFOrdRelIso f.val ξ.val s.val R) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.ex (StDef.ex (StDef.ex ((hdefSeg.relabel ![3, 2]).and
      ((((isDef_isOrdRelIso htr).relabel ![1, 2, 3, 0]).fix ⟨R, hRM⟩).relabel ![0, 1, 2]))))
  let Bad := B.sep (fun a ↦ ¬ ∃ ξ : Ordinal.{u}, ∃ f ∈ M,
      ZFSet.IsZFOrdRelIso f ξ.toZFSet (seg a) R)
  have hBadM : Bad ∈ M :=
    (StDef.congr (fun xs ↦ by
      refine not_congr ⟨fun ⟨ξ, f, hfM, hf⟩ ↦ ?_, fun ⟨s, ξ, f, hs, hf⟩ ↦ ?_⟩
      · exact ⟨⟨_, hsegM (xs 0).val (xs 0).property⟩,
          ⟨ξ.toZFSet, ZFSet.isFunc_iff_dom hf.2.1 ▸ hZF.stDmMem hfM⟩, ⟨f, hfM⟩,
          (hsegEq (xs 0) _).mpr rfl, hf⟩
      · rw [(hsegEq (xs 0) s).mp hs] at hf
        exact ⟨ξ.val.rank, f.val, f.property, by rw [hf.1.toZFSet_rank_eq]; exact hf⟩) <|
      hdefHasIso.not).sep_mem htr hcomp hBM
  have hall : ∀ a ∈ B, ∃ ξ : Ordinal.{u}, ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet (seg a) R := by
    intro a haB
    by_contra hno
    obtain ⟨m, hmBad, hmin⟩ := hwfR Bad hBadM ZFSet.sep_subset ⟨a, ZFSet.mem_sep.mpr ⟨haB, hno⟩⟩
    obtain ⟨hmB, hmNo⟩ := ZFSet.mem_sep.mp hmBad
    obtain ⟨ξ, _, f, hfM, hf⟩ := hstep (seg m) (hsegM m (htr.mem_of_mem hBM hmB))
      ZFSet.sep_subset (fun y hy z hz hzy ↦ ZFSet.mem_sep.mpr
        ⟨hz, htrR z hz y (ZFSet.mem_sep.mp hy).1 m hmB hzy (ZFSet.mem_sep.mp hy).2⟩)
      fun y hy ↦ by
        by_contra hyNo
        exact hmin y (ZFSet.mem_sep.mpr ⟨(ZFSet.mem_sep.mp hy).1, hyNo⟩) (ZFSet.mem_sep.mp hy).2
    exact hmNo ⟨ξ, f, hfM, hf⟩
  exact hstep B hBM (fun _ h ↦ h) (fun _ _ _ hx _ ↦ hx) hall

/-- Internal Mostowski collapse for ambient well-orders inside any transitive `ZF`-model class. -/
theorem IsZFModel.stExst_ord_relIso (hZF : M.IsZFModel) {B R : ZFSet.{u}}
    (hBM : B ∈ M) (hRM : R ∈ M)
    (hwo : IsWellOrder B (fun x y : B ↦ ZFSet.pair x.val y.val ∈ R)) :
    ∃ ξ : Ordinal.{u}, ξ.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFOrdRelIso f ξ.toZFSet B R := by
  let r : B → B → Prop := fun x y ↦ ZFSet.pair x.val y.val ∈ R
  have : IsWellOrder B r := hwo
  refine hZF.exists_ord_relIso_internal hBM hRM
    (fun x hx y hy z hz hxy hyz ↦ trans_of r (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (c := ⟨z, hz⟩) hxy hyz)
    (fun x hx y hy ↦ (trichotomous_of r ⟨x, hx⟩ ⟨y, hy⟩).imp id
      (fun h ↦ h.imp (congrArg Subtype.val) id))
    fun S _ hSB ⟨x, hxS⟩ ↦ ?_
  let S' : Set B := {b : B | b.val ∈ S}
  have hne : S'.Nonempty := ⟨⟨x, hSB hxS⟩, hxS⟩
  let m : B := WellFounded.min hwo.wf S' hne
  exact ⟨m.val, WellFounded.min_mem hwo.wf S' hne,
    fun y hyS hyR ↦ WellFounded.not_lt_min hwo.wf S' (x := ⟨y, hSB hyS⟩) hyS hyR⟩

/-! ### 2. Hartogs Ordinal, Relational Choice, and Zermelo Well-Ordering -/

/-- **Internal Hartogs theorem**: for every `X ∈ M` in a transitive `ZF`-model class `M`, there
exists an ordinal `η` with `η.toZFSet ∈ M` admitting no injection `η ↪ X` inside `M`. -/
theorem IsZFModel.exists_hartogs (hZF : M.IsZFModel) {X : ZFSet.{u}} (hXM : X ∈ M) :
    ∃ η : Ordinal.{u}, η.toZFSet ∈ M ∧ ¬ ∃ f ∈ M, ZFSet.IsZFInjection η.toZFSet X f := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  let PX := M.powersetIn X; let PR := M.powersetIn (X.prod X)
  have hPXM : PX ∈ M := hZF.powersetIn_mem hXM
  have hPRM : PR ∈ M := hZF.powersetIn_mem (hrud.prod_mem hXM hXM)
  let W := (PX.prod PR).sep (fun p ↦ ∃ A R ξ f : M,
      p = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val A.val R.val)
  have hWM : W ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![3, 2, 4]).and
        ((isDef_isOrdRelIso htr).relabel ![0, 1, 3, 2])))))).sep_mem htr hcomp
      (hrud.prod_mem hPXM hPRM)
  have hdefOrd : M.StDef 2 (fun xs ↦ ∃ A R f : M,
      (xs 0).val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val (xs 1).val A.val R.val) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.ex (StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![2, 1, 3]).and
      ((isDef_isOrdRelIso htr).relabel ![0, 4, 2, 1]))))
  have huniq : ∀ p : M, p.val ∈ W → ∃! ξ : M, ∃ A R f : M,
      p.val = ZFSet.pair A.val R.val ∧ ZFSet.IsZFOrdRelIso f.val ξ.val A.val R.val := fun p hpW ↦ by
    obtain ⟨_, A, R, ξ, f, hpEq, hf⟩ := ZFSet.mem_sep.mp hpW
    refine ⟨ξ, ⟨A, R, f, hpEq, hf⟩, fun ξ' ⟨A', R', f', hpEq', hf'⟩ ↦ Subtype.ext ?_⟩
    obtain ⟨hA, hR⟩ := ZFSet.pair_injective (hpEq'.symm.trans hpEq)
    rw [hA, hR] at hf'
    exact (hf'.unique hf).1
  obtain ⟨S, hSM, hS⟩ := hdefOrd.replacement hZF.satisfiesReplacement hWM huniq
  have hSmem : ∀ z, z ∈ S ↔ ∃ A ∈ PX, ∃ R ∈ PR, ∃ f ∈ M, ZFSet.IsZFOrdRelIso f z A R := fun z ↦ by
    rw [hS]
    refine ⟨fun ⟨_, p, hpW, A, R, f, hpEq, hf⟩ ↦ ?_, fun ⟨A, hA, R, hR, f, hfM, hf⟩ ↦ ?_⟩
    · have hpProd := (ZFSet.mem_sep.mp hpW).1
      rw [hpEq, ZFSet.pair_mem_prod] at hpProd
      exact ⟨A.val, hpProd.1, R.val, hpProd.2, f.val, f.property, hf⟩
    · have hAM := htr.mem_of_mem hPXM hA; have hRM := htr.mem_of_mem hPRM hR
      have hzM : z ∈ M := ZFSet.isFunc_iff_dom hf.2.1 ▸ hZF.stDmMem hfM
      have hpW : ZFSet.pair A R ∈ W := ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hR⟩,
        ⟨A, hAM⟩, ⟨R, hRM⟩, ⟨z, hzM⟩, ⟨f, hfM⟩, rfl, hf⟩
      exact ⟨hzM, ⟨ZFSet.pair A R, hrud.pair_mem hAM hRM⟩, hpW, ⟨A, hAM⟩, ⟨R, hRM⟩, ⟨f, hfM⟩,
        rfl, hf⟩
  have hSord : S.IsOrdinal := by
    refine ZFSet.isOrdinal_iff_forall_mem_isTransitive.mpr ⟨fun {ξ} hξ {α} hαξ ↦ ?_, fun ξ hξ ↦ ?_⟩
    · obtain ⟨A, hA, R, hR, f, hfM, hf⟩ := (hSmem ξ).mp hξ
      have hαsub : α ⊆ ξ := fun u hu ↦ hf.1.isTransitive.mem_trans hu hαξ
      let f' := ZFSet.funcRestrict f α
      have hαM : α ∈ M := htr.mem_of_mem (htr.mem_of_mem hSM hξ) hαξ
      have hf'M : f' ∈ M := hZF.funcRestrict_mem hfM hαM
      let A' := f'.ran
      have hA'M : A' ∈ M := hZF.ran_mem hf'M
      have hA'sub : A' ⊆ A := fun v hv ↦ by
        obtain ⟨u, hup⟩ := ZFSet.mem_ran_iff.mp hv
        exact (ZFSet.pair_mem_prod.mp (hf.2.1.1 (ZFSet.pair_mem_funcRestrict_iff.mp hup).1)).2
      have hA'PX : A' ∈ PX := mem_powersetIn_iff.mpr
        ⟨fun v hv ↦ (mem_powersetIn_iff.mp hA).1 (hA'sub hv), hA'M⟩
      refine (hSmem α).mpr ⟨A', hA'PX, R, hR, f', hf'M, hf.1.mem hαξ,
        ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun v hv ↦ ?_, fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      · obtain ⟨hpf, u, hu, v, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hp
        exact ZFSet.pair_mem_prod.mpr ⟨hu, ZFSet.mem_ran_iff.mpr ⟨u, hp⟩⟩
      · obtain ⟨v, huv, hvu⟩ := hf.2.1.2 u (hαsub hu)
        exact ⟨v, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨huv, hu⟩,
          fun w hw ↦ hvu w (ZFSet.pair_mem_funcRestrict_iff.mp hw).1⟩
      · obtain ⟨u, hup⟩ := ZFSet.mem_ran_iff.mp hv
        exact ⟨u, (ZFSet.pair_mem_funcRestrict_iff.mp hup).2, hup⟩
      · exact hf.2.2.2 u₁ (hαsub hu₁) u₂ (hαsub hu₂) v₁ (hA'sub hv₁) v₂ (hA'sub hv₂)
          (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
    · obtain ⟨_, _, _, _, _, _, hf⟩ := (hSmem ξ).mp hξ
      exact hf.1.isTransitive
  refine ⟨S.rank, hSord.toZFSet_rank_eq.symm ▸ hSM, ?_⟩
  rintro ⟨g, hgM, hg⟩
  have hηEq : S.rank.toZFSet = S := hSord.toZFSet_rank_eq
  rw [hηEq] at hg
  let A := g.ran
  have hAM : A ∈ M := hZF.ran_mem hgM
  have hAsub : A ⊆ X := fun y hy ↦ by
    obtain ⟨a, hay⟩ := ZFSet.mem_ran_iff.mp hy
    exact (ZFSet.pair_mem_prod.mp (hg.1.1 hay)).2
  let R := (A.prod A).sep (fun p ↦ ∃ a b u v : M,
      a.val ∈ S ∧ b.val ∈ S ∧ a.val ∈ b.val ∧ ZFSet.pair a.val u.val ∈ g ∧
          ZFSet.pair b.val v.val ∈ g ∧
      p = ZFSet.pair u.val v.val)
  have hRM : R ∈ M :=
    (StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 3 ⟨S, hSM⟩).and <| (StDef.of_mem_const 2 ⟨S, hSM⟩).and <|
        (StDef.of_mem 3 2).and <| (stDef_pairMem_const htr ⟨g, hgM⟩ 3 1).and <|
        (stDef_pairMem_const htr ⟨g, hgM⟩ 2 0).and <|
        (isDef_isPair htr).relabel ![1, 0, 4])))).sep_mem htr hcomp (hrud.prod_mem hAM hAM)
  have hRsub : R ⊆ X.prod X := fun p hp ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hp).1
    exact ZFSet.pair_mem_prod.mpr ⟨hAsub hu, hAsub hv⟩
  have hIso : ZFSet.IsZFOrdRelIso g S A R := by
    refine ⟨hSord, ⟨fun p hp ↦ ?_, hg.1.2⟩, fun v hv ↦ ?_,
      fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
    · obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      exact ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_ran_iff.mpr ⟨a, hp⟩⟩
    · obtain ⟨a, hav⟩ := ZFSet.mem_ran_iff.mp hv
      exact ⟨a, (ZFSet.pair_mem_prod.mp (hg.1.1 hav)).1, hav⟩
    · refine ⟨fun h12 ↦ ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hv₁, hv₂⟩,
          ⟨u₁, htr.mem_of_mem hSM hu₁⟩, ⟨u₂, htr.mem_of_mem hSM hu₂⟩,
          ⟨v₁, htr.mem_of_mem hAM hv₁⟩, ⟨v₂, htr.mem_of_mem hAM hv₂⟩,
          hu₁, hu₂, h12, h1, h2, rfl⟩, fun hRmem ↦ ?_⟩
      obtain ⟨_, a, b, _, _, haS, hbS, hab, hagu, hbgv, hpEq⟩ := ZFSet.mem_sep.mp hRmem
      obtain ⟨hv1Eq, hv2Eq⟩ := ZFSet.pair_injective hpEq
      have haEq : a.val = u₁ := hg.2 a.val haS u₁ hu₁ v₁ (hv1Eq ▸ hagu) h1
      have hbEq : b.val = u₂ := hg.2 b.val hbS u₂ hu₂ v₂ (hv2Eq ▸ hbgv) h2
      exact haEq ▸ hbEq ▸ hab
  exact ZFSet.mem_irrefl S ((hSmem S).mpr ⟨A, mem_powersetIn_iff.mpr ⟨hAsub, hAM⟩,
    R, mem_powersetIn_iff.mpr ⟨hRsub, hRM⟩, g, hgM, hIso⟩)

/-- **Relational Choice** inside any transitive `ZFC`-model class `M`: every set relation
`R ∈ M` total from `A ∈ M` to `B ∈ M` admits a selector function `f ∈ M` with `f ⊆ R`. -/
theorem IsZFCModel.exists_choice_func (hM : M.IsZFCModel) {A B R : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) (hRM : R ∈ M)
    (htot : ∀ a ∈ A, ∃ b ∈ B, ZFSet.pair a b ∈ R) :
    ∃ f ∈ M, ZFSet.IsFunc A B f ∧ ∀ a b, ZFSet.pair a b ∈ f → ZFSet.pair a b ∈ R := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  let fiber : ZFSet.{u} → ZFSet.{u} := fun a ↦
    (({a} : ZFSet.{u}).prod B).sep (fun p ↦ p ∈ R)
  have hfibM : ∀ a ∈ M, fiber a ∈ M := fun a haM ↦
    (StDef.of_mem_const 0 ⟨R, hRM⟩).sep_mem htr hcomp (hrud.prod_mem (hrud.singleton_mem haM) hBM)
  have hdefFib : M.StDef 2 (fun xs ↦ ∀ p : M, p.val ∈ (xs 1).val ↔
      ∃ b : M, b.val ∈ B ∧ p.val = ZFSet.pair (xs 0).val b.val ∧ p.val ∈ R) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
    StDef.all ((StDef.of_mem 0 2).iff
      (StDef.ex ((StDef.of_mem_const 0 ⟨B, hBM⟩).and
        (((isDef_isPair htr).relabel ![2, 0, 1]).and (StDef.of_mem_const 1 ⟨R, hRM⟩)))))
  have hfibEq : ∀ a s : M, (∀ p : M, p.val ∈ s.val ↔
      ∃ b : M, b.val ∈ B ∧ p.val = ZFSet.pair a.val b.val ∧ p.val ∈ R) ↔ s.val = fiber a.val :=
          fun a s ↦
    ⟨fun hs ↦ ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_sep]
      refine ⟨fun hp ↦ ?_, fun ⟨hpProd, hpR⟩ ↦ ?_⟩
      · obtain ⟨b, hbB, hpEq, hpR⟩ := (hs ⟨p, htr.mem_of_mem s.property hp⟩).mp hp
        exact ⟨(show p = ZFSet.pair a.val b.val from hpEq) ▸
          ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hbB⟩, hpR⟩
      · obtain ⟨u, hu, b, hbB, rfl⟩ := ZFSet.mem_prod.mp hpProd
        rw [ZFSet.mem_singleton.mp hu] at hpR ⊢
        exact (hs ⟨_, htr.mem_of_mem hRM hpR⟩).mpr ⟨⟨b, htr.mem_of_mem hBM hbB⟩, hbB, rfl, hpR⟩,
     fun hEq p ↦ by
      rw [hEq, ZFSet.mem_sep]
      refine ⟨fun ⟨hpProd, hpR⟩ ↦ ?_, fun ⟨b, hbB, hpEq, hpR⟩ ↦
        ⟨hpEq ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hbB⟩, hpR⟩⟩
      obtain ⟨u, hu, b, hbB, hpEq⟩ := ZFSet.mem_prod.mp hpProd
      exact ⟨⟨b, htr.mem_of_mem hBM hbB⟩, hbB, ZFSet.mem_singleton.mp hu ▸ hpEq, hpR⟩⟩
  obtain ⟨X, hXM, hX⟩ := hdefFib.replacement hZF.satisfiesReplacement hAM fun a _ ↦
    ⟨⟨_, hfibM a.val a.property⟩, (hfibEq a _).mpr rfl, fun s hs ↦ Subtype.ext ((hfibEq a s).mp hs)⟩
  have hneX : (∅ : ZFSet.{u}) ∉ X := fun h0 ↦ by
    obtain ⟨_, a, haA, hEq⟩ := (hX ∅).mp h0
    have h0Eq : (∅ : ZFSet.{u}) = fiber a.val := (hfibEq a ⟨∅, hrud.empty_mem⟩).mp hEq
    obtain ⟨b, hbB, habR⟩ := htot a.val haA
    exact ZFSet.notMem_empty (ZFSet.pair a.val b) (h0Eq.symm ▸ ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hbB⟩, habR⟩)
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice X hXM hneX
  let f := ch.ran
  refine ⟨f, hZF.ran_mem hchM, ⟨fun p hp ↦ ?_, fun a haA ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · obtain ⟨s, hsp⟩ := ZFSet.mem_ran_iff.mp hp
    have hsX := (ZFSet.pair_mem_prod.mp (hchF.1 hsp)).1
    obtain ⟨_, a, haA, hEq⟩ := (hX s).mp hsX
    have hsEq : s = fiber a.val := (hfibEq a ⟨s, htr.mem_of_mem hXM hsX⟩).mp hEq
    have hpfib := hsEq ▸ hchMem s hsX p hsp
    obtain ⟨u, hu, b, hbB, rfl⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hpfib).1
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mp hu ▸ haA, hbB⟩
  · have haM := htr.mem_of_mem hAM haA
    have hsX : fiber a ∈ X := (hX _).mpr ⟨hfibM a haM, ⟨a, haM⟩, haA,
      (hfibEq ⟨a, haM⟩ ⟨_, hfibM a haM⟩).mpr rfl⟩
    obtain ⟨p0, hp0, hp0u⟩ := hchF.2 (fiber a) hsX
    have hp0fib := hchMem _ hsX p0 hp0
    obtain ⟨u, hu, b, hbB, hp0Eq⟩ := ZFSet.mem_prod.mp (ZFSet.mem_sep.mp hp0fib).1
    rw [ZFSet.mem_singleton.mp hu] at hp0Eq
    refine ⟨b, ZFSet.mem_ran_iff.mpr ⟨fiber a, hp0Eq ▸ hp0⟩, fun b' hb' ↦ ?_⟩
    obtain ⟨s', hs'⟩ := ZFSet.mem_ran_iff.mp hb'
    have hs'X := (ZFSet.pair_mem_prod.mp (hchF.1 hs')).1
    obtain ⟨_, a', _, hEq'⟩ := (hX s').mp hs'X
    have hs'Eq : s' = fiber a'.val := (hfibEq a' ⟨s', htr.mem_of_mem hXM hs'X⟩).mp hEq'
    have hmem' := hs'Eq ▸ hchMem s' hs'X _ hs'
    have haEq : a = a'.val :=
      ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp (ZFSet.mem_sep.mp hmem').1).1
    have hs'Eq' : s' = fiber a := hs'Eq.trans (haEq ▸ rfl)
    exact (ZFSet.pair_injective ((hp0u _ (hs'Eq' ▸ hs')).trans hp0Eq)).2
  · obtain ⟨s, hsp⟩ := ZFSet.mem_ran_iff.mp hab
    have hsX := (ZFSet.pair_mem_prod.mp (hchF.1 hsp)).1
    obtain ⟨_, a', _, hEq⟩ := (hX s).mp hsX
    have hsEq : s = fiber a'.val := (hfibEq a' ⟨s, htr.mem_of_mem hXM hsX⟩).mp hEq
    exact (ZFSet.mem_sep.mp (hsEq ▸ hchMem s hsX _ hsp)).2

/-- **Internal Zermelo Well-Ordering Theorem**: every set `X ∈ M` in a transitive `ZFC`-model
class `M` admits a bijection in `M` with some von Neumann ordinal `α.toZFSet ∈ M`. -/
theorem IsZFCModel.exists_wellOrder (hM : M.IsZFCModel) {X : ZFSet.{u}} (hXM : X ∈ M) :
    ∃ α : Ordinal.{u}, α.toZFSet ∈ M ∧ ∃ f ∈ M, ZFSet.IsZFBijection α.toZFSet X f := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  obtain ⟨η, hηM, hηNoInj⟩ := hZF.exists_hartogs hXM
  let P := (M.powersetIn X).sep (fun s ↦ s ≠ ∅)
  have hPM : P ∈ M := (StDef.congr (fun xs ↦ by simp [Subtype.ext_iff])
    (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not).sep_mem htr hcomp (hZF.powersetIn_mem hXM)
  have hneP : (∅ : ZFSet.{u}) ∉ P := fun h ↦ (ZFSet.mem_sep.mp h).2 rfl
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice P hPM hneP
  let Step : M → M → M → Prop := fun _ g y ↦
    (X \ g.val.ran = ∅ ∧ y.val = X) ∨ (X \ g.val.ran ≠ ∅ ∧ ZFSet.pair (X \ g.val.ran) y.val ∈ ch)
  have hdefRem : M.StDef 2 (fun xs ↦ (xs 1).val = X \ (xs 0).val.ran) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun h ↦ ⟨⟨_, hZF.ran_mem (xs 0).property⟩, rfl, h⟩, fun ⟨r, hr, h⟩ ↦ hr ▸ h⟩) <|
    StDef.ex (((isDef_isRan htr).relabel ![1, 0]).and
      (((isDef_isSdiff htr).fix ⟨X, hXM⟩).relabel ![0, 2]))
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) :=
    StDef.congr (fun xs ↦ by
      simp only [Step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Subtype.ext_iff]
      refine ⟨fun h ↦ ⟨⟨X \ (xs 1).val.ran, hrud.sdiff_mem hXM (hZF.ran_mem
          (xs 1).property)⟩, rfl, h⟩,
        fun ⟨r, hr, h⟩ ↦ hr ▸ h⟩) <|
    StDef.ex ((hdefRem.relabel ![2, 0]).and
      (((StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and (StDef.of_const_eq 3 ⟨X, hXM⟩)).or
        ((StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not.and
          (stDef_pairMem_const htr ⟨ch, hchM⟩ 0 3))))
  have hStep : ∀ (α : Ordinal.{u}) (hα : α < η) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hηM⟩ g →
      ∃! y : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hηM⟩ g y := fun _ _ g _ ↦ by
    by_cases hrem : X \ g.val.ran = ∅
    · refine ⟨⟨X, hXM⟩, Or.inl ⟨hrem, rfl⟩, fun y hy ↦ Subtype.ext ?_⟩
      exact hy.elim (·.2) (fun h ↦ (h.1 hrem).elim)
    · have hremP : X \ g.val.ran ∈ P := ZFSet.mem_sep.mpr
        ⟨mem_powersetIn_iff.mpr ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
          hrud.sdiff_mem hXM (hZF.ran_mem g.property)⟩, hrem⟩
      obtain ⟨y, hy, hyu⟩ := hchF.2 _ hremP
      refine ⟨⟨y, pair_right_mem htr (htr.mem_of_mem hchM hy)⟩, Or.inr ⟨hrem, hy⟩,
        fun y' hy' ↦ Subtype.ext ?_⟩
      exact hy'.elim (fun h ↦ (hrem h.1).elim) (fun h ↦ hyu y'.val h.2)
  obtain ⟨F, hF, _⟩ := hZF.transfiniteRecursion hηM hStepDef hStep
  have hFdom : F.val.dom = η.toZFSet := hF.2.2.1
  have hStepAt : ∀ α < η, ∀ y, ZFSet.pair α.toZFSet y ∈ F.val →
      (X \ (ZFSet.funcRestrict F.val α.toZFSet).ran = ∅ ∧ y = X) ∨
      (X \ (ZFSet.funcRestrict F.val α.toZFSet).ran ≠ ∅ ∧
        ZFSet.pair (X \ (ZFSet.funcRestrict F.val α.toZFSet).ran) y ∈ ch) := fun α hα y hy ↦
    hF.2.2.2 ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hηM⟩
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα)
      ⟨ZFSet.funcRestrict F.val α.toZFSet, hZF.funcRestrict_mem F.property
          (hZF.stToZFSet_mm_ofle hα.le hηM)⟩
      ⟨y, pair_right_mem htr (htr.mem_of_mem F.property hy)⟩ rfl hy
  have hInjOf : ∀ β ≤ η, (∀ α < β, ZFSet.pair α.toZFSet X ∉ F.val) →
      ZFSet.IsZFInjection β.toZFSet X (ZFSet.funcRestrict F.val β.toZFSet) := fun β hβη hnoX ↦ by
    have hsub : β.toZFSet ⊆ F.val.dom := fun a ha ↦ by
      rw [hFdom]
      obtain ⟨γ, hγβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγβ.trans_le hβη)
    have hvalX : ∀ α < β, ∀ y, ZFSet.pair α.toZFSet y ∈ F.val →
        y ∈ X \ (ZFSet.funcRestrict F.val α.toZFSet).ran := fun α hαβ y hy ↦ by
      rcases hStepAt α (hαβ.trans_le hβη) y hy with ⟨_, rfl⟩ | ⟨hne, hch⟩
      · exact (hnoX α hαβ hy).elim
      · exact hchMem _ (ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr
          ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
            hrud.sdiff_mem hXM (hZF.ran_mem (hZF.funcRestrict_mem F.property
              (hZF.stToZFSet_mm_ofle (hαβ.le.trans hβη) hηM)))⟩, hne⟩) y hch
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ ?_⟩
    · obtain ⟨hpF, a, haβ, y, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hp
      obtain ⟨α, hαβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp haβ
      exact ZFSet.pair_mem_prod.mpr ⟨haβ, (ZFSet.mem_sdiff.mp (hvalX α hαβ y hpF)).1⟩
    · obtain ⟨y, hy⟩ := ZFSet.mem_dom_iff.mp (hsub ha)
      exact ⟨y, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hy, ha⟩,
        fun w hw ↦ hF.2.1.2 a w y (ZFSet.pair_mem_funcRestrict_iff.mp hw).1 hy⟩
    · obtain ⟨α₁, hα₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
      obtain ⟨α₂, hα₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
      have h1F := (ZFSet.pair_mem_funcRestrict_iff.mp h1).1
      have h2F := (ZFSet.pair_mem_funcRestrict_iff.mp h2).1
      rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
      · exfalso
        exact (ZFSet.mem_sdiff.mp (hvalX α₂ hα₂ b h2F)).2 (ZFSet.mem_ran_iff.mpr
          ⟨α₁.toZFSet, ZFSet.pair_mem_funcRestrict_iff.mpr
            ⟨h1F, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩⟩)
      · rfl
      · exfalso
        exact (ZFSet.mem_sdiff.mp (hvalX α₁ hα₁ b h1F)).2 (ZFSet.mem_ran_iff.mpr
          ⟨α₂.toZFSet, ZFSet.pair_mem_funcRestrict_iff.mpr
            ⟨h2F, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt⟩⟩)
  let S : Set Ordinal.{u} := {α : Ordinal.{u} | α < η ∧ ZFSet.pair α.toZFSet X ∈ F.val}
  have hSne : S.Nonempty := by
    by_contra hEmp
    have hno : ∀ α < η, ZFSet.pair α.toZFSet X ∉ F.val := fun α hα hpair ↦ hEmp ⟨α, hα, hpair⟩
    exact hηNoInj ⟨ZFSet.funcRestrict F.val η.toZFSet, hZF.funcRestrict_mem F.property hηM,
      hInjOf η le_rfl hno⟩
  let α : Ordinal.{u} := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
  obtain ⟨hαη, hαX⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
  have hαM : α.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hαη.le hηM
  have hnoα : ∀ β < α, ZFSet.pair β.toZFSet X ∉ F.val := fun β hβα hpair ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S ⟨hβα.trans hαη, hpair⟩ hβα
  have hInj := hInjOf α hαη.le hnoα
  refine ⟨α, hαM, ZFSet.funcRestrict F.val α.toZFSet, hZF.funcRestrict_mem F.property hαM,
    hInj.1, hInj.2, fun x hxX ↦ ?_⟩
  rcases hStepAt α hαη X hαX with ⟨hrem, _⟩ | ⟨hne, hch⟩
  · by_contra hnot
    have hxRem : x ∈ X \ (ZFSet.funcRestrict F.val α.toZFSet).ran :=
      ZFSet.mem_sdiff.mpr ⟨hxX, fun hran ↦ by
        obtain ⟨u, hux⟩ := ZFSet.mem_ran_iff.mp hran
        exact hnot ⟨u, (ZFSet.pair_mem_prod.mp (hInj.1.1 hux)).1, hux⟩⟩
    exact ZFSet.notMem_empty x (hrem ▸ hxRem)
  · exfalso
    have hXmem := hchMem _ (ZFSet.mem_sep.mpr ⟨mem_powersetIn_iff.mpr
      ⟨fun z hz ↦ (ZFSet.mem_sdiff.mp hz).1,
        hrud.sdiff_mem hXM (hZF.ran_mem (hZF.funcRestrict_mem F.property hαM))⟩, hne⟩) X hch
    exact ZFSet.mem_irrefl X (ZFSet.mem_sdiff.mp hXmem).1

/-! ### 3. Internal Cardinals, Cantor–Bernstein, and Cardinal Successors -/

/-- Collapsing a subset `Y ∈ M` of an ordinal `α.toZFSet ∈ M` to an ordinal `τ ≤ α`. -/
theorem IsZFModel.stExst_ord_relIso_eps (hZF : M.IsZFModel) {α : Ordinal.{u}} {Y : ZFSet.{u}}
    (hYM : Y ∈ M) (hY : Y ⊆ α.toZFSet) :
    ∃ τ ≤ α, τ.toZFSet ∈ M ∧ ∃ k ∈ M, ZFSet.IsZFOrdRelIso k τ.toZFSet Y
      ((Y.prod Y).sep (fun p ↦ ∃ u ∈ Y, ∃ v ∈ Y, p = ZFSet.pair u v ∧ u ∈ v)) := by
  let htr := hZF.isTransitiveClass
  let E := (Y.prod Y).sep (fun p ↦ ∃ u ∈ Y, ∃ v ∈ Y, p = ZFSet.pair u v ∧ u ∈ v)
  have hEM : E ∈ M := (StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨u, hu, v, hv, hp, huv⟩ ↦ ⟨⟨u, htr.mem_of_mem hYM hu⟩, hu,
      ⟨v, htr.mem_of_mem hYM hv⟩, hv, hp, huv⟩, fun ⟨u, hu, v, hv, hp, huv⟩ ↦
        ⟨u.val, hu, v.val, hv, hp, huv⟩⟩) <|
    StDef.ex ((StDef.of_mem_const 0 ⟨Y, hYM⟩).and (StDef.ex ((StDef.of_mem_const 0 ⟨Y, hYM⟩).and
      (((isDef_isPair htr).relabel ![1, 0, 2]).and (StDef.of_mem 1 0)))))).sep_mem htr
      hZF.satisfiesComprehension (hZF.isRudimentaryClosed.prod_mem hYM hYM)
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
  obtain ⟨τ, hτM, k, hkM, hk⟩ := hZF.stExst_ord_relIso hYM hEM hwo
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

/-- Inside any transitive `ZF`-model class `M`, an `M`-cardinal `κ` cannot inject into any smaller
ordinal `α < κ`. -/
theorem IsZFModel.stNot_exists_isZFInjection_of_isInnerModelCrdnal (hZF : M.IsZFModel)
    {κ α : Ordinal.{u}} (hκ : M.IsInnerModelCardinal κ) (hα : α < κ) :
    ¬ ∃ f ∈ M, ZFSet.IsZFInjection κ.toZFSet α.toZFSet f := by
  rintro ⟨f, hfM, hf⟩
  let Y := f.ran
  have hYM : Y ∈ M := hZF.ran_mem hfM
  have hYsub : Y ⊆ α.toZFSet := fun y hy ↦ by
    obtain ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
    exact (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).2
  obtain ⟨τ, hτα, hτM, k, hkM, hk⟩ := hZF.stExst_ord_relIso_eps hYM hYsub
  have hfBij : ZFSet.IsZFBijection κ.toZFSet Y f :=
    ⟨⟨fun p hp ↦ let ⟨a, ha, b, _, hpeq⟩ := ZFSet.mem_prod.mp (hf.1.1 hp)
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_ran_iff.mpr ⟨a, hpeq ▸ hp⟩⟩, hf.1.2⟩,
      hf.2, fun y hy ↦ let ⟨x, hxy⟩ := ZFSet.mem_ran_iff.mp hy
        ⟨x, (ZFSet.pair_mem_prod.mp (hf.1.1 hxy)).1, hxy⟩⟩
  exact hκ.2 τ (hτα.trans_lt hα)
    ⟨ZFSet.funcComp τ.toZFSet κ.toZFSet k (ZFSet.funcInv Y κ.toZFSet f),
    hZF.funcComp_mem hτM hYM hκ.1 hkM (hZF.funcInv_mem hκ.1 hYM hfM) hk.2.1.1,
    ZFSet.isZFBijection_funcComp hk.isZFBijection (ZFSet.isZFBijection_funcInv hfBij)⟩

/-- Every ordinal `γ.toZFSet ∈ M` is equinumerous in `M` with a unique `M`-cardinal `θ ≤ γ`. -/
theorem IsZFModel.exists_isInnerModelCardinal_bij_ord (hZF : M.IsZFModel) {γ : Ordinal.{u}}
    (hγM : γ.toZFSet ∈ M) :
    ∃ θ ≤ γ, M.IsInnerModelCardinal θ ∧ ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e := by
  let S : Set Ordinal.{u} := {θ : Ordinal.{u} | ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet γ.toZFSet e}
  have hidMem : γ ∈ S := ⟨ZFSet.funcId γ.toZFSet, hZF.funcId_mem hγM, ZFSet.isZFBijection_funcId _⟩
  let θ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hidMem⟩
  obtain ⟨e, heM, he⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S ⟨γ, hidMem⟩
  have hθγ : θ ≤ γ := not_lt.mp fun h ↦ WellFounded.not_lt_min _ S hidMem h
  have hθM : θ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hθγ hγM
  exact ⟨θ, hθγ, ⟨hθM, fun η hηθ ⟨g, hgM, hg⟩ ↦
    WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
      ⟨ZFSet.funcComp η.toZFSet γ.toZFSet g e,
        hZF.funcComp_mem (hZF.stToZFSet_mm_ofle hηθ.le hθM) hθM hγM hgM heM hg.1.1,
        ZFSet.isZFBijection_funcComp hg he⟩ hηθ⟩, e, heM, he⟩

/-- Every set `X ∈ M` in a transitive `ZFC`-model class `M` is equinumerous in `M` with some
`M`-cardinal `θ`. -/
theorem IsZFCModel.exists_isInnerModelCardinal_bij (hM : M.IsZFCModel) {X : ZFSet.{u}}
    (hXM : X ∈ M) :
    ∃ θ : Ordinal.{u}, M.IsInnerModelCardinal θ ∧ ∃ e ∈ M, ZFSet.IsZFBijection θ.toZFSet X e := by
  obtain ⟨α, hαM, f, hfM, hf⟩ := hM.exists_wellOrder hXM
  obtain ⟨θ, _, hθC, e, heM, he⟩ := hM.isZFModel.exists_isInnerModelCardinal_bij_ord hαM
  exact ⟨θ, hθC, ZFSet.funcComp θ.toZFSet X e f,
    hM.isZFModel.funcComp_mem hθC.1 hαM hXM heM hfM he.1.1,
    ZFSet.isZFBijection_funcComp he hf⟩

/-- **Internal Cantor–Bernstein Theorem** inside any transitive `ZFC`-model class `M`. -/
theorem IsZFCModel.cantorBernstein (hM : M.IsZFCModel) {X Y : ZFSet.{u}}
    (hXM : X ∈ M) (hYM : Y ∈ M)
    (hXY : ∃ f ∈ M, ZFSet.IsZFInjection X Y f)
    (hYX : ∃ g ∈ M, ZFSet.IsZFInjection Y X g) :
    M.HasModelEquinumerous X Y := by
  let hZF := hM.isZFModel
  obtain ⟨θ₁, hθ₁C, e₁, he₁M, he₁⟩ := hM.exists_isInnerModelCardinal_bij hXM
  obtain ⟨θ₂, hθ₂C, e₂, he₂M, he₂⟩ := hM.exists_isInnerModelCardinal_bij hYM
  obtain ⟨f, hfM, hf⟩ := hXY; obtain ⟨g, hgM, hg⟩ := hYX
  have h12 : θ₁ ≤ θ₂ := not_lt.mp fun hlt ↦
    hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hθ₁C hlt
      ⟨ZFSet.funcComp θ₁.toZFSet θ₂.toZFSet (ZFSet.funcComp θ₁.toZFSet Y e₁ f)
        (ZFSet.funcInv Y θ₂.toZFSet e₂),
       hZF.funcComp_mem hθ₁C.1 hYM hθ₂C.1
        (hZF.funcComp_mem hθ₁C.1 hXM hYM he₁M hfM he₁.1.1) (hZF.funcInv_mem hθ₂C.1 hYM he₂M)
        (ZFSet.isZFInjection_funcComp he₁.isZFInjection hf).1.1,
       ZFSet.isZFInjection_funcComp (ZFSet.isZFInjection_funcComp he₁.isZFInjection hf)
        (ZFSet.isZFBijection_funcInv he₂).isZFInjection⟩
  have h21 : θ₂ ≤ θ₁ := not_lt.mp fun hlt ↦
    hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hθ₂C hlt
      ⟨ZFSet.funcComp θ₂.toZFSet θ₁.toZFSet (ZFSet.funcComp θ₂.toZFSet X e₂ g)
        (ZFSet.funcInv X θ₁.toZFSet e₁),
       hZF.funcComp_mem hθ₂C.1 hXM hθ₁C.1
        (hZF.funcComp_mem hθ₂C.1 hYM hXM he₂M hgM he₂.1.1) (hZF.funcInv_mem hθ₁C.1 hXM he₁M)
        (ZFSet.isZFInjection_funcComp he₂.isZFInjection hg).1.1,
       ZFSet.isZFInjection_funcComp (ZFSet.isZFInjection_funcComp he₂.isZFInjection hg)
        (ZFSet.isZFBijection_funcInv he₁).isZFInjection⟩
  obtain rfl : θ₁ = θ₂ := le_antisymm h12 h21
  exact ⟨hXM, hYM, ZFSet.funcComp X Y (ZFSet.funcInv X θ₁.toZFSet e₁) e₂,
    hZF.funcComp_mem hXM hθ₁C.1 hYM (hZF.funcInv_mem hθ₁C.1 hXM he₁M) he₂M
      (ZFSet.isZFBijection_funcInv he₁).1.1,
    ZFSet.isZFBijection_funcComp (ZFSet.isZFBijection_funcInv he₁) he₂⟩

/-- Every ordinal `α.toZFSet ∈ M` in a transitive `ZF`-model class `M` is strictly below some
`M`-cardinal. -/
theorem IsZFModel.exists_isInnerModelCardinal_gt (hZF : M.IsZFModel) {α : Ordinal.{u}}
    (hαM : α.toZFSet ∈ M) : ∃ γ : Ordinal.{u}, α < γ ∧ M.IsInnerModelCardinal γ := by
  obtain ⟨η, hηM, hηNoInj⟩ := hZF.exists_hartogs hαM
  obtain ⟨θ, hθη, hθC, e, heM, he⟩ := hZF.exists_isInnerModelCardinal_bij_ord hηM
  refine ⟨θ, lt_of_not_ge fun hθα ↦ hηNoInj ?_, hθC⟩
  have hinv := ZFSet.isZFBijection_funcInv he
  exact ⟨ZFSet.funcInv η.toZFSet θ.toZFSet e, hZF.funcInv_mem hθC.1 hηM heM,
    hinv.isZFInjection.mono_codomain fun u hu ↦ by
      obtain ⟨β, hβθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβθ.trans_le hθα)⟩

/-- Specification of the internal cardinal successor `(α^+)^M` in any transitive `ZF`-model `M`. -/
theorem IsZFModel.stInnrModelOrdSucc_spc (hZF : M.IsZFModel) {α : Ordinal.{u}}
    (hαM : α.toZFSet ∈ M) :
    α < M.innerModelOrdSucc α ∧ M.IsInnerModelCardinal (M.innerModelOrdSucc α) ∧
      ∀ γ, α < γ → M.IsInnerModelCardinal γ → M.innerModelOrdSucc α ≤ γ := by
  have hne : {γ : Ordinal.{u} | α < γ ∧ M.IsInnerModelCardinal γ}.Nonempty :=
    hZF.exists_isInnerModelCardinal_gt hαM
  rw [innerModelOrdSucc_eq_sInf hne]
  exact ⟨(csInf_mem hne).1, (csInf_mem hne).2, fun _ h1 h2 ↦ csInf_le' ⟨h1, h2⟩⟩

/-- Any ordinal `β < (α^+)^M` injects in `M` into `α.toZFSet`. -/
theorem IsZFModel.stExst_isZFInjection_of_lt_innerModelOrdSucc (hZF : M.IsZFModel)
    {α β : Ordinal.{u}} (hαM : α.toZFSet ∈ M) (hβ : β < M.innerModelOrdSucc α) :
    ∃ f ∈ M, ZFSet.IsZFInjection β.toZFSet α.toZFSet f := by
  have hspec := hZF.stInnrModelOrdSucc_spc hαM
  have hβM : β.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hβ.le hspec.2.1.1
  obtain ⟨θ, hθβ, hθC, e, heM, he⟩ := hZF.exists_isInnerModelCardinal_bij_ord hβM
  have hθα : θ ≤ α := not_lt.mp fun hlt ↦ hβ.not_ge ((hspec.2.2 θ hlt hθC).trans hθβ)
  have hinv := ZFSet.isZFBijection_funcInv he
  exact ⟨ZFSet.funcInv β.toZFSet θ.toZFSet e, hZF.funcInv_mem hθC.1 hβM heM,
    hinv.isZFInjection.mono_codomain fun u hu ↦ by
      obtain ⟨γ, hγθ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hγθ.trans_le hθα)⟩

/-- Specification of `M.modelOmegaOne` in any transitive `ZF`-model class `M`. -/
theorem IsZFModel.modelOmegaOne_spec (hZF : M.IsZFModel) :
    Ordinal.omega0 < M.modelOmegaOne ∧ M.IsInnerModelCardinal M.modelOmegaOne ∧
      ∀ γ, Ordinal.omega0 < γ → M.IsInnerModelCardinal γ → M.modelOmegaOne ≤ γ :=
  hZF.stInnrModelOrdSucc_spc hZF.stOmg0_toZFSet_mem

/-- In any transitive `ZFC`-model class `M`, `M.IsModelCountable x` is equivalent to `x ∈ M`
injecting in `M` into some ordinal `α < M.modelOmegaOne`. -/
theorem IsZFCModel.isModelCountable_iff_lt_modelOmegaOne (hM : M.IsZFCModel) {x : ZFSet.{u}} :
    M.IsModelCountable x ↔
      x ∈ M ∧ ∃ α < M.modelOmegaOne, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f := by
  let hZF := hM.isZFModel
  refine ⟨fun ⟨hxM, f, hfM, hf⟩ ↦ ⟨hxM, Ordinal.omega0, hZF.modelOmegaOne_spec.1, f, hfM, hf⟩,
    fun ⟨hxM, α, hα, f, hfM, hf⟩ ↦ ?_⟩
  obtain ⟨g, hgM, hg⟩ := hZF.stExst_isZFInjection_of_lt_innerModelOrdSucc hZF.stOmg0_toZFSet_mem hα
  have hαM : α.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hα.le hZF.modelOmegaOne_spec.2.1.1
  exact ⟨hxM, ZFSet.funcComp x Ordinal.omega0.toZFSet f g,
    hZF.funcComp_mem hxM hαM hZF.stOmg0_toZFSet_mem hfM hgM hf.1.1,
    ZFSet.isZFInjection_funcComp hf hg⟩

/-- Characterization of `M.HasModelCCC` in terms of `M.IsModelCountable` inside any transitive
`ZFC`-model class `M`. -/
theorem IsZFCModel.hasModelCCC_iff_countable (hM : M.IsZFCModel) {pSet leSet one : ZFSet.{u}} :
    M.HasModelCCC pSet leSet one ↔
      ZFSet.IsZFForcingPoset pSet leSet one ∧ pSet ∈ M ∧ leSet ∈ M ∧ one ∈ M ∧
      ∀ A ∈ M, A ⊆ pSet →
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q →
          ¬ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) →
        M.IsModelCountable A := by
  rw [hasModelCCC_iff, hasModelChainCondition_iff]
  refine ⟨fun ⟨hP, hpM, hleM, honeM, _, hcc⟩ ↦ ⟨hP, hpM, hleM, honeM, fun A hAM hAsub hanti ↦
      hM.isModelCountable_iff_lt_modelOmegaOne.mpr ⟨hAM, hcc A hAM hAsub hanti⟩⟩,
    fun ⟨hP, hpM, hleM, honeM, hcnt⟩ ↦
      ⟨hP, hpM, hleM, honeM, hM.isZFModel.modelOmegaOne_spec.2.1, fun A hAM hAsub hanti ↦
        (hM.isModelCountable_iff_lt_modelOmegaOne.mp (hcnt A hAM hAsub hanti)).2⟩⟩

end WellOrderCore

end ZFClass
