module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.MostowskiCollapse

/-!
# Regularity of Inner-Model Cardinal Successors

Regularity (under standard Lean axioms) of inner-model cardinal successors $(\mu^+)^M$ for every
infinite cardinal $\mu$ inside a transitive inner model `M : ZFClass.{u}` of $\mathrm{ZFC}$
(using Gödel pairing `PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self` from
`MostowskiCollapse`):
1. **Regularity of $(\mu^+)^M$**: for every infinite cardinal $\mu$, the inner-model cardinal
   successor `(μ^+)^M = M.innerModelCardSucc μ` is a regular cardinal in `M`
   (`ZFClass.IsInnerModelZFC.isInnerModelRegularCardinal_innerModelCardSucc`).
2. **Cofinal subsets of $(\mu^+)^M$**: every cofinal subset `Y ∈ M` of `(μ^+)^M` admits a
   set-theoretic bijection with `(μ^+)^M` inside `M`
   (`ZFClass.IsInnerModelZFC.exists_isZFBijection_of_cofinal_innerModelCardSucc`).

## Main declarations
* `ZFClass.IsInnerModelZFC.isInnerModelRegularCardinal_innerModelCardSucc`
* `ZFClass.IsInnerModelZFC.exists_isZFBijection_of_cofinal_innerModelCardSucc`
-/

public section

universe u

open Cardinal Order Ordinal

namespace ZFClass

/-- Every successor cardinal `(μ^+)^M` of an infinite cardinal `μ` is regular in a
$\mathrm{ZFC}$ inner model `M`. -/
theorem IsInnerModelZFC.isInnerModelRegularCardinal_innerModelCardSucc {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    M.IsInnerModelRegularCardinal (M.innerModelCardSucc μ) := by
  let htr := hM.isInnerModel.isTransitiveClass; let hrud := hM.isInnerModel.isRudimentaryClosed
  let hcomp := hM.isInnerModel.satisfiesComprehension; let hord := hM.isInnerModel.toZFSet_mem
  let lam := M.innerModelCardSucc μ
  have hωμ : Ordinal.omega0 ≤ μ.ord := by
    simpa [Cardinal.ord_aleph0] using Cardinal.ord_le_ord.mpr hμ
  have hμlam := lt_innerModelOrdSucc_of_forall_ord hord μ.ord
  have hlamCard := isInnerModelCardinal_innerModelOrdSucc_of_forall_ord hord μ.ord
  have hlamLim := PaperLib.ZFClass.IsInnerModelZFC.isSuccLimit_of_isInnerModelCardinal hM
    (hωμ.trans hμlam.le) hlamCard
  refine isInnerModelRegularCardinal_iff.mpr
    ⟨hωμ.trans hμlam.le, hlamCard, fun γ hγlam ⟨f, hfM, hff, hcof⟩ ↦ ?_⟩
  obtain ⟨h, hhM, hh⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_isZFInjection_of_lt_innerModelOrdSucc hM hγlam
  obtain ⟨π, hπM, hπ⟩ := PaperLib.ZFClass.IsZFModel.exists_isZFInjection_prod_self
    hM.isInnerModel.isZFModel hωμ (isInnerModelCardinal_ord μ (hord _))
  let Ptot := (lam.toZFSet.prod μ.ord.toZFSet).powerset.sep (· ∈ M)
  have hPtotM : Ptot ∈ M :=
    hM.isInnerModel.satisfiesPowerset _ (hrud.prod_mem (hord lam) (hord μ.ord))
  let injSet : ZFSet.{u} → ZFSet.{u} := fun a ↦ (({a} : ZFSet.{u}).prod Ptot).sep fun p ↦
    ∃ c g : M, ZFSet.pair a c.val ∈ f ∧ g.val ∈ Ptot ∧ p = ZFSet.pair a g.val ∧
      ZFSet.IsZFInjection (insert c.val c.val) μ.ord.toZFSet g.val
  have hdefItem : M.IsClassDefinable 2 (fun xs ↦ ∃ c g : M, ZFSet.pair (xs 0).val c.val ∈ f ∧
      g.val ∈ Ptot ∧ (xs 1).val = ZFSet.pair (xs 0).val g.val ∧
        ZFSet.IsZFInjection (insert c.val c.val) μ.ord.toZFSet g.val) :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨c, g, h1, h2, h3, h4⟩ ↦ ⟨c, g, ⟨insert c.val c.val, hrud.insert_mem c.property
          c.property⟩,
          h1, h2, h3, rfl, h4⟩, fun ⟨c, g, _, h1, h2, h3, hs, h4⟩ ↦ ⟨c, g, h1, h2, h3, hs ▸ h4⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex <|
      (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 3 2).and <|
      (IsClassDefinable.of_mem_const 1 ⟨Ptot, hPtotM⟩).and <|
      ((isClassDefinable_isPair htr).relabel ![3, 1, 4]).and <|
      ((isClassDefinable_isInsert htr).relabel ![2, 2, 0]).and <|
      (((isClassDefinable_isZFInjection htr).relabel ![1, 0, 2]).fix ⟨_, hord μ.ord⟩).relabel
        ![0, 1]))
  have hinjSetM : ∀ a : M, a.val ∈ γ.toZFSet → injSet a.val ∈ M := fun a _ ↦
    (hdefItem.fix a).sep_mem htr hcomp (hrud.prod_mem (hrud.singleton_mem a.property) hPtotM)
  have hdefX : M.IsClassDefinable 2 (fun xs ↦ ∀ p : M, p.val ∈ (xs 1).val ↔
      ∃ c g : M, ZFSet.pair (xs 0).val c.val ∈ f ∧ g.val ∈ Ptot ∧
          p.val = ZFSet.pair (xs 0).val g.val ∧
        ZFSet.IsZFInjection (insert c.val c.val) μ.ord.toZFSet g.val) :=
    IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply]) <|
      IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff (hdefItem.relabel ![1, 0]))
  have hXeq : ∀ (a s : M), (∀ p : M, p.val ∈ s.val ↔
      ∃ c g : M, ZFSet.pair a.val c.val ∈ f ∧ g.val ∈ Ptot ∧ p.val = ZFSet.pair a.val g.val ∧
        ZFSet.IsZFInjection (insert c.val c.val) μ.ord.toZFSet g.val) ↔ s.val = injSet a.val :=
            fun a s ↦
    ⟨fun hs ↦ ZFSet.ext fun p ↦ by
      rw [ZFSet.mem_sep]
      exact ⟨fun hp ↦ let ⟨c, g, h1, h2, h3, h4⟩ := (hs ⟨p, htr.mem_of_mem s.property hp⟩).mp hp
        ⟨(show p = _ from h3).symm ▸ ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, h2⟩,
          c, g, h1, h2, h3, h4⟩, fun ⟨_, c, g, h1, h2, h3, h4⟩ ↦
        (hs ⟨p, h3 ▸ hrud.pair_mem a.property g.property⟩).mpr ⟨c, g, h1, h2, h3, h4⟩⟩, fun hEq p
            ↦ by
      rw [hEq, ZFSet.mem_sep]
      exact ⟨(·.2), fun ⟨c, g, h1, h2, h3, h4⟩ ↦ ⟨h3 ▸ ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_singleton.mpr rfl, h2⟩, c, g, h1, h2, h3, h4⟩⟩⟩
  obtain ⟨X, hXM, hX⟩ := hdefX.replacement hM.isInnerModel.satisfiesReplacement (hord γ) fun a ha ↦
    ⟨⟨_, hinjSetM a ha⟩, (hXeq a _).mpr rfl, fun s hs ↦ Subtype.ext ((hXeq a s).mp hs)⟩
  have hEmptyNotX : (∅ : ZFSet.{u}) ∉ X := fun h0 ↦ by
    obtain ⟨_, a, ha, haEq⟩ := (hX ∅).mp h0; obtain ⟨c, hac, _⟩ := hff.2 a.val ha
    obtain ⟨β, hβlam, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.pair_mem_prod.mp (hff.1 hac)).2
    have hβ1 := hlamLim.succ_lt hβlam
    obtain ⟨g, hgM, hg⟩ :=
      PaperLib.ZFClass.IsInnerModelZFC.exists_isZFInjection_of_lt_innerModelOrdSucc hM hβ1
    have hgP : g ∈ Ptot := ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr fun p hp ↦
      let ⟨u, hu, v, hv, e⟩ := ZFSet.mem_prod.mp (hg.1.1 hp)
      e ▸ ZFSet.pair_mem_prod.mpr ⟨(ZFSet.isOrdinal_toZFSet lam).isTransitive.mem_trans hu
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ1), hv⟩, hgM⟩
    have h0Eq : (∅ : ZFSet.{u}) = injSet a.val := (hXeq a ⟨∅, hrud.empty_mem⟩).mp haEq
    exact ZFSet.notMem_empty (ZFSet.pair a.val g) (h0Eq.symm ▸
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, hgP⟩,
        ⟨_, hord β⟩, ⟨g, hgM⟩, hac, hgP, rfl, Ordinal.toZFSet_add_one β ▸ hg⟩)
  obtain ⟨ch, hchM, hchF, hchMem⟩ := hM.satisfiesChoice X hXM hEmptyNotX
  let Q := μ.ord.toZFSet.prod μ.ord.toZFSet
  have hQM : Q ∈ M := hrud.prod_mem (hord μ.ord) (hord μ.ord)
  let Phi := (lam.toZFSet.prod Q).sep fun p ↦
    ∃ b a c s g u v : M, b.val ∈ lam.toZFSet ∧ a.val ∈ γ.toZFSet ∧ ZFSet.pair a.val c.val ∈ f ∧
      (b.val = c.val ∨ b.val ∈ c.val) ∧
      (∀ a' c' : M, a'.val ∈ a.val → ZFSet.pair a'.val c'.val ∈ f →
          b.val ≠ c'.val ∧ b.val ∉ c'.val) ∧
      s.val ∈ X ∧ ZFSet.pair s.val (ZFSet.pair a.val g.val) ∈ ch ∧
      ZFSet.pair a.val u.val ∈ h ∧ ZFSet.pair b.val v.val ∈ g.val ∧
          p = ZFSet.pair b.val (ZFSet.pair u.val v.val)
  have hPhiM : Phi ∈ M := by
    have hmin : M.IsClassDefinable 2 (fun xs ↦ ∀ a' c' : M, a'.val ∈ (xs 1).val →
        ZFSet.pair a'.val c'.val ∈ f → (xs 0).val ≠ c'.val ∧ (xs 0).val ∉ c'.val) :=
      IsClassDefinable.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
      IsClassDefinable.all (IsClassDefinable.all ((IsClassDefinable.of_mem 1 3).imp
        ((isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 1 0).imp
          ((IsClassDefinable.of_eq 2 0).not.and (IsClassDefinable.of_mem 2 0).not))))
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
    exact (IsClassDefinable.congr (fun xs ↦ by simp [Function.comp_apply, Subtype.ext_iff]) <|
      IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
        (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex <|
        (IsClassDefinable.of_mem_const 6 ⟨_, hord lam⟩).and <|
        (IsClassDefinable.of_mem_const 5 ⟨_, hord γ⟩).and <|
        (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 5 4).and <|
        ((IsClassDefinable.of_eq 6 4).or (IsClassDefinable.of_mem 6 4)).and <|
        (hmin.relabel ![6, 5]).and <|
        (IsClassDefinable.of_mem_const 3 ⟨X, hXM⟩).and <| (hchp.relabel ![3, 5, 2]).and <|
        (isClassDefinable_pairMem_const htr ⟨h, hhM⟩ 5 1).and <|
        ((isClassDefinable_pairMem htr).relabel ![6, 0, 2]).and <|
        (hp3.relabel ![6, 1, 0, 7])))))))).sep_mem htr hcomp (hrud.prod_mem (hord lam) hQM)
  have hPhiInj : ZFSet.IsZFInjection lam.toZFSet Q Phi := by
    have hchUniq : ∀ {a s g}, a ∈ γ.toZFSet → s ∈ X → ZFSet.pair s (ZFSet.pair a g) ∈ ch →
        s = injSet a ∧ g ∈ Ptot ∧ ∃ c, ZFSet.pair a c ∈ f ∧
          ZFSet.IsZFInjection (insert c c) μ.ord.toZFSet g := fun {a s g} _ hs hsch ↦ by
      have hmem := hchMem s hs _ hsch; obtain ⟨_, a', _, hEq⟩ := (hX s).mp hs
      have hsEq : s = injSet a'.val := (hXeq a' ⟨s, htr.mem_of_mem hXM hs⟩).mp hEq
      rw [hsEq, ZFSet.mem_sep] at hmem; obtain ⟨_, c, g', hac, hg'P, hpEq, hg'Inj⟩ := hmem
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpEq; exact ⟨hsEq, hg'P, c.val, hac, hg'Inj⟩
    refine ⟨⟨fun p hp ↦ (ZFSet.mem_sep.mp hp).1, fun b hb ↦ ?_⟩, fun _ _ _ _ _ h1 h2 ↦ ?_⟩
    · let S : Set Ordinal.{u} := {ξ : Ordinal.{u} | ξ < γ ∧ ∃ c ∈ lam.toZFSet,
          ZFSet.pair ξ.toZFSet c ∈ f ∧ (b = c ∨ b ∈ c)}
      have hne : S.Nonempty := let ⟨a, ha, c, hc, hac, hbc⟩ := hcof b hb
        let ⟨ξ, hξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha; ⟨ξ, hξ, c, hc, e ▸ hac, hbc⟩
      let ξ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hne
      obtain ⟨hξγ, c, hc, hξc, hbc⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hne
      have hξm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hξγ
      have hsX : injSet ξ.toZFSet ∈ X := (hX _).mpr ⟨hinjSetM ⟨_, hord ξ⟩ hξm, ⟨_, hord ξ⟩, hξm,
        (hXeq ⟨_, hord ξ⟩ ⟨_, hinjSetM ⟨_, hord ξ⟩ hξm⟩).mpr rfl⟩
      obtain ⟨p0, hp0, _⟩ := hchF.2 (injSet ξ.toZFSet) hsX
      obtain ⟨_, c', g, hξc', _, rfl, hgInj⟩ := ZFSet.mem_sep.mp (hchMem _ hsX _ hp0)
      rw [(hff.2 _ hξm).unique hξc' hξc] at hgInj
      obtain ⟨u, hξu, _⟩ := hh.1.2 ξ.toZFSet hξm
      have huμ := (ZFSet.pair_mem_prod.mp (hh.1.1 hξu)).2
      have hbIns : b ∈ insert c c := ZFSet.mem_insert_iff.mpr hbc
      obtain ⟨v, hbv, _⟩ := hgInj.1.2 b hbIns
      have hvμ := (ZFSet.pair_mem_prod.mp (hgInj.1.1 hbv)).2
      have hminξ : ∀ a' c' : M, a'.val ∈ ξ.toZFSet → ZFSet.pair a'.val c'.val ∈ f →
          b ≠ c'.val ∧ b ∉ c'.val := fun a' c' ha' ha'c' ↦
        let ⟨η, hηξ, e⟩ := Ordinal.mem_toZFSet_iff.mp ha'
        let hc'l := (ZFSet.pair_mem_prod.mp (hff.1 ha'c')).2
        ⟨fun he ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hηξ.trans hξγ, c'.val, hc'l, e ▸ ha'c', Or.inl he⟩ hηξ,
         fun hm ↦ WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
          ⟨hηξ.trans hξγ, c'.val, hc'l, e ▸ ha'c', Or.inr hm⟩ hηξ⟩
      refine ⟨ZFSet.pair u v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
          ⟨hb, ZFSet.pair_mem_prod.mpr ⟨huμ, hvμ⟩⟩,
        ⟨b, htr.mem_of_mem (hord lam) hb⟩, ⟨_, hord ξ⟩, ⟨c, htr.mem_of_mem (hord lam) hc⟩,
        ⟨_, hinjSetM ⟨_, hord ξ⟩ hξm⟩, g, ⟨u, htr.mem_of_mem (hord μ.ord) huμ⟩,
        ⟨v, htr.mem_of_mem (hord μ.ord) hvμ⟩, hb, hξm, hξc, hbc, hminξ, hsX, hp0, hξu, hbv, rfl⟩,
        fun q hq ↦ ?_⟩
      obtain ⟨_, _, a', c'', s', g', _, _, _, ha', ha'c'', hbc'', hmin', hs', hch', ha'u', hb'v',
        hpEq⟩ := ZFSet.mem_sep.mp hq
      obtain ⟨hbEq, hqEq⟩ := ZFSet.pair_injective hpEq; rw [← hbEq] at hbc'' hmin' hb'v'
      have haEq : a'.val = ξ.toZFSet := by
        obtain ⟨η, _, ha'Eq⟩ := Ordinal.mem_toZFSet_iff.mp ha'
        rcases lt_trichotomy η ξ with hlt | rfl | hgt
        · have hm := hminξ a' c'' (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) ha'c''
          exact (hbc''.elim hm.1 hm.2).elim
        · exact ha'Eq.symm
        · have hm := hmin' ⟨_, hord ξ⟩ ⟨c, htr.mem_of_mem (hord lam) hc⟩
            (ha'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) hξc
          exact (hbc.elim hm.1 hm.2).elim
      have hs'Eq := (hchUniq ha' hs' hch').1; rw [haEq] at hs'Eq hch' ha'u'
      have hg'Eq : g'.val = g.val :=
        (ZFSet.pair_injective ((hchF.2 _ hsX).unique (hs'Eq ▸ hch') hp0)).2
      rw [hg'Eq] at hb'v'
      rw [hqEq, (hh.1.2 _ hξm).unique ha'u' hξu, (hgInj.1.2 b hbIns).unique hb'v' hbv]
    · obtain ⟨_, b₁', a₁, c₁, s₁, _, u₁, v₁, _, ha₁, ha₁c₁, hbc₁, _, hs₁, hch₁, ha₁u₁, hb₁v₁,
        hp1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, b₂', a₂, c₂, s₂, _, _, _, _, ha₂, ha₂c₂, hbc₂, _, hs₂, hch₂, ha₂u₂, hb₂v₂,
        hp2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨eb1, eq1⟩ := ZFSet.pair_injective hp1; obtain ⟨eb2, eq2⟩ := ZFSet.pair_injective hp2
      obtain ⟨eu, ev⟩ := ZFSet.pair_injective (eq1.symm.trans eq2)
      have haEq := hh.2 a₁.val ha₁ a₂.val ha₂ u₁.val ha₁u₁ (eu ▸ ha₂u₂)
      obtain ⟨hs1Eq, _, c₁', ha₁c₁', hg1Inj⟩ := hchUniq ha₁ hs₁ hch₁
      have hsEq := hs1Eq.trans (haEq ▸ (hchUniq ha₂ hs₂ hch₂).1.symm)
      have hgEq := (ZFSet.pair_injective ((hchF.2 s₁.val hs₁).unique hch₁ (hsEq ▸ hch₂))).2
      rw [eb1, eb2]
      exact hg1Inj.2 b₁'.val (ZFSet.mem_insert_iff.mpr
          ((hff.2 a₁.val ha₁).unique ha₁c₁ ha₁c₁' ▸ hbc₁))
        b₂'.val (ZFSet.mem_insert_iff.mpr ((hff.2 a₁.val ha₁).unique (haEq ▸ ha₂c₂) ha₁c₁' ▸ hbc₂))
        v₁.val hb₁v₁ (ev ▸ hgEq ▸ hb₂v₂)
  exact PaperLib.ZFClass.IsInnerModelZFC.not_exists_isZFInjection_of_isInnerModelCardinal
    hM hlamCard hμlam
    ⟨ZFSet.zfComp lam.toZFSet μ.ord.toZFSet Phi π,
      hM.zfComp_mem (hord lam) hQM (hord μ.ord) hPhiM hπM hPhiInj.1.1,
      ZFSet.zfComp_isZFInjection hPhiInj hπ⟩

/-- Any cofinal subset `Y ∈ M` of `(μ^+)^M` (for infinite `μ`) admits a set-theoretic bijection in
`M` with `(μ^+)^M`. -/
theorem IsInnerModelZFC.exists_isZFBijection_of_cofinal_innerModelCardSucc {M : ZFClass.{u}}
    (hM : M.IsInnerModelZFC) {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {Y : ZFSet.{u}}
    (hYM : Y ∈ M) (hY : Y ⊆ (M.innerModelCardSucc μ).toZFSet)
    (hcof : ∀ b ∈ (M.innerModelCardSucc μ).toZFSet, ∃ c ∈ Y, b = c ∨ b ∈ c) :
    ∃ F ∈ M, ZFSet.IsZFBijection (M.innerModelCardSucc μ).toZFSet Y F := by
  obtain ⟨τ, hτle, k, hkM, hk⟩ :=
    PaperLib.ZFClass.IsInnerModelZFC.exists_ord_relIso_eps hM hYM hY
  have hτEq : τ = M.innerModelCardSucc μ := le_antisymm hτle <| by
    by_contra! hlt
    refine (hM.isInnerModelRegularCardinal_innerModelCardSucc hμ).2.2 τ hlt ⟨k, hkM,
      ⟨fun p hp ↦ let ⟨u, hu, v, hv, hpeq⟩ := ZFSet.mem_prod.mp (hk.2.1.1 hp)
        hpeq ▸ ZFSet.pair_mem_prod.mpr ⟨hu, hY hv⟩, hk.2.1.2⟩, fun b hb ↦ ?_⟩
    obtain ⟨c, hcY, hbc⟩ := hcof b hb; obtain ⟨a, ha, hac⟩ := hk.2.2.1 c hcY
    exact ⟨a, ha, c, hY hcY, hac, hbc⟩
  exact ⟨k, hkM, hτEq ▸ hk.isZFBijection⟩

end ZFClass
