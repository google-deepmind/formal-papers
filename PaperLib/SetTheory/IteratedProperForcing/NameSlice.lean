module

public import PaperLib.SetTheory.IteratedProperForcing.ProperClasses
public import PaperLib.SetTheory.IteratedProperForcing.ModelLaver

/-!
# Transitive-Class Atomic Forcing and `checkName` Transfer

This file develops the internal machinery needed to transfer atomic forcing relations and check
names cleanly across supercompact ultrapower embeddings `j : rankSlice M θ → N`:

1. **Ordinal addition under inner-model cardinals**: `IsZFCModel.add_lt_of_isInnerModelCardinal`
   shows every infinite `M`-cardinal `θ` is additively indecomposable, so `rankSlice M θ` (for
   `ω < θ`) is closed under pairing, `checkName ∅`, and `ForcesSub`-tables.
2. **Pair-name congruence**: `forcesEq_upairName`, `forcesEq_singletonName`, and
   `forcesEq_pairName`.
3. **Transitive-class atomic forcing and `checkName` transfer**: `HasForcesSub`, `HasForcesEq`,
   `HasForcesMem`, and `HasCheckName` provide `UniformDef IsTransitiveClass` characterizations of
   `ForcesSub`, `ForcesEq`, `ForcesMem`, and `checkName ∅` that are exact on `M`, on
   `rankSlice M θ`, and on ultrapower collapses `uc.N`, yielding `UltCollapse.forcesEq_jApp_iff`,
   `UltCollapse.forcesMem_jApp_iff`, and `UltCollapse.checkName_jApp`.
-/

@[expose] public section

universe u

open FirstOrder Language

namespace ZFClass

open PaperLib.SetTheory

/-! ### 1. Additive Indecomposability of Inner-Model Cardinals and Pair-Name Congruence -/

section CardinalAddAndPairCongr

/-- For every ordinal `α`, `(3 : Ordinal) * α < α + Ordinal.omega0`. -/
theorem three_mul_lt_add_omega0 (α : Ordinal.{u}) :
    (3 : Ordinal.{u}) * α < α + Ordinal.omega0 := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [mul_zero, zero_add]
    exact Ordinal.omega0_pos
  | add_one β ih =>
    have h1 : (1 : Ordinal.{u}) + Ordinal.omega0 = Ordinal.omega0 := by simp
    have heq : (β + 1) + Ordinal.omega0 = β + Ordinal.omega0 := by
      rw [add_assoc, h1]
    rw [heq, mul_add, mul_one]
    have hlim : Order.IsSuccLimit (β + Ordinal.omega0) :=
      Ordinal.isSuccLimit_add β Ordinal.isSuccLimit_omega0
    have h1lt := hlim.succ_lt ih
    have h2lt := hlim.succ_lt h1lt
    have h3lt := hlim.succ_lt h2lt
    have h3eq : (3 : Ordinal.{u}) * β + 3 = Order.succ (Order.succ (Order.succ (3 * β))) := by
      simp only [Order.succ_eq_add_one, add_assoc]
      congr 1; exact_mod_cast (by decide : (3 : ℕ) = 1 + (1 + 1))
    exact h3eq ▸ h3lt
  | limit γ hlim ih =>
    have h3pos : (0 : Ordinal.{u}) < 3 := by exact_mod_cast (by decide : (0 : ℕ) < 3)
    have hle : (3 : Ordinal.{u}) * γ ≤ γ := by
      refine ((Ordinal.isNormal_mul_right h3pos).le_iff_forall_le hlim).mpr fun β hβ ↦ ?_
      have hβω : β + Ordinal.omega0 ≤ γ := by
        rw [← Ordinal.iSup_natCast, Ordinal.add_iSup]
        refine Ordinal.iSup_le fun n ↦ ?_
        have hstep : ∀ k : ℕ, β + (k : Ordinal.{u}) < γ := by
          intro k
          induction k with
          | zero => simpa using hβ
          | succ k ihk =>
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← Order.succ_eq_add_one]
            exact hlim.succ_lt ihk
        exact (hstep n).le
      exact (ih β hβ).le.trans hβω
    exact hle.trans_lt (by simp)

/-- Rank bound for check names with top `∅`: `(ZFSet.checkName ∅ x).rank ≤ 3 * x.rank`. -/
theorem rank_checkName_empty_le (x : ZFSet.{u}) :
    (ZFSet.checkName (∅ : ZFSet.{u}) x).rank ≤ (3 : Ordinal.{u}) * x.rank := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    refine ZFSet.subset_vonNeumann.mp fun z hz ↦ ?_
    obtain ⟨y, hyx, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hz
    rw [ZFSet.mem_vonNeumann]
    have hyrk : (ZFSet.checkName (∅ : ZFSet.{u}) y).rank ≤ (3 : Ordinal.{u}) * y.rank := ih y hyx
    have hpair : (ZFSet.pair (ZFSet.checkName (∅ : ZFSet.{u}) y) ∅).rank ≤
        (ZFSet.checkName (∅ : ZFSet.{u}) y).rank + 2 := by
      refine ZFSet.subset_vonNeumann.mp fun u hu ↦ ?_
      rw [ZFSet.mem_vonNeumann]
      have h1 : ∀ w ∈ u, w.rank ≤ (ZFSet.checkName (∅ : ZFSet.{u}) y).rank := fun w hw ↦ by
        rcases ZFSet.mem_insert_iff.mp hu with rfl | hu'
        · rw [ZFSet.mem_singleton.mp hw]
        · rw [ZFSet.mem_singleton.mp hu'] at hw
          rcases ZFSet.mem_insert_iff.mp hw with rfl | hw'
          · exact le_rfl
          · rw [ZFSet.mem_singleton.mp hw', ZFSet.rank_empty]; exact zero_le
      have hurk : u.rank ≤ (ZFSet.checkName (∅ : ZFSet.{u}) y).rank + 1 :=
        ZFSet.subset_vonNeumann.mp fun w hw ↦
          ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (h1 w hw))
      exact (Order.lt_succ_of_le hurk).trans_le (by
        rw [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two])
    have h2lt3 : (2 : Ordinal.{u}) < 3 := by exact_mod_cast (by decide : (2 : ℕ) < 3)
    have hlt : (3 : Ordinal.{u}) * y.rank + 2 < (3 : Ordinal.{u}) * x.rank :=
      ((add_lt_add_iff_left _).mpr h2lt3).trans_le <| by
        have hsucc : y.rank + 1 ≤ x.rank := Order.succ_le_of_lt (ZFSet.rank_lt_of_mem hyx)
        calc
          (3 : Ordinal.{u}) * y.rank + 3 = (3 : Ordinal.{u}) * (y.rank + 1) := by
            rw [mul_add, mul_one]
          _ ≤ (3 : Ordinal.{u}) * x.rank := mul_le_mul_right hsucc 3
    exact (hpair.trans (add_le_add hyrk le_rfl)).trans_lt hlt

/-- Every infinite `M`-cardinal `θ` is closed under ordinal addition:
`α < θ → β < θ → α + β < θ`. -/
theorem IsZFCModel.add_lt_of_isInnerModelCardinal {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ α β : Ordinal.{u}} (hωθ : Ordinal.omega0 ≤ θ) (hθ : M.IsInnerModelCardinal θ)
    (hα : α < θ) (hβ : β < θ) : α + β < θ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  rcases eq_or_lt_of_le hωθ with rfl | hωlt
  · obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hα
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    simpa [Nat.cast_add] using Ordinal.natCast_lt_omega0 (m + n)
  · by_contra hge
    have hθle : θ ≤ α + β := le_of_not_gt hge
    have hαM : α.toZFSet ∈ M := hzf.ord_mem_of_lt hα hθ.1
    have hβM : β.toZFSet ∈ M := hzf.ord_mem_of_lt hβ hθ.1
    let S := θ.toZFSet.sep fun z ↦ z ∉ α.toZFSet
    have hSM : S ∈ M :=
      (ModelDef.not (ModelDef.of_mem_const 0 ⟨α.toZFSet, hαM⟩)).sep_mem
        htr hzf.satisfiesComprehension hθ.1
    let R := ZFSet.epsRel S
    have hRM : R ∈ M := hzf.epsRel_mem hSM
    have hRwf : WellFounded (fun u v : S ↦ ZFSet.pair u.val v.val ∈ R) := ZFSet.wellFounded_epsRel S
    have hRtri : ∀ x ∈ S, ∀ y ∈ S, ZFSet.pair x y ∈ R ∨ x = y ∨ ZFSet.pair y x ∈ R := by
      intro x hx y hy
      obtain ⟨ξ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hx)
      obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hy)
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · exact .inl (ZFSet.pair_mem_epsRel_iff.mpr ⟨hx, hy, Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (ZFSet.pair_mem_epsRel_iff.mpr
          ⟨hy, hx, Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt⟩))
    obtain ⟨δ, hδM, e, heM, heOrd⟩ :=
      hzf.pfa_ord_relIso hSM hRM (isModelWellFounded_of_wellFounded M hRwf)
        (fun x hx y hy z hz h1 h2 ↦ by
          obtain ⟨_, _, hxy⟩ := ZFSet.pair_mem_epsRel_iff.mp h1
          obtain ⟨_, _, hyz⟩ := ZFSet.pair_mem_epsRel_iff.mp h2
          obtain ⟨ξ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hx)
          obtain ⟨η, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hy)
          obtain ⟨ζ, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (ZFSet.sep_subset hz)
          exact ZFSet.pair_mem_epsRel_iff.mpr ⟨hx, hz, Ordinal.toZFSet_mem_toZFSet_iff.mpr
            ((Ordinal.toZFSet_mem_toZFSet_iff.mp hxy).trans
              (Ordinal.toZFSet_mem_toZFSet_iff.mp hyz))⟩)
        hRtri
    have heFunc : ZFSet.IsFunc δ.toZFSet S e := heOrd.2.1
    have heSurj : ∀ v ∈ S, ∃ u ∈ δ.toZFSet, ZFSet.pair u v ∈ e := heOrd.2.2.1
    have heIso := heOrd.2.2.2
    have heBij : ZFSet.IsZFBijection δ.toZFSet S e := by
      refine ⟨heFunc, fun u₁ hu₁ u₂ hu₂ v h1 h2 ↦ ?_, heSurj⟩
      have hv := (ZFSet.pair_mem_prod.mp (heFunc.1 h1)).2
      obtain ⟨ξ₁, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₁
      obtain ⟨ξ₂, _, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₂
      rcases lt_trichotomy ξ₁ ξ₂ with hlt | rfl | hgt
      · have hvv := (heIso _ hu₁ _ hu₂ _ hv _ hv h1 h2).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        exact (ZFSet.mem_irrefl v (ZFSet.pair_mem_epsRel_iff.mp hvv).2.2).elim
      · rfl
      · have hvv := (heIso _ hu₂ _ hu₁ _ hv _ hv h2 h1).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt)
        exact (ZFSet.mem_irrefl v (ZFSet.pair_mem_epsRel_iff.mp hvv).2.2).elim
    have heVal : ∀ η < δ, ZFSet.zfApp e η.toZFSet = (α + η).toZFSet := by
      intro η
      induction η using WellFoundedLT.induction with
      | ind η ih =>
        intro hηδ
        have hηmem : η.toZFSet ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hηδ
        have hpair : ZFSet.pair η.toZFSet (ZFSet.zfApp e η.toZFSet) ∈ e :=
          ZFSet.pair_zfApp_mem (((ZFSet.isFunc_iff_partialFunc.mp heFunc).2.1).symm ▸ hηmem)
        have hvS : ZFSet.zfApp e η.toZFSet ∈ S := (ZFSet.pair_mem_prod.mp (heFunc.1 hpair)).2
        obtain ⟨hvt, hvnotα⟩ := ZFSet.mem_sep.mp hvS
        obtain ⟨γ, hγθ, hγeq⟩ := Ordinal.mem_toZFSet_iff.mp hvt
        have hαleγ : α ≤ γ := by
          by_contra hlt
          exact hvnotα (hγeq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_of_not_ge hlt))
        have hstep : ∀ ζ < η, α + ζ < γ := fun ζ hζη ↦ by
          have hζδ : ζ < δ := hζη.trans hηδ
          have hζmem : ζ.toZFSet ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hζδ
          have hpairζ := ZFSet.pair_zfApp_mem
            (((ZFSet.isFunc_iff_partialFunc.mp heFunc).2.1).symm ▸ hζmem)
          have hζS : ZFSet.zfApp e ζ.toZFSet ∈ S := (ZFSet.pair_mem_prod.mp (heFunc.1 hpairζ)).2
          have hRrel := (heIso _ hζmem _ hηmem _ hζS _ hvS hpairζ hpair).mp
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη)
          have hmem' := (ZFSet.pair_mem_epsRel_iff.mp hRrel).2.2
          rw [ih ζ hζη hζδ, ← hγeq] at hmem'
          exact Ordinal.toZFSet_mem_toZFSet_iff.mp hmem'
        have hgeγ : α + η ≤ γ := by
          induction η using Ordinal.limitRecOn with
          | zero => simpa using hαleγ
          | add_one ζ _ =>
            rw [← add_assoc, ← Order.succ_eq_add_one]
            exact Order.succ_le_of_lt (hstep ζ (Order.lt_succ ζ))
          | limit ζ hlim _ =>
            exact ((Ordinal.isNormal_add_right α).le_iff_forall_le hlim).mpr fun ξ hξ ↦
              (hstep ξ hξ).le
        have hleγ : γ ≤ α + η := by
          by_contra hgt
          have hlt' : α + η < γ := lt_of_not_ge hgt
          have hmemS : (α + η).toZFSet ∈ S := ZFSet.mem_sep.mpr
            ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlt'.trans hγθ), fun hmemα ↦
              not_le_of_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp hmemα) le_self_add⟩
          obtain ⟨ζz, hζδ, hpairζ⟩ := heSurj _ hmemS
          obtain ⟨ζ, hζlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hζδ
          have hRrel : ZFSet.pair (α + η).toZFSet (ZFSet.zfApp e η.toZFSet) ∈ R :=
            ZFSet.pair_mem_epsRel_iff.mpr
              ⟨hmemS, hvS, hγeq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt'⟩
          have hζη : ζ < η := Ordinal.toZFSet_mem_toZFSet_iff.mp
            ((heIso _ hζδ _ hηmem _ hmemS _ hvS hpairζ hpair).mpr hRrel)
          have hEq := (ZFSet.zfApp_eq_of_pair_mem heFunc.isZFPartialFunc hpairζ).symm.trans
            (ih ζ hζη (hζη.trans hηδ))
          have : α + ζ = α + η := Ordinal.toZFSet_injective hEq.symm
          exact (ne_of_lt ((add_lt_add_iff_left α).mpr hζη)) this
        rw [← hγeq, le_antisymm hleγ hgeγ]
    have hδleβ : δ ≤ β := by
      by_contra hgt
      have hβδ : β < δ := lt_of_not_ge hgt
      have hβmem : β.toZFSet ∈ δ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hβδ
      have hpair := ZFSet.pair_zfApp_mem
        (((ZFSet.isFunc_iff_partialFunc.mp heFunc).2.1).symm ▸ hβmem)
      have hvθ : ZFSet.zfApp e β.toZFSet ∈ θ.toZFSet :=
        ZFSet.sep_subset (ZFSet.pair_mem_prod.mp (heFunc.1 hpair)).2
      rw [heVal β hβδ] at hvθ
      exact not_le_of_gt (Ordinal.toZFSet_mem_toZFSet_iff.mp hvθ) hθle
    have hScard : M.modelCard S < θ := by
      have hEqC : M.modelCard S = M.modelCard δ.toZFSet :=
        ((hM.modelCard_eq_iff_hasModelEquinumerous hδM hSM).mpr ⟨hδM, hSM, e, heM, heBij⟩).symm
      rw [hEqC]
      exact (hM.modelCard_toZFSet_le hδM).trans_lt (hδleβ.trans_lt hβ)
    have hαcard : M.modelCard α.toZFSet < θ := (hM.modelCard_toZFSet_le hαM).trans_lt hα
    have hUeq : α.toZFSet ∪ S = θ.toZFSet := by
      ext z
      simp only [ZFSet.mem_union, S, ZFSet.mem_sep]
      constructor
      · rintro (hαz | ⟨hθz, _⟩)
        · exact (ZFSet.isOrdinal_toZFSet θ).isTransitive _
            (Ordinal.toZFSet_mem_toZFSet_iff.mpr hα) hαz
        · exact hθz
      · intro hθz
        by_cases hαz : z ∈ α.toZFSet
        · exact .inl hαz
        · exact .inr ⟨hθz, hαz⟩
    let μ := max (max (M.modelCard α.toZFSet) (M.modelCard S)) Ordinal.omega0
    have hμCard : M.IsInnerModelCardinal μ := by
      rcases le_total (max (M.modelCard α.toZFSet) (M.modelCard S)) Ordinal.omega0 with h1 | h1
      · simpa [μ, h1] using hM.isInnerModelCardinal_omega0
      · rw [show μ = max (M.modelCard α.toZFSet) (M.modelCard S) by exact max_eq_left h1]
        rcases le_total (M.modelCard α.toZFSet) (M.modelCard S) with h2 | h2
        · simpa [h2] using hM.isInnerModelCardinal_modelCard hSM
        · simpa [h2] using hM.isInnerModelCardinal_modelCard hαM
    have hμlt : μ < θ := max_lt (max_lt hαcard hScard) hωlt
    have hUle := hM.modelCard_union_le hαM hSM (le_max_right _ _) hμCard
      ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    rw [hUeq, hM.modelCard_toZFSet_of_isInnerModelCardinal hθ] at hUle
    exact not_le_of_gt hμlt hUle

/-- Congruence of `ZFSet.pfaUpairN` under atomic weak forcing `ForcesEq`. -/
theorem forcesEq_upairName {pSet leSet one p σ₁ σ₂ τ₁ τ₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hσ : ForcesEq pSet leSet p σ₁ σ₂) (hτ : ForcesEq pSet leSet p τ₁ τ₂) :
    ForcesEq pSet leSet p (ZFSet.pfaUpairN one σ₁ τ₁) (ZFSet.pfaUpairN one σ₂ τ₂) := by
  have hp : p ∈ pSet := hσ.mem_pSet
  have hsub : ∀ (a₁ a₂ b₁ b₂ : ZFSet.{u}),
      ForcesEq pSet leSet p a₁ a₂ → ForcesEq pSet leSet p b₁ b₂ →
      ForcesSub pSet leSet p (ZFSet.pfaUpairN one a₁ b₁) (ZFSet.pfaUpairN one a₂ b₂) :=
    fun a₁ a₂ b₁ b₂ ha hb ↦ forcesSub_iff.mpr ⟨hp, fun π s hπs _ q hq hqp _ ↦ by
      rcases ZFSet.mem_insert_iff.mp hπs with h1 | h2
      · obtain ⟨hπ, _⟩ := ZFSet.pair_injective h1
        subst hπ
        have haq := ForcesEq.mono hP hq hqp ha
        exact ⟨q, hq, hP.2.2.1 q hq, a₂, one,
          ZFSet.mem_insert_iff.mpr (.inl rfl), hP.1, hP.2.2.2.2 q hq, haq.1, haq.2⟩
      · obtain ⟨hπ, _⟩ := ZFSet.pair_injective (ZFSet.mem_singleton.mp h2)
        subst hπ
        have hbq := ForcesEq.mono hP hq hqp hb
        exact ⟨q, hq, hP.2.2.1 q hq, b₂, one,
          ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)),
          hP.1, hP.2.2.2.2 q hq, hbq.1, hbq.2⟩⟩
  exact ⟨hsub σ₁ σ₂ τ₁ τ₂ hσ hτ, hsub σ₂ σ₁ τ₂ τ₁ hσ.symm hτ.symm⟩

/-- Congruence of `ZFSet.singletonName` under atomic weak forcing `ForcesEq`. -/
theorem forcesEq_singletonName {pSet leSet one p σ₁ σ₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hσ : ForcesEq pSet leSet p σ₁ σ₂) :
    ForcesEq pSet leSet p (ZFSet.singletonName one σ₁) (ZFSet.singletonName one σ₂) := by
  have heq : ∀ σ : ZFSet.{u}, ZFSet.singletonName one σ = ZFSet.pfaUpairN one σ σ := fun σ ↦ by
    ext z
    change z ∈ ({ZFSet.pair σ one} : ZFSet.{u}) ↔
      z ∈ ({ZFSet.pair σ one, ZFSet.pair σ one} : ZFSet.{u})
    simp
  rw [heq, heq]
  exact forcesEq_upairName hP hσ hσ

/-- Congruence of `ZFSet.pfaPairN` under atomic weak forcing `ForcesEq`. -/
theorem forcesEq_pairName {pSet leSet one p σ₁ σ₂ τ₁ τ₂ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hσ : ForcesEq pSet leSet p σ₁ σ₂) (hτ : ForcesEq pSet leSet p τ₁ τ₂) :
    ForcesEq pSet leSet p (ZFSet.pfaPairN one σ₁ τ₁) (ZFSet.pfaPairN one σ₂ τ₂) :=
  forcesEq_upairName hP (forcesEq_singletonName hP hσ) (forcesEq_upairName hP hσ hτ)

end CardinalAddAndPairCongr

/-! ### 2. Transitive-Class Atomic Forcing and `checkName` Transfer -/

section TransitiveAtomicForcing

private theorem uDef_pairPairMem :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val) (xs 2).val ∈ (xs 3).val) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, pfa_pairL_mem htr (htr.mem_of_mem (xs 3).property h)⟩, rfl, h⟩,
      fun ⟨_, hu, h⟩ ↦ hu ▸ h⟩)
    (UniformDef.ex ((uDef_isPair.relabel ![1, 2, 0]).and (uDef_pairMem.relabel ![0, 3, 4])))

private def FSubBody (pSet leSet c d F q : ZFSet.{u}) : Prop :=
  q ∈ pSet ∧ ∀ π s, ZFSet.pair π s ∈ c → s ∈ pSet →
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ZFSet.pair r s ∈ leSet →
      ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧
        ∃ π' s', ZFSet.pair π' s' ∈ d ∧ s' ∈ pSet ∧ ZFSet.pair u s' ∈ leSet ∧
          (∃ S₁, ZFSet.pair (ZFSet.pair π π') S₁ ∈ F ∧ u ∈ S₁) ∧
          (∃ S₂, ZFSet.pair (ZFSet.pair π' π) S₂ ∈ F ∧ u ∈ S₂)

private def FSubStep (pSet leSet c d F S : ZFSet.{u}) : Prop :=
  ∀ q, q ∈ S ↔ FSubBody pSet leSet c d F q

private theorem uDef_fSubBody :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ FSubBody (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val (xs 5).val) :=
  UniformDef.congr (fun M htr xs ↦ by
    simp only [FSubBody, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h π s hπs hs r hr hrq hrs ↦ ?_, fun h π s hπs hs r hr hrq hrs ↦ ?_⟩
    · obtain ⟨u, hu, hur, π', s', hπ's', hs', hus', ⟨S₁, h1, hu1⟩, ⟨S₂, h2, hu2⟩⟩ :=
        h π.val s.val hπs hs r.val hr hrq hrs
      exact ⟨⟨u, htr.mem_of_mem (xs 0).property hu⟩, hu, hur,
        ⟨π', pfa_pairL_mem htr (htr.mem_of_mem (xs 3).property hπ's')⟩,
        ⟨s', htr.mem_of_mem (xs 0).property hs'⟩, hπ's', hs', hus',
        ⟨⟨S₁, pfa_pairR_mem htr (htr.mem_of_mem (xs 4).property h1)⟩, h1, hu1⟩,
        ⟨⟨S₂, pfa_pairR_mem htr (htr.mem_of_mem (xs 4).property h2)⟩, h2, hu2⟩⟩
    · obtain ⟨u, hu, hur, π', s', hπ's', hs', hus', ⟨S₁, h1, hu1⟩, ⟨S₂, h2, hu2⟩⟩ :=
        h ⟨π, pfa_pairL_mem htr (htr.mem_of_mem (xs 2).property hπs)⟩
          ⟨s, htr.mem_of_mem (xs 0).property hs⟩ hπs hs
          ⟨r, htr.mem_of_mem (xs 0).property hr⟩ hr hrq hrs
      exact ⟨u.val, hu, hur, π'.val, s'.val, hπ's', hs', hus', ⟨S₁.val, h1, hu1⟩, ⟨S₂.val, h2,
          hu2⟩⟩) <|
    (UniformDef.of_mem 5 0).and <|
    UniformDef.all <| UniformDef.all <|
      (uDef_pairMem.relabel ![1, 0, 4]).imp <|
      (UniformDef.of_mem 0 2).imp <|
      UniformDef.all <|
        (UniformDef.of_mem 0 3).imp <|
        (uDef_pairMem.relabel ![0, 8, 4]).imp <|
        (uDef_pairMem.relabel ![0, 1, 4]).imp <|
        UniformDef.ex <|
          (UniformDef.of_mem 0 4).and <|
          (uDef_pairMem.relabel ![0, 1, 5]).and <|
          UniformDef.ex <| UniformDef.ex <|
            (uDef_pairMem.relabel ![1, 0, 9]).and <|
            (UniformDef.of_mem 0 6).and <|
            (uDef_pairMem.relabel ![2, 0, 7]).and <|
            (UniformDef.ex <|
              (uDef_pairPairMem.relabel ![6, 2, 0, 11]).and (UniformDef.of_mem 3 0)).and <|
            (UniformDef.ex <|
              (uDef_pairPairMem.relabel ![2, 6, 0, 11]).and (UniformDef.of_mem 3 0))

private theorem uDef_fSubStep :
    UniformDef IsTransitiveClass.{u} 6
      (fun _ xs ↦ FSubStep (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val (xs 5).val) :=
  UniformDef.congr (fun M htr xs ↦ by
    simp only [FSubStep, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · intro h q; exact h q.val
    · intro h q
      constructor
      · intro hq; exact (h ⟨q, htr.mem_of_mem (xs 5).property hq⟩).mp hq
      · intro hb; exact (h ⟨q, htr.mem_of_mem (xs 0).property hb.1⟩).mpr hb) <|
    UniformDef.all ((UniformDef.of_mem 0 6).iff (uDef_fSubBody.relabel ![1, 2, 3, 4, 5, 0]))

private noncomputable def fPairRank (z : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max z.1.rank z.2.rank

private lemma fSubBody_iff_forcesSub {pSet leSet c d F q : ZFSet.{u}}
    (hrec : ∀ π s, ZFSet.pair π s ∈ c → ∀ π' s', ZFSet.pair π' s' ∈ d → ∀ u,
      ((∃ S₁, ZFSet.pair (ZFSet.pair π π') S₁ ∈ F ∧ u ∈ S₁) ↔ ForcesSub pSet leSet u π π') ∧
      ((∃ S₂, ZFSet.pair (ZFSet.pair π' π) S₂ ∈ F ∧ u ∈ S₂) ↔ ForcesSub pSet leSet u π' π)) :
    FSubBody pSet leSet c d F q ↔ ForcesSub pSet leSet q c d := by
  rw [FSubBody, forcesSub_iff]
  refine and_congr_right fun _ ↦
    forall₂_congr fun π s ↦ imp_congr_right fun hπs ↦ imp_congr_right fun _ ↦
      forall₂_congr fun r _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
        exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          exists_congr fun π' ↦ exists_congr fun s' ↦
            and_congr_right fun hπ's' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
              and_congr (hrec π s hπs π' s' hπ's' u).1 (hrec π s hπs π' s' hπ's' u).2

private lemma fSub_table_match {pSet leSet T F : ZFSet.{u}}
    (hTtr : T.IsTransitive)
    (hFtot : ∀ a ∈ T.prod T, ∃! S, ZFSet.pair a S ∈ F)
    (hFstep : ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
      FSubStep pSet leSet c d F S) :
    ∀ cd : ZFSet.{u} × ZFSet.{u}, cd.1 ∈ T → cd.2 ∈ T →
      ∀ S, ZFSet.pair (ZFSet.pair cd.1 cd.2) S ∈ F →
        ∀ q, q ∈ S ↔ ForcesSub pSet leSet q cd.1 cd.2 := by
  intro cd
  induction cd using (InvImage.wf fPairRank wellFounded_lt).induction with
  | h cd ih =>
    rcases cd with ⟨c, d⟩
    intro hcT hdT S hS q
    rw [hFstep c hcT d hdT S hS q]
    refine fSubBody_iff_forcesSub fun π s hπs π' s' hπ's' u ↦ ?_
    have hπT : π ∈ T := pfa_pairL_mem hTtr (hTtr c hcT hπs)
    have hπ'T : π' ∈ T := pfa_pairL_mem hTtr (hTtr d hdT hπ's')
    have hlt1 : fPairRank (π, π') < fPairRank (c, d) :=
      max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hπs).trans_le (le_max_left _ _),
        (ZFSet.rank_lt_of_pair_mem hπ's').trans_le (le_max_right _ _)⟩
    have hlt2 : fPairRank (π', π) < fPairRank (c, d) :=
      max_lt_iff.mpr ⟨(ZFSet.rank_lt_of_pair_mem hπ's').trans_le (le_max_right _ _),
        (ZFSet.rank_lt_of_pair_mem hπs).trans_le (le_max_left _ _)⟩
    obtain ⟨S₁, hS₁, _⟩ := hFtot _ (ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩)
    obtain ⟨S₂, hS₂, _⟩ := hFtot _ (ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩)
    refine ⟨?_, ?_⟩
    · constructor
      · rintro ⟨S', hS', huS'⟩
        exact (ih (π, π') hlt1 hπT hπ'T S' hS' u).mp huS'
      · intro hfor
        exact ⟨S₁, hS₁, (ih (π, π') hlt1 hπT hπ'T S₁ hS₁ u).mpr hfor⟩
    · constructor
      · rintro ⟨S', hS', huS'⟩
        exact (ih (π', π) hlt2 hπ'T hπT S' hS' u).mp huS'
      · intro hfor
        exact ⟨S₂, hS₂, (ih (π', π) hlt2 hπ'T hπT S₂ hS₂ u).mpr hfor⟩

/-- Table-based witness for `ForcesSub` inside an arbitrary transitive class `C`. -/
def HasForcesSub (C : ZFClass.{u}) (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  ∃ T ∈ C, ∃ F ∈ C, ∃ P₀ ∈ C, ∃ T₂ ∈ C,
    T.IsTransitive ∧ σ ∈ T ∧ τ ∈ T ∧
    (∀ z ∈ C, z ∈ P₀ ↔ z ⊆ pSet) ∧ T₂ = T.prod T ∧
    ZFSet.IsFunc T₂ P₀ F ∧
    (∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
      ∀ q, q ∈ S ↔ q ∈ pSet ∧ ∀ π s, ZFSet.pair π s ∈ c → s ∈ pSet →
        ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ZFSet.pair r s ∈ leSet →
          ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧
            ∃ π' s', ZFSet.pair π' s' ∈ d ∧ s' ∈ pSet ∧ ZFSet.pair u s' ∈ leSet ∧
              (∃ S₁, ZFSet.pair (ZFSet.pair π π') S₁ ∈ F ∧ u ∈ S₁) ∧
              (∃ S₂, ZFSet.pair (ZFSet.pair π' π) S₂ ∈ F ∧ u ∈ S₂)) ∧
    ∃ S, ZFSet.pair (ZFSet.pair σ τ) S ∈ F ∧ p ∈ S

/-- Table-based witness for `ForcesEq` inside a transitive class `C`. -/
def HasForcesEq (C : ZFClass.{u}) (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  HasForcesSub C pSet leSet p σ τ ∧ HasForcesSub C pSet leSet p τ σ

/-- Table-based witness for `ForcesMem` inside a transitive class `C`. -/
def HasForcesMem (C : ZFClass.{u}) (pSet leSet p σ τ : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
    ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
      ∃ π' s', ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧ ZFSet.pair r s' ∈ leSet ∧
        HasForcesEq C pSet leSet r σ π'

@[simp]
theorem hasForcesSub_iff {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}} :
    HasForcesSub C pSet leSet p σ τ ↔
      ∃ T ∈ C, ∃ F ∈ C, ∃ P₀ ∈ C, ∃ T₂ ∈ C,
        T.IsTransitive ∧ σ ∈ T ∧ τ ∈ T ∧
        (∀ z ∈ C, z ∈ P₀ ↔ z ⊆ pSet) ∧ T₂ = T.prod T ∧
        ZFSet.IsFunc T₂ P₀ F ∧
        (∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
          ∀ q, q ∈ S ↔ q ∈ pSet ∧ ∀ π s, ZFSet.pair π s ∈ c → s ∈ pSet →
            ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet → ZFSet.pair r s ∈ leSet →
              ∃ u ∈ pSet, ZFSet.pair u r ∈ leSet ∧
                ∃ π' s', ZFSet.pair π' s' ∈ d ∧ s' ∈ pSet ∧ ZFSet.pair u s' ∈ leSet ∧
                  (∃ S₁, ZFSet.pair (ZFSet.pair π π') S₁ ∈ F ∧ u ∈ S₁) ∧
                  (∃ S₂, ZFSet.pair (ZFSet.pair π' π) S₂ ∈ F ∧ u ∈ S₂)) ∧
        ∃ S, ZFSet.pair (ZFSet.pair σ τ) S ∈ F ∧ p ∈ S := Iff.rfl

@[simp]
theorem hasForcesEq_iff {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}} :
    HasForcesEq C pSet leSet p σ τ ↔
      HasForcesSub C pSet leSet p σ τ ∧ HasForcesSub C pSet leSet p τ σ := Iff.rfl

@[simp]
theorem hasForcesMem_iff {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}} :
    HasForcesMem C pSet leSet p σ τ ↔
      p ∈ pSet ∧ ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ∃ r ∈ pSet, ZFSet.pair r q ∈ leSet ∧
          ∃ π' s', ZFSet.pair π' s' ∈ τ ∧ s' ∈ pSet ∧ ZFSet.pair r s' ∈ leSet ∧
            HasForcesEq C pSet leSet r σ π' := Iff.rfl

/-- `HasForcesSub` is uniformly definable across all transitive classes. -/
theorem uDef_hasForcesSub :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ HasForcesSub C (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [hasForcesSub_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨T, hTC, F, hFC, P₀, hP₀C, T₂, hT₂C, hTtr, hσT, hτT, hP₀spec, hT₂eq, hFfunc,
        hFstep, S, hS, hpS⟩
      refine ⟨⟨T, hTC⟩, ⟨F, hFC⟩, ⟨P₀, hP₀C⟩, ⟨T₂, hT₂C⟩, hTtr, hσT, hτT, ?_, hT₂eq, hFfunc,
        fun c d S' hc hd hS' ↦ hFstep c.val hc d.val hd S'.val hS',
        ⟨S, pfa_pairR_mem htr (htr.mem_of_mem hFC hS)⟩, hS, hpS⟩
      exact ZFSet.ext fun z ↦ by
        rw [mem_powersetM_iff]
        exact ⟨fun hz ↦ ⟨(hP₀spec z (htr.mem_of_mem hP₀C hz)).mp hz, htr.mem_of_mem hP₀C hz⟩,
          fun ⟨hsub, hzC⟩ ↦ (hP₀spec z hzC).mpr hsub⟩
    · rintro ⟨T, F, P₀, T₂, hTtr, hσT, hτT, hP₀eq, hT₂eq, hFfunc, hFstep, S, hS, hpS⟩
      refine ⟨T.val, T.property, F.val, F.property, P₀.val, P₀.property, T₂.val, T₂.property,
          hTtr, hσT, hτT,
        fun z hzC ↦ by rw [hP₀eq, mem_powersetM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzC⟩⟩,
        hT₂eq, hFfunc, fun c hc d hd S' hS' ↦
          hFstep ⟨c, htr.mem_of_mem T.property hc⟩ ⟨d, htr.mem_of_mem T.property hd⟩
            ⟨S', pfa_pairR_mem htr (htr.mem_of_mem F.property hS')⟩ hc hd hS', S.val, hS, hpS⟩) <|
    UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
      (uDef_isTransitive.relabel ![3]).and <|
      (UniformDef.of_mem 7 3).and <|
      (UniformDef.of_mem 8 3).and <|
      (uDef_isPowersetM.relabel ![4, 1]).and <|
      (uDef_isProd.relabel ![3, 3, 0]).and <|
      (uDef_isFunc.relabel ![0, 1, 2]).and <|
      (UniformDef.all <| UniformDef.all <| UniformDef.all <|
        (UniformDef.of_mem 2 6).imp <|
        (UniformDef.of_mem 1 6).imp <|
        (uDef_pairPairMem.relabel ![2, 1, 0, 5]).imp <|
        (uDef_fSubStep.relabel ![7, 8, 2, 1, 5, 0])).and <|
      (UniformDef.ex <| (uDef_pairPairMem.relabel ![8, 9, 0, 3]).and (UniformDef.of_mem 7 0))

/-- `HasForcesEq` is uniformly definable across all transitive classes. -/
theorem uDef_hasForcesEq :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ HasForcesEq C (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun _ _ _ ↦ Iff.rfl)
    (uDef_hasForcesSub.and (uDef_hasForcesSub.relabel ![0, 1, 2, 4, 3]))

/-- `HasForcesMem` is uniformly definable across all transitive classes. -/
theorem uDef_hasForcesMem :
    UniformDef IsTransitiveClass.{u} 5
      (fun C xs ↦ HasForcesMem C (xs 0).val (xs 1).val (xs 2).val (xs 3).val (xs 4).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [hasForcesMem_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦ ⟨fun h q hq hqp ↦ ?_, fun h q hq hqp ↦ ?_⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ := h q.val hq hqp
      exact ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, hrq,
        ⟨π', pfa_pairL_mem htr (htr.mem_of_mem (xs 4).property hπ's')⟩,
        ⟨s', htr.mem_of_mem (xs 0).property hs'⟩, hπ's', hs', hrs', hEq⟩
    · obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ :=
        h ⟨q, htr.mem_of_mem (xs 0).property hq⟩ hq hqp
      exact ⟨r.val, hr, hrq, π'.val, s'.val, hπ's', hs', hrs', hEq⟩) <|
    (UniformDef.of_mem 2 0).and <|
    UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      (uDef_pairMem.relabel ![0, 3, 2]).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 2).and <|
        (uDef_pairMem.relabel ![0, 1, 3]).and <|
        UniformDef.ex <| UniformDef.ex <|
          (uDef_pairMem.relabel ![1, 0, 8]).and <|
          (UniformDef.of_mem 0 4).and <|
          (uDef_pairMem.relabel ![2, 0, 5]).and <|
          (uDef_hasForcesEq.relabel ![4, 5, 2, 7, 1])

/-- Soundness of `HasForcesSub` in ANY transitive class `C`. -/
theorem HasForcesSub.forcesSub {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}}
    (h : HasForcesSub C pSet leSet p σ τ) : ForcesSub pSet leSet p σ τ := by
  obtain ⟨T, _, F, _, _, _, T₂, _, hTtr, hσT, hτT, _, rfl, hFfunc, hFstep, S, hS, hpS⟩ := h
  exact (fSub_table_match hTtr hFfunc.2 hFstep (σ, τ) hσT hτT S hS p).mp hpS

/-- Soundness of `HasForcesEq` in ANY transitive class `C`. -/
theorem HasForcesEq.forcesEq {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}}
    (h : HasForcesEq C pSet leSet p σ τ) : ForcesEq pSet leSet p σ τ :=
  ⟨h.1.forcesSub, h.2.forcesSub⟩

private lemma exists_fSub_table_in_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    ∃ T ∈ rankSlice M θ, ∃ F ∈ rankSlice M θ, ∃ P₀ ∈ rankSlice M θ, ∃ T₂ ∈ rankSlice M θ,
      T.IsTransitive ∧ σ ∈ T ∧ τ ∈ T ∧
      (∀ z ∈ setClass (rankSlice M θ), z ∈ P₀ ↔ z ⊆ pSet) ∧ T₂ = T.prod T ∧
      ZFSet.IsFunc T₂ P₀ F ∧
      (∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
        FSubStep pSet leSet c d F S) ∧
      ∀ c ∈ T, ∀ d ∈ T, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F →
        ∀ q, q ∈ S ↔ ForcesSub pSet leSet q c d := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  have hpM := (mem_rankSlice_iff.mp hpθ).2
  have hleM := (mem_rankSlice_iff.mp hleθ).2
  have hσM := (mem_rankSlice_iff.mp hσθ).2
  have hτM := (mem_rankSlice_iff.mp hτθ).2
  have hlt1 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 1 < θ := fun hγ ↦
    hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hγ
  have hlt2 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 2 < θ := fun hγ ↦ by
    have h := hlt1 (hlt1 hγ); simpa [add_assoc, one_add_one_eq_two] using h
  let T := ZFSet.trcl {σ, τ}
  have hTM : T ∈ M := hzf.trcl_mem (hrud.upair_mem hσM hτM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {σ, τ}
  have hσT : σ ∈ T := ZFSet.subset_trcl {σ, τ} (ZFSet.mem_insert_iff.mpr (.inl rfl))
  have hτT : τ ∈ T :=
    ZFSet.subset_trcl {σ, τ} (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
  let α : Ordinal.{u} := max (max σ.rank τ.rank) pSet.rank
  have hαθ : α < θ := max_lt (max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hσθ).1)
    (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hτθ).1))
    (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpθ).1)
  have hTθ : T ∈ rankSlice M θ := by
    have hsub : T ⊆ ZFSet.vonNeumann (α + 1) :=
      ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_vonNeumann (α + 1)) fun z hz ↦ by
        rw [ZFSet.mem_vonNeumann]
        rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
        · exact Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
        · rw [ZFSet.mem_singleton.mp hz']
          exact Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
    exact mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (((ZFSet.subset_vonNeumann.mp hsub).trans_lt
        (Order.lt_succ _)).trans (by
          simpa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using hlt2 hαθ)), hTM⟩
  let P₀ := M.powersetM pSet
  have hP₀M : P₀ ∈ M := hzf.powersetM_mem hpM
  have hP₀rk : P₀.rank ≤ pSet.rank + 1 := ZFSet.subset_vonNeumann.mp fun z hz ↦
    ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (ZFSet.subset_vonNeumann.mp fun w hw ↦
      ZFSet.mem_vonNeumann.mpr (ZFSet.rank_lt_of_mem ((mem_powersetM_iff.mp hz).1 hw))))
  have hP₀θ : P₀ ∈ rankSlice M θ := mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr
      (hP₀rk.trans_lt (Order.lt_succ _ |>.trans (by
        simpa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using
          hlt2 (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hpθ).1)))),
      hP₀M⟩
  let T₂ := T.prod T
  have hT₂M : T₂ ∈ M := hrud.prod_mem hTM hTM
  have hT₂θ : T₂ ∈ rankSlice M θ := by
    have hTsub : T ⊆ rankSlice M (α + 1) := fun z hz ↦ mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hz).trans_le
        (ZFSet.subset_vonNeumann.mp
          (ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_vonNeumann (α + 1)) fun u hu ↦ by
            rw [ZFSet.mem_vonNeumann]
            rcases ZFSet.mem_insert_iff.mp hu with rfl | hu'
            · exact Order.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
            · rw [ZFSet.mem_singleton.mp hu']
              exact Order.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))))),
       htr.mem_of_mem hTM hz⟩
    have hT₂rk : T₂.rank ≤ (α + 1) + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hw
      exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf (hTsub ha) (hTsub hb))).1
    exact mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (hT₂rk.trans_lt (hlt1 (hlt2 (hlt1 hαθ)) |> fun h ↦
        (Order.lt_succ _).trans (by simpa [Order.succ_eq_add_one] using h))), hT₂M⟩
  obtain ⟨F, hFM, hFfunc, hFspec⟩ := hzf.exists_forcesSub_table hpM hleM hTM hTtr
  have hFθ : F ∈ rankSlice M θ := by
    let β := max T₂.rank P₀.rank
    have hβθ : β < θ := max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hT₂θ).1)
      (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hP₀θ).1)
    have hFrk : F.rank ≤ β + 2 := ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hFfunc.1 hw)
      have haR : a ∈ rankSlice M β := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem ha).trans_le (le_max_left _ _)),
          htr.mem_of_mem hT₂M ha⟩
      have hbR : b ∈ rankSlice M β := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_lt_of_mem hb).trans_le (le_max_right _ _)),
          htr.mem_of_mem hP₀M hb⟩
      exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf haR hbR)).1
    exact mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (hFrk.trans_lt ((Order.lt_succ _).trans
        (by simpa [Order.succ_eq_add_one] using hlt1 (hlt2 hβθ)))), hFM⟩
  refine ⟨T, hTθ, F, hFθ, P₀, hP₀θ, T₂, hT₂θ, hTtr, hσT, hτT, fun z hzθ ↦ ?_, rfl, hFfunc,
    fun c hcT d hdT S hS q ↦ ?_, hFspec⟩
  · rw [mem_powersetM_iff]
    exact ⟨fun h ↦ h.1, fun hsub ↦ ⟨hsub, (mem_rankSlice_iff.mp hzθ).2⟩⟩
  · rw [hFspec c hcT d hdT S hS q]
    refine (fSubBody_iff_forcesSub fun π s hπs π' s' hπ's' u ↦ ?_).symm
    have hπT : π ∈ T := pfa_pairL_mem hTtr (hTtr c hcT hπs)
    have hπ'T : π' ∈ T := pfa_pairL_mem hTtr (hTtr d hdT hπ's')
    obtain ⟨S₁, hS₁, _⟩ := hFfunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩)
    obtain ⟨S₂, hS₂, _⟩ := hFfunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩)
    exact ⟨⟨fun ⟨S', hS', hu⟩ ↦ (hFspec π hπT π' hπ'T S' hS' u).mp hu,
            fun h ↦ ⟨S₁, hS₁, (hFspec π hπT π' hπ'T S₁ hS₁ u).mpr h⟩⟩,
           ⟨fun ⟨S', hS', hu⟩ ↦ (hFspec π' hπ'T π hπT S' hS' u).mp hu,
            fun h ↦ ⟨S₂, hS₂, (hFspec π' hπ'T π hπT S₂ hS₂ u).mpr h⟩⟩⟩

/-- On `setClass (rankSlice M θ)` (for an uncountable `M`-cardinal `θ`), `HasForcesSub` equals
`ForcesSub`. -/
theorem hasForcesSub_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    HasForcesSub (setClass (rankSlice M θ)) pSet leSet p σ τ ↔ ForcesSub pSet leSet p σ τ := by
  refine ⟨HasForcesSub.forcesSub, fun hfor ↦ ?_⟩
  obtain ⟨T, hTθ, F, hFθ, P₀, hP₀θ, T₂, hT₂θ, hTtr, hσT, hτT, hP₀spec, hT₂eq, hFfunc, hFstep,
    hFspec⟩ := exists_fSub_table_in_rankSlice hM hωθ hθ hpθ hleθ hσθ hτθ
  obtain ⟨S, hS, _⟩ := hFfunc.2 _ (hT₂eq ▸ ZFSet.pair_mem_prod.mpr ⟨hσT, hτT⟩)
  exact ⟨T, hTθ, F, hFθ, P₀, hP₀θ, T₂, hT₂θ, hTtr, hσT, hτT, hP₀spec, hT₂eq, hFfunc, hFstep,
    S, hS, (hFspec σ hσT τ hτT S hS p).mpr hfor⟩

/-- On `setClass (rankSlice M θ)` (for an uncountable `M`-cardinal `θ`), `HasForcesEq` equals
`ForcesEq`. -/
theorem hasForcesEq_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    HasForcesEq (setClass (rankSlice M θ)) pSet leSet p σ τ ↔ ForcesEq pSet leSet p σ τ := by
  rw [hasForcesEq_iff, forcesEq_iff,
    hasForcesSub_rankSlice_iff hM hωθ hθ hpθ hleθ hσθ hτθ,
    hasForcesSub_rankSlice_iff hM hωθ hθ hpθ hleθ hτθ hσθ]

private lemma hasForcesMem_iff_of_eq {C : ZFClass.{u}} {pSet leSet p σ τ : ZFSet.{u}}
    (h : ∀ r π' s', ZFSet.pair π' s' ∈ τ →
      (HasForcesEq C pSet leSet r σ π' ↔ ForcesEq pSet leSet r σ π')) :
    HasForcesMem C pSet leSet p σ τ ↔ ForcesMem pSet leSet p σ τ := by
  rw [hasForcesMem_iff, forcesMem_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun q _ ↦ imp_congr_right fun _ ↦
    exists_congr fun r ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_congr fun π' ↦ exists_congr fun s' ↦ and_congr_right fun hπ's' ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ h r π' s' hπ's'

/-- On `setClass (rankSlice M θ)` (for an uncountable `M`-cardinal `θ`), `HasForcesMem` equals
`ForcesMem`. -/
theorem hasForcesMem_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    HasForcesMem (setClass (rankSlice M θ)) pSet leSet p σ τ ↔ ForcesMem pSet leSet p σ τ := by
  let hVtr := rankSlice_isTransitive hM.isZFModel.isTransitiveClass θ
  exact hasForcesMem_iff_of_eq fun _ _ _ hπ's' ↦
    hasForcesEq_rankSlice_iff hM hωθ hθ hpθ hleθ hσθ (pfa_pairL_mem hVtr (hVtr τ hτθ hπ's'))

/-- On any transitive `ZF`-model `M`, `HasForcesSub` equals `ForcesSub`. -/
theorem hasForcesSub_iff_forcesSub {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hσM : σ ∈ M) (hτM : τ ∈ M) :
    HasForcesSub M pSet leSet p σ τ ↔ ForcesSub pSet leSet p σ τ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  refine ⟨HasForcesSub.forcesSub, fun hfor ↦ ?_⟩
  let T := ZFSet.trcl {σ, τ}
  have hTM : T ∈ M := hM.trcl_mem (hrud.upair_mem hσM hτM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {σ, τ}
  have hσT : σ ∈ T := ZFSet.subset_trcl {σ, τ} (ZFSet.mem_insert_iff.mpr (.inl rfl))
  have hτT : τ ∈ T :=
    ZFSet.subset_trcl {σ, τ} (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))
  obtain ⟨F, hFM, hFfunc, hFspec⟩ := hM.exists_forcesSub_table hpM hleM hTM hTtr
  obtain ⟨S, hS, _⟩ := hFfunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hσT, hτT⟩)
  refine ⟨T, hTM, F, hFM, M.powersetM pSet, hM.powersetM_mem hpM, T.prod T,
    hrud.prod_mem hTM hTM, hTtr, hσT, hτT, fun z hzM ↦ by
      rw [mem_powersetM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzM⟩⟩, rfl, hFfunc,
    fun c hcT d hdT S' hS' q ↦ ?_, S, hS, (hFspec σ hσT τ hτT S hS p).mpr hfor⟩
  rw [hFspec c hcT d hdT S' hS' q]
  refine (fSubBody_iff_forcesSub fun π s hπs π' s' hπ's' u ↦ ?_).symm
  have hπT : π ∈ T := pfa_pairL_mem hTtr (hTtr c hcT hπs)
  have hπ'T : π' ∈ T := pfa_pairL_mem hTtr (hTtr d hdT hπ's')
  obtain ⟨S₁, hS₁, _⟩ := hFfunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hπT, hπ'T⟩)
  obtain ⟨S₂, hS₂, _⟩ := hFfunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hπ'T, hπT⟩)
  exact ⟨⟨fun ⟨S'', hS'', hu⟩ ↦ (hFspec π hπT π' hπ'T S'' hS'' u).mp hu,
          fun h ↦ ⟨S₁, hS₁, (hFspec π hπT π' hπ'T S₁ hS₁ u).mpr h⟩⟩,
         ⟨fun ⟨S'', hS'', hu⟩ ↦ (hFspec π' hπ'T π hπT S'' hS'' u).mp hu,
          fun h ↦ ⟨S₂, hS₂, (hFspec π' hπ'T π hπT S₂ hS₂ u).mpr h⟩⟩⟩

/-- On any transitive `ZF`-model `M`, `HasForcesEq` equals `ForcesEq`. -/
theorem hasForcesEq_iff_forcesEq {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hσM : σ ∈ M) (hτM : τ ∈ M) :
    HasForcesEq M pSet leSet p σ τ ↔ ForcesEq pSet leSet p σ τ := by
  rw [hasForcesEq_iff, forcesEq_iff,
    hasForcesSub_iff_forcesSub hM hpM hleM hσM hτM,
    hasForcesSub_iff_forcesSub hM hpM hleM hτM hσM]

/-- On any transitive `ZF`-model `M`, `HasForcesMem` equals `ForcesMem`. -/
theorem hasForcesMem_iff_forcesMem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpM : pSet ∈ M) (hleM : leSet ∈ M) (hσM : σ ∈ M) (hτM : τ ∈ M) :
    HasForcesMem M pSet leSet p σ τ ↔ ForcesMem pSet leSet p σ τ :=
  hasForcesMem_iff_of_eq fun _ _ _ hπ's' ↦
    hasForcesEq_iff_forcesEq hM hpM hleM hσM
      (pfa_pairL_mem hM.isTransitiveClass (hM.isTransitiveClass.mem_of_mem hτM hπ's'))

end TransitiveAtomicForcing

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section TransitiveAtomicForcing

/-- On the ultrapower collapse `uc.N` of `rankSlice M θ` (`ω < θ` an `M`-cardinal),
`HasForcesSub` equals `ForcesSub`. -/
theorem UltCollapse.hasForcesSub_N_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpN : pSet ∈ uc.N) (hleN : leSet ∈ uc.N) (hσN : σ ∈ uc.N) (hτN : τ ∈ uc.N) :
    HasForcesSub (setClass uc.N) pSet leSet p σ τ ↔ ForcesSub pSet leSet p σ τ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hVθM : rankSlice M θ ∈ M := hzf.pfa_rSlice_mem hθ.1
  have hVθtr : (rankSlice M θ).IsTransitive := rankSlice_isTransitive htr θ
  have hempθ : (∅ : ZFSet.{u}) ∈ rankSlice M θ :=
    empty_mem_rankSlice hzf (Ordinal.omega0_pos.trans hωθ)
  refine ⟨HasForcesSub.forcesSub, fun hfor ↦ ?_⟩
  have hTblDef : UniformDef IsTransitiveClass.{u} 0 fun C _ ↦
      ∀ pSet leSet σ τ : C, ∃ T F P₀ T₂ : C,
        T.val.IsTransitive ∧ σ.val ∈ T.val ∧ τ.val ∈ T.val ∧
        P₀.val = powersetM C pSet.val ∧ T₂.val = T.val.prod T.val ∧
        ZFSet.IsFunc T₂.val P₀.val F.val ∧
        ∀ c d S : C, c.val ∈ T.val → d.val ∈ T.val →
            ZFSet.pair (ZFSet.pair c.val d.val) S.val ∈ F.val →
          FSubStep pSet.val leSet.val c.val d.val F.val S.val :=
    UniformDef.all <| UniformDef.all <| UniformDef.all <| UniformDef.all <|
      UniformDef.ex <| UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
        (uDef_isTransitive.relabel ![3]).and <|
        (UniformDef.of_mem 5 3).and <|
        (UniformDef.of_mem 4 3).and <|
        (uDef_isPowersetM.relabel ![7, 1]).and <|
        (uDef_isProd.relabel ![3, 3, 0]).and <|
        (uDef_isFunc.relabel ![0, 1, 2]).and <|
        (UniformDef.all <| UniformDef.all <| UniformDef.all <|
          (UniformDef.of_mem 2 6).imp <|
          (UniformDef.of_mem 1 6).imp <|
          (uDef_pairPairMem.relabel ![2, 1, 0, 5]).imp <|
          (uDef_fSubStep.relabel ![10, 9, 2, 1, 5, 0]))
  have hTblV : ∀ pSet leSet σ τ : setClass (rankSlice M θ),
      ∃ T F P₀ T₂ : setClass (rankSlice M θ),
        T.val.IsTransitive ∧ σ.val ∈ T.val ∧ τ.val ∈ T.val ∧
        P₀.val = powersetM (setClass (rankSlice M θ)) pSet.val ∧ T₂.val = T.val.prod T.val ∧
        ZFSet.IsFunc T₂.val P₀.val F.val ∧
        ∀ c d S : setClass (rankSlice M θ), c.val ∈ T.val → d.val ∈ T.val →
          ZFSet.pair (ZFSet.pair c.val d.val) S.val ∈ F.val →
          FSubStep pSet.val leSet.val c.val d.val F.val S.val := by
    intro p0 le0 σ0 τ0
    obtain ⟨T, hTθ, F, hFθ, P₀, hP₀θ, T₂, hT₂θ, hTtr, hσT, hτT, hP₀spec, hT₂eq, hFfunc,
      hFstep, _⟩ := exists_fSub_table_in_rankSlice hM hωθ hθ p0.property le0.property σ0.property
          τ0.property
    refine ⟨⟨T, hTθ⟩, ⟨F, hFθ⟩, ⟨P₀, hP₀θ⟩, ⟨T₂, hT₂θ⟩, hTtr, hσT, hτT, ?_, hT₂eq, hFfunc,
      fun c d S hc hd hS ↦ hFstep c.val hc d.val hd S.val hS⟩
    ext z; rw [mem_powersetM_iff]
    exact ⟨fun hz ↦ ⟨(hP₀spec z (hVθtr P₀ hP₀θ hz)).mp hz, hVθtr P₀ hP₀θ hz⟩,
      fun ⟨hsub, hzθ⟩ ↦ (hP₀spec z hzθ).mpr hsub⟩
  have hTblN := (uc.elementary_uniformDef hM hU hVθM hVθtr hempθ hTblDef Fin.elim0).mp hTblV
  obtain ⟨T, F, P₀, T₂, hTtr, hσT, hτT, hP₀eq, hT₂eq, hFfunc, hFstep⟩ :=
    hTblN ⟨pSet, hpN⟩ ⟨leSet, hleN⟩ ⟨σ, hσN⟩ ⟨τ, hτN⟩
  have hStepAll : ∀ c ∈ T.val, ∀ d ∈ T.val, ∀ S, ZFSet.pair (ZFSet.pair c d) S ∈ F.val →
      FSubStep pSet leSet c d F.val S := fun c hc d hd S hS ↦
    hFstep ⟨c, uc.hNtr T.val T.property hc⟩ ⟨d, uc.hNtr T.val T.property hd⟩
      ⟨S, pfa_pairR_mem uc.hNtr (uc.hNtr F.val F.property hS)⟩ hc hd hS
  obtain ⟨S, hS, _⟩ := hFfunc.2 _ (hT₂eq ▸ ZFSet.pair_mem_prod.mpr ⟨hσT, hτT⟩)
  refine ⟨T.val, T.property, F.val, F.property, P₀.val, P₀.property, T₂.val, T₂.property, hTtr,
      hσT, hτT,
    fun z hzN ↦ by rw [hP₀eq, mem_powersetM_iff]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hzN⟩⟩,
    hT₂eq, hFfunc, hStepAll, S, hS, ?_⟩
  exact (fSub_table_match hTtr (hT₂eq ▸ hFfunc.2) hStepAll (σ, τ) hσT hτT S hS p).mpr hfor

/-- On `uc.N`, `HasForcesEq` equals `ForcesEq`. -/
theorem UltCollapse.hasForcesEq_N_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpN : pSet ∈ uc.N) (hleN : leSet ∈ uc.N) (hσN : σ ∈ uc.N) (hτN : τ ∈ uc.N) :
    HasForcesEq (setClass uc.N) pSet leSet p σ τ ↔ ForcesEq pSet leSet p σ τ := by
  rw [hasForcesEq_iff, forcesEq_iff,
    uc.hasForcesSub_N_iff hM hU hωθ hθ hpN hleN hσN hτN,
    uc.hasForcesSub_N_iff hM hU hωθ hθ hpN hleN hτN hσN]

/-- On `uc.N`, `HasForcesMem` equals `ForcesMem`. -/
theorem UltCollapse.hasForcesMem_N_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpN : pSet ∈ uc.N) (hleN : leSet ∈ uc.N) (hσN : σ ∈ uc.N) (hτN : τ ∈ uc.N) :
    HasForcesMem (setClass uc.N) pSet leSet p σ τ ↔ ForcesMem pSet leSet p σ τ :=
  hasForcesMem_iff_of_eq fun _ _ _ hπ's' ↦
    uc.hasForcesEq_N_iff hM hU hωθ hθ hpN hleN hσN
      (pfa_pairL_mem uc.hNtr (uc.hNtr τ hτN hπ's'))

/-- Convenience wrapper for `UltCollapse.elementary_uniformDef` on `V = rankSlice M θ`
(`ω < θ` an `M`-cardinal). -/
theorem UltCollapse.elementary_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {k : ℕ} {R : (C : ZFClass.{u}) → (Fin k → C) → Prop}
    (hR : UniformDef IsTransitiveClass.{u} k R)
    (xs : Fin k → setClass (rankSlice M θ)) :
    R (setClass (rankSlice M θ)) xs ↔
      R (setClass uc.N) (fun i ↦ ⟨uc.jApp (xs i).val, uc.jApp_mem_N (xs i).property⟩) :=
  uc.elementary_uniformDef hM hU (hM.isZFModel.pfa_rSlice_mem hθ.1)
    (rankSlice_isTransitive hM.isZFModel.isTransitiveClass θ)
    (empty_mem_rankSlice hM.isZFModel (Ordinal.omega0_pos.trans hωθ)) hR xs

/-- Preservation of `ForcesEq` by `uc.jApp` on `rankSlice M θ` (`ω < θ` an `M`-cardinal). -/
theorem UltCollapse.forcesEq_jApp_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hqθ : p ∈ rankSlice M θ) (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    ForcesEq pSet leSet p σ τ ↔
      ForcesEq (uc.jApp pSet) (uc.jApp leSet) (uc.jApp p) (uc.jApp σ) (uc.jApp τ) := by
  rw [← hasForcesEq_rankSlice_iff hM hωθ hθ hpθ hleθ hσθ hτθ,
    ← uc.hasForcesEq_N_iff hM hU hωθ hθ (uc.jApp_mem_N hpθ) (uc.jApp_mem_N hleθ)
      (uc.jApp_mem_N hσθ) (uc.jApp_mem_N hτθ)]
  exact uc.elementary_rankSlice hM hU hωθ hθ uDef_hasForcesEq
    ![⟨pSet, hpθ⟩, ⟨leSet, hleθ⟩, ⟨p, hqθ⟩, ⟨σ, hσθ⟩, ⟨τ, hτθ⟩]

/-- Preservation of `ForcesMem` by `uc.jApp` on `rankSlice M θ` (`ω < θ` an `M`-cardinal). -/
theorem UltCollapse.forcesMem_jApp_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {pSet leSet p σ τ : ZFSet.{u}}
    (hpθ : pSet ∈ rankSlice M θ) (hleθ : leSet ∈ rankSlice M θ)
    (hqθ : p ∈ rankSlice M θ) (hσθ : σ ∈ rankSlice M θ) (hτθ : τ ∈ rankSlice M θ) :
    ForcesMem pSet leSet p σ τ ↔
      ForcesMem (uc.jApp pSet) (uc.jApp leSet) (uc.jApp p) (uc.jApp σ) (uc.jApp τ) := by
  rw [← hasForcesMem_rankSlice_iff hM hωθ hθ hpθ hleθ hσθ hτθ,
    ← uc.hasForcesMem_N_iff hM hU hωθ hθ (uc.jApp_mem_N hpθ) (uc.jApp_mem_N hleθ)
      (uc.jApp_mem_N hσθ) (uc.jApp_mem_N hτθ)]
  exact uc.elementary_rankSlice hM hU hωθ hθ uDef_hasForcesMem
    ![⟨pSet, hpθ⟩, ⟨leSet, hleθ⟩, ⟨p, hqθ⟩, ⟨σ, hσθ⟩, ⟨τ, hτθ⟩]

end TransitiveAtomicForcing

end PaperLib.SetTheory

namespace ZFClass

open PaperLib.SetTheory

section TransitiveAtomicForcing

/-- Table-based characterization of `c = ZFSet.checkName ∅ x` inside a transitive class `C`. -/
def HasCheckName (C : ZFClass.{u}) (x c : ZFSet.{u}) : Prop :=
  ∃ T ∈ C, ∃ F ∈ C,
    T.IsTransitive ∧ x ∈ T ∧ ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = T ∧
    (∀ a ∈ T, ∀ y, ZFSet.pair a y ∈ F →
      (∀ z ∈ y, ∃ b ∈ a, ∃ w, ZFSet.pair b w ∈ F ∧ z = ZFSet.pair w ∅) ∧
      (∀ b ∈ a, ∀ w, ZFSet.pair b w ∈ F → ∃ z ∈ y, z = ZFSet.pair w ∅)) ∧
    ZFSet.pair x c ∈ F

@[simp]
theorem hasCheckName_iff {C : ZFClass.{u}} {x c : ZFSet.{u}} :
    HasCheckName C x c ↔
      ∃ T ∈ C, ∃ F ∈ C,
        T.IsTransitive ∧ x ∈ T ∧ ZFSet.IsZFPartialFunc F ∧ ZFSet.pfaDm F = T ∧
        (∀ a ∈ T, ∀ y, ZFSet.pair a y ∈ F →
          (∀ z ∈ y, ∃ b ∈ a, ∃ w, ZFSet.pair b w ∈ F ∧ z = ZFSet.pair w ∅) ∧
          (∀ b ∈ a, ∀ w, ZFSet.pair b w ∈ F → ∃ z ∈ y, z = ZFSet.pair w ∅)) ∧
        ZFSet.pair x c ∈ F := Iff.rfl

/-- `HasCheckName` is uniformly definable across all transitive classes. -/
theorem uDef_hasCheckName :
    UniformDef IsTransitiveClass.{u} 2 (fun C xs ↦ HasCheckName C (xs 0).val (xs 1).val) :=
  UniformDef.congr (fun C htr xs ↦ by
    simp only [hasCheckName_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    constructor
    · rintro ⟨T, hTC, F, hFC, hTtr, hxT, hFPF, hFdom, hStep, hxc⟩
      have hempT : (∅ : ZFSet.{u}) ∈ T := by
        obtain ⟨m, _, hmMin⟩ :=
          (ZFSet.wellFounded_epsRel T).has_min {u : T | True} ⟨⟨(xs 0).val, hxT⟩, trivial⟩
        have hm0 : m.val = ∅ := ZFSet.ext fun z ↦
          ⟨fun hz ↦ (hmMin ⟨z, hTtr m.val m.property hz⟩ trivial
            (ZFSet.pair_mem_epsRel_iff.mpr ⟨hTtr m.val m.property hz, m.property, hz⟩)).elim,
           fun h ↦ (ZFSet.notMem_empty _ h).elim⟩
        exact hm0 ▸ m.property
      refine ⟨⟨T, hTC⟩, ⟨F, hFC⟩, ⟨∅, htr.mem_of_mem hTC hempT⟩, hTtr, hxT, hFPF, hFdom.symm, rfl,
        fun a y ha hay ↦ ⟨fun z hz ↦ ?_, fun b hb w hbw ↦ ?_⟩, hxc⟩
      · obtain ⟨b, hba, w, hbw, hzeq⟩ := (hStep a.val ha y.val hay).1 z.val hz
        exact ⟨⟨b, htr.mem_of_mem a.property hba⟩, hba,
          ⟨w, pfa_pairR_mem htr (htr.mem_of_mem hFC hbw)⟩, hbw, hzeq⟩
      · obtain ⟨z, hzy, hzeq⟩ := (hStep a.val ha y.val hay).2 b.val hb w.val hbw
        exact ⟨⟨z, htr.mem_of_mem y.property hzy⟩, hzy, hzeq⟩
    · rintro ⟨T, F, e, hTtr, hxT, hFPF, hFdom, he0, hStep, hxc⟩
      refine ⟨T.val, T.property, F.val, F.property, hTtr, hxT, hFPF, hFdom.symm, fun a ha y hay ↦
          ?_, hxc⟩
      have haC : a ∈ C := htr.mem_of_mem T.property ha
      have hyC : y ∈ C := pfa_pairR_mem htr (htr.mem_of_mem F.property hay)
      refine ⟨fun z hzy ↦ ?_, fun b hba w hbw ↦ ?_⟩
      · obtain ⟨b, hba, w, hbw, hzeq⟩ :=
          (hStep ⟨a, haC⟩ ⟨y, hyC⟩ ha hay).1 ⟨z, htr.mem_of_mem hyC hzy⟩ hzy
        exact ⟨b.val, hba, w.val, hbw, he0 ▸ hzeq⟩
      · obtain ⟨z, hzy, hzeq⟩ := (hStep ⟨a, haC⟩ ⟨y, hyC⟩ ha hay).2
          ⟨b, htr.mem_of_mem haC hba⟩ hba ⟨w, pfa_pairR_mem htr (htr.mem_of_mem F.property hbw)⟩ hbw
        exact ⟨z.val, hzy, he0 ▸ hzeq⟩) <|
    UniformDef.ex <| UniformDef.ex <| UniformDef.ex <|
      (uDef_isTransitive.relabel ![2]).and <|
      (UniformDef.of_mem 3 2).and <|
      (uDef_isPartialFunc.relabel ![1]).and <|
      (uDef_isDom.relabel ![1, 2]).and <|
      (uDef_isEmpty.relabel ![0]).and <|
      (UniformDef.all <| UniformDef.all <|
        (UniformDef.of_mem 1 4).imp <|
        (uDef_pairMem.relabel ![1, 0, 3]).imp <|
        (UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
          UniformDef.ex <| (UniformDef.of_mem 0 3).and <|
          UniformDef.ex <| (uDef_pairMem.relabel ![1, 0, 6]).and
            (uDef_isPair.relabel ![0, 5, 2])).and <|
        (UniformDef.all <| (UniformDef.of_mem 0 2).imp <|
          UniformDef.all <| (uDef_pairMem.relabel ![1, 0, 5]).imp <|
          UniformDef.ex <| (UniformDef.of_mem 0 3).and
            (uDef_isPair.relabel ![1, 5, 0]))).and <|
      (uDef_pairMem.relabel ![3, 4, 1])

/-- Soundness of `HasCheckName` in ANY transitive class `C`. -/
theorem HasCheckName.eq {C : ZFClass.{u}} {x c : ZFSet.{u}}
    (h : HasCheckName C x c) : c = ZFSet.checkName (∅ : ZFSet.{u}) x := by
  obtain ⟨T, _, F, _, hTtr, hxT, hFPF, hFdom, hStep, hxc⟩ := h
  have hall : ∀ a ∈ T, ∀ y, ZFSet.pair a y ∈ F → y = ZFSet.checkName (∅ : ZFSet.{u}) a := by
    intro a
    induction a using ZFSet.inductionOn with
    | h a ih =>
      intro haT y hay
      ext z
      rw [ZFSet.pfa_mem_check_iff]
      constructor
      · intro hzy
        obtain ⟨b, hba, w, hbw, rfl⟩ := (hStep a haT y hay).1 z hzy
        exact ⟨b, hba, by rw [ih b hba (hTtr a haT hba) w hbw]⟩
      · rintro ⟨b, hba, rfl⟩
        have hbT : b ∈ T := hTtr a haT hba
        obtain ⟨w, hbw⟩ := ZFSet.pfa_mem_dom_i.mp (hFdom.symm ▸ hbT)
        obtain ⟨z, hzy, rfl⟩ := (hStep a haT y hay).2 b hba w hbw
        rwa [ih b hba hbT w hbw] at hzy
  exact hall x hxT c hxc

/-- On `rankSlice M θ` (`ω < θ` an `M`-cardinal), `HasCheckName` characterizes `checkName ∅`
and `checkName ∅ x ∈ rankSlice M θ`. -/
theorem checkName_mem_rankSlice {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {x : ZFSet.{u}} (hxθ : x ∈ rankSlice M θ) :
    ZFSet.checkName (∅ : ZFSet.{u}) x ∈ rankSlice M θ := by
  let hzf := hM.isZFModel
  obtain ⟨hxV, hxM⟩ := mem_rankSlice_iff.mp hxθ
  have hxr : x.rank < θ := ZFSet.mem_vonNeumann.mp hxV
  have h3x : (3 : Ordinal.{u}) * x.rank < θ :=
    (three_mul_lt_add_omega0 x.rank).trans (hM.add_lt_of_isInnerModelCardinal hωθ.le hθ hxr hωθ)
  obtain ⟨f, hfM, _, _, hfx⟩ :=
    hzf.exists_checkName_func hzf.isRudimentaryClosed.empty_mem
      (hzf.isRudimentaryClosed.singleton_mem hxM)
  have hcM : ZFSet.checkName (∅ : ZFSet.{u}) x ∈ M :=
    pfa_pairR_mem hzf.isTransitiveClass
      (hzf.isTransitiveClass.mem_of_mem hfM (hfx x (ZFSet.mem_singleton.mpr rfl)))
  exact mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr ((rank_checkName_empty_le x).trans_lt h3x), hcM⟩

/-- On `rankSlice M θ` (`ω < θ` an `M`-cardinal), `HasCheckName` equals `c = checkName ∅ x`. -/
theorem hasCheckName_rankSlice_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {θ : Ordinal.{u}} (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    {x c : ZFSet.{u}} (hxθ : x ∈ rankSlice M θ) :
    HasCheckName (setClass (rankSlice M θ)) x c ↔ c = ZFSet.checkName (∅ : ZFSet.{u}) x := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  refine ⟨HasCheckName.eq, fun hEq ↦ ?_⟩
  subst hEq
  have hxM : x ∈ M := (mem_rankSlice_iff.mp hxθ).2
  have hlt1 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 1 < θ := fun hγ ↦
    hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hγ
  have hlt2 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 2 < θ := fun hγ ↦ by
    have h := hlt1 (hlt1 hγ); simpa [add_assoc, one_add_one_eq_two] using h
  let T := ZFSet.trcl {x}
  have hTM : T ∈ M := hzf.trcl_mem (hrud.singleton_mem hxM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {x}
  have hxT : x ∈ T := ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)
  have hTsub : T ⊆ ZFSet.vonNeumann (x.rank + 1) :=
    ZFSet.trcl_subset_of_isTransitive (ZFSet.isTransitive_vonNeumann (x.rank + 1)) fun z hz ↦ by
      rw [ZFSet.mem_singleton.mp hz, ZFSet.mem_vonNeumann]; exact Order.lt_succ _
  have hxr : x.rank < θ := ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp hxθ).1
  have hTθ : T ∈ rankSlice M θ := mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr
      (((ZFSet.subset_vonNeumann.mp hTsub).trans_lt (Order.lt_succ _)).trans
        (by simpa [Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] using hlt2 hxr)), hTM⟩
  obtain ⟨F, hFM, hFPF, hFdom, hFspec⟩ := hzf.exists_checkName_func hrud.empty_mem hTM
  have hFrk : F.rank ≤ (3 : Ordinal.{u}) * (x.rank + 1) + 2 :=
    ZFSet.subset_vonNeumann.mp fun w hw ↦ by
      obtain ⟨a, y, rfl⟩ := hFPF.1 w hw
      have haT : a ∈ T := hFdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨y, hw⟩
      have hyEq : y = ZFSet.checkName (∅ : ZFSet.{u}) a :=
        hFPF.2 a y _ hw (hFspec a haT)
      have haLt : a.rank < x.rank + 1 := ZFSet.mem_vonNeumann.mp (hTsub haT)
      have hyLt : y.rank < (3 : Ordinal.{u}) * (x.rank + 1) := by
        rw [hyEq]
        refine (rank_checkName_empty_le a).trans_lt ?_
        have hsucc : a.rank + 1 ≤ x.rank + 1 := Order.succ_le_of_lt haLt
        have h3pos : (0 : Ordinal.{u}) < 3 := by exact_mod_cast (by decide : (0 : ℕ) < 3)
        have h3lt : (3 : Ordinal.{u}) * a.rank < (3 : Ordinal.{u}) * (a.rank + 1) := by
          rw [mul_add, mul_one]; simp
        exact h3lt.trans_le (mul_le_mul_right hsucc 3)
      have h1le3 : (1 : Ordinal.{u}) ≤ 3 := by exact_mod_cast (by decide : (1 : ℕ) ≤ 3)
      have haR : a ∈ rankSlice M ((3 : Ordinal.{u}) * (x.rank + 1)) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr (haLt.trans_le (by
          simpa [one_mul] using mul_le_mul_left h1le3 (x.rank + 1))),
          htr.mem_of_mem hTM haT⟩
      have hyR : y ∈ rankSlice M ((3 : Ordinal.{u}) * (x.rank + 1)) := mem_rankSlice_iff.mpr
        ⟨ZFSet.mem_vonNeumann.mpr hyLt, pfa_pairR_mem htr (htr.mem_of_mem hFM hw)⟩
      exact (mem_rankSlice_iff.mp (pair_mem_rankSlice hzf haR hyR)).1
  have h3succ : (3 : Ordinal.{u}) * (x.rank + 1) < θ :=
    (three_mul_lt_add_omega0 (x.rank + 1)).trans
      (hM.add_lt_of_isInnerModelCardinal hωθ.le hθ (hlt1 hxr) hωθ)
  have hFθ : F ∈ rankSlice M θ := mem_rankSlice_iff.mpr
    ⟨ZFSet.mem_vonNeumann.mpr
      (hFrk.trans_lt ((Order.lt_succ _).trans
        (by simpa [Order.succ_eq_add_one] using hlt1 (hlt2 h3succ)))), hFM⟩
  refine ⟨T, hTθ, F, hFθ, hTtr, hxT, hFPF, hFdom, fun a haT y hay ↦ ?_, hFspec x hxT⟩
  have hyEq : y = ZFSet.checkName (∅ : ZFSet.{u}) a := hFPF.2 a y _ hay (hFspec a haT)
  refine ⟨fun z hzy ↦ ?_, fun b hba w hbw ↦ ?_⟩
  · rw [hyEq] at hzy
    obtain ⟨b, hba, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hzy
    exact ⟨b, hba, ZFSet.checkName (∅ : ZFSet.{u}) b, hFspec b (hTtr a haT hba), rfl⟩
  · have hwEq : w = ZFSet.checkName (∅ : ZFSet.{u}) b :=
      hFPF.2 b w _ hbw (hFspec b (hTtr a haT hba))
    exact ⟨ZFSet.pair w ∅, hyEq ▸ ZFSet.pfa_mem_check_iff.mpr ⟨b, hba, by rw [hwEq]⟩, rfl⟩

/-- On any transitive `ZF`-model `M`, `HasCheckName M x c ↔ c = checkName ∅ x`. -/
theorem hasCheckName_iff_eq {M : ZFClass.{u}} (hM : M.IsZFModel) {x c : ZFSet.{u}} (hxM : x ∈ M) :
    HasCheckName M x c ↔ c = ZFSet.checkName (∅ : ZFSet.{u}) x := by
  refine ⟨HasCheckName.eq, fun hEq ↦ ?_⟩
  subst hEq
  let T := ZFSet.trcl {x}
  have hTM : T ∈ M := hM.trcl_mem (hM.isRudimentaryClosed.singleton_mem hxM)
  have hTtr : T.IsTransitive := ZFSet.isTransitive_trcl {x}
  have hxT : x ∈ T := ZFSet.subset_trcl {x} (ZFSet.mem_singleton.mpr rfl)
  obtain ⟨F, hFM, hFPF, hFdom, hFspec⟩ :=
    hM.exists_checkName_func hM.isRudimentaryClosed.empty_mem hTM
  refine ⟨T, hTM, F, hFM, hTtr, hxT, hFPF, hFdom, fun a haT y hay ↦ ?_, hFspec x hxT⟩
  have hyEq : y = ZFSet.checkName (∅ : ZFSet.{u}) a := hFPF.2 a y _ hay (hFspec a haT)
  refine ⟨fun z hzy ↦ ?_, fun b hba w hbw ↦ ?_⟩
  · rw [hyEq] at hzy
    obtain ⟨b, hba, rfl⟩ := ZFSet.pfa_mem_check_iff.mp hzy
    exact ⟨b, hba, ZFSet.checkName (∅ : ZFSet.{u}) b, hFspec b (hTtr a haT hba), rfl⟩
  · have hwEq : w = ZFSet.checkName (∅ : ZFSet.{u}) b :=
      hFPF.2 b w _ hbw (hFspec b (hTtr a haT hba))
    exact ⟨ZFSet.pair w ∅, hyEq ▸ ZFSet.pfa_mem_check_iff.mpr ⟨b, hba, by rw [hwEq]⟩, rfl⟩

end TransitiveAtomicForcing

end ZFClass

open ZFClass

namespace PaperLib.SetTheory

section TransitiveAtomicForcing

/-- `uc.N` is closed under ordered pairing when `V = rankSlice M θ` (`ω < θ` an `M`-cardinal). -/
theorem UltCollapse.pair_mem_N {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {a b : ZFSet.{u}} (haN : a ∈ uc.N) (hbN : b ∈ uc.N) :
    ZFSet.pair a b ∈ uc.N := by
  let hzf := hM.isZFModel
  have hDef : UniformDef IsTransitiveClass.{u} 0
      (fun C _ ↦ ∀ a b : C, ∃ p : C, p.val = ZFSet.pair a.val b.val) :=
    UniformDef.all <| UniformDef.all <| UniformDef.ex (uDef_isPair.relabel ![2, 1, 0])
  have hV : ∀ a b : setClass (rankSlice M θ),
      ∃ p : setClass (rankSlice M θ), p.val = ZFSet.pair a.val b.val := fun a b ↦ by
    have hlt2 : ∀ {γ : Ordinal.{u}}, γ < θ → γ + 2 < θ := fun hγ ↦ by
      have h := hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ
        (hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hγ)
      simpa [add_assoc, one_add_one_eq_two] using h
    let α := max a.val.rank b.val.rank
    have hαθ : α < θ := max_lt (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp a.property).1)
      (ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp b.property).1)
    have ha' : a.val ∈ rankSlice M (α + 1) := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_left _ _)),
        (mem_rankSlice_iff.mp a.property).2⟩
    have hb' : b.val ∈ rankSlice M (α + 1) := mem_rankSlice_iff.mpr
      ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ_of_le (le_max_right _ _)),
        (mem_rankSlice_iff.mp b.property).2⟩
    have hp := pair_mem_rankSlice hzf ha' hb'
    have hlt3 : (α + 1) + 2 < θ := hlt2 (hM.add_one_lt_of_isInnerModelCardinal hωθ.le hθ hαθ)
    exact ⟨⟨ZFSet.pair a.val b.val, rankSlice_subset_of_le hlt3.le hp⟩, rfl⟩
  obtain ⟨p, hpEq⟩ :=
    (uc.elementary_rankSlice hM hU hωθ hθ hDef Fin.elim0).mp hV ⟨a, haN⟩ ⟨b, hbN⟩
  exact hpEq ▸ p.property

/-- On `uc.N`, `checkName ∅ x ∈ uc.N` and `HasCheckName (setClass uc.N) x c ↔ c = checkName ∅ x`. -/
theorem UltCollapse.checkName_mem_N_and_hasCheckName_iff {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {x : ZFSet.{u}} (hxN : x ∈ uc.N) :
    ZFSet.checkName (∅ : ZFSet.{u}) x ∈ uc.N ∧
      ∀ c : ZFSet.{u},
        HasCheckName (setClass uc.N) x c ↔ c = ZFSet.checkName (∅ : ZFSet.{u}) x := by
  have hTotDef : UniformDef IsTransitiveClass.{u} 0
      (fun C _ ↦ ∀ x : C, ∃ c : C, HasCheckName C x.val c.val) :=
    UniformDef.all <| UniformDef.ex (uDef_hasCheckName.relabel ![1, 0])
  have hTotV : ∀ x : setClass (rankSlice M θ),
      ∃ c : setClass (rankSlice M θ), HasCheckName (setClass (rankSlice M θ)) x.val c.val := fun x ↦
    ⟨⟨ZFSet.checkName (∅ : ZFSet.{u}) x.val, checkName_mem_rankSlice hM hωθ hθ x.property⟩,
      (hasCheckName_rankSlice_iff hM hωθ hθ x.property).mpr rfl⟩
  obtain ⟨c, hcHas⟩ :=
    (uc.elementary_rankSlice hM hU hωθ hθ hTotDef Fin.elim0).mp hTotV ⟨x, hxN⟩
  have hcEq : c.val = ZFSet.checkName (∅ : ZFSet.{u}) x := hcHas.eq
  exact ⟨hcEq ▸ c.property, fun d ↦ ⟨HasCheckName.eq, fun hd ↦ hd ▸ hcEq ▸ hcHas⟩⟩

/-- `uc.jApp (checkName ∅ x) = checkName ∅ (uc.jApp x)` for all `x ∈ rankSlice M θ`. -/
theorem UltCollapse.checkName_jApp {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {κ lam θ : Ordinal.{u}} {Psub U : ZFSet.{u}}
    (hU : M.IsSupercompactMeasure κ lam Psub U)
    (hωθ : Ordinal.omega0 < θ) (hθ : M.IsInnerModelCardinal θ)
    (uc : UltCollapse M Psub U (rankSlice M θ))
    {x : ZFSet.{u}} (hxθ : x ∈ rankSlice M θ) :
    uc.jApp (ZFSet.checkName (∅ : ZFSet.{u}) x) = ZFSet.checkName (∅ : ZFSet.{u}) (uc.jApp x) := by
  have hcθ := checkName_mem_rankSlice hM hωθ hθ hxθ
  have hHasV : HasCheckName (setClass (rankSlice M θ)) x (ZFSet.checkName ∅ x) :=
    (hasCheckName_rankSlice_iff hM hωθ hθ hxθ).mpr rfl
  have hHasN : HasCheckName (setClass uc.N) (uc.jApp x) (uc.jApp (ZFSet.checkName ∅ x)) :=
    (uc.elementary_rankSlice hM hU hωθ hθ uDef_hasCheckName
      ![⟨x, hxθ⟩, ⟨ZFSet.checkName ∅ x, hcθ⟩]).mp hHasV
  exact hHasN.eq

end TransitiveAtomicForcing

end PaperLib.SetTheory
