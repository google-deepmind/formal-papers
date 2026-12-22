module

public import PaperLib.SetTheory.Cardinal.ClubFilter
public import PaperLib.SetTheory.Cardinal.WeakPower

/-!
# Silver's Theorem on $\mathrm{SCH}$ from Regular $\lambda^{\aleph_0} = \lambda$

This module proves in ZFC (formalized under standard Lean axioms, via Baumgartner–Prikry's
elementary proof of Silver's theorem,
1977) that if every regular cardinal $\lambda \ge \aleph_2$ satisfies $\lambda^{\aleph_0} =
\lambda$, then the global Singular Cardinals Hypothesis `Cardinal.SingularCardinalsHypothesis`
holds:
1. For singular $\mu$ with $\mathrm{cf}(\mu) = \aleph_0$ and $2^{\aleph_0} < \mu$,
   $\mu^{\aleph_0} \le (\mu^+)^{\aleph_0} = \mu^+$ since $\mu^+ \ge \aleph_2$ is regular.
2. For singular $\mu$ with $\theta = \mathrm{cf}(\mu) > \aleph_0$ and $2^\theta < \mu$, induction
   below $\mu$ yields $\nu^\theta \le \max(\nu^+, 2^\theta)$ for all $\nu < \mu$, and
   Baumgartner–Prikry's almost-disjoint function bound via Fodor's lemma on $\theta$ yields
   $\mu^\theta = \mu^+$.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace Cardinal

section FodorRegularUncountable

private lemma isRegularCardinalOrder_toType {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    IsRegularCardinalOrder θ.ord.ToType :=
  ⟨by rw [Ordinal.type_toType, ← Ordinal.cof_type θ.ord.ToType, Ordinal.type_toType, hθ.cof_ord]⟩

private lemma cof_toType_ne_aleph0 {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hgt : ℵ₀ < θ) :
    Order.cof θ.ord.ToType ≠ ℵ₀ := by
  have := isRegularCardinalOrder_toType hθ
  rw [Order.cof_eq_cardinalMk, mk_ord_toType]
  exact hgt.ne'

private lemma nonempty_toType_of_regular {θ : Cardinal.{u}} (hθ : θ.IsRegular) :
    Nonempty θ.ord.ToType :=
  mk_ne_zero_iff.mp ((mk_ord_toType θ).symm ▸ hθ.pos.ne')

/-- Fodor's pressing-down lemma on `θ.ord.ToType` for any regular uncountable cardinal `θ`. -/
theorem exists_isStationary_fiber_of_isRegressiveOn_regular {θ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hgt : ℵ₀ < θ) {S : Set θ.ord.ToType} (hS : IsStationary S)
    {g : θ.ord.ToType → θ.ord.ToType} (hg : Set.IsRegressiveOn g S) :
    ∃ y : θ.ord.ToType, IsStationary {x ∈ S | g x = y} := by
  have hreg := isRegularCardinalOrder_toType hθ
  have hne := nonempty_toType_of_regular hθ
  have hcof := cof_toType_ne_aleph0 hθ hgt
  by_contra! hall
  have hmem : ∀ y, {x ∈ S | g x = y}ᶜ ∈ Order.clubFilter θ.ord.ToType hcof := fun y ↦ by
    by_contra hnot
    exact hall y ((Order.isStationary_iff_compl_notMem_clubFilter hcof).mpr hnot)
  have hdiag : Set.diagInter (fun y ↦ {x ∈ S | g x = y}ᶜ) ∈ Order.clubFilter θ.ord.ToType hcof :=
    (Order.isFineNormal_clubFilter hcof).isNormal.diagInter_mem hmem
  have hsub : Set.diagInter (fun y ↦ {x ∈ S | g x = y}ᶜ) ⊆ Sᶜ := fun x hx hxS ↦
    Set.mem_diagInter_iff.mp hx (g x) (hg x hxS) ⟨hxS, rfl⟩
  exact ((Order.isStationary_iff_compl_notMem_clubFilter hcof).mp hS)
    (Filter.mem_of_superset hdiag hsub)

private lemma isStationary_union_iff {θ : Cardinal.{u}} (hθ : θ.IsRegular) (hgt : ℵ₀ < θ)
    {A B : Set θ.ord.ToType} :
    IsStationary (A ∪ B) ↔ IsStationary A ∨ IsStationary B := by
  have hcof := cof_toType_ne_aleph0 hθ hgt
  rw [Order.isStationary_iff_compl_notMem_clubFilter hcof,
    Order.isStationary_iff_compl_notMem_clubFilter hcof,
    Order.isStationary_iff_compl_notMem_clubFilter hcof, Set.compl_union]
  constructor
  · intro h
    by_contra! hboth
    exact h (Filter.inter_mem hboth.1 hboth.2)
  · rintro (hA | hB) hAB
    · exact hA (Filter.mem_of_superset hAB Set.inter_subset_left)
    · exact hB (Filter.mem_of_superset hAB Set.inter_subset_right)

private lemma isClub_isLimitElement_regular {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (hgt : ℵ₀ < θ) :
    IsClub {a : θ.ord.ToType | Order.IsLimitElement a} := by
  have hlimθ : Order.IsSuccLimit θ.ord := isSuccLimit_ord hθ.aleph0_le
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {x} hxlub ↦ ?_, fun a ↦ ?_⟩
  · by_cases hxt : x ∈ t
    · exact ht hxt
    · obtain ⟨y₀, hy₀⟩ := htne
      have hy₀lt : y₀ < x := lt_of_le_of_ne (hxlub.1 hy₀) fun h ↦ hxt (h ▸ hy₀)
      refine ⟨⟨y₀, hy₀lt⟩, fun z hzx ↦ ?_⟩
      have hnot_ub : ¬ (∀ y ∈ t, y ≤ z) := fun hub ↦ hzx.not_ge (hxlub.2 hub)
      push Not at hnot_ub
      obtain ⟨y, hyt, hzy⟩ := hnot_ub
      exact ⟨y, hzy, lt_of_le_of_ne (hxlub.1 hyt) fun h ↦ hxt (h ▸ hyt)⟩
  · let o : Ordinal.{u} := ((Ordinal.ToType.mk (o := θ.ord)).symm a).val
    have ho : o < θ.ord := ((Ordinal.ToType.mk (o := θ.ord)).symm a).property
    have hcard : (o + Ordinal.omega0).card < θ := by
      rw [Ordinal.card_add, Ordinal.card_omega0]
      exact add_lt_of_lt hθ.aleph0_le (lt_ord.mp ho) hgt
    let b : θ.ord.ToType := Ordinal.ToType.mk ⟨o + Ordinal.omega0, lt_ord.mpr hcard⟩
    refine ⟨b, ?_, ?_⟩
    · refine ⟨⟨Ordinal.ToType.mk ⟨0, hlimθ.bot_lt⟩, ?_⟩, fun z hzb ↦ ?_⟩
      · exact Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
          (Ordinal.omega0_pos.trans_le le_add_self))
      · let oz := ((Ordinal.ToType.mk (o := θ.ord)).symm z).val
        have hoz_lt : oz < o + Ordinal.omega0 := by
          have h1 := (Ordinal.ToType.mk (o := θ.ord)).symm.lt_iff_lt.mpr hzb
          rw [OrderIso.symm_apply_apply] at h1
          exact Subtype.mk_lt_mk.mp h1
        have hsucc_lt : oz + 1 < o + Ordinal.omega0 :=
          (Ordinal.isSuccLimit_add o Ordinal.isSuccLimit_omega0).add_one_lt hoz_lt
        let w : θ.ord.ToType := Ordinal.ToType.mk ⟨oz + 1, hsucc_lt.trans (lt_ord.mpr hcard)⟩
        refine ⟨w, ?_, Ordinal.ToType.mk.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hsucc_lt)⟩
        rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.lt_iff_lt, OrderIso.symm_apply_apply]
        exact Subtype.mk_lt_mk.mpr (Order.lt_succ oz)
    · rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.le_iff_le, OrderIso.symm_apply_apply]
      exact Subtype.mk_le_mk.mpr (le_self_add : o ≤ o + Ordinal.omega0)

end FodorRegularUncountable

section LocalSBH

/-- Localized Silver–Bukovský–Hechler bound: if local SCH holds for all singular cardinals `< μ`
satisfying `2 ^ cf < κ`, then for any infinite `lam` and any `κ < μ` with `2 ^ lam < κ`, we have
`κ ^ lam = κ` when `lam < cf(κ)` and `κ ^ lam = succ κ` when `cf(κ) ≤ lam`. -/
private lemma local_sbh_below {μ : Cardinal.{u}}
    (hIH : ∀ κ < μ, κ.IsSingular → (2 : Cardinal.{u}) ^ κ.ord.cof < κ →
      κ ^ κ.ord.cof = Order.succ κ)
    {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam) :
    ∀ κ < μ, (2 : Cardinal.{u}) ^ lam < κ →
      (lam < κ.ord.cof → κ ^ lam = κ) ∧ (κ.ord.cof ≤ lam → κ ^ lam = Order.succ κ) := by
  intro κ
  induction κ using WellFoundedLT.induction with | ind κ IH =>
  intro hκμ hlt
  have hκ_inf : ℵ₀ ≤ κ := hlam.trans ((cantor lam).le.trans hlt.le)
  have hκ_ne : κ ≠ 0 := (aleph0_pos.trans_le hκ_inf).ne'
  have hlam_ne : lam ≠ 0 := (aleph0_pos.trans_le hlam).ne'
  have h1_le_lam : (1 : Cardinal.{u}) ≤ lam := one_lt_aleph0.le.trans hlam
  have hsub : ∀ ν < κ, ν ^ lam ≤ κ := by
    intro ν hν
    rcases eq_or_ne ν 0 with rfl | _
    · simp [hlam_ne]
    rcases le_or_gt ν ((2 : Cardinal.{u}) ^ lam) with hν_le | hν_gt
    · calc ν ^ lam ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam := power_le_power_right hν_le
        _ = (2 : Cardinal.{u}) ^ (lam * lam) := power_mul.symm
        _ = (2 : Cardinal.{u}) ^ lam := by rw [mul_eq_self hlam]
        _ ≤ κ := hlt.le
    · obtain ⟨ih1, ih2⟩ := IH ν hν (hν.trans hκμ) hν_gt
      rcases lt_or_ge lam ν.ord.cof with hc | hc
      · exact (ih1 hc).le.trans hν.le
      · exact (ih2 hc).le.trans (Order.succ_le_of_lt hν)
  refine ⟨fun hcof ↦ ?_, fun hcof ↦ ?_⟩
  · refine le_antisymm ?_ (by simpa only [power_one] using power_le_power_left hκ_ne h1_le_lam)
    have hbound : ∀ f : lam.ord.ToType → κ.ord.ToType, ∃ a : κ.ord.ToType, ∀ b, f b < a := by
      intro f
      have hcard_rng : #(Set.range f) < Order.cof κ.ord.ToType := by
        rw [Ordinal.cof_toType]
        exact (mk_range_le.trans_eq (mk_ord_toType lam)).trans_lt hcof
      have hnc : ¬ IsCofinal (Set.range f) := fun hc ↦ hcard_rng.not_ge (Order.cof_le hc)
      rw [IsCofinal] at hnc; push Not at hnc
      obtain ⟨a, ha⟩ := hnc
      exact ⟨a, fun b ↦ ha (f b) ⟨b, rfl⟩⟩
    choose a ha using hbound
    let Φ : (lam.ord.ToType → κ.ord.ToType) → Σ x : κ.ord.ToType, lam.ord.ToType → Set.Iio x :=
      fun f ↦ ⟨a f, fun b ↦ ⟨f b, ha f b⟩⟩
    have hinj : Function.Injective Φ := fun f g hfg ↦
      funext fun b ↦ congr_arg
        (fun p : Σ x : κ.ord.ToType, lam.ord.ToType → Set.Iio x ↦ (p.2 b).val) hfg
    have hpiece : ∀ x : κ.ord.ToType, #(lam.ord.ToType → Set.Iio x) ≤ κ := fun x ↦ by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
      exact hsub #(Set.Iio x)
        ((Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
    calc κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := by
          rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
      _ ≤ #(Σ x : κ.ord.ToType, lam.ord.ToType → Set.Iio x) := mk_le_of_injective hinj
      _ = sum (fun x : κ.ord.ToType ↦ #(lam.ord.ToType → Set.Iio x)) := mk_sigma _
      _ ≤ #κ.ord.ToType * ⨆ x : κ.ord.ToType, #(lam.ord.ToType → Set.Iio x) := sum_le_mk_mul_iSup _
      _ ≤ κ * κ := by rw [mk_ord_toType]; exact mul_le_mul' le_rfl (ciSup_le' hpiece)
      _ = κ := mul_eq_self hκ_inf
  · let θ := κ.ord.cof
    have hθ_lt : θ < κ := hcof.trans_lt ((cantor lam).trans hlt)
    have hκ_sing : κ.IsSingular := ⟨hκ_inf, hθ_lt.ne⟩
    have h2θ_lt : (2 : Cardinal.{u}) ^ θ < κ :=
      (power_le_power_left two_ne_zero hcof).trans_lt hlt
    have hκθ : κ ^ θ = Order.succ κ := hIH κ hκμ hκ_sing h2θ_lt
    refine le_antisymm ?_ (hκθ ▸ power_le_power_left hκ_ne hcof)
    have : NoMaxOrder κ.ord.ToType := by
      rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
      exact (isSuccLimit_ord hκ_inf).isSuccPrelimit
    obtain ⟨C, hC, hC_type⟩ := Ordinal.exists_ord_cof_eq κ.ord.ToType
    have hC_gt : ∀ a : κ.ord.ToType, ∃ x : C, a < x.val := fun a ↦ by
      obtain ⟨b, hab⟩ := exists_gt a
      obtain ⟨c, hcC, hbc⟩ := hC b
      exact ⟨⟨c, hcC⟩, hab.trans_le hbc⟩
    have hC_mk : #C = θ := by
      rw [← Ordinal.card_type (· < · : C → C → Prop), hC_type, Ordinal.cof_toType, card_ord]
    choose c hc using hC_gt
    let ι : κ.ord.ToType → Σ x : C, Set.Iio x.val := fun a ↦ ⟨c a, ⟨a, hc a⟩⟩
    have hι : Function.Injective ι := fun a b hab ↦
      congr_arg (fun p : Σ x : C, Set.Iio x.val ↦ p.2.val) hab
    let ν : C → Cardinal.{u} := fun x ↦ Order.succ #(Set.Iio x.val)
    have hκ_le_prod : κ ≤ prod ν := by
      have hle_sum : κ ≤ sum (fun x : C ↦ #(Set.Iio x.val)) :=
        (mk_ord_toType κ).symm.trans_le ((mk_le_of_injective hι).trans_eq (mk_sigma _))
      exact hle_sum.trans (sum_lt_prod _ _ fun x ↦ Order.lt_succ _).le
    have hν_lt : ∀ x : C, ν x < κ := fun x ↦
      hκ_sing.isSuccLimit.succ_lt
        ((Cardinal.mk_Iio_lt x.val (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
    let e : (lam.out → ∀ x : C, (ν x).out) ≃ (∀ x : C, lam.out → (ν x).out) :=
      ⟨fun f x b ↦ f b x, fun g b x ↦ g x b, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hprod_eq : prod ν = #(∀ x : C, (ν x).out) := by rw [mk_pi]; simp only [mk_out]
    have hprod_pow : (prod ν) ^ lam = prod (fun x : C ↦ (ν x) ^ lam) := by
      calc (prod ν) ^ lam
        _ = #(∀ x : C, (ν x).out) ^ #lam.out := by rw [hprod_eq, mk_out]
        _ = #(lam.out → ∀ x : C, (ν x).out) := (power_def _ _).symm
        _ = #(∀ x : C, lam.out → (ν x).out) := mk_congr e
        _ = prod (fun x : C ↦ #(lam.out → (ν x).out)) := mk_pi _
        _ = prod (fun x : C ↦ (ν x) ^ lam) := by simp_rw [← power_def, mk_out]
    calc κ ^ lam ≤ (prod ν) ^ lam := power_le_power_right hκ_le_prod
      _ = prod (fun x : C ↦ (ν x) ^ lam) := hprod_pow
      _ ≤ prod (fun _ : C ↦ κ) := prod_le_prod _ _ fun x ↦ hsub (ν x) (hν_lt x)
      _ = κ ^ θ := by simp only [prod_const, Cardinal.lift_id, hC_mk]
      _ = Order.succ κ := hκθ

end LocalSBH

section BaumgartnerPrikrySilver

/-- Continuous strictly increasing cofinal cardinal sequence of length `θ = μ.ord.cof` below a
singular cardinal `μ`, starting above any prescribed bound `base < μ`. -/
private lemma exists_continuous_cofinal_cardinal_seq {μ base : Cardinal.{u}} (hμ : μ.IsSingular)
    (hbase : base < μ) :
    ∃ seq : μ.ord.cof.ord.ToType → Cardinal.{u},
      StrictMono seq ∧
      (∀ α, base < seq α ∧ seq α < μ) ∧
      (∀ κ < μ, ∃ α, κ < seq α) ∧
      (∀ α, Order.IsLimitElement α → seq α = ⨆ β : Set.Iio α, seq β.val) := by
  classical
  let θ := μ.ord.cof
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_cof (isSuccLimit_ord hμ.aleph0_le)
  have hμ_lim : Order.IsSuccLimit μ := hμ.isSuccLimit
  have : NoMaxOrder μ.ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (isSuccLimit_ord hμ.aleph0_le).isSuccPrelimit
  obtain ⟨C, hC_cof, hC_type⟩ := Ordinal.exists_ord_cof_eq μ.ord.ToType
  have hC_mk : #C = θ := by
    rw [← Ordinal.card_type (· < · : C → C → Prop), hC_type, Ordinal.cof_toType, card_ord]
  let eC : θ.ord.ToType ≃ C :=
    Classical.choice (Cardinal.eq.mp ((mk_ord_toType θ).trans hC_mk.symm))
  let raw (α : θ.ord.ToType) : Cardinal.{u} :=
    ((Ordinal.ToType.mk (o := μ.ord)).symm (eC α).val).val.card
  have hraw_lt : ∀ α, raw α < μ := fun α ↦
    lt_ord.mp ((Ordinal.ToType.mk (o := μ.ord)).symm (eC α).val).property
  have hraw_cof : ∀ κ < μ, ∃ α, κ ≤ raw α := fun κ hκ ↦ by
    obtain ⟨c, hcC, hle⟩ := hC_cof (Ordinal.ToType.mk ⟨κ.ord, ord_lt_ord.mpr hκ⟩)
    refine ⟨eC.symm ⟨c, hcC⟩, ?_⟩
    have hord_le : κ.ord ≤ ((Ordinal.ToType.mk (o := μ.ord)).symm c).val := by
      have h1 := (Ordinal.ToType.mk (o := μ.ord)).symm.le_iff_le.mpr hle
      rw [OrderIso.symm_apply_apply] at h1
      exact Subtype.mk_le_mk.mp h1
    have hcard_le := Ordinal.card_le_card hord_le
    rw [card_ord] at hcard_le
    simpa [raw] using hcard_le
  let stepFn : ∀ α : θ.ord.ToType, (∀ β < α, Cardinal.{u}) → Cardinal.{u} := fun α prev ↦
    if hlim : Order.IsLimitElement α then
      ⨆ β : Set.Iio α, prev β.val β.property
    else
      if hpred : ∃ β : θ.ord.ToType, β < α ∧ ∀ γ < α, γ ≤ β then
        max (Order.succ (prev hpred.choose hpred.choose_spec.1))
          (Order.succ (raw hpred.choose))
      else
        Order.succ base
  let seq : θ.ord.ToType → Cardinal.{u} := WellFoundedLT.fix stepFn
  have hseq_prop : ∀ α : θ.ord.ToType,
      base < seq α ∧ seq α < μ ∧
      (∀ β < α, seq β < seq α) ∧
      (∀ β < α, raw β < seq α) ∧
      (Order.IsLimitElement α → seq α = ⨆ β : Set.Iio α, seq β.val) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      have hfix : seq α = stepFn α fun β _ ↦ seq β := WellFoundedLT.fix_eq stepFn α
      by_cases hlim : Order.IsLimitElement α
      · have hEq : seq α = ⨆ β : Set.Iio α, seq β.val := by
          rw [hfix]; dsimp only [stepFn]; simp only [hlim, ↓reduceDIte]
        have hlt_μ : seq α < μ := by
          rw [hEq]
          have hcard_Iio : #(Set.Iio α) < μ.ord.cof := by
            calc #(Set.Iio α) < #θ.ord.ToType :=
                  Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])
              _ = θ := mk_ord_toType θ
          exact iSup_lt_of_lt_cof_ord hcard_Iio fun β ↦ (ih β.val β.property).2.1
        obtain ⟨β₀, hβ₀⟩ := hlim.1
        have hbase_lt : base < seq α :=
          (ih β₀ hβ₀).1.trans_le
            (hEq.symm ▸ le_ciSup (f := fun β : Set.Iio α ↦ seq β.val) bddAbove_of_small ⟨β₀, hβ₀⟩)
        have hstrict : ∀ β < α, seq β < seq α := fun β hβα ↦ by
          obtain ⟨γ, hβγ, hγα⟩ := hlim.2 β hβα
          exact ((ih γ hγα).2.2.1 β hβγ).trans_le
            (hEq.symm ▸ le_ciSup (f := fun β : Set.Iio α ↦ seq β.val) bddAbove_of_small ⟨γ, hγα⟩)
        have hraw_lt' : ∀ β < α, raw β < seq α := fun β hβα ↦ by
          obtain ⟨γ, hβγ, hγα⟩ := hlim.2 β hβα
          exact ((ih γ hγα).2.2.2.1 β hβγ).trans_le
            (hEq.symm ▸ le_ciSup (f := fun β : Set.Iio α ↦ seq β.val) bddAbove_of_small ⟨γ, hγα⟩)
        exact ⟨hbase_lt, hlt_μ, hstrict, hraw_lt', fun _ ↦ hEq⟩
      · by_cases hpred : ∃ β : θ.ord.ToType, β < α ∧ ∀ γ < α, γ ≤ β
        · let β₀ := hpred.choose
          have hβ₀_lt : β₀ < α := hpred.choose_spec.1
          have hβ₀_max : ∀ γ < α, γ ≤ β₀ := hpred.choose_spec.2
          have hEq : seq α = max (Order.succ (seq β₀)) (Order.succ (raw β₀)) := by
            rw [hfix]; dsimp only [stepFn]; simp only [hlim, hpred, ↓reduceDIte]; rfl
          have hlt_μ : seq α < μ := by
            rw [hEq]
            exact max_lt (hμ_lim.succ_lt (ih β₀ hβ₀_lt).2.1) (hμ_lim.succ_lt (hraw_lt β₀))
          have hβ₀_seq_lt : seq β₀ < seq α :=
            hEq.symm ▸ (Order.lt_succ (seq β₀)).trans_le (le_max_left _ _)
          have hbase_lt : base < seq α := (ih β₀ hβ₀_lt).1.trans hβ₀_seq_lt
          have hstrict : ∀ γ < α, seq γ < seq α := fun γ hγα ↦
            (hβ₀_max γ hγα).eq_or_lt.elim (fun h ↦ h ▸ hβ₀_seq_lt)
              fun hlt ↦ ((ih β₀ hβ₀_lt).2.2.1 γ hlt).trans hβ₀_seq_lt
          have hraw_lt' : ∀ γ < α, raw γ < seq α := fun γ hγα ↦
            (hβ₀_max γ hγα).eq_or_lt.elim
              (fun h ↦ h ▸ hEq.symm ▸ (Order.lt_succ (raw β₀)).trans_le (le_max_right _ _))
              fun hlt ↦ ((ih β₀ hβ₀_lt).2.2.2.1 γ hlt).trans hβ₀_seq_lt
          exact ⟨hbase_lt, hlt_μ, hstrict, hraw_lt', fun h ↦ False.elim (hlim h)⟩
        · have hno_lt : ∀ γ : θ.ord.ToType, ¬ γ < α := by
            intro γ hγα
            apply hlim
            refine ⟨⟨γ, hγα⟩, fun x hxa ↦ ?_⟩
            by_contra! hall
            exact hpred ⟨x, hxa, fun y hya ↦ not_lt.mp fun hxy ↦ hya.not_ge (hall y hxy)⟩
          have hEq : seq α = Order.succ base := by
            rw [hfix]; dsimp only [stepFn]; simp only [hlim, hpred, ↓reduceDIte]
          exact ⟨hEq.symm ▸ Order.lt_succ base, hEq.symm ▸ hμ_lim.succ_lt hbase,
            fun γ hγα ↦ False.elim (hno_lt γ hγα),
            fun γ hγα ↦ False.elim (hno_lt γ hγα),
            fun h ↦ False.elim (hlim h)⟩
  refine ⟨seq, fun α β hαβ ↦ (hseq_prop β).2.2.1 α hαβ,
    fun α ↦ ⟨(hseq_prop α).1, (hseq_prop α).2.1⟩, fun κ hκ ↦ ?_, fun α ↦ (hseq_prop α).2.2.2.2⟩
  obtain ⟨β, hκβ⟩ := hraw_cof κ hκ
  have hθ_nomax : NoMaxOrder θ.ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (isSuccLimit_ord hθ_reg.aleph0_le).isSuccPrelimit
  obtain ⟨α, hβα⟩ := exists_gt β
  exact ⟨α, hκβ.trans_lt ((hseq_prop α).2.2.2.1 β hβα)⟩

/-- **Baumgartner–Prikry Almost-Disjoint Function Bound**:
for a regular uncountable cardinal `θ`, a strictly increasing continuous sequence
`seq : θ.ord.ToType → Cardinal.{u}` bounded above by `μ` (with `ℵ₀ ≤ μ`, `θ ≤ μ`, `2 ^ θ ≤ μ`,
and `(seq α) ^ θ ≤ μ` for all `α`), any family `ℱ` of functions in
`∀ α : θ.ord.ToType, (Order.succ (seq α)).ord.ToType` whose distinct members agree only on a
nonstationary subset of `θ.ord.ToType` has cardinality at most `Order.succ μ`. -/
private theorem card_le_succ_of_pairwise_nonstationary_eq {θ μ : Cardinal.{u}}
    (hθ_reg : θ.IsRegular) (hθ_gt : ℵ₀ < θ) (hμ_inf : ℵ₀ ≤ μ)
    (hθμ : θ ≤ μ) (h2θμ : (2 : Cardinal.{u}) ^ θ ≤ μ)
    (seq : θ.ord.ToType → Cardinal.{u})
    (hseq_cont : ∀ α, Order.IsLimitElement α → seq α = ⨆ β : Set.Iio α, seq β.val)
    (hseq_pow : ∀ α, (seq α) ^ θ ≤ μ)
    (ℱ : Set (∀ α : θ.ord.ToType, (Order.succ (seq α)).ord.ToType))
    (hAD : ℱ.Pairwise fun f g ↦ ¬ IsStationary {α | f α = g α}) :
    #ℱ ≤ Order.succ μ := by
  classical
  have hcof := cof_toType_ne_aleph0 hθ_reg hθ_gt
  have hlim_club : IsClub {α : θ.ord.ToType | Order.IsLimitElement α} :=
    isClub_isLimitElement_regular hθ_reg hθ_gt
  let B (f : ℱ) : Set ℱ := {g : ℱ | IsStationary {α : θ.ord.ToType | g.val α < f.val α}}
  have hB_card : ∀ f : ℱ, #(B f) ≤ μ := by
    intro f
    -- For each α, f.1 α < (succ (seq α)).ord.ToType so Iio (f.1 α) embeds into (seq α).ord.ToType
    have hIio_le : ∀ α, #(Set.Iio (f.val α)) ≤ seq α := fun α ↦ by
      have hlt : #(Set.Iio (f.val α)) < Order.succ (seq α) := by
        have h := Cardinal.mk_Iio_lt (f.val α)
          (by rw [mk_ord_toType, Ordinal.type_toType])
        rwa [mk_ord_toType] at h
      exact Order.lt_succ_iff.mp hlt
    have hex_inj : ∀ α, ∃ φ : Set.Iio (f.val α) → (seq α).ord.ToType, Function.Injective φ :=
      fun α ↦ by
        obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((hIio_le α).trans_eq (mk_ord_toType (seq α)).symm)
        exact ⟨e, e.injective⟩
    choose φ hφ_inj using hex_inj
    have hmap_ord : ∀ (α : θ.ord.ToType) (x : (seq α).ord.ToType),
        Order.IsLimitElement α →
        ∃ β < α, ((Ordinal.ToType.mk (o := (seq α).ord)).symm x).val < (seq β).ord := by
      intro α x hlim
      have hxlt : ((Ordinal.ToType.mk (o := (seq α).ord)).symm x).val.card <
          ⨆ β : Set.Iio α, seq β.val :=
        (hseq_cont α hlim) ▸ lt_ord.mp ((Ordinal.ToType.mk (o := (seq α).ord)).symm x).property
      by_contra! hall
      have hle : (⨆ β : Set.Iio α, seq β.val) ≤
          ((Ordinal.ToType.mk (o := (seq α).ord)).symm x).val.card :=
        ciSup_le' fun β ↦ not_lt.mp fun hlt ↦ (hall β.val β.property).not_gt (lt_ord.mpr hlt)
      exact hxlt.not_ge hle
    -- For every g ∈ B f, press down on the stationary set {α | IsLimitElement α ∧ g α < f α}
    have hpress : ∀ g : B f,
        ∃ (β : θ.ord.ToType) (T : Set θ.ord.ToType),
          IsStationary T ∧ T ⊆ {α | g.val.val α < f.val α} ∧
          ∀ α ∈ T, ∃ hlt : g.val.val α < f.val α,
            ((Ordinal.ToType.mk (o := (seq α).ord)).symm
              (φ α ⟨g.val.val α, hlt⟩)).val < (seq β).ord := by
      intro g
      have hS_stat : IsStationary ({α : θ.ord.ToType | g.val.val α < f.val α} ∩
          {α : θ.ord.ToType | Order.IsLimitElement α}) := fun D hD ↦ by
        rw [Set.inter_assoc]
        exact g.property (hlim_club.inter hcof hD)
      let reg : θ.ord.ToType → θ.ord.ToType := fun α ↦
        if h : α ∈ {α | g.val.val α < f.val α} ∩ {α | Order.IsLimitElement α} then
          (hmap_ord α (φ α ⟨g.val.val α, h.1⟩) h.2).choose
        else α
      have hreg : Set.IsRegressiveOn reg
          ({α | g.val.val α < f.val α} ∩ {α | Order.IsLimitElement α}) := fun α hα ↦ by
        simp only [reg, hα, ↓reduceDIte]
        exact (hmap_ord α (φ α ⟨g.val.val α, hα.1⟩) hα.2).choose_spec.1
      obtain ⟨β, hT_stat⟩ := exists_isStationary_fiber_of_isRegressiveOn_regular
        hθ_reg hθ_gt hS_stat hreg
      refine ⟨β, _, hT_stat, fun α hα ↦ hα.1.1, fun α ⟨hαS, hregα⟩ ↦ ?_⟩
      refine ⟨hαS.1, ?_⟩
      have hEq : (hmap_ord α (φ α ⟨g.val.val α, hαS.1⟩) hαS.2).choose = β := by
        simpa only [reg, hαS, ↓reduceDIte] using hregα
      rw [← hEq]
      exact (hmap_ord α (φ α ⟨g.val.val α, hαS.1⟩) hαS.2).choose_spec.2
    choose βg Tg hTg_stat hTg_sub hTg_bound using hpress
    let Ψ : B f → Σ β : θ.ord.ToType, Set θ.ord.ToType ×
        (θ.ord.ToType → Option (seq β).ord.ToType) := fun g ↦
      ⟨βg g, Tg g, fun α ↦
        if h : α ∈ Tg g then
          some (Ordinal.ToType.mk ⟨((Ordinal.ToType.mk (o := (seq α).ord)).symm
            (φ α ⟨g.val.val α, hTg_sub g h⟩)).val, (hTg_bound g α h).choose_spec⟩)
        else none⟩
    have hΨ_unpack : ∀ {β₁ β₂ : θ.ord.ToType} {A₁ A₂ : Set θ.ord.ToType}
        {u₁ : θ.ord.ToType → Option (seq β₁).ord.ToType}
        {u₂ : θ.ord.ToType → Option (seq β₂).ord.ToType},
        (⟨β₁, A₁, u₁⟩ : Σ β, Set θ.ord.ToType × (θ.ord.ToType → Option (seq β).ord.ToType)) =
        ⟨β₂, A₂, u₂⟩ →
        A₁ = A₂ ∧ ∀ α x₁ x₂, u₁ α = some x₁ → u₂ α = some x₂ →
          ((Ordinal.ToType.mk (o := (seq β₁).ord)).symm x₁).val =
          ((Ordinal.ToType.mk (o := (seq β₂).ord)).symm x₂).val := by
      intro β₁ β₂ A₁ A₂ u₁ u₂ h
      cases h
      exact ⟨rfl, fun α x₁ x₂ h1 h2 ↦ by rw [Option.some.inj (h1.symm.trans h2)]⟩
    have hΨ_inj : Function.Injective Ψ := by
      intro g₁ g₂ hEq
      obtain ⟨hT, hval_eq⟩ := hΨ_unpack hEq
      have hfun : ∀ α ∈ Tg g₁, g₁.val.val α = g₂.val.val α := by
        intro α hα₁
        have hα₂ : α ∈ Tg g₂ := hT ▸ hα₁
        have h1 : (Ψ g₁).2.2 α = some (Ordinal.ToType.mk ⟨((Ordinal.ToType.mk
            (o := (seq α).ord)).symm (φ α ⟨g₁.val.val α, hTg_sub g₁ hα₁⟩)).val,
            (hTg_bound g₁ α hα₁).choose_spec⟩) := by
          dsimp only [Ψ]; simp only [hα₁, ↓reduceDIte]
        have h2 : (Ψ g₂).2.2 α = some (Ordinal.ToType.mk ⟨((Ordinal.ToType.mk
            (o := (seq α).ord)).symm (φ α ⟨g₂.val.val α, hTg_sub g₂ hα₂⟩)).val,
            (hTg_bound g₂ α hα₂).choose_spec⟩) := by
          dsimp only [Ψ]; simp only [hα₂, ↓reduceDIte]
        have hord_eq : ((Ordinal.ToType.mk (o := (seq α).ord)).symm
            (φ α ⟨g₁.val.val α, hTg_sub g₁ hα₁⟩)).val =
            ((Ordinal.ToType.mk (o := (seq α).ord)).symm
            (φ α ⟨g₂.val.val α, hTg_sub g₂ hα₂⟩)).val := by
          have h := hval_eq α _ _ h1 h2
          simpa only [OrderIso.symm_apply_apply] using h
        have hφ_eq : φ α ⟨g₁.val.val α, hTg_sub g₁ hα₁⟩ = φ α ⟨g₂.val.val α, hTg_sub g₂ hα₂⟩ :=
          (Ordinal.ToType.mk (o := (seq α).ord)).symm.injective (Subtype.ext hord_eq)
        exact congrArg Subtype.val (hφ_inj α hφ_eq)
      have heq_stat : IsStationary {α | g₁.val.val α = g₂.val.val α} := (hTg_stat g₁).mono hfun
      by_contra hne
      have hne' : g₁.val.val ≠ g₂.val.val := fun h ↦ hne (Subtype.ext (Subtype.ext h))
      exact hAD g₁.val.property g₂.val.property hne' heq_stat
    have hpiece : ∀ β : θ.ord.ToType,
        #(Set θ.ord.ToType × (θ.ord.ToType → Option (seq β).ord.ToType)) ≤ μ := fun β ↦ by
      rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id, mk_set, mk_ord_toType,
        mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_option, mk_ord_toType]
      have hadd_le : (seq β + 1) ^ θ ≤ μ := by
        rcases lt_or_ge (seq β) ℵ₀ with hfin | hinf
        · have hle2 : seq β + 1 ≤ ℵ₀ :=
            add_le_of_le le_rfl hfin.le one_lt_aleph0.le
          calc (seq β + 1) ^ θ ≤ ℵ₀ ^ θ := power_le_power_right hle2
            _ ≤ ((2 : Cardinal.{u}) ^ ℵ₀) ^ θ := power_le_power_right (cantor ℵ₀).le
            _ = (2 : Cardinal.{u}) ^ (ℵ₀ * θ) := power_mul.symm
            _ = (2 : Cardinal.{u}) ^ θ := by
                rw [mul_eq_right hθ_reg.aleph0_le hθ_reg.aleph0_le aleph0_ne_zero]
            _ ≤ μ := h2θμ
        · rw [add_eq_left hinf (one_lt_aleph0.le.trans hinf)]
          exact hseq_pow β
      calc (2 : Cardinal.{u}) ^ θ * (seq β + 1) ^ θ ≤ μ * μ := mul_le_mul' h2θμ hadd_le
        _ = μ := mul_eq_self hμ_inf
    calc #(B f) ≤ #(Σ β : θ.ord.ToType, Set θ.ord.ToType ×
            (θ.ord.ToType → Option (seq β).ord.ToType)) := mk_le_of_injective hΨ_inj
      _ = sum (fun β : θ.ord.ToType ↦
            #(Set θ.ord.ToType × (θ.ord.ToType → Option (seq β).ord.ToType))) := mk_sigma _
      _ ≤ #θ.ord.ToType * ⨆ β : θ.ord.ToType,
            #(Set θ.ord.ToType × (θ.ord.ToType → Option (seq β).ord.ToType)) :=
          sum_le_mk_mul_iSup _
      _ ≤ μ * μ := by
          rw [mk_ord_toType]
          exact mul_le_mul' hθμ (ciSup_le' hpiece)
      _ = μ := mul_eq_self hμ_inf
  -- Tournament step: any two distinct f, g ∈ ℱ satisfy g ∈ B f ∨ f ∈ B g
  have htourn : ∀ f g : ℱ, f ≠ g → g ∈ B f ∨ f ∈ B g := by
    intro f g hne
    have hstat_univ : IsStationary (Set.univ : Set θ.ord.ToType) := by
      have := nonempty_toType_of_regular hθ_reg
      exact IsClub.univ.isStationary hcof
    have hunion : (Set.univ : Set θ.ord.ToType) =
        ({α | g.val α < f.val α} ∪ {α | f.val α < g.val α}) ∪ {α | f.val α = g.val α} := by
      ext α; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
      rcases lt_trichotomy (g.val α) (f.val α) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h.symm
      · exact Or.inl (Or.inr h)
    rw [hunion, isStationary_union_iff hθ_reg hθ_gt,
      isStationary_union_iff hθ_reg hθ_gt] at hstat_univ
    rcases hstat_univ with (h1 | h2) | heq
    · exact Or.inl h1
    · exact Or.inr h2
    · exact False.elim (hAD f.property g.property (fun h ↦ hne (Subtype.ext h)) heq)
  by_contra! hgt
  have hle_succ : Order.succ μ ≤ #ℱ := hgt.le
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType (Order.succ μ)).symm ▸ hle_succ)
  let H : Set ℱ := Set.range ι
  have hH_card : #H = Order.succ μ := by
    rw [Cardinal.mk_range_eq ι ι.injective, mk_ord_toType]
  let covered : Set ℱ := ⋃ f : H, insert f.val (B f.val)
  have hcov_card : #covered ≤ Order.succ μ := by
    have hpiece : ∀ f : H, #(insert f.val (B f.val) : Set ℱ) ≤ μ := fun f ↦
      (Cardinal.mk_insert_le).trans
        ((add_le_add (hB_card f.val) le_rfl).trans
          (add_le_of_le hμ_inf le_rfl (one_lt_aleph0.le.trans hμ_inf)))
    calc #covered ≤ sum (fun f : H ↦ #(insert f.val (B f.val) : Set ℱ)) := mk_iUnion_le_sum_mk
      _ ≤ #H * ⨆ f : H, #(insert f.val (B f.val) : Set ℱ) := sum_le_mk_mul_iSup _
      _ ≤ Order.succ μ * μ := by rw [hH_card]; exact mul_le_mul' le_rfl (ciSup_le' hpiece)
      _ = Order.succ μ := mul_eq_left (hμ_inf.trans (Order.le_succ μ)) (Order.le_succ μ)
          (aleph0_pos.trans_le hμ_inf).ne'
  have hex_uncov : ∃ g : ℱ, g ∉ covered := by
    by_contra! hall
    have hEq : covered = Set.univ := Set.eq_univ_of_forall hall
    rw [hEq, mk_univ] at hcov_card
    exact hgt.not_ge hcov_card
  obtain ⟨g, hg_not⟩ := hex_uncov
  have hH_sub : H ⊆ B g := by
    intro f hfH
    have hnot_in : g ∉ insert f (B f) := fun h ↦
      hg_not (Set.mem_iUnion.mpr ⟨⟨f, hfH⟩, h⟩)
    have hne : f ≠ g := fun h ↦ hnot_in (Or.inl h.symm)
    exact (htourn f g hne).resolve_left fun hgBf ↦ hnot_in (Or.inr hgBf)
  have hsucc_le : Order.succ μ ≤ μ :=
    hH_card ▸ (mk_le_mk_of_subset hH_sub).trans (hB_card g)
  exact (Order.lt_succ μ).not_ge hsucc_le

/-- **Silver's Theorem on Global SCH from Regular $\lambda^{\aleph_0} = \lambda$** (in ZFC,
formalized under standard Lean axioms):
if every regular cardinal $\lambda \ge \aleph_2$ satisfies $\lambda^{\aleph_0} = \lambda$, then
global `Cardinal.SingularCardinalsHypothesis` holds. -/
theorem singularCardinalsHypothesis_of_forall_regular_pow_aleph0
    (hreg_pow : ∀ lam : Cardinal.{u}, lam.IsRegular → Cardinal.aleph 2 ≤ lam →
      lam ^ (ℵ₀ : Cardinal.{u}) = lam) :
    SingularCardinalsHypothesis.{u} := by
  classical
  rw [singularCardinalsHypothesis_iff_forall_two_power_cof_ord_lt]
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ IH =>
  intro hμ_sing h2θ_lt
  let θ := μ.ord.cof
  have hθ_reg : θ.IsRegular := Cardinal.isRegular_cof (isSuccLimit_ord hμ_sing.aleph0_le)
  have hθ_inf : ℵ₀ ≤ θ := hθ_reg.aleph0_le
  rcases hθ_inf.eq_or_lt with hθ0 | hθ_gt
  · -- Countable cofinality branch: μ⁺ ≥ ℵ₂ is regular so μ^ℵ₀ ≤ (μ⁺)^ℵ₀ = μ⁺.
    have hμ_ge : Cardinal.aleph 2 ≤ Order.succ μ := by
      have h1 : (ℵ₀ : Cardinal.{u}) < μ := (cantor ℵ₀).trans (hθ0 ▸ h2θ_lt)
      have h2 : Cardinal.aleph 1 ≤ μ := by
        rw [show (Cardinal.aleph 1 : Cardinal.{u}) = Order.succ ℵ₀ by
          rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]; simp]
        exact Order.succ_le_of_lt h1
      rw [show (Cardinal.aleph 2 : Cardinal.{u}) = Order.succ (Cardinal.aleph 1) by
        rw [Cardinal.succ_aleph]; norm_num]
      exact Order.succ_le_succ h2
    have hsucc_reg : (Order.succ μ).IsRegular := isRegular_succ hμ_sing.aleph0_le
    refine le_antisymm ?_ (Order.succ_le_of_lt (lt_power_cof_ord hμ_sing.aleph0_le))
    change μ ^ θ ≤ Order.succ μ
    rw [← hθ0]
    exact (power_le_power_right (Order.le_succ μ)).trans_eq
      (hreg_pow (Order.succ μ) hsucc_reg hμ_ge)
  · -- Uncountable cofinality branch: Baumgartner–Prikry proof of Silver's theorem.
    have hθμ : θ < μ := lt_of_le_of_ne (Ordinal.cof_ord_le μ) hμ_sing.cof_ord_ne
    have hμ_lim : Order.IsSuccLimit μ := hμ_sing.isSuccLimit
    obtain ⟨seq, hseq_strict, hseq_bounds, hseq_cof, hseq_cont⟩ :=
      exists_continuous_cofinal_cardinal_seq hμ_sing h2θ_lt
    have hseq_pow_le_succ : ∀ α, (seq α) ^ θ ≤ Order.succ (seq α) := fun α ↦ by
      obtain ⟨h1, h2⟩ := local_sbh_below IH hθ_inf (seq α) (hseq_bounds α).2 (hseq_bounds α).1
      rcases lt_or_ge θ (seq α).ord.cof with hc | hc
      · exact (h1 hc).le.trans (Order.le_succ _)
      · exact (h2 hc).le
    have hseq_pow_le_μ : ∀ α, (seq α) ^ θ ≤ μ := fun α ↦
      (hseq_pow_le_succ α).trans (Order.succ_le_of_lt (hseq_bounds α).2)
    -- Embed (Set.Iio α → (seq α).ord.ToType) into (Order.succ (seq α)).ord.ToType for each α
    have hdom_card : ∀ α : θ.ord.ToType,
        #(Set.Iio α → (seq α).ord.ToType) ≤ Order.succ (seq α) := fun α ↦ by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
      have hIio_le : #(Set.Iio α) ≤ θ := by
        have h := Cardinal.mk_Iio_lt α (by rw [mk_ord_toType, Ordinal.type_toType])
        exact (h.trans_eq (mk_ord_toType θ)).le
      have hseq_ne : seq α ≠ 0 :=
        ((aleph0_pos.trans_le hθ_inf).trans (cantor θ)).trans (hseq_bounds α).1 |>.ne'
      exact (power_le_power_left hseq_ne hIio_le).trans (hseq_pow_le_succ α)
    have hex_code : ∀ α : θ.ord.ToType,
        ∃ π : (Set.Iio α → (seq α).ord.ToType) → (Order.succ (seq α)).ord.ToType,
          Function.Injective π := fun α ↦ by
      obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((hdom_card α).trans_eq (mk_ord_toType _).symm)
      exact ⟨e, e.injective⟩
    choose π hπ_inj using hex_code
    let toOrdμ (y : μ.ord.ToType) : Ordinal.{u} := ((Ordinal.ToType.mk (o := μ.ord)).symm y).val
    have htoOrdμ_lt : ∀ y, toOrdμ y < μ.ord := fun y ↦
      ((Ordinal.ToType.mk (o := μ.ord)).symm y).property
    let zeroAt (α : θ.ord.ToType) : (Order.succ (seq α)).ord.ToType :=
      Ordinal.ToType.mk ⟨0, ord_pos.mpr
        (Order.lt_succ_of_le (zero_le : (0 : Cardinal.{u}) ≤ seq α))⟩
    let encode (f : θ.ord.ToType → μ.ord.ToType) :
        ∀ α : θ.ord.ToType, (Order.succ (seq α)).ord.ToType := fun α ↦
      if h : ∀ β : Set.Iio α, toOrdμ (f β.val) < (seq α).ord then
        π α (fun β ↦ Ordinal.ToType.mk ⟨toOrdμ (f β.val), h β⟩)
      else zeroAt α
    have hCf_club : ∀ f : θ.ord.ToType → μ.ord.ToType,
        IsClub {α : θ.ord.ToType | ∀ β : Set.Iio α, toOrdμ (f β.val) < (seq α).ord} := by
      intro f
      refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {α} hαlub ↦ ?_, fun α₀ ↦ ?_⟩
      · intro ⟨β, hβα⟩
        by_cases hαt : α ∈ t
        · exact ht hαt ⟨β, hβα⟩
        · have hnot_ub : ¬ (∀ y ∈ t, y ≤ β) := fun hub ↦ hβα.not_ge (hαlub.2 hub)
          push Not at hnot_ub
          obtain ⟨γ, hγt, hβγ⟩ := hnot_ub
          exact (ht hγt ⟨β, hβγ⟩).trans_le (ord_le_ord.mpr (hseq_strict.monotone (hαlub.1 hγt)))
      · have hnext : ∀ ξ : θ.ord.ToType, ∃ η : θ.ord.ToType, ξ < η ∧
            ∀ β : Set.Iio ξ, toOrdμ (f β.val) < (seq η).ord := fun ξ ↦ by
          have hcard_Iio : #(Set.Iio ξ) < μ.ord.cof :=
            (Cardinal.mk_Iio_lt ξ (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
              (mk_ord_toType θ)
          have hsup_lt : (⨆ β : Set.Iio ξ, (toOrdμ (f β.val)).card) < μ :=
            iSup_lt_of_lt_cof_ord hcard_Iio fun β ↦ lt_ord.mp (htoOrdμ_lt (f β.val))
          obtain ⟨η₀, hη₀⟩ := hseq_cof _ hsup_lt
          have : NoMaxOrder θ.ord.ToType := by
            rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
            exact (isSuccLimit_ord hθ_reg.aleph0_le).isSuccPrelimit
          obtain ⟨η, hη_gt⟩ := exists_gt (max ξ η₀)
          refine ⟨η, (le_max_left _ _).trans_lt hη_gt, fun β ↦ lt_ord.mpr ?_⟩
          exact (le_ciSup bddAbove_of_small β).trans_lt
            (hη₀.trans (hseq_strict ((le_max_right _ _).trans_lt hη_gt)))
        choose next hnext_gt hnext_bound using hnext
        let gseq : ℕ → θ.ord.ToType := Nat.rec α₀ fun _ cur ↦ next cur
        have hg_strict : StrictMono gseq := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (gseq n)
        have hlt_cof : #(Set.range gseq) < Order.cof θ.ord.ToType := by
          have := isRegularCardinalOrder_toType hθ_reg
          rw [Order.cof_eq_cardinalMk, mk_ord_toType]
          exact (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range gseq)).trans_lt hθ_gt
        have hnc : ¬ IsCofinal (Set.range gseq) := fun hc ↦ hlt_cof.not_ge (Order.cof_le hc)
        rw [IsCofinal] at hnc; push Not at hnc
        obtain ⟨u, hu⟩ := hnc
        let S_ub : Set θ.ord.ToType := {x | ∀ n, gseq n ≤ x}
        have hSub_ne : S_ub.Nonempty := ⟨u, fun n ↦ (hu (gseq n) ⟨n, rfl⟩).le⟩
        let δ : θ.ord.ToType := WellFounded.min wellFounded_lt S_ub hSub_ne
        have hδ_ub : ∀ n, gseq n ≤ δ := WellFounded.min_mem wellFounded_lt S_ub hSub_ne
        have hδ_lt : ∀ β < δ, ∃ n, β < gseq n := fun β hβ ↦ by
          by_contra! hle; exact WellFounded.not_lt_min wellFounded_lt S_ub hle hβ
        refine ⟨δ, fun ⟨β, hβδ⟩ ↦ ?_, hδ_ub 0⟩
        obtain ⟨n, hn⟩ := hδ_lt β hβδ
        exact (hnext_bound (gseq n) ⟨β, hn⟩).trans_le
          (ord_le_ord.mpr (hseq_strict.monotone (hδ_ub (n + 1))))
    have hcof := cof_toType_ne_aleph0 hθ_reg hθ_gt
    have hAD_pair : ∀ f₁ f₂ : θ.ord.ToType → μ.ord.ToType, f₁ ≠ f₂ →
        ¬ IsStationary {α | encode f₁ α = encode f₂ α} := by
      intro f₁ f₂ hne hstat
      have hex_diff : ∃ β₀, f₁ β₀ ≠ f₂ β₀ := by
        by_contra! hall; exact hne (funext hall)
      obtain ⟨β₀, hβ₀⟩ := hex_diff
      have hclub_tail : IsClub (Set.Ioi β₀) := by
        have : NoMaxOrder θ.ord.ToType := by
          rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
          exact (isSuccLimit_ord hθ_reg.aleph0_le).isSuccPrelimit
        refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {x} hxlub ↦ ?_, fun a ↦ ?_⟩
        · obtain ⟨y, hyt⟩ := htne; exact (ht hyt).trans_le (hxlub.1 hyt)
        · obtain ⟨b, hb⟩ := exists_gt (max a β₀)
          exact ⟨b, (le_max_right _ _).trans_lt hb, (le_max_left _ _).trans hb.le⟩
      have hclub := ((hCf_club f₁).inter hcof (hCf_club f₂)).inter hcof hclub_tail
      obtain ⟨α, hαeq, ⟨hα₁, hα₂⟩, hβ₀α⟩ := hstat hclub
      rw [Set.mem_ofPred_eq] at hαeq hα₁ hα₂
      dsimp only [encode] at hαeq
      split_ifs at hαeq
      have hfun_eq := hπ_inj α hαeq
      have hval_eq := congrArg (fun g ↦ g ⟨β₀, hβ₀α⟩) hfun_eq
      have hord_eq : toOrdμ (f₁ β₀) = toOrdμ (f₂ β₀) :=
        congrArg (Subtype.val : Set.Iio (seq α).ord → Ordinal.{u})
          ((Ordinal.ToType.mk (o := (seq α).ord)).injective hval_eq)
      exact hβ₀ ((Ordinal.ToType.mk (o := μ.ord)).symm.injective (Subtype.ext hord_eq))
    have hencode_inj : Function.Injective encode := by
      intro f₁ f₂ hEq
      by_contra hne
      have hstat_univ : IsStationary (Set.univ : Set θ.ord.ToType) := by
        have := nonempty_toType_of_regular hθ_reg
        exact IsClub.univ.isStationary hcof
      have heq_set : {α | encode f₁ α = encode f₂ α} = Set.univ := by
        ext α; simp [hEq]
      exact hAD_pair f₁ f₂ hne (heq_set ▸ hstat_univ)
    have hℱ_AD : (Set.range encode).Pairwise fun x y ↦ ¬ IsStationary {α | x α = y α} := by
      rintro _ ⟨f₁, rfl⟩ _ ⟨f₂, rfl⟩ hne
      exact hAD_pair f₁ f₂ fun h ↦ hne (congrArg encode h)
    have hℱ_le : #(Set.range encode) ≤ Order.succ μ :=
      card_le_succ_of_pairwise_nonstationary_eq hθ_reg hθ_gt hμ_sing.aleph0_le hθμ.le h2θ_lt.le
        seq hseq_cont hseq_pow_le_μ (Set.range encode) hℱ_AD
    refine le_antisymm ?_ (Order.succ_le_of_lt (lt_power_cof_ord hμ_sing.aleph0_le))
    calc μ ^ θ = #(θ.ord.ToType → μ.ord.ToType) := by
          rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
      _ = #(Set.range encode) := (Cardinal.mk_range_eq encode hencode_inj).symm
      _ ≤ Order.succ μ := hℱ_le

end BaumgartnerPrikrySilver

end Cardinal
