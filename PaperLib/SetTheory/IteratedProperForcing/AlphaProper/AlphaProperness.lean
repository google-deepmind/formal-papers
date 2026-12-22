module

public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.ForcingModel
public import PaperLib.SetTheory.IteratedProperForcing.AlphaProper.Tower

/-!
# $\alpha$-Properness and $<\alpha$-Properness for Set-Theoretic Forcing Preorders

This module formalizes Shelah's notions of $\alpha$-tower genericity, $\alpha$-properness, and
$<\alpha$-properness for set-theoretic forcing preorders `(pSet, leSet)` over `ZFSet.{u}`, along
with the general limit-step preservation lemma for towers of countable elementary submodels:

1. **Tower genericity (`ZFSet.IsZFTowerGeneric`)**:
   simultaneous $(N_\xi, \mathbb{P})$-genericity for every stage $\xi \le \alpha$ of an
   $\alpha$-tower $N$, together with monotonicity under strengthening conditions and restriction to
   initial segments $\beta \le \alpha$.
2. **$\alpha$-properness and $<\alpha$-properness (`ZFSet.IsZFAlphaProper`,
   `ZFSet.IsZFLtAlphaProper`)**:
   universally quantified over large enough regular cardinals $\lambda$, well-orderings $\lhd^*$ on
   $H_\lambda$, and $\alpha$-towers $N$ over $(H_\lambda, \in, \lhd^*)$ containing `pSet` and
   `leSet` in $N_0$, matching Shelah's definition, together with the $0$-properness club projection
   on well-ordered $(H_\lambda, \in, \lhd^*)$.
3. **Limit-step preservation (`ZFSet.IsAlphaTower.isZFGenericCond_of_isSuccLimit`)**:
   if $q$ is $(N_\eta, \mathbb{P})$-generic for every $\eta < \delta$ at a limit stage
   $\delta \le \alpha$ of an $\alpha$-tower, then $q$ is $(N_\delta, \mathbb{P})$-generic.
4. **Positive and negative witnesses**:
   $\alpha$-properness and $<\alpha$-properness of the trivial 1-element and 2-element discrete
   preorders for every $\alpha < \omega_1$, failure of $\alpha$-properness above $\omega_1$, and
   failure on the non-reflexive preorder `({∅, {∅}}, {pair ∅ ∅})`.

## Main declarations

* `ZFSet.IsZFTowerGeneric`, `ZFSet.isZFTowerGeneric_def`, `ZFSet.isZFTowerGeneric_iff`,
  `ZFSet.IsZFPreorder.isZFTowerGeneric_mono_cond`, `ZFSet.IsZFTowerGeneric.isZFGenericCond`,
  `ZFSet.IsZFTowerGeneric.restrict`.
* `ZFSet.IsZFAlphaProper`, `ZFSet.isZFAlphaProper_def`, `ZFSet.isZFAlphaProper_iff`,
  `ZFSet.IsZFAlphaProper.lt_omega_one`, `ZFSet.IsZFAlphaProper.forall_wellOrder_club_generic`.
* `ZFSet.IsZFLtAlphaProper`, `ZFSet.isZFLtAlphaProper_def`, `ZFSet.isZFLtAlphaProper_iff`,
  `ZFSet.IsZFLtAlphaProper.isZFAlphaProper`, `ZFSet.IsZFLtAlphaProper.mono`.
* `ZFSet.IsAlphaTower.isZFGenericCond_of_isSuccLimit`.
* `ZFSet.isZFAlphaProper_trivial`, `ZFSet.isZFLtAlphaProper_trivial`,
  `ZFSet.isZFAlphaProper_discreteTwo`, `ZFSet.not_isZFAlphaProper_of_omega_one_le`,
  `ZFSet.not_isZFAlphaProper_missing_refl`.

## References

* Mohammad Golshani, Rouholah Hoseini Naveh, *Adding Abraham clubs and $\alpha$-properness*,
  arXiv:2409.09697 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal

namespace ZFSet

/-! ### 1. Tower Genericity, $\alpha$-Properness, and $<\alpha$-Properness -/

section AlphaProperDefs

/-- A condition `q` is `(N, pSet, leSet)`-generic for an `α`-tower `N` if `q ∈ pSet` and `q` is
`(N ξ, pSet, leSet)`-generic for every `ξ ≤ α`. -/
def IsZFTowerGeneric (pSet leSet : ZFSet.{u}) (α : Ordinal.{u})
    (N : Ordinal.{u} → ZFSet.{u}) (q : ZFSet.{u}) : Prop :=
  q ∈ pSet ∧ ∀ ξ ≤ α, IsZFGenericCond pSet leSet (N ξ) q

/-- Definitional unfolding of `ZFSet.IsZFTowerGeneric`. -/
theorem isZFTowerGeneric_def (pSet leSet : ZFSet.{u}) (α : Ordinal.{u})
    (N : Ordinal.{u} → ZFSet.{u}) (q : ZFSet.{u}) :
    IsZFTowerGeneric pSet leSet α N q =
      (q ∈ pSet ∧ ∀ ξ ≤ α, IsZFGenericCond pSet leSet (N ξ) q) :=
  rfl

/-- Characterization of `ZFSet.IsZFTowerGeneric`. -/
@[simp, grind =]
theorem isZFTowerGeneric_iff {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}}
    {N : Ordinal.{u} → ZFSet.{u}} {q : ZFSet.{u}} :
    IsZFTowerGeneric pSet leSet α N q ↔
      q ∈ pSet ∧ ∀ ξ ≤ α, IsZFGenericCond pSet leSet (N ξ) q :=
  Iff.rfl

/-- Strengthening `q' ≤ q` preserves tower genericity. -/
theorem IsZFPreorder.isZFTowerGeneric_mono_cond {pSet leSet : ZFSet.{u}}
    (hP : IsZFPreorder pSet leSet) {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    {q q' : ZFSet.{u}} (hle : pair q' q ∈ leSet) (hg : IsZFTowerGeneric pSet leSet α N q) :
    IsZFTowerGeneric pSet leSet α N q' :=
  ⟨(pair_mem_prod.mp (hP.1 hle)).1,
    fun ξ hξ ↦ hP.isZFGenericCond_mono_cond hle (hg.2 ξ hξ)⟩

/-- Projecting tower genericity to stage `ξ ≤ α`. -/
theorem IsZFTowerGeneric.isZFGenericCond {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}}
    {N : Ordinal.{u} → ZFSet.{u}} {q : ZFSet.{u}}
    (hg : IsZFTowerGeneric pSet leSet α N q) {ξ : Ordinal.{u}} (hξ : ξ ≤ α) :
    IsZFGenericCond pSet leSet (N ξ) q :=
  hg.2 ξ hξ

/-- Restricting tower genericity from `α` to an initial segment `β ≤ α`. -/
theorem IsZFTowerGeneric.restrict {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}}
    {N : Ordinal.{u} → ZFSet.{u}} {q : ZFSet.{u}}
    (hg : IsZFTowerGeneric pSet leSet α N q) {β : Ordinal.{u}} (hβ : β ≤ α) :
    IsZFTowerGeneric pSet leSet β N q :=
  ⟨hg.1, fun ξ hξ ↦ hg.2 ξ (hξ.trans hβ)⟩

/-- `(pSet, leSet)` is `α`-proper if `α < ω₁` and for every large enough regular cardinal `lam`,
every well-ordering `wo` on `H_ lam`, every `α`-tower `N` over `(H_ lam, ∈, wo)` with
`pSet, leSet ∈ N 0`, and every condition `p ∈ pSet ∩ N 0`, there is an extension `q ≤ p` that is
`(N, pSet, leSet)`-generic. -/
def IsZFAlphaProper (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  α < (Cardinal.aleph 1).ord ∧
  ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
    IsWellOrder ↥(H_ lam) wo →
    IsLargeEnoughRegCard pSet lam →
    ∀ N : Ordinal.{u} → ZFSet.{u},
      IsAlphaTower lam wo α N → pSet ∈ N 0 → leSet ∈ N 0 →
      ∀ p ∈ pSet, p ∈ N 0 →
        ∃ q, pair q p ∈ leSet ∧ IsZFTowerGeneric pSet leSet α N q

/-- Definitional unfolding of `ZFSet.IsZFAlphaProper`. -/
theorem isZFAlphaProper_def (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) :
    IsZFAlphaProper pSet leSet α =
      (α < (Cardinal.aleph 1).ord ∧
        ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
          IsWellOrder ↥(H_ lam) wo →
          IsLargeEnoughRegCard pSet lam →
          ∀ N : Ordinal.{u} → ZFSet.{u},
            IsAlphaTower lam wo α N → pSet ∈ N 0 → leSet ∈ N 0 →
            ∀ p ∈ pSet, p ∈ N 0 →
              ∃ q, pair q p ∈ leSet ∧ IsZFTowerGeneric pSet leSet α N q) :=
  rfl

/-- Characterization of `ZFSet.IsZFAlphaProper`. -/
@[simp, grind =]
theorem isZFAlphaProper_iff {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}} :
    IsZFAlphaProper pSet leSet α ↔
      α < (Cardinal.aleph 1).ord ∧
      ∀ (lam : Cardinal.{u}) (wo : ↥(H_ lam) → ↥(H_ lam) → Prop),
        IsWellOrder ↥(H_ lam) wo →
        IsLargeEnoughRegCard pSet lam →
        ∀ N : Ordinal.{u} → ZFSet.{u},
          IsAlphaTower lam wo α N → pSet ∈ N 0 → leSet ∈ N 0 →
          ∀ p ∈ pSet, p ∈ N 0 →
            ∃ q, pair q p ∈ leSet ∧ IsZFTowerGeneric pSet leSet α N q :=
  Iff.rfl

/-- Every `α`-proper forcing preorder has countable index `α < ω₁`. -/
theorem IsZFAlphaProper.lt_omega_one {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}}
    (h : IsZFAlphaProper pSet leSet α) : α < (Cardinal.aleph 1).ord :=
  h.1

/-- A `0`-proper forcing preorder admits `(N, pSet, leSet)`-generic extensions on club many
countable elementary substructures of `(H_ lam, ∈, wo)` for every well-ordering `wo` on `H_ lam`
and large enough regular cardinal `lam`. -/
theorem IsZFAlphaProper.forall_wellOrder_club_generic {pSet leSet : ZFSet.{u}}
    (h0 : IsZFAlphaProper pSet leSet 0) {lam : Cardinal.{u}}
    (wo : ↥(H_ lam) → ↥(H_ lam) → Prop) (hwo : IsWellOrder ↥(H_ lam) wo)
    (hlam : IsLargeEnoughRegCard pSet lam) (hle_sub : leSet ⊆ pSet.prod pSet) :
    ∃ 𝒞 : Set (Set.CountableSubset (HCarrier lam wo)),
      Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, let N : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
        IsWOElemSubmodelIn lam wo N ∧ pSet ∈ N ∧ leSet ∈ N ∧
        ∀ p ∈ pSet, p ∈ N → ∃ q, pair q p ∈ leSet ∧ IsZFGenericCond pSet leSet N q := by
  obtain ⟨𝒞, h𝒞_club, h𝒞⟩ := exists_club_countable_isWOElemSubmodelIn_mem₂ hlam.1.pos wo
    hlam.mem_hereditarilyLt (hlam.prod_mem_hereditarilyLt hle_sub)
  refine ⟨𝒞, h𝒞_club, fun Z hZ ↦ ?_⟩
  obtain ⟨hN_cnt, hN_wo, hpN, hleN, _⟩ := h𝒞 Z hZ
  refine ⟨hN_wo, hpN, hleN, fun p hpP hpN' ↦ ?_⟩
  let N₀ : ZFSet.{u} := ZFSet.range fun x : Z ↦ x.val.val
  have hT : IsAlphaTower lam wo 0 (fun _ ↦ N₀) :=
    { reg := hlam.1
      lt_omega_one := (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).bot_lt
      countable := fun _ _ ↦ hN_cnt
      elem := fun _ _ ↦ hN_wo
      alpha_mem := by
        rw [Ordinal.toZFSet_zero]
        exact hN_wo.isElemSubmodelIn.empty_mem hlam.1.pos
      succ_mem := fun _ hζ ↦ False.elim (not_lt_zero hζ)
      limit_eq := fun δ hδ hlim ↦
        absurd (by rw [nonpos_iff_eq_zero.mp hδ] at hlim; exact hlim) Ordinal.not_isSuccLimit_zero
      prefix_mem := fun _ hξ ↦ False.elim (not_lt_zero hξ) }
  obtain ⟨q, hqp, hqg⟩ := h0.2 lam wo hwo hlam (fun _ ↦ N₀) hT hpN hleN p hpP hpN'
  exact ⟨q, hqp, hqg.isZFGenericCond le_rfl⟩

/-- `(pSet, leSet)` is `< α`-proper if it is `β`-proper for every `β < α`. -/
def IsZFLtAlphaProper (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  ∀ β < α, IsZFAlphaProper pSet leSet β

/-- Definitional unfolding of `ZFSet.IsZFLtAlphaProper`. -/
theorem isZFLtAlphaProper_def (pSet leSet : ZFSet.{u}) (α : Ordinal.{u}) :
    IsZFLtAlphaProper pSet leSet α = ∀ β < α, IsZFAlphaProper pSet leSet β :=
  rfl

/-- Characterization of `ZFSet.IsZFLtAlphaProper`. -/
@[simp, grind =]
theorem isZFLtAlphaProper_iff {pSet leSet : ZFSet.{u}} {α : Ordinal.{u}} :
    IsZFLtAlphaProper pSet leSet α ↔ ∀ β < α, IsZFAlphaProper pSet leSet β :=
  Iff.rfl

/-- Extract `β`-properness for `β < α` from `< α`-properness. -/
theorem IsZFLtAlphaProper.isZFAlphaProper {pSet leSet : ZFSet.{u}} {α β : Ordinal.{u}}
    (h : IsZFLtAlphaProper pSet leSet α) (hβα : β < α) :
    IsZFAlphaProper pSet leSet β :=
  h β hβα

/-- Monotonicity of `< α`-properness downward in `α`. -/
theorem IsZFLtAlphaProper.mono {pSet leSet : ZFSet.{u}} {α β : Ordinal.{u}}
    (h : IsZFLtAlphaProper pSet leSet α) (hβα : β ≤ α) :
    IsZFLtAlphaProper pSet leSet β :=
  fun γ hγ ↦ h γ (hγ.trans_le hβα)

end AlphaProperDefs

/-! ### 2. Limit-Step Preservation for Towers -/

section LimitStep

/-- Limit-step preservation: if `δ ≤ α` is a limit ordinal of an `α`-tower `N` and `q` is
`(N η, pSet, leSet)`-generic for every `η < δ`, then `q` is `(N δ, pSet, leSet)`-generic. -/
theorem IsAlphaTower.isZFGenericCond_of_isSuccLimit {lam : Cardinal.{u}}
    {wo : ↥(H_ lam) → ↥(H_ lam) → Prop} {α : Ordinal.{u}} {N : Ordinal.{u} → ZFSet.{u}}
    (hN : IsAlphaTower lam wo α N) {δ : Ordinal.{u}} (hδ : δ ≤ α)
    (hlim : Order.IsSuccLimit δ) {pSet leSet q : ZFSet.{u}} (hq : q ∈ pSet)
    (hgen : ∀ η < δ, IsZFGenericCond pSet leSet (N η) q) :
    IsZFGenericCond pSet leSet (N δ) q := by
  refine ⟨hq, fun D hDδ hD ↦ ?_⟩
  rw [hN.limit_eq δ hδ hlim, mem_iUnion] at hDδ
  obtain ⟨η, hDη⟩ := hDδ
  have hsub : D ∩ N η.val ⊆ D ∩ N δ := by
    intro z hz
    obtain ⟨hzD, hzη⟩ := mem_inter.mp hz
    refine mem_inter.mpr ⟨hzD, ?_⟩
    rw [hN.limit_eq δ hδ hlim]
    exact subset_iUnion (fun ξ : Set.Iio δ ↦ N ξ.val) η hzη
  exact isZFPredenseBelow_mono hsub ((hgen η.val η.property).2 D hDη hD)

end LimitStep

/-! ### 3. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- Base-case witness: the trivial 1-element poset `({∅}, {pair ∅ ∅})` is `α`-proper for every
`α < ω₁`. -/
theorem isZFAlphaProper_trivial {α : Ordinal.{u}} (hα : α < (Cardinal.aleph 1).ord) :
    IsZFAlphaProper ({∅} : ZFSet.{u}) {pair ∅ ∅} α := by
  refine ⟨hα, fun lam wo _ hlam N hN _ _ p hp _ ↦ ?_⟩
  rw [mem_singleton.mp hp]
  refine ⟨∅, mem_singleton.mpr rfl, mem_singleton.mpr rfl,
    fun ξ hξ ↦ ⟨mem_singleton.mpr rfl, fun D hDξ hD ↦ ?_⟩⟩
  obtain ⟨d, hdD, _⟩ := hD.2.1 ∅ (mem_singleton.mpr rfl)
  have hd0 : d = ∅ := mem_singleton.mp (hD.1 hdD)
  have h0N : (∅ : ZFSet.{u}) ∈ N ξ :=
    (hN.isElemSubmodelIn hξ).empty_mem hlam.1.pos
  intro r hr _
  rw [mem_singleton.mp hr]
  exact ⟨d, mem_inter.mpr ⟨hdD, hd0 ▸ h0N⟩, mem_singleton.mpr hd0,
    ∅, mem_singleton.mpr rfl, mem_singleton.mpr rfl, hd0 ▸ mem_singleton.mpr rfl⟩

/-- Base-case witness: the trivial 1-element poset `({∅}, {pair ∅ ∅})` is `< α`-proper for every
`α ≤ ω₁`. -/
theorem isZFLtAlphaProper_trivial {α : Ordinal.{u}} (hα : α ≤ (Cardinal.aleph 1).ord) :
    IsZFLtAlphaProper ({∅} : ZFSet.{u}) {pair ∅ ∅} α :=
  fun _ hβ ↦ isZFAlphaProper_trivial (hβ.trans_le hα)

/-- Base-case witness: the top-free 2-element discrete preorder
`(discreteTwoPoset, discreteTwoLe)` is `α`-proper for every `α < ω₁`. -/
theorem isZFAlphaProper_discreteTwo {α : Ordinal.{u}} (hα : α < (Cardinal.aleph 1).ord) :
    IsZFAlphaProper (discreteTwoPoset.{u}) (discreteTwoLe.{u}) α := by
  refine ⟨hα, fun lam wo _ hlam N hN _ _ p hp _ ↦ ?_⟩
  refine ⟨p, isZFPreorder_discreteTwo.2.1 p hp, hp,
    fun ξ hξ ↦ ⟨hp, fun D hDξ hD ↦ ?_⟩⟩
  obtain ⟨d, hdD, hdp⟩ := hD.2.1 p hp
  have hdp_eq : d = p := by
    rcases mem_insert_iff.mp hdp with h | h
    · obtain ⟨rfl, rfl⟩ := pair_injective h; rfl
    · obtain ⟨rfl, rfl⟩ := pair_injective (mem_singleton.mp h); rfl
  have hpNξ : p ∈ N ξ := by
    have hsub := hN.isElemSubmodelIn hξ
    rcases mem_insert_iff.mp hp with rfl | hp'
    · exact hsub.empty_mem hlam.1.pos
    · rw [mem_singleton.mp hp']
      exact hsub.singleton_mem hlam.1.aleph0_le (hsub.empty_mem hlam.1.pos)
  intro r hr hrp
  have hrp_eq : r = p := by
    rcases mem_insert_iff.mp hrp with h | h
    · obtain ⟨rfl, rfl⟩ := pair_injective h; rfl
    · obtain ⟨rfl, rfl⟩ := pair_injective (mem_singleton.mp h); rfl
  exact ⟨d, mem_inter.mpr ⟨hdD, hdp_eq ▸ hpNξ⟩, hdp_eq ▸ hp, p, hp,
    hrp_eq ▸ isZFPreorder_discreteTwo.2.1 p hp,
    hdp_eq ▸ isZFPreorder_discreteTwo.2.1 p hp⟩

/-- Sharpness witness: no forcing preorder is `α`-proper when `ω₁ ≤ α`. -/
theorem not_isZFAlphaProper_of_omega_one_le (pSet leSet : ZFSet.{u}) {α : Ordinal.{u}}
    (hα : (Cardinal.aleph 1).ord ≤ α) : ¬ IsZFAlphaProper pSet leSet α :=
  fun h ↦ (not_lt_of_ge hα) h.lt_omega_one

/-- Sharpness witness: the non-reflexive preorder `({∅, {∅}}, {pair ∅ ∅})` fails `α`-properness
for every ordinal `α` (since `{∅}` has no extension). -/
theorem not_isZFAlphaProper_missing_refl (α : Ordinal.{u}) :
    ¬ IsZFAlphaProper ({∅, {(∅ : ZFSet.{u})}} : ZFSet.{u}) {pair ∅ ∅} α := by
  classical
  intro hα_prop
  have hα : α < (Cardinal.aleph 1).ord := hα_prop.lt_omega_one
  let pSet : ZFSet.{u} := ({∅, {(∅ : ZFSet.{u})}} : ZFSet.{u})
  let leSet : ZFSet.{u} := {pair ∅ ∅}
  obtain ⟨lam, hlam_le, hlam⟩ := exists_isLargeEnoughRegCard_ge pSet (Cardinal.aleph 1)
  have hle_mem : leSet ∈ H_ lam := by
    refine hlam.prod_mem_hereditarilyLt fun w hw ↦ ?_
    rw [mem_singleton.mp hw]
    exact pair_mem_prod.mpr
      ⟨mem_insert_iff.mpr (.inl rfl), mem_insert_iff.mpr (.inl rfl)⟩
  let wo : ↥(H_ lam) → ↥(H_ lam) → Prop := WellOrderingRel
  have hwo : IsWellOrder ↥(H_ lam) wo := inferInstance
  obtain ⟨N, hN, hS⟩ := exists_isAlphaTower hlam.1 hlam_le wo hα
    (Set.to_countable ({pSet, leSet} : Set ZFSet.{u}))
    (by rintro z (rfl | rfl) <;> [exact hlam.mem_hereditarilyLt; exact hle_mem])
  have hpSetN : pSet ∈ N 0 := hS (Set.mem_insert pSet _)
  have hleSetN : leSet ∈ N 0 := hS (Set.mem_insert_of_mem pSet (Set.mem_singleton leSet))
  have hp_mem_pSet : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ pSet :=
    mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
  have hp_mem_N0 : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ∈ N 0 :=
    (hN.isElemSubmodelIn (zero_le (a := α))).singleton_mem hlam.1.aleph0_le
      ((hN.isElemSubmodelIn (zero_le (a := α))).empty_mem hlam.1.pos)
  obtain ⟨q, hqp, _⟩ :=
    hα_prop.2 lam wo hwo hlam N hN hpSetN hleSetN {(∅ : ZFSet.{u})} hp_mem_pSet hp_mem_N0
  have hmem : (∅ : ZFSet.{u}) ∈ ({(∅ : ZFSet.{u})} : ZFSet.{u}) :=
    mem_singleton.mpr rfl
  have hne : ({(∅ : ZFSet.{u})} : ZFSet.{u}) ≠ ∅ :=
    fun h ↦ notMem_empty ∅ ((ZFSet.ext_iff.mp h ∅).mp hmem)
  exact hne (pair_injective (mem_singleton.mp hqp)).2

end Witnesses

end ZFSet
