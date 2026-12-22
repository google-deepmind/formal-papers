module

import PaperLib.SetTheory.Cardinal.UlamMatrix
import PaperLib.SetTheory.IteratedProperForcing.MappingReflectionPoset
public import PaperLib.SetTheory.IteratedProperForcing.ProperForcingAxiom

/-!
# Continuum Upper Bound under the Proper Forcing Axiom

Proof in $\mathrm{ZFC}$ (formalized under standard Lean axioms) of $\mathfrak{c} \le \aleph_2$
from `Forcing.ProperForcingAxiom.{u}`
via Justin Moore's Mapping Reflection forcing (`Forcing.MappingReflection.MrpCond`). For each
real `r : ℕ → Bool`, `PFA` produces a generic continuous reflecting $\omega_1$-chain
`N : Ω₁ → Set.CountableSubset Ω₃` whose union `U` has size $\le \aleph_1 < \aleph_2$; the pair
of $\omega_2$-order types `(otΩ₂ (U ∩ range emb23), otΩ₂ U)` encodes `r` injectively into
$\omega_2 \times \omega_2$, yielding $\mathfrak{c} \le \aleph_2$.

## Main declarations

- `Forcing.continuum_le_aleph_two_of_pfa`:
  `ProperForcingAxiom.{u} → Cardinal.continuum.{u} ≤ Cardinal.aleph 2`.
-/

open scoped Cardinal Ordinal

universe u

namespace Forcing

namespace PfaContinuum

open MappingReflection

/-! ### 1. Dense Sets and Generic Continuous Reflecting Chains -/

private def D_mem (r : ℕ → Bool) (γ : Ω₁.{u}) : Set (MrpCond.{u} r) :=
  {p | emb13 γ ∈ (p.chain p.top : Set Ω₃.{u})}

private def D_len (r : ℕ → Bool) (γ : Ω₁.{u}) : Set (MrpCond.{u} r) :=
  {p | γ ≤ p.top}

private lemma isDense_D_mem (r : ℕ → Bool) (γ : Ω₁.{u}) : IsDense (D_mem r γ) := by
  rw [isDense_iff]
  intro p
  let q := oneStepExt p (Set.CountableSubset.singleton (emb13 γ))
  refine ⟨q, oneStepExt_le p _, ?_⟩
  change emb13 γ ∈ (q.chain q.top : Set Ω₃.{u})
  rw [oneStepExt_top]
  exact le_iff_mem_imp_mem.mp (extra_le_oneStepExt_chain p _) rfl

private lemma isDense_D_len (r : ℕ → Bool) (γ : Ω₁.{u}) : IsDense (D_len r γ) := by
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    rw [isDense_iff]
    intro p
    by_cases hlim : Order.IsSuccLimit γ
    · let D : ULift.{u} ℕ → Set (MrpCond.{u} r) := fun n ↦ D_len r (canonLadder γ hlim n.down)
      have hD : ∀ n, IsDense (D n) := fun n ↦ ih _ (canonLadder_lt γ hlim n.down)
      obtain ⟨𝒞, h𝒞, hmaster⟩ := exists_club_strong_master r D hD
      let W₀ : Set.CountableSubset (ULift.{u} ℕ ⊕ MrpCond.{u} r) :=
        ⟨{Sum.inr p} ∪ Set.range (fun n : ℕ ↦ Sum.inl (ULift.up n)),
          (Set.countable_singleton _).union (Set.countable_range _)⟩
      obtain ⟨W, hW𝒞, hW₀W⟩ := h𝒞.2 W₀
      have hpW : Sum.inr p ∈ W := le_iff_mem_imp_mem.mp hW₀W (Or.inl rfl)
      obtain ⟨q, hqp, hq_strong⟩ := hmaster W hW𝒞 p hpW
      refine ⟨q, hqp, ?_⟩
      change γ ≤ q.top
      by_contra hlt
      obtain ⟨n, hn⟩ := canonLadder_cofinal γ hlim (lt_of_not_ge hlt)
      have hnW : Sum.inl (ULift.up n) ∈ W := le_iff_mem_imp_mem.mp hW₀W (Or.inr ⟨n, rfl⟩)
      obtain ⟨s, hsD, _, hqs⟩ := hq_strong (ULift.up n) hnW
      exact not_lt_of_ge (hsD.trans hqs.1) hn
    · by_cases hzero : γ = zeroΩ₁
      · subst hzero
        exact ⟨p, le_rfl, zeroΩ₁_le p.top⟩
      · have hne_lim : ¬ Order.IsLimitElement γ := fun h ↦
          hlim (Order.isLimitElement_iff_isSuccLimit.mp h)
        have hlt_zero : zeroΩ₁ < γ := lt_of_le_of_ne (zeroΩ₁_le γ) (Ne.symm hzero)
        have hex : ∃ β < γ, ∀ x, β < x → γ ≤ x := by
          by_contra hall
          push Not at hall
          exact hne_lim ⟨⟨zeroΩ₁, hlt_zero⟩, hall⟩
        obtain ⟨β, hβlt, hβcov⟩ := hex
        obtain ⟨q, hqp, hβq⟩ := isDense_iff.mp (ih β hβlt) p
        let q' := oneStepExt q ⊥
        refine ⟨q', (oneStepExt_le q ⊥).trans hqp, ?_⟩
        change γ ≤ q'.top
        rw [oneStepExt_top]
        exact (hβcov (Order.succ β) (lt_succ_Ω₁ β)).trans (Order.succ_le_succ hβq)

private lemma exists_generic_chain (hpfa : ProperForcingAxiom.{u}) (r : ℕ → Bool) :
    ∃ N : Ω₁.{u} → Set.CountableSubset Ω₃.{u},
      (∀ ξ η, ξ ≤ η → N ξ ≤ N η) ∧
      (∀ γ : Ω₁.{u}, ∃ ξ : Ω₁.{u}, emb13 γ ∈ (N ξ : Set Ω₃.{u})) ∧
      (∀ ξ : Ω₁.{u}, ∃ x ∈ (N (Order.succ ξ) : Set Ω₃.{u}),
        x ∈ Set.range emb23.{u} ∧ ∀ y ∈ (N ξ : Set Ω₃.{u}), y ∈ Set.range emb23.{u} → y < x) ∧
      (∀ ξ : Ω₁.{u}, ∃ x ∈ (N (Order.succ ξ) : Set Ω₃.{u}),
        ∀ y ∈ (N ξ : Set Ω₃.{u}), y < x) ∧
      (∀ ξ : Ω₁.{u}, Order.IsSuccLimit ξ →
        (N ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N η : Set Ω₃.{u})) ∧
      (∀ ξ : Ω₁.{u}, Order.IsSuccLimit ξ →
        ∃ ν₀ < ξ, ∀ ν, ν₀ < ν → ν < ξ → N ν ∈ SigmaR r (N ξ)) := by
  let 𝒟 : Set (Set (MrpCond.{u} r)) := Set.range (D_mem r) ∪ Set.range (D_len r)
  have hdense : ∀ S ∈ 𝒟, IsDense S := by
    rintro S (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact isDense_D_mem r γ
    · exact isDense_D_len r γ
  have hcard : #𝒟 ≤ Cardinal.aleph 1 := by
    calc
      #𝒟 ≤ #(Set.range (D_mem r)) + #(Set.range (D_len r)) := Cardinal.mk_union_le _ _
      _ ≤ #Ω₁.{u} + #Ω₁.{u} := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
      _ = Cardinal.aleph 1 + Cardinal.aleph 1 := by
        rw [Cardinal.mk_ord_toType]
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨G, hG⟩ := @hpfa (MrpCond.{u} r) _ _ (isProper_mrpCond r) 𝒟 hdense hcard
  have hlen : ∀ ξ : Ω₁.{u}, ∃ p : MrpCond.{u} r, p ∈ G ∧ ξ ≤ p.top := fun ξ ↦ by
    obtain ⟨p, hpD, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (D_len r ξ) (Or.inr ⟨ξ, rfl⟩)
    exact ⟨p, hpG, hpD⟩
  have hagree : ∀ (p q : MrpCond.{u} r), p ∈ G → q ∈ G →
      ∀ ξ, ξ ≤ p.top → ξ ≤ q.top → p.chain ξ = q.chain ξ := fun p q hpG hqG ξ hξp hξq ↦ by
    obtain ⟨u, hup, huq⟩ := compat_iff.mp (G.compat hpG hqG)
    exact (hup.2 ξ hξp).symm.trans (huq.2 ξ hξq)
  let N : Ω₁.{u} → Set.CountableSubset Ω₃.{u} := fun ξ ↦ (hlen ξ).choose.chain ξ
  have hN_eq : ∀ (p : MrpCond.{u} r), p ∈ G → ∀ ξ ≤ p.top, N ξ = p.chain ξ := fun p hpG ξ hξ ↦
    hagree (hlen ξ).choose p (hlen ξ).choose_spec.1 hpG ξ (hlen ξ).choose_spec.2 hξ
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ η hξη
    obtain ⟨p, hpG, hηp⟩ := hlen η
    rw [hN_eq p hpG ξ (hξη.trans hηp), hN_eq p hpG η hηp]
    exact p.mono ξ η hξη
  · intro γ
    obtain ⟨p, hpD, hpG⟩ := (Order.PFilter.isGeneric_iff.mp hG) (D_mem r γ) (Or.inl ⟨γ, rfl⟩)
    exact ⟨p.top, by rw [hN_eq p hpG p.top le_rfl]; exact hpD⟩
  · intro ξ
    obtain ⟨p, hpG, hsp⟩ := hlen (Order.succ ξ)
    have hξlt : ξ < p.top := (lt_succ_Ω₁ ξ).trans_le hsp
    rw [hN_eq p hpG (Order.succ ξ) hsp, hN_eq p hpG ξ hξlt.le]
    exact p.step_grow₂ ξ hξlt
  · intro ξ
    obtain ⟨p, hpG, hsp⟩ := hlen (Order.succ ξ)
    have hξlt : ξ < p.top := (lt_succ_Ω₁ ξ).trans_le hsp
    rw [hN_eq p hpG (Order.succ ξ) hsp, hN_eq p hpG ξ hξlt.le]
    exact p.step_grow₃ ξ hξlt
  · intro ξ hlim
    obtain ⟨p, hpG, hξp⟩ := hlen ξ
    rw [hN_eq p hpG ξ hξp, p.cont ξ hξp hlim]
    ext x
    simp only [Set.mem_iUnion]
    refine exists_congr fun η ↦ exists_congr fun hη ↦ ?_
    rw [hN_eq p hpG η (hη.le.trans hξp)]
  · intro ξ hlim
    obtain ⟨p, hpG, hξp⟩ := hlen ξ
    obtain ⟨ν₀, hν₀, hrefl⟩ := p.refl ξ hξp hlim
    refine ⟨ν₀, hν₀, fun ν hν1 hν2 ↦ ?_⟩
    rw [hN_eq p hpG ν (hν2.le.trans hξp), hN_eq p hpG ξ hξp]
    exact hrefl ν hν1 hν2

/-! ### 2. $\omega_2$-Order Type Coding of Generic Unions -/

private lemma card_iUnion_lt_aleph2 (N : Ω₁.{u} → Set.CountableSubset Ω₃.{u}) :
    #(⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u})) < Cardinal.aleph 2 := by
  have : Nonempty Ω₁.{u} := ⟨zeroΩ₁⟩
  have hle : #(⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u})) ≤ Cardinal.aleph 1 := by
    calc
      #(⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u}))
          ≤ #Ω₁.{u} * ⨆ ξ : Ω₁.{u}, #(N ξ : Set Ω₃.{u}) := Cardinal.mk_iUnion_le _
      _ ≤ #Ω₁.{u} * ℵ₀ := mul_le_mul_right (ciSup_le fun ξ ↦
          Cardinal.le_aleph0_iff_set_countable.mpr (N ξ).countable_coe) _
      _ = Cardinal.aleph 1 * ℵ₀ := by rw [Cardinal.mk_ord_toType]
      _ = Cardinal.aleph 1 :=
        Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_lt_aleph_one.le
          Cardinal.aleph0_ne_zero
  exact hle.trans_lt aleph1_lt_aleph2

private lemma type_lt_aleph_two_ord {S : Set Ω₃.{u}} (hS : #S < Cardinal.aleph 2) :
    Ordinal.type ((· < ·) : S → S → Prop) < (Cardinal.aleph 2 : Cardinal.{u}).ord := by
  rw [Cardinal.lt_ord, Ordinal.card_type]
  exact hS

private noncomputable def otΩ₂ {S : Set Ω₃.{u}} (hS : #S < Cardinal.aleph 2) : Ω₂.{u} :=
  Ordinal.ToType.mk ⟨Ordinal.type ((· < ·) : S → S → Prop), type_lt_aleph_two_ord hS⟩

private noncomputable def collapseΩ₂ {S : Set Ω₃.{u}} (hS : #S < Cardinal.aleph 2) :
    S ≃o Set.Iio (otΩ₂ hS) :=
  let e₁ : S ≃o Set.Iio (Ordinal.type ((· < ·) : S → S → Prop)) :=
    (OrderIso.ofRelIsoLT (Ordinal.enum ((· < ·) : S → S → Prop))).symm
  let eω : Set.Iio (Cardinal.aleph 2 : Cardinal.{u}).ord ≃o Ω₂.{u} := Ordinal.ToType.mk
  { toFun := fun x ↦
      ⟨eω ⟨(e₁ x).val, Set.mem_Iio.mpr
          ((Set.mem_Iio.mp (e₁ x).property).trans (type_lt_aleph_two_ord hS))⟩, by
        change eω ⟨(e₁ x).val, _⟩ < eω ⟨Ordinal.type _, _⟩
        rw [eω.lt_iff_lt]
        exact (e₁ x).property⟩
    invFun := fun y ↦
      e₁.symm ⟨(eω.symm y.val).val, by
        have hlt : eω.symm y.val < eω.symm (otΩ₂ hS) := eω.symm.strictMono y.property
        have hlt' : eω.symm y.val < ⟨Ordinal.type ((· < ·) : S → S → Prop),
            type_lt_aleph_two_ord hS⟩ := by
          simpa [otΩ₂, eω] using hlt
        exact hlt'⟩
    left_inv := fun x ↦ by simp [eω, e₁]
    right_inv := fun y ↦ by apply Subtype.ext; simp [eω, e₁]
    map_rel_iff' := fun {x y} ↦ by
      change eω ⟨(e₁ x).val, _⟩ ≤ eω ⟨(e₁ y).val, _⟩ ↔ x ≤ y
      rw [eω.le_iff_le]
      change (e₁ x).val ≤ (e₁ y).val ↔ x ≤ y
      exact e₁.le_iff_le }

private noncomputable def isoOfEqOtΩ₂ {S S' : Set Ω₃.{u}} (hS : #S < Cardinal.aleph 2)
    (hS' : #S' < Cardinal.aleph 2) (heq : otΩ₂ hS = otΩ₂ hS') : S ≃o S' :=
  (collapseΩ₂ hS).trans
    ((Set.orderIsoOfEq (Set.Iio (otΩ₂ hS)) (Set.Iio (otΩ₂ hS')) (by rw [heq])).trans
      (collapseΩ₂ hS').symm)

/-! ### 3. Club Constructions on $\omega_1$ and Injectivity of Coding -/

private noncomputable def supSeqΩ₁ (f : ℕ → Ω₁.{u}) : Ω₁.{u} :=
  have hne : {x : Ω₁.{u} | ∀ n : ℕ, f n ≤ x}.Nonempty := by
    obtain ⟨B, hB⟩ := exists_gt_of_countable_Ω₁ (Set.countable_range f)
    exact ⟨B, fun n ↦ (hB _ ⟨n, rfl⟩).le⟩
  WellFounded.min wellFounded_lt {x : Ω₁.{u} | ∀ n : ℕ, f n ≤ x} hne

private lemma le_supSeqΩ₁ (f : ℕ → Ω₁.{u}) (n : ℕ) : f n ≤ supSeqΩ₁ f := by
  have hne : {x : Ω₁.{u} | ∀ k : ℕ, f k ≤ x}.Nonempty := by
    obtain ⟨B, hB⟩ := exists_gt_of_countable_Ω₁ (Set.countable_range f)
    exact ⟨B, fun k ↦ (hB _ ⟨k, rfl⟩).le⟩
  exact WellFounded.min_mem wellFounded_lt {x : Ω₁.{u} | ∀ k : ℕ, f k ≤ x} hne n

private lemma exists_lt_of_lt_supSeqΩ₁ {f : ℕ → Ω₁.{u}} {β : Ω₁.{u}} (hβ : β < supSeqΩ₁ f) :
    ∃ n : ℕ, β < f n := by
  by_contra hnot
  push Not at hnot
  have hmem : β ∈ {x : Ω₁.{u} | ∀ n : ℕ, f n ≤ x} := hnot
  exact WellFounded.not_lt_min wellFounded_lt {x : Ω₁.{u} | ∀ n : ℕ, f n ≤ x} hmem hβ

private lemma isSuccLimit_supSeqΩ₁ {f : ℕ → Ω₁.{u}} (hinc : ∀ n, f n < f (n + 1)) :
    Order.IsSuccLimit (supSeqΩ₁ f) := by
  rw [← Order.isLimitElement_iff_isSuccLimit]
  have hlt : ∀ n, f n < supSeqΩ₁ f := fun n ↦ (hinc n).trans_le (le_supSeqΩ₁ f (n + 1))
  refine ⟨⟨f 0, hlt 0⟩, fun β hβ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hβ
  exact ⟨f n, hn, hlt n⟩

private lemma isLimit_and_cofinal_of_isLUB_notMem {t : Set Ω₁.{u}} {ξ : Ω₁.{u}}
    (htne : t.Nonempty) (hlub : IsLUB t ξ) (hnot : ξ ∉ t) :
    Order.IsSuccLimit ξ ∧ ∀ η < ξ, ∃ ζ ∈ t, η < ζ ∧ ζ < ξ := by
  have hcof : ∀ η < ξ, ∃ ζ ∈ t, η < ζ ∧ ζ < ξ := fun η hη ↦ by
    have hnotub : ¬ η ∈ upperBounds t := fun hub ↦ not_lt_of_ge (hlub.2 hub) hη
    simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at hnotub
    obtain ⟨ζ, hζt, hηζ⟩ := hnotub
    exact ⟨ζ, hζt, hηζ, lt_of_le_of_ne (hlub.1 hζt) fun heq ↦ hnot (heq ▸ hζt)⟩
  refine ⟨Order.isLimitElement_iff_isSuccLimit.mp ⟨?_, fun η hη ↦ ?_⟩, hcof⟩
  · obtain ⟨ζ, hζt⟩ := htne
    exact ⟨ζ, lt_of_le_of_ne (hlub.1 hζt) fun heq ↦ hnot (heq ▸ hζt)⟩
  · obtain ⟨ζ, _, h1, h2⟩ := hcof η hη
    exact ⟨ζ, h1, h2⟩

private lemma isClub_iso_match
    {N N' : Ω₁.{u} → Set.CountableSubset Ω₃.{u}}
    (hmono : ∀ ξ η, ξ ≤ η → N ξ ≤ N η) (hmono' : ∀ ξ η, ξ ≤ η → N' ξ ≤ N' η)
    (hcont : ∀ ξ, Order.IsSuccLimit ξ →
      (N ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N η : Set Ω₃.{u}))
    (hcont' : ∀ ξ, Order.IsSuccLimit ξ →
      (N' ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N' η : Set Ω₃.{u}))
    (P : Set Ω₃.{u})
    (iso : ↥((⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u})) ∩ P) ≃o
           ↥((⋃ ξ : Ω₁.{u}, (N' ξ : Set Ω₃.{u})) ∩ P)) :
    IsClub {ξ : Ω₁.{u} |
      ∀ x (hx : x ∈ (⋃ η : Ω₁.{u}, (N η : Set Ω₃.{u})) ∩ P),
        x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})} := by
  let U := ⋃ η : Ω₁.{u}, (N η : Set Ω₃.{u})
  let U' := ⋃ η : Ω₁.{u}, (N' η : Set Ω₃.{u})
  let E : Set Ω₁.{u} := {ξ | ∀ x (hx : x ∈ U ∩ P),
    x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})}
  refine ⟨?_, ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne ξ hlub
    by_cases hξt : ξ ∈ t
    · exact ht hξt
    · obtain ⟨hlim, hcof⟩ := isLimit_and_cofinal_of_isLUB_notMem htne hlub hξt
      intro x hx
      rw [hcont ξ hlim, hcont' ξ hlim]
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨η, hη, hxη⟩
        obtain ⟨ζ, hζt, hηζ, hζξ⟩ := hcof η hη
        have hxζ : x ∈ (N ζ : Set Ω₃.{u}) := le_iff_mem_imp_mem.mp (hmono η ζ hηζ.le) hxη
        exact ⟨ζ, hζξ, (ht hζt x hx).mp hxζ⟩
      · rintro ⟨η, hη, hyη⟩
        obtain ⟨ζ, hζt, hηζ, hζξ⟩ := hcof η hη
        have hyζ : (iso ⟨x, hx⟩).val ∈ (N' ζ : Set Ω₃.{u}) :=
          le_iff_mem_imp_mem.mp (hmono' η ζ hηζ.le) hyη
        exact ⟨ζ, hζξ, (ht hζt x hx).mpr hyζ⟩
  · intro α
    have hstep : ∀ β : Ω₁.{u}, ∃ γ : Ω₁.{u}, β < γ ∧
        (∀ x (hx : x ∈ U ∩ P), x ∈ (N β : Set Ω₃.{u}) → (iso ⟨x, hx⟩).val ∈ (N' γ : Set Ω₃.{u})) ∧
        (∀ y (hy : y ∈ U' ∩ P), y ∈ (N' β : Set Ω₃.{u}) →
          (iso.symm ⟨y, hy⟩).val ∈ (N γ : Set Ω₃.{u})) := fun β ↦ by
      let fwd : ↥((N β : Set Ω₃.{u}) ∩ P) → Ω₁.{u} := fun z ↦
        (Set.mem_iUnion.mp (iso ⟨z.val, ⟨Set.mem_iUnion.mpr ⟨β, z.property.1⟩,
            z.property.2⟩⟩).property.1).choose
      let bwd : ↥((N' β : Set Ω₃.{u}) ∩ P) → Ω₁.{u} := fun z ↦
        (Set.mem_iUnion.mp (iso.symm ⟨z.val, ⟨Set.mem_iUnion.mpr ⟨β, z.property.1⟩,
            z.property.2⟩⟩).property.1).choose
      have hcnt1 : ((N β : Set Ω₃.{u}) ∩ P).Countable :=
        (N β).countable_coe.mono Set.inter_subset_left
      have hcnt2 : ((N' β : Set Ω₃.{u}) ∩ P).Countable :=
        (N' β).countable_coe.mono Set.inter_subset_left
      have : Countable ↥((N β : Set Ω₃.{u}) ∩ P) := hcnt1.to_subtype
      have : Countable ↥((N' β : Set Ω₃.{u}) ∩ P) := hcnt2.to_subtype
      have hS_cnt : ({β} ∪ Set.range fwd ∪ Set.range bwd).Countable :=
        ((Set.countable_singleton β).union (Set.countable_range fwd)).union
          (Set.countable_range bwd)
      obtain ⟨γ, hγ⟩ := exists_gt_of_countable_Ω₁ hS_cnt
      refine ⟨γ, hγ β (Or.inl (Or.inl rfl)), ?_, ?_⟩
      · intro x hx hxβ
        let z : ↥((N β : Set Ω₃.{u}) ∩ P) := ⟨x, ⟨hxβ, hx.2⟩⟩
        have hlt : fwd z < γ := hγ (fwd z) (Or.inl (Or.inr ⟨z, rfl⟩))
        have hmem : (iso ⟨x, hx⟩).val ∈ (N' (fwd z) : Set Ω₃.{u}) :=
          (Set.mem_iUnion.mp (iso ⟨z.val, ⟨Set.mem_iUnion.mpr ⟨β, z.property.1⟩,
              z.property.2⟩⟩).property.1).choose_spec
        exact le_iff_mem_imp_mem.mp (hmono' (fwd z) γ hlt.le) hmem
      · intro y hy hyβ
        let z : ↥((N' β : Set Ω₃.{u}) ∩ P) := ⟨y, ⟨hyβ, hy.2⟩⟩
        have hlt : bwd z < γ := hγ (bwd z) (Or.inr ⟨z, rfl⟩)
        have hmem : (iso.symm ⟨y, hy⟩).val ∈ (N (bwd z) : Set Ω₃.{u}) :=
          (Set.mem_iUnion.mp
            (iso.symm ⟨z.val, ⟨Set.mem_iUnion.mpr ⟨β, z.property.1⟩,
                z.property.2⟩⟩).property.1).choose_spec
        exact le_iff_mem_imp_mem.mp (hmono (bwd z) γ hlt.le) hmem
    choose next hnext_gt hnext_fwd hnext_bwd using hstep
    let f : ℕ → Ω₁.{u} := Nat.rec α fun _ acc ↦ next acc
    have hinc : ∀ n, f n < f (n + 1) := fun n ↦ hnext_gt (f n)
    let ξ := supSeqΩ₁ f
    have hlim : Order.IsSuccLimit ξ := isSuccLimit_supSeqΩ₁ hinc
    refine ⟨ξ, ?_, le_supSeqΩ₁ f 0⟩
    intro x hx
    rw [hcont ξ hlim, hcont' ξ hlim]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨η, hη, hxη⟩
      obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hη
      have hx_fn : x ∈ (N (f n) : Set Ω₃.{u}) := le_iff_mem_imp_mem.mp (hmono η (f n) hn.le) hxη
      exact ⟨f (n + 1), (hinc (n + 1)).trans_le (le_supSeqΩ₁ f (n + 2)),
        hnext_fwd (f n) x hx hx_fn⟩
    · rintro ⟨η, hη, hyη⟩
      obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hη
      have hy_fn : (iso ⟨x, hx⟩).val ∈ (N' (f n) : Set Ω₃.{u}) :=
        le_iff_mem_imp_mem.mp (hmono' η (f n) hn.le) hyη
      have hx_next := hnext_bwd (f n) (iso ⟨x, hx⟩).val (iso ⟨x, hx⟩).property hy_fn
      have hback : (iso.symm (iso ⟨x, hx⟩)).val = x := congrArg Subtype.val (iso.symm_apply_apply _)
      rw [hback] at hx_next
      exact ⟨f (n + 1), (hinc (n + 1)).trans_le (le_supSeqΩ₁ f (n + 2)), hx_next⟩

private lemma isClub_range_emb13_eq_Iio
    {N : Ω₁.{u} → Set.CountableSubset Ω₃.{u}}
    (hmono : ∀ ξ η, ξ ≤ η → N ξ ≤ N η)
    (hcov : ∀ γ : Ω₁.{u}, ∃ ξ : Ω₁.{u}, emb13 γ ∈ (N ξ : Set Ω₃.{u}))
    (hcont : ∀ ξ, Order.IsSuccLimit ξ →
      (N ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N η : Set Ω₃.{u})) :
    IsClub {ξ : Ω₁.{u} | (N ξ : Set Ω₃.{u}) ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ} := by
  refine ⟨?_, ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne ξ hlub
    by_cases hξt : ξ ∈ t
    · exact ht hξt
    · obtain ⟨hlim, hcof⟩ := isLimit_and_cofinal_of_isLUB_notMem htne hlub hξt
      ext x
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iio]
      rw [hcont ξ hlim]
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨η, hη, hxη⟩, hx1⟩
        obtain ⟨ζ, hζt, hηζ, hζξ⟩ := hcof η hη
        have hxζ : x ∈ (N ζ : Set Ω₃.{u}) ∩ Set.range emb13.{u} :=
          ⟨le_iff_mem_imp_mem.mp (hmono η ζ hηζ.le) hxη, hx1⟩
        rw [ht hζt] at hxζ
        obtain ⟨γ, hγζ, rfl⟩ := hxζ
        exact ⟨γ, hγζ.trans hζξ, rfl⟩
      · rintro ⟨γ, hγξ, rfl⟩
        obtain ⟨ζ, hζt, hγζ, hζξ⟩ := hcof γ hγξ
        have hmem : emb13 γ ∈ (N ζ : Set Ω₃.{u}) ∩ Set.range emb13.{u} := by
          rw [ht hζt]
          exact ⟨γ, hγζ, rfl⟩
        exact ⟨⟨ζ, hζξ, hmem.1⟩, ⟨γ, rfl⟩⟩
  · intro α
    have hstep : ∀ β : Ω₁.{u}, ∃ γ : Ω₁.{u}, β < γ ∧
        (∀ δ < β, emb13 δ ∈ (N γ : Set Ω₃.{u})) ∧
        (∀ δ : Ω₁.{u}, emb13 δ ∈ (N β : Set Ω₃.{u}) → δ < γ) := fun β ↦ by
      have hcnt1 : (Set.Iio β).Countable := Set.countable_Iio_aleph_one_toType β
      have : Countable (Set.Iio β) := hcnt1.to_subtype
      let covFn : Set.Iio β → Ω₁.{u} := fun d ↦ (hcov d.val).choose
      have hcnt2 : (emb13 ⁻¹' (N β : Set Ω₃.{u})).Countable :=
        (N β).countable_coe.preimage emb13.injective
      have hS_cnt : ({β} ∪ Set.range covFn ∪ (emb13 ⁻¹' (N β : Set Ω₃.{u}))).Countable :=
        ((Set.countable_singleton β).union (Set.countable_range covFn)).union hcnt2
      obtain ⟨γ, hγ⟩ := exists_gt_of_countable_Ω₁ hS_cnt
      refine ⟨γ, hγ β (Or.inl (Or.inl rfl)), ?_, ?_⟩
      · intro δ hδ
        have hlt : covFn ⟨δ, hδ⟩ < γ := hγ _ (Or.inl (Or.inr ⟨⟨δ, hδ⟩, rfl⟩))
        exact le_iff_mem_imp_mem.mp (hmono _ γ hlt.le) (hcov δ).choose_spec
      · intro δ hδ
        exact hγ δ (Or.inr hδ)
    choose next hnext_gt hnext_cov hnext_bnd using hstep
    let f : ℕ → Ω₁.{u} := Nat.rec α fun _ acc ↦ next acc
    have hinc : ∀ n, f n < f (n + 1) := fun n ↦ hnext_gt (f n)
    let ξ := supSeqΩ₁ f
    have hlim : Order.IsSuccLimit ξ := isSuccLimit_supSeqΩ₁ hinc
    refine ⟨ξ, ?_, le_supSeqΩ₁ f 0⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iio]
    rw [hcont ξ hlim]
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨⟨η, hη, hxη⟩, ⟨δ, rfl⟩⟩
      obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hη
      have hx_fn : emb13 δ ∈ (N (f n) : Set Ω₃.{u}) :=
        le_iff_mem_imp_mem.mp (hmono η (f n) hn.le) hxη
      have hδ_lt : δ < f (n + 1) := hnext_bnd (f n) δ hx_fn
      exact ⟨δ, hδ_lt.trans_le (le_supSeqΩ₁ f (n + 1)), rfl⟩
    · rintro ⟨δ, hδξ, rfl⟩
      obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hδξ
      exact ⟨⟨f (n + 1), (hinc (n + 1)).trans_le (le_supSeqΩ₁ f (n + 2)),
        hnext_cov (f n) δ hn⟩, ⟨δ, rfl⟩⟩

private lemma isClub_limitPoints_of_isClub {C : Set Ω₁.{u}} (hC : IsClub C) :
    IsClub {ξ : Ω₁.{u} | Order.IsSuccLimit ξ ∧ ∀ η < ξ, ∃ ζ ∈ C, η < ζ ∧ ζ < ξ} := by
  refine ⟨?_, ?_⟩
  · rw [dirSupClosed_iff_of_linearOrder]
    intro t ht htne ξ hlub
    by_cases hξt : ξ ∈ t
    · exact ht hξt
    · obtain ⟨hlim, hcof⟩ := isLimit_and_cofinal_of_isLUB_notMem htne hlub hξt
      refine ⟨hlim, fun η hη ↦ ?_⟩
      obtain ⟨ζ, hζt, hηζ, hζξ⟩ := hcof η hη
      obtain ⟨γ, hγC, hηγ, hγζ⟩ := (ht hζt).2 η hηζ
      exact ⟨γ, hγC, hηγ, hγζ.trans hζξ⟩
  · intro α
    have hstep : ∀ β : Ω₁.{u}, ∃ γ ∈ C, β < γ := fun β ↦ by
      obtain ⟨γ, hγC, hβγ⟩ := hC.isCofinal (Order.succ β)
      exact ⟨γ, hγC, (lt_succ_Ω₁ β).trans_le hβγ⟩
    choose next hnext_C hnext_gt using hstep
    let f : ℕ → Ω₁.{u} := Nat.rec α fun _ acc ↦ next acc
    have hinc : ∀ n, f n < f (n + 1) := fun n ↦ hnext_gt (f n)
    let ξ := supSeqΩ₁ f
    refine ⟨ξ, ⟨isSuccLimit_supSeqΩ₁ hinc, fun η hη ↦ ?_⟩, le_supSeqΩ₁ f 0⟩
    obtain ⟨n, hn⟩ := exists_lt_of_lt_supSeqΩ₁ hη
    exact ⟨f (n + 1), hnext_C (f n), hn.trans (hinc n),
      (hinc (n + 1)).trans_le (le_supSeqΩ₁ f (n + 2))⟩

private lemma mem_of_limitPoints {C : Set Ω₁.{u}} (hC : IsClub C) {ξ : Ω₁.{u}}
    (hlim : Order.IsSuccLimit ξ) (hcof : ∀ η < ξ, ∃ ζ ∈ C, η < ζ ∧ ζ < ξ) : ξ ∈ C := by
  let t : Set Ω₁.{u} := C ∩ Set.Iio ξ
  have htne : t.Nonempty := by
    obtain ⟨η, hη⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).1
    obtain ⟨ζ, hζC, _, hζξ⟩ := hcof η hη
    exact ⟨ζ, hζC, hζξ⟩
  have hlub : IsLUB t ξ := by
    refine ⟨fun ζ hζ ↦ hζ.2.le, fun u hu ↦ ?_⟩
    by_contra hlt
    obtain ⟨ζ, hζC, huζ, hζξ⟩ := hcof u (lt_of_not_ge hlt)
    exact not_lt_of_ge (hu ⟨hζC, hζξ⟩) huζ
  exact (dirSupClosed_iff_of_linearOrder.mp hC.dirSupClosed) Set.inter_subset_left htne hlub

private lemma isSuccLimit_ot2_of_limit
    {N : Ω₁.{u} → Set.CountableSubset Ω₃.{u}}
    (hmono : ∀ ξ η, ξ ≤ η → N ξ ≤ N η)
    (hgrow₂ : ∀ ξ : Ω₁.{u}, ∃ x ∈ (N (Order.succ ξ) : Set Ω₃.{u}),
      x ∈ Set.range emb23.{u} ∧ ∀ y ∈ (N ξ : Set Ω₃.{u}), y ∈ Set.range emb23.{u} → y < x)
    (hcont : ∀ ξ, Order.IsSuccLimit ξ →
      (N ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N η : Set Ω₃.{u}))
    {ξ : Ω₁.{u}} (hlim : Order.IsSuccLimit ξ) :
    Order.IsSuccLimit (ot2 (N ξ)) := by
  have hlt : ∀ η < ξ, Order.succ η < ξ := fun η hη ↦ by
    obtain ⟨ζ, hηζ, hζξ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).2 η hη
    exact (Order.succ_le_of_lt hηζ).trans_lt hζξ
  refine isSuccLimit_otOfCountable (countable_inter_range2 (N ξ)) ?_ ?_
  · obtain ⟨η, hη⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).1
    obtain ⟨x, hx, hx2, _⟩ := hgrow₂ η
    exact ⟨x, le_iff_mem_imp_mem.mp (hmono _ ξ (hlt η hη).le) hx, hx2⟩
  · rintro y ⟨hyξ, hy2⟩
    rw [hcont ξ hlim] at hyξ
    obtain ⟨η, hη, hyη⟩ := Set.mem_iUnion₂.mp hyξ
    obtain ⟨x, hx, hx2, hlt_yx⟩ := hgrow₂ η
    exact ⟨x, ⟨le_iff_mem_imp_mem.mp (hmono _ ξ (hlt η hη).le) hx, hx2⟩, hlt_yx y hyη hy2⟩

private lemma isSuccLimit_ot3_of_limit
    {N : Ω₁.{u} → Set.CountableSubset Ω₃.{u}}
    (hmono : ∀ ξ η, ξ ≤ η → N ξ ≤ N η)
    (hgrow₃ : ∀ ξ : Ω₁.{u}, ∃ x ∈ (N (Order.succ ξ) : Set Ω₃.{u}),
      ∀ y ∈ (N ξ : Set Ω₃.{u}), y < x)
    (hcont : ∀ ξ, Order.IsSuccLimit ξ →
      (N ξ : Set Ω₃.{u}) = ⋃ (η : Ω₁.{u}) (_ : η < ξ), (N η : Set Ω₃.{u}))
    {ξ : Ω₁.{u}} (hlim : Order.IsSuccLimit ξ) :
    Order.IsSuccLimit (ot3 (N ξ)) := by
  have hlt : ∀ η < ξ, Order.succ η < ξ := fun η hη ↦ by
    obtain ⟨ζ, hηζ, hζξ⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).2 η hη
    exact (Order.succ_le_of_lt hηζ).trans_lt hζξ
  refine isSuccLimit_otOfCountable (N ξ).countable_coe ?_ ?_
  · obtain ⟨η, hη⟩ := (Order.isLimitElement_iff_isSuccLimit.mpr hlim).1
    obtain ⟨x, hx, _⟩ := hgrow₃ η
    exact ⟨x, le_iff_mem_imp_mem.mp (hmono _ ξ (hlt η hη).le) hx⟩
  · intro y hyξ
    rw [hcont ξ hlim] at hyξ
    obtain ⟨η, hη, hyη⟩ := Set.mem_iUnion₂.mp hyξ
    obtain ⟨x, hx, hlt_yx⟩ := hgrow₃ η
    exact ⟨x, le_iff_mem_imp_mem.mp (hmono _ ξ (hlt η hη).le) hx, hlt_yx y hyη⟩

private noncomputable def restrictOrderIso {U U' A A' : Set Ω₃.{u}} (iso : U ≃o U')
    (hA : A ⊆ U) (hA' : A' ⊆ U')
    (hmatch : ∀ x (hx : x ∈ U), x ∈ A ↔ (iso ⟨x, hx⟩).val ∈ A') :
    A ≃o A' where
  toFun z := ⟨(iso ⟨z.val, hA z.property⟩).val, (hmatch z.val (hA z.property)).mp z.property⟩
  invFun w := ⟨(iso.symm ⟨w.val, hA' w.property⟩).val, by
    have h1 := hmatch (iso.symm ⟨w.val, hA' w.property⟩).val
        (iso.symm ⟨w.val, hA' w.property⟩).property
    rw [OrderIso.apply_symm_apply] at h1
    exact h1.mpr w.property⟩
  left_inv z := by
    apply Subtype.ext
    simp only [Subtype.coe_eta, OrderIso.symm_apply_apply]
  right_inv w := by
    apply Subtype.ext
    simp only [Subtype.coe_eta, OrderIso.apply_symm_apply]
  map_rel_iff' := fun {a b} ↦ iso.le_iff_le

private noncomputable def codeReal (hpfa : ProperForcingAxiom.{u}) (r : ℕ → Bool) :
    Ω₂.{u} × Ω₂.{u} :=
  let N := (exists_generic_chain hpfa r).choose
  let U : Set Ω₃.{u} := ⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u})
  let U2 : Set Ω₃.{u} := U ∩ Set.range emb23.{u}
  let hU : #U < Cardinal.aleph 2 := card_iUnion_lt_aleph2 N
  let hU2 : #U2 < Cardinal.aleph 2 :=
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hU
  (otΩ₂ hU2, otΩ₂ hU)

private lemma codeReal_ne_of_bit {hpfa : ProperForcingAxiom.{u}} {r r' : ℕ → Bool} {n : ℕ}
    (hr : r n = false) (hr' : r' n = true) :
    codeReal hpfa r ≠ codeReal hpfa r' := by
  intro heq
  let N := (exists_generic_chain hpfa r).choose
  let N' := (exists_generic_chain hpfa r').choose
  obtain ⟨hmono, hcov, hgrow₂, hgrow₃, hcont, hrefl⟩ :=
    (exists_generic_chain hpfa r).choose_spec
  obtain ⟨hmono', hcov', hgrow₂', hgrow₃', hcont', hrefl'⟩ :=
    (exists_generic_chain hpfa r').choose_spec
  let U : Set Ω₃.{u} := ⋃ ξ : Ω₁.{u}, (N ξ : Set Ω₃.{u})
  let U' : Set Ω₃.{u} := ⋃ ξ : Ω₁.{u}, (N' ξ : Set Ω₃.{u})
  let U2 : Set Ω₃.{u} := U ∩ Set.range emb23.{u}
  let U2' : Set Ω₃.{u} := U' ∩ Set.range emb23.{u}
  have hU : #U < Cardinal.aleph 2 := card_iUnion_lt_aleph2 N
  have hU' : #U' < Cardinal.aleph 2 := card_iUnion_lt_aleph2 N'
  have hU2 : #U2 < Cardinal.aleph 2 :=
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hU
  have hU2' : #U2' < Cardinal.aleph 2 :=
    (Cardinal.mk_le_mk_of_subset Set.inter_subset_left).trans_lt hU'
  have heq2 : otΩ₂ hU2 = otΩ₂ hU2' := congrArg Prod.fst heq
  have heq3 : otΩ₂ hU = otΩ₂ hU' := congrArg Prod.snd heq
  let iso2 : ↥(U ∩ Set.range emb23.{u}) ≃o ↥(U' ∩ Set.range emb23.{u}) :=
    isoOfEqOtΩ₂ hU2 hU2' heq2
  let iso3 : ↥(U ∩ Set.univ) ≃o ↥(U' ∩ Set.univ) :=
    (Set.orderIsoOfEq _ _ (Set.inter_univ U)).trans
      ((isoOfEqOtΩ₂ hU hU' heq3).trans (Set.orderIsoOfEq _ _ (Set.inter_univ U').symm))
  have hE₂ : IsClub {ξ : Ω₁.{u} | ∀ x (hx : x ∈ U ∩ Set.range emb23.{u}),
      x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso2 ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})} :=
    isClub_iso_match hmono hmono' hcont hcont' (Set.range emb23.{u}) iso2
  have hE₃ : IsClub {ξ : Ω₁.{u} | ∀ x (hx : x ∈ U ∩ Set.univ),
      x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso3 ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})} :=
    isClub_iso_match hmono hmono' hcont hcont' Set.univ iso3
  have hD₁ : IsClub {ξ : Ω₁.{u} | (N ξ : Set Ω₃.{u}) ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ} :=
    isClub_range_emb13_eq_Iio hmono hcov hcont
  have hD₁' :
      IsClub {ξ : Ω₁.{u} | (N' ξ : Set Ω₃.{u}) ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ} :=
    isClub_range_emb13_eq_Iio hmono' hcov' hcont'
  have hne : Order.cof Ω₁.{u} ≠ ℵ₀ := Order.cof_aleph_one_ord_toType_ne_aleph0.{u}
  have hF : ({ξ : Ω₁.{u} | ∀ x (hx : x ∈ U ∩ Set.range emb23.{u}),
        x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso2 ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})} ∩
      {ξ : Ω₁.{u} | ∀ x (hx : x ∈ U ∩ Set.univ),
        x ∈ (N ξ : Set Ω₃.{u}) ↔ (iso3 ⟨x, hx⟩).val ∈ (N' ξ : Set Ω₃.{u})} ∩
      {ξ : Ω₁.{u} | (N ξ : Set Ω₃.{u}) ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ} ∩
      {ξ : Ω₁.{u} | (N' ξ : Set Ω₃.{u}) ∩ Set.range emb13.{u} = emb13 '' Set.Iio ξ}) ∈
      Order.clubFilter Ω₁.{u} hne :=
    Filter.inter_mem (Filter.inter_mem
      (Filter.inter_mem hE₂.mem_clubFilter hE₃.mem_clubFilter)
      hD₁.mem_clubFilter) hD₁'.mem_clubFilter
  obtain ⟨C, hC_sub, hC_club⟩ := Order.mem_clubFilter_iff.mp hF
  obtain ⟨ξ, hξ_stat, ⟨hξ_lim, hξ_cof⟩⟩ :=
    canonStat_isStationary n (isClub_limitPoints_of_isClub hC_club)
  have hξC : ξ ∈ C := mem_of_limitPoints hC_club hξ_lim hξ_cof
  rcases hC_sub hξC with ⟨⟨⟨hξE2, hξE3⟩, hξD1⟩, hξD1'⟩
  have hot1 : ot1 (N ξ) = ξ := otOfCountable_eq_of_image_Iio (countable_inter_range1 (N ξ)) hξD1
  have hot1' : ot1 (N' ξ) = ξ :=
    otOfCountable_eq_of_image_Iio (countable_inter_range1 (N' ξ)) hξD1'
  have hstat : statIdx (ot1 (N ξ)) = n := by rw [hot1]; exact statIdx_eq_of_mem hξ_stat
  have hstat' : statIdx (ot1 (N' ξ)) = n := by rw [hot1']; exact statIdx_eq_of_mem hξ_stat
  have hot2_lim : Order.IsSuccLimit (ot2 (N ξ)) :=
    isSuccLimit_ot2_of_limit hmono hgrow₂ hcont hξ_lim
  have hot3_lim : Order.IsSuccLimit (ot3 (N ξ)) :=
    isSuccLimit_ot3_of_limit hmono hgrow₃ hcont hξ_lim
  have hot2'_lim : Order.IsSuccLimit (ot2 (N' ξ)) :=
    isSuccLimit_ot2_of_limit hmono' hgrow₂' hcont' hξ_lim
  have hot3'_lim : Order.IsSuccLimit (ot3 (N' ξ)) :=
    isSuccLimit_ot3_of_limit hmono' hgrow₃' hcont' hξ_lim
  obtain ⟨ν₀, hν₀, hrefl₀⟩ := hrefl ξ hξ_lim
  obtain ⟨ν₁, hν₁, hrefl₁⟩ := hrefl' ξ hξ_lim
  obtain ⟨ν, hνC, hν_gt, hν_lt⟩ := hξ_cof (max ν₀ ν₁) (max_lt hν₀ hν₁)
  rcases hC_sub hνC with ⟨⟨⟨hνE2, hνE3⟩, _⟩, _⟩
  have hS0 : N ν ∈ Sigma0 (N ξ) hot2_lim hot3_lim :=
    mem_Sigma0_of_mem_SigmaR (hrefl₀ ν ((le_max_left ν₀ ν₁).trans_lt hν_gt) hν_lt)
      hot2_lim hot3_lim (hstat.symm ▸ hr)
  have hS1 : N' ν ∈ Sigma1 (N' ξ) hot2'_lim hot3'_lim :=
    mem_Sigma1_of_mem_SigmaR (hrefl₁ ν ((le_max_right ν₀ ν₁).trans_lt hν_gt) hν_lt)
      hot2'_lim hot3'_lim (hstat'.symm ▸ hr')
  obtain ⟨hle0, k₀, hk0_lt, hk0_ge⟩ := hS0
  obtain ⟨hle1, k₁, hk1_lt, hk1_ge⟩ := hS1
  let j2 : ↥((N ξ : Set Ω₃.{u}) ∩ Set.range emb23.{u}) ≃o
      ↥((N' ξ : Set Ω₃.{u}) ∩ Set.range emb23.{u}) :=
    restrictOrderIso iso2 (fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨ξ, hx.1⟩, hx.2⟩)
      (fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨ξ, hx.1⟩, hx.2⟩)
      (fun x hx ↦ ⟨fun hx1 ↦ ⟨(hξE2 x hx).mp hx1.1, (iso2 ⟨x, hx⟩).property.2⟩,
        fun hx2 ↦ ⟨(hξE2 x hx).mpr hx2.1, hx.2⟩⟩)
  let j3 : ↥(N ξ : Set Ω₃.{u}) ≃o ↥(N' ξ : Set Ω₃.{u}) :=
    restrictOrderIso iso3 (fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨ξ, hx⟩, trivial⟩)
      (fun x hx ↦ ⟨Set.mem_iUnion.mpr ⟨ξ, hx⟩, trivial⟩) hξE3
  obtain ⟨hot2_eq, hcol2_eq⟩ :=
    collapse_eq_of_orderIso (countable_inter_range2 (N ξ)) (countable_inter_range2 (N' ξ)) j2
  obtain ⟨hot3_eq, hcol3_eq⟩ :=
    collapse_eq_of_orderIso (N ξ).countable_coe (N' ξ).countable_coe j3
  have hk0_lt_k1 : k₀ < k₁ := by
    obtain ⟨y, hyν, hy_ge⟩ := hk0_ge
    have hyU : y ∈ U ∩ Set.univ := ⟨Set.mem_iUnion.mpr ⟨ν, hyν⟩, trivial⟩
    have hy'ν : (j3 ⟨y, le_iff_mem_imp_mem.mp hle0 hyν⟩).val ∈ (N' ν : Set Ω₃.{u}) :=
      (hνE3 y hyU).mp hyν
    have hlt1 : (collapseOfCountable (N' ξ).countable_coe
        ⟨(j3 ⟨y, le_iff_mem_imp_mem.mp hle0 hyν⟩).val, le_iff_mem_imp_mem.mp hle1 hy'ν⟩).val <
        canonLadder (ot3 (N' ξ)) hot3'_lim k₁ := hk1_lt _ hy'ν
    have heq_y : (collapseOfCountable (N ξ).countable_coe
        ⟨y, le_iff_mem_imp_mem.mp hle0 hyν⟩).val =
        (collapseOfCountable (N' ξ).countable_coe
          ⟨(j3 ⟨y, le_iff_mem_imp_mem.mp hle0 hyν⟩).val, le_iff_mem_imp_mem.mp hle1 hy'ν⟩).val :=
      hcol3_eq ⟨y, le_iff_mem_imp_mem.mp hle0 hyν⟩
    have hlad_eq : canonLadder (ot3 (N ξ)) hot3_lim k₀ = canonLadder (ot3 (N' ξ)) hot3'_lim k₀ := by
      congr 1
    have hchain : canonLadder (ot3 (N' ξ)) hot3'_lim k₀ <
        canonLadder (ot3 (N' ξ)) hot3'_lim k₁ := by
      rw [← hlad_eq]
      exact hy_ge.trans_lt (heq_y ▸ hlt1)
    exact (canonLadder_strictMono (ot3 (N' ξ)) hot3'_lim).lt_iff_lt.mp hchain
  have hk1_lt_k0 : k₁ < k₀ := by
    obtain ⟨x', hx'ν, hx'_ge⟩ := hk1_ge
    let xsub := j2.symm ⟨x', ⟨le_iff_mem_imp_mem.mp hle1 hx'ν.1, hx'ν.2⟩⟩
    have hxU : xsub.val ∈ U ∩ Set.range emb23.{u} :=
        ⟨Set.mem_iUnion.mpr ⟨ξ, xsub.property.1⟩, xsub.property.2⟩
    have hback : (iso2 ⟨xsub.val, hxU⟩).val = x' :=
      congrArg Subtype.val (j2.apply_symm_apply ⟨x', ⟨le_iff_mem_imp_mem.mp hle1 hx'ν.1, hx'ν.2⟩⟩)
    have hxν : xsub.val ∈ (N ν : Set Ω₃.{u}) ∩ Set.range emb23.{u} :=
      ⟨(hνE2 xsub.val hxU).mpr (hback.symm ▸ hx'ν.1), xsub.property.2⟩
    have hlt0 : (collapseOfCountable (countable_inter_range2 (N ξ))
        ⟨xsub.val, ⟨le_iff_mem_imp_mem.mp hle0 hxν.1, hxν.2⟩⟩).val <
        canonLadder (ot2 (N ξ)) hot2_lim k₀ := hk0_lt xsub.val hxν
    have heq_x : (collapseOfCountable (countable_inter_range2 (N ξ)) xsub).val =
        (collapseOfCountable (countable_inter_range2 (N' ξ))
          ⟨x', ⟨le_iff_mem_imp_mem.mp hle1 hx'ν.1, hx'ν.2⟩⟩).val := by
      have h := hcol2_eq xsub
      simpa [xsub] using h
    have hlad_eq : canonLadder (ot2 (N ξ)) hot2_lim k₀ = canonLadder (ot2 (N' ξ)) hot2'_lim k₀ := by
      congr 1
    have hchain : canonLadder (ot2 (N' ξ)) hot2'_lim k₁ <
        canonLadder (ot2 (N' ξ)) hot2'_lim k₀ := by
      rw [← hlad_eq]
      exact hx'_ge.trans_lt (heq_x ▸ hlt0)
    exact (canonLadder_strictMono (ot2 (N' ξ)) hot2'_lim).lt_iff_lt.mp hchain
  exact Nat.lt_asymm hk0_lt_k1 hk1_lt_k0

private lemma codeReal_injective (hpfa : ProperForcingAxiom.{u}) :
    Function.Injective (codeReal hpfa) := by
  intro r r' heq
  by_contra hne
  have hex : ∃ n : ℕ, r n ≠ r' n := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨n, hn⟩ := hex
  cases hr : r n <;> cases hr' : r' n
  · exact hn (hr.trans hr'.symm)
  · exact codeReal_ne_of_bit hr hr' heq
  · exact codeReal_ne_of_bit hr' hr heq.symm
  · exact hn (hr.trans hr'.symm)

end PfaContinuum

/-! ### 4. Continuum Upper Bound $\mathfrak{c} \le \aleph_2$ under `PFA` -/

public section

/-- Upper bound (in $\mathrm{ZFC}$, formalized under standard Lean axioms) of the
Todorčević–Veličković–Moore theorem: under `PFA`,
$\mathfrak{c} \le \aleph_2$, obtained by coding every real injectively into $\omega_2 \times
\omega_2$ via Moore's Mapping Reflection forcing on $\omega_3$. -/
theorem continuum_le_aleph_two_of_pfa (hpfa : ProperForcingAxiom.{u}) :
    Cardinal.continuum.{u} ≤ Cardinal.aleph 2 := by
  let enc : (ULift.{u} ℕ → ULift.{u} Bool) → MappingReflection.Ω₂.{u} × MappingReflection.Ω₂.{u} :=
    fun f ↦ PfaContinuum.codeReal hpfa fun n ↦ (f (ULift.up n)).down
  have henc_inj : Function.Injective enc := fun f g hfg ↦ by
    have hfun := PfaContinuum.codeReal_injective hpfa hfg
    funext ⟨n⟩
    exact ULift.ext (congrFun hfun n)
  calc
    Cardinal.continuum.{u} = (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) :=
      (Cardinal.two_power_aleph0).symm
    _ = #(ULift.{u} ℕ → ULift.{u} Bool) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.mk_uLift,
        Cardinal.mk_nat]
      simp
    _ ≤ #(MappingReflection.Ω₂.{u} × MappingReflection.Ω₂.{u}) :=
      Cardinal.mk_le_of_injective henc_inj
    _ = #MappingReflection.Ω₂.{u} * #MappingReflection.Ω₂.{u} := by
      rw [Cardinal.mk_prod, Cardinal.lift_id]
    _ = Cardinal.aleph 2 * Cardinal.aleph 2 := by rw [Cardinal.mk_ord_toType]
    _ = Cardinal.aleph 2 := Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 2)

end

end Forcing
