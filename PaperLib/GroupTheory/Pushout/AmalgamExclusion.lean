module

public import PaperLib.GroupTheory.Pushout.Amalgamated

/-!
# Abramenko's Amalgam Exclusion Lemma for Pushout Squares of Groups

This module formalizes Abramenko's amalgam exclusion lemma (without the redundant hypothesis
$a b a^{-1} \in H$) for amalgamated free products realized by `Bool`-indexed `Monoid.PushoutI`,
transfers it to arbitrary universal pushout squares of groups `Group.IsPushoutSquare` and subgroup
pushouts, and provides positive and hypothesis-sharpness witnesses on the Klein bottle squaring
amalgam $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$.

## Main declarations

- `Monoid.PushoutI.conj_notMem_sup_inf_of_ne`, `Monoid.PushoutI.conj_notMem_sup_inf`:
  amalgam exclusion lemma on `Monoid.PushoutI` for `Bool`-indexed injective group spans
- `Group.IsPushoutSquare.conj_notMem_sup_inf`,
  `Group.IsPushoutSquare.conj_notMem_sup_inf_of_notMem_mul`:
  transfer to arbitrary universal pushout squares of groups `Group.IsPushoutSquare`
- `Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf`,
  `Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf_of_notMem_mul`,
  `Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf_inclusion`:
  specializations to subgroup pushout squares inside an ambient group $G$
- `Monoid.PushoutI.kleinBottleSpan`,
  `Monoid.PushoutI.kleinBottle_conj_notMem_sup_inf`,
  `Monoid.PushoutI.kleinBottle_conj_notMem_sup_inf_bot`,
  `Monoid.PushoutI.kleinBottle_conj_mem_sup_inf_of_mem_range`,
  `Monoid.PushoutI.kleinBottle_conj_mem_sup_inf_of_mem_mul`:
  positive witnesses and hypothesis-sharpness counterexamples on the Klein bottle amalgam

## References

* Vasiliy Ionin, Artem Semidetnov, *An explicit non-elementary matrix over a bivariate Laurent
  polynomial ring*, arXiv:2609.04275 (2026) (source licensed under CC0 1.0).
-/

public section

namespace Monoid.PushoutI

section ListHelpers

private lemma exists_append_same_fst_of_not_isChain {G : Bool → Type*}
    (L : List (Σ c : Bool, G c)) (h : ¬ L.IsChain (fun p q ↦ p.1 ≠ q.1)) :
    ∃ (L₁ L₂ : List (Σ c : Bool, G c)) (c : Bool) (x y : G c),
      L = L₁ ++ ⟨c, x⟩ :: ⟨c, y⟩ :: L₂ := by
  induction L with
  | nil => exact (h List.isChain_nil).elim
  | cons a t ih =>
    cases t with
    | nil => exact (h (List.isChain_singleton a)).elim
    | cons b t' =>
      rw [List.isChain_cons_cons, not_and] at h
      by_cases hab : a.1 = b.1
      · rcases a with ⟨c, x⟩
        rcases b with ⟨c', y⟩
        dsimp only at hab
        subst hab
        exact ⟨[], t', c, x, y, rfl⟩
      · obtain ⟨L₁, L₂, c, x, y, hL⟩ := ih (h hab)
        exact ⟨a :: L₁, L₂, c, x, y, by simp [hL]⟩

private lemma isChain_fst_ne_of_append_cons_cons {G : Bool → Type*}
    {L₁ L₂ : List (Σ c : Bool, G c)} {a b : Σ c : Bool, G c}
    (h : (L₁ ++ a :: b :: L₂).IsChain (fun p q ↦ p.1 ≠ q.1)) :
    a.1 ≠ b.1 := by
  induction L₁ with
  | nil => exact (List.isChain_cons_cons.mp h).1
  | cons _ t ih => exact ih (List.isChain_cons.mp h).2

private lemma bool_eq_not_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

end ListHelpers

section AmalgamExclusion

variable {U : Type*} {G : Bool → Type*} [Group U] [∀ c, Group (G c)] {φ : ∀ c, U →* G c}

private lemma prod_map_of_reverse_inv (L : List (Σ c : Bool, G c)) :
    ((L.reverse.map fun p : Σ c : Bool, G c ↦ (⟨p.1, p.2⁻¹⟩ : Σ c : Bool, G c)).map
        fun p ↦ of (φ := φ) p.1 p.2).prod =
      ((L.map fun p ↦ of (φ := φ) p.1 p.2).prod)⁻¹ := by
  induction L with
  | nil => simp
  | cons p t ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, map_inv]
    rw [ih]

private lemma exists_list_prod_eq_of_mem_sup_inf (H : Subgroup (PushoutI φ))
    {z : PushoutI φ} (hz : z ∈ (H ⊓ (of false).range) ⊔ (H ⊓ (of true).range)) :
    ∃ L : List (Σ c : Bool, G c),
      (∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H) ∧ (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = z := by
  let K : Subgroup (PushoutI φ) :=
    { carrier := {x | ∃ L : List (Σ c : Bool, G c),
        (∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H) ∧ (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = x}
      one_mem' := ⟨[], fun _ hp ↦ (List.not_mem_nil hp).elim, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
        refine ⟨L₁ ++ L₂, fun p hp ↦ ?_, by simp⟩
        rcases List.mem_append.mp hp with hp₁ | hp₂
        · exact hL₁ p hp₁
        · exact hL₂ p hp₂
      inv_mem' := by
        rintro _ ⟨L, hL, rfl⟩
        refine ⟨L.reverse.map fun p ↦ (⟨p.1, p.2⁻¹⟩ : Σ c : Bool, G c), ?_,
          prod_map_of_reverse_inv L⟩
        rintro q hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        rw [List.mem_reverse] at hp
        simpa only [map_inv] using H.inv_mem (hL p hp) }
  have hle : (H ⊓ (of false).range) ⊔ (H ⊓ (of true).range) ≤ K := by
    refine sup_le ?_ ?_
    · rintro _ ⟨hxH, g, rfl⟩
      refine ⟨[⟨false, g⟩], fun p hp ↦ ?_, by simp⟩
      rw [List.mem_singleton.mp hp]
      exact hxH
    · rintro _ ⟨hxH, g, rfl⟩
      refine ⟨[⟨true, g⟩], fun p hp ↦ ?_, by simp⟩
      rw [List.mem_singleton.mp hp]
      exact hxH
  exact hle hz

private lemma notMem_range_of_forall_ne (H : Subgroup (PushoutI φ)) {a : G false}
    (ha : ∀ h ∈ H, ∀ y : G true, of (φ := φ) false a ≠ h * of true y) :
    a ∉ (φ false).range := by
  rintro ⟨u, rfl⟩
  refine ha 1 H.one_mem (φ true u) ?_
  rw [one_mul, of_apply_eq_base, of_apply_eq_base]

private lemma base_head_mul_of_cons {d : NormalWord.Transversal φ} {c : Bool} (g : G c)
    (tail : NormalWord d) (hmw : tail.fstIdx ≠ some c) (hg : g ∉ (φ c).range) :
    base φ (NormalWord.cons g tail hmw hg).head *
        of c (((d.compl c).equiv (g * φ c tail.head)).2 : G c) =
      of c g * base φ tail.head := by
  rw [← of_apply_eq_base φ c]
  have hfst : φ c (NormalWord.cons g tail hmw hg).head =
      (((d.compl c).equiv (g * φ c tail.head)).1 : G c) := by
    rw [NormalWord.cons_head]
    exact MonoidHom.apply_ofInjective_symm (d.injective c) _
  rw [hfst, ← map_mul, Subgroup.IsComplement.equiv_fst_mul_equiv_snd, map_mul, of_apply_eq_base]

private lemma prod_ofCoprodI_word (w : CoprodI.Word G) :
    ofCoprodI (φ := φ) w.prod = (w.toList.map fun p ↦ of (φ := φ) p.1 p.2).prod := by
  rw [CoprodI.Word.prod, map_list_prod, List.map_map]
  rfl

private def conjTailWord (a : G false) (b : G true) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    CoprodI.Word G where
  toList := [⟨true, b⟩, ⟨false, a⁻¹⟩]
  ne_one := by
    have hainv1 : a⁻¹ ≠ 1 := inv_ne_one.mpr ha1
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> assumption
  chain_ne := List.isChain_cons_cons.mpr ⟨Bool.false_ne_true.symm, List.isChain_singleton _⟩

private lemma conjTailWord_fstIdx_ne (a : G false) (b : G true) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (conjTailWord a b ha1 hb1).fstIdx ≠ some false := by
  simp [CoprodI.Word.fstIdx, conjTailWord]

private lemma reduced_conjTailWord {a : G false} {b : G true}
    (ha : a ∉ (φ false).range) (hb : b ∉ (φ true).range) (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    Reduced φ (conjTailWord a b ha1 hb1) := by
  have hainv : a⁻¹ ∉ (φ false).range := by simpa only [inv_mem_iff] using ha
  intro l hl
  simp only [conjTailWord, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> assumption

private lemma conj_notMem_base_range (hφ : ∀ c, Function.Injective (φ c))
    {a : G false} {b : G true} (ha : a ∉ (φ false).range) (hb : b ∉ (φ true).range) :
    of (φ := φ) false a * of true b * (of false a)⁻¹ ∉ (base φ).range := by
  have ha1 : a ≠ 1 := fun h ↦ ha (h ▸ (φ false).range.one_mem)
  have hb1 : b ≠ 1 := fun h ↦ hb (h ▸ (φ true).range.one_mem)
  let w₀_tail := conjTailWord a b ha1 hb1
  let w₀ := CoprodI.Word.cons a w₀_tail (conjTailWord_fstIdx_ne a b ha1 hb1) ha1
  have hw₀ : Reduced φ w₀ := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl'
    · exact ha
    · exact reduced_conjTailWord ha hb ha1 hb1 l hl'
  have hw₀_prod : ofCoprodI (φ := φ) w₀.prod =
      of false a * of true b * (of false a)⁻¹ := by
    have hcons : w₀.prod = CoprodI.of a * w₀_tail.prod :=
      CoprodI.Word.prod_cons false a w₀_tail ha1 (conjTailWord_fstIdx_ne a b ha1 hb1)
    rw [hcons, map_mul, ofCoprodI_of, prod_ofCoprodI_word]
    simp [w₀_tail, conjTailWord, mul_assoc]
  intro hz_base
  have he := hw₀.eq_empty_of_mem_range hφ (hw₀_prod.symm ▸ hz_base)
  exact List.cons_ne_nil _ _ (congrArg CoprodI.Word.toList he)

private lemma minimal_list_ne_one (H : Subgroup (PushoutI φ))
    {z : PushoutI φ} (L : List (Σ c : Bool, G c))
    (hLH : ∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H)
    (hLprod : (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = z)
    (hLmin : ∀ L' : List (Σ c : Bool, G c),
      (∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H) →
      (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z → L.length ≤ L'.length) :
    ∀ p ∈ L, p.2 ≠ 1 := by
  rintro ⟨c, g⟩ hp hg1
  obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hp
  have hg1' : g = 1 := hg1
  have hL' : L₁.length + L₂.length + 1 ≤ L₁.length + L₂.length := by
    have hmin := hLmin (L₁ ++ L₂) (fun q hq ↦ hLH q (by
      rcases List.mem_append.mp hq with hq₁ | hq₂
      · exact List.mem_append_left _ hq₁
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq₂))) (by
      simpa only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hg1',
        map_one, one_mul] using hLprod)
    simpa only [List.length_append, List.length_cons, Nat.add_assoc] using hmin
  omega

private lemma minimal_list_isChain (H : Subgroup (PushoutI φ))
    {z : PushoutI φ} (L : List (Σ c : Bool, G c))
    (hLH : ∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H)
    (hLprod : (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = z)
    (hLmin : ∀ L' : List (Σ c : Bool, G c),
      (∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H) →
      (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z → L.length ≤ L'.length) :
    L.IsChain (fun p q ↦ p.1 ≠ q.1) := by
  by_contra hnot
  obtain ⟨L₁, L₂, c, x, y, rfl⟩ := exists_append_same_fst_of_not_isChain L hnot
  let L' : List (Σ c : Bool, G c) := L₁ ++ ⟨c, x * y⟩ :: L₂
  have hL'H : ∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H := by
    intro p hp
    rcases List.mem_append.mp hp with hp₁ | hp₂
    · exact hLH p (List.mem_append_left _ hp₁)
    · rcases List.mem_cons.mp hp₂ with rfl | hp₂'
      · rw [map_mul]
        exact H.mul_mem
          (hLH ⟨c, x⟩ (List.mem_append_right _ List.mem_cons_self))
          (hLH ⟨c, y⟩ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact hLH p (List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp₂')))
  have hL'prod : (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z := by
    simpa only [L', List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul,
      mul_assoc] using hLprod
  have hlen := hLmin L' hL'H hL'prod
  simp only [L', List.length_append, List.length_cons] at hlen
  omega

private lemma minimal_list_notMem_range_of_length_ge_two (H : Subgroup (PushoutI φ))
    {z : PushoutI φ} (L : List (Σ c : Bool, G c))
    (hLH : ∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H)
    (hLprod : (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = z)
    (hLmin : ∀ L' : List (Σ c : Bool, G c),
      (∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H) →
      (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z → L.length ≤ L'.length)
    (hLchain : L.IsChain (fun p q ↦ p.1 ≠ q.1)) (hL2 : 2 ≤ L.length) :
    ∀ p ∈ L, p.2 ∉ (φ p.1).range := by
  rintro ⟨c, g⟩ hp ⟨u, hu⟩
  have hu' : φ c u = g := hu
  obtain ⟨L₁, L₂, rfl⟩ := List.mem_iff_append.mp hp
  have hLne : L₁ ≠ [] ∨ L₂ ≠ [] := by
    by_contra hcon
    rw [not_or, not_ne_iff, not_ne_iff] at hcon
    rcases hcon with ⟨rfl, rfl⟩
    simp at hL2
  have hswap : of (φ := φ) (!c) (φ (!c) u) = of c g :=
    (of_apply_eq_base φ (!c) u).trans ((of_apply_eq_base φ c u).symm.trans (congrArg (of c) hu'))
  rcases hLne with hL₁ | hL₂
  · obtain rfl | ⟨L₁', ⟨c₁, x₁⟩, rfl⟩ := List.eq_nil_or_concat L₁
    · exact (hL₁ rfl).elim
    · rw [List.concat_eq_append] at hLH hLprod hLmin hLchain
      have hchain' : (L₁' ++ ⟨c₁, x₁⟩ :: ⟨c, g⟩ :: L₂).IsChain (fun p q ↦ p.1 ≠ q.1) := by
        simpa only [List.append_assoc, List.singleton_append] using hLchain
      have hne : c₁ ≠ c := isChain_fst_ne_of_append_cons_cons hchain'
      have hc₁ : c₁ = !c := bool_eq_not_of_ne hne
      subst hc₁
      let L' : List (Σ c : Bool, G c) := L₁' ++ ⟨!c, x₁ * φ (!c) u⟩ :: L₂
      have hL'H : ∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H := by
        intro p hp'
        rcases List.mem_append.mp hp' with hp₁ | hp₂
        · exact hLH p (by simp [hp₁])
        · rcases List.mem_cons.mp hp₂ with rfl | hp₂'
          · rw [map_mul, hswap]
            exact H.mul_mem
              (hLH ⟨!c, x₁⟩ (by simp))
              (hLH ⟨c, g⟩ (by simp))
          · exact hLH p (by simp [hp₂'])
      have hL'prod : (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z := by
        simpa [L', List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul,
          hswap, mul_assoc] using hLprod
      have hlen := hLmin L' hL'H hL'prod
      simp only [L', List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  · cases L₂ with
    | nil => exact (hL₂ rfl).elim
    | cons p₂ L₂' =>
      rcases p₂ with ⟨c₂, x₂⟩
      have hne : c ≠ c₂ := isChain_fst_ne_of_append_cons_cons hLchain
      have hc₂ : c₂ = !c := bool_eq_not_of_ne hne.symm
      subst hc₂
      let L' : List (Σ c : Bool, G c) := L₁ ++ ⟨!c, φ (!c) u * x₂⟩ :: L₂'
      have hL'H : ∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H := by
        intro p hp'
        rcases List.mem_append.mp hp' with hp₁ | hp₂
        · exact hLH p (List.mem_append_left _ hp₁)
        · rcases List.mem_cons.mp hp₂ with rfl | hp₂'
          · rw [map_mul, hswap]
            exact H.mul_mem
              (hLH ⟨c, g⟩ (by simp))
              (hLH ⟨!c, x₂⟩ (by simp))
          · exact hLH p (by simp [hp₂'])
      have hL'prod : (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z := by
        simpa [L', List.map_append, List.map_cons, List.prod_append, List.prod_cons, map_mul,
          hswap, mul_assoc] using hLprod
      have hlen := hLmin L' hL'H hL'prod
      simp only [L', List.length_append, List.length_cons] at hlen
      omega

/-- Abramenko's amalgam exclusion lemma on a `Bool`-indexed injective group pushout `PushoutI φ`,
with explicit non-coset hypothesis avoiding `Pointwise`: if `a : G false` satisfies
`of false a ≠ h * of true y` for all `h ∈ H` and `y : G true`, and `b ∉ (φ true).range`, then
the conjugate `of false a * of true b * (of false a)⁻¹` does not lie in
`(H ⊓ (of false).range) ⊔ (H ⊓ (of true).range)`. -/
theorem conj_notMem_sup_inf_of_ne
    (hφ : ∀ c, Function.Injective (φ c)) (H : Subgroup (PushoutI φ))
    {a : G false} {b : G true}
    (ha : ∀ h ∈ H, ∀ y : G true, of (φ := φ) false a ≠ h * of true y)
    (hb : b ∉ (φ true).range) :
    of (φ := φ) false a * of true b * (of false a)⁻¹ ∉
      (H ⊓ (of false).range) ⊔ (H ⊓ (of true).range) := by
  classical
  have ha_range : a ∉ (φ false).range := notMem_range_of_forall_ne H ha
  have ha1 : a ≠ 1 := fun h ↦ ha_range (h ▸ (φ false).range.one_mem)
  have hb1 : b ≠ 1 := fun h ↦ hb (h ▸ (φ true).range.one_mem)
  let w₀_tail := conjTailWord a b ha1 hb1
  have hw₀_tail : Reduced φ w₀_tail := reduced_conjTailWord ha_range hb ha1 hb1
  let z : PushoutI φ := of false a * of true b * (of false a)⁻¹
  have hz_not_base : z ∉ (base φ).range := conj_notMem_base_range hφ ha_range hb
  intro hz
  have hex : ∃ n : ℕ, ∃ L : List (Σ c : Bool, G c),
      L.length = n ∧ (∀ p ∈ L, of (φ := φ) p.1 p.2 ∈ H) ∧
      (L.map fun p ↦ of (φ := φ) p.1 p.2).prod = z := by
    obtain ⟨L, hLH, hLprod⟩ := exists_list_prod_eq_of_mem_sup_inf H hz
    exact ⟨L.length, L, rfl, hLH, hLprod⟩
  obtain ⟨L, hLlen, hLH, hLprod⟩ := Nat.find_spec hex
  have hLmin : ∀ L' : List (Σ c : Bool, G c),
      (∀ p ∈ L', of (φ := φ) p.1 p.2 ∈ H) →
      (L'.map fun p ↦ of (φ := φ) p.1 p.2).prod = z → L.length ≤ L'.length := by
    intro L' hL'H hL'prod
    rw [hLlen]
    exact Nat.find_min' hex ⟨L', rfl, hL'H, hL'prod⟩
  have hL_ne_one := minimal_list_ne_one H L hLH hLprod hLmin
  have hL_chain := minimal_list_isChain H L hLH hLprod hLmin
  have hL_red : ∀ p ∈ L, p.2 ∉ (φ p.1).range := by
    rcases hL : L with _ | ⟨⟨c, g⟩, _ | ⟨p₂, L_rest⟩⟩
    · intro p hp; exact (List.not_mem_nil hp).elim
    · intro p hp ⟨u, hu⟩
      rw [List.mem_singleton.mp hp] at hu
      have hu' : φ c u = g := hu
      exact hz_not_base (by rw [← hLprod, hL]; exact ⟨u, by simp [← hu', of_apply_eq_base]⟩)
    · rw [← hL]
      exact minimal_list_notMem_range_of_length_ge_two H L hLH hLprod hLmin hL_chain (by simp [hL])
  let w_L : CoprodI.Word G := ⟨L, hL_ne_one, hL_chain⟩
  have hw_L : Reduced φ w_L := hL_red
  have hw_L_prod : ofCoprodI w_L.prod = z := (prod_ofCoprodI_word w_L).trans hLprod
  obtain ⟨d⟩ := NormalWord.transversal_nonempty φ hφ
  obtain ⟨tail₀, htail₀_prod, htail₀_map⟩ := hw₀_tail.exists_normalWord_prod_eq d
  have htail₀_fst : tail₀.fstIdx ≠ some false := by
    rw [CoprodI.Word.fstIdx, ← List.head?_map, htail₀_map]; simp [w₀_tail, conjTailWord]
  let nw₀ : NormalWord d := NormalWord.cons a tail₀ htail₀_fst ha_range
  have hnw₀_prod : nw₀.prod = z := by
    rw [NormalWord.prod_cons, htail₀_prod, prod_ofCoprodI_word]
    simp [w₀_tail, conjTailWord, z, mul_assoc]
  obtain ⟨nw_L_tmp, hnw_L_tmp_prod, hnw_L_tmp_map⟩ := hw_L.exists_normalWord_prod_eq d
  have heq_tmp : nw₀ = nw_L_tmp :=
    NormalWord.prod_injective (hnw₀_prod.trans (hnw_L_tmp_prod.trans hw_L_prod).symm)
  have hL_map : L.map Sigma.fst = [false, true, false] := by
    rw [← hnw_L_tmp_map, ← heq_tmp]
    simp [nw₀, htail₀_map, w₀_tail, conjTailWord]
  rcases L with _ | ⟨⟨c₁, z₁⟩, _ | ⟨⟨c₂, z₂⟩, _ | ⟨⟨c₃, z₃⟩, L_tail⟩⟩⟩
  · simp at hL_map
  · simp at hL_map
  · simp at hL_map
  · simp only [List.map_cons, List.cons.injEq] at hL_map
    rcases hL_map with ⟨rfl, rfl, rfl, hnil⟩
    rcases List.map_eq_nil_iff.mp hnil with rfl
    let w_L_tail : CoprodI.Word G :=
      { toList := [⟨true, z₂⟩, ⟨false, z₃⟩]
        ne_one := fun l hl ↦ hL_ne_one l (List.mem_cons_of_mem _ hl)
        chain_ne := List.isChain_cons_cons.mpr ⟨Bool.false_ne_true.symm, List.isChain_singleton _⟩ }
    have hw_L_tail : Reduced φ w_L_tail := fun l hl ↦ hL_red l (List.mem_cons_of_mem _ hl)
    obtain ⟨tail_L, htail_L_prod, htail_L_map⟩ := hw_L_tail.exists_normalWord_prod_eq d
    have htail_L_fst : tail_L.fstIdx ≠ some false := by
      rw [CoprodI.Word.fstIdx, ← List.head?_map, htail_L_map]; simp [w_L_tail]
    have hz₁_range : z₁ ∉ (φ false).range := hL_red ⟨false, z₁⟩ List.mem_cons_self
    let nw_L : NormalWord d := NormalWord.cons z₁ tail_L htail_L_fst hz₁_range
    have hnw_L_prod : nw_L.prod = z := by
      rw [NormalWord.prod_cons, htail_L_prod, prod_ofCoprodI_word, ← hLprod]
      simp [w_L_tail]
    have hnw_eq : nw₀ = nw_L := NormalWord.prod_injective (hnw₀_prod.trans hnw_L_prod.symm)
    have hhead : nw₀.head = nw_L.head := congrArg NormalWord.head hnw_eq
    have ht_eq :
        (((d.compl false).equiv (a * φ false tail₀.head)).2 : G false) =
          (((d.compl false).equiv (z₁ * φ false tail_L.head)).2 : G false) := by
      have hcons :
          (⟨false, (((d.compl false).equiv (a * φ false tail₀.head)).2 : G false)⟩ :
              Σ c : Bool, G c) =
            ⟨false, (((d.compl false).equiv (z₁ * φ false tail_L.head)).2 : G false)⟩ :=
        (List.cons.inj (congrArg (fun w : NormalWord d ↦ w.toList) hnw_eq)).1
      simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hcons
    have hstep : of (φ := φ) false a * base φ tail₀.head =
        of false z₁ * base φ tail_L.head :=
      (base_head_mul_of_cons a tail₀ htail₀_fst ha_range).symm.trans
        (by rw [hhead, ht_eq]; exact base_head_mul_of_cons z₁ tail_L htail_L_fst hz₁_range)
    have ha_eq : of (φ := φ) false a =
        of false z₁ * of true (φ true (tail_L.head * tail₀.head⁻¹)) := by
      rw [of_apply_eq_base, map_mul, map_inv]
      calc of (φ := φ) false a
          = (of false a * base φ tail₀.head) * (base φ tail₀.head)⁻¹ :=
              (mul_inv_cancel_right _ _).symm
        _ = (of false z₁ * base φ tail_L.head) * (base φ tail₀.head)⁻¹ := by rw [hstep]
        _ = of false z₁ * (base φ tail_L.head * (base φ tail₀.head)⁻¹) := mul_assoc _ _ _
    exact ha (of false z₁) (hLH ⟨false, z₁⟩ List.mem_cons_self)
      (φ true (tail_L.head * tail₀.head⁻¹)) ha_eq

section Pointwise

open scoped Pointwise

/-- Abramenko's amalgam exclusion lemma on a `Bool`-indexed injective group pushout `PushoutI φ`:
if `of false a ∉ (H : Set (PushoutI φ)) * ((of true).range : Set (PushoutI φ))` and
`b ∉ (φ true).range`, then `of false a * of true b * (of false a)⁻¹` does not lie in
`(H ⊓ (of false).range) ⊔ (H ⊓ (of true).range)`. -/
theorem conj_notMem_sup_inf
    (hφ : ∀ c, Function.Injective (φ c)) (H : Subgroup (PushoutI φ))
    {a : G false} {b : G true}
    (ha : (of false a : PushoutI φ) ∉
      (H : Set (PushoutI φ)) * ((of (φ := φ) true).range : Set (PushoutI φ)))
    (hb : b ∉ (φ true).range) :
    of (φ := φ) false a * of true b * (of false a)⁻¹ ∉
      (H ⊓ (of false).range) ⊔ (H ⊓ (of true).range) :=
  conj_notMem_sup_inf_of_ne hφ H (fun h hh y heq ↦
    ha ⟨h, hh, of true y, ⟨y, rfl⟩, heq.symm⟩) hb

end Pointwise

end AmalgamExclusion

end Monoid.PushoutI

namespace Group

section PushoutSquareAmalgam

universe u

/-- Abramenko's amalgam exclusion lemma for arbitrary universal pushout squares of groups
`(i₁, i₂, j₁, j₂)` with injective span maps `i₁` and `i₂`: if `j₁ a ≠ h * j₂ y` for all
`h ∈ H` and `y : G₂`, and `b ∉ i₂.range`, then `j₁ a * j₂ b * (j₁ a)⁻¹` does not lie in
`(H ⊓ j₁.range) ⊔ (H ⊓ j₂.range)`. -/
theorem IsPushoutSquare.conj_notMem_sup_inf
    {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hp : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (H : Subgroup G) {a : G₁} {b : G₂}
    (ha : ∀ h ∈ H, ∀ y : G₂, j₁ a ≠ h * j₂ y) (hb : b ∉ i₂.range) :
    j₁ a * j₂ b * (j₁ a)⁻¹ ∉ (H ⊓ j₁.range) ⊔ (H ⊓ j₂.range) := by
  let H₀ := i₁.range
  let i₁' : H₀ →* G₁ := H₀.subtype
  let e₀ : G₀ ≃* H₀ := MonoidHom.ofInjective hi₁
  let i₂' : H₀ →* G₂ := i₂.comp (e₀.symm : H₀ →* G₀)
  have hp' : IsPushoutSquare.{u} i₁' i₂' j₁ j₂ := by
    refine hp.of_mulEquiv (e₀ := e₀) (e₁ := MulEquiv.refl G₁) (e₂ := MulEquiv.refl G₂)
      (e := MulEquiv.refl G) ?_ ?_ rfl rfl
    · ext x; rfl
    · ext x; exact (congrArg i₂ (e₀.symm_apply_apply x)).symm
  let φ : ∀ c : Bool, ↥H₀ →* Bool.rec (motive := fun _ ↦ Type u) G₁ G₂ c :=
    Bool.rec (motive := fun c ↦ ↥H₀ →* Bool.rec (motive := fun _ ↦ Type u) G₁ G₂ c) i₁' i₂'
  have hφ : ∀ c : Bool, Function.Injective (φ c) :=
    Bool.rec H₀.subtype_injective (hi₂.comp e₀.symm.injective)
  have hp_pushout := isPushoutSquare_pushoutI.{u} (G := Bool.rec G₁ G₂) φ
  let θ : Monoid.PushoutI φ ≃* G := hp_pushout.mulEquiv hp'
  let H' : Subgroup (Monoid.PushoutI φ) := H.map θ.symm.toMonoidHom
  have hθ_left : θ (Monoid.PushoutI.of (φ := φ) false a) = j₁ a :=
    hp_pushout.mulEquiv_apply_left hp' a
  have ha' : ∀ h' ∈ H', ∀ y : G₂,
      Monoid.PushoutI.of (φ := φ) false a ≠ h' * Monoid.PushoutI.of true y := by
    rintro h' ⟨h, hhH, rfl⟩ y heq
    apply ha h hhH y
    have hθ := congrArg θ heq
    have hθ_right : θ (Monoid.PushoutI.of (φ := φ) true y) = j₂ y :=
      hp_pushout.mulEquiv_apply_right hp' y
    have hθ_h : θ (θ.symm.toMonoidHom h) = h := θ.apply_symm_apply h
    rw [map_mul, hθ_h, hθ_left, hθ_right] at hθ
    exact hθ
  have hb' : b ∉ (φ true).range := fun ⟨x, hx⟩ ↦ hb ⟨e₀.symm x, hx⟩
  have hnot := Monoid.PushoutI.conj_notMem_sup_inf_of_ne hφ H' ha' hb'
  intro hz
  apply hnot
  have hz' : θ.symm (j₁ a * j₂ b * (j₁ a)⁻¹) ∈
      ((H ⊓ j₁.range) ⊔ (H ⊓ j₂.range)).map θ.symm.toMonoidHom :=
    Subgroup.mem_map_of_mem _ hz
  have hj₁ : (θ.symm.toMonoidHom.comp j₁) = Monoid.PushoutI.of (φ := φ) false :=
    MonoidHom.ext (hp_pushout.mulEquiv_symm_apply_left hp')
  have hj₂ : (θ.symm.toMonoidHom.comp j₂) = Monoid.PushoutI.of (φ := φ) true :=
    MonoidHom.ext (hp_pushout.mulEquiv_symm_apply_right hp')
  have hmap₁ := Subgroup.map_inf_eq H j₁.range θ.symm.toMonoidHom θ.symm.injective
  have hmap₂ := Subgroup.map_inf_eq H j₂.range θ.symm.toMonoidHom θ.symm.injective
  rw [Subgroup.map_sup, hmap₁, hmap₂, MonoidHom.map_range, MonoidHom.map_range, hj₁, hj₂] at hz'
  have hsymm_a : θ.symm (j₁ a) = Monoid.PushoutI.of (φ := φ) false a :=
    hp_pushout.mulEquiv_symm_apply_left hp' a
  have hsymm_b : θ.symm (j₂ b) = Monoid.PushoutI.of (φ := φ) true b :=
    hp_pushout.mulEquiv_symm_apply_right hp' b
  rw [map_mul, map_mul, map_inv, hsymm_a, hsymm_b] at hz'
  exact hz'

section Pointwise

open scoped Pointwise

/-- Pointwise-product formulation of `Group.IsPushoutSquare.conj_notMem_sup_inf`: if
`j₁ a ∉ (H : Set G) * (j₂.range : Set G)` and `b ∉ i₂.range`, then
`j₁ a * j₂ b * (j₁ a)⁻¹ ∉ (H ⊓ j₁.range) ⊔ (H ⊓ j₂.range)`. -/
theorem IsPushoutSquare.conj_notMem_sup_inf_of_notMem_mul
    {G₀ : Type*} {G₁ G₂ G : Type u}
    [Group G₀] [Group G₁] [Group G₂] [Group G]
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂} {j₁ : G₁ →* G} {j₂ : G₂ →* G}
    (hp : IsPushoutSquare.{u} i₁ i₂ j₁ j₂)
    (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (H : Subgroup G) {a : G₁} {b : G₂}
    (ha : j₁ a ∉ (H : Set G) * (j₂.range : Set G)) (hb : b ∉ i₂.range) :
    j₁ a * j₂ b * (j₁ a)⁻¹ ∉ (H ⊓ j₁.range) ⊔ (H ⊓ j₂.range) :=
  hp.conj_notMem_sup_inf hi₁ hi₂ H (fun h hh y heq ↦
    ha ⟨h, hh, j₂ y, ⟨y, rfl⟩, heq.symm⟩) hb

end Pointwise

/-- Subgroup specialization of Abramenko's amalgam exclusion lemma: when `G₀, G₁, G₂ ≤ G` form a
universal pushout square `(i₁, i₂, G₁.subtype, G₂.subtype)`, for `a ∈ G₁` and
`b ∈ G₂ \ (G₂.subtype.comp i₂).range`, if `a ≠ h * y` for all `h ∈ H` and `y ∈ G₂`, then
`a * b * a⁻¹ ∉ (H ⊓ G₁) ⊔ (H ⊓ G₂)`. -/
theorem IsPushoutSquare.subgroup_conj_notMem_sup_inf
    {G : Type u} [Group G] {G₀ G₁ G₂ : Subgroup G}
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    (hp : IsPushoutSquare.{u} i₁ i₂ G₁.subtype G₂.subtype)
    (H : Subgroup G) {a b : G} (ha₁ : a ∈ G₁) (hb₂ : b ∈ G₂)
    (ha : ∀ h ∈ H, ∀ y ∈ G₂, a ≠ h * y)
    (hb : b ∉ (G₂.subtype.comp i₂).range) :
    a * b * a⁻¹ ∉ (H ⊓ G₁) ⊔ (H ⊓ G₂) := by
  let N : Subgroup G₀ := i₁.ker
  have hN_le : N ≤ i₂.ker := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx ⊢
    apply G₂.subtype_injective
    have h12 : G₁.subtype (i₁ x) = G₂.subtype (i₂ x) := hp.isCommutingSquare.apply_eq x
    rw [← h12, hx, map_one, map_one]
  let q : G₀ →* G₀ ⧸ N := QuotientGroup.mk' N
  let i₁' : G₀ ⧸ N →* G₁ := QuotientGroup.lift N i₁ le_rfl
  let i₂' : G₀ ⧸ N →* G₂ := QuotientGroup.lift N i₂ hN_le
  have hi₁' : Function.Injective i₁' :=
    (injective_iff_map_eq_one i₁').mpr fun z hz ↦
      QuotientGroup.induction_on z (fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr hx) hz
  have hi₂' : Function.Injective i₂' :=
    (injective_iff_map_eq_one i₂').mpr fun z hz ↦
      QuotientGroup.induction_on z (fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr <| by
        rw [MonoidHom.mem_ker]
        apply G₁.subtype_injective
        have h12 : G₁.subtype (i₁ x) = G₂.subtype (i₂ x) := hp.isCommutingSquare.apply_eq x
        have hx' : i₂ x = 1 := by simpa only [i₂', QuotientGroup.lift_mk'] using hx
        rw [h12, hx', map_one, map_one]) hz
  have hcomm' : i₁'.IsCommutingSquare i₂' G₁.subtype G₂.subtype := by
    rw [MonoidHom.isCommutingSquare_iff_forall]
    intro z
    refine QuotientGroup.induction_on z fun x ↦ ?_
    exact hp.isCommutingSquare.apply_eq x
  have hp' : IsPushoutSquare.{u} i₁' i₂' G₁.subtype G₂.subtype := by
    refine ⟨hcomm', fun {K} _ f₁ f₂ hf' ↦ ?_⟩
    have hf : i₁.IsCommutingSquare i₂ f₁ f₂ := by
      rw [MonoidHom.isCommutingSquare_iff_forall]
      intro x
      exact hf'.apply_eq (q x)
    exact hp.existsUnique f₁ f₂ hf
  have ha' : ∀ h ∈ H, ∀ y : G₂, G₁.subtype ⟨a, ha₁⟩ ≠ h * G₂.subtype y :=
    fun h hh y ↦ ha h hh y.val y.property
  have hb' : (⟨b, hb₂⟩ : G₂) ∉ i₂'.range := by
    rintro ⟨z, hz⟩
    refine QuotientGroup.induction_on z (fun x hx ↦ hb ⟨x, ?_⟩) hz
    have hx' : i₂ x = ⟨b, hb₂⟩ := by simpa only [i₂', QuotientGroup.lift_mk'] using hx
    exact congrArg Subtype.val hx'
  have hres := hp'.conj_notMem_sup_inf hi₁' hi₂' H ha' hb'
  simpa only [Subgroup.coe_subtype, Subgroup.range_subtype] using hres

section Pointwise

open scoped Pointwise

/-- Pointwise-product formulation of `Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf`: when
`G₀, G₁, G₂ ≤ G` form a universal pushout square `(i₁, i₂, G₁.subtype, G₂.subtype)`, for `a ∈ G₁`
and `b ∈ G₂ \ (G₂.subtype.comp i₂).range`, if `a ∉ (H : Set G) * (G₂ : Set G)`, then
`a * b * a⁻¹ ∉ (H ⊓ G₁) ⊔ (H ⊓ G₂)`. -/
theorem IsPushoutSquare.subgroup_conj_notMem_sup_inf_of_notMem_mul
    {G : Type u} [Group G] {G₀ G₁ G₂ : Subgroup G}
    {i₁ : G₀ →* G₁} {i₂ : G₀ →* G₂}
    (hp : IsPushoutSquare.{u} i₁ i₂ G₁.subtype G₂.subtype)
    (H : Subgroup G) {a b : G} (ha₁ : a ∈ G₁) (hb₂ : b ∈ G₂)
    (ha : a ∉ (H : Set G) * (G₂ : Set G))
    (hb : b ∉ (G₂.subtype.comp i₂).range) :
    a * b * a⁻¹ ∉ (H ⊓ G₁) ⊔ (H ⊓ G₂) :=
  hp.subgroup_conj_notMem_sup_inf H ha₁ hb₂ (fun h hh y hy heq ↦
    ha ⟨h, hh, y, hy, heq.symm⟩) hb

end Pointwise

/-- Specialization of `Group.IsPushoutSquare.subgroup_conj_notMem_sup_inf` when `G₀ ≤ G₁` and
`G₀ ≤ G₂` are subgroup inclusions forming a universal pushout square in `G`. -/
theorem IsPushoutSquare.subgroup_conj_notMem_sup_inf_inclusion
    {G : Type u} [Group G] {G₀ G₁ G₂ : Subgroup G}
    (h₀₁ : G₀ ≤ G₁) (h₀₂ : G₀ ≤ G₂)
    (hp : IsPushoutSquare.{u} (Subgroup.inclusion h₀₁) (Subgroup.inclusion h₀₂)
      G₁.subtype G₂.subtype)
    (H : Subgroup G) {a b : G} (ha₁ : a ∈ G₁) (hb₂ : b ∈ G₂)
    (ha : ∀ h ∈ H, ∀ y ∈ G₂, a ≠ h * y) (hb : b ∉ G₀) :
    a * b * a⁻¹ ∉ (H ⊓ G₁) ⊔ (H ⊓ G₂) := by
  refine hp.subgroup_conj_notMem_sup_inf H ha₁ hb₂ ha ?_
  rintro ⟨x, hx⟩
  exact hb (hx ▸ x.property)

end PushoutSquareAmalgam

end Group

namespace Monoid.PushoutI

section KleinBottleWitnesses

/-- The `Bool`-indexed squaring group span
`Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom 2)` realizing the Klein bottle
amalgam $\mathbb{Z} *_{2\mathbb{Z}} \mathbb{Z}$. -/
def kleinBottleSpan : Bool → Multiplicative ℤ →* Multiplicative ℤ :=
  Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom (α := Multiplicative ℤ) 2)

/-- Definitional unfolding of `Monoid.PushoutI.kleinBottleSpan`. -/
lemma kleinBottleSpan_def :
    kleinBottleSpan =
      Bool.rec (powMonoidHom (α := Multiplicative ℤ) 2) (powMonoidHom (α := Multiplicative ℤ) 2) :=
  by rfl

/-- Evaluation of `Monoid.PushoutI.kleinBottleSpan` at any `c : Bool` equals `powMonoidHom 2`. -/
@[simp, grind =]
theorem kleinBottleSpan_apply (c : Bool) :
    kleinBottleSpan c = powMonoidHom (α := Multiplicative ℤ) 2 := by
  cases c <;> rfl

private lemma injective_powTwo_int :
    Function.Injective (powMonoidHom (α := Multiplicative ℤ) 2) := by
  intro x y hxy
  have h : 2 * Multiplicative.toAdd x = 2 * Multiplicative.toAdd y := by
    simpa only [powMonoidHom_apply, sq, toAdd_mul, two_mul] using
      congrArg Multiplicative.toAdd hxy
  exact Multiplicative.toAdd.injective (by omega)

private lemma injective_kleinBottleSpan :
    ∀ c : Bool, Function.Injective (kleinBottleSpan c) := by
  intro c
  rw [kleinBottleSpan_apply]
  exact injective_powTwo_int

private lemma ofAdd_one_notMem_range_powTwo :
    Multiplicative.ofAdd (1 : ℤ) ∉ (powMonoidHom (α := Multiplicative ℤ) 2).range := by
  rintro ⟨x, hx⟩
  have h : 2 * Multiplicative.toAdd x = 1 := by
    simpa only [powMonoidHom_apply, sq, toAdd_mul, two_mul, toAdd_ofAdd] using
      congrArg Multiplicative.toAdd hx
  omega

private lemma ofAdd_three_notMem_range_powTwo :
    Multiplicative.ofAdd (3 : ℤ) ∉ (powMonoidHom (α := Multiplicative ℤ) 2).range := by
  rintro ⟨x, hx⟩
  have h : 2 * Multiplicative.toAdd x = 3 := by
    simpa only [powMonoidHom_apply, sq, toAdd_mul, two_mul, toAdd_ofAdd] using
      congrArg Multiplicative.toAdd hx
  omega

private lemma kleinBottle_notMem_of_le_range_true
    {H : Subgroup (PushoutI kleinBottleSpan)} (hH : H ≤ (of (φ := kleinBottleSpan) true).range) :
    ∀ h ∈ H, ∀ y : Multiplicative ℤ,
      of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) ≠ h * of true y := by
  intro h hh y heq
  have htrue : h * of (φ := kleinBottleSpan) true y ∈ (of (φ := kleinBottleSpan) true).range :=
    (of (φ := kleinBottleSpan) true).range.mul_mem (hH hh) ⟨y, rfl⟩
  have hmem : of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) ∈
      (of (φ := kleinBottleSpan) false).range ⊓ (of (φ := kleinBottleSpan) true).range :=
    ⟨⟨Multiplicative.ofAdd 1, rfl⟩, heq ▸ htrue⟩
  rw [inf_of_range_eq_base_range injective_kleinBottleSpan Bool.false_ne_true,
    ← of_comp_eq_base (φ := kleinBottleSpan) false] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hu' : kleinBottleSpan false u = Multiplicative.ofAdd 1 :=
    of_injective injective_kleinBottleSpan false hu
  rw [kleinBottleSpan_apply] at hu'
  exact ofAdd_one_notMem_range_powTwo ⟨u, hu'⟩

/-- Positive non-vacuity witness on the Klein bottle amalgam `kleinBottleSpan` with nontrivial
subgroup `H = (of true).range`: `of false (ofAdd 1) * of true (ofAdd 1) * (of false (ofAdd 1))⁻¹`
does not lie in `((of true).range ⊓ (of false).range) ⊔ ((of true).range ⊓ (of true).range)`. -/
theorem kleinBottle_conj_notMem_sup_inf :
    of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) *
        of (φ := kleinBottleSpan) true (Multiplicative.ofAdd 1) *
        (of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1))⁻¹ ∉
      ((of (φ := kleinBottleSpan) true).range ⊓ (of (φ := kleinBottleSpan) false).range) ⊔
        ((of (φ := kleinBottleSpan) true).range ⊓ (of (φ := kleinBottleSpan) true).range) :=
  conj_notMem_sup_inf_of_ne injective_kleinBottleSpan (of (φ := kleinBottleSpan) true).range
    (kleinBottle_notMem_of_le_range_true le_rfl)
    (by rw [kleinBottleSpan_apply]; exact ofAdd_one_notMem_range_powTwo)

/-- Positive witness on the Klein bottle amalgam `kleinBottleSpan` with `H = ⊥` and
`a = b = Multiplicative.ofAdd 1`: `of false (ofAdd 1) * of true (ofAdd 1) * (of false (ofAdd 1))⁻¹`
does not lie in `((⊥ : Subgroup (PushoutI kleinBottleSpan)) ⊓ (of false).range) ⊔
(⊥ ⊓ (of true).range)`. -/
theorem kleinBottle_conj_notMem_sup_inf_bot :
    of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) *
        of (φ := kleinBottleSpan) true (Multiplicative.ofAdd 1) *
        (of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1))⁻¹ ∉
      ((⊥ : Subgroup (PushoutI kleinBottleSpan)) ⊓ (of (φ := kleinBottleSpan) false).range) ⊔
        ((⊥ : Subgroup (PushoutI kleinBottleSpan)) ⊓ (of (φ := kleinBottleSpan) true).range) :=
  conj_notMem_sup_inf_of_ne injective_kleinBottleSpan ⊥
    (kleinBottle_notMem_of_le_range_true bot_le)
    (by rw [kleinBottleSpan_apply]; exact ofAdd_one_notMem_range_powTwo)

section Pointwise

open scoped Pointwise

/-- Hypothesis-sharpness witness for `b ∉ (φ true).range`: on the Klein bottle amalgam
`kleinBottleSpan` with `H = (of true).range`, `a = Multiplicative.ofAdd 1`, and
`b = Multiplicative.ofAdd 2`, all other hypotheses of `Monoid.PushoutI.conj_notMem_sup_inf` hold
while `b ∈ (kleinBottleSpan true).range` and the conjugate
`of false a * of true b * (of false a)⁻¹` belongs to
`(H ⊓ (of false).range) ⊔ (H ⊓ (of true).range)`. -/
theorem kleinBottle_conj_mem_sup_inf_of_mem_range :
    (∀ c, Function.Injective (kleinBottleSpan c)) ∧
      ((of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) : PushoutI kleinBottleSpan) ∉
        (((of (φ := kleinBottleSpan) true).range : Subgroup (PushoutI kleinBottleSpan)) :
          Set (PushoutI kleinBottleSpan)) *
        (((of (φ := kleinBottleSpan) true).range : Subgroup (PushoutI kleinBottleSpan)) :
          Set (PushoutI kleinBottleSpan))) ∧
      Multiplicative.ofAdd 2 ∈ (kleinBottleSpan true).range ∧
      of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) *
          of (φ := kleinBottleSpan) true (Multiplicative.ofAdd 2) *
          (of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1))⁻¹ ∈
        ((of (φ := kleinBottleSpan) true).range ⊓ (of (φ := kleinBottleSpan) false).range) ⊔
          ((of (φ := kleinBottleSpan) true).range ⊓ (of (φ := kleinBottleSpan) true).range) := by
  let a : Multiplicative ℤ := Multiplicative.ofAdd 1
  let b : Multiplicative ℤ := Multiplicative.ofAdd 2
  have ha : (of (φ := kleinBottleSpan) false a : PushoutI kleinBottleSpan) ∉
      (((of (φ := kleinBottleSpan) true).range : Subgroup (PushoutI kleinBottleSpan)) :
        Set (PushoutI kleinBottleSpan)) *
      (((of (φ := kleinBottleSpan) true).range : Subgroup (PushoutI kleinBottleSpan)) :
        Set (PushoutI kleinBottleSpan)) := by
    rintro ⟨h, hh, _, ⟨y, rfl⟩, heq⟩
    exact kleinBottle_notMem_of_le_range_true le_rfl h hh y heq.symm
  have hb_eq : kleinBottleSpan true a = b := by
    rw [kleinBottleSpan_apply, powMonoidHom_apply, sq, ← ofAdd_add]
    rfl
  have hb_false : kleinBottleSpan false a = b := by
    rw [kleinBottleSpan_apply, powMonoidHom_apply, sq, ← ofAdd_add]
    rfl
  have hbase : of (φ := kleinBottleSpan) true b = of (φ := kleinBottleSpan) false b := by
    calc of (φ := kleinBottleSpan) true b
        = of (φ := kleinBottleSpan) true (kleinBottleSpan true a) := by rw [hb_eq]
      _ = base kleinBottleSpan a := of_apply_eq_base kleinBottleSpan true a
      _ = of (φ := kleinBottleSpan) false (kleinBottleSpan false a) :=
          (of_apply_eq_base kleinBottleSpan false a).symm
      _ = of (φ := kleinBottleSpan) false b := by rw [hb_false]
  have hconj : of (φ := kleinBottleSpan) false a *
      of (φ := kleinBottleSpan) true b * (of (φ := kleinBottleSpan) false a)⁻¹ =
      of (φ := kleinBottleSpan) true b := by
    calc of (φ := kleinBottleSpan) false a *
            of (φ := kleinBottleSpan) true b * (of (φ := kleinBottleSpan) false a)⁻¹
        = of (φ := kleinBottleSpan) false a *
            of (φ := kleinBottleSpan) false b * (of (φ := kleinBottleSpan) false a)⁻¹ := by
          rw [hbase]
      _ = of (φ := kleinBottleSpan) false (a * b * a⁻¹) := by
          rw [← map_mul, ← map_inv, ← map_mul]
      _ = of (φ := kleinBottleSpan) false b := by rw [mul_comm a b, mul_inv_cancel_right]
      _ = of (φ := kleinBottleSpan) true b := hbase.symm
  refine ⟨injective_kleinBottleSpan, ha, ⟨a, hb_eq⟩, Subgroup.mem_sup_right ⟨?_, ?_⟩⟩
  · rw [hconj]; exact ⟨b, rfl⟩
  · rw [hconj]; exact ⟨b, rfl⟩

/-- Hypothesis-sharpness witness for `of false a ∉ (H : Set _) * (of true).range`: on the Klein
bottle amalgam `kleinBottleSpan` with `H = (of false).range ⊔ Subgroup.zpowers (of true (ofAdd 3))`,
`a = Multiplicative.ofAdd 1`, and `b = Multiplicative.ofAdd 3`, all other hypotheses of
`Monoid.PushoutI.conj_notMem_sup_inf` hold while `of false a ∈ (H : Set _) * (of true).range` and
the conjugate `of false a * of true b * (of false a)⁻¹` belongs to
`(H ⊓ (of false).range) ⊔ (H ⊓ (of true).range)`. -/
theorem kleinBottle_conj_mem_sup_inf_of_mem_mul :
    let H : Subgroup (PushoutI kleinBottleSpan) :=
      (of (φ := kleinBottleSpan) false).range ⊔
        Subgroup.zpowers (of (φ := kleinBottleSpan) true (Multiplicative.ofAdd 3))
    (∀ c, Function.Injective (kleinBottleSpan c)) ∧
      ((of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) : PushoutI kleinBottleSpan) ∈
        (H : Set (PushoutI kleinBottleSpan)) *
          (((of (φ := kleinBottleSpan) true).range : Subgroup (PushoutI kleinBottleSpan)) :
            Set (PushoutI kleinBottleSpan))) ∧
      Multiplicative.ofAdd 3 ∉ (kleinBottleSpan true).range ∧
      of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1) *
          of (φ := kleinBottleSpan) true (Multiplicative.ofAdd 3) *
          (of (φ := kleinBottleSpan) false (Multiplicative.ofAdd 1))⁻¹ ∈
        (H ⊓ (of (φ := kleinBottleSpan) false).range) ⊔
          (H ⊓ (of (φ := kleinBottleSpan) true).range) := by
  dsimp only
  let a : Multiplicative ℤ := Multiplicative.ofAdd 1
  let b : Multiplicative ℤ := Multiplicative.ofAdd 3
  let H : Subgroup (PushoutI kleinBottleSpan) :=
    (of (φ := kleinBottleSpan) false).range ⊔
      Subgroup.zpowers (of (φ := kleinBottleSpan) true b)
  let R : Subgroup (PushoutI kleinBottleSpan) := (of (φ := kleinBottleSpan) true).range
  have ha_mem : (of (φ := kleinBottleSpan) false a : PushoutI kleinBottleSpan) ∈
      (H : Set (PushoutI kleinBottleSpan)) * (R : Set (PushoutI kleinBottleSpan)) :=
    ⟨of (φ := kleinBottleSpan) false a, Subgroup.mem_sup_left ⟨a, rfl⟩,
      1, R.one_mem, mul_one _⟩
  have ha_inf : of (φ := kleinBottleSpan) false a ∈
      H ⊓ (of (φ := kleinBottleSpan) false).range :=
    ⟨Subgroup.mem_sup_left ⟨a, rfl⟩, ⟨a, rfl⟩⟩
  have hb_inf : of (φ := kleinBottleSpan) true b ∈
      H ⊓ (of (φ := kleinBottleSpan) true).range :=
    ⟨Subgroup.mem_sup_right (Subgroup.mem_zpowers _), ⟨b, rfl⟩⟩
  refine ⟨injective_kleinBottleSpan, ha_mem,
    by rw [kleinBottleSpan_apply]; exact ofAdd_three_notMem_range_powTwo,
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left ha_inf)
      (Subgroup.mem_sup_right hb_inf)) (Subgroup.inv_mem _ (Subgroup.mem_sup_left ha_inf))⟩

end Pointwise

end KleinBottleWitnesses

end Monoid.PushoutI
