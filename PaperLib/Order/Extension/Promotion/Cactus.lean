module

public import PaperLib.Order.Extension.LinearExtensionShuffle
public import PaperLib.Order.Extension.Promotion.Basic
public import PaperLib.Order.PartialOrder.SeriesParallel.Basic

import Mathlib.Tactic.FinCases

/-!
# Ordinal-Sum Splitting, Disjoint-Union Equivariance, and LE-Cactus Posets
This module develops bundled linear extensions, Bender–Knuth involutions, promotion, and prefix and
interval evacuation under ordinal sums and disjoint unions, culminating in LE-cactus posets and
Chiang–Hoang–Kendall–Lynch–Nguyen–Przybocki–Xia's disjoint-union closure theorem:
1. **Ordinal-sum linear extension splitting (`P ⊕ₗ Q`)**: exact label separation at `Nat.card P`,
   `PaperLib.Order.LinearExtension.lexSumEquiv` (`lexSumFst`, `lexSumSnd`), decoupling of
   `benderKnuth` across `Nat.card P`, and exact `promotion` and `evacuation` formulas on both
   summands.
2. **Disjoint-union component words and fiber projections (`Σ a, D a` and `P ⊕ Q`)**: component
   words (`PaperLib.Order.LinearExtension.compWord`), adjacent-transposition equivariance under
   `benderKnuth`, injectivity of `compWord` on disjoint unions of chains, left-summand label sets
   (`PaperLib.Order.LinearExtension.inlLabelSet`) and fiber projections (`sumFst`, `sumSnd`), joint
   determination of `LinearExtension (P ⊕ Q)`, and exact action formulas for `benderKnuth`,
   `promotion`, `evacuation`, and `intervalEvacuation` on `sumFst`.
3. **LE-cactus posets (`PaperLib.Order.IsLECactus`)**: cactus commutation characterization,
   order-isomorphism invariance, validity for `Nat.card P ≤ 3`, chains, and discrete antichains
   (`PaperLib.Order.AntichainPoset`), explicit refutation on the four-element fence
   `PaperLib.Order.NPoset` (`PaperLib.Order.not_isLECactus_nPoset`), and closure under binary and
   finite indexed disjoint unions (`PaperLib.Order.IsLECactus.sum`,
   `PaperLib.Order.IsLECactus.sigma`).

## Main definitions

- `PaperLib.Order.LinearExtension.lexSumFst`, `PaperLib.Order.LinearExtension.lexSumSnd`,
  `PaperLib.Order.LinearExtension.lexSumEquiv`: ordinal-sum splitting of linear extensions of
  `P ⊕ₗ Q`.
- `PaperLib.Order.LinearExtension.compWord`: component word of a linear extension of `Σ a, D a`.
- `PaperLib.Order.LinearExtension.inlLabelSet`, `PaperLib.Order.LinearExtension.sumFst`,
  `PaperLib.Order.LinearExtension.sumSnd`: left-summand label set and fiber restrictions on
  `P ⊕ Q`.
- `PaperLib.Order.IsLECactus`: finite posets satisfying the cactus relation
  `(t_i q_{j,k}) ^ 2 = 1`.

## Main results

- `PaperLib.Order.LinearExtension.benderKnuth_card_eq_self`,
  `PaperLib.Order.LinearExtension.lexSumFst_benderKnuth_of_lt`,
  `PaperLib.Order.LinearExtension.lexSumSnd_benderKnuth_of_gt`,
  `PaperLib.Order.LinearExtension.lexSumFst_promotion_of_le`,
  `PaperLib.Order.LinearExtension.lexSumFst_promotion_of_gt`,
  `PaperLib.Order.LinearExtension.lexSumFst_evacuation_of_lt`,
  `PaperLib.Order.LinearExtension.lexSumFst_evacuation_of_ge`,
  `PaperLib.Order.LinearExtension.lexSumSnd_promotion_of_le`,
  `PaperLib.Order.LinearExtension.lexSumSnd_promotion_of_gt`,
  `PaperLib.Order.LinearExtension.lexSumSnd_evacuation_of_le`,
  `PaperLib.Order.LinearExtension.lexSumSnd_evacuation_of_gt`
- `PaperLib.Order.LinearExtension.compWord_benderKnuth`,
  `PaperLib.Order.LinearExtension.compWord_injective`,
  `PaperLib.Order.LinearExtension.eq_of_inlLabelSet_eq_of_sumFst_eq_of_sumSnd_eq`,
  `PaperLib.Order.LinearExtension.sumFst_benderKnuth`,
  `PaperLib.Order.LinearExtension.sumFst_promotion`,
  `PaperLib.Order.LinearExtension.sumFst_evacuation`,
  `PaperLib.Order.LinearExtension.sumFst_intervalEvacuation`
- `PaperLib.Order.isLECactus_iff_commute`, `PaperLib.Order.OrderIso.isLECactus_iff`,
  `PaperLib.Order.isLECactus_of_card_le_three`, `PaperLib.Order.isLECactus_of_linearOrder`,
  `PaperLib.Order.isLECactus_antichainPoset`, `PaperLib.Order.not_isLECactus_nPoset`,
  `PaperLib.Order.IsLECactus.sum`, `PaperLib.Order.IsLECactus.sigma`

## References

- J. H.-H. Chiang, A. T. N. Hoang, M. Kendall, R. Lynch, S. Nguyen, B. Przybocki, and J. Xia,
  *Bender–Knuth involutions on linear extensions of posets*, Discrete Math. 347 (2024), no. 9,
  114068. DOI: `10.1016/j.disc.2024.114068`.
- R. P. Stanley, *Promotion and Evacuation*, Electron. J. Combin. 16 (2009), no. 2.
  DOI: `10.37236/75`.
- A. Henriques and J. Kamnitzer, *Crystals and coboundary categories*, Duke Math. J. 132 (2006),
  no. 2. DOI: `10.1215/s0012-7094-06-13221-0`.
* Son Nguyen, *The Cactus Group Property for Ordinal Sums of Disjoint Unions of Chains*,
  arXiv:2308.07240 (2023) (CC BY 4.0). -/

public section

namespace PaperLib.Order

/-- `PaperLib.Order.AntichainPoset α` inherits `Finite` from `α`. -/
instance AntichainPoset.instFinite {α : Type*} [Finite α] :
    Finite (PaperLib.Order.AntichainPoset α) :=
  Finite.of_equiv α (PaperLib.Order.AntichainPoset.equiv α).symm

namespace LinearExtension

/-! ### 1. Ordinal-Sum Linear Extension Splitting (`P ⊕ₗ Q`) -/

section OrdinalSum

/-- Cardinality of the ordinal sum `P ⊕ₗ Q`. -/
lemma natCard_lexSum {P Q : Type*} [Finite P] [Finite Q] :
    Nat.card (P ⊕ₗ Q) = Nat.card P + Nat.card Q :=
  (Nat.card_congr toLex.symm).trans Nat.card_sum

/-- Every left-summand label is strictly below every right-summand label in `P ⊕ₗ Q`. -/
lemma label_toLex_inl_lt_inr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (f : LinearExtension (P ⊕ₗ Q)) (p : P) (q : Q) :
    f.label (toLex (Sum.inl p)) < f.label (toLex (Sum.inr q)) :=
  f.label_lt_label_of_lt (lt_of_le_of_ne (Sum.Lex.sep p q) (by simp))

section FinitePosets

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]

/-- Every element `p : P` has $1$-indexed label `≤ Nat.card P` in any linear extension of
`P ⊕ₗ Q`. -/
theorem label_toLex_inl_le (f : LinearExtension (P ⊕ₗ Q)) (p : P) :
    f.label (toLex (Sum.inl p)) ≤ Nat.card P := by
  by_contra! hgt
  let _ : Fintype Q := Fintype.ofFinite Q
  have hbound := f.label_le_card (toLex (Sum.inl p)); rw [natCard_lexSum] at hbound
  let injQ : Q → Fin (Nat.card Q - 1) := fun q ↦
    have := label_toLex_inl_lt_inr f p q
    have hle := f.label_le_card (toLex (Sum.inr q))
    ⟨f.label (toLex (Sum.inr q)) - (Nat.card P + 2), by rw [natCard_lexSum] at hle; omega⟩
  have hinj : Function.Injective injQ := fun q₁ q₂ heq ↦ by
    have := label_toLex_inl_lt_inr f p q₁; have := label_toLex_inl_lt_inr f p q₂
    have hval := congr_arg Fin.val heq; dsimp only [injQ] at hval
    exact Sum.inr.inj (toLex.injective (f.label_injective (by omega)))
  have hcard := Fintype.card_le_of_injective injQ hinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard; omega

omit [Finite Q] in
/-- Every element `q : Q` has $1$-indexed label strictly greater than `Nat.card P` in any linear
extension of `P ⊕ₗ Q`. -/
theorem lt_label_toLex_inr (f : LinearExtension (P ⊕ₗ Q)) (q : Q) :
    Nat.card P < f.label (toLex (Sum.inr q)) := by
  rcases eq_zero_or_pos (Nat.card P) with h0 | hpos
  · rw [h0]; exact f.label_pos _
  · by_contra! hle
    let _ : Fintype P := Fintype.ofFinite P
    let injP : P → Fin (Nat.card P - 1) := fun p ↦
      have := f.one_le_label (toLex (Sum.inl p)); have := label_toLex_inl_lt_inr f p q
      ⟨f.label (toLex (Sum.inl p)) - 1, by omega⟩
    have hinj : Function.Injective injP := fun p₁ p₂ heq ↦ by
      have := f.one_le_label (toLex (Sum.inl p₁)); have := f.one_le_label (toLex (Sum.inl p₂))
      have hval := congr_arg Fin.val heq; dsimp only [injP] at hval
      exact Sum.inl.inj (toLex.injective (f.label_injective (by omega)))
    have hcard := Fintype.card_le_of_injective injP hinj
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hcard; omega

/-- `p ↦ f.label (toLex (Sum.inl p))` maps `P` bijectively onto `Set.Icc 1 (Nat.card P)`. -/
lemma bijOn_lexSumFst_label (f : LinearExtension (P ⊕ₗ Q)) :
    Set.BijOn (fun p : P ↦ f.label (toLex (Sum.inl p))) Set.univ (Set.Icc 1 (Nat.card P)) := by
  refine ⟨fun p _ ↦ ⟨f.one_le_label _, label_toLex_inl_le f p⟩,
    fun _ _ _ _ h ↦ Sum.inl.inj (toLex.injective (f.label_injective h)), ?_⟩
  rintro k ⟨hk1, hkp⟩
  obtain ⟨x, -, hkx⟩ := f.bijOn_label.surjOn ⟨hk1, by rw [natCard_lexSum]; omega⟩
  obtain ⟨p | q, rfl⟩ := toLex.surjective x
  · exact ⟨p, Set.mem_univ p, hkx⟩
  · have := lt_label_toLex_inr f q; omega

/-- Restriction of a linear extension `f : LinearExtension (P ⊕ₗ Q)` to its left summand `P`. -/
noncomputable def lexSumFst (f : LinearExtension (P ⊕ₗ Q)) : LinearExtension P :=
  ofLabeling (fun p ↦ f.label (toLex (Sum.inl p))) (bijOn_lexSumFst_label f)
    (fun _ _ hlt ↦ f.label_lt_label_of_lt (Sum.Lex.inl_lt_inl_iff.mpr hlt))

@[simp, grind =] lemma label_lexSumFst (f : LinearExtension (P ⊕ₗ Q)) (p : P) :
    f.lexSumFst.label p = f.label (toLex (Sum.inl p)) := label_ofLabeling _ _ _ p

lemma toEquiv_lexSum_lt (f : LinearExtension (P ⊕ₗ Q)) (u : Fin (Nat.card P)) :
    f.toEquiv ⟨u.val, by rw [natCard_lexSum]; omega⟩ = toLex (Sum.inl (f.lexSumFst.toEquiv u)) :=
  f.label_injective (by rw [label_toEquiv, ← label_lexSumFst, label_toEquiv])

/-- `q ↦ f.label (toLex (Sum.inr q)) - Nat.card P` maps `Q` bijectively onto
`Set.Icc 1 (Nat.card Q)`. -/
lemma bijOn_lexSumSnd_label (f : LinearExtension (P ⊕ₗ Q)) :
    Set.BijOn (fun q : Q ↦ f.label (toLex (Sum.inr q)) - Nat.card P)
      Set.univ (Set.Icc 1 (Nat.card Q)) := by
  refine ⟨fun q _ ↦ ?_, fun q₁ _ q₂ _ h ↦ ?_, ?_⟩
  · have h1 := lt_label_toLex_inr f q
    have h2 := f.label_le_card (toLex (Sum.inr q)); rw [natCard_lexSum] at h2
    dsimp only; exact ⟨by omega, by omega⟩
  · have := lt_label_toLex_inr f q₁; have := lt_label_toLex_inr f q₂; dsimp only at h
    exact Sum.inr.inj (toLex.injective (f.label_injective (by omega)))
  · rintro k ⟨hk1, hkq⟩
    have hmem : k + Nat.card P ∈ Set.Icc 1 (Nat.card (P ⊕ₗ Q)) :=
      ⟨by omega, by rw [natCard_lexSum]; omega⟩
    obtain ⟨x, -, hkx⟩ := f.bijOn_label.surjOn hmem
    obtain ⟨p | q, rfl⟩ := toLex.surjective x
    · have := label_toLex_inl_le f p; omega
    · exact ⟨q, Set.mem_univ q, by dsimp only; omega⟩

/-- Restriction of a linear extension `f : LinearExtension (P ⊕ₗ Q)` to its right summand `Q`. -/
noncomputable def lexSumSnd (f : LinearExtension (P ⊕ₗ Q)) : LinearExtension Q :=
  ofLabeling (fun q ↦ f.label (toLex (Sum.inr q)) - Nat.card P) (bijOn_lexSumSnd_label f)
    (fun q₁ q₂ hlt ↦ by
      have := lt_label_toLex_inr f q₁; have := lt_label_toLex_inr f q₂
      have := f.label_lt_label_of_lt (P := P ⊕ₗ Q) (Sum.Lex.inr_lt_inr_iff.mpr hlt)
      omega)

@[simp, grind =] lemma label_lexSumSnd (f : LinearExtension (P ⊕ₗ Q)) (q : Q) :
    f.lexSumSnd.label q = f.label (toLex (Sum.inr q)) - Nat.card P := label_ofLabeling _ _ _ q

lemma label_toLex_inr_eq (f : LinearExtension (P ⊕ₗ Q)) (q : Q) :
    f.label (toLex (Sum.inr q)) = f.lexSumSnd.label q + Nat.card P := by
  have := lt_label_toLex_inr f q; rw [label_lexSumSnd]; omega

lemma toEquiv_lexSum_add (f : LinearExtension (P ⊕ₗ Q)) (v : Fin (Nat.card Q)) :
    f.toEquiv ⟨Nat.card P + v.val, by rw [natCard_lexSum]; omega⟩ =
      toLex (Sum.inr (f.lexSumSnd.toEquiv v)) :=
  f.label_injective (by rw [label_toEquiv, label_toLex_inr_eq, label_toEquiv]; dsimp only; omega)

/-- Concatenation of linear extensions of `P` and `Q` into a linear extension of `P ⊕ₗ Q`. -/
noncomputable def lexSumCombine (fg : LinearExtension P × LinearExtension Q) :
    LinearExtension (P ⊕ₗ Q) :=
  let gFun : P ⊕ₗ Q → ℕ := fun x ↦
    match ofLex x with
    | Sum.inl p => fg.1.label p
    | Sum.inr q => fg.2.label q + Nat.card P
  have hbij : Set.BijOn gFun Set.univ (Set.Icc 1 (Nat.card (P ⊕ₗ Q))) := by
    refine ⟨fun x _ ↦ ?_, fun x₁ _ x₂ _ h ↦ ?_, ?_⟩
    · obtain ⟨p | q, rfl⟩ := toLex.surjective x
      · obtain ⟨h1, h2⟩ := fg.1.label_bounds p
        dsimp only [gFun, ofLex_toLex]; exact ⟨h1, by rw [natCard_lexSum]; omega⟩
      · obtain ⟨h1, h2⟩ := fg.2.label_bounds q
        dsimp only [gFun, ofLex_toLex]; exact ⟨by omega, by rw [natCard_lexSum]; omega⟩
    · obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective x₁ <;>
        obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective x₂
      · exact congr_arg (toLex ∘ Sum.inl) (fg.1.label_injective h)
      · have := fg.1.label_le_card p₁; have := fg.2.one_le_label q₂
        dsimp only [gFun, ofLex_toLex] at h; omega
      · have := fg.2.one_le_label q₁; have := fg.1.label_le_card p₂
        dsimp only [gFun, ofLex_toLex] at h; omega
      · dsimp only [gFun, ofLex_toLex] at h
        exact congr_arg (toLex ∘ Sum.inr) (fg.2.label_injective (by omega))
    · rintro k ⟨hk1, hk2⟩
      rw [natCard_lexSum] at hk2
      rcases le_or_gt k (Nat.card P) with hle | hgt
      · obtain ⟨p, -, hp⟩ := fg.1.bijOn_label.surjOn ⟨hk1, hle⟩
        exact ⟨toLex (Sum.inl p), Set.mem_univ _, hp⟩
      · have hmem : k - Nat.card P ∈ Set.Icc 1 (Nat.card Q) := ⟨by omega, by omega⟩
        obtain ⟨q, -, hq⟩ := fg.2.bijOn_label.surjOn hmem
        exact ⟨toLex (Sum.inr q), Set.mem_univ _, by dsimp only [gFun, ofLex_toLex]; omega⟩
  ofLabeling gFun hbij fun x₁ x₂ hlt ↦ by
    obtain ⟨p₁ | q₁, rfl⟩ := toLex.surjective x₁ <;>
      obtain ⟨p₂ | q₂, rfl⟩ := toLex.surjective x₂
    · exact fg.1.label_lt_label_of_lt (Sum.Lex.inl_lt_inl_iff.mp hlt)
    · have := fg.1.label_le_card p₁; have := fg.2.one_le_label q₂
      dsimp only [gFun, ofLex_toLex]; omega
    · exact (Sum.lex_inr_inl hlt.le).elim
    · have := fg.2.label_lt_label_of_lt (Sum.Lex.inr_lt_inr_iff.mp hlt)
      dsimp only [gFun, ofLex_toLex]; omega

private lemma label_lexSumCombine_inl (fg : LinearExtension P × LinearExtension Q) (p : P) :
    (lexSumCombine fg).label (toLex (Sum.inl p)) = fg.1.label p := by
  dsimp only [lexSumCombine]; exact label_ofLabeling _ _ _ _

private lemma label_lexSumCombine_inr (fg : LinearExtension P × LinearExtension Q) (q : Q) :
    (lexSumCombine fg).label (toLex (Sum.inr q)) = fg.2.label q + Nat.card P := by
  dsimp only [lexSumCombine]; exact label_ofLabeling _ _ _ _

/-- Canonical equivalence splitting linear extensions of `P ⊕ₗ Q` into pairs of linear extensions
of `P` and `Q`. -/
@[expose] noncomputable def lexSumEquiv :
    LinearExtension (P ⊕ₗ Q) ≃ LinearExtension P × LinearExtension Q where
  toFun f := (f.lexSumFst, f.lexSumSnd)
  invFun := lexSumCombine
  left_inv f := ext_label fun x ↦ by
    obtain ⟨p | q, rfl⟩ := toLex.surjective x
    · rw [label_lexSumCombine_inl, label_lexSumFst]
    · rw [label_lexSumCombine_inr, ← label_toLex_inr_eq]
  right_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
    (ext_label fun p ↦ by rw [label_lexSumFst, label_lexSumCombine_inl])
    (ext_label fun q ↦ by rw [label_lexSumSnd, label_lexSumCombine_inr, Nat.add_sub_cancel])

lemma lexSumEquiv_def (f : LinearExtension (P ⊕ₗ Q)) :
    lexSumEquiv f = (f.lexSumFst, f.lexSumSnd) := rfl
@[simp, grind =] lemma fst_lexSumEquiv (f : LinearExtension (P ⊕ₗ Q)) :
    (lexSumEquiv f).1 = f.lexSumFst := rfl
@[simp, grind =] lemma snd_lexSumEquiv (f : LinearExtension (P ⊕ₗ Q)) :
    (lexSumEquiv f).2 = f.lexSumSnd := rfl
@[simp, grind =] lemma lexSumFst_lexSumEquiv_symm (fg : LinearExtension P × LinearExtension Q) :
    (lexSumEquiv.symm fg).lexSumFst = fg.1 := congr_arg Prod.fst (lexSumEquiv.apply_symm_apply fg)
@[simp, grind =] lemma lexSumSnd_lexSumEquiv_symm (fg : LinearExtension P × LinearExtension Q) :
    (lexSumEquiv.symm fg).lexSumSnd = fg.2 := congr_arg Prod.snd (lexSumEquiv.apply_symm_apply fg)
@[simp, grind =] lemma label_lexSumEquiv_symm_inl (fg : LinearExtension P × LinearExtension Q)
    (p : P) : (lexSumEquiv.symm fg).label (toLex (Sum.inl p)) = fg.1.label p :=
  label_lexSumCombine_inl fg p
@[simp, grind =] lemma label_lexSumEquiv_symm_inr (fg : LinearExtension P × LinearExtension Q)
    (q : Q) : (lexSumEquiv.symm fg).label (toLex (Sum.inr q)) = fg.2.label q + Nat.card P :=
  label_lexSumCombine_inr fg q

/-- At the cut boundary `i = Nat.card P`, `benderKnuth (Nat.card P)` acts as the identity on
`LinearExtension (P ⊕ₗ Q)`. -/
@[simp] theorem benderKnuth_card_eq_self (f : LinearExtension (P ⊕ₗ Q)) :
    benderKnuth (Nat.card P) f = f := by
  by_cases hp0 : Nat.card P = 0
  · rw [hp0]; simp
  · by_cases hq0 : Nat.card Q = 0
    · exact congr_arg (fun σ : Equiv.Perm _ ↦ σ f)
        (benderKnuth_of_card_le (by rw [natCard_lexSum, hq0]; omega))
    · have hi_tot : Nat.card P < Nat.card (P ⊕ₗ Q) := by rw [natCard_lexSum]; omega
      have hu0 := toEquiv_lexSum_lt f ⟨Nat.card P - 1, by omega⟩
      have hu1 := toEquiv_lexSum_add f ⟨0, by omega⟩
      dsimp only at hu0 hu1; simp only [add_zero] at hu1
      exact benderKnuth_apply_of_comparable (by omega) hi_tot f
        (by rw [hu0, hu1]; exact Sum.Lex.sep _ _)

/-- For `i < Nat.card P`, `benderKnuth i` acts on `lexSumFst` as `benderKnuth i`. -/
theorem lexSumFst_benderKnuth_of_lt {i : ℕ} (hi : i < Nat.card P)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (benderKnuth i f).lexSumFst = benderKnuth i f.lexSumFst := by
  rcases eq_zero_or_pos i with rfl | hi1
  · simp
  · have hi_tot : i < Nat.card (P ⊕ₗ Q) := by rw [natCard_lexSum]; omega
    have hu0 := toEquiv_lexSum_lt f ⟨i - 1, by omega⟩
    have hu1 := toEquiv_lexSum_lt f ⟨i, hi⟩
    dsimp only at hu0 hu1
    by_cases hcomp : f.lexSumFst.toEquiv ⟨i - 1, by omega⟩ ≤ f.lexSumFst.toEquiv ⟨i, hi⟩
    · rw [benderKnuth_apply_of_comparable hi1 hi_tot f
          (by rw [hu0, hu1]; exact Sum.Lex.inl_le_inl_iff.mpr hcomp),
        benderKnuth_apply_of_comparable hi1 hi f.lexSumFst hcomp]
    · have hinc_tot : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi_tot⟩) := by
        rw [hu0, hu1]; exact fun h ↦ hcomp (Sum.Lex.inl_le_inl_iff.mp h)
      obtain ⟨hs1, hs2⟩ := label_benderKnuth_swap hi1 hi_tot f hinc_tot
      obtain ⟨hp1, hp2⟩ := label_benderKnuth_swap hi1 hi f.lexSumFst hcomp
      rw [hu0] at hs1; rw [hu1] at hs2
      refine ext_label fun p ↦ ?_; rw [label_lexSumFst]
      by_cases hp_a : p = f.lexSumFst.toEquiv ⟨i - 1, by omega⟩
      · rw [hp_a, hs1, hp1]
      · by_cases hp_b : p = f.lexSumFst.toEquiv ⟨i, hi⟩
        · rw [hp_b, hs2, hp2]
        · have hne1 : f.lexSumFst.label p ≠ i := fun hl ↦ hp_a <| f.lexSumFst.label_injective <| by
            rw [hl, label_toEquiv]; dsimp only; omega
          have hne2 : f.lexSumFst.label p ≠ i + 1 := fun hl ↦
            hp_b <| f.lexSumFst.label_injective <| by rw [hl, label_toEquiv]
          rw [label_benderKnuth_of_ne f (by rwa [← label_lexSumFst]) (by rwa [← label_lexSumFst]),
            label_benderKnuth_of_ne f.lexSumFst hne1 hne2, label_lexSumFst]

/-- For `i ≤ Nat.card P`, `benderKnuth i` leaves `lexSumSnd` unchanged. -/
theorem lexSumSnd_benderKnuth_of_le {i : ℕ} (hi : i ≤ Nat.card P)
    (f : LinearExtension (P ⊕ₗ Q)) : (benderKnuth i f).lexSumSnd = f.lexSumSnd := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rw [benderKnuth_card_eq_self]
  · refine ext_label fun q ↦ ?_
    have := lt_label_toLex_inr f q
    rw [label_lexSumSnd, label_lexSumSnd, label_benderKnuth_of_ne f (by omega) (by omega)]

/-- For `Nat.card P ≤ i`, `benderKnuth i` leaves `lexSumFst` unchanged. -/
theorem lexSumFst_benderKnuth_of_ge {i : ℕ} (hi : Nat.card P ≤ i)
    (f : LinearExtension (P ⊕ₗ Q)) : (benderKnuth i f).lexSumFst = f.lexSumFst := by
  rcases eq_or_lt_of_le hi with rfl | hgt
  · rw [benderKnuth_card_eq_self]
  · refine ext_label fun p ↦ ?_
    have := label_toLex_inl_le f p
    rw [label_lexSumFst, label_lexSumFst, label_benderKnuth_of_ne f (by omega) (by omega)]

/-- For `Nat.card P < i`, `benderKnuth i` acts on `lexSumSnd` as
`benderKnuth (i - Nat.card P)`. -/
theorem lexSumSnd_benderKnuth_of_gt {i : ℕ} (hi : Nat.card P < i)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (benderKnuth i f).lexSumSnd = benderKnuth (i - Nat.card P) f.lexSumSnd := by
  by_cases hi_tot : i < Nat.card (P ⊕ₗ Q)
  · have hi_sub : i - Nat.card P < Nat.card Q := by rw [natCard_lexSum] at hi_tot; omega
    have hi1_sub : 1 ≤ i - Nat.card P := by omega
    have hidx0 : Nat.card P + (i - Nat.card P - 1) = i - 1 := by omega
    have hidx1 : Nat.card P + (i - Nat.card P) = i := by omega
    have hu0 : f.toEquiv ⟨i - 1, by omega⟩ =
        toLex (Sum.inr (f.lexSumSnd.toEquiv ⟨i - Nat.card P - 1, by omega⟩)) := by
      simpa only [Fin.mk.injEq, hidx0] using toEquiv_lexSum_add f ⟨i - Nat.card P - 1, by omega⟩
    have hu1 : f.toEquiv ⟨i, hi_tot⟩ =
        toLex (Sum.inr (f.lexSumSnd.toEquiv ⟨i - Nat.card P, hi_sub⟩)) := by
      simpa only [Fin.mk.injEq, hidx1] using toEquiv_lexSum_add f ⟨i - Nat.card P, hi_sub⟩
    by_cases hcomp :
        f.lexSumSnd.toEquiv ⟨i - Nat.card P - 1, by omega⟩ ≤
          f.lexSumSnd.toEquiv ⟨i - Nat.card P, hi_sub⟩
    · rw [benderKnuth_apply_of_comparable (by omega) hi_tot f
          (by rw [hu0, hu1]; exact Sum.Lex.inr_le_inr_iff.mpr hcomp),
        benderKnuth_apply_of_comparable hi1_sub hi_sub f.lexSumSnd hcomp]
    · have hinc_tot : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi_tot⟩) := by
        rw [hu0, hu1]; exact fun h ↦ hcomp (Sum.Lex.inr_le_inr_iff.mp h)
      obtain ⟨hs1, hs2⟩ := label_benderKnuth_swap (by omega) hi_tot f hinc_tot
      obtain ⟨hq1, hq2⟩ := label_benderKnuth_swap hi1_sub hi_sub f.lexSumSnd hcomp
      rw [hu0] at hs1; rw [hu1] at hs2
      refine ext_label fun q ↦ ?_; rw [label_lexSumSnd]
      by_cases hq_a : q = f.lexSumSnd.toEquiv ⟨i - Nat.card P - 1, by omega⟩
      · rw [hq_a, hs1, hq1]; omega
      · by_cases hq_b : q = f.lexSumSnd.toEquiv ⟨i - Nat.card P, hi_sub⟩
        · rw [hq_b, hs2, hq2]
        · have hne1 : f.lexSumSnd.label q ≠ i - Nat.card P := fun hl ↦
            hq_a <| f.lexSumSnd.label_injective <| by rw [hl, label_toEquiv]; dsimp only; omega
          have hne2 : f.lexSumSnd.label q ≠ i - Nat.card P + 1 := fun hl ↦
            hq_b <| f.lexSumSnd.label_injective <| by rw [hl, label_toEquiv]
          have htot1 : f.label (toLex (Sum.inr q)) ≠ i := by rw [label_toLex_inr_eq]; omega
          have htot2 : f.label (toLex (Sum.inr q)) ≠ i + 1 := by rw [label_toLex_inr_eq]; omega
          rw [label_benderKnuth_of_ne f htot1 htot2,
            label_benderKnuth_of_ne f.lexSumSnd hne1 hne2, label_lexSumSnd]
  · have hge_tot : Nat.card (P ⊕ₗ Q) ≤ i := Nat.le_of_not_lt hi_tot
    have hge_q : Nat.card Q ≤ i - Nat.card P := by rw [natCard_lexSum] at hge_tot; omega
    rw [benderKnuth_of_card_le hge_tot, benderKnuth_of_card_le hge_q]; rfl

/-- On `lexSumFst`, `promotion k` acts as `promotion k` whenever `k ≤ Nat.card P`. -/
theorem lexSumFst_promotion_of_le {k : ℕ} (hk : k ≤ Nat.card P)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (promotion k f).lexSumFst = promotion k f.lexSumFst := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | d; · rfl
    · change (benderKnuth (d + 1) (promotion (d + 1) f)).lexSumFst =
        benderKnuth (d + 1) (promotion (d + 1) f.lexSumFst)
      rw [lexSumFst_benderKnuth_of_lt (by omega), ih (by omega)]

/-- On `lexSumFst`, `promotion k` stabilizes at `promotion (Nat.card P)` for `Nat.card P < k`. -/
theorem lexSumFst_promotion_of_gt {k : ℕ} (hk : Nat.card P < k)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (promotion k f).lexSumFst = promotion (Nat.card P) f.lexSumFst := by
  induction k, hk using Nat.le_induction with
  | base =>
    rcases hp : Nat.card P with _ | d; · simp
    · rw [promotion_succ_of_one_le (by omega)]
      change (benderKnuth (d + 1) (promotion (d + 1) f)).lexSumFst = _
      rw [← hp, lexSumFst_benderKnuth_of_ge le_rfl, lexSumFst_promotion_of_le le_rfl]
  | succ m hm ih =>
    rw [promotion_succ_of_one_le (by omega)]
    change (benderKnuth m (promotion m f)).lexSumFst = _
    rw [lexSumFst_benderKnuth_of_ge (by omega), ih]

/-- On `lexSumFst`, `evacuation m` acts as `evacuation m` whenever `m < Nat.card P`. -/
theorem lexSumFst_evacuation_of_lt {m : ℕ} (hm : m < Nat.card P)
    (f : LinearExtension (P ⊕ₗ Q)) : (evacuation m f).lexSumFst = evacuation m f.lexSumFst := by
  induction m generalizing f with
  | zero => rfl
  | succ d ih =>
    change (evacuation d (promotion (d + 2) f)).lexSumFst =
      evacuation d (promotion (d + 2) f.lexSumFst)
    rw [ih (by omega), lexSumFst_promotion_of_le (by omega)]

/-- On `lexSumFst`, for `0 < Nat.card P` and `Nat.card P - 1 ≤ m`, `evacuation m` acts as
`evacuation (Nat.card P - 1) * (promotion (Nat.card P)) ^ (m + 1 - Nat.card P)`. -/
theorem lexSumFst_evacuation_of_ge {m : ℕ} (hP : 0 < Nat.card P) (hm : Nat.card P - 1 ≤ m)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (evacuation m f).lexSumFst =
      ((evacuation (Nat.card P - 1) * (promotion (Nat.card P)) ^ (m + 1 - Nat.card P) :
        Equiv.Perm (LinearExtension P)) f.lexSumFst) := by
  revert f; induction m, hm using Nat.le_induction with
  | base =>
    intro f; have hsub : Nat.card P - 1 + 1 - Nat.card P = 0 := by omega
    rw [hsub, pow_zero, mul_one]; exact lexSumFst_evacuation_of_lt (by omega) f
  | succ d hd ih =>
    intro f; have hexp : d + 1 + 1 - Nat.card P = (d + 1 - Nat.card P) + 1 := by omega
    change (evacuation d (promotion (d + 2) f)).lexSumFst = _
    rw [ih (promotion (d + 2) f), lexSumFst_promotion_of_gt (by omega), hexp, pow_succ, ← mul_assoc]
    rfl

/-- On `lexSumSnd`, `promotion k` acts trivially whenever `k ≤ Nat.card P + 1`. -/
theorem lexSumSnd_promotion_of_le {k : ℕ} (hk : k ≤ Nat.card P + 1)
    (f : LinearExtension (P ⊕ₗ Q)) : (promotion k f).lexSumSnd = f.lexSumSnd := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | d; · rfl
    · change (benderKnuth (d + 1) (promotion (d + 1) f)).lexSumSnd = f.lexSumSnd
      rw [lexSumSnd_benderKnuth_of_le (by omega), ih (by omega)]

/-- On `lexSumSnd`, `promotion k` acts as `promotion (k - Nat.card P)` whenever `Nat.card P < k`. -/
theorem lexSumSnd_promotion_of_gt {k : ℕ} (hk : Nat.card P < k)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (promotion k f).lexSumSnd = promotion (k - Nat.card P) f.lexSumSnd := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hsub : (Nat.card P).succ - Nat.card P = 1 := by omega
    rw [hsub, promotion_one]; exact lexSumSnd_promotion_of_le le_rfl f
  | succ m hm ih =>
    have hsub : m + 1 - Nat.card P = (m - Nat.card P) + 1 := by omega
    rw [promotion_succ_of_one_le (by omega), hsub, promotion_succ_of_one_le (by omega)]
    change (benderKnuth m (promotion m f)).lexSumSnd =
      benderKnuth (m - Nat.card P) (promotion (m - Nat.card P) f.lexSumSnd)
    rw [lexSumSnd_benderKnuth_of_gt hm, ih]

/-- On `lexSumSnd`, `evacuation m` acts trivially whenever `m ≤ Nat.card P`. -/
theorem lexSumSnd_evacuation_of_le {m : ℕ} (hm : m ≤ Nat.card P)
    (f : LinearExtension (P ⊕ₗ Q)) : (evacuation m f).lexSumSnd = f.lexSumSnd := by
  induction m generalizing f with
  | zero => rfl
  | succ d ih =>
    change (evacuation d (promotion (d + 2) f)).lexSumSnd = f.lexSumSnd
    rw [ih (by omega), lexSumSnd_promotion_of_le (by omega)]

/-- On `lexSumSnd`, `evacuation m` acts as `evacuation (m - Nat.card P)` whenever
`Nat.card P < m`. -/
theorem lexSumSnd_evacuation_of_gt {m : ℕ} (hm : Nat.card P < m)
    (f : LinearExtension (P ⊕ₗ Q)) :
    (evacuation m f).lexSumSnd = evacuation (m - Nat.card P) f.lexSumSnd := by
  revert f; induction m, hm using Nat.le_induction with
  | base =>
    intro f; have hsub1 : (Nat.card P).succ - Nat.card P = 1 := by omega
    have hsub2 : Nat.card P + 2 - Nat.card P = 2 := by omega
    rw [hsub1, evacuation_one, ← promotion_two, ← hsub2]
    change (evacuation (Nat.card P) (promotion (Nat.card P + 2) f)).lexSumSnd = _
    rw [lexSumSnd_evacuation_of_le le_rfl, lexSumSnd_promotion_of_gt (by omega)]
  | succ d hd ih =>
    intro f; have hsub1 : d + 1 - Nat.card P = (d - Nat.card P) + 1 := by omega
    have hsub2 : d + 2 - Nat.card P = (d - Nat.card P) + 2 := by omega
    rw [hsub1, evacuation_succ]
    change (evacuation d (promotion (d + 2) f)).lexSumSnd =
      evacuation (d - Nat.card P) (promotion (d - Nat.card P + 2) f.lexSumSnd)
    rw [ih (promotion (d + 2) f), lexSumSnd_promotion_of_gt (by omega), hsub2]

end FinitePosets

end OrdinalSum

/-! ### 2. Disjoint-Union Component Words and Fiber Projections -/

section SigmaCompWord

/-- The $0$-indexed component word `Fin (Nat.card (Σ a, D a)) → ι` of a linear extension of an
indexed disjoint union `Σ a : ι, D a`. -/
@[expose] def compWord {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    (f : LinearExtension (Σ a, D a)) : Fin (Nat.card (Σ a, D a)) → ι :=
  fun m ↦ (f.toEquiv m).1

lemma compWord_def {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    (f : LinearExtension (Σ a, D a)) : compWord f = fun m ↦ (f.toEquiv m).1 := rfl
@[simp, grind =] lemma compWord_apply {ι : Type*} {D : ι → Type*} [∀ a, LE (D a)]
    (f : LinearExtension (Σ a, D a)) (m : Fin (Nat.card (Σ a, D a))) :
    compWord f m = (f.toEquiv m).1 := rfl

/-- **Component-Word Equivariance**: for `1 ≤ i < Nat.card (Σ a, D a)`, `benderKnuth i` acts on
`compWord f` by pre-composing with `Equiv.swap ⟨i - 1, _⟩ ⟨i, _⟩`. -/
theorem compWord_benderKnuth {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ a, PartialOrder (D a)] [∀ a, Finite (D a)]
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card (Σ a, D a))
    (f : LinearExtension (Σ a, D a)) :
    compWord (benderKnuth i f) = compWord f ∘ Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hi2⟩ := by
  let u₀ : Fin (Nat.card (Σ a, D a)) := ⟨i - 1, by omega⟩
  let u₁ : Fin (Nat.card (Σ a, D a)) := ⟨i, hi2⟩
  by_cases hcomp : f.toEquiv u₀ ≤ f.toEquiv u₁
  · rw [benderKnuth_apply_of_comparable hi1 hi2 f hcomp]
    have heq_fst : (f.toEquiv u₀).1 = (f.toEquiv u₁).1 := (Sigma.le_def.mp hcomp).1
    funext m; dsimp only [Function.comp_apply, compWord_apply]
    by_cases hm0 : m = u₀
    · subst hm0; rw [Equiv.swap_apply_left, heq_fst]
    · by_cases hm1 : m = u₁
      · subst hm1; rw [Equiv.swap_apply_right, heq_fst]
      · rw [Equiv.swap_apply_of_ne_of_ne hm0 hm1]
  · rw [compWord_def, benderKnuth_apply_of_incomparable hi1 hi2 f hcomp]; rfl

private lemma compWord_le_of_prefix {ι : Type*} {D : ι → Type*} [∀ a, LinearOrder (D a)]
    {f g : LinearExtension (Σ a, D a)} {m : Fin (Nat.card (Σ a, D a))}
    (hpref : ∀ k : Fin (Nat.card (Σ a, D a)), k < m → f.toEquiv k = g.toEquiv k)
    {a : ι} {d₁ d₂ : D a} (hx : f.toEquiv m = ⟨a, d₁⟩) (hy : g.toEquiv m = ⟨a, d₂⟩) :
    d₂ ≤ d₁ := by
  by_contra! hlt
  have hlt_sig : (⟨a, d₁⟩ : Σ x, D x) < ⟨a, d₂⟩ :=
    lt_of_le_of_ne (Sigma.LE.fiber a d₁ d₂ hlt.le)
      (fun h ↦ hlt.ne (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  have hrk : g.rank ⟨a, d₁⟩ < m := by
    simpa only [← hy, rank_toEquiv] using g.rank_strictMono hlt_sig
  have hfk : f.toEquiv (g.rank ⟨a, d₁⟩) = f.toEquiv m := by rw [hpref _ hrk, toEquiv_rank, hx]
  exact hrk.ne (f.toEquiv.injective hfk)

/-- When every summand `D a` is linearly ordered, a linear extension of `Σ a, D a` is uniquely
determined by its component word. -/
theorem compWord_injective {ι : Type*} {D : ι → Type*} [∀ a, LinearOrder (D a)] :
    Function.Injective (compWord (ι := ι) (D := D)) := by
  intro f g hfg
  suffices hall : ∀ (n : ℕ) (hn : n < Nat.card (Σ a, D a)),
      f.toEquiv ⟨n, hn⟩ = g.toEquiv ⟨n, hn⟩ from ext_toEquiv fun m ↦ hall m.val m.isLt
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let m : Fin (Nat.card (Σ a, D a)) := ⟨n, hn⟩
    have hpref : ∀ k : Fin (Nat.card (Σ a, D a)), k < m → f.toEquiv k = g.toEquiv k :=
      fun k hkm ↦ ih k.val (Fin.lt_def.mp hkm) k.isLt
    have hfst : (f.toEquiv m).1 = (g.toEquiv m).1 := congr_fun hfg m
    rcases hx : f.toEquiv m with ⟨a, d₁⟩; rcases hy : g.toEquiv m with ⟨b, d₂⟩
    rw [hx, hy] at hfst; dsimp only at hfst; subst hfst; congr 1
    exact le_antisymm (compWord_le_of_prefix (fun k hk ↦ (hpref k hk).symm) hy hx)
      (compWord_le_of_prefix hpref hx hy)

end SigmaCompWord

section SumLabels

/-- The finite set of $1$-indexed labels in `{1, ..., Nat.card (P ⊕ Q)}` assigned by `f` to the
left summand `P`. -/
noncomputable def inlLabelSet {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) : Finset ℕ :=
  let _ : Fintype P := Fintype.ofFinite P; Finset.univ.image fun p : P ↦ f.label (Sum.inl p)

@[grind =] lemma mem_inlLabelSet_iff {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) {u : ℕ} :
    u ∈ inlLabelSet f ↔ ∃ p : P, f.label (Sum.inl p) = u := by
  let _ : Fintype P := Fintype.ofFinite P; simp [inlLabelSet]
lemma label_inl_mem_inlLabelSet {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) (p : P) : f.label (Sum.inl p) ∈ inlLabelSet f :=
  (mem_inlLabelSet_iff f).mpr ⟨p, rfl⟩
lemma label_inr_notMem_inlLabelSet {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) (q : Q) : f.label (Sum.inr q) ∉ inlLabelSet f := by
  intro h; obtain ⟨p, hp⟩ := (mem_inlLabelSet_iff f).mp h
  exact Sum.inl_ne_inr (f.label_injective hp)

@[simp] lemma card_inlLabelSet {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) : (inlLabelSet f).card = Nat.card P := by
  let _ : Fintype P := Fintype.ofFinite P; dsimp only [inlLabelSet]
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ Sum.inl.inj (f.label_injective h),
    Finset.card_univ, Nat.card_eq_fintype_card]

lemma bounds_of_mem_inlLabelSet {P Q : Type*} [LE P] [LE Q] [Finite P]
    {f : LinearExtension (P ⊕ Q)} {u : ℕ} (hu : u ∈ inlLabelSet f) :
    1 ≤ u ∧ u ≤ Nat.card (P ⊕ Q) := by
  obtain ⟨p, rfl⟩ := (mem_inlLabelSet_iff f).mp hu; exact f.label_bounds (Sum.inl p)

/-- Strictly monotone prefix count on a `Finset ℕ`. -/
lemma card_filter_le_lt_of_lt {S : Finset ℕ} {u v : ℕ} (hv : v ∈ S) (huv : u < v) :
    (S.filter (· ≤ u)).card < (S.filter (· ≤ v)).card := by
  refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨hxS, hxu⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxS, hxu.trans huv.le⟩
  · have hv_le := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hv, le_rfl⟩))).2; omega

private lemma card_filter_le_injOn (S : Finset ℕ) :
    Set.InjOn (fun u ↦ (S.filter (· ≤ u)).card) (S : Set ℕ) := fun u hu v hv heq ↦ by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact absurd heq (card_filter_le_lt_of_lt hv hlt).ne
  · rfl
  · exact absurd heq (card_filter_le_lt_of_lt hu hgt).ne'

/-- Compressed prefix counts map `P` bijectively onto `Set.Icc 1 (Nat.card P)`. -/
lemma bijOn_sumFst_label {P Q : Type*} [LE P] [LE Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) :
    Set.BijOn (fun p : P ↦ ((inlLabelSet f).filter (· ≤ f.label (Sum.inl p))).card)
      Set.univ (Set.Icc 1 (Nat.card P)) := by
  let _ : Fintype P := Fintype.ofFinite P
  let S := inlLabelSet f
  let g : P → ℕ := fun p ↦ (S.filter (· ≤ f.label (Sum.inl p))).card
  have hmaps : Set.MapsTo g Set.univ (Set.Icc 1 (Nat.card P)) := fun p _ ↦
    ⟨Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨label_inl_mem_inlLabelSet f p, le_rfl⟩⟩,
      (Finset.card_filter_le _ _).trans (card_inlLabelSet f).le⟩
  have hinj : Function.Injective g := fun p₁ p₂ h ↦
    Sum.inl.inj (f.label_injective (card_filter_le_injOn S (label_inl_mem_inlLabelSet f p₁)
      (label_inl_mem_inlLabelSet f p₂) h))
  refine ⟨hmaps, fun _ _ _ _ h ↦ hinj h, ?_⟩
  let gSub : P → Finset.Icc 1 (Nat.card P) := fun p ↦
    ⟨g p, Finset.mem_Icc.mpr (hmaps (Set.mem_univ p))⟩
  have hcard_eq : Fintype.card P = Fintype.card (Finset.Icc 1 (Nat.card P)) := by
    rw [Fintype.card_coe, Nat.card_Icc, Nat.add_sub_cancel, Nat.card_eq_fintype_card]
  have hsurj := ((Fintype.bijective_iff_injective_and_card gSub).mpr
    ⟨fun _ _ h ↦ hinj (congr_arg Subtype.val h), hcard_eq⟩).2
  rintro k hk
  obtain ⟨p, hp⟩ := hsurj ⟨k, Finset.mem_Icc.mpr hk⟩
  exact ⟨p, Set.mem_univ p, congr_arg Subtype.val hp⟩

/-- Left fiber restriction $\sigma_P(f) \in \mathcal{L}(P)$ of a linear extension of `P ⊕ Q`. -/
noncomputable def sumFst {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) : LinearExtension P :=
  ofLabeling (fun p ↦ ((inlLabelSet f).filter (· ≤ f.label (Sum.inl p))).card)
    (bijOn_sumFst_label f) fun _ p₂ hlt ↦
      card_filter_le_lt_of_lt (label_inl_mem_inlLabelSet f p₂)
        (f.label_lt_label_of_lt (Sum.inl_lt_inl_iff.mpr hlt))

@[simp, grind =] lemma label_sumFst {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P]
    (f : LinearExtension (P ⊕ Q)) (p : P) :
    (sumFst f).label p = ((inlLabelSet f).filter (· ≤ f.label (Sum.inl p))).card :=
  label_ofLabeling _ _ _ p

/-- Right fiber restriction $\sigma_Q(f) \in \mathcal{L}(Q)$ of a linear extension of `P ⊕ Q`. -/
@[expose] noncomputable def sumSnd {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite Q]
    (f : LinearExtension (P ⊕ Q)) : LinearExtension Q :=
  sumFst (OrderIso.linearExtensionCongr (_root_.OrderIso.sumComm P Q) f)

lemma sumSnd_def {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite Q]
    (f : LinearExtension (P ⊕ Q)) :
    sumSnd f = sumFst (OrderIso.linearExtensionCongr (_root_.OrderIso.sumComm P Q) f) := rfl

end SumLabels

section SumEquivariance

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]

private lemma inlLabelSet_sumComm_eq (f : LinearExtension (P ⊕ Q)) :
    inlLabelSet (OrderIso.linearExtensionCongr (_root_.OrderIso.sumComm P Q) f) =
      (Finset.Icc 1 (Nat.card (P ⊕ Q))) \ inlLabelSet f := by
  ext u
  simp only [mem_inlLabelSet_iff, OrderIso.linearExtensionCongr_label,
    _root_.OrderIso.sumComm_symm, _root_.OrderIso.sumComm_apply, Finset.mem_sdiff,
    Finset.mem_Icc, not_exists]
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨hq ▸ f.label_bounds (Sum.inr q),
      fun p hp ↦ Sum.inl_ne_inr (f.label_injective (hp.trans hq.symm))⟩, ?_⟩
  rintro ⟨hu_bds, hnot_inl⟩
  obtain ⟨p | q, -, hux⟩ := f.bijOn_label.surjOn hu_bds
  · exact (hnot_inl p hux).elim
  · exact ⟨q, hux⟩

/-- A linear extension `f` of `P ⊕ Q` is uniquely determined by
`(inlLabelSet f, sumFst f, sumSnd f)`. -/
theorem eq_of_inlLabelSet_eq_of_sumFst_eq_of_sumSnd_eq {f g : LinearExtension (P ⊕ Q)}
    (hS : inlLabelSet f = inlLabelSet g) (h1 : sumFst f = sumFst g) (h2 : sumSnd f = sumSnd g) :
    f = g := by
  refine ext_label fun x ↦ ?_
  rcases x with p | q
  · have hl : (sumFst f).label p = (sumFst g).label p := congr_arg (fun h ↦ h.label p) h1
    rw [label_sumFst, label_sumFst, ← hS] at hl
    exact card_filter_le_injOn (inlLabelSet f) (label_inl_mem_inlLabelSet f p)
      (hS ▸ label_inl_mem_inlLabelSet g p) hl
  · let f' := OrderIso.linearExtensionCongr (_root_.OrderIso.sumComm P Q) f
    let g' := OrderIso.linearExtensionCongr (_root_.OrderIso.sumComm P Q) g
    have hS' : inlLabelSet f' = inlLabelSet g' := by
      rw [inlLabelSet_sumComm_eq, inlLabelSet_sumComm_eq, hS]
    have hl : (sumFst f').label q = (sumFst g').label q := congr_arg (fun h ↦ h.label q) h2
    rw [label_sumFst, label_sumFst, ← hS'] at hl
    have heq := card_filter_le_injOn (inlLabelSet f') (label_inl_mem_inlLabelSet f' q)
      (hS' ▸ label_inl_mem_inlLabelSet g' q) hl
    simpa [f', g', OrderIso.linearExtensionCongr_label] using heq

private lemma card_filter_map_perm (S : Finset ℕ) (σ : Equiv.Perm ℕ) (pred : ℕ → Prop)
    [DecidablePred pred] :
    ((S.map σ.toEmbedding).filter pred).card = (S.filter fun u ↦ pred (σ u)).card := by
  rw [Finset.filter_map, Finset.card_map]; rfl

private lemma map_swap_eq_self {G : Finset ℕ} {i : ℕ} (hi : i ∈ G) (hi1 : i + 1 ∈ G) :
    G.map (Equiv.swap i (i + 1)).toEmbedding = G := by
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by rw [Finset.card_map])
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu; dsimp only [Equiv.coe_toEmbedding]
  by_cases hv1 : v = i
  · subst hv1; rw [Equiv.swap_apply_left]; exact hi1
  · by_cases hv2 : v = i + 1
    · subst hv2; rw [Equiv.swap_apply_right]; exact hi
    · rwa [Equiv.swap_apply_of_ne_of_ne hv1 hv2]

private lemma label_inl_benderKnuth_of_not_both {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i < Nat.card (P ⊕ Q)) (f : LinearExtension (P ⊕ Q))
    (hnboth : ¬ (i ∈ inlLabelSet f ∧ i + 1 ∈ inlLabelSet f)) (p : P) :
    (benderKnuth i f).label (Sum.inl p) = Equiv.swap i (i + 1) (f.label (Sum.inl p)) := by
  let x₀ := f.toEquiv ⟨i - 1, by omega⟩
  let x₁ := f.toEquiv ⟨i, hi2⟩
  have hl0 : f.label x₀ = i := by rw [label_toEquiv]; dsimp only; omega
  have hl1 : f.label x₁ = i + 1 := label_toEquiv f ⟨i, hi2⟩
  by_cases hcomp : x₀ ≤ x₁
  · rw [benderKnuth_apply_of_comparable hi1 hi2 f hcomp]
    rcases hx0 : x₀ with p₀ | q₀ <;> rcases hx1 : x₁ with p₁ | q₁
    · exact (hnboth ⟨hl0 ▸ hx0 ▸ label_inl_mem_inlLabelSet f p₀,
        hl1 ▸ hx1 ▸ label_inl_mem_inlLabelSet f p₁⟩).elim
    · rw [hx0, hx1] at hcomp; exact (Sum.not_inl_le_inr hcomp).elim
    · rw [hx0, hx1] at hcomp; exact (Sum.not_inr_le_inl hcomp).elim
    · have hne0 : f.label (Sum.inl p) ≠ i := by rw [← hl0, hx0]; simp
      have hne1 : f.label (Sum.inl p) ≠ i + 1 := by rw [← hl1, hx1]; simp
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
  · obtain ⟨hs0, hs1⟩ := label_benderKnuth_swap hi1 hi2 f hcomp
    by_cases hp0 : Sum.inl p = x₀
    · rw [hp0, hs0, hl0, Equiv.swap_apply_left]
    · by_cases hp1 : Sum.inl p = x₁
      · rw [hp1, hs1, hl1, Equiv.swap_apply_right]
      · have hne0 : f.label (Sum.inl p) ≠ i := fun h ↦ hp0 (f.label_injective (h.trans hl0.symm))
        have hne1 : f.label (Sum.inl p) ≠ i + 1 :=
          fun h ↦ hp1 (f.label_injective (h.trans hl1.symm))
        rw [label_benderKnuth_of_ne f hne0 hne1, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

/-- For `1 ≤ i < Nat.card (P ⊕ Q)`, `benderKnuth i` transforms `inlLabelSet f` by applying
`Equiv.swap i (i + 1)`. -/
theorem inlLabelSet_benderKnuth {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    inlLabelSet (benderKnuth i f) = (inlLabelSet f).map (Equiv.swap i (i + 1)).toEmbedding := by
  by_cases hboth : i ∈ inlLabelSet f ∧ i + 1 ∈ inlLabelSet f
  · rw [map_swap_eq_self hboth.1 hboth.2]
    refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by simp)
    set x₀ := f.toEquiv ⟨i - 1, by omega⟩
    set x₁ := f.toEquiv ⟨i, hi2⟩
    have hl0 : f.label x₀ = i := by rw [label_toEquiv]; dsimp only; omega
    have hl1 : f.label x₁ = i + 1 := label_toEquiv f ⟨i, hi2⟩
    by_cases hcomp : x₀ ≤ x₁
    · rwa [benderKnuth_apply_of_comparable hi1 hi2 f hcomp] at hu
    · obtain ⟨hs0, hs1⟩ := label_benderKnuth_swap hi1 hi2 f hcomp
      obtain ⟨p₀, hp₀⟩ := (mem_inlLabelSet_iff f).mp hboth.1
      obtain ⟨p₁, hp₁⟩ := (mem_inlLabelSet_iff f).mp hboth.2
      have hx0 : f.toEquiv ⟨i - 1, by omega⟩ = Sum.inl p₀ :=
        f.label_injective (hl0.trans hp₀.symm)
      have hx1 : f.toEquiv ⟨i, hi2⟩ = Sum.inl p₁ := f.label_injective (hl1.trans hp₁.symm)
      rw [hx0] at hs0; rw [hx1] at hs1
      obtain ⟨p, rfl⟩ := (mem_inlLabelSet_iff _).mp hu
      by_cases hpa : p = p₀
      · subst hpa; rw [hs0, ← hp₁]; exact label_inl_mem_inlLabelSet f p₁
      · by_cases hpb : p = p₁
        · subst hpb; rw [hs1, ← hp₀]; exact label_inl_mem_inlLabelSet f p₀
        · have hne0 : f.label (Sum.inl p) ≠ i :=
            fun h ↦ hpa (Sum.inl.inj (f.label_injective (h.trans hp₀.symm)))
          have hne1 : f.label (Sum.inl p) ≠ i + 1 :=
            fun h ↦ hpb (Sum.inl.inj (f.label_injective (h.trans hp₁.symm)))
          rw [label_benderKnuth_of_ne f hne0 hne1]; exact label_inl_mem_inlLabelSet f p
  · ext u; simp only [mem_inlLabelSet_iff, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨f.label (Sum.inl p), ⟨p, rfl⟩,
        (label_inl_benderKnuth_of_not_both hi1 hi2 f hboth p).symm.trans hp⟩,
      fun ⟨_, ⟨p, hp⟩, hvu⟩ ↦ ⟨p,
        (label_inl_benderKnuth_of_not_both hi1 hi2 f hboth p).trans (hp ▸ hvu)⟩⟩

private lemma filter_le_succ_eq_insert {S : Finset ℕ} {m : ℕ} (hm1 : m + 1 ∈ S) :
    S.filter (· ≤ m + 1) = insert (m + 1) (S.filter (· ≤ m)) := by
  ext u; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨huS, hu⟩ ↦ (eq_or_lt_of_le hu).elim Or.inl (fun _ ↦ Or.inr ⟨huS, by omega⟩),
    fun h ↦ h.elim (fun heq ↦ heq.symm ▸ ⟨hm1, le_rfl⟩) (fun ⟨huS, _⟩ ↦ ⟨huS, by omega⟩)⟩

/-- Fiber action of `benderKnuth i` on `sumFst f`. -/
theorem sumFst_benderKnuth (i : ℕ) (f : LinearExtension (P ⊕ Q)) :
    sumFst (benderKnuth i f) =
      if i ∈ inlLabelSet f ∧ i + 1 ∈ inlLabelSet f then
        benderKnuth ((inlLabelSet f).filter (· ≤ i)).card (sumFst f)
      else
        sumFst f := by
  rcases eq_zero_or_pos i with rfl | hi1
  · have h0 : 0 ∉ inlLabelSet f := fun h ↦ by have := (bounds_of_mem_inlLabelSet h).1; omega
    simp [h0]
  · by_cases hi2 : i < Nat.card (P ⊕ Q)
    · set S := inlLabelSet f
      by_cases hboth : i ∈ S ∧ i + 1 ∈ S
      · rw [ite_eq_left hboth]
        obtain ⟨p₀, hp₀⟩ := (mem_inlLabelSet_iff f).mp hboth.1
        obtain ⟨p₁, hp₁⟩ := (mem_inlLabelSet_iff f).mp hboth.2
        have hS_inv : inlLabelSet (benderKnuth i f) = S := by
          rw [inlLabelSet_benderKnuth hi1 hi2]; exact map_swap_eq_self hboth.1 hboth.2
        let r := (S.filter (· ≤ i)).card
        have hr_p0 : (sumFst f).label p₀ = r := by rw [label_sumFst, hp₀]
        have hfilt_succ := filter_le_succ_eq_insert hboth.2
        have hr_p1 : (sumFst f).label p₁ = r + 1 := by
          rw [label_sumFst, hp₁, hfilt_succ, Finset.card_insert_of_notMem (by simp)]
        have hr1 : 1 ≤ r := hr_p0 ▸ (sumFst f).one_le_label p₀
        have hr2 : r < Nat.card P := by have := hr_p1 ▸ (sumFst f).label_le_card p₁; omega
        have h_eq0 : (sumFst f).toEquiv ⟨r - 1, by omega⟩ = p₀ :=
          (sumFst f).label_injective (by rw [label_toEquiv, hr_p0]; dsimp only; omega)
        have h_eq1 : (sumFst f).toEquiv ⟨r, hr2⟩ = p₁ :=
          (sumFst f).label_injective (by rw [label_toEquiv, hr_p1])
        have hf_eq0 : f.toEquiv ⟨i - 1, by omega⟩ = Sum.inl p₀ :=
          f.label_injective (by rw [label_toEquiv, hp₀]; dsimp only; omega)
        have hf_eq1 : f.toEquiv ⟨i, hi2⟩ = Sum.inl p₁ :=
          f.label_injective (by rw [label_toEquiv, hp₁])
        by_cases hcomp : p₀ ≤ p₁
        · rw [benderKnuth_apply_of_comparable hi1 hi2 f
              (by rw [hf_eq0, hf_eq1]; exact Sum.inl_le_inl_iff.mpr hcomp),
            benderKnuth_apply_of_comparable hr1 hr2 (sumFst f) (by rw [h_eq0, h_eq1]; exact hcomp)]
        · have hinc_f : ¬ (f.toEquiv ⟨i - 1, by omega⟩ ≤ f.toEquiv ⟨i, hi2⟩) := by
            rw [hf_eq0, hf_eq1]; exact fun h ↦ hcomp (Sum.inl_le_inl_iff.mp h)
          have hinc_p : ¬ ((sumFst f).toEquiv ⟨r - 1, by omega⟩ ≤ (sumFst f).toEquiv ⟨r, hr2⟩) := by
            rwa [h_eq0, h_eq1]
          obtain ⟨hs0, hs1⟩ := label_benderKnuth_swap hi1 hi2 f hinc_f
          obtain ⟨hsp0, hsp1⟩ := label_benderKnuth_swap hr1 hr2 (sumFst f) hinc_p
          rw [hf_eq0] at hs0; rw [hf_eq1] at hs1; rw [h_eq0] at hsp0; rw [h_eq1] at hsp1
          refine ext_label fun p ↦ ?_; rw [label_sumFst, hS_inv]
          by_cases hpa : p = p₀
          · rw [hpa, hs0, hsp0, hfilt_succ, Finset.card_insert_of_notMem (by simp)]
          · by_cases hpb : p = p₁
            · rw [hpb, hs1, hsp1]
            · have hne0 : f.label (Sum.inl p) ≠ i :=
                fun h ↦ hpa (Sum.inl.inj (f.label_injective (h.trans hp₀.symm)))
              have hne1 : f.label (Sum.inl p) ≠ i + 1 :=
                fun h ↦ hpb (Sum.inl.inj (f.label_injective (h.trans hp₁.symm)))
              have hpne0 : (sumFst f).label p ≠ r :=
                fun h ↦ hpa ((sumFst f).label_injective (h.trans hr_p0.symm))
              have hpne1 : (sumFst f).label p ≠ r + 1 :=
                fun h ↦ hpb ((sumFst f).label_injective (h.trans hr_p1.symm))
              rw [label_benderKnuth_of_ne f hne0 hne1,
                label_benderKnuth_of_ne (sumFst f) hpne0 hpne1, label_sumFst]
      · rw [ite_eq_right hboth]; refine ext_label fun p ↦ ?_
        rw [label_sumFst, label_sumFst, inlLabelSet_benderKnuth hi1 hi2,
          label_inl_benderKnuth_of_not_both hi1 hi2 f hboth p, card_filter_map_perm]
        congr 1; apply Finset.filter_congr; intro v hv
        have hu_mem : f.label (Sum.inl p) ∈ S := label_inl_mem_inlLabelSet f p
        set u := f.label (Sum.inl p)
        by_cases hvi : v = i ∨ v = i + 1 <;> by_cases hui : u = i ∨ u = i + 1
        · rcases hvi with hvi | hvi <;> rcases hui with hui | hui
          · rw [hvi, hui]; exact iff_of_true le_rfl le_rfl
          · exact (hboth ⟨hvi ▸ hv, hui ▸ hu_mem⟩).elim
          · exact (hboth ⟨hui ▸ hu_mem, hvi ▸ hv⟩).elim
          · rw [hvi, hui]; exact iff_of_true le_rfl le_rfl
        · push Not at hui; rw [Equiv.swap_apply_of_ne_of_ne hui.1 hui.2]
          rcases hvi with hvi | hvi <;> rw [hvi]
          · rw [Equiv.swap_apply_left]; omega
          · rw [Equiv.swap_apply_right]; omega
        · push Not at hvi; rw [Equiv.swap_apply_of_ne_of_ne hvi.1 hvi.2]
          rcases hui with hui | hui <;> rw [hui]
          · rw [Equiv.swap_apply_left]; omega
          · rw [Equiv.swap_apply_right]; omega
        · push Not at hvi hui
          rw [Equiv.swap_apply_of_ne_of_ne hvi.1 hvi.2, Equiv.swap_apply_of_ne_of_ne hui.1 hui.2]
    · have hge : Nat.card (P ⊕ Q) ≤ i := Nat.le_of_not_lt hi2
      have hni1 : i + 1 ∉ inlLabelSet f := fun h ↦ by
        have := (bounds_of_mem_inlLabelSet h).2; omega
      rw [benderKnuth_of_card_le hge]; simp [hni1]

private noncomputable def promPerm : ℕ → Equiv.Perm ℕ
  | 0 => 1 | 1 => 1 | m + 2 => Equiv.swap (m + 1) (m + 2) * promPerm (m + 1)

private lemma promPerm_apply {k : ℕ} (hk : 1 ≤ k) (u : ℕ) :
    promPerm k u = if u = 1 then k else if 2 ≤ u ∧ u ≤ k then u - 1 else u := by
  induction k, hk using Nat.le_induction with
  | base => change u = _; split_ifs <;> omega
  | succ m hm ih =>
    have hstep : promPerm (m + 1) u = Equiv.swap m (m + 1) (promPerm m u) := by
      rcases m with _ | d; · omega
      · rfl
    rw [hstep, ih]
    by_cases hu1 : u = 1
    · subst hu1; simp
    · rw [ite_eq_right hu1, ite_eq_right hu1]
      by_cases hum : 2 ≤ u ∧ u ≤ m
      · rw [ite_eq_left hum, ite_eq_left (⟨hum.1, by omega⟩ : 2 ≤ u ∧ u ≤ m + 1),
          Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      · rw [ite_eq_right hum]
        by_cases hum1 : u = m + 1
        · subst hum1; rw [ite_eq_left (⟨by omega, le_rfl⟩ : 2 ≤ m + 1 ∧ m + 1 ≤ m + 1),
            Equiv.swap_apply_right]; omega
        · rw [ite_eq_right (by omega : ¬ (2 ≤ u ∧ u ≤ m + 1)),
            Equiv.swap_apply_of_ne_of_ne (by omega) hum1]

private lemma inlLabelSet_promotion {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    inlLabelSet (promotion k f) = (inlLabelSet f).map (promPerm k).toEmbedding := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [promotion_one]
    change inlLabelSet f = (inlLabelSet f).map (Function.Embedding.refl ℕ); rw [Finset.map_refl]
  | succ m hm ih =>
    rw [promotion_succ_of_one_le hm]; change inlLabelSet (benderKnuth m (promotion m f)) = _
    rw [inlLabelSet_benderKnuth hm (by omega), ih (by omega), Finset.map_map]
    congr 1; rcases m with _ | d; · omega
    · rfl

/-- Fiber action of `promotion k` on `sumFst f` for `1 ≤ k ≤ Nat.card (P ⊕ Q)`. -/
theorem sumFst_promotion {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    sumFst (promotion k f) =
      if 1 ∈ inlLabelSet f then promotion ((inlLabelSet f).filter (· ≤ k)).card (sumFst f)
      else sumFst f := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [promotion_one]
    by_cases h1 : 1 ∈ inlLabelSet f
    · have hflt : (inlLabelSet f).filter (· ≤ 1) = {1} := by
        ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hu, _hle⟩ ↦ by have := (bounds_of_mem_inlLabelSet hu).1; omega,
          fun h ↦ h.symm ▸ ⟨h1, le_rfl⟩⟩
      simp [h1, hflt]
    · simp [h1]
  | succ m hm ih =>
    let g := promotion m f
    have hgS : inlLabelSet g = (inlLabelSet f).map (promPerm m).toEmbedding :=
      inlLabelSet_promotion hm (by omega) f
    have hm_mem : m ∈ inlLabelSet g ↔ 1 ∈ inlLabelSet f := by
      rw [hgS]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨u, hu, hmu⟩ ↦ ?_, fun h1 ↦ ⟨1, h1, by rw [promPerm_apply hm]; simp⟩⟩
      have hpu := promPerm_apply hm u; have := (bounds_of_mem_inlLabelSet hu).1
      rw [hmu] at hpu; have : u = 1 := by split_ifs at hpu <;> omega
      rwa [← this]
    have hm1_mem : m + 1 ∈ inlLabelSet g ↔ m + 1 ∈ inlLabelSet f := by
      rw [hgS]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨fun ⟨u, hu, hmu⟩ ↦ ?_, fun hm1 ↦ ⟨m + 1, hm1, ?_⟩⟩
      · have hpu := promPerm_apply hm u; rw [hmu] at hpu
        have : u = m + 1 := by split_ifs at hpu <;> omega
        rwa [← this]
      · rw [promPerm_apply hm]; split_ifs <;> omega
    have hcard_eq : ((inlLabelSet g).filter (· ≤ m)).card =
        ((inlLabelSet f).filter (· ≤ m)).card := by
      rw [hgS, card_filter_map_perm]; congr 1; apply Finset.filter_congr; intro u hu
      have := (bounds_of_mem_inlLabelSet hu).1; rw [promPerm_apply hm]; split_ifs <;> omega
    rw [promotion_succ_of_one_le hm]; change sumFst (benderKnuth m g) = _
    rw [sumFst_benderKnuth, ih (by omega), hcard_eq]
    by_cases h1 : 1 ∈ inlLabelSet f
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases hm1 : m + 1 ∈ inlLabelSet f
      · rw [ite_eq_left
          (⟨hm_mem.mpr h1, hm1_mem.mpr hm1⟩ : m ∈ inlLabelSet g ∧ m + 1 ∈ inlLabelSet g)]
        have hpos : 1 ≤ ((inlLabelSet f).filter (· ≤ m)).card :=
          Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨h1, hm⟩⟩
        rw [filter_le_succ_eq_insert hm1, Finset.card_insert_of_notMem (by simp),
          promotion_succ_of_one_le hpos]; rfl
      · have hflt : (inlLabelSet f).filter (· ≤ m + 1) = (inlLabelSet f).filter (· ≤ m) := by
          apply Finset.filter_congr; intro u hu; have : u ≠ m + 1 := fun h ↦ hm1 (h ▸ hu); omega
        rw [ite_eq_right (fun ⟨_, h2⟩ ↦ hm1 (hm1_mem.mp h2)), hflt]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (fun ⟨h0, _⟩ ↦ h1 (hm_mem.mp h0))]

private noncomputable def evacPerm : ℕ → Equiv.Perm ℕ
  | 0 => 1
  | m + 1 => evacPerm m * promPerm (m + 2)

private lemma evacPerm_apply (m u : ℕ) :
    evacPerm m u = if 1 ≤ u ∧ u ≤ m + 1 then m + 2 - u else u := by
  induction m generalizing u with
  | zero => change u = _; split_ifs <;> omega
  | succ d ih =>
    change evacPerm d (promPerm (d + 2) u) = _
    rw [ih, promPerm_apply (by omega)]; split_ifs <;> omega

private lemma inlLabelSet_evacuation {m : ℕ} (hm : m < Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    inlLabelSet (evacuation m f) = (inlLabelSet f).map (evacPerm m).toEmbedding := by
  induction m generalizing f with
  | zero =>
    rw [evacuation_zero, Equiv.Perm.one_apply]
    change inlLabelSet f = (inlLabelSet f).map (Function.Embedding.refl ℕ); rw [Finset.map_refl]
  | succ d ih =>
    change inlLabelSet (evacuation d (promotion (d + 2) f)) = _
    rw [ih (by omega) (promotion (d + 2) f),
      inlLabelSet_promotion (by omega) (by omega) f, Finset.map_map]; rfl

/-- Fiber action of `evacuation m` on `sumFst f` for `m < Nat.card (P ⊕ Q)`. -/
theorem sumFst_evacuation {m : ℕ} (hm : m < Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    sumFst (evacuation m f) =
      evacuation (((inlLabelSet f).filter (· ≤ m + 1)).card - 1) (sumFst f) := by
  induction m generalizing f with
  | zero =>
    have hle1 : ((inlLabelSet f).filter (· ≤ 1)).card ≤ 1 := by
      have hsub : (inlLabelSet f).filter (· ≤ 1) ⊆ {1} := fun u hu ↦ by
        obtain ⟨huS, hu1⟩ := Finset.mem_filter.mp hu
        have := (bounds_of_mem_inlLabelSet huS).1; exact Finset.mem_singleton.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have h0 : ((inlLabelSet f).filter (· ≤ 1)).card - 1 = 0 := by omega
    rw [h0]; simp
  | succ d ih =>
    let h := promotion (d + 2) f
    change sumFst (evacuation d h) = _
    rw [ih (by omega) h, sumFst_promotion (by omega) (by omega) f]
    have hcard_h : ((inlLabelSet h).filter (· ≤ d + 1)).card =
        ((inlLabelSet f).filter fun u ↦ 2 ≤ u ∧ u ≤ d + 2).card := by
      rw [inlLabelSet_promotion (by omega) (by omega) f, card_filter_map_perm]
      congr 1; apply Finset.filter_congr; intro u hu
      have := (bounds_of_mem_inlLabelSet hu).1
      rw [promPerm_apply (by omega)]; split_ifs <;> omega
    rw [hcard_h]
    by_cases h1 : 1 ∈ inlLabelSet f
    · have hflt_eq : (inlLabelSet f).filter (· ≤ d + 2) =
          insert 1 ((inlLabelSet f).filter fun u ↦ 2 ≤ u ∧ u ≤ d + 2) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨huS, hu⟩ ↦ (eq_or_lt_of_le (bounds_of_mem_inlLabelSet huS).1).elim
            (fun h ↦ Or.inl h.symm) (fun _ ↦ Or.inr ⟨huS, by omega, hu⟩),
          fun hm ↦ hm.elim (fun heq ↦ heq ▸ ⟨h1, by omega⟩) (fun ⟨huS, _, hu⟩ ↦ ⟨huS, hu⟩)⟩
      have hc_ins : ((inlLabelSet f).filter (· ≤ d + 2)).card =
          ((inlLabelSet f).filter fun u ↦ 2 ≤ u ∧ u ≤ d + 2).card + 1 := by
        rw [hflt_eq, Finset.card_insert_of_notMem (by simp)]
      rw [ite_eq_left h1, hc_ins, Nat.add_sub_cancel]
      rcases ((inlLabelSet f).filter fun u ↦ 2 ≤ u ∧ u ≤ d + 2).card with _ | t
      · simp
      · change evacuation t (promotion (t + 2) (sumFst f)) = evacuation (t + 1) (sumFst f); rfl
    · have hflt_eq : ((inlLabelSet f).filter fun u ↦ 2 ≤ u ∧ u ≤ d + 2) =
          (inlLabelSet f).filter (· ≤ d + 2) := by
        apply Finset.filter_congr; intro u hu
        have := (bounds_of_mem_inlLabelSet hu).1; have : u ≠ 1 := fun heq ↦ h1 (heq ▸ hu); omega
      rw [ite_eq_right h1, hflt_eq]

private noncomputable def intEvacPerm (j k : ℕ) : Equiv.Perm ℕ :=
  evacPerm (k - 1) * evacPerm (k - j) * evacPerm (k - 1)

private lemma intEvacPerm_apply {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) (u : ℕ) :
    intEvacPerm j k u = if j ≤ u ∧ u ≤ k then j + k - u else u := by
  change evacPerm (k - 1) (evacPerm (k - j) (evacPerm (k - 1) u)) = _
  rw [evacPerm_apply, evacPerm_apply, evacPerm_apply]; split_ifs <;> omega

private lemma inlLabelSet_intervalEvacuation {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hk : k ≤ Nat.card (P ⊕ Q)) (f : LinearExtension (P ⊕ Q)) :
    inlLabelSet (intervalEvacuation j k f) =
      (inlLabelSet f).map (intEvacPerm j k).toEmbedding := by
  change inlLabelSet (evacuation (k - 1) (evacuation (k - j) (evacuation (k - 1) f))) = _
  rw [inlLabelSet_evacuation (by omega), inlLabelSet_evacuation (by omega),
    inlLabelSet_evacuation (by omega), Finset.map_map, Finset.map_map]; rfl

/-- Fiber action of `intervalEvacuation j k` on `sumFst f` for `1 ≤ j < k ≤ Nat.card (P ⊕ Q)`. -/
theorem sumFst_intervalEvacuation {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    (hk : k ≤ Nat.card (P ⊕ Q)) (f : LinearExtension (P ⊕ Q)) :
    let a := ((inlLabelSet f).filter (· < j)).card
    let b := ((inlLabelSet f).filter fun u ↦ j ≤ u ∧ u ≤ k).card
    sumFst (intervalEvacuation j k f) =
      if b ≤ 1 then sumFst f else intervalEvacuation (a + 1) (a + b) (sumFst f) := by
  set a := ((inlLabelSet f).filter (· < j)).card
  set b := ((inlLabelSet f).filter fun u ↦ j ≤ u ∧ u ≤ k).card
  have hab : ((inlLabelSet f).filter (· ≤ k)).card = a + b := by
    have hunion : (inlLabelSet f).filter (· ≤ k) =
        ((inlLabelSet f).filter (· < j)) ∪
          ((inlLabelSet f).filter fun u ↦ j ≤ u ∧ u ≤ k) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨huS, huk⟩ ↦ (lt_or_ge u j).elim (fun hlt ↦ Or.inl ⟨huS, hlt⟩)
          (fun hge ↦ Or.inr ⟨huS, hge, huk⟩),
        fun h ↦ h.elim (fun ⟨huS, _hlt⟩ ↦ ⟨huS, by omega⟩) (fun ⟨huS, _, huk⟩ ↦ ⟨huS, huk⟩)⟩
    have hdisj : Disjoint ((inlLabelSet f).filter (· < j))
        ((inlLabelSet f).filter fun u ↦ j ≤ u ∧ u ≤ k) :=
      Finset.disjoint_left.mpr fun u hu1 hu2 ↦ by
        have := (Finset.mem_filter.mp hu1).2; have := (Finset.mem_filter.mp hu2).2.1; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  let f₁ := evacuation (k - 1) f
  let f₂ := evacuation (k - j) f₁
  have hk_sub : k - 1 + 1 = k := by omega
  have hc1 : ((inlLabelSet f₁).filter (· ≤ k - j + 1)).card = b := by
    rw [inlLabelSet_evacuation (by omega) f, card_filter_map_perm]
    congr 1; apply Finset.filter_congr; intro u hu
    have := (bounds_of_mem_inlLabelSet hu).1; rw [evacPerm_apply]; split_ifs <;> omega
  have hc2 : ((inlLabelSet f₂).filter (· ≤ k)).card = a + b := by
    have hmap2 : inlLabelSet f₂ =
        (inlLabelSet f).map (evacPerm (k - j) * evacPerm (k - 1)).toEmbedding := by
      rw [inlLabelSet_evacuation (by omega) f₁, inlLabelSet_evacuation (by omega) f,
        Finset.map_map]; rfl
    rw [← hab, hmap2, card_filter_map_perm]
    congr 1; apply Finset.filter_congr; intro u hu
    have := (bounds_of_mem_inlLabelSet hu).1
    change evacPerm (k - j) (evacPerm (k - 1) u) ≤ k ↔ u ≤ k
    rw [evacPerm_apply, evacPerm_apply]; split_ifs <;> omega
  dsimp only
  change sumFst (evacuation (k - 1) f₂) =
    if b ≤ 1 then sumFst f else intervalEvacuation (a + 1) (a + b) (sumFst f)
  rw [sumFst_evacuation (by omega) f₂, sumFst_evacuation (by omega) f₁,
    sumFst_evacuation (by omega) f, hk_sub, hc2, hc1, hab]
  by_cases hb : b ≤ 1
  · have hb0 : b - 1 = 0 := by omega
    rw [ite_eq_left hb, hb0, evacuation_zero, Equiv.Perm.one_apply, evacuation_apply_apply]
  · rw [ite_eq_right hb]
    have h2 : (a + b) - (a + 1) = b - 1 := by omega
    change _ = evacuation ((a + b) - 1) (evacuation ((a + b) - (a + 1))
      (evacuation ((a + b) - 1) (sumFst f)))
    rw [h2]

end SumEquivariance

end LinearExtension

/-! ### 3. LE-Cactus Posets, Refutation on `NPoset`, and Disjoint-Union Closure -/

section LECactus

/-- A finite partially ordered set `P` is *LE-cactus* if for all `1 ≤ i` and
`i + 1 < j < k ≤ Nat.card P`, `(t_i * q_{j,k}) ^ 2 = 1` holds in
`Equiv.Perm (LinearExtension P)`. -/
@[expose] def IsLECactus (P : Type*) [PartialOrder P] [Finite P] : Prop :=
  ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ Nat.card P →
    (LinearExtension.benderKnuth (P := P) i *
      LinearExtension.intervalEvacuation (P := P) j k) ^ 2 = 1

lemma isLECactus_def (P : Type*) [PartialOrder P] [Finite P] :
    IsLECactus P = ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ Nat.card P →
      (LinearExtension.benderKnuth (P := P) i *
        LinearExtension.intervalEvacuation (P := P) j k) ^ 2 = 1 := rfl

@[grind =] lemma isLECactus_iff {P : Type*} [PartialOrder P] [Finite P] :
    IsLECactus P ↔ ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ Nat.card P →
      (LinearExtension.benderKnuth (P := P) i *
        LinearExtension.intervalEvacuation (P := P) j k) ^ 2 = 1 := Iff.rfl

/-- Because `benderKnuth i` and `intervalEvacuation j k` are involutions, `IsLECactus P` is
equivalent to their pairwise commutation for `1 ≤ i` and `i + 1 < j < k ≤ Nat.card P`. -/
theorem isLECactus_iff_commute {P : Type*} [PartialOrder P] [Finite P] :
    IsLECactus P ↔ ∀ ⦃i j k : ℕ⦄, 1 ≤ i → i + 1 < j → j < k → k ≤ Nat.card P →
      LinearExtension.benderKnuth (P := P) i * LinearExtension.intervalEvacuation (P := P) j k =
        LinearExtension.intervalEvacuation (P := P) j k *
          LinearExtension.benderKnuth (P := P) i := by
  refine ⟨fun h i j k hi hij hjk hk ↦ ?_, fun h i j k hi hij hjk hk ↦ ?_⟩
  · have hinv : (LinearExtension.benderKnuth (P := P) i *
        LinearExtension.intervalEvacuation j k)⁻¹ =
        LinearExtension.benderKnuth i * LinearExtension.intervalEvacuation j k :=
      inv_eq_iff_mul_eq_one.mpr (by simpa only [sq] using h hi hij hjk hk)
    rw [mul_inv_rev, LinearExtension.benderKnuth_inv,
      LinearExtension.intervalEvacuation_inv] at hinv
    exact hinv.symm
  · have hinv : (LinearExtension.benderKnuth (P := P) i *
        LinearExtension.intervalEvacuation j k)⁻¹ =
        LinearExtension.benderKnuth i * LinearExtension.intervalEvacuation j k := by
      rw [mul_inv_rev, LinearExtension.benderKnuth_inv,
        LinearExtension.intervalEvacuation_inv, ← h hi hij hjk hk]
    rw [sq]; exact inv_eq_iff_mul_eq_one.mp hinv

/-- Transport of `PaperLib.Order.IsLECactus` along an order isomorphism. -/
theorem IsLECactus.of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) (hP : IsLECactus P) : IsLECactus Q := by
  intro i j k hi hij hjk hk
  have hsq := hP hi hij hjk ((Nat.card_congr e.toEquiv).symm ▸ hk)
  ext g u; obtain ⟨f, rfl⟩ := (OrderIso.linearExtensionCongr e).surjective g
  suffices LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
      (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
        (OrderIso.linearExtensionCongr e f)))) = OrderIso.linearExtensionCongr e f from
    congr_arg (fun h ↦ h.toEquiv u) this
  simp only [← LinearExtension.linearExtensionCongr_intervalEvacuation,
    ← LinearExtension.linearExtensionCongr_benderKnuth]
  exact congr_arg (OrderIso.linearExtensionCongr e)
    (congr_arg (fun σ : Equiv.Perm _ ↦ σ f) hsq)

/-- Order-isomorphic finite posets are simultaneously LE-cactus or non-LE-cactus. -/
theorem OrderIso.isLECactus_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) : IsLECactus P ↔ IsLECactus Q :=
  ⟨fun hP ↦ hP.of_orderIso e, fun hQ ↦ hQ.of_orderIso e.symm⟩
/-- Every finite poset of cardinality `≤ 3` is vacuously LE-cactus. -/
theorem isLECactus_of_card_le_three {P : Type*} [PartialOrder P] [Finite P]
    (h : Nat.card P ≤ 3) : IsLECactus P := fun _ _ _ _ _ _ _ ↦ by omega
/-- Every finite chain (`LinearOrder`) is LE-cactus. -/
theorem isLECactus_of_linearOrder (P : Type*) [LinearOrder P] [Finite P] : IsLECactus P :=
  fun _ _ _ _ _ _ _ ↦ Subsingleton.elim _ _

private lemma intEvacPerm_involutive {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    LinearExtension.intEvacPerm j k * LinearExtension.intEvacPerm j k = 1 := by
  ext u; change LinearExtension.intEvacPerm j k (LinearExtension.intEvacPerm j k u) = u
  rw [LinearExtension.intEvacPerm_apply hj hjk, LinearExtension.intEvacPerm_apply hj hjk]
  split_ifs <;> omega

private lemma swap_comm_intEvacPerm {i j k : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) :
    Equiv.swap i (i + 1) * LinearExtension.intEvacPerm j k =
      LinearExtension.intEvacPerm j k * Equiv.swap i (i + 1) := by
  have hj1 : 1 ≤ j := by omega
  ext u
  change Equiv.swap i (i + 1) (LinearExtension.intEvacPerm j k u) =
    LinearExtension.intEvacPerm j k (Equiv.swap i (i + 1) u)
  rw [LinearExtension.intEvacPerm_apply hj1 hjk, LinearExtension.intEvacPerm_apply hj1 hjk]
  by_cases hju : j ≤ u ∧ u ≤ k
  · rw [ite_eq_left hju, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), ite_eq_left hju]
  · rw [ite_eq_right hju]
    have hnj : ¬ (j ≤ Equiv.swap i (i + 1) u ∧ Equiv.swap i (i + 1) u ≤ k) := by
      by_cases h1 : u = i
      · subst h1; rw [Equiv.swap_apply_left]; omega
      · by_cases h2 : u = i + 1
        · subst h2; rw [Equiv.swap_apply_right]; omega
        · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [ite_eq_right hnj]

private lemma swap_intEvacPerm_invariants {i j k : ℕ} (hij : i + 1 < j) (hjk : j < k) (u : ℕ) :
    (Equiv.swap i (i + 1) (LinearExtension.intEvacPerm j k u) < j ↔ u < j) ∧
      ((j ≤ Equiv.swap i (i + 1) (LinearExtension.intEvacPerm j k u) ∧
          Equiv.swap i (i + 1) (LinearExtension.intEvacPerm j k u) ≤ k) ↔
        (j ≤ u ∧ u ≤ k)) := by
  rw [LinearExtension.intEvacPerm_apply (by omega) hjk]
  by_cases hju : j ≤ u ∧ u ≤ k
  · rw [ite_eq_left hju, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; omega
  · rw [ite_eq_right hju]
    by_cases hui : u = i
    · subst hui; rw [Equiv.swap_apply_left]; omega
    · by_cases hui1 : u = i + 1
      · subst hui1; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hui hui1]; exact ⟨Iff.rfl, Iff.rfl⟩

private lemma sumFst_cactus_sq_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (hP : IsLECactus P)
    {i j k : ℕ} (hi : 1 ≤ i) (hij : i + 1 < j) (hjk : j < k) (hk : k ≤ Nat.card (P ⊕ Q))
    (f : LinearExtension (P ⊕ Q)) :
    LinearExtension.sumFst (LinearExtension.benderKnuth i
      (LinearExtension.intervalEvacuation j k (LinearExtension.benderKnuth i
        (LinearExtension.intervalEvacuation j k f)))) =
      LinearExtension.sumFst f := by
  open LinearExtension in
  have hj1 : 1 ≤ j := by omega
  have hi_lt : i < Nat.card (P ⊕ Q) := by omega
  set S := inlLabelSet f
  set f₁ := intervalEvacuation j k f
  set f₂ := benderKnuth i f₁
  set f₃ := intervalEvacuation j k f₂
  have hS1 : inlLabelSet f₁ = S.map (intEvacPerm j k).toEmbedding :=
    inlLabelSet_intervalEvacuation hj1 hjk hk f
  have hS2 : inlLabelSet f₂ = (inlLabelSet f₁).map (Equiv.swap i (i + 1)).toEmbedding :=
    inlLabelSet_benderKnuth hi hi_lt f₁
  have hS2_comp : inlLabelSet f₂ = S.map (Equiv.swap i (i + 1) * intEvacPerm j k).toEmbedding := by
    rw [hS2, hS1, Finset.map_map]; rfl
  have hS3 : inlLabelSet f₃ = S.map (Equiv.swap i (i + 1)).toEmbedding := by
    rw [inlLabelSet_intervalEvacuation hj1 hjk hk f₂, hS2_comp, Finset.map_map]
    have hperm : intEvacPerm j k * (Equiv.swap i (i + 1) * intEvacPerm j k) =
        Equiv.swap i (i + 1) := by
      rw [← mul_assoc, ← swap_comm_intEvacPerm hi hij hjk, mul_assoc,
        intEvacPerm_involutive hj1 hjk, mul_one]
    have hemb : (Equiv.swap i (i + 1) * intEvacPerm j k).toEmbedding.trans
        (intEvacPerm j k).toEmbedding = (Equiv.swap i (i + 1)).toEmbedding := by
      ext u; exact congr_arg (fun σ : Equiv.Perm ℕ ↦ σ u) hperm
    rw [hemb]
  have hmem_lt_j : ∀ {G : Finset ℕ} {u : ℕ}, u < j →
      (u ∈ G.map (intEvacPerm j k).toEmbedding ↔ u ∈ G) := fun {G u} huj ↦ by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨v, hv, hvu⟩ ↦ ?_, fun hu ↦ ⟨u, hu, ?_⟩⟩
    · rw [intEvacPerm_apply hj1 hjk] at hvu
      have : v = u := by split_ifs at hvu <;> omega
      rwa [← this]
    · rw [intEvacPerm_apply hj1 hjk]; split_ifs <;> omega
  have hboth1 : (i ∈ inlLabelSet f₁ ∧ i + 1 ∈ inlLabelSet f₁) ↔ (i ∈ S ∧ i + 1 ∈ S) := by
    rw [hS1, hmem_lt_j (by omega), hmem_lt_j (by omega)]
  have hboth3 : (i ∈ inlLabelSet f₃ ∧ i + 1 ∈ inlLabelSet f₃) ↔ (i ∈ S ∧ i + 1 ∈ S) := by
    rw [hS3]; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨⟨v1, hv1, hv1_eq⟩, ⟨v2, hv2, hv2_eq⟩⟩ ↦ ?_, fun ⟨hiS, hi1S⟩ ↦ ?_⟩
    · have hv1' : v1 = i + 1 := by simpa using congr_arg (Equiv.swap i (i + 1)) hv1_eq
      have hv2' : v2 = i := by simpa using congr_arg (Equiv.swap i (i + 1)) hv2_eq
      exact ⟨hv2' ▸ hv2, hv1' ▸ hv1⟩
    · exact ⟨⟨i + 1, hi1S, Equiv.swap_apply_right _ _⟩, ⟨i, hiS, Equiv.swap_apply_left _ _⟩⟩
  have ha2 : ((inlLabelSet f₂).filter (· < j)).card = (S.filter (· < j)).card := by
    rw [hS2_comp, card_filter_map_perm]; congr 1; apply Finset.filter_congr; intro u _
    exact (swap_intEvacPerm_invariants hij hjk u).1
  have hb2 : ((inlLabelSet f₂).filter fun u ↦ j ≤ u ∧ u ≤ k).card =
      (S.filter fun u ↦ j ≤ u ∧ u ≤ k).card := by
    rw [hS2_comp, card_filter_map_perm]; congr 1; apply Finset.filter_congr; intro u _
    exact (swap_intEvacPerm_invariants hij hjk u).2
  set a := (S.filter (· < j)).card
  set b := (S.filter fun u ↦ j ≤ u ∧ u ≤ k).card
  set i' := (S.filter (· ≤ i)).card
  have hi'_f1 : ((inlLabelSet f₁).filter (· ≤ i)).card = i' := by
    rw [hS1, card_filter_map_perm]; congr 1; apply Finset.filter_congr; intro u _
    rw [intEvacPerm_apply hj1 hjk]; split_ifs <;> omega
  rw [sumFst_benderKnuth i f₃]
  have hf3_sum : sumFst f₃ =
      if b ≤ 1 then sumFst f₂ else intervalEvacuation (a + 1) (a + b) (sumFst f₂) := by
    simpa only [ha2, hb2] using sumFst_intervalEvacuation hj1 hjk hk f₂
  have hf2_sum : sumFst f₂ =
      if i ∈ S ∧ i + 1 ∈ S then benderKnuth i' (sumFst f₁) else sumFst f₁ := by
    by_cases hb0 : i ∈ S ∧ i + 1 ∈ S
    · rw [sumFst_benderKnuth i f₁, ite_eq_left (hboth1.mpr hb0), ite_eq_left hb0, hi'_f1]
    · rw [sumFst_benderKnuth i f₁, ite_eq_right (mt hboth1.mp hb0), ite_eq_right hb0]
  have hf1_sum : sumFst f₁ =
      if b ≤ 1 then sumFst f else intervalEvacuation (a + 1) (a + b) (sumFst f) :=
    sumFst_intervalEvacuation hj1 hjk hk f
  by_cases hboth : i ∈ S ∧ i + 1 ∈ S
  · have hS3_eq : inlLabelSet f₃ = S := by rw [hS3]; exact map_swap_eq_self hboth.1 hboth.2
    rw [ite_eq_left (hboth3.mpr hboth), hS3_eq]
    rw [ite_eq_left hboth] at hf2_sum
    by_cases hb : b ≤ 1
    · rw [ite_eq_left hb] at hf3_sum hf1_sum
      rw [hf3_sum, hf2_sum, hf1_sum, benderKnuth_apply_apply]
    · rw [ite_eq_right hb] at hf3_sum hf1_sum
      rw [hf3_sum, hf2_sum, hf1_sum]
      have hi'1 : 1 ≤ i' := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hboth.1, le_rfl⟩⟩
      have hi'_lt_a : i' + 1 ≤ a := by
        have hsub : insert (i + 1) (S.filter (· ≤ i)) ⊆ S.filter (· < j) := fun u hu ↦
          (Finset.mem_insert.mp hu).elim (fun heq ↦ heq ▸ Finset.mem_filter.mpr ⟨hboth.2, hij⟩)
            (fun hu' ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu').1,
              by have := (Finset.mem_filter.mp hu').2; omega⟩)
        calc i' + 1 = (insert (i + 1) (S.filter (· ≤ i))).card :=
              (Finset.card_insert_of_notMem (by simp)).symm
          _ ≤ a := Finset.card_le_card hsub
      have hab_le : a + b ≤ Nat.card P := by
        have hsub : (S.filter (· < j)) ∪ (S.filter fun u ↦ j ≤ u ∧ u ≤ k) ⊆ S := fun u hu ↦
          (Finset.mem_union.mp hu).elim (fun h1 ↦ (Finset.mem_filter.mp h1).1)
            (fun h2 ↦ (Finset.mem_filter.mp h2).1)
        have hdisj : Disjoint (S.filter (· < j)) (S.filter fun u ↦ j ≤ u ∧ u ≤ k) :=
          Finset.disjoint_left.mpr fun u h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
        calc a + b = ((S.filter (· < j)) ∪ (S.filter fun u ↦ j ≤ u ∧ u ≤ k)).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ S.card := Finset.card_le_card hsub
          _ = Nat.card P := card_inlLabelSet f
      exact congr_arg (fun σ : Equiv.Perm (LinearExtension P) ↦ σ (sumFst f))
        (hP hi'1 (by omega : i' + 1 < a + 1) (by omega : a + 1 < a + b) hab_le)
  · rw [ite_eq_right (mt hboth3.mp hboth)]; rw [ite_eq_right hboth] at hf2_sum
    by_cases hb : b ≤ 1
    · rw [ite_eq_left hb] at hf3_sum hf1_sum; rw [hf3_sum, hf2_sum, hf1_sum]
    · rw [ite_eq_right hb] at hf3_sum hf1_sum
      rw [hf3_sum, hf2_sum, hf1_sum, intervalEvacuation_apply_apply]

/-- **Binary Disjoint-Union Closure of LE-Cactus Posets**: if `P` and `Q` are finite LE-cactus
posets, then their disjoint union `P ⊕ Q` is LE-cactus. -/
theorem IsLECactus.sum {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Finite P] [Finite Q]
    (hP : IsLECactus P) (hQ : IsLECactus Q) : IsLECactus (P ⊕ Q) := by
  intro i j k hi hij hjk hk; ext f u
  let g := LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
    (LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k f)))
  suffices g = f from congr_arg (fun h ↦ h.toEquiv u) this
  refine LinearExtension.eq_of_inlLabelSet_eq_of_sumFst_eq_of_sumSnd_eq ?_ ?_ ?_
  · open LinearExtension in
    have hj1 : 1 ≤ j := by omega
    have hi_lt : i < Nat.card (P ⊕ Q) := by omega
    dsimp only [g]
    rw [inlLabelSet_benderKnuth hi hi_lt, inlLabelSet_intervalEvacuation hj1 hjk hk,
      inlLabelSet_benderKnuth hi hi_lt, inlLabelSet_intervalEvacuation hj1 hjk hk,
      Finset.map_map, Finset.map_map, Finset.map_map]
    have hperm : Equiv.swap i (i + 1) *
        (intEvacPerm j k * (Equiv.swap i (i + 1) * intEvacPerm j k)) = 1 := by
      rw [← mul_assoc (intEvacPerm j k), ← swap_comm_intEvacPerm hi hij hjk,
        mul_assoc (Equiv.swap i (i + 1)), intEvacPerm_involutive hj1 hjk, mul_one,
        Equiv.swap_mul_self]
    have hemb : (intEvacPerm j k).toEmbedding.trans
        ((Equiv.swap i (i + 1)).toEmbedding.trans
          ((intEvacPerm j k).toEmbedding.trans (Equiv.swap i (i + 1)).toEmbedding)) =
        Function.Embedding.refl ℕ := by
      ext v; exact congr_arg (fun σ : Equiv.Perm ℕ ↦ σ v) hperm
    rw [hemb, Finset.map_refl]
  · exact sumFst_cactus_sq_eq hP hi hij hjk hk f
  · rw [LinearExtension.sumSnd_def, LinearExtension.sumSnd_def]
    let e := _root_.OrderIso.sumComm P Q
    have hcard : Nat.card (P ⊕ Q) = Nat.card (Q ⊕ P) := Nat.card_congr e.toEquiv
    have heq : OrderIso.linearExtensionCongr e g =
        LinearExtension.benderKnuth i (LinearExtension.intervalEvacuation j k
          (LinearExtension.benderKnuth i
            (LinearExtension.intervalEvacuation j k (OrderIso.linearExtensionCongr e f)))) := by
      dsimp only [g]
      simp only [LinearExtension.linearExtensionCongr_benderKnuth,
        LinearExtension.linearExtensionCongr_intervalEvacuation]
    rw [heq]
    exact sumFst_cactus_sq_eq hQ hi hij hjk (hcard ▸ hk) (OrderIso.linearExtensionCongr e f)

/-- **Indexed Disjoint-Union Closure of LE-Cactus Posets**: any finite indexed disjoint union
`Σ a : ι, D a` of finite LE-cactus posets is LE-cactus. -/
theorem IsLECactus.sigma {ι : Type*} [Finite ι] {D : ι → Type*}
    [∀ a, PartialOrder (D a)] [∀ a, Finite (D a)] (h : ∀ a, IsLECactus (D a)) :
    IsLECactus (Σ a, D a) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hfinset : ∀ s : Finset ι, IsLECactus (Σ a : {x // x ∈ s}, D a.val) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty =>
      have : IsEmpty (Σ a : {x // x ∈ (∅ : Finset ι)}, D a.val) :=
        ⟨fun x ↦ Finset.notMem_empty x.1.val x.1.property⟩
      exact isLECactus_of_card_le_three (by simp)
    | cons a s ha ih =>
      exact (OrderIso.isLECactus_iff (_root_.OrderIso.sigmaConsOrderIso D ha)).mpr ((h a).sum ih)
  let isoUniv : (Σ a : {x // x ∈ (Finset.univ : Finset ι)}, D a.val) ≃o Σ a : ι, D a :=
    ⟨⟨fun x ↦ ⟨x.1.val, x.2⟩, fun x ↦ ⟨⟨x.1, Finset.mem_univ x.1⟩, x.2⟩, fun _ ↦ rfl, fun _ ↦
        rfl⟩, by
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩
      exact ⟨fun hr ↦ by rcases hr with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle,
        fun hr ↦ by rcases hr with ⟨_, _, _, hle⟩; exact Sigma.LE.fiber _ _ _ hle⟩⟩
  exact (OrderIso.isLECactus_iff isoUniv).mp (hfinset Finset.univ)

/-- Every finite indexed disjoint union of finite chains is LE-cactus. -/
theorem isLECactus_sigma_of_linearOrder {ι : Type*} [Finite ι] (D : ι → Type*)
    [∀ a, LinearOrder (D a)] [∀ a, Finite (D a)] : IsLECactus (Σ a, D a) :=
  IsLECactus.sigma fun a ↦ isLECactus_of_linearOrder (D a)

/-- Every finite discrete antichain poset `PaperLib.Order.AntichainPoset α` is LE-cactus. -/
theorem isLECactus_antichainPoset (α : Type*) [Finite α] :
    IsLECactus (PaperLib.Order.AntichainPoset α) := by
  let iso : PaperLib.Order.AntichainPoset α ≃o Σ _ : α, PUnit.{1} :=
    ⟨⟨fun x ↦ ⟨x.toDiscrete, PUnit.unit⟩, fun y ↦ PaperLib.Order.AntichainPoset.ofDiscrete y.1,
      fun ⟨_⟩ ↦ rfl, fun ⟨_, ⟨⟩⟩ ↦ rfl⟩,
      by rintro ⟨_⟩ ⟨_⟩; simp [Sigma.le_def, PaperLib.Order.AntichainPoset.le_iff]⟩
  exact (OrderIso.isLECactus_iff iso).mpr (isLECactus_sigma_of_linearOrder fun _ ↦ PUnit.{1})

private lemma natCard_nPoset : Nat.card PaperLib.Order.NPoset = 4 := by
  rw [Nat.card_congr PaperLib.Order.NPoset.equivFin, Nat.card_fin]
private noncomputable def mkNPosetLE (w : Fin 4 ≃ Fin 4)
    (hw : ∀ i j : Fin 4,
      PaperLib.Order.NPoset.of (w i) ≤ PaperLib.Order.NPoset.of (w j) → i ≤ j) :
    LinearExtension PaperLib.Order.NPoset :=
  ⟨(finCongr natCard_nPoset).trans (w.trans PaperLib.Order.NPoset.equivFin.symm),
    fun u v huv ↦ Fin.le_def.mpr (Fin.le_def.mp (hw (finCongr natCard_nPoset u)
      (finCongr natCard_nPoset v) huv))⟩

/-- The four-element fence `PaperLib.Order.NPoset` is *not* LE-cactus: the cactus element
`(t_1 * q_{3,4}) ^ 2` moves the canonical linear extension `(0, 1, 2, 3)` to `(1, 3, 0, 2)`. -/
theorem not_isLECactus_nPoset : ¬ IsLECactus PaperLib.Order.NPoset := by
  open LinearExtension in
  let w₄ : Fin 4 ≃ Fin 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
  let L₁ := mkNPosetLE (Equiv.refl _) (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  let L₂ := mkNPosetLE (Equiv.swap 2 3) (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  let L₃ := mkNPosetLE (Equiv.swap 0 1) (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  let L₄ := mkNPosetLE w₄ (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  let L₅ := mkNPosetLE ((Equiv.swap 1 2).trans w₄)
    (by intro i j; fin_cases i <;> fin_cases j <;> decide)
  have hb_in : ∀ {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 4)
      (La Lb : LinearExtension PaperLib.Order.NPoset),
      ¬ (La.toEquiv ⟨r - 1, by rw [natCard_nPoset]; omega⟩ ≤
          La.toEquiv ⟨r, natCard_nPoset.symm ▸ hr2⟩) →
      (∀ m : Fin 4, La.toEquiv (Equiv.swap ⟨r - 1, by rw [natCard_nPoset]; omega⟩
        ⟨r, natCard_nPoset.symm ▸ hr2⟩ ⟨m.val, natCard_nPoset.symm ▸ m.isLt⟩) =
        Lb.toEquiv ⟨m.val, natCard_nPoset.symm ▸ m.isLt⟩) → benderKnuth r La = Lb :=
    fun hr1 hr2 La Lb hinc heq ↦ ext_toEquiv fun u ↦ by
      rw [benderKnuth_apply_of_incomparable hr1 (natCard_nPoset.symm ▸ hr2) La hinc,
        Equiv.trans_apply]
      exact heq ⟨u.val, natCard_nPoset ▸ u.isLt⟩
  have hb_cp : ∀ {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 4)
      (La : LinearExtension PaperLib.Order.NPoset),
      La.toEquiv ⟨r - 1, by rw [natCard_nPoset]; omega⟩ ≤
        La.toEquiv ⟨r, natCard_nPoset.symm ▸ hr2⟩ → benderKnuth r La = La :=
    fun hr1 hr2 La hc ↦ benderKnuth_apply_of_comparable hr1 (natCard_nPoset.symm ▸ hr2) La hc
  have ht1_1 : benderKnuth 1 L₁ = L₃ :=
    hb_in le_rfl (by decide) L₁ L₃ (by decide) (fun m ↦ by fin_cases m <;> rfl)
  have ht1_2 : benderKnuth 1 L₂ = L₄ :=
    hb_in le_rfl (by decide) L₂ L₄ (by decide) (fun m ↦ by fin_cases m <;> rfl)
  have ht1_3 : benderKnuth 1 L₃ = L₁ := by rw [← ht1_1, benderKnuth_apply_apply]
  have ht1_4 : benderKnuth 1 L₄ = L₂ := by rw [← ht1_2, benderKnuth_apply_apply]
  have ht1_5 : benderKnuth 1 L₅ = L₅ := hb_cp le_rfl (by decide) L₅ (by decide)
  have ht2_1 : benderKnuth 2 L₁ = L₁ := hb_cp (by decide) (by decide) L₁ (by decide)
  have ht2_2 : benderKnuth 2 L₂ = L₂ := hb_cp (by decide) (by decide) L₂ (by decide)
  have ht2_3 : benderKnuth 2 L₃ = L₃ := hb_cp (by decide) (by decide) L₃ (by decide)
  have ht2_4 : benderKnuth 2 L₄ = L₅ :=
    hb_in (by decide) (by decide) L₄ L₅ (by decide) (fun m ↦ by fin_cases m <;> rfl)
  have ht2_5 : benderKnuth 2 L₅ = L₄ := by rw [← ht2_4, benderKnuth_apply_apply]
  have ht3_1 : benderKnuth 3 L₁ = L₂ :=
    hb_in (by decide) (by decide) L₁ L₂ (by decide) (fun m ↦ by fin_cases m <;> rfl)
  have ht3_3 : benderKnuth 3 L₃ = L₄ :=
    hb_in (by decide) (by decide) L₃ L₄ (by decide) (fun m ↦ by fin_cases m <;> rfl)
  have ht3_5 : benderKnuth 3 L₅ = L₅ := hb_cp (by decide) (by decide) L₅ (by decide)
  have hev3 : ∀ L : LinearExtension PaperLib.Order.NPoset,
      evacuation 3 L = benderKnuth 1 (benderKnuth 2
        (benderKnuth 1 (benderKnuth 3 (benderKnuth 2 (benderKnuth 1 L))))) := fun _ ↦ rfl
  have hq3_1 : evacuation 3 L₁ = L₄ := by rw [hev3, ht1_1, ht2_3, ht3_3, ht1_4, ht2_2, ht1_2]
  have hq3_4 : evacuation 3 L₄ = L₁ := by rw [← hq3_1, evacuation_apply_apply]
  have hq3_2 : evacuation 3 L₂ = L₂ := by rw [hev3, ht1_2, ht2_4, ht3_5, ht1_5, ht2_5, ht1_4]
  have hq3_3 : evacuation 3 L₃ = L₅ := by rw [hev3, ht1_3, ht2_1, ht3_1, ht1_2, ht2_4, ht1_5]
  have hq34 : ∀ L : LinearExtension PaperLib.Order.NPoset,
      intervalEvacuation 3 4 L = evacuation 3 (benderKnuth 1 (evacuation 3 L)) := fun _ ↦ rfl
  have hq34_1 : intervalEvacuation 3 4 L₁ = L₂ := by rw [hq34, hq3_1, ht1_4, hq3_2]
  have hq34_4 : intervalEvacuation 3 4 L₄ = L₅ := by rw [hq34, hq3_4, ht1_1, hq3_3]
  intro hcac
  have hfix := congr_arg (fun σ : Equiv.Perm (LinearExtension PaperLib.Order.NPoset) ↦ σ L₁)
    (hcac (i := 1) (j := 3) (k := 4) le_rfl (by decide) (by decide) (by rw [natCard_nPoset]))
  change benderKnuth 1 (intervalEvacuation 3 4
    (benderKnuth 1 (intervalEvacuation 3 4 L₁))) = L₁ at hfix
  rw [hq34_1, ht1_2, hq34_4, ht1_5] at hfix
  exact absurd (congr_arg (fun L : LinearExtension PaperLib.Order.NPoset ↦
    L.toEquiv ⟨0, by rw [natCard_nPoset]; decide⟩) hfix) (by decide)

end LECactus

end PaperLib.Order
