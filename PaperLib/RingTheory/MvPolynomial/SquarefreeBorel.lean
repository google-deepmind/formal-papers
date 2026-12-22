module

public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Square-Free Borel Ideals, Minimal Primes, Submatrix Reduction, and Lex Ideals

Combinatorics and commutative algebra for square-free Borel moves, square-free Borel ideals,
principal square-free Borel ideals, minimal and associated primes of principal square-free Borel
ideals (Francisco–Mermin–Schweig), submatrix reduction for the Waldschmidt linear program
(CKSV), and square-free lex-segment ideals over `MvPolynomial (Fin n) R`.

## Main declarations

- `MvPolynomial.sfBorelStep`, `MvPolynomial.IsSquarefreeBorelMove`,
  `MvPolynomial.isSquarefreeBorelMove_iff_orderEmb`,
  `MvPolynomial.isSquarefreeBorelMove_iff_filter_card`, `MvPolynomial.IsMonomialBorelMove`,
  `MvPolynomial.isMonomialBorelMove_iff_isSquarefreeBorelMove`,
  `MvPolynomial.isSquarefreeBorelMove_Icc_iff`,
  `MvPolynomial.card_filter_isSquarefreeBorelMove_Icc`,
  `MvPolynomial.card_filter_isSquarefreeBorelMove_Icc_subset_disjoint`
- `MvPolynomial.sfBorelIdeal`, `MvPolynomial.sfPrincipalBorelIdeal`,
  `MvPolynomial.isSquarefreeMonomialIdeal_sfBorelIdeal`,
  `MvPolynomial.isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal`,
  `MvPolynomial.squarefreeMonomial_mem_sfBorelIdeal_iff`, `MvPolynomial.sfBorelIdeal_mono`,
  `MvPolynomial.sfPrincipalBorelIdeal_le_iff`, `MvPolynomial.borelSup`, `MvPolynomial.borelInf`
- `MvPolynomial.tailInterval`, `MvPolynomial.sfPrincipalBorelIdeal_le_coordVarIdeal_iff`,
  `MvPolynomial.mem_minimalPrimes_sfPrincipalBorelIdeal_iff`,
  `MvPolynomial.mem_associatedPrimes_sfPrincipalBorelIdeal_iff`, `MvPolynomial.IsGapIndex`,
  `MvPolynomial.sfBorelIdeal_range_tailInterval_eq_gap`,
  `MvPolynomial.coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex`
- `MvPolynomial.forall_le_sum_of_monotone_submatrix`, `MvPolynomial.sfLexIdeal`,
  `MvPolynomial.isSquarefreeMonomialIdeal_sfLexIdeal`,
  `MvPolynomial.squarefreeMonomial_mem_sfLexIdeal_iff`, `MvPolynomial.sfLexIdeal_antitone`,
  `MvPolynomial.finset_lex_le_iff`, `MvPolynomial.initSegmentFinset`,
  `MvPolynomial.tailSegmentFinset`,
  `MvPolynomial.sfPrincipalBorelIdeal_initSegmentFinset_le_sfLexIdeal`,
  `MvPolynomial.sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset`,
  `MvPolynomial.sfPrincipalBorelWitness_minimalPrimes`,
  `MvPolynomial.sfPrincipalBorelWitness_submatrix_sum`, `MvPolynomial.sfLexWitness_sandwich`

## References

* Ajay Kumar, Rajiv Kumar, Paramhans Kushwaha, *The Waldschmidt constant of square-free
  principal Borel ideals*, arXiv:2609.32524 (2026) (source licensed under CC BY 4.0).
-/
@[expose] public section
namespace MvPolynomial
open scoped MonomialOrder

/-! ### 1. Squarefree Borel moves, monomial Borel moves, and interval counting -/

section BorelMoves
private lemma strictMono_nat_le {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f) (r : Fin k) :
    r.val ≤ f r := by
  rcases r with ⟨r, hr⟩; induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    exact Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt hr)).trans_lt (hf (Nat.lt_succ_self r)))
private lemma strictMono_nat_add_le {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f)
    {q r : Fin k} (hqr : q ≤ r) : f q + (r.val - q.val) ≤ f r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hqr)
  have hdr : r.val - q.val = d := by omega
  rw [hdr]; clear hqr hdr
  induction d generalizing r with
  | zero => have h : q = r := Fin.ext (by omega); subst h; simp
  | succ d ih =>
    have hr2 := r.isLt; have hr1 : q.val + d < k := by omega
    have ih' := ih (r := ⟨q.val + d, hr1⟩) (by simp)
    have hlt2 := hf (show (⟨q.val + d, hr1⟩ : Fin k) < r from Fin.lt_def.mpr (by simp; omega))
    omega
private lemma orderEmbOfFin_eq_of_eq {n k₁ k₂ : ℕ} (s₁ s₂ : Finset (Fin n))
    (hs : s₁ = s₂) (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂)
    {i₁ : Fin k₁} {i₂ : Fin k₂} (hi : i₁.val = i₂.val) :
    s₁.orderEmbOfFin h₁ i₁ = s₂.orderEmbOfFin h₂ i₂ := by
  subst hs h₁ h₂; exact congrArg (s₁.orderEmbOfFin rfl) (Fin.ext hi)
private lemma min'_Icc_fin {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).min' (Finset.nonempty_Icc.mpr hab) = a :=
  le_antisymm (Finset.min'_le _ a (Finset.left_mem_Icc.mpr hab))
    (Finset.le_min' (Finset.Icc a b) (Finset.nonempty_Icc.mpr hab) a
      fun _ hy ↦ (Finset.mem_Icc.mp hy).1)
private lemma orderEmbOfFin_Icc {n : ℕ} (a b : Fin n) (hab : a ≤ b)
    (r : Fin (Finset.Icc a b).card) :
    ((Finset.Icc a b).orderEmbOfFin rfl r).val = a.val + r.val := by
  let k := (Finset.Icc a b).card; let g : Fin k → Fin n := fun q ↦
    ⟨a.val + q.val, by have hq := q.isLt; simp only [k, Fin.card_Icc] at hq; omega⟩
  have hg_mono : StrictMono g := fun _ _ hq ↦
    Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hq) a.val)
  have hg_mem : ∀ q, g q ∈ Finset.Icc a b := fun q ↦
    Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by dsimp only [g]; omega),
      Fin.le_def.mpr (by
        have hq := q.isLt; simp only [k, Fin.card_Icc] at hq; dsimp only [g]; omega)⟩
  exact congrArg Fin.val (congrFun (Finset.orderEmbOfFin_unique rfl hg_mem hg_mono) r).symm
private lemma card_filter_le_orderEmbOfFin {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    (σ.filter (· ≤ σ.orderEmbOfFin rfl r)).card = r.val + 1 := by
  let f := σ.orderEmbOfFin rfl; rw [show σ.filter (· ≤ f r) = (Finset.Iic r).image f by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    refine ⟨fun ⟨hx, hxr⟩ ↦ ?_,
      fun ⟨q, hqr, hqx⟩ ↦ hqx ▸ ⟨Finset.orderEmbOfFin_mem σ rfl q, f.monotone hqr⟩⟩
    obtain ⟨q, rfl⟩ : x ∈ Set.range f :=
      (Finset.range_orderEmbOfFin σ rfl).symm ▸ Finset.mem_coe.mpr hx
    exact ⟨q, f.le_iff_le.mp hxr, rfl⟩, Finset.card_image_of_injective _ f.injective, Fin.card_Iic]
private lemma lt_orderEmbOfFin_of_card_filter_le {n : ℕ} (τ : Finset (Fin n))
    (r : Fin τ.card) (k : Fin n) (hk : r.val + 1 ≤ (τ.filter (· ≤ k)).card) :
    τ.orderEmbOfFin rfl r ≤ k := by
  by_contra! hlt; let f := τ.orderEmbOfFin rfl
  have hsub : τ.filter (· ≤ k) ⊆ (Finset.Iio r).image f := fun x hx ↦ by
    rw [Finset.mem_filter] at hx; obtain ⟨q, rfl⟩ : x ∈ Set.range f :=
      (Finset.range_orderEmbOfFin τ rfl).symm ▸ Finset.mem_coe.mpr hx.1
    exact Finset.mem_image.mpr ⟨q, Finset.mem_Iio.mpr (f.lt_iff_lt.mp (hx.2.trans_lt hlt)), rfl⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Fin.card_Iio r).le)
  omega

/-- An elementary square-free Borel step `sfBorelStep σ τ`. -/
def sfBorelStep {n : ℕ} (σ τ : Finset (Fin n)) : Prop :=
  ∃ i j : Fin n, i < j ∧ j ∈ σ ∧ i ∉ σ ∧ τ = insert i (σ.erase j)
/-- Definitional unfolding of `MvPolynomial.sfBorelStep`. -/
lemma sfBorelStep_def {n : ℕ} (σ τ : Finset (Fin n)) : sfBorelStep σ τ =
      (∃ i j : Fin n, i < j ∧ j ∈ σ ∧ i ∉ σ ∧ τ = insert i (σ.erase j)) := rfl
private lemma sfBorelStep_card_eq {n : ℕ} {σ τ : Finset (Fin n)} (h : sfBorelStep σ τ) :
    τ.card = σ.card := by
  obtain ⟨i, j, _, hj, hi, rfl⟩ := h
  rw [Finset.card_insert_of_notMem (fun hm ↦ hi (Finset.mem_of_mem_erase hm)),
    Finset.card_erase_of_mem hj]
  have _hpos : 0 < σ.card := Finset.card_pos.mpr ⟨j, hj⟩; omega
private lemma sfBorelStep_sum_lt {n : ℕ} {σ τ : Finset (Fin n)} (h : sfBorelStep σ τ) :
    ∑ x ∈ τ, x.val < ∑ x ∈ σ, x.val := by
  obtain ⟨i, j, hij, hj, hi, rfl⟩ := h
  have hsum_τ : ∑ x ∈ insert i (σ.erase j), x.val = i.val + ∑ x ∈ σ.erase j, x.val :=
    Finset.sum_insert (fun hm ↦ hi (Finset.mem_of_mem_erase hm))
  have hsum_σ : ∑ x ∈ σ, x.val = j.val + ∑ x ∈ σ.erase j, x.val :=
    (Finset.add_sum_erase σ (fun x : Fin n ↦ x.val) hj).symm
  have hij' : i.val < j.val := hij; omega
private lemma sfBorelStep_filter_card {n : ℕ} {σ τ : Finset (Fin n)} (h : sfBorelStep σ τ)
    (k : Fin n) : (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card := by
  obtain ⟨i, j, hij, hj, hi, rfl⟩ := h; have hi_f : i ∉ (σ.erase j).filter (· ≤ k) :=
    fun hm ↦ hi (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)
  have hj_f : j ∉ (σ.erase j).filter (· ≤ k) :=
    fun hm ↦ Finset.notMem_erase j σ (Finset.mem_filter.mp hm).1
  rw [Finset.filter_insert]; conv_lhs => rw [← Finset.insert_erase hj, Finset.filter_insert]
  by_cases hik : i ≤ k <;> by_cases hjk : j ≤ k
  · rw [ite_eq_left hik, ite_eq_left hjk, Finset.card_insert_of_notMem hi_f,
      Finset.card_insert_of_notMem hj_f]
  · rw [ite_eq_left hik, ite_eq_right hjk, Finset.card_insert_of_notMem hi_f]; exact Nat.le_succ _
  · exact absurd (hij.le.trans hjk) hik
  · rw [ite_eq_right hik, ite_eq_right hjk]

/-- `IsSquarefreeBorelMove τ σ` holds when `τ` is obtained from `σ` by elementary Borel steps. -/
def IsSquarefreeBorelMove {n : ℕ} (τ σ : Finset (Fin n)) : Prop :=
  Relation.ReflTransGen sfBorelStep σ τ
/-- Definitional unfolding of `MvPolynomial.IsSquarefreeBorelMove`. -/
lemma isSquarefreeBorelMove_def {n : ℕ} (τ σ : Finset (Fin n)) :
    IsSquarefreeBorelMove τ σ = Relation.ReflTransGen sfBorelStep σ τ := rfl
/-- Reflexivity of `MvPolynomial.IsSquarefreeBorelMove`. -/
@[refl] theorem IsSquarefreeBorelMove.refl {n : ℕ} (σ : Finset (Fin n)) :
    IsSquarefreeBorelMove σ σ := Relation.ReflTransGen.refl
/-- Transitivity of `MvPolynomial.IsSquarefreeBorelMove`. -/
@[trans] theorem IsSquarefreeBorelMove.trans {n : ℕ} {υ τ σ : Finset (Fin n)}
    (h₁ : IsSquarefreeBorelMove υ τ) (h₂ : IsSquarefreeBorelMove τ σ) :
    IsSquarefreeBorelMove υ σ := Relation.ReflTransGen.trans h₂ h₁
/-- An elementary `sfBorelStep σ τ` gives `IsSquarefreeBorelMove τ σ`. -/
theorem IsSquarefreeBorelMove.of_sfBorelStep {n : ℕ} {σ τ : Finset (Fin n)}
    (h : sfBorelStep σ τ) : IsSquarefreeBorelMove τ σ := Relation.ReflTransGen.single h
/-- Any square-free Borel move preserves cardinality. -/
theorem IsSquarefreeBorelMove.card_eq {n : ℕ} {τ σ : Finset (Fin n)}
    (h : IsSquarefreeBorelMove τ σ) : τ.card = σ.card := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (sfBorelStep_card_eq hstep).trans ih
private theorem isSquarefreeBorelMove_to_filter_card {n : ℕ} {τ σ : Finset (Fin n)}
    (h : IsSquarefreeBorelMove τ σ) :
    τ.card = σ.card ∧ ∀ k : Fin n, (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card := by
  refine ⟨h.card_eq, fun k ↦ ?_⟩
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (sfBorelStep_filter_card hstep k)
private theorem filter_card_to_orderEmb {n : ℕ} {τ σ : Finset (Fin n)} (hcard : τ.card = σ.card)
    (hfilt : ∀ k : Fin n, (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card) :
    ∃ h : τ.card = σ.card,
      ∀ r : Fin τ.card, τ.orderEmbOfFin rfl r ≤ σ.orderEmbOfFin rfl ⟨r.val, h ▸ r.isLt⟩ :=
  ⟨hcard, fun r ↦ lt_orderEmbOfFin_of_card_filter_le τ r
    (σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)
    (card_filter_le_orderEmbOfFin σ ⟨r.val, hcard ▸ r.isLt⟩ ▸
      hfilt (σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩))⟩
private lemma filter_card_le_of_orderEmb {n : ℕ} {τ σ : Finset (Fin n)} (hcard : τ.card = σ.card)
    (hle : ∀ r : Fin τ.card, τ.orderEmbOfFin rfl r ≤ σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)
    (k : Fin n) : (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card := by
  let a := τ.orderEmbOfFin rfl
  let b : Fin τ.card → Fin n := fun r ↦ σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩
  let S : Finset (Fin τ.card) := Finset.univ.filter (fun r ↦ a r ≤ k)
  have hσ_sub : σ.filter (· ≤ k) ⊆ S.image b := fun x hx ↦ by
    obtain ⟨q', rfl⟩ : x ∈ Set.range (σ.orderEmbOfFin rfl) :=
      (Finset.range_orderEmbOfFin σ rfl).symm ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
    exact Finset.mem_image.mpr ⟨⟨q'.val, hcard.symm ▸ q'.isLt⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
        (hle ⟨q'.val, hcard.symm ▸ q'.isLt⟩).trans (Finset.mem_filter.mp hx).2⟩, rfl⟩
  rw [show τ.filter (· ≤ k) = S.image a by
      ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S]
      refine ⟨fun ⟨hx, hxk⟩ ↦ ?_,
        fun ⟨q, hqk, hqx⟩ ↦ hqx ▸ ⟨Finset.orderEmbOfFin_mem τ rfl q, hqk⟩⟩
      obtain ⟨q, rfl⟩ : x ∈ Set.range a :=
        (Finset.range_orderEmbOfFin τ rfl).symm ▸ Finset.mem_coe.mpr hx
      exact ⟨q, hxk, rfl⟩,
    Finset.card_image_of_injective S a.injective]
  exact (Finset.card_le_card hσ_sub).trans Finset.card_image_le
private theorem orderEmb_to_isSquarefreeBorelMove {n : ℕ} {τ σ : Finset (Fin n)}
    (h : ∃ hcard : τ.card = σ.card,
      ∀ r : Fin τ.card, τ.orderEmbOfFin rfl r ≤ σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩) :
    IsSquarefreeBorelMove τ σ := by
  classical
  obtain ⟨hcard, hle⟩ := h; obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ y ∈ σ, y.val = m := ⟨_, rfl⟩
  induction m using Nat.strongRecOn generalizing σ with
  | ind m ih =>
    let a := τ.orderEmbOfFin rfl
    let b : Fin τ.card → Fin n := fun r ↦ σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩
    by_cases heq : ∀ r : Fin τ.card, a r = b r
    · exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
        obtain ⟨r, rfl⟩ := (Finset.range_orderEmbOfFin τ rfl).symm ▸ Finset.mem_coe.mpr hx
        rw [heq r]; exact Finset.orderEmbOfFin_mem σ rfl _) hcard.ge) ▸ IsSquarefreeBorelMove.refl _
    · have hex : ∃ r : ℕ, ∃ hr : r < τ.card, a ⟨r, hr⟩ ≠ b ⟨r, hr⟩ := by
        push Not at heq; obtain ⟨r, hr⟩ := heq; exact ⟨r.val, r.isLt, hr⟩
      let r₀ := Nat.find hex; have hr₀ : r₀ < τ.card := (Nat.find_spec hex).1
      have hne := (Nat.find_spec hex).2
      have hlt : a ⟨r₀, hr₀⟩ < b ⟨r₀, hr₀⟩ := lt_of_le_of_ne (hle ⟨r₀, hr₀⟩) hne
      have ha_not_mem : a ⟨r₀, hr₀⟩ ∉ σ := fun hmem ↦ by
        obtain ⟨q', hbq⟩ : a ⟨r₀, hr₀⟩ ∈ Set.range (σ.orderEmbOfFin rfl) :=
          (Finset.range_orderEmbOfFin σ rfl).symm ▸ Finset.mem_coe.mpr hmem
        let q : Fin τ.card := ⟨q'.val, hcard.symm ▸ q'.isLt⟩
        rcases lt_trichotomy q.val r₀ with hqr | hqr | hqr
        · have hmin := Nat.find_min hex hqr; push Not at hmin
          have hlt_a := a.strictMono (show q < ⟨r₀, hr₀⟩ from Fin.lt_def.mpr hqr)
          have hq_eq : a q = b q := hmin q.isLt
          rw [hq_eq] at hlt_a; exact lt_irrefl _ (hbq ▸ hlt_a)
        · exact hne ((orderEmbOfFin_eq_of_eq σ σ rfl rfl hcard.symm hqr.symm).trans hbq).symm
        · exact lt_irrefl _
            (hlt.trans (hbq ▸ (σ.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hqr)))
      have hb_mem := Finset.orderEmbOfFin_mem σ rfl ⟨r₀, hcard ▸ hr₀⟩
      change b ⟨r₀, hr₀⟩ ∈ σ at hb_mem; let σ' := insert (a ⟨r₀, hr₀⟩) (σ.erase (b ⟨r₀, hr₀⟩))
      have hstep : sfBorelStep σ σ' := ⟨a ⟨r₀, hr₀⟩, b ⟨r₀, hr₀⟩, hlt, hb_mem, ha_not_mem, rfl⟩
      have hcard' : τ.card = σ'.card := hcard.trans (sfBorelStep_card_eq hstep).symm
      have hfilt' : ∀ k : Fin n, (σ'.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card := fun k ↦ by
        let σ₀ := σ.erase (b ⟨r₀, hr₀⟩); have ha_f : a ⟨r₀, hr₀⟩ ∉ σ₀.filter (· ≤ k) :=
          fun hm ↦ ha_not_mem (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)
        have hb_f : b ⟨r₀, hr₀⟩ ∉ σ₀.filter (· ≤ k) :=
          fun hm ↦ Finset.notMem_erase _ σ (Finset.mem_filter.mp hm).1
        have hbase := filter_card_le_of_orderEmb hcard hle k; rw [Finset.filter_insert]
        conv_lhs at hbase => rw [← Finset.insert_erase hb_mem, Finset.filter_insert]
        by_cases hak : a ⟨r₀, hr₀⟩ ≤ k <;> by_cases hbk : b ⟨r₀, hr₀⟩ ≤ k
        · rw [ite_eq_left hak, Finset.card_insert_of_notMem ha_f]
          rw [ite_eq_left hbk, Finset.card_insert_of_notMem hb_f] at hbase; exact hbase
        · rw [ite_eq_left hak, Finset.card_insert_of_notMem ha_f]
          have hσ_le : (σ₀.filter (· ≤ k)).card ≤ r₀ := by
            have h1 := (Finset.card_le_card (show σ.filter (· ≤ k) ⊆
                (Finset.Iio (⟨r₀, hr₀⟩ : Fin τ.card)).image b from fun x hx ↦ by
              obtain ⟨q', rfl⟩ : x ∈ Set.range (σ.orderEmbOfFin rfl) :=
                (Finset.range_orderEmbOfFin σ rfl).symm ▸
                  Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1
              refine Finset.mem_image.mpr
                ⟨⟨q'.val, hcard.symm ▸ q'.isLt⟩, Finset.mem_Iio.mpr ?_, rfl⟩
              by_contra! hrq; exact hbk (((σ.orderEmbOfFin rfl).monotone
                (Fin.le_def.mpr hrq)).trans (Finset.mem_filter.mp hx).2))).trans
              (Finset.card_image_le.trans (Fin.card_Iio _).le)
            conv_lhs at h1 =>
              rw [← Finset.insert_erase hb_mem, Finset.filter_insert, ite_eq_right hbk]
            exact h1
          have hr₀_le : r₀ + 1 ≤ (τ.filter (· ≤ k)).card := by
            have h1 := Finset.card_le_card (show (Finset.Iic (⟨r₀, hr₀⟩ : Fin τ.card)).image a ⊆
                τ.filter (· ≤ k) from fun x hx ↦ by
              obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_filter.mpr
                ⟨Finset.orderEmbOfFin_mem τ rfl q, (a.monotone (Finset.mem_Iic.mp hq)).trans hak⟩)
            rwa [Finset.card_image_of_injective _ a.injective, Fin.card_Iic] at h1
          omega
        · exact absurd (hlt.le.trans hbk) hak
        · rw [ite_eq_right hak]; rw [ite_eq_right hbk] at hbase; exact hbase
      exact Relation.ReflTransGen.head hstep (ih (∑ y ∈ σ', y.val) (hm ▸ sfBorelStep_sum_lt hstep)
        hcard' (filter_card_to_orderEmb hcard' hfilt').2 rfl)
/-- **Sorted-index characterization of square-free Borel moves.** -/
theorem isSquarefreeBorelMove_iff_orderEmb {n : ℕ} {τ σ : Finset (Fin n)} :
    IsSquarefreeBorelMove τ σ ↔ ∃ hcard : τ.card = σ.card,
        ∀ r : Fin τ.card, τ.orderEmbOfFin rfl r ≤ σ.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩ :=
  ⟨fun h ↦ let hfc := isSquarefreeBorelMove_to_filter_card h; filter_card_to_orderEmb hfc.1 hfc.2,
    orderEmb_to_isSquarefreeBorelMove⟩
/-- **Prefix-counting characterization of square-free Borel moves.** -/
theorem isSquarefreeBorelMove_iff_filter_card {n : ℕ} {τ σ : Finset (Fin n)} :
    IsSquarefreeBorelMove τ σ ↔
      τ.card = σ.card ∧ ∀ k : Fin n, (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card :=
  ⟨isSquarefreeBorelMove_to_filter_card,
    fun ⟨hcard, hfilt⟩ ↦ isSquarefreeBorelMove_iff_orderEmb.mpr
      (filter_card_to_orderEmb hcard hfilt)⟩
instance instDecidableRelIsSquarefreeBorelMove {n : ℕ} :
    DecidableRel (@IsSquarefreeBorelMove n) := fun τ σ ↦
  decidable_of_iff
    (τ.card = σ.card ∧ ∀ k : Fin n, (σ.filter (· ≤ k)).card ≤ (τ.filter (· ≤ k)).card)
    isSquarefreeBorelMove_iff_filter_card.symm

/-- Monomial-level Borel move relation. -/
def IsMonomialBorelMove {n : ℕ} (u m : Fin n →₀ ℕ) : Prop := ∃ q : ℕ, ∃ i j : Fin q → Fin n,
    (∀ t, i t < j t) ∧ u + ∑ t, Finsupp.single (j t) 1 = m + ∑ t, Finsupp.single (i t) 1
/-- Definitional unfolding of `MvPolynomial.IsMonomialBorelMove`. -/
lemma isMonomialBorelMove_def {n : ℕ} (u m : Fin n →₀ ℕ) :
    IsMonomialBorelMove u m = (∃ q : ℕ, ∃ i j : Fin q → Fin n,
      (∀ t, i t < j t) ∧ u + ∑ t, Finsupp.single (j t) 1 = m + ∑ t, Finsupp.single (i t) 1) := rfl
/-- Reflexivity of `MvPolynomial.IsMonomialBorelMove`. -/
@[refl] theorem IsMonomialBorelMove.refl {n : ℕ} (m : Fin n →₀ ℕ) :
    IsMonomialBorelMove m m := ⟨0, Fin.elim0, Fin.elim0, fun t ↦ t.elim0, by simp⟩
/-- Transitivity of `MvPolynomial.IsMonomialBorelMove`. -/
@[trans] theorem IsMonomialBorelMove.trans {n : ℕ} {u v m : Fin n →₀ ℕ}
    (h₁ : IsMonomialBorelMove u v) (h₂ : IsMonomialBorelMove v m) : IsMonomialBorelMove u m := by
  obtain ⟨q₁, i₁, j₁, hij₁, heq₁⟩ := h₁; obtain ⟨q₂, i₂, j₂, hij₂, heq₂⟩ := h₂
  refine ⟨q₁ + q₂, Fin.append i₁ i₂, Fin.append j₁ j₂,
    Fin.addCases (fun t₁ ↦ by simpa using hij₁ t₁) (fun t₂ ↦ by simpa using hij₂ t₂), ?_⟩
  rw [Fin.sum_univ_add, Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
  rw [← add_assoc, heq₁, add_right_comm, heq₂, add_assoc, add_comm (∑ x : Fin q₂, _)]
private lemma sum_filter_single_one_eq_ite {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (x : Fin n) :
    ∑ v ∈ Finset.univ.filter P, (Finsupp.single x (1 : ℕ)) v = if P x then 1 else 0 := by
  by_cases hx : P x
  · have hx_mem : x ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    have hzero : ∑ v ∈ (Finset.univ.filter P).erase x, (Finsupp.single x (1 : ℕ)) v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hv)
    rw [ite_eq_left hx, ← Finset.add_sum_erase _ _ hx_mem, Finsupp.single_eq_same, hzero, add_zero]
  · rw [ite_eq_right hx]; exact Finset.sum_eq_zero fun v hv ↦
      Finsupp.single_eq_of_ne (fun hvx : v = x ↦ hx (hvx ▸ (Finset.mem_filter.mp hv).2))
private lemma sum_filter_finset_sum_single_one {n : ℕ} (σ : Finset (Fin n)) (P : Fin n → Prop)
    [DecidablePred P] :
    ∑ v ∈ Finset.univ.filter P, (σ.sum fun x ↦ Finsupp.single x (1 : ℕ)) v = (σ.filter P).card := by
  simp_rw [sum_apply]; rw [Finset.sum_comm]; simp_rw [sum_filter_single_one_eq_ite]
  rw [Finset.sum_boole, Nat.cast_id]

/-- Monomial Borel moves on square-free exponent vectors coincide with square-free Borel moves. -/
theorem isMonomialBorelMove_iff_isSquarefreeBorelMove {n : ℕ} (τ σ : Finset (Fin n)) :
    IsMonomialBorelMove (τ.sum fun v ↦ Finsupp.single v 1)
      (σ.sum fun v ↦ Finsupp.single v 1) ↔ IsSquarefreeBorelMove τ σ := by
  constructor
  · rintro ⟨q, i, j, hij, heq⟩; rw [isSquarefreeBorelMove_iff_filter_card]
    have hsum_P : ∀ (P : Fin n → Prop) [DecidablePred P],
        (τ.filter P).card + ∑ t : Fin q, (if P (j t) then 1 else 0) =
          (σ.filter P).card + ∑ t : Fin q, (if P (i t) then 1 else 0) := fun P _ ↦ by
      have h1 := congrArg (fun f : Fin n →₀ ℕ ↦ ∑ v ∈ Finset.univ.filter P, f v) heq
      simp only [FunLike.coe_add, Pi.add_apply, Finset.sum_add_distrib,
        sum_filter_finset_sum_single_one] at h1
      have hsum_fn : ∀ g : Fin q → Fin n,
          ∑ v ∈ Finset.univ.filter P, (∑ t : Fin q, Finsupp.single (g t) (1 : ℕ)) v =
            ∑ t : Fin q, (if P (g t) then 1 else 0) := fun g ↦ by
        simp_rw [sum_apply]; rw [Finset.sum_comm]; simp_rw [sum_filter_single_one_eq_ite]
      rwa [hsum_fn j, hsum_fn i] at h1
    refine ⟨?_, fun k ↦ ?_⟩
    · have hcard := hsum_P (fun _ ↦ True)
      simp only [Finset.filter_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at hcard; omega
    · have hk := hsum_P (· ≤ k); have hle_sum : ∑ t : Fin q, (if j t ≤ k then 1 else 0) ≤
          ∑ t : Fin q, (if i t ≤ k then 1 else 0) := Finset.sum_le_sum fun t _ ↦ by
        split_ifs with hjk hik hik <;> first | exact le_rfl | exact Nat.zero_le 1 |
          exact absurd ((hij t).le.trans hjk) hik
      omega
  · intro h; induction h with
    | refl => exact IsMonomialBorelMove.refl _
    | tail _ hstep ih =>
      obtain ⟨i, j, hij, hj, hi, rfl⟩ := hstep
      refine IsMonomialBorelMove.trans ⟨1, fun _ ↦ i, fun _ ↦ j, fun _ ↦ hij, ?_⟩ ih
      simp only [Fin.sum_univ_one]
      rw [Finset.sum_insert (fun hm ↦ hi (Finset.mem_of_mem_erase hm)), add_assoc,
        add_comm _ (Finsupp.single j 1),
        Finset.add_sum_erase _ (fun x : Fin n ↦ Finsupp.single x (1 : ℕ)) hj, add_comm]

/-- **Interval characterization of square-free Borel moves.** -/
theorem isSquarefreeBorelMove_Icc_iff {n : ℕ} {a b : Fin n} (hab : a ≤ b) (τ : Finset (Fin n)) :
    IsSquarefreeBorelMove τ (Finset.Icc a b) ↔ τ.card = b.val - a.val + 1 ∧ ∀ x ∈ τ, x ≤ b := by
  have hab' : a.val ≤ b.val := hab; have hb' : b.val < n := b.isLt
  have hIcc_card : (Finset.Icc a b).card = b.val - a.val + 1 := by rw [Fin.card_Icc]; omega
  rw [isSquarefreeBorelMove_iff_orderEmb]; constructor
  · rintro ⟨hcard, hle⟩; refine ⟨hcard.trans hIcc_card, fun x hx ↦ ?_⟩
    obtain ⟨r, rfl⟩ : x ∈ Set.range (τ.orderEmbOfFin rfl) :=
      (Finset.range_orderEmbOfFin τ rfl).symm ▸ hx
    exact (hle r).trans (Finset.mem_Icc.mp (Finset.orderEmbOfFin_mem (Finset.Icc a b) rfl _)).2
  · rintro ⟨hτ_card, hmax⟩
    have hcard : τ.card = (Finset.Icc a b).card := hτ_card.trans hIcc_card.symm
    refine ⟨hcard, fun r ↦ ?_⟩; have hr_lt : r.val < τ.card := r.isLt
    rw [Fin.le_def, orderEmbOfFin_Icc a b hab ⟨r.val, hcard ▸ r.isLt⟩]
    let last : Fin τ.card := ⟨τ.card - 1, Nat.sub_lt (by omega) one_pos⟩
    have hadd := strictMono_nat_add_le (fun q ↦ (τ.orderEmbOfFin rfl q).val)
      (fun _ _ hq ↦ (τ.orderEmbOfFin rfl).strictMono hq) (q := r) (r := last)
      (Fin.le_def.mpr (by simp [last]; omega))
    have hlast_le : (τ.orderEmbOfFin rfl last).val ≤ b.val :=
      hmax _ (Finset.orderEmbOfFin_mem τ rfl last)
    have hlast_val : last.val = b.val - a.val := by simp [last, hτ_card]
    rw [hlast_val] at hadd; exact (by omega : (τ.orderEmbOfFin rfl r).val ≤ a.val + r.val)

/-- **Fixed-subset and disjoint-subset counting formula for Borel moves of an interval.** -/
theorem card_filter_isSquarefreeBorelMove_Icc_subset_disjoint {n : ℕ} {a b : Fin n} (hab : a ≤ b)
    {S T : Finset (Fin n)} (hSb : ∀ x ∈ S, x ≤ b) (hST : Disjoint S T)
    (hScard : S.card ≤ b.val - a.val + 1) : (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (Finset.Icc a b) ∧ S ⊆ τ ∧ Disjoint T τ).card =
      Nat.choose (b.val + 1 - S.card - (T.filter (· ≤ b)).card) (b.val - a.val + 1 - S.card) := by
  let I := Finset.Iic b; let U₀ := I \ (S ∪ T); let k := b.val - a.val + 1 - S.card
  have hSI : S ⊆ I := fun x hx ↦ Finset.mem_Iic.mpr (hSb x hx)
  have hU₀_card : U₀.card = b.val + 1 - S.card - (T.filter (· ≤ b)).card := by
    rw [show U₀ = (I \ S) \ (T.filter (· ≤ b)) by
        ext x; simp only [U₀, I, Finset.mem_sdiff, Finset.mem_union, Finset.mem_Iic,
          Finset.mem_filter]; tauto,
      Finset.card_sdiff_of_subset (fun x hx ↦ Finset.mem_sdiff.mpr
        ⟨Finset.mem_Iic.mpr (Finset.mem_filter.mp hx).2,
          Finset.disjoint_right.mp hST (Finset.mem_filter.mp hx).1⟩),
      Finset.card_sdiff_of_subset hSI, Fin.card_Iic]
  rw [← hU₀_card, ← Finset.card_powersetCard k U₀]
  refine Finset.card_bij (fun τ _ ↦ τ \ S) ?_ ?_ ?_
  · intro τ hτ; rcases Finset.mem_filter.mp hτ with ⟨_, hmove, hSτ, hTτ⟩
    obtain ⟨hcard, hle⟩ := (isSquarefreeBorelMove_Icc_iff hab τ).mp hmove
    rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset hSτ, hcard]
    refine ⟨fun x hx ↦ ?_, rfl⟩; rw [Finset.mem_sdiff] at hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr (hle x hx.1),
      Finset.notMem_union.mpr ⟨hx.2, Finset.disjoint_right.mp hTτ hx.1⟩⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ heq; rw [Finset.mem_filter] at hτ₁ hτ₂
    rw [← Finset.sdiff_union_of_subset hτ₁.2.2.1, ← Finset.sdiff_union_of_subset hτ₂.2.2.1, heq]
  · intro U hU; obtain ⟨hUU₀, hUcard⟩ := Finset.mem_powersetCard.mp hU
    have hUI : U ⊆ I := fun x hx ↦ (Finset.mem_sdiff.mp (hUU₀ hx)).1
    have hUS := Finset.disjoint_left.mpr fun x hx hS ↦
      (Finset.mem_sdiff.mp (hUU₀ hx)).2 (Finset.mem_union_left T hS)
    have hUT := Finset.disjoint_left.mpr fun x hx hT ↦
      (Finset.mem_sdiff.mp (hUU₀ hx)).2 (Finset.mem_union_right S hT)
    refine ⟨U ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
      Finset.subset_union_right, Finset.disjoint_union_right.mpr ⟨hUT.symm, hST.symm⟩⟩,
      Finset.union_sdiff_cancel_right hUS⟩
    rw [isSquarefreeBorelMove_Icc_iff hab]
    exact ⟨by rw [Finset.card_union_of_disjoint hUS, hUcard]; omega,
      fun x hx ↦ Finset.mem_Iic.mp (Finset.union_subset hUI hSI hx)⟩
/-- **Counting formula for square-free Borel moves of an interval.** -/
theorem card_filter_isSquarefreeBorelMove_Icc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦ IsSquarefreeBorelMove τ (Finset.Icc a b)).card =
      Nat.choose (b.val + 1) (b.val - a.val + 1) := by
  simpa using card_filter_isSquarefreeBorelMove_Icc_subset_disjoint hab
    (S := ∅) (T := ∅) (fun _ hx ↦ (Finset.notMem_empty _ hx).elim)
    (Finset.disjoint_empty_left _) (Nat.zero_le _)
end BorelMoves

/-! ### 2. Square-free Borel ideals and lattice operations -/

section BorelIdealsDef
variable (R : Type*) [CommSemiring R]

/-- The square-free Borel ideal `sfBorelIdeal R T`. -/
noncomputable def sfBorelIdeal {n : ℕ} (T : Set (Finset (Fin n))) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span ((squarefreeMonomial R) '' {τ : Finset (Fin n) | ∃ σ ∈ T, IsSquarefreeBorelMove τ σ})
/-- Definitional unfolding of `MvPolynomial.sfBorelIdeal`. -/
lemma sfBorelIdeal_def {n : ℕ} (T : Set (Finset (Fin n))) : sfBorelIdeal R T =
      Ideal.span ((squarefreeMonomial R) ''
        {τ : Finset (Fin n) | ∃ σ ∈ T, IsSquarefreeBorelMove τ σ}) := rfl

/-- The principal square-free Borel ideal `sfPrincipalBorelIdeal R σ = sfBorelIdeal R {σ}`. -/
noncomputable def sfPrincipalBorelIdeal {n : ℕ} (σ : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) R) := sfBorelIdeal R {σ}
/-- Definitional unfolding of `MvPolynomial.sfPrincipalBorelIdeal`. -/
lemma sfPrincipalBorelIdeal_def {n : ℕ} (σ : Finset (Fin n)) :
    sfPrincipalBorelIdeal R σ = sfBorelIdeal R {σ} := rfl
/-- Span representation of `MvPolynomial.sfPrincipalBorelIdeal`. -/
theorem sfPrincipalBorelIdeal_eq_span {n : ℕ} (σ : Finset (Fin n)) : sfPrincipalBorelIdeal R σ =
      Ideal.span ((squarefreeMonomial R) '' {τ : Finset (Fin n) | IsSquarefreeBorelMove τ σ}) := by
  simp [sfPrincipalBorelIdeal_def, sfBorelIdeal_def]
/-- Every square-free Borel ideal `sfBorelIdeal R T` is a square-free monomial ideal. -/
theorem isSquarefreeMonomialIdeal_sfBorelIdeal {n : ℕ} (T : Set (Finset (Fin n))) :
    IsSquarefreeMonomialIdeal (sfBorelIdeal R T) := isSquarefreeMonomialIdeal_span_image _
/-- Every principal square-free Borel ideal is a square-free monomial ideal. -/
theorem isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal {n : ℕ} (σ : Finset (Fin n)) :
    IsSquarefreeMonomialIdeal (sfPrincipalBorelIdeal R σ) :=
  isSquarefreeMonomialIdeal_sfBorelIdeal R {σ}
/-- Every square-free Borel ideal is a monomial ideal. -/
theorem isMonomialIdeal_sfBorelIdeal {n : ℕ} (T : Set (Finset (Fin n))) :
    IsMonomialIdeal (sfBorelIdeal R T) :=
  (isSquarefreeMonomialIdeal_sfBorelIdeal R T).isMonomialIdeal
/-- Every principal square-free Borel ideal is a monomial ideal. -/
theorem isMonomialIdeal_sfPrincipalBorelIdeal {n : ℕ} (σ : Finset (Fin n)) :
    IsMonomialIdeal (sfPrincipalBorelIdeal R σ) :=
  (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal R σ).isMonomialIdeal
private lemma span_squarefreeMonomial_eq_monomial {n : ℕ} (S : Set (Finset (Fin n))) :
    Ideal.span ((squarefreeMonomial R) '' S) =
      Ideal.span ((fun m : Fin n →₀ ℕ ↦ monomial m (1 : R)) ''
        ((fun τ : Finset (Fin n) ↦ τ.sum fun v ↦ Finsupp.single v 1) '' S)) := by
  congr 1; ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
end BorelIdealsDef

/-- Monotonicity of `sfBorelIdeal R`. -/
theorem sfBorelIdeal_mono (R : Type*) [CommSemiring R] {n : ℕ} {T₁ T₂ : Set (Finset (Fin n))}
    (hT : T₁ ⊆ T₂) : sfBorelIdeal R T₁ ≤ sfBorelIdeal R T₂ :=
  Ideal.span_mono (Set.image_mono fun _ ⟨σ, hσ, hmove⟩ ↦ ⟨σ, hT hσ, hmove⟩)
/-- Inclusion of principal square-free Borel ideals along a Borel move. -/
theorem IsSquarefreeBorelMove.sfPrincipalBorelIdeal_le (R : Type*) [CommSemiring R] {n : ℕ}
    {τ σ : Finset (Fin n)} (hmove : IsSquarefreeBorelMove τ σ) :
    sfPrincipalBorelIdeal R τ ≤ sfPrincipalBorelIdeal R σ := by
  rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]
  rintro _ ⟨υ, hυ, rfl⟩; exact Ideal.subset_span ⟨υ, ⟨σ, Set.mem_singleton σ, hυ.trans hmove⟩, rfl⟩

section BorelIdealsMem
variable {R : Type*} [CommSemiring R]
/-- If `σ ∈ T` and `IsSquarefreeBorelMove τ σ`, then `squarefreeMonomial R τ ∈ sfBorelIdeal R T`.
-/
theorem squarefreeMonomial_mem_sfBorelIdeal {n : ℕ} {T : Set (Finset (Fin n))}
    {τ σ : Finset (Fin n)} (hσ : σ ∈ T) (hmove : IsSquarefreeBorelMove τ σ) :
    squarefreeMonomial R τ ∈ sfBorelIdeal R T := Ideal.subset_span ⟨τ, ⟨σ, hσ, hmove⟩, rfl⟩
/-- If `IsSquarefreeBorelMove τ σ`, then
`squarefreeMonomial R τ ∈ sfPrincipalBorelIdeal R σ`. -/
theorem squarefreeMonomial_mem_sfPrincipalBorelIdeal {n : ℕ} {τ σ : Finset (Fin n)}
    (hmove : IsSquarefreeBorelMove τ σ) : squarefreeMonomial R τ ∈ sfPrincipalBorelIdeal R σ :=
  squarefreeMonomial_mem_sfBorelIdeal (Set.mem_singleton σ) hmove
/-- Membership in `sfBorelIdeal R T` over `[Nontrivial R]`. -/
theorem squarefreeMonomial_mem_sfBorelIdeal_iff [Nontrivial R] {n : ℕ}
    {T : Set (Finset (Fin n))} {υ : Finset (Fin n)} : squarefreeMonomial R υ ∈ sfBorelIdeal R T ↔
      ∃ σ ∈ T, ∃ τ : Finset (Fin n), IsSquarefreeBorelMove τ σ ∧ τ ⊆ υ := by
  classical
  rw [sfBorelIdeal_def, span_squarefreeMonomial_eq_monomial R, squarefreeMonomial_eq_monomial,
    mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨τ, ⟨σ, hσ, hmove⟩, rfl⟩, hle⟩ ↦ ⟨σ, hσ, τ, hmove, ?_⟩,
    fun ⟨σ, hσ, τ, hmove, hτυ⟩ ↦ ⟨_, ⟨τ, ⟨σ, hσ, hmove⟩, rfl⟩, ?_⟩⟩
  · rwa [← Finset.coe_subset, ← support_finset_sum_single_one υ, ← finset_sum_single_one_le_iff]
  · rwa [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset]
/-- Equal-cardinality membership in `sfBorelIdeal R T` over `[Nontrivial R]`. -/
theorem squarefreeMonomial_mem_sfBorelIdeal_iff_of_card_eq [Nontrivial R] {n : ℕ}
    {T : Set (Finset (Fin n))} {υ : Finset (Fin n)} (hcard : ∀ σ ∈ T, σ.card = υ.card) :
    squarefreeMonomial R υ ∈ sfBorelIdeal R T ↔ ∃ σ ∈ T, IsSquarefreeBorelMove υ σ := by
  rw [squarefreeMonomial_mem_sfBorelIdeal_iff]; exact ⟨fun ⟨σ, hσ, τ, hmove, hτυ⟩ ↦ ⟨σ, hσ,
      (Finset.eq_of_subset_of_card_le hτυ (hcard σ hσ ▸ hmove.card_eq.symm).le) ▸ hmove⟩,
    fun ⟨σ, hσ, hmove⟩ ↦ ⟨σ, hσ, υ, hmove, Finset.Subset.rfl⟩⟩
private lemma exists_subset_isSquarefreeBorelMove {n : ℕ} {υ τ τ' : Finset (Fin n)}
    (hυτ : υ ⊆ τ) (hmove : IsSquarefreeBorelMove τ' τ) :
    ∃ υ' ⊆ τ', IsSquarefreeBorelMove υ' υ := by
  induction hmove with
  | refl => exact ⟨υ, hυτ, IsSquarefreeBorelMove.refl υ⟩
  | tail _ hstep ih =>
    obtain ⟨υ₁, hυ₁, hm₁⟩ := ih; obtain ⟨i, j, hij, _, hi, rfl⟩ := hstep
    by_cases hjυ : j ∈ υ₁
    · exact ⟨insert i (υ₁.erase j), Finset.insert_subset_insert i (Finset.erase_subset_erase j hυ₁),
        (IsSquarefreeBorelMove.of_sfBorelStep
          ⟨i, j, hij, hjυ, fun hm ↦ hi (hυ₁ hm), rfl⟩).trans hm₁⟩
    · exact ⟨υ₁, (Finset.subset_erase.mpr ⟨hυ₁, hjυ⟩).trans (Finset.subset_insert i _), hm₁⟩

/-- General inclusion criterion for principal square-free Borel ideals over `[Nontrivial R]`. -/
theorem sfPrincipalBorelIdeal_le_iff_exists_subset [Nontrivial R] {n : ℕ} (τ σ : Finset (Fin n)) :
    sfPrincipalBorelIdeal R τ ≤ sfPrincipalBorelIdeal R σ ↔ ∃ υ ⊆ τ, IsSquarefreeBorelMove υ σ := by
  constructor
  · intro hle
    have hmem := hle (squarefreeMonomial_mem_sfPrincipalBorelIdeal (IsSquarefreeBorelMove.refl τ))
    rw [sfPrincipalBorelIdeal_def, squarefreeMonomial_mem_sfBorelIdeal_iff] at hmem
    obtain ⟨_, rfl, υ, hmove, hυτ⟩ := hmem; exact ⟨υ, hυτ, hmove⟩
  · rintro ⟨υ, hυτ, hυσ⟩; rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨τ', hτ', rfl⟩; obtain ⟨υ', hυ'τ', hυ'υ⟩ := exists_subset_isSquarefreeBorelMove hυτ hτ'
    rw [SetLike.mem_coe, sfPrincipalBorelIdeal_def, squarefreeMonomial_mem_sfBorelIdeal_iff]
    exact ⟨σ, Set.mem_singleton σ, υ', hυ'υ.trans hυσ, hυ'τ'⟩
/-- Equal-cardinality inclusion criterion for principal square-free Borel ideals. -/
theorem sfPrincipalBorelIdeal_le_iff [Nontrivial R] {n : ℕ} {τ σ : Finset (Fin n)}
    (hcard : τ.card = σ.card) :
    sfPrincipalBorelIdeal R τ ≤ sfPrincipalBorelIdeal R σ ↔ IsSquarefreeBorelMove τ σ := by
  rw [sfPrincipalBorelIdeal_le_iff_exists_subset]; exact ⟨fun ⟨υ, hυτ, hυσ⟩ ↦
      (Finset.eq_of_subset_of_card_le hυτ (hcard.trans hυσ.card_eq.symm).le) ▸ hυσ,
    fun h ↦ ⟨τ, Finset.Subset.rfl, h⟩⟩
private lemma borelPointwise_spec {n : ℕ} (op : Fin n → Fin n → Fin n)
    (hop : ∀ a₁ a₂ b₁ b₂ : Fin n, a₁ < a₂ → b₁ < b₂ → op a₁ b₁ < op a₂ b₂)
    (σ₁ σ₂ : Finset (Fin n)) (hcard : σ₁.card = σ₂.card) :
    let S := Finset.univ.image fun r : Fin σ₁.card ↦
      op (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)
    ∃ h : S.card = σ₁.card, ∀ r : Fin σ₁.card, S.orderEmbOfFin h r =
        op (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩) := by
  intro S; let f : Fin σ₁.card → Fin n :=
    fun r ↦ op (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)
  have hf : StrictMono f := fun _ _ hqr ↦ hop _ _ _ _
    ((σ₁.orderEmbOfFin rfl).strictMono hqr) ((σ₂.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr hqr))
  have hc : S.card = σ₁.card := by
    dsimp only [S]; rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
      Fintype.card_fin]
  exact ⟨hc, fun r ↦ congrFun (Finset.orderEmbOfFin_unique hc
    (fun q ↦ Finset.mem_image_of_mem f (Finset.mem_univ q)) hf).symm r⟩

/-- Componentwise join `σ₁ ∨ σ₂` of two equal-cardinality subsets `σ₁, σ₂ : Finset (Fin n)`. -/
def borelSup {n : ℕ} (σ₁ σ₂ : Finset (Fin n)) (hcard : σ₁.card = σ₂.card) : Finset (Fin n) :=
  Finset.univ.image fun r : Fin σ₁.card ↦
    max (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)
/-- Componentwise meet `σ₁ ∧ σ₂` of two equal-cardinality subsets `σ₁, σ₂ : Finset (Fin n)`. -/
def borelInf {n : ℕ} (σ₁ σ₂ : Finset (Fin n)) (hcard : σ₁.card = σ₂.card) : Finset (Fin n) :=
  Finset.univ.image fun r : Fin σ₁.card ↦
    min (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩)

/-- Both `σ₁` and `σ₂` are square-free Borel moves of `borelSup σ₁ σ₂ hcard`. -/
theorem isSquarefreeBorelMove_borelSup {n : ℕ} (σ₁ σ₂ : Finset (Fin n))
    (hcard : σ₁.card = σ₂.card) : IsSquarefreeBorelMove σ₁ (borelSup σ₁ σ₂ hcard) ∧
      IsSquarefreeBorelMove σ₂ (borelSup σ₁ σ₂ hcard) := by
  obtain ⟨hc, hemb⟩ := borelPointwise_spec max (fun _ _ _ _ h₁ h₂ ↦ max_lt_max h₁ h₂) σ₁ σ₂ hcard
  have hc' : (borelSup σ₁ σ₂ hcard).card = σ₁.card := hc
  have hemb' : ∀ r : Fin σ₁.card, (borelSup σ₁ σ₂ hcard).orderEmbOfFin hc' r =
      max (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩) := hemb
  rw [isSquarefreeBorelMove_iff_orderEmb, isSquarefreeBorelMove_iff_orderEmb]
  refine ⟨⟨hc'.symm, fun r ↦ ?_⟩, ⟨hcard.symm.trans hc'.symm, fun r ↦ ?_⟩⟩
  · rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hc'
      (i₁ := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hc'.symm⟩) (i₂ := r) rfl, hemb']
    exact le_max_left _ _
  · rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hc'
      (i₁ := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt (hcard.symm.trans hc'.symm)⟩)
      (i₂ := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hcard.symm⟩) rfl, hemb']; exact le_max_right _ _
/-- `borelInf σ₁ σ₂ hcard` is a square-free Borel move of both `σ₁` and `σ₂`. -/
theorem borelInf_isSquarefreeBorelMove {n : ℕ} (σ₁ σ₂ : Finset (Fin n))
    (hcard : σ₁.card = σ₂.card) : IsSquarefreeBorelMove (borelInf σ₁ σ₂ hcard) σ₁ ∧
      IsSquarefreeBorelMove (borelInf σ₁ σ₂ hcard) σ₂ := by
  obtain ⟨hc, hemb⟩ := borelPointwise_spec min (fun _ _ _ _ h₁ h₂ ↦ min_lt_min h₁ h₂) σ₁ σ₂ hcard
  have hc' : (borelInf σ₁ σ₂ hcard).card = σ₁.card := hc
  have hemb' : ∀ r : Fin σ₁.card, (borelInf σ₁ σ₂ hcard).orderEmbOfFin hc' r =
      min (σ₁.orderEmbOfFin rfl r) (σ₂.orderEmbOfFin rfl ⟨r.val, hcard ▸ r.isLt⟩) := hemb
  rw [isSquarefreeBorelMove_iff_orderEmb, isSquarefreeBorelMove_iff_orderEmb]
  refine ⟨⟨hc', fun r ↦ ?_⟩, ⟨hc'.trans hcard, fun r ↦ ?_⟩⟩ <;>
    rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hc'
      (i₁ := r) (i₂ := ⟨r.val, Nat.lt_of_lt_of_eq r.isLt hc'⟩) rfl, hemb']
  · exact min_le_left _ _
  · exact min_le_right _ _
end BorelIdealsMem
/-! ### 3. Francisco–Mermin–Schweig characterization of minimal primes -/
section MinimalPrimes
/-- The `r`-th tail interval `tailInterval σ r = Finset.Icc ⟨r, _⟩ (σ.orderEmbOfFin rfl r)`. -/
def tailInterval {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) : Finset (Fin n) :=
  Finset.Icc ⟨r.val, r.isLt.trans_le (σ.card_le_univ.trans_eq (Fintype.card_fin n))⟩
    (σ.orderEmbOfFin rfl r)
/-- Definitional unfolding of `MvPolynomial.tailInterval`. -/
lemma tailInterval_def {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) : tailInterval σ r =
      Finset.Icc ⟨r.val, r.isLt.trans_le (σ.card_le_univ.trans_eq (Fintype.card_fin n))⟩
        (σ.orderEmbOfFin rfl r) := rfl
/-- Membership criterion for `MvPolynomial.tailInterval`. -/
@[simp] lemma mem_tailInterval {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) (x : Fin n) :
    x ∈ tailInterval σ r ↔ r.val ≤ x.val ∧ x ≤ σ.orderEmbOfFin rfl r := by
  rw [tailInterval, Finset.mem_Icc, Fin.le_def]
/-- Cardinality of `MvPolynomial.tailInterval σ r`. -/
@[simp] lemma card_tailInterval {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    (tailInterval σ r).card = (σ.orderEmbOfFin rfl r).val - r.val + 1 := by
  have hle := strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
    (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r
  have hlt := (σ.orderEmbOfFin rfl r).isLt
  rw [tailInterval, Fin.card_Icc]; dsimp; omega
private lemma tailInterval_endpoints_le {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    (⟨r.val, lt_of_le_of_lt (strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
      (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r) (σ.orderEmbOfFin rfl r).isLt⟩ :
        Fin n) ≤ σ.orderEmbOfFin rfl r :=
  Fin.le_def.mpr (strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
    (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r)
private lemma squarefreeMonomial_mem_coordVarIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (υ C : Finset (Fin n)) :
    squarefreeMonomial R υ ∈ coordVarIdeal R (C : Set (Fin n)) ↔ ¬ Disjoint υ C := by
  classical
  rw [mem_coordVarIdeal_iff, support_squarefreeMonomial, Finset.not_disjoint_iff]
  simp only [Finset.mem_singleton, forall_eq, Finset.mem_coe]
  refine ⟨fun ⟨i, hiC, hi0⟩ ↦ ⟨i, ?_, hiC⟩, fun ⟨i, hiυ, hiC⟩ ↦ ⟨i, hiC, ?_⟩⟩
  · by_contra hiυ; apply hi0; rw [sum_apply]
    exact Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (fun hix : i = x ↦ hiυ (hix ▸ hx))
  · have hzero : ∑ x ∈ υ.erase i, (Finsupp.single x (1 : ℕ)) i = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm
    rw [sum_apply, ← Finset.add_sum_erase _ _ hiυ, Finsupp.single_eq_same, hzero, add_zero]
    exact one_ne_zero

/-- **Francisco–Mermin–Schweig cardinality criterion for coordinate-prime containment.** -/
theorem sfPrincipalBorelIdeal_le_coordVarIdeal_iff_card {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (σ C : Finset (Fin n)) :
    sfPrincipalBorelIdeal R σ ≤ coordVarIdeal R (C : Set (Fin n)) ↔ ∃ r : Fin σ.card,
        (tailInterval σ r).card ≤ (C ∩ Finset.Iic (σ.orderEmbOfFin rfl r)).card := by
  classical
  rw [show sfPrincipalBorelIdeal R σ ≤ coordVarIdeal R (C : Set (Fin n)) ↔
      ∀ υ : Finset (Fin n), IsSquarefreeBorelMove υ σ → ¬ Disjoint υ C by
    rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]
    simp only [Set.subset_def, Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, SetLike.mem_coe, squarefreeMonomial_mem_coordVarIdeal_iff]]
  by_cases hs : σ.Nonempty
  · constructor
    · contrapose!; intro hlt
      let A : Fin σ.card → Finset (Fin n) := fun r ↦ Finset.Iic (σ.orderEmbOfFin rfl r) \ C
      have hA_card : ∀ r : Fin σ.card, r.val + 1 ≤ (A r).card := fun r ↦ by
        rw [show A r = Finset.Iic (σ.orderEmbOfFin rfl r) \
            (C ∩ Finset.Iic (σ.orderEmbOfFin rfl r)) by ext x; simp [A],
          Finset.card_sdiff_of_subset Finset.inter_subset_right, Fin.card_Iic]
        have hr_le := strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
          (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r
        have hbr_lt := (σ.orderEmbOfFin rfl r).isLt; have hr := hlt r; rw [card_tailInterval] at hr
        omega
      let last : Fin σ.card := ⟨σ.card - 1, Nat.sub_lt hs.card_pos one_pos⟩
      have hlast_card : σ.card ≤ (A last).card := by
        have := hA_card last; have : last.val + 1 = σ.card := Nat.sub_add_cancel hs.card_pos; omega
      let f := (A last).orderEmbOfCardLe hlast_card; let υ := Finset.univ.image f
      have hυ_card : υ.card = σ.card := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hυ_emb := Finset.orderEmbOfFin_unique hυ_card
        (fun r ↦ Finset.mem_image_of_mem f (Finset.mem_univ r)) f.strictMono
      refine ⟨υ, ?_, Finset.disjoint_left.mpr fun x hx hxC ↦ ?_⟩
      · rw [isSquarefreeBorelMove_iff_orderEmb]; refine ⟨hυ_card, fun r ↦ ?_⟩
        let r' : Fin σ.card := ⟨r.val, hυ_card ▸ r.isLt⟩
        rw [orderEmbOfFin_eq_of_eq υ υ rfl rfl hυ_card (i₁ := r) (i₂ := r') rfl,
          ← congrArg (fun g : Fin σ.card → Fin n ↦ g r') hυ_emb]
        change f r' ≤ σ.orderEmbOfFin rfl r'; by_contra! hlt_fb; have hAr_sub : A r' ⊆
            (Finset.Iio (⟨r'.val, lt_of_lt_of_le r'.isLt hlast_card⟩ : Fin (A last).card)).image
              ((A last).orderEmbOfFin rfl) := fun y hy ↦ by
          rw [Finset.mem_sdiff, Finset.mem_Iic] at hy
          have hy_last : y ∈ A last := Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr
            (hy.1.trans ((σ.orderEmbOfFin rfl).monotone
              (Fin.le_def.mpr (by simp [last]; omega)))), hy.2⟩
          obtain ⟨q, rfl⟩ : y ∈ Set.range ((A last).orderEmbOfFin rfl) :=
            (Finset.range_orderEmbOfFin (A last) rfl).symm ▸ Finset.mem_coe.mpr hy_last
          exact Finset.mem_image.mpr ⟨q, Finset.mem_Iio.mpr
            (((A last).orderEmbOfFin rfl).lt_iff_lt.mp (hy.1.trans_lt hlt_fb)), rfl⟩
        have hcard_le := (Finset.card_le_card hAr_sub).trans
          (Finset.card_image_le.trans (Fin.card_Iio _).le)
        have hAr := hA_card r'; have hr'_val : r'.val = r.val := rfl
        have hmk_le :
            (⟨r'.val, lt_of_lt_of_le r'.isLt hlast_card⟩ : Fin (A last).card).val = r'.val := rfl
        rw [hmk_le, hr'_val] at hcard_le; omega
      · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_sdiff.mp (Finset.orderEmbOfCardLe_mem (A last) hlast_card r)).2 hxC
    · rintro ⟨r, hcard_r⟩ υ hmove hdisj; rw [card_tailInterval] at hcard_r
      obtain ⟨hcard, hle⟩ := isSquarefreeBorelMove_iff_orderEmb.mp hmove
      let a := υ.orderEmbOfFin rfl; let r' : Fin υ.card := ⟨r.val, hcard.symm ▸ r.isLt⟩
      let υ_le := υ ∩ Finset.Iic (σ.orderEmbOfFin rfl r)
      let C_le := C ∩ Finset.Iic (σ.orderEmbOfFin rfl r); have hr_υ : r.val + 1 ≤ υ_le.card := by
        have h1 := Finset.card_le_card (show (Finset.Iic r').image a ⊆ υ_le from fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_inter.mpr ⟨Finset.orderEmbOfFin_mem υ rfl q,
            Finset.mem_Iic.mpr ((a.monotone (Finset.mem_Iic.mp hq)).trans (hle r'))⟩)
        rwa [Finset.card_image_of_injective _ a.injective, Fin.card_Iic] at h1
      have hunion_card : υ_le.card + C_le.card ≤ (σ.orderEmbOfFin rfl r).val + 1 := by
        rw [← Finset.card_union_of_disjoint
          (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left),
          ← Fin.card_Iic (σ.orderEmbOfFin rfl r)]
        exact Finset.card_le_card
          (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hr_le := strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
        (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r
      have hbr_lt := (σ.orderEmbOfFin rfl r).isLt
      change (σ.orderEmbOfFin rfl r).val - r.val + 1 ≤ C_le.card at hcard_r; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨fun h ↦ False.elim (h ∅ (IsSquarefreeBorelMove.refl ∅) (Finset.disjoint_empty_left C)),
      fun ⟨r, _⟩ ↦ r.elim0⟩
/-- **Francisco–Mermin–Schweig criterion for coordinate-prime containment (Theorem 3.17).** -/
theorem sfPrincipalBorelIdeal_le_coordVarIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (σ C : Finset (Fin n)) :
    sfPrincipalBorelIdeal R σ ≤ coordVarIdeal R (C : Set (Fin n)) ↔
      ∃ r : Fin σ.card, ∃ τ : Finset (Fin n),
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ τ ⊆ C := by
  rw [sfPrincipalBorelIdeal_le_coordVarIdeal_iff_card]
  refine exists_congr fun r ↦ ?_; have hep := tailInterval_endpoints_le σ r; constructor
  · intro hcard; obtain ⟨τ, hτsub, hτcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨τ, (isSquarefreeBorelMove_Icc_iff hep τ).mpr ⟨(card_tailInterval σ r) ▸ hτcard,
      fun x hx ↦ Finset.mem_Iic.mp (Finset.mem_inter.mp (hτsub hx)).2⟩,
      hτsub.trans Finset.inter_subset_left⟩
  · rintro ⟨τ, hmove, hτC⟩; obtain ⟨hτcard, hτle⟩ := (isSquarefreeBorelMove_Icc_iff hep τ).mp hmove
    rw [card_tailInterval, ← hτcard]
    exact Finset.card_le_card (Finset.subset_inter hτC fun x hx ↦ Finset.mem_Iic.mpr (hτle x hx))
private lemma coordVarIdeal_finset_le_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} (C₁ C₂ : Finset (Fin n)) :
    coordVarIdeal R (C₁ : Set (Fin n)) ≤ coordVarIdeal R (C₂ : Set (Fin n)) ↔ C₁ ⊆ C₂ := by
  classical
  refine ⟨fun h v hv ↦ ?_, fun h ↦ coordVarIdeal_mono R (Finset.coe_subset.mpr h)⟩
  have hv_mem := h (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩)
  rw [mem_coordVarIdeal_iff] at hv_mem; obtain ⟨w, hw, hw0⟩ := hv_mem (Finsupp.single v 1)
    (by rw [X, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
  exact (em (w = v)).elim (fun h ↦ h ▸ hw) (fun h ↦ False.elim (hw0 (Finsupp.single_eq_of_ne h)))
private lemma le_coordVarIdeal_filter_of_isPrime {R : Type*} [CommRing R] {n : ℕ}
    {I P : Ideal (MvPolynomial (Fin n) R)} (hI : IsSquarefreeMonomialIdeal I) (hP : P.IsPrime)
    (hIP : I ≤ P) {C : Finset (Fin n)} (hC : ∀ v, v ∈ C ↔ X v ∈ P) :
    I ≤ coordVarIdeal R (C : Set (Fin n)) ∧ coordVarIdeal R (C : Set (Fin n)) ≤ P := by
  refine ⟨?_, ?_⟩
  · obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hI
    rw [Ideal.span_le]; rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨v, hvτ, hvP⟩ := hP.prod_mem_iff.mp (show (∏ v ∈ τ, X v : MvPolynomial (Fin n) R) ∈ P
      by rw [← squarefreeMonomial_def]; exact hIP (Ideal.subset_span ⟨τ, hτ, rfl⟩))
    obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset R (Finset.singleton_subset_iff.mpr hvτ)
    rw [SetLike.mem_coe, hq]; refine Ideal.mul_mem_right q _ ?_
    rw [show squarefreeMonomial R {v} = X v by simp [squarefreeMonomial_def], coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, (hC v).mpr hvP, rfl⟩
  · rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvC, rfl⟩
    exact (hC v).mp (Finset.mem_coe.mp hvC)

/-- **Francisco–Mermin–Schweig characterization of minimal primes (Theorem 3.17).** -/
theorem mem_minimalPrimes_sfPrincipalBorelIdeal_iff {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (P : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ (sfPrincipalBorelIdeal K σ).minimalPrimes ↔
      ∃ C : Finset (Fin n), P = coordVarIdeal K (C : Set (Fin n)) ∧
        Minimal (fun D : Finset (Fin n) ↦ ∃ r : Fin σ.card, ∃ τ : Finset (Fin n),
            IsSquarefreeBorelMove τ (tailInterval σ r) ∧ τ ⊆ D) C := by
  classical
  constructor
  · rintro ⟨⟨hP_prime, hIP⟩, hP_min⟩
    let C : Finset (Fin n) := Finset.univ.filter fun v ↦ X v ∈ P; obtain ⟨hIC, hCP⟩ :=
      le_coordVarIdeal_filter_of_isPrime (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
        hP_prime hIP (fun v ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v)))
    have hPC_eq := le_antisymm (hP_min ⟨isPrime_coordVarIdeal K _, hIC⟩ hCP) hCP
    refine ⟨C, hPC_eq, (sfPrincipalBorelIdeal_le_coordVarIdeal_iff (R := K) σ C).mp hIC,
      fun D hD hDC ↦ (coordVarIdeal_finset_le_iff C D).mp (hPC_eq ▸
        hP_min ⟨isPrime_coordVarIdeal K _,
          (sfPrincipalBorelIdeal_le_coordVarIdeal_iff (R := K) σ D).mpr hD⟩
          (hPC_eq ▸ coordVarIdeal_mono K (Finset.coe_subset.mpr hDC)))⟩
  · rintro ⟨C, rfl, hC_mem, hC_min⟩
    refine ⟨⟨isPrime_coordVarIdeal K _,
      (sfPrincipalBorelIdeal_le_coordVarIdeal_iff (R := K) σ C).mpr hC_mem⟩,
      fun Q ⟨hQ_prime, hIQ⟩ hQC ↦ ?_⟩
    let D : Finset (Fin n) := Finset.univ.filter fun v ↦ X v ∈ Q; obtain ⟨hID, hDQ⟩ :=
      le_coordVarIdeal_filter_of_isPrime (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
        hQ_prime hIQ (fun v ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v)))
    exact (coordVarIdeal_mono K (Finset.coe_subset.mpr
      (hC_min ((sfPrincipalBorelIdeal_le_coordVarIdeal_iff (R := K) σ D).mp hID)
        ((coordVarIdeal_finset_le_iff D C).mp (hDQ.trans hQC))))).trans hDQ
private lemma finset_sum_single_one_coord {n : ℕ} (σ : Finset (Fin n)) (v : Fin n) :
    (σ.sum fun u ↦ Finsupp.single u (1 : ℕ)) v = if v ∈ σ then 1 else 0 := by
  classical
  rw [sum_apply]
  by_cases hv : v ∈ σ
  · have hzero : ∑ x ∈ σ.erase v, (Finsupp.single x (1 : ℕ)) v = 0 :=
      Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hx).symm
    rw [ite_eq_left hv, ← Finset.add_sum_erase _ _ hv, Finsupp.single_eq_same, hzero, add_zero]
  · rw [ite_eq_right hv]
    exact Finset.sum_eq_zero fun x hx ↦ Finsupp.single_eq_of_ne (fun hvx : v = x ↦ hv (hvx ▸ hx))

/-- Equivalence between inclusion-minimal subsets `C` containing a Borel move of `tailInterval σ r`
and minimal monomial exponents of `sfBorelIdeal R (Set.range (tailInterval σ))`. -/
theorem minimal_tailInterval_iff_mem_minimalMonomialExponents {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (σ C : Finset (Fin n)) :
    Minimal (fun D : Finset (Fin n) ↦ ∃ r : Fin σ.card, ∃ τ : Finset (Fin n),
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ τ ⊆ D) C ↔
      (C.sum fun v ↦ Finsupp.single v 1) ∈
        minimalMonomialExponents (sfBorelIdeal R (Set.range (tailInterval σ))) := by
  classical
  let J := sfBorelIdeal R (Set.range (tailInterval σ)); have hmem_iff : ∀ D : Finset (Fin n),
      (D.sum fun v ↦ Finsupp.single v 1) ∈ monomialUpperSet J ↔
        ∃ r : Fin σ.card, ∃ τ : Finset (Fin n),
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ τ ⊆ D := fun D ↦ by
    rw [mem_monomialUpperSet_iff, ← squarefreeMonomial_eq_monomial,
      squarefreeMonomial_mem_sfBorelIdeal_iff]; simp
  constructor
  · rintro ⟨hC_mem, hC_min⟩; refine ⟨(hmem_iff C).mpr hC_mem, fun β hβJ hβC ↦ ?_⟩
    have hβ_eq : β = β.support.sum fun v ↦ Finsupp.single v 1 := by
      ext v; rw [finset_sum_single_one_coord]
      by_cases hv : v ∈ β.support
      · rw [ite_eq_left hv]
        have hpos : 0 < β v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := hβC v; rw [finset_sum_single_one_coord] at hle; split_ifs at hle <;> omega
      · rw [ite_eq_right hv]; exact Finsupp.notMem_support_iff.mp hv
    have hCD := hC_min ((hmem_iff β.support).mp (hβ_eq ▸ hβJ)) (by
      rw [← Finset.coe_subset, ← support_finset_sum_single_one C, ← finset_sum_single_one_le_iff,
        ← hβ_eq]; exact hβC)
    rwa [hβ_eq, finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset]
  · rintro ⟨hC_mem, hC_min⟩; refine ⟨(hmem_iff C).mp hC_mem, fun D hD hDC ↦ ?_⟩
    have hge := hC_min ((hmem_iff D).mpr hD)
      ((finset_sum_single_one_le_iff.trans (by simp)).mpr (Finset.coe_subset.mpr hDC))
    rwa [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset] at hge

/-- Over `[Field K]`, associated primes and minimal primes of any square-free monomial ideal `J`
in `MvPolynomial (Fin n) K` coincide. -/
theorem IsSquarefreeMonomialIdeal.mem_associatedPrimes_iff_mem_minimalPrimes {K : Type*} [Field K]
    {n : ℕ} {J : Ideal (MvPolynomial (Fin n) K)} (hJ : IsSquarefreeMonomialIdeal J)
    (P : Ideal (MvPolynomial (Fin n) K)) : P ∈ J.associatedPrimes ↔ P ∈ J.minimalPrimes := by
  classical
  constructor
  · intro hP; have hP_ass := (Ideal.ideal_associatedPrimes_eq_quotient J).symm ▸ hP
    obtain ⟨⟨T, rfl⟩, _⟩ := hJ.isMonomialIdeal.exists_monomial_colon_eq_of_isAssociatedPrime hP_ass
    obtain ⟨α, hα_lt, hcol⟩ := (hJ.isAssociatedPrime_coordVarIdeal_pow_iff 1 T).mp
      ((pow_one J).symm ▸ hP_ass)
    rw [pow_one] at hcol
    refine ⟨⟨isPrime_coordVarIdeal K T, hcol ▸ Ideal.le_colon⟩, fun Q ⟨hQ_prime, hJQ⟩ hQT ↦ ?_⟩
    rw [coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvT, rfl⟩
    have hv_col : X v ∈ J.colon ({monomial α (1 : K)} : Set (MvPolynomial (Fin n) K)) :=
      hcol ▸ (by rw [coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hvT, rfl⟩)
    rw [Submodule.mem_colon_singleton, smul_eq_mul, X, monomial_mul_monomial, one_mul] at hv_col
    obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hJ
    rw [span_squarefreeMonomial_eq_monomial K, mem_ideal_span_monomial_image] at hv_col
    obtain ⟨_, ⟨τ, hτs, rfl⟩, hτ_le⟩ := hv_col (Finsupp.single v 1 + α)
      (by rw [support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
    have hvτ : v ∈ τ := by
      by_contra hv_not; have hτ_le_α : (τ.sum fun u ↦ Finsupp.single u 1) ≤ α := fun u ↦ by
        have hu := hτ_le u; rw [add_apply] at hu
        by_cases huv : u = v
        · subst huv; rw [finset_sum_single_one_coord, ite_eq_right hv_not]; exact Nat.zero_le _
        · rwa [Finsupp.single_eq_of_ne huv, zero_add] at hu
      apply (isPrime_coordVarIdeal K T).ne_top; rw [← hcol]
      exact eq_top_iff.mpr fun r _ ↦ Submodule.mem_colon_singleton.mpr (Ideal.mul_mem_left _ r
        (monomial_one_mem_of_le hτ_le_α (by
          rw [← squarefreeMonomial_eq_monomial]; exact Ideal.subset_span ⟨τ, hτs, rfl⟩)))
    obtain ⟨w, hwτ, hwQ⟩ := hQ_prime.prod_mem_iff.mp
      (show (∏ u ∈ τ, X u : MvPolynomial (Fin n) K) ∈ Q by
        rw [← squarefreeMonomial_def]; exact hJQ (Ideal.subset_span ⟨τ, hτs, rfl⟩))
    have hwT : w ∈ T := by
      have hw_coord := hQT hwQ; rw [mem_coordVarIdeal_iff] at hw_coord
      obtain ⟨z, hzT, hz0⟩ := hw_coord (Finsupp.single w 1)
        (by rw [X, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self _)
      exact (em (z = w)).elim (fun h ↦ h ▸ hzT)
        (fun h ↦ False.elim (hz0 (Finsupp.single_eq_of_ne h)))
    have hwv : w = v := by
      by_contra hw_ne; have hw_le := hτ_le w
      rw [add_apply, Finsupp.single_eq_of_ne hw_ne, zero_add,
        finset_sum_single_one_coord, ite_eq_left hwτ] at hw_le
      have := hα_lt w hwT; omega
    exact hwv ▸ hwQ
  · rintro ⟨⟨hP_prime, hJP⟩, hP_min⟩
    let C : Finset (Fin n) := Finset.univ.filter fun v ↦ X v ∈ P
    obtain ⟨hJC, hCP⟩ := le_coordVarIdeal_filter_of_isPrime hJ hP_prime hJP
      (fun v ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ v)))
    have hPC_eq := le_antisymm (hP_min ⟨isPrime_coordVarIdeal K _, hJC⟩ hCP) hCP
    rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
    refine ⟨hP_prime, squarefreeMonomial K (Finset.univ \ C), le_antisymm ?_ ?_⟩
    · rw [hPC_eq, coordVarIdeal_def, Ideal.span_le]; rintro _ ⟨v, hvC, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, ← squarefreeMonomial_insert K
        (fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hvC)]
      by_contra hnotJ; obtain ⟨s, rfl⟩ := isSquarefreeMonomialIdeal_iff.mp hJ
      have hJ_sub : Ideal.span ((squarefreeMonomial K) '' s) ≤
          coordVarIdeal K ((C.erase v : Finset (Fin n)) : Set (Fin n)) := by
        rw [Ideal.span_le]; rintro _ ⟨τ, hτs, rfl⟩
        rw [SetLike.mem_coe, squarefreeMonomial_mem_coordVarIdeal_iff, Finset.not_disjoint_iff]
        by_contra! hdisj; have hτ_sub : τ ⊆ insert v (Finset.univ \ C) := fun u hu ↦ by
          by_cases huv : u = v
          · subst huv; exact Finset.mem_insert_self u _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ u, fun huC ↦ hdisj u hu (Finset.mem_erase.mpr ⟨huv, huC⟩)⟩)
        obtain ⟨q, hq⟩ := squarefreeMonomial_dvd_of_subset K hτ_sub
        exact hnotJ (hq ▸ Ideal.mul_mem_right q _ (Ideal.subset_span ⟨τ, hτs, rfl⟩))
      exact (Finset.notMem_erase v C) ((coordVarIdeal_finset_le_iff C (C.erase v)).mp
        (hPC_eq ▸ hP_min ⟨isPrime_coordVarIdeal K _, hJ_sub⟩
          (hPC_eq ▸ coordVarIdeal_mono K (Finset.coe_subset.mpr (Finset.erase_subset v C)))) hvC)
    · intro f hf; rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
      refine (hP_prime.mem_or_mem (hJP hf)).resolve_right fun hmem ↦ ?_
      rw [hPC_eq, squarefreeMonomial_mem_coordVarIdeal_iff] at hmem
      exact hmem disjoint_sdiff_self_left
/-- Over `[Field K]`, associated primes and minimal primes of `sfPrincipalBorelIdeal K σ`
coincide. -/
theorem mem_associatedPrimes_sfPrincipalBorelIdeal_iff {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (P : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ (sfPrincipalBorelIdeal K σ).associatedPrimes ↔
      P ∈ (sfPrincipalBorelIdeal K σ).minimalPrimes :=
  (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ).mem_associatedPrimes_iff_mem_minimalPrimes P

/-- Gap-index condition for `r : Fin σ.card`. -/
def IsGapIndex {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) : Prop := r.val = σ.card - 1 ∨
    ∃ h : r.val + 1 < σ.card,
      (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl ⟨r.val + 1, h⟩).val
/-- Definitional unfolding of `MvPolynomial.IsGapIndex`. -/
lemma isGapIndex_def {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) : IsGapIndex σ r =
      (r.val = σ.card - 1 ∨ ∃ h : r.val + 1 < σ.card,
          (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl ⟨r.val + 1, h⟩).val) := rfl
instance instDecidablePredIsGapIndex {n : ℕ} (σ : Finset (Fin n)) :
    DecidablePred (IsGapIndex σ) := fun r ↦
  if h : r.val = σ.card - 1 then isTrue (Or.inl h)
  else
    have hlt : r.val + 1 < σ.card := by have := r.isLt; omega
    if hgap : (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl ⟨r.val + 1, hlt⟩).val then
      isTrue (Or.inr ⟨hlt, hgap⟩)
    else isFalse (fun h_or ↦ h_or.elim h (fun ⟨_, hgap'⟩ ↦ hgap hgap'))
private lemma tailInterval_move_of_no_gap {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    (hr : r.val + 1 < σ.card)
    (hnogap : ¬ (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl ⟨r.val + 1, hr⟩).val) :
    IsSquarefreeBorelMove (tailInterval σ r) (tailInterval σ ⟨r.val + 1, hr⟩) := by
  let r' : Fin σ.card := ⟨r.val + 1, hr⟩
  change ¬ (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl r').val at hnogap
  have hlt := (σ.orderEmbOfFin rfl).strictMono
    (show r < r' from Fin.lt_def.mpr (Nat.lt_succ_self r.val))
  have h1 := (σ.orderEmbOfFin rfl r).isLt; have h2 := (σ.orderEmbOfFin rfl r').isLt
  have hle := strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).val)
    (fun _ _ hq ↦ (σ.orderEmbOfFin rfl).strictMono hq) r
  have hcard_r := card_tailInterval σ r
  rw [tailInterval_def σ r', isSquarefreeBorelMove_Icc_iff (tailInterval_endpoints_le σ r')]
  refine ⟨?_, fun x hx ↦ ((mem_tailInterval σ r x).mp hx).2.trans hlt.le⟩
  change (tailInterval σ r).card = (σ.orderEmbOfFin rfl r').val - r'.val + 1
  have hr'_val : r'.val = r.val + 1 := rfl; rw [hcard_r, hr'_val]; omega
private lemma exists_gap_tailInterval_move {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    ∃ q : Fin σ.card, IsGapIndex σ q ∧
      IsSquarefreeBorelMove (tailInterval σ r) (tailInterval σ q) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, σ.card - 1 - r.val = d := ⟨_, rfl⟩
  induction d generalizing r with
  | zero => exact ⟨r, Or.inl (by have := r.isLt; omega), IsSquarefreeBorelMove.refl _⟩
  | succ d ih =>
    have hr : r.val + 1 < σ.card := by have := r.isLt; omega
    by_cases hgap : (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl ⟨r.val + 1, hr⟩).val
    · exact ⟨r, Or.inr ⟨hr, hgap⟩, IsSquarefreeBorelMove.refl _⟩
    · obtain ⟨q, hq_gap, hq_move⟩ := ih ⟨r.val + 1, hr⟩ (by simp; omega)
      exact ⟨q, hq_gap, (tailInterval_move_of_no_gap σ r hr hgap).trans hq_move⟩

/-- The square-free Borel ideal generated by all `tailInterval σ r` (`r : Fin σ.card`) coincides
with the square-free Borel ideal generated by the gap-indexed tail intervals. -/
theorem sfBorelIdeal_range_tailInterval_eq_gap (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) : sfBorelIdeal R (Set.range (tailInterval σ)) =
      sfBorelIdeal R ((tailInterval σ) '' {r : Fin σ.card | IsGapIndex σ r}) := by
  refine le_antisymm ?_ (sfBorelIdeal_mono R (Set.image_subset_range _ _))
  rw [sfBorelIdeal_def, Ideal.span_le]; rintro _ ⟨τ, ⟨_, ⟨r, rfl⟩, hmove⟩, rfl⟩
  obtain ⟨q, hq_gap, hq_move⟩ := exists_gap_tailInterval_move σ r
  exact squarefreeMonomial_mem_sfBorelIdeal (Set.mem_image_of_mem _ hq_gap) (hmove.trans hq_move)

/-- For every gap index `r : Fin σ.card`, `coordVarIdeal K (tailInterval σ r : Set (Fin n))` is
a minimal prime of `sfPrincipalBorelIdeal K σ`. -/
theorem coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex {K : Type*} [Field K]
    {n : ℕ} (σ : Finset (Fin n)) {r : Fin σ.card} (hr : IsGapIndex σ r) :
    coordVarIdeal K (tailInterval σ r : Set (Fin n)) ∈
      (sfPrincipalBorelIdeal K σ).minimalPrimes := by
  rw [mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine ⟨tailInterval σ r, rfl, ⟨r, tailInterval σ r, IsSquarefreeBorelMove.refl _,
    Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hmove, hτD⟩ hDC; have hτC : τ ⊆ tailInterval σ r := hτD.trans hDC
  have hq_eq : q = r := by
    rcases lt_trichotomy q r with hqr | rfl | hrq
    · have hτ_pos : 0 < τ.card := by rw [hmove.card_eq, card_tailInterval]; exact Nat.succ_pos _
      let x₀ := τ.orderEmbOfFin rfl ⟨0, hτ_pos⟩; have hx₀_ge := ((mem_tailInterval σ r x₀).mp
        (hτC (Finset.orderEmbOfFin_mem τ rfl ⟨0, hτ_pos⟩))).1
      have hq_pos : 0 < (tailInterval σ q).card :=
        (isSquarefreeBorelMove_iff_orderEmb.mp hmove).1 ▸ hτ_pos
      have hq_min : ((tailInterval σ q).orderEmbOfFin rfl ⟨0, hq_pos⟩).val = q.val := by
        rw [Finset.orderEmbOfFin_zero rfl hq_pos]; dsimp only [tailInterval]
        exact congrArg Fin.val (min'_Icc_fin (tailInterval_endpoints_le σ q))
      have hx₀_le : x₀.val ≤ ((tailInterval σ q).orderEmbOfFin rfl ⟨0, hq_pos⟩).val :=
        (isSquarefreeBorelMove_iff_orderEmb.mp hmove).2 ⟨0, hτ_pos⟩
      rw [hq_min] at hx₀_le; have hqr' : q.val < r.val := hqr; omega
    · rfl
    · exfalso; have hnot_last : r.val ≠ σ.card - 1 := by have := q.isLt; have := hrq; omega
      obtain ⟨hr1, hgap⟩ := hr.resolve_left hnot_last; let r1 : Fin σ.card := ⟨r.val + 1, hr1⟩
      have hgap' : (σ.orderEmbOfFin rfl r).val + 1 < (σ.orderEmbOfFin rfl r1).val := hgap
      have hqr' : r.val < q.val := hrq
      have hmono_diff := strictMono_nat_add_le (fun p ↦ (σ.orderEmbOfFin rfl p).val)
        (fun _ _ hp ↦ (σ.orderEmbOfFin rfl).strictMono hp) (q := r1) (r := q)
        (Fin.le_def.mpr (by simp [r1]; omega))
      have h1 := (σ.orderEmbOfFin rfl r).isLt; have h3 := (σ.orderEmbOfFin rfl q).isLt
      have hr_le := strictMono_nat_le (fun p ↦ (σ.orderEmbOfFin rfl p).val)
        (fun _ _ hp ↦ (σ.orderEmbOfFin rfl).strictMono hp) r
      have hr1_le := strictMono_nat_le (fun p ↦ (σ.orderEmbOfFin rfl p).val)
        (fun _ _ hp ↦ (σ.orderEmbOfFin rfl).strictMono hp) r1
      have hcard_lt : (tailInterval σ r).card < (tailInterval σ q).card := by
        rw [card_tailInterval, card_tailInterval]
        have hr1_val : r1.val = r.val + 1 := rfl; rw [hr1_val] at hmono_diff hr1_le; omega
      have hcard_le := hmove.card_eq ▸ Finset.card_le_card hτC; omega
  subst hq_eq; exact (Finset.eq_of_subset_of_card_le hτC hmove.card_eq.ge) ▸ hτD
end MinimalPrimes

/-! ### 4. CKSV submatrix reduction lemma -/

section SubmatrixReduction
/-- **CKSV Submatrix Reduction Lemma (Lemma 3.3).** -/
theorem forall_le_sum_of_monotone_submatrix {K : Type*} [Field K] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) (x : Fin n → ℝ)
    (h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, x v)
    (h2 : ∀ a b : Fin n, a ≤ b → b.val < σ.card → x b ≤ x a)
    (h3 : ∀ v : Fin n, σ.card ≤ v.val → v ≤ σ.max' hs →
      x v ≤ x ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
        (by simpa using Finset.card_le_univ σ)⟩)
    {C : Finset (Fin n)}
    (hC : coordVarIdeal K (C : Set (Fin n)) ∈ (sfPrincipalBorelIdeal K σ).minimalPrimes) :
    1 ≤ ∑ v ∈ C, x v := by
  classical
  let m_s : Fin n := ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
    (by simpa using Finset.card_le_univ σ)⟩
  have hanti_pair : ∀ a b : Fin n, a ≤ b → a.val < σ.card → b ≤ σ.max' hs → x b ≤ x a :=
    fun a b hab ha hbmax ↦ if hb : b.val < σ.card then h2 a b hab hb
      else (h3 b (by omega) hbmax).trans
        (h2 a m_s (Fin.le_def.mpr (by simp [m_s]; omega)) (Nat.sub_lt hs.card_pos one_pos))
  obtain ⟨C', hCeq, ⟨r, τ, hmove, hτC⟩, hC_min⟩ :=
    (mem_minimalPrimes_sfPrincipalBorelIdeal_iff σ _).mp hC
  obtain rfl : C = C' := Finset.Subset.antisymm
    ((coordVarIdeal_finset_le_iff C C').mp hCeq.le) ((coordVarIdeal_finset_le_iff C' C).mp hCeq.ge)
  obtain rfl : C = τ := Finset.Subset.antisymm (hC_min ⟨r, τ, hmove, Finset.Subset.rfl⟩ hτC) hτC
  let T := tailInterval σ r; obtain ⟨hcard, hle_max⟩ :=
    (isSquarefreeBorelMove_Icc_iff (tailInterval_endpoints_le σ r) C).mp hmove
  have hcard_eq : C.card = T.card := hcard.trans (card_tailInterval σ r).symm
  have hdiff_card : (C \ T).card = (T \ C).card := by
    have h1_c := Finset.card_sdiff_add_card_inter C T
    have h2_c := Finset.card_sdiff_add_card_inter T C; rw [Finset.inter_comm T C] at h2_c; omega
  let k := (C \ T).card; let fC := (C \ T).orderEmbOfFin (rfl : (C \ T).card = k)
  let fT := (T \ C).orderEmbOfFin hdiff_card.symm
  have hsum_diff : ∑ w ∈ T \ C, x w ≤ ∑ v ∈ C \ T, x v := by
    rw [show ∑ v ∈ C \ T, x v = ∑ q : Fin k, x (fC q) by
        conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (C \ T) rfl]
        exact Finset.sum_image fun _ _ _ _ h ↦ fC.injective h,
      show ∑ w ∈ T \ C, x w = ∑ q : Fin k, x (fT q) by
        conv_lhs => rw [← Finset.image_orderEmbOfFin_univ (T \ C) hdiff_card.symm]
        exact Finset.sum_image fun _ _ _ _ h ↦ fT.injective h]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hv_mem := Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (C \ T) rfl q)
    have hw_mem := Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (T \ C) hdiff_card.symm q)
    have hv_lt : (fC q).val < r.val := by
      by_contra! hr_le
      exact hv_mem.2 ((mem_tailInterval σ r (fC q)).mpr ⟨hr_le, hle_max (fC q) hv_mem.1⟩)
    have hw_T := (mem_tailInterval σ r (fT q)).mp hw_mem.1
    have hr_lt : r.val < σ.card := r.isLt; have hcard_pos : 0 < σ.card := hs.card_pos
    have hlast_val : (⟨σ.card - 1, Nat.sub_lt hcard_pos one_pos⟩ : Fin σ.card).val =
        σ.card - 1 := rfl
    have hlast : σ.orderEmbOfFin rfl r ≤ σ.max' hs :=
      (Finset.orderEmbOfFin_last rfl hcard_pos) ▸ (σ.orderEmbOfFin rfl).monotone
        (Fin.le_def.mpr (by rw [hlast_val]; omega))
    exact hanti_pair (fC q) (fT q) (Fin.le_def.mpr (hv_lt.le.trans hw_T.1)) (hv_lt.trans hr_lt)
      (hw_T.2.trans hlast)
  have hdisjC : Disjoint (C \ T) (C ∩ T) :=
    (disjoint_sdiff_self_left : Disjoint (C \ T) T).mono_right Finset.inter_subset_right
  have hdisjT : Disjoint (T \ C) (T ∩ C) :=
    (disjoint_sdiff_self_left : Disjoint (T \ C) C).mono_right Finset.inter_subset_right
  have hsplitC : ∑ v ∈ C, x v = (∑ v ∈ C \ T, x v) + ∑ v ∈ C ∩ T, x v := by
    rw [← Finset.sum_union hdisjC, Finset.sdiff_union_inter]
  have hsplitT : ∑ w ∈ T, x w = (∑ w ∈ T \ C, x w) + ∑ w ∈ C ∩ T, x w := by
    rw [Finset.inter_comm C T, ← Finset.sum_union hdisjT, Finset.sdiff_union_inter]
  linarith [h1 r]
end SubmatrixReduction

/-! ### 5. Square-free lex-segment ideals and Borel inclusions -/

section LexSegmentIdeals
/-- The square-free lex-segment ideal `sfLexIdeal R σ`. -/
noncomputable def sfLexIdeal (R : Type*) [CommSemiring R] {n : ℕ} (σ : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span ((squarefreeMonomial R) '' {τ : Finset (Fin n) | τ.card = σ.card ∧
    (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
      (τ.sum fun v ↦ Finsupp.single v 1)})
/-- Definitional unfolding of `MvPolynomial.sfLexIdeal`. -/
lemma sfLexIdeal_def (R : Type*) [CommSemiring R] {n : ℕ} (σ : Finset (Fin n)) :
    sfLexIdeal R σ = Ideal.span ((squarefreeMonomial R) '' {τ : Finset (Fin n) |
      τ.card = σ.card ∧ (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
        (τ.sum fun v ↦ Finsupp.single v 1)}) := rfl
/-- Every square-free lex-segment ideal `sfLexIdeal R σ` is a square-free monomial ideal. -/
theorem isSquarefreeMonomialIdeal_sfLexIdeal (R : Type*) [CommSemiring R] {n : ℕ}
    (σ : Finset (Fin n)) : IsSquarefreeMonomialIdeal (sfLexIdeal R σ) :=
  isSquarefreeMonomialIdeal_span_image _
/-- Every square-free lex-segment ideal is a monomial ideal. -/
theorem isMonomialIdeal_sfLexIdeal (R : Type*) [CommSemiring R] {n : ℕ} (σ : Finset (Fin n)) :
    IsMonomialIdeal (sfLexIdeal R σ) := (isSquarefreeMonomialIdeal_sfLexIdeal R σ).isMonomialIdeal
/-- If `τ.card = σ.card` and `σ ≼_lex τ`, then `squarefreeMonomial R τ ∈ sfLexIdeal R σ`. -/
theorem squarefreeMonomial_mem_sfLexIdeal_of_lex {R : Type*} [CommSemiring R] {n : ℕ}
    {τ σ : Finset (Fin n)} (hcard : τ.card = σ.card)
    (hlex : (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
      (τ.sum fun v ↦ Finsupp.single v 1)) :
    squarefreeMonomial R τ ∈ sfLexIdeal R σ := Ideal.subset_span ⟨τ, ⟨hcard, hlex⟩, rfl⟩

/-- Membership in `sfLexIdeal R σ` over `[Nontrivial R]`. -/
theorem squarefreeMonomial_mem_sfLexIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    {σ υ : Finset (Fin n)} : squarefreeMonomial R υ ∈ sfLexIdeal R σ ↔ ∃ τ ⊆ υ, τ.card = σ.card ∧
        (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
          (τ.sum fun v ↦ Finsupp.single v 1) := by
  classical
  rw [sfLexIdeal_def, span_squarefreeMonomial_eq_monomial R, squarefreeMonomial_eq_monomial,
    mem_ideal_span_monomial_image, support_monomial, ite_eq_right one_ne_zero]
  simp only [Finset.mem_singleton, forall_eq, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, ⟨τ, ⟨hcard, hlex⟩, rfl⟩, hle⟩ ↦ ⟨τ, ?_, hcard, hlex⟩,
    fun ⟨τ, hτυ, hcard, hlex⟩ ↦ ⟨_, ⟨τ, ⟨hcard, hlex⟩, rfl⟩, ?_⟩⟩
  · rwa [← Finset.coe_subset, ← support_finset_sum_single_one υ, ← finset_sum_single_one_le_iff]
  · rwa [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset]
/-- Equal-cardinality membership in `sfLexIdeal R σ` over `[Nontrivial R]`. -/
theorem squarefreeMonomial_mem_sfLexIdeal_iff_of_card_eq {R : Type*} [CommSemiring R] [Nontrivial R]
    {n : ℕ} {σ υ : Finset (Fin n)} (hcard : υ.card = σ.card) :
    squarefreeMonomial R υ ∈ sfLexIdeal R σ ↔
      (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
        (υ.sum fun v ↦ Finsupp.single v 1) := by
  rw [squarefreeMonomial_mem_sfLexIdeal_iff]; exact ⟨fun ⟨τ, hτυ, hτcard, hlex⟩ ↦
      (Finset.eq_of_subset_of_card_le hτυ (hcard.trans hτcard.symm).le) ▸ hlex,
    fun hlex ↦ ⟨υ, Finset.Subset.rfl, hcard, hlex⟩⟩
/-- Antitonicity of `sfLexIdeal R` with respect to `MonomialOrder.lex`. -/
theorem sfLexIdeal_antitone (R : Type*) [CommSemiring R] {n : ℕ} {σ τ : Finset (Fin n)}
    (hcard : τ.card = σ.card) (hlex : (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
      (τ.sum fun v ↦ Finsupp.single v 1)) :
    sfLexIdeal R τ ≤ sfLexIdeal R σ := by
  rw [sfLexIdeal_def, sfLexIdeal_def, Ideal.span_le]; rintro _ ⟨υ, ⟨hυ_card, hυ_lex⟩, rfl⟩
  exact Ideal.subset_span ⟨υ, ⟨hυ_card.trans hcard, hlex.trans hυ_lex⟩, rfl⟩
private lemma finset_toLex_lt_of_first_diff {n k : ℕ} {τ σ : Finset (Fin n)}
    (a : Fin k ↪o Fin n) (b : Fin k ↪o Fin n)
    (ha_range : Set.range a = τ) (hb_range : Set.range b = σ)
    (p : Fin k) (hpre : ∀ q < p, a q = b q) (hltp : a p < b p) :
    toLex (σ.sum fun v ↦ Finsupp.single v (1 : ℕ)) <
      toLex (τ.sum fun v ↦ Finsupp.single v (1 : ℕ)) := by
  refine ⟨a p, fun w hwap ↦ ?_, ?_⟩
  · change (σ.sum fun v ↦ Finsupp.single v (1 : ℕ)) w = (τ.sum fun v ↦ Finsupp.single v (1 : ℕ)) w
    rw [finset_sum_single_one_coord, finset_sum_single_one_coord]
    have hw_iff : w ∈ σ ↔ w ∈ τ := ⟨fun hwσ ↦ by
      obtain ⟨q, rfl⟩ : w ∈ Set.range b := hb_range.symm ▸ Finset.mem_coe.mpr hwσ
      have hqp : q < p := by
        by_contra! hpq; exact absurd (hwap.trans_le (hltp.le.trans (b.monotone hpq))) (lt_irrefl _)
      rw [← hpre q hqp]; exact Finset.mem_coe.mp (ha_range.subset (Set.mem_range_self q)),
    fun hwτ ↦ by
      obtain ⟨q, rfl⟩ : w ∈ Set.range a := ha_range.symm ▸ Finset.mem_coe.mpr hwτ
      rw [hpre q (a.lt_iff_lt.mp hwap)]
      exact Finset.mem_coe.mp (hb_range.subset (Set.mem_range_self q))⟩
    by_cases hwσ : w ∈ σ
    · rw [ite_eq_left hwσ, ite_eq_left (hw_iff.mp hwσ)]
    · rw [ite_eq_right hwσ, ite_eq_right (mt hw_iff.mpr hwσ)]
  · change (σ.sum fun v ↦ Finsupp.single v (1 : ℕ)) (a p) <
      (τ.sum fun v ↦ Finsupp.single v (1 : ℕ)) (a p)
    rw [finset_sum_single_one_coord, finset_sum_single_one_coord]
    have hap_not_σ : a p ∉ σ := fun hapσ ↦ by
      obtain ⟨q, hq⟩ : a p ∈ Set.range b := hb_range.symm ▸ Finset.mem_coe.mpr hapσ
      rcases lt_trichotomy q p with hqp | rfl | hpq
      · have hlt_a := a.strictMono hqp; rw [hpre q hqp, hq] at hlt_a; exact lt_irrefl _ hlt_a
      · exact absurd hq.symm hltp.ne
      · exact lt_irrefl _ (hltp.trans (hq ▸ b.strictMono hpq))
    rw [ite_eq_right hap_not_σ,
      ite_eq_left (Finset.mem_coe.mp (ha_range.subset (Set.mem_range_self p)))]
    exact Nat.zero_lt_one
private lemma exists_first_diff_of_ne {n : ℕ} {τ σ : Finset (Fin n)} (hcard : τ.card = σ.card)
    (hne : τ ≠ σ) : ∃ p : Fin σ.card, (∀ q < p, τ.orderEmbOfFin hcard q = σ.orderEmbOfFin rfl q) ∧
      τ.orderEmbOfFin hcard p ≠ σ.orderEmbOfFin rfl p := by
  let a := τ.orderEmbOfFin hcard; let b := σ.orderEmbOfFin rfl
  have hab_ne : ¬ ∀ q : Fin σ.card, a q = b q := fun hall ↦ hne <|
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨q, rfl⟩ := (Finset.range_orderEmbOfFin τ hcard).symm ▸ Finset.mem_coe.mpr hx
      rw [hall q]; exact Finset.orderEmbOfFin_mem σ rfl q) hcard.ge
  push Not at hab_ne; obtain ⟨q₀, hq₀⟩ := hab_ne
  have hex : ∃ q : ℕ, ∃ hq : q < σ.card, a ⟨q, hq⟩ ≠ b ⟨q, hq⟩ := ⟨q₀.val, q₀.isLt, hq₀⟩
  refine ⟨⟨Nat.find hex, (Nat.find_spec hex).1⟩, fun q hqp ↦ ?_, (Nat.find_spec hex).2⟩
  have hmin := Nat.find_min hex (Fin.lt_def.mp hqp); push Not at hmin; exact hmin q.isLt

/-- **Coordinatewise lexicographic comparison of equal-cardinality finite subsets of `Fin n`.** -/
theorem finset_lex_le_iff {n : ℕ} {τ σ : Finset (Fin n)} (hcard : τ.card = σ.card) :
    (σ.sum fun v ↦ Finsupp.single v 1) ≼[MonomialOrder.lex]
        (τ.sum fun v ↦ Finsupp.single v 1) ↔
      τ = σ ∨ ∃ p : Fin σ.card, (∀ q < p, τ.orderEmbOfFin hcard q = σ.orderEmbOfFin rfl q) ∧
          τ.orderEmbOfFin hcard p < σ.orderEmbOfFin rfl p := by
  classical
  let a := τ.orderEmbOfFin hcard; let b := σ.orderEmbOfFin rfl
  change toLex (σ.sum fun v ↦ Finsupp.single v (1 : ℕ)) ≤
    toLex (τ.sum fun v ↦ Finsupp.single v (1 : ℕ)) ↔ _
  constructor
  · intro hle; by_cases hτσ : τ = σ
    · exact Or.inl hτσ
    · obtain ⟨p, hpre, hpne⟩ := exists_first_diff_of_ne hcard hτσ
      refine Or.inr ⟨p, hpre, lt_of_le_of_ne ?_ hpne⟩; by_contra! hbp_lt
      exact not_lt_of_ge hle (finset_toLex_lt_of_first_diff b a
        (Finset.range_orderEmbOfFin σ rfl) (Finset.range_orderEmbOfFin τ hcard)
        p (fun q hq ↦ (hpre q hq).symm) hbp_lt)
  · rintro (rfl | ⟨p, hpre, hltp⟩)
    · exact le_rfl
    · exact (finset_toLex_lt_of_first_diff a b
        (Finset.range_orderEmbOfFin τ hcard) (Finset.range_orderEmbOfFin σ rfl) p hpre hltp).le
private lemma card_le_sub_min' {n : ℕ} (σ : Finset (Fin n)) (h : σ.Nonempty) :
    σ.card ≤ n - (σ.min' h).val := by
  simpa [Fin.card_Ici] using Finset.card_le_card (fun x hx ↦ Finset.mem_Ici.mpr (σ.min'_le x hx))

/-- Initial contiguous segment `{i₀, i₀ + 1, ..., i₀ + s - 1}` of `σ`. -/
def initSegmentFinset {n : ℕ} (σ : Finset (Fin n)) : Finset (Fin n) :=
  if h : σ.Nonempty then Finset.Icc (σ.min' h) ⟨(σ.min' h).val + σ.card - 1, by
    have hcard := card_le_sub_min' σ h; have _hpos : 0 < σ.card := h.card_pos; omega⟩ else ∅
/-- Definitional unfolding of `MvPolynomial.initSegmentFinset`. -/
lemma initSegmentFinset_def {n : ℕ} (σ : Finset (Fin n)) : initSegmentFinset σ =
      if h : σ.Nonempty then Finset.Icc (σ.min' h) ⟨(σ.min' h).val + σ.card - 1, by
        have hcard := card_le_sub_min' σ h; have _hpos : 0 < σ.card := h.card_pos; omega⟩
      else ∅ := rfl
/-- `initSegmentFinset σ` has the same cardinality as `σ`. -/
@[simp] theorem card_initSegmentFinset {n : ℕ} (σ : Finset (Fin n)) :
    (initSegmentFinset σ).card = σ.card := by
  by_cases h : σ.Nonempty
  · rw [initSegmentFinset, dite_eq_left h, Fin.card_Icc]
    have hcard := card_le_sub_min' σ h; have _hpos : 0 < σ.card := h.card_pos
    have hmin_lt := (σ.min' h).isLt
    have hmk : (⟨(σ.min' h).val + σ.card - 1, by omega⟩ : Fin n).val =
        (σ.min' h).val + σ.card - 1 := rfl; rw [hmk]; omega
  · rw [initSegmentFinset, dite_eq_right h, Finset.card_empty,
      Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

/-- Tail segment `{i₀} ∪ {n - s + 1, ..., n - 1}` of `σ`. -/
def tailSegmentFinset {n : ℕ} (σ : Finset (Fin n)) : Finset (Fin n) :=
  if h : σ.Nonempty then
    insert (σ.min' h) (Finset.univ.filter fun v : Fin n ↦ n - σ.card + 1 ≤ v.val) else ∅
/-- Definitional unfolding of `MvPolynomial.tailSegmentFinset`. -/
lemma tailSegmentFinset_def {n : ℕ} (σ : Finset (Fin n)) : tailSegmentFinset σ =
      if h : σ.Nonempty then
        insert (σ.min' h) (Finset.univ.filter fun v : Fin n ↦ n - σ.card + 1 ≤ v.val)
      else ∅ := rfl
/-- `tailSegmentFinset σ` has the same cardinality as `σ`. -/
@[simp] theorem card_tailSegmentFinset {n : ℕ} (σ : Finset (Fin n)) :
    (tailSegmentFinset σ).card = σ.card := by
  by_cases h : σ.Nonempty
  · rw [tailSegmentFinset, dite_eq_left h]
    have hcard := card_le_sub_min' σ h; have hpos := h.card_pos; have hmin_lt := (σ.min' h).isLt
    rw [Finset.card_insert_of_notMem (fun hm ↦ by rw [Finset.mem_filter] at hm; omega)]
    by_cases hs1 : σ.card = 1
    · rw [show Finset.univ.filter (fun v : Fin n ↦ n - σ.card + 1 ≤ v.val) = ∅ by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; have hn : 1 ≤ n := hs1 ▸ hcard.trans (Nat.sub_le n _); omega,
        Finset.card_empty, hs1]
    · let k : Fin n := ⟨n - σ.card + 1, by omega⟩
      rw [show Finset.univ.filter (fun v : Fin n ↦ n - σ.card + 1 ≤ v.val) = Finset.Ici k by
        ext v; simp [Fin.le_def, k], Fin.card_Ici]; simp only [k]; omega
  · rw [tailSegmentFinset, dite_eq_right h, Finset.card_empty,
      Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

/-- **Lower Borel sandwich for square-free lex-segment ideals.** -/
theorem sfPrincipalBorelIdeal_initSegmentFinset_le_sfLexIdeal (R : Type*) [CommSemiring R]
    {n : ℕ} (σ : Finset (Fin n)) :
    sfPrincipalBorelIdeal R (initSegmentFinset σ) ≤ sfLexIdeal R σ := by
  rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]; rintro _ ⟨τ, hmove, rfl⟩
  by_cases h : σ.Nonempty
  · have hcard : τ.card = σ.card := hmove.card_eq.trans (card_initSegmentFinset σ)
    refine squarefreeMonomial_mem_sfLexIdeal_of_lex hcard ?_; rw [finset_lex_le_iff hcard]
    let a := τ.orderEmbOfFin hcard; let b := σ.orderEmbOfFin rfl
    have hcard' := card_le_sub_min' σ h; have hpos := h.card_pos; have hmin_lt := (σ.min' h).isLt
    let hi : Fin n := ⟨(σ.min' h).val + σ.card - 1, by omega⟩
    have hle_init : σ.min' h ≤ hi := Fin.le_def.mpr (by simp [hi]; omega)
    rw [show initSegmentFinset σ = Finset.Icc (σ.min' h) hi by
      rw [initSegmentFinset, dite_eq_left h]] at hmove
    obtain ⟨_, hτ_le⟩ := (isSquarefreeBorelMove_Icc_iff hle_init τ).mp hmove
    have ha0_le : a ⟨0, hpos⟩ ≤ b ⟨0, hpos⟩ := by
      have hinit_pos : 0 < (Finset.Icc (σ.min' h) hi).card :=
        (isSquarefreeBorelMove_iff_orderEmb.mp hmove).1 ▸ (hcard.symm ▸ hpos)
      rw [orderEmbOfFin_eq_of_eq τ τ rfl hcard rfl
          (i₁ := ⟨0, hpos⟩) (i₂ := ⟨0, hcard.symm ▸ hpos⟩) rfl,
        Finset.orderEmbOfFin_zero rfl hpos]
      exact ((isSquarefreeBorelMove_iff_orderEmb.mp hmove).2 ⟨0, hcard.symm ▸ hpos⟩).trans
        ((Finset.orderEmbOfFin_zero rfl hinit_pos).trans (min'_Icc_fin hle_init)).le
    rcases lt_or_eq_of_le ha0_le with ha0_lt | ha0_eq
    · exact Or.inr ⟨⟨0, hpos⟩, fun q hq ↦ absurd (Fin.lt_def.mp hq) (Nat.not_lt_zero q.val), ha0_lt⟩
    · have hIcc_card : (Finset.Icc (σ.min' h) hi).card = σ.card := by
        rw [Fin.card_Icc]; simp [hi]; omega
      have hτ_eq_Icc := Finset.eq_of_subset_of_card_le (fun x hx ↦ Finset.mem_Icc.mpr ⟨by
        obtain ⟨q, rfl⟩ : x ∈ Set.range a :=
          (Finset.range_orderEmbOfFin τ hcard).symm ▸ Finset.mem_coe.mpr hx
        exact (Finset.orderEmbOfFin_zero rfl hpos) ▸ ha0_eq ▸
          a.monotone (Fin.le_def.mpr (Nat.zero_le _)), hτ_le x hx⟩) (hIcc_card.trans hcard.symm).le
      have hall_le : ∀ q : Fin σ.card, a q ≤ b q := fun q ↦ by
        have h1 := orderEmbOfFin_eq_of_eq τ (Finset.Icc (σ.min' h) hi) hτ_eq_Icc hcard rfl
          (i₁ := q) (i₂ := ⟨q.val, hIcc_card.symm ▸ q.isLt⟩) rfl
        change a q =
          (Finset.Icc (σ.min' h) hi).orderEmbOfFin rfl ⟨q.val, hIcc_card.symm ▸ q.isLt⟩ at h1
        have haq := (congrArg Fin.val h1).trans (orderEmbOfFin_Icc (σ.min' h) hi hle_init _)
        have hadd := strictMono_nat_add_le (fun p ↦ (b p).val) (fun _ _ hp ↦ b.strictMono hp)
          (q := ⟨0, hpos⟩) (r := q) (Fin.le_def.mpr (Nat.zero_le _))
        rw [congrArg Fin.val (Finset.orderEmbOfFin_zero rfl hpos)] at hadd
        exact Fin.le_def.mpr (by rw [haq]; exact hadd)
      by_cases hτσ : τ = σ
      · exact Or.inl hτσ
      · obtain ⟨p, hpre, hpne⟩ := exists_first_diff_of_ne hcard hτσ
        exact Or.inr ⟨p, hpre, lt_of_le_of_ne (hall_le p) hpne⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    rw [show initSegmentFinset (∅ : Finset (Fin n)) = ∅ by
      rw [initSegmentFinset, dite_eq_right Finset.not_nonempty_empty]] at hmove
    obtain rfl : τ = ∅ := Finset.card_eq_zero.mp hmove.card_eq
    exact squarefreeMonomial_mem_sfLexIdeal_of_lex rfl le_rfl

/-- **Upper Borel sandwich for square-free lex-segment ideals.** -/
theorem sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset (R : Type*) [CommSemiring R]
    {n : ℕ} (σ : Finset (Fin n)) :
    sfLexIdeal R σ ≤ sfPrincipalBorelIdeal R (tailSegmentFinset σ) := by
  rw [sfLexIdeal_def, Ideal.span_le]; rintro _ ⟨τ, ⟨hcard, hlex⟩, rfl⟩
  refine squarefreeMonomial_mem_sfPrincipalBorelIdeal ?_
  by_cases h : σ.Nonempty
  · have htail_card : (tailSegmentFinset σ).card = σ.card := card_tailSegmentFinset σ
    rw [isSquarefreeBorelMove_iff_orderEmb]; refine ⟨hcard.trans htail_card.symm, fun r ↦ ?_⟩
    let r' : Fin σ.card := ⟨r.val, hcard ▸ r.isLt⟩
    let r'' : Fin (tailSegmentFinset σ).card := ⟨r.val, (hcard.trans htail_card.symm) ▸ r.isLt⟩
    rw [orderEmbOfFin_eq_of_eq τ τ rfl rfl hcard (i₁ := r) (i₂ := r') rfl,
      orderEmbOfFin_eq_of_eq (tailSegmentFinset σ) (tailSegmentFinset σ) rfl rfl htail_card
        (i₁ := r'') (i₂ := r') rfl]
    have hcard_le := card_le_sub_min' σ h; have hpos := h.card_pos; have hmin_lt := (σ.min' h).isLt
    let g : Fin σ.card → Fin n := fun q ↦
      if hq : q.val = 0 then σ.min' h else ⟨n - σ.card + q.val, by have := q.isLt; omega⟩
    have hg_mono : StrictMono g := fun q₁ q₂ hq ↦ by
      have hq' : q₁.val < q₂.val := hq; have hq₂ : q₂.val ≠ 0 := by omega
      by_cases hq₁ : q₁.val = 0
      · simp only [g, dite_eq_left hq₁, dite_eq_right hq₂, Fin.lt_def]; omega
      · simp only [g, dite_eq_right hq₁, dite_eq_right hq₂, Fin.lt_def]; omega
    have hg_mem : ∀ q : Fin σ.card, g q ∈ tailSegmentFinset σ := fun q ↦ by
      rw [tailSegmentFinset, dite_eq_left h]
      by_cases hq : q.val = 0
      · simp only [g, dite_eq_left hq]; exact Finset.mem_insert_self _ _
      · simp only [g, dite_eq_right hq]
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩)
    rw [← congrArg (fun f : Fin σ.card → Fin n ↦ f r')
      (Finset.orderEmbOfFin_unique htail_card hg_mem hg_mono)]
    by_cases hr0 : r'.val = 0
    · simp only [g, dite_eq_left hr0]; rw [← (Fin.ext hr0.symm : (⟨0, hpos⟩ : Fin σ.card) = r'),
        ← Finset.orderEmbOfFin_zero rfl hpos]
      rcases (finset_lex_le_iff hcard).mp hlex with rfl | ⟨p, hpre, hltp⟩
      · exact le_rfl
      · by_cases hp0 : p.val = 0
        · exact ((Fin.ext hp0.symm : (⟨0, hpos⟩ : Fin σ.card) = p) ▸ hltp).le
        · exact (hpre ⟨0, hpos⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero hp0))).le
    · simp only [g, dite_eq_right hr0, Fin.le_def]
      let last : Fin σ.card := ⟨σ.card - 1, Nat.sub_lt hpos one_pos⟩
      have hadd := strictMono_nat_add_le (fun q ↦ (τ.orderEmbOfFin hcard q).val)
        (fun _ _ hq ↦ (τ.orderEmbOfFin hcard).strictMono hq) (q := r') (r := last)
        (Fin.le_def.mpr (by simp [last]; omega))
      have hr_lt : r'.val < σ.card := r'.isLt
      have hlast_lt : (τ.orderEmbOfFin hcard last).val < n := (τ.orderEmbOfFin hcard last).isLt
      have hlast_val : last.val = σ.card - 1 := rfl; rw [hlast_val] at hadd; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h; subst h
    obtain rfl : τ = ∅ := Finset.card_eq_zero.mp hcard
    rw [show tailSegmentFinset (∅ : Finset (Fin n)) = ∅ by
      rw [tailSegmentFinset, dite_eq_right Finset.not_nonempty_empty]]
end LexSegmentIdeals

/-! ### 6. Concrete `Fin 4` witnesses in `MvPolynomial (Fin 4) ℚ` -/

section Witnesses
private lemma witness_orderEmb_pair (a b : Fin 4) (hab : a < b) :
    ∀ (h0 : 0 < ({a, b} : Finset (Fin 4)).card) (h1 : 1 < ({a, b} : Finset (Fin 4)).card),
      ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨0, h0⟩ = a ∧
        ({a, b} : Finset (Fin 4)).orderEmbOfFin rfl ⟨1, h1⟩ = b := by
  intro h0 h1; have hcard : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab.ne
  have hemb := congrFun (Finset.orderEmbOfFin_unique (f := (![a, b] : Fin 2 → Fin 4)) hcard
    (fun i ↦ by fin_cases i <;> simp) (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all))
  exact ⟨by rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hcard (i₁ := ⟨0, h0⟩) (i₂ := ⟨0, by decide⟩) rfl,
      ← hemb ⟨0, by decide⟩]; rfl,
    by rw [orderEmbOfFin_eq_of_eq _ _ rfl rfl hcard (i₁ := ⟨1, h1⟩) (i₂ := ⟨1, by decide⟩) rfl,
      ← hemb ⟨1, by decide⟩]; rfl⟩

/-- Concrete `Fin 4` witness for Francisco–Mermin–Schweig minimal primes. -/
theorem sfPrincipalBorelWitness_minimalPrimes : let σ : Finset (Fin 4) := {1, 3}
    (∀ r : Fin σ.card, IsGapIndex σ r) ∧
      coordVarIdeal ℚ (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) ∈
        (sfPrincipalBorelIdeal ℚ σ).minimalPrimes ∧
      coordVarIdeal ℚ (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈
        (sfPrincipalBorelIdeal ℚ σ).minimalPrimes ∧
      coordVarIdeal ℚ (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∈
        (sfPrincipalBorelIdeal ℚ σ).minimalPrimes := by
  intro σ; have hcard : σ.card = 2 := by decide
  have hemb0 : σ.orderEmbOfFin rfl ⟨0, by decide⟩ = (1 : Fin 4) :=
    (witness_orderEmb_pair 1 3 (by decide) (by decide) (by decide)).1
  have hemb1 : σ.orderEmbOfFin rfl ⟨1, by decide⟩ = (3 : Fin 4) :=
    (witness_orderEmb_pair 1 3 (by decide) (by decide) (by decide)).2
  have hgap : ∀ r : Fin σ.card, IsGapIndex σ r := fun r ↦ by
    have hr2 : r.val < 2 := hcard ▸ r.isLt
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
    · obtain rfl : r = ⟨0, by decide⟩ := Fin.ext hr0
      refine Or.inr ⟨by omega, ?_⟩; rw [hemb0, hemb1]; decide
    · obtain rfl : r = ⟨1, by decide⟩ := Fin.ext hr1; exact Or.inl (by omega)
  have htail0 : tailInterval σ ⟨0, by decide⟩ = ({0, 1} : Finset (Fin 4)) := by
    ext x; rw [mem_tailInterval, hemb0]; dsimp only [σ]; fin_cases x <;> decide
  have htail1 : tailInterval σ ⟨1, by decide⟩ = ({1, 2, 3} : Finset (Fin 4)) := by
    ext x; rw [mem_tailInterval, hemb1]; dsimp only [σ]; fin_cases x <;> decide
  refine ⟨hgap, htail0 ▸ coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex (K := ℚ) σ
      (hgap ⟨0, by decide⟩),
    htail1 ▸ coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex (K := ℚ) σ
      (hgap ⟨1, by decide⟩), ?_⟩
  rw [mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  have hmove023 : IsSquarefreeBorelMove ({0, 2, 3} : Finset (Fin 4))
      (tailInterval σ ⟨1, by decide⟩) := htail1 ▸
    IsSquarefreeBorelMove.of_sfBorelStep ⟨0, 1, by decide, by decide, by decide, by decide⟩
  refine ⟨{0, 2, 3}, rfl, ⟨⟨1, by decide⟩, {0, 2, 3}, hmove023, Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hqτ, hτD⟩ hD023
  have hτ023 : τ ⊆ ({0, 2, 3} : Finset (Fin 4)) := hτD.trans hD023
  have hq2 : q.val < 2 := hcard ▸ q.isLt
  rcases (by omega : q.val = 0 ∨ q.val = 1) with hq0 | hq1
  · obtain rfl : q = ⟨0, by decide⟩ := Fin.ext hq0; rw [htail0] at hqτ
    have hτ0 : τ ⊆ ({0} : Finset (Fin 4)) := fun x hx ↦ by
      have h1 := ((isSquarefreeBorelMove_Icc_iff (by decide : (0 : Fin 4) ≤ 1) τ).mp hqτ).2 x hx
      have h2 := hτ023 hx; fin_cases x <;> simp_all
    have hcard_τ : τ.card = 2 := hqτ.card_eq
    have hcard_le : τ.card ≤ 1 := Finset.card_le_card hτ0; omega
  · obtain rfl : q = ⟨1, by decide⟩ := Fin.ext hq1; rw [htail1] at hqτ
    exact (Finset.eq_of_subset_of_card_le hτ023 (hqτ.card_eq.trans (by decide)).ge) ▸ hτD
/-- Concrete `Fin 4` witness for the CKSV submatrix reduction lemma. -/
theorem sfPrincipalBorelWitness_submatrix_sum :
    let σ : Finset (Fin 4) := {1, 3}; let x : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 4, 1 / 4]
    ∀ C : Finset (Fin 4),
      coordVarIdeal ℚ (C : Set (Fin 4)) ∈ (sfPrincipalBorelIdeal ℚ σ).minimalPrimes →
      1 ≤ ∑ v ∈ C, x v := by
  intro σ x C hC; have hs : σ.Nonempty := ⟨1, by decide⟩; have hcard : σ.card = 2 := by decide
  have hemb0 : σ.orderEmbOfFin rfl ⟨0, by decide⟩ = (1 : Fin 4) :=
    (witness_orderEmb_pair 1 3 (by decide) (by decide) (by decide)).1
  have hemb1 : σ.orderEmbOfFin rfl ⟨1, by decide⟩ = (3 : Fin 4) :=
    (witness_orderEmb_pair 1 3 (by decide) (by decide) (by decide)).2
  refine forall_le_sum_of_monotone_submatrix hs x (fun r ↦ ?_) (fun a b hab hb ↦ ?_)
    (fun v hv _ ↦ ?_) hC
  · have hr2 : r.val < 2 := hcard ▸ r.isLt
    rcases (by omega : r.val = 0 ∨ r.val = 1) with hr0 | hr1
    · obtain rfl : r = ⟨0, by decide⟩ := Fin.ext hr0
      rw [show tailInterval σ ⟨0, by decide⟩ = ({0, 1} : Finset (Fin 4)) by
        ext v; rw [mem_tailInterval, hemb0]; dsimp only [σ]; fin_cases v <;> decide]; norm_num [x]
    · obtain rfl : r = ⟨1, by decide⟩ := Fin.ext hr1
      rw [show tailInterval σ ⟨1, by decide⟩ = ({1, 2, 3} : Finset (Fin 4)) by
        ext v; rw [mem_tailInterval, hemb1]; dsimp only [σ]; fin_cases v <;> decide]; norm_num [x]
  · dsimp only [σ] at hb ⊢; fin_cases a <;> fin_cases b <;> simp [x] at hab hb ⊢
  · dsimp only [σ] at hv ⊢; fin_cases v <;> simp [x] at hv ⊢ <;> norm_num
/-- Concrete `Fin 4` witness for the square-free lex-segment Borel sandwich. -/
theorem sfLexWitness_sandwich : let σ : Finset (Fin 4) := {1, 3}
    initSegmentFinset σ = {1, 2} ∧ tailSegmentFinset σ = {1, 3} ∧
      sfPrincipalBorelIdeal ℚ (initSegmentFinset σ) ≤ sfLexIdeal ℚ σ ∧
      sfLexIdeal ℚ σ ≤ sfPrincipalBorelIdeal ℚ (tailSegmentFinset σ) ∧
      squarefreeMonomial ℚ ({0, 3} : Finset (Fin 4)) ∈ sfLexIdeal ℚ σ ∧
      squarefreeMonomial ℚ ({0, 3} : Finset (Fin 4)) ∉
        sfPrincipalBorelIdeal ℚ ({1, 2} : Finset (Fin 4)) := by
  intro σ; dsimp only [σ]
  refine ⟨by decide, by decide, sfPrincipalBorelIdeal_initSegmentFinset_le_sfLexIdeal ℚ _,
    sfLexIdeal_le_sfPrincipalBorelIdeal_tailSegmentFinset ℚ _, ?_, ?_⟩
  · have hcard_eq : ({0, 3} : Finset (Fin 4)).card = ({1, 3} : Finset (Fin 4)).card := by decide
    refine squarefreeMonomial_mem_sfLexIdeal_of_lex hcard_eq ?_
    rw [finset_lex_le_iff hcard_eq]; right
    have hpos13 : 0 < ({1, 3} : Finset (Fin 4)).card := by decide
    refine ⟨⟨0, hpos13⟩, fun q hq ↦ absurd (Fin.lt_def.mp hq) (Nat.not_lt_zero q.val), ?_⟩
    rw [orderEmbOfFin_eq_of_eq _ _ rfl hcard_eq rfl (i₁ := ⟨0, hpos13⟩) (i₂ := ⟨0, by decide⟩) rfl,
      (witness_orderEmb_pair 0 3 (by decide) (by decide) (by decide)).1,
      orderEmbOfFin_eq_of_eq _ _ rfl rfl rfl (i₁ := ⟨0, hpos13⟩) (i₂ := ⟨0, by decide⟩) rfl,
      (witness_orderEmb_pair 1 3 (by decide) (by decide) (by decide)).1]; decide
  · rw [sfPrincipalBorelIdeal_def, squarefreeMonomial_mem_sfBorelIdeal_iff_of_card_eq
      (fun τ hτ ↦ by rw [Set.mem_singleton_iff.mp hτ]; decide)]
    rintro ⟨τ, hτ, hmove⟩; subst hτ
    rw [show ({1, 2} : Finset (Fin 4)) = Finset.Icc 1 2 by decide,
      isSquarefreeBorelMove_Icc_iff (by decide : (1 : Fin 4) ≤ 2)] at hmove
    exact absurd (hmove.2 3 (by decide)) (by decide)
end Witnesses
end MvPolynomial
end
