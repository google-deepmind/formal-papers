module

public import PaperLib.Analysis.TotalPositivity.CompoundMatrix
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Instances.Real.Lemmas

import PaperLib.Analysis.TotalPositivity.Basic

/-!
# Vector Sign Variation and Karlin's Variation-Bounding Theorem

Alternating-subsequence characterization of zero-stripped vector sign variation
`Matrix.signVariation`, pullback monotonicity, zero-padding invariance, topological
lower-semicontinuity over `ℝ`, unimodality characterization via forward differences
`Matrix.vecForwardDiff`, Karlin's characterization of `(k - 1)`-variation bounding matrices via
`k`-sign consistency (`Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq`,
`Matrix.isVariationBounding_pred_iff_isSignConsistent`), and concrete `Fin 3 × Fin 2` positive and
negative witnesses.

## Main declarations

* Sign variation: `Matrix.neg_one_le_signVariation`,
  `Matrix.le_signVariation_iff_exists_alternating`, `Matrix.signVariation_comp_orderEmbedding_le`,
  `Matrix.signVariation_eq_of_support_subset_range`, `Matrix.signVariation_extend_zero`,
  `Matrix.IsVariationBounding.submatrix_cols`, `Matrix.isOpen_le_signVariation`,
  `Matrix.isClosed_signVariation_le`, `Matrix.signVariation_le_of_tendsto`.
* Unimodality via forward differences:
  `Matrix.isUnimodalFin_iff_not_exists_neg_lt_pos_vecForwardDiff`,
  `Matrix.isUnimodalFin_iff_signVariation_vecForwardDiff`.
* Karlin's variation-bounding characterization:
  `Matrix.IsStrictlySignConsistent.signVariation_mulVec_le_pred`,
  `Matrix.IsStrictlySignConsistent.isVariationBounding_pred`,
  `Matrix.IsSignConsistent.isVariationBounding_pred`,
  `Matrix.isVariationBounding_pred_iff_isSignConsistent_of_rank_eq`,
  `Matrix.isVariationBounding_pred_iff_isSignConsistent`.
* Witnesses: `Matrix.isVariationBounding_witness_finThree_finTwo`,
  `Matrix.exists_isVariationBounding_finThree_finTwo`,
  `Matrix.not_isVariationBounding_transpose_witness_finThree_finTwo`,
  `Matrix.exists_not_isVariationBounding_finThree_finTwo`.

## References

* Maya V. Marmary, Christian Grussler, *Tractable Downfall of Basis Pursuit in Structured Sparse
  Optimization*, arXiv:2503.19126 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Alternating-subsequence characterization of `signVariation` and corollaries -/

section SignVariationAlternating

/-- Universal lower bound `-1 ≤ S(u)` for every vector `u : Fin n → R`. -/
theorem neg_one_le_signVariation {n : ℕ} {R : Type*} [Mul R] [Zero R] [Preorder R]
    [DecidableEq R] [DecidableLT R] (u : Fin n → R) : (-1 : ℤ) ≤ signVariation u := by
  by_cases hu : u = 0
  · simp [hu]
  · linarith [signVariation_nonneg_of_ne_zero hu]

section ListBasicHelpers

private lemma listSignChanges_le_cons {R : Type*} [Mul R] [Zero R] [Preorder R] [DecidableLT R]
    (a : R) : ∀ l : List R, listSignChanges l ≤ listSignChanges (a :: l)
  | [] => by simp
  | b :: rest => by rw [listSignChanges_cons_cons]; omega

private lemma listSignChanges_ofFn_eq_of_alternating {R : Type*} [Mul R] [Zero R] [Preorder R]
    [DecidableLT R] : ∀ {k : ℕ} (v : Fin (k + 1) → R),
      (∀ r : Fin k, v r.castSucc * v r.succ < 0) → listSignChanges (List.ofFn v) = k
  | 0, v, _ => by rw [List.ofFn_succ, List.ofFn_zero, listSignChanges_singleton]
  | k + 1, v, halt => by
    have h1 := listSignChanges_ofFn_eq_of_alternating (v ∘ Fin.succ) fun r ↦ by
      simpa only [Function.comp_apply, Fin.succ_castSucc] using halt r.succ
    have h0 : v 0 * v (Fin.succ 0) < 0 := halt 0
    have hfn : (fun i : Fin (k + 1) ↦ v i.succ) = v ∘ Fin.succ := rfl
    rw [List.ofFn_succ, hfn]; conv_lhs => rw [List.ofFn_succ]
    rw [listSignChanges_cons_cons, ← List.ofFn_succ, h1]
    change (if v 0 * v (Fin.succ 0) < 0 then 1 else 0) + k = k + 1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; omega

private lemma ofFn_comp_sublist {R : Type*} : ∀ {n m : ℕ} (u : Fin n → R) (γ : Fin m ↪o Fin n),
    List.Sublist (List.ofFn (u ∘ γ)) (List.ofFn u)
  | 0, 0, _, _ => List.Sublist.slnil
  | 0, _ + 1, _, γ => Fin.elim0 (γ 0)
  | _ + 1, 0, _, _ => List.nil_sublist _
  | n + 1, m + 1, u, γ => by
    rw [List.ofFn_succ (f := u), show (fun i : Fin n ↦ u i.succ) = u ∘ Fin.succ from rfl]
    rcases Fin.eq_zero_or_eq_succ (γ 0) with h0 | ⟨j₀, hj₀⟩
    · choose g hg using fun r : Fin m ↦ (Fin.eq_zero_or_eq_succ (γ r.succ)).resolve_left
        fun hz ↦ γ.injective.ne (Fin.succ_ne_zero r) (hz.trans h0.symm)
      let γ' : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono g fun a b hab ↦ by
        rw [← Fin.succ_lt_succ_iff, ← hg a, ← hg b]
        exact γ.strictMono (Fin.succ_lt_succ_iff.mpr hab)
      have htail : (fun r : Fin m ↦ (u ∘ γ) r.succ) = (u ∘ Fin.succ) ∘ γ' :=
        funext fun r ↦ by simp only [Function.comp_apply, hg r]; rfl
      rw [List.ofFn_succ, htail, Function.comp_apply, h0]
      exact List.Sublist.cons_cons (u 0) (ofFn_comp_sublist (u ∘ Fin.succ) γ')
    · choose g hg using fun r : Fin (m + 1) ↦ (Fin.eq_zero_or_eq_succ (γ r)).resolve_left
        fun hz ↦ by
          have hle := γ.monotone (Fin.zero_le r)
          rw [hj₀, hz] at hle; exact not_le_of_gt (Fin.succ_pos j₀) hle
      let γ' : Fin (m + 1) ↪o Fin n := OrderEmbedding.ofStrictMono g fun a b hab ↦ by
        rw [← Fin.succ_lt_succ_iff, ← hg a, ← hg b]; exact γ.strictMono hab
      have heq : u ∘ γ = (u ∘ Fin.succ) ∘ γ' :=
        funext fun r ↦ by simp only [Function.comp_apply, hg r]; rfl
      rw [heq]; exact List.Sublist.cons (u 0) (ofFn_comp_sublist (u ∘ Fin.succ) γ')

private lemma nonzeroEntries_fin_zero {R : Type*} [Zero R] [DecidableEq R] (u : Fin 0 → R) :
    nonzeroEntries u = [] := by simp [nonzeroEntries_def]

private lemma nonzeroEntries_succ_of_eq_zero {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {u : Fin (n + 1) → R} (h0 : u 0 = 0) : nonzeroEntries u = nonzeroEntries (u ∘ Fin.succ) := by
  rw [nonzeroEntries_def, nonzeroEntries_def, List.ofFn_succ, List.filter_cons_of_neg]; · rfl
  simp [h0]

private lemma nonzeroEntries_succ_of_ne_zero {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    {u : Fin (n + 1) → R} (h0 : u 0 ≠ 0) :
    nonzeroEntries u = u 0 :: nonzeroEntries (u ∘ Fin.succ) := by
  rw [nonzeroEntries_def, nonzeroEntries_def, List.ofFn_succ, List.filter_cons_of_pos]; · rfl
  simp [h0]

private def consLtOrderEmb {k m : ℕ} {j : Fin m} (γ' : Fin (k + 1) ↪o Fin m)
    (hj : j < γ' 0) : Fin (k + 2) ↪o Fin m :=
  OrderEmbedding.ofStrictMono (Fin.cons j γ') fun a b ↦ by
    refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
    · exact fun hab ↦ absurd hab (lt_irrefl 0)
    · exact fun _ ↦ hj.trans_le (γ'.monotone (Fin.zero_le b'))
    · exact fun hab ↦ absurd hab (not_lt_of_gt (Fin.succ_pos a'))
    · intro hab; rw [Fin.succ_lt_succ_iff] at hab; exact γ'.strictMono hab

private lemma consLtOrderEmb_zero {k m : ℕ} {j : Fin m} (γ' : Fin (k + 1) ↪o Fin m)
    (hj : j < γ' 0) : consLtOrderEmb γ' hj 0 = j := rfl

private lemma consLtOrderEmb_succ {k m : ℕ} {j : Fin m} (γ' : Fin (k + 1) ↪o Fin m)
    (hj : j < γ' 0) (r : Fin (k + 1)) : consLtOrderEmb γ' hj r.succ = γ' r := rfl

private lemma mul_extend_zero_eq_submatrix_mulVec {n m k : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin n) (Fin m) R) (β : Fin k ↪o Fin m) (v : Fin k → R) :
    X *ᵥ Function.extend β v (0 : Fin m → R) = (X.submatrix id β) *ᵥ v := by
  ext i; simp only [mulVec, dotProduct, submatrix_apply, id_eq]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image β))]
  · rw [Finset.sum_image (fun a _ b _ hab ↦ β.injective hab)]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [β.injective.extend_apply]
  · intro j _ hj
    simp [Function.extend_apply' v (0 : Fin m → R) j (by simpa [Finset.mem_image] using hj)]

private lemma neg_one_pow_mul_succ {R : Type*} [CommRing R] (r : ℕ) :
    (-1 : R) ^ r * (-1 : R) ^ (r + 1) = -1 := by
  rw [← pow_add, show r + (r + 1) = 2 * r + 1 by omega, pow_add, pow_mul,
    neg_one_sq, one_pow, one_mul, pow_one]

private lemma neg_one_pow_mul_self {R : Type*} [CommRing R] (r : ℕ) :
    (-1 : R) ^ r * (-1 : R) ^ r = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
end ListBasicHelpers
section OrderedRing
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
private lemma mul_neg_or_mul_neg_of_mul_neg {x y z : R} (hxz : x * z < 0) (hy : y ≠ 0) :
    x * y < 0 ∨ y * z < 0 := by
  by_contra h; push Not at h; have heq : (x * y) * (y * z) = (x * z) * (y * y) := by ring
  linarith [mul_nonneg h.1 h.2, mul_neg_of_neg_of_pos hxz (mul_self_pos.mpr hy)]

private lemma listSignChanges_cons_le_cons_cons {x y : R} (hy : y ≠ 0) :
    ∀ l : List R, listSignChanges (x :: l) ≤ listSignChanges (x :: y :: l)
  | [] => by simp
  | z :: rest => by
    simp only [listSignChanges_cons_cons]
    by_cases hxz : x * z < 0
    · rcases mul_neg_or_mul_neg_of_mul_neg hxz hy with hxy | hyz
      · simp only [hxz, hxy, ↓reduceIte]; omega
      · simp only [hxz, hyz, ↓reduceIte]; omega
    · simp only [hxz, ↓reduceIte]; omega

private lemma listSignChanges_cons_sublist_le {l₁ l₂ : List R} (hsub : List.Sublist l₁ l₂) :
    ∀ {x : R}, x ≠ 0 → (∀ z ∈ l₂, z ≠ 0) →
      listSignChanges (x :: l₁) ≤ listSignChanges (x :: l₂) := by
  induction hsub with
  | slnil => intro _ _ _; exact le_rfl
  | @cons l₁ l₂ y _ ih =>
    intro x _ hl₂; have hy : y ≠ 0 := hl₂ y List.mem_cons_self
    refine (listSignChanges_cons_le_cons_cons hy l₁).trans ?_
    simp only [listSignChanges_cons_cons]
    exact Nat.add_le_add_left (ih hy fun z hz ↦ hl₂ z (List.mem_cons_of_mem y hz)) _
  | @cons_cons l₁ l₂ y _ ih =>
    intro x _ hl₂; simp only [listSignChanges_cons_cons]
    exact Nat.add_le_add_left
      (ih (hl₂ y List.mem_cons_self) fun z hz ↦ hl₂ z (List.mem_cons_of_mem y hz)) _

private lemma listSignChanges_sublist_le {l₁ l₂ : List R} (hsub : List.Sublist l₁ l₂)
    (hl₂ : ∀ z ∈ l₂, z ≠ 0) : listSignChanges l₁ ≤ listSignChanges l₂ := by
  induction hsub with
  | slnil => exact le_rfl
  | @cons l₁ l₂ y _ ih =>
    exact (ih fun z hz ↦ hl₂ z (List.mem_cons_of_mem y hz)).trans (listSignChanges_le_cons y l₂)
  | @cons_cons l₁ l₂ y hsub _ =>
    exact listSignChanges_cons_sublist_le hsub (hl₂ y List.mem_cons_self)
      fun z hz ↦ hl₂ z (List.mem_cons_of_mem y hz)

private lemma exists_alternating_of_nonzeroEntries_eq_cons :
    ∀ {n k : ℕ} {u : Fin n → R} {b : R} {rest : List R},
      nonzeroEntries u = b :: rest → k ≤ listSignChanges (b :: rest) →
      ∃ γ : Fin (k + 1) ↪o Fin n, 0 < b * u (γ 0) ∧ (∀ r, u (γ r) ≠ 0) ∧
        ∀ r : Fin k, u (γ r.castSucc) * u (γ r.succ) < 0
  | 0, _, u, _, _, hnz, _ => by rw [nonzeroEntries_fin_zero] at hnz; cases hnz
  | n + 1, k, u, b, rest, hnz, hle => by
    by_cases h0 : u 0 = 0
    · rw [nonzeroEntries_succ_of_eq_zero h0] at hnz
      obtain ⟨γ', hpos, hnz', halt'⟩ := exists_alternating_of_nonzeroEntries_eq_cons hnz hle
      exact ⟨γ'.trans (Fin.succOrderEmb n), hpos, hnz', halt'⟩
    · rw [nonzeroEntries_succ_of_ne_zero h0] at hnz
      injection hnz with hb hrest; subst hb
      cases k with
      | zero =>
        refine ⟨OrderEmbedding.ofStrictMono (fun _ ↦ 0) fun a b hab ↦ by
            fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _),
          mul_self_pos.mpr h0, fun r ↦ by fin_cases r; exact h0, fun r ↦ Fin.elim0 r⟩
      | succ m =>
        cases hrest_eq : rest with
        | nil => rw [hrest_eq, listSignChanges_singleton] at hle; omega
        | cons c rest' =>
          have hnz_succ : nonzeroEntries (u ∘ Fin.succ) = c :: rest' := hrest.trans hrest_eq
          have hc : c ≠ 0 := by
            have hc_mem : c ∈ nonzeroEntries (u ∘ Fin.succ) := hnz_succ ▸ List.mem_cons_self
            rw [nonzeroEntries_def, List.mem_filter] at hc_mem
            exact of_decide_eq_true hc_mem.2
          have hcc : 0 < c * c := mul_self_pos.mpr hc
          rw [hrest_eq, listSignChanges_cons_cons] at hle
          by_cases hbc : u 0 * c < 0
          · simp only [hbc, ↓reduceIte] at hle
            obtain ⟨γ', hpos', hnz', halt'⟩ :=
              exists_alternating_of_nonzeroEntries_eq_cons hnz_succ (by omega : m ≤ _)
            let γS : Fin (m + 1) ↪o Fin (n + 1) := γ'.trans (Fin.succOrderEmb n)
            refine ⟨consLtOrderEmb γS (show 0 < γS 0 from Fin.succ_pos (γ' 0)),
              by rw [consLtOrderEmb_zero]; exact mul_self_pos.mpr h0,
              Fin.cases (by rw [consLtOrderEmb_zero]; exact h0) fun r' ↦ by
                rw [consLtOrderEmb_succ]; exact hnz' r',
              Fin.cases ?_ fun r' ↦ by
                rw [← Fin.succ_castSucc, consLtOrderEmb_succ, consLtOrderEmb_succ]; exact halt' r'⟩
            rw [Fin.castSucc_zero, consLtOrderEmb_zero, consLtOrderEmb_succ]
            change u 0 * u (γ' 0).succ < 0; change 0 < c * u (γ' 0).succ at hpos'
            have hprod : (u 0 * u (γ' 0).succ) * (c * c) < 0 := by
              rw [show (u 0 * u (γ' 0).succ) * (c * c) = (u 0 * c) * (c * u (γ' 0).succ) by ring]
              exact mul_neg_of_neg_of_pos hbc hpos'
            by_contra hge; push Not at hge; linarith [mul_nonneg hge hcc.le]
          · simp only [hbc, ↓reduceIte, zero_add] at hle
            have hbc_pos := lt_of_le_of_ne (not_lt.mp hbc) (mul_ne_zero h0 hc).symm
            obtain ⟨γ', hpos', hnz', halt'⟩ :=
              exists_alternating_of_nonzeroEntries_eq_cons hnz_succ hle
            refine ⟨γ'.trans (Fin.succOrderEmb n), ?_, hnz', halt'⟩
            change 0 < u 0 * u (γ' 0).succ; change 0 < c * u (γ' 0).succ at hpos'
            have hprod : 0 < (u 0 * u (γ' 0).succ) * (c * c) := by
              rw [show (u 0 * u (γ' 0).succ) * (c * c) = (u 0 * c) * (c * u (γ' 0).succ) by ring]
              exact mul_pos hbc_pos hpos'
            exact pos_of_mul_pos_left hprod hcc.le

/-- **Alternating-subsequence characterization of `Matrix.signVariation`**: for any
`u : Fin n → R` over a linearly ordered commutative ring and `k : ℕ`, `S(u) ≥ k` holds if and only
if there exist `k + 1` strictly increasing indices `γ : Fin (k + 1) ↪o Fin n` at which `u` is
nonzero and strictly alternates in sign (`u (γ r) * u (γ (r + 1)) < 0`). -/
theorem le_signVariation_iff_exists_alternating {n : ℕ} (u : Fin n → R) (k : ℕ) :
    (k : ℤ) ≤ signVariation u ↔
      ∃ γ : Fin (k + 1) ↪o Fin n,
        (∀ r, u (γ r) ≠ 0) ∧ ∀ r : Fin k, u (γ r.castSucc) * u (γ r.succ) < 0 := by
  constructor
  · intro hle
    have hu : u ≠ 0 := fun h0 ↦ by rw [h0, signVariation_zero] at hle; omega
    rw [signVariation_of_ne_zero hu] at hle
    have hk : k ≤ listSignChanges (nonzeroEntries u) := Int.ofNat_le.mp hle
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
    have hmem : u i₀ ∈ nonzeroEntries u := by
      rw [nonzeroEntries_def, List.mem_filter]
      exact ⟨List.mem_ofFn.mpr ⟨i₀, rfl⟩, decide_eq_true hi₀⟩
    cases hnz : nonzeroEntries u with
    | nil => rw [hnz] at hmem; cases hmem
    | cons b rest =>
      rw [hnz] at hk
      obtain ⟨γ, _, hnz', halt'⟩ := exists_alternating_of_nonzeroEntries_eq_cons hnz hk
      exact ⟨γ, hnz', halt'⟩
  · rintro ⟨γ, hnz, halt⟩
    have hu : u ≠ 0 := fun h0 ↦ hnz 0 (by simp [h0])
    rw [signVariation_of_ne_zero hu]
    have hsub : List.Sublist (List.ofFn (u ∘ γ)) (nonzeroEntries u) := by
      have hfilt : (List.ofFn (u ∘ γ)).filter (· ≠ 0) = List.ofFn (u ∘ γ) :=
        List.filter_eq_self.mpr fun x hx ↦ by
          obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hx; exact decide_eq_true (hnz r)
      rw [nonzeroEntries_def, ← hfilt]; exact (ofFn_comp_sublist u γ).filter (· ≠ 0)
    have hall_nz : ∀ z ∈ nonzeroEntries u, z ≠ 0 := fun z hz ↦ by
      rw [nonzeroEntries_def, List.mem_filter] at hz; exact of_decide_eq_true hz.2
    have hle := listSignChanges_sublist_le hsub hall_nz
    rw [listSignChanges_ofFn_eq_of_alternating (u ∘ γ) halt] at hle
    exact Int.ofNat_le.mpr hle

/-- Pulling back a vector along a strictly increasing index map does not increase
`signVariation`. -/
theorem signVariation_comp_orderEmbedding_le {m n : ℕ} (u : Fin n → R) (γ : Fin m ↪o Fin n) :
    signVariation (u ∘ γ) ≤ signVariation u := by
  by_cases h0 : u ∘ γ = 0
  · rw [h0, signVariation_zero]; exact neg_one_le_signVariation u
  · set k : ℕ := (signVariation (u ∘ γ)).toNat
    have hk : (k : ℤ) = signVariation (u ∘ γ) :=
      Int.toNat_of_nonneg (signVariation_nonneg_of_ne_zero h0)
    obtain ⟨δ, hnz, halt⟩ := (le_signVariation_iff_exists_alternating (u ∘ γ) k).mp hk.le
    exact hk ▸ (le_signVariation_iff_exists_alternating u k).mpr ⟨δ.trans γ, hnz, halt⟩

/-- Zero-padding invariance of `signVariation`: if `u : Fin m → R` restricts along
`β : Fin k ↪o Fin m` to `v` and vanishes outside `Set.range β`, then `S(u) = S(v)`. -/
theorem signVariation_eq_of_support_subset_range {k m : ℕ} {u : Fin m → R} {v : Fin k → R}
    (β : Fin k ↪o Fin m) (hcomp : ∀ r, u (β r) = v r)
    (hzero : ∀ j, j ∉ Set.range β → u j = 0) : signVariation u = signVariation v := by
  refine le_antisymm ?_
    ((funext fun r ↦ (hcomp r).symm : v = u ∘ β) ▸ signVariation_comp_orderEmbedding_le u β)
  by_cases hu : u = 0
  · rw [hu, signVariation_zero]; exact neg_one_le_signVariation v
  · set s : ℕ := (signVariation u).toNat
    have hs : (s : ℤ) = signVariation u := Int.toNat_of_nonneg (signVariation_nonneg_of_ne_zero hu)
    obtain ⟨γ, hnz, halt⟩ := (le_signVariation_iff_exists_alternating u s).mp hs.le
    choose δ hδ using fun r : Fin (s + 1) ↦
      (by_contra fun hnot ↦ hnz r (hzero (γ r) hnot) : ∃ i : Fin k, β i = γ r)
    let δEmb : Fin (s + 1) ↪o Fin k := OrderEmbedding.ofStrictMono δ fun a b hab ↦ by
      rw [← β.lt_iff_lt, hδ a, hδ b]; exact γ.strictMono hab
    refine hs ▸ (le_signVariation_iff_exists_alternating v s).mpr ⟨δEmb, fun r ↦ ?_, fun r ↦ ?_⟩
    · change v (δ r) ≠ 0; rw [← hcomp (δ r), hδ r]; exact hnz r
    · change v (δ r.castSucc) * v (δ r.succ) < 0
      rw [← hcomp (δ r.castSucc), ← hcomp (δ r.succ), hδ r.castSucc, hδ r.succ]; exact halt r

/-- Extending `v : Fin k → R` by zeros along `β : Fin k ↪o Fin m` via `Function.extend` preserves
`signVariation`. -/
@[simp]
theorem signVariation_extend_zero {k m : ℕ} (β : Fin k ↪o Fin m) (v : Fin k → R) :
    signVariation (Function.extend β v (0 : Fin m → R)) = signVariation v :=
  signVariation_eq_of_support_subset_range β
    (fun r ↦ β.injective.extend_apply v (0 : Fin m → R) r)
    (fun j hj ↦ Function.extend_apply' v (0 : Fin m → R) j hj)

/-- Selecting a strictly increasing subset of columns preserves `q`-variation bounding. -/
theorem IsVariationBounding.submatrix_cols {n m k q : ℕ} {X : Matrix (Fin n) (Fin m) R}
    (hX : X.IsVariationBounding q) (β : Fin k ↪o Fin m) :
    (X.submatrix id β).IsVariationBounding q := by
  rw [isVariationBounding_def] at hX ⊢
  intro v hv; rw [← mul_extend_zero_eq_submatrix_mulVec]; exact hX _ (by simpa using hv)

end OrderedRing

section RealTopology

/-- Over `ℝ`, the superlevel set `{u : Fin n → ℝ | k ≤ signVariation u}` is open for every
`k : ℤ`. -/
theorem isOpen_le_signVariation (n : ℕ) (k : ℤ) :
    IsOpen {u : Fin n → ℝ | k ≤ signVariation u} := by
  by_cases hk : k ≤ -1
  · rw [show {u : Fin n → ℝ | k ≤ signVariation u} = Set.univ by
      ext u; simp [hk.trans (neg_one_le_signVariation u)]]
    exact isOpen_univ
  · push Not at hk
    set m : ℕ := k.toNat
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ k)]
    have heq : {u : Fin n → ℝ | (m : ℤ) ≤ signVariation u} =
        ⋃ γ : Fin (m + 1) ↪o Fin n,
          (⋂ r : Fin (m + 1), {u : Fin n → ℝ | u (γ r) ≠ 0}) ∩
            (⋂ r : Fin m, {u : Fin n → ℝ | u (γ r.castSucc) * u (γ r.succ) < 0}) := by
      ext u; simp only [Set.mem_ofPred_eq, le_signVariation_iff_exists_alternating,
        Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter]
    rw [heq]
    exact isOpen_iUnion fun γ ↦ IsOpen.inter
      (isOpen_iInter_of_finite fun r ↦ isOpen_ne_fun (continuous_apply (γ r)) continuous_const)
      (isOpen_iInter_of_finite fun r ↦
        isOpen_lt ((continuous_apply (γ r.castSucc)).mul (continuous_apply (γ r.succ)))
          continuous_const)

/-- Over `ℝ`, the sublevel set `{u : Fin n → ℝ | signVariation u ≤ k}` is closed for every
`k : ℤ`. -/
theorem isClosed_signVariation_le (n : ℕ) (k : ℤ) :
    IsClosed {u : Fin n → ℝ | signVariation u ≤ k} := by
  rw [← isOpen_compl_iff, show {u : Fin n → ℝ | signVariation u ≤ k}ᶜ =
      {u : Fin n → ℝ | k + 1 ≤ signVariation u} by
    ext u; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega]
  exact isOpen_le_signVariation n (k + 1)

/-- Perturbation lower-semicontinuity of `signVariation` over `ℝ`: if `u_t → u` along a nontrivial
filter `l` and eventually `S(u_t) ≤ k`, then `S(u) ≤ k`. -/
theorem signVariation_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {n : ℕ}
    {u_t : ι → Fin n → ℝ} {u : Fin n → ℝ} {k : ℤ}
    (htend : Filter.Tendsto u_t l (nhds u))
    (hle : ∀ᶠ t in l, signVariation (u_t t) ≤ k) : signVariation u ≤ k :=
  (isClosed_signVariation_le n k).mem_of_tendsto htend hle

end RealTopology

end SignVariationAlternating

/-! ### 2. Unimodality characterization via `vecForwardDiff` and `signVariation` -/

section UnimodalForwardDiff

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma signVariation_le_one_of_not_exists_neg_lt_pos {m : ℕ} {d : Fin m → R}
    (h : ¬ ∃ i j : Fin m, i < j ∧ d i < 0 ∧ 0 < d j) : signVariation d ≤ 1 := by
  by_contra hgt
  obtain ⟨γ, hnz, halt⟩ := (le_signVariation_iff_exists_alternating d 2).mp (by omega)
  have h01 : d (γ 0) * d (γ 1) < 0 := halt 0
  have h12 : d (γ 1) * d (γ 2) < 0 := halt 1
  rcases lt_or_gt_of_ne (hnz 0) with hd0 | hd0
  · have hd1 : 0 < d (γ 1) := by
      by_contra hle; push Not at hle; linarith [mul_nonneg_of_nonpos_of_nonpos hd0.le hle]
    exact h ⟨γ 0, γ 1, γ.strictMono (by decide), hd0, hd1⟩
  · have hd1 : d (γ 1) < 0 := by
      by_contra hge; push Not at hge; linarith [mul_nonneg hd0.le hge]
    have hd2 : 0 < d (γ 2) := by
      by_contra hle; push Not at hle; linarith [mul_nonneg_of_nonpos_of_nonpos hd1.le hle]
    exact h ⟨γ 1, γ 2, γ.strictMono (by decide), hd1, hd2⟩

/-- For `n ≥ 1`, a sequence `a : Fin n → R` is unimodal if and only if its forward difference
vector `Δa` never transitions from strictly negative at an earlier index to strictly positive at a
later index. -/
theorem isUnimodalFin_iff_not_exists_neg_lt_pos_vecForwardDiff {n : ℕ} (hn : 1 ≤ n)
    (a : Fin n → R) :
    IsUnimodalFin a ↔
      ¬ ∃ i j : Fin (n - 1), i < j ∧ vecForwardDiff a i < 0 ∧ 0 < vecForwardDiff a j := by
  constructor
  · rintro ⟨k, hk⟩ ⟨i, j, hij, hi_neg, hj_pos⟩
    rw [isModeOfFin_iff_adjacent] at hk; have hi2 := i.isLt; have hj2 := j.isLt
    have hi_ge : k.val ≤ i.val := by
      by_contra hlt; push Not at hlt
      have hstep := hk.1 ⟨i.val, by omega⟩ (by dsimp; omega) hlt
      rw [vecForwardDiff_apply] at hi_neg; linarith
    have hj_lt : j.val < k.val := by
      by_contra hge; push Not at hge
      have hstep := hk.2 ⟨j.val, by omega⟩ (by dsimp; omega) hge
      rw [vecForwardDiff_apply] at hj_pos; linarith
    exact absurd (Fin.lt_def.mp hij) (by omega)
  · intro hno
    let S : Finset (Fin (n - 1)) := Finset.univ.filter fun j ↦ 0 < vecForwardDiff a j
    rcases S.eq_empty_or_nonempty with hemp | hne
    · refine ⟨⟨0, hn⟩, isModeOfFin_iff_adjacent.mpr
        ⟨fun i _ hik ↦ absurd (Fin.lt_def.mp hik) (Nat.not_lt_zero i.val), fun j hj _ ↦ ?_⟩⟩
      have hle : vecForwardDiff a ⟨j.val, by omega⟩ ≤ 0 := by
        simpa [S] using (by simp [hemp] : (⟨j.val, by omega⟩ : Fin (n - 1)) ∉ S)
      rw [vecForwardDiff_apply] at hle; linarith
    · let jmax : Fin (n - 1) := S.max' hne
      have hjmax_pos : 0 < vecForwardDiff a jmax :=
        (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      refine ⟨⟨jmax.val + 1, by omega⟩, isModeOfFin_iff_adjacent.mpr ⟨?_, ?_⟩⟩
      · intro i hi hik
        have hi_le : i.val ≤ jmax.val := by change i.val < jmax.val + 1 at hik; omega
        let i' : Fin (n - 1) := ⟨i.val, by omega⟩
        rcases eq_or_lt_of_le (Fin.le_def.mpr hi_le : i' ≤ jmax) with heq | hlt
        · have hpos : 0 < vecForwardDiff a i' := heq ▸ hjmax_pos
          rw [vecForwardDiff_apply] at hpos; linarith
        · have hnn : 0 ≤ vecForwardDiff a i' :=
            by_contra fun hneg ↦ hno ⟨i', jmax, hlt, lt_of_not_ge hneg, hjmax_pos⟩
          rw [vecForwardDiff_apply] at hnn; linarith
      · intro j hj hkj
        have hj_gt : jmax < (⟨j.val, by omega⟩ : Fin (n - 1)) :=
          Fin.lt_def.mpr (by change jmax.val + 1 ≤ j.val at hkj; exact hkj)
        have hle : vecForwardDiff a ⟨j.val, by omega⟩ ≤ 0 := by
          simpa [S] using (fun hmem ↦ not_le_of_gt hj_gt (Finset.le_max' S _ hmem) :
            (⟨j.val, by omega⟩ : Fin (n - 1)) ∉ S)
        rw [vecForwardDiff_apply] at hle; linarith

/-- For `n ≥ 1`, a sequence `a : Fin n → R` is unimodal if and only if `S(Δa) ≤ 1` and `Δa` never
changes sign from negative to positive. -/
theorem isUnimodalFin_iff_signVariation_vecForwardDiff {n : ℕ} (hn : 1 ≤ n) (a : Fin n → R) :
    IsUnimodalFin a ↔
      signVariation (vecForwardDiff a) ≤ 1 ∧
        ¬ ∃ i j : Fin (n - 1), i < j ∧ vecForwardDiff a i < 0 ∧ 0 < vecForwardDiff a j := by
  rw [isUnimodalFin_iff_not_exists_neg_lt_pos_vecForwardDiff hn]
  exact ⟨fun h ↦ ⟨signVariation_le_one_of_not_exists_neg_lt_pos h, h⟩, fun h ↦ h.2⟩

end UnimodalForwardDiff

/-! ### 3. Karlin's Variation-Bounding Characterization of Sign Consistency -/

section KarlinVariationBounding

section Step1StrictSignConsistent
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

private lemma mul_first_pos_of_adj_pos {k : ℕ} {z : Fin (k + 1) → R} (hz0 : z 0 ≠ 0)
    (hadj : ∀ r : Fin k, 0 < z r.castSucc * z r.succ) :
    ∀ r : Fin (k + 1), 0 < z 0 * z r := fun r ↦ by
  induction r using Fin.induction with
  | zero => exact mul_self_pos.mpr hz0
  | succ s ih =>
    have hsq : 0 < z s.castSucc * z s.castSucc := mul_self_pos.mpr (right_ne_zero_of_mul ih.ne')
    have hprod : 0 < (z 0 * z s.succ) * (z s.castSucc * z s.castSucc) := by
      rw [show (z 0 * z s.succ) * (z s.castSucc * z s.castSucc) =
        (z 0 * z s.castSucc) * (z s.castSucc * z s.succ) by ring]
      exact mul_pos ih (hadj s)
    exact pos_of_mul_pos_left hprod hsq.le

private lemma det_consCol_mulVec_eq_zero {k : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (k + 1)) (Fin k) S) (α : Fin k → S) :
    (Matrix.of fun r : Fin (k + 1) ↦ Fin.cons ((B *ᵥ α) r) (B r)).det = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) S := Matrix.of fun r ↦ Fin.cons ((B *ᵥ α) r) (B r)
  let c : Fin (k + 1) → S := Fin.cons (0 : S) α
  have hcol : M.updateCol 0 (fun r ↦ ∑ j : Fin (k + 1), c j • M r j) = M := by
    ext r j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp only [c, updateCol_self, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
      simp [M, mulVec, dotProduct, mul_comm]
    · simp [Fin.succ_ne_zero]
  have hdet := det_updateCol_sum M 0 c; rw [hcol] at hdet; simpa [c] using hdet

private lemma sum_alternating_cofactors_mulVec_eq_zero {k : ℕ} {S : Type*} [CommRing S]
    (B : Matrix (Fin (k + 1)) (Fin k) S) (α : Fin k → S) :
    ∑ r : Fin (k + 1), (-1 : S) ^ r.val * (B *ᵥ α) r * (B.submatrix r.succAbove id).det = 0 := by
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) S := Matrix.of fun r ↦ Fin.cons ((B *ᵥ α) r) (B r)
  have h0 : M.det = 0 := det_consCol_mulVec_eq_zero B α
  rw [det_succ_column_zero] at h0; rw [← h0]; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show M.submatrix r.succAbove Fin.succ = B.submatrix r.succAbove id by ext a b; simp [M]]
  simp [M]

/-- **Strict sign consistency bounds sign variation**: if `W : Matrix (Fin n) (Fin k) R` is
strictly `k`-sign consistent, then `S(W α) ≤ k - 1` for every vector `α : Fin k → R`. -/
theorem IsStrictlySignConsistent.signVariation_mulVec_le_pred {n k : ℕ}
    {W : Matrix (Fin n) (Fin k) R} (hW : W.IsStrictlySignConsistent k) (α : Fin k → R) :
    signVariation (W *ᵥ α) ≤ (k : ℤ) - 1 := by
  by_contra hgt
  obtain ⟨γ, hnz, halt⟩ := (le_signVariation_iff_exists_alternating (W *ᵥ α) k).mp (by omega)
  let B : Matrix (Fin (k + 1)) (Fin k) R := W.submatrix γ id
  let reflEmb : Fin k ↪o Fin k := (OrderIso.refl (Fin k)).toOrderEmbedding
  have hsum : ∑ r : Fin (k + 1), ((-1 : R) ^ r.val * (W *ᵥ α) (γ r)) *
      rectCompoundMatrix k W (r.succAboveOrderEmb.trans γ) reflEmb = 0 := by
    rw [← sum_alternating_cofactors_mulVec_eq_zero B α]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hmul : (B *ᵥ α) r = (W *ᵥ α) (γ r) := by simp [B, mulVec, dotProduct]
    rw [hmul]; rfl
  let z : Fin (k + 1) → R := fun r ↦ (-1 : R) ^ r.val * (W *ᵥ α) (γ r)
  have hz0 : z 0 ≠ 0 := by simpa [z] using hnz 0
  have hadj : ∀ r : Fin k, 0 < z r.castSucc * z r.succ := fun r ↦ by
    have heq : z r.castSucc * z r.succ = -((W *ᵥ α) (γ r.castSucc) * (W *ᵥ α) (γ r.succ)) := by
      simp only [z, Fin.val_castSucc, Fin.val_succ]
      rw [show ((-1 : R) ^ r.val * (W *ᵥ α) (γ r.castSucc)) *
            ((-1 : R) ^ (r.val + 1) * (W *ᵥ α) (γ r.succ)) =
          ((-1 : R) ^ r.val * (-1 : R) ^ (r.val + 1)) *
            ((W *ᵥ α) (γ r.castSucc) * (W *ᵥ α) (γ r.succ)) by ring, neg_one_pow_mul_succ]
      ring
    rw [heq]; exact neg_pos.mpr (halt r)
  have hsame := mul_first_pos_of_adj_pos hz0 hadj
  have hz_dich : (∀ r, 0 < z r) ∨ (∀ r, z r < 0) :=
    (lt_or_gt_of_ne hz0).elim (fun hn ↦ Or.inr fun r ↦ neg_of_mul_pos_right (hsame r) hn.le)
      (fun hp ↦ Or.inl fun r ↦ pos_of_mul_pos_right (hsame r) hp.le)
  change ∑ r : Fin (k + 1),
    z r * rectCompoundMatrix k W (r.succAboveOrderEmb.trans γ) reflEmb = 0 at hsum
  rcases hW.2.2 with hd_pos | hd_neg <;> rcases hz_dich with hz_pos | hz_neg
  · exact (Finset.sum_pos (fun r _ ↦ mul_pos (hz_pos r) (hd_pos _ _))
      Finset.univ_nonempty).ne' hsum
  · exact (Finset.sum_neg (fun r _ ↦ mul_neg_of_neg_of_pos (hz_neg r) (hd_pos _ _))
      Finset.univ_nonempty).ne hsum
  · exact (Finset.sum_neg (fun r _ ↦ mul_neg_of_pos_of_neg (hz_pos r) (hd_neg _ _))
      Finset.univ_nonempty).ne hsum
  · exact (Finset.sum_pos (fun r _ ↦ mul_pos_of_neg_of_neg (hz_neg r) (hd_neg _ _))
      Finset.univ_nonempty).ne' hsum

/-- Any strictly `k`-sign consistent `n × k` matrix is `(k - 1)`-variation bounding. -/
theorem IsStrictlySignConsistent.isVariationBounding_pred {n k : ℕ}
    {W : Matrix (Fin n) (Fin k) R} (hW : W.IsStrictlySignConsistent k) :
    W.IsVariationBounding (k - 1) := by
  rw [isVariationBounding_def]; intro α _; have := hW.signVariation_mulVec_le_pred α; omega
end Step1StrictSignConsistent
section RealKarlinHelpers
private lemma monotone_injective_fin_eq_id {k : ℕ} {g : Fin k → Fin k} (hmono : Monotone g)
    (hinj : Function.Injective g) : g = id :=
  StrictMono.eq_of_range_eq (hmono.strictMono_of_injective hinj) strictMono_id
    ((Finite.injective_iff_surjective.mp hinj).range_eq.trans Set.range_id.symm)

private lemma orderEmbedding_fin_self_eq_refl {k : ℕ} (J : Fin k ↪o Fin k) :
    J = (OrderIso.refl (Fin k)).toOrderEmbedding := by
  ext i; exact congrArg Fin.val (congrFun (monotone_injective_fin_eq_id J.monotone J.injective) i)

private def imageCardSubtype {m k : ℕ} (f : Fin k ↪o Fin m) : {s : Finset (Fin m) // s.card = k} :=
  ⟨Finset.univ.image f, by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩

private lemma orderEmbOfFin_imageCardSubtype {m k : ℕ} (f : Fin k ↪o Fin m) :
    (imageCardSubtype f).val.orderEmbOfFin (imageCardSubtype f).property = f := by
  have hrng : Set.range ⇑((imageCardSubtype f).val.orderEmbOfFin (imageCardSubtype f).property) =
      Set.range f := by ext x; simp [imageCardSubtype, Finset.range_orderEmbOfFin]
  have hfun := ((imageCardSubtype f).val.orderEmbOfFin _).strictMono.eq_of_range_eq f.strictMono
      hrng
  ext i; exact congrArg Fin.val (congrFun hfun i)

private lemma image_univ_orderEmbOfFin {n m : ℕ} (S : Finset (Fin n)) (hS : S.card = m) :
    Finset.univ.image (S.orderEmbOfFin hS) = S := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact Set.ext_iff.mp (Finset.range_orderEmbOfFin S hS) x

private lemma card_erase_succ {α : Type*} [DecidableEq α] {C : Finset α} {k : ℕ}
    (hC : C.card = k + 1) {x : α} (hx : x ∈ C) : (C.erase x).card = k := by
  rw [Finset.card_erase_of_mem hx, hC, Nat.add_sub_cancel]

private lemma det_submatrix_orderEmbOfFin_congr {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {S₁ S₂ : Finset (Fin n)} (h : S₁ = S₂) (h₁ : S₁.card = m) (h₂ : S₂.card = m) :
    (X.submatrix (S₁.orderEmbOfFin h₁) id).det = (X.submatrix (S₂.orderEmbOfFin h₂) id).det := by
  subst h; rfl

private lemma le_signVariation_of_alternating_sign {k : ℕ} {z : Fin (k + 1) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hpos : ∀ r : Fin (k + 1), 0 < c * (-1 : ℝ) ^ r.val * z r) :
    (k : ℤ) ≤ signVariation z := by
  rw [le_signVariation_iff_exists_alternating]
  refine ⟨(OrderIso.refl (Fin (k + 1))).toOrderEmbedding,
    fun r ↦ right_ne_zero_of_mul (hpos r).ne', fun r ↦ ?_⟩
  change z r.castSucc * z r.succ < 0; have hmul := mul_pos (hpos r.castSucc) (hpos r.succ)
  simp only [Fin.val_castSucc, Fin.val_succ] at hmul
  rw [show (c * (-1 : ℝ) ^ r.val * z r.castSucc) * (c * (-1 : ℝ) ^ (r.val + 1) * z r.succ) =
    ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ (r.val + 1)) * (z r.castSucc * z r.succ) * (c * c) by ring,
    neg_one_pow_mul_succ] at hmul
  linarith [pos_of_mul_pos_left (by linarith : -(z r.castSucc * z r.succ) * (c * c) > 0)
    (mul_self_pos.mpr hc).le]

private lemma orderEmbOfFin_erase_eq_succAbove {n k : ℕ} (U : Finset (Fin n))
    (hU : U.card = k + 1) (r : Fin (k + 1)) :
    (U.erase (U.orderEmbOfFin hU r)).orderEmbOfFin
      (card_erase_succ hU (Finset.orderEmbOfFin_mem U hU r)) =
      r.succAboveOrderEmb.trans (U.orderEmbOfFin hU) := by
  let lhs : Fin k ↪o Fin n := (U.erase (U.orderEmbOfFin hU r)).orderEmbOfFin
    (card_erase_succ hU (Finset.orderEmbOfFin_mem U hU r))
  let rhs : Fin k ↪o Fin n := r.succAboveOrderEmb.trans (U.orderEmbOfFin hU)
  ext i; refine congrArg Fin.val (congrFun (lhs.strictMono.eq_of_range_eq rhs.strictMono ?_) i)
  ext x; simp only [lhs, rhs, Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_erase,
    RelEmbedding.coe_trans, Set.mem_range]
  refine ⟨fun ⟨hx_ne, hxU⟩ ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ ⟨(U.orderEmbOfFin hU).injective.ne
    (Fin.succAbove_ne r a), Finset.orderEmbOfFin_mem U hU (r.succAbove a)⟩⟩
  obtain ⟨t, rfl⟩ : x ∈ Set.range (U.orderEmbOfFin hU) := by
    rw [Finset.range_orderEmbOfFin]; exact hxU
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (fun h : t = r ↦ hx_ne (congrArg _ h))
  exact ⟨a, rfl⟩

private lemma exists_erase_orderEmbOfFin_of_subset {n k : ℕ} {U S : Finset (Fin n)}
    (hU : U.card = k + 1) (hSU : S ⊆ U) (hS : S.card = k) :
    ∃ r : Fin (k + 1), S = U.erase (U.orderEmbOfFin hU r) := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSU, hU, hS]; omega : (U \ S).card = 1)
  obtain ⟨r, hr⟩ : x ∈ Set.range (U.orderEmbOfFin hU) := by
    rw [Finset.range_orderEmbOfFin]
    exact (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
  refine ⟨r, Finset.ext fun y ↦ ?_⟩
  have hiff : y ∈ U \ S ↔ y = U.orderEmbOfFin hU r := by rw [hr, hx, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_erase] at hiff ⊢
  exact ⟨fun hyS ↦ ⟨fun hyr ↦ (hiff.mpr hyr).2 hyS, hSU hyS⟩,
    fun ⟨hyr, hyU⟩ ↦ by_contra fun hyS ↦ hyr (hiff.mp ⟨hyU, hyS⟩)⟩

private lemma exists_finset_card_linearIndepOn_of_le_finrank {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℝ V] (v : ι → V) {r : ℕ}
    (hr : r ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ S : Finset ι, S.card = r ∧ LinearIndepOn ℝ v (S : Set ι) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨κ, a, ha_inj, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let _ : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard_eq : Fintype.card κ = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan, finrank_span_eq_card hli]
  let S₀ : Finset ι := Finset.univ.image a
  have hS₀_card : S₀.card = Fintype.card κ := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ]
  obtain ⟨S, hSS₀, hS_card⟩ :=
    Finset.exists_subset_card_eq (hr.trans_eq (hcard_eq.symm.trans hS₀_card.symm))
  have hS₀_li : LinearIndepOn ℝ v (S₀ : Set ι) := by
    rw [show (S₀ : Set ι) = Set.range a by simp [S₀], linearIndepOn_range_iff ha_inj]; exact hli
  exact ⟨S, hS_card, hS₀_li.mono (Finset.coe_subset.mpr hSS₀)⟩

private lemma exists_det_submatrix_ne_zero_of_linearIndependent_cols {n k : ℕ}
    {A : Matrix (Fin n) (Fin k) ℝ} (hli : LinearIndependent ℝ fun i a ↦ A a i) :
    ∃ γ : Fin k ↪o Fin n, (A.submatrix γ id).det ≠ 0 := by
  have hAtr : LinearIndependent ℝ Aᵀ.row := hli
  have hrk : A.rank = k := by rw [← rank_transpose, hAtr.rank_matrix, Fintype.card_fin]
  obtain ⟨S, hS_card, hS_li⟩ := exists_finset_card_linearIndepOn_of_le_finrank A.row
    (by rw [A.finrank_span_range_row, hrk])
  let γ : Fin k ↪o Fin n := S.orderEmbOfFin hS_card
  refine ⟨γ, fun hdet0 ↦ ?_⟩
  have hrows_li : LinearIndependent ℝ (A.submatrix γ id).row := by
    change LinearIndependent ℝ (A.row ∘ γ)
    rw [← linearIndepOn_range_iff γ.injective, Finset.range_orderEmbOfFin]; exact hS_li
  have hnot_surj : ¬ (A.submatrix γ id).mulVec.Surjective := by
    rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det, hdet0]; exact not_isUnit_zero
  exact hnot_surj (mulVec_surjective_iff_rank_eq_card.mpr (by rw [hrows_li.rank_matrix]))

private lemma monotone_fin_cons_zero {m k : ℕ} {g : Fin m → Fin (k + 1)} (hg : Monotone g) :
    Monotone (Fin.cons (0 : Fin (k + 1)) g) := fun a b ↦ by
  refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
  · exact fun _ ↦ le_rfl
  · exact fun _ ↦ Fin.zero_le _
  · exact fun hab ↦ absurd hab (not_le_of_gt (Fin.succ_pos a'))
  · intro hab; rw [Fin.succ_le_succ_iff] at hab; exact hg hab

private lemma exists_monotone_surjective_sign_partition :
    ∀ {m k : ℕ}, 1 ≤ k → k ≤ m → ∀ (u : Fin m → ℝ), signVariation u ≤ (k : ℤ) - 1 →
      ∃ π : Fin m → Fin k, Monotone π ∧ Function.Surjective π ∧
        ∀ i j : Fin m, π i = π j → 0 ≤ u i * u j
  | 0, k, hk1, hkm, _, _ => absurd (hk1.trans hkm) (by omega)
  | m + 1, 1, _, _, u, hu => by
    refine ⟨fun _ ↦ 0, monotone_const, fun q ↦ ⟨0, Fin.eq_zero q ▸ rfl⟩, fun i j _ ↦ ?_⟩
    by_contra hneg; push Not at hneg
    have hij_ne : i ≠ j := fun h ↦ by subst h; linarith [mul_self_nonneg (u i)]
    obtain ⟨a, b, hab, hab_neg⟩ : ∃ a b : Fin (m + 1), a < b ∧ u a * u b < 0 :=
      (lt_or_gt_of_ne hij_ne).elim (fun hlt ↦ ⟨i, j, hlt, hneg⟩)
        (fun hgt ↦ ⟨j, i, hgt, by linarith⟩)
    let γ : Fin 2 ↪o Fin (m + 1) := OrderEmbedding.ofStrictMono ![a, b] fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all
    have h1 := (le_signVariation_iff_exists_alternating u 1).mpr
      ⟨γ, fun r ↦ by fin_cases r; exacts [left_ne_zero_of_mul hab_neg.ne,
        right_ne_zero_of_mul hab_neg.ne], fun r ↦ by fin_cases r; exact hab_neg⟩
    omega
  | m + 1, k' + 2, _, hkm, u, hu => by
    rcases eq_or_lt_of_le hkm with heq | hlt
    · let e : Fin (m + 1) ≃o Fin (k' + 2) := Fin.castOrderIso heq.symm
      exact ⟨e, e.monotone, e.surjective, fun i j hij ↦ by
        obtain rfl : i = j := e.injective hij; exact mul_self_nonneg (u i)⟩
    · have hkm' : k' + 2 ≤ m := Nat.lt_succ_iff.mp hlt
      let u' : Fin m → ℝ := u ∘ Fin.succ
      by_cases hu'_low : signVariation u' ≤ ((k' + 1 : ℕ) : ℤ) - 1
      · obtain ⟨π', hπ'_mono, hπ'_surj, hπ'_sgn⟩ :=
          exists_monotone_surjective_sign_partition (by omega) (by omega) u' hu'_low
        let π : Fin (m + 1) → Fin (k' + 2) := Fin.cons 0 (Fin.succ ∘ π')
        refine ⟨π, monotone_fin_cons_zero (Fin.strictMono_succ.monotone.comp hπ'_mono), ?_, ?_⟩
        · intro q; refine Fin.cases ⟨0, rfl⟩ (fun q' ↦ ?_) q
          obtain ⟨i, rfl⟩ := hπ'_surj q'; exact ⟨i.succ, rfl⟩
        · intro a b
          refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
          · exact fun _ ↦ mul_self_nonneg (u 0)
          · exact fun hab ↦ absurd hab (Fin.succ_ne_zero _).symm
          · exact fun hab ↦ absurd hab (Fin.succ_ne_zero _)
          · intro hab; simp only [π, Fin.cons_succ, Function.comp_apply, Fin.succ_inj] at hab
            exact hπ'_sgn a' b' hab
      · have hu'_ge : ((k' + 1 : ℕ) : ℤ) ≤ signVariation u' := by omega
        have hu'_le : signVariation u' ≤ ((k' + 2 : ℕ) : ℤ) - 1 := by
          have hcomp := signVariation_comp_orderEmbedding_le u (Fin.succOrderEmb m)
          change signVariation u' ≤ signVariation u at hcomp; omega
        obtain ⟨π', hπ'_mono, hπ'_surj, hπ'_sgn⟩ :=
          exists_monotone_surjective_sign_partition (by omega) hkm' u' hu'_le
        let π : Fin (m + 1) → Fin (k' + 2) := Fin.cons 0 π'
        have h0_compat : ∀ j : Fin m, π' j = 0 → 0 ≤ u 0 * u j.succ := by
          intro j hj0; by_contra hneg; push Not at hneg
          have hu0_nz : u 0 ≠ 0 := left_ne_zero_of_mul hneg.ne
          have huj_nz : u j.succ ≠ 0 := right_ne_zero_of_mul hneg.ne
          obtain ⟨γ', hnz', halt'⟩ :=
            (le_signVariation_iff_exists_alternating u' (k' + 1)).mp hu'_ge
          by_cases h0γ : u 0 * u' (γ' 0) < 0
          · let γS : Fin (k' + 2) ↪o Fin (m + 1) := γ'.trans (Fin.succOrderEmb m)
            have hbig := (le_signVariation_iff_exists_alternating u (k' + 2)).mpr
              ⟨consLtOrderEmb γS (show 0 < γS 0 from Fin.succ_pos (γ' 0)),
                Fin.cases (by rw [consLtOrderEmb_zero]; exact hu0_nz) fun r' ↦ by
                  rw [consLtOrderEmb_succ]; exact hnz' r',
                Fin.cases (by
                  rw [Fin.castSucc_zero, consLtOrderEmb_zero, consLtOrderEmb_succ]; exact h0γ)
                  fun r' ↦ by
                    rw [← Fin.succ_castSucc, consLtOrderEmb_succ, consLtOrderEmb_succ]
                    exact halt' r'⟩
            omega
          · have h0γ_pos : 0 < u 0 * u' (γ' 0) :=
              lt_of_le_of_ne (not_lt.mp h0γ) (mul_ne_zero hu0_nz (hnz' 0)).symm
            have hjγ_neg : u' j * u' (γ' 0) < 0 := by
              have hsq : 0 < u 0 * u 0 := mul_self_pos.mpr hu0_nz
              have hprod : (u' j * u' (γ' 0)) * (u 0 * u 0) < 0 := by
                rw [show (u' j * u' (γ' 0)) * (u 0 * u 0) =
                  (u 0 * u j.succ) * (u 0 * u' (γ' 0)) by simp [u']; ring]
                exact mul_neg_of_neg_of_pos hneg h0γ_pos
              by_contra hge; push Not at hge; linarith [mul_nonneg hge hsq.le]
            have hj_lt : j < γ' 0 := by
              by_contra hge; push Not at hge
              have hle0 := hπ'_mono hge; rw [hj0] at hle0
              linarith [hπ'_sgn j (γ' 0) (hj0.trans (le_antisymm hle0 (Fin.zero_le _)).symm)]
            have hbig' := (le_signVariation_iff_exists_alternating u' (k' + 2)).mpr
              ⟨consLtOrderEmb γ' hj_lt,
                Fin.cases (by rw [consLtOrderEmb_zero]; exact huj_nz) fun r' ↦ by
                  rw [consLtOrderEmb_succ]; exact hnz' r',
                Fin.cases (by
                  rw [Fin.castSucc_zero, consLtOrderEmb_zero, consLtOrderEmb_succ]; exact hjγ_neg)
                  fun r' ↦ by
                    rw [← Fin.succ_castSucc, consLtOrderEmb_succ, consLtOrderEmb_succ]
                    exact halt' r'⟩
            omega
        refine ⟨π, monotone_fin_cons_zero hπ'_mono,
          fun q ↦ by obtain ⟨i, rfl⟩ := hπ'_surj q; exact ⟨i.succ, rfl⟩, fun a b ↦ ?_⟩
        refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
        · exact fun _ ↦ mul_self_nonneg (u 0)
        · intro hab; simp only [π, Fin.cons_zero, Fin.cons_succ] at hab
          exact h0_compat b' hab.symm
        · intro hab; simp only [π, Fin.cons_zero, Fin.cons_succ] at hab
          rw [mul_comm]; exact h0_compat a' hab
        · intro hab; simp only [π, Fin.cons_succ] at hab; exact hπ'_sgn a' b' hab

private noncomputable def smoothGauss (n : ℕ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2)

private lemma isTotallyPositive_smoothGauss (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (smoothGauss n t).IsTotallyPositive := by
  have hfac : smoothGauss n t = diagonal (fun i : Fin n ↦ Real.exp (-t * (i : ℝ) ^ 2)) *
      (Matrix.of fun i j : Fin n ↦ Real.exp ((2 * t * (i : ℝ)) * (j : ℝ))) *
      diagonal (fun j : Fin n ↦ Real.exp (-t * (j : ℝ) ^ 2)) := by
    ext i j
    simp only [smoothGauss, Matrix.diagonal_mul, Matrix.mul_diagonal, of_apply, ← Real.exp_add]
    congr 1; ring
  rw [hfac, isTotallyPositive_diagonal_mul_mul_diagonal_iff _
    (fun _ ↦ Real.exp_pos _) (fun _ ↦ Real.exp_pos _)]
  refine isTotallyPositive_exp_mul (fun i j hij ↦ ?_) (fun i j hij ↦ Nat.cast_lt.mpr hij)
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith

private lemma tendsto_smoothGauss_mulVec_atTop {n : ℕ} (y : Fin n → ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ smoothGauss n t *ᵥ y) Filter.atTop (nhds y) := by
  have hentry : ∀ i j : Fin n, Filter.Tendsto (fun t : ℝ ↦ smoothGauss n t i j) Filter.atTop
      (nhds ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [smoothGauss]
    · have hsq : 0 < ((i : ℝ) - (j : ℝ)) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hij)))
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t * ((i : ℝ) - (j : ℝ)) ^ 2))
          Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.atBot_mul_const hsq)
      simpa only [smoothGauss, of_apply, Matrix.one_apply, hij, ↓reduceIte] using hexp
  have hsum : ∀ (i : Fin n) (s : Finset (Fin n)),
      Filter.Tendsto (fun t : ℝ ↦ ∑ j ∈ s, smoothGauss n t i j * y j) Filter.atTop
        (nhds (∑ j ∈ s, (1 : Matrix (Fin n) (Fin n) ℝ) i j * y j)) := fun i s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]; exact ((hentry i j).mul_const (y j)).add ih
  rw [tendsto_pi_nhds]; intro i
  simpa [mulVec, dotProduct, Matrix.one_apply] using hsum i Finset.univ

/-- **Sign consistency implies variation bounding**: if `X : Matrix (Fin n) (Fin m) ℝ` (`k ≥ 1`) is
`k`-sign consistent and every `k` columns of `X` are linearly independent, then `X` is
`(k - 1)`-variation bounding. -/
theorem IsSignConsistent.isVariationBounding_pred {n m k : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hSC : X.IsSignConsistent k) (hk : 1 ≤ k)
    (hli : ∀ f : Fin k ↪ Fin m, LinearIndependent ℝ fun i a ↦ X a (f i)) :
    X.IsVariationBounding (k - 1) := by
  have hkn : k ≤ n := (_root_.le_min_iff.mp hSC.le_min).1
  have hkm : k ≤ m := (_root_.le_min_iff.mp hSC.le_min).2
  rw [isVariationBounding_def]; intro u hu
  obtain ⟨π, hπ_mono, hπ_surj, hπ_sgn⟩ :=
    exists_monotone_surjective_sign_partition hk hkm u (by omega)
  have hblock : ∀ q : Fin k, ∃ (j₀ : Fin m) (αq : ℝ) (wq : Fin m → ℝ),
      π j₀ = q ∧ 0 < wq j₀ ∧ (∀ j, 0 ≤ wq j) ∧ (∀ j, π j ≠ q → wq j = 0) ∧
      ∀ j, π j = q → αq * wq j = u j := fun q ↦ by
    by_cases hnz : ∃ j, π j = q ∧ u j ≠ 0
    · obtain ⟨j₀, hj₀_π, hj₀_nz⟩ := hnz
      refine ⟨j₀, if 0 < u j₀ then 1 else -1, fun j ↦ if π j = q then |u j| else 0,
        hj₀_π, by simp [hj₀_π, abs_pos.mpr hj₀_nz],
        fun j ↦ by dsimp only; split_ifs <;> positivity,
        fun j hj ↦ by simp [hj], fun j hj ↦ ?_⟩
      have hsame : 0 ≤ u j₀ * u j := hπ_sgn j₀ j (hj₀_π.trans hj.symm)
      simp only [hj, ↓reduceIte]
      rcases lt_or_gt_of_ne hj₀_nz with hneg | hpos
      · have huj_le : u j ≤ 0 := by
          by_contra huj_pos; push Not at huj_pos; linarith [mul_neg_of_neg_of_pos hneg huj_pos]
        simp [not_lt.mpr hneg.le, abs_of_nonpos huj_le]
      · simp [hpos, abs_of_nonneg (nonneg_of_mul_nonneg_right hsame hpos)]
    · push Not at hnz; obtain ⟨j₀, hj₀_π⟩ := hπ_surj q
      refine ⟨j₀, 0, fun j ↦ if j = j₀ then 1 else 0, hj₀_π, by simp,
        fun j ↦ by dsimp only; split_ifs <;> positivity,
        fun j hj ↦ by simp [show j ≠ j₀ from fun h ↦ hj (h ▸ hj₀_π)],
        fun j hj ↦ by simp [hnz j hj]⟩
  choose j₀ α w hj₀_π hw_pos hw_nn hw_supp hw_rec using hblock
  let P : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun j q ↦ w q j
  let W : Matrix (Fin n) (Fin k) ℝ := X * P
  have hWα : W *ᵥ α = X *ᵥ u := by
    rw [← mulVec_mulVec]; congr 1; ext j; simp only [mulVec, dotProduct, P, of_apply]
    rw [Finset.sum_eq_single (π j)]
    · rw [mul_comm, hw_rec (π j) j rfl]
    · exact fun q _ hq ↦ by rw [hw_supp q j hq.symm, zero_mul]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hP_diag : ∀ {f : Fin k ↪o Fin m}, (∀ r, π (f r) = r) →
      P.submatrix f id = diagonal fun r ↦ w r (f r) := fun {f} hπf ↦ by
    ext r q; change w q (f r) = if r = q then w r (f r) else 0
    by_cases hrq : r = q
    · subst hrq; simp
    · simp [hrq, hw_supp q (f r) (by rw [hπf r]; exact hrq)]
  have hP_minor_nn : ∀ f : Fin k ↪o Fin m, 0 ≤ (P.submatrix f id).det := fun f ↦ by
    by_cases hsurj : Function.Surjective (π ∘ f)
    · have hid := monotone_injective_fin_eq_id (hπ_mono.comp f.monotone)
        (Finite.injective_iff_surjective.mpr hsurj)
      rw [hP_diag (congrFun hid), det_diagonal]; exact Finset.prod_nonneg fun r _ ↦ hw_nn r (f r)
    · obtain ⟨q, hq⟩ : ∃ q : Fin k, ∀ r : Fin k, π (f r) ≠ q := by
        by_contra hall; push Not at hall; exact hsurj hall
      rw [det_eq_zero_of_column_eq_zero q fun r ↦ hw_supp q (f r) (hq r)]
  let fStar : Fin k ↪o Fin m := OrderEmbedding.ofStrictMono j₀ fun q₁ q₂ hq ↦ by
    by_contra hge; push Not at hge
    exact not_le_of_gt hq (hj₀_π q₂ ▸ hj₀_π q₁ ▸ hπ_mono hge)
  have hP_star_pos : 0 < (P.submatrix fStar id).det := by
    rw [hP_diag hj₀_π, det_diagonal]; exact Finset.prod_pos fun q _ ↦ hw_pos q
  obtain ⟨γStar, hγStar_nz⟩ :=
    exists_det_submatrix_ne_zero_of_linearIndependent_cols (A := X.submatrix id fStar)
      (hli fStar.toEmbedding)
  have hγStar_nz' : (X.submatrix γStar fStar).det ≠ 0 := by
    simpa [submatrix_submatrix] using hγStar_nz
  have hGW_ssc : ∀ {t : ℝ}, 0 < t → (smoothGauss n t * W).IsStrictlySignConsistent k := by
    intro t ht
    have hG_tp := isTotallyPositive_smoothGauss n ht
    rw [isStrictlySignConsistent_fin_iff _ (_root_.le_min hkn le_rfl)]
    have hsign : ∀ (ε : ℝ), ε * ε = 1 → (∀ I J, 0 ≤ ε * rectCompoundMatrix k X I J) →
        ∀ I J, 0 < ε * rectCompoundMatrix k (smoothGauss n t * W) I J := by
      intro ε hε_sq hεX I J
      rw [orderEmbedding_fin_self_eq_refl J, rectCompoundMatrix_apply]
      change 0 < ε * ((smoothGauss n t * W).submatrix I id).det
      rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
      have hW_nn : ∀ γ : Fin k ↪o Fin n, 0 ≤ ε * (W.submatrix γ id).det := fun γ ↦ by
        rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
        exact Finset.sum_nonneg fun s _ ↦ by
          rw [← mul_assoc]; exact mul_nonneg (hεX γ _) (hP_minor_nn _)
      have hW_pos : 0 < ε * (W.submatrix γStar id).det := by
        rw [det_submatrix_mul_eq_sum_powersetCard, Finset.mul_sum]
        refine Finset.sum_pos' (fun s _ ↦ by
          rw [← mul_assoc]; exact mul_nonneg (hεX γStar _) (hP_minor_nn _))
          ⟨imageCardSubtype fStar, Finset.mem_univ _, ?_⟩
        rw [orderEmbOfFin_imageCardSubtype, ← mul_assoc]
        have hε_nz : ε ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hε_sq; norm_num at hε_sq
        exact mul_pos (lt_of_le_of_ne (hεX γStar fStar) (mul_ne_zero hε_nz hγStar_nz').symm)
          hP_star_pos
      refine Finset.sum_pos' (fun u _ ↦ ?_) ⟨imageCardSubtype γStar, Finset.mem_univ _, ?_⟩
      · rw [show ε * (((smoothGauss n t).submatrix I (u.val.orderEmbOfFin u.property)).det *
            (W.submatrix (u.val.orderEmbOfFin u.property) id).det) =
          ((smoothGauss n t).submatrix I (u.val.orderEmbOfFin u.property)).det *
            (ε * (W.submatrix (u.val.orderEmbOfFin u.property) id).det) by ring]
        exact mul_nonneg (hG_tp I.strictMono (u.val.orderEmbOfFin u.property).strictMono).le
            (hW_nn _)
      · rw [orderEmbOfFin_imageCardSubtype,
          show ε * (((smoothGauss n t).submatrix I γStar).det * (W.submatrix γStar id).det) =
            ((smoothGauss n t).submatrix I γStar).det * (ε * (W.submatrix γStar id).det) by ring]
        exact mul_pos (hG_tp I.strictMono γStar.strictMono) hW_pos
    rcases hSC.2.2 with hX_nn | hX_np
    · exact Or.inl fun I J ↦ by
        simpa using hsign 1 (by norm_num) (fun I' J' ↦ by simpa using hX_nn I' J') I J
    · exact Or.inr fun I J ↦ by
        linarith [hsign (-1) (by norm_num) (fun I' J' ↦ by linarith [hX_np I' J']) I J]
  have hev : ∀ᶠ t : ℝ in Filter.atTop,
      signVariation (smoothGauss n t *ᵥ (X *ᵥ u)) ≤ (k : ℤ) - 1 :=
    (Filter.eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      have hstep1 := (hGW_ssc ht).signVariation_mulVec_le_pred α
      rwa [← mulVec_mulVec, hWα] at hstep1
  have hlim := signVariation_le_of_tendsto (tendsto_smoothGauss_mulVec_atTop (X *ᵥ u)) hev
  omega

/-! #### Step 3: Converse for tall full-column-rank matrices (`1 ≤ m < n`, `X.rank = m`) -/

private lemma det_submatrix_orderEmbOfFin_ne_zero_of_equiv {n m : ℕ}
    (X : Matrix (Fin n) (Fin m) ℝ) {T : Finset (Fin n)} (hT : T.card = m)
    {f : Fin m → Fin n} (hf_img : Finset.univ.image f = T) (hdet : (X.submatrix f id).det ≠ 0) :
    (X.submatrix (T.orderEmbOfFin hT) id).det ≠ 0 := by
  let g := T.orderEmbOfFin hT
  have hmem : ∀ i : Fin m, ∃ j : Fin m, f j = g i := fun i ↦ by
    simpa using (hf_img.symm ▸ Finset.orderEmbOfFin_mem T hT i : g i ∈ Finset.univ.image f)
  choose eFun heFun using hmem
  let e : Equiv.Perm (Fin m) := Equiv.ofBijective eFun
    (Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦
      g.injective ((heFun i₁).symm.trans ((congrArg f heq).trans (heFun i₂))))
  rw [show X.submatrix g id = (X.submatrix f id).submatrix e id by ext i j; simp [e, heFun i],
    det_permute]
  exact mul_ne_zero (by exact_mod_cast (Equiv.Perm.sign e).ne_zero) hdet

private lemma exists_pair_opp_sign_card_sdiff_eq_one {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    {Spos0 Sneg0 : Finset (Fin n)} (hSpos0 : Spos0.card = m) (hSneg0 : Sneg0.card = m)
    (hpos0 : 0 < (X.submatrix (Spos0.orderEmbOfFin hSpos0) id).det)
    (hneg0 : (X.submatrix (Sneg0.orderEmbOfFin hSneg0) id).det < 0) :
    ∃ (Spos Sneg : Finset (Fin n)) (hSpos : Spos.card = m) (hSneg : Sneg.card = m),
      0 < (X.submatrix (Spos.orderEmbOfFin hSpos) id).det ∧
      (X.submatrix (Sneg.orderEmbOfFin hSneg) id).det < 0 ∧ (Spos \ Sneg).card = 1 := by
  have haux : ∀ (d : ℕ) (Spos Sneg : Finset (Fin n)) (hSpos : Spos.card = m)
      (hSneg : Sneg.card = m), 0 < (X.submatrix (Spos.orderEmbOfFin hSpos) id).det →
      (X.submatrix (Sneg.orderEmbOfFin hSneg) id).det < 0 → (Spos \ Sneg).card = d →
      ∃ (Spos' Sneg' : Finset (Fin n)) (hSpos' : Spos'.card = m) (hSneg' : Sneg'.card = m),
        0 < (X.submatrix (Spos'.orderEmbOfFin hSpos') id).det ∧
        (X.submatrix (Sneg'.orderEmbOfFin hSneg') id).det < 0 ∧ (Spos' \ Sneg').card = 1 := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro Spos Sneg hSpos hSneg hpos hneg hd
      have hd_pos : 1 ≤ d := by
        by_contra hd0
        have h0 : (Spos \ Sneg).card = 0 := by omega
        have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        obtain rfl : Spos = Sneg := Finset.eq_of_subset_of_card_le hsub (by omega); linarith
      rcases eq_or_lt_of_le hd_pos with rfl | hd_gt
      · exact ⟨Spos, Sneg, hSpos, hSneg, hpos, hneg, hd⟩
      · obtain ⟨r₀, hr₀_diff⟩ := Finset.card_pos.mp (by omega : 0 < (Spos \ Sneg).card)
        obtain ⟨hr₀_pos, hr₀_nneg⟩ := Finset.mem_sdiff.mp hr₀_diff
        let gneg := Sneg.orderEmbOfFin hSneg
        let Aneg : Matrix (Fin m) (Fin m) ℝ := X.submatrix gneg id
        have hAnegT_det : IsUnit Anegᵀ.det := by
          rw [det_transpose, isUnit_iff_ne_zero]; exact hneg.ne
        let c : Fin m → ℝ := (Anegᵀ)⁻¹ *ᵥ X r₀
        have hc_comb : ∑ q : Fin m, c q • Aneg q = X r₀ := by
          ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Aneg, submatrix_apply,
            id_eq]
          rw [show X r₀ j = (Anegᵀ *ᵥ c) j by
            simp [c, mulVec_mulVec, Matrix.mul_nonsing_inv _ hAnegT_det]]
          simp [mulVec, dotProduct, Aneg, mul_comm]
        have hex_q : ∃ q₀ : Fin m, gneg q₀ ∉ Spos ∧ c q₀ ≠ 0 := by
          by_contra hall; push Not at hall
          let gpos := Spos.orderEmbOfFin hSpos
          let Apos : Matrix (Fin m) (Fin m) ℝ := X.submatrix gpos id
          obtain ⟨p₀, hp₀⟩ : r₀ ∈ Set.range gpos := by
            rw [Finset.range_orderEmbOfFin]; exact hr₀_pos
          let coeff : Fin n → ℝ := fun x ↦
            if hx : ∃ q : Fin m, gneg q = x then c (Classical.choose hx) else 0
          have hcoeff_neg : ∀ q : Fin m, coeff (gneg q) = c q := fun q ↦ by
            have hx : ∃ q', gneg q' = gneg q := ⟨q, rfl⟩
            simp only [coeff, hx, ↓reduceDIte]
            exact congrArg c (gneg.injective (Classical.choose_spec hx))
          let c' : Fin m → ℝ := fun p ↦ coeff (gpos p)
          have hc'_p₀ : c' p₀ = 0 := by
            have hnot : ¬ ∃ q : Fin m, gneg q = gpos p₀ := by
              rintro ⟨q, hq⟩; exact hr₀_nneg (hp₀ ▸ hq ▸ Finset.orderEmbOfFin_mem Sneg hSneg q)
            simp [c', coeff, hnot]
          have hw_zero_pos : ∀ x : Fin n, x ∉ Spos → coeff x = 0 := fun x hx_npos ↦ by
            by_cases hx : ∃ q : Fin m, gneg q = x
            · rcases hx with ⟨q, rfl⟩; rw [hcoeff_neg q]; exact hall q hx_npos
            · simp [coeff, hx]
          have hw_zero_neg : ∀ x : Fin n, x ∉ Sneg → coeff x = 0 := fun x hx_nneg ↦ by
            have hx : ¬ ∃ q : Fin m, gneg q = x := by
              rintro ⟨q, rfl⟩; exact hx_nneg (Finset.orderEmbOfFin_mem Sneg hSneg q)
            simp [coeff, hx]
          have hc'_comb : ∑ p : Fin m, c' p • Apos p = Apos p₀ := by
            rw [show Apos p₀ = X r₀ by ext j; simp [Apos, hp₀], ← hc_comb]; ext j
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Apos, Aneg,
              submatrix_apply, id_eq, c']
            have h1 : ∑ p : Fin m, coeff (gpos p) * X (gpos p) j =
                ∑ x : Fin n, coeff x * X x j := by
              rw [← Finset.sum_subset (Finset.subset_univ Spos)
                  (fun x _ hx ↦ by rw [hw_zero_pos x hx, zero_mul]),
                ← image_univ_orderEmbOfFin Spos hSpos,
                Finset.sum_image (fun _ _ _ _ h ↦ gpos.injective h)]
            have h2 : ∑ q : Fin m, c q * X (gneg q) j = ∑ x : Fin n, coeff x * X x j := by
              rw [← Finset.sum_subset (Finset.subset_univ Sneg)
                  (fun x _ hx ↦ by rw [hw_zero_neg x hx, zero_mul]),
                ← image_univ_orderEmbOfFin Sneg hSneg,
                Finset.sum_image (fun _ _ _ _ h ↦ gneg.injective h)]
              exact Finset.sum_congr rfl fun q _ ↦ by rw [hcoeff_neg q]
            exact h1.trans h2.symm
          have hdet_pos := det_updateRow_sum Apos p₀ c'
          rw [hc'_comb, updateRow_eq_self, hc'_p₀, zero_smul] at hdet_pos
          exact hpos.ne' hdet_pos
        obtain ⟨q₀, hs₀_npos, hcq₀⟩ := hex_q
        set s₀ : Fin n := gneg q₀
        have hs₀_neg : s₀ ∈ Sneg := Finset.orderEmbOfFin_mem Sneg hSneg q₀
        let T : Finset (Fin n) := insert r₀ (Sneg.erase s₀)
        have hT_card : T.card = m := by
          rw [Finset.card_insert_of_notMem (fun h ↦ hr₀_nneg (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hs₀_neg, hSneg]
          have : 1 ≤ m := hSpos ▸ Finset.card_pos.mpr ⟨r₀, hr₀_pos⟩; omega
        let f : Fin m → Fin n := Function.update gneg q₀ r₀
        have hf_img : Finset.univ.image f = T := by
          ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, T, Finset.mem_insert,
            Finset.mem_erase, f]
          constructor
          · rintro ⟨q, rfl⟩
            by_cases hq : q = q₀
            · subst hq; simp
            · rw [Function.update_of_ne hq]
              exact Or.inr ⟨gneg.injective.ne hq, Finset.orderEmbOfFin_mem Sneg hSneg q⟩
          · rintro (rfl | ⟨hne, hx_neg⟩)
            · exact ⟨q₀, by simp⟩
            · obtain ⟨q, rfl⟩ : x ∈ Set.range gneg := by
                rw [Finset.range_orderEmbOfFin]; exact hx_neg
              exact ⟨q, by simp [show q ≠ q₀ from fun h ↦ hne (congrArg gneg h)]⟩
        have hf_det : (X.submatrix f id).det ≠ 0 := by
          have hmat : X.submatrix f id = Aneg.updateRow q₀ (∑ t : Fin m, c t • Aneg t) := by
            rw [hc_comb]; ext q j; by_cases hq : q = q₀ <;> simp [f, hq, Aneg]
          rw [hmat, det_updateRow_sum, smul_eq_mul]; exact mul_ne_zero hcq₀ hneg.ne
        rcases lt_or_gt_of_ne
          (det_submatrix_orderEmbOfFin_ne_zero_of_equiv X hT_card hf_img hf_det) with
          hT_neg | hT_pos
        · have hsdiff : Spos \ T = (Spos \ Sneg).erase r₀ := by
            ext x; simp only [Finset.mem_sdiff, T, Finset.mem_insert, Finset.mem_erase]
            refine ⟨fun ⟨hx_pos, hx_nT⟩ ↦ ⟨fun h ↦ hx_nT (Or.inl h), hx_pos, fun hx_neg ↦ ?_⟩,
              fun ⟨hxr₀, hx_pos, hx_nneg⟩ ↦ ⟨hx_pos, fun h ↦ h.elim hxr₀ fun h2 ↦ hx_nneg h2.2⟩⟩
            by_cases hxs₀ : x = s₀
            · exact hs₀_npos (hxs₀ ▸ hx_pos)
            · exact hx_nT (Or.inr ⟨hxs₀, hx_neg⟩)
          exact ih (d - 1) (by omega) Spos T hSpos hT_card hpos hT_neg
            (by rw [hsdiff, Finset.card_erase_of_mem hr₀_diff, hd])
        · have hsdiff : T \ Sneg = {r₀} := by
            ext x; simp only [Finset.mem_sdiff, T, Finset.mem_insert, Finset.mem_erase,
              Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun h3 ↦ absurd h3.2 h2,
              by rintro rfl; exact ⟨Or.inl rfl, hr₀_nneg⟩⟩
          exact ⟨T, Sneg, hT_card, hSneg, hT_pos, hneg, by rw [hsdiff, Finset.card_singleton]⟩
  exact haux (Spos0 \ Sneg0).card Spos0 Sneg0 hSpos0 hSneg0 hpos0 hneg0 rfl

/-- **Karlin's Variation-Bounding Theorem (tall full-rank case)**: for `1 ≤ m < n` and
`X : Matrix (Fin n) (Fin m) ℝ` of full column rank `X.rank = m`, `X` is `(m - 1)`-variation
bounding if and only if `X` is `m`-sign consistent. -/
theorem isVariationBounding_pred_iff_isSignConsistent_of_rank_eq {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m < n) {X : Matrix (Fin n) (Fin m) ℝ} (hrk : X.rank = m) :
    X.IsVariationBounding (m - 1) ↔ X.IsSignConsistent m := by
  constructor
  · intro hVB; rw [isSignConsistent_fin_iff X (by omega)]
    by_contra hnot; push Not at hnot
    obtain ⟨⟨Ipos, Jpos, hIpos⟩, ⟨Ineg, Jneg, hIneg⟩⟩ := hnot
    rw [orderEmbedding_fin_self_eq_refl Jpos, rectCompoundMatrix_apply] at hIpos
    rw [orderEmbedding_fin_self_eq_refl Jneg, rectCompoundMatrix_apply] at hIneg
    obtain ⟨Spos, Sneg, hSpos, hSneg, hpos, hneg, hsdiff1⟩ :=
      exists_pair_opp_sign_card_sdiff_eq_one X (imageCardSubtype Ineg).property
          (imageCardSubtype Ipos).property
        (by rwa [orderEmbOfFin_imageCardSubtype]) (by rwa [orderEmbOfFin_imageCardSubtype])
    let U : Finset (Fin n) := Spos ∪ Sneg
    have hU_card : U.card = m + 1 := by
      rw [show U = Sneg ∪ (Spos \ Sneg) by
          ext x; simp only [U, Finset.mem_union, Finset.mem_sdiff]; tauto,
        Finset.card_union_of_disjoint disjoint_sdiff_self_right, hSneg, hsdiff1]
    let γ : Fin (m + 1) ↪o Fin n := U.orderEmbOfFin hU_card
    obtain ⟨rPos, hrPos_eq⟩ :=
      exists_erase_orderEmbOfFin_of_subset hU_card Finset.subset_union_left hSpos
    obtain ⟨rNeg, hrNeg_eq⟩ :=
      exists_erase_orderEmbOfFin_of_subset hU_card Finset.subset_union_right hSneg
    let B : Matrix (Fin (m + 1)) (Fin m) ℝ := X.submatrix γ id
    let d : Fin (m + 1) → ℝ := fun r ↦ (B.submatrix r.succAbove id).det
    have hd_eq : ∀ r : Fin (m + 1), d r = (X.submatrix ((U.erase (γ r)).orderEmbOfFin
        (card_erase_succ hU_card (Finset.orderEmbOfFin_mem U hU_card r))) id).det := fun r ↦ by
      rw [orderEmbOfFin_erase_eq_succAbove U hU_card r]; rfl
    have hd_rPos : 0 < d rPos := by
      rw [hd_eq rPos, det_submatrix_orderEmbOfFin_congr X hrPos_eq.symm _ hSpos]; exact hpos
    have hd_rNeg : d rNeg < 0 := by
      rw [hd_eq rNeg, det_submatrix_orderEmbOfFin_congr X hrNeg_eq.symm _ hSneg]; exact hneg
    let Fpos : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ 0 < d t
    let Fneg : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ d t < 0
    let Fzero : Finset (Fin (m + 1)) := Finset.univ.filter fun t ↦ d t = 0
    let Ppos : ℝ := ∑ t ∈ Fpos, d t
    let Pneg : ℝ := ∑ t ∈ Fneg, (-d t)
    have hPpos : 0 < Ppos := Finset.sum_pos (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      ⟨rPos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_rPos⟩⟩
    have hPneg : 0 < Pneg := Finset.sum_pos (fun t ht ↦ neg_pos.mpr (Finset.mem_filter.mp ht).2)
      ⟨rNeg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_rNeg⟩⟩
    let p : Fin (m + 1) → ℝ := fun r ↦ if 0 < d r then Pneg else if d r < 0 then Ppos else 1
    have hp_pos : ∀ r : Fin (m + 1), 0 < p r := fun r ↦ by dsimp [p]; split_ifs <;> linarith
    have hdp_sum : ∑ r : Fin (m + 1), d r * p r = 0 := by
      have hdisj1 : Disjoint Fpos Fneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith
      have hdisj2 : Disjoint (Fpos ∪ Fneg) Fzero := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith,
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by linarith⟩
      have hunion : Fpos ∪ Fneg ∪ Fzero = Finset.univ := by
        ext r; simp only [Fpos, Fneg, Fzero, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact (lt_trichotomy (d r) 0).elim (Or.inl ∘ Or.inr)
          fun h ↦ h.elim Or.inr (Or.inl ∘ Or.inl)
      have hs1 : ∑ r ∈ Fpos, d r * p r = Ppos * Pneg := by
        have hcongr : ∑ r ∈ Fpos, d r * p r = ∑ r ∈ Fpos, d r * Pneg :=
          Finset.sum_congr rfl fun r hr ↦ by simp [p, (Finset.mem_filter.mp hr).2]
        rw [hcongr, ← Finset.sum_mul]
      have hs2 : ∑ r ∈ Fneg, d r * p r = (-Pneg) * Ppos := by
        have hcongr : ∑ r ∈ Fneg, d r * p r = ∑ r ∈ Fneg, d r * Ppos :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hn : d r < 0 := (Finset.mem_filter.mp hr).2; simp [p, not_lt.mpr hn.le, hn]
        rw [hcongr, ← Finset.sum_mul,
          show ∑ r ∈ Fneg, d r = -Pneg by simp [Pneg, Finset.sum_neg_distrib]]
      have hs3 : ∑ r ∈ Fzero, d r * p r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
      rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hs1, hs2, hs3]; ring
    let z : Fin (m + 1) → ℝ := fun r ↦ (-1 : ℝ) ^ r.val * p r
    let B₀ : Matrix (Fin m) (Fin m) ℝ := B.submatrix rPos.succAbove id
    have hB₀_det : IsUnit B₀.det := isUnit_iff_ne_zero.mpr hd_rPos.ne'
    let u : Fin m → ℝ := B₀⁻¹ *ᵥ (z ∘ rPos.succAbove)
    have hBu_other : ∀ a : Fin m, (B *ᵥ u) (rPos.succAbove a) = z (rPos.succAbove a) := fun a ↦ by
      simpa [B₀, mulVec, dotProduct] using congrFun (show B₀ *ᵥ u = z ∘ rPos.succAbove by
        simp [u, mulVec_mulVec, Matrix.mul_nonsing_inv _ hB₀_det]) a
    have hBu_eq : B *ᵥ u = z := by
      have hsum_Bu := sum_alternating_cofactors_mulVec_eq_zero B u
      change ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.val * (B *ᵥ u) r * d r = 0 at hsum_Bu
      have hsum_z : ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.val * z r * d r = 0 := by
        rw [← hdp_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [show (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * p r) * d r =
          ((-1 : ℝ) ^ r.val * (-1 : ℝ) ^ r.val) *
              (d r * p r) by ring, neg_one_pow_mul_self, one_mul]
      have hdiff : ∑ r : Fin (m + 1), (-1 : ℝ) ^ r.val * ((B *ᵥ u) r - z r) * d r = 0 := by
        rw [show (∑ r : Fin (m + 1), (-1 : ℝ) ^ r.val * ((B *ᵥ u) r - z r) * d r) =
            (∑ r, (-1 : ℝ) ^ r.val * (B *ᵥ u) r * d r) - ∑ r, (-1 : ℝ) ^ r.val * z r * d r by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring,
          hsum_Bu, hsum_z, sub_self]
      rw [Fin.sum_univ_succAbove _ rPos, Finset.sum_eq_zero fun a _ ↦ by
        rw [hBu_other a, sub_self, mul_zero, zero_mul], add_zero] at hdiff
      have hfactor_z : (B *ᵥ u) rPos - z rPos = 0 :=
        (mul_eq_zero.mp hdiff).elim
          (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (by norm_num)))
          (fun hd0 ↦ absurd hd0 hd_rPos.ne')
      ext r; rcases eq_or_ne r rPos with rfl | hne
      · exact sub_eq_zero.mp hfactor_z
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne; exact hBu_other a
    have hXu_alt : (m : ℤ) ≤ signVariation (X *ᵥ u) := by
      refine le_trans ?_ (signVariation_comp_orderEmbedding_le (X *ᵥ u) γ)
      rw [show (X *ᵥ u) ∘ γ = z by ext r; simpa [B, mulVec, dotProduct] using congrFun hBu_eq r]
      exact le_signVariation_of_alternating_sign one_ne_zero fun r ↦ by
        change 0 < 1 * (-1 : ℝ) ^ r.val * ((-1 : ℝ) ^ r.val * p r)
        rw [one_mul, ← mul_assoc, neg_one_pow_mul_self, one_mul]; exact hp_pos r
    have hXu_le := (isVariationBounding_def (m - 1) X).mp hVB u
      (by have := signVariation_le_pred u; omega)
    omega
  · intro hSC
    have hcol_li : LinearIndependent ℝ X.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        X.finrank_span_range_col, hrk]
    exact hSC.isVariationBounding_pred hm fun f ↦ hcol_li.comp f f.injective

/-! #### Step 4: General variation-bounding characterization (`1 ≤ k < X.rank`) -/

private lemma exists_col_finset_opp_signs {n m k : ℕ} (X : Matrix (Fin n) (Fin m) ℝ)
    (hrk : k < X.rank) (hli : ∀ f : Fin k ↪ Fin m, LinearIndependent ℝ fun i a ↦ X a (f i))
    (colSign : {B : Finset (Fin m) // B.card = k} → ℤˣ)
    (hnot_const : ∃ B₁ B₂, colSign B₁ ≠ colSign B₂) :
    ∃ (C : Finset (Fin m)) (hC : C.card = k + 1), LinearIndepOn ℝ X.col (C : Set (Fin m)) ∧
      ∃ q₁ q₂ : Fin (k + 1),
        colSign ⟨C.erase (C.orderEmbOfFin hC q₁),
          card_erase_succ hC (Finset.orderEmbOfFin_mem C hC q₁)⟩ ≠
        colSign ⟨C.erase (C.orderEmbOfFin hC q₂),
          card_erase_succ hC (Finset.orderEmbOfFin_mem C hC q₂)⟩ := by
  let ColSub := {B : Finset (Fin m) // B.card = k}
  let subSub {C : Finset (Fin m)} (hC : C.card = k + 1) (q : Fin (k + 1)) : ColSub :=
    ⟨C.erase (C.orderEmbOfFin hC q), card_erase_succ hC (Finset.orderEmbOfFin_mem C hC q)⟩
  obtain ⟨BStar, hBStar_card, hBStar_li⟩ := exists_finset_card_linearIndepOn_of_le_finrank X.col
    (by rw [X.finrank_span_range_col]; omega : k + 1 ≤ _)
  by_cases hBStar_split : ∃ q₁ q₂ : Fin (k + 1),
      colSign (subSub hBStar_card q₁) ≠ colSign (subSub hBStar_card q₂)
  · exact ⟨BStar, hBStar_card, hBStar_li, hBStar_split⟩
  · push Not at hBStar_split
    let σ₀ : ℤˣ := colSign (subSub hBStar_card 0)
    obtain ⟨B_init, hB_init⟩ : ∃ B : ColSub, colSign B ≠ σ₀ := by
      obtain ⟨B₁, B₂, hne⟩ := hnot_const
      exact if h1 : colSign B₁ = σ₀ then ⟨B₂, h1 ▸ hne.symm⟩ else ⟨B₁, h1⟩
    have hstep : ∀ (d : ℕ) (B' : ColSub), colSign B' ≠ σ₀ → (B'.val \ BStar).card = d →
        ∃ (C : Finset (Fin m)) (hC : C.card = k + 1), LinearIndepOn ℝ X.col (C : Set (Fin m)) ∧
          ∃ q₁ q₂ : Fin (k + 1), colSign (subSub hC q₁) ≠ colSign (subSub hC q₂) := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro B' hB'_ne hd
        have hd_pos : 1 ≤ d := by
          by_contra hd0
          have h0 : (B'.val \ BStar).card = 0 := by omega
          have hsub := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
          obtain ⟨q, hB'_eq⟩ := exists_erase_orderEmbOfFin_of_subset hBStar_card hsub B'.property
          have hB'_sub : B' = subSub hBStar_card q := Subtype.ext hB'_eq
          exact hB'_ne (hB'_sub ▸ hBStar_split q 0)
        obtain ⟨x, hx_diff⟩ := Finset.card_pos.mp (by omega : 0 < (B'.val \ BStar).card)
        obtain ⟨hx_B', hx_nBStar⟩ := Finset.mem_sdiff.mp hx_diff
        have hex_b : ∃ b ∈ BStar, X.col b ∉ Submodule.span ℝ (X.col '' (B'.val : Set (Fin m))) := by
          by_contra hall_span; push Not at hall_span
          let β' := B'.val.orderEmbOfFin B'.property
          let βS := BStar.orderEmbOfFin hBStar_card
          have hli_β' : LinearIndependent ℝ (X.col ∘ β') := hli β'.toEmbedding
          have hli_βS : LinearIndependent ℝ (X.col ∘ βS) := by
            rw [← linearIndepOn_range_iff βS.injective, Finset.range_orderEmbOfFin]; exact hBStar_li
          have hspan_le : Submodule.span ℝ (Set.range (X.col ∘ βS)) ≤
              Submodule.span ℝ (Set.range (X.col ∘ β')) := by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            have himg : X.col '' (B'.val : Set (Fin m)) = Set.range (X.col ∘ β') := by
              rw [Set.range_comp, Finset.range_orderEmbOfFin]
            exact himg ▸ hall_span (βS i) (Finset.orderEmbOfFin_mem BStar hBStar_card i)
          have hfr_le := Submodule.finrank_mono hspan_le
          rw [finrank_span_eq_card hli_βS, finrank_span_eq_card hli_β',
            Fintype.card_fin, Fintype.card_fin] at hfr_le
          omega
        obtain ⟨b, hb_BStar, hb_nspan⟩ := hex_b
        have hb_nB' : b ∉ B'.val := fun hb ↦
          hb_nspan (Submodule.subset_span (Set.mem_image_of_mem X.col hb))
        have hB'_li : LinearIndepOn ℝ X.col (B'.val : Set (Fin m)) := by
          let β' := B'.val.orderEmbOfFin B'.property
          rw [← Finset.range_orderEmbOfFin B'.val B'.property, linearIndepOn_range_iff β'.injective]
          exact hli β'.toEmbedding
        let C : Finset (Fin m) := insert b B'.val
        have hC_card : C.card = k + 1 := by rw [Finset.card_insert_of_notMem hb_nB', B'.property]
        have hC_li : LinearIndepOn ℝ X.col (C : Set (Fin m)) := by
          rw [Finset.coe_insert]; exact (linearIndepOn_insert hb_nB').mpr ⟨hB'_li, hb_nspan⟩
        have hx_C : x ∈ C := Finset.mem_insert_of_mem hx_B'
        let B'' : ColSub := ⟨C.erase x, card_erase_succ hC_card hx_C⟩
        by_cases hB''_eq : colSign B'' = σ₀
        · obtain ⟨q₁, hq₁⟩ : b ∈ Set.range (C.orderEmbOfFin hC_card) := by
            rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self b B'.val
          obtain ⟨q₂, hq₂⟩ : x ∈ Set.range (C.orderEmbOfFin hC_card) := by
            rw [Finset.range_orderEmbOfFin]; exact hx_C
          refine ⟨C, hC_card, hC_li, q₁, q₂, ?_⟩
          have h1_eq : subSub hC_card q₁ = B' :=
            Subtype.ext (by change C.erase _ = B'.val; rw [hq₁]; exact Finset.erase_insert hb_nB')
          have h2_eq : subSub hC_card q₂ = B'' := Subtype.ext (by change C.erase _ = _; rw [hq₂])
          rw [h1_eq, h2_eq, hB''_eq]; exact hB'_ne
        · have hsdiff : B''.val \ BStar = (B'.val \ BStar).erase x := by
            ext z; simp only [B'', C, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            exact ⟨fun ⟨⟨hzx, h⟩, hznS⟩ ↦
                h.elim (fun hzb ↦ absurd (hzb ▸ hb_BStar) hznS) fun hzB' ↦ ⟨hzx, hzB', hznS⟩,
              fun ⟨hzx, hzB', hznS⟩ ↦ ⟨⟨hzx, Or.inr hzB'⟩, hznS⟩⟩
          exact ih (d - 1) (by omega) B'' hB''_eq
            (by rw [hsdiff, Finset.card_erase_of_mem hx_diff, hd])
    exact hstep (B_init.val \ BStar).card B_init hB_init rfl

private lemma cramer_alternating_signVariation_le_pred {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ} (hM_det : M.det ≠ 0) {σq : Fin (k + 1) → ℤˣ}
    (hcof : ∀ p q : Fin (k + 1), (M.submatrix p.succAbove q.succAbove).det =
      (σq q : ℝ) * |(M.submatrix p.succAbove q.succAbove).det|)
    {q₁ q₂ : Fin (k + 1)} (hq_ne : σq q₁ ≠ σq q₂) :
    signVariation (M.cramer fun p : Fin (k + 1) ↦ (-1 : ℝ) ^ p.val) ≤ ((k - 1 : ℕ) : ℤ) := by
  let y : Fin (k + 1) → ℝ := fun p ↦ (-1 : ℝ) ^ p.val
  let v : Fin (k + 1) → ℝ := M.cramer y
  let Sq : Fin (k + 1) → ℝ := fun q ↦
    ∑ p : Fin (k + 1), |(M.submatrix p.succAbove q.succAbove).det|
  have hSq_pos : ∀ q : Fin (k + 1), 0 < Sq q := fun q ↦ by
    have hnn : ∀ p ∈ (Finset.univ : Finset (Fin (k + 1))),
        0 ≤ |(M.submatrix p.succAbove q.succAbove).det| := fun _ _ ↦ abs_nonneg _
    by_contra hle
    have hall0 : ∀ p : Fin (k + 1), (M.submatrix p.succAbove q.succAbove).det = 0 := fun p ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp
        (le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hnn)) p (Finset.mem_univ p))
    exact hM_det (det_succ_column M q ▸ Finset.sum_eq_zero fun p _ ↦ by rw [hall0 p, mul_zero])
  have hv_eq : ∀ q : Fin (k + 1), v q = (-1 : ℝ) ^ q.val * (σq q : ℝ) * Sq q := fun q ↦ by
    change M.cramer y q = _; rw [cramer_apply, det_succ_column _ q]; simp only [Sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show (M.updateCol q y).submatrix p.succAbove q.succAbove =
      M.submatrix p.succAbove q.succAbove by ext a b; simp [Fin.succAbove_ne], updateCol_self]
    conv_lhs => rw [hcof p q]
    have hpow : (-1 : ℝ) ^ (p.val + q.val) * (-1 : ℝ) ^ p.val = (-1 : ℝ) ^ q.val := by
      rw [pow_add, show ((-1 : ℝ) ^ p.val * (-1 : ℝ) ^ q.val) * (-1 : ℝ) ^ p.val =
        ((-1 : ℝ) ^ p.val * (-1 : ℝ) ^ p.val) *
            (-1 : ℝ) ^ q.val by ring, neg_one_pow_mul_self, one_mul]
    simp only [y]; rw [show (-1 : ℝ) ^ (p.val + q.val) * (-1 : ℝ) ^ p.val *
        ((σq q : ℝ) * |(M.submatrix p.succAbove q.succAbove).det|) =
      ((-1 : ℝ) ^ (p.val + q.val) * (-1 : ℝ) ^ p.val) * (σq q : ℝ) *
        |(M.submatrix p.succAbove q.succAbove).det| by ring, hpow]
  change signVariation v ≤ ((k - 1 : ℕ) : ℤ); by_contra hgt
  obtain ⟨δ, _, halt⟩ := (le_signVariation_iff_exists_alternating v k).mp (by omega)
  have hδ := orderEmbedding_fin_self_eq_refl δ
  have hstep_eq : ∀ q : Fin k, σq q.castSucc = σq q.succ := fun q ↦ by
    have hneg := halt q; rw [hδ] at hneg; change v q.castSucc * v q.succ < 0 at hneg
    rw [hv_eq q.castSucc, hv_eq q.succ] at hneg
    simp only [Fin.val_castSucc, Fin.val_succ] at hneg
    rw [show ((-1 : ℝ) ^ q.val * (σq q.castSucc : ℝ) * Sq q.castSucc) *
          ((-1 : ℝ) ^ (q.val + 1) * (σq q.succ : ℝ) * Sq q.succ) =
        ((-1 : ℝ) ^ q.val * (-1 : ℝ) ^ (q.val + 1)) *
          ((σq q.castSucc : ℝ) * (σq q.succ : ℝ)) * (Sq q.castSucc * Sq q.succ) by ring,
      neg_one_pow_mul_succ] at hneg
    have hσ_pos : 0 < (σq q.castSucc : ℝ) * (σq q.succ : ℝ) := by
      have := neg_of_mul_neg_left (by linarith :
        -((σq q.castSucc : ℝ) * (σq q.succ : ℝ)) * (Sq q.castSucc * Sq q.succ) < 0)
        (mul_pos (hSq_pos _) (hSq_pos _)).le
      linarith
    rcases Int.units_eq_one_or (σq q.castSucc) with h1 | h1 <;>
      rcases Int.units_eq_one_or (σq q.succ) with h2 | h2
    · rw [h1, h2]
    · exfalso; rw [h1, h2] at hσ_pos; norm_num at hσ_pos
    · exfalso; rw [h1, h2] at hσ_pos; norm_num at hσ_pos
    · rw [h1, h2]
  have hall_eq : ∀ q : Fin (k + 1), σq q = σq 0 := fun q ↦ by
    induction q using Fin.induction with
    | zero => rfl
    | succ s ih => exact (hstep_eq s).symm.trans ih
  exact hq_ne ((hall_eq q₁).trans (hall_eq q₂).symm)

/-- **Karlin's Variation-Bounding Characterization of Sign Consistency**: for `1 ≤ k`,
`X : Matrix (Fin n) (Fin m) ℝ` with `k < X.rank`, and every `k` columns of `X` linearly
independent, `X` is `(k - 1)`-variation bounding if and only if `X` is `k`-sign consistent. -/
theorem isVariationBounding_pred_iff_isSignConsistent {n m k : ℕ} (hk : 1 ≤ k)
    {X : Matrix (Fin n) (Fin m) ℝ} (hrk : k < X.rank)
    (hli : ∀ f : Fin k ↪ Fin m, LinearIndependent ℝ fun i a ↦ X a (f i)) :
    X.IsVariationBounding (k - 1) ↔ X.IsSignConsistent k := by
  refine ⟨fun hVB ↦ ?_, fun hSC ↦ hSC.isVariationBounding_pred hk hli⟩
  have hkn : k < n := hrk.trans_le X.rank_le_height
  have hkm : k < m := hrk.trans_le X.rank_le_width
  let ColSub := {B : Finset (Fin m) // B.card = k}
  have hcol_sc : ∀ B : ColSub, ∃ σ : ℤˣ,
      ∀ I : Fin k ↪o Fin n, 0 ≤
          (σ : ℝ) * (X.submatrix I (B.val.orderEmbOfFin B.property)).det := fun B ↦ by
    let β : Fin k ↪o Fin m := B.val.orderEmbOfFin B.property
    have hsub_li : LinearIndependent ℝ (X.submatrix id β)ᵀ.row := hli β.toEmbedding
    have hsub_rk : (X.submatrix id β).rank = k := by
      rw [← rank_transpose, hsub_li.rank_matrix, Fintype.card_fin]
    have hsub_sc : (X.submatrix id β).IsSignConsistent k :=
      (isVariationBounding_pred_iff_isSignConsistent_of_rank_eq hk hkn hsub_rk).mp
        (hVB.submatrix_cols β)
    rcases hsub_sc.2.2 with hnn | hnp
    · refine ⟨1, fun I ↦ ?_⟩
      simpa [rectCompoundMatrix_apply, submatrix_submatrix] using
        hnn I (OrderIso.refl (Fin k)).toOrderEmbedding
    · refine ⟨-1, fun I ↦ ?_⟩
      have hle : (X.submatrix I β).det ≤ 0 := by
        simpa [rectCompoundMatrix_apply, submatrix_submatrix] using
          hnp I (OrderIso.refl (Fin k)).toOrderEmbedding
      simpa using hle
  choose colSign hcolSign using hcol_sc
  by_contra hnot_sc
  have hnot_const : ∃ B₁ B₂ : ColSub, colSign B₁ ≠ colSign B₂ := by
    by_contra hconst; push Not at hconst
    let B₀ : ColSub := imageCardSubtype (Fin.castLEOrderEmb hkm.le)
    apply hnot_sc; rw [isSignConsistent_fin_iff X (by omega)]
    rcases Int.units_eq_one_or (colSign B₀) with h1 | hneg1
    · refine Or.inl fun I J ↦ ?_; have hJ := hcolSign (imageCardSubtype J) I
      rwa [hconst _ B₀, h1, Units.val_one, Int.cast_one, one_mul,
        orderEmbOfFin_imageCardSubtype] at hJ
    · refine Or.inr fun I J ↦ ?_; have hJ := hcolSign (imageCardSubtype J) I
      rwa [hconst _ B₀, hneg1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
        neg_one_mul, neg_nonneg, orderEmbOfFin_imageCardSubtype] at hJ
  obtain ⟨C, hC_card, hC_li, q₁, q₂, hq_ne⟩ :=
    exists_col_finset_opp_signs X hrk hli colSign hnot_const
  let γC : Fin (k + 1) ↪o Fin m := C.orderEmbOfFin hC_card
  have hcolC_li : LinearIndependent ℝ fun i a ↦ X a (γC i) := by
    change LinearIndependent ℝ (X.col ∘ γC)
    rw [← linearIndepOn_range_iff γC.injective, Finset.range_orderEmbOfFin]; exact hC_li
  obtain ⟨γR, hM_det⟩ :=
    exists_det_submatrix_ne_zero_of_linearIndependent_cols (A := X.submatrix id γC) hcolC_li
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := X.submatrix γR γC
  let σq : Fin (k + 1) → ℤˣ := fun q ↦
    colSign ⟨C.erase (γC q), card_erase_succ hC_card (Finset.orderEmbOfFin_mem C hC_card q)⟩
  have hcof_sign : ∀ p q : Fin (k + 1), (M.submatrix p.succAbove q.succAbove).det =
      (σq q : ℝ) * |(M.submatrix p.succAbove q.succAbove).det| := fun p q ↦ by
    have hnn : 0 ≤ (σq q : ℝ) * (M.submatrix p.succAbove q.succAbove).det := by
      rw [show M.submatrix p.succAbove q.succAbove =
          X.submatrix (p.succAboveOrderEmb.trans γR) (q.succAboveOrderEmb.trans γC) from rfl,
        ← orderEmbOfFin_erase_eq_succAbove C hC_card q]
      exact hcolSign _ (p.succAboveOrderEmb.trans γR)
    rcases Int.units_eq_one_or (σq q) with h1 | hneg1
    · rw [h1, Units.val_one, Int.cast_one, one_mul] at hnn ⊢; exact (abs_of_nonneg hnn).symm
    · rw [hneg1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hnn ⊢
      rw [abs_of_nonpos (neg_nonneg.mp hnn)]; ring
  let y : Fin (k + 1) → ℝ := fun p ↦ (-1 : ℝ) ^ p.val
  let v : Fin (k + 1) → ℝ := M.cramer y
  have hv_sv := cramer_alternating_signVariation_le_pred hk hM_det hcof_sign hq_ne
  let u : Fin m → ℝ := Function.extend γC v (0 : Fin m → ℝ)
  have hXu_sub : (X *ᵥ u) ∘ γR = M.det • y := by
    rw [show X *ᵥ u = (X.submatrix id γC) *ᵥ v from mul_extend_zero_eq_submatrix_mulVec X γC v]
    ext p; simpa [M, mulVec, dotProduct] using congrFun (mulVec_cramer M y) p
  have hXu_ge : (k : ℤ) ≤ signVariation (X *ᵥ u) := by
    refine le_trans ?_ (signVariation_comp_orderEmbedding_le (X *ᵥ u) γR)
    rw [hXu_sub]; exact le_signVariation_of_alternating_sign hM_det fun p ↦ by
      change 0 < M.det * (-1 : ℝ) ^ p.val * (M.det * (-1 : ℝ) ^ p.val)
      rw [show M.det * (-1 : ℝ) ^ p.val * (M.det * (-1 : ℝ) ^ p.val) =
        ((-1 : ℝ) ^ p.val * (-1 : ℝ) ^ p.val) *
            (M.det * M.det) by ring, neg_one_pow_mul_self, one_mul]
      exact mul_self_pos.mpr hM_det
  have hXu_le := (isVariationBounding_def (k - 1) X).mp hVB u (by simpa [u] using hv_sv)
  omega

end RealKarlinHelpers
end KarlinVariationBounding

/-! ### 4. Concrete `Fin 3 × Fin 2` variation-bounding witnesses -/

section Witnesses

/-- Active `Fin 3 × Fin 2` variation-bounding witness: the `3 × 2` Vandermonde transpose
`[[1, 1], [1, 2], [1, 3]]` lies in `SSC_2` and `VB_1`. -/
theorem isVariationBounding_witness_finThree_finTwo :
    let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2], ![1, 3]]
    X.IsStrictlySignConsistent 2 ∧ X.IsVariationBounding 1 := by
  intro X
  have hSSC : X.IsStrictlySignConsistent 2 := by
    rw [isStrictlySignConsistent_fin_iff X (by decide)]; refine Or.inl fun I J ↦ ?_
    rw [orderEmbedding_fin_self_eq_refl J, rectCompoundMatrix_apply, det_fin_two]
    have hI : I 0 < I 1 := I.strictMono (by decide)
    change 0 < X (I 0) 0 * X (I 1) 1 - X (I 0) 1 * X (I 1) 0
    generalize I 0 = a, I 1 = b at hI ⊢; fin_cases a <;> fin_cases b <;> simp_all [X]; norm_num
  exact ⟨hSSC, hSSC.isVariationBounding_pred⟩

/-- Existential witness for `IsVariationBounding 1` on `Fin 3 × Fin 2`. -/
theorem exists_isVariationBounding_finThree_finTwo :
    ∃ X : Matrix (Fin 3) (Fin 2) ℝ, X.IsStrictlySignConsistent 2 ∧ X.IsVariationBounding 1 :=
  ⟨Matrix.of ![![1, 1], ![1, 2], ![1, 3]], isVariationBounding_witness_finThree_finTwo⟩

/-- Negative `Fin 3 × Fin 2` variation-bounding witness: for `Y = [[1, -1, -1], [1, 0, -2]]`,
`Y ∉ SC_2` and `Yᵀ ∉ VB_1` (witnessed by `u = ![-3, 2]` with `Yᵀ *ᵥ u = ![-1, 3, -1]`). -/
theorem not_isVariationBounding_transpose_witness_finThree_finTwo :
    let Y : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, -1, -1], ![1, 0, -2]]
    ¬ Y.IsSignConsistent 2 ∧ ¬ Yᵀ.IsVariationBounding 1 := by
  intro Y; refine ⟨fun hSC ↦ ?_, fun hVB ↦ ?_⟩
  · rw [isSignConsistent_fin_iff Y (by decide)] at hSC
    let I : Fin 2 ↪o Fin 2 := (OrderIso.refl (Fin 2)).toOrderEmbedding
    let J₁ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 1] (by decide)
    let J₂ : Fin 2 ↪o Fin 3 := OrderEmbedding.ofStrictMono ![0, 2] (by decide)
    have h1 : rectCompoundMatrix 2 Y I J₁ = 1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [Y, I, J₁]
    have h2 : rectCompoundMatrix 2 Y I J₂ = -1 := by
      rw [rectCompoundMatrix_apply, det_fin_two]; norm_num [Y, I, J₂]
    exact hSC.elim (fun hp ↦ by linarith [hp I J₂]) (fun hn ↦ by linarith [hn I J₁])
  · let u : Fin 2 → ℝ := ![-3, 2]
    have hYu_ge : ((2 : ℕ) : ℤ) ≤ signVariation (Yᵀ *ᵥ u) :=
      (le_signVariation_iff_exists_alternating _ 2).mpr
        ⟨(OrderIso.refl (Fin 3)).toOrderEmbedding,
          fun r ↦ by fin_cases r <;> simp [Y, u, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num,
          fun r ↦ by fin_cases r <;> simp [Y, u, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num⟩
    have hYu_le := (isVariationBounding_def 1 Yᵀ).mp hVB u (by simpa using signVariation_le_pred u)
    omega

/-- Existential negative witness for `IsVariationBounding 1` on `Fin 3 × Fin 2`. -/
theorem exists_not_isVariationBounding_finThree_finTwo :
    ∃ Z : Matrix (Fin 3) (Fin 2) ℝ, ¬ Z.IsSignConsistent 2 ∧ ¬ Z.IsVariationBounding 1 := by
  have h := not_isVariationBounding_transpose_witness_finThree_finTwo
  exact ⟨(Matrix.of ![![1, -1, -1], ![1, 0, -2]])ᵀ,
    by rw [isSignConsistent_transpose_iff]; exact h.1, h.2⟩
end Witnesses
end Matrix
