module

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Greedy

/-!
# Generalized Thue–Morse Sequences and Admissible Blocks

Develops the Thue–Morse substitution `gtmStep c := c⁺ ++ reflectWord (c⁺)`, iterated
prefixes `gtmIter`, the generalized Thue–Morse limit sequence `gtmLimit`, the admissible block
predicate `IsAdmissibleBlock`, and the core prefix/shift inequalities (`lem:univoque-gtm`).

## Main declarations

* `PaperLib.Real.BetaExpansion.gtmStep`, `PaperLib.Real.BetaExpansion.gtmIter`,
  `PaperLib.Real.BetaExpansion.gtmLimit`: substitution $g(c) = c^+ \overline{c^+}$, iterated blocks
  $g^n(t)$, and limit sequence $\Theta(t)$.
* `PaperLib.Real.BetaExpansion.IsAdmissibleBlock`,
  `PaperLib.Real.BetaExpansion.isAdmissibleBlock_singleton_div_two`:
  admissible block predicate and witness $t^{(0)} = [\lfloor M/2 \rfloor]$.
* `PaperLib.Real.BetaExpansion.gtmLimit_prefix_ineq`,
  `PaperLib.Real.BetaExpansion.gtmLimit_shift_lt`,
  `PaperLib.Real.BetaExpansion.reflectSeq_lt_gtmLimit_shift`,
  `PaperLib.Real.BetaExpansion.exists_mem_univoqueBases_quasiGreedyExp_eq_gtmLimit`:
  finite-block and infinite-shift inequalities for $\Theta(t)$ and unique associated univoque base
  $q_0^* \in \mathcal{U}(M)$ (`lem:univoque-gtm`).

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

/-! ### Finite Word Lexicographic Helpers -/

section WordHelpers

private lemma fin_val_add_one {M : ℕ} {a : Fin (M + 1)} (ha : a < Fin.last M) :
    (a + 1 : Fin (M + 1)).val = a.val + 1 := by
  rw [Fin.lt_def, Fin.val_last] at ha
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ (by omega))
  rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ ha)

/-- Weak lexicographic inequality on words over `{0, ..., M}` via zero-padded extensions. -/
def wordLe {M : ℕ} (u v : List (Fin (M + 1))) : Prop :=
  toLex (appendZeroSeq u) ≤ toLex (appendZeroSeq v)

/-- Definitional unfolding of `wordLe`. -/
lemma wordLe_def {M : ℕ} (u v : List (Fin (M + 1))) :
    wordLe u v ↔ toLex (appendZeroSeq u) ≤ toLex (appendZeroSeq v) := Iff.rfl

@[simp, grind =] lemma wordLe_iff {M : ℕ} {u v : List (Fin (M + 1))} :
    wordLe u v ↔ toLex (appendZeroSeq u) ≤ toLex (appendZeroSeq v) := Iff.rfl

lemma wordLe_refl {M : ℕ} (u : List (Fin (M + 1))) : wordLe u u := le_rfl

lemma wordLe_of_wordLt {M : ℕ} {u v : List (Fin (M + 1))} (h : wordLt u v) : wordLe u v :=
  le_of_lt ((wordLt_def u v).mp h)

lemma wordLe_iff_eq_or_wordLt {M : ℕ} {u v : List (Fin (M + 1))} (hlen : u.length = v.length) :
    wordLe u v ↔ u = v ∨ wordLt u v := by
  rw [wordLe_def, wordLt_def, le_iff_eq_or_lt]
  constructor
  · rintro (heq | hlt)
    · left
      refine List.ext_getElem hlen fun i hi _ ↦ ?_
      have hi' : i < v.length := hlen ▸ hi
      have heq_i : appendZeroSeq u i = appendZeroSeq v i := congrFun (congrArg ofLex heq) i
      simpa only [appendZeroSeq_of_lt _ hi, appendZeroSeq_of_lt _ hi'] using heq_i
    · exact Or.inr hlt
  · rintro (rfl | hlt)
    · exact Or.inl rfl
    · exact Or.inr hlt

lemma not_wordLt_iff_wordLe {M : ℕ} {u v : List (Fin (M + 1))} :
    ¬ wordLt u v ↔ wordLe v u := by rw [wordLt_def, wordLe_def]; exact not_lt

lemma not_wordLe_iff_wordLt {M : ℕ} {u v : List (Fin (M + 1))} :
    ¬ wordLe u v ↔ wordLt v u := by rw [wordLe_def, wordLt_def]; exact not_le

lemma wordLe.trans {M : ℕ} {u v w : List (Fin (M + 1))} (h1 : wordLe u v) (h2 : wordLe v w) :
    wordLe u w := le_trans h1 h2

lemma wordLt_of_wordLt_of_wordLe {M : ℕ} {u v w : List (Fin (M + 1))} (h1 : wordLt u v)
    (h2 : wordLe v w) : wordLt u w :=
  (wordLt_def u w).mpr (lt_of_lt_of_le ((wordLt_def u v).mp h1) h2)

lemma wordLt_of_wordLe_of_wordLt {M : ℕ} {u v w : List (Fin (M + 1))} (h1 : wordLe u v)
    (h2 : wordLt v w) : wordLt u w :=
  (wordLt_def u w).mpr (lt_of_le_of_lt h1 ((wordLt_def v w).mp h2))

lemma wordLt_reflectWord_iff {M : ℕ} {u v : List (Fin (M + 1))}
    (hlen : u.length = v.length) :
    wordLt (reflectWord u) (reflectWord v) ↔ wordLt v u := by
  rw [wordLt_iff_of_length_eq (by simpa using hlen), wordLt_iff_of_length_eq hlen.symm]
  constructor
  · rintro ⟨i, hi, hpre, hlt⟩
    have hi_v : i < v.length := by simpa [hlen] using hi
    refine ⟨i, hi_v, fun j hj ↦ ?_, ?_⟩
    · have hj_u : j < u.length := (hj.trans hi_v).trans_eq hlen.symm
      have hj' := hpre j hj
      simp only [reflectWord_getElem] at hj'
      exact (Fin.rev_inj.mp hj').symm
    · have hlt' := hlt
      simp only [reflectWord_getElem] at hlt'
      exact Fin.rev_lt_rev.mp hlt'
  · rintro ⟨i, hi, hpre, hlt⟩
    have hi_ref : i < (reflectWord u).length := by simpa [hlen] using hi
    refine ⟨i, hi_ref, fun j hj ↦ ?_, ?_⟩
    · have hj_v : j < v.length := hj.trans hi
      simp only [reflectWord_getElem]
      exact congrArg Fin.rev (hpre j hj).symm
    · simp only [reflectWord_getElem]
      exact Fin.rev_lt_rev.mpr hlt

lemma wordLe_reflectWord_iff {M : ℕ} {u v : List (Fin (M + 1))}
    (hlen : u.length = v.length) :
    wordLe (reflectWord u) (reflectWord v) ↔ wordLe v u := by
  rw [← not_wordLt_iff_wordLe, ← not_wordLt_iff_wordLe, wordLt_reflectWord_iff hlen.symm]

lemma wordLt_append_left {M : ℕ} {u₁ u₂ v₁ v₂ : List (Fin (M + 1))}
    (hlen : u₁.length = v₁.length) (h : wordLt u₁ v₁) :
    wordLt (u₁ ++ u₂) (v₁ ++ v₂) := by
  obtain ⟨i, hi, hpre, hlt⟩ := (wordLt_iff_of_length_eq hlen).mp h
  rw [wordLt_def]
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hju : j < u₁.length := hj.trans hi
    have hjv : j < v₁.length := hlen ▸ hju
    simp only [Pi.toLex_apply, appendZeroSeq_of_lt _ (by simp; omega : j < (u₁ ++ u₂).length),
      appendZeroSeq_of_lt _ (by simp; omega : j < (v₁ ++ v₂).length)]
    rw [List.getElem_append_left hju, List.getElem_append_left hjv]
    exact hpre j hj
  · have hiv : i < v₁.length := hlen ▸ hi
    simp only [Pi.toLex_apply, appendZeroSeq_of_lt _ (by simp; omega : i < (u₁ ++ u₂).length),
      appendZeroSeq_of_lt _ (by simp; omega : i < (v₁ ++ v₂).length)]
    rw [List.getElem_append_left hi, List.getElem_append_left hiv]
    exact hlt

lemma wordLt_append_right {M : ℕ} {u₁ u₂ v₂ : List (Fin (M + 1))} (hlen : u₂.length = v₂.length)
    (h : wordLt u₂ v₂) : wordLt (u₁ ++ u₂) (u₁ ++ v₂) := by
  obtain ⟨i, hi, hpre, hlt⟩ := (wordLt_iff_of_length_eq hlen).mp h
  rw [wordLt_iff_of_length_eq (by simp [hlen])]
  refine ⟨u₁.length + i, by simp [hi], fun j hj ↦ ?_, ?_⟩
  · by_cases hju : j < u₁.length
    · rw [List.getElem_append_left hju, List.getElem_append_left hju]
    · have hj_ge : u₁.length ≤ j := Nat.le_of_not_lt hju
      rw [List.getElem_append_right hj_ge, List.getElem_append_right hj_ge]
      exact hpre (j - u₁.length) (by omega)
  · rw [List.getElem_append_right (Nat.le_add_right _ _),
      List.getElem_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using hlt

lemma wordLe_append_right {M : ℕ} {u₁ u₂ v₂ : List (Fin (M + 1))} (hlen : u₂.length = v₂.length)
    (h : wordLe u₂ v₂) : wordLe (u₁ ++ u₂) (u₁ ++ v₂) := by
  rcases (wordLe_iff_eq_or_wordLt hlen).mp h with rfl | hlt
  · exact wordLe_refl _
  · exact wordLe_of_wordLt (wordLt_append_right hlen hlt)

lemma wordLt_append_iff {M : ℕ} {u₁ u₂ v₁ v₂ : List (Fin (M + 1))}
    (h1 : u₁.length = v₁.length) (h2 : u₂.length = v₂.length) :
    wordLt (u₁ ++ u₂) (v₁ ++ v₂) ↔ wordLt u₁ v₁ ∨ (u₁ = v₁ ∧ wordLt u₂ v₂) := by
  constructor
  · intro h
    obtain ⟨i, hi, hpre, hlt⟩ := (wordLt_iff_of_length_eq (by simp [h1, h2])).mp h
    by_cases hiu : i < u₁.length
    · left
      rw [wordLt_iff_of_length_eq h1]
      refine ⟨i, hiu, fun j hj ↦ ?_, ?_⟩
      · have hju : j < u₁.length := hj.trans hiu
        have hjv : j < v₁.length := h1 ▸ hju
        have hj' := hpre j hj
        rwa [List.getElem_append_left hju, List.getElem_append_left hjv] at hj'
      · have hiv : i < v₁.length := h1 ▸ hiu
        rwa [List.getElem_append_left hiu, List.getElem_append_left hiv] at hlt
    · right
      have hi_ge : u₁.length ≤ i := Nat.le_of_not_lt hiu
      have huv : u₁ = v₁ := by
        refine List.ext_getElem h1 fun j hj _ ↦ ?_
        have hjv : j < v₁.length := h1 ▸ hj
        have hj' := hpre j (lt_of_lt_of_le hj hi_ge)
        rwa [List.getElem_append_left hj, List.getElem_append_left hjv] at hj'
      refine ⟨huv, ?_⟩
      subst huv
      rw [wordLt_iff_of_length_eq h2]
      have hiu' : i - u₁.length < u₂.length := by simp at hi; omega
      refine ⟨i - u₁.length, hiu', fun j hj ↦ ?_, ?_⟩
      · have hj' := hpre (u₁.length + j) (by omega)
        rw [List.getElem_append_right (Nat.le_add_right _ _),
          List.getElem_append_right (Nat.le_add_right _ _)] at hj'
        simpa [Nat.add_sub_cancel_left] using hj'
      · rwa [List.getElem_append_right hi_ge, List.getElem_append_right hi_ge] at hlt
  · rintro (hlt | ⟨rfl, hlt⟩)
    · exact wordLt_append_left h1 hlt
    · exact wordLt_append_right h2 hlt

lemma wordSucc_le_iff_wordLt {M : ℕ} {u v : List (Fin (M + 1))} (hu : u ≠ [])
    (hlen : u.length = v.length) (hlast : u.getLast hu < Fin.last M) :
    wordLe (wordSucc u) v ↔ wordLt u v := by
  have hpos := List.length_pos_of_ne_nil hu
  have hu_last : u[u.length - 1] < Fin.last M := by simpa [List.getLast_eq_getElem] using hlast
  have hlen_succ : (wordSucc u).length = v.length := by simpa using hlen
  rw [wordLe_iff_eq_or_wordLt hlen_succ]
  constructor
  · rintro (hEq | hlt)
    · rw [← hEq]
      exact wordLt_wordSucc hu hlast
    · exact wordLt_of_wordLt_of_wordLe (wordLt_wordSucc hu hlast) (wordLe_of_wordLt hlt)
  · intro hlt
    obtain ⟨i, hi, hpre, hlt_i⟩ := (wordLt_iff_of_length_eq hlen).mp hlt
    by_cases hi_last : i = u.length - 1
    · subst hi_last
      have hdrop : ∀ j (hj : j < u.length - 1),
          (wordSucc u)[j]'(by rw [wordSucc_length]; omega) = v[j]'(by omega) := fun j hj ↦ by
        rw [wordSucc_getElem_of_lt _ (by omega)]
        exact hpre j hj
      have hv_ge : (wordSucc u)[u.length - 1]'(by rw [wordSucc_length]; omega) ≤
          v[u.length - 1]'(by omega) := by
        have hnot : ¬ u.length - 1 + 1 < u.length := by omega
        simp only [wordSucc_getElem, hnot, ↓reduceIte, hu_last]
        rw [Fin.le_def, fin_val_add_one hu_last]
        have hlt_val : (u[u.length - 1]).val < (v[u.length - 1]'(by omega)).val := hlt_i
        omega
      rcases lt_or_eq_of_le hv_ge with hlt' | heq'
      · right
        rw [wordLt_iff_of_length_eq hlen_succ]
        exact ⟨u.length - 1, by simpa using hi, hdrop, hlt'⟩
      · left
        refine List.ext_getElem hlen_succ fun j hj _ ↦ ?_
        by_cases hj_last : j < u.length - 1
        · exact hdrop j hj_last
        · have hj_eq : j = u.length - 1 := by simp at hj; omega
          subst hj_eq
          exact heq'
    · right
      rw [wordLt_iff_of_length_eq hlen_succ]
      refine ⟨i, by simpa using hi, fun j hj ↦ ?_, ?_⟩
      · rw [wordSucc_getElem_of_lt _ (by omega)]
        exact hpre j hj
      · rw [wordSucc_getElem_of_lt _ (by omega)]
        exact hlt_i

lemma wordLe_wordPred_iff_wordLt {M : ℕ} {u v : List (Fin (M + 1))} (hv : v ≠ [])
    (hlen : u.length = v.length) (hlast : 0 < v.getLast hv) :
    wordLe u (wordPred v) ↔ wordLt u v := by
  have href_v : reflectWord v ≠ [] := by simpa using hv
  have hlast_ref : (reflectWord v).getLast href_v < Fin.last M := by
    have hpos := List.length_pos_of_ne_nil hv
    simp only [List.getLast_eq_getElem, reflectWord_length, reflectWord_getElem]
    rw [Fin.lt_def, Fin.val_rev, Fin.val_last]
    have h0 : 0 < (v[v.length - 1]'(Nat.sub_lt hpos zero_lt_one)).val := by
      simpa [List.getLast_eq_getElem] using hlast
    omega
  rw [← wordLe_reflectWord_iff (by simpa using hlen.symm), reflectWord_wordPred,
    wordSucc_le_iff_wordLt href_v (by simpa using hlen.symm) hlast_ref,
    wordLt_reflectWord_iff hlen.symm]

lemma prependWord_lexLe_of_wordLe {M : ℕ} {u v : List (Fin (M + 1))} (hlen : u.length = v.length)
    (huv : wordLe u v) {c d : ℕ → Fin (M + 1)} (hcd : toLex c ≤ toLex d) :
    toLex (prependWord u c) ≤ toLex (prependWord v d) := by
  rcases (wordLe_iff_eq_or_wordLt hlen).mp huv with rfl | hlt
  · rw [lexLe_iff_prefix]
    intro n hpre
    by_cases hn : n < u.length
    · simp [hn]
    · have hge : u.length ≤ n := Nat.le_of_not_lt hn
      simp only [prependWord_of_le _ _ hge]
      refine Pi.apply_le_of_toLex hcd fun j hj ↦ ?_
      have hj' := hpre (j + u.length) (by omega)
      simpa [Nat.le_add_left] using hj'
  · exact le_of_lt (prependWord_lexLt_of_wordLt hlen hlt c d)

end WordHelpers

/-! ### Thue–Morse Substitution and Limit Sequence -/

section GtmSeq

/-- Generalized Thue–Morse substitution map $g(c) := c^+ \overline{c^+}$ on finite words over
`{0, ..., M}`. -/
def gtmStep {M : ℕ} (c : List (Fin (M + 1))) : List (Fin (M + 1)) :=
  wordSucc c ++ reflectWord (wordSucc c)

/-- Definitional unfolding of `gtmStep`. -/
lemma gtmStep_def {M : ℕ} (c : List (Fin (M + 1))) :
    gtmStep c = wordSucc c ++ reflectWord (wordSucc c) := by rfl

@[simp, grind =] lemma gtmStep_length {M : ℕ} (c : List (Fin (M + 1))) :
    (gtmStep c).length = 2 * c.length := by
  simp [gtmStep, two_mul]

lemma gtmStep_ne_nil {M : ℕ} {c : List (Fin (M + 1))} (hc : c ≠ []) :
    gtmStep c ≠ [] := by
  intro h0
  have hlen : (gtmStep c).length = 0 := by rw [h0]; rfl
  rw [gtmStep_length] at hlen
  exact hc (List.length_eq_zero_iff.mp (by omega))

lemma gtmStep_getLast {M : ℕ} {c : List (Fin (M + 1))} (hc : c ≠ [])
    (hlast : c.getLast hc < Fin.last M) :
    (gtmStep c).getLast (gtmStep_ne_nil hc) < Fin.last M := by
  have hpos := List.length_pos_of_ne_nil hc
  have href_ne : reflectWord (wordSucc c) ≠ [] := by simpa using hc
  have hlast_ref : (gtmStep c).getLast (gtmStep_ne_nil hc) =
      (reflectWord (wordSucc c)).getLast href_ne := by
    simp only [gtmStep_def]
    exact List.getLast_append_of_ne_nil _ href_ne
  rw [hlast_ref, List.getLast_eq_getElem]
  simp only [reflectWord_length, wordSucc_length, reflectWord_getElem, wordSucc_getElem]
  have hnot : ¬ c.length - 1 + 1 < c.length := by omega
  have hlast' : c[c.length - 1]'(Nat.sub_lt hpos zero_lt_one) < Fin.last M := by
    simpa [List.getLast_eq_getElem] using hlast
  simp only [hnot, ↓reduceIte, hlast']
  rw [Fin.lt_def, Fin.val_rev, Fin.val_last]
  have h0 : 0 < (c[c.length - 1]'(Nat.sub_lt hpos zero_lt_one) + 1 : Fin (M + 1)).val := by
    rw [fin_val_add_one hlast']; omega
  omega

/-- $n$-fold iterate $g^n(t)$ of the generalized Thue–Morse substitution. -/
def gtmIter {M : ℕ} (t : List (Fin (M + 1))) : ℕ → List (Fin (M + 1))
  | 0 => t
  | n + 1 => gtmStep (gtmIter t n)

/-- Definitional unfolding of `gtmIter` at `0`. -/
@[simp] lemma gtmIter_zero {M : ℕ} (t : List (Fin (M + 1))) : gtmIter t 0 = t := by rfl

/-- Definitional unfolding of `gtmIter` at `n + 1`. -/
@[simp] lemma gtmIter_succ {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    gtmIter t (n + 1) = gtmStep (gtmIter t n) := by rfl

@[simp, grind =] lemma gtmIter_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (gtmIter t n).length = 2 ^ n * t.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [gtmIter_succ, ih, pow_succ'] ; ring

lemma gtmIter_ne_nil {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    gtmIter t n ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, gtmIter_length]
  exact Nat.mul_pos (pow_pos zero_lt_two n) (List.length_pos_of_ne_nil ht)

lemma gtmIter_getLast_lt {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) :
    (gtmIter t n).getLast (gtmIter_ne_nil ht n) < Fin.last M := by
  induction n with
  | zero => exact hlast
  | succ n ih => exact gtmStep_getLast (gtmIter_ne_nil ht n) ih

lemma gtmIter_take_wordSucc {M : ℕ} {t : List (Fin (M + 1))} (n : ℕ) :
    (gtmIter t (n + 1)).take (2 ^ n * t.length) = wordSucc (gtmIter t n) := by
  rw [gtmIter_succ, gtmStep_def]
  have hlen : (wordSucc (gtmIter t n)).length = 2 ^ n * t.length := by
    rw [wordSucc_length, gtmIter_length]
  rw [← hlen, List.take_left]

lemma wordSucc_gtmIter_take {M : ℕ} {t : List (Fin (M + 1))} (m n : ℕ) (hmn : m ≤ n) :
    (wordSucc (gtmIter t n)).take (2 ^ m * t.length) = wordSucc (gtmIter t m) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have hlen : (wordSucc (gtmIter t m)).length = 2 ^ m * t.length := by
      rw [wordSucc_length, gtmIter_length]
    rw [← hlen, List.take_of_length_le (le_refl _)]
  | succ k hk ih =>
    have hle_len : 2 ^ m * t.length ≤ 2 ^ k * t.length :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    have h_eq : (wordSucc (gtmIter t (k + 1))).take (2 ^ k * t.length) =
        wordSucc (gtmIter t k) := by
      have hlen_k : (gtmIter t k).length = 2 ^ k * t.length := gtmIter_length t k
      have hlen_k1 : (gtmIter t (k + 1)).length = 2 * (2 ^ k * t.length) := by
        rw [gtmIter_length, pow_succ']; ring
      have hlen_succ_k1 : (wordSucc (gtmIter t (k + 1))).length = 2 * (2 ^ k * t.length) := by
        rw [wordSucc_length, hlen_k1]
      have hmin : min (2 ^ k * t.length) (wordSucc (gtmIter t (k + 1))).length =
          2 ^ k * t.length := min_eq_left (by rw [hlen_succ_k1]; omega)
      refine List.ext_getElem (by rw [List.length_take, hmin, wordSucc_length, hlen_k])
        fun i hi _ ↦ ?_
      have hi_take : i < 2 ^ k * t.length := by rw [List.length_take, hmin] at hi; exact hi
      have hi1 : i < (wordSucc (gtmIter t (k + 1))).length := by rw [hlen_succ_k1]; omega
      have hi2 : i < (wordSucc (gtmIter t k)).length := by
        rw [wordSucc_length, hlen_k]; exact hi_take
      rw [List.getElem_take, wordSucc_getElem_of_lt _ (by rw [hlen_k1]; omega)]
      have htake_k := gtmIter_take_wordSucc (t := t) k
      have hget_take := congrArg (fun l ↦ l[i]?) htake_k
      rw [List.getElem?_take_of_lt hi_take] at hget_take
      have h1 : (gtmIter t (k + 1))[i]? =
          some ((gtmIter t (k + 1))[i]'(by rw [hlen_k1]; omega)) := by
        exact List.getElem?_eq_getElem _
      have h2 : (wordSucc (gtmIter t k))[i]? = some ((wordSucc (gtmIter t k))[i]'hi2) :=
        List.getElem?_eq_getElem _
      rw [h1, h2] at hget_take
      exact Option.some.inj hget_take
    rw [← ih, ← h_eq, List.take_take, min_eq_left hle_len]

/-- Elementary upper bound $i < 2^i \cdot p$ for $p \ge 1$. -/
private lemma lt_two_pow_mul {i p : ℕ} (hp : 0 < p) : i < 2 ^ i * p := by
  have hlt : i < 2 ^ i := Nat.lt_two_pow_self
  nlinarith

/-- Generalized Thue–Morse limit sequence $\Theta(t) := \lim_{n \to \infty} g^n(t)$ for a
nonempty word `t` over `{0, ..., M}`. -/
def gtmLimit {M : ℕ} (t : List (Fin (M + 1))) (i : ℕ) : Fin (M + 1) :=
  if ht : t = [] then 0 else
    let w := wordSucc (gtmIter t i)
    w[i]'(by
      rw [wordSucc_length, gtmIter_length]
      exact lt_two_pow_mul (List.length_pos_of_ne_nil ht))

lemma gtmLimit_def {M : ℕ} (t : List (Fin (M + 1))) :
    gtmLimit t = fun i ↦ if ht : t = [] then 0 else
      let w := wordSucc (gtmIter t i)
      w[i]'(by
        rw [wordSucc_length, gtmIter_length]
        exact lt_two_pow_mul (List.length_pos_of_ne_nil ht)) := by rfl

lemma gtmLimit_eq_wordSucc_gtmIter {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (n i : ℕ) (hi : i < 2 ^ n * t.length) :
    gtmLimit t i =
      (wordSucc (gtmIter t n))[i]'(by rw [wordSucc_length, gtmIter_length]; exact hi) := by
  dsimp only [gtmLimit]
  rw [dite_eq_right ht]
  rcases le_total i n with hin | hni
  · have hm_lt : i < (wordSucc (gtmIter t i)).length := by
      rw [wordSucc_length, gtmIter_length]
      exact lt_two_pow_mul (List.length_pos_of_ne_nil ht)
    have htake := wordSucc_gtmIter_take (t := t) i n hin
    have hget := congrArg (fun l ↦ l[i]?) htake
    rw [List.getElem?_take_of_lt (by simpa [wordSucc_length, gtmIter_length] using hm_lt)] at hget
    have h1 : (wordSucc (gtmIter t n))[i]? =
        some ((wordSucc (gtmIter t n))[i]'(by rw [wordSucc_length, gtmIter_length]; exact hi)) :=
      List.getElem?_eq_getElem _
    have h2 : (wordSucc (gtmIter t i))[i]? = some ((wordSucc (gtmIter t i))[i]'hm_lt) :=
      List.getElem?_eq_getElem _
    rw [h1, h2] at hget
    exact (Option.some.inj hget).symm
  · have htake := wordSucc_gtmIter_take (t := t) n i hni
    have hn_lt : i < (wordSucc (gtmIter t n)).length := by
      rw [wordSucc_length, gtmIter_length]; exact hi
    have h1 : (wordSucc (gtmIter t i))[i]? =
        some ((wordSucc (gtmIter t i))[i]'(by
          rw [wordSucc_length, gtmIter_length]
          exact lt_two_pow_mul (List.length_pos_of_ne_nil ht))) :=
      List.getElem?_eq_getElem _
    have h2 : (wordSucc (gtmIter t n))[i]? = some ((wordSucc (gtmIter t n))[i]'hn_lt) :=
      List.getElem?_eq_getElem _
    have hget := congrArg (fun l ↦ l[i]?) htake
    rw [List.getElem?_take_of_lt hi, h1, h2] at hget
    exact Option.some.inj hget

/-- The finite prefix of length `2 ^ n * t.length` of `gtmLimit t` equals
`wordSucc (gtmIter t n)`. -/
@[expose] def gtmPrefix {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) : List (Fin (M + 1)) :=
  wordSucc (gtmIter t n)

@[simp] lemma gtmPrefix_length {M : ℕ} (t : List (Fin (M + 1))) (n : ℕ) :
    (gtmPrefix t n).length = 2 ^ n * t.length := by
  simp [gtmPrefix]

@[simp] lemma gtmPrefix_zero {M : ℕ} (t : List (Fin (M + 1))) :
    gtmPrefix t 0 = wordSucc t := by simp [gtmPrefix]

lemma gtmPrefix_succ {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ [])
    (hlast : t.getLast ht < Fin.last M) (n : ℕ) :
    gtmPrefix t (n + 1) = gtmPrefix t n ++ wordSucc (reflectWord (gtmPrefix t n)) := by
  have hn_ne : gtmIter t n ≠ [] := gtmIter_ne_nil ht n
  have hn_last : (gtmIter t n).getLast hn_ne < Fin.last M := gtmIter_getLast_lt ht hlast n
  have hg_ne : gtmStep (gtmIter t n) ≠ [] := gtmStep_ne_nil hn_ne
  have hg_last : (gtmStep (gtmIter t n)).getLast hg_ne < Fin.last M := gtmStep_getLast hn_ne hn_last
  simp only [gtmPrefix, gtmIter_succ]
  rw [wordSucc_def (gtmStep (gtmIter t n)), dite_eq_right hg_ne]
  have href_ne : reflectWord (wordSucc (gtmIter t n)) ≠ [] := by simpa using hn_ne
  have hlast_eq : (gtmStep (gtmIter t n)).getLast hg_ne =
      (reflectWord (wordSucc (gtmIter t n))).getLast href_ne := by
    simp only [gtmStep_def]
    exact List.getLast_append_of_ne_nil _ href_ne
  have hdrop : (gtmStep (gtmIter t n)).dropLast =
      wordSucc (gtmIter t n) ++ (reflectWord (wordSucc (gtmIter t n))).dropLast := by
    simp only [gtmStep_def]
    exact List.dropLast_append_of_ne_nil href_ne
  rw [hdrop, List.append_assoc]
  simp only [hg_last, ↓reduceIte]
  congr 1
  rw [wordSucc_def (reflectWord (wordSucc (gtmIter t n))), dite_eq_right href_ne]
  have href_last : (reflectWord (wordSucc (gtmIter t n))).getLast href_ne < Fin.last M := by
    rw [← hlast_eq]; exact hg_last
  simp only [href_last, ↓reduceIte, hlast_eq]

lemma gtmLimit_eq_prependWord_gtmPrefix {M : ℕ} {t : List (Fin (M + 1))} (ht : t ≠ []) (n : ℕ) :
    gtmLimit t = prependWord (gtmPrefix t n) (shiftSeq^[2 ^ n * t.length] (gtmLimit t)) := by
  ext i
  by_cases hi : i < 2 ^ n * t.length
  · rw [prependWord_of_lt _ _ (by simpa using hi)]
    exact congrArg Fin.val (gtmLimit_eq_wordSucc_gtmIter ht n i hi)
  · have hge : (gtmPrefix t n).length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [prependWord_of_le _ _ hge, shiftSeq_iterate]
    have hidx : i - (gtmPrefix t n).length + 2 ^ n * t.length = i := by
      rw [gtmPrefix_length]; omega
    exact congrArg (fun j ↦ (gtmLimit t j).val) hidx.symm

end GtmSeq

/-! ### Admissible Blocks and Thue–Morse Shift Inequalities (`lem:univoque-gtm`) -/

section AdmissibleBlock

/-- A finite word `t` over `{0, ..., M}` is an admissible block if `t ≠ []`, `t.getLast < M`,
`\overline{t⁺} < t⁺`, and for every `1 ≤ i < t.length`,
`\overline{t[0..p-i)} ≤_lex t[i..p) <_lex t[0..p-i)`. -/
def IsAdmissibleBlock {M : ℕ} (t : List (Fin (M + 1))) : Prop :=
  ∃ ht : t ≠ [], t.getLast ht < Fin.last M ∧
    wordLt (reflectWord (wordSucc t)) (wordSucc t) ∧
    ∀ i : ℕ, 1 ≤ i → i < t.length →
      wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
        wordLt (t.drop i) (t.take (t.length - i))

/-- Definitional unfolding of `IsAdmissibleBlock`. -/
lemma isAdmissibleBlock_def {M : ℕ} (t : List (Fin (M + 1))) :
    IsAdmissibleBlock t ↔
      ∃ ht : t ≠ [], t.getLast ht < Fin.last M ∧
        wordLt (reflectWord (wordSucc t)) (wordSucc t) ∧
        ∀ i : ℕ, 1 ≤ i → i < t.length →
          wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
            wordLt (t.drop i) (t.take (t.length - i)) := Iff.rfl

@[grind =] lemma isAdmissibleBlock_iff {M : ℕ} {t : List (Fin (M + 1))} :
    IsAdmissibleBlock t ↔
      ∃ ht : t ≠ [], t.getLast ht < Fin.last M ∧
        wordLt (reflectWord (wordSucc t)) (wordSucc t) ∧
        ∀ i : ℕ, 1 ≤ i → i < t.length →
          wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
            wordLt (t.drop i) (t.take (t.length - i)) := Iff.rfl

lemma IsAdmissibleBlock.ne_nil {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) :
    t ≠ [] := ht.1

lemma IsAdmissibleBlock.length_pos {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) :
    0 < t.length := List.length_pos_of_ne_nil ht.1

lemma IsAdmissibleBlock.getLast_lt {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) :
    t.getLast ht.ne_nil < Fin.last M := ht.2.1

lemma IsAdmissibleBlock.reflect_wordSucc_lt {M : ℕ} {t : List (Fin (M + 1))}
    (ht : IsAdmissibleBlock t) : wordLt (reflectWord (wordSucc t)) (wordSucc t) := ht.2.2.1

lemma IsAdmissibleBlock.drop_ineq {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < t.length) :
    wordLe (reflectWord (t.take (t.length - i))) (t.drop i) ∧
      wordLt (t.drop i) (t.take (t.length - i)) := ht.2.2.2 i hi1 hi2

/-- For every $M \ge 1$, the length-1 block `t^{(0)} = [⌊M / 2⌋]` is an admissible block. -/
theorem isAdmissibleBlock_singleton_div_two {M : ℕ} (hM : 0 < M) :
    IsAdmissibleBlock [(⟨M / 2, by omega⟩ : Fin (M + 1))] := by
  refine ⟨by simp, ?_, ?_, fun i hi1 hi2 ↦ by simp at hi2; omega⟩
  · simp [Fin.lt_def, Fin.val_last]; omega
  · rw [wordLt_iff_of_length_eq (by simp)]
    refine ⟨0, by simp, fun j hj ↦ (Nat.not_lt_zero j hj).elim, ?_⟩
    have hk : M / 2 < M := by omega
    have hlt : Fin.mk (M / 2) (by omega) < Fin.last M := by simp [Fin.lt_def, hk]
    simp only [wordSucc_singleton, hlt, ↓reduceIte, reflectWord_cons,
      reflectWord_nil, List.getElem_cons_zero, Fin.lt_def, Fin.val_rev, fin_val_add_one hlt]
    omega

private lemma wordSucc_drop_eq_drop_wordSucc {M : ℕ} {w : List (Fin (M + 1))} {i : ℕ}
    (hi : i < w.length) :
    (wordSucc w).drop i = wordSucc (w.drop i) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hjw : i + j < w.length := by simp at hj; omega
  have hj_drop : j < (w.drop i).length := by simp; omega
  rw [List.getElem_drop, wordSucc_getElem, wordSucc_getElem]
  by_cases hlast : j + 1 < (w.drop i).length
  · have h1 : i + j + 1 < w.length := by simp at hlast; omega
    simp only [h1, ↓reduceIte, hlast, List.getElem_drop]
  · have h1 : ¬ (i + j + 1 < w.length) := by simp at hlast; omega
    simp only [h1, ↓reduceIte, hlast, List.getElem_drop]

private lemma gtmPrefix_ineq_zero {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {i : ℕ} (hi : i < t.length) :
    wordLt (reflectWord ((gtmPrefix t 0).take (t.length - i))) ((gtmPrefix t 0).drop i) ∧
      wordLe ((gtmPrefix t 0).drop i) ((gtmPrefix t 0).take (t.length - i)) := by
  have hlast := ht.getLast_lt
  rw [gtmPrefix_zero]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · simp only [Nat.sub_zero, List.drop_zero]
    rw [List.take_of_length_le (by simp)]
    exact ⟨ht.reflect_wordSucc_lt, wordLe_refl _⟩
  · have hdrop_ne : t.drop i ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    have hlen_eq : (t.drop i).length = (t.take (t.length - i)).length := by
      simp only [List.length_drop, List.length_take]
      omega
    have hdrop_last : (t.drop i).getLast hdrop_ne < Fin.last M := by
      rw [List.getLast_drop]
      exact hlast
    have htake_succ : (wordSucc t).take (t.length - i) = t.take (t.length - i) := by
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      have hj' : j < t.length - i := by simp only [List.length_take, wordSucc_length] at hj; omega
      rw [List.getElem_take, List.getElem_take, wordSucc_getElem_of_lt _ (by omega)]
    rw [htake_succ, wordSucc_drop_eq_drop_wordSucc hi]
    obtain ⟨h1, h2⟩ := ht.drop_ineq hi_pos hi
    constructor
    · exact wordLt_of_wordLe_of_wordLt h1 (wordLt_wordSucc hdrop_ne hdrop_last)
    · exact (wordSucc_le_iff_wordLt hdrop_ne hlen_eq hdrop_last).mpr h2

private lemma list_take_append_of_le {α : Type*} (u v : List α) {k : ℕ} (hk : k ≤ u.length) :
    (u ++ v).take k = u.take k := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  have hj' : j < u.length := by simp at hj; omega
  rw [List.getElem_take, List.getElem_take, List.getElem_append_left hj']

private lemma list_take_append_of_ge {α : Type*} (u v : List α) {k : ℕ} (hk : u.length ≤ k) :
    (u ++ v).take k = u ++ v.take (k - u.length) := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  by_cases hju : j < u.length
  · rw [List.getElem_take, List.getElem_append_left hju, List.getElem_append_left hju]
  · have hge : u.length ≤ j := Nat.le_of_not_lt hju
    rw [List.getElem_take, List.getElem_append_right hge, List.getElem_append_right hge,
      List.getElem_take]

private lemma list_drop_append_of_le {α : Type*} (u v : List α) {k : ℕ} (hk : k ≤ u.length) :
    (u ++ v).drop k = u.drop k ++ v := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  by_cases hju : j < u.length - k
  · have hku : k + j < u.length := by omega
    rw [List.getElem_drop, List.getElem_append_left hku,
      List.getElem_append_left (by simp only [List.length_drop]; exact hju), List.getElem_drop]
  · have hge : u.length - k ≤ j := Nat.le_of_not_lt hju
    have hku : u.length ≤ k + j := by omega
    rw [List.getElem_drop, List.getElem_append_right hku,
      List.getElem_append_right (by simpa only [List.length_drop] using hge)]
    congr 1; simp only [List.length_drop]; omega

private lemma list_drop_append_of_ge {α : Type*} (u v : List α) {k : ℕ} (hk : u.length ≤ k) :
    (u ++ v).drop k = v.drop (k - u.length) := by
  refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
  have hku : u.length ≤ k + j := by omega
  rw [List.getElem_drop, List.getElem_append_right hku, List.getElem_drop]
  congr 1; omega

private lemma take_reflectWord_wordSucc_of_lt {M : ℕ} (w : List (Fin (M + 1))) {k : ℕ}
    (hk : k < w.length) :
    (wordSucc (reflectWord w)).take k = (reflectWord w).take k := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  have hj_lt : j < k := by
    have h1 : (wordSucc (reflectWord w)).length = w.length := by simp
    simpa [List.length_take, h1, hk.le] using hj
  rw [List.getElem_take, List.getElem_take, wordSucc_getElem_of_lt _ (by simp; omega)]

private lemma list_take_reflectWord_comm {M : ℕ} (w : List (Fin (M + 1))) (k : ℕ) :
    (reflectWord w).take k = reflectWord (w.take k) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.getElem_take, reflectWord_getElem]

private lemma list_drop_reflectWord_comm {M : ℕ} (w : List (Fin (M + 1))) (k : ℕ) :
    (reflectWord w).drop k = reflectWord (w.drop k) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.getElem_drop, reflectWord_getElem]

private lemma gtmPrefix_ineq_step {M : ℕ} {ω : List (Fin (M + 1))} {N : ℕ}
    (hω_len : ω.length = N) (hN_pos : 0 < N)
    (hrefω_ne : reflectWord ω ≠ [])
    (href_last : (reflectWord ω).getLast hrefω_ne < Fin.last M)
    (hih : ∀ i : ℕ, i < N →
      wordLt (reflectWord (ω.take (N - i))) (ω.drop i) ∧
        wordLe (ω.drop i) (ω.take (N - i))) :
    ∀ i : ℕ, i < N + N →
      wordLt (reflectWord ((ω ++ wordSucc (reflectWord ω)).take (N + N - i)))
        ((ω ++ wordSucc (reflectWord ω)).drop i) ∧
      wordLe ((ω ++ wordSucc (reflectWord ω)).drop i)
        ((ω ++ wordSucc (reflectWord ω)).take (N + N - i)) := by
  have h0_lt := (hih 0 hN_pos).1
  simp only [Nat.sub_zero, List.drop_zero] at h0_lt
  rw [List.take_of_length_le (le_of_eq hω_len)] at h0_lt
  have hω_ne : ω ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hω_last_pos : 0 < ω.getLast hω_ne := by
    have href' := href_last
    rw [List.getLast_eq_getElem] at href' ⊢
    simp only [reflectWord_length, reflectWord_getElem] at href'
    rw [Fin.lt_def, Fin.val_rev, Fin.val_last] at href'
    rw [Fin.lt_def, Fin.val_zero]
    have hlt_M := (ω[ω.length - 1]'(Nat.sub_lt (by omega) zero_lt_one)).isLt
    omega
  intro i hi
  rcases lt_trichotomy i N with hi_lt | hi_eq | hi_gt
  · have htake_eq : (ω ++ wordSucc (reflectWord ω)).take (N + N - i) =
        ω ++ (wordSucc (reflectWord ω)).take (N - i) := by
      rw [list_take_append_of_ge _ _ (by rw [hω_len]; omega), hω_len,
        show N + N - i - N = N - i by omega]
    have hdrop_eq : (ω ++ wordSucc (reflectWord ω)).drop i =
        ω.drop i ++ wordSucc (reflectWord ω) :=
      list_drop_append_of_le _ _ (by rw [hω_len]; omega)
    rw [htake_eq, hdrop_eq, reflectWord_append]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · simp only [Nat.sub_zero, List.drop_zero]
      rw [List.take_of_length_le (by simp [hω_len])]
      exact ⟨wordLt_append_left (by simp [hω_len]) h0_lt, wordLe_refl _⟩
    · obtain ⟨hih1, hih2⟩ := hih i hi_lt
      have htake_eq2 : (wordSucc (reflectWord ω)).take (N - i) =
          (reflectWord ω).take (N - i) :=
        take_reflectWord_wordSucc_of_lt ω (by rw [hω_len]; omega)
      rw [htake_eq2]
      have hsplit_ref : reflectWord ω =
          reflectWord (ω.take (N - i)) ++ reflectWord (ω.drop (N - i)) := by
        rw [← reflectWord_append, List.take_append_drop]
      have hleft : wordLt (reflectWord ω ++ reflectWord ((reflectWord ω).take (N - i)))
          (ω.drop i ++ wordSucc (reflectWord ω)) := by
        rw [hsplit_ref, List.append_assoc]
        exact wordLt_append_left (by simp [hω_len]) hih1
      have hright : wordLe (ω.drop i ++ wordSucc (reflectWord ω))
          (ω ++ (reflectWord ω).take (N - i)) := by
        rcases (wordLe_iff_eq_or_wordLt (by simp [hω_len])).mp hih2 with heq | hlt
        · have hsplit_w : ω = ω.take (N - i) ++ ω.drop (N - i) := (List.take_append_drop _ _).symm
          conv_rhs => rw [hsplit_w, ← heq, List.append_assoc]
          refine wordLe_append_right (by simp [hω_len]) ?_
          have hih_rev := (hih (N - i) (by omega)).1
          rw [show N - (N - i) = i by omega] at hih_rev
          have hsucc_lt : wordLt ((wordSucc (reflectWord ω)).take i) (ω.drop (N - i)) := by
            have h1 : (wordSucc (reflectWord ω)).take i = (reflectWord ω).take i :=
              take_reflectWord_wordSucc_of_lt ω (by rw [hω_len]; exact hi_lt)
            rwa [h1, list_take_reflectWord_comm]
          have hlen_dn : ((wordSucc (reflectWord ω)).take i).length = (ω.drop (N - i)).length := by
            simp [hω_len]; omega
          have hfull_eq : wordSucc (reflectWord ω) =
              (wordSucc (reflectWord ω)).take i ++ (wordSucc (reflectWord ω)).drop i :=
            (List.take_append_drop _ _).symm
          rw [hfull_eq]
          exact wordLe_of_wordLt (wordLt_append_left hlen_dn hsucc_lt)
        · have hlen_pre : (ω.drop i).length = (ω.take (N - i)).length := by simp [hω_len]
          have hsplit_w : ω = ω.take (N - i) ++ ω.drop (N - i) := (List.take_append_drop _ _).symm
          conv_rhs => rw [hsplit_w, List.append_assoc]
          exact wordLe_of_wordLt (wordLt_append_left hlen_pre hlt)
      exact ⟨hleft, hright⟩
  · rw [hi_eq]
    have htake_eq : (ω ++ wordSucc (reflectWord ω)).take (N + N - N) = ω := by
      rw [Nat.add_sub_cancel, ← hω_len, List.take_left]
    have hdrop_eq : (ω ++ wordSucc (reflectWord ω)).drop N = wordSucc (reflectWord ω) := by
      rw [← hω_len, List.drop_left]
    rw [htake_eq, hdrop_eq]
    constructor
    · exact wordLt_wordSucc hrefω_ne href_last
    · exact (wordSucc_le_iff_wordLt hrefω_ne (by simp) href_last).mpr
        (by rwa [← wordLt_reflectWord_iff (by simp), reflectWord_reflectWord])
  · set j := i - N
    have hj_pos : 0 < j := by omega
    have hj_lt : j < N := by omega
    obtain ⟨hih1, hih2⟩ := hih j hj_lt
    have htake_eq : (ω ++ wordSucc (reflectWord ω)).take (N + N - i) = ω.take (N - j) := by
      rw [list_take_append_of_le _ _ (by rw [hω_len]; omega)]
      congr 1; omega
    have hdrop_eq : (ω ++ wordSucc (reflectWord ω)).drop i =
        (wordSucc (reflectWord ω)).drop j := by
      rw [list_drop_append_of_ge _ _ (by rw [hω_len]; omega), hω_len]
    rw [htake_eq, hdrop_eq,
      wordSucc_drop_eq_drop_wordSucc (by rw [reflectWord_length, hω_len]; exact hj_lt),
      list_drop_reflectWord_comm]
    have hdrop_ne : ω.drop j ≠ [] := List.ne_nil_of_length_pos (by simp [hω_len]; omega)
    have hdrop_ref_ne : reflectWord (ω.drop j) ≠ [] := by simpa using hdrop_ne
    have hdrop_ref_last : (reflectWord (ω.drop j)).getLast hdrop_ref_ne < Fin.last M := by
      have heq_last : (reflectWord (ω.drop j)).getLast hdrop_ref_ne =
          (reflectWord ω).getLast hrefω_ne := by
        simp only [← list_drop_reflectWord_comm]
        exact List.getLast_drop _
      rwa [heq_last]
    have hlen_eq : (reflectWord (ω.drop j)).length = (ω.take (N - j)).length := by
      simp [hω_len]
    constructor
    · have hdrop_last_pos : 0 < (ω.drop j).getLast hdrop_ne := by rwa [List.getLast_drop]
      have hpred : wordLt (wordPred (ω.drop j)) (ω.drop j) :=
        wordPred_wordLt hdrop_ne hdrop_last_pos
      have hlt_take : wordLt (wordPred (ω.drop j)) (ω.take (N - j)) :=
        wordLt_of_wordLt_of_wordLe hpred hih2
      rw [← wordLt_reflectWord_iff (by simp [hω_len]), reflectWord_wordPred] at hlt_take
      exact hlt_take
    · refine (wordSucc_le_iff_wordLt hdrop_ref_ne hlen_eq hdrop_ref_last).mpr ?_
      rw [← reflectWord_reflectWord (ω.take (N - j)),
        wordLt_reflectWord_iff (by simp [hω_len])]
      exact hih1

/-- Prefix shift inequalities for generalized Thue–Morse sequences:
for all $n \ge 0$ and $0 \le i < 2^n p$, the shifted prefix $\theta_i \cdots \theta_{2^n p - 1}$
strictly dominates $\overline{\theta_0 \cdots \theta_{2^n p - i - 1}}$ and is bounded above
by $\theta_0 \cdots \theta_{2^n p - i - 1}$. -/
theorem gtmPrefix_ineq {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) (n : ℕ) :
    ∀ i : ℕ, i < 2 ^ n * t.length →
      wordLt (reflectWord ((gtmPrefix t n).take (2 ^ n * t.length - i)))
        ((gtmPrefix t n).drop i) ∧
      wordLe ((gtmPrefix t n).drop i)
        ((gtmPrefix t n).take (2 ^ n * t.length - i)) := by
  induction n with
  | zero =>
    simpa only [pow_zero, one_mul] using fun i hi ↦ gtmPrefix_ineq_zero ht hi
  | succ n ih =>
    have hp := ht.length_pos
    have hlast := ht.getLast_lt
    set N := 2 ^ n * t.length
    have hN_pos : 0 < N := Nat.mul_pos (pow_pos zero_lt_two n) hp
    set ω := gtmPrefix t n
    have hω_len : ω.length = N := gtmPrefix_length t n
    have hω_ne : ω ≠ [] := by rw [← List.length_pos_iff_ne_nil, hω_len]; exact hN_pos
    have hrefω_ne : reflectWord ω ≠ [] := by simpa using hω_ne
    have hω_last : (reflectWord ω).getLast hrefω_ne < Fin.last M := by
      have hn_ne : gtmIter t n ≠ [] := gtmIter_ne_nil ht.ne_nil n
      have hn_last : (gtmIter t n).getLast hn_ne < Fin.last M :=
        gtmIter_getLast_lt ht.ne_nil hlast n
      rw [List.getLast_eq_getElem]
      simp only [reflectWord_length, ω, gtmPrefix, wordSucc_length, reflectWord_getElem,
        wordSucc_getElem]
      have hpos_g := List.length_pos_of_ne_nil hn_ne
      have hnot : ¬ (gtmIter t n).length - 1 + 1 < (gtmIter t n).length := by omega
      have hlast' : (gtmIter t n)[(gtmIter t n).length - 1]'(Nat.sub_lt hpos_g zero_lt_one) <
          Fin.last M := by simpa [List.getLast_eq_getElem] using hn_last
      simp only [hnot, ↓reduceIte, hlast']
      rw [Fin.lt_def, Fin.val_rev, Fin.val_last, fin_val_add_one hlast']
      omega
    have h2N : 2 ^ (n + 1) * t.length = N + N := by rw [pow_succ']; ring
    rw [gtmPrefix_succ ht.ne_nil hlast n, h2N]
    exact gtmPrefix_ineq_step hω_len hN_pos hrefω_ne hω_last ih

/-- Exact finite-slice formulation of `gtmPrefix_ineq` in terms of `gtmLimit t`. -/
theorem gtmLimit_prefix_ineq {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    (n i : ℕ) (hi : i < 2 ^ n * t.length) :
    wordLt (reflectWord (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t j))
        (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t (i + j)) ∧
      wordLe (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t (i + j))
        (List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t j) := by
  have htake : (gtmPrefix t n).take (2 ^ n * t.length - i) =
      List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t j := by
    refine List.ext_getElem (by simp [gtmPrefix_length]) fun j hj _ ↦ ?_
    have hj' : j < 2 ^ n * t.length - i := by simpa [gtmPrefix_length] using hj
    rw [List.getElem_take, List.getElem_ofFn]
    exact (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n j (by omega)).symm
  have hdrop : (gtmPrefix t n).drop i =
      List.ofFn fun j : Fin (2 ^ n * t.length - i) ↦ gtmLimit t (i + j) := by
    refine List.ext_getElem (by simp [gtmPrefix_length]) fun j hj _ ↦ ?_
    have hj' : j < 2 ^ n * t.length - i := by simpa [gtmPrefix_length] using hj
    rw [List.getElem_drop, List.getElem_ofFn]
    exact (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n (i + j) (by omega)).symm
  rw [← htake, ← hdrop]
  exact gtmPrefix_ineq ht n i hi

/-- For every `i : ℕ`, the `i`-th shift of `gtmLimit t` strictly dominates `reflectSeq (gtmLimit t)`
in lexicographic order. -/
theorem reflectSeq_lt_gtmLimit_shift {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    (i : ℕ) :
    toLex (reflectSeq (gtmLimit t)) < toLex (shiftSeq^[i] (gtmLimit t)) := by
  have hp := ht.length_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, i < 2 ^ n * t.length := by
    refine ⟨i + 1, ?_⟩
    have hpow : i < 2 ^ (i + 1) := lt_trans (Nat.lt_succ_self i) Nat.lt_two_pow_self
    nlinarith
  set N := 2 ^ n * t.length
  have h_ineq := (gtmPrefix_ineq ht n i hn).1
  have hlen_i : (reflectWord ((gtmPrefix t n).take (N - i))).length =
      ((gtmPrefix t n).drop i).length := by
    simp [gtmPrefix_length]; omega
  obtain ⟨k, hk, hpre, hlt⟩ := (wordLt_iff_of_length_eq hlen_i).mp h_ineq
  have hk' : k < N - i := by
    have hk0 := hk
    rw [reflectWord_length, List.length_take, gtmPrefix_length] at hk0
    omega
  refine ⟨k, fun j hj ↦ ?_, ?_⟩
  · have hjk : j < N - i := hj.trans hk'
    have hj' := hpre j hj
    simp only [reflectWord_getElem, List.getElem_take, List.getElem_drop] at hj'
    dsimp only [Pi.toLex_apply]
    rw [reflectSeq_apply, shiftSeq_iterate,
      gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n j (by omega),
      gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n (j + i) (by omega)]
    simpa only [gtmPrefix, Nat.add_comm j i] using hj'
  · dsimp only [Pi.toLex_apply]
    rw [reflectSeq_apply, shiftSeq_iterate,
      gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n k (by omega),
      gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n (k + i) (by omega)]
    simpa only [reflectWord_getElem, List.getElem_take, List.getElem_drop, gtmPrefix,
      Nat.add_comm k i] using hlt

/-- Every positive shift (`1 ≤ i`) of `gtmLimit t` is strictly smaller than `gtmLimit t`
in lexicographic order. -/
theorem gtmLimit_shift_lt {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    {i : ℕ} (hi : 1 ≤ i) :
    toLex (shiftSeq^[i] (gtmLimit t)) < toLex (gtmLimit t) := by
  have hp := ht.length_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 2 * i < 2 ^ n * t.length := by
    refine ⟨2 * i + 1, ?_⟩
    have hpow : 2 * i < 2 ^ (2 * i + 1) := lt_trans (by omega) Nat.lt_two_pow_self
    nlinarith
  set N := 2 ^ n * t.length
  have hi_N : i < N := by omega
  have h_ineq := (gtmPrefix_ineq ht n i hi_N).2
  set u := (gtmPrefix t n).drop i
  set v := (gtmPrefix t n).take (N - i)
  have hu_len : u.length = N - i := by simp [u, gtmPrefix_length, N]
  have hv_len : v.length = N - i := by simp [v, gtmPrefix_length]; omega
  have hpref1 : gtmPrefix t (n + 1) =
      gtmPrefix t n ++ wordSucc (reflectWord (gtmPrefix t n)) :=
    gtmPrefix_succ ht.ne_nil ht.getLast_lt n
  have hlen_n : (gtmPrefix t n).length = N := gtmPrefix_length t n
  have h2N : 2 ^ (n + 1) * t.length = N + N := by rw [pow_succ']; ring
  rcases (wordLe_iff_eq_or_wordLt (hu_len.trans hv_len.symm)).mp h_ineq with heq | hlt
  · have h_ref := (gtmPrefix_ineq ht n (N - i) (by omega)).1
    have htake_i : (gtmPrefix t n).take (N - (N - i)) = (gtmPrefix t n).take i := by
      congr 1; omega
    rw [htake_i] at h_ref
    have hlen_i : (reflectWord ((gtmPrefix t n).take i)).length =
        ((gtmPrefix t n).drop (N - i)).length := by
      simp [gtmPrefix_length]; omega
    obtain ⟨k, hk, hpre, hlt_k⟩ := (wordLt_iff_of_length_eq hlen_i).mp h_ref
    have hk_i : k < i := by
      have hk' := hk
      rw [reflectWord_length, List.length_take, hlen_n, min_eq_left hi_N.le] at hk'
      exact hk'
    refine ⟨N - i + k, fun j hj ↦ ?_, ?_⟩
    · dsimp only [Pi.toLex_apply]
      rw [shiftSeq_iterate]
      by_cases hj1 : j < N - i
      · have hget_opt := congrArg (fun l ↦ l[j]?) heq
        rw [List.getElem?_eq_getElem (by rw [hu_len]; exact hj1),
          List.getElem?_eq_getElem (by rw [hv_len]; exact hj1)] at hget_opt
        have hget' := Option.some.inj hget_opt
        simp only [u, v, List.getElem_drop, List.getElem_take] at hget'
        rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n (j + i) (by omega),
          gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n j (by omega)]
        simpa only [gtmPrefix, Nat.add_comm j i] using hget'
      · have hge : N - i ≤ j := Nat.le_of_not_lt hj1
        set m := j - (N - i)
        have hm_k : m < k := by omega
        have hm_i : m < i := hm_k.trans hk_i
        have hm' := hpre m hm_k
        simp only [reflectWord_getElem, List.getElem_take, List.getElem_drop] at hm'
        have hjm1 : j + i = N + m := by omega
        have hN_lt : N + m < 2 ^ (n + 1) * t.length := by rw [h2N]; omega
        have hj_lt : j < 2 ^ (n + 1) * t.length := by rw [h2N]; omega
        rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) (j + i) (by rw [hjm1]; exact hN_lt),
          gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) j hj_lt]
        have hlhs : (wordSucc (gtmIter t (n + 1)))[j + i]'(by
              rw [wordSucc_length, gtmIter_length, h2N]; omega) =
            Fin.rev ((gtmPrefix t n)[m]'(by rw [hlen_n]; omega)) := by
          have h1 : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
          simp_rw [h1, hpref1]
          rw [List.getElem_append_right (by rw [hlen_n]; omega)]
          have hsub : j + i - (gtmPrefix t n).length = m := by rw [hlen_n]; omega
          simp only [hsub]
          rw [wordSucc_getElem_of_lt _ (by simp [hlen_n]; omega), reflectWord_getElem]
        have hrhs : (wordSucc (gtmIter t (n + 1)))[j]'(by
              rw [wordSucc_length, gtmIter_length, h2N]; omega) =
            (gtmPrefix t n)[N - i + m]'(by rw [hlen_n]; omega) := by
          have h1 : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
          simp_rw [h1, hpref1]
          rw [List.getElem_append_left (by rw [hlen_n]; omega)]
          congr 1; omega
        rw [hlhs, hrhs]
        exact hm'
    · dsimp only [Pi.toLex_apply]
      rw [shiftSeq_iterate]
      have hN_lt : N + k < 2 ^ (n + 1) * t.length := by rw [h2N]; omega
      have hj_lt : N - i + k < 2 ^ (n + 1) * t.length := by rw [h2N]; omega
      rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) (N - i + k + i)
          (by rw [show N - i + k + i = N + k by omega]; exact hN_lt),
        gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) (N - i + k) hj_lt]
      have hlhs : (wordSucc (gtmIter t (n + 1)))[N - i + k + i]'(by
            rw [wordSucc_length, gtmIter_length, h2N]; omega) =
          Fin.rev ((gtmPrefix t n)[k]'(by rw [hlen_n]; omega)) := by
        have h1 : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
        simp_rw [h1, hpref1]
        rw [List.getElem_append_right (by rw [hlen_n]; omega)]
        have hsub : N - i + k + i - (gtmPrefix t n).length = k := by rw [hlen_n]; omega
        simp only [hsub]
        rw [wordSucc_getElem_of_lt _ (by simp [hlen_n]; omega), reflectWord_getElem]
      have hrhs : (wordSucc (gtmIter t (n + 1)))[N - i + k]'(by
            rw [wordSucc_length, gtmIter_length, h2N]; omega) =
          (gtmPrefix t n)[N - i + k]'(by rw [hlen_n]; omega) := by
        have h1 : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
        simp_rw [h1, hpref1]
        rw [List.getElem_append_left (by rw [hlen_n]; omega)]
      rw [hlhs, hrhs]
      simpa [reflectWord_getElem, List.getElem_take, List.getElem_drop] using hlt_k
  · have hu_lt : toLex (prependWord u (shiftSeq^[N] (gtmLimit t))) <
        toLex (prependWord v (shiftSeq^[N - i] (gtmLimit t))) :=
      prependWord_lexLt_of_wordLt (hu_len.trans hv_len.symm) hlt _ _
    have hlhs_seq : prependWord u (shiftSeq^[N] (gtmLimit t)) = shiftSeq^[i] (gtmLimit t) := by
      ext j
      by_cases hj : j < N - i
      · rw [prependWord_of_lt _ _ (by rw [hu_len]; exact hj), shiftSeq_iterate]
        have heq_j : u[j]'(by rw [hu_len]; exact hj) = gtmLimit t (j + i) := by
          simp only [u, List.getElem_drop, gtmPrefix]
          rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n (j + i) (by omega)]
          simp only [Nat.add_comm i j]
        exact congrArg Fin.val heq_j
      · have hge : u.length ≤ j := by rw [hu_len]; exact Nat.le_of_not_lt hj
        rw [prependWord_of_le _ _ hge, shiftSeq_iterate, shiftSeq_iterate, hu_len]
        exact congrArg (fun k ↦ (gtmLimit t k).val) (by omega)
    have hrhs_seq : prependWord v (shiftSeq^[N - i] (gtmLimit t)) = gtmLimit t := by
      ext j
      by_cases hj : j < N - i
      · rw [prependWord_of_lt _ _ (by rw [hv_len]; exact hj)]
        have heq_j : v[j]'(by rw [hv_len]; exact hj) = gtmLimit t j := by
          simp only [v, List.getElem_take, gtmPrefix]
          exact (gtmLimit_eq_wordSucc_gtmIter ht.ne_nil n j (by omega)).symm
        exact congrArg Fin.val heq_j
      · have hge : v.length ≤ j := by rw [hv_len]; exact Nat.le_of_not_lt hj
        rw [prependWord_of_le _ _ hge, shiftSeq_iterate, hv_len]
        exact congrArg (fun k ↦ (gtmLimit t k).val) (by omega)
    rwa [hlhs_seq, hrhs_seq] at hu_lt

lemma isInfiniteSeq_gtmLimit {M : ℕ} {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t) :
    IsInfiniteSeq (gtmLimit t) := by
  have hp := ht.length_pos
  have h0 : 0 < gtmLimit t 0 := by
    have hlt := (gtmPrefix_ineq ht 0 0 (by simpa using hp)).1
    obtain ⟨k, hk, hpre, hlt_k⟩ := (wordLt_iff_of_length_eq (by simp)).mp hlt
    have h0_le : Fin.rev (gtmLimit t 0) < gtmLimit t 0 ∨
        Fin.rev (gtmLimit t 0) = gtmLimit t 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · left
        have := hlt_k
        simp only [Nat.sub_zero, List.drop_zero, pow_zero, one_mul, reflectWord_getElem,
          List.getElem_take] at this
        rwa [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 0 0 (by simpa using hp)]
      · right
        have hpre0 := hpre 0 hk_pos
        simp only [Nat.sub_zero, List.drop_zero, pow_zero, one_mul, reflectWord_getElem,
          List.getElem_take] at hpre0
        rwa [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 0 0 (by simpa using hp)]
    have hM_pos : 0 < M := by
      have hlast := ht.getLast_lt
      rw [List.getLast_eq_getElem] at hlast
      have h1 : (t[t.length - 1]'(Nat.sub_lt hp zero_lt_one)).val < M := hlast
      omega
    rcases h0_le with hlt' | heq'
    · rw [Fin.lt_def, Fin.val_rev] at hlt'
      rw [Fin.lt_def, Fin.val_zero]; omega
    · have := congrArg Fin.val heq'
      rw [Fin.val_rev] at this
      rw [Fin.lt_def, Fin.val_zero]; omega
  rw [isInfiniteSeq_iff]; right
  intro N
  set n := N + 1
  have hn_pos : N < 2 ^ n * t.length := by
    have hpow : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) Nat.lt_two_pow_self
    nlinarith
  set L := 2 ^ n * t.length
  have h2L : 2 ^ (n + 1) * t.length = 2 * L := by rw [pow_succ']; ring
  have hL_pos : 0 < L := by omega
  have hpref1 : gtmPrefix t (n + 1) = gtmPrefix t n ++ wordSucc (reflectWord (gtmPrefix t n)) :=
    gtmPrefix_succ ht.ne_nil ht.getLast_lt n
  have hlen_n : (gtmPrefix t n).length = L := gtmPrefix_length t n
  have hn_ne : gtmIter t n ≠ [] := gtmIter_ne_nil ht.ne_nil n
  have hn_last : (gtmIter t n).getLast hn_ne < Fin.last M :=
    gtmIter_getLast_lt ht.ne_nil ht.getLast_lt n
  have href_last : (reflectWord (gtmPrefix t n)).getLast (by
      rw [← List.length_pos_iff_ne_nil, reflectWord_length, hlen_n]; exact hL_pos) <
      Fin.last M := by
    rw [List.getLast_eq_getElem]
    simp only [reflectWord_length, gtmPrefix, wordSucc_length,
      reflectWord_getElem, wordSucc_getElem]
    have hpos_g := List.length_pos_of_ne_nil hn_ne
    have hnot : ¬ (gtmIter t n).length - 1 + 1 < (gtmIter t n).length := by omega
    have hlast' : (gtmIter t n)[(gtmIter t n).length - 1]'(Nat.sub_lt hpos_g zero_lt_one) <
        Fin.last M := by simpa [List.getLast_eq_getElem] using hn_last
    simp only [hnot, ↓reduceIte, hlast']
    rw [Fin.lt_def, Fin.val_rev, Fin.val_last, fin_val_add_one hlast']
    omega
  refine ⟨2 * L - 1, by omega, ?_⟩
  rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil (n + 1) (2 * L - 1) (by rw [h2L]; omega)]
  have hval : (wordSucc (gtmIter t (n + 1)))[2 * L - 1]'(by
        rw [wordSucc_length, gtmIter_length, h2L]; omega) =
      (reflectWord (gtmPrefix t n))[L - 1]'(by rw [reflectWord_length, hlen_n]; omega) + 1 := by
    have h1 : wordSucc (gtmIter t (n + 1)) = gtmPrefix t (n + 1) := rfl
    simp_rw [h1, hpref1]
    rw [List.getElem_append_right (by rw [hlen_n]; omega)]
    have hsub : 2 * L - 1 - (gtmPrefix t n).length = L - 1 := by rw [hlen_n]; omega
    simp only [hsub, wordSucc_getElem]
    have hnot : ¬ L - 1 + 1 < (reflectWord (gtmPrefix t n)).length := by
      rw [reflectWord_length, hlen_n]; omega
    have href' : (reflectWord (gtmPrefix t n))[L - 1]'(by rw [reflectWord_length, hlen_n]; omega) <
        Fin.last M := by
      simpa [List.getLast_eq_getElem, reflectWord_length, hlen_n] using href_last
    simp only [hnot, ↓reduceIte, href']
  rw [hval]
  have href' : (reflectWord (gtmPrefix t n))[L - 1]'(by rw [reflectWord_length, hlen_n]; omega) <
      Fin.last M := by
    simpa [List.getLast_eq_getElem, reflectWord_length, hlen_n] using href_last
  intro h0_eq
  have h1 := congrArg Fin.val h0_eq
  rw [fin_val_add_one href', Fin.val_zero] at h1
  omega

/-- For every `0 < M` and admissible block `t` with `(gtmLimit t 0).rev < gtmLimit t 0`, there
exists a unique univoque base `q_0^* ∈ univoqueBases M` satisfying
`quasiGreedyExp M q_0^* = gtmLimit t`. -/
theorem exists_mem_univoqueBases_quasiGreedyExp_eq_gtmLimit {M : ℕ} (hM : 0 < M)
    {t : List (Fin (M + 1))} (ht : IsAdmissibleBlock t)
    (h0 : Fin.rev (gtmLimit t 0) < gtmLimit t 0) :
    ∃! q : ℝ, q ∈ univoqueBases M ∧ quasiGreedyExp M q = gtmLimit t := by
  have hinf := isInfiniteSeq_gtmLimit ht
  have hqg : IsQuasiGreedySeq (gtmLimit t) :=
    isQuasiGreedySeq_iff.mpr
      ⟨hinf, fun n _ ↦ le_of_lt (gtmLimit_shift_lt ht (Nat.succ_pos n))⟩
  have hmem_qg : toLex (gtmLimit t) ∈ {α : Lex (ℕ → Fin (M + 1)) | IsQuasiGreedySeq (ofLex α)} :=
    hqg
  have hbij := bijOn_quasiGreedyExp hM
  obtain ⟨q, hq_Icc, hq_eq_lex⟩ := hbij.2.2 hmem_qg
  have hq_eq : quasiGreedyExp M q = gtmLimit t := by
    ext i
    exact congrArg (fun x ↦ (ofLex x i).val) hq_eq_lex
  have hq1 : 1 < q := by
    rcases eq_or_lt_of_le (Set.mem_Icc.mp hq_Icc).1 with rfl | hlt
    · exfalso
      rw [quasiGreedyExp_one] at hq_eq
      have h0_pos : 0 < gtmLimit t 0 := by
        rw [Fin.lt_def, Fin.val_rev] at h0
        rw [Fin.lt_def, Fin.val_zero]; omega
      have hz := congrFun hq_eq 0
      simp only [Pi.zero_apply] at hz
      rw [← hz] at h0_pos
      exact lt_irrefl 0 h0_pos
    · exact hlt
  have hqM : q < (M : ℝ) + 1 := by
    rcases eq_or_lt_of_le (Set.mem_Icc.mp hq_Icc).2 with rfl | hlt
    · exfalso
      rw [quasiGreedyExp_add_one hM] at hq_eq
      have hidx_lt : 2 * t.length < 2 ^ 2 * t.length := by have := ht.length_pos; omega
      have hpref2 := gtmPrefix_succ ht.ne_nil ht.getLast_lt 1
      have hlen1 : (gtmPrefix t 1).length = 2 * t.length := by simp [gtmPrefix_length]
      have hlen1_ge2 : 2 ≤ (reflectWord (gtmPrefix t 1)).length := by
        rw [reflectWord_length, hlen1]; have := ht.length_pos; omega
      have hval2 : gtmLimit t (2 * t.length) = Fin.rev (gtmLimit t 0) := by
        rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 2 (2 * t.length) hidx_lt]
        have h1 : (wordSucc (gtmIter t 2))[2 * t.length]'(by
              rw [wordSucc_length, gtmIter_length]; exact hidx_lt) =
            (wordSucc (reflectWord (gtmPrefix t 1)))[0]'(by simp; omega) := by
          have h2 : wordSucc (gtmIter t 2) = gtmPrefix t 2 := rfl
          simp_rw [h2, hpref2]
          rw [List.getElem_append_right (by rw [hlen1])]
          congr 1; rw [hlen1]; omega
        rw [h1, wordSucc_getElem_of_lt _ (by omega), reflectWord_getElem]
        rw [gtmLimit_eq_wordSucc_gtmIter ht.ne_nil 1 0 (by have := ht.length_pos; omega)]
        rfl
      have hcon := congrFun hq_eq (2 * t.length)
      rw [hval2] at hcon
      have hlt_M : Fin.rev (gtmLimit t 0) < Fin.last M := lt_of_lt_of_le h0 (Fin.le_last _)
      exact ne_of_lt hlt_M hcon.symm
    · exact hlt
  have hmem : q ∈ univoqueBases M := by
    rw [mem_univoqueBases_iff_shift hM hq1 hqM, hq_eq]
    exact fun n hn ↦ ⟨reflectSeq_lt_gtmLimit_shift ht n, gtmLimit_shift_lt ht hn⟩
  refine ⟨q, ⟨hmem, hq_eq⟩, fun q' ⟨hq'_mem, hq'_eq⟩ ↦ ?_⟩
  have hq'_Icc := univoqueBases_subset_Ioc M hq'_mem
  have hinj := (strictMonoOn_toLex_quasiGreedyExp hM).injOn
  exact hinj ⟨hq'_Icc.1.le, hq'_Icc.2⟩ hq_Icc (by dsimp only; rw [hq'_eq, hq_eq])

end AdmissibleBlock

end PaperLib.Real.BetaExpansion
