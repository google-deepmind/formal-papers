module

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.GroupTheory.Perm.DomMulAct
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Biased Riffle Shuffles, Lexicographic String Sorting, and Shuffle-Graph Modifications

Formalizes asymmetric (biased) $\mathbf{p}$-riffle shuffles on $N$ cards via stable sorting of
independent digit strings under `Pi.Lex`, establishes probability-vector convolution and
total-variation contraction toward uniform, and develops Lalley's shuffle-graph modification
$\pi^{G(S)}$ with its factorial fiber formula and inverse-shuffle law.

## Main declarations

* `PaperLib.RiffleShuffle.lexWidth`, `PaperLib.RiffleShuffle.lexStart`,
  `PaperLib.RiffleShuffle.lexInterval`, `PaperLib.RiffleShuffle.wordPMF`,
  `PaperLib.RiffleShuffle.wordTuplePMF`: string widths, cumulative start points, half-open prefix
  intervals partitioning $[0, 1)$, and product string laws.
* `PaperLib.RiffleShuffle.invBiasedRifflePMF`, `PaperLib.RiffleShuffle.biasedRifflePMF`,
  `PaperLib.RiffleShuffle.iteratedInvBiasedRifflePMF`,
  `PaperLib.RiffleShuffle.iteratedBiasedRifflePMF`, `PaperLib.RiffleShuffle.probMul`,
  `PaperLib.RiffleShuffle.biasedRifflePMF_probMul`,
  `PaperLib.RiffleShuffle.iteratedBiasedRifflePMF_add`,
  `PaperLib.RiffleShuffle.tvDistUnif_iteratedBiasedRifflePMF_antitone`: biased riffle shuffle
  laws, Kronecker bias convolution, semigroup law, and total-variation monotonicity.
* `PaperLib.RiffleShuffle.sortedWords`, `PaperLib.RiffleShuffle.shuffleGraph`,
  `PaperLib.RiffleShuffle.permModify`, `PaperLib.RiffleShuffle.permModify_eq_iff`,
  `PaperLib.RiffleShuffle.card_permModify_fiber`,
  `PaperLib.RiffleShuffle.inv_permModify_eq_iteratedBiasedRifflePMF`,
  `PaperLib.RiffleShuffle.tvDistVec_permModify_eq`: sorted profiles, shuffle graph $G(S)$,
  component modification $\pi^{G(S)}$, factorial fiber count, inverse-shuffle law, and TV identity.

## References

* Mark Sellke, *Cutoff for the Asymmetric Riffle Shuffle*, arXiv:2103.05068 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset ProbabilityTheory
open scoped BigOperators ENNReal

namespace PaperLib.RiffleShuffle

private lemma pmf_map_equiv_apply {α β : Type*} (μ : PMF α) (e : α ≃ β) (b : β) :
    μ.map e b = μ (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a hne; rw [ite_eq_right_iff]; exact fun h ↦ absurd (e.eq_symm_apply.mpr h.symm) hne

private lemma pmf_map_inv_apply {G : Type*} [Group G] (μ : PMF G) (g : G) :
    μ.map (·⁻¹) g = μ g⁻¹ := pmf_map_equiv_apply μ (Equiv.inv G) g

private lemma pmf_bind_map_comm {α β γ : Type*} (μ : PMF α) (ν : PMF β) (f : α → β → γ) :
    (μ.bind fun a ↦ ν.map (f a)) = ν.bind fun b ↦ μ.map (fun a ↦ f a b) :=
  PMF.bind_comm μ ν fun a b ↦ PMF.pure (f a b)

private lemma pmf_bind_map_equiv {α β γ : Type*} (μ : PMF α) (ν : PMF β) (ρ : PMF γ)
    (e : α × β ≃ γ) (h : ∀ a b, μ a * ν b = ρ (e (a, b))) :
    (μ.bind fun a ↦ ν.map fun b ↦ e (a, b)) = ρ := by
  classical
  ext c; rw [PMF.bind_apply, tsum_eq_single (e.symm c).1]
  · rw [PMF.map_apply, tsum_eq_single (e.symm c).2]
    · simpa [Prod.mk.eta] using h (e.symm c).1 (e.symm c).2
    · intro b hb; rw [ite_eq_right_iff]
      exact fun hc ↦ absurd (congrArg Prod.snd (e.symm_apply_eq.mpr hc)).symm hb
  · intro a ha; rw [PMF.map_apply, mul_eq_zero, tsum_eq_zero_iff]; right; intro b
    rw [ite_eq_right_iff]
    exact fun hc ↦ absurd (congrArg Prod.fst (e.symm_apply_eq.mpr hc)).symm ha

/-! ### 1. Lexicographic strings, prefix intervals, and product measures -/

section LexStrings
private def appendEquiv (K₁ K₂ : ℕ) (α : Type*) :
    (Fin K₁ → α) × (Fin K₂ → α) ≃ (Fin (K₁ + K₂) → α) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd K₂ i), fun j ↦ z (Fin.natAdd K₁ j))
  left_inv := fun ⟨x, y⟩ ↦ Prod.ext (funext <| Fin.append_left x y) (funext <| Fin.append_right x y)
  right_inv _ := funext <| Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _)

private lemma fin_add_or {K₁ K₂ : ℕ} (r : Fin (K₁ + K₂)) :
    (∃ i, r = Fin.castAdd K₂ i) ∨ (∃ j, r = Fin.natAdd K₁ j) :=
  Fin.addCases (fun i ↦ Or.inl ⟨i, rfl⟩) (fun j ↦ Or.inr ⟨j, rfl⟩) r

/-- Explicit coordinate unfolding of strict lexicographic order on `Fin K → α`. -/
theorem toLex_lt_iff {α : Type*} [LinearOrder α] {K : ℕ} (x y : Fin K → α) :
    toLex x < toLex y ↔ ∃ r : Fin K, (∀ j < r, x j = y j) ∧ x r < y r := Iff.rfl

/-- Lexicographic comparison of concatenated strings splits at the prefix boundary. -/
theorem toLex_append_lt_iff {α : Type*} [LinearOrder α] {K₁ K₂ : ℕ}
    (x₁ y₁ : Fin K₁ → α) (x₂ y₂ : Fin K₂ → α) :
    toLex (Fin.append x₁ x₂) < toLex (Fin.append y₁ y₂) ↔
      toLex x₁ < toLex y₁ ∨ (x₁ = y₁ ∧ toLex x₂ < toLex y₂) := by
  simp only [toLex_lt_iff]; constructor
  · rintro ⟨r, hr, hlt⟩; rcases fin_add_or r with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨i, fun i' hi' ↦ by simpa using hr (Fin.castAdd K₂ i') (Fin.lt_def.mpr hi'),
        by simpa using hlt⟩
    · exact Or.inr ⟨funext fun i ↦ by
        simpa using hr (Fin.castAdd K₂ i) (Fin.lt_def.mpr (by simp; omega)), j, fun j' hj' ↦ by
          simpa using hr (Fin.natAdd K₁ j') (Fin.lt_def.mpr (by simp; omega)), by simpa using hlt⟩
  · rintro (⟨i, hi, hlt⟩ | ⟨rfl, j, hj, hlt⟩)
    · refine ⟨Fin.castAdd K₂ i, fun r hr ↦ ?_, by simpa using hlt⟩
      rcases fin_add_or r with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · simpa using hi i' (Fin.lt_def.mp hr)
      · rw [Fin.lt_def] at hr; simp at hr; omega
    · refine ⟨Fin.natAdd K₁ j, fun r hr ↦ ?_, by simpa using hlt⟩
      rcases fin_add_or r with ⟨i', rfl⟩ | ⟨j', rfl⟩
      · simp
      · rw [Fin.lt_def] at hr; simp at hr; simpa using hj j' (Fin.lt_def.mpr (by omega))

/-- Product width $\lambda_{\mathbf{p}}(x) = \prod_{r=0}^{K-1} p_{x(r)}$ of a length-$K$ string. -/
def lexWidth {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) : ℝ := ∏ r : Fin K, p (x r)

lemma lexWidth_def {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) :
    lexWidth p x = ∏ r : Fin K, p (x r) := by rfl

@[simp, grind =] lemma lexWidth_empty {k : ℕ} (p : Fin k → ℝ) (x : Fin 0 → Fin k) :
    lexWidth p x = 1 := by simp [lexWidth]

@[simp, grind =] lemma lexWidth_append {k K₁ K₂ : ℕ} (p : Fin k → ℝ)
    (x : Fin K₁ → Fin k) (y : Fin K₂ → Fin k) :
    lexWidth p (Fin.append x y) = lexWidth p x * lexWidth p y := by
  simp [lexWidth, Fin.prod_univ_add]

lemma lexWidth_nonneg {k K : ℕ} {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i) (x : Fin K → Fin k) :
    0 ≤ lexWidth p x := prod_nonneg fun r _ ↦ hp0 (x r)

/-- Total width of all length-$K$ strings equals $(\sum_i p_i)^K$. -/
theorem sum_lexWidth {k K : ℕ} (p : Fin k → ℝ) :
    ∑ x : Fin K → Fin k, lexWidth p x = (∑ i : Fin k, p i) ^ K := by
  simp only [lexWidth, ← Fintype.prod_sum, prod_const, card_univ, Fintype.card_fin]

lemma sum_lexWidth_eq_one {k K : ℕ} {p : Fin k → ℝ} (hp1 : ∑ i, p i = 1) :
    ∑ x : Fin K → Fin k, lexWidth p x = 1 := by rw [sum_lexWidth, hp1, one_pow]

/-- Cumulative start $t_{\mathbf{p}}(x) = \sum_{y <_{\mathrm{lex}} x} \lambda_{\mathbf{p}}(y)$. -/
def lexStart {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) : ℝ :=
  ∑ y ∈ univ.filter (fun y : Fin K → Fin k ↦ ∃ r, (∀ j < r, y j = x j) ∧ y r < x r), lexWidth p y

lemma lexStart_def {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) :
    lexStart p x = ∑ y ∈ univ.filter (fun y : Fin K → Fin k ↦
      ∃ r, (∀ j < r, y j = x j) ∧ y r < x r), lexWidth p y := by rfl

@[simp, grind =] lemma lexStart_finZero {k : ℕ} (p : Fin k → ℝ) (x : Fin 0 → Fin k) :
    lexStart p x = 0 := by
  rw [lexStart_def, sum_eq_zero]; intro _ hy; rcases (mem_filter.mp hy).2 with ⟨r, _⟩; exact r.elim0

@[simp, grind =] lemma lexStart_zero {k K : ℕ} [NeZero k] (p : Fin k → ℝ) :
    lexStart p (0 : Fin K → Fin k) = 0 := by
  rw [lexStart_def, sum_eq_zero]; intro y hy; rcases (mem_filter.mp hy).2 with ⟨r, _, hr⟩
  exact absurd hr (not_lt.mpr (Fin.zero_le (y r)))

lemma lexStart_nonneg {k K : ℕ} {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i) (x : Fin K → Fin k) :
    0 ≤ lexStart p x := sum_nonneg fun y _ ↦ lexWidth_nonneg hp0 y

lemma lexStart_le_of_lt {k K : ℕ} {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {x y : Fin K → Fin k} (hxy : toLex x < toLex y) :
    lexStart p x + lexWidth p x ≤ lexStart p y := by
  have hx : x ∉ univ.filter (fun z : Fin K → Fin k ↦ ∃ r, (∀ j < r, z j = x j) ∧ z r < x r) :=
    fun hm ↦ by rcases (mem_filter.mp hm).2 with ⟨r, _, hr⟩; exact lt_irrefl _ hr
  rw [lexStart_def, add_comm, ← sum_insert hx, lexStart_def]
  refine sum_le_sum_of_subset_of_nonneg (fun z hz ↦ ?_) fun z _ _ ↦ lexWidth_nonneg hp0 z
  simp only [mem_insert, mem_filter, mem_univ, true_and, ← toLex_lt_iff] at hz ⊢
  exact hz.elim (fun h ↦ h ▸ hxy) fun h ↦ h.trans hxy

lemma lexStart_add_lexWidth_le_one {k K : ℕ} {p : Fin k → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (x : Fin K → Fin k) :
    lexStart p x + lexWidth p x ≤ 1 := by
  have hx : x ∉ univ.filter (fun z : Fin K → Fin k ↦ ∃ r, (∀ j < r, z j = x j) ∧ z r < x r) :=
    fun hm ↦ by rcases (mem_filter.mp hm).2 with ⟨r, _, hr⟩; exact lt_irrefl _ hr
  rw [lexStart_def, add_comm, ← sum_insert hx, ← sum_lexWidth_eq_one hp1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦ lexWidth_nonneg hp0 z

/-- Self-similarity of cumulative start points under concatenation when $\sum_i p_i = 1$. -/
@[simp, grind =] theorem lexStart_append {k K₁ K₂ : ℕ} {p : Fin k → ℝ} (hp1 : ∑ i, p i = 1)
    (x : Fin K₁ → Fin k) (y : Fin K₂ → Fin k) :
    lexStart p (Fin.append x y) = lexStart p x + lexWidth p x * lexStart p y := by
  classical
  rw [lexStart_def, sum_filter, ← Equiv.sum_comp (appendEquiv K₁ K₂ (Fin k))]
  simp only [appendEquiv, Equiv.coe_fn_mk, ← toLex_lt_iff, toLex_append_lt_iff, lexWidth_append,
    Fintype.sum_prod_type]
  have hsplit (z₁ : Fin K₁ → Fin k) :
      (∑ z₂ : Fin K₂ → Fin k, if toLex z₁ < toLex x ∨ z₁ = x ∧ toLex z₂ < toLex y
        then lexWidth p z₁ * lexWidth p z₂ else 0) =
      (if toLex z₁ < toLex x then lexWidth p z₁ else 0) +
        (if z₁ = x then lexWidth p x * lexStart p y else 0) := by
    by_cases hlt : toLex z₁ < toLex x
    · simp [hlt, show z₁ ≠ x from fun h ↦ hlt.ne (congrArg toLex h), ← mul_sum,
        sum_lexWidth_eq_one hp1]
    · by_cases heq : z₁ = x
      · subst heq; simp only [hlt, false_or, true_and, ite_false, zero_add, ite_true, lexStart_def,
          sum_filter, ← toLex_lt_iff, mul_sum]
        exact sum_congr rfl fun z₂ _ ↦ by by_cases hz₂ : toLex z₂ < toLex y <;> simp [hz₂]
      · simp [hlt, heq]
  simp_rw [hsplit, sum_add_distrib, sum_ite_eq' univ x, mem_univ, ite_true]
  congr 1; rw [lexStart_def, sum_filter]; refine sum_congr rfl fun z₁ _ ↦ ?_
  by_cases hz₁ : toLex z₁ < toLex x
  · simp [hz₁, (toLex_lt_iff z₁ x).mp hz₁]
  · have hz₁' : ¬∃ r, (∀ j < r, z₁ j = x j) ∧ z₁ r < x r := fun h ↦ hz₁ ((toLex_lt_iff _ _).mpr h)
    simp [hz₁, hz₁']

/-- Half-open prefix interval $J_{\mathbf{p}}(x) = [t_{\mathbf{p}}(x),
t_{\mathbf{p}}(x) + \lambda_{\mathbf{p}}(x))$. -/
def lexInterval {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) : Set ℝ :=
  Set.Ico (lexStart p x) (lexStart p x + lexWidth p x)

lemma lexInterval_def {k K : ℕ} (p : Fin k → ℝ) (x : Fin K → Fin k) :
    lexInterval p x = Set.Ico (lexStart p x) (lexStart p x + lexWidth p x) := by rfl

/-- Distinct strings of the same length have disjoint prefix intervals. -/
theorem lexInterval_disjoint {k K : ℕ} {p : Fin k → ℝ} (hp0 : ∀ i, 0 ≤ p i)
    {x y : Fin K → Fin k} (hxy : x ≠ y) : Disjoint (lexInterval p x) (lexInterval p y) := by
  rw [Set.disjoint_iff]; rintro u ⟨hux, huy⟩
  rcases lt_trichotomy (toLex x) (toLex y) with hlt | heq | hgt
  · linarith [hux.2, huy.1, lexStart_le_of_lt hp0 hlt]
  · exact hxy (toLex_inj.mp heq)
  · linarith [huy.2, hux.1, lexStart_le_of_lt hp0 hgt]

/-- Extending a string shrinks its prefix interval:
$J_{\mathbf{p}}(xy) \subseteq J_{\mathbf{p}}(x)$. -/
theorem lexInterval_append_subset {k K₁ K₂ : ℕ} {p : Fin k → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (x : Fin K₁ → Fin k) (y : Fin K₂ → Fin k) :
    lexInterval p (Fin.append x y) ⊆ lexInterval p x := fun u hu ↦ by
  simp only [lexInterval_def, lexStart_append hp1, lexWidth_append, Set.mem_Ico] at hu ⊢
  have hwx := lexWidth_nonneg hp0 x
  exact ⟨by linarith [mul_nonneg hwx (lexStart_nonneg hp0 y)],
    by linarith [mul_le_mul_of_nonneg_left (lexStart_add_lexWidth_le_one hp0 hp1 y) hwx]⟩

/-- For any probability vector $\mathbf{p}$, the prefix intervals partition $[0, 1)$. -/
theorem iUnion_lexInterval {k K : ℕ} {p : Fin k → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    (⋃ x : Fin K → Fin k, lexInterval p x) = Set.Ico 0 1 := by
  classical
  ext u; simp only [Set.mem_iUnion, lexInterval_def, Set.mem_Ico]
  refine ⟨fun ⟨x, h1, h2⟩ ↦ ⟨(lexStart_nonneg hp0 x).trans h1,
    h2.trans_le (lexStart_add_lexWidth_le_one hp0 hp1 x)⟩, fun ⟨hu0, hu1⟩ ↦ ?_⟩
  have hk : NeZero k := ⟨fun hk0 ↦ by subst hk0; simp at hp1⟩
  let S : Finset (Lex (Fin K → Fin k)) := univ.filter (fun z ↦ lexStart p (ofLex z) ≤ u)
  have hS : S.Nonempty := ⟨toLex 0, mem_filter.mpr ⟨mem_univ _, by simpa [lexStart_zero] using hu0⟩⟩
  let z0 := S.max' hS
  refine ⟨ofLex z0, (mem_filter.mp (max'_mem S hS)).2, ?_⟩; by_contra! hge
  let P (w : Lex (Fin K → Fin k)) :=
    univ.filter (fun y : Fin K → Fin k ↦ ∃ r, (∀ j < r, y j = ofLex w j) ∧ y r < ofLex w r)
  have hz0 : ofLex z0 ∉ P z0 := fun hm ↦ by
    rcases (mem_filter.mp hm).2 with ⟨r, _, hr⟩; exact lt_irrefl _ hr
  let U : Finset (Lex (Fin K → Fin k)) := univ.filter (fun z ↦ z0 < z)
  by_cases hU : U.Nonempty
  · let z1 := U.min' hU
    have hz1 : z0 < z1 := (mem_filter.mp (min'_mem U hU)).2
    have hP : P z1 = insert (ofLex z0) (P z0) := by
      ext y; simp only [P, mem_filter, mem_univ, true_and, mem_insert, ← toLex_lt_iff, toLex_ofLex]
      exact ⟨fun hy ↦ (lt_trichotomy (toLex y) z0).elim Or.inr fun h ↦ h.elim
        (fun he ↦ Or.inl (congrArg ofLex he)) fun hg ↦
          absurd (min'_le U _ (mem_filter.mpr ⟨mem_univ _, hg⟩)) (not_le_of_gt hy),
        fun hy ↦ hy.elim (fun h ↦ h ▸ hz1) fun h ↦ h.trans hz1⟩
    have hst : lexStart p (ofLex z1) = lexStart p (ofLex z0) + lexWidth p (ofLex z0) := by
      change ∑ y ∈ P z1, lexWidth p y = _; rw [hP, sum_insert hz0, add_comm]; rfl
    exact not_lt_of_ge (le_max' S z1 (mem_filter.mpr ⟨mem_univ _, hst ▸ hge⟩)) hz1
  · have hall : insert (ofLex z0) (P z0) = univ := by
      ext y; simp only [P, mem_insert, mem_filter, mem_univ, true_and, iff_true, ← toLex_lt_iff,
        toLex_ofLex]
      exact (lt_trichotomy (toLex y) z0).elim Or.inr fun h ↦ h.elim
        (fun he ↦ Or.inl (congrArg ofLex he)) fun hg ↦
          absurd ⟨toLex y, mem_filter.mpr ⟨mem_univ _, hg⟩⟩ hU
    have hsum1 : lexStart p (ofLex z0) + lexWidth p (ofLex z0) = 1 := by
      change (∑ y ∈ P z0, lexWidth p y) + _ = 1
      rw [add_comm, ← sum_insert hz0, hall, sum_lexWidth_eq_one hp1]
    linarith

section WordLaws
variable {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
/-- Product probability mass function on length-$K$ strings assigning mass $\prod_r p_{x(r)}$. -/
noncomputable def wordPMF (K : ℕ) : PMF (Fin K → Fin k) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (∏ r : Fin K, p (x r))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ prod_nonneg fun r _ ↦ hp0 (x r),
      show (∑ x : Fin K → Fin k, ∏ r : Fin K, p (x r)) = 1 from sum_lexWidth_eq_one hp1,
      ENNReal.ofReal_one])

lemma wordPMF_def (K : ℕ) (x : Fin K → Fin k) :
    wordPMF p hp0 hp1 K x = ENNReal.ofReal (∏ r : Fin K, p (x r)) := by rfl

@[simp, grind =] lemma wordPMF_apply (K : ℕ) (x : Fin K → Fin k) :
    (wordPMF p hp0 hp1 K x).toReal = ∏ r : Fin K, p (x r) :=
  ENNReal.toReal_ofReal (prod_nonneg fun r _ ↦ hp0 (x r))

/-- Positivity of `wordPMF` on strings whose digits have strictly positive weights. -/
theorem wordPMF_pos (K : ℕ) {x : Fin K → Fin k} (hx : ∀ r : Fin K, 0 < p (x r)) :
    0 < (wordPMF p hp0 hp1 K x).toReal := by rw [wordPMF_apply]; exact prod_pos fun r _ ↦ hx r

/-- Upper bound `(wordPMF p hp0 hp1 K x).toReal ≤ 1`. -/
theorem wordPMF_le_one (K : ℕ) (x : Fin K → Fin k) : (wordPMF p hp0 hp1 K x).toReal ≤ 1 :=
  ENNReal.toReal_mono ENNReal.one_ne_top ((wordPMF p hp0 hp1 K).coe_le_one x)

/-- Product probability mass function on $N$-tuples of length-$K$ strings. -/
noncomputable def wordTuplePMF (K N : ℕ) : PMF (Fin N → Fin K → Fin k) :=
  PMF.ofFintype (fun S ↦ ∏ c : Fin N, wordPMF p hp0 hp1 K (S c)) (by
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun _ _ ↦ (tsum_fintype _).symm.trans (wordPMF p hp0 hp1 K).tsum_coe)

lemma wordTuplePMF_def (K N : ℕ) (S : Fin N → Fin K → Fin k) :
    wordTuplePMF p hp0 hp1 K N S = ∏ c : Fin N, wordPMF p hp0 hp1 K (S c) := by rfl

@[simp, grind =] lemma wordTuplePMF_apply (K N : ℕ) (S : Fin N → Fin K → Fin k) :
    (wordTuplePMF p hp0 hp1 K N S).toReal = ∏ c : Fin N, ∏ r : Fin K, p (S c r) := by
  rw [wordTuplePMF_def, ENNReal.toReal_prod]; simp [wordPMF_apply]

/-- Exchangeability of `wordTuplePMF` under any permutation of the $N$ cards. -/
theorem map_wordTuplePMF_comp_perm (K N : ℕ) (τ : Equiv.Perm (Fin N)) :
    (wordTuplePMF p hp0 hp1 K N).map (fun S ↦ S ∘ τ) = wordTuplePMF p hp0 hp1 K N := by
  ext S; rw [show (fun S : Fin N → Fin K → Fin k ↦ S ∘ τ) =
    ⇑(Equiv.arrowCongr τ.symm (Equiv.refl _)) from rfl, pmf_map_equiv_apply]
  exact Equiv.prod_comp τ.symm fun c ↦ wordPMF p hp0 hp1 K (S c)

/-- Coordinatewise concatenation of independent $K_1$- and $K_2$-tuples yields `wordTuplePMF` of
length $K_1 + K_2$. -/
theorem wordTuplePMF_append (K₁ K₂ N : ℕ) :
    (wordTuplePMF p hp0 hp1 K₁ N).bind (fun S₁ ↦
      (wordTuplePMF p hp0 hp1 K₂ N).map (fun S₂ c ↦ Fin.append (S₁ c) (S₂ c))) =
      wordTuplePMF p hp0 hp1 (K₁ + K₂) N := by
  let e : (Fin N → Fin K₁ → Fin k) × (Fin N → Fin K₂ → Fin k) ≃
      (Fin N → Fin (K₁ + K₂) → Fin k) :=
    { toFun := fun q c ↦ Fin.append (q.1 c) (q.2 c)
      invFun := fun S ↦ (fun c i ↦ S c (Fin.castAdd K₂ i), fun c j ↦ S c (Fin.natAdd K₁ j))
      left_inv := fun ⟨S₁, S₂⟩ ↦ Prod.ext (funext fun c ↦ funext <| Fin.append_left (S₁ c) (S₂ c))
        (funext fun c ↦ funext <| Fin.append_right (S₁ c) (S₂ c))
      right_inv := fun S ↦ funext fun c ↦ funext <|
        Fin.addCases (Fin.append_left _ _) (Fin.append_right _ _) }
  refine pmf_bind_map_equiv _ _ _ e fun S₁ S₂ ↦ ?_
  simp only [e, Equiv.coe_fn_mk, wordTuplePMF_def, ← prod_mul_distrib, wordPMF_def]
  refine prod_congr rfl fun c _ ↦ (ENNReal.ofReal_mul (prod_nonneg fun _ _ ↦ hp0 _)).symm.trans ?_
  exact congrArg ENNReal.ofReal (by simpa using
    (Fin.prod_univ_add fun r ↦ p (Fin.append (S₁ c) (S₂ c) r)).symm)
end WordLaws
end LexStrings

/-! ### 2. Biased $\mathbf{p}$-riffle shuffles, convolution, and total-variation contraction -/

section BiasedRiffle
/-- Postcomposing a tuple with a strictly monotone map leaves `Tuple.sort` unchanged. -/
theorem sort_comp_of_strictMono {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    {e : α → β} (he : StrictMono e) (f : Fin N → α) : Tuple.sort (e ∘ f) = Tuple.sort f :=
  (Tuple.eq_sort_iff.mpr ⟨he.monotone.comp (Tuple.monotone_sort f),
    fun _ _ hij hEq ↦ Tuple.isStable_sort f hij (he.injective hEq)⟩).symm

/-- Least-significant-digit radix-sort composition: sorting by `b` and then stably sorting by `a`
equals stably sorting by `toLex (a c, b c)`. -/
theorem sort_mul_sort_comp {N : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    (a : Fin N → α) (b : Fin N → β) :
    Tuple.sort b * Tuple.sort (a ∘ Tuple.sort b) = Tuple.sort (fun c ↦ toLex (a c, b c)) := by
  rw [Tuple.eq_sort_iff]; refine ⟨fun i j hij ↦ ?_, fun i j hij hEq ↦ ?_⟩
  · rcases (Tuple.monotone_sort (a ∘ Tuple.sort b) hij).lt_or_eq with hlt | heq
    · exact (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)).le
    · exact Prod.Lex.toLex_le_toLex.mpr
        (Or.inr ⟨heq, Tuple.monotone_sort b (Tuple.isStable_sort (a ∘ Tuple.sort b) hij heq)⟩)
  · have hp := toLex_inj.mp hEq
    exact Tuple.isStable_sort b (Tuple.isStable_sort _ hij (congrArg Prod.fst hp))
      (congrArg Prod.snd hp)

section RiffleDefs
variable {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
/-- Single-step inverse $\mathbf{p}$-riffle shuffle law on `Equiv.Perm (Fin N)`. -/
noncomputable def invBiasedRifflePMF (N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  (wordPMF p hp0 hp1 N).map Tuple.sort

lemma invBiasedRifflePMF_def (N : ℕ) :
    invBiasedRifflePMF p hp0 hp1 N = (wordPMF p hp0 hp1 N).map Tuple.sort := by rfl

/-- Single-step forward $\mathbf{p}$-riffle shuffle law on `Equiv.Perm (Fin N)`. -/
noncomputable def biasedRifflePMF (N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  (invBiasedRifflePMF p hp0 hp1 N).map (·⁻¹)

lemma biasedRifflePMF_def (N : ℕ) :
    biasedRifflePMF p hp0 hp1 N = (invBiasedRifflePMF p hp0 hp1 N).map (·⁻¹) := by rfl

/-- $K$-step inverse $\mathbf{p}$-riffle shuffle law on `Equiv.Perm (Fin N)`. -/
noncomputable def iteratedInvBiasedRifflePMF (K N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  (wordTuplePMF p hp0 hp1 K N).map (fun s ↦ Tuple.sort (fun c ↦ toLex (s c)))

lemma iteratedInvBiasedRifflePMF_def (K N : ℕ) : iteratedInvBiasedRifflePMF p hp0 hp1 K N =
    (wordTuplePMF p hp0 hp1 K N).map (fun s ↦ Tuple.sort (fun c ↦ toLex (s c))) := by rfl

/-- $K$-step forward $\mathbf{p}$-riffle shuffle law on `Equiv.Perm (Fin N)`. -/
noncomputable def iteratedBiasedRifflePMF (K N : ℕ) : PMF (Equiv.Perm (Fin N)) :=
  (iteratedInvBiasedRifflePMF p hp0 hp1 K N).map (·⁻¹)

lemma iteratedBiasedRifflePMF_def (K N : ℕ) : iteratedBiasedRifflePMF p hp0 hp1 K N =
    (iteratedInvBiasedRifflePMF p hp0 hp1 K N).map (·⁻¹) := by rfl

@[simp, grind =] lemma iteratedInvBiasedRifflePMF_zero (N : ℕ) :
    iteratedInvBiasedRifflePMF p hp0 hp1 0 N = PMF.pure 1 := by
  rw [iteratedInvBiasedRifflePMF_def, show (fun s : Fin N → Fin 0 → Fin k ↦
      Tuple.sort (fun c ↦ toLex (s c))) = Function.const _ 1 from
    funext fun s ↦ Tuple.sort_eq_refl_iff_monotone.mpr fun _ _ _ ↦
      le_of_eq (Subsingleton.elim _ _), PMF.map_const]

@[simp, grind =] lemma iteratedBiasedRifflePMF_zero (N : ℕ) :
    iteratedBiasedRifflePMF p hp0 hp1 0 N = PMF.pure 1 := by
  rw [iteratedBiasedRifflePMF_def, iteratedInvBiasedRifflePMF_zero, PMF.pure_map, inv_one]

@[simp, grind =] lemma iteratedInvBiasedRifflePMF_one (N : ℕ) :
    iteratedInvBiasedRifflePMF p hp0 hp1 1 N = invBiasedRifflePMF p hp0 hp1 N := by
  rw [iteratedInvBiasedRifflePMF_def, invBiasedRifflePMF_def]
  let e := Equiv.arrowCongr (Equiv.refl (Fin N)) (Equiv.funUnique (Fin 1) (Fin k))
  have hmap : (wordTuplePMF p hp0 hp1 1 N).map e = wordPMF p hp0 hp1 N := by
    ext a; rw [pmf_map_equiv_apply]
    simp [e, wordTuplePMF_def, wordPMF_def, ← ENNReal.ofReal_prod_of_nonneg fun c _ ↦ hp0 (a c)]
  rw [← hmap, PMF.map_comp]; congr 1; funext s
  exact (sort_comp_of_strictMono
    (fun x y ⟨r, _, hr⟩ ↦ by simpa [Subsingleton.elim r 0] using hr :
      StrictMono fun x : Lex (Fin 1 → Fin k) ↦ ofLex x 0) (fun c ↦ toLex (s c))).symm

@[simp, grind =] lemma iteratedBiasedRifflePMF_one (N : ℕ) :
    iteratedBiasedRifflePMF p hp0 hp1 1 N = biasedRifflePMF p hp0 hp1 N := by
  rw [iteratedBiasedRifflePMF_def, iteratedInvBiasedRifflePMF_one, biasedRifflePMF_def]

/-- Additive law for $K$-step inverse $\mathbf{p}$-riffle shuffles. -/
theorem iteratedInvBiasedRifflePMF_add (K₁ K₂ N : ℕ) :
    iteratedInvBiasedRifflePMF p hp0 hp1 (K₁ + K₂) N =
      (iteratedInvBiasedRifflePMF p hp0 hp1 K₂ N).bind fun ρ₂ ↦
        (iteratedInvBiasedRifflePMF p hp0 hp1 K₁ N).map fun ρ₁ ↦ ρ₂ * ρ₁ := by
  rw [iteratedInvBiasedRifflePMF_def, ← wordTuplePMF_append p hp0 hp1 K₁ K₂ N, PMF.map_bind]
  simp only [iteratedInvBiasedRifflePMF_def, PMF.bind_map, PMF.map_comp]; rw [pmf_bind_map_comm]
  refine congrArg (PMF.bind (wordTuplePMF p hp0 hp1 K₂ N)) (funext fun s₂ ↦ ?_)
  conv_rhs => rw [← map_wordTuplePMF_comp_perm p hp0 hp1 K₁ N (Tuple.sort (fun c ↦ toLex (s₂ c)))]
  simp only [PMF.map_comp]; congr 1; funext s₁
  have hsm : StrictMono (fun q : Lex (Fin K₁ → Fin k) ×ₗ Lex (Fin K₂ → Fin k) ↦
      toLex (Fin.append (ofLex (ofLex q).1) (ofLex (ofLex q).2))) := fun _ _ hlt ↦
    (toLex_append_lt_iff _ _ _ _).mpr ((Prod.Lex.lt_iff.mp hlt).imp id fun h ↦
      ⟨toLex_inj.mp h.1, h.2⟩)
  exact (sort_comp_of_strictMono hsm (fun c ↦ toLex (toLex (s₁ c), toLex (s₂ c)))).trans
    (sort_mul_sort_comp (fun c ↦ toLex (s₁ c)) (fun c ↦ toLex (s₂ c))).symm

/-- Semigroup law $P_{\mathbf{p}, K_1 + K_2} = P_{\mathbf{p}, K_1} * P_{\mathbf{p}, K_2}$. -/
theorem iteratedBiasedRifflePMF_add (K₁ K₂ N : ℕ) :
    iteratedBiasedRifflePMF p hp0 hp1 (K₁ + K₂) N =
      (iteratedBiasedRifflePMF p hp0 hp1 K₁ N).bind fun σ₁ ↦
        (iteratedBiasedRifflePMF p hp0 hp1 K₂ N).map fun σ₂ ↦ σ₁ * σ₂ := by
  rw [iteratedBiasedRifflePMF_def, iteratedInvBiasedRifflePMF_add p hp0 hp1 K₁ K₂ N, PMF.map_bind]
  simp only [iteratedBiasedRifflePMF_def, PMF.bind_map, PMF.map_comp]; rw [pmf_bind_map_comm]
  exact congrArg _ (funext fun ρ₁ ↦ congrArg (PMF.map · _) (funext fun ρ₂ ↦ mul_inv_rev ρ₂ ρ₁))
end RiffleDefs

/-- Kronecker product $(\mathbf{p} * \mathbf{q})(i, j) = p_i q_j$ of two discrete bias vectors. -/
def probMul {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) : Fin k × Fin l → ℝ := fun ⟨i, j⟩ ↦ p i * q j

lemma probMul_def {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ) :
    probMul p q = fun ⟨i, j⟩ ↦ p i * q j := by rfl

@[simp, grind =] lemma probMul_apply {k l : ℕ} (p : Fin k → ℝ) (q : Fin l → ℝ)
    (x : Fin k × Fin l) : probMul p q x = p x.1 * q x.2 := by rfl

lemma probMul_nonneg {k l : ℕ} {p : Fin k → ℝ} {q : Fin l → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j) (x : Fin k × Fin l) :
    0 ≤ probMul p q x := mul_nonneg (hp0 x.1) (hq0 x.2)

/-- The Kronecker product of two normalized bias vectors sums to $1$. -/
theorem sum_probMul {k l : ℕ} {p : Fin k → ℝ} {q : Fin l → ℝ}
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) : ∑ x : Fin k × Fin l, probMul p q x = 1 := by
  simp [Fintype.sum_prod_type, ← mul_sum, hp1, hq1]

lemma probMul_finProdFinEquiv_nonneg {k l : ℕ} {p : Fin k → ℝ} {q : Fin l → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hq0 : ∀ j, 0 ≤ q j) (r : Fin (k * l)) :
    0 ≤ (probMul p q ∘ finProdFinEquiv.symm) r := probMul_nonneg hp0 hq0 _

lemma sum_probMul_finProdFinEquiv {k l : ℕ} {p : Fin k → ℝ} {q : Fin l → ℝ}
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ j, q j = 1) :
    ∑ r : Fin (k * l), (probMul p q ∘ finProdFinEquiv.symm) r = 1 :=
  (Equiv.sum_comp finProdFinEquiv.symm (probMul p q)).trans (sum_probMul hp1 hq1)

private lemma strictMono_finProdFinEquiv {k l : ℕ} :
    StrictMono (fun x : Fin k ×ₗ Fin l ↦ finProdFinEquiv (ofLex x)) := fun x y hxy ↦ by
  rw [Fin.lt_def]; simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  rcases Prod.Lex.lt_iff.mp hxy with h1 | ⟨h1, h2⟩
  · have hx1 : (ofLex x).1.val < (ofLex y).1.val := h1
    have hx2 : (ofLex x).2.val < l := (ofLex x).2.isLt; nlinarith
  · have hx2 : (ofLex x).2.val < (ofLex y).2.val := h2; rw [h1]; omega

/-- Inverse shuffle convolution: $P_{\mathbf{p} * \mathbf{q}}^{(-1)} = P_{\mathbf{q}}^{(-1)} *
P_{\mathbf{p}}^{(-1)}$. -/
theorem invBiasedRifflePMF_probMul {k l : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (q : Fin l → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (N : ℕ) :
    invBiasedRifflePMF (probMul p q ∘ finProdFinEquiv.symm)
      (probMul_finProdFinEquiv_nonneg hp0 hq0) (sum_probMul_finProdFinEquiv hp1 hq1) N =
      (invBiasedRifflePMF q hq0 hq1 N).bind fun τ ↦
        (invBiasedRifflePMF p hp0 hp1 N).map fun σ ↦ τ * σ := by
  let e : (Fin N → Fin l) × (Fin N → Fin k) ≃ (Fin N → Fin (k * l)) :=
    { toFun := fun ba c ↦ finProdFinEquiv (ba.2 c, ba.1 c)
      invFun := fun w ↦ (fun c ↦ (finProdFinEquiv.symm (w c)).2,
        fun c ↦ (finProdFinEquiv.symm (w c)).1)
      left_inv := fun ⟨_, _⟩ ↦ by simp
      right_inv := fun w ↦ funext fun c ↦ finProdFinEquiv.apply_symm_apply (w c) }
  have hprod : (wordPMF q hq0 hq1 N).bind (fun b ↦
      (wordPMF p hp0 hp1 N).map (fun a c ↦ finProdFinEquiv (a c, b c))) =
      wordPMF (probMul p q ∘ finProdFinEquiv.symm)
        (probMul_finProdFinEquiv_nonneg hp0 hq0) (sum_probMul_finProdFinEquiv hp1 hq1) N :=
    pmf_bind_map_equiv _ _ _ e fun b a ↦ by
      simp only [e, Equiv.coe_fn_mk, wordPMF_def,
        ← ENNReal.ofReal_mul (prod_nonneg fun _ _ ↦ hq0 _), ← prod_mul_distrib,
        Function.comp_apply, finProdFinEquiv.symm_apply_apply, probMul_apply]
      congr 1; exact prod_congr rfl fun _ _ ↦ mul_comm _ _
  rw [invBiasedRifflePMF_def, ← hprod, PMF.map_bind]
  simp only [invBiasedRifflePMF_def, PMF.bind_map]
  refine congrArg (PMF.bind (wordPMF q hq0 hq1 N)) (funext fun b ↦ ?_)
  have hexch : (wordPMF p hp0 hp1 N).map (· ∘ Tuple.sort b) = wordPMF p hp0 hp1 N := by
    ext a; rw [show (· ∘ Tuple.sort b) = ⇑(Equiv.arrowCongr (Tuple.sort b).symm (Equiv.refl _))
      from rfl, pmf_map_equiv_apply]
    exact congrArg ENNReal.ofReal (Equiv.prod_comp (Tuple.sort b).symm fun c ↦ p (a c))
  conv_rhs => rw [← hexch]
  simp only [PMF.map_comp]; congr 1; funext a
  exact (sort_comp_of_strictMono (strictMono_finProdFinEquiv (k := k) (l := l))
    (fun c ↦ toLex (a c, b c))).trans (sort_mul_sort_comp a b).symm

/-- Shuffle convolution identity $P_{\mathbf{p} * \mathbf{q}} = P_{\mathbf{p}} * P_{\mathbf{q}}$. -/
theorem biasedRifflePMF_probMul {k l : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i)
    (hp1 : ∑ i, p i = 1) (q : Fin l → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) (N : ℕ) :
    biasedRifflePMF (probMul p q ∘ finProdFinEquiv.symm)
      (probMul_finProdFinEquiv_nonneg hp0 hq0) (sum_probMul_finProdFinEquiv hp1 hq1) N =
      (biasedRifflePMF p hp0 hp1 N).bind fun σ ↦
        (biasedRifflePMF q hq0 hq1 N).map fun τ ↦ σ * τ := by
  rw [biasedRifflePMF_def, invBiasedRifflePMF_probMul p hp0 hp1 q hq0 hq1 N, PMF.map_bind]
  simp only [biasedRifflePMF_def, PMF.bind_map, PMF.map_comp]; rw [pmf_bind_map_comm]
  exact congrArg _ (funext fun σ ↦ congrArg (PMF.map · _) (funext fun τ ↦ mul_inv_rev τ σ))

/-- Real-valued uniform probability vector on a finite type `α`. -/
noncomputable def unifVec {α : Type*} [Fintype α] : α → ℝ := fun _ ↦ (Fintype.card α : ℝ)⁻¹

lemma unifVec_def {α : Type*} [Fintype α] :
    unifVec (α := α) = fun _ ↦ (Fintype.card α : ℝ)⁻¹ := by rfl

@[simp, grind =] lemma unifVec_apply {α : Type*} [Fintype α] (a : α) :
    unifVec a = (Fintype.card α : ℝ)⁻¹ := by rfl

/-- On a finite nonempty type `α`, `unifVec` satisfies `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_unifVec {α : Type*} [Fintype α] [Nonempty α] :
    IsProbDist (unifVec (α := α)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by
    simp [unifVec_apply, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]⟩

private lemma tvDistVec_bind_mul_unifVec_le {G : Type*} [Group G] [Fintype G] (μ ν : PMF G) :
    tvDistVec (fun x ↦ ((μ.bind fun g ↦ ν.map fun h ↦ g * h) x).toReal) unifVec ≤
      tvDistVec (fun x ↦ (μ x).toReal) unifVec := by
  have hconv (x : G) : ((μ.bind fun g ↦ ν.map fun h ↦ g * h) x).toReal =
      ∑ h : G, (ν h).toReal * (μ (x * h⁻¹)).toReal := by
    rw [pmf_bind_map_comm, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun h _ ↦ ENNReal.mul_ne_top (ν.apply_ne_top h) (PMF.apply_ne_top _ x)]
    refine sum_congr rfl fun h _ ↦ ?_; rw [ENNReal.toReal_mul]; congr 2
    exact (pmf_map_equiv_apply μ (Equiv.mulRight h) x).trans (by simp)
  simp only [tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc
    ∑ x : G, |((μ.bind fun g ↦ ν.map fun h ↦ g * h) x).toReal - unifVec x|
      = ∑ x : G, |∑ h : G, (ν h).toReal * ((μ (x * h⁻¹)).toReal - unifVec (x * h⁻¹))| :=
        sum_congr rfl fun x _ ↦ by
          rw [hconv x, show unifVec x = ∑ h : G, (ν h).toReal * unifVec (x * h⁻¹) by
            simp [unifVec_apply, ← sum_mul, PMF.sum_toReal_eq_one ν], ← sum_sub_distrib]
          exact congrArg abs (sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm)
    _ ≤ ∑ x : G, ∑ h : G, (ν h).toReal * |(μ (x * h⁻¹)).toReal - unifVec (x * h⁻¹)| :=
        sum_le_sum fun _ _ ↦ (abs_sum_le_sum_abs _ _).trans_eq
          (sum_congr rfl fun _ _ ↦ by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = ∑ h : G, (ν h).toReal * ∑ x : G, |(μ (x * h⁻¹)).toReal - unifVec (x * h⁻¹)| := by
        rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    _ = ∑ x : G, |(μ x).toReal - unifVec x| := by
        have hshift (h : G) : (∑ x : G, |(μ (x * h⁻¹)).toReal - unifVec (x * h⁻¹)|) =
            ∑ x : G, |(μ x).toReal - unifVec x| :=
          Equiv.sum_comp (Equiv.mulRight h⁻¹) fun y ↦ |(μ y).toReal - unifVec y|
        simp_rw [hshift, ← sum_mul, PMF.sum_toReal_eq_one ν, one_mul]

/-- Total-variation distance from `iteratedBiasedRifflePMF` to uniform is antitone in $K$. -/
theorem tvDistUnif_iteratedBiasedRifflePMF_antitone {k : ℕ} (p : Fin k → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (N : ℕ) :
    Antitone (fun K : ℕ ↦
      tvDistVec (fun σ ↦ (iteratedBiasedRifflePMF p hp0 hp1 K N σ).toReal) unifVec) := by
  intro K₁ K₂ hK; dsimp only
  rw [show K₂ = K₁ + (K₂ - K₁) by omega, iteratedBiasedRifflePMF_add]
  exact tvDistVec_bind_mul_unifVec_le _ _
end BiasedRiffle

/-! ### 3. Shuffle graph $G(S)$ and $G$-modification $\pi^G$ -/

section ShuffleGraph
section ProfileOps
variable {k K N : ℕ} (S : Fin N → Fin K → Fin k)
/-- Lexicographically sorted string profile $S \circ \mathrm{sort}(S)$. -/
noncomputable def sortedWords : Fin N → Fin K → Fin k := S ∘ Tuple.sort (fun c ↦ toLex (S c))

lemma sortedWords_def : sortedWords S = S ∘ Tuple.sort (fun c ↦ toLex (S c)) := by rfl

/-- The sorted profile `sortedWords S` is lexicographically monotone across `Fin N`. -/
theorem monotone_sortedWords : Monotone (fun i ↦ toLex (sortedWords S i)) :=
  Tuple.monotone_sort (fun c ↦ toLex (S c))

/-- Permutation invariance of `sortedWords`. -/
@[simp] theorem sortedWords_comp_perm (σ : Equiv.Perm (Fin N)) :
    sortedWords (S ∘ σ) = sortedWords S :=
  funext fun i ↦ toLex_inj.mp
    (congrFun (Tuple.comp_perm_comp_sort_eq_comp_sort (f := fun c ↦ toLex (S c)) (σ := σ)) i)

/-- The shuffle graph $G(S)$ on `Fin N`, joining consecutive indices carrying equal strings. -/
def shuffleGraph : SimpleGraph (Fin N) where
  Adj i j := (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ S i = S j
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ by omega⟩

@[simp, grind =] lemma shuffleGraph_adj (i j : Fin N) :
    (shuffleGraph S).Adj i j ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ S i = S j := Iff.rfl

/-- The $G(S)$-modification $\pi^G$ of $\pi$, sorting $\pi$ in increasing order on equal-word
blocks of $S$. -/
noncomputable def permModify (π : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  Tuple.sort (fun c ↦ toLex (S (π⁻¹ c)))

lemma permModify_def (π : Equiv.Perm (Fin N)) :
    permModify S π = Tuple.sort (fun c ↦ toLex (S (π⁻¹ c))) := by rfl

/-- Equivalent block-sorting factorization $\pi^G = \pi \cdot \mathrm{sort}(i \mapsto
(S(i), \pi(i))_{\mathrm{lex}})$. -/
theorem permModify_eq_mul_sort (π : Equiv.Perm (Fin N)) :
    permModify S π = π * Tuple.sort (fun i ↦ toLex (toLex (S i), π i)) := by
  symm; rw [permModify_def, Tuple.eq_sort_iff]
  have hmp := Tuple.monotone_sort (fun i ↦ toLex (toLex (S i), π i))
  refine ⟨fun i j hij ↦ ?_, fun i j hij hEq ↦ ?_⟩
  · simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    exact (Prod.Lex.toLex_le_toLex.mp (hmp hij)).elim le_of_lt fun h ↦ le_of_eq h.1
  · simp only [Function.comp_apply, Equiv.Perm.coe_mul, Equiv.Perm.coe_inv,
      Equiv.symm_apply_apply] at hEq
    exact (Prod.Lex.toLex_le_toLex.mp (hmp hij)).elim (fun hlt ↦ absurd hEq hlt.ne) fun h ↦ h.2

/-- Conditional law of $\pi^{G(S)}$ for deterministic $S$ and uniform $\pi \in \mathfrak{S}_N$. -/
noncomputable def permModifyCondPMF : PMF (Equiv.Perm (Fin N)) :=
  (isProbDist_unifVec (α := Equiv.Perm (Fin N))).toPMF.map (permModify S)

lemma permModifyCondPMF_def :
    permModifyCondPMF S =
      (isProbDist_unifVec (α := Equiv.Perm (Fin N))).toPMF.map (permModify S) := by rfl
end ProfileOps

private lemma shuffleGraph_walk_eq {k K N : ℕ} {S : Fin N → Fin K → Fin k} {i j : Fin N}
    (w : (shuffleGraph S).Walk i j) : S i = S j := by
  induction w with | nil => rfl | cons h _ ih => exact h.2.trans ih

private lemma step_equal_word {k K N : ℕ} {S : Fin N → Fin K → Fin k}
    (hS : Monotone (fun i ↦ toLex (S i))) {R : Fin N → Fin N → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hadj : ∀ {a b : Fin N}, a < b → (shuffleGraph S).Adj a b → R a b)
    {a b : Fin N} (hab : a ≤ b) (hSab : S a = S b) : R a b := by
  obtain ⟨d, hd⟩ : ∃ d, b.val - a.val = d := ⟨_, rfl⟩
  induction d generalizing a with
  | zero => obtain rfl : a = b := Fin.ext (by omega); exact hrefl a
  | succ d ih =>
    let a' : Fin N := ⟨a.val + 1, by omega⟩
    have haa' : a < a' := Fin.lt_def.mpr (by dsimp [a']; omega)
    have ha'b : a' ≤ b := Fin.le_def.mpr (by dsimp [a']; omega)
    have hSa' : S a = S a' := toLex_inj.mp
      (le_antisymm (hS haa'.le) ((hS ha'b).trans_eq (congrArg toLex hSab.symm)))
    exact htrans (hadj haa' ⟨Or.inl rfl, hSa'⟩)
      (ih ha'b (hSa'.symm.trans hSab) (by dsimp [a']; omega))

section MonotoneProfile
variable {k K N : ℕ} {S : Fin N → Fin K → Fin k} (hS : Monotone (fun i ↦ toLex (S i)))
include hS
/-- For monotone $S$, connected components of `shuffleGraph S` are exact equal-word blocks. -/
theorem shuffleGraph_reachable_iff (i j : Fin N) :
    (shuffleGraph S).Reachable i j ↔ S i = S j :=
  ⟨fun ⟨w⟩ ↦ shuffleGraph_walk_eq w, fun hEq ↦ (le_total i j).elim
    (fun h ↦ step_equal_word hS (fun _ ↦ .rfl) (·.trans ·) (fun _ ha ↦ ha.reachable) h hEq)
    (fun h ↦ (step_equal_word hS (fun _ ↦ .rfl) (·.trans ·) (fun _ ha ↦ ha.reachable) h
      hEq.symm).symm)⟩

/-- For monotone $S$, $\sigma$ is fixed by `permModify S` iff $\sigma$ is monotone on equal-word
blocks. -/
theorem permModify_eq_self_iff (σ : Equiv.Perm (Fin N)) :
    permModify S σ = σ ↔ ∀ ⦃i j : Fin N⦄, i ≤ j → S i = S j → σ i ≤ σ j := by
  rw [permModify_def, eq_comm, Tuple.eq_sort_iff,
    show ((fun c ↦ toLex (S (σ⁻¹ c))) ∘ σ) = fun i ↦ toLex (S i) from funext fun i ↦ by simp,
    and_iff_right hS]
  change (∀ ⦃i j : Fin N⦄, i ≤ j → toLex (S (σ⁻¹ (σ i))) = toLex (S (σ⁻¹ (σ j))) → σ i ≤ σ j) ↔ _
  simp

/-- For monotone $S$, $\sigma$ is fixed by `permModify S` iff $\sigma$ ascends across every edge of
`shuffleGraph S`. -/
theorem permModify_eq_self_iff_adj (σ : Equiv.Perm (Fin N)) :
    permModify S σ = σ ↔ ∀ ⦃i j : Fin N⦄, i < j → (shuffleGraph S).Adj i j → σ i < σ j := by
  rw [permModify_eq_self_iff hS]
  exact ⟨fun h i j hij hadj ↦ lt_of_le_of_ne (h hij.le hadj.2) (σ.injective.ne hij.ne),
    fun h _ _ hij hEq ↦ step_equal_word (R := fun a b ↦ σ a ≤ σ b) hS (fun _ ↦ le_rfl) le_trans
      (fun hlt hadj ↦ (h hlt hadj).le) hij hEq⟩

/-- Explicit fiber characterization for `permModify S π = σ` when $S$ is monotone. -/
theorem permModify_eq_iff (π σ : Equiv.Perm (Fin N)) :
    permModify S π = σ ↔ permModify S σ = σ ∧ ∀ i : Fin N, S ((σ⁻¹ * π) i) = S i := by
  rw [show (∀ i : Fin N, S ((σ⁻¹ * π) i) = S i) ↔ ∀ c : Fin N, S (π⁻¹ c) = S (σ⁻¹ c) from
    ⟨fun h c ↦ by simpa using (h (π⁻¹ c)).symm, fun h i ↦ by simpa using (h (π i)).symm⟩]
  refine ⟨fun hEq ↦ ?_, fun ⟨hσ, hfib⟩ ↦ (by simp only [permModify_def, hfib] :
      permModify S π = permModify S σ).trans hσ⟩
  have hm : Monotone ((fun i ↦ toLex (S i)) ∘ (π⁻¹ * σ)) := by
    have h0 := Tuple.monotone_sort (fun c ↦ toLex (S (π⁻¹ c))); rwa [← permModify_def, hEq] at h0
  have hunique := Tuple.unique_monotone (f := fun i ↦ toLex (S i)) (σ := π⁻¹ * σ) (τ := 1) hm hS
  have hfib : ∀ c : Fin N, S (π⁻¹ c) = S (σ⁻¹ c) := fun c ↦ by
    simpa using toLex_inj.mp (congrFun hunique (σ⁻¹ c))
  exact ⟨(by simp only [permModify_def, hfib] : permModify S σ = permModify S π).trans hEq, hfib⟩

/-- Identity-fiber specialization: for monotone $S$, $\pi^{G(S)} = 1 \iff \forall i,\,
S(\pi(i)) = S(i)$. -/
theorem permModify_eq_one_iff (π : Equiv.Perm (Fin N)) :
    permModify S π = 1 ↔ ∀ i : Fin N, S (π i) = S i := by
  rw [permModify_eq_iff hS, (permModify_eq_self_iff hS 1).mpr fun _ _ hij _ ↦ hij]; simp

/-- Factorial fiber cardinality formula for `permModify S` on a monotone profile $S$. -/
theorem card_permModify_fiber (σ : Equiv.Perm (Fin N)) :
    (univ.filter (fun π : Equiv.Perm (Fin N) ↦ permModify S π = σ)).card =
      (if permModify S σ = σ then 1 else 0) *
        ∏ w : Fin K → Fin k, ((univ.filter (fun i : Fin N ↦ S i = w)).card).factorial := by
  by_cases hσ : permModify S σ = σ
  · simp only [hσ, ite_true, one_mul]
    have hbij : (univ.filter (fun π : Equiv.Perm (Fin N) ↦ permModify S π = σ)).card =
        Fintype.card {τ : Equiv.Perm (Fin N) // S ∘ τ = S} := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr
        { toFun := fun π ↦ ⟨σ⁻¹ * π.val, funext ((permModify_eq_iff hS π.val σ).mp
            (mem_filter.mp π.property).2).2⟩
          invFun := fun τ ↦ ⟨σ * τ.val, mem_filter.mpr ⟨mem_univ _,
            (permModify_eq_iff hS (σ * τ.val) σ).mpr
              ⟨hσ, fun i ↦ by simpa using congrFun τ.property i⟩⟩⟩
          left_inv := fun π ↦ Subtype.ext (mul_inv_cancel_left σ π.val)
          right_inv := fun τ ↦ Subtype.ext (inv_mul_cancel_left σ τ.val) }
    rw [hbij, DomMulAct.stabilizer_card S]
    exact prod_congr rfl fun w _ ↦ congrArg Nat.factorial <|
      Fintype.card_of_subtype (univ.filter (fun i : Fin N ↦ S i = w)) fun i ↦ by simp
  · simp only [hσ, ite_false, zero_mul, card_eq_zero, filter_eq_empty_iff, mem_univ,
      forall_true_left]
    exact fun π hEq ↦ hσ ((permModify_eq_iff hS π σ).mp hEq).1

/-- Explicit real probability formula for `permModifyCondPMF S` on a monotone profile $S$. -/
theorem permModifyCondPMF_apply_toReal (σ : Equiv.Perm (Fin N)) :
    (permModifyCondPMF S σ).toReal =
      (if permModify S σ = σ then 1 else 0) *
        (∏ w : Fin K → Fin k, ((univ.filter (fun i : Fin N ↦ S i = w)).card.factorial : ℝ)) /
        (N.factorial : ℝ) := by
  classical
  have hsum : permModifyCondPMF S σ =
      ((univ.filter (fun π : Equiv.Perm (Fin N) ↦ permModify S π = σ)).card : ℝ≥0∞) *
        ENNReal.ofReal (N.factorial : ℝ)⁻¹ := by
    rw [permModifyCondPMF_def, PMF.map_apply, tsum_fintype]
    simp [IsProbDist.toPMF_apply, unifVec_apply, Fintype.card_perm, eq_comm (a := σ), ← sum_filter]
  rw [hsum, card_permModify_fiber hS σ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _)),
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_prod, div_eq_mul_inv]
  split_ifs <;> simp
end MonotoneProfile

section ModifyLaw
variable {k : ℕ} (p : Fin k → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (K N : ℕ)
/-- Marginal law of $\pi^{G(S)}$ under $S = \mathrm{sortedWords}(S_0)$ and uniform $\pi$. -/
noncomputable def permModifyPMF : PMF (Equiv.Perm (Fin N)) :=
  (wordTuplePMF p hp0 hp1 K N).bind fun S₀ ↦ permModifyCondPMF (sortedWords S₀)

lemma permModifyPMF_def : permModifyPMF p hp0 hp1 K N =
    (wordTuplePMF p hp0 hp1 K N).bind fun S₀ ↦ permModifyCondPMF (sortedWords S₀) := by rfl

/-- The marginal law `permModifyPMF` coincides with `iteratedInvBiasedRifflePMF`. -/
theorem permModifyPMF_eq_iteratedInvBiasedRifflePMF :
    permModifyPMF p hp0 hp1 K N = iteratedInvBiasedRifflePMF p hp0 hp1 K N := by
  rw [← PMF.bind_const (isProbDist_unifVec (α := Equiv.Perm (Fin N))).toPMF
      (iteratedInvBiasedRifflePMF p hp0 hp1 K N)]
  have hexch (α : Equiv.Perm (Fin N)) : iteratedInvBiasedRifflePMF p hp0 hp1 K N =
      (wordTuplePMF p hp0 hp1 K N).map (fun S₀ ↦ Tuple.sort (fun c ↦ toLex (S₀ (α c)))) := by
    rw [iteratedInvBiasedRifflePMF_def]
    conv_lhs => rw [← map_wordTuplePMF_comp_perm p hp0 hp1 K N α]
    rw [PMF.map_comp]; rfl
  rw [congrArg (PMF.bind _) (funext hexch), pmf_bind_map_comm, permModifyPMF_def]
  refine congrArg (PMF.bind (wordTuplePMF p hp0 hp1 K N)) (funext fun S₀ ↦ ?_)
  let e := (Equiv.inv (Equiv.Perm (Fin N))).trans (Equiv.mulRight (Tuple.sort fun c ↦ toLex (S₀ c)))
  have hunif : (isProbDist_unifVec (α := Equiv.Perm (Fin N))).toPMF.map e =
      (isProbDist_unifVec (α := Equiv.Perm (Fin N))).toPMF := by
    ext π; rw [pmf_map_equiv_apply]; simp [IsProbDist.toPMF_apply, unifVec_apply]
  rw [permModifyCondPMF_def]; conv_lhs => rw [← hunif]
  rw [PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun α ↦ congrArg Tuple.sort (funext fun c ↦ ?_))
  have hc : (e α)⁻¹ c = (Tuple.sort fun c ↦ toLex (S₀ c))⁻¹ (α c) := by
    change (α⁻¹ * _)⁻¹ c = _; simp [mul_inv_rev]
  rw [hc, sortedWords_def, Function.comp_apply, Equiv.Perm.coe_inv, Equiv.apply_symm_apply]

/-- Lalley's representation: $(\pi^{G(S)})^{-1}$ under $S = \mathrm{sortedWords}(S_0)$ and uniform
$\pi$ has exact law `iteratedBiasedRifflePMF`. -/
theorem inv_permModify_eq_iteratedBiasedRifflePMF :
    (permModifyPMF p hp0 hp1 K N).map (·⁻¹) = iteratedBiasedRifflePMF p hp0 hp1 K N := by
  rw [permModifyPMF_eq_iteratedInvBiasedRifflePMF, iteratedBiasedRifflePMF_def]

/-- Total-variation distance of $\pi^{G(S)}$ from uniform equals that of
`iteratedBiasedRifflePMF`. -/
theorem tvDistVec_permModify_eq :
    tvDistVec (fun σ ↦ (permModifyPMF p hp0 hp1 K N σ).toReal) unifVec =
      tvDistVec (fun σ ↦ (iteratedBiasedRifflePMF p hp0 hp1 K N σ).toReal) unifVec := by
  rw [← inv_permModify_eq_iteratedBiasedRifflePMF]
  have hinv (σ : Equiv.Perm (Fin N)) :
      ((permModifyPMF p hp0 hp1 K N).map (·⁻¹) σ).toReal =
        (permModifyPMF p hp0 hp1 K N σ⁻¹).toReal :=
    congrArg ENNReal.toReal (pmf_map_inv_apply _ σ)
  simp only [tvDistVec_apply, hinv]; congr 1
  simpa [unifVec_apply] using (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N)))
    fun τ ↦ |(permModifyPMF p hp0 hp1 K N τ).toReal - unifVec τ|).symm
end ModifyLaw
end ShuffleGraph

/-! ### 4. Concrete small-deck witnesses ($N = 2$ and $N = 3$) -/

section Witnesses
private lemma sort_finTwo_eq_swap_iff (a : Fin 2 → Fin 2) :
    Tuple.sort a = Equiv.swap 0 1 ↔ a = ![1, 0] := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ ?_⟩
  · have hm := Tuple.monotone_sort a (show (0 : Fin 2) ≤ 1 by decide)
    have hs := @Tuple.isStable_sort 2 (Fin 2) _ a 0 1 (by decide)
    rw [h] at hm hs
    have h10 : a 1 < a 0 := lt_of_le_of_ne hm fun hEq ↦ absurd (hs hEq) (by decide)
    have ha0 := (a 0).isLt; have ha1 := (a 1).isLt; fin_cases i <;> simp <;> omega
  · subst h; symm; rw [Tuple.eq_sort_iff]
    exact ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      fun i j hij hEq ↦ by fin_cases i <;> fin_cases j <;> simp at hij hEq ⊢⟩

/-- Concrete `[Nontrivial]` witness on $N = 2$: under bias $(1/3, 2/3)$, `biasedRifflePMF` gives
masses $7/9$ at `1` and $2/9$ at `Equiv.swap 0 1`, with TV distances $1/2$ and $5/18$. -/
private theorem witness_riffle_two :
    Nontrivial (Equiv.Perm (Fin 2)) ∧
    ∃ (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1),
      (biasedRifflePMF p hp0 hp1 2 1).toReal = 7 / 9 ∧
      (biasedRifflePMF p hp0 hp1 2 (Equiv.swap 0 1)).toReal = 2 / 9 ∧
      tvDistVec (fun σ ↦ (iteratedBiasedRifflePMF p hp0 hp1 1 2 σ).toReal) unifVec = 5 / 18 ∧
      tvDistVec (fun σ ↦ (iteratedBiasedRifflePMF p hp0 hp1 0 2 σ).toReal) unifVec = 1 / 2 := by
  let p : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 3 else 2 / 3
  have hp0 : ∀ i, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp1 : ∑ i, p i = 1 := by simp [p, Fin.sum_univ_two]; norm_num
  refine ⟨inferInstance, p, hp0, hp1, ?_⟩
  have hswap : (biasedRifflePMF p hp0 hp1 2 (Equiv.swap 0 1)).toReal = 2 / 9 := by
    classical
    have heq : biasedRifflePMF p hp0 hp1 2 (Equiv.swap 0 1) = wordPMF p hp0 hp1 2 ![1, 0] := by
      rw [biasedRifflePMF_def, pmf_map_inv_apply, Equiv.swap_inv, invBiasedRifflePMF_def,
        PMF.map_apply, tsum_fintype]
      simp [eq_comm (a := Equiv.swap (0 : Fin 2) 1), sort_finTwo_eq_swap_iff]
    rw [heq, wordPMF_apply]; simp [Fin.prod_univ_two, p]; norm_num
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have huniv : (univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by decide
  have hone : (biasedRifflePMF p hp0 hp1 2 1).toReal = 7 / 9 := by
    have hsum := PMF.sum_toReal_eq_one (biasedRifflePMF p hp0 hp1 2)
    rw [huniv, sum_pair hne, hswap] at hsum; linarith
  refine ⟨hone, hswap, ?_, ?_⟩
  · rw [iteratedBiasedRifflePMF_one, tvDistVec_apply, huniv, sum_pair hne, hone, hswap]
    simp [unifVec_apply, hcard]; norm_num
  · rw [iteratedBiasedRifflePMF_zero, tvDistVec_apply, huniv, sum_pair hne]
    simp [unifVec_apply, hcard, PMF.pure_apply, hne.symm]; norm_num

/-- Concrete `[Nontrivial]` witness on $N = 3$: `Equiv.swap 0 2` has probability $0$ under a single
binary shuffle, and for $S = (0, 0, 1)$, `permModify S` has fiber sizes $2$ at `Equiv.swap 1 2` and
$0$ at `Equiv.swap 0 1`. -/
private theorem witness_riffle_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    (∃ (p : Fin 2 → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1),
      (biasedRifflePMF p hp0 hp1 3 (Equiv.swap 0 2)).toReal = 0) ∧
    let S : Fin 3 → Fin 1 → Fin 2 := fun i _ ↦ if i.val < 2 then 0 else 1
    (univ.filter (fun π : Equiv.Perm (Fin 3) ↦ permModify S π = Equiv.swap 1 2)).card = 2 ∧
      (univ.filter (fun π : Equiv.Perm (Fin 3) ↦ permModify S π = Equiv.swap 0 1)).card = 0 := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hp0 : ∀ i, 0 ≤ p i := fun _ ↦ by norm_num
  have hp1 : ∑ i, p i = 1 := by simp [p]
  refine ⟨inferInstance, ⟨p, hp0, hp1, ?_⟩, ?_⟩
  · classical
    rw [biasedRifflePMF_def, pmf_map_inv_apply, Equiv.swap_inv, invBiasedRifflePMF_def,
      PMF.map_apply, tsum_fintype]
    have hno (a : Fin 3 → Fin 2) : Equiv.swap 0 2 ≠ Tuple.sort a := fun hEq ↦ by
      have hs := @Tuple.isStable_sort 3 (Fin 2) _ a; have hm := Tuple.monotone_sort a
      rw [← hEq] at hs hm
      have h01 : a 2 < a 1 := lt_of_le_of_ne (hm (show (0 : Fin 3) ≤ 1 by decide)) fun h ↦
        absurd (hs (show (0 : Fin 3) ≤ 1 by decide) h) (by decide)
      have h12 : a 1 < a 0 := lt_of_le_of_ne (hm (show (1 : Fin 3) ≤ 2 by decide)) fun h ↦
        absurd (hs (show (1 : Fin 3) ≤ 2 by decide) h) (by decide)
      have ha0 := (a 0).isLt; omega
    simp [hno]
  · intro S
    have hS : Monotone (fun i : Fin 3 ↦ toLex (S i)) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp at hij
      all_goals first | exact le_rfl |
        exact le_of_lt ⟨0, fun r hr ↦ (Fin.not_lt_zero r hr).elim, by decide⟩
    rw [card_permModify_fiber hS (Equiv.swap 1 2), card_permModify_fiber hS (Equiv.swap 0 1)]
    have hfix : permModify S (Equiv.swap 1 2) = Equiv.swap 1 2 :=
      (permModify_eq_self_iff hS _).mpr fun i j hij hEq ↦ by
        have h0 := congrFun hEq 0; fin_cases i <;> fin_cases j <;> simp [S] at hij h0 <;> decide
    have hnfix : ¬ (permModify S (Equiv.swap 0 1) = Equiv.swap 0 1) := fun h ↦ by
      have h01 := (permModify_eq_self_iff hS _).mp h (show (0 : Fin 3) ≤ 1 by decide) rfl
      revert h01; decide
    have hprod : (∏ w : Fin 1 → Fin 2,
        ((univ.filter (fun i : Fin 3 ↦ S i = w)).card).factorial) = 2 := by
      simp_rw [show ∀ (i : Fin 3) (w : Fin 1 → Fin 2), (S i = w) ↔ S i 0 = w 0 from fun i w ↦
        ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun r ↦ Subsingleton.elim r 0 ▸ h⟩]
      rw [← Equiv.prod_comp (Equiv.funUnique (Fin 1) (Fin 2)).symm]; decide
    simp [hfix, hnfix, hprod]

end Witnesses

end PaperLib.RiffleShuffle
