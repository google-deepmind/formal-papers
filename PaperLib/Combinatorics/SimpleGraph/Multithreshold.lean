module

public import PaperLib.Combinatorics.SimpleGraph.ThresholdGraph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multithreshold Graphs and Threshold Number

This module develops multithreshold graphs and the threshold number `Θ(G)` (`thresholdNumber`) on
canonical `SimpleGraph` carriers, generalizing classical threshold graphs (`IsThresholdGraph`):

1. **Threshold counts and `k`-threshold representations (`def:sg_multithreshold`)**:
   - `SimpleGraph.thresholdCount`, `SimpleGraph.IsKThresholdRep`, `SimpleGraph.IsKThresholdGraph`,
     `SimpleGraph.IsMultithresholdGraph`, and `SimpleGraph.thresholdNumber`, together with
     `@[simp]`, `_def`, `_iff`, interval/parity, tail/init/snoc, and complementary reflection laws.
2. **Perturbation and monotonicity (`prop:sg_multithreshold_perturbation`)**:
   - Strict finite-set boundary avoidance (`SimpleGraph.exists_strictMono_avoiding`,
     `SimpleGraph.IsKThresholdGraph.exists_strict_avoiding`) preserving threshold counts and ranks,
     threshold appending (`SimpleGraph.IsKThresholdRep.snoc_large`), and upward monotonicity in `k`
     (`SimpleGraph.IsKThresholdGraph.mono`).
3. **Hereditary closure and invariance (`prop:sg_multithreshold_hereditary`)**:
   - Pullback along induced graph embeddings (`SimpleGraph.Embedding.isKThresholdGraph`,
     `SimpleGraph.IsKThresholdGraph.induce`), isomorphism invariance
     (`SimpleGraph.Iso.isKThresholdGraph_iff`, `SimpleGraph.Iso.thresholdNumber_eq`), and induced
     monotonicity of `SimpleGraph.thresholdNumber`.
4. **Finiteness bound and small-`k` classification (`thm:sg_multithreshold_upper_bound`,
   `thm:sg_multithreshold_small_k`)**:
   - Jamison–Sprague's quadratic upper bound (`SimpleGraph.exists_isKThresholdGraph_le_choose_two`,
     `SimpleGraph.IsMultithresholdGraph.of_finite`,
     `SimpleGraph.thresholdNumber_le_card_choose_two`), exact characterization of `0`- and
     `1`-threshold graphs (`SimpleGraph.isKThresholdGraph_zero_iff`,
     `SimpleGraph.isKThresholdGraph_one_iff_isThresholdGraph`), and exact formulas for `⊥` and `⊤`.
5. **Jamison–Sprague complement dichotomy (`thm:sg_multithreshold_complement`)**:
   - Odd and even complement representation bounds (`SimpleGraph.IsKThresholdGraph.compl_of_odd`,
     `SimpleGraph.IsKThresholdGraph.compl_succ_of_even`), equality of halves
     `Gᶜ.thresholdNumber / 2 = G.thresholdNumber / 2`, and the exact complement dichotomy
     `Gᶜ.thresholdNumber = G.thresholdNumber` or `{G.thresholdNumber, Gᶜ.thresholdNumber}` =
     `{2m, 2m + 1}`.
6. **Concrete witnesses and separations (`rem:sg_multithreshold_witnesses`)**:
   - Exact threshold numbers on `Fin 4`: `⊥` (`0`), `⊤` (`1`), `diamondGraph` (`1`), `pathGraph 4`
     (`2`), `cycleGraph 4` (`2`), and `(cycleGraph 4)ᶜ` (`2`).

## Main declarations

* `SimpleGraph.thresholdCount`, `SimpleGraph.IsKThresholdRep`, `SimpleGraph.IsKThresholdGraph`,
  `SimpleGraph.IsMultithresholdGraph`, `SimpleGraph.thresholdNumber`
* `SimpleGraph.exists_strictMono_avoiding`, `SimpleGraph.IsKThresholdGraph.exists_strict_avoiding`,
  `SimpleGraph.IsKThresholdGraph.mono`
* `SimpleGraph.Embedding.isKThresholdGraph`, `SimpleGraph.Iso.thresholdNumber_eq`,
  `SimpleGraph.thresholdNumber_anti`
* `SimpleGraph.exists_isKThresholdGraph_le_choose_two`,
  `SimpleGraph.isKThresholdGraph_zero_iff`,
  `SimpleGraph.isKThresholdGraph_one_iff_isThresholdGraph`
* `SimpleGraph.IsKThresholdGraph.compl_of_odd`,
  `SimpleGraph.IsKThresholdGraph.compl_succ_of_even`,
  `SimpleGraph.thresholdNumber_compl_div_two`, `SimpleGraph.thresholdNumber_compl_dichotomy`,
  `SimpleGraph.thresholdNumber_compl_eq_or_pair`
* `SimpleGraph.thresholdNumber_diamondGraph`, `SimpleGraph.thresholdNumber_pathGraph_four`,
  `SimpleGraph.thresholdNumber_cycleGraph_four`, `SimpleGraph.thresholdNumber_compl_cycleGraph_four`

## References

* Teeradej Kittipassorn, Thanaporn Sumalroj, *Multithreshold multipartite graphs with small
  parts*, arXiv:2212.00745 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section Definitions

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The number of threshold entries `θ i` with `θ i ≤ x`. -/
@[expose]
noncomputable def thresholdCount {k : ℕ} (θ : Fin k → ℝ) (x : ℝ) : ℕ :=
  (@Finset.filter (Fin k) (fun i ↦ θ i ≤ x) (fun _ ↦ Classical.propDecidable _)
    Finset.univ).card

/-- Evaluates `SimpleGraph.thresholdCount` with any decidable predicate instance. -/
theorem thresholdCount_eq_card_filter {k : ℕ} (θ : Fin k → ℝ) (x : ℝ)
    [DecidablePred fun i : Fin k ↦ θ i ≤ x] :
    thresholdCount θ x = (Finset.univ.filter fun i : Fin k ↦ θ i ≤ x).card := by
  unfold thresholdCount
  congr! 2

@[simp]
theorem thresholdCount_zero (θ : Fin 0 → ℝ) (x : ℝ) : thresholdCount θ x = 0 := by
  classical
  simp [thresholdCount_eq_card_filter]

@[simp]
theorem thresholdCount_le {k : ℕ} (θ : Fin k → ℝ) (x : ℝ) : thresholdCount θ x ≤ k := by
  classical
  rw [thresholdCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)

theorem thresholdCount_mono {k : ℕ} (θ : Fin k → ℝ) {x y : ℝ} (hxy : x ≤ y) :
    thresholdCount θ x ≤ thresholdCount θ y := by
  classical
  simp only [thresholdCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans hxy

theorem thresholdCount_eq_of_le_of_le_of_eq {k : ℕ} (θ : Fin k → ℝ) {x y z : ℝ}
    (hxz : x ≤ z) (hzy : z ≤ y) (hxy : thresholdCount θ x = thresholdCount θ y) :
    thresholdCount θ z = thresholdCount θ x :=
  le_antisymm (hxy ▸ thresholdCount_mono θ hzy) (thresholdCount_mono θ hxz)

theorem thresholdCount_eq_zero_iff {k : ℕ} {θ : Fin k → ℝ} {x : ℝ} :
    thresholdCount θ x = 0 ↔ ∀ i, x < θ i := by
  classical
  rw [thresholdCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, not_le, true_implies]

theorem thresholdCount_eq_card_iff {k : ℕ} {θ : Fin k → ℝ} {x : ℝ} :
    thresholdCount θ x = k ↔ ∀ i, θ i ≤ x := by
  classical
  rw [thresholdCount_eq_card_filter]
  constructor
  · intro h i
    by_contra hi
    have hsub : (Finset.univ.filter fun j : Fin k ↦ θ j ≤ x) ⊆ Finset.univ.erase i := by
      intro j hj
      have hj' : θ j ≤ x := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun hij ↦ hi (hij ▸ hj'), Finset.mem_univ j⟩
    have h1 := Finset.card_le_card hsub
    have h2 : (Finset.univ.erase i).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hpos : 0 < k := i.pos
    omega
  · intro h
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ θ i ≤ x) = Finset.univ := by
      ext i
      simp [h i]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]

@[simp]
theorem thresholdCount_one_iff (θ : Fin 1 → ℝ) (x : ℝ) :
    Odd (thresholdCount θ x) ↔ θ 0 ≤ x := by
  classical
  by_cases h : θ 0 ≤ x
  · have hpos : thresholdCount θ x = 1 := thresholdCount_eq_card_iff.mpr fun i ↦ by
      fin_cases i; exact h
    simp [hpos, h]
  · have hz : thresholdCount θ x = 0 := thresholdCount_eq_zero_iff.mpr fun i ↦ by
      fin_cases i; exact lt_of_not_ge h
    simp [hz, h]

theorem thresholdCount_comp_equiv {k : ℕ} (θ : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (x : ℝ) :
    thresholdCount (θ ∘ e) x = thresholdCount θ x := by
  classical
  simp only [thresholdCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ e i) (fun _ hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ e.injective h) fun j hj ↦ ?_
  refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
  simpa using hj

theorem thresholdCount_tail_of_le {k : ℕ} {θ : Fin (k + 1) → ℝ} {x : ℝ} (h0 : θ 0 ≤ x) :
    thresholdCount θ x = thresholdCount (Fin.tail θ) x + 1 := by
  classical
  simp only [thresholdCount_eq_card_filter]
  rw [Fin.univ_succ, Finset.filter_cons]
  simp only [h0, ↓reduceIte, Finset.card_cons, Finset.filter_map, Finset.card_map]
  rfl

theorem thresholdCount_tail_of_lt {k : ℕ} {θ : Fin (k + 1) → ℝ} {x : ℝ} (h0 : x < θ 0) :
    thresholdCount θ x = thresholdCount (Fin.tail θ) x := by
  classical
  simp only [thresholdCount_eq_card_filter]
  rw [Fin.univ_succ, Finset.filter_cons]
  simp only [not_le_of_gt h0, ↓reduceIte, Finset.filter_map, Finset.card_map]
  rfl

theorem thresholdCount_init_of_lt {k : ℕ} {θ : Fin (k + 1) → ℝ} {x : ℝ}
    (hlast : x < θ (Fin.last k)) :
    thresholdCount θ x = thresholdCount (Fin.init θ) x := by
  classical
  simp only [thresholdCount_eq_card_filter]
  refine Finset.card_bij (fun i hi ↦ ?_) ?_ ?_ ?_
  · exact ⟨i.val, by
      have hi_le : i.val ≤ k := Nat.lt_succ_iff.mp i.isLt
      rcases hi_le.eq_or_lt with h | h
      · have heq : i = Fin.last k := Fin.ext h
        exact absurd (heq ▸ hlast) (not_lt_of_ge (Finset.mem_filter.mp hi).2)
      · exact h⟩
  · intro i hi
    have hi' : θ i ≤ x := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [Fin.init] using hi'
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (congrArg (Fin.val (n := k)) heq)
  · intro j hj
    have hj' : θ j.castSucc ≤ x := by simpa [Fin.init] using (Finset.mem_filter.mp hj).2
    exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, Fin.ext rfl⟩

theorem thresholdCount_snoc_of_lt {k : ℕ} (θ : Fin k → ℝ) {a x : ℝ} (hx : x < a) :
    thresholdCount (Fin.snoc θ a) x = thresholdCount θ x := by
  rw [thresholdCount_init_of_lt (by simpa [Fin.snoc_last] using hx), Fin.init_snoc]

theorem thresholdCount_neg_rev {k : ℕ} {θ : Fin k → ℝ} {x : ℝ} (havoid : ∀ i, x ≠ θ i) :
    thresholdCount (fun i ↦ -θ i.rev) (-x) + thresholdCount θ x = k := by
  classical
  simp only [thresholdCount_eq_card_filter]
  have hlt : (Finset.univ.filter fun i : Fin k ↦ -θ i.rev ≤ -x).card =
      (Finset.univ.filter fun j : Fin k ↦ x < θ j).card := by
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) fun j hj ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_le_neg_iff] at hi ⊢
      exact lt_of_le_of_ne hi (havoid i.rev)
    · refine ⟨j.rev, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev, neg_le_neg_iff] at hj ⊢
      exact hj.le
  have hcompl : (Finset.univ.filter fun j : Fin k ↦ x < θ j) =
      (Finset.univ.filter fun j : Fin k ↦ θ j ≤ x)ᶜ := by
    ext j
    simp [not_le]
  rw [hlt, hcompl, Finset.card_compl, Fintype.card_fin]
  have hle : (Finset.univ.filter fun j : Fin k ↦ θ j ≤ x).card ≤ k :=
    (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin k)
  omega

theorem lt_thresholdCount_iff_apply_le {k : ℕ} {θ : Fin k → ℝ} (hθ : Monotone θ)
    {j : Fin k} {x : ℝ} :
    j.val < thresholdCount θ x ↔ θ j ≤ x := by
  classical
  rw [thresholdCount_eq_card_filter]
  exact Tuple.lt_card_le_iff_apply_le_of_monotone hθ

theorem thresholdCount_le_iff_lt_apply {k : ℕ} {θ : Fin k → ℝ} (hθ : Monotone θ)
    {j : Fin k} {x : ℝ} :
    thresholdCount θ x ≤ j.val ↔ x < θ j := by
  rw [← not_lt, lt_thresholdCount_iff_apply_le hθ, not_le]

theorem thresholdCount_eq_iff_of_monotone {k : ℕ} {θ : Fin k → ℝ} (hθ : Monotone θ)
    {m : ℕ} (hm : m ≤ k) {x : ℝ} :
    thresholdCount θ x = m ↔
      (∀ i : Fin k, i.val < m → θ i ≤ x) ∧ (∀ i : Fin k, m ≤ i.val → x < θ i) := by
  constructor
  · intro heq
    subst heq
    exact ⟨fun i hi ↦ (lt_thresholdCount_iff_apply_le hθ).mp hi,
      fun i hi ↦ (thresholdCount_le_iff_lt_apply hθ).mp hi⟩
  · rintro ⟨h1, h2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : thresholdCount θ x < k := lt_of_lt_of_le hlt hm
      exact not_lt_of_ge (h1 ⟨thresholdCount θ x, hle⟩ hlt)
        ((thresholdCount_le_iff_lt_apply hθ).mp le_rfl)
    · have hle : m < k := lt_of_lt_of_le hgt (thresholdCount_le θ x)
      exact not_lt_of_ge ((lt_thresholdCount_iff_apply_le hθ).mp hgt) (h2 ⟨m, hle⟩ le_rfl)

theorem odd_thresholdCount_iff_exists {k : ℕ} {θ : Fin k → ℝ} (hθ : Monotone θ) {x : ℝ} :
    Odd (thresholdCount θ x) ↔
      ∃ (j : ℕ) (hj : 2 * j < k), θ ⟨2 * j, hj⟩ ≤ x ∧
        ∀ hj' : 2 * j + 1 < k, x < θ ⟨2 * j + 1, hj'⟩ := by
  constructor
  · rintro ⟨j, hj⟩
    have hlt : 2 * j < k := by
      have hle : thresholdCount θ x ≤ k := thresholdCount_le θ x
      omega
    refine ⟨j, hlt, (lt_thresholdCount_iff_apply_le hθ).mp (by dsimp only; omega), fun hj' ↦ ?_⟩
    exact (thresholdCount_le_iff_lt_apply hθ).mp (by dsimp only; omega)
  · rintro ⟨j, hj, hlo, hhi⟩
    have h1 : ∀ i : Fin k, i.val < 2 * j + 1 → θ i ≤ x := fun i hi ↦
      (hθ (Fin.le_def.mpr (by dsimp; omega))).trans hlo
    have h2 : ∀ i : Fin k, 2 * j + 1 ≤ i.val → x < θ i := by
      intro i hi
      by_cases hk : 2 * j + 1 < k
      · exact lt_of_lt_of_le (hhi hk) (hθ (Fin.le_def.mpr hi))
      · omega
    have heq : thresholdCount θ x = 2 * j + 1 :=
      (thresholdCount_eq_iff_of_monotone hθ (by omega)).mpr ⟨h1, h2⟩
    exact ⟨j, heq⟩

/-- A `k`-threshold representation `(r, θ)` of a simple graph `G`: `θ` is strictly increasing and
distinct vertices `u ≠ v` are adjacent if and only if `thresholdCount θ (r u + r v)` is odd. -/
structure IsKThresholdRep (G : SimpleGraph V) (k : ℕ) (r : V → ℝ) (θ : Fin k → ℝ) : Prop where
  /-- The threshold tuple `θ` is strictly increasing. -/
  strictMono : StrictMono θ
  /-- Adjacency coincides with oddness of `thresholdCount θ (r u + r v)` on distinct vertices. -/
  adj_iff : ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ Odd (thresholdCount θ (r u + r v)))

theorem isKThresholdRep_iff (G : SimpleGraph V) (k : ℕ) (r : V → ℝ) (θ : Fin k → ℝ) :
    G.IsKThresholdRep k r θ ↔
      StrictMono θ ∧ ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ Odd (thresholdCount θ (r u + r v))) :=
  ⟨fun h ↦ ⟨h.strictMono, h.adj_iff⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Predicate expressing that `G` admits a `k`-threshold representation. -/
@[expose]
def IsKThresholdGraph (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (r : V → ℝ) (θ : Fin k → ℝ), G.IsKThresholdRep k r θ

theorem isKThresholdGraph_def (G : SimpleGraph V) (k : ℕ) :
    G.IsKThresholdGraph k = ∃ (r : V → ℝ) (θ : Fin k → ℝ), G.IsKThresholdRep k r θ := rfl

theorem isKThresholdGraph_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsKThresholdGraph k ↔ ∃ (r : V → ℝ) (θ : Fin k → ℝ), G.IsKThresholdRep k r θ := Iff.rfl

/-- Predicate expressing that `G` is a `k`-threshold graph for some `k : ℕ`. -/
@[expose]
def IsMultithresholdGraph (G : SimpleGraph V) : Prop :=
  ∃ k, G.IsKThresholdGraph k

theorem isMultithresholdGraph_def (G : SimpleGraph V) :
    G.IsMultithresholdGraph = ∃ k, G.IsKThresholdGraph k := rfl

theorem isMultithresholdGraph_iff (G : SimpleGraph V) :
    G.IsMultithresholdGraph ↔ ∃ k, G.IsKThresholdGraph k := Iff.rfl

/-- The threshold number `Θ(G)` of a simple graph `G`: the smallest `k` for which `G` is a
`k`-threshold graph (defaulting to `0` if `G` is not multithreshold). -/
@[expose]
noncomputable def thresholdNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsKThresholdGraph k}

theorem thresholdNumber_def (G : SimpleGraph V) :
    G.thresholdNumber = sInf {k : ℕ | G.IsKThresholdGraph k} := rfl

end Definitions

section PerturbationAndMonotonicity

variable {V : Type*} {G : SimpleGraph V}

/-- Given any finite set `s : Finset ℝ` and strictly increasing `θ : Fin k → ℝ`, there exists a
strictly increasing perturbation `θ'` missing every element of `s` while preserving `θ i ≤ x` for
all `x ∈ s` and all `i`. -/
theorem exists_strictMono_avoiding {k : ℕ} {θ : Fin k → ℝ} (hθ : StrictMono θ) (s : Finset ℝ) :
    ∃ θ' : Fin k → ℝ, StrictMono θ' ∧ (∀ x ∈ s, ∀ i, x ≠ θ' i) ∧
      ∀ x ∈ s, ∀ i, θ' i ≤ x ↔ θ i ≤ x := by
  classical
  let diffs : Finset ℝ :=
    ((Finset.univ ×ˢ s).image fun p : Fin k × ℝ ↦ θ p.1 - p.2).filter (0 < ·)
  let δ : ℝ := if h : diffs.Nonempty then diffs.min' h else 1
  have hδ : 0 < δ := by
    by_cases h : diffs.Nonempty
    · simp only [δ, h, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem diffs h)).2
    · simp only [δ, h, ↓reduceDIte]
      exact zero_lt_one
  let ε : ℝ := δ / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  let θ' : Fin k → ℝ := fun i ↦ θ i - ((k - i.val : ℕ) : ℝ) * ε
  have hk_bound : ∀ i : Fin k, ((k - i.val : ℕ) : ℝ) * ε < δ := by
    intro i
    have hle : ((k - i.val : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k i.val
    have hk_lt : (k : ℝ) * ε < δ / 2 := by
      dsimp only [ε]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hi_le : ((k - i.val : ℕ) : ℝ) * ε ≤ (k : ℝ) * ε :=
      mul_le_mul_of_nonneg_right hle hε.le
    linarith
  refine ⟨θ', ?_, ?_, ?_⟩
  · intro i j hij
    have hij_nat : i.val < j.val := Fin.lt_def.mp hij
    have hlt_sub : k - j.val < k - i.val := Nat.sub_lt_sub_left i.isLt hij_nat
    have hlt_real : ((k - j.val : ℕ) : ℝ) * ε < ((k - i.val : ℕ) : ℝ) * ε := by
      gcongr
    have hlt_θ : θ i < θ j := hθ hij
    dsimp only [θ']
    linarith
  · intro x hx i
    by_cases hle : θ i ≤ x
    · have hpos_shift : 0 < ((k - i.val : ℕ) : ℝ) * ε := by
        have hpos_diff : (0 : ℝ) < (k - i.val : ℕ) := by
          exact_mod_cast Nat.sub_pos_of_lt i.isLt
        positivity
      dsimp only [θ']
      linarith
    · have hlt : x < θ i := lt_of_not_ge hle
      have hmem : θ i - x ∈ diffs := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩,
          sub_pos.mpr hlt⟩
      have hne : diffs.Nonempty := ⟨θ i - x, hmem⟩
      have hδ_le : δ ≤ θ i - x := by
        simpa only [δ, hne, ↓reduceDIte] using Finset.min'_le diffs (θ i - x) hmem
      have hshift := hk_bound i
      dsimp only [θ']
      linarith
  · intro x hx i
    by_cases hle : θ i ≤ x
    · have hpos_shift : 0 ≤ ((k - i.val : ℕ) : ℝ) * ε := by positivity
      have hle' : θ' i ≤ x := by dsimp only [θ']; linarith
      exact ⟨fun _ ↦ hle, fun _ ↦ hle'⟩
    · have hlt : x < θ i := lt_of_not_ge hle
      have hmem : θ i - x ∈ diffs := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(i, x), Finset.mem_product.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩,
          sub_pos.mpr hlt⟩
      have hne : diffs.Nonempty := ⟨θ i - x, hmem⟩
      have hδ_le : δ ≤ θ i - x := by
        simpa only [δ, hne, ↓reduceDIte] using Finset.min'_le diffs (θ i - x) hmem
      have hshift := hk_bound i
      have hlt' : x < θ' i := by dsimp only [θ']; linarith
      exact ⟨fun h ↦ absurd h (not_le_of_gt hlt'), fun h ↦ absurd h hle⟩

/-- On a finite vertex type, any `k`-threshold representation can be perturbed (keeping the same
`k` and vertex ranks `r`) so that no pairwise rank sum `r u + r v` (`u ≠ v`) equals any threshold
`θ' i`. -/
theorem IsKThresholdGraph.exists_strict_avoiding [Finite V] {k : ℕ} (hG : G.IsKThresholdGraph k) :
    ∃ (r : V → ℝ) (θ : Fin k → ℝ),
      G.IsKThresholdRep k r θ ∧ ∀ ⦃u v : V⦄, u ≠ v → ∀ i, r u + r v ≠ θ i := by
  classical
  let _ := Fintype.ofFinite V
  rcases hG with ⟨r, θ, hrep⟩
  let s : Finset ℝ := Finset.univ.offDiag.image fun p : V × V ↦ r p.1 + r p.2
  obtain ⟨θ', hmono', havoid', heqv⟩ := exists_strictMono_avoiding hrep.strictMono s
  refine ⟨r, θ', ⟨hmono', fun u v huv ↦ ?_⟩, fun u v huv i heq ↦ ?_⟩
  · have hmem : r u + r v ∈ s :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u,
        Finset.mem_univ v, huv⟩, rfl⟩
    have hcount : thresholdCount θ' (r u + r v) = thresholdCount θ (r u + r v) := by
      simp only [thresholdCount_eq_card_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact heqv (r u + r v) hmem i
    rw [hcount]
    exact hrep.adj_iff huv
  · have hmem : r u + r v ∈ s :=
      Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u,
        Finset.mem_univ v, huv⟩, rfl⟩
    exact havoid' (r u + r v) hmem i heq

/-- Appending one threshold strictly above all existing thresholds and all pairwise rank sums
upgrades a `k`-threshold representation of a finite graph to a `(k + 1)`-threshold representation
with the same ranks. -/
theorem IsKThresholdRep.snoc_large [Finite V] {k : ℕ} {r : V → ℝ} {θ : Fin k → ℝ}
    (hrep : G.IsKThresholdRep k r θ) :
    ∃ a : ℝ, G.IsKThresholdRep (k + 1) r (Fin.snoc θ a) ∧
      ∀ ⦃u v : V⦄, u ≠ v → r u + r v < a := by
  classical
  let _ := Fintype.ofFinite V
  let vals : Finset ℝ :=
    (Finset.univ.image θ) ∪ (Finset.univ.offDiag.image fun p : V × V ↦ r p.1 + r p.2)
  let a : ℝ := if h : vals.Nonempty then vals.max' h + 1 else 1
  have hlt_val : ∀ x ∈ vals, x < a := by
    intro x hx
    have hne : vals.Nonempty := ⟨x, hx⟩
    have hle : x ≤ vals.max' hne := Finset.le_max' vals x hx
    simp only [a, hne, ↓reduceDIte]
    linarith
  have hθa : ∀ i : Fin k, θ i < a := fun i ↦
    hlt_val (θ i) (Finset.mem_union_left _ (Finset.mem_image_of_mem θ (Finset.mem_univ i)))
  have hva : ∀ ⦃u v : V⦄, u ≠ v → r u + r v < a := fun u v huv ↦
    hlt_val (r u + r v) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u,
        Finset.mem_univ v, huv⟩, rfl⟩))
  refine ⟨a, ⟨?_, fun u v huv ↦ ?_⟩, hva⟩
  · intro i j hij
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hj_lt | hj_eq
    · have hi_lt : i.val < k := (Fin.lt_def.mp hij).trans hj_lt
      have hi_eq : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      have hj_eq' : j = Fin.castSucc ⟨j.val, hj_lt⟩ := Fin.ext rfl
      rw [hi_eq, hj_eq', Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hrep.strictMono (Fin.lt_def.mpr (Fin.lt_def.mp hij))
    · have hj_last : j = Fin.last k := Fin.ext hj_eq
      have hi_lt : i.val < k := by
        have := Fin.lt_def.mp hij
        omega
      have hi_eq : i = Fin.castSucc ⟨i.val, hi_lt⟩ := Fin.ext rfl
      rw [hi_eq, hj_last, Fin.snoc_castSucc, Fin.snoc_last]
      exact hθa ⟨i.val, hi_lt⟩
  · rw [thresholdCount_snoc_of_lt θ (hva huv)]
    exact hrep.adj_iff huv

/-- On a finite vertex type, being a `k`-threshold graph is monotone in `k`. -/
theorem IsKThresholdGraph.mono [Finite V] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hG : G.IsKThresholdGraph k₁) : G.IsKThresholdGraph k₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hG
  | succ d ih =>
    rcases ih (Nat.le_add_right k₁ d) with ⟨r, θ, hrep⟩
    obtain ⟨a, hrep', _⟩ := hrep.snoc_large
    exact ⟨r, Fin.snoc θ a, hrep'⟩

end PerturbationAndMonotonicity

section HereditaryAndUpperBound

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pulling back a `k`-threshold representation along an induced graph embedding `f : G ↪g H`
gives a `k`-threshold representation of `G` with the same thresholds `θ`. -/
theorem IsKThresholdRep.comp_embedding {k : ℕ} {r : W → ℝ} {θ : Fin k → ℝ}
    (hrep : H.IsKThresholdRep k r θ) (f : G ↪g H) :
    G.IsKThresholdRep k (r ∘ f) θ where
  strictMono := hrep.strictMono
  adj_iff u v huv := by
    rw [← f.map_adj_iff]
    exact hrep.adj_iff (f.injective.ne huv)

/-- Induced graph embeddings preserve `k`-threshold representability backward. -/
theorem Embedding.isKThresholdGraph {k : ℕ} (f : G ↪g H) (hH : H.IsKThresholdGraph k) :
    G.IsKThresholdGraph k := by
  rcases hH with ⟨r, θ, hrep⟩
  exact ⟨r ∘ f, θ, hrep.comp_embedding f⟩

/-- Every induced subgraph of a `k`-threshold graph is a `k`-threshold graph. -/
theorem IsKThresholdGraph.induce {k : ℕ} (hG : G.IsKThresholdGraph k) (S : Set V) :
    (G.induce S).IsKThresholdGraph k :=
  (Embedding.induce S).isKThresholdGraph hG

/-- Being a `k`-threshold graph is invariant under graph isomorphism. -/
theorem Iso.isKThresholdGraph_iff {k : ℕ} (e : G ≃g H) :
    G.IsKThresholdGraph k ↔ H.IsKThresholdGraph k :=
  ⟨e.symm.toEmbedding.isKThresholdGraph, e.toEmbedding.isKThresholdGraph⟩

theorem thresholdNumber_le_of_isKThresholdGraph {k : ℕ} (hG : G.IsKThresholdGraph k) :
    G.thresholdNumber ≤ k :=
  Nat.sInf_le hG

theorem IsMultithresholdGraph.isKThresholdGraph_thresholdNumber (hG : G.IsMultithresholdGraph) :
    G.IsKThresholdGraph G.thresholdNumber :=
  Nat.sInf_mem (show ({k : ℕ | G.IsKThresholdGraph k}).Nonempty from hG)

theorem IsMultithresholdGraph.of_embedding (f : G ↪g H) (hH : H.IsMultithresholdGraph) :
    G.IsMultithresholdGraph := by
  rcases hH with ⟨k, hk⟩
  exact ⟨k, f.isKThresholdGraph hk⟩

theorem thresholdNumber_anti (f : G ↪g H) (hH : H.IsMultithresholdGraph) :
    G.thresholdNumber ≤ H.thresholdNumber :=
  thresholdNumber_le_of_isKThresholdGraph
    (f.isKThresholdGraph hH.isKThresholdGraph_thresholdNumber)

/-- Graph isomorphisms preserve `SimpleGraph.thresholdNumber` unconditionally. -/
theorem Iso.thresholdNumber_eq (e : G ≃g H) : G.thresholdNumber = H.thresholdNumber := by
  simp only [thresholdNumber_def]
  congr 1
  ext k
  exact e.isKThresholdGraph_iff

private lemma three_pow_add_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (h1 : a₁ < b₁) (h2 : a₂ < b₂) :
    3 ^ a₁ + 3 ^ b₁ = 3 ^ a₂ + 3 ^ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun hsum_nat ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha1_le : 3 ^ a₁ < 3 ^ b₁ := Nat.pow_lt_pow_right (by norm_num) h1
      have hb_le : 3 ^ (b₁ + 1) ≤ 3 ^ b₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have hpow : 3 ^ (b₁ + 1) = 3 * 3 ^ b₁ := by rw [Nat.pow_succ, mul_comm]
      have hpow_pos : 0 < 3 ^ a₂ := by positivity
      omega
    · have ha2_le : 3 ^ a₂ < 3 ^ b₂ := Nat.pow_lt_pow_right (by norm_num) h2
      have hb_le : 3 ^ (b₂ + 1) ≤ 3 ^ b₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have hpow : 3 ^ (b₂ + 1) = 3 * 3 ^ b₂ := by rw [Nat.pow_succ, mul_comm]
      have hpow_pos : 0 < 3 ^ a₁ := by positivity
      omega
  have ha_eq : a₁ = a₂ := by
    have hpow_a : 3 ^ a₁ = 3 ^ a₂ := by rw [hb_eq] at hsum_nat; omega
    exact Nat.pow_right_injective (by norm_num) hpow_a
  exact ⟨ha_eq, hb_eq⟩

private lemma three_pow_pair_sum_inj {n : ℕ} :
    Set.InjOn (fun s : Finset (Fin n) ↦ ∑ i ∈ s, (3 : ℝ) ^ (i : ℕ))
      (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))) := by
  intro s₁ hs₁ s₂ hs₂ hsum
  have h1 : s₁.card = 2 := (Finset.mem_powersetCard.mp hs₁).2
  have h2 : s₂.card = 2 := (Finset.mem_powersetCard.mp hs₂).2
  obtain ⟨a₁, b₁, hab₁, hs1_eq⟩ := Finset.card_eq_two.mp h1
  obtain ⟨a₂, b₂, hab₂, hs2_eq⟩ := Finset.card_eq_two.mp h2
  let lo₁ := min a₁ b₁
  let hi₁ := max a₁ b₁
  let lo₂ := min a₂ b₂
  let hi₂ := max a₂ b₂
  have hlt₁ : lo₁.val < hi₁.val := by
    rcases lt_or_gt_of_ne hab₁ with h | h
    · simpa [lo₁, hi₁, min_eq_left h.le, max_eq_right h.le] using Fin.lt_def.mp h
    · simpa [lo₁, hi₁, min_eq_right h.le, max_eq_left h.le] using Fin.lt_def.mp h
  have hlt₂ : lo₂.val < hi₂.val := by
    rcases lt_or_gt_of_ne hab₂ with h | h
    · simpa [lo₂, hi₂, min_eq_left h.le, max_eq_right h.le] using Fin.lt_def.mp h
    · simpa [lo₂, hi₂, min_eq_right h.le, max_eq_left h.le] using Fin.lt_def.mp h
  have hs1_pair : s₁ = {lo₁, hi₁} := by
    rcases le_total a₁ b₁ with h | h
    · simpa [lo₁, hi₁, min_eq_left h, max_eq_right h] using hs1_eq
    · simpa [lo₁, hi₁, min_eq_right h, max_eq_left h, Finset.pair_comm] using hs1_eq
  have hs2_pair : s₂ = {lo₂, hi₂} := by
    rcases le_total a₂ b₂ with h | h
    · simpa [lo₂, hi₂, min_eq_left h, max_eq_right h] using hs2_eq
    · simpa [lo₂, hi₂, min_eq_right h, max_eq_left h, Finset.pair_comm] using hs2_eq
  have hsum_nat : 3 ^ lo₁.val + 3 ^ hi₁.val = 3 ^ lo₂.val + 3 ^ hi₂.val := by
    have hsum1 : ∑ i ∈ s₁, (3 : ℝ) ^ (i : ℕ) = ((3 ^ lo₁.val + 3 ^ hi₁.val : ℕ) : ℝ) := by
      rw [hs1_pair, Finset.sum_pair (Fin.ne_of_lt hlt₁)]
      push_cast
      rfl
    have hsum2 : ∑ i ∈ s₂, (3 : ℝ) ^ (i : ℕ) = ((3 ^ lo₂.val + 3 ^ hi₂.val : ℕ) : ℝ) := by
      rw [hs2_pair, Finset.sum_pair (Fin.ne_of_lt hlt₂)]
      push_cast
      rfl
    exact Nat.cast_injective (R := ℝ) (hsum1 ▸ hsum2 ▸ hsum)
  obtain ⟨hlo, hhi⟩ := (three_pow_add_eq_iff hlt₁ hlt₂).mp hsum_nat
  rw [hs1_pair, hs2_pair, Fin.ext hlo, Fin.ext hhi]

private lemma odd_filter_flip_card {m : ℕ} (b : Fin m → Bool) :
    let flipAt : Fin m → Bool := fun i ↦
      if h : i.val = 0 then b i
      else b i != b ⟨i.val - 1, (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one).trans i.isLt⟩
    ∀ (j : ℕ) (hjm : j ≤ m),
      (Odd ((Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true).card) ↔
        ∃ hj : 0 < j, b ⟨j - 1, by omega⟩ = true) := by
  intro flipAt j hj
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hj_lt : j < m := hj
    have hj_le : j ≤ m := Nat.le_of_lt hj_lt
    have hdecomp : (Finset.univ.filter fun i : Fin m ↦ i.val < j + 1 ∧ flipAt i = true).card =
        (Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true).card +
          if flipAt ⟨j, hj_lt⟩ = true then 1 else 0 := by
      by_cases hfl : flipAt ⟨j, hj_lt⟩ = true
      · have hset : (Finset.univ.filter fun i : Fin m ↦ i.val < j + 1 ∧ flipAt i = true) =
            insert ⟨j, hj_lt⟩ (Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hi, hf⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact Or.inr ⟨h, hf⟩
            · exact Or.inl (Fin.ext h)
          · rintro (rfl | ⟨hi, hf⟩)
            · exact ⟨Nat.lt_succ_self j, hfl⟩
            · exact ⟨Nat.lt_succ_of_lt hi, hf⟩
        have hnot : (⟨j, hj_lt⟩ : Fin m) ∉
            Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true := by
          simp
        rw [hset, Finset.card_insert_of_notMem hnot]
        simp [hfl]
      · have hset : (Finset.univ.filter fun i : Fin m ↦ i.val < j + 1 ∧ flipAt i = true) =
            Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hf⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact ⟨h, hf⟩
            · exfalso
              have heq : i = ⟨j, hj_lt⟩ := Fin.ext h
              exact hfl (heq ▸ hf)
          · rintro ⟨hi, hf⟩
            exact ⟨Nat.lt_succ_of_lt hi, hf⟩
        rw [hset]
        simp [hfl]
    rw [hdecomp]
    simp only [Nat.succ_sub_one]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hzero : (Finset.univ.filter fun i : Fin m ↦ i.val < 0 ∧ flipAt i = true).card = 0 := by
        simp
      have hfl0 : flipAt ⟨0, hj_lt⟩ = b ⟨0, hj_lt⟩ := by simp [flipAt]
      rw [hzero, zero_add, hfl0]
      by_cases hb0 : b ⟨0, hj_lt⟩ = true
      · simp [hb0]
      · have hbf0 : b ⟨0, hj_lt⟩ = false := Bool.eq_false_iff.mpr hb0
        simp [hbf0]
    · have hih := ih hj_le
      have hfl_eq : flipAt ⟨j, hj_lt⟩ = (b ⟨j, hj_lt⟩ != b ⟨j - 1, by omega⟩) := by
        simp [flipAt, hj_pos.ne']
      rw [hfl_eq]
      have hih' : Odd (Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true).card ↔
          b ⟨j - 1, by omega⟩ = true := by
        simpa [hj_pos] using hih
      by_cases hb1 : b ⟨j - 1, by omega⟩ = true <;> by_cases hb2 : b ⟨j, hj_lt⟩ = true
      · simp only [hb1, hb2]
        simpa using hih'.mpr hb1
      · have hbf2 : b ⟨j, hj_lt⟩ = false := Bool.eq_false_iff.mpr hb2
        simp only [hb1, hbf2, Bool.false_bne, Bool.false_eq_true, ↓reduceIte,
          Nat.succ_pos, exists_true_left, iff_false]
        rw [Nat.not_odd_iff_even]
        exact (hih'.mpr hb1).add_one
      · have hbf1 : b ⟨j - 1, by omega⟩ = false := Bool.eq_false_iff.mpr hb1
        have hev : Even (Finset.univ.filter fun i : Fin m ↦ i.val < j ∧ flipAt i = true).card :=
          Nat.not_odd_iff_even.mp (mt hih'.mp hb1)
        simp only [hbf1, hb2, Bool.bne_false, ↓reduceIte, Nat.succ_pos, exists_true_left, iff_true]
        simpa [← Nat.not_odd_iff_even] using hev.add_one
      · have hbf1 : b ⟨j - 1, by omega⟩ = false := Bool.eq_false_iff.mpr hb1
        have hbf2 : b ⟨j, hj_lt⟩ = false := Bool.eq_false_iff.mpr hb2
        simp only [hbf1, hbf2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero,
          Nat.succ_pos, exists_true_left, iff_false]
        exact mt hih'.mp hb1

/-- **Jamison–Sprague finiteness bound**: every simple graph on a finite vertex type `V` admits a
`k`-threshold representation for some `k ≤ (Nat.card V).choose 2`. -/
theorem exists_isKThresholdGraph_le_choose_two [Finite V] (G : SimpleGraph V) :
    ∃ k ≤ (Nat.card V).choose 2, G.IsKThresholdGraph k := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  have hn : Nat.card V = n := by simpa using Nat.card_congr e
  rw [hn]
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  have hiso : G' ≃g G := {
    toEquiv := e.symm
    map_rel_iff' := Iff.rfl
  }
  let r : Fin n → ℝ := fun i ↦ (3 : ℝ) ^ (i : ℕ)
  let pairSum : Finset (Fin n) → ℝ := fun s ↦ ∑ i ∈ s, r i
  let P : Finset (Finset (Fin n)) := Finset.univ.powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    simp [P]
  let S : Finset ℝ := P.image pairSum
  have hS_card : S.card = n.choose 2 := by
    rw [← hP_card]
    exact Finset.card_image_of_injOn three_pow_pair_sum_inj
  let m : ℕ := S.card
  let val : Fin m ≃o S := S.orderIsoOfFin rfl
  let adjVal : Fin m → Bool := fun t ↦
    decide (∃ s ∈ P, pairSum s = (val t).val ∧ ∃ u ∈ s, ∃ v ∈ s, G'.Adj u v)
  let flipAt : Fin m → Bool := fun i ↦
    if h : i.val = 0 then adjVal i
    else adjVal i != adjVal ⟨i.val -
        1, (Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one).trans i.isLt⟩
  let T : Finset (Fin m) := Finset.univ.filter fun i ↦ flipAt i = true
  let k : ℕ := T.card
  have hk_le : k ≤ n.choose 2 := hS_card ▸ (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
  let eT : Fin k ≃o T := T.orderIsoOfFin rfl
  let θ : Fin k → ℝ := fun j ↦ (val (eT j).val).val
  have hθ_strict : StrictMono θ := fun j₁ j₂ hj ↦
    val.strictMono (Subtype.coe_lt_coe.mpr (eT.strictMono hj))
  refine ⟨k, hk_le, ?_⟩
  rw [← hiso.isKThresholdGraph_iff]
  refine ⟨r, θ, hθ_strict, fun u v huv ↦ ?_⟩
  have huv_mem : ({u, v} : Finset (Fin n)) ∈ P :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair huv⟩
  have hsum_eq : pairSum {u, v} = r u + r v := Finset.sum_pair huv
  have hmemS : r u + r v ∈ S := Finset.mem_image.mpr ⟨{u, v}, huv_mem, hsum_eq⟩
  let q : Fin m := val.symm ⟨r u + r v, hmemS⟩
  have hq_val : (val q).val = r u + r v := congrArg Subtype.val (val.apply_symm_apply _)
  have hcount_eq : thresholdCount θ (r u + r v) =
      (Finset.univ.filter fun i : Fin m ↦ i.val < q.val + 1 ∧ flipAt i = true).card := by
    rw [thresholdCount_eq_card_filter]
    refine Finset.card_bij (fun j _ ↦ (eT j).val) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_)
      (fun i hi ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have hle_val : (val (eT j).val).val ≤ (val q).val := hq_val ▸ hj
      have hle_m : (eT j).val ≤ q := val.strictMono.le_iff_le.mp hle_val
      have hf : flipAt (eT j).val = true := (Finset.mem_filter.mp (eT j).property).2
      exact ⟨Nat.lt_succ_of_le (Fin.le_def.mp hle_m), hf⟩
    · exact eT.injective (Subtype.ext h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.2⟩
      refine ⟨eT.symm ⟨i, hiT⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hq_val]
      have heq : (eT (eT.symm ⟨i, hiT⟩)).val = i := congrArg Subtype.val (eT.apply_symm_apply _)
      dsimp only [θ]
      rw [heq]
      exact val.strictMono.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hi.1))
  have hadj_iff : G'.Adj u v ↔ adjVal q = true := by
    simp only [adjVal, decide_eq_true_eq, hq_val]
    constructor
    · intro hadj
      exact ⟨{u, v}, huv_mem, hsum_eq, u, by simp, v, by simp, hadj⟩
    · rintro ⟨s, hsP, hs_eq, a, ha, b, hb, hadj⟩
      have hsub : s = {u, v} :=
        three_pow_pair_sum_inj hsP huv_mem (hs_eq.trans hsum_eq.symm)
      subst hsub
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd hadj (G'.loopless.irrefl _)
      · rw [Finset.mem_singleton] at hb'; subst hb'; exact hadj
      · rw [Finset.mem_singleton] at ha'; subst ha'; exact hadj.symm
      · rw [Finset.mem_singleton] at ha' hb'; subst ha' hb'
        exact absurd hadj (G'.loopless.irrefl _)
  rw [hcount_eq, odd_filter_flip_card adjVal (q.val + 1) q.isLt]
  simpa only [Nat.succ_pos, Nat.succ_sub_one, Fin.eta, exists_true_left] using hadj_iff

/-- Every finite simple graph is a multithreshold graph. -/
theorem IsMultithresholdGraph.of_finite [Finite V] (G : SimpleGraph V) :
    G.IsMultithresholdGraph := by
  obtain ⟨k, _, hk⟩ := exists_isKThresholdGraph_le_choose_two G
  exact ⟨k, hk⟩

/-- Every finite simple graph `G` admits a `G.thresholdNumber`-threshold representation. -/
theorem isKThresholdGraph_thresholdNumber [Finite V] (G : SimpleGraph V) :
    G.IsKThresholdGraph G.thresholdNumber :=
  (IsMultithresholdGraph.of_finite G).isKThresholdGraph_thresholdNumber

/-- **Jamison–Sprague upper bound**: `G.thresholdNumber ≤ (Nat.card V).choose 2` for every finite
simple graph `G`. -/
theorem thresholdNumber_le_card_choose_two [Finite V] (G : SimpleGraph V) :
    G.thresholdNumber ≤ (Nat.card V).choose 2 := by
  obtain ⟨k, hk_le, hk⟩ := exists_isKThresholdGraph_le_choose_two G
  exact (thresholdNumber_le_of_isKThresholdGraph hk).trans hk_le

theorem thresholdNumber_le_iff [Finite V] {k : ℕ} :
    G.thresholdNumber ≤ k ↔ G.IsKThresholdGraph k :=
  ⟨fun h ↦ G.isKThresholdGraph_thresholdNumber.mono h, thresholdNumber_le_of_isKThresholdGraph⟩

theorem le_thresholdNumber_iff (hG : G.IsMultithresholdGraph) {k : ℕ} :
    k ≤ G.thresholdNumber ↔ ∀ m < k, ¬ G.IsKThresholdGraph m := by
  constructor
  · intro h m hm hGm
    exact absurd (h.trans (thresholdNumber_le_of_isKThresholdGraph hGm)) (not_le_of_gt hm)
  · intro h
    by_contra hlt
    exact h G.thresholdNumber (lt_of_not_ge hlt) hG.isKThresholdGraph_thresholdNumber

theorem thresholdNumber_anti_of_finite [Finite W] (f : G ↪g H) :
    G.thresholdNumber ≤ H.thresholdNumber :=
  thresholdNumber_anti f (IsMultithresholdGraph.of_finite H)

end HereditaryAndUpperBound

section SmallKAndComplement

variable {V : Type*} {G : SimpleGraph V}

/-- `G` is a `0`-threshold graph if and only if `G = ⊥`. -/
theorem isKThresholdGraph_zero_iff : G.IsKThresholdGraph 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨r, θ, hrep⟩
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have hod : Odd (thresholdCount θ (r u + r v)) := (hrep.adj_iff hadj.ne).mp hadj
    rw [thresholdCount_zero] at hod
    exact Nat.not_odd_zero hod
  · rintro rfl
    refine ⟨fun _ ↦ 0, Fin.elim0, ⟨fun i ↦ i.elim0, fun u v _ ↦ ?_⟩⟩
    simp [Nat.not_odd_zero]

/-- The edgeless simple graph `⊥` is a `k`-threshold graph for every `k : ℕ` on an arbitrary vertex
type `V`. -/
@[simp]
theorem isKThresholdGraph_bot (k : ℕ) : (⊥ : SimpleGraph V).IsKThresholdGraph k := by
  refine ⟨fun _ ↦ 0, fun i ↦ (i.val : ℝ) + 1,
    fun i j hij ↦ by gcongr; exact Fin.lt_def.mp hij, fun u v _ ↦ ?_⟩
  have hzero : thresholdCount (fun i : Fin k ↦ (i.val : ℝ) + 1) ((0 : ℝ) + 0) = 0 := by
    rw [add_zero]
    exact thresholdCount_eq_zero_iff.mpr fun i ↦ by positivity
  rw [hzero]
  simp

/-- The threshold number of `⊥` is `0` on any vertex type `V`. -/
@[simp]
theorem thresholdNumber_bot : (⊥ : SimpleGraph V).thresholdNumber = 0 :=
  Nat.eq_zero_of_le_zero (thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_bot 0))

/-- The complete graph `⊤` is a `k`-threshold graph for every `1 ≤ k` on an arbitrary vertex type
`V`. -/
theorem isKThresholdGraph_top {k : ℕ} (hk : 1 ≤ k) : (⊤ : SimpleGraph V).IsKThresholdGraph k := by
  let θ : Fin k → ℝ := fun i ↦ if i.val = 0 then 0 else (i.val : ℝ) + 2
  have hθ : StrictMono θ := by
    intro i j hij
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
      simp only [θ, hi, hj, ↓reduceIte]
      positivity
    · have hj : j.val ≠ 0 := by have := Fin.lt_def.mp hij; omega
      simp only [θ, hi, hj, ↓reduceIte]
      have hlt : (i.val : ℝ) < j.val := by exact_mod_cast Fin.lt_def.mp hij
      linarith
  refine ⟨fun _ ↦ 1, θ, hθ, fun u v huv ↦ ?_⟩
  have hc : thresholdCount θ ((1 : ℝ) + 1) = 1 := by
    refine (thresholdCount_eq_iff_of_monotone hθ.monotone hk).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi0 : i.val = 0 := by omega
      simp [θ, hi0]
    · have hi0 : i.val ≠ 0 := by omega
      simp only [θ, hi0, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ i.val := by exact_mod_cast hi
      linarith
  simp [huv, hc]

/-- The threshold number of `⊤` on any nontrivial vertex type `V` is `1`. -/
theorem thresholdNumber_top_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).thresholdNumber = 1 := by
  have hle : (⊤ : SimpleGraph V).thresholdNumber ≤ 1 :=
    thresholdNumber_le_of_isKThresholdGraph (isKThresholdGraph_top le_rfl)
  have hne0 : ¬ (⊤ : SimpleGraph V).IsKThresholdGraph 0 := by
    rw [isKThresholdGraph_zero_iff]
    exact top_ne_bot
  have hge : 1 ≤ (⊤ : SimpleGraph V).thresholdNumber := by
    rw [le_thresholdNumber_iff ⟨1, isKThresholdGraph_top le_rfl⟩]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact hne0
  omega

/-- On a finite vertex type, `G` is a `1`-threshold graph if and only if `G` is a classical
weighted threshold graph (`SimpleGraph.IsThresholdGraph`). -/
theorem isKThresholdGraph_one_iff_isThresholdGraph [Finite V] :
    G.IsKThresholdGraph 1 ↔ G.IsThresholdGraph := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro hG
    obtain ⟨r, θ, hrep, havoid⟩ := hG.exists_strict_avoiding
    refine ⟨r, θ 0, ?_⟩
    ext u v
    rw [weightedThresholdGraph_adj]
    by_cases huv : u = v
    · subst huv
      simp
    · rw [hrep.adj_iff huv, thresholdCount_one_iff]
      have hne : r u + r v ≠ θ 0 := havoid huv 0
      exact ⟨fun h ↦ ⟨huv, lt_of_le_of_ne h hne.symm⟩, fun h ↦ h.2.le⟩
  · rintro ⟨w, t, rfl⟩
    let above : Finset ℝ :=
      (Finset.univ.offDiag.image fun p : V × V ↦ w p.1 + w p.2).filter (t < ·)
    let t' : ℝ := if h : above.Nonempty then above.min' h else t + 1
    have ht_lt : t < t' := by
      by_cases h : above.Nonempty
      · simp only [t', h, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.min'_mem above h)).2
      · simp only [t', h, ↓reduceDIte]
        linarith
    refine ⟨w, ![t'], fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne, fun u v huv ↦ ?_⟩
    rw [weightedThresholdGraph_adj, and_iff_right huv, thresholdCount_one_iff]
    simp only [Matrix.cons_val_zero]
    constructor
    · intro hlt
      have hmem : w u + w v ∈ above := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨Finset.mem_univ u,
          Finset.mem_univ v, huv⟩, rfl⟩, hlt⟩
      have hne : above.Nonempty := ⟨_, hmem⟩
      simpa only [t', hne, ↓reduceDIte] using Finset.min'_le above (w u + w v) hmem
    · intro hle
      exact lt_of_lt_of_le ht_lt hle

@[simp]
theorem thresholdNumber_eq_zero_iff [Finite V] : G.thresholdNumber = 0 ↔ G = ⊥ := by
  rw [← Nat.le_zero, thresholdNumber_le_iff, isKThresholdGraph_zero_iff]

theorem thresholdNumber_le_one_iff [Finite V] : G.thresholdNumber ≤ 1 ↔ G.IsThresholdGraph := by
  rw [thresholdNumber_le_iff, isKThresholdGraph_one_iff_isThresholdGraph]

/-- On a finite vertex type, the complement `Gᶜ` of an odd `k`-threshold graph is also
`k`-threshold. -/
theorem IsKThresholdGraph.compl_of_odd [Finite V] {k : ℕ} (hk : Odd k)
    (hG : G.IsKThresholdGraph k) :
    Gᶜ.IsKThresholdGraph k := by
  obtain ⟨r, θ, hrep, havoid⟩ := hG.exists_strict_avoiding
  let θ' : Fin k → ℝ := fun i ↦ -θ i.rev
  have hθ' : StrictMono θ' := fun i j hij ↦
    neg_lt_neg (hrep.strictMono (Fin.rev_lt_rev.mpr hij))
  refine ⟨fun v ↦ -r v, θ', hθ', fun u v huv ↦ ?_⟩
  rw [compl_adj, and_iff_right huv, hrep.adj_iff huv, Nat.not_odd_iff_even]
  have hsum : thresholdCount θ' (-r u + -r v) + thresholdCount θ (r u + r v) = k := by
    rw [← neg_add]
    exact thresholdCount_neg_rev (havoid huv)
  rcases hk with ⟨m, rfl⟩
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨m - a, ?_⟩
    omega
  · rintro ⟨a, ha⟩
    refine ⟨m - a, ?_⟩
    omega

/-- On a finite vertex type, the complement `Gᶜ` of an even `k`-threshold graph is
`(k + 1)`-threshold. -/
theorem IsKThresholdGraph.compl_succ_of_even [Finite V] {k : ℕ} (hk : Even k)
    (hG : G.IsKThresholdGraph k) :
    Gᶜ.IsKThresholdGraph (k + 1) :=
  (hG.mono (Nat.le_succ k)).compl_of_odd hk.add_one

/-- For every finite simple graph `G`, `Gᶜ.thresholdNumber / 2 = G.thresholdNumber / 2`. -/
theorem thresholdNumber_compl_div_two [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdNumber / 2 = G.thresholdNumber / 2 := by
  have hle : ∀ (H : SimpleGraph V), Hᶜ.thresholdNumber ≤ H.thresholdNumber / 2 * 2 + 1 := by
    intro H
    have hrep := H.isKThresholdGraph_thresholdNumber
    rcases Nat.even_or_odd H.thresholdNumber with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hev : Even H.thresholdNumber := ⟨m, hm⟩
      have hc := hrep.compl_succ_of_even hev
      have hcle := thresholdNumber_le_of_isKThresholdGraph hc
      omega
    · have hod : Odd H.thresholdNumber := ⟨m, hm⟩
      have hc := hrep.compl_of_odd hod
      have hcle := thresholdNumber_le_of_isKThresholdGraph hc
      omega
  have h1 := hle G
  have h2 : G.thresholdNumber ≤ Gᶜ.thresholdNumber / 2 * 2 + 1 := by
    simpa only [compl_compl] using hle Gᶜ
  omega

/-- **Jamison–Sprague complement dichotomy**: for every finite simple graph `G`, either
`Gᶜ.thresholdNumber = G.thresholdNumber` or `{G.thresholdNumber, Gᶜ.thresholdNumber}` equals
`{2 * k, 2 * k + 1}` for `k = G.thresholdNumber / 2`. -/
theorem thresholdNumber_compl_dichotomy [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdNumber = G.thresholdNumber ∨
      ∃ k : ℕ, (G.thresholdNumber = 2 * k ∧ Gᶜ.thresholdNumber = 2 * k + 1) ∨
        (G.thresholdNumber = 2 * k + 1 ∧ Gᶜ.thresholdNumber = 2 * k) := by
  have hdiv := thresholdNumber_compl_div_two G
  by_cases heq : Gᶜ.thresholdNumber = G.thresholdNumber
  · exact Or.inl heq
  · refine Or.inr ⟨G.thresholdNumber / 2, ?_⟩
    rcases Nat.even_or_odd G.thresholdNumber with ⟨m, hm⟩ | ⟨m, hm⟩ <;>
      rcases Nat.even_or_odd Gᶜ.thresholdNumber with ⟨m', hm'⟩ | ⟨m', hm'⟩ <;> omega

/-- Set-theoretic form of Jamison–Sprague's complement dichotomy: either
`Gᶜ.thresholdNumber = G.thresholdNumber` or
`({G.thresholdNumber, Gᶜ.thresholdNumber} : Finset ℕ) = {2 * k, 2 * k + 1}` for some `k`. -/
theorem thresholdNumber_compl_eq_or_pair [Finite V] (G : SimpleGraph V) :
    Gᶜ.thresholdNumber = G.thresholdNumber ∨
      ∃ k : ℕ, ({G.thresholdNumber, Gᶜ.thresholdNumber} : Finset ℕ) = {2 * k, 2 * k + 1} := by
  rcases thresholdNumber_compl_dichotomy G with heq | ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact Or.inl heq
  · exact Or.inr ⟨k, by rw [h1, h2]⟩
  · exact Or.inr ⟨k, by rw [h1, h2, Finset.pair_comm]⟩

end SmallKAndComplement

section Witnesses

private lemma thresholdCount_two_eq_zero {a b x : ℝ} (hx : x < a) (hab : a ≤ b) :
    thresholdCount ![a, b] x = 0 :=
  thresholdCount_eq_zero_iff.mpr fun i ↦ by
    fin_cases i
    · exact hx
    · exact hx.trans_le hab

private lemma thresholdCount_two_eq_one {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    thresholdCount ![a, b] x = 1 :=
  (thresholdCount_eq_iff_of_monotone
      (Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact ha.trans_lt hb).monotone
      (by norm_num)).mpr
    ⟨fun i hi ↦ by
      fin_cases i
      · exact ha
      · simp at hi,
     fun i hi ↦ by
      fin_cases i
      · simp at hi
      · exact hb⟩

private lemma thresholdCount_two_eq_two {a b x : ℝ} (ha : a ≤ x) (hb : b ≤ x) :
    thresholdCount ![a, b] x = 2 :=
  thresholdCount_eq_card_iff.mpr fun i ↦ by
    fin_cases i
    · exact ha
    · exact hb

private lemma isKThresholdGraph_two_of_check {G : SimpleGraph (Fin 4)}
    (r : Fin 4 → ℝ) {a b : ℝ} (hab : a < b)
    (hadj : ∀ u v : Fin 4, u ≠ v → G.Adj u v → a ≤ r u + r v ∧ r u + r v < b)
    (hnadj : ∀ u v : Fin 4, u ≠ v → ¬ G.Adj u v → r u + r v < a ∨ b ≤ r u + r v) :
    G.IsKThresholdGraph 2 := by
  refine ⟨r, ![a, b], Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; exact hab,
    fun u v huv ↦ ?_⟩
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := hadj u v huv h
    rw [thresholdCount_two_eq_one ha hb]
    decide
  · intro hod
    by_contra hna
    rcases hnadj u v huv hna with hlt | hge
    · rw [thresholdCount_two_eq_zero hlt hab.le] at hod
      exact Nat.not_odd_zero hod
    · rw [thresholdCount_two_eq_two (hab.le.trans hge) hge] at hod
      revert hod
      decide

/-- Concrete witness: `diamondGraph` on `Fin 4` has threshold number `1`. -/
theorem thresholdNumber_diamondGraph : diamondGraph.thresholdNumber = 1 := by
  have hle : diamondGraph.thresholdNumber ≤ 1 :=
    thresholdNumber_le_iff.mpr
      (isKThresholdGraph_one_iff_isThresholdGraph.mpr isThresholdGraph_diamondGraph)
  have hne0 : diamondGraph.thresholdNumber ≠ 0 := by
    rw [ne_eq, thresholdNumber_eq_zero_iff]
    intro h
    have hadj : diamondGraph.Adj 0 1 := by simp [diamondGraph_adj]
    rw [h] at hadj
    simp at hadj
  omega

/-- Concrete witness: `pathGraph 4` has threshold number `2` (strictly above classical threshold
graphs). -/
theorem thresholdNumber_pathGraph_four : (pathGraph 4).thresholdNumber = 2 := by
  have h2 : (pathGraph 4).IsKThresholdGraph 2 :=
    isKThresholdGraph_two_of_check ![0, 3, 1, 2] (a := 5 / 2) (b := 9 / 2) (by norm_num)
      (fun u v _ h ↦ by
        rw [pathGraph_adj] at h
        fin_cases u <;> fin_cases v <;> simp at h <;> norm_num)
      (fun u v huv h ↦ by
        rw [pathGraph_adj] at h
        fin_cases u <;> fin_cases v <;> simp at huv h <;> norm_num)
  have hle : (pathGraph 4).thresholdNumber ≤ 2 := thresholdNumber_le_iff.mpr h2
  have hnot1 : ¬ (pathGraph 4).thresholdNumber ≤ 1 := by
    rw [thresholdNumber_le_one_iff]
    exact not_isThresholdGraph_pathGraph_four
  omega

/-- Concrete witness: `cycleGraph 4` has threshold number `2`. -/
theorem thresholdNumber_cycleGraph_four : (cycleGraph 4).thresholdNumber = 2 := by
  have h2 : (cycleGraph 4).IsKThresholdGraph 2 :=
    isKThresholdGraph_two_of_check ![0, 1, 0, 1] (a := 1) (b := 2) (by norm_num)
      (fun u v _ h ↦ by
        rw [cycleGraph_adj] at h
        fin_cases u <;> fin_cases v <;>
          first | exact absurd h (by decide) | norm_num)
      (fun u v huv h ↦ by
        rw [cycleGraph_adj] at h
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl huv | exact absurd (by decide) h | norm_num)
  have hle : (cycleGraph 4).thresholdNumber ≤ 2 := thresholdNumber_le_iff.mpr h2
  have hnot1 : ¬ (cycleGraph 4).thresholdNumber ≤ 1 := by
    rw [thresholdNumber_le_one_iff]
    exact not_isThresholdGraph_cycleGraph_four
  omega

/-- Concrete witness: the complement `(cycleGraph 4)ᶜ` (isomorphic to `2K₂`) also has threshold
number `2`, realizing equality in `SimpleGraph.thresholdNumber_compl_dichotomy`. -/
theorem thresholdNumber_compl_cycleGraph_four : (cycleGraph 4)ᶜ.thresholdNumber = 2 := by
  have h2 : (cycleGraph 4)ᶜ.IsKThresholdGraph 2 :=
    isKThresholdGraph_two_of_check ![0, 1, 2, 1] (a := 2) (b := 3) (by norm_num)
      (fun u v huv h ↦ by
        rw [compl_adj, cycleGraph_adj] at h
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl huv | exact absurd h.2 (by decide) | norm_num)
      (fun u v huv h ↦ by
        rw [compl_adj, cycleGraph_adj] at h
        fin_cases u <;> fin_cases v <;>
          first | exact absurd rfl huv | exact absurd ⟨huv, by decide⟩ h | norm_num)
  have hle : (cycleGraph 4)ᶜ.thresholdNumber ≤ 2 := thresholdNumber_le_iff.mpr h2
  have hdiv : (cycleGraph 4)ᶜ.thresholdNumber / 2 = (cycleGraph 4).thresholdNumber / 2 :=
    thresholdNumber_compl_div_two (cycleGraph 4)
  rw [thresholdNumber_cycleGraph_four] at hdiv
  omega

end Witnesses

end SimpleGraph
