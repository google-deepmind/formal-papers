module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosSos
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# The Kostochka–Thomason Clique-Minor Density Theorem

This module proves the Kostochka–Thomason theorem bounding the edge count of $K_r$-minor-free
finite simple graphs under standard Lean axioms. Every finite simple graph $G$ on $|V|$ vertices
satisfying
$$440 \, r \sqrt{\log r} \, |V| < |E(G)|$$
contains the complete graph $K_r$ as a minor (`G.HasCliqueMinor r`).

## Proof overview

1. **Small-order clique minors (`r = 1, 2`) and structural properties**:
   `G.HasCliqueMinor 1 ↔ Nonempty V` and `G.HasCliqueMinor 2 ↔ ∃ u v, G.Adj u v`, together with
   monotonicity in `r` and minor transitivity.
2. **Minimal dense minor reduction**: for `3 ≤ r`, set `k = ⌈2 √(log r)⌉ + 2`, `s = 2 k`, and
   `d = 40 r s`. Minimizing vertex count `m` and then edge count among minors
   `H : SimpleGraph (Fin m)` of `G` with `d * m < #H.edgeFinset` yields a minor `H` in which
   `#H.edgeFinset = d * m + 1`, every vertex has degree `> d`, every edge lies in at least `d`
   triangles, and some vertex `v₀` satisfies `d < H.degree v₀ ≤ 2 * d`. Its neighborhood induces a
   minor `F` of `G` on `q = H.degree v₀` vertices (`d < q ≤ 2 * d`) of minimum degree at least
   `d`.
3. **Resilient high-degree core and greedy dominating branch sets**: either removing fewer than
   `5 r s` vertices from `F` always leaves a connected graph (of diameter at most `5`), or some
   removal disconnects `F` and isolates a vertex-induced minor `F'` on `35 r s < q' < 45 r s`
   vertices of minimum degree `> 35 r s` in which every two remaining vertices share a common
   neighbor. In this core, an averaging count over `s`-tuples `Fin s → U` inductively constructs
   `r` pairwise disjoint connected dominating branch sets of size `< 5 s` that are pairwise
   joined by edges, yielding a `K_r` minor model.
4. **Sharpness and base-case witnesses**: reflexivity `(completeGraph (Fin r)).HasCliqueMinor r`,
   the cardinality obstruction `Fintype.card V < r → ¬ G.HasCliqueMinor r`, emptiness obstruction
   for `⊥`, and the regularity and `K_r`-minor-freeness of the disjoint clique union
   `SimpleGraph.uniformDisjointCliques m k` certifying the linear-in-`r` lower
   barrier at `k = r - 1`.

## Main declarations

- `SimpleGraph.kostochkaThomasonConst`: explicit rational constant `440 : ℝ` (`_def`, `_pos`).
- `SimpleGraph.HasCliqueMinor.of_isMinor`, `SimpleGraph.HasCliqueMinor.mono`,
  `SimpleGraph.hasCliqueMinor_one_iff`, `SimpleGraph.hasCliqueMinor_two_iff`: basic clique-minor
  API and small-order characterizations.
- `SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt`,
  `SimpleGraph.exists_hasCliqueMinor_of_card_edgeFinset_gt_all`: quantitative `440 r √(log r) |V|`
  clique-minor theorem for `3 ≤ r` and for all `r : ℕ`.
- `SimpleGraph.kostochka_thomason`, `SimpleGraph.kostochka_thomason_all`: existential
  Kostochka–Thomason theorems for `3 ≤ r` and for all `r : ℕ`.
- `SimpleGraph.hasCliqueMinor_completeGraph`, `SimpleGraph.not_hasCliqueMinor_of_card_lt`,
  `SimpleGraph.not_hasCliqueMinor_bot`, `SimpleGraph.isRegularOfDegree_disjointCliques`,
  `SimpleGraph.not_hasCliqueMinor_disjointCliques`: base cases and hypothesis-sharpness
  witnesses (on `SimpleGraph.uniformDisjointCliques`).

## References

- A. V. Kostochka, *The minimum Hadwiger number for graphs with a given mean degree of vertices*,
  Metody Diskret. Analiz. **38** (1982), 37–58; Combinatorica **4** (1984), 307–316.
- A. Thomason, *An extremal function for contractions of graphs*, Math. Proc. Cambridge Philos.
  Soc. **95** (1984), 261–265.
- R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer (2017),
  Section 7.2.
* Yuanqiu Huang, Licheng Zhang, *On the maximum number of edges of k-cacti*, arXiv:2606.06298
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Basic Clique-Minor Properties, Small Orders, and Explicit Constant -/

/-- Clique minors propagate upward along the graph minor preorder. -/
theorem HasCliqueMinor.of_isMinor {W V : Type*} {H : SimpleGraph W} {G : SimpleGraph V} {r : ℕ}
    (hH : H.HasCliqueMinor r) (hHG : IsMinor H G) : G.HasCliqueMinor r := by
  rw [hasCliqueMinor_iff] at hH ⊢
  exact hH.trans hHG

/-- Monotonicity of clique minors: a `K_r` minor contains a `K_k` minor for every `k ≤ r`. -/
theorem HasCliqueMinor.mono {V : Type*} {G : SimpleGraph V} {k r : ℕ} (h : G.HasCliqueMinor r)
    (hkr : k ≤ r) : G.HasCliqueMinor k := by
  rw [hasCliqueMinor_iff] at h ⊢
  have hle : IsMinor (completeGraph (Fin k)) (completeGraph (Fin r)) :=
    IsMinor.of_injective_of_adj (Fin.castLE_injective hkr) fun u v huv ↦ by
      simpa [completeGraph_eq_top] using fun hEq ↦ huv (Fin.castLE_injective hkr hEq)
  exact hle.trans h

private lemma hasCliqueMinor_zero_aux {V : Type*} (G : SimpleGraph V) : G.HasCliqueMinor 0 := by
  rw [hasCliqueMinor_iff]
  exact IsMinor.of_injective_of_adj (f := Fin.elim0) (fun u ↦ u.elim0) (fun u ↦ u.elim0)

/-- A simple graph contains `K_1` as a minor if and only if its vertex type is nonempty. -/
theorem hasCliqueMinor_one_iff {V : Type*} {G : SimpleGraph V} :
    G.HasCliqueMinor 1 ↔ Nonempty V := by
  rw [hasCliqueMinor_iff]
  refine ⟨fun h ↦ h.nonempty, ?_⟩
  rintro ⟨v⟩
  exact IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v)
    (Function.injective_of_subsingleton _) (fun i j hij ↦ absurd (Subsingleton.elim i j) hij.ne)

/-- A simple graph contains `K_2` as a minor if and only if it has at least one edge. -/
theorem hasCliqueMinor_two_iff {V : Type*} {G : SimpleGraph V} :
    G.HasCliqueMinor 2 ↔ ∃ u v : V, G.Adj u v := by
  rw [hasCliqueMinor_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [isMinor_iff] at h
    obtain ⟨B, hB⟩ := h
    obtain ⟨u, _, v, _, huv⟩ := hB.exists_adj (by decide : (completeGraph (Fin 2)).Adj 0 1)
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩
    let f : Fin 2 → V := fun i ↦ if i = 0 then u else v
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f, huv.ne, huv.ne.symm]
    refine IsMinor.of_injective_of_adj hf ?_
    intro i j hij
    have hne : i ≠ j := hij.ne
    fin_cases i <;> fin_cases j <;> simp_all [f, huv.symm]

/-- Explicit constant `440` for the quantitative Kostochka–Thomason edge-density bound. -/
@[expose] noncomputable def kostochkaThomasonConst : ℝ := 440

/-- Definitional expansion of `SimpleGraph.kostochkaThomasonConst` as `440`. -/
theorem kostochkaThomasonConst_def : kostochkaThomasonConst = 440 := rfl

/-- The explicit Kostochka–Thomason constant `kostochkaThomasonConst` is strictly positive. -/
theorem kostochkaThomasonConst_pos : 0 < kostochkaThomasonConst := by
  rw [kostochkaThomasonConst_def]
  norm_num

/-! ### 2. Numerical Parameters and Exponential Bounds for `3 ≤ r` -/

private noncomputable def ktParamK (r : ℕ) : ℕ :=
  Nat.ceil (2 * Real.sqrt (Real.log r)) + 2

private noncomputable def ktParamS (r : ℕ) : ℕ :=
  2 * ktParamK r

private noncomputable def ktParamD (r : ℕ) : ℕ :=
  40 * r * ktParamS r

private lemma one_lt_sqrt_log_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    1 < Real.sqrt (Real.log r) := by
  have hexp : Real.exp 1 < (r : ℝ) :=
    lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hr)
  have hlog : 1 < Real.log (r : ℝ) := by
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt (Real.log r) := Real.sqrt_lt_sqrt zero_le_one hlog

private lemma five_le_ktParamK {r : ℕ} (hr : 3 ≤ r) : 5 ≤ ktParamK r := by
  have h1 := one_lt_sqrt_log_of_three_le hr
  have h2 : ((2 : ℕ) : ℝ) < 2 * Real.sqrt (Real.log r) := by push_cast; linarith
  have h3 : 2 < Nat.ceil (2 * Real.sqrt (Real.log r)) := Nat.lt_ceil.mpr h2
  dsimp only [ktParamK]; omega

private lemma ten_le_ktParamS {r : ℕ} (hr : 3 ≤ r) : 10 ≤ ktParamS r := by
  have hk := five_le_ktParamK hr; dsimp only [ktParamS]; omega

private lemma ktParamD_pos {r : ℕ} (hr : 3 ≤ r) : 0 < ktParamD r := by
  have hs := ten_le_ktParamS hr; dsimp only [ktParamD]; positivity

private lemma ktParamD_le_bound {r : ℕ} (hr : 3 ≤ r) :
    (ktParamD r : ℝ) ≤ 440 * (r : ℝ) * Real.sqrt (Real.log r) := by
  have h1 := one_lt_sqrt_log_of_three_le hr
  have hceil : (Nat.ceil (2 * Real.sqrt (Real.log r)) : ℝ) < 2 * Real.sqrt (Real.log r) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hk : (ktParamK r : ℝ) < 5 * Real.sqrt (Real.log r) := by
    dsimp only [ktParamK]; push_cast; linarith
  have hs : (ktParamS r : ℝ) ≤ 11 * Real.sqrt (Real.log r) := by
    dsimp only [ktParamS]; push_cast; linarith
  dsimp only [ktParamD]; push_cast
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

private lemma two_mul_three_pow_lt_five_pow {k : ℕ} (hk : 5 ≤ k) :
    2 * 3 ^ k < 5 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hpow : 3 ^ m ≤ 5 ^ m := Nat.pow_le_pow_left (by omega) m
  have hpos : 0 < 5 ^ m := pow_pos (by omega) m
  calc
    2 * 3 ^ (5 + m) = 486 * 3 ^ m := by ring
    _ ≤ 486 * 5 ^ m := Nat.mul_le_mul_left 486 hpow
    _ < 3125 * 5 ^ m := by omega
    _ = 5 ^ (5 + m) := by ring

private lemma two_mul_r_mul_three_pow_lt_five_pow {r : ℕ} (hr : 3 ≤ r) :
    2 * r * 3 ^ ((ktParamK r + 1) * ktParamS r) < 5 ^ (ktParamK r * ktParamS r) := by
  set k := ktParamK r
  set s := ktParamS r
  have hk5 : 5 ≤ k := five_le_ktParamK hr
  have hs_eq : s = 2 * k := rfl
  have hexp25 : Real.exp 1 < (5 / 3 : ℝ) ^ 2 := by have := Real.exp_one_lt_d9; linarith
  have hlog53 : (1 / 2 : ℝ) < Real.log (5 / 3 : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos 1) hexp25
    rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
  have hlog_pos : 0 < Real.log (r : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hk2 : 2 * Real.sqrt (Real.log r) ≤ ((k - 2 : ℕ) : ℝ) := by
    have hsub : k - 2 = Nat.ceil (2 * Real.sqrt (Real.log r)) := by dsimp only [k, ktParamK]; omega
    rw [hsub]; exact Nat.le_ceil _
  have hsq : 4 * Real.log r ≤ (((k - 2) ^ 2 : ℕ) : ℝ) := by
    push_cast
    have hsqrt : Real.sqrt (Real.log r) ^ 2 = Real.log r := Real.sq_sqrt hlog_pos.le
    have hnn : 0 ≤ Real.sqrt (Real.log r) := Real.sqrt_nonneg _
    nlinarith
  have hlog_lt : Real.log (r : ℝ) < Real.log ((5 / 3 : ℝ) ^ ((k - 2) ^ 2)) := by
    rw [Real.log_pow]; nlinarith
  have hr_lt : (r : ℝ) < (5 / 3 : ℝ) ^ ((k - 2) ^ 2) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < r),
      ← Real.exp_log (by positivity : (0 : ℝ) < (5 / 3 : ℝ) ^ ((k - 2) ^ 2))]
    exact Real.exp_lt_exp.mpr hlog_lt
  have h2_lt : 2 * (3 : ℝ) ^ s < (5 / 3 : ℝ) ^ (6 * k + 3) := by
    rw [hs_eq]
    have hpow3 : (3 : ℝ) ^ (2 * k) ≤ ((5 / 3 : ℝ) ^ 3) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) (by norm_num) (2 * k)
    have hp_pos : (0 : ℝ) < ((5 / 3 : ℝ) ^ 3) ^ (2 * k) := by positivity
    have h125 : (2 : ℝ) < (5 / 3 : ℝ) ^ 3 := by norm_num
    have hexp_id : (5 / 3 : ℝ) ^ 3 * ((5 / 3 : ℝ) ^ 3) ^ (2 * k) = (5 / 3 : ℝ) ^ (6 * k + 3) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    nlinarith
  have hexp_le : (k - 2) ^ 2 + (6 * k + 3) ≤ k * s := by
    rw [hs_eq]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk5
    have hm2 : k - 2 = 3 + m := by omega
    rw [hm2, hm]; nlinarith
  have hprod : 2 * (r : ℝ) * (3 : ℝ) ^ s < (5 / 3 : ℝ) ^ (k * s) := by
    have hmul :
        (2 * (3 : ℝ) ^ s) * (r : ℝ) <
          (5 / 3 : ℝ) ^ (6 * k + 3) * (5 / 3 : ℝ) ^ ((k - 2) ^ 2) :=
      mul_lt_mul'' h2_lt hr_lt (by positivity) (by positivity)
    have hle_pow :
        (5 / 3 : ℝ) ^ ((k - 2) ^ 2 + (6 * k + 3)) ≤ (5 / 3 : ℝ) ^ (k * s) :=
      pow_le_pow_right₀ (by norm_num) hexp_le
    rw [← pow_add, add_comm (6 * k + 3)] at hmul
    linarith
  have hclear : 2 * (r : ℝ) * (3 : ℝ) ^ ((k + 1) * s) < (5 : ℝ) ^ (k * s) := by
    rw [div_pow] at hprod
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k * s))).mp hprod
    have hpow_eq : (3 : ℝ) ^ s * (3 : ℝ) ^ (k * s) = (3 : ℝ) ^ ((k + 1) * s) := by
      rw [← pow_add]; ring_nf
    nlinarith
  exact_mod_cast hclear

/-! ### 3. Step 1: Minimal Dense Minor and High-Degree Neighborhood Subgraph -/

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma exists_dense_neighborhood_minor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] {d : ℕ} (hd : 0 < d) (hE : d * Fintype.card V < G.edgeFinset.card) :
    ∃ (q : ℕ) (F : SimpleGraph (Fin q)),
      IsMinor F G ∧ d < q ∧ q ≤ 2 * d ∧ ∀ v : Fin q, d ≤ (F.neighborSet v).ncard := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ H : SimpleGraph (Fin m), IsMinor H G ∧ d * m < H.edgeSet.ncard
  have hP_ex : ∃ m, P m := by
    let eV := Fintype.equivFin V
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := G.comap eV.symm
    have hiso : G₀ ≃g G := Iso.comap eV.symm G
    refine ⟨Fintype.card V, G₀, hiso.isMinor_congr_left.mpr (IsMinor.refl G), ?_⟩
    rw [ncard_edgeSet_eq_card_edgeFinset G₀, hiso.card_edgeFinset_eq]
    exact hE
  set m := Nat.find hP_ex
  have hm_spec : P m := Nat.find_spec hP_ex
  have hm_min :
      ∀ m' < m, ∀ H' : SimpleGraph (Fin m'), IsMinor H' G → H'.edgeSet.ncard ≤ d * m' := by
    intro m' hm' H' hH'
    by_contra! hgt
    exact Nat.find_min hP_ex hm' ⟨H', hH', hgt⟩
  let Q : ℕ → Prop := fun e ↦
    ∃ H : SimpleGraph (Fin m), IsMinor H G ∧ d * m < H.edgeSet.ncard ∧ H.edgeSet.ncard = e
  have hQ_ex : ∃ e, Q e := by
    obtain ⟨H₀, hH₀, hgt₀⟩ := hm_spec
    exact ⟨H₀.edgeSet.ncard, H₀, hH₀, hgt₀, rfl⟩
  obtain ⟨H, hHG, hH_gt, hH_eq⟩ := Nat.find_spec hQ_ex
  have he_min : ∀ e' < Nat.find hQ_ex, ¬ Q e' := fun e' he' ↦ Nat.find_min hQ_ex he'
  have hm_ge : 2 * d + 2 ≤ m := by
    have hub : H.edgeSet.ncard ≤ m.choose 2 := by
      rw [ncard_edgeSet_eq_card_edgeFinset H]
      simpa using H.card_edgeFinset_le_card_choose_two
    rw [Nat.choose_two_right] at hub
    have hm_pos : 0 < m := by
      by_contra! hm0
      have hm_eq : m = 0 := by omega
      have hmul0 : m * (m - 1) = 0 := by rw [hm_eq]
      omega
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    have h2 : 2 * (d * m + 1) ≤ m * (m - 1) := by omega
    nlinarith
  set dm := d * m
  have hd_le_dm : d ≤ dm := by dsimp only [dm]; nlinarith
  have hH_edges : H.edgeSet.ncard = dm + 1 := by
    by_contra hne
    have hge2 : dm + 2 ≤ H.edgeSet.ncard := by omega
    obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : H.edgeSet.ncard ≠ 0)
    let H' : SimpleGraph (Fin m) := H.deleteEdges {e₀}
    have hH'G : IsMinor H' G := (IsMinor.of_le (H.deleteEdges_le {e₀})).trans hHG
    have hH'_card : H'.edgeSet.ncard = H.edgeSet.ncard - 1 := by
      rw [H.edgeSet_deleteEdges, Set.ncard_sdiff_singleton_of_mem he₀]
    exact he_min H'.edgeSet.ncard (by omega) ⟨H', hH'G, by omega, rfl⟩
  have hdm_sub : d * (m - 1) = dm - d := by rw [Nat.mul_sub_left_distrib, mul_one]
  have hH_deg : ∀ v : Fin m, d < H.degree v := by
    intro v
    have hcard_compl : Fintype.card ({v}ᶜ : Set (Fin m)) = m - 1 := by
      rw [Fintype.card_compl_set, Fintype.card_fin, Fintype.card_unique]
    let φ : Fin (m - 1) ≃ ({v}ᶜ : Set (Fin m)) := (Fintype.equivFinOfCardEq hcard_compl).symm
    let H' : SimpleGraph (Fin (m - 1)) := (H.induce ({v}ᶜ : Set (Fin m))).comap φ
    have hiso : H' ≃g H.induce ({v}ᶜ : Set (Fin m)) := Iso.comap φ _
    have hH'G : IsMinor H' G :=
      (hiso.isMinor_congr_left.mpr (isMinor_induce H ({v}ᶜ : Set (Fin m)))).trans hHG
    have hle := hm_min (m - 1) (by omega) H' hH'G
    rw [ncard_edgeSet_eq_card_edgeFinset H', hiso.card_edgeFinset_eq,
      H.card_edgeFinset_induce_compl_singleton v, H.card_edgeFinset_deleteIncidenceSet v,
      ← ncard_edgeSet_eq_card_edgeFinset H, hH_edges, hdm_sub] at hle
    have hdeg_le : H.degree v ≤ H.edgeSet.ncard := by
      rw [ncard_edgeSet_eq_card_edgeFinset]
      exact H.degree_le_card_edgeFinset v
    rw [hH_edges] at hdeg_le
    omega
  have hH_common : ∀ ⦃u v : Fin m⦄, H.Adj u v → d ≤ (H.neighborSet u ∩ H.neighborSet v).ncard := by
    intro u v hadj
    have hq_card : Fintype.card (Quotient (edgeSetoid s(u, v))) = m - 1 := by
      have hadd := hadj.natCard_quotient_edgeSetoid_add_one
      simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hadd; omega
    let ψ : Fin (m - 1) ≃ Quotient (edgeSetoid s(u, v)) :=
      (Fintype.equivFinOfCardEq hq_card).symm
    let H' : SimpleGraph (Fin (m - 1)) := (H.contractEdge s(u, v)).comap ψ
    have hiso : H' ≃g H.contractEdge s(u, v) := Iso.comap ψ _
    have hH'G : IsMinor H' G :=
      (hiso.isMinor_congr_left.mpr hadj.isMinor_contractEdge).trans hHG
    have hle : (H.contractEdge s(u, v)).edgeSet.ncard ≤ dm - d := by
      have h1 := hm_min (m - 1) (by omega) H' hH'G
      rw [ncard_edgeSet_eq_card_edgeFinset H', hiso.card_edgeFinset_eq,
        ← ncard_edgeSet_eq_card_edgeFinset (H.contractEdge s(u, v)), hdm_sub] at h1
      convert h1 using 2
    have hident := hadj.ncard_edgeSet_eq_ncard_contractEdge_add
    rw [hH_edges] at hident
    omega
  have hv₀_ex : ∃ v₀ : Fin m, H.degree v₀ ≤ 2 * d := by
    by_contra! hall
    have hsum : ∑ _v : Fin m, (2 * d + 1) ≤ ∑ v : Fin m, H.degree v :=
      Finset.sum_le_sum fun v _ ↦ hall v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      H.sum_degrees_eq_twice_card_edges, ← ncard_edgeSet_eq_card_edgeFinset H, hH_edges] at hsum
    dsimp only [dm] at hsum
    nlinarith
  obtain ⟨v₀, hv₀_le⟩ := hv₀_ex
  have hv₀_gt : d < H.degree v₀ := hH_deg v₀
  let W : Finset (Fin m) := H.neighborFinset v₀
  let q : ℕ := W.card
  have hq_eq : q = H.degree v₀ := H.card_neighborFinset_eq_degree v₀
  let α : Fin q ≃ W := (Fintype.equivFinOfCardEq (by simp [q])).symm
  let F : SimpleGraph (Fin q) := (H.induce (W : Set (Fin m))).comap α
  have hisoF : F ≃g H.induce (W : Set (Fin m)) := Iso.comap α _
  have hFG : IsMinor F G :=
    (hisoF.isMinor_congr_left.mpr (isMinor_induce H (W : Set (Fin m)))).trans hHG
  refine ⟨q, F, hFG, by omega, by omega, fun x ↦ ?_⟩
  have hadj_v₀ : H.Adj (α x).val v₀ := ((H.mem_neighborFinset v₀ (α x).val).mp (α x).property).symm
  have himg :
      (fun y : Fin q ↦ (α y).val) '' F.neighborSet x =
        H.neighborSet (α x).val ∩ H.neighborSet v₀ := by
    ext z
    simp only [Set.mem_image, mem_neighborSet, Set.mem_inter_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hxy, rfl⟩
      exact ⟨hxy, (H.mem_neighborFinset v₀ (α y).val).mp (α y).property⟩
    · rintro ⟨hxz, hv₀z⟩
      have hzW : z ∈ W := (H.mem_neighborFinset v₀ z).mpr hv₀z
      refine ⟨α.symm ⟨z, hzW⟩, ?_, by simp⟩
      change H.Adj (α x).val (α (α.symm ⟨z, hzW⟩)).val
      simpa using hxz
  have hinj : Function.Injective (fun y : Fin q ↦ (α y).val) :=
    Subtype.val_injective.comp α.injective
  rw [← Set.ncard_image_of_injective (F.neighborSet x) hinj, himg]
  exact hH_common hadj_v₀

/-! ### 4. Step 2: Walk Truncation, Resilient Core Dichotomy, and Greedy Branch Sets -/

private def walkTake {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (w : G.Walk a b) (n : ℕ), G.Walk a (w.getVert n)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ _, 0 => .nil
  | _, _, .cons h w, n + 1 => .cons h (walkTake w n)

private lemma length_walkTake_le {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (w : G.Walk a b) (n : ℕ), (walkTake w n).length ≤ n
  | _, _, .nil, _ => Nat.zero_le _
  | _, _, .cons _ _, 0 => le_rfl
  | _, _, .cons _ w, n + 1 => Nat.succ_le_succ (length_walkTake_le w n)

private def walkDrop {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (w : G.Walk a b) (n : ℕ), G.Walk (w.getVert n) b
  | _, _, .nil, _ => .nil
  | _, _, .cons h w, 0 => .cons h w
  | _, _, .cons _ w, n + 1 => walkDrop w n

private lemma length_walkDrop {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (w : G.Walk a b) {n : ℕ}, n ≤ w.length → (walkDrop w n).length = w.length - n
  | _, _, .nil, 0, _ => rfl
  | _, _, .cons _ _, 0, _ => rfl
  | _, _, .cons _ w, n + 1, hn => by
      simp only [Walk.length_cons] at hn
      simpa [walkDrop] using length_walkDrop w (Nat.le_of_succ_le_succ hn)

private lemma reachable_induce_of_mem_support {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (w : G.Walk a b) (hw : ∀ z ∈ w.support, z ∈ S) {z : V} (hz : z ∈ w.support),
      (G.induce S).Reachable ⟨a, hw a w.start_mem_support⟩ ⟨z, hw z hz⟩
  | _, _, .nil, hw, z, hz => by
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact Reachable.refl _
  | a, _, .cons (v := c) h w, hw, z, hz => by
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hzw
      · exact Reachable.refl _
      · have hwc : ∀ u ∈ w.support, u ∈ S := fun u hu ↦ hw u (List.mem_cons_of_mem a hu)
        have hadj : (G.induce S).Adj ⟨a, hw a (Walk.start_mem_support (Walk.cons h w))⟩
            ⟨c, hwc c w.start_mem_support⟩ := h
        exact hadj.reachable.trans (reachable_induce_of_mem_support w hwc hzw)

private lemma exists_short_connected_subset_of_connected {q : ℕ} (F : SimpleGraph (Fin q))
    {U : Finset (Fin q)} {r s : ℕ}
    [DecidableRel (F.induce (U : Set (Fin q))).Adj]
    (hconn : (F.induce (U : Set (Fin q))).Connected)
    (hU_le : U.card ≤ 80 * r * s)
    (hdeg : ∀ u : U, 35 * r * s < (F.induce (U : Set (Fin q))).degree u)
    {x y : Fin q} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ P : Finset (Fin q),
      P ⊆ U ∧ x ∈ P ∧ y ∈ P ∧ P.card ≤ 6 ∧ (F.induce (P : Set (Fin q))).Connected := by
  classical
  let GU := F.induce (U : Set (Fin q))
  have hex : ∃ n : ℕ, ∃ p : GU.Walk ⟨x, hx⟩ ⟨y, hy⟩, p.length = n := by
    obtain ⟨p⟩ := hconn.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨p.length, p, rfl⟩
  obtain ⟨p, hp_eq⟩ := Nat.find_spec hex
  have hp_min : ∀ w : GU.Walk ⟨x, hx⟩ ⟨y, hy⟩, p.length ≤ w.length := by
    intro w; rw [hp_eq]; exact Nat.find_le ⟨w, rfl⟩
  have hp_len : p.length ≤ 5 := by
    by_contra! h6
    let ball : U → Finset U := fun u ↦ insert u (GU.neighborFinset u)
    have hball_card : ∀ u : U, 35 * r * s + 2 ≤ (ball u).card := by
      intro u
      have hnot : u ∉ GU.neighborFinset u :=
        fun h ↦ GU.loopless.irrefl u ((GU.mem_neighborFinset u u).mp h)
      rw [Finset.card_insert_of_notMem hnot, GU.card_neighborFinset_eq_degree]
      have hdu : 35 * r * s < GU.degree u := by convert hdeg u
      omega
    have hdisj : ∀ ⦃i j : ℕ⦄, i + 3 ≤ j → j ≤ p.length →
        Disjoint (ball (p.getVert i)) (ball (p.getVert j)) := by
      intro i j hij hj
      rw [Finset.disjoint_left]
      intro z hzi hzj
      have hw1 : ∃ w₁ : GU.Walk (p.getVert i) z, w₁.length ≤ 1 := by
        rcases Finset.mem_insert.mp hzi with rfl | hni
        · exact ⟨.nil, Nat.zero_le 1⟩
        · exact ⟨((GU.mem_neighborFinset _ _).mp hni).toWalk, le_rfl⟩
      have hw2 : ∃ w₂ : GU.Walk z (p.getVert j), w₂.length ≤ 1 := by
        rcases Finset.mem_insert.mp hzj with rfl | hnj
        · exact ⟨.nil, Nat.zero_le 1⟩
        · exact ⟨((GU.mem_neighborFinset _ _).mp hnj).symm.toWalk, le_rfl⟩
      obtain ⟨w₁, hw₁⟩ := hw1
      obtain ⟨w₂, hw₂⟩ := hw2
      let w : GU.Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
        (walkTake p i).append (w₁.append (w₂.append (walkDrop p j)))
      have hw_len : w.length < p.length := by
        simp only [w, Walk.length_append]
        have ht := length_walkTake_le p i
        have hd := length_walkDrop p hj
        omega
      exact absurd (hp_min w) (not_le_of_gt hw_len)
    have hd03 := hdisj (by omega : 0 + 3 ≤ 3) (by omega)
    have hd06 := hdisj (by omega : 0 + 3 ≤ 6) (by omega)
    have hd36 := hdisj (by omega : 3 + 3 ≤ 6) (by omega)
    have hd_u : Disjoint (ball (p.getVert 0) ∪ ball (p.getVert 3)) (ball (p.getVert 6)) :=
      Finset.disjoint_union_left.mpr ⟨hd06, hd36⟩
    have hcard_u :
        (ball (p.getVert 0) ∪ ball (p.getVert 3) ∪ ball (p.getVert 6)).card =
          (ball (p.getVert 0)).card + (ball (p.getVert 3)).card + (ball (p.getVert 6)).card := by
      rw [Finset.card_union_of_disjoint hd_u, Finset.card_union_of_disjoint hd03]
    have hle_univ :
        (ball (p.getVert 0) ∪ ball (p.getVert 3) ∪ ball (p.getVert 6)).card ≤ U.card := by
      calc
        (ball (p.getVert 0) ∪ ball (p.getVert 3) ∪ ball (p.getVert 6)).card
          ≤ (Finset.univ : Finset U).card := Finset.card_le_univ _
        _ = U.card := by simp
    have hb0 := hball_card (p.getVert 0)
    have hb3 := hball_card (p.getVert 3)
    have hb6 := hball_card (p.getVert 6)
    have h105 : 80 * r * s < 3 * (35 * r * s + 2) := by nlinarith
    omega
  let P : Finset (Fin q) := p.support.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hPU : P ⊆ U := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz
    exact u.property
  have hxP : x ∈ P := Finset.mem_map.mpr ⟨⟨x, hx⟩, List.mem_toFinset.mpr p.start_mem_support, rfl⟩
  have hyP : y ∈ P := Finset.mem_map.mpr ⟨⟨y, hy⟩, List.mem_toFinset.mpr p.end_mem_support, rfl⟩
  have hP_card : P.card ≤ 6 := by
    rw [Finset.card_map]
    calc
      p.support.toFinset.card ≤ p.support.length := List.toFinset_card_le _
      _ = p.length + 1 := p.length_support
      _ ≤ 6 := by omega
  have hP_conn : (F.induce (P : Set (Fin q))).Connected := by
    have hmem : ∀ z ∈ p.support, z ∈ (p.support.toFinset : Set U) := fun z hz ↦
      Finset.mem_coe.mpr (List.mem_toFinset.mpr hz)
    let hom : GU.induce (p.support.toFinset : Set U) →g F.induce (P : Set (Fin q)) :=
      { toFun := fun u ↦ ⟨u.val.val, Finset.mem_coe.mpr
          (Finset.mem_map.mpr ⟨u.val, u.property, rfl⟩)⟩
        map_rel' := fun h ↦ h }
    have hreach_x : ∀ w : P, (F.induce (P : Set (Fin q))).Reachable ⟨x, hxP⟩ w := by
      rintro ⟨w, hw⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hw)
      have hr := reachable_induce_of_mem_support p hmem (List.mem_toFinset.mp hu)
      exact ⟨(hr.some).map hom⟩
    exact @Connected.mk _ _ (fun a b ↦ (hreach_x a).symm.trans (hreach_x b)) ⟨⟨x, hxP⟩⟩
  exact ⟨P, hPU, hxP, hyP, hP_card, hP_conn⟩

private lemma card_subtype_filter_notMem {V : Type*} [DecidableEq V]
    (U : Finset V) (S : Finset V) :
    (Finset.univ.filter fun u : U ↦ u.val ∉ S).card = (U \ S).card := by
  refine Finset.card_bij (fun u _ ↦ u.val) (fun u hu ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
  · exact Finset.mem_sdiff.mpr ⟨u.property, (Finset.mem_filter.mp hu).2⟩
  · obtain ⟨hzU, hzS⟩ := Finset.mem_sdiff.mp hz
    exact ⟨⟨z, hzU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS⟩, rfl⟩

/-- Resilient core properties shared by both branches of the connectivity dichotomy. -/
private structure IsResilientCore {q₀ : ℕ} (G₀ : SimpleGraph (Fin q₀)) [DecidableRel G₀.Adj]
    (r s : ℕ) : Prop where
  q_pos : 0 < q₀
  u_pos : ∀ M : Finset (Fin q₀), M.card < 5 * r * s → 0 < (Finset.univ \ M).card
  q_le_three_u : ∀ M : Finset (Fin q₀), M.card < 5 * r * s → q₀ ≤ 3 * (Finset.univ \ M).card
  non_nbhd_le : ∀ M : Finset (Fin q₀), M.card < 5 * r * s → ∀ v : Fin q₀,
    5 * ((Finset.univ \ M) \ G₀.neighborFinset v).card ≤ 3 * (Finset.univ \ M).card
  short_conn : ∀ M : Finset (Fin q₀), M.card < 5 * r * s →
    ∀ x ∈ Finset.univ \ M, ∀ y ∈ Finset.univ \ M,
      ∃ P : Finset (Fin q₀), P ⊆ Finset.univ \ M ∧ x ∈ P ∧ y ∈ P ∧ P.card ≤ 6 ∧
        (G₀.induce (P : Set (Fin q₀))).Connected

private lemma exists_resilient_core_minor {q : ℕ} (F : SimpleGraph (Fin q)) {r s : ℕ}
    (hr : 3 ≤ r) (hs : 10 ≤ s) (hq_gt : 40 * r * s < q) (hq_le : q ≤ 80 * r * s)
    (hdeg : ∀ v : Fin q, 40 * r * s ≤ (F.neighborSet v).ncard) :
    ∃ (q₀ : ℕ) (G₀ : SimpleGraph (Fin q₀)),
      IsMinor G₀ F ∧ ∀ [DecidableRel G₀.Adj], IsResilientCore G₀ r s := by
  classical
  set rs := r * s
  have hrs_pos : 0 < rs := by positivity
  have hq_gt_rs : 40 * rs < q := by convert hq_gt using 1; ring
  have hq_le_rs : q ≤ 80 * rs := by convert hq_le using 1; ring
  have hF_deg : ∀ v : Fin q, 40 * rs ≤ (F.neighborFinset v).card := by
    intro v
    rw [← Set.ncard_coe_finset, F.coe_neighborFinset]
    convert hdeg v using 1; ring
  have hSdiff_inter : ∀ {m : ℕ} (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
      (M : Finset (Fin m)) (v : Fin m) {B : ℕ},
      B + M.card ≤ (H.neighborFinset v).card →
        B ≤ ((Finset.univ \ M) ∩ H.neighborFinset v).card := by
    intro m H _ M v B hB
    have hsub : H.neighborFinset v ⊆ ((Finset.univ \ M) ∩ H.neighborFinset v) ∪ M := by
      intro z hz
      by_cases hzM : z ∈ M
      · exact Finset.mem_union_right _ hzM
      · exact Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzM⟩, hz⟩)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  by_cases hAllConn :
      ∀ M : Finset (Fin q), M.card < 5 * r * s →
        (F.induce ((Finset.univ \ M : Finset (Fin q)) : Set (Fin q))).Connected
  · refine ⟨q, F, IsMinor.refl F, fun {inst} ↦ ?_⟩
    obtain ⟨rfl⟩ : inst = Classical.decRel F.Adj := Subsingleton.elim _ _
    have hU_inter : ∀ M : Finset (Fin q), M.card < 5 * rs → ∀ v : Fin q,
        35 * rs < ((Finset.univ \ M) ∩ F.neighborFinset v).card := by
      intro M hM v
      have hv := hF_deg v
      have hge := hSdiff_inter F M v (B := 35 * rs + 1) (by omega)
      omega
    have hU_gt : ∀ M : Finset (Fin q), M.card < 5 * rs → 35 * rs < (Finset.univ \ M).card := by
      intro M hM
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
      omega
    refine
      { q_pos := by omega
        u_pos := fun M hM ↦ by
          have hM' : M.card < 5 * rs := by convert hM using 1; ring
          have := hU_gt M hM'; omega
        q_le_three_u := fun M hM ↦ by
          have hM' : M.card < 5 * rs := by convert hM using 1; ring
          have := hU_gt M hM'; omega
        non_nbhd_le := fun M hM v ↦ ?_
        short_conn := fun M hM x hx y hy ↦ ?_ }
    · have hM' : M.card < 5 * rs := by convert hM using 1; ring
      let U := Finset.univ \ M
      have hsplit := Finset.card_sdiff_add_card_inter U (F.neighborFinset v)
      have hU_le : U.card ≤ 80 * rs :=
        (Finset.card_le_univ U).trans (by simpa using hq_le_rs)
      have hint : 35 * rs < (U ∩ F.neighborFinset v).card := hU_inter M hM' v
      change 5 * (U \ F.neighborFinset v).card ≤ 3 * U.card
      omega
    · have hM' : M.card < 5 * rs := by convert hM using 1; ring
      let U := Finset.univ \ M
      have hU_le : U.card ≤ 80 * r * s :=
        (Finset.card_le_univ U).trans (by simpa using hq_le)
      refine exists_short_connected_subset_of_connected F (hAllConn M hM) hU_le (fun u ↦ ?_) hx hy
      have heq_deg :
          (F.induce (U : Set (Fin q))).degree u = (U ∩ F.neighborFinset u.val).card := by
        rw [← card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun z hz ↦ ?_)
        · have hadj : F.Adj u.val w.val :=
            ((F.induce (U : Set (Fin q))).mem_neighborFinset u w).mp hw
          exact Finset.mem_inter.mpr ⟨w.property, (F.mem_neighborFinset u.val w.val).mpr hadj⟩
        · obtain ⟨hzU, hzN⟩ := Finset.mem_inter.mp hz
          refine ⟨⟨z, hzU⟩,
            ((F.induce (U : Set (Fin q))).mem_neighborFinset u ⟨z, hzU⟩).mpr ?_, rfl⟩
          exact (F.mem_neighborFinset u.val z).mp hzN
      rw [heq_deg]
      have hint := hU_inter M hM' u.val
      convert hint using 1; ring
  · push Not at hAllConn
    obtain ⟨M₀, hM₀, hNotConn⟩ := hAllConn
    have hM₀_rs : M₀.card < 5 * rs := by convert hM₀ using 1; ring
    let U₀ : Finset (Fin q) := Finset.univ \ M₀
    let GU₀ := F.induce (U₀ : Set (Fin q))
    have hU₀_gt : 35 * rs < U₀.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M₀), Finset.card_univ, Fintype.card_fin]
      omega
    have hU₀_inter : ∀ v : Fin q, 35 * rs < (U₀ ∩ F.neighborFinset v).card := by
      intro v
      have hv := hF_deg v
      have hge := hSdiff_inter F M₀ v (B := 35 * rs + 1) (by omega)
      change 35 * rs < ((Finset.univ \ M₀) ∩ F.neighborFinset v).card
      omega
    have hne_U₀ : Nonempty U₀ := Finset.Nonempty.coe_sort (Finset.card_pos.mp (by omega))
    have hNotPre : ¬ GU₀.Preconnected := fun hpre ↦ hNotConn (@Connected.mk _ _ hpre hne_U₀)
    have hex_ab : ∃ a b : U₀, ¬ GU₀.Reachable a b := by
      by_contra! hall; exact hNotPre hall
    obtain ⟨a, b, hab_not⟩ := hex_ab
    let C₀ : Finset U₀ := Finset.univ.filter fun u : U₀ ↦ GU₀.Reachable a u
    let C : Finset (Fin q) := C₀.map ⟨Subtype.val, Subtype.val_injective⟩
    have hC_closed : ∀ x ∈ C, U₀ ∩ F.neighborFinset x ⊆ C := by
      intro x hx z hz
      obtain ⟨u, huC₀, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hzU₀, hzN⟩ := Finset.mem_inter.mp hz
      have hreach_u : GU₀.Reachable a u := (Finset.mem_filter.mp huC₀).2
      have hadj : GU₀.Adj u ⟨z, hzU₀⟩ := (F.mem_neighborFinset u.val z).mp hzN
      exact Finset.mem_map.mpr ⟨⟨z, hzU₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_u.trans hadj.reachable⟩, rfl⟩
    have haC : a.val ∈ C :=
      Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl a⟩, rfl⟩
    have hC_gt : 35 * rs < C.card :=
      lt_of_lt_of_le (hU₀_inter a.val) (Finset.card_le_card (hC_closed a.val haC))
    have hb_disj : U₀ ∩ F.neighborFinset b.val ⊆ U₀ \ C := by
      intro z hz
      obtain ⟨hzU₀, hzN⟩ := Finset.mem_inter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzU₀, fun hzC ↦ ?_⟩
      obtain ⟨u, huC₀, hu_eq⟩ := Finset.mem_map.mp hzC
      obtain ⟨rfl⟩ : u = ⟨z, hzU₀⟩ := Subtype.ext hu_eq
      have hreach_z : GU₀.Reachable a ⟨z, hzU₀⟩ := (Finset.mem_filter.mp huC₀).2
      have hadj_bz : GU₀.Adj ⟨z, hzU₀⟩ b := ((F.mem_neighborFinset b.val z).mp hzN).symm
      exact hab_not (hreach_z.trans hadj_bz.reachable)
    have hC_sub_U₀ : C ⊆ U₀ := by
      intro z hz; obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hz; exact u.property
    have hU₀C_gt : 35 * rs < (U₀ \ C).card :=
      lt_of_lt_of_le (hU₀_inter b.val) (Finset.card_le_card hb_disj)
    have hC_lt : C.card < 45 * rs := by
      have hadd := Finset.card_sdiff_add_card_eq_card hC_sub_U₀
      have hU₀_le : U₀.card ≤ 80 * rs :=
        (Finset.card_le_univ U₀).trans (by simpa using hq_le_rs)
      omega
    let q₀ := C.card
    let φ : Fin q₀ ≃ C := (Fintype.equivFinOfCardEq (by simp [q₀])).symm
    let G₀ : SimpleGraph (Fin q₀) := (F.induce (C : Set (Fin q))).comap φ
    have hiso₀ : G₀ ≃g F.induce (C : Set (Fin q)) := Iso.comap φ _
    have hG₀F : IsMinor G₀ F := hiso₀.isMinor_congr_left.mpr (isMinor_induce F (C : Set (Fin q)))
    refine ⟨q₀, G₀, hG₀F, fun {inst} ↦ ?_⟩
    obtain ⟨rfl⟩ : inst = Classical.decRel G₀.Adj := Subsingleton.elim _ _
    have hG₀_deg : ∀ v : Fin q₀, 35 * rs < (G₀.neighborFinset v).card := by
      intro v
      have hv_sub : U₀ ∩ F.neighborFinset (φ v).val ⊆ C := hC_closed (φ v).val (φ v).property
      have hcard_eq : (G₀.neighborFinset v).card = (C ∩ F.neighborFinset (φ v).val).card := by
        refine Finset.card_bij (fun w _ ↦ (φ w).val) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ φ.injective (Subtype.ext h)) (fun z hz ↦ ?_)
        · have hadj : G₀.Adj v w := (G₀.mem_neighborFinset v w).mp hw
          exact Finset.mem_inter.mpr ⟨(φ w).property, (F.mem_neighborFinset (φ v).val
              (φ w).val).mpr hadj⟩
        · obtain ⟨hzC, hzN⟩ := Finset.mem_inter.mp hz
          refine ⟨φ.symm ⟨z, hzC⟩, (G₀.mem_neighborFinset v _).mpr ?_, by simp⟩
          change F.Adj (φ v).val (φ (φ.symm ⟨z, hzC⟩)).val
          simpa using (F.mem_neighborFinset (φ v).val z).mp hzN
      rw [hcard_eq]
      exact lt_of_lt_of_le (hU₀_inter (φ v).val)
        (Finset.card_le_card (Finset.subset_inter hv_sub Finset.inter_subset_right))
    have hU'_inter : ∀ M : Finset (Fin q₀), M.card < 5 * rs → ∀ v : Fin q₀,
        30 * rs < ((Finset.univ \ M) ∩ G₀.neighborFinset v).card := by
      intro M hM v
      have hv := hG₀_deg v
      have hge := hSdiff_inter G₀ M v (B := 30 * rs + 1) (by omega)
      omega
    have hU'_gt : ∀ M : Finset (Fin q₀), M.card < 5 * rs → 30 * rs < (Finset.univ \ M).card := by
      intro M hM
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, Fintype.card_fin]
      omega
    refine
      { q_pos := by omega
        u_pos := fun M hM ↦ by
          have hM' : M.card < 5 * rs := by convert hM using 1; ring
          have := hU'_gt M hM'; omega
        q_le_three_u := fun M hM ↦ by
          have hM' : M.card < 5 * rs := by convert hM using 1; ring
          have := hU'_gt M hM'; omega
        non_nbhd_le := fun M hM v ↦ ?_
        short_conn := fun M hM x hx y hy ↦ ?_ }
    · have hM' : M.card < 5 * rs := by convert hM using 1; ring
      let U := Finset.univ \ M
      have hsplit := Finset.card_sdiff_add_card_inter U (G₀.neighborFinset v)
      have hU_lt : U.card < 45 * rs :=
        lt_of_le_of_lt (Finset.card_le_univ U) (by simpa using hC_lt)
      have hint : 30 * rs < (U ∩ G₀.neighborFinset v).card := hU'_inter M hM' v
      change 5 * (U \ G₀.neighborFinset v).card ≤ 3 * U.card
      omega
    · have hM' : M.card < 5 * rs := by convert hM using 1; ring
      let U := Finset.univ \ M
      have hxN : 30 * rs < (U ∩ G₀.neighborFinset x).card := hU'_inter M hM' x
      have hyN : 30 * rs < (U ∩ G₀.neighborFinset y).card := hU'_inter M hM' y
      have hunion_lt :
          ((U ∩ G₀.neighborFinset x) ∪ (U ∩ G₀.neighborFinset y)).card < 45 * rs :=
        lt_of_le_of_lt (Finset.card_le_univ _) (by simpa using hC_lt)
      have hinter_pos :
          0 < ((U ∩ G₀.neighborFinset x) ∩ (U ∩ G₀.neighborFinset y)).card := by
        have hiu := Finset.card_union_add_card_inter (U ∩ G₀.neighborFinset x)
          (U ∩ G₀.neighborFinset y)
        omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
      obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
      have hzU : z ∈ U := (Finset.mem_inter.mp hz1).1
      have hxz : G₀.Adj x z := (G₀.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz1).2
      have hyz : G₀.Adj y z := (G₀.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz2).2
      let P : Finset (Fin q₀) := {x, z, y}
      have hPU : P ⊆ U := by
        intro w hw
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> assumption
      have hP_card : P.card ≤ 6 := by
        calc
          P.card ≤ (insert z ({y} : Finset (Fin q₀))).card + 1 := Finset.card_insert_le x _
          _ ≤ ({y} : Finset (Fin q₀)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le z _
          _ ≤ 6 := by simp
      have hzP : z ∈ P := by simp [P]
      have hxP : x ∈ P := by simp [P]
      have hyP : y ∈ P := by simp [P]
      have hP_conn : (G₀.induce (P : Set (Fin q₀))).Connected := by
        have hreach_z : ∀ w : P, (G₀.induce (P : Set (Fin q₀))).Reachable ⟨z, hzP⟩ w := by
          rintro ⟨w, hw⟩
          have hw' : w = x ∨ w = z ∨ w = y := by simpa [P] using hw
          rcases hw' with hwx | hwz | hwy
          · subst w
            exact (show (G₀.induce (P : Set (Fin q₀))).Adj ⟨z, hzP⟩ ⟨x, hxP⟩ from
              hxz.symm).reachable
          · subst w; exact Reachable.refl _
          · subst w
            exact (show (G₀.induce (P : Set (Fin q₀))).Adj ⟨z, hzP⟩ ⟨y, hyP⟩ from
              hyz.symm).reachable
        exact @Connected.mk _ _ (fun a b ↦ (hreach_z a).symm.trans (hreach_z b)) ⟨⟨z, hzP⟩⟩
      exact ⟨P, hPU, hxP, hyP, hP_card, hP_conn⟩

/-- Open neighborhood of a vertex subset `A` in `G₀`. -/
private def setNbhd {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] (G₀ : SimpleGraph V₀)
    [DecidableRel G₀.Adj] (A : Finset V₀) : Finset V₀ :=
  A.biUnion fun a ↦ G₀.neighborFinset a

private lemma mem_setNbhd_iff {V₀ : Type*} [Fintype V₀] [DecidableEq V₀] {G₀ : SimpleGraph V₀}
    [DecidableRel G₀.Adj] {A : Finset V₀} {v : V₀} :
    v ∈ setNbhd G₀ A ↔ ∃ a ∈ A, G₀.Adj a v := by
  simp [setNbhd]

private lemma card_pi_sub_finset {U : Type*} [Fintype U] [DecidableEq U] (s : ℕ)
    (S : Finset U) :
    (Finset.univ.filter fun x : Fin s → U ↦ ∀ j : Fin s, x j ∈ S).card = S.card ^ s := by
  have heq :
      (Finset.univ.filter fun x : Fin s → U ↦ ∀ j : Fin s, x j ∈ S) =
        Fintype.piFinset (fun _ : Fin s ↦ S) := by
    ext x; simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset_const]

private lemma exists_dominating_hitting_tuple {q₀ : ℕ} (G₀ : SimpleGraph (Fin q₀))
    [DecidableRel G₀.Adj] {r t : ℕ} (hr : 3 ≤ r) (ht : t < r)
    (hc : IsResilientCore G₀ r (ktParamS r)) {M : Finset (Fin q₀)}
    (hM : M.card < 5 * r * ktParamS r) (B : Fin t → Finset (Fin q₀))
    (hB_dom : ∀ i : Fin t,
      (Finset.univ \ setNbhd G₀ (B i)).card * 5 ^ ktParamK r ≤ q₀ * 3 ^ ktParamK r) :
    ∃ x : Fin (ktParamS r) → (Finset.univ \ M : Finset (Fin q₀)),
      (Finset.univ \ setNbhd G₀ (Finset.univ.image fun j ↦ (x j).val)).card * 5 ^ ktParamK r ≤
        q₀ * 3 ^ ktParamK r ∧
      ∀ i : Fin t, ∃ j : Fin (ktParamS r), (x j).val ∈ setNbhd G₀ (B i) := by
  set k := ktParamK r
  set s := ktParamS r
  have hk : 5 ≤ k := five_le_ktParamK hr
  have hs_eq : s = 2 * k := rfl
  let U : Finset (Fin q₀) := Finset.univ \ M
  have hU_pos : 0 < U.card := hc.u_pos M hM
  have hq_le : q₀ ≤ 3 * U.card := hc.q_le_three_u M hM
  let imgX : (Fin s → U) → Finset (Fin q₀) := fun x ↦ Finset.univ.image fun j ↦ (x j).val
  let Bad₁ : Finset (Fin s → U) :=
    Finset.univ.filter fun x ↦ q₀ * 3 ^ k < (Finset.univ \ setNbhd G₀ (imgX x)).card * 5 ^ k
  have hBad₁_bound : 2 * Bad₁.card < U.card ^ s := by
    have hsum_eq :
        ∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card =
          ∑ v : Fin q₀, (U \ G₀.neighborFinset v).card ^ s := by
      have hlhs :
          ∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card =
            ∑ v : Fin q₀,
              (Finset.univ.filter fun x : Fin s → U ↦ v ∉ setNbhd G₀ (imgX x)).card := by
        calc
          ∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card
            = ∑ x : Fin s → U,
                (Finset.univ.filter fun v : Fin q₀ ↦ v ∉ setNbhd G₀ (imgX x)).card := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              congr 1; ext v; simp
          _ = ∑ v : Fin q₀,
                (Finset.univ.filter fun x : Fin s → U ↦ v ∉ setNbhd G₀ (imgX x)).card := by
              simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [hlhs]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      let Sv : Finset U := Finset.univ.filter fun u : U ↦ u.val ∉ G₀.neighborFinset v
      have hfilt :
          (Finset.univ.filter fun x : Fin s → U ↦ v ∉ setNbhd G₀ (imgX x)) =
            Finset.univ.filter fun x : Fin s → U ↦ ∀ j : Fin s, x j ∈ Sv := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_setNbhd_iff, imgX,
          Finset.mem_image, Sv]
        refine ⟨fun h j hadj ↦ h ⟨(x j).val, ⟨j, rfl⟩,
          ((G₀.mem_neighborFinset v (x j).val).mp hadj).symm⟩, ?_⟩
        rintro h ⟨a, ⟨j, rfl⟩, hadj⟩
        exact h j ((G₀.mem_neighborFinset v (x j).val).mpr hadj.symm)
      rw [hfilt, card_pi_sub_finset s Sv, card_subtype_filter_notMem U (G₀.neighborFinset v)]
    have hsum_ub :
        (∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card) * 5 ^ s ≤
          q₀ * U.card ^ s * 3 ^ s := by
      rw [hsum_eq, Finset.sum_mul]
      calc
        ∑ v : Fin q₀, (U \ G₀.neighborFinset v).card ^ s * 5 ^ s
          ≤ ∑ _v : Fin q₀, U.card ^ s * 3 ^ s := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            calc
              (U \ G₀.neighborFinset v).card ^ s * 5 ^ s
                = (5 * (U \ G₀.neighborFinset v).card) ^ s := by ring
              _ ≤ (3 * U.card) ^ s := Nat.pow_le_pow_left (hc.non_nbhd_le M hM v) s
              _ = U.card ^ s * 3 ^ s := by ring
        _ = q₀ * U.card ^ s * 3 ^ s := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hBad₁_lb :
        Bad₁.card * (q₀ * 3 ^ k) * 5 ^ k ≤
          (∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card) * 5 ^ s := by
      have hsub_sum :
          ∑ _x ∈ Bad₁, (q₀ * 3 ^ k) ≤
            ∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card * 5 ^ k :=
        (Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2.le).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul] at hsub_sum
      have h5s : 5 ^ k * 5 ^ k = 5 ^ s := by rw [← pow_add, ← two_mul, hs_eq]
      calc
        Bad₁.card * (q₀ * 3 ^ k) * 5 ^ k
          ≤ (∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card) * 5 ^ k * 5 ^ k :=
            Nat.mul_le_mul_right (5 ^ k) hsub_sum
        _ = (∑ x : Fin s → U, (Finset.univ \ setNbhd G₀ (imgX x)).card) * 5 ^ s := by
            rw [mul_assoc, h5s]
    have h3s : 3 ^ k * 3 ^ k = 3 ^ s := by rw [← pow_add, ← two_mul, hs_eq]
    have hcomb :
        (q₀ * 3 ^ k) * (Bad₁.card * 5 ^ k) ≤ (q₀ * 3 ^ k) * (U.card ^ s * 3 ^ k) := by
      calc
        (q₀ * 3 ^ k) * (Bad₁.card * 5 ^ k) = Bad₁.card * (q₀ * 3 ^ k) * 5 ^ k := by ring
        _ ≤ q₀ * U.card ^ s * 3 ^ s := hBad₁_lb.trans hsum_ub
        _ = (q₀ * 3 ^ k) * (U.card ^ s * 3 ^ k) := by rw [← h3s]; ring
    have hcancel := Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hc.q_pos (pow_pos (by omega) k))
    have hlt_mul : (2 * Bad₁.card) * 5 ^ k < U.card ^ s * 5 ^ k := by
      calc
        (2 * Bad₁.card) * 5 ^ k = 2 * (Bad₁.card * 5 ^ k) := by ring
        _ ≤ 2 * (U.card ^ s * 3 ^ k) := Nat.mul_le_mul_left 2 hcancel
        _ = U.card ^ s * (2 * 3 ^ k) := by ring
        _ < U.card ^ s * 5 ^ k :=
          Nat.mul_lt_mul_of_pos_left (two_mul_three_pow_lt_five_pow hk) (pow_pos hU_pos s)
    exact lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le _)
  let Bad₂ : Fin t → Finset (Fin s → U) := fun i ↦
    Finset.univ.filter fun x ↦ ∀ j : Fin s, (x j).val ∉ setNbhd G₀ (B i)
  let Bad₂All : Finset (Fin s → U) := Finset.univ.biUnion Bad₂
  have hBad₂_bound : 2 * Bad₂All.card < U.card ^ s := by
    have hBad₂_i : ∀ i : Fin t,
        (Bad₂ i).card * 5 ^ (k * s) ≤ U.card ^ s * 3 ^ ((k + 1) * s) := by
      intro i
      let Si : Finset U := Finset.univ.filter fun u : U ↦ u.val ∉ setNbhd G₀ (B i)
      have hBad₂_eq : Bad₂ i = Finset.univ.filter fun x : Fin s → U ↦ ∀ j : Fin s, x j ∈ Si := by
        ext x; simp [Bad₂, Si]
      rw [hBad₂_eq, card_pi_sub_finset s Si, card_subtype_filter_notMem U (setNbhd G₀ (B i))]
      have hsub_dom : (U \ setNbhd G₀ (B i)).card * 5 ^ k ≤ U.card * 3 ^ (k + 1) := by
        have hle_u : (U \ setNbhd G₀ (B i)).card ≤ (Finset.univ \ setNbhd G₀ (B i)).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff (Finset.subset_univ U) Subset.rfl)
        calc
          (U \ setNbhd G₀ (B i)).card * 5 ^ k
            ≤ (Finset.univ \ setNbhd G₀ (B i)).card * 5 ^ k := Nat.mul_le_mul_right _ hle_u
          _ ≤ q₀ * 3 ^ k := hB_dom i
          _ ≤ (3 * U.card) * 3 ^ k := Nat.mul_le_mul_right _ hq_le
          _ = U.card * 3 ^ (k + 1) := by rw [pow_succ]; ring
      calc
        (U \ setNbhd G₀ (B i)).card ^ s * 5 ^ (k * s)
          = ((U \ setNbhd G₀ (B i)).card * 5 ^ k) ^ s := by rw [mul_pow, ← pow_mul]
        _ ≤ (U.card * 3 ^ (k + 1)) ^ s := Nat.pow_le_pow_left hsub_dom s
        _ = U.card ^ s * 3 ^ ((k + 1) * s) := by rw [mul_pow, ← pow_mul]
    have hBad₂All_le :
        Bad₂All.card * 5 ^ (k * s) ≤ r * U.card ^ s * 3 ^ ((k + 1) * s) := by
      calc
        Bad₂All.card * 5 ^ (k * s)
          ≤ (∑ i : Fin t, (Bad₂ i).card) * 5 ^ (k * s) :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ i : Fin t, (Bad₂ i).card * 5 ^ (k * s) := Finset.sum_mul _ _ _
        _ ≤ ∑ _i : Fin t, U.card ^ s * 3 ^ ((k + 1) * s) :=
            Finset.sum_le_sum fun i _ ↦ hBad₂_i i
        _ = t * (U.card ^ s * 3 ^ ((k + 1) * s)) := by simp
        _ ≤ r * (U.card ^ s * 3 ^ ((k + 1) * s)) := Nat.mul_le_mul_right _ ht.le
        _ = r * U.card ^ s * 3 ^ ((k + 1) * s) := by ring
    have hexp : 2 * r * 3 ^ ((k + 1) * s) < 5 ^ (k * s) :=
      two_mul_r_mul_three_pow_lt_five_pow hr
    have hlt_mul : (2 * Bad₂All.card) * 5 ^ (k * s) < U.card ^ s * 5 ^ (k * s) := by
      calc
        (2 * Bad₂All.card) * 5 ^ (k * s) = 2 * (Bad₂All.card * 5 ^ (k * s)) := by ring
        _ ≤ 2 * (r * U.card ^ s * 3 ^ ((k + 1) * s)) := Nat.mul_le_mul_left 2 hBad₂All_le
        _ = U.card ^ s * (2 * r * 3 ^ ((k + 1) * s)) := by ring
        _ < U.card ^ s * 5 ^ (k * s) := Nat.mul_lt_mul_of_pos_left hexp (pow_pos hU_pos s)
    exact lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le _)
  have hsdiff_pos : 0 < (Finset.univ \ (Bad₁ ∪ Bad₂All)).card := by
    have hcard_univ : (Finset.univ : Finset (Fin s → U)).card = U.card ^ s := by
      simp [Fintype.card_fin]
    have hu := Finset.card_union_le Bad₁ Bad₂All
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_univ]
    omega
  obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp hsdiff_pos
  have hx_not : x ∉ Bad₁ ∪ Bad₂All := (Finset.mem_sdiff.mp hx_mem).2
  refine ⟨x, ?_, fun i ↦ ?_⟩
  · have hx1 : x ∉ Bad₁ := fun h ↦ hx_not (Finset.mem_union_left _ h)
    simp only [Bad₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx1
    exact hx1
  · have hx2 : x ∉ Bad₂ i := fun h ↦
      hx_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩))
    simp only [Bad₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx2
    push Not at hx2
    exact hx2

private lemma connect_tuple_in_core {q₀ : ℕ} (G₀ : SimpleGraph (Fin q₀)) [DecidableRel G₀.Adj]
    {r s : ℕ} (hs : 10 ≤ s) (hc : IsResilientCore G₀ r s) {M : Finset (Fin q₀)}
    (hM : M.card < 5 * r * s) (x : Fin s → (Finset.univ \ M : Finset (Fin q₀))) :
    ∃ Bt : Finset (Fin q₀),
      Bt ⊆ Finset.univ \ M ∧
      (Finset.univ.image fun j ↦ (x j).val) ⊆ Bt ∧
      Bt.Nonempty ∧
      Bt.card < 5 * s ∧
      (G₀.induce (Bt : Set (Fin q₀))).Connected := by
  classical
  let U := Finset.univ \ M
  let j₀ : Fin s := ⟨0, by omega⟩
  have hPj_ex : ∀ j : Fin s, ∃ P : Finset (Fin q₀),
      P ⊆ U ∧ (x j₀).val ∈ P ∧ (x j).val ∈ P ∧ P.card ≤ 6 ∧
        (G₀.induce (P : Set (Fin q₀))).Connected :=
    fun j ↦ hc.short_conn M hM (x j₀).val (x j₀).property (x j).val (x j).property
  let P : Fin s → Finset (Fin q₀) := fun j ↦
    if j = j₀ then {(x j₀).val} else (hPj_ex j).choose
  have hP_sub : ∀ j : Fin s, P j ⊆ U := by
    intro j; by_cases hj : j = j₀
    · simp [P, hj, Finset.singleton_subset_iff]
    · simp [P, hj, (hPj_ex j).choose_spec.1]
  have hP_j₀ : ∀ j : Fin s, (x j₀).val ∈ P j := by
    intro j; by_cases hj : j = j₀
    · simp [P, hj]
    · simp [P, hj, (hPj_ex j).choose_spec.2.1]
  have hP_j : ∀ j : Fin s, (x j).val ∈ P j := by
    intro j; by_cases hj : j = j₀
    · subst hj; simp [P]
    · simp [P, hj, (hPj_ex j).choose_spec.2.2.1]
  have hP_card : ∀ j : Fin s, (P j).card ≤ 6 := by
    intro j; by_cases hj : j = j₀
    · simp [P, hj]
    · simp [P, hj, (hPj_ex j).choose_spec.2.2.2.1]
  have hP_conn : ∀ j : Fin s, (G₀.induce (P j : Set (Fin q₀))).Connected := by
    intro j; by_cases hj : j = j₀
    · have hP0 : P j = {(x j₀).val} := by simp [P, hj]
      rw [hP0]
      refine @Connected.mk _ _ (fun a b ↦ ?_)
        ⟨⟨(x j₀).val, Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩⟩
      have ha : a.val = (x j₀).val := Finset.mem_singleton.mp (Finset.mem_coe.mp a.property)
      have hb : b.val = (x j₀).val := Finset.mem_singleton.mp (Finset.mem_coe.mp b.property)
      obtain ⟨rfl⟩ : a = b := Subtype.ext (ha.trans hb.symm)
      exact Reachable.refl a
    · have hPn : P j = (hPj_ex j).choose := ite_eq_right_iff.mpr fun h ↦ absurd h hj
      rw [hPn]
      exact (hPj_ex j).choose_spec.2.2.2.2
  let Bt : Finset (Fin q₀) := Finset.univ.biUnion P
  have hBt_card : Bt.card < 5 * s := by
    have hBt_eq :
        Bt = insert (x j₀).val
          ((Finset.univ.erase j₀).biUnion fun j ↦ (P j).erase (x j₀).val) := by
      ext z
      simp only [Bt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase]
      by_cases hz : z = (x j₀).val
      · subst hz; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨j₀, hP_j₀ j₀⟩⟩
      · simp only [hz, false_or]
        refine ⟨fun ⟨j, hjP⟩ ↦ ⟨j, ⟨?_, trivial⟩, ⟨hz, hjP⟩⟩, fun ⟨j, _, _, hjP⟩ ↦ ⟨j, hjP⟩⟩
        rintro rfl
        simp only [P, ↓reduceIte, Finset.mem_singleton] at hjP
        exact hz hjP
    rw [hBt_eq]
    have hle1 :
        (insert (x j₀).val
          ((Finset.univ.erase j₀).biUnion fun j ↦ (P j).erase (x j₀).val)).card ≤
          1 + ∑ j ∈ Finset.univ.erase j₀, ((P j).erase (x j₀).val).card := by
      calc
        (insert (x j₀).val
          ((Finset.univ.erase j₀).biUnion fun j ↦ (P j).erase (x j₀).val)).card
          ≤ ((Finset.univ.erase j₀).biUnion fun j ↦ (P j).erase (x j₀).val).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ j ∈ Finset.univ.erase j₀, ((P j).erase (x j₀).val).card) + 1 := by
            gcongr; exact Finset.card_biUnion_le
        _ = 1 + ∑ j ∈ Finset.univ.erase j₀, ((P j).erase (x j₀).val).card := add_comm _ _
    have hle2 : ∑ j ∈ Finset.univ.erase j₀, ((P j).erase (x j₀).val).card ≤ (s - 1) * 5 := by
      calc
        ∑ j ∈ Finset.univ.erase j₀, ((P j).erase (x j₀).val).card
          ≤ ∑ _j ∈ Finset.univ.erase j₀, 5 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Finset.card_erase_of_mem (hP_j₀ j)]
            have := hP_card j
            omega
        _ = (s - 1) * 5 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hBt_conn : (G₀.induce (Bt : Set (Fin q₀))).Connected := by
    have hx0_Bt : (x j₀).val ∈ Bt :=
      Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hP_j₀ j₀⟩
    have hreach0 : ∀ w : Bt,
        (G₀.induce (Bt : Set (Fin q₀))).Reachable ⟨(x j₀).val, hx0_Bt⟩ w := by
      rintro ⟨w, hw⟩
      obtain ⟨j, _, hwP⟩ := Finset.mem_biUnion.mp hw
      have hsub_j : (P j : Set (Fin q₀)) ⊆ (Bt : Set (Fin q₀)) := fun z hz ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hz⟩)
      let hom : G₀.induce (P j : Set (Fin q₀)) →g G₀.induce (Bt : Set (Fin q₀)) :=
        { toFun := fun u ↦ ⟨u.val, hsub_j u.property⟩, map_rel' := fun h ↦ h }
      obtain ⟨walkP⟩ := (hP_conn j).preconnected ⟨(x j₀).val, hP_j₀ j⟩ ⟨w, hwP⟩
      exact ⟨walkP.map hom⟩
    exact @Connected.mk _ _ (fun a b ↦ (hreach0 a).symm.trans (hreach0 b)) ⟨⟨(x j₀).val, hx0_Bt⟩⟩
  refine ⟨Bt, Finset.biUnion_subset.mpr fun j _ ↦ hP_sub j, ?_, ?_, hBt_card, hBt_conn⟩
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, hj_eq⟩
    rw [← hj_eq]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hP_j j⟩
  · exact ⟨(x j₀).val, Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ j₀, hP_j₀ j₀⟩⟩

private lemma hasCliqueMinor_of_resilient_core {q₀ : ℕ} (G₀ : SimpleGraph (Fin q₀)) {r : ℕ}
    (hr : 3 ≤ r) (hcore : ∀ [DecidableRel G₀.Adj], IsResilientCore G₀ r (ktParamS r)) :
    G₀.HasCliqueMinor r := by
  classical
  set k := ktParamK r
  set s := ktParamS r
  have hs10 : 10 ≤ s := ten_le_ktParamS hr
  have hc : IsResilientCore G₀ r s := hcore
  let Inv (t : ℕ) (B : Fin t → Finset (Fin q₀)) : Prop :=
    (∀ i : Fin t, (B i).Nonempty) ∧
    (∀ i : Fin t, (G₀.induce (B i : Set (Fin q₀))).Connected) ∧
    (∀ i : Fin t, (B i).card < 5 * s) ∧
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
    (∀ i j : Fin t, i ≠ j → ∃ a ∈ B i, ∃ b ∈ B j, G₀.Adj a b) ∧
    (∀ i : Fin t, (Finset.univ \ setNbhd G₀ (B i)).card * 5 ^ k ≤ q₀ * 3 ^ k)
  have hStep : ∀ t : ℕ, t ≤ r → ∃ B : Fin t → Finset (Fin q₀), Inv t B := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ t ih =>
      intro ht_succ
      have ht_lt : t < r := Nat.lt_of_succ_le ht_succ
      obtain ⟨B, hB_ne, hB_conn, hB_card, hB_disj, hB_adj, hB_dom⟩ := ih (Nat.le_of_lt ht_lt)
      let M : Finset (Fin q₀) := Finset.univ.biUnion B
      have hM_lt : M.card < 5 * r * s := by
        have hbi : M.card ≤ ∑ i : Fin t, (B i).card := Finset.card_biUnion_le
        have hsum_le : ∑ i : Fin t, (B i).card ≤ t * (5 * s) := by
          calc
            ∑ i : Fin t, (B i).card ≤ ∑ _i : Fin t, 5 * s :=
              Finset.sum_le_sum fun i _ ↦ (hB_card i).le
            _ = t * (5 * s) := by simp
        have hmul_le : (t + 1) * (5 * s) ≤ r * (5 * s) := Nat.mul_le_mul_right (5 * s) ht_lt
        have h5s_pos : 0 < 5 * s := by omega
        have htr : t * (5 * s) + 5 * s ≤ 5 * r * s := by
          have : 5 * r * s = r * (5 * s) := by ring
          nlinarith
        omega
      obtain ⟨x, hx_dom, hx_hit⟩ := exists_dominating_hitting_tuple G₀ hr ht_lt hc hM_lt B hB_dom
      obtain ⟨Bt, hBt_sub_U, himg_sub, hBt_ne, hBt_card, hBt_conn⟩ :=
        connect_tuple_in_core G₀ hs10 hc hM_lt x
      have hBt_dom : (Finset.univ \ setNbhd G₀ Bt).card * 5 ^ k ≤ q₀ * 3 ^ k := by
        have hnbhd_mono : setNbhd G₀ (Finset.univ.image fun j ↦ (x j).val) ⊆ setNbhd G₀ Bt := by
          intro z hz
          obtain ⟨a, ha, hadj⟩ := mem_setNbhd_iff.mp hz
          exact mem_setNbhd_iff.mpr ⟨a, himg_sub ha, hadj⟩
        have hsdiff_sub :=
          Finset.sdiff_subset_sdiff (Subset.rfl : Finset.univ ⊆ Finset.univ) hnbhd_mono
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsdiff_sub)).trans hx_dom
      let B' : Fin (t + 1) → Finset (Fin q₀) := Fin.snoc B Bt
      have hB'_last : B' (Fin.last t) = Bt := Fin.snoc_last _ _
      have hB'_cast : ∀ i₀ : Fin t, B' i₀.castSucc = B i₀ := fun i₀ ↦ Fin.snoc_castSucc _ _ _
      have hBt_disj : ∀ i : Fin t, Disjoint (B i) Bt := by
        intro i
        rw [Finset.disjoint_left]
        intro z hzi hzBt
        exact (Finset.mem_sdiff.mp (hBt_sub_U hzBt)).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hzi⟩)
      have hBt_adj : ∀ i : Fin t, ∃ a ∈ B i, ∃ b ∈ Bt, G₀.Adj a b := by
        intro i
        obtain ⟨j, hj⟩ := hx_hit i
        obtain ⟨a, ha, hadj⟩ := mem_setNbhd_iff.mp hj
        exact ⟨a, ha, (x j).val, himg_sub (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩), hadj⟩
      refine ⟨B', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hB'_last]; exact hBt_ne
        | cast i₀ => rw [hB'_cast]; exact hB_ne i₀
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hB'_last]; exact hBt_conn
        | cast i₀ => rw [hB'_cast]; exact hB_conn i₀
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hB'_last]; exact hBt_card
        | cast i₀ => rw [hB'_cast]; exact hB_card i₀
      · intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j₀ => rw [hB'_last, hB'_cast]; exact (hBt_disj j₀).symm
        | cast i₀ =>
          cases j using Fin.lastCases with
          | last => rw [hB'_last, hB'_cast]; exact hBt_disj i₀
          | cast j₀ =>
            have hne₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
            rw [hB'_cast, hB'_cast]; exact hB_disj hne₀
      · intro i j hij
        cases i using Fin.lastCases with
        | last =>
          cases j using Fin.lastCases with
          | last => exact absurd rfl hij
          | cast j₀ =>
            obtain ⟨a, ha, b, hb, hab⟩ := hBt_adj j₀
            rw [hB'_last, hB'_cast]
            exact ⟨b, hb, a, ha, hab.symm⟩
        | cast i₀ =>
          cases j using Fin.lastCases with
          | last =>
            obtain ⟨a, ha, b, hb, hab⟩ := hBt_adj i₀
            rw [hB'_cast, hB'_last]
            exact ⟨a, ha, b, hb, hab⟩
          | cast j₀ =>
            have hne₀ : i₀ ≠ j₀ := fun h ↦ hij (congrArg Fin.castSucc h)
            obtain ⟨a, ha, b, hb, hab⟩ := hB_adj i₀ j₀ hne₀
            rw [hB'_cast, hB'_cast]
            exact ⟨a, ha, b, hb, hab⟩
      · intro i
        cases i using Fin.lastCases with
        | last => rw [hB'_last]; exact hBt_dom
        | cast i₀ => rw [hB'_cast]; exact hB_dom i₀
  obtain ⟨B, hB_ne, hB_conn, _, hB_disj, hB_adj, _⟩ := hStep r le_rfl
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨fun i ↦ (B i : Set (Fin q₀)), ?_⟩
  rw [isMinorModel_iff]
  exact ⟨fun i ↦ Finset.coe_nonempty.mpr (hB_ne i), hB_conn,
    fun i j hij ↦ Finset.disjoint_coe.mpr (hB_disj hij), fun i j hij ↦ hB_adj i j hij.ne⟩

/-! ### 5. Quantitative and Existential Kostochka–Thomason Theorems -/

/-- **Quantitative Kostochka–Thomason theorem (`3 ≤ r`)**: every finite simple graph `G` on `V`
with `440 * r * √(log r) * |V| < #G.edgeFinset` contains `K_r` as a minor. -/
theorem exists_hasCliqueMinor_of_card_edgeFinset_gt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (r : ℕ) (hr : 3 ≤ r)
    (hE : 440 * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card) :
    G.HasCliqueMinor r := by
  have hd_le := ktParamD_le_bound hr
  have hd_nat : ktParamD r * Fintype.card V < G.edgeFinset.card := by
    have hV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
    have hcast : ((ktParamD r * Fintype.card V : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hcast
  obtain ⟨q, F, hFG, hq_gt, hq_le, hF_deg⟩ :=
    exists_dense_neighborhood_minor G (ktParamD_pos hr) hd_nat
  have hq_gt' : 40 * r * ktParamS r < q := hq_gt
  have hq_le' : q ≤ 80 * r * ktParamS r := by
    have hd_eq : 2 * ktParamD r = 80 * r * ktParamS r := by dsimp only [ktParamD]; ring
    omega
  obtain ⟨q₀, G₀, hG₀F, hcore⟩ :=
    exists_resilient_core_minor F hr (ten_le_ktParamS hr) hq_gt' hq_le' hF_deg
  exact (hasCliqueMinor_of_resilient_core G₀ hr hcore).of_isMinor (hG₀F.trans hFG)

/-- **Quantitative Kostochka–Thomason theorem (all `r : ℕ`)**: every finite simple graph `G` on
`V` with `440 * r * √(log r) * |V| < #G.edgeFinset` contains `K_r` as a minor. -/
theorem exists_hasCliqueMinor_of_card_edgeFinset_gt_all {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ)
    (hE : 440 * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card) :
    G.HasCliqueMinor r := by
  rcases r with _ | _ | _ | r'
  · exact hasCliqueMinor_zero_aux G
  · rw [hasCliqueMinor_one_iff]
    have hpos : 0 < G.edgeFinset.card := by simpa using hE
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    refine Sym2.ind (fun u _ _ ↦ ⟨u⟩) e he
  · rw [hasCliqueMinor_two_iff]
    have hnn : 0 ≤ 440 * ((2 : ℕ) : ℝ) * Real.sqrt (Real.log (2 : ℕ)) * Fintype.card V := by
      positivity
    have hpos : 0 < G.edgeFinset.card := by
      have hlt : (0 : ℝ) < G.edgeFinset.card := lt_of_le_of_lt hnn hE
      exact_mod_cast hlt
    obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
    refine Sym2.ind (fun u v huv ↦ ⟨u, v, G.mem_edgeFinset.mp huv⟩) e he
  · exact exists_hasCliqueMinor_of_card_edgeFinset_gt G (r' + 3) (by omega) hE

/-- **Kostochka–Thomason theorem (`3 ≤ r`)**: there exists an absolute constant `c > 0` such that
every finite simple graph `G` with `c * r * √(log r) * |V| < #G.edgeFinset` contains `K_r` as a
minor for all `3 ≤ r`. -/
theorem kostochka_thomason :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
      3 ≤ r → c * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card →
        G.HasCliqueMinor r :=
  ⟨kostochkaThomasonConst, kostochkaThomasonConst_pos,
    fun G _ r hr hE ↦ exists_hasCliqueMinor_of_card_edgeFinset_gt G r hr
      (by rwa [kostochkaThomasonConst_def] at hE)⟩

/-- **Kostochka–Thomason theorem (all `r : ℕ`)**: there exists an absolute constant `c > 0` such
that every finite simple graph `G` with `c * r * √(log r) * |V| < #G.edgeFinset` contains `K_r`
as a minor for all `r : ℕ`. -/
theorem kostochka_thomason_all :
    ∃ c : ℝ, 0 < c ∧ ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] (r : ℕ),
      c * (r : ℝ) * Real.sqrt (Real.log r) * Fintype.card V < G.edgeFinset.card →
        G.HasCliqueMinor r :=
  ⟨kostochkaThomasonConst, kostochkaThomasonConst_pos,
    fun G _ r hE ↦ exists_hasCliqueMinor_of_card_edgeFinset_gt_all G r
      (by rwa [kostochkaThomasonConst_def] at hE)⟩

/-! ### 6. Base Cases and Hypothesis-Sharpness Witnesses -/

/-- The complete graph `completeGraph (Fin r)` contains `K_r` as a minor for every `r : ℕ`. -/
theorem hasCliqueMinor_completeGraph (r : ℕ) : (completeGraph (Fin r)).HasCliqueMinor r := by
  rw [hasCliqueMinor_iff]

/-- No finite graph on fewer than `r` vertices can contain `K_r` as a minor. -/
theorem not_hasCliqueMinor_of_card_lt {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (h : Fintype.card V < r) : ¬ G.HasCliqueMinor r :=
  fun hminor ↦ not_le_of_gt h hminor.le_card

/-- The edgeless graph `⊥` contains no `K_r` minor for any `2 ≤ r`. -/
theorem not_hasCliqueMinor_bot {V : Type*} {r : ℕ} (hr : 2 ≤ r) :
    ¬ (⊥ : SimpleGraph V).HasCliqueMinor r := by
  intro h
  obtain ⟨u, v, huv⟩ := hasCliqueMinor_two_iff.mp (h.mono hr)
  exact huv

/-- `SimpleGraph.uniformDisjointCliques m k` is `(k - 1)`-regular for every `m, k : ℕ`. In
particular, at `k = r - 1` (`2 ≤ r`), `m K_{r-1}` is `(r - 2)`-regular with
`2 * #(uniformDisjointCliques m (r - 1)).edgeFinset = m * (r - 1) * (r - 2)` by
`two_mul_card_edgeFinset_uniformDisjointCliques`. -/
theorem isRegularOfDegree_disjointCliques (m k : ℕ) :
    (uniformDisjointCliques m k).IsRegularOfDegree (k - 1) :=
  isRegularOfDegree_uniformDisjointCliques m k

/-- **Linear-density sharpness witness**: for every `m, k, r : ℕ` with `1 ≤ r` and `k < r`, the
`(k - 1)`-regular disjoint union `uniformDisjointCliques m k` of `m` copies of `K_k` contains no
`K_r` minor (in particular, for `2 ≤ r` and `k = r - 1`, `m K_{r-1}` is `(r - 2)`-regular with no
`K_r` minor), showing that a linear edge threshold `c * r * |V|` cannot force a `K_r` minor on
arbitrarily large graphs. -/
theorem not_hasCliqueMinor_disjointCliques (m k r : ℕ) (hr : 1 ≤ r) (hkr : k < r) :
    ¬ (uniformDisjointCliques m k).HasCliqueMinor r := by
  have hwalk_fst :
      ∀ {S : Set (Fin m × Fin k)} {a b : S},
        ((uniformDisjointCliques m k).induce S).Walk a b → a.val.1 = b.val.1 := fun w ↦
    map_eq_of_walk_disjointCliques (Embedding.induce _).toHom w
  rw [hasCliqueMinor_iff, isMinor_iff]
  rintro ⟨B, hB⟩
  let u₀ : Fin r := ⟨0, by omega⟩
  let rep : Fin r → Fin m × Fin k := fun u ↦ (hB.nonempty u).some
  have hrep_mem : ∀ u : Fin r, rep u ∈ B u := fun u ↦ (hB.nonempty u).some_mem
  have hsame_comp : ∀ u : Fin r, ∀ z ∈ B u, z.1 = (rep u).1 := by
    intro u z hz
    obtain ⟨w⟩ := (hB.connected u).preconnected ⟨z, hz⟩ ⟨rep u, hrep_mem u⟩
    exact hwalk_fst w
  have hrep_fst : ∀ u : Fin r, (rep u).1 = (rep u₀).1 := by
    intro u
    by_cases hu : u = u₀
    · rw [hu]
    · obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (hu : (completeGraph (Fin r)).Adj u u₀)
      calc
        (rep u).1 = x.1 := (hsame_comp u x hx).symm
        _ = y.1 := hxy.2
        _ = (rep u₀).1 := hsame_comp u₀ y hy
  have hinj_snd : Function.Injective (fun u : Fin r ↦ (rep u).2) := by
    intro u v huv
    have hrep_eq : rep u = rep v := Prod.ext ((hrep_fst u).trans (hrep_fst v).symm) huv
    by_contra hne
    exact Set.disjoint_left.mp (hB.disjoint hne) (hrep_mem u) (hrep_eq ▸ hrep_mem v)
  have hle := Fintype.card_le_of_injective _ hinj_snd
  simp only [Fintype.card_fin] at hle
  omega

end SimpleGraph
