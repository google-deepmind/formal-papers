/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atom-Bond Sum-Connectivity Index of Finite Simple Graphs

Reusable (under standard Lean axioms) foundations for the atom-bond sum-connectivity (ABS) degree
kernel and topological index $\mathrm{ABS}(G)$ on finite simple graphs:

1. **ABS degree kernel (`ABSKernel`)**:
   - `SimpleGraph.absWeight` ($f(x, y) = \sqrt{(x + y - 2)/(x + y)}$).
   - Symmetry, nonnegativity, strict positivity for $x + y > 2$, strict upper bound
     $f(x, y) < 1$, and monotonicity and strict monotonicity of $f$ in $x + y$ on $x + y \ge 2$.
2. **Atom-bond sum-connectivity index (`ABSIndex`)**:
   - `SimpleGraph.absIndex` ($\mathrm{ABS}(G)$) defined via `SimpleGraph.edgeDegreeSum`.
   - `@[simp, grind =] absIndex_bot`, `absIndex_nonneg`, `Iso.absIndex_eq`,
     `IsRegularOfDegree.absIndex_eq`, `absIndex_top`, and `absIndex_starGraph`.
   - Spanning-subgraph monotonicity (`SimpleGraph.absIndex_mono`) and strict monotonicity under
     edge addition on connected graphs (`SimpleGraph.absIndex_lt_absIndex_sup_edge`,
     `SimpleGraph.absIndex_lt_of_lt`).
3. **Concrete `[Nontrivial]` witnesses (`Witnesses`)**:
   - Exact evaluations on $K_3$ and $S_3$.

## Main declarations

- `SimpleGraph.absWeight`, `SimpleGraph.absWeight_def`, `SimpleGraph.absWeight_comm`,
  `SimpleGraph.absWeight_nonneg`, `SimpleGraph.absWeight_eq_sqrt_one_sub`,
  `SimpleGraph.absWeight_self`, `SimpleGraph.absWeight_one_left`, `SimpleGraph.absWeight_pos`,
  `SimpleGraph.absWeight_eq_zero_of_add_eq_two`, `SimpleGraph.absWeight_lt_one`,
  `SimpleGraph.absWeight_strictMono_of_add_lt`, `SimpleGraph.absWeight_le_of_add_le`.
- `SimpleGraph.absIndex`, `SimpleGraph.absIndex_def`, `SimpleGraph.absIndex_congr_decidable`,
  `SimpleGraph.absIndex_bot`, `SimpleGraph.absIndex_nonneg`, `SimpleGraph.Iso.absIndex_eq`,
  `SimpleGraph.IsRegularOfDegree.absIndex_eq`, `SimpleGraph.absIndex_top`,
  `SimpleGraph.absIndex_starGraph`, `SimpleGraph.absIndex_mono`,
  `SimpleGraph.absIndex_lt_absIndex_sup_edge`, `SimpleGraph.absIndex_lt_of_lt`.
- `SimpleGraph.absIndex_top_fin_three`, `SimpleGraph.absIndex_starGraph_fin_four`.

## References

* Tariq Alraqad, Hisham Saber, Akbar Ali, Abeer M. Albalahi, *On the Maximum Atom-Bond
  Sum-Connectivity Index of Graphs*, arXiv:2302.01905 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. ABS Degree Kernel and Analytic Monotonicity / Convexity -/

section ABSKernel

/-- The **atom-bond sum-connectivity (ABS) degree kernel**
$f(x, y) = \sqrt{\frac{x + y - 2}{x + y}}$. -/
noncomputable def absWeight (x y : ℝ) : ℝ :=
  Real.sqrt ((x + y - 2) / (x + y))

/-- Definitional unfolding of `SimpleGraph.absWeight`. -/
theorem absWeight_def (x y : ℝ) :
    absWeight x y = Real.sqrt ((x + y - 2) / (x + y)) := rfl

/-- Symmetry of `SimpleGraph.absWeight`. -/
theorem absWeight_comm (x y : ℝ) : absWeight x y = absWeight y x := by
  simp only [absWeight_def, add_comm]

/-- Nonnegativity of `SimpleGraph.absWeight`. -/
theorem absWeight_nonneg (x y : ℝ) : 0 ≤ absWeight x y :=
  Real.sqrt_nonneg _

/-- Rewriting `SimpleGraph.absWeight` as $\sqrt{1 - 2 / (x + y)}$ when $x + y \ne 0$. -/
theorem absWeight_eq_sqrt_one_sub {x y : ℝ} (hxy : x + y ≠ 0) :
    absWeight x y = Real.sqrt (1 - 2 / (x + y)) := by
  rw [absWeight_def]
  congr 1
  field_simp

/-- Diagonal evaluation of `SimpleGraph.absWeight` for $x \ge 1$. -/
theorem absWeight_self {x : ℝ} (hx : 1 ≤ x) :
    absWeight x x = Real.sqrt ((x - 1) / x) := by
  rw [absWeight_def]
  congr 1
  have hx0 : x ≠ 0 := by linarith
  field_simp
  ring

/-- Evaluation of `SimpleGraph.absWeight` at $x = 1$. -/
theorem absWeight_one_left {y : ℝ} :
    absWeight 1 y = Real.sqrt ((y - 1) / (y + 1)) := by
  rw [absWeight_def]
  congr 1
  ring

/-- Positivity of `SimpleGraph.absWeight` whenever $x + y > 2$. -/
theorem absWeight_pos {x y : ℝ} (hxy : 2 < x + y) : 0 < absWeight x y :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

/-- Vanishing of `SimpleGraph.absWeight` when $x + y = 2$. -/
theorem absWeight_eq_zero_of_add_eq_two {x y : ℝ} (hxy : x + y = 2) :
    absWeight x y = 0 := by
  simp [absWeight_def, hxy]

/-- Strict upper bound `absWeight x y < 1` whenever $x + y > 0$. -/
theorem absWeight_lt_one {x y : ℝ} (hxy : 0 < x + y) : absWeight x y < 1 := by
  rcases le_or_gt (x + y) 2 with hle | hgt
  · rw [absWeight_def,
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hxy.le)]
    exact zero_lt_one
  · rw [absWeight_def, ← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) hxy.le) ?_
    rw [div_lt_one hxy]
    linarith

private noncomputable def absPhi (t : ℝ) : ℝ := Real.sqrt (1 - 2 / t)

private lemma absWeight_eq_absPhi {x y : ℝ} (hxy : x + y ≠ 0) :
    absWeight x y = absPhi (x + y) :=
  absWeight_eq_sqrt_one_sub hxy

private lemma absPhi_strictMonoOn : StrictMonoOn absPhi (Set.Ici 2) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  simp only [Set.mem_Ici] at ht₁ ht₂
  have ht1_pos : 0 < t₁ := by linarith
  have hdiv : 2 / t₂ < 2 / t₁ := div_lt_div_of_pos_left zero_lt_two ht1_pos hlt
  have hnonneg : 0 ≤ 1 - 2 / t₁ := by
    rw [sub_nonneg, div_le_one ht1_pos]
    exact ht₁
  exact Real.sqrt_lt_sqrt hnonneg (by linarith)

/-- Strict monotonicity of `SimpleGraph.absWeight` in the sum of its arguments on $x + y \ge 2$. -/
theorem absWeight_strictMono_of_add_lt {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : 2 ≤ x₁ + y₁) (h12 : x₁ + y₁ < x₂ + y₂) :
    absWeight x₁ y₁ < absWeight x₂ y₂ := by
  have h2 : 2 ≤ x₂ + y₂ := h1.trans h12.le
  rw [absWeight_eq_absPhi (by linarith), absWeight_eq_absPhi (by linarith)]
  exact absPhi_strictMonoOn h1 h2 h12

/-- Monotonicity of `SimpleGraph.absWeight` in the sum of its arguments on $x + y \ge 2$. -/
theorem absWeight_le_of_add_le {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : 2 ≤ x₁ + y₁) (h12 : x₁ + y₁ ≤ x₂ + y₂) :
    absWeight x₁ y₁ ≤ absWeight x₂ y₂ := by
  rcases eq_or_lt_of_le h12 with heq | hlt
  · rw [absWeight_def, absWeight_def, heq]
  · exact (absWeight_strictMono_of_add_lt h1 hlt).le

end ABSKernel

/-! ### 2. Atom-Bond Sum-Connectivity Index on Finite Simple Graphs -/

section ABSIndex

variable {V W : Type*} [Fintype V]

/-- The **atom-bond sum-connectivity (ABS) index**
$\mathrm{ABS}(G) = \sum_{\{u, v\} \in E(G)} \sqrt{\frac{d_u + d_v - 2}{d_u + d_v}}$
of a finite simple graph `G`. -/
noncomputable def absIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ absWeight (x : ℝ) (y : ℝ)) (fun _ _ ↦ absWeight_comm _ _)

/-- Definitional unfolding of `SimpleGraph.absIndex`. -/
theorem absIndex_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.absIndex = G.edgeDegreeSum (fun x y ↦ absWeight (x : ℝ) (y : ℝ))
      (fun _ _ ↦ absWeight_comm _ _) := rfl

/-- `SimpleGraph.absIndex` is independent of the choice of `DecidableRel G.Adj` instance. -/
theorem absIndex_congr_decidable (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) :
    @absIndex V _ G d₁ = @absIndex V _ G d₂ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

/-- Vanishing of `SimpleGraph.absIndex` on the edgeless graph `⊥`. -/
@[simp, grind =] theorem absIndex_bot : (⊥ : SimpleGraph V).absIndex = 0 :=
  edgeDegreeSum_bot _ _

/-- Nonnegativity of `SimpleGraph.absIndex`. -/
theorem absIndex_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ G.absIndex :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ absWeight_nonneg _ _

/-- Graph isomorphisms preserve `SimpleGraph.absIndex`. -/
theorem Iso.absIndex_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.absIndex = H.absIndex :=
  e.edgeDegreeSum_eq _ _

/-- Exact evaluation of `SimpleGraph.absIndex` on a $d$-regular graph. -/
theorem IsRegularOfDegree.absIndex_eq {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (h : G.IsRegularOfDegree d) :
    G.absIndex = (#G.edgeFinset : ℝ) * absWeight (d : ℝ) (d : ℝ) :=
  h.edgeDegreeSum_eq _ _

/-- Exact evaluation of `SimpleGraph.absIndex` on the complete graph `⊤` of order at least `2`. -/
theorem absIndex_top [DecidableEq V] (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).absIndex =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        Real.sqrt ((((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1))) := by
  rw [absIndex_def, edgeDegreeSum_top]
  have h1le : (1 : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ Fintype.card V - 1)
  rw [absWeight_self h1le]
  have hsub : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  rw [hsub]
  ring_nf

private lemma absWeight_mono_nat (x : ℕ) :
    Monotone fun y : ℕ ↦ absWeight (x : ℝ) (y : ℝ) := by
  intro a b hab
  dsimp only
  rcases lt_or_ge (x + a) 2 with hlt | hge
  · have hnonpos : ((x : ℝ) + (a : ℝ) - 2) / ((x : ℝ) + (a : ℝ)) ≤ 0 := by
      have hxa : (x : ℝ) + (a : ℝ) ≤ 2 := by exact_mod_cast (by omega : x + a ≤ 2)
      have hnum : (x : ℝ) + (a : ℝ) - 2 ≤ 0 := by linarith
      have hden : 0 ≤ (x : ℝ) + (a : ℝ) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg hnum hden
    rw [absWeight_def, Real.sqrt_eq_zero_of_nonpos hnonpos]
    exact absWeight_nonneg _ _
  · exact absWeight_le_of_add_le (by exact_mod_cast hge)
      (by exact_mod_cast Nat.add_le_add_left hab x)

/-- Spanning-subgraph monotonicity of `SimpleGraph.absIndex`: if `H ≤ G`, then
$\mathrm{ABS}(H) \le \mathrm{ABS}(G)$. -/
theorem absIndex_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) : H.absIndex ≤ G.absIndex :=
  edgeDegreeSum_mono hHG _ absWeight_mono_nat fun _ _ _ ↦ absWeight_nonneg _ _

private lemma one_le_degree_of_adj' {H : SimpleGraph V} [DecidableRel H.Adj]
    {x y : V} (hxy : H.Adj x y) : 1 ≤ H.degree x := by
  rw [← H.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨y, (H.mem_neighborFinset x y).mpr hxy⟩

/-- Strict edge-addition monotonicity of `SimpleGraph.absIndex` on connected graphs: if `G` is
connected and `u ≠ v` are non-adjacent vertices, then $\mathrm{ABS}(G) < \mathrm{ABS}(G + uv)$. -/
theorem absIndex_lt_absIndex_sup_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} (hne : u ≠ v) (hadj : ¬ G.Adj u v)
    [DecidableRel (G ⊔ fromEdgeSet {s(u, v)}).Adj] :
    G.absIndex < (G ⊔ fromEdgeSet {s(u, v)}).absIndex := by
  let G' : SimpleGraph V := G ⊔ fromEdgeSet {s(u, v)}
  have hG_le : G ≤ G' := le_sup_left
  have huv' : G'.Adj u v := Or.inr ⟨by simp, hne⟩
  have hreach : G.Reachable u v := hconn u v
  obtain ⟨p⟩ := hreach
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ huw _ =>
    have huw_mem : s(u, w) ∈ G.edgeFinset := G.mem_edgeFinset.mpr huw
    have hdu_pos : 1 ≤ G.degree u := one_le_degree_of_adj' huw
    have hdw_pos : 1 ≤ G.degree w := one_le_degree_of_adj' huw.symm
    have hdu_lt : G.degree u < G'.degree u := by
      rw [← G.card_neighborFinset_eq_degree, ← G'.card_neighborFinset_eq_degree]
      refine Finset.card_lt_card
        ⟨fun x hx ↦ (G'.mem_neighborFinset u x).mpr (hG_le ((G.mem_neighborFinset u x).mp hx)), ?_⟩
      intro hsub
      exact hadj ((G.mem_neighborFinset u v).mp (hsub ((G'.mem_neighborFinset u v).mpr huv')))
    let fG : Sym2 V → ℝ :=
      Sym2.lift ⟨fun x y ↦ absWeight (G.degree x) (G.degree y), fun _ _ ↦ absWeight_comm _ _⟩
    let fG' : Sym2 V → ℝ :=
      Sym2.lift ⟨fun x y ↦ absWeight (G'.degree x) (G'.degree y), fun _ _ ↦ absWeight_comm _ _⟩
    have hsum_le : ∀ e ∈ G.edgeFinset, fG e ≤ fG' e := by
      intro e he
      induction e using Sym2.ind with
      | _ x y =>
        have hxy := G.mem_edgeFinset.mp he
        have hdx : 1 ≤ G.degree x := one_le_degree_of_adj' hxy
        have hdy : 1 ≤ G.degree y := one_le_degree_of_adj' hxy.symm
        have h2 : (2 : ℝ) ≤ (G.degree x : ℝ) + (G.degree y : ℝ) := by
          exact_mod_cast (by omega : 2 ≤ G.degree x + G.degree y)
        have hle : (G.degree x : ℝ) + (G.degree y : ℝ) ≤ (G'.degree x : ℝ) + (G'.degree y : ℝ) := by
          exact_mod_cast Nat.add_le_add (G.degree_le_of_le hG_le) (G.degree_le_of_le hG_le)
        exact absWeight_le_of_add_le h2 hle
    have hsum_lt : fG s(u, w) < fG' s(u, w) := by
      have h2 : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree w : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ G.degree u + G.degree w)
      have hlt : (G.degree u : ℝ) + (G.degree w : ℝ) < (G'.degree u : ℝ) + (G'.degree w : ℝ) := by
        exact_mod_cast Nat.add_lt_add_of_lt_of_le hdu_lt (G.degree_le_of_le hG_le)
      exact absWeight_strictMono_of_add_lt h2 hlt
    have hstrict : G.absIndex < ∑ e ∈ G.edgeFinset, fG' e := by
      rw [absIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
      exact Finset.sum_lt_sum hsum_le ⟨s(u, w), huw_mem, hsum_lt⟩
    classical
    have hsplit : ∑ e ∈ G'.edgeFinset \ G.edgeFinset, fG' e + ∑ e ∈ G.edgeFinset, fG' e =
        G'.absIndex := by
      rw [absIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
      convert Finset.sum_sdiff (f := fG') (edgeFinset_mono hG_le)
    have hnonneg : 0 ≤ ∑ e ∈ G'.edgeFinset \ G.edgeFinset, fG' e := by
      refine Finset.sum_nonneg fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => exact absWeight_nonneg _ _
    linarith

/-- Strict spanning-subgraph monotonicity of `SimpleGraph.absIndex` on connected graphs:
if `H` is connected and `H < G`, then $\mathrm{ABS}(H) < \mathrm{ABS}(G)$. -/
theorem absIndex_lt_of_lt {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hconn : H.Connected) (hHG : H < G) :
    H.absIndex < G.absIndex := by
  rw [lt_iff_le_not_ge] at hHG
  rcases hHG with ⟨hHG_le, hnot⟩
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! hall
    exact hnot fun u v huv ↦ hall u v huv
  obtain ⟨u, v, huv, hnuv⟩ := hex
  have hne : u ≠ v := G.ne_of_adj huv
  let H' : SimpleGraph V := H ⊔ fromEdgeSet {s(u, v)}
  let hH'Dec : DecidableRel H'.Adj := Classical.decRel H'.Adj
  have hH'G : H' ≤ G := by
    refine sup_le hHG_le fun x y hxy ↦ ?_
    simp only [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
    rcases hxy with ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
    · exact huv
    · exact huv.symm
  exact (absIndex_lt_absIndex_sup_edge hconn hne hnuv).trans_le (absIndex_mono hH'G)

/-- Exact evaluation of `SimpleGraph.absIndex` on the star graph `starGraph c` on `Fin n`
for $n \ge 2$. -/
theorem absIndex_starGraph {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    (starGraph c).absIndex =
      ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) := by
  rw [absIndex_def, edgeDegreeSum_def, edgeWeightSum_def]
  have hdeg_c : (starGraph c).degree c = n - 1 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : (starGraph c).neighborFinset c = ({c} : Finset (Fin n))ᶜ := by
      ext v
      simp [starGraph_adj, ne_comm]
    rw [hnb, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hdeg_ne : ∀ v : Fin n, v ≠ c → (starGraph c).degree v = 1 := by
    intro v hvc
    rw [← card_neighborFinset_eq_degree]
    have hnb : (starGraph c).neighborFinset v = {c} := by
      ext w
      simp only [mem_neighborFinset, starGraph_adj, Finset.mem_singleton]
      constructor
      · rintro ⟨hvw, rfl | rfl⟩
        · exact absurd rfl hvc
        · rfl
      · rintro rfl
        exact ⟨hvc, Or.inr rfl⟩
    rw [hnb, Finset.card_singleton]
  have hbij : ∑ e ∈ (starGraph c).edgeFinset,
      Sym2.lift ⟨fun u v ↦ absWeight ((starGraph c).degree u : ℝ) ((starGraph c).degree v : ℝ),
        fun _ _ ↦ absWeight_comm _ _⟩ e =
      ∑ _v ∈ ({c} : Finset (Fin n))ᶜ, Real.sqrt (((n : ℝ) - 2) / (n : ℝ)) := by
    refine Finset.sum_bij (fun v _ ↦ s(c, v))
      (fun v hv ↦ by
        have hvc : v ≠ c := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hv)
        exact (starGraph c).mem_edgeFinset.mpr ⟨hvc.symm, Or.inl rfl⟩)
      (fun v₁ hv₁ v₂ _ heq ↦ by
        have h1 : v₁ ≠ c := Finset.mem_singleton.not.mp (Finset.mem_compl.mp hv₁)
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h h1)
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ x y =>
          rcases (starGraph c).mem_edgeFinset.mp he with ⟨hxy, rfl | rfl⟩
          · exact ⟨y, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hxy.symm), rfl⟩
          · exact ⟨x, Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hxy), Sym2.eq_swap⟩)
      (fun v hv ↦ by
        have hvc : v ≠ c := by simpa using hv
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          simp [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        simp only [Sym2.lift_mk]
        rw [hdeg_c, hdeg_ne v hvc, hsub, absWeight_def]
        congr 1
        ring)
    |>.symm
  rw [hbij, Finset.sum_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]

end ABSIndex

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Exact ABS index of the complete graph $K_3$ on `Fin 3`: $\mathrm{ABS}(K_3) = 3 / \sqrt{2}$. -/
theorem absIndex_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).absIndex = 3 / Real.sqrt 2 := by
  rw [absIndex_top (by decide)]
  have hch : (((Fintype.card (Fin 3)).choose 2 : ℕ) : ℝ) = 3 := by norm_num
  have hcard : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  rw [hch, hcard, show ((3 : ℝ) - 2) / ((3 : ℝ) - 1) = (2 : ℝ)⁻¹ by norm_num,
    Real.sqrt_inv, div_eq_mul_inv]

/-- Exact ABS index of the 4-vertex star graph $S_3$: $\mathrm{ABS}(S_3) = 3 / \sqrt{2}$. -/
theorem absIndex_starGraph_fin_four :
    (starGraph (0 : Fin 4)).absIndex = 3 / Real.sqrt 2 := by
  rw [absIndex_starGraph (by decide)]
  have h1 : (((4 : ℕ) : ℝ) - 1) = 3 := by norm_num
  have h2 : (((4 : ℕ) : ℝ) - 2) / ((4 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [h1, h2, Real.sqrt_inv, div_eq_mul_inv]

end Witnesses

end SimpleGraph
