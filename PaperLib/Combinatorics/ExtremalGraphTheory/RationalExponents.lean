module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.RootedPowerShift
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Realisable Turán Exponents and the Erdős–Simonovits Rational Exponents Conjecture

This module defines realisable Turán exponents (`SimpleGraph.IsRealisableExponent`) and the
Erdős–Simonovits Rational Exponents Conjecture (`SimpleGraph.RationalExponentsConjecture`) on
canonical Mathlib `SimpleGraph.extremalNumber` carriers, together with foundational range bounds
and unconditional realisability witnesses under standard Lean axioms:

1. **Realisable exponents and asymptotic equivalence**:
   `SimpleGraph.IsRealisableExponent r` asserts the existence of a finite simple graph `H` on
   `Fin m` whose extremal number satisfies $c_1 n^r \le \mathrm{ex}(n, H) \le c_2 n^r$ for all
   sufficiently large $n$, proved equivalent (`SimpleGraph.isRealisableExponent_iff_isTheta`) to
   $\mathrm{ex}(n, H) = \Theta(n^r)$ as $n \to \infty$ (`Asymptotics.IsTheta`), and transferable
   from any `[Finite W]` graph `H : SimpleGraph W`
   (`SimpleGraph.isRealisableExponent_of_fintype`).
2. **Erdős–Simonovits Rational Exponents Conjecture**:
   `SimpleGraph.RationalExponentsConjecture` states that every rational
   $r \in \mathbb{Q} \cap [1, 2]$ is realisable.
3. **Range restriction ($1 \le r \le 2$)**:
   Every realisable exponent satisfies $1 \le r \le 2$: `not_isRealisableExponent_of_gt_two`
   follows from $\mathrm{ex}(n, H) \le n^2$, while `not_isRealisableExponent_of_lt_one` follows
   from the trichotomy that every finite graph either has $\mathrm{ex}(n, H) = 0$ for all
   $n \ge |V(H)|$ (at most one edge) or admits matchings or stars with
   $\mathrm{ex}(n, H) \ge \lfloor n / 2 \rfloor$.
4. **Unconditional realisability witnesses**:
   $r = 2$ via $K_3$ (`isRealisableExponent_two`), and every $r = 2 - 1 / (1 + p)$ for
   $p \in \mathbb{N}$ (`isRealisableExponent_one_add_inv`, including $r = 1$ at $p = 0$) via
   Kang–Kim–Liu rooted color-shifts of $(K_2, \{0\})$.

## Main declarations

* `SimpleGraph.IsRealisableExponent`, `SimpleGraph.isRealisableExponent_def`,
  `SimpleGraph.isRealisableExponent_iff_isTheta`, `SimpleGraph.isRealisableExponent_of_fintype`
* `SimpleGraph.RationalExponentsConjecture`, `SimpleGraph.rationalExponentsConjecture_def`,
  `SimpleGraph.rationalExponentsConjecture_iff`,
  `SimpleGraph.RationalExponentsConjecture.isRealisableExponent`
* `SimpleGraph.not_isRealisableExponent_of_lt_one`,
  `SimpleGraph.not_isRealisableExponent_of_gt_two`,
  `SimpleGraph.IsRealisableExponent.one_le`, `SimpleGraph.IsRealisableExponent.le_two`
* `SimpleGraph.isRealisableExponent_two`, `SimpleGraph.isRealisableExponent_one_add_inv`,
  `SimpleGraph.isRealisableExponent_one`

## References

- P. Erdős, *On the combinatorial problems which I would most like to see solved*, Combinatorica
  **1** (1981), 25–42.
- B. Bukh and D. Conlon, *Rational exponents in extremal graph theory*, J. Eur. Math. Soc. (JEMS)
  **20** (2018), 1747–1757.
- D. Y. Kang, J. Kim, and H. Liu, *On the rational Turán exponents conjecture*, J. Combin. Theory
  Ser. B **148** (2021), 149–172.
* David Conlon, Oliver Janzer, *Rational exponents near two*, arXiv:2203.03375 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Asymptotics Filter Finset

namespace SimpleGraph

/-! ### 1. Realisable Exponents and the Rational Exponents Conjecture -/

/-- A real number `r` is a **realisable Turán exponent** if there exists a finite simple graph `H`
on `Fin m` whose extremal number satisfies $c_1 n^r \le \mathrm{ex}(n, H) \le c_2 n^r$ for some
constants `c₁, c₂ > 0` and all sufficiently large `n`. -/
@[expose] def IsRealisableExponent (r : ℝ) : Prop :=
  ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c₁ * (n : ℝ) ^ r ≤ (extremalNumber n H : ℝ) ∧
        (extremalNumber n H : ℝ) ≤ c₂ * (n : ℝ) ^ r

/-- Definitional expansion of `SimpleGraph.IsRealisableExponent`. -/
lemma isRealisableExponent_def (r : ℝ) :
    IsRealisableExponent r =
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
          c₁ * (n : ℝ) ^ r ≤ (extremalNumber n H : ℝ) ∧
            (extremalNumber n H : ℝ) ≤ c₂ * (n : ℝ) ^ r := rfl

/-- Characterization of `SimpleGraph.IsRealisableExponent` via `Asymptotics.IsTheta`. -/
theorem isRealisableExponent_iff_isTheta (r : ℝ) :
    IsRealisableExponent r ↔
      ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
        (fun n : ℕ ↦ (extremalNumber n H : ℝ)) =Θ[atTop] fun n : ℕ ↦ (n : ℝ) ^ r := by
  constructor
  · rintro ⟨m, H, c₁, hc₁, c₂, hc₂, N₀, hN₀⟩
    refine ⟨m, H, ?_, ?_⟩
    · refine IsBigO.of_bound c₂ (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
      exact (hN₀ n hn).2
    · refine IsBigO.of_bound c₁⁻¹ (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _),
        le_inv_mul_iff₀ hc₁]
      exact (hN₀ n hn).1
  · rintro ⟨m, H, hΘ⟩
    obtain ⟨c₂, hc₂_pos, h_upper⟩ := hΘ.isBigO.exists_pos
    obtain ⟨c₁_inv, hc₁_inv_pos, h_lower⟩ := hΘ.symm.isBigO.exists_pos
    rw [isBigOWith_iff, eventually_atTop] at h_upper h_lower
    obtain ⟨N₁, hN₁⟩ := h_upper
    obtain ⟨N₂, hN₂⟩ := h_lower
    refine ⟨m, H, c₁_inv⁻¹, inv_pos.mpr hc₁_inv_pos, c₂, hc₂_pos, max N₁ N₂, fun n hn ↦ ⟨?_, ?_⟩⟩
    · have h1 := hN₂ n ((le_max_right N₁ N₂).trans hn)
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)] at h1
      rwa [inv_mul_le_iff₀ hc₁_inv_pos]
    · have h2 := hN₁ n ((le_max_left N₁ N₂).trans hn)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at h2
      exact h2

/-- Any `[Finite W]` graph `H : SimpleGraph W` witnessing `ex(n, H) = Θ(n^r)` establishes
`SimpleGraph.IsRealisableExponent r`. -/
theorem isRealisableExponent_of_fintype {W : Type*} [Finite W] (H : SimpleGraph W) {r : ℝ}
    (h : ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c₁ * (n : ℝ) ^ r ≤ (extremalNumber n H : ℝ) ∧
        (extremalNumber n H : ℝ) ≤ c₂ * (n : ℝ) ^ r) :
    IsRealisableExponent r := by
  let _ := Fintype.ofFinite W
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hN₀⟩ := h
  let e := Fintype.equivFin W
  refine ⟨Fintype.card W, H.map e, c₁, hc₁, c₂, hc₂, N₀, fun n hn ↦ ?_⟩
  rw [← extremalNumber_congr_right (SimpleGraph.Iso.map e H)]
  exact hN₀ n hn

/-- **Erdős–Simonovits Rational Exponents Conjecture**: every rational number `r ∈ [1, 2]` is a
realisable Turán exponent. -/
@[expose] def RationalExponentsConjecture : Prop :=
  ∀ r : ℚ, 1 ≤ r → r ≤ 2 → IsRealisableExponent (r : ℝ)

/-- Definitional equality for `SimpleGraph.RationalExponentsConjecture`. -/
lemma rationalExponentsConjecture_def :
    RationalExponentsConjecture =
      (∀ r : ℚ, 1 ≤ r → r ≤ 2 → IsRealisableExponent (r : ℝ)) := rfl

/-- Unfolding equivalence for `SimpleGraph.RationalExponentsConjecture`. -/
lemma rationalExponentsConjecture_iff :
    RationalExponentsConjecture ↔ ∀ r : ℚ, 1 ≤ r → r ≤ 2 → IsRealisableExponent (r : ℝ) :=
  Iff.rfl

/-- Conditional consequence of `SimpleGraph.RationalExponentsConjecture`: any rational
`r ∈ [1, 2]` is realisable. -/
theorem RationalExponentsConjecture.isRealisableExponent
    (hREC : RationalExponentsConjecture) {r : ℚ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    IsRealisableExponent (r : ℝ) :=
  hREC r hr1 hr2

/-! ### 2. Necessary Range $1 \le r \le 2$ for Realisable Exponents -/

private lemma extremalNumber_le_sq {m : ℕ} (H : SimpleGraph (Fin m)) (n : ℕ) :
    extremalNumber n H ≤ n ^ 2 := by
  nth_rw 1 [← Fintype.card_fin n]
  rw [extremalNumber_le_iff]
  intro G _ _
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, G.degree v ≤ n * n := by
    calc
      ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
        Finset.sum_le_sum fun v _ ↦ by
          have hv := G.degree_lt_card_verts v
          rw [Fintype.card_fin] at hv
          exact hv.le
      _ = n * n := by simp
  have hsq : n * n = n ^ 2 := (sq n).symm
  omega

private lemma extremalNumber_eq_zero_of_card_edges_le_one {m : ℕ}
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (hE : #H.edgeFinset ≤ 1)
    {n : ℕ} (hmn : m ≤ n) :
    extremalNumber n H = 0 := by
  rw [← Nat.le_zero, ← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  by_contra hpos
  have hge1 : 1 ≤ #G.edgeFinset := Nat.pos_of_ne_zero (fun h ↦ hpos (Nat.le_of_eq h))
  obtain ⟨eG, heG⟩ := Finset.card_pos.mp hge1
  induction eG using Sym2.ind with | _ u v =>
  have huv_adj : G.Adj u v := mem_edgeFinset.mp heG
  have huv_ne : u ≠ v := huv_adj.ne
  by_cases hH0 : #H.edgeFinset = 0
  · refine hfree ⟨⟨Fin.castLE hmn, fun {x y} hxy ↦ ?_⟩, Fin.castLE_injective hmn⟩
    have hmem : s(x, y) ∈ H.edgeFinset := mem_edgeFinset.mpr hxy
    rw [Finset.card_eq_zero.mp hH0] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)
  · have hH1 : #H.edgeFinset = 1 := by omega
    obtain ⟨eH, heH⟩ := Finset.card_eq_one.mp hH1
    induction eH using Sym2.ind with | _ a b =>
    have hab_adj : H.Adj a b := mem_edgeFinset.mp (heH ▸ Finset.mem_singleton_self _)
    have hab_ne : a ≠ b := hab_adj.ne
    let S_H : Finset (Fin m) := Finset.univ \ {a, b}
    let S_G : Finset (Fin n) := Finset.univ \ {u, v}
    have hcard_H : #S_H = m - 2 := by
      have hsub : ({a, b} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hab_ne] at this
      change #S_H + 2 = m at this
      omega
    have hcard_G : #S_G = n - 2 := by
      have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair huv_ne] at this
      change #S_G + 2 = n at this
      omega
    let f_rest : S_H ↪ Fin n :=
      (S_H.equivFin.toEmbedding.trans (Fin.castLEEmb (by omega : #S_H ≤ #S_G))).trans
        (S_G.orderEmbOfFin rfl).toEmbedding
    have hf_mem : ∀ z : S_H, f_rest z ∈ S_G := fun z ↦ by
      dsimp only [f_rest, Function.Embedding.trans_apply]
      exact Finset.orderEmbOfFin_mem S_G rfl _
    have hf_ne_u : ∀ z : S_H, f_rest z ≠ u := fun z h ↦ by
      have hm := hf_mem z
      rw [h] at hm
      simp [S_G] at hm
    have hf_ne_v : ∀ z : S_H, f_rest z ≠ v := fun z h ↦ by
      have hm := hf_mem z
      rw [h] at hm
      simp [S_G] at hm
    let φ : Fin m → Fin n := fun x ↦
      if hx : x = a then u
      else if hx' : x = b then v
      else f_rest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hx, hx']⟩⟩
    have hφ_a : φ a = u := by simp [φ]
    have hφ_b : φ b = v := by simp [φ, hab_ne.symm]
    have hφ_of_ne : ∀ (x : Fin m) (hxa : x ≠ a) (hxb : x ≠ b),
        φ x = f_rest ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hxa, hxb]⟩⟩ :=
      fun x hxa hxb ↦ by simp [φ, hxa, hxb]
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      rcases eq_or_ne x a with hxa | hxa
      · rcases eq_or_ne y a with hya | hya
        · exact hxa.trans hya.symm
        · rcases eq_or_ne y b with hyb | hyb
          · rw [hxa, hyb, hφ_a, hφ_b] at hxy; exact absurd hxy huv_ne
          · rw [hxa, hφ_a, hφ_of_ne y hya hyb] at hxy; exact absurd hxy.symm (hf_ne_u _)
      · rcases eq_or_ne x b with hxb | hxb
        · rcases eq_or_ne y a with hya | hya
          · rw [hxb, hya, hφ_b, hφ_a] at hxy; exact absurd hxy huv_ne.symm
          · rcases eq_or_ne y b with hyb | hyb
            · exact hxb.trans hyb.symm
            · rw [hxb, hφ_b, hφ_of_ne y hya hyb] at hxy; exact absurd hxy.symm (hf_ne_v _)
        · rcases eq_or_ne y a with hya | hya
          · rw [hφ_of_ne x hxa hxb, hya, hφ_a] at hxy; exact absurd hxy (hf_ne_u _)
          · rcases eq_or_ne y b with hyb | hyb
            · rw [hφ_of_ne x hxa hxb, hyb, hφ_b] at hxy; exact absurd hxy (hf_ne_v _)
            · rw [hφ_of_ne x hxa hxb, hφ_of_ne y hya hyb] at hxy
              exact congrArg Subtype.val (f_rest.injective hxy)
    refine hfree ⟨⟨φ, fun {x y} hxy ↦ ?_⟩, hφ_inj⟩
    have he_mem : s(x, y) ∈ ({s(a, b)} : Finset (Sym2 (Fin m))) := by
      rw [← heH, mem_edgeFinset]
      exact hxy
    rw [Finset.mem_singleton, Sym2.eq_iff] at he_mem
    rcases he_mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [hφ_a, hφ_b]
    · rwa [hφ_b, hφ_a, G.adj_comm]

private def matchingGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val % 2 = 0 ∧ y.val = x.val + 1) ∨ (y.val % 2 = 0 ∧ x.val = y.val + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

private instance instDecidableRelMatchingGraph (n : ℕ) :
    DecidableRel (matchingGraph n).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x.val % 2 = 0 ∧ y.val = x.val + 1) ∨ (y.val % 2 = 0 ∧ x.val = y.val + 1)))

private lemma card_edgeFinset_matchingGraph (n : ℕ) :
    #(matchingGraph n).edgeFinset = n / 2 := by
  let f : Fin (n / 2) → Sym2 (Fin n) := fun k ↦
    s(⟨2 * k.val, by omega⟩, ⟨2 * k.val + 1, by omega⟩)
  rw [← Fintype.card_fin (n / 2), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun k _ ↦ f k) ?_ ?_ ?_
  · intro k _
    rw [mem_edgeFinset]
    exact Or.inl ⟨by simp, rfl⟩
  · intro k₁ _ k₂ _ h
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> ext <;> omega
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    have hadj : (matchingGraph n).Adj x y := he
    have hxlt : x.val < n := x.isLt
    have hylt : y.val < n := y.isLt
    rcases hadj with ⟨hx, hxy⟩ | ⟨hy, hyx⟩
    · have hlt : x.val / 2 < n / 2 := by omega
      refine ⟨⟨x.val / 2, hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [f, Sym2.eq_iff]
      left
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩
    · have hlt : y.val / 2 < n / 2 := by omega
      refine ⟨⟨y.val / 2, hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [f, Sym2.eq_iff]
      right
      exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by dsimp only; omega)⟩

private lemma matchingGraph_degree_le_one (n : ℕ) (x : Fin n) :
    (matchingGraph n).degree x ≤ 1 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_le_one]
  intro y hy z hz
  rw [mem_neighborFinset] at hy hz
  rcases hy with ⟨hx, hxy⟩ | ⟨hy_e, hyx⟩ <;> rcases hz with ⟨_, hxz⟩ | ⟨hz_e, hzx⟩ <;>
    ext <;> omega

private def centerStarGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val = 0 ∧ y.val ≠ 0) ∨ (y.val = 0 ∧ x.val ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

private instance instDecidableRelCenterStarGraph (n : ℕ) :
    DecidableRel (centerStarGraph n).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable ((x.val = 0 ∧ y.val ≠ 0) ∨ (y.val = 0 ∧ x.val ≠ 0)))

private lemma card_edgeFinset_centerStarGraph {n : ℕ} (hn : 1 ≤ n) :
    #(centerStarGraph n).edgeFinset = n - 1 := by
  let f : Fin (n - 1) → Sym2 (Fin n) := fun k ↦
    s(⟨0, hn⟩, ⟨k.val + 1, by omega⟩)
  rw [← Fintype.card_fin (n - 1), ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun k _ ↦ f k) ?_ ?_ ?_
  · intro k _
    rw [mem_edgeFinset]
    exact Or.inl ⟨rfl, Nat.succ_ne_zero _⟩
  · intro k₁ _ k₂ _ h
    simp only [f, Sym2.eq_iff, Fin.ext_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> ext <;> omega
  · intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with | _ x y =>
    have hadj : (centerStarGraph n).Adj x y := he
    have hxlt : x.val < n := x.isLt
    have hylt : y.val < n := y.isLt
    rcases hadj with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · have hlt : y.val - 1 < n - 1 := by omega
      refine ⟨⟨y.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [f, Sym2.eq_iff]
      left
      exact ⟨Fin.ext hx.symm, Fin.ext (by dsimp only; omega)⟩
    · have hlt : x.val - 1 < n - 1 := by omega
      refine ⟨⟨x.val - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      simp only [f, Sym2.eq_iff]
      right
      exact ⟨Fin.ext hy.symm, Fin.ext (by dsimp only; omega)⟩

private lemma div_two_le_extremalNumber_of_two_le_edges {m : ℕ}
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (hE : 2 ≤ #H.edgeFinset)
    {n : ℕ} (hn : 1 ≤ n) :
    n / 2 ≤ extremalNumber n H := by
  rw [← Fintype.card_fin n]
  by_cases hdeg : ∃ v : Fin m, 2 ≤ H.degree v
  · obtain ⟨v, hv⟩ := hdeg
    have hfree : H.Free (matchingGraph n) := by
      rintro ⟨φ⟩
      have hle : H.degree v ≤ (matchingGraph n).degree (φ v) := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        have hsub : (H.neighborFinset v).map ⟨φ, φ.injective⟩ ⊆
            (matchingGraph n).neighborFinset (φ v) := by
          intro y hy
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
          rw [mem_neighborFinset] at hw ⊢
          exact φ.toHom.map_adj hw
        simpa using Finset.card_le_card hsub
      exact absurd (hv.trans hle)
        (Nat.not_le_of_lt (by have := matchingGraph_degree_le_one n (φ v); omega))
    simpa only [card_edgeFinset_matchingGraph, Fintype.card_fin] using
      card_edgeFinset_le_extremalNumber (V := Fin n) hfree
  · push Not at hdeg
    have hdeg1 : ∀ v : Fin m, H.degree v ≤ 1 := fun v ↦ Nat.lt_succ_iff.mp (hdeg v)
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hE
    induction e₁ using Sym2.ind with | _ a b =>
    induction e₂ using Sym2.ind with | _ c d =>
    have hab : H.Adj a b := mem_edgeFinset.mp he₁
    have hcd : H.Adj c d := mem_edgeFinset.mp he₂
    have hdisj : Disjoint ({a, b} : Finset (Fin m)) {c, d} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hcard_le : #(H.neighborFinset x) ≤ 1 := by
        rw [card_neighborFinset_eq_degree]
        exact hdeg1 x
      have hx_ab : ∃ y, y ≠ x ∧ H.Adj x y ∧ (x = a ∧ y = b ∨ x = b ∧ y = a) := by
        rcases Finset.mem_insert.mp hx1 with rfl | hx1'
        · exact ⟨b, hab.ne.symm, hab, Or.inl ⟨rfl, rfl⟩⟩
        · obtain rfl := Finset.mem_singleton.mp hx1'
          exact ⟨a, hab.ne, hab.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hx_cd : ∃ z, z ≠ x ∧ H.Adj x z ∧ (x = c ∧ z = d ∨ x = d ∧ z = c) := by
        rcases Finset.mem_insert.mp hx2 with rfl | hx2'
        · exact ⟨d, hcd.ne.symm, hcd, Or.inl ⟨rfl, rfl⟩⟩
        · obtain rfl := Finset.mem_singleton.mp hx2'
          exact ⟨c, hcd.ne, hcd.symm, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨y, _, hy_adj, hxy⟩ := hx_ab
      obtain ⟨z, _, hz_adj, hxz⟩ := hx_cd
      have hyz : y = z := Finset.card_le_one.mp hcard_le y
        ((mem_neighborFinset H x y).mpr hy_adj) z ((mem_neighborFinset H x z).mpr hz_adj)
      subst hyz
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (by rw [h1, h2])
      · exact hne (by rw [h1, h2, Sym2.eq_swap])
      · exact hne (by rw [h1, h2, Sym2.eq_swap])
      · exact hne (by rw [h1, h2])
    have hfree : H.Free (centerStarGraph n) := by
      rintro ⟨φ⟩
      have hadj1 := φ.toHom.map_adj hab
      have hadj2 := φ.toHom.map_adj hcd
      have h0_ab : (φ a).val = 0 ∨ (φ b).val = 0 := by
        rcases hadj1 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      have h0_cd : (φ c).val = 0 ∨ (φ d).val = 0 := by
        rcases hadj2 with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl h; exact Or.inr h]
      rcases h0_ab with h1 | h1 <;> rcases h0_cd with h2 | h2
      · have heq := φ.injective (Fin.ext (h1.trans h2.symm))
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_self a {b}) (by rw [heq]; simp)
      · have heq := φ.injective (Fin.ext (h1.trans h2.symm))
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_self a {b}) (by rw [heq]; simp)
      · have heq := φ.injective (Fin.ext (h1.trans h2.symm))
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw [heq]; simp)
      · have heq := φ.injective (Fin.ext (h1.trans h2.symm))
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by rw [heq]; simp)
    have hcard_star := card_edgeFinset_le_extremalNumber (V := Fin n) hfree
    rw [card_edgeFinset_centerStarGraph hn, Fintype.card_fin] at hcard_star
    rw [Fintype.card_fin]
    omega

/-- No exponent `r < 1` is realisable: every finite graph `H` satisfies either `ex(n, H) = 0` for
all `n ≥ |V(H)|` or `ex(n, H) ≥ ⌊n / 2⌋` for all `n ≥ 1`. -/
theorem not_isRealisableExponent_of_lt_one {r : ℝ} (hr : r < 1) :
    ¬ IsRealisableExponent r := by
  classical
  rintro ⟨m, H, c₁, hc₁, c₂, hc₂, N₀, hN₀⟩
  by_cases hE : #H.edgeFinset ≤ 1
  · let n : ℕ := max (max m N₀) 1
    have hn_N₀ : N₀ ≤ n := (le_max_right m N₀).trans (le_max_left _ 1)
    have hn_m : m ≤ n := (le_max_left m N₀).trans (le_max_left _ 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right (max m N₀) 1)
    have hlow := (hN₀ n hn_N₀).1
    rw [extremalNumber_eq_zero_of_card_edges_le_one H hE hn_m, Nat.cast_zero] at hlow
    have hpos : 0 < c₁ * (n : ℝ) ^ r := mul_pos hc₁ (Real.rpow_pos_of_pos hn_pos r)
    linarith
  · push Not at hE
    have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - r)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
    rw [tendsto_atTop_atTop] at htend
    obtain ⟨N₁, hN₁⟩ := htend (4 * c₂ + 2)
    let n : ℕ := max (max N₀ N₁) 2
    have hn_N₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans (le_max_left _ 2)
    have hn_N₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans (le_max_left _ 2)
    have hn_2 : 2 ≤ n := le_max_right _ 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hhi := (hN₀ n hn_N₀).2
    have hstar : n / 2 ≤ extremalNumber n H :=
      div_two_le_extremalNumber_of_two_le_edges H hE (by omega)
    have hdiv : (n : ℝ) / 4 ≤ (n / 2 : ℕ) := by
      have hnat : n ≤ 4 * (n / 2) := by omega
      have hreal : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hlow_real : (n : ℝ) / 4 ≤ (extremalNumber n H : ℝ) :=
      hdiv.trans (by exact_mod_cast hstar)
    have hpow : 4 * c₂ + 2 ≤ (n : ℝ) ^ (1 - r) := hN₁ n hn_N₁
    have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - r) * (n : ℝ) ^ r := by
      rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ r := Real.rpow_pos_of_pos hn_pos r
    have hc2_lt : 4 * c₂ * (n : ℝ) ^ r < (n : ℝ) := by
      rw [hsplit]
      nlinarith
    linarith [hlow_real.trans hhi]

/-- No exponent `r > 2` is realisable, since every finite graph on `n` vertices has at most `n ^ 2`
edges. -/
theorem not_isRealisableExponent_of_gt_two {r : ℝ} (hr : 2 < r) :
    ¬ IsRealisableExponent r := by
  rintro ⟨m, H, c₁, hc₁, _, _, N₀, hN₀⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (r - 2)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨N₁, hN₁⟩ := htend (1 / c₁ + 1)
  let n : ℕ := max (max N₀ N₁) 1
  have hn_N₀ : N₀ ≤ n := (le_max_left N₀ N₁).trans (le_max_left _ 1)
  have hn_N₁ : N₁ ≤ n := (le_max_right N₀ N₁).trans (le_max_left _ 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (le_max_right (max N₀ N₁) 1)
  have hlow := (hN₀ n hn_N₀).1
  have hex_le : (extremalNumber n H : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast extremalNumber_le_sq H n
  have hpow : 1 / c₁ + 1 ≤ (n : ℝ) ^ (r - 2) := hN₁ n hn_N₁
  have hc1_gt : 1 < c₁ * (n : ℝ) ^ (r - 2) := by
    have := mul_le_mul_of_nonneg_left hpow hc₁.le
    rw [mul_add, mul_one_div_cancel hc₁.ne'] at this
    linarith
  have hsplit : (n : ℝ) ^ r = (n : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hn_pos, sub_add_cancel]
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
  have hcontra : (n : ℝ) ^ 2 < c₁ * (n : ℝ) ^ r := by
    rw [hsplit, ← mul_assoc]
    exact lt_mul_of_one_lt_left hn2_pos hc1_gt
  linarith [hlow.trans hex_le]

/-- Every realisable Turán exponent satisfies `1 ≤ r`. -/
theorem IsRealisableExponent.one_le {r : ℝ} (hr : IsRealisableExponent r) : 1 ≤ r :=
  not_lt.mp fun hlt ↦ not_isRealisableExponent_of_lt_one hlt hr

/-- Every realisable Turán exponent satisfies `r ≤ 2`. -/
theorem IsRealisableExponent.le_two {r : ℝ} (hr : IsRealisableExponent r) : r ≤ 2 :=
  not_lt.mp fun hlt ↦ not_isRealisableExponent_of_gt_two hlt hr

/-! ### 3. Unconditional Realisability Witnesses -/

/-- The exponent `2` is realisable, witnessed by the triangle $K_3$ via Turán's theorem
$\mathrm{ex}(n, K_3) = \lfloor n^2 / 4 \rfloor$. -/
theorem isRealisableExponent_two : IsRealisableExponent 2 := by
  refine ⟨3, ⊤, 1 / 8, by positivity, 1, by positivity, 2, fun n hn ↦ ?_⟩
  have hex : extremalNumber n (⊤ : SimpleGraph (Fin 3)) = n ^ 2 / 4 := by
    rw [extremalNumber_top, Fintype.card_fin]
    exact turanNumber_two
  rw [hex, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let m : ℕ := n ^ 2
  have hm_eq : n ^ 2 = m := rfl
  have hm4 : 4 ≤ m := by dsimp only [m]; nlinarith
  have hlo_nat : m ≤ 8 * (m / 4) := by omega
  have hhi_nat : m / 4 ≤ m := Nat.div_le_self m 4
  have hlo_real : (m : ℝ) ≤ 8 * ((m / 4 : ℕ) : ℝ) := by exact_mod_cast hlo_nat
  have hhi_real : ((m / 4 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hhi_nat
  have hm_cast : (n : ℝ) ^ 2 = (m : ℝ) := by exact_mod_cast hm_eq.symm
  rw [hm_eq, hm_cast]
  constructor <;> linarith

/-- Unconditional realisability of every exponent `2 - 1 / (1 + p)` (`p : ℕ`) via Kang–Kim–Liu
iterated rooted color-shifts of `(K_2, {0})`. -/
theorem isRealisableExponent_one_add_inv (p : ℕ) :
    IsRealisableExponent (2 - 1 / (1 + (p : ℝ))) := by
  obtain ⟨W, iFW, _, H', _, R', _, _, _, _, t₀, _, hTheta⟩ :=
    exists_realisable_exponent_one_add_inv.{0} p
  let _ : Fintype W := iFW
  exact isRealisableExponent_of_fintype (H'.rootedPower R' t₀) (hTheta t₀ le_rfl)

/-- The exponent `1` is realisable (`p = 0` in `isRealisableExponent_one_add_inv`). -/
theorem isRealisableExponent_one : IsRealisableExponent 1 := by
  have h := isRealisableExponent_one_add_inv 0
  norm_num at h
  exact h

end SimpleGraph
