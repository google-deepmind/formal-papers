module

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.Resilience
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Bipartite Double Covers and Zero-Forcing Lower Bounds for Direct Products with Complete Graphs

Reusable structural decompositions and exact zero-forcing lower bounds for direct (tensor) products
$K_n \times H$ (`(⊤ : SimpleGraph (Fin n)).tensorProd H`) under standard Lean axioms:

1. **Bipartite double-cover decompositions ($n = 2$)**:
   - For any proper boolean $2$-coloring of $H$, `PaperLib.SimpleGraph.topFinTwoTensorProdIsoSum`
     constructs an explicit graph isomorphism $(K_2 \times H) \simeq_g H \oplus_g H$, yielding
     $Z_{(\ell)}(K_2 \times H) = 2 Z_{(\ell)}(H)$ for every finite bipartite graph $H$.
   - For odd $t \ge 3$, `PaperLib.SimpleGraph.topFinTwoTensorProdCycleGraphOddIso` constructs the
     Chinese Remainder isomorphism $(K_2 \times C_t) \simeq_g C_{2t}$.
   - Exact $Z_{(0)}$, $Z_{(1)}$, $1$-resilience, and $\ell \ge 2$ evaluations follow for
     $K_2 \times P_t$ and $K_2 \times C_t$.
2. **Fiberwise and two-neighbor zero-forcing lower bounds** (Benson, Ferrero, Flagg, Furst, Hogben,
   Vasilevska, and Wissman, *Australasian Journal of Combinatorics* 70(2), 2018, 221; Huang, Chang,
   and Yeh, *Linear Algebra and its Applications* 432(11), 2010, 2961–2973):
   - Every fiber over $d \in V(H)$ in a zero forcing set of $K_n \times H$ has at most $2$
     uncolored vertices (`PaperLib.SimpleGraph.ncard_uncolored_fiber_le_two`), yielding the
     universal bound $(n - 2)|V(H)| \le Z_{(0)}(K_n \times H)$
     (`PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd`).
   - Over any nonempty subset $D \subseteq V(H)$ in which every external neighbor in $H$ has at
     least two distinct neighbors in $D$, at most $2|D| - 2$ vertices of $K_n \times D$ are
     uncolored (`PaperLib.SimpleGraph.sum_ncard_uncolored_fiber_le_two_mul_sub_two`), yielding the
     sharp lower bounds on $K_n \times P_t$ ($t$ even or odd) and $K_n \times C_t$ ($t$ odd or
     even).
   - Every zero forcing set of $K_n \times K_n$ leaves at most $4$ vertices uncolored, giving
     $n^2 - 4 \le Z_{(0)}(K_n \times K_n)$
     (`PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_top`).

## Main definitions

- `PaperLib.SimpleGraph.topFinTwoTensorProdIsoSum`: explicit graph isomorphism
  $(K_2 \times H) \simeq_g H \oplus_g H$ induced by a proper boolean $2$-coloring of $H$.
- `PaperLib.SimpleGraph.topFinTwoTensorProdCycleGraphOddIso`: explicit Chinese Remainder graph
  isomorphism $(K_2 \times C_t) \simeq_g C_{2t}$ for odd $t \ge 3$.

## Main results

- **$K_2$ double-cover spectra**:
  `PaperLib.SimpleGraph.leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite`,
  `PaperLib.SimpleGraph.zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite`,
  `PaperLib.SimpleGraph.zeroForcingNumber_top_fin_two_tensorProd_pathGraph`,
  `PaperLib.SimpleGraph.leakyForcingNumber_one_top_fin_two_tensorProd_pathGraph`,
  `PaperLib.SimpleGraph.not_isLeakyResilient_one_top_fin_two_tensorProd_pathGraph`,
  `PaperLib.SimpleGraph.leakyForcingNumber_top_fin_two_tensorProd_pathGraph_of_two_le`,
  `PaperLib.SimpleGraph.zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_even`,
  `PaperLib.SimpleGraph.leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_even`,
  `PaperLib.SimpleGraph.isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_even`,
  `PaperLib.SimpleGraph.leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_even_of_two_le`,
  `PaperLib.SimpleGraph.zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_odd`,
  `PaperLib.SimpleGraph.leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_odd`,
  `PaperLib.SimpleGraph.isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_odd`,
  `PaperLib.SimpleGraph.leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_odd_of_two_le`.
- **Direct-product zero-forcing lower bounds**:
  `PaperLib.SimpleGraph.ncard_uncolored_fiber_le_two`,
  `PaperLib.SimpleGraph.sum_ncard_uncolored_fiber_le_two_mul_sub_two`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_pathGraph_even`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_pathGraph_odd`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_cycleGraph_odd`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_cycleGraph_even`,
  `PaperLib.SimpleGraph.ncard_compl_le_four_of_isZeroForcingSet_top_tensorProd_top`,
  `PaperLib.SimpleGraph.le_zeroForcingNumber_top_tensorProd_top`.

## References

- F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche,
  and H. van der Holst, *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a
  Graph*, Journal of Graph Theory (2012). DOI: `10.1002/jgt.21637`.
- K. F. Benson, D. Ferrero, M. Flagg, V. Furst, L. Hogben, V. Vasilevska, and B. Wissman,
  *Zero forcing and power domination for graph products*, Australasian Journal of Combinatorics
  70(2) (2018), 221–235.
- R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2017.
  DOI: `10.1007/978-3-662-53622-3`.
- S. Gravier, *Total domination number of grid graphs*, Discrete Applied Mathematics (2002).
  DOI: `10.1016/s0166-218x(01)00297-9`.
- L. Hogben, J. Lin, and B. Shader, *Inverse Problems and Zero Forcing for Graphs*, Mathematical
  Surveys and Monographs, Vol. 270, American Mathematical Society, 2022. DOI: `10.1090/surv/270`.
- L.-H. Huang, G. J. Chang, and H.-G. Yeh, *On minimum rank and zero forcing sets of a graph*,
  Linear Algebra and its Applications 432(11) (2010), 2961–2973.
  DOI: `10.1016/j.laa.2010.01.001`.
* Rebekah Herrman, Grace Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*,
  arXiv:2411.03178 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Bipartite Double Covers $K_2 \times H$ and $K_2 \times C_t$ -/

section BipartiteDoubleCovers

/-- Explicit graph isomorphism $(K_2 \times H) \simeq_g H \oplus_g H$ associated to any proper
boolean $2$-coloring `c` of `H`. -/
def topFinTwoTensorProdIsoSum {W : Type*} (H : SimpleGraph W) (c : W → Bool)
    (hc : ∀ {x y : W}, H.Adj x y → c x ≠ c y) :
    (⊤ : SimpleGraph (Fin 2)).tensorProd H ≃g H ⊕g H where
  toFun p := if (p.1.val == 0) == c p.2 then Sum.inl p.2 else Sum.inr p.2
  invFun
    | Sum.inl w => (if c w then 0 else 1, w)
    | Sum.inr w => (if c w then 1 else 0, w)
  left_inv := by rintro ⟨i, w⟩; fin_cases i <;> cases hcw : c w <;> simp [hcw]
  right_inv := by rintro (w | w) <;> cases hcw : c w <;> simp [hcw]
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    by_cases huv : H.Adj u v
    · have := hc huv
      fin_cases i <;> fin_cases j <;> cases hcu : c u <;> cases hcv : c v <;>
        simp_all [tensorProd_adj]
    · fin_cases i <;> fin_cases j <;> cases hcu : c u <;> cases hcv : c v <;>
        simp_all [tensorProd_adj]

@[simp]
lemma topFinTwoTensorProdIsoSum_apply {W : Type*} (H : SimpleGraph W) (c : W → Bool)
    (hc : ∀ {x y : W}, H.Adj x y → c x ≠ c y) (p : Fin 2 × W) :
    topFinTwoTensorProdIsoSum H c hc p =
      if (p.1.val == 0) == c p.2 then Sum.inl p.2 else Sum.inr p.2 := by rfl

@[simp]
lemma topFinTwoTensorProdIsoSum_symm_inl {W : Type*} (H : SimpleGraph W) (c : W → Bool)
    (hc : ∀ {x y : W}, H.Adj x y → c x ≠ c y) (w : W) :
    (topFinTwoTensorProdIsoSum H c hc).symm (Sum.inl w) = (if c w then 0 else 1, w) := by rfl

@[simp]
lemma topFinTwoTensorProdIsoSum_symm_inr {W : Type*} (H : SimpleGraph W) (c : W → Bool)
    (hc : ∀ {x y : W}, H.Adj x y → c x ≠ c y) (w : W) :
    (topFinTwoTensorProdIsoSum H c hc).symm (Sum.inr w) = (if c w then 1 else 0, w) := by rfl

/-- For every finite bipartite graph `H` and leak count `ℓ`, the direct product $K_2 \times H$ has
$Z_{(\ell)}(K_2 \times H) = 2 Z_{(\ell)}(H)$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsBipartite) (ℓ : ℕ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd H) ℓ =
      2 * leakyForcingNumber H ℓ := by
  obtain ⟨col⟩ := hH
  let e := topFinTwoTensorProdIsoSum H (fun w ↦ col w == 0) fun {x y} hadj ↦ by
    have hne : col x ≠ col y := col.valid hadj
    generalize col x = a, col y = b at hne
    fin_cases a <;> fin_cases b <;> simp_all
  rw [Iso.leakyForcingNumber_eq e ℓ, leakyForcingNumber_sum, two_mul]

/-- For every finite bipartite graph `H`, $Z_{(0)}(K_2 \times H) = 2 Z_{(0)}(H)$. -/
theorem zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.IsBipartite) :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd H).zeroForcingNumber = 2 * H.zeroForcingNumber := by
  rw [← leakyForcingNumber_zero, ← leakyForcingNumber_zero H,
    leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite hH 0]

private lemma isBipartite_pathGraph_aux (t : ℕ) : (pathGraph t).IsBipartite :=
  ⟨⟨fun v ↦ ⟨v.val % 2, by omega⟩, fun {u v} hadj h ↦ by
    rw [pathGraph_adj] at hadj
    have hval := congrArg Fin.val h; dsimp at hval; omega⟩⟩

/-- For every $t \ge 1$, $Z_{(0)}(K_2 \times P_t) = 2$. -/
theorem zeroForcingNumber_top_fin_two_tensorProd_pathGraph {t : ℕ} (ht : 1 ≤ t) :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph t)).zeroForcingNumber = 2 := by
  rw [zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite (isBipartite_pathGraph_aux t),
    zeroForcingNumber_pathGraph ht]

/-- For every $t \ge 2$, $Z_{(1)}(K_2 \times P_t) = 4$. -/
theorem leakyForcingNumber_one_top_fin_two_tensorProd_pathGraph {t : ℕ} (ht : 2 ≤ t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph t)) 1 = 4 := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite (isBipartite_pathGraph_aux t),
    leakyForcingNumber_pathGraph_one ht]

/-- For every $t \ge 2$, $K_2 \times P_t$ is not $1$-resilient ($Z_{(1)} = 4 \ne 2 = Z_{(0)}$). -/
theorem not_isLeakyResilient_one_top_fin_two_tensorProd_pathGraph {t : ℕ} (ht : 2 ≤ t) :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph t)) 1 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_one_top_fin_two_tensorProd_pathGraph ht,
    zeroForcingNumber_top_fin_two_tensorProd_pathGraph (by omega)]; omega

/-- For every $t \ge 1$ and $\ell \ge 2$, $Z_{(\ell)}(K_2 \times P_t) = 2t$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_pathGraph_of_two_le {t ℓ : ℕ} (ht : 1 ≤ t)
    (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (pathGraph t)) ℓ = 2 * t := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite (isBipartite_pathGraph_aux t),
    leakyForcingNumber_pathGraph_of_two_le ht hℓ]

private lemma fin_val_add_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u : Fin n) :
    (u + 1).val = if u.val + 1 < n then u.val + 1 else 0 := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]; split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · simp [show u.val + 1 = n by omega]

private lemma cycleGraph_adj_val_iff {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val ∨
        (u.val = 0 ∧ v.val = n - 1) ∨ (v.val = 0 ∧ u.val = n - 1) := by
  have _ : NeZero n := ⟨by omega⟩
  have hstep : ∀ a b : Fin n, b = a + 1 ↔ a.val + 1 = b.val ∨ (a.val = n - 1 ∧ b.val = 0) := by
    intro a b; rw [Fin.ext_iff, fin_val_add_one_of_two_le (by omega) a]; split_ifs <;> omega
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
    · exact ((hstep u v).mp h1).elim Or.inl fun ⟨hu, hv⟩ ↦ Or.inr (Or.inr (Or.inr ⟨hv, hu⟩))
    · exact ((hstep v u).mp h2).elim (Or.inr ∘ Or.inl)
        fun ⟨hv, hu⟩ ↦ Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))
  · rcases h with h1 | h2 | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact (hstep u v).mpr (Or.inl h1) ▸ TauCeti.cycleGraph_adj_add_one hn u
    · exact ((hstep v u).mpr (Or.inl h2) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact ((hstep v u).mpr (Or.inr ⟨hv, hu⟩) ▸ TauCeti.cycleGraph_adj_add_one hn v).symm
    · exact (hstep u v).mpr (Or.inr ⟨hu, hv⟩) ▸ TauCeti.cycleGraph_adj_add_one hn u

private lemma isBipartite_cycleGraph_of_even_aux {t : ℕ} (heven : Even t) :
    (cycleGraph t).IsBipartite := by
  obtain ⟨k, rfl⟩ := heven
  refine ⟨⟨fun v ↦ ⟨v.val % 2, by omega⟩, fun {u v} hadj h ↦ ?_⟩⟩
  have hval := congrArg Fin.val h; dsimp at hval
  rcases k with _ | _ | k
  · exact u.elim0
  · fin_cases u <;> fin_cases v <;> simp_all
  · rw [cycleGraph_adj_val_iff (by omega) u v] at hadj; omega

/-- For even $t \ge 4$, $Z_{(0)}(K_2 \times C_t) = 4$. -/
theorem zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_even {t : ℕ} (ht : 4 ≤ t)
    (heven : Even t) :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)).zeroForcingNumber = 4 := by
  rw [zeroForcingNumber_top_fin_two_tensorProd_of_isBipartite
      (isBipartite_cycleGraph_of_even_aux heven),
    zeroForcingNumber_cycleGraph (by omega)]

/-- For even $t \ge 4$, $Z_{(1)}(K_2 \times C_t) = 4$. -/
theorem leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_even {t : ℕ} (ht : 4 ≤ t)
    (heven : Even t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) 1 = 4 := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite
      (isBipartite_cycleGraph_of_even_aux heven),
    leakyForcingNumber_cycleGraph_one (by omega)]

/-- For even $t \ge 4$, $K_2 \times C_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_even {t : ℕ} (ht : 4 ≤ t)
    (heven : Even t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) 1 := by
  rw [isLeakyResilient_iff, leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_even ht heven,
    zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_even ht heven]

/-- For even $t \ge 4$ and $\ell \ge 2$, $Z_{(\ell)}(K_2 \times C_t) = 2t$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_even_of_two_le {t ℓ : ℕ} (ht : 4 ≤ t)
    (heven : Even t) (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) ℓ = 2 * t := by
  rw [leakyForcingNumber_top_fin_two_tensorProd_of_isBipartite
      (isBipartite_cycleGraph_of_even_aux heven),
    leakyForcingNumber_cycleGraph_of_two_le (by omega) hℓ]

private lemma mod_two_mul_add_one {x m : ℕ} (hx : x < 2 * (2 * m + 1)) :
    x % (2 * m + 1) = if x < 2 * m + 1 then x else x - (2 * m + 1) := by
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · conv_lhs => rw [show x = (x - (2 * m + 1)) + (2 * m + 1) by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Explicit Chinese-Remainder graph isomorphism $(K_2 \times C_t) \simeq_g C_{2t}$ for odd
$t \ge 3$. -/
def topFinTwoTensorProdCycleGraphOddIso {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t) :
    (⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t) ≃g cycleGraph (2 * t) :=
  _root_.SimpleGraph.Iso.symm
    { toFun := fun k ↦ (⟨k.val % 2, by omega⟩, ⟨k.val % t, Nat.mod_lt _ (by omega)⟩)
      invFun := fun p ↦
        if p.2.val % 2 = p.1.val then ⟨p.2.val, by omega⟩ else ⟨p.2.val + t, by omega⟩
      left_inv := by
        intro k; obtain ⟨m, rfl⟩ := hodd; have hk := k.isLt; dsimp only
        have hmod := mod_two_mul_add_one hk
        split_ifs at hmod ⊢ <;> (apply Fin.ext; dsimp; omega)
      right_inv := by
        rintro ⟨i, b⟩; obtain ⟨m, rfl⟩ := hodd; have := i.isLt; have hb := b.isLt
        by_cases hpar : b.val % 2 = i.val
        · simp only [hpar, ↓reduceIte]; exact Prod.ext rfl (Fin.ext (Nat.mod_eq_of_lt hb))
        · simp only [hpar, ↓reduceIte]
          refine Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext ?_)
          dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      map_rel_iff' := by
        intro x y
        rw [tensorProd_adj, top_adj, ne_eq, Fin.ext_iff, cycleGraph_adj_val_iff ht,
          cycleGraph_adj_val_iff (by omega)]
        change ¬ x.val % 2 = y.val % 2 ∧
          (x.val % t + 1 = y.val % t ∨ y.val % t + 1 = x.val % t ∨
            (x.val % t = 0 ∧ y.val % t = t - 1) ∨ (y.val % t = 0 ∧ x.val % t = t - 1)) ↔
          (x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
            (x.val = 0 ∧ y.val = 2 * t - 1) ∨ (y.val = 0 ∧ x.val = 2 * t - 1))
        obtain ⟨m, rfl⟩ := hodd
        rw [mod_two_mul_add_one x.isLt, mod_two_mul_add_one y.isLt]; split_ifs <;> omega }

@[simp]
lemma topFinTwoTensorProdCycleGraphOddIso_apply {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t)
    (p : Fin 2 × Fin t) :
    topFinTwoTensorProdCycleGraphOddIso ht hodd p =
      if p.2.val % 2 = p.1.val then ⟨p.2.val, by omega⟩ else ⟨p.2.val + t, by omega⟩ := by rfl

@[simp]
lemma topFinTwoTensorProdCycleGraphOddIso_symm_apply {t : ℕ} (ht : 3 ≤ t) (hodd : Odd t)
    (k : Fin (2 * t)) :
    (topFinTwoTensorProdCycleGraphOddIso ht hodd).symm k =
      (⟨k.val % 2, by omega⟩, ⟨k.val % t, Nat.mod_lt _ (by omega)⟩) := by rfl

/-- For odd $t \ge 3$, $Z_{(0)}(K_2 \times C_t) = 2$. -/
theorem zeroForcingNumber_top_fin_two_tensorProd_cycleGraph_odd {t : ℕ} (ht : 3 ≤ t)
    (hodd : Odd t) :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)).zeroForcingNumber = 2 := by
  rw [(topFinTwoTensorProdCycleGraphOddIso ht hodd).zeroForcingNumber_eq,
    zeroForcingNumber_cycleGraph (by omega)]

/-- For odd $t \ge 3$, $Z_{(1)}(K_2 \times C_t) = 2$. -/
theorem leakyForcingNumber_one_top_fin_two_tensorProd_cycleGraph_odd {t : ℕ} (ht : 3 ≤ t)
    (hodd : Odd t) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) 1 = 2 := by
  rw [Iso.leakyForcingNumber_eq (topFinTwoTensorProdCycleGraphOddIso ht hodd) 1,
    leakyForcingNumber_cycleGraph_one (by omega)]

/-- For odd $t \ge 3$, $K_2 \times C_t$ is $1$-resilient. -/
theorem isLeakyResilient_one_top_fin_two_tensorProd_cycleGraph_odd {t : ℕ} (ht : 3 ≤ t)
    (hodd : Odd t) :
    IsLeakyResilient ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) 1 :=
  (Iso.isLeakyResilient_iff (topFinTwoTensorProdCycleGraphOddIso ht hodd) 1).mpr
    (isLeakyResilient_one_cycleGraph (by omega))

/-- For odd $t \ge 3$ and $\ell \ge 2$, $Z_{(\ell)}(K_2 \times C_t) = 2t$. -/
theorem leakyForcingNumber_top_fin_two_tensorProd_cycleGraph_odd_of_two_le {t ℓ : ℕ} (ht : 3 ≤ t)
    (hodd : Odd t) (hℓ : 2 ≤ ℓ) :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 2)).tensorProd (cycleGraph t)) ℓ = 2 * t := by
  rw [Iso.leakyForcingNumber_eq (topFinTwoTensorProdCycleGraphOddIso ht hodd) ℓ,
    leakyForcingNumber_cycleGraph_of_two_le (by omega) hℓ]

end BipartiteDoubleCovers

/-! ### 2. Exact Zero-Forcing Lower Bounds for Direct Products with $K_n$ -/

section ZeroForcingLowerBounds

private lemma ncard_diff_singleton_add_one_of_mem {α : Type*} [Finite α] {S : Set α} {x : α}
    (hx : x ∈ S) : (S \ {x}).ncard + 1 = S.ncard := by
  have hins : insert x (S \ {x}) = S := Set.insert_eq_of_mem hx |> Set.insert_sdiff_singleton.trans
  have hc := Set.ncard_insert_of_notMem (fun h : x ∈ S \ {x} ↦ h.2 rfl) (Set.toFinite _)
  rwa [hins, eq_comm] at hc

private lemma not_mem_forcingPrefix_of_lt {V : Type*} {G : SimpleGraph V} {B : Set V}
    {M : List (V × V)} (hM : G.IsForcingSeq B M) {k m : ℕ} (hm : m < M.length) (hkm : k < m) :
    M[m].2 ∉ forcingPrefix B M k := by
  rintro (hB | htake)
  · exact (hM ⟨m, hm⟩).2.1 (Or.inl hB)
  · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp htake
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
    have hjm : j = m := Fin.val_eq_of_eq <|
      (List.nodup_iff_injective_getElem.mp hM.nodup_map_snd)
        (a₁ := ⟨j, by simp; omega⟩) (a₂ := ⟨m, by simp [hm]⟩) (by simpa using hpeq)
    omega

private lemma false_of_three_targets_same_fiber {W : Type*} {n : ℕ} {H : SimpleGraph W}
    {B : Set (Fin n × W)} {M : List ((Fin n × W) × (Fin n × W))}
    (hM : ((⊤ : SimpleGraph (Fin n)).tensorProd H).IsForcingSeq B M) {d : W}
    {k₁ k₂ k₃ : ℕ} (hk₁ : k₁ < M.length) (hk₂ : k₂ < M.length) (hk₃ : k₃ < M.length)
    (hne₁₂ : k₁ ≠ k₂) (hne₁₃ : k₁ ≠ k₃) (hne₂₃ : k₂ ≠ k₃)
    (hle₁₂ : k₁ ≤ k₂) (hle₁₃ : k₁ ≤ k₃)
    (hd₁ : M[k₁].2.2 = d) (hd₂ : M[k₂].2.2 = d) (hd₃ : M[k₃].2.2 = d) : False := by
  have hnot₂ := not_mem_forcingPrefix_of_lt hM hk₂ (Nat.lt_of_le_of_ne hle₁₂ hne₁₂)
  have hnot₃ := not_mem_forcingPrefix_of_lt hM hk₃ (Nat.lt_of_le_of_ne hle₁₃ hne₁₃)
  obtain ⟨_, _, hadj₁, huniq₁⟩ := hM ⟨k₁, hk₁⟩
  have hwadj : H.Adj M[k₁].1.2 d := hd₁ ▸ hadj₁.2
  have hne_targets : ∀ {a b : ℕ} (ha : a < M.length) (hb : b < M.length), a ≠ b →
      M[a].2 ≠ M[b].2 := fun ha hb hab heq ↦ hab <| Fin.val_eq_of_eq <|
    (List.nodup_iff_injective_getElem.mp hM.nodup_map_snd)
      (a₁ := ⟨_, by simp [ha]⟩) (a₂ := ⟨_, by simp [hb]⟩) (by simpa using heq)
  have hi₂₃ : M[k₂].2.1 ≠ M[k₃].2.1 := fun heq ↦
    hne_targets hk₂ hk₃ hne₂₃ (Prod.ext heq (hd₂.trans hd₃.symm))
  by_cases hr₂ : M[k₁].1.1 ≠ M[k₂].2.1
  · exact hne_targets hk₂ hk₁ hne₁₂.symm (huniq₁ M[k₂].2 ⟨hr₂, hd₂.symm ▸ hwadj⟩ hnot₂)
  · push Not at hr₂
    exact hne_targets hk₃ hk₁ hne₁₃.symm (huniq₁ M[k₃].2 ⟨hr₂ ▸ hi₂₃, hd₃.symm ▸ hwadj⟩ hnot₃)

/-- Per-column uncolored cap: in any zero forcing set `B` of $K_n \times H$, every fiber over a
vertex `d : W` contains at most `2` uncolored vertices. -/
theorem ncard_uncolored_fiber_le_two {W : Type*} [Finite W] (n : ℕ) (H : SimpleGraph W)
    {B : Set (Fin n × W)}
    (hB : ((⊤ : SimpleGraph (Fin n)).tensorProd H).IsZeroForcingSet B) (d : W) :
    {i : Fin n | (i, d) ∉ B}.ncard ≤ 2 := by
  by_contra hgt
  set S₀ : Set (Fin n) := {i : Fin n | (i, d) ∉ B}
  obtain ⟨i₁, hi₁⟩ := (Set.ncard_pos (Set.toFinite S₀)).mp (by omega)
  have hc₁ := ncard_diff_singleton_add_one_of_mem hi₁
  obtain ⟨i₂, hi₂, hi₂₁⟩ := (Set.ncard_pos (Set.toFinite (S₀ \ {i₁}))).mp (by omega)
  have hc₂ := ncard_diff_singleton_add_one_of_mem (S := S₀ \ {i₁}) ⟨hi₂, hi₂₁⟩
  obtain ⟨i₃, ⟨hi₃, hi₃₁⟩, hi₃₂⟩ :=
    (Set.ncard_pos (Set.toFinite ((S₀ \ {i₁}) \ {i₂}))).mp (by omega)
  obtain ⟨M, hM, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  have hmem : ∀ i ∈ S₀, ∃ k : ℕ, ∃ hk : k < M.length, M[k].2 = (i, d) := fun i hi ↦ by
    have hcov : (i, d) ∈ B ∪ {v | v ∈ M.map Prod.snd} := huniv ▸ Set.mem_univ (i, d)
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp (hcov.resolve_left hi)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
    exact ⟨k, hk, hpeq⟩
  obtain ⟨k₁, hk₁, heq₁⟩ := hmem i₁ hi₁
  obtain ⟨k₂, hk₂, heq₂⟩ := hmem i₂ hi₂
  obtain ⟨k₃, hk₃, heq₃⟩ := hmem i₃ hi₃
  have hne₁₂ : k₁ ≠ k₂ := by rintro rfl; exact hi₂₁ (Prod.mk.inj (heq₂.symm.trans heq₁)).1
  have hne₁₃ : k₁ ≠ k₃ := by rintro rfl; exact hi₃₁ (Prod.mk.inj (heq₃.symm.trans heq₁)).1
  have hne₂₃ : k₂ ≠ k₃ := by rintro rfl; exact hi₃₂ (Prod.mk.inj (heq₃.symm.trans heq₂)).1
  have hd₁ := congrArg Prod.snd heq₁
  have hd₂ := congrArg Prod.snd heq₂
  have hd₃ := congrArg Prod.snd heq₃
  rcases le_total k₁ k₂ with h12 | h21 <;> [rcases le_total k₁ k₃ with h13 | h31;
      rcases le_total k₂ k₃ with h23 | h32]
  · exact false_of_three_targets_same_fiber hM hk₁ hk₂ hk₃ hne₁₂ hne₁₃ hne₂₃ h12 h13 hd₁ hd₂ hd₃
  · exact false_of_three_targets_same_fiber hM hk₃ hk₁ hk₂ hne₁₃.symm hne₂₃.symm hne₁₂
      h31 (h31.trans h12) hd₃ hd₁ hd₂
  · exact false_of_three_targets_same_fiber hM hk₂ hk₁ hk₃ hne₁₂.symm hne₂₃ hne₁₃
      h21 h23 hd₂ hd₁ hd₃
  · exact false_of_three_targets_same_fiber hM hk₃ hk₁ hk₂ hne₁₃.symm hne₂₃.symm hne₁₂
      (h32.trans h21) h32 hd₃ hd₁ hd₂

/-- Two-neighbor slice bound: if `1 ≤ n`, `B` is a zero forcing set of $K_n \times H$, and `D` is a
nonempty finite set of vertices of `H` such that every vertex adjacent in `H` to `D` has at least
two distinct neighbors in `D`, then `D` contains at most `2 * D.card - 2` uncolored vertices across
its fibers. -/
theorem sum_ncard_uncolored_fiber_le_two_mul_sub_two {W : Type*} [Finite W] {n : ℕ} (hn : 1 ≤ n)
    (H : SimpleGraph W) {B : Set (Fin n × W)}
    (hB : ((⊤ : SimpleGraph (Fin n)).tensorProd H).IsZeroForcingSet B)
    (D : Finset W) (hD : D.Nonempty)
    (htwo : ∀ c : W, (∃ d ∈ D, H.Adj c d) →
      ∃ d₁ ∈ D, ∃ d₂ ∈ D, d₁ ≠ d₂ ∧ H.Adj c d₁ ∧ H.Adj c d₂) :
    (∑ d ∈ D, {i : Fin n | (i, d) ∉ B}.ncard) ≤ 2 * D.card - 2 := by
  classical
  by_contra hgt
  let U : Set (Fin n × W) → W → Set (Fin n) := fun C d ↦ {i : Fin n | (i, d) ∉ C}
  have hle2 : ∀ d : W, (U B d).ncard ≤ 2 := ncard_uncolored_fiber_le_two n H hB
  have hDpos : 1 ≤ D.card := hD.card_pos
  have hpos : ∀ d ∈ D, 1 ≤ (U B d).ncard := fun d₀ hd₀ ↦ by
    by_contra h0
    have hsum := Finset.add_sum_erase D (fun d ↦ (U B d).ncard) hd₀
    have herase : ∑ d ∈ D.erase d₀, (U B d).ncard ≤ 2 * (D.card - 1) :=
      (Finset.sum_le_sum fun d _ ↦ hle2 d).trans_eq <| by
        rw [Finset.sum_const, Finset.card_erase_of_mem hd₀, smul_eq_mul, mul_comm]
    change ¬ (∑ d ∈ D, (U B d).ncard) ≤ 2 * D.card - 2 at hgt; omega
  have hatmost1 : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → (U B d₁).ncard = 1 → (U B d₂).ncard ≠ 1 :=
    fun d₁ hd₁ d₂ hd₂ hd₁₂ hc₁ hc₂ ↦ by
      have hcard2 : 2 ≤ D.card := Finset.one_lt_card.mpr ⟨d₁, hd₁, d₂, hd₂, hd₁₂⟩
      have hd₂e : d₂ ∈ D.erase d₁ := Finset.mem_erase.mpr ⟨hd₁₂.symm, hd₂⟩
      have hsum₁ := Finset.add_sum_erase D (fun d ↦ (U B d).ncard) hd₁
      have hsum₂ := Finset.add_sum_erase (D.erase d₁) (fun d ↦ (U B d).ncard) hd₂e
      have herase : ∑ d ∈ (D.erase d₁).erase d₂, (U B d).ncard ≤ 2 * (D.card - 2) :=
        (Finset.sum_le_sum fun d _ ↦ hle2 d).trans_eq <| by
          rw [Finset.sum_const, Finset.card_erase_of_mem hd₂e, Finset.card_erase_of_mem hd₁,
            smul_eq_mul, mul_comm]; omega
      change ¬ (∑ d ∈ D, (U B d).ncard) ≤ 2 * D.card - 2 at hgt; omega
  obtain ⟨j₀, hj₀B⟩ : ∃ j₀ : Fin n, ∀ d ∈ D, U B d = {j₀} ∨ 2 ≤ (U B d).ncard := by
    by_cases hex1 : ∃ d₀ ∈ D, (U B d₀).ncard = 1
    · obtain ⟨d₀, hd₀, hc₀⟩ := hex1; obtain ⟨j₀, hj₀⟩ := Set.ncard_eq_one.mp hc₀
      refine ⟨j₀, fun d hd ↦ (eq_or_ne d d₀).elim (fun h ↦ Or.inl (h ▸ hj₀)) fun hne ↦ ?_⟩
      have := hatmost1 d₀ hd₀ d hd hne.symm hc₀; have := hpos d hd; exact Or.inr (by omega)
    · push Not at hex1; refine ⟨⟨0, hn⟩, fun d hd ↦ ?_⟩
      have := hpos d hd; have := hex1 d hd; exact Or.inr (by omega)
  obtain ⟨M, hM, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  have hinv : ∀ k ≤ M.length, ∀ d ∈ D, U (forcingPrefix B M k) d = {j₀} ∨
      2 ≤ (U (forcingPrefix B M k) d).ncard := by
    intro k hk; induction k with
    | zero => simpa using hj₀B
    | succ k ih =>
      have hklt : k < M.length := hk
      set C := forcingPrefix B M k
      have hstep_pref : forcingPrefix B M (k + 1) = insert M[k].2 C := by
        ext v; simp only [mem_forcingPrefix, List.take_succ_eq_append_getElem hklt,
          List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
          Set.mem_insert_iff, C]; tauto
      rw [hstep_pref]
      rcases hM_fst : M[k].1 with ⟨i, c⟩; rcases hM_snd : M[k].2 with ⟨j, d₁⟩
      have hzf : ((⊤ : SimpleGraph (Fin n)).tensorProd H).ZeroForces C (i, c) (j, d₁) := by
        have hkM := hM ⟨k, hklt⟩; rwa [Fin.getElem_fin, hM_fst, hM_snd] at hkM
      obtain ⟨_, hjd₁, ⟨hij, hadj₁⟩, huniq⟩ := hzf
      intro d hd; rcases ne_or_eq d d₁ with hne | rfl
      · rw [show U (insert (j, d₁) C) d = U C d by ext r; simp [U, hne]]; exact ih hklt.le d hd
      · obtain ⟨da, hda, db, hdb, hdab, hadja, hadjb⟩ := htwo c ⟨d, hd, hadj₁⟩
        obtain ⟨d₂, hd₂, hd₁₂, hadj₂⟩ : ∃ d₂ ∈ D, d₂ ≠ d ∧ H.Adj c d₂ :=
          (eq_or_ne da d).elim (fun h ↦ ⟨db, hdb, h ▸ hdab.symm, hadjb⟩)
            fun hne ↦ ⟨da, hda, hne, hadja⟩
        have hsub₂ : U C d₂ ⊆ {i} := fun r hr ↦ by_contra fun hri ↦
          hd₁₂ (congrArg Prod.snd (huniq (r, d₂) ⟨Ne.symm hri, hadj₂⟩ hr))
        have hle1₂ := (Set.ncard_le_ncard hsub₂ (Set.toFinite _)).trans_eq (Set.ncard_singleton i)
        have heq₂ : U C d₂ = {j₀} := (ih hklt.le d₂ hd₂).resolve_right (by omega)
        have hij₀ : i = j₀ :=
          (Set.mem_singleton_iff.mp (hsub₂ (heq₂.symm ▸ Set.mem_singleton j₀))).symm
        subst i
        have hjU : j ∈ U C d := hjd₁
        have hne_j₀ : U C d ≠ {j₀} := fun heq ↦ hij (Set.mem_singleton_iff.mp (heq ▸ hjU)).symm
        have h2d : 2 ≤ (U C d).ncard := (ih hklt.le d hd).resolve_left hne_j₀
        have hUins : U (insert (j, d) C) d = U C d \ {j} := by ext r; simp [U, and_comm]
        have hsub₁ : U C d \ {j} ⊆ {j₀} := fun r ⟨hr, hrj⟩ ↦ by_contra fun hri ↦
          hrj (congrArg Prod.fst (huniq (r, d) ⟨Ne.symm hri, hadj₁⟩ hr))
        have := ncard_diff_singleton_add_one_of_mem hjU
        obtain ⟨r₀, hr₀⟩ := (Set.ncard_pos (Set.toFinite (U C d \ {j}))).mp (by omega)
        rw [hUins, Set.Subset.antisymm hsub₁
          (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (hsub₁ hr₀)) ▸ hr₀))]
        exact Or.inl rfl
  obtain ⟨d₀, hd₀⟩ := hD
  have hemp : U (forcingPrefix B M M.length) d₀ = ∅ := by
    rw [(forcingPrefix_of_length_le B M le_rfl).trans huniv]; ext r; simp [U]
  rcases hinv M.length le_rfl d₀ hd₀ with heq | h2
  · rw [hemp] at heq; exact Set.notMem_empty j₀ (heq.symm ▸ Set.mem_singleton j₀)
  · rw [hemp, Set.ncard_empty] at h2; omega

private lemma ncard_compl_eq_sum_uncolored_fiber {W : Type*} [Fintype W] (n : ℕ)
    (B : Set (Fin n × W)) :
    Bᶜ.ncard = ∑ d : W, {i : Fin n | (i, d) ∉ B}.ncard := by
  classical
  have hB : Bᶜ.ncard = ∑ p : Fin n × W, if (p.1, p.2) ∉ B then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card',
      show Bᶜ.toFinset = Finset.univ.filter (fun p : Fin n × W ↦ (p.1, p.2) ∉ B) by ext; simp,
      Finset.card_filter]
  rw [hB, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card',
    show {i : Fin n | (i, d) ∉ B}.toFinset = Finset.univ.filter (fun i : Fin n ↦ (i, d) ∉ B) by
      ext; simp,
    Finset.card_filter]

/-- Universal zero-forcing lower bound for direct products with $K_n$: for every finite graph `H`
on `W`, $(n - 2)|W| \le Z_{(0)}(K_n \times H)$. -/
theorem le_zeroForcingNumber_top_tensorProd {W : Type*} [Fintype W] (n : ℕ) (H : SimpleGraph W) :
    (n - 2) * Fintype.card W ≤ ((⊤ : SimpleGraph (Fin n)).tensorProd H).zeroForcingNumber := by
  refine ((⊤ : SimpleGraph (Fin n)).tensorProd H).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  have hcompl : Bᶜ.ncard ≤ 2 * Fintype.card W := by
    rw [ncard_compl_eq_sum_uncolored_fiber n B]
    exact (Finset.sum_le_sum fun d _ ↦ ncard_uncolored_fiber_le_two n H hB d).trans_eq <| by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hsum := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at hsum
  rcases le_or_gt 2 n with hn | hn
  · have := Nat.sub_add_cancel hn ▸ (Nat.add_mul (n - 2) 2 (Fintype.card W)).symm; omega
  · rw [show n - 2 = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _

/-- Benson et al. (2018) zero-forcing lower bound on $K_n \times P_t$ (sharp when $t$ is even and
$n \ge 3$): $(n - 2)t \le Z_{(0)}(K_n \times P_t)$ for all $n, t \in \mathbb{N}$. -/
theorem le_zeroForcingNumber_top_tensorProd_pathGraph_even {n t : ℕ} :
    (n - 2) * t ≤ ((⊤ : SimpleGraph (Fin n)).tensorProd (pathGraph t)).zeroForcingNumber := by
  simpa using le_zeroForcingNumber_top_tensorProd n (pathGraph t)

private lemma card_even_odd_fin (t : ℕ) :
    (Finset.univ.filter (fun c : Fin t ↦ c.val % 2 = 0)).card = (t + 1) / 2 ∧
      (Finset.univ.filter (fun c : Fin t ↦ ¬ c.val % 2 = 0)).card = t / 2 := by
  have heven : (Finset.univ.filter (fun c : Fin t ↦ c.val % 2 = 0)).card = (t + 1) / 2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← Finset.card_filter]
      rw [ih]; split_ifs <;> omega
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t)))
    (p := fun c : Fin t ↦ c.val % 2 = 0)
  rw [Finset.card_univ, Fintype.card_fin, heven] at hsum; exact ⟨heven, by omega⟩

/-- Benson et al. (2018) zero-forcing lower bound on $K_n \times P_t$ for odd $t$ and $n \ge 2$:
$(n - 2)t + 2 \le Z_{(0)}(K_n \times P_t)$. -/
theorem le_zeroForcingNumber_top_tensorProd_pathGraph_odd {n t : ℕ} (hn : 2 ≤ n) (hodd : Odd t) :
    (n - 2) * t + 2 ≤
      ((⊤ : SimpleGraph (Fin n)).tensorProd (pathGraph t)).zeroForcingNumber := by
  obtain ⟨k, rfl⟩ := hodd
  refine ((⊤ : SimpleGraph (Fin n)).tensorProd
    (pathGraph (2 * k + 1))).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  set Deven : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun c ↦ c.val % 2 = 0)
  set Dodd : Finset (Fin (2 * k + 1)) := Finset.univ.filter (fun c ↦ ¬ c.val % 2 = 0)
  obtain ⟨hceven, hcodd⟩ := card_even_odd_fin (2 * k + 1)
  have htwo : ∀ c : Fin (2 * k + 1), (∃ d ∈ Deven, (pathGraph (2 * k + 1)).Adj c d) →
      ∃ d₁ ∈ Deven, ∃ d₂ ∈ Deven, d₁ ≠ d₂ ∧
        (pathGraph (2 * k + 1)).Adj c d₁ ∧ (pathGraph (2 * k + 1)).Adj c d₂ := by
    rintro c ⟨d, hd, hadj⟩
    have hd_par := (Finset.mem_filter.mp hd).2
    rw [pathGraph_adj] at hadj; have := c.isLt
    refine ⟨⟨c.val - 1, by omega⟩,
      by simp only [Deven, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      ⟨c.val + 1, by omega⟩,
      by simp only [Deven, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega,
      pathGraph_adj.mpr (Or.inr (by dsimp; omega)),
      pathGraph_adj.mpr (Or.inl rfl)⟩
  have hDeven_card : Deven.card = k + 1 := by rw [hceven]; omega
  have hDodd_card : Dodd.card = k := by rw [hcodd]; omega
  have hsum_even := sum_ncard_uncolored_fiber_le_two_mul_sub_two (by omega : 1 ≤ n)
    (pathGraph (2 * k + 1)) hB Deven ⟨⟨0, by omega⟩, by simp [Deven]⟩ htwo
  have hsum_odd : ∑ d ∈ Dodd, {i : Fin n | (i, d) ∉ B}.ncard ≤ 2 * Dodd.card :=
    (Finset.sum_le_sum fun d _ ↦ ncard_uncolored_fiber_le_two n _ hB d).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hcompl : Bᶜ.ncard ≤ 4 * k := by
    rw [ncard_compl_eq_sum_uncolored_fiber n B, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : Fin (2 * k + 1) ↦ c.val % 2 = 0)]
    change (∑ d ∈ Deven, _) + (∑ d ∈ Dodd, _) ≤ 4 * k; omega
  have htot := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
  have hmul : n * (2 * k + 1) = (n - 2) * (2 * k + 1) + (4 * k + 2) := by
    have := Nat.sub_add_cancel hn ▸ Nat.add_mul (n - 2) 2 (2 * k + 1); omega
  omega

private lemma cycleGraph_two_neighbors {t : ℕ} [NeZero t] (ht : 3 ≤ t) (c : Fin t) :
    c - 1 ≠ c + 1 ∧ (cycleGraph t).Adj c (c - 1) ∧ (cycleGraph t).Adj c (c + 1) := by
  refine ⟨fun h ↦ ?_, ?_, TauCeti.cycleGraph_adj_add_one ht c⟩
  · have h2 : (1 : Fin t) + 1 = 0 := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (congrArg (· + (1 - c)) h).symm
    have h1 : (1 : Fin t).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have h11 : ((1 : Fin t) + 1).val = 2 := by
      rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
    rw [h2, Fin.val_zero] at h11; omega
  · have h := TauCeti.cycleGraph_adj_add_one ht (c - 1)
    rwa [sub_add_cancel, adj_comm] at h

/-- Benson et al. (2018) zero-forcing lower bound on $K_n \times C_t$ for $n \ge 2$ and $t \ge 3$
(sharp when $t$ is odd): $(n - 2)t + 2 \le Z_{(0)}(K_n \times C_t)$. -/
theorem le_zeroForcingNumber_top_tensorProd_cycleGraph_odd {n t : ℕ} (hn : 2 ≤ n) (ht : 3 ≤ t) :
    (n - 2) * t + 2 ≤
      ((⊤ : SimpleGraph (Fin n)).tensorProd (cycleGraph t)).zeroForcingNumber := by
  have _ : NeZero t := ⟨by omega⟩
  refine ((⊤ : SimpleGraph (Fin n)).tensorProd
    (cycleGraph t)).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  have hcompl : Bᶜ.ncard ≤ 2 * t - 2 := by
    rw [ncard_compl_eq_sum_uncolored_fiber n B]
    simpa using sum_ncard_uncolored_fiber_le_two_mul_sub_two (by omega : 1 ≤ n)
      (cycleGraph t) hB Finset.univ ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun c _ ↦ by
        obtain ⟨hne, hp, hs⟩ := cycleGraph_two_neighbors ht c
        exact ⟨c - 1, Finset.mem_univ _, c + 1, Finset.mem_univ _, hne, hp, hs⟩
  have htot := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
  have := Nat.sub_add_cancel hn ▸ (Nat.add_mul (n - 2) 2 t).symm; omega

/-- Benson et al. (2018) zero-forcing lower bound on $K_n \times C_t$ for $n \ge 2$ and even
$t \ge 4$: $(n - 2)t + 4 \le Z_{(0)}(K_n \times C_t)$. -/
theorem le_zeroForcingNumber_top_tensorProd_cycleGraph_even {n t : ℕ} (hn : 2 ≤ n) (ht : 4 ≤ t)
    (heven : Even t) :
    (n - 2) * t + 4 ≤
      ((⊤ : SimpleGraph (Fin n)).tensorProd (cycleGraph t)).zeroForcingNumber := by
  obtain ⟨k, rfl⟩ := heven; rw [← two_mul] at ht ⊢
  have _ : NeZero (2 * k) := ⟨by omega⟩
  refine ((⊤ : SimpleGraph (Fin n)).tensorProd
    (cycleGraph (2 * k))).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  set Deven : Finset (Fin (2 * k)) := Finset.univ.filter (fun c ↦ c.val % 2 = 0)
  set Dodd : Finset (Fin (2 * k)) := Finset.univ.filter (fun c ↦ ¬ c.val % 2 = 0)
  obtain ⟨hceven, hcodd⟩ := card_even_odd_fin (2 * k)
  have hDeven_card : Deven.card = k := by rw [hceven]; omega
  have hDodd_card : Dodd.card = k := by rw [hcodd]; omega
  have hpar_flip : ∀ u v : Fin (2 * k), (cycleGraph (2 * k)).Adj u v →
      (u.val % 2 = 0 ↔ ¬ v.val % 2 = 0) := fun u v hadj ↦ by
    rw [cycleGraph_adj_val_iff (by omega : 3 ≤ 2 * k) u v] at hadj; omega
  have hsum_even := sum_ncard_uncolored_fiber_le_two_mul_sub_two (by omega : 1 ≤ n)
    (cycleGraph (2 * k)) hB Deven ⟨⟨0, by omega⟩, by simp [Deven]⟩
    fun c ⟨d, hd, hadj⟩ ↦ by
      obtain ⟨hne, hp, hs⟩ := cycleGraph_two_neighbors (by omega : 3 ≤ 2 * k) c
      have hc_odd : ¬ c.val % 2 = 0 := by
        have := (Finset.mem_filter.mp hd).2; have := hpar_flip c d hadj; omega
      exact ⟨c - 1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hpar_flip c (c - 1) hp; omega⟩,
        c + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hpar_flip c (c + 1) hs; omega⟩,
        hne, hp, hs⟩
  have hsum_odd := sum_ncard_uncolored_fiber_le_two_mul_sub_two (by omega : 1 ≤ n)
    (cycleGraph (2 * k)) hB Dodd ⟨⟨1, by omega⟩, by simp [Dodd]⟩
    fun c ⟨d, hd, hadj⟩ ↦ by
      obtain ⟨hne, hp, hs⟩ := cycleGraph_two_neighbors (by omega : 3 ≤ 2 * k) c
      have hc_even := (hpar_flip c d hadj).mpr (Finset.mem_filter.mp hd).2
      exact ⟨c - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar_flip c (c - 1) hp).mp hc_even⟩,
        c + 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpar_flip c (c + 1) hs).mp hc_even⟩,
        hne, hp, hs⟩
  have hcompl : Bᶜ.ncard ≤ 4 * k - 4 := by
    rw [ncard_compl_eq_sum_uncolored_fiber n B,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin (2 * k) ↦ c.val % 2 = 0)]
    change (∑ d ∈ Deven, _) + (∑ d ∈ Dodd, _) ≤ 4 * k - 4; omega
  have htot := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at htot
  have hmul : n * (2 * k) = (n - 2) * (2 * k) + 4 * k := by
    have := Nat.sub_add_cancel hn ▸ Nat.add_mul (n - 2) 2 (2 * k); omega
  omega

/-- Every zero forcing set `B` of $K_n \times K_n$ leaves at most `4` vertices uncolored. -/
theorem ncard_compl_le_four_of_isZeroForcingSet_top_tensorProd_top {n : ℕ}
    {B : Set (Fin n × Fin n)}
    (hB : ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).IsZeroForcingSet B) :
    Bᶜ.ncard ≤ 4 := by
  by_contra hgt
  let G := (⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))
  obtain ⟨M, hM, _, _, _, hlen⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  have htot := Set.ncard_add_ncard_compl B
  have hM5 : 5 ≤ M.length := by omega
  have hline : ∀ (k : ℕ) (hk : k < M.length) (w : Fin n × Fin n),
      w ∉ forcingPrefix B M k → w ≠ M[k].2 → w.1 = M[k].1.1 ∨ w.2 = M[k].1.2 := by
    intro k hk w hwP hne
    have hnadj : ¬ G.Adj M[k].1 w := fun hadj ↦ hne ((hM ⟨k, hk⟩).2.2.2 w hadj hwP)
    simp only [G, tensorProd_adj, top_adj, not_and_or, not_ne_iff] at hnadj
    exact hnadj.imp Eq.symm Eq.symm
  let u₀ := M[0].1; let v₀ := M[0].2
  let u₁ := M[1].1; let v₁ := M[1].2
  let u₂ := M[2].1; let v₂ := M[2].2
  have hv₀ : v₀ ∈ Bᶜ := by simpa [v₀] using (hM ⟨0, by omega⟩).2.1
  let U₁ : Set (Fin n × Fin n) := Bᶜ \ {v₀}
  have hcU₁ : 4 ≤ U₁.ncard := by
    have h1 := ncard_diff_singleton_add_one_of_mem hv₀; change U₁.ncard + 1 = Bᶜ.ncard at h1; omega
  have hU₁_line : ∀ w ∈ U₁, w.1 = u₀.1 ∨ w.2 = u₀.2 := fun w ⟨hwB, hwv₀⟩ ↦
    hline 0 (by omega) w (by simpa using hwB) hwv₀
  have hv₁P : v₁ ∉ forcingPrefix B M 1 := (hM ⟨1, by omega⟩).2.1
  have hv₁ : v₁ ∈ U₁ := ⟨fun hB₁ ↦ hv₁P (Or.inl hB₁), fun heq ↦ hv₁P (Or.inr <| by
    rw [Set.mem_singleton_iff.mp heq]
    exact List.mem_map.mpr ⟨M[0], List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩, rfl⟩)⟩
  let U₂ : Set (Fin n × Fin n) := U₁ \ {v₁}
  have hcU₂ : 3 ≤ U₂.ncard := by
    have h2 := ncard_diff_singleton_add_one_of_mem hv₁; change U₂.ncard + 1 = U₁.ncard at h2; omega
  have hnotP1 : ∀ w ∈ U₂, w ∉ forcingPrefix B M 1 := by
    rintro w ⟨⟨hwB, hwv₀⟩, _⟩ (hBw | htake); exacts [hwB hBw, by
      obtain ⟨_, hp, rfl⟩ := List.mem_map.mp htake
      obtain ⟨j, _, rfl⟩ := List.mem_take_iff_getElem.mp hp
      obtain rfl : j = 0 := by omega
      exact hwv₀ rfl]
  have hU₂_line : ∀ w ∈ U₂, w.1 = u₁.1 ∨ w.2 = u₁.2 := fun w hw ↦
    hline 1 (by omega) w (hnotP1 w hw) hw.2
  have hv₂P : v₂ ∉ forcingPrefix B M 2 := (hM ⟨2, by omega⟩).2.1
  have hv₂ : v₂ ∈ U₂ := ⟨⟨fun hB₂ ↦ hv₂P (Or.inl hB₂), fun heq ↦ hv₂P (Or.inr <| by
      rw [Set.mem_singleton_iff.mp heq]
      exact List.mem_map.mpr ⟨M[0], List.mem_take_iff_getElem.mpr ⟨0, by omega, rfl⟩, rfl⟩)⟩,
    fun heq ↦ hv₂P (Or.inr <| by
      rw [Set.mem_singleton_iff.mp heq]
      exact List.mem_map.mpr ⟨M[1], List.mem_take_iff_getElem.mpr ⟨1, by omega, rfl⟩, rfl⟩)⟩
  let U₃ : Set (Fin n × Fin n) := U₂ \ {v₂}
  have hcU₃ : 2 ≤ U₃.ncard := by
    have h3 := ncard_diff_singleton_add_one_of_mem hv₂; change U₃.ncard + 1 = U₂.ncard at h3; omega
  have hU₃_line : ∀ w ∈ U₃, w.1 = u₂.1 ∨ w.2 = u₂.2 := by
    intro w ⟨⟨⟨hwB, hwv₀⟩, hwv₁⟩, hwv₂⟩
    refine hline 2 (by omega) w (fun hP ↦ hP.elim hwB fun htake ↦ ?_) hwv₂
    obtain ⟨_, hp, rfl⟩ := List.mem_map.mp htake
    obtain ⟨j, _, rfl⟩ := List.mem_take_iff_getElem.mp hp
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl; exacts [hwv₀ rfl, hwv₁ rfl]
  by_cases h1 : u₁.1 = u₀.1
  · by_cases h2 : u₁.2 = u₀.2
    · have hadj₁ := (hM ⟨1, by omega⟩).2.2.1
      simp only [tensorProd_adj, top_adj] at hadj₁
      exact (hU₁_line v₁ hv₁).elim (fun h ↦ hadj₁.1 (h1.trans h.symm))
        fun h ↦ hadj₁.2 (h2.trans h.symm)
    · have hrow : ∀ w ∈ U₂, w.1 = u₀.1 := fun w hw ↦ (hU₁_line w hw.1).elim id fun hw2 ↦
        (hU₂_line w hw).elim (·.trans h1) fun hw2' ↦ absurd (hw2'.symm.trans hw2) h2
      have hadj₂ := (hM ⟨2, by omega⟩).2.2.1
      simp only [tensorProd_adj, top_adj] at hadj₂
      have hu₂_ne : u₂.1 ≠ u₀.1 := fun heq ↦ hadj₂.1 (heq.trans (hrow v₂ hv₂).symm)
      have hsub₃ : U₃ ⊆ {(u₀.1, u₂.2)} := fun w hw ↦ by
        have hw1 := hrow w hw.1
        exact Set.mem_singleton_iff.mpr
          (Prod.ext hw1 ((hU₃_line w hw).resolve_left (hw1 ▸ hu₂_ne.symm)))
      have := (Set.ncard_le_ncard hsub₃ (Set.toFinite _)).trans_eq (Set.ncard_singleton _); omega
  · by_cases h2 : u₁.2 = u₀.2
    · have hcol : ∀ w ∈ U₂, w.2 = u₀.2 := fun w hw ↦ (hU₁_line w hw.1).elim
        (fun hw1 ↦ (hU₂_line w hw).elim
          (fun hw1' ↦ absurd (hw1'.symm.trans hw1) h1) (·.trans h2)) id
      have hadj₂ := (hM ⟨2, by omega⟩).2.2.1
      simp only [tensorProd_adj, top_adj] at hadj₂
      have hu₂_ne : u₂.2 ≠ u₀.2 := fun heq ↦ hadj₂.2 (heq.trans (hcol v₂ hv₂).symm)
      have hsub₃ : U₃ ⊆ {(u₂.1, u₀.2)} := fun w hw ↦ by
        have hw2 := hcol w hw.1
        exact Set.mem_singleton_iff.mpr
          (Prod.ext ((hU₃_line w hw).resolve_right (hw2 ▸ hu₂_ne.symm)) hw2)
      have := (Set.ncard_le_ncard hsub₃ (Set.toFinite _)).trans_eq (Set.ncard_singleton _); omega
    · have hsub₂ : U₂ ⊆ {(u₀.1, u₁.2), (u₁.1, u₀.2)} := fun w hw ↦ by
        rcases hU₁_line w hw.1 with hw1 | hw2 <;> rcases hU₂_line w hw with hw1' | hw2'
        · exact absurd (hw1'.symm.trans hw1) h1
        · exact Or.inl (Prod.ext hw1 hw2')
        · exact Or.inr (Prod.ext hw1' hw2)
        · exact absurd (hw2'.symm.trans hw2) h2
      have hle2 : U₂.ncard ≤ 2 := (Set.ncard_le_ncard hsub₂ (Set.toFinite _)).trans
        ((Set.ncard_insert_le _ _).trans (by simp))
      omega

/-- Huang, Chang, and Yeh (2010) zero-forcing lower bound on $K_n \times K_n$:
$n^2 - 4 \le Z_{(0)}(K_n \times K_n)$ for all $n \in \mathbb{N}$. -/
theorem le_zeroForcingNumber_top_tensorProd_top (n : ℕ) :
    n * n - 4 ≤
      ((⊤ : SimpleGraph (Fin n)).tensorProd (⊤ : SimpleGraph (Fin n))).zeroForcingNumber := by
  refine ((⊤ : SimpleGraph (Fin n)).tensorProd
    (⊤ : SimpleGraph (Fin n))).le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_
  have := ncard_compl_le_four_of_isZeroForcingSet_top_tensorProd_top hB
  have htot := Set.ncard_add_ncard_compl B
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin] at htot; omega

end ZeroForcingLowerBounds

end PaperLib.SimpleGraph
