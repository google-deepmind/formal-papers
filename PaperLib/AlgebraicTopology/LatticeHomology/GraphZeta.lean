module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.LowDimTopology.Plumbing.Characteristic

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Multivariable Graph Zeta Series, Plumbing Matrices, and Némethi's Tree Identity

This module develops the multivariable formal power series and combinatorial cubical-weight
identities attached to finite simple graphs, trees, and plumbing intersection matrices in Némethi's
lattice cohomology theory:

1. **Generalized binomial coefficients and multivariable graph zeta series**
   (`TauCeti.oneSubPowCoeff`, `TauCeti.prodOneSubPowCoeff`, `TauCeti.prodOneSubPowMvSeries`,
   `TauCeti.treeZetaCoeff`, `TauCeti.treeZetaSeries`): for $r, m \in \mathbb{Z}$, the signed
   generalized binomial coefficient $\gamma(r, m)$ equals $(-1)^m \binom{r}{m}$ for $m \ge 0$ and
   $0$ for $m < 0$, satisfying $\gamma(r + 1, m) = \gamma(r, m) - \gamma(r, m - 1)$. Vertex products
   on a finite type $V$ yield $\Gamma_d(m)$ and $P_d(X) \in \mathbb{Z}[\![X_v : v \in V]\!]$; for a
   finite simple graph $G$, $d_v = \deg_G(v) - 2$ gives $z_G(m)$ and $Z_G(X)$ satisfying
   $\bigl(\prod_{v \in V} (1 - X_v)^2\bigr) Z_G(X) = \prod_{v \in V} (1 - X_v)^{\deg_G(v)}$.
2. **Graph Riemann–Roch increments and Némethi's combinatorial tree identity**
   (`TauCeti.inducedEdgeCount`, `TauCeti.graphCubeIncrement`, `TauCeti.graphMaxCubeWeight`,
   `TauCeti.sum_powerset_sup'_eq_zero_of_insert_le`,
   `TauCeti.treeZetaCoeff_eq_alternating_graphMaxCubeWeight`): for $F \subseteq V$, the induced edge
   count $e_G(F) = |E(G[F])|$ determines $\Phi_G(m, F) = \sum_{v \in F} (m_v + 1) - e_G(F)$ and face
   maximum $\mu_G(m, I) = \max_{F \subseteq I} \Phi_G(m, F)$; when $G$ is a finite tree,
   $z_G(m) = \sum_{I \subseteq V} (-1)^{|I| + 1} \mu_G(m, I)$ for every $m : V \to \mathbb{Z}$.
3. **Plumbing intersection matrices, adjunction covectors, and `TauCeti.PlumbingGraph` bridges**
   (`TauCeti.IsPlumbingMatrix`, `TauCeti.plumbingMatrix`, `TauCeti.adjunctionCovector`): plumbing
   matrices on $G$ have off-diagonal entries equal to the adjacency indicator of $G$, bridged to
   `TauCeti.PlumbingGraph.intersectionMatrix` and `TauCeti.PlumbingGraph.canonicalCharacteristic`
   with non-vacuity and non-tautology witnesses on `Fin 2`.

## Main declarations

* `TauCeti.oneSubPowCoeff`, `TauCeti.prodOneSubPowCoeff`, `TauCeti.prodOneSubPowMvSeries`,
  `TauCeti.treeZetaCoeff`, `TauCeti.treeZetaSeries`, `TauCeti.one_sub_X_mul_prodOneSubPowMvSeries`,
  `TauCeti.prod_one_sub_X_sq_mul_treeZetaSeries`.
* `TauCeti.inducedEdgeCount`, `TauCeti.graphCubeIncrement`, `TauCeti.graphMaxCubeWeight`,
  `TauCeti.sup'_powerset_insert_eq_of_insert_le`,
  `TauCeti.sum_powerset_sup'_eq_zero_of_insert_le`,
  `TauCeti.treeZetaCoeff_eq_alternating_graphMaxCubeWeight`.
* `TauCeti.IsPlumbingMatrix`, `TauCeti.plumbingMatrix`,
  `TauCeti.PlumbingGraph.plumbingMatrix_eq_intersectionMatrix`,
  `TauCeti.PlumbingGraph.isPlumbingMatrix_intersectionMatrix`, `TauCeti.adjunctionCovector`,
  `TauCeti.adjunctionCovector_add_two_smul_mulVec`, `TauCeti.even_diag_add_adjunctionCovector`,
  `TauCeti.PlumbingGraph.adjunctionCovector_zero`,
  `TauCeti.PlumbingGraph.isCharacteristicVector_adjunctionCovector`.
* `TauCeti.isTree_top_fin_two`, `TauCeti.exists_isPlumbingMatrix_fin_two`,
  `TauCeti.exists_not_isPlumbingMatrix_fin_two`, `TauCeti.treeZetaCoeff_top_fin_two`,
  `TauCeti.treeZetaCoeff_top_fin_two_zero`.
-/

public section

namespace TauCeti

/-! ### 1. Generalized binomial coefficients and multivariable graph zeta series -/

section OneSubPowCoeff

/-- Signed generalized binomial coefficient $\gamma(r, m)$ of $(1 - u)^r$ ($r, m \in \mathbb{Z}$):
$(-1)^k \binom{r}{k}$ when $m = (k : \mathbb{Z})$ ($k \in \mathbb{N}$) and $0$ when $m < 0$. -/
def oneSubPowCoeff (r m : ℤ) : ℤ :=
  match m with | (k : ℕ) => (-1) ^ k * Ring.choose r k | Int.negSucc _ => 0

/-- Definitional unfolding of `TauCeti.oneSubPowCoeff`. -/
theorem oneSubPowCoeff_def (r m : ℤ) :
    oneSubPowCoeff r m =
      match m with | (k : ℕ) => (-1) ^ k * Ring.choose r k | Int.negSucc _ => 0 := by rfl

/-- When $m < 0$, the signed generalized binomial coefficient `TauCeti.oneSubPowCoeff` vanishes. -/
@[simp, grind =] theorem oneSubPowCoeff_of_neg {r m : ℤ} (hm : m < 0) : oneSubPowCoeff r m = 0 := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hm; rw [oneSubPowCoeff_def]

/-- At a non-negative integer $k$, `TauCeti.oneSubPowCoeff` equals $(-1)^k \binom{r}{k}$. -/
@[simp, grind =] theorem oneSubPowCoeff_natCast (r : ℤ) (k : ℕ) :
    oneSubPowCoeff r (k : ℤ) = (-1) ^ k * Ring.choose r k := by rw [oneSubPowCoeff_def]

/-- At $m = 0$, `TauCeti.oneSubPowCoeff` equals $1$ for every $r \in \mathbb{Z}$. -/
@[simp, grind =] theorem oneSubPowCoeff_zero_right (r : ℤ) : oneSubPowCoeff r 0 = 1 := by
  simpa using oneSubPowCoeff_natCast r 0

/-- Backward finite-difference recurrence for `TauCeti.oneSubPowCoeff` under $r \mapsto r + 1$. -/
theorem oneSubPowCoeff_add_one (r m : ℤ) :
    oneSubPowCoeff (r + 1) m = oneSubPowCoeff r m - oneSubPowCoeff r (m - 1) := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [oneSubPowCoeff_of_neg hm, oneSubPowCoeff_of_neg hm, oneSubPowCoeff_of_neg (by omega),
      sub_self]
  · rw [oneSubPowCoeff_zero_right, oneSubPowCoeff_zero_right, zero_sub,
      oneSubPowCoeff_of_neg (by norm_num), sub_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = (k : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    rw [add_sub_cancel_right, ← Nat.cast_succ, oneSubPowCoeff_natCast, oneSubPowCoeff_natCast,
      oneSubPowCoeff_natCast, Ring.choose_succ_succ r k, pow_succ]; ring

/-- At $r = 0$, `TauCeti.oneSubPowCoeff` is the Kronecker delta at $m = 0$. -/
@[simp, grind =] theorem oneSubPowCoeff_zero_left (m : ℤ) :
    oneSubPowCoeff 0 m = if m = 0 then 1 else 0 := by
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, oneSubPowCoeff_natCast, Ring.choose_zero_ite]
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k),
        ite_eq_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), mul_zero]
  | negSucc k =>
    have hneg := Int.negSucc_lt_zero k; rw [oneSubPowCoeff_of_neg hneg, ite_eq_right hneg.ne]

/-- At $r = -1$, `TauCeti.oneSubPowCoeff` is the indicator of $m \ge 0$. -/
theorem oneSubPowCoeff_neg_one (m : ℤ) :
    oneSubPowCoeff (-1) m = if 0 ≤ m then 1 else 0 := by
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, ite_eq_left (Nat.cast_nonneg k), oneSubPowCoeff_natCast,
      Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
      add_sub_cancel_left, Ring.choose_natCast, Nat.choose_self]
    simp [← mul_pow]
  | negSucc k =>
    have hneg := Int.negSucc_lt_zero k
    rw [oneSubPowCoeff_of_neg hneg, ite_eq_right (not_le.mpr hneg)]

/-- At $r = -2$, `TauCeti.oneSubPowCoeff` equals $\max(0, m + 1)$ for every $m \in \mathbb{Z}$. -/
theorem oneSubPowCoeff_neg_two (m : ℤ) : oneSubPowCoeff (-2) m = max 0 (m + 1) := by
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, max_eq_right (by omega), oneSubPowCoeff_natCast, Ring.choose_neg,
      Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast,
      show (2 : ℤ) + (k : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      Ring.choose_natCast, Nat.choose_succ_self_right, ← mul_assoc]
    simp [← mul_pow]
  | negSucc k =>
    rw [oneSubPowCoeff_of_neg (Int.negSucc_lt_zero k), max_eq_left (by omega)]

end OneSubPowCoeff

section ProdOneSubPow

variable {V : Type*} [Fintype V]

/-- Multivariate Taylor coefficient $\Gamma_d(m) = \prod_{v \in V} \gamma(d_v, m_v)$ of
$\prod_{v \in V} (1 - X_v)^{d_v}$ at $m : V \to \mathbb{Z}$. -/
def prodOneSubPowCoeff (d m : V → ℤ) : ℤ := ∏ v : V, oneSubPowCoeff (d v) (m v)

/-- Definitional unfolding of `TauCeti.prodOneSubPowCoeff`. -/
theorem prodOneSubPowCoeff_def (d m : V → ℤ) :
    prodOneSubPowCoeff d m = ∏ v : V, oneSubPowCoeff (d v) (m v) := by rfl

/-- At $m = 0$, `TauCeti.prodOneSubPowCoeff` equals $1$ for every exponent vector $d$. -/
@[simp, grind =]
theorem prodOneSubPowCoeff_zero_right (d : V → ℤ) : prodOneSubPowCoeff d 0 = 1 := by
  rw [prodOneSubPowCoeff_def]; exact Finset.prod_eq_one fun v _ ↦ oneSubPowCoeff_zero_right (d v)

/-- If $m_v < 0$ for some $v \in V$, `TauCeti.prodOneSubPowCoeff` vanishes. -/
theorem prodOneSubPowCoeff_eq_zero_of_neg {d m : V → ℤ} (h : ∃ v : V, m v < 0) :
    prodOneSubPowCoeff d m = 0 := by
  rcases h with ⟨v, hv⟩; rw [prodOneSubPowCoeff_def]
  exact Finset.prod_eq_zero (Finset.mem_univ v) (oneSubPowCoeff_of_neg hv)

/-- Incrementing $d_v \mapsto d_v + 1$ takes the backward difference of `TauCeti.prodOneSubPowCoeff`
along $e_v$. -/
theorem prodOneSubPowCoeff_update_add_one [DecidableEq V] (d m : V → ℤ) (v : V) :
    prodOneSubPowCoeff (Function.update d v (d v + 1)) m =
      prodOneSubPowCoeff d m - prodOneSubPowCoeff d (m - Pi.single v 1) := by
  rw [prodOneSubPowCoeff_def, prodOneSubPowCoeff_def, prodOneSubPowCoeff_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  have her₁ : ∏ u ∈ Finset.univ.erase v, oneSubPowCoeff (Function.update d v (d v + 1) u) (m u) =
      ∏ u ∈ Finset.univ.erase v, oneSubPowCoeff (d u) (m u) :=
    Finset.prod_congr rfl fun u hu ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
  have her₂ : ∏ u ∈ Finset.univ.erase v, oneSubPowCoeff (d u) ((m - (Pi.single v 1 : V → ℤ)) u) =
      ∏ u ∈ Finset.univ.erase v, oneSubPowCoeff (d u) (m u) :=
    Finset.prod_congr rfl fun u hu ↦ by
      rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hu), sub_zero]
  rw [her₁, her₂, Function.update_self, Pi.sub_apply, Pi.single_eq_same, oneSubPowCoeff_add_one,
    sub_mul]

/-- Multivariable formal power series $P_d(X) = \prod_{v \in V} (1 - X_v)^{d_v} \in
\mathbb{Z}[\![X_v : v \in V]\!]$ attached to $d : V \to \mathbb{Z}$. -/
def prodOneSubPowMvSeries (d : V → ℤ) : MvPowerSeries V ℤ :=
  fun n ↦ prodOneSubPowCoeff d (fun v ↦ (n v : ℤ))

/-- Definitional unfolding of `TauCeti.prodOneSubPowMvSeries`. -/
theorem prodOneSubPowMvSeries_def (d : V → ℤ) :
    prodOneSubPowMvSeries d = fun n ↦ prodOneSubPowCoeff d (fun v ↦ (n v : ℤ)) := by rfl

/-- Monomial coefficient of $X^n$ in `TauCeti.prodOneSubPowMvSeries`. -/
@[simp, grind =] theorem coeff_prodOneSubPowMvSeries (d : V → ℤ) (n : V →₀ ℕ) :
    MvPowerSeries.coeff n (prodOneSubPowMvSeries d) =
      prodOneSubPowCoeff d (fun v ↦ (n v : ℤ)) := by
  rw [MvPowerSeries.coeff_apply, prodOneSubPowMvSeries_def]

/-- At the zero exponent vector $d = 0$, `TauCeti.prodOneSubPowMvSeries` equals $1$. -/
@[simp, grind =] theorem prodOneSubPowMvSeries_zero : prodOneSubPowMvSeries (0 : V → ℤ) = 1 := by
  classical
  ext n; rw [coeff_prodOneSubPowMvSeries, MvPowerSeries.coeff_one, prodOneSubPowCoeff_def]
  by_cases hn : n = 0
  · subst hn; simp
  · rw [ite_eq_right hn]
    obtain ⟨v, hv⟩ : ∃ v, n v ≠ 0 := by by_contra h; push Not at h; exact hn (Finsupp.ext h)
    refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
    rw [Pi.zero_apply, oneSubPowCoeff_zero_left]; exact ite_eq_right (Nat.cast_ne_zero.mpr hv)

/-- Multiplying `TauCeti.prodOneSubPowMvSeries` by $1 - X_v$ increments $d_v \mapsto d_v + 1$. -/
theorem one_sub_X_mul_prodOneSubPowMvSeries [DecidableEq V] (d : V → ℤ) (v : V) :
    (1 - MvPowerSeries.X v) * prodOneSubPowMvSeries d =
      prodOneSubPowMvSeries (Function.update d v (d v + 1)) := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_prodOneSubPowMvSeries, coeff_prodOneSubPowMvSeries,
    prodOneSubPowCoeff_update_add_one, MvPowerSeries.coeff_mul]
  congr 1
  by_cases hnv : n v = 0
  · rw [prodOneSubPowCoeff_eq_zero_of_neg ⟨v, by simp [hnv]⟩]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [MvPowerSeries.coeff_X]; split_ifs with hp1
    · have hv := congrArg (fun f : V →₀ ℕ ↦ f v) (Finset.mem_antidiagonal.mp hp)
      rw [add_apply, hp1, Finsupp.single_eq_same, hnv] at hv; omega
    · rw [zero_mul]
  · let p₀ : (V →₀ ℕ) × (V →₀ ℕ) := (Finsupp.single v 1, n - Finsupp.single v 1)
    rw [Finset.sum_eq_single p₀]
    · rw [MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul, coeff_prodOneSubPowMvSeries]
      congr 1; ext u; rcases eq_or_ne u v with rfl | huv
      · simp only [p₀, Finsupp.tsub_apply, Finsupp.single_eq_same, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [p₀, huv]
    · intro p hpmem hpne; rw [MvPowerSeries.coeff_X]; split_ifs with hp1
      · exfalso; apply hpne; refine Prod.ext hp1 (Finsupp.ext fun u ↦ ?_)
        have hu := congrArg (fun f : V →₀ ℕ ↦ f u) (Finset.mem_antidiagonal.mp hpmem)
        rw [add_apply, hp1] at hu
        simp only [p₀, Finsupp.tsub_apply, ← hu, Nat.add_sub_cancel_left]
      · rw [zero_mul]
    · intro hp₀; refine (hp₀ (Finset.mem_antidiagonal.mpr (Finsupp.ext fun u ↦ ?_))).elim
      rcases eq_or_ne u v with rfl | huv
      · simp only [p₀, add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]; omega
      · simp [p₀, huv]

/-- Multiplying `TauCeti.prodOneSubPowMvSeries` by $(1 - X_v)^k$ shifts $d_v \mapsto d_v + k$. -/
theorem one_sub_X_pow_mul_prodOneSubPowMvSeries [DecidableEq V] (d : V → ℤ) (v : V) (k : ℕ) :
    (1 - MvPowerSeries.X v) ^ k * prodOneSubPowMvSeries d =
      prodOneSubPowMvSeries (Function.update d v (d v + k)) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, one_sub_X_mul_prodOneSubPowMvSeries, Function.update_idem,
      Function.update_self]; congr 2; push_cast; ring

/-- Multiplying `TauCeti.prodOneSubPowMvSeries` by $\prod_{v \in V} (1 - X_v)^{f_v}$ shifts
$d_v \mapsto d_v + f_v$ at every vertex. -/
theorem prod_one_sub_X_pow_mul_prodOneSubPowMvSeries (f : V → ℕ) (d : V → ℤ) :
    (∏ v : V, (1 - MvPowerSeries.X v) ^ f v) * prodOneSubPowMvSeries d =
      prodOneSubPowMvSeries (fun v ↦ d v + f v) := by
  classical
  suffices ∀ (s : Finset V) (d₀ : V → ℤ),
      (∏ v ∈ s, (1 - MvPowerSeries.X v) ^ f v) * prodOneSubPowMvSeries d₀ =
        prodOneSubPowMvSeries (fun v ↦ if v ∈ s then d₀ v + f v else d₀ v) by
    simpa using this Finset.univ d
  intro s; induction s using Finset.induction_on with
  | empty => intro d₀; simp
  | insert v t hv ih =>
    intro d₀; rw [Finset.prod_insert hv, mul_assoc, ih, one_sub_X_pow_mul_prodOneSubPowMvSeries]
    congr 1; ext u; rcases eq_or_ne u v with rfl | huv <;> simp [*]

end ProdOneSubPow

section GraphZeta

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Coefficient $z_G(m)$ of $X^m$ in $\prod_{v \in V} (1 - X_v)^{\deg_G(v) - 2}$ for a finite
simple graph $G$. -/
def treeZetaCoeff (m : V → ℤ) : ℤ := prodOneSubPowCoeff (fun v ↦ (G.degree v : ℤ) - 2) m

/-- Definitional unfolding of `TauCeti.treeZetaCoeff`. -/
theorem treeZetaCoeff_def (m : V → ℤ) :
    treeZetaCoeff G m = prodOneSubPowCoeff (fun v ↦ (G.degree v : ℤ) - 2) m := by rfl

/-- At $m = 0$, the graph zeta coefficient `TauCeti.treeZetaCoeff` equals $1$. -/
@[simp, grind =] theorem treeZetaCoeff_zero : treeZetaCoeff G 0 = 1 := by
  rw [treeZetaCoeff_def, prodOneSubPowCoeff_zero_right]

/-- Whenever $m_v < 0$ for some $v \in V$, the graph zeta coefficient $z_G(m)$ vanishes. -/
theorem treeZetaCoeff_eq_zero_of_neg {m : V → ℤ} (h : ∃ v : V, m v < 0) :
    treeZetaCoeff G m = 0 := prodOneSubPowCoeff_eq_zero_of_neg h

/-- Multivariable graph zeta series $Z_G(X) = \prod_{v \in V} (1 - X_v)^{\deg_G(v) - 2} \in
\mathbb{Z}[\![X_v : v \in V]\!]$ attached to a finite simple graph $G$. -/
def treeZetaSeries : MvPowerSeries V ℤ := prodOneSubPowMvSeries (fun v ↦ (G.degree v : ℤ) - 2)

/-- Definitional unfolding of `TauCeti.treeZetaSeries`. -/
theorem treeZetaSeries_def :
    treeZetaSeries G = prodOneSubPowMvSeries (fun v ↦ (G.degree v : ℤ) - 2) := by rfl

/-- Monomial coefficient of $X^n$ in `TauCeti.treeZetaSeries`. -/
@[simp, grind =] theorem coeff_treeZetaSeries (n : V →₀ ℕ) :
    MvPowerSeries.coeff n (treeZetaSeries G) = treeZetaCoeff G (fun v ↦ (n v : ℤ)) := by
  rw [treeZetaSeries_def, treeZetaCoeff_def, coeff_prodOneSubPowMvSeries]

/-- Global rational identity $\bigl(\prod_{v \in V} (1 - X_v)^2\bigr) Z_G(X) =
\prod_{v \in V} (1 - X_v)^{\deg_G(v)}$ in $\mathbb{Z}[\![X_v : v \in V]\!]$. -/
theorem prod_one_sub_X_sq_mul_treeZetaSeries :
    (∏ v : V, (1 - MvPowerSeries.X v) ^ 2) * treeZetaSeries G =
      ∏ v : V, (1 - MvPowerSeries.X v) ^ G.degree v := by
  calc (∏ v : V, (1 - MvPowerSeries.X v) ^ 2) * treeZetaSeries G
      = prodOneSubPowMvSeries (fun v : V ↦ ((G.degree v : ℤ) - 2) + (2 : ℕ)) := by
          rw [treeZetaSeries_def, prod_one_sub_X_pow_mul_prodOneSubPowMvSeries (fun _ ↦ 2)]
    _ = prodOneSubPowMvSeries (fun v : V ↦ (0 : V → ℤ) v + G.degree v) := by
          congr 1; ext v; simp
    _ = (∏ v : V, (1 - MvPowerSeries.X v) ^ G.degree v) * prodOneSubPowMvSeries 0 := by
          rw [prod_one_sub_X_pow_mul_prodOneSubPowMvSeries]
    _ = ∏ v : V, (1 - MvPowerSeries.X v) ^ G.degree v := by
          rw [prodOneSubPowMvSeries_zero, mul_one]

end GraphZeta

/-! ### 2. Graph Riemann–Roch increments and Némethi's combinatorial tree identity -/

section GraphIncrements

variable {V : Type*}

/-- Number of edges $e_G(F) = |E(G[F])|$ of the subgraph of $G$ induced on $F \subseteq V$. -/
def inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) : ℕ :=
  (G.induce (F : Set V)).edgeFinset.card

/-- Definitional unfolding of `TauCeti.inducedEdgeCount`. -/
theorem inducedEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    inducedEdgeCount G F = (G.induce (F : Set V)).edgeFinset.card := by rfl

/-- Handshaking identity on $G[F]$: twice `TauCeti.inducedEdgeCount` equals the sum of induced
degrees in $F$. -/
theorem two_mul_inducedEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (F : Finset V) :
    2 * inducedEdgeCount G F = ∑ u ∈ F, (F.filter (G.Adj u)).card := by
  let H := G.induce (F : Set V)
  rw [inducedEdgeCount_def, ← H.sum_degrees_eq_twice_card_edges]
  have hdeg : ∀ u : (F : Set V), H.degree u = (F.filter (G.Adj u.val)).card := fun u ↦ by
    rw [SimpleGraph.degree]
    have hmap : (H.neighborFinset u).map ⟨Subtype.val, Subtype.val_injective⟩ =
        F.filter (G.Adj u.val) := by
      ext w; simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Function.Embedding.coeFn_mk,
        Finset.mem_filter, H, SimpleGraph.induce_adj]
      exact ⟨fun ⟨⟨w', hw'⟩, hadj, heq⟩ ↦ heq ▸ ⟨hw', hadj⟩,
        fun ⟨hw, hadj⟩ ↦ ⟨⟨w, hw⟩, hadj, rfl⟩⟩
    rw [← hmap, Finset.card_map]
  exact (Finset.sum_congr rfl fun u _ ↦ hdeg u).trans
    (Finset.sum_coe_sort F (fun u ↦ (F.filter (G.Adj u)).card))

/-- The empty vertex set induces $0$ edges. -/
@[simp, grind =] theorem inducedEdgeCount_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    inducedEdgeCount G ∅ = 0 := by
  have h := two_mul_inducedEdgeCount G ∅; rw [Finset.sum_empty] at h; omega

/-- Any singleton vertex set induces $0$ edges in a simple graph. -/
@[simp, grind =]
theorem inducedEdgeCount_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    inducedEdgeCount G {v} = 0 := by
  have h := two_mul_inducedEdgeCount G {v}
  rw [Finset.sum_singleton, Finset.filter_singleton, ite_eq_right (G.loopless.irrefl v),
    Finset.card_empty] at h; omega

/-- Inserting $u \notin F$ adds the number of neighbors of $u$ in $F$ to `inducedEdgeCount`. -/
theorem inducedEdgeCount_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u : V} {F : Finset V} (hu : u ∉ F) :
    inducedEdgeCount G (insert u F) = inducedEdgeCount G F + (F.filter (G.Adj u)).card := by
  have h1 := two_mul_inducedEdgeCount G (insert u F); have h2 := two_mul_inducedEdgeCount G F
  rw [Finset.sum_insert hu, Finset.filter_insert, ite_eq_right (G.loopless.irrefl u)] at h1
  have hF : ∑ x ∈ F, ((insert u F).filter (G.Adj x)).card =
      (F.filter (G.Adj u)).card + ∑ x ∈ F, (F.filter (G.Adj x)).card := by
    rw [Finset.sum_congr rfl (g := fun x ↦ (if G.Adj u x then 1 else 0) + (F.filter (G.Adj x)).card)
      (fun x _ ↦ by
        rw [Finset.filter_insert]; by_cases hadj : G.Adj x u
        · rw [ite_eq_left hadj, ite_eq_left hadj.symm,
            Finset.card_insert_of_notMem (fun hm ↦ hu (Finset.mem_filter.mp hm).1)]; omega
        · rw [ite_eq_right hadj, ite_eq_right (fun h ↦ hadj h.symm), zero_add]),
      Finset.sum_add_distrib, Finset.card_filter]
  rw [hF, ← h2] at h1; omega

/-- Graph Riemann–Roch increment $\Phi_G(m, F) = \sum_{v \in F} (m_v + 1) - e_G(F)$ for
$m : V \to \mathbb{Z}$ and finite subset $F \subseteq V$. -/
def graphCubeIncrement (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ) (F : Finset V) : ℤ :=
  (∑ v ∈ F, (m v + 1)) - (inducedEdgeCount G F : ℤ)

/-- Definitional unfolding of `TauCeti.graphCubeIncrement`. -/
theorem graphCubeIncrement_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ)
    (F : Finset V) :
    graphCubeIncrement G m F = (∑ v ∈ F, (m v + 1)) - (inducedEdgeCount G F : ℤ) := by rfl

/-- On the empty vertex set, `TauCeti.graphCubeIncrement` vanishes. -/
@[simp, grind =]
theorem graphCubeIncrement_empty (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ) :
    graphCubeIncrement G m ∅ = 0 := by
  rw [graphCubeIncrement_def, Finset.sum_empty, inducedEdgeCount_empty, Nat.cast_zero, sub_self]

/-- On a singleton $\{v\}$, `TauCeti.graphCubeIncrement` evaluates to $m_v + 1$. -/
@[simp, grind =]
theorem graphCubeIncrement_singleton (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ) (v : V) :
    graphCubeIncrement G m {v} = m v + 1 := by
  rw [graphCubeIncrement_def, Finset.sum_singleton, inducedEdgeCount_singleton, Nat.cast_zero,
    sub_zero]

/-- Vertex-insertion step formula for `TauCeti.graphCubeIncrement` when $u \notin F$. -/
theorem graphCubeIncrement_insert [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V → ℤ) {u : V} {F : Finset V} (hu : u ∉ F) :
    graphCubeIncrement G m (insert u F) =
      graphCubeIncrement G m F + (m u + 1) - ((F.filter (G.Adj u)).card : ℤ) := by
  rw [graphCubeIncrement_def, graphCubeIncrement_def, Finset.sum_insert hu,
    inducedEdgeCount_insert G hu, Nat.cast_add]; ring

/-- Maximum cube weight $\mu_G(m, I) = \max_{F \subseteq I} \Phi_G(m, F)$ on $I \subseteq V$. -/
def graphMaxCubeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ) (I : Finset V) : ℤ :=
  I.powerset.sup' (Finset.powerset_nonempty I) (graphCubeIncrement G m)

/-- Definitional unfolding of `TauCeti.graphMaxCubeWeight`. -/
theorem graphMaxCubeWeight_def (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ)
    (I : Finset V) :
    graphMaxCubeWeight G m I =
      I.powerset.sup' (Finset.powerset_nonempty I) (graphCubeIncrement G m) := by rfl

/-- On the empty direction set, `TauCeti.graphMaxCubeWeight` vanishes. -/
@[simp, grind =]
theorem graphMaxCubeWeight_empty (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ) :
    graphMaxCubeWeight G m ∅ = 0 := by simp [graphMaxCubeWeight_def]

/-- Every $F \subseteq I$ has increment bounded above by `TauCeti.graphMaxCubeWeight` on $I$. -/
theorem le_graphMaxCubeWeight_of_subset (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ)
    {F I : Finset V} (hFI : F ⊆ I) :
    graphCubeIncrement G m F ≤ graphMaxCubeWeight G m I := by
  rw [graphMaxCubeWeight_def]
  exact Finset.le_sup' (f := graphCubeIncrement G m) (Finset.mem_powerset.mpr hFI)

/-- Non-negativity of `TauCeti.graphMaxCubeWeight` on every finite subset $I \subseteq V$. -/
theorem graphMaxCubeWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (m : V → ℤ)
    (I : Finset V) : 0 ≤ graphMaxCubeWeight G m I := by
  simpa using le_graphMaxCubeWeight_of_subset G m (Finset.empty_subset I)

/-- Attainment of `TauCeti.graphMaxCubeWeight` on a subset $F \in \mathcal{P}(I)$. -/
theorem exists_mem_powerset_eq_graphMaxCubeWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : V → ℤ) (I : Finset V) :
    ∃ F ∈ I.powerset, graphMaxCubeWeight G m I = graphCubeIncrement G m F := by
  rw [graphMaxCubeWeight_def]
  exact Finset.exists_mem_eq_sup' (Finset.powerset_nonempty I) (graphCubeIncrement G m)

/-- Universal upper-bound characterization of `TauCeti.graphMaxCubeWeight`. -/
theorem graphMaxCubeWeight_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] {m : V → ℤ}
    {I : Finset V} {c : ℤ} :
    graphMaxCubeWeight G m I ≤ c ↔ ∀ F ⊆ I, graphCubeIncrement G m F ≤ c := by
  rw [graphMaxCubeWeight_def, Finset.sup'_le_iff]; simp only [Finset.mem_powerset]

/-- If inserting $u$ never increases $\Phi$ on subsets of $I'$, then the supremum of $\Phi$ over
$\mathcal{P}(\{u\} \cup I')$ equals its supremum over $\mathcal{P}(I')$. -/
theorem sup'_powerset_insert_eq_of_insert_le {α : Type*} [SemilatticeSup α] [DecidableEq V]
    {Φ : Finset V → α} {u : V} {I' : Finset V} (hle : ∀ F, F ⊆ I' → Φ (insert u F) ≤ Φ F) :
    (insert u I').powerset.sup' (Finset.powerset_nonempty _) Φ =
      I'.powerset.sup' (Finset.powerset_nonempty I') Φ := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun F hF ↦ ?_
    have hsub := Finset.mem_powerset.mp hF
    by_cases huF : u ∈ F
    · have hF' : F.erase u ⊆ I' := fun x hx ↦ Finset.mem_of_mem_insert_of_ne
        (hsub (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      rw [← Finset.insert_erase huF]
      exact (hle (F.erase u) hF').trans (Finset.le_sup' (f := Φ) (Finset.mem_powerset.mpr hF'))
    · exact Finset.le_sup' (f := Φ) (Finset.mem_powerset.mpr fun x hx ↦
        Finset.mem_of_mem_insert_of_ne (hsub hx) (fun h ↦ huF (h ▸ hx)))
  · exact Finset.sup'_le _ _ fun F hF ↦ Finset.le_sup' (f := Φ)
      (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hF).trans (Finset.subset_insert u I')))

/-- Powerset step-cancellation lemma: if inserting $u \in S$ never increases $\Phi$ on subsets of
$S \setminus \{u\}$, then $\sum_{I \subseteq S} (-1)^{|I|} \max_{F \subseteq I} \Phi(F) = 0$. -/
theorem sum_powerset_sup'_eq_zero_of_insert_le {R : Type*} [CommRing R] [SemilatticeSup R]
    [DecidableEq V] {Φ : Finset V → R} {S : Finset V} {u : V} (huS : u ∈ S)
    (hle : ∀ F, F ⊆ S.erase u → Φ (insert u F) ≤ Φ F) :
    ∑ I ∈ S.powerset, (-1 : R) ^ I.card * I.powerset.sup' (Finset.powerset_nonempty I) Φ = 0 := by
  rw [← Finset.insert_erase huS, Finset.sum_powerset_insert (Finset.notMem_erase u S),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I' hI' ↦ ?_
  have hsub := Finset.mem_powerset.mp hI'
  rw [Finset.card_insert_of_notMem (fun hm ↦ (Finset.notMem_erase u S) (hsub hm)),
    sup'_powerset_insert_eq_of_insert_le (fun F hF ↦ hle F (hF.trans hsub)), pow_succ]; ring

private lemma map_preimage_subtype_of_notMem {v₀ : V} {F : Finset V} (hv : v₀ ∉ F) :
    (F.preimage (Subtype.val : {u : V // u ≠ v₀} → V) Subtype.val_injective.injOn).map
      ⟨Subtype.val, Subtype.val_injective⟩ = F := by
  ext x; simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hx ↦ ⟨⟨x, fun h ↦ hv (h ▸ hx)⟩, hx, rfl⟩⟩

private lemma treeZetaCoeff_compl_leaf [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ w₀ : V} (hdeg : G.degree v₀ = 1) (hadj : G.Adj v₀ w₀)
    (huniq : ∀ y, G.Adj v₀ y → y = w₀) {m : V → ℤ} (hm0 : 0 ≤ m v₀) :
    treeZetaCoeff G m =
      treeZetaCoeff (G.comap (Subtype.val : {u : V // u ≠ v₀} → V)) (fun u ↦ m u.val) -
        treeZetaCoeff (G.comap (Subtype.val : {u : V // u ≠ v₀} → V))
          ((fun u ↦ m u.val) - (Pi.single ⟨w₀, hadj.ne.symm⟩ 1 : {u : V // u ≠ v₀} → ℤ)) := by
  let W := {u : V // u ≠ v₀}; set G' : SimpleGraph W := G.comap Subtype.val
  let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩; set w₀' : W := ⟨w₀, hadj.ne.symm⟩
  have hdeg_G' : ∀ u : W, (G.degree u.val : ℤ) - 2 =
      Function.update (fun x : W ↦ (G'.degree x : ℤ) - 2) w₀' (((G'.degree w₀' : ℤ) - 2) + 1) u :=
    fun u ↦ by
      have hmap_sub : (G'.neighborFinset u).map emb = (G.neighborFinset u.val).erase v₀ := by
        ext x; simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, Finset.mem_erase,
          G', SimpleGraph.comap_adj, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨⟨y, hy⟩, hadjy, heq⟩ ↦ heq ▸ ⟨hy, hadjy⟩,
          fun ⟨hxne, hadjx⟩ ↦ ⟨⟨x, hxne⟩, hadjx, rfl⟩⟩
      have hcard_er : ((G.neighborFinset u.val).erase v₀).card = G'.degree u := by
        rw [← hmap_sub, Finset.card_map]; rfl
      by_cases huw : u = w₀'
      · subst huw
        have hadd := Finset.card_erase_add_one ((G.mem_neighborFinset w₀'.val v₀).mpr hadj.symm)
        rw [hcard_er] at hadd
        rw [SimpleGraph.degree, ← hadd, Function.update_self]; push_cast; ring
      · have hv₀_not : v₀ ∉ G.neighborFinset u.val := fun hm ↦
          huw (Subtype.ext (huniq u.val ((G.mem_neighborFinset u.val v₀).mp hm).symm))
        rw [Finset.erase_eq_of_notMem hv₀_not] at hcard_er
        rw [SimpleGraph.degree, hcard_er, Function.update_of_ne huw]
  rw [treeZetaCoeff_def, prodOneSubPowCoeff_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  have hv₀_coeff : oneSubPowCoeff ((G.degree v₀ : ℤ) - 2) (m v₀) = 1 := by
    have hd1 : (G.degree v₀ : ℤ) - 2 = -1 := by rw [hdeg]; norm_num
    rw [hd1, oneSubPowCoeff_neg_one, ite_eq_left hm0]
  have huniv_er : Finset.univ.erase v₀ = (Finset.univ : Finset W).map emb := by
    rw [← map_preimage_subtype_of_notMem (Finset.notMem_erase v₀ Finset.univ)]
    congr 1; ext u; simp [u.property]
  rw [hv₀_coeff, one_mul, huniv_er, Finset.prod_map]
  have hprod_eq : (∏ x : W, oneSubPowCoeff ((G.degree (emb x) : ℤ) - 2) (m (emb x))) =
      prodOneSubPowCoeff (Function.update (fun x : W ↦ (G'.degree x : ℤ) - 2)
        w₀' (((G'.degree w₀' : ℤ) - 2) + 1)) (fun u ↦ m u.val) := by
    rw [prodOneSubPowCoeff_def]
    exact Finset.prod_congr rfl fun u _ ↦ by simp only [emb, Function.Embedding.coeFn_mk, hdeg_G' u]
  rw [hprod_eq, prodOneSubPowCoeff_update_add_one, treeZetaCoeff_def, treeZetaCoeff_def]

private lemma graphCubeIncrement_map_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (m : V → ℤ) (F' : Finset {u : V // u ≠ v₀}) :
    graphCubeIncrement G m (F'.map ⟨Subtype.val, Subtype.val_injective⟩) =
      graphCubeIncrement (G.comap (Subtype.val : {u : V // u ≠ v₀} → V)) (fun u ↦ m u.val) F' := by
  let emb : {u : V // u ≠ v₀} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set G' : SimpleGraph {u : V // u ≠ v₀} := G.comap Subtype.val
  have hedg : inducedEdgeCount G (F'.map emb) = inducedEdgeCount G' F' := by
    have h1 := two_mul_inducedEdgeCount G (F'.map emb); have h2 := two_mul_inducedEdgeCount G' F'
    rw [Finset.sum_map, Finset.sum_congr rfl (g := fun u ↦ (F'.filter (G'.Adj u)).card)
      (fun u _ ↦ by
        have hm : (F'.filter (G'.Adj u)).map emb = (F'.map emb).filter (G.Adj (emb u)) := by
          ext x; simp [G', emb]
        rw [← hm, Finset.card_map])] at h1; omega
  rw [graphCubeIncrement_def, graphCubeIncrement_def, hedg, Finset.sum_map]; rfl

private lemma graphCubeIncrement_insert_compl_leaf [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ w₀ : V} (hadj : G.Adj v₀ w₀)
    (huniq : ∀ y, G.Adj v₀ y → y = w₀) (m : V → ℤ) (F' : Finset {u : V // u ≠ v₀}) :
    graphCubeIncrement G m (insert v₀ (F'.map ⟨Subtype.val, Subtype.val_injective⟩)) =
      graphCubeIncrement (G.comap (Subtype.val : {u : V // u ≠ v₀} → V))
        ((fun u ↦ m u.val) - (Pi.single ⟨w₀, hadj.ne.symm⟩ 1 : {u : V // u ≠ v₀} → ℤ)) F' +
        (m v₀ + 1) := by
  let W := {u : V // u ≠ v₀}; let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set w₀' : W := ⟨w₀, hadj.ne.symm⟩; set m' : W → ℤ := fun u ↦ m u.val
  have hv₀_not : v₀ ∉ F'.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
    rintro ⟨⟨u, hu⟩, _, heq⟩; exact hu heq
  rw [graphCubeIncrement_insert G m hv₀_not, graphCubeIncrement_map_compl G v₀ m F']
  by_cases hw_mem : w₀' ∈ F'
  · have hfilt : (F'.map emb).filter (G.Adj v₀) = {w₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_map, emb, Function.Embedding.coeFn_mk,
        Finset.mem_singleton]
      exact ⟨fun ⟨_, hadjx⟩ ↦ huniq x hadjx, fun hxeq ↦ hxeq ▸ ⟨⟨w₀', hw_mem, rfl⟩, hadj⟩⟩
    have hsum_sub : ∑ u ∈ F', ((m' - (Pi.single w₀' 1 : W → ℤ)) u + 1) =
        (∑ u ∈ F', (m' u + 1)) - 1 := by
      rw [← Finset.add_sum_erase _ _ hw_mem, ← Finset.add_sum_erase _ (fun u ↦ m' u + 1) hw_mem]
      have her : ∑ u ∈ F'.erase w₀', ((m' - (Pi.single w₀' 1 : W → ℤ)) u + 1) =
          ∑ u ∈ F'.erase w₀', (m' u + 1) := Finset.sum_congr rfl fun u hu ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hu), sub_zero]
      rw [her, Pi.sub_apply, Pi.single_eq_same]; ring
    rw [hfilt, Finset.card_singleton, graphCubeIncrement_def, graphCubeIncrement_def, hsum_sub]
    push_cast; ring
  · have hfilt : (F'.map emb).filter (G.Adj v₀) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxmap, hadjx⟩
      rcases Finset.mem_map.mp hxmap with ⟨u, huF', rfl⟩
      exact hw_mem ((Subtype.ext (huniq u.val hadjx) : u = w₀') ▸ huF')
    have hsum_sub : ∑ u ∈ F', ((m' - (Pi.single w₀' 1 : W → ℤ)) u + 1) = ∑ u ∈ F', (m' u + 1) :=
      Finset.sum_congr rfl fun u hu ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (by rintro rfl; exact hw_mem hu), sub_zero]
    rw [hfilt, Finset.card_empty, graphCubeIncrement_def, graphCubeIncrement_def, hsum_sub]
    push_cast; ring

private lemma graphMaxCubeWeight_map_compl (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V)
    (m : V → ℤ) (I' : Finset {u : V // u ≠ v₀}) :
    graphMaxCubeWeight G m (I'.map ⟨Subtype.val, Subtype.val_injective⟩) =
      graphMaxCubeWeight (G.comap (Subtype.val : {u : V // u ≠ v₀} → V)) (fun u ↦ m u.val) I' := by
  let emb : {u : V // u ≠ v₀} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  apply le_antisymm
  · rw [graphMaxCubeWeight_le_iff]; intro F hsub
    have hv₀F : v₀ ∉ F := fun hm ↦ by
      rcases Finset.mem_map.mp (hsub hm) with ⟨⟨u, hu⟩, _, heq⟩; exact hu heq
    rw [← map_preimage_subtype_of_notMem hv₀F, graphCubeIncrement_map_compl]
    exact le_graphMaxCubeWeight_of_subset _ _ fun u hu ↦ by
      rcases Finset.mem_map.mp (hsub (Finset.mem_preimage.mp hu)) with ⟨w, hw, hweq⟩
      exact emb.injective hweq ▸ hw
  · rw [graphMaxCubeWeight_le_iff]; intro F' hF'; rw [← graphCubeIncrement_map_compl G v₀ m F']
    exact le_graphMaxCubeWeight_of_subset G m (Finset.map_subset_map.mpr hF')

private lemma graphMaxCubeWeight_insert_compl_leaf [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v₀ w₀ : V} (hadj : G.Adj v₀ w₀)
    (huniq : ∀ y, G.Adj v₀ y → y = w₀) {m : V → ℤ} (hm0 : 0 ≤ m v₀)
    (I' : Finset {u : V // u ≠ v₀}) :
    graphMaxCubeWeight G m (insert v₀ (I'.map ⟨Subtype.val, Subtype.val_injective⟩)) =
      graphMaxCubeWeight (G.comap (Subtype.val : {u : V // u ≠ v₀} → V))
        ((fun u ↦ m u.val) - (Pi.single ⟨w₀, hadj.ne.symm⟩ 1 : {u : V // u ≠ v₀} → ℤ)) I' +
        (m v₀ + 1) := by
  let W := {u : V // u ≠ v₀}
  set emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩ with hemb
  set m'' : W → ℤ := (fun u ↦ m u.val) - (Pi.single ⟨w₀, hadj.ne.symm⟩ 1 : W → ℤ) with hm''_def
  have hsub_pre : ∀ {E : Finset V}, E ⊆ I'.map emb →
      E.preimage Subtype.val Subtype.val_injective.injOn ⊆ I' := fun hE u hu ↦ by
    rcases Finset.mem_map.mp (hE (Finset.mem_preimage.mp hu)) with ⟨w, hw, hweq⟩
    exact emb.injective hweq ▸ hw
  apply le_antisymm
  · rw [graphMaxCubeWeight_le_iff]; intro F hsub
    by_cases hv₀F : v₀ ∈ F
    · have her_sub : F.erase v₀ ⊆ I'.map emb := fun x hx ↦ Finset.mem_of_mem_insert_of_ne
        (hsub (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      let F' : Finset W := (F.erase v₀).preimage Subtype.val Subtype.val_injective.injOn
      have hF_eq : F = insert v₀ (F'.map emb) := by
        rw [hemb, map_preimage_subtype_of_notMem (Finset.notMem_erase v₀ F),
          Finset.insert_erase hv₀F]
      have hinc := graphCubeIncrement_insert_compl_leaf hadj huniq m F'
      rw [← hemb, ← hm''_def] at hinc
      have hle : graphCubeIncrement (G.comap Subtype.val) m'' F' ≤
          graphMaxCubeWeight (G.comap Subtype.val) m'' I' :=
        le_graphMaxCubeWeight_of_subset _ _ (hsub_pre her_sub)
      rw [hF_eq, hinc]; omega
    · have hF_sub : F ⊆ I'.map emb := fun x hx ↦
        Finset.mem_of_mem_insert_of_ne (hsub hx) (fun h ↦ hv₀F (h ▸ hx))
      let F' : Finset W := F.preimage Subtype.val Subtype.val_injective.injOn
      have hF_eq : F = F'.map emb := by rw [hemb]; exact (map_preimage_subtype_of_notMem hv₀F).symm
      have hexp := graphCubeIncrement_insert_compl_leaf hadj huniq m F'
      rw [graphCubeIncrement_insert G m (hF_eq ▸ hv₀F), graphCubeIncrement_map_compl G v₀ m F',
        ← hemb, ← hm''_def] at hexp
      have hcard_le : ((F'.map emb).filter (G.Adj v₀)).card ≤ 1 := Finset.card_le_one.mpr
        fun x hx y hy ↦ (huniq x (Finset.mem_filter.mp hx).2).trans
          (huniq y (Finset.mem_filter.mp hy).2).symm
      rw [hF_eq, hemb, graphCubeIncrement_map_compl G v₀ m F']
      have hle : graphCubeIncrement (G.comap Subtype.val) m'' F' ≤
          graphMaxCubeWeight (G.comap Subtype.val) m'' I' :=
        le_graphMaxCubeWeight_of_subset _ _ (hsub_pre hF_sub)
      omega
  · obtain ⟨F₀, hF₀, hmax₀⟩ :=
      exists_mem_powerset_eq_graphMaxCubeWeight (G.comap Subtype.val) m'' I'
    have hinc := graphCubeIncrement_insert_compl_leaf hadj huniq m F₀
    rw [← hemb, ← hm''_def] at hinc; rw [hmax₀, ← hinc]
    exact le_graphMaxCubeWeight_of_subset G m
      (Finset.insert_subset_insert v₀ (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hF₀)))

private lemma treeZetaCoeff_eq_alternating_of_card_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hcard1 : Fintype.card V = 1)
    (m : V → ℤ) :
    treeZetaCoeff G m = ∑ I : Finset V, (-1 : ℤ) ^ (I.card + 1) * graphMaxCubeWeight G m I := by
  classical
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
  let v₀ : V := hG.connected.nonempty.some
  have huniv : (Finset.univ : Finset V) = insert v₀ (∅ : Finset V) := by
    ext u; simp [Subsingleton.elim u v₀]
  have hdeg0 : G.degree v₀ = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    fun u hu ↦ G.loopless.irrefl v₀ ((G.mem_neighborFinset v₀ v₀).mp (Subsingleton.elim u v₀ ▸ hu)))
  have hlhs : treeZetaCoeff G m = max 0 (m v₀ + 1) := by
    rw [treeZetaCoeff_def, prodOneSubPowCoeff_def, huniv,
      Finset.prod_insert (Finset.notMem_empty v₀), Finset.prod_empty, mul_one, hdeg0]
    exact oneSubPowCoeff_neg_two (m v₀)
  have hmax_sing : graphMaxCubeWeight G m {v₀} = max 0 (m v₀ + 1) := by
    apply le_antisymm
    · rw [graphMaxCubeWeight_le_iff]; intro J hJ
      rcases Finset.subset_singleton_iff.mp hJ with rfl | rfl
      · rw [graphCubeIncrement_empty]; exact le_max_left 0 (m v₀ + 1)
      · rw [graphCubeIncrement_singleton]; exact le_max_right 0 (m v₀ + 1)
    · refine max_le (graphMaxCubeWeight_nonneg G m {v₀}) ?_
      rw [← graphCubeIncrement_singleton G m v₀]
      exact le_graphMaxCubeWeight_of_subset G m Finset.Subset.rfl
  rw [hlhs, ← Finset.powerset_univ, huniv, Finset.sum_powerset_insert (Finset.notMem_empty v₀)]
  simp [graphMaxCubeWeight_empty, hmax_sing]

/-- Némethi's alternating cubical-weight identity for finite trees: for every finite tree $G$ on $V$
and every $m : V \to \mathbb{Z}$,
$z_G(m) = \sum_{I \subseteq V} (-1)^{|I| + 1} \max_{F \subseteq I} \Phi_G(m, F)$. -/
theorem treeZetaCoeff_eq_alternating_graphMaxCubeWeight [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (m : V → ℤ) :
    treeZetaCoeff G m = ∑ I : Finset V, (-1 : ℤ) ^ (I.card + 1) * graphMaxCubeWeight G m I := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card V = n := ⟨Fintype.card V, rfl⟩
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    classical
    have hpos : 0 < Fintype.card V := @Fintype.card_pos V _ hG.connected.nonempty
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt (hn ▸ hpos)) with hgt1 | hn1
    · by_cases hneg : ∃ u : V, m u < 0
      · rw [treeZetaCoeff_eq_zero_of_neg G hneg]; rcases hneg with ⟨u, hmu⟩
        have hzero : ∑ I ∈ (Finset.univ : Finset V).powerset,
            (-1 : ℤ) ^ I.card * graphMaxCubeWeight G m I = 0 := by
          simp_rw [graphMaxCubeWeight_def]
          exact sum_powerset_sup'_eq_zero_of_insert_le (S := Finset.univ)
            (Φ := graphCubeIncrement G m) (Finset.mem_univ u) fun F hF ↦ by
              rw [graphCubeIncrement_insert G m (fun hm ↦ (Finset.notMem_erase u _) (hF hm))]; omega
        have hneg_sum : ∑ I : Finset V, (-1 : ℤ) ^ (I.card + 1) * graphMaxCubeWeight G m I =
            - ∑ I ∈ (Finset.univ : Finset V).powerset,
              (-1 : ℤ) ^ I.card * graphMaxCubeWeight G m I := by
          rw [← Finset.powerset_univ, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun I _ ↦ by rw [pow_succ]; ring
        rw [hneg_sum, hzero, neg_zero]
      · push Not at hneg
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (hn ▸ hgt1)
        obtain ⟨v₀, hdeg⟩ := hG.exists_vert_degree_one_of_nontrivial
        obtain ⟨w₀, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
        let W := {u : V // u ≠ v₀}; let G' : SimpleGraph W := G.comap Subtype.val
        have hG' : G'.IsTree := ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hdeg,
          hG.isAcyclic.induce ({v₀}ᶜ : Set V)⟩
        let emb : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        let w₀' : W := ⟨w₀, hadj.ne.symm⟩; let m' : W → ℤ := fun u ↦ m u.val
        have hcard_lt : Fintype.card W < n := hn ▸ Fintype.card_subtype_lt (x := v₀) (by simp)
        have hv₀_not_univ : v₀ ∉ (Finset.univ : Finset W).map emb := by
          simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
          rintro ⟨⟨u, hu⟩, _, heq⟩; exact hu heq
        have hpow_map : ((Finset.univ : Finset W).map emb).powerset =
            (Finset.univ : Finset (Finset W)).map (Finset.mapEmbedding emb).toEmbedding := by
          ext I; simp only [Finset.mem_powerset, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨fun hsub ↦ ⟨I.preimage Subtype.val Subtype.val_injective.injOn,
              map_preimage_subtype_of_notMem (fun hm ↦ hv₀_not_univ (hsub hm))⟩,
            fun ⟨I', hI'⟩ ↦ hI' ▸ Finset.map_subset_map.mpr (Finset.subset_univ I')⟩
        have huniv_V : (Finset.univ : Finset (Finset V)) =
            (insert v₀ ((Finset.univ : Finset W).map emb)).powerset := by
          ext I; simp only [Finset.mem_univ, Finset.mem_powerset, true_iff]; intro x _
          by_cases hxv : x = v₀
          · subst hxv; exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨x, hxv⟩, Finset.mem_univ _, rfl⟩)
        have hconst : ∑ I' : Finset W, (-1 : ℤ) ^ I'.card * (m v₀ + 1) = 0 := by
          rw [← Finset.powerset_univ, ← Finset.sum_mul,
            Finset.sum_powerset_neg_one_pow_card_of_nonempty
              (Finset.univ_nonempty_iff.mpr hG'.connected.nonempty), zero_mul]
        rw [treeZetaCoeff_compl_leaf hdeg hadj huniq (hneg v₀),
          ih (Fintype.card W) hcard_lt hG' m' rfl,
          ih (Fintype.card W) hcard_lt hG' (m' - (Pi.single w₀' 1 : W → ℤ)) rfl,
          huniv_V, Finset.sum_powerset_insert hv₀_not_univ, hpow_map, Finset.sum_map,
          Finset.sum_map]
        let mapEmb := (Finset.mapEmbedding emb).toEmbedding
        have h1 : ∑ I' : Finset W, (-1 : ℤ) ^ ((mapEmb I').card + 1) *
            graphMaxCubeWeight G m (mapEmb I') =
            ∑ I' : Finset W, (-1 : ℤ) ^ (I'.card + 1) * graphMaxCubeWeight G' m' I' :=
          Finset.sum_congr rfl fun I' _ ↦ by
            simp only [mapEmb, emb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
              Finset.card_map]; rw [graphMaxCubeWeight_map_compl]
        have h2 : ∑ I' : Finset W, (-1 : ℤ) ^ ((insert v₀ (mapEmb I')).card + 1) *
            graphMaxCubeWeight G m (insert v₀ (mapEmb I')) =
            - ∑ I' : Finset W, (-1 : ℤ) ^ (I'.card + 1) *
              graphMaxCubeWeight G' (m' - (Pi.single w₀' 1 : W → ℤ)) I' := by
          rw [← add_zero (- ∑ I' : Finset W, _), ← hconst, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun I' _ ↦ ?_
          simp only [mapEmb, emb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply]
          have hv₀_not : v₀ ∉ I'.map ⟨Subtype.val, Subtype.val_injective⟩ := fun hm ↦
            hv₀_not_univ (Finset.map_subset_map.mpr (Finset.subset_univ I') hm)
          rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_map,
            graphMaxCubeWeight_insert_compl_leaf hadj huniq (hneg v₀) I', pow_succ, pow_succ]; ring
        rw [h1, h2, sub_eq_add_neg]
    · exact treeZetaCoeff_eq_alternating_of_card_one hG (hn.trans hn1.symm) m

end GraphIncrements

/-! ### 3. Plumbing matrices, adjunction covectors, and `PlumbingGraph` bridges -/

section PlumbingMatrices

variable {V : Type*}

/-- Predicate asserting that $M \in \mathbb{Z}^{V \times V}$ is a plumbing intersection matrix on
$G$: adjacent vertices have entry $1$ and distinct non-adjacent vertices have entry $0$. -/
def IsPlumbingMatrix (G : SimpleGraph V) (M : Matrix V V ℤ) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → M u v = 1) ∧ (∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → M u v = 0)

/-- Definitional characterization of `TauCeti.IsPlumbingMatrix`. -/
@[grind =] theorem isPlumbingMatrix_iff (G : SimpleGraph V) (M : Matrix V V ℤ) :
    IsPlumbingMatrix G M ↔
      (∀ u v : V, G.Adj u v → M u v = 1) ∧ (∀ u v : V, u ≠ v → ¬ G.Adj u v → M u v = 0) :=
  Iff.rfl

/-- Entry of a plumbing intersection matrix at adjacent vertices $u, v$ equals $1$. -/
theorem IsPlumbingMatrix.apply_of_adj {G : SimpleGraph V} {M : Matrix V V ℤ}
    (hM : IsPlumbingMatrix G M) {u v : V} (hadj : G.Adj u v) : M u v = 1 := hM.1 hadj

/-- Entry of a plumbing intersection matrix at distinct non-adjacent vertices $u, v$ equals $0$. -/
theorem IsPlumbingMatrix.apply_of_not_adj {G : SimpleGraph V} {M : Matrix V V ℤ}
    (hM : IsPlumbingMatrix G M) {u v : V} (huv : u ≠ v) (hnadj : ¬ G.Adj u v) : M u v = 0 :=
  hM.2 huv hnadj

/-- Every plumbing intersection matrix on a simple graph $G$ is symmetric. -/
theorem IsPlumbingMatrix.isSymm {G : SimpleGraph V} {M : Matrix V V ℤ}
    (hM : IsPlumbingMatrix G M) : M.IsSymm :=
  Matrix.IsSymm.ext fun u v ↦ by
    by_cases huv : u = v
    · subst huv; rfl
    · by_cases hadj : G.Adj v u
      · rw [hM.apply_of_adj hadj, hM.apply_of_adj hadj.symm]
      · rw [hM.apply_of_not_adj (Ne.symm huv) hadj,
          hM.apply_of_not_adj huv (fun h ↦ hadj h.symm)]

/-- Every off-diagonal entry of a plumbing intersection matrix is non-negative. -/
theorem IsPlumbingMatrix.offDiag_nonneg {G : SimpleGraph V} {M : Matrix V V ℤ}
    (hM : IsPlumbingMatrix G M) {u v : V} (huv : u ≠ v) : 0 ≤ M u v := by
  by_cases hadj : G.Adj u v
  · rw [hM.apply_of_adj hadj]; norm_num
  · rw [hM.apply_of_not_adj huv hadj]

/-- Canonical plumbing intersection matrix on $G$ with diagonal framing $b : V \to \mathbb{Z}$,
entry $1$ on adjacent pairs, and $0$ on distinct non-adjacent pairs. -/
def plumbingMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun u v ↦ if u = v then b u else if G.Adj u v then 1 else 0

/-- Definitional unfolding of `TauCeti.plumbingMatrix`. -/
theorem plumbingMatrix_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → ℤ) :
    plumbingMatrix G b =
      Matrix.of fun u v ↦ if u = v then b u else if G.Adj u v then 1 else 0 := by rfl

/-- Entry formula for `TauCeti.plumbingMatrix` at $(u, v)$. -/
theorem plumbingMatrix_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℤ) (u v : V) :
    plumbingMatrix G b u v = if u = v then b u else if G.Adj u v then 1 else 0 := by
  rw [plumbingMatrix_def, Matrix.of_apply]

/-- Diagonal entry of `TauCeti.plumbingMatrix` at $u$ equals the framing weight $b_u$. -/
@[simp, grind =]
theorem plumbingMatrix_diag [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℤ) (u : V) : plumbingMatrix G b u u = b u := by
  rw [plumbingMatrix_apply, ite_eq_left rfl]

/-- Off the diagonal ($u \neq v$), `TauCeti.plumbingMatrix` is the adjacency indicator of $G$. -/
theorem plumbingMatrix_apply_of_ne [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V → ℤ) {u v : V} (huv : u ≠ v) :
    plumbingMatrix G b u v = if G.Adj u v then 1 else 0 := by
  rw [plumbingMatrix_apply, ite_eq_right huv]

/-- Every matrix constructed by `TauCeti.plumbingMatrix` satisfies `TauCeti.IsPlumbingMatrix`. -/
theorem isPlumbingMatrix_plumbingMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℤ) : IsPlumbingMatrix G (plumbingMatrix G b) :=
  ⟨fun _ _ hadj ↦ by rw [plumbingMatrix_apply_of_ne G b hadj.ne, ite_eq_left hadj],
    fun _ _ huv hnot ↦ by rw [plumbingMatrix_apply_of_ne G b huv, ite_eq_right hnot]⟩

/-- For any `TauCeti.PlumbingGraph`, `TauCeti.plumbingMatrix` of its underlying graph and framing
vector coincides with `TauCeti.PlumbingGraph.intersectionMatrix`. -/
@[simp]
theorem PlumbingGraph.plumbingMatrix_eq_intersectionMatrix [DecidableEq V] (P : PlumbingGraph V) :
    plumbingMatrix P.toSimpleGraph P.weight = P.intersectionMatrix := by
  ext u v; by_cases huv : u = v
  · subst huv; rw [plumbingMatrix_diag, P.intersectionMatrix_diag]
  · rw [plumbingMatrix_apply_of_ne _ _ huv, P.intersectionMatrix_apply_of_ne huv]

/-- The intersection matrix of any `TauCeti.PlumbingGraph` satisfies `TauCeti.IsPlumbingMatrix`. -/
theorem PlumbingGraph.isPlumbingMatrix_intersectionMatrix [DecidableEq V] (P : PlumbingGraph V) :
    IsPlumbingMatrix P.toSimpleGraph P.intersectionMatrix := by
  rw [← P.plumbingMatrix_eq_intersectionMatrix]
  exact isPlumbingMatrix_plumbingMatrix P.toSimpleGraph P.weight

/-- Adjunction characteristic covector $k(M, m)_u = -M_{u, u} - 2 - 2 m_u$ encoding
$m : V \to \mathbb{Z}$ relative to the diagonal of $M \in \mathbb{Z}^{V \times V}$. -/
def adjunctionCovector (M : Matrix V V ℤ) (m : V → ℤ) : V → ℤ :=
  fun u ↦ -M u u - 2 - 2 * m u

/-- Definitional unfolding of `TauCeti.adjunctionCovector`. -/
theorem adjunctionCovector_def (M : Matrix V V ℤ) (m : V → ℤ) :
    adjunctionCovector M m = fun u ↦ -M u u - 2 - 2 * m u := by rfl

/-- Coordinate formula for `TauCeti.adjunctionCovector` at vertex $u \in V$. -/
@[simp, grind =] theorem adjunctionCovector_apply (M : Matrix V V ℤ) (m : V → ℤ) (u : V) :
    adjunctionCovector M m u = -M u u - 2 - 2 * m u := by rw [adjunctionCovector_def]

/-- Lattice-translation covariance of `TauCeti.adjunctionCovector` under adding $2 M x$. -/
theorem adjunctionCovector_add_two_smul_mulVec [Fintype V] (M : Matrix V V ℤ) (m x : V → ℤ) :
    adjunctionCovector M m + (2 : ℤ) • M.mulVec x = adjunctionCovector M (m - M.mulVec x) := by
  ext u
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, adjunctionCovector_apply]
  ring

/-- Characteristic parity: $M_{u, u} + k(M, m)_u$ is even at every vertex $u \in V$. -/
theorem even_diag_add_adjunctionCovector (M : Matrix V V ℤ) (m : V → ℤ) (u : V) :
    Even (M u u + adjunctionCovector M m u) :=
  ⟨-(m u + 1), by rw [adjunctionCovector_apply]; ring⟩

/-- At $m = 0$, `TauCeti.adjunctionCovector` of `P.intersectionMatrix` equals
`TauCeti.PlumbingGraph.canonicalCharacteristic`. -/
@[simp] theorem PlumbingGraph.adjunctionCovector_zero [DecidableEq V] (P : PlumbingGraph V) :
    adjunctionCovector P.intersectionMatrix 0 = P.canonicalCharacteristic := by
  ext u
  rw [adjunctionCovector_apply, Pi.zero_apply, P.intersectionMatrix_diag,
    P.canonicalCharacteristic_apply]; ring

/-- For every `TauCeti.PlumbingGraph` and $m : V \to \mathbb{Z}$, `TauCeti.adjunctionCovector` on
`P.intersectionMatrix` satisfies `TauCeti.PlumbingGraph.IsCharacteristicVector`. -/
theorem PlumbingGraph.isCharacteristicVector_adjunctionCovector [DecidableEq V]
    (P : PlumbingGraph V) (m : V → ℤ) :
    P.IsCharacteristicVector (adjunctionCovector P.intersectionMatrix m) := by
  rw [P.isCharacteristicVector_iff]; intro u
  rw [adjunctionCovector_apply, P.intersectionMatrix_diag]
  exact Int.modEq_iff_dvd.mpr ⟨P.weight u + m u + 1, by ring⟩

end PlumbingMatrices

/-! ### 4. Two-vertex tree and plumbing matrix witnesses on `Fin 2` -/

section FinTwoWitnesses

/-- The complete graph $K_2$ (`⊤`) on `Fin 2` is a tree. -/
theorem isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨⟨fun u v ↦ if h : u = v then h ▸ SimpleGraph.Reachable.refl u
    else SimpleGraph.Adj.reachable h⟩, fun _ p hp ↦ ?_⟩
  have h3 := hp.three_le_length
  have hle : p.support.tail.length ≤ Fintype.card (Fin 2) := hp.support_nodup.length_le_card
  have hlen : p.support.tail.length = p.length := by simp
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  omega

/-- Non-vacuity witness: there exist a $2$-vertex tree on `Fin 2` and a plumbing matrix on it. -/
theorem exists_isPlumbingMatrix_fin_two :
    ∃ (G : SimpleGraph (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℤ),
      G.IsTree ∧ IsPlumbingMatrix G M :=
  ⟨⊤, plumbingMatrix ⊤ (fun _ ↦ -2), isTree_top_fin_two,
    isPlumbingMatrix_plumbingMatrix ⊤ (fun _ ↦ -2)⟩

/-- Non-tautology witness: there exist a $2$-vertex tree on `Fin 2` and an integer matrix failing
`TauCeti.IsPlumbingMatrix`. -/
theorem exists_not_isPlumbingMatrix_fin_two :
    ∃ (G : SimpleGraph (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℤ),
      G.IsTree ∧ ¬ IsPlumbingMatrix G M := by
  refine ⟨⊤, 0, isTree_top_fin_two, fun h ↦ ?_⟩
  have h1 := h.apply_of_adj (u := 0) (v := 1) (by decide)
  rw [Matrix.zero_apply] at h1; exact zero_ne_one h1

/-- Explicit evaluation of `TauCeti.treeZetaCoeff` on $K_2$: $z_{K_2}(m) = 1$ for $m \ge 0$ and
$0$ otherwise. -/
theorem treeZetaCoeff_top_fin_two (m : Fin 2 → ℤ) :
    treeZetaCoeff (⊤ : SimpleGraph (Fin 2)) m = if 0 ≤ m then 1 else 0 := by
  have hdeg : ∀ v : Fin 2, ((⊤ : SimpleGraph (Fin 2)).degree v : ℤ) - 2 = -1 := by
    intro v; fin_cases v <;> decide
  by_cases hm : 0 ≤ m
  · rw [ite_eq_left hm, treeZetaCoeff_def, prodOneSubPowCoeff_def]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have hmv : 0 ≤ m v := hm v
    rw [hdeg v, oneSubPowCoeff_neg_one, ite_eq_left hmv]
  · rw [ite_eq_right hm]
    refine treeZetaCoeff_eq_zero_of_neg (⊤ : SimpleGraph (Fin 2)) ?_
    by_contra hall; push Not at hall; exact hm hall

/-- At $m = 0$, the graph zeta coefficient of the $2$-vertex tree $K_2$ equals $1$. -/
theorem treeZetaCoeff_top_fin_two_zero : treeZetaCoeff (⊤ : SimpleGraph (Fin 2)) 0 = 1 :=
  treeZetaCoeff_zero (⊤ : SimpleGraph (Fin 2))

end FinTwoWitnesses

end TauCeti
