module

public import PaperLib.Dynamics.Complex.MandelbrotSet
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.HolomorphicFunctions.NormalFamilies

/-!
# Quadratic Preimage Multiplicity Bounds and Fatou Interior Decay

This module establishes quantitative bounds on preimage multiplicities and preimage counting
functions for complex quadratic polynomials $q_c(z) = z^2 + c$:

## Main results

1. **Uniform preimage radius bound**
   (`PaperLib.Dynamics.norm_le_escapeBound_of_mem_roots_quadraticPoly_polyIterate_sub_C`): every
   preimage of $w$ under $q_c^{[n]}$ lies in the closed disk of radius
   $\max(\max(\lVert c \rVert, 2) + 1, \lVert w \rVert + 1)$.
2. **Chain rule for polynomial root multiplicities**
   (`PaperLib.Dynamics.rootMultiplicity_comp_sub_C`): for nonconstant complex polynomials
   $P, Q \in \mathbb{C}[X]$,
   $\mathrm{mult}_z(Q \circ P - Q(P(z))) = \mathrm{mult}_z(P - P(z)) \cdot
   \mathrm{mult}_{P(z)}(Q - Q(P(z)))$.
3. **Periodic preimage multiplicity bound**
   (`PaperLib.Dynamics.rootMultiplicity_quadraticPoly_polyIterate_sub_C_le`): at any $p$-periodic
   point $w$ of $q_c$ with $p \ge 1$ and $(c, w) \neq (0, 0)$, the local degree of $q_c^{[p]}$ at
   $w$ is at most $2^{p - 1}$.
4. **Escaping-set vanishing**
   (`PaperLib.Dynamics.eventually_countP_roots_ball_eq_zero_of_mem_escapingSet`): every point in
   the escaping set of $q_c$ has a neighborhood eventually free of $n$-th preimages of $w$.
5. **Fatou interior decay**
   (`PaperLib.Dynamics.tendsto_card_roots_ball_div_two_pow_of_mem_interior_filledJuliaSet`): for
   $(c, w) \neq (0, 0)$ and every point $z_0$ in the interior of the filled Julia set $K(q_c)$,
   there is a ball $B(z_0, r)$ whose $n$-th preimage mass of $w$ normalized by $2^{-n}$ tends to
   $0$ as $n \to \infty$.

## References

* H. Brolin, *Invariant sets under iteration of rational functions*, Ark. Mat. **6** (1965),
  103–144.
* L. Carleson and T. W. Gamelin, *Complex Dynamics*, Universitext, Springer-Verlag, 1993.

All proofs use only standard Lean axioms.
* Shaosong Liu, *Fisher zeros and critical behavior for the Ising model on Sierpinski gasket*,
  arXiv:2312.05414 (2023) (source licensed under CC0 1.0).
-/

open Complex Dynamics Filter Metric Polynomial Set Topology

namespace PaperLib.Dynamics

public section

/-! ### Auxiliary Escape and Iterate Lemmas -/

private lemma norm_sq_sub_norm_le_norm_quadraticMap (c z : ℂ) :
    ‖z‖ ^ 2 - ‖c‖ ≤ ‖Complex.quadraticMap c z‖ := by
  have htri := norm_add_le (z ^ 2 + c) (-c)
  rw [add_neg_cancel_right, norm_pow, norm_neg, ← Complex.quadraticMap_def] at htri
  linarith

private lemma norm_le_norm_iterate_quadraticMap_of_max_lt {c z : ℂ} (hz : max ‖c‖ 2 < ‖z‖)
    (n : ℕ) : ‖z‖ ≤ ‖(Complex.quadraticMap c)^[n] z‖ := by
  have hc_lt : ‖c‖ < ‖z‖ := (le_max_left ‖c‖ 2).trans_lt hz
  have h2_lt : 2 < ‖z‖ := (le_max_right ‖c‖ 2).trans_lt hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := norm_sq_sub_norm_le_norm_quadraticMap c ((Complex.quadraticMap c)^[n] z)
    nlinarith [norm_nonneg ((Complex.quadraticMap c)^[n] z)]

private lemma norm_le_max_of_mem_filledJuliaSet {c z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).filledJuliaSet) : ‖z‖ ≤ max ‖c‖ 2 := by
  by_contra hlt
  push Not at hlt
  have hesc := Complex.mem_escapingSet_quadraticPoly_of_max_lt hlt
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  rw [Polynomial.mem_filledJuliaSet_iff_forall_norm_iterate_le hd] at hz
  rw [Polynomial.mem_escapingSet_iff_exists_escapeRadius_lt hd] at hesc
  obtain ⟨n, hn⟩ := hesc
  linarith [hz n]

private lemma eval_quadraticPoly_polyIterate (c : ℂ) (n : ℕ) (z : ℂ) :
    ((Complex.quadraticPoly c).polyIterate n).eval z = (Complex.quadraticMap c)^[n] z := by
  rw [Polynomial.eval_polyIterate, Complex.eval_quadraticPoly_eq_quadraticMap]

private lemma natDegree_quadraticPoly_polyIterate (c : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n).natDegree = 2 ^ n := by
  rw [Polynomial.natDegree_polyIterate, Complex.natDegree_quadraticPoly]

private lemma natDegree_quadraticPoly_polyIterate_sub_C (c w : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).natDegree = 2 ^ n := by
  have hdeg : (Polynomial.C w).natDegree < ((Complex.quadraticPoly c).polyIterate n).natDegree := by
    rw [Polynomial.natDegree_C, natDegree_quadraticPoly_polyIterate]; positivity
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg, natDegree_quadraticPoly_polyIterate]

private lemma quadraticPoly_polyIterate_sub_C_ne_zero (c w : ℂ) (n : ℕ) :
    (Complex.quadraticPoly c).polyIterate n - Polynomial.C w ≠ 0 := by
  intro h0
  have hdeg := natDegree_quadraticPoly_polyIterate_sub_C c w n
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact (by positivity : (0 : ℕ) < 2 ^ n).ne hdeg

private lemma mem_roots_quadraticPoly_polyIterate_sub_C_iff {c w z : ℂ} {n : ℕ} :
    z ∈ ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots ↔
      (Complex.quadraticMap c)^[n] z = w := by
  rw [Polynomial.mem_roots (quadraticPoly_polyIterate_sub_C_ne_zero c w n), Polynomial.IsRoot,
    Polynomial.eval_sub, eval_quadraticPoly_polyIterate, Polynomial.eval_C, sub_eq_zero]

private lemma iterate_mem_filledJuliaSet_quadraticPoly {c z : ℂ}
    (hz : z ∈ (Complex.quadraticPoly c).filledJuliaSet) (n : ℕ) :
    (Complex.quadraticMap c)^[n] z ∈ (Complex.quadraticPoly c).filledJuliaSet := by
  rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]
  induction n with
  | zero => simpa using hz
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hpre := Polynomial.preimage_filledJuliaSet (Complex.quadraticPoly c)
    exact (Set.ext_iff.mp hpre _).mpr ih

private lemma iterate_mem_interior_filledJuliaSet {c z : ℂ}
    (hz : z ∈ interior (Complex.quadraticPoly c).filledJuliaSet) (n : ℕ) :
    (Complex.quadraticMap c)^[n] z ∈ interior (Complex.quadraticPoly c).filledJuliaSet := by
  have hopen : IsOpenMap (Complex.quadraticMap c) := by
    rw [← Complex.eval_quadraticPoly_eq_quadraticMap c]
    exact (Polynomial.isOpenQuotientMap_eval (Complex.quadraticPoly c) (by simp)).isOpenMap
  have hstep : ∀ u ∈ interior (Complex.quadraticPoly c).filledJuliaSet,
      Complex.quadraticMap c u ∈ interior (Complex.quadraticPoly c).filledJuliaSet := by
    intro u hu
    have hsub : Complex.quadraticMap c '' interior (Complex.quadraticPoly c).filledJuliaSet ⊆
        (Complex.quadraticPoly c).filledJuliaSet := by
      rintro _ ⟨v, hv, rfl⟩
      exact iterate_mem_filledJuliaSet_quadraticPoly (interior_subset hv) 1
    exact interior_maximal hsub (hopen _ isOpen_interior) ⟨u, hu, rfl⟩
  induction n with
  | zero => simpa using hz
  | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih

/-! ### Uniform Preimage Radius Bound -/

/-- Every $n$-th preimage of $w$ under the quadratic polynomial $q_c(z) = z^2 + c$ lies in the
closed disk of radius $\max(\max(\lVert c \rVert, 2) + 1, \lVert w \rVert + 1)$. -/
theorem norm_le_escapeBound_of_mem_roots_quadraticPoly_polyIterate_sub_C {c w z : ℂ} {n : ℕ}
    (hz : z ∈ ((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots) :
    ‖z‖ ≤ max (max ‖c‖ 2 + 1) (‖w‖ + 1) := by
  rw [mem_roots_quadraticPoly_polyIterate_sub_C_iff] at hz
  by_contra hlt
  push Not at hlt
  have h1 : max ‖c‖ 2 < ‖z‖ := by
    linarith [(le_max_left (max ‖c‖ 2 + 1) (‖w‖ + 1)).trans_lt hlt]
  have h2 : ‖w‖ < ‖z‖ := by
    linarith [(le_max_right (max ‖c‖ 2 + 1) (‖w‖ + 1)).trans_lt hlt]
  have hgrow := norm_le_norm_iterate_quadraticMap_of_max_lt h1 n
  rw [hz] at hgrow
  linarith

/-! ### Chain Rule and Periodic Multiplicity Bound -/

private lemma sub_C_ne_zero_of_natDegree_ne_zero {P : ℂ[X]} (hP : P.natDegree ≠ 0) (y : ℂ) :
    P - Polynomial.C y ≠ 0 := by
  intro h0
  have hlt : (Polynomial.C y).natDegree < P.natDegree := by
    rw [Polynomial.natDegree_C]; exact Nat.pos_of_ne_zero hP
  have hdeg := Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt
  rw [h0, Polynomial.natDegree_zero] at hdeg
  exact hP hdeg.symm

/-- Multiplicative chain rule for polynomial root multiplicities: for nonconstant complex
polynomials $P, Q \in \mathbb{C}[X]$ and any $z \in \mathbb{C}$, the root multiplicity of
$Q \circ P - Q(P(z))$ at $z$ equals the product of the root multiplicity of $P - P(z)$ at $z$
and the root multiplicity of $Q - Q(P(z))$ at $P(z)$. -/
theorem rootMultiplicity_comp_sub_C {P Q : ℂ[X]} (hP : P.natDegree ≠ 0) (hQ : Q.natDegree ≠ 0)
    (z : ℂ) :
    (Q.comp P - Polynomial.C (Q.eval (P.eval z))).rootMultiplicity z =
      (P - Polynomial.C (P.eval z)).rootMultiplicity z *
        (Q - Polynomial.C (Q.eval (P.eval z))).rootMultiplicity (P.eval z) := by
  set y : ℂ := P.eval z
  set w : ℂ := Q.eval y
  have hP_ne : P - Polynomial.C y ≠ 0 := sub_C_ne_zero_of_natDegree_ne_zero hP y
  have hQ_ne : Q - Polynomial.C w ≠ 0 := sub_C_ne_zero_of_natDegree_ne_zero hQ w
  have hQP_ne : Q.comp P - Polynomial.C w ≠ 0 := by
    refine sub_C_ne_zero_of_natDegree_ne_zero ?_ w
    rw [Polynomial.natDegree_comp]
    exact mul_ne_zero hQ hP
  set a : ℕ := (P - Polynomial.C y).rootMultiplicity z
  set b : ℕ := (Q - Polynomial.C w).rootMultiplicity y
  obtain ⟨R₁, hR₁, hR₁_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (P - Polynomial.C y) hP_ne z
  obtain ⟨R₂, hR₂, hR₂_ndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Q - Polynomial.C w) hQ_ne y
  have hR₁_eval : R₁.eval z ≠ 0 := by
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] at hR₁_ndvd
  have hR₂_eval : R₂.eval y ≠ 0 := by
    rwa [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot] at hR₂_ndvd
  have hcomp : Q.comp P - Polynomial.C w =
      (Polynomial.X - Polynomial.C z) ^ (a * b) * (R₁ ^ b * R₂.comp P) := by
    calc Q.comp P - Polynomial.C w
        = (Q - Polynomial.C w).comp P := by rw [Polynomial.sub_comp, Polynomial.C_comp]
      _ = ((Polynomial.X - Polynomial.C y) ^ b * R₂).comp P := by rw [hR₂]
      _ = (P - Polynomial.C y) ^ b * R₂.comp P := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp]
      _ = ((Polynomial.X - Polynomial.C z) ^ a * R₁) ^ b * R₂.comp P := by rw [hR₁]
      _ = (Polynomial.X - Polynomial.C z) ^ (a * b) * (R₁ ^ b * R₂.comp P) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
  have hR_eval : ¬ Polynomial.IsRoot (R₁ ^ b * R₂.comp P) z := by
    rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp]
    exact mul_ne_zero (pow_ne_zero b hR₁_eval) hR₂_eval
  have hmul_ne : (Polynomial.X - Polynomial.C z) ^ (a * b) * (R₁ ^ b * R₂.comp P) ≠ 0 := by
    rwa [← hcomp]
  rw [hcomp, Polynomial.rootMultiplicity_mul hmul_ne, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero hR_eval, add_zero]

private lemma rootMultiplicity_quadraticPoly_sub_C (c y : ℂ) :
    (Complex.quadraticPoly c - Polynomial.C (Complex.quadraticMap c y)).rootMultiplicity y =
      if y = 0 then 2 else 1 := by
  have hfac : Complex.quadraticPoly c - Polynomial.C (Complex.quadraticMap c y) =
      (Polynomial.X - Polynomial.C y) * (Polynomial.X + Polynomial.C y) := by
    rw [Complex.quadraticPoly_def, Complex.quadraticMap_def, map_add, map_pow]; ring
  rw [hfac]
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, sub_zero, add_zero, ↓reduceIte]
    have hsq : Polynomial.X * Polynomial.X = (Polynomial.X - Polynomial.C (0 : ℂ)) ^ 2 := by
      simp [sq]
    rw [hsq, Polynomial.rootMultiplicity_X_sub_C_pow]
  · simp only [hy, ↓reduceIte]
    have hne : (Polynomial.X - Polynomial.C y) * (Polynomial.X + Polynomial.C y) ≠ 0 := by
      rw [← hfac]
      simpa using quadraticPoly_polyIterate_sub_C_ne_zero c (Complex.quadraticMap c y) 1
    have h2y : ¬ Polynomial.IsRoot (Polynomial.X + Polynomial.C y) y := by
      rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro h0
      exact hy ((mul_eq_zero.mp (by linear_combination h0 : (2 : ℂ) * y = 0)).resolve_left
        two_ne_zero)
    rw [Polynomial.rootMultiplicity_mul hne, Polynomial.rootMultiplicity_X_sub_C,
      Polynomial.rootMultiplicity_eq_zero h2y]
    simp

private lemma rootMultiplicity_quadraticPoly_polyIterate_sub_C_eq_prod (c z : ℂ) (n : ℕ) :
    ((Complex.quadraticPoly c).polyIterate n -
        Polynomial.C ((Complex.quadraticMap c)^[n] z)).rootMultiplicity z =
      ∏ k ∈ Finset.range n, if (Complex.quadraticMap c)^[k] z = 0 then 2 else 1 := by
  induction n with
  | zero => simp [Polynomial.polyIterate_zero, Polynomial.rootMultiplicity_X_sub_C]
  | succ n ih =>
    have hP : ((Complex.quadraticPoly c).polyIterate n).natDegree ≠ 0 := by
      rw [natDegree_quadraticPoly_polyIterate]; positivity
    have hchain := rootMultiplicity_comp_sub_C hP (by simp : (Complex.quadraticPoly c).natDegree ≠
      0) z
    rw [← Polynomial.polyIterate_succ, eval_quadraticPoly_polyIterate,
      Complex.eval_quadraticPoly] at hchain
    rw [Function.iterate_succ_apply', hchain, ih, rootMultiplicity_quadraticPoly_sub_C,
      Finset.prod_range_succ]

/-- At any periodic point $w$ of period $p \ge 1$ for $q_c(z) = z^2 + c$ with $(c, w) \neq (0, 0)$,
the root multiplicity of $q_c^{[p]}(z) - w$ at $w$ is at most $2^{p - 1}$. -/
theorem rootMultiplicity_quadraticPoly_polyIterate_sub_C_le {c w : ℂ} {p : ℕ} (hp : 1 ≤ p)
    (hper : (Complex.quadraticMap c)^[p] w = w) (hcw : c ≠ 0 ∨ w ≠ 0) :
    ((Complex.quadraticPoly c).polyIterate p - Polynomial.C w).rootMultiplicity w ≤
      2 ^ (p - 1) := by
  have hprod := rootMultiplicity_quadraticPoly_polyIterate_sub_C_eq_prod c w p
  rw [hper] at hprod
  rw [hprod]
  have hex : ∃ k ∈ Finset.range p, (Complex.quadraticMap c)^[k] w ≠ 0 := by
    by_cases hw : w = 0
    · have hc : c ≠ 0 := hcw.resolve_right (not_not.mpr hw)
      by_cases hp1 : p = 1
      · subst hp1 hw
        simp only [Function.iterate_one, Complex.quadraticMap_zero_right] at hper
        exact absurd hper hc
      · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
        simpa [hw] using hc
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using hw⟩
  obtain ⟨k₀, hk₀_mem, hk₀_ne⟩ := hex
  rw [← Finset.mul_prod_erase _ _ hk₀_mem, ite_eq_right_iff.mpr (fun h ↦ absurd h hk₀_ne), one_mul]
  calc ∏ k ∈ (Finset.range p).erase k₀,
        (if (Complex.quadraticMap c)^[k] w = 0 then 2 else 1)
      ≤ ∏ _k ∈ (Finset.range p).erase k₀, (2 : ℕ) :=
        Finset.prod_le_prod fun _ _ ↦ by split_ifs <;> omega
    _ = 2 ^ ((Finset.range p).erase k₀).card := Finset.prod_const 2
    _ = 2 ^ (p - 1) := by rw [Finset.card_erase_of_mem hk₀_mem, Finset.card_range]

/-! ### Escaping-Set Preimage Vanishing -/

/-- Every point in the escaping set of $q_c(z) = z^2 + c$ admits a ball that eventually contains
no $n$-th preimages of $w$. -/
theorem eventually_countP_roots_ball_eq_zero_of_mem_escapingSet {c w z₀ : ℂ}
    (hz₀ : z₀ ∈ (Complex.quadraticPoly c).escapingSet) :
    ∃ r > 0, ∀ [DecidablePred (· ∈ Metric.ball z₀ r)], ∀ᶠ n in Filter.atTop,
      (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card = 0 := by
  let B : ℝ := max (max ‖c‖ 2 + 1) (‖w‖ + 1)
  have hd : 2 ≤ (Complex.quadraticPoly c).natDegree := by simp
  rw [Polynomial.mem_escapingSet_iff_tendsto_norm_atTop hd,
    Complex.eval_quadraticPoly_eq_quadraticMap] at hz₀
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hz₀ (B + 1)).exists
  have hopen : IsOpen {z : ℂ | B < ‖(Complex.quadraticMap c)^[N] z‖} :=
    isOpen_lt continuous_const
      (continuous_norm.comp ((Complex.continuous_quadraticMap c).iterate N))
  obtain ⟨r, hr, hball⟩ :=
    Metric.isOpen_iff.mp hopen z₀ (by linarith : B < ‖(Complex.quadraticMap c)^[N] z₀‖)
  refine ⟨r, hr, Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz hzb
  rw [mem_roots_quadraticPoly_polyIterate_sub_C_iff] at hz
  have hB_lt : B < ‖(Complex.quadraticMap c)^[N] z‖ := hball hzb
  have h1 : max ‖c‖ 2 < ‖(Complex.quadraticMap c)^[N] z‖ := by
    linarith [(le_max_left (max ‖c‖ 2 + 1) (‖w‖ + 1)).trans_lt hB_lt]
  have h2 : ‖w‖ < ‖(Complex.quadraticMap c)^[N] z‖ := by
    linarith [(le_max_right (max ‖c‖ 2 + 1) (‖w‖ + 1)).trans_lt hB_lt]
  have hgrow := norm_le_norm_iterate_quadraticMap_of_max_lt h1 (n - N)
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn, hz] at hgrow
  linarith

/-! ### Fatou Interior Preimage Decay -/

private lemma card_filter_roots_eq_finsum_divisor {P : ℂ[X]} (hP : P ≠ 0) (s : Set ℂ)
    [DecidablePred (· ∈ s)] :
    ((P.roots.filter (· ∈ s)).card : ℤ) =
      ∑ᶠ u : ℂ, MeromorphicOn.divisor (fun z ↦ P.eval z) s u := by
  classical
  have han : AnalyticOnNhd ℂ (fun z ↦ P.eval z) s :=
    (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
  have hdiv : ∀ u : ℂ, MeromorphicOn.divisor (fun z ↦ P.eval z) s u =
      if u ∈ s then (P.rootMultiplicity u : ℤ) else 0 := by
    intro u
    by_cases hu : u ∈ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hu h),
        MeromorphicOn.AnalyticOnNhd.divisor_apply han hu, Polynomial.analyticOrderAt_eval hP u]
      simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), MeromorphicOn.divisor_def]
      simp [hu]
  simp_rw [hdiv]
  have hsupp : Function.support (fun u : ℂ ↦ if u ∈ s then (P.rootMultiplicity u : ℤ) else 0) ⊆
      (P.roots.toFinset : Set ℂ) := by
    intro u hu
    rw [Function.mem_support] at hu
    by_cases hus : u ∈ s
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hus h), ne_eq, Int.natCast_eq_zero] at hu
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
      by_contra hne
      exact hu (Polynomial.rootMultiplicity_eq_zero hne)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hus)] at hu
      exact absurd rfl hu
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hcard : (P.roots.filter (· ∈ s)).card =
      ∑ u ∈ P.roots.toFinset, if u ∈ s then P.rootMultiplicity u else 0 := by
    rw [← Multiset.toFinset_sum_count_eq (P.roots.filter (· ∈ s))]
    have hsub : (P.roots.filter (· ∈ s)).toFinset ⊆ P.roots.toFinset := fun u hu ↦ by
      rw [Multiset.mem_toFinset] at hu ⊢; exact (Multiset.mem_filter.mp hu).1
    have hcongr : ∑ u ∈ (P.roots.filter (· ∈ s)).toFinset,
          (P.roots.filter (· ∈ s)).count u =
        ∑ u ∈ (P.roots.filter (· ∈ s)).toFinset,
          if u ∈ s then P.rootMultiplicity u else 0 := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hus : u ∈ s := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hu)).2
      rw [Multiset.count_filter_of_pos hus, Polynomial.count_roots,
        ite_eq_left_iff.mpr (fun h ↦ absurd hus h)]
    rw [hcongr]
    refine Finset.sum_subset hsub fun u hu hnot ↦ ?_
    rw [Multiset.mem_toFinset, Multiset.mem_filter, not_and] at hnot
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (hnot (Multiset.mem_toFinset.mp hu))
  rw [hcard, Nat.cast_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> rfl

private lemma isLocallyBoundedOn_iterate_quadraticMap {c : ℂ} {U : Set ℂ}
    (hU : U ⊆ (Complex.quadraticPoly c).filledJuliaSet) (f : ℕ → ℕ) :
    TauCeti.IsLocallyBoundedOn (fun k z ↦ (Complex.quadraticMap c)^[f k] z) U := by
  rw [TauCeti.isLocallyBoundedOn_def]
  exact fun K hKU _ ↦ ⟨max ‖c‖ 2, fun k z hz ↦
    norm_le_max_of_mem_filledJuliaSet
      (iterate_mem_filledJuliaSet_quadraticPoly (hU (hKU hz)) (f k))⟩

private lemma false_of_nonconst_limit {c w z₀ z₁ : ℂ} {r η : ℝ} {τ : ℕ → ℕ} {h : ℂ → ℂ}
    [DecidablePred (· ∈ Metric.ball z₀ r)]
    (hr : 0 < r) (hη : 0 < η) (hτ : StrictMono τ)
    (hU : Metric.ball z₀ (4 * r) ⊆ (Complex.quadraticPoly c).filledJuliaSet)
    (hlim : TendstoLocallyUniformlyOn (fun k z ↦ (Complex.quadraticMap c)^[τ k] z)
      h atTop (Metric.ball z₀ (4 * r)))
    (hcard : ∀ k, η ≤
      ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ (τ k))
    (hz₁ : z₁ ∈ Metric.ball z₀ (r / 2)) (hh : h z₁ ≠ w) : False := by
  classical
  have hball_sub : Metric.ball z₀ r ⊆ Metric.closedBall z₁ (3 * r / 2) := fun z hz ↦ by
    rw [Metric.mem_closedBall]
    linarith [dist_triangle_right z z₁ z₀, Metric.mem_ball.mp hz, Metric.mem_ball.mp hz₁]
  have hclosed_sub : Metric.closedBall z₁ (3 * r) ⊆ Metric.ball z₀ (4 * r) := fun z hz ↦ by
    rw [Metric.mem_ball]
    linarith [dist_triangle z z₁ z₀, Metric.mem_closedBall.mp hz, Metric.mem_ball.mp hz₁]
  let M : ℝ := max 1 (max ‖c‖ 2 + ‖w‖)
  have hM : 1 ≤ M := le_max_left _ _
  let ε₀ : ℝ := ‖h z₁ - w‖ / 2
  have hε₀ : 0 < ε₀ := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hh))
  have hz₁_U : z₁ ∈ Metric.ball z₀ (4 * r) := by
    rw [Metric.mem_ball]; linarith [Metric.mem_ball.mp hz₁]
  have hev : ∀ᶠ k in atTop, ε₀ ≤ ‖(Complex.quadraticMap c)^[τ k] z₁ - w‖ := by
    filter_upwards [Metric.tendsto_nhds.mp (hlim.tendsto_at hz₁_U) ε₀ hε₀] with k hk
    rw [dist_eq_norm] at hk
    have htri := norm_add_le ((Complex.quadraticMap c)^[τ k] z₁ - w)
      (h z₁ - (Complex.quadraticMap c)^[τ k] z₁)
    have hsub : (Complex.quadraticMap c)^[τ k] z₁ - w + (h z₁ - (Complex.quadraticMap c)^[τ k] z₁) =
        h z₁ - w := by ring
    have hrev : ‖h z₁ - (Complex.quadraticMap c)^[τ k] z₁‖ =
        ‖(Complex.quadraticMap c)^[τ k] z₁ - h z₁‖ := norm_sub_rev _ _
    rw [hsub, hrev] at htri
    dsimp only [ε₀] at hk ⊢
    linarith
  let C : ℝ := max 0 (Real.log (M / ε₀) / Real.log 2)
  have hbound : ∀ᶠ k in atTop,
      ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) ≤ C := by
    filter_upwards [hev] with k hk
    set P : ℂ[X] := (Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w
    have hP_ne : P ≠ 0 := quadraticPoly_polyIterate_sub_C_ne_zero c w (τ k)
    have hf_eval : ∀ z : ℂ, P.eval z = (Complex.quadraticMap c)^[τ k] z - w := fun z ↦ by
      simp [P, Polynomial.eval_polyIterate]
    have hf_z₁ : P.eval z₁ ≠ 0 := by
      rw [hf_eval]; intro h0; rw [h0, norm_zero] at hk; linarith
    have hr1_pos : 0 < |(3 * r / 2 : ℝ)| := by rw [abs_of_pos (by linarith)]; linarith
    have hr1_lt : |(3 * r / 2 : ℝ)| < |(3 * r : ℝ)| := by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    have han : AnalyticOnNhd ℂ (fun z ↦ P.eval z) (Metric.closedBall z₁ |(3 * r : ℝ)|) :=
      (AnalyticOnNhd.eval_polynomial P).mono (Set.subset_univ _)
    have hsph : ∀ z ∈ Metric.sphere z₁ |(3 * r : ℝ)|, ‖P.eval z‖ ≤ M := by
      intro z hz
      rw [abs_of_pos (by linarith)] at hz
      have hzK : z ∈ (Complex.quadraticPoly c).filledJuliaSet :=
        hU (hclosed_sub (Metric.sphere_subset_closedBall hz))
      have hzk := norm_le_max_of_mem_filledJuliaSet
        (iterate_mem_filledJuliaSet_quadraticPoly hzK (τ k))
      rw [hf_eval]
      have hsub_le := norm_sub_le ((Complex.quadraticMap c)^[τ k] z) w
      have hmax_le : max ‖c‖ 2 + ‖w‖ ≤ M := le_max_right _ _
      linarith
    have hjensen := AnalyticOnNhd.sum_divisor_le hr1_pos hr1_lt hM han hf_z₁ hsph
    have hmono : ((P.roots.filter (· ∈ Metric.ball z₀ r)).card : ℝ) ≤
        ((P.roots.filter (· ∈ Metric.closedBall z₁ |(3 * r / 2 : ℝ)|)).card : ℝ) := by
      rw [abs_of_pos (by linarith)]
      refine Nat.cast_le.mpr (Multiset.card_le_card (Multiset.le_iff_count.mpr fun u ↦ ?_))
      by_cases hu : u ∈ Metric.ball z₀ r
      · rw [Multiset.count_filter_of_pos hu, Multiset.count_filter_of_pos (hball_sub hu)]
      · rw [Multiset.count_filter_of_neg hu]; exact Nat.zero_le _
    have hdiv_eq : ((P.roots.filter (· ∈ Metric.closedBall z₁ |(3 * r / 2 : ℝ)|)).card : ℝ) =
        ((∑ᶠ u : ℂ, MeromorphicOn.divisor (fun z ↦ P.eval z)
          (Metric.closedBall z₁ |(3 * r / 2 : ℝ)|) u : ℤ) : ℝ) := by
      exact_mod_cast card_filter_roots_eq_finsum_divisor hP_ne _
    have hlog_le : Real.log (M / ‖P.eval z₁‖) / Real.log ((3 * r : ℝ) / (3 * r / 2)) ≤
        Real.log (M / ε₀) / Real.log 2 := by
      rw [show (3 * r : ℝ) / (3 * r / 2) = 2 by field_simp]
      have : 0 < Real.log 2 := Real.log_pos (by norm_num)
      gcongr
      rw [hf_eval]; exact hk
    exact hmono.trans (hdiv_eq.le.trans (hjensen.trans (hlog_le.trans (le_max_right _ _))))
  have hlim_zero : Tendsto (fun k : ℕ ↦ C / (2 : ℝ) ^ (τ k)) atTop (nhds 0) := by
    have hhalf := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
      Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (nhds 0)).comp hτ.tendsto_atTop
    simpa [div_eq_mul_inv, one_div, inv_pow] using hhalf.const_mul C
  obtain ⟨k, hbk, hlk⟩ := (hbound.and (hlim_zero.eventually (gt_mem_nhds hη))).exists
  have hdiv_le :
      ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ (τ k) ≤ C / (2 : ℝ) ^ (τ k) :=
    div_le_div_of_nonneg_right hbk (by positivity)
  linarith [hcard k]

private lemma exists_attracting_period_of_const_limit {c w z₀ : ℂ} {r : ℝ} {τ : ℕ → ℕ}
    (hr : 0 < r) (hτ : StrictMono τ)
    (hw_int : w ∈ interior (Complex.quadraticPoly c).filledJuliaSet)
    (hlim : TendstoLocallyUniformlyOn (fun k z ↦ (Complex.quadraticMap c)^[τ k] z)
      (fun _ ↦ w) atTop (Metric.ball z₀ (4 * r))) :
    ∃ (p : ℕ) (δ : ℝ), 1 ≤ p ∧ 0 < δ ∧ (Complex.quadraticMap c)^[p] w = w ∧
      ∀ z ∈ Metric.closedBall w (δ / 2),
        ‖(Complex.quadraticMap c)^[p] z - w‖ ≤ (1 / 2 : ℝ) * ‖z - w‖ := by
  obtain ⟨ε, hε, hD_sub⟩ := Metric.isOpen_iff.mp isOpen_interior w hw_int
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by positivity
  have hD_K : Metric.ball w (2 * δ) ⊆ (Complex.quadraticPoly c).filledJuliaSet := fun z hz ↦
    interior_subset (hD_sub (Metric.ball_subset_ball (by dsimp [δ]; linarith) hz))
  have hK₀_sub : Metric.closedBall z₀ (2 * r) ⊆ Metric.ball z₀ (4 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hunif : TendstoUniformlyOn (fun k z ↦ (Complex.quadraticMap c)^[τ k] z)
      (fun _ ↦ w) atTop (Metric.closedBall z₀ (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim
      (Metric.closedBall z₀ (2 * r)) hK₀_sub (isCompact_closedBall z₀ (2 * r))
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.mp (hunif δ hδ)
  set W : Set ℂ := ((Complex.quadraticMap c)^[τ k₀]) '' Metric.ball z₀ (2 * r)
  have hW_open : IsOpen W := by
    have hmap : (Complex.quadraticMap c)^[τ k₀] =
        ((Complex.quadraticPoly c).polyIterate (τ k₀)).eval :=
      funext fun z ↦ (eval_quadraticPoly_polyIterate c (τ k₀) z).symm
    have hdeg : ((Complex.quadraticPoly c).polyIterate (τ k₀)).natDegree ≠ 0 := by
      rw [natDegree_quadraticPoly_polyIterate]; positivity
    simpa only [W, hmap] using (Polynomial.isOpenQuotientMap_eval _ hdeg).isOpenMap _ isOpen_ball
  have hW_sub : W ⊆ Metric.ball w (2 * δ) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_ball]
    have hdist := hk₀ k₀ le_rfl z (Metric.ball_subset_closedBall hz)
    rw [dist_comm] at hdist
    linarith
  have hW_ne : W.Nonempty := ⟨(Complex.quadraticMap c)^[τ k₀] z₀, z₀,
    Metric.mem_ball_self (by linarith), rfl⟩
  let m : ℕ → ℕ := fun k ↦ τ (k₀ + 1 + k) - τ k₀
  have hm_pos : ∀ k, 1 ≤ m k := fun k ↦ by
    have hlt : τ k₀ < τ (k₀ + 1 + k) := hτ (by omega)
    dsimp [m]; omega
  have hm_add : ∀ k, m k + τ k₀ = τ (k₀ + 1 + k) := fun k ↦
    Nat.sub_add_cancel (hτ (by omega)).le
  have hF_diff : ∀ k, DifferentiableOn ℂ (fun z ↦ (Complex.quadraticMap c)^[m k] z)
      (Metric.ball w (2 * δ)) := fun k ↦
    ((Complex.differentiable_quadraticMap c).iterate (m k)).differentiableOn
  obtain ⟨ψ, g, hψ, hg_diff, hglim⟩ :=
    TauCeti.montel isOpen_ball hF_diff (isLocallyBoundedOn_iterate_quadraticMap hD_K m)
  have hg_W : ∀ y ∈ W, g y = w := by
    rintro y ⟨z, hz, rfl⟩
    have h1 : Tendsto
        (fun j ↦ (Complex.quadraticMap c)^[m (ψ j)] ((Complex.quadraticMap c)^[τ k₀] z))
        atTop (nhds (g ((Complex.quadraticMap c)^[τ k₀] z))) :=
      hglim.tendsto_at (hW_sub ⟨z, hz, rfl⟩)
    have hsub_tend : Tendsto (fun j ↦ k₀ + 1 + ψ j) atTop atTop :=
      Filter.tendsto_atTop_mono (fun j ↦ Nat.le_add_left (ψ j) (k₀ + 1)) hψ.tendsto_atTop
    have h2 : Tendsto (fun j ↦ (Complex.quadraticMap c)^[τ (k₀ + 1 + ψ j)] z) atTop (nhds w) :=
      (hlim.tendsto_at (hK₀_sub (Metric.ball_subset_closedBall hz))).comp hsub_tend
    have heq : (fun j ↦ (Complex.quadraticMap c)^[m (ψ j)] ((Complex.quadraticMap c)^[τ k₀] z)) =
        (fun j ↦ (Complex.quadraticMap c)^[τ (k₀ + 1 + ψ j)] z) :=
      funext fun j ↦ by rw [← Function.iterate_add_apply, hm_add]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨y₀, hy₀W⟩ := hW_ne
  have hg_const : ∀ z ∈ Metric.ball w (2 * δ), g z = w :=
    (hg_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball w (2 * δ)).isPreconnected (hW_sub hy₀W)
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds hy₀W, hg_W⟩)
  have hgunif : TendstoUniformlyOn (fun j z ↦ (Complex.quadraticMap c)^[m (ψ j)] z)
      g atTop (Metric.closedBall w δ) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hglim
      (Metric.closedBall w δ) (Metric.closedBall_subset_ball (by linarith))
      (isCompact_closedBall w δ)
  rw [Metric.tendstoUniformlyOn_iff] at hgunif
  obtain ⟨j₁, hj₁⟩ := Filter.eventually_atTop.mp (hgunif (δ / 4) (by linarith))
  set p : ℕ := m (ψ j₁)
  have hp : 1 ≤ p := hm_pos (ψ j₁)
  have hmaps : ∀ z ∈ Metric.closedBall w δ, ‖(Complex.quadraticMap c)^[p] z - w‖ < δ / 4 := by
    intro z hz
    have hdist := hj₁ j₁ le_rfl z hz
    rwa [hg_const z (Metric.closedBall_subset_ball (by linarith) hz), dist_eq_norm,
      norm_sub_rev] at hdist
  have hper : (Complex.quadraticMap c)^[p] w = w := by
    have hpw_mem : (Complex.quadraticMap c)^[p] w ∈ Metric.ball w (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hmaps w (Metric.mem_closedBall_self hδ.le)]
    have h1 : Tendsto (fun j ↦ (Complex.quadraticMap c)^[m (ψ j)] ((Complex.quadraticMap c)^[p] w))
        atTop (nhds w) := by simpa [hg_const _ hpw_mem] using hglim.tendsto_at hpw_mem
    have hw_tend : Tendsto (fun j ↦ (Complex.quadraticMap c)^[m (ψ j)] w) atTop (nhds w) := by
      simpa [hg_const w (Metric.mem_ball_self (by linarith))] using
        hglim.tendsto_at (Metric.mem_ball_self (by linarith))
    have h2 : Tendsto (fun j ↦ (Complex.quadraticMap c)^[p] ((Complex.quadraticMap c)^[m (ψ j)] w))
        atTop (nhds ((Complex.quadraticMap c)^[p] w)) :=
      (((Complex.continuous_quadraticMap c).iterate p).continuousAt.tendsto).comp hw_tend
    have hcomm : ∀ j, (Complex.quadraticMap c)^[m (ψ j)] ((Complex.quadraticMap c)^[p] w) =
        (Complex.quadraticMap c)^[p] ((Complex.quadraticMap c)^[m (ψ j)] w) := fun j ↦ by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]
    simp_rw [hcomm] at h1
    exact tendsto_nhds_unique h2 h1
  have hderiv : ∀ z ∈ Metric.closedBall w (δ / 2),
      ‖deriv ((Complex.quadraticMap c)^[p]) z‖ ≤ (1 / 2 : ℝ) := by
    intro z hz
    have hsub : Metric.closedBall z (δ / 2) ⊆ Metric.closedBall w δ := fun ζ hζ ↦ by
      rw [Metric.mem_closedBall] at hz hζ ⊢; linarith [dist_triangle ζ z w]
    have hdiff : DifferentiableOn ℂ (fun ζ ↦ (Complex.quadraticMap c)^[p] ζ - w) Set.univ :=
      (((Complex.differentiable_quadraticMap c).iterate p).sub_const w).differentiableOn
    have hbd := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff
      (half_pos hδ) (Set.subset_univ _) fun ζ hζ ↦ (hmaps ζ (hsub hζ)).le
    rw [deriv_sub_const, show (δ / 4) / (δ / 2) = (1 / 2 : ℝ) by field_simp; ring] at hbd
    exact hbd
  refine ⟨p, δ, hp, hδ, hper, fun z hz ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ ((Complex.differentiable_quadraticMap c).iterate p).differentiableAt)
    hderiv (convex_closedBall w (δ / 2)) (Metric.mem_closedBall_self (by linarith)) hz
  rwa [hper] at hmvt

private lemma false_of_const_limit {c w z₀ : ℂ} {r η : ℝ} {τ : ℕ → ℕ}
    [DecidablePred (· ∈ Metric.ball z₀ r)]
    (hr : 0 < r) (hη : 0 < η) (hcw : c ≠ 0 ∨ w ≠ 0) (hτ : StrictMono τ)
    (hw_int : w ∈ interior (Complex.quadraticPoly c).filledJuliaSet)
    (hlim : TendstoLocallyUniformlyOn (fun k z ↦ (Complex.quadraticMap c)^[τ k] z)
      (fun _ ↦ w) atTop (Metric.ball z₀ (4 * r)))
    (hcard : ∀ k, η ≤
      ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ (τ k)) : False := by
  classical
  obtain ⟨p, δ, hp, hδ, hper, hcontr⟩ :=
    exists_attracting_period_of_const_limit hr hτ hw_int hlim
  set S : Finset ℂ :=
    ((Finset.range (p + 1)).biUnion fun j ↦
      ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).roots.toFinset).erase w
  let δ₁ : ℝ :=
    if hS : S.Nonempty then min (δ / 2) ((S.inf' hS fun ζ ↦ dist ζ w) / 2) else δ / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]
    split_ifs with hS
    · exact lt_min (by linarith) (half_pos ((Finset.lt_inf'_iff hS).mpr fun ζ hζ ↦
        dist_pos.mpr (Finset.ne_of_mem_erase hζ)))
    · linarith
  have hδ₁_le : δ₁ ≤ δ / 2 := by
    dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
  have hisol : ∀ j ≤ p, ∀ ζ ∈ Metric.closedBall w δ₁,
      (Complex.quadraticMap c)^[j] ζ = w → ζ = w := by
    intro j hj ζ hζ hjeq
    by_contra hne
    have hmemS : ζ ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
        Multiset.mem_toFinset.mpr (mem_roots_quadraticPoly_polyIterate_sub_C_iff.mpr hjeq)⟩⟩
    have hS : S.Nonempty := ⟨ζ, hmemS⟩
    have hinf_pos : 0 < S.inf' hS (fun u ↦ dist u w) :=
      (Finset.lt_inf'_iff hS).mpr fun u hu ↦ dist_pos.mpr (Finset.ne_of_mem_erase hu)
    have hinf_le : S.inf' hS (fun u ↦ dist u w) ≤ dist ζ w := Finset.inf'_le _ hmemS
    have hδ₁_half : δ₁ ≤ (S.inf' hS fun u ↦ dist u w) / 2 := by
      dsimp [δ₁]; simp only [hS, ↓reduceDIte]; exact min_le_right _ _
    linarith [Metric.mem_closedBall.mp hζ]
  have hmaps_δ₁ : ∀ y ∈ Metric.closedBall w δ₁, ∀ t : ℕ,
      ((Complex.quadraticMap c)^[p])^[t] y ∈ Metric.closedBall w δ₁ := by
    intro y hy t
    induction t with
    | zero => simpa using hy
    | succ t ih =>
      rw [Function.iterate_succ_apply', Metric.mem_closedBall, dist_eq_norm]
      have h1 := hcontr _ (Metric.closedBall_subset_closedBall hδ₁_le ih)
      have h2 : ‖((Complex.quadraticMap c)^[p])^[t] y - w‖ ≤ δ₁ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using ih
      linarith [norm_nonneg (((Complex.quadraticMap c)^[p])^[t] y - w)]
  have hinj_δ₁ : ∀ y ∈ Metric.closedBall w δ₁, ∀ t : ℕ,
      ((Complex.quadraticMap c)^[p])^[t] y = w → y = w := by
    intro y hy t
    induction t with
    | zero => intro h; simpa using h
    | succ t ih =>
      intro ht; rw [Function.iterate_succ_apply'] at ht
      exact ih (hisol p le_rfl _ (hmaps_δ₁ y hy t) ht)
  have hunif : TendstoUniformlyOn (fun k z ↦ (Complex.quadraticMap c)^[τ k] z)
      (fun _ ↦ w) atTop (Metric.closedBall z₀ (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hlim
      (Metric.closedBall z₀ (2 * r)) (Metric.closedBall_subset_ball (by linarith))
      (isCompact_closedBall z₀ (2 * r))
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.mp (hunif δ₁ hδ₁_pos)
  set N₀ : ℕ := τ k₂
  have hN₀_maps : ∀ z ∈ Metric.closedBall z₀ (2 * r),
      (Complex.quadraticMap c)^[N₀] z ∈ Metric.closedBall w δ₁ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_comm]; exact (hk₂ k₂ le_rfl z hz).le
  have hmult_p := rootMultiplicity_quadraticPoly_polyIterate_sub_C_le hp hper hcw
  have hmult_iter : ∀ (z : ℂ) (m : ℕ), (Complex.quadraticMap c)^[N₀] z = w →
      ((Complex.quadraticPoly c).polyIterate (m * p + N₀) - Polynomial.C w).rootMultiplicity z =
        ((Complex.quadraticPoly c).polyIterate N₀ - Polynomial.C w).rootMultiplicity z *
          (((Complex.quadraticPoly c).polyIterate p - Polynomial.C w).rootMultiplicity w) ^ m := by
    intro z m hzN₀
    induction m with
    | zero => simp
    | succ m ih =>
      have hdeg1 : ((Complex.quadraticPoly c).polyIterate (m * p + N₀)).natDegree ≠ 0 := by
        rw [natDegree_quadraticPoly_polyIterate]; positivity
      have hdeg2 : ((Complex.quadraticPoly c).polyIterate p).natDegree ≠ 0 := by
        rw [natDegree_quadraticPoly_polyIterate]; positivity
      have hchain := rootMultiplicity_comp_sub_C hdeg1 hdeg2 z
      have heval_inner : ((Complex.quadraticPoly c).polyIterate (m * p + N₀)).eval z = w := by
        rw [eval_quadraticPoly_polyIterate, Function.iterate_add_apply, hzN₀,
          mul_comm m p, Function.iterate_mul]
        exact Function.IsFixedPt.iterate hper m
      have heval_outer : ((Complex.quadraticPoly c).polyIterate p).eval w = w := by
        rw [eval_quadraticPoly_polyIterate, hper]
      rw [heval_inner, heval_outer, ← Polynomial.polyIterate_add,
        show p + (m * p + N₀) = (m + 1) * p + N₀ by ring] at hchain
      rw [hchain, ih, pow_succ, mul_assoc]
  have hcard_bound : ∀ k ≥ k₂,
      ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
        (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ (τ k) ≤
          (1 / 2 : ℝ) ^ ((τ k - N₀) / p) := by
    intro k hk
    set n : ℕ := τ k
    have hN₀_le : N₀ ≤ n := hτ.monotone hk
    set m : ℕ := (n - N₀) / p
    set j : ℕ := (n - N₀) % p
    have hj_lt : j < p := Nat.mod_lt _ (by omega)
    have hn_eq : n = j + (m * p + N₀) := by
      have hdiv := Nat.div_add_mod (n - N₀) p
      have : m * p + j = n - N₀ := by rw [mul_comm]; exact hdiv
      omega
    set P_n : ℂ[X] := (Complex.quadraticPoly c).polyIterate n - Polynomial.C w
    set P_N₀ : ℂ[X] := (Complex.quadraticPoly c).polyIterate N₀ - Polynomial.C w
    set S_n : Finset ℂ := (P_n.roots.filter (· ∈ Metric.ball z₀ r)).toFinset
    have hroot_N₀ : ∀ z ∈ S_n, (Complex.quadraticMap c)^[N₀] z = w := by
      intro z hz
      rw [Multiset.mem_toFinset, Multiset.mem_filter,
        mem_roots_quadraticPoly_polyIterate_sub_C_iff] at hz
      have hy_mem := hN₀_maps z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz.2))
      have hiter : (Complex.quadraticMap c)^[j]
          (((Complex.quadraticMap c)^[p])^[m] ((Complex.quadraticMap c)^[N₀] z)) = w := by
        rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
          show j + p * m + N₀ = n by rw [mul_comm p m, Nat.add_assoc, ← hn_eq]]
        exact hz.1
      exact hinj_δ₁ _ hy_mem m (hisol j hj_lt.le _ (hmaps_δ₁ _ hy_mem m) hiter)
    have hSn_sub : S_n ⊆ P_N₀.roots.toFinset := fun z hz ↦
      Multiset.mem_toFinset.mpr (mem_roots_quadraticPoly_polyIterate_sub_C_iff.mpr (hroot_N₀ z hz))
    have hmult_le : ∀ z ∈ S_n, P_n.rootMultiplicity z ≤
        P_N₀.rootMultiplicity z * ((2 ^ (p - 1)) ^ m * 2 ^ j) := by
      intro z hz
      have hzN₀ := hroot_N₀ z hz
      have hdeg1 : ((Complex.quadraticPoly c).polyIterate (m * p + N₀)).natDegree ≠ 0 := by
        rw [natDegree_quadraticPoly_polyIterate]; positivity
      have hdeg2 : ((Complex.quadraticPoly c).polyIterate j).natDegree ≠ 0 := by
        rw [natDegree_quadraticPoly_polyIterate]; positivity
      have hchain := rootMultiplicity_comp_sub_C hdeg1 hdeg2 z
      have heval_inner : ((Complex.quadraticPoly c).polyIterate (m * p + N₀)).eval z = w := by
        rw [eval_quadraticPoly_polyIterate, Function.iterate_add_apply, hzN₀,
          mul_comm m p, Function.iterate_mul]
        exact Function.IsFixedPt.iterate hper m
      have heval_outer : ((Complex.quadraticPoly c).polyIterate j).eval w = w := by
        have hzn : (Complex.quadraticMap c)^[n] z = w :=
          (mem_roots_quadraticPoly_polyIterate_sub_C_iff.mp
            (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).1)
        rw [eval_quadraticPoly_polyIterate]
        have : (Complex.quadraticMap c)^[j]
            (((Complex.quadraticPoly c).polyIterate (m * p + N₀)).eval z) = w := by
          rw [eval_quadraticPoly_polyIterate, ← Function.iterate_add_apply, ← hn_eq]; exact hzn
        rwa [heval_inner] at this
      rw [heval_inner, heval_outer, ← Polynomial.polyIterate_add, ← hn_eq] at hchain
      have hj_le : ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).rootMultiplicity w ≤
          2 ^ j := by
        calc ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).rootMultiplicity w
            = ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).roots.count w :=
              (Polynomial.count_roots _).symm
          _ ≤ ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).roots.card :=
              Multiset.count_le_card _ _
          _ ≤ ((Complex.quadraticPoly c).polyIterate j - Polynomial.C w).natDegree :=
              Polynomial.card_roots' _
          _ = 2 ^ j := natDegree_quadraticPoly_polyIterate_sub_C c w j
      dsimp [P_n, P_N₀]
      rw [hchain, hmult_iter z m hzN₀, mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left hmult_p m) hj_le)
    have hcard_nat : (P_n.roots.filter (· ∈ Metric.ball z₀ r)).card ≤
        2 ^ N₀ * ((2 ^ (p - 1)) ^ m * 2 ^ j) := by
      calc (P_n.roots.filter (· ∈ Metric.ball z₀ r)).card
          = ∑ z ∈ S_n, (P_n.roots.filter (· ∈ Metric.ball z₀ r)).count z :=
            (Multiset.toFinset_sum_count_eq _).symm
        _ = ∑ z ∈ S_n, P_n.rootMultiplicity z := Finset.sum_congr rfl fun z hz ↦ by
            rw [Multiset.count_filter_of_pos
              (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hz)).2, Polynomial.count_roots]
        _ ≤ ∑ z ∈ S_n, P_N₀.rootMultiplicity z * ((2 ^ (p - 1)) ^ m * 2 ^ j) :=
            Finset.sum_le_sum hmult_le
        _ = (∑ z ∈ S_n, P_N₀.rootMultiplicity z) * ((2 ^ (p - 1)) ^ m * 2 ^ j) :=
            (Finset.sum_mul ..).symm
        _ ≤ (∑ z ∈ P_N₀.roots.toFinset, P_N₀.rootMultiplicity z) * ((2 ^ (p - 1)) ^ m * 2 ^ j) :=
            Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset hSn_sub)
        _ = P_N₀.roots.card * ((2 ^ (p - 1)) ^ m * 2 ^ j) := by
            congr 1; rw [← Multiset.toFinset_sum_count_eq P_N₀.roots]
            exact Finset.sum_congr rfl fun _ _ ↦ (Polynomial.count_roots P_N₀).symm
        _ ≤ 2 ^ N₀ * ((2 ^ (p - 1)) ^ m * 2 ^ j) := Nat.mul_le_mul_right _ <|
            (Polynomial.card_roots' P_N₀).trans_eq
              (natDegree_quadraticPoly_polyIterate_sub_C c w N₀)
    have hpow_eq : (2 : ℝ) ^ n = (2 : ℝ) ^ N₀ * ((2 ^ (p - 1) : ℝ) ^ m * (2 : ℝ) ^ j) *
        (2 : ℝ) ^ m := by
      rw [hn_eq]
      calc (2 : ℝ) ^ (j + (m * p + N₀))
          = (2 : ℝ) ^ N₀ * ((2 : ℝ) ^ p) ^ m * (2 : ℝ) ^ j := by
            rw [pow_add, pow_add, mul_comm m p, pow_mul]; ring
        _ = (2 : ℝ) ^ N₀ * ((2 : ℝ) ^ (p - 1) * 2) ^ m * (2 : ℝ) ^ j := by
            conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ]
        _ = (2 : ℝ) ^ N₀ * ((2 ^ (p - 1) : ℝ) ^ m * (2 : ℝ) ^ j) * (2 : ℝ) ^ m := by
            rw [mul_pow]; ring
    have hcard_real : ((P_n.roots.filter (· ∈ Metric.ball z₀ r)).card : ℝ) ≤
        (2 : ℝ) ^ N₀ * ((2 ^ (p - 1) : ℝ) ^ m * (2 : ℝ) ^ j) := by exact_mod_cast hcard_nat
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n), hpow_eq]
    calc ((P_n.roots.filter (· ∈ Metric.ball z₀ r)).card : ℝ)
        ≤ (2 : ℝ) ^ N₀ * ((2 ^ (p - 1) : ℝ) ^ m * (2 : ℝ) ^ j) := hcard_real
      _ = (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ N₀ * ((2 ^ (p - 1) : ℝ) ^ m * (2 : ℝ) ^ j) *
          (2 : ℝ) ^ m) := by rw [one_div, inv_pow]; field_simp
  have hm_tend : Tendsto (fun k : ℕ ↦ (τ k - N₀) / p) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp hτ.tendsto_atTop (N₀ + b * p)
    exact ⟨K, fun k hk ↦ (Nat.le_div_iff_mul_le (by omega)).mpr (by have := hK k hk; omega)⟩
  have hlim_zero : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ ((τ k - N₀) / p)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hm_tend
  obtain ⟨k, hk₂, hlt⟩ := ((Filter.eventually_ge_atTop k₂).and
    (hlim_zero.eventually (gt_mem_nhds hη))).exists
  linarith [hcard k, hcard_bound k hk₂]

/-- For $(c, w) \neq (0, 0)$ and every point $z_0$ in the interior of the filled Julia set
$K(q_c)$, there exists a ball $B(z_0, r)$ whose $n$-th preimage mass of $w$ normalized by
$2^{-n}$ tends to $0$ as $n \to \infty$. -/
theorem tendsto_card_roots_ball_div_two_pow_of_mem_interior_filledJuliaSet {c w z₀ : ℂ}
    (hcw : c ≠ 0 ∨ w ≠ 0) (hz₀ : z₀ ∈ interior (Complex.quadraticPoly c).filledJuliaSet) :
    ∃ r > 0, ∀ [DecidablePred (· ∈ Metric.ball z₀ r)], Filter.Tendsto
      (fun n : ℕ ↦
        ((((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
          (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
  obtain ⟨ε, hε, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior z₀ hz₀
  let r : ℝ := ε / 5
  have hr : 0 < r := by positivity
  have hclosed_int : Metric.closedBall z₀ (4 * r) ⊆
      interior (Complex.quadraticPoly c).filledJuliaSet :=
    (Metric.closedBall_subset_ball (by dsimp [r]; linarith)).trans hball_int
  refine ⟨r, hr, ?_⟩
  intro _
  classical
  by_cases hw_int : w ∈ interior (Complex.quadraticPoly c).filledJuliaSet
  · by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨η, hη, hfreq⟩ := hnot
    have hfreq' : ∃ᶠ n in atTop, η ≤
        ((((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
          (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ n := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨n, hn, hdist⟩ := hfreq N
      refine ⟨n, hn, ?_⟩
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    obtain ⟨σ, hσ, hσ_card⟩ := Filter.extraction_of_frequently_atTop hfreq'
    have hU_K : Metric.ball z₀ (4 * r) ⊆ (Complex.quadraticPoly c).filledJuliaSet :=
      (Metric.ball_subset_closedBall.trans hclosed_int).trans interior_subset
    have hF_diff : ∀ k, DifferentiableOn ℂ (fun z ↦ (Complex.quadraticMap c)^[σ k] z)
        (Metric.ball z₀ (4 * r)) := fun k ↦
      ((Complex.differentiable_quadraticMap c).iterate (σ k)).differentiableOn
    obtain ⟨φ, h, hφ, hh_diff, hlim⟩ :=
      TauCeti.montel isOpen_ball hF_diff (isLocallyBoundedOn_iterate_quadraticMap hU_K σ)
    set τ : ℕ → ℕ := σ ∘ φ
    have hτ : StrictMono τ := hσ.comp hφ
    have hτ_card : ∀ k, η ≤
        ((((Complex.quadraticPoly c).polyIterate (τ k) - Polynomial.C w).roots.filter
          (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ (τ k) := fun k ↦ hσ_card (φ k)
    by_cases hne : ∃ z₁ ∈ Metric.ball z₀ (r / 2), h z₁ ≠ w
    · obtain ⟨z₁, hz₁, hh⟩ := hne
      exact false_of_nonconst_limit hr hη hτ hU_K hlim hτ_card hz₁ hh
    · push Not at hne
      have hh_const : ∀ z ∈ Metric.ball z₀ (4 * r), h z = w :=
        (hh_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball z₀ (4 * r)).isPreconnected (Metric.mem_ball_self (by linarith))
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Metric.ball z₀ (r / 2), Metric.ball_mem_nhds z₀ (by linarith), hne⟩)
      exact false_of_const_limit hr hη hcw hτ hw_int (hlim.congr_right hh_const) hτ_card
  · have hzero : ∀ n : ℕ,
        ((((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
          (· ∈ Metric.ball z₀ r)).card : ℝ) / (2 : ℝ) ^ n = 0 := by
      intro n
      have hcard0 : (((Complex.quadraticPoly c).polyIterate n - Polynomial.C w).roots.filter
          (· ∈ Metric.ball z₀ r)).card = 0 := by
        rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
        intro z hz hzb
        rw [mem_roots_quadraticPoly_polyIterate_sub_C_iff] at hz
        have hz_int : z ∈ interior (Complex.quadraticPoly c).filledJuliaSet :=
          hclosed_int (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hzb))
        have hiter_int := iterate_mem_interior_filledJuliaSet hz_int n
        rw [hz] at hiter_int
        exact hw_int hiter_int
      rw [hcard0]
      simp
    simp_rw [hzero]
    exact tendsto_const_nhds

end

end PaperLib.Dynamics
