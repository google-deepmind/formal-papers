module

public import PaperLib.Analysis.Complex.OrderedRoots
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.RootSum
import TauCeti.RingTheory.Polynomial.PrescribedPowerSums
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Continuous Root Selection for One-Parameter Complex Polynomials

Over a multi-dimensional complex coefficient space $\mathbb{C}^d$ with $d \ge 2$, the topological
monodromy obstruction (`Complex.not_exists_continuous_rootSelector`) precludes any global
continuous root selector. In contrast, Kato's one-parameter root selection theorem shows that over
a real interval $[a, b]$ or the entire real line $\mathbb{R}$, any continuous family of monic
complex polynomials of fixed degree $d$ admits $d$ globally continuous root branches whose linear
factors reproduce the family pointwise.

1. **Coincidence locus and local contour-integral splitting**:
   For $d \ge 2$, the mean root $\mu(t) \coloneqq -c_{d-1}(t)/d$ defines the closed coincidence
   locus $E \coloneqq \{t \in [a,b] : P_{c(t)}(X) = (X - \mu(t))^d\}$. Off $E$, every
   polynomial $P_{c(t_0)}$ has at least two distinct roots; choosing a root $z_0$ of multiplicity
   $1 \le d_1 < d$ and separating circles around $z_0$ and all roots yields locally continuous
   power sums via contour integrals of $z^k P'(z)/P(z)$
   (`Polynomial.circleIntegral_pow_mul_derivative_div` and
   `TauCeti.Polynomial.analyticAt_circleIntegral_mul_derivative_div_monicOfCoeff`), which feed
   into `TauCeti.newtonPolynomial` to split $P_{c(t)}$ locally into continuous monic factors of
   degrees $d_1$ and $d - d_1$.
2. **Permutation gluing and connected-component exhaustion**:
   Adjacent continuous root tuples on overlapping closed intervals $[u, m]$ and $[m, v]$ agree
   as multisets at $m$ and hence differ by a permutation (`Sym.ofFn_eq_ofFn_iff`), enabling
   extension across arbitrary compact subintervals via the Lebesgue number lemma, across each
   connected component of $[a,b] \setminus E$ via a coherent exhaustion, and outward from $0$
   across $\mathbb{R}$.
3. **Coalescence, monodromy contrast, and $C^0$ sharpness witnesses**:
   Explicit quadratic coalescence $X^2 - t^2 = (X - t)(X + t)$, constant/linear branch separation
   $(X - 1)(X - t)$, half-angle continuous branches on $\mathbb{R}$ for $X^2 - e^{it}$
   contrasting with `Complex.not_exists_continuous_rootSelector`, and a proof that no root selector
   for $X^2 - t$ is differentiable at $t = 0$.

## Main declarations

* `Polynomial.circleIntegral_pow_mul_derivative_div`: contour power-sum formula for roots inside
  a circle.
* `Polynomial.exists_continuousOn_roots_of_monicCoeffPoly`: Kato's continuous root selection on a
  compact interval $[a, b]$ for `Polynomial.monicCoeffPoly`.
* `Polynomial.exists_continuousOn_roots_of_monic`: continuous root selection on $[a, b]$ for any
  continuous family of monic complex polynomials of fixed degree.
* `Polynomial.exists_continuous_roots_of_monicCoeffPoly`: global continuous root selection on
  $\mathbb{R}$ for `Polynomial.monicCoeffPoly`.
* `Polynomial.exists_continuous_roots_of_monic`: global continuous root selection on $\mathbb{R}$
  for any continuous family of monic complex polynomials of fixed degree.
* `Polynomial.monicCoeffPoly_quadratic_coalescence`,
  `Polynomial.monicCoeffPoly_linear_separation`,
  `Complex.monicCoeffPoly_exp_loop_roots`,
  `Complex.not_differentiableAt_zero_root_of_sq_sub`: concrete branch coalescence, separation,
  monodromy-unwinding, and $C^0$-sharpness witnesses.

## References

* O. A. Veliev, *On the differential operators of odd order with PT-symmetric periodic matrix
  coefficients*, arXiv:2303.08703 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Topology

namespace Polynomial

section ContourPowerSums

/-- **Contour power-sum formula**: when no root of a nonzero complex polynomial `p` lies on the
circle `Metric.sphere w R` (`0 < R`), integrating `z ^ k * p'(z) / p(z)` over `C(w, R)` and dividing
by `2πi` yields the `k`-th power sum of the roots of `p` inside `Metric.ball w R`, counted with
multiplicity. -/
theorem circleIntegral_pow_mul_derivative_div {p : ℂ[X]} (hp0 : p ≠ 0) {w : ℂ} {R : ℝ}
    (hR : 0 < R) (hp : ∀ z ∈ p.roots, z ∉ Metric.sphere w R) (k : ℕ)
    [hdec : DecidablePred (· ∈ Metric.ball w R)] :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(w, R), z ^ k * (p.derivative.eval z / p.eval z) =
      ((p.roots.filter (· ∈ Metric.ball w R)).map (· ^ k)).sum := by
  have hne : ∀ z ∈ Metric.sphere w R, p.eval z ≠ 0 :=
    fun z hz h0 ↦ hp z ((mem_roots hp0).2 h0) hz
  have hcongr :
      ∮ z in C(w, R), z ^ k * (p.derivative.eval z / p.eval z) =
        ∮ z in C(w, R), (p.roots.map fun ζ ↦ (z - ζ)⁻¹ * z ^ k).sum := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (hne z hz),
      ← Multiset.sum_map_mul_left]
    simp [mul_comm]
  rw [hcongr]
  clear hne hcongr hp0
  have hsum : ∀ (roots : Multiset ℂ), (∀ z ∈ roots, z ∉ Metric.sphere w R) →
      CircleIntegrable (fun z ↦ (roots.map fun ζ ↦ (z - ζ)⁻¹ * z ^ k).sum) w R ∧
        (2 * Real.pi * Complex.I)⁻¹ *
            ∮ z in C(w, R), (roots.map fun ζ ↦ (z - ζ)⁻¹ * z ^ k).sum =
          ((roots.filter (· ∈ Metric.ball w R)).map (· ^ k)).sum := by
    intro roots hroots
    induction roots using Multiset.induction_on with
    | empty =>
      refine ⟨?_, by simp [circleIntegral]⟩
      simpa only [Multiset.map_zero, Multiset.sum_zero] using circleIntegrable_const (0 : ℂ) w R
    | cons ζ m ih =>
      have hζ : ζ ∉ Metric.sphere w R := hroots ζ (Multiset.mem_cons_self ζ m)
      have hm : ∀ z ∈ m, z ∉ Metric.sphere w R := fun z hz ↦
        hroots z (Multiset.mem_cons_of_mem hz)
      obtain ⟨hm_int, hm_eq⟩ := ih hm
      have hpow : DiffContOnCl ℂ (fun z : ℂ ↦ z ^ k) (Metric.ball w R) :=
        (differentiable_pow k).differentiableOn.diffContOnCl
      have hζ_int : CircleIntegrable (fun z ↦ (z - ζ)⁻¹ * z ^ k) w R :=
        ((continuousOn_id.sub continuousOn_const).inv₀
          (fun z hz ↦ sub_ne_zero.2 (ne_of_mem_of_not_mem hz hζ))).mul
          (continuous_pow k).continuousOn |>.circleIntegrable hR.le
      refine ⟨?_, ?_⟩
      · have hadd : CircleIntegrable
            (fun z ↦ (z - ζ)⁻¹ * z ^ k + (m.map fun η ↦ (z - η)⁻¹ * z ^ k).sum) w R :=
          CircleIntegrable.add hζ_int hm_int
        simpa only [Multiset.map_cons, Multiset.sum_cons] using hadd
      · simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
        rw [circleIntegral.integral_add hζ_int hm_int, mul_add, hm_eq]
        by_cases hζb : ζ ∈ Metric.ball w R
        · have hcauchy := hpow.circleIntegral_sub_inv_smul hζb
          simp only [smul_eq_mul] at hcauchy
          rw [ite_eq_left hζb, Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons,
            hcauchy, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul, add_comm]
        · have hζc : ζ ∉ Metric.closedBall w R := by
            rw [← Metric.ball_union_sphere]
            exact fun h ↦ h.elim hζb hζ
          have hdiff : DiffContOnCl ℂ (fun z : ℂ ↦ (z - ζ)⁻¹) (Metric.ball w R) := by
            refine DifferentiableOn.diffContOnCl ?_
            rw [closure_ball w hR.ne']
            exact (differentiableOn_id.sub_const ζ).inv fun z hz ↦
              sub_ne_zero.2 (ne_of_mem_of_not_mem hz hζc)
          have hzero := DiffContOnCl.circleIntegral_eq_zero hR.le (hdiff.smul hpow)
          simp only [smul_eq_mul] at hzero
          rw [ite_eq_right hζb, zero_add, hzero, mul_zero, zero_add]
  exact (hsum p.roots hp).2

end ContourPowerSums

section Helpers

/-- Bridge between `Polynomial.monicCoeffPoly` and `TauCeti.Polynomial.monicOfCoeff` over `ℂ`. -/
private theorem monicCoeffPoly_eq_monicOfCoeff {d : ℕ} (a : Fin d → ℂ) :
    monicCoeffPoly a = TauCeti.Polynomial.monicOfCoeff a := by
  ext k
  rcases lt_trichotomy k d with hk | rfl | hk
  · rw [coeff_monicCoeffPoly_of_lt a hk, TauCeti.Polynomial.coeff_monicOfCoeff a ⟨k, hk⟩]
  · rw [coeff_monicCoeffPoly_self, TauCeti.Polynomial.coeff_monicOfCoeff_self]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicCoeffPoly a).trans_lt hk),
      coeff_eq_zero_of_natDegree_lt ((TauCeti.Polynomial.natDegree_monicOfCoeff a).trans_lt hk)]

/-- Continuity of the contour power-sum integrals `(2πi)⁻¹ ∮ z^k p_t'(z)/p_t(z) dz` on any set `U`
on which `monicCoeffPoly (c t)` has no roots on the circle `Metric.sphere w₀ R`. -/
private theorem continuousOn_circleIntegral_pow_mul_derivative_div {d : ℕ}
    {c : ℝ → Fin d → ℂ} {U : Set ℝ} (hc : ContinuousOn c U) (w₀ : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hnsph : ∀ t ∈ U, ∀ z ∈ (monicCoeffPoly (c t)).roots, z ∉ Metric.sphere w₀ R) (k : ℕ) :
    ContinuousOn (fun t ↦ (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(w₀, R), z ^ k * ((monicCoeffPoly (c t)).derivative.eval z /
        (monicCoeffPoly (c t)).eval z)) U := by
  intro t ht
  have hne : ∀ z ∈ Metric.sphere w₀ R, (TauCeti.Polynomial.monicOfCoeff (c t)).eval z ≠ 0 := by
    intro z hz h0
    rw [← monicCoeffPoly_eq_monicOfCoeff] at h0
    exact hnsph t ht z ((mem_roots (monicCoeffPoly_ne_zero _)).2 h0) hz
  have hana := TauCeti.Polynomial.analyticAt_circleIntegral_mul_derivative_div_monicOfCoeff
    hR (continuous_pow k).continuousOn hne
  have hcat : ContinuousWithinAt
      (fun t ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∮ z in C(w₀, R), z ^ k * ((TauCeti.Polynomial.monicOfCoeff (c t)).derivative.eval z /
          (TauCeti.Polynomial.monicOfCoeff (c t)).eval z)) U t :=
    (continuousAt_const.mul hana.continuousAt).comp_continuousWithinAt (hc t ht)
  simpa only [← monicCoeffPoly_eq_monicOfCoeff] using hcat

/-- A monic complex polynomial of degree `d` equals `monicCoeffPoly` of its `d` lower
coefficients. -/
private theorem monicCoeffPoly_eq_of_forall_coeff_eq {d : ℕ} {p : ℂ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = d) {a : Fin d → ℂ} (hcoeff : ∀ i : Fin d, p.coeff i = a i) :
    monicCoeffPoly a = p := by
  ext k
  rcases lt_trichotomy k d with hk | rfl | hk
  · rw [coeff_monicCoeffPoly_of_lt a hk, hcoeff ⟨k, hk⟩]
  · rw [coeff_monicCoeffPoly_self, ← hdeg, hp.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicCoeffPoly a).trans_lt hk),
      coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]

/-- Any monic complex polynomial of degree `d` admits a constant root enumeration on `ℝ`. -/
private theorem exists_const_roots_of_monicCoeffPoly {d : ℕ} (a : Fin d → ℂ) :
    ∃ r₀ : Fin d → ℂ, monicCoeffPoly a = ∏ j : Fin d, (X - C (r₀ j)) := by
  obtain ⟨r₀, hr₀⟩ := exists_ofFn_eq_roots_monicCoeffPoly a
  refine ⟨r₀, ?_⟩
  rw [monicCoeffPoly_eq_prod_roots, ← hr₀, ← Fin.univ_val_map]
  simp [Finset.prod_eq_multiset_prod, Function.comp_def]

/-- Two tuples generating the same product of linear factors differ by a permutation. -/
private theorem exists_perm_of_prod_X_sub_C_eq {d : ℕ} {u v : Fin d → ℂ}
    (h : (∏ j : Fin d, (X - C (u j))) = ∏ j : Fin d, (X - C (v j))) :
    ∃ σ : Equiv.Perm (Fin d), ∀ j : Fin d, v (σ j) = u j := by
  have hroots : Multiset.ofList (List.ofFn u) = Multiset.ofList (List.ofFn v) := by
    have hr := congrArg Polynomial.roots h
    simpa only [roots_prod_X_sub_C_map, Fin.univ_val_map] using hr
  have hsym : Sym.ofFn v = Sym.ofFn u :=
    Sym.coe_injective (by simpa only [Sym.coe_ofFn] using hroots.symm)
  obtain ⟨σ, hσ⟩ := Sym.ofFn_eq_ofFn_iff.mp hsym
  exact ⟨σ, fun j ↦ congrFun hσ j⟩

/-- Gluing two continuous root selections on `[u, m]` and `[m, v]` along the shared endpoint `m`,
preserving the left family on `[u, m]`. -/
private theorem continuousOn_roots_glue_right {d : ℕ} {c : ℝ → Fin d → ℂ} {u m v : ℝ}
    (hum : u ≤ m) (hmv : m ≤ v) {r₁ r₂ : Fin d → ℝ → ℂ}
    (h₁_cont : ∀ j, ContinuousOn (r₁ j) (Set.Icc u m))
    (h₁_prod : ∀ t ∈ Set.Icc u m, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r₁ j t)))
    (h₂_cont : ∀ j, ContinuousOn (r₂ j) (Set.Icc m v))
    (h₂_prod : ∀ t ∈ Set.Icc m v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r₂ j t))) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
      (∀ t ∈ Set.Icc u v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t))) ∧
      (∀ j, ∀ t ∈ Set.Icc u m, r j t = r₁ j t) := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq
    ((h₁_prod m ⟨hum, le_rfl⟩).symm.trans (h₂_prod m ⟨le_rfl, hmv⟩))
  refine ⟨fun j t ↦ if t ≤ m then r₁ j t else r₂ (σ j) t, fun j ↦ ?_, fun t ht ↦ ?_,
    fun j t ht ↦ ite_eq_left ht.2⟩
  · have hleft : ContinuousOn (fun t ↦ if t ≤ m then r₁ j t else r₂ (σ j) t) (Set.Icc u m) :=
      (h₁_cont j).congr fun t ht ↦ ite_eq_left ht.2
    have hright : ContinuousOn (fun t ↦ if t ≤ m then r₁ j t else r₂ (σ j) t) (Set.Icc m v) := by
      refine (h₂_cont (σ j)).congr fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | hmt
      · rw [ite_eq_left le_rfl, hσ j]
      · rw [ite_eq_right (not_le.mpr hmt)]
    rw [← Set.Icc_union_Icc_eq_Icc hum hmv]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  · by_cases htm : t ≤ m
    · simpa only [htm, ↓reduceIte] using h₁_prod t ⟨ht.1, htm⟩
    · have hmt : m ≤ t := (not_le.mp htm).le
      have hperm : (∏ j : Fin d, (X - C (r₂ (σ j) t))) = ∏ j : Fin d, (X - C (r₂ j t)) :=
        Equiv.prod_comp σ (fun j ↦ X - C (r₂ j t))
      simpa only [htm, ↓reduceIte, hperm] using h₂_prod t ⟨hmt, ht.2⟩

/-- Gluing two continuous root selections on `[u, m]` and `[m, v]` along the shared endpoint `m`,
preserving the right family on `[m, v]`. -/
private theorem continuousOn_roots_glue_left {d : ℕ} {c : ℝ → Fin d → ℂ} {u m v : ℝ}
    (hum : u ≤ m) (hmv : m ≤ v) {r₁ r₂ : Fin d → ℝ → ℂ}
    (h₁_cont : ∀ j, ContinuousOn (r₁ j) (Set.Icc u m))
    (h₁_prod : ∀ t ∈ Set.Icc u m, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r₁ j t)))
    (h₂_cont : ∀ j, ContinuousOn (r₂ j) (Set.Icc m v))
    (h₂_prod : ∀ t ∈ Set.Icc m v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r₂ j t))) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
      (∀ t ∈ Set.Icc u v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t))) ∧
      (∀ j, ∀ t ∈ Set.Icc m v, r j t = r₂ j t) := by
  have hmap₁ : Set.MapsTo Neg.neg (Set.Icc (-m) (-u)) (Set.Icc u m) :=
    fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmap₂ : Set.MapsTo Neg.neg (Set.Icc (-v) (-m)) (Set.Icc m v) :=
    fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmap_uv : Set.MapsTo Neg.neg (Set.Icc u v) (Set.Icc (-v) (-u)) :=
    fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hmap_mv : Set.MapsTo Neg.neg (Set.Icc m v) (Set.Icc (-v) (-m)) :=
    fun _ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  obtain ⟨r', hr'_cont, hr'_prod, hr'_eq⟩ := continuousOn_roots_glue_right
    (c := fun s ↦ c (-s)) (neg_le_neg hmv) (neg_le_neg hum)
    (fun j ↦ (h₂_cont j).comp continuous_neg.continuousOn hmap₂)
    (fun s hs ↦ h₂_prod (-s) (hmap₂ hs))
    (fun j ↦ (h₁_cont j).comp continuous_neg.continuousOn hmap₁)
    (fun s hs ↦ h₁_prod (-s) (hmap₁ hs))
  refine ⟨fun j t ↦ r' j (-t), fun j ↦ (hr'_cont j).comp continuous_neg.continuousOn hmap_uv,
    fun t ht ↦ by simpa only [neg_neg] using hr'_prod (-t) (hmap_uv ht),
    fun j t ht ↦ by simpa only [Function.comp_apply, neg_neg] using hr'_eq j (-t) (hmap_mv ht)⟩

/-- Building a coherent tower of continuous root families across nested intervals `[l n, m n]` from
stepwise left and right extensions. -/
private theorem exists_coherent_roots_of_nested_Icc {d : ℕ} (c : ℝ → Fin d → ℂ)
    {l m : ℕ → ℝ} (hlm0 : l 0 = m 0) (hl : Antitone l) (hm : Monotone m)
    (hleft : ∀ n, ∃ r : Fin d → ℝ → ℂ,
      (∀ j, ContinuousOn (r j) (Set.Icc (l (n + 1)) (l n))) ∧
      ∀ t ∈ Set.Icc (l (n + 1)) (l n), monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)))
    (hright : ∀ n, ∃ r : Fin d → ℝ → ℂ,
      (∀ j, ContinuousOn (r j) (Set.Icc (m n) (m (n + 1)))) ∧
      ∀ t ∈ Set.Icc (m n) (m (n + 1)), monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t))) :
    ∃ R : ℕ → Fin d → ℝ → ℂ,
      (∀ n j, ContinuousOn (R n j) (Set.Icc (l n) (m n))) ∧
      (∀ n, ∀ t ∈ Set.Icc (l n) (m n), monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (R n j t))) ∧
      (∀ {n k : ℕ}, n ≤ k → ∀ j, ∀ t ∈ Set.Icc (l n) (m n), R k j t = R n j t) := by
  classical
  have hlm_le : ∀ n, l n ≤ m n := fun n ↦ by
    induction n with
    | zero => exact hlm0.le
    | succ n ih => exact (hl (Nat.le_succ n)).trans (ih.trans (hm (Nat.le_succ n)))
  let Good (n : ℕ) (f : Fin d → ℝ → ℂ) : Prop :=
    (∀ j, ContinuousOn (f j) (Set.Icc (l n) (m n))) ∧
    ∀ t ∈ Set.Icc (l n) (m n), monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (f j t))
  have hbase_ex : ∃ f : Fin d → ℝ → ℂ, Good 0 f := by
    obtain ⟨r₀, hr₀⟩ := exists_const_roots_of_monicCoeffPoly (c (l 0))
    exact ⟨fun j _ ↦ r₀ j, fun _ ↦ continuousOn_const, fun t ht ↦ by
      rw [le_antisymm (ht.2.trans hlm0.symm.le) ht.1, hr₀]⟩
  let base : {f : Fin d → ℝ → ℂ // Good 0 f} :=
    ⟨Classical.choose hbase_ex, Classical.choose_spec hbase_ex⟩
  let step : ∀ n (prev : {f : Fin d → ℝ → ℂ // Good n f}),
      {g : Fin d → ℝ →
          ℂ // Good (n + 1) g ∧ ∀ j, ∀ t ∈ Set.Icc (l n) (m n), g j t = prev.val j t} :=
    fun n prev ↦ by
      have hgl_ex : ∃ g : Fin d → ℝ → ℂ,
          Good (n + 1) g ∧ ∀ j, ∀ t ∈ Set.Icc (l n) (m n), g j t = prev.val j t := by
        obtain ⟨rL, hrL_cont, hrL_prod⟩ := hleft n
        obtain ⟨rMid, hrMid_cont, hrMid_prod, hrMid_eq⟩ := continuousOn_roots_glue_left
          (hl (Nat.le_succ n)) (hlm_le n) hrL_cont hrL_prod prev.property.1 prev.property.2
        obtain ⟨rR, hrR_cont, hrR_prod⟩ := hright n
        obtain ⟨g, hg_cont, hg_prod, hg_eq⟩ := continuousOn_roots_glue_right
          ((hl (Nat.le_succ n)).trans (hlm_le n)) (hm (Nat.le_succ n))
          hrMid_cont hrMid_prod hrR_cont hrR_prod
        exact ⟨g, ⟨hg_cont, hg_prod⟩, fun j t ht ↦ by
          rw [hg_eq j t ⟨(hl (Nat.le_succ n)).trans ht.1, ht.2⟩, hrMid_eq j t ht]⟩
      exact ⟨Classical.choose hgl_ex, Classical.choose_spec hgl_ex⟩
  let tower : (n : ℕ) → {f : Fin d → ℝ → ℂ // Good n f} := fun n ↦
    Nat.rec base (fun k prev ↦ ⟨(step k prev).val, (step k prev).property.1⟩) n
  refine ⟨fun n ↦ (tower n).val, fun n ↦ (tower n).property.1, fun n ↦ (tower n).property.2, ?_⟩
  intro n k hnk
  induction k with
  | zero =>
    obtain rfl : n = 0 := by omega
    intro _ _ _; rfl
  | succ k ihk =>
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · intro _ _ _; rfl
    · intro j t ht
      have hk_le : n ≤ k := Nat.le_of_lt_succ hlt
      exact ((step k (tower k)).property.2 j t ⟨(hl hk_le).trans ht.1, ht.2.trans (hm hk_le)⟩).trans
        (ihk hk_le j t ht)

/-- Extending local continuous root selection on small subintervals to any compact interval
`[u, v]`. -/
private theorem exists_continuousOn_roots_of_local {d : ℕ} (c : ℝ → Fin d → ℂ) {u v : ℝ}
    (huv : u ≤ v)
    (hlocal : ∀ t₀ ∈ Set.Icc u v, ∃ δ > 0, ∀ x y : ℝ,
      Set.Icc x y ⊆ Set.Icc u v ∩ Metric.ball t₀ δ →
      ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc x y)) ∧
        ∀ t ∈ Set.Icc x y, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t))) :
    ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
      ∀ t ∈ Set.Icc u v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
  choose δ hδ_pos hδ_sub using hlocal
  obtain ⟨η, hη_pos, hη_sub⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : Set.Icc u v ↦ Metric.ball (i : ℝ) (δ i.val i.property)) isCompact_Icc
    (fun _ ↦ isOpen_ball)
    fun t ht ↦ Set.mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ_pos t ht)⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((v - u) / η)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : (v - u) / N < η := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (v - u) / η < N := hN₀.trans (by exact_mod_cast Nat.lt_succ_self N₀)
    exact (div_lt_iff₀ hη_pos).1 h1 |>.trans_eq (mul_comm _ _)
  let x : ℕ → ℝ := fun k ↦ u + k * ((v - u) / N)
  have hx_mono : ∀ k, x k ≤ x (k + 1) := fun k ↦ by
    have hnonneg : 0 ≤ (v - u) / N := div_nonneg (sub_nonneg.2 huv) hN_pos.le
    dsimp [x]; push_cast; linarith
  have hx_mem : ∀ k ≤ N, x k ∈ Set.Icc u v := fun k hk ↦ by
    have hnonneg : 0 ≤ (v - u) / N := div_nonneg (sub_nonneg.2 huv) hN_pos.le
    have h2 : (k : ℝ) * ((v - u) / N) ≤ N * ((v - u) / N) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hnonneg
    rw [mul_div_cancel₀ _ hN_pos.ne'] at h2
    exact ⟨by dsimp [x]; linarith [mul_nonneg (Nat.cast_nonneg k) hnonneg], by dsimp [x]; linarith⟩
  have hx_N : x N = v := by dsimp [x]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  have hmesh : ∀ k ≤ N, ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc u (x k))) ∧
      ∀ t ∈ Set.Icc u (x k), monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨r₀, hr₀⟩ := exists_const_roots_of_monicCoeffPoly (c u)
      exact ⟨fun j _ ↦ r₀ j, fun _ ↦ continuousOn_const, fun t ht ↦ by
        simp only [x, Nat.cast_zero, zero_mul, add_zero] at ht
        rw [le_antisymm ht.2 ht.1, hr₀]⟩
    | succ k ih =>
      obtain ⟨r₁, hr₁_cont, hr₁_prod⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨⟨t₀, ht₀⟩, ht₀_sub⟩ := hη_sub (x k) (hx_mem k (Nat.le_of_succ_le hk))
      have hsub : Set.Icc (x k) (x (k + 1)) ⊆ Set.Icc u v ∩ Metric.ball t₀ (δ t₀ ht₀) := by
        intro t ht
        refine ⟨⟨(hx_mem k (Nat.le_of_succ_le hk)).1.trans ht.1,
          ht.2.trans (hx_mem (k + 1) hk).2⟩, ht₀_sub ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
        have hdiff : x (k + 1) - x k = (v - u) / N := by dsimp [x]; push_cast; ring
        linarith [ht.2]
      obtain ⟨r₂, hr₂_cont, hr₂_prod⟩ := hδ_sub t₀ ht₀ (x k) (x (k + 1)) hsub
      obtain ⟨r, hr_cont, hr_prod, -⟩ := continuousOn_roots_glue_right
        (hx_mem k (Nat.le_of_succ_le hk)).1 (hx_mono k) hr₁_cont hr₁_prod hr₂_cont hr₂_prod
      exact ⟨r, hr_cont, hr_prod⟩
  simpa only [hx_N] using hmesh N le_rfl

/-- Any root of `monicCoeffPoly a` (`d ≥ 2`) has multiplicity strictly less than `d` whenever
`monicCoeffPoly a ≠ (X - C (-a ⟨d - 1, _⟩ / d)) ^ d`. -/
private theorem exists_rootMultiplicity_lt_of_ne_pow {d : ℕ} (hd : 2 ≤ d) (a : Fin d → ℂ)
    (hne : monicCoeffPoly a ≠ (X - C (-(a ⟨d - 1, by omega⟩) / (d : ℂ))) ^ d) :
    ∃ z₀ ∈ (monicCoeffPoly a).roots,
      1 ≤ (monicCoeffPoly a).rootMultiplicity z₀ ∧
      (monicCoeffPoly a).rootMultiplicity z₀ < d := by
  have hp₀_ne : monicCoeffPoly a ≠ 0 := monicCoeffPoly_ne_zero _
  have hp₀_card : (monicCoeffPoly a).roots.card = d := card_roots_monicCoeffPoly _
  obtain ⟨z₀, hz₀⟩ : ∃ z, z ∈ (monicCoeffPoly a).roots :=
    Multiset.card_pos_iff_exists_mem.mp (by omega)
  refine ⟨z₀, hz₀, (rootMultiplicity_pos hp₀_ne).2 (isRoot_of_mem_roots hz₀), ?_⟩
  by_contra! hge
  have hcount : (monicCoeffPoly a).roots.count z₀ = d := by
    have hle : (monicCoeffPoly a).roots.count z₀ ≤ (monicCoeffPoly a).roots.card :=
      Multiset.count_le_card _ _
    rw [count_roots] at hle ⊢
    omega
  have hrep : (monicCoeffPoly a).roots = Multiset.replicate d z₀ := by
    refine Multiset.eq_replicate.2 ⟨hp₀_card, fun y hy ↦ ?_⟩
    by_contra hyz
    have h1 : ((monicCoeffPoly a).roots.erase y).count z₀ = (monicCoeffPoly a).roots.count z₀ :=
      Multiset.count_erase_of_ne (Ne.symm hyz) _
    have h2 : ((monicCoeffPoly a).roots.erase y).count z₀ ≤
        ((monicCoeffPoly a).roots.erase y).card := Multiset.count_le_card _ _
    have h3 : ((monicCoeffPoly a).roots.erase y).card < (monicCoeffPoly a).roots.card :=
      Multiset.card_erase_lt_of_mem hy
    omega
  have hpow : monicCoeffPoly a = (X - C z₀) ^ d := by
    rw [monicCoeffPoly_eq_prod_roots, hrep, Multiset.map_replicate, Multiset.prod_replicate]
  have hc_prev : a ⟨d - 1, by omega⟩ = -(d : ℂ) * z₀ := by
    have hprod : ∏ _ : Fin d, (X - C z₀) = (X - C z₀) ^ d := by simp
    have hcf := prod_X_sub_C_coeff_card_pred Finset.univ (fun _ : Fin d ↦ z₀) (by simp; omega)
    simp only [Finset.card_univ, Fintype.card_fin, hprod, Finset.sum_const, nsmul_eq_mul] at hcf
    rw [← hpow] at hcf
    simpa only [coeff_monicCoeffPoly_of_lt _ (by omega : d - 1 < d), neg_mul] using hcf
  have hz₀_eq : z₀ = -(a ⟨d - 1, by omega⟩) / (d : ℂ) := by
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hc_prev]
    field_simp [hdC]
  exact hne (hz₀_eq ▸ hpow)

/-- Local splitting at a point outside the coincidence locus `E`: when `monicCoeffPoly (c t₀)` is
not a single `d`-th power `(X - μ(t₀))^d`, it splits continuously near `t₀` into two smaller-degree
continuous monic polynomial families. -/
private theorem exists_continuousOn_roots_local_split {d : ℕ} (hd : 2 ≤ d)
    (ih : ∀ m < d, ∀ {u v : ℝ} (c' : ℝ → Fin m → ℂ), ContinuousOn c' (Set.Icc u v) →
      ∃ r : Fin m → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
        ∀ t ∈ Set.Icc u v, monicCoeffPoly (c' t) = ∏ j : Fin m, (X - C (r j t)))
    {a b : ℝ} (c : ℝ → Fin d → ℂ) (hc : ContinuousOn c (Set.Icc a b))
    {t₀ : ℝ} (ht₀_mem : t₀ ∈ Set.Icc a b)
    (ht₀_ne : monicCoeffPoly (c t₀) ≠
      (X - C (-(c t₀ ⟨d - 1, by omega⟩) / (d : ℂ))) ^ d) :
    ∃ δ > 0, ∀ u v : ℝ, Set.Icc u v ⊆ Set.Icc a b ∩ Metric.ball t₀ δ →
      ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
        ∀ t ∈ Set.Icc u v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
  classical
  let p₀ : ℂ[X] := monicCoeffPoly (c t₀)
  obtain ⟨z₀, hz₀, hd₁_pos, hd₁_lt⟩ := exists_rootMultiplicity_lt_of_ne_pow hd (c t₀) ht₀_ne
  let d₁ : ℕ := p₀.rootMultiplicity z₀
  have hd₁_pos' : 1 ≤ d₁ := hd₁_pos
  have hd₁_lt' : d₁ < d := hd₁_lt
  obtain ⟨ε, hε_pos, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := p₀.roots.toFinset) (U := fun _ ↦ Set.univ) fun _ _ ↦ Filter.univ_mem
  have hp₀_fin : p₀.roots.toFinset.Nonempty := ⟨z₀, Multiset.mem_toFinset.2 hz₀⟩
  let Rbig : ℝ := p₀.roots.toFinset.sup' hp₀_fin (fun z ↦ ‖z‖) + ε + 1
  have hRbig_pos : 0 < Rbig := by
    have hz₀_le := Finset.le_sup' (fun z : ℂ ↦ ‖z‖) (Multiset.mem_toFinset.2 hz₀)
    dsimp [Rbig]; linarith [norm_nonneg z₀]
  obtain ⟨δc, hδc_pos, hδc⟩ :=
    (monicCoeffPoly_monic (c t₀)).exists_countP_roots_mem_ball_eq_rootMultiplicity hε_pos
      fun z hz w hw hzw ↦ by
        simpa only [dist_eq_norm] using
          (hsep z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw).le
  rw [natDegree_monicCoeffPoly] at hδc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀_mem) δc hδc_pos
  refine ⟨δ, hδ_pos, fun u v huv ↦ ?_⟩
  let U : Set ℝ := Set.Icc a b ∩ Metric.ball t₀ δ
  have hU_roots : ∀ t ∈ U,
      ((monicCoeffPoly (c t)).roots.countP (· ∈ Metric.ball z₀ ε) = d₁) ∧
      (∀ w ∈ (monicCoeffPoly (c t)).roots,
        w ∉ Metric.sphere z₀ ε ∧ w ∈ Metric.ball (0 : ℂ) Rbig) := by
    intro t ht
    have hcoeff : ∀ i < d, ‖(monicCoeffPoly (c t)).coeff i - p₀.coeff i‖ < δc := fun i hi ↦ by
      rw [coeff_monicCoeffPoly_of_lt _ hi, coeff_monicCoeffPoly_of_lt _ hi]
      have hdist := (dist_pi_lt_iff hδc_pos).1 (hδ ht.1 ht.2) ⟨i, hi⟩
      simpa only [dist_eq_norm] using hdist
    obtain ⟨hcnt, hball⟩ := hδc (monicCoeffPoly (c t)) (monicCoeffPoly_monic _)
      (natDegree_monicCoeffPoly _) hcoeff
    refine ⟨hcnt z₀ hz₀, fun w hw ↦ ?_⟩
    obtain ⟨z, hz, hwz⟩ := hball w hw
    refine ⟨fun hsphere ↦ ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm] at hsphere
      rcases eq_or_ne z z₀ with rfl | hzz₀
      · linarith
      · have hdist := hsep z (Multiset.mem_toFinset.2 hz) z₀ (Multiset.mem_toFinset.2 hz₀) hzz₀
        rw [dist_eq_norm] at hdist
        linarith [norm_sub_le_norm_sub_add_norm_sub z w z₀, norm_sub_rev z w]
    · rw [Metric.mem_ball, dist_zero_right]
      have hsup := Finset.le_sup' (fun z : ℂ ↦ ‖z‖) (Multiset.mem_toFinset.2 hz)
      have hadd : ‖(w - z) + z‖ = ‖w‖ := by ring_nf
      dsimp [Rbig]; linarith [norm_add_le (w - z) z]
  let M (w₀ : ℂ) (R : ℝ) (k : ℕ) (t : ℝ) : ℂ := (2 * Real.pi * Complex.I)⁻¹ *
    ∮ z in C(w₀, R), z ^ k * ((monicCoeffPoly (c t)).derivative.eval z /
      (monicCoeffPoly (c t)).eval z)
  let Min : ℕ → ℝ → ℂ := M z₀ ε
  let Mall : ℕ → ℝ → ℂ := M 0 Rbig
  have hMin_eq : ∀ k t, t ∈ U →
      Min k t = (((monicCoeffPoly (c t)).roots.filter (· ∈ Metric.ball z₀ ε)).map (· ^ k)).sum :=
    fun k t ht ↦ circleIntegral_pow_mul_derivative_div (monicCoeffPoly_ne_zero (c t))
      hε_pos (fun w hw ↦ (hU_roots t ht).2 w hw |>.1) k
  have hMall_eq : ∀ k t, t ∈ U →
      Mall k t = ((monicCoeffPoly (c t)).roots.map (· ^ k)).sum := fun k t ht ↦ by
    have hfilt : (monicCoeffPoly (c t)).roots.filter (· ∈ Metric.ball (0 : ℂ) Rbig) =
        (monicCoeffPoly (c t)).roots :=
      Multiset.filter_eq_self.2 fun w hw ↦ (hU_roots t ht).2 w hw |>.2
    have hnsph : ∀ w ∈ (monicCoeffPoly (c t)).roots, w ∉ Metric.sphere (0 : ℂ) Rbig :=
      fun w hw hws ↦ by
        have hb := (hU_roots t ht).2 w hw |>.2
        rw [Metric.mem_ball] at hb; rw [Metric.mem_sphere] at hws; linarith
    rw [← hfilt]
    exact circleIntegral_pow_mul_derivative_div (monicCoeffPoly_ne_zero (c t)) hRbig_pos hnsph k
  have hMin_cont : ∀ k, ContinuousOn (Min k) U :=
    continuousOn_circleIntegral_pow_mul_derivative_div (hc.mono Set.inter_subset_left) z₀ hε_pos.le
      (fun t ht w hw ↦ (hU_roots t ht).2 w hw |>.1)
  have hMall_cont : ∀ k, ContinuousOn (Mall k) U :=
    continuousOn_circleIntegral_pow_mul_derivative_div (hc.mono Set.inter_subset_left) 0
      hRbig_pos.le fun t ht w hw hws ↦ by
        have hb := (hU_roots t ht).2 w hw |>.2
        rw [Metric.mem_ball] at hb; rw [Metric.mem_sphere] at hws; linarith
  let c₁ : ℝ → Fin d₁ → ℂ := fun t i ↦
    (-1 : ℂ) ^ (d₁ - (i : ℕ)) * TauCeti.newtonCoeff (fun k ↦ Min k t) (d₁ - (i : ℕ))
  let c₂ : ℝ → Fin (d - d₁) → ℂ := fun t i ↦
    (-1 : ℂ) ^ (d - d₁ - (i : ℕ)) *
      TauCeti.newtonCoeff (fun k ↦ Mall k t - Min k t) (d - d₁ - (i : ℕ))
  have hc₁_cont : ContinuousOn c₁ (Set.Icc u v) := continuousOn_pi.2 fun i ↦
    continuousOn_const.mul ((TauCeti.continuous_newtonCoeff (d₁ - (i : ℕ))).comp_continuousOn
      ((continuousOn_pi.2 fun k ↦ hMin_cont k).mono huv))
  have hc₂_cont : ContinuousOn c₂ (Set.Icc u v) := continuousOn_pi.2 fun i ↦
    continuousOn_const.mul ((TauCeti.continuous_newtonCoeff (d - d₁ - (i : ℕ))).comp_continuousOn
      ((continuousOn_pi.2 fun k ↦ (hMall_cont k).sub (hMin_cont k)).mono huv))
  obtain ⟨r₁, hr₁_cont, hr₁_prod⟩ := ih d₁ hd₁_lt' c₁ hc₁_cont
  obtain ⟨r₂, hr₂_cont, hr₂_prod⟩ := ih (d - d₁) (by omega) c₂ hc₂_cont
  let e : Fin (d₁ + (d - d₁)) ≃ Fin d := finCongr (by omega)
  refine ⟨fun j t ↦ Fin.addCases (motive := fun _ ↦ ℝ → ℂ) r₁ r₂ (e.symm j) t,
    fun j ↦ ?_, fun t ht ↦ ?_⟩
  · suffices ∀ k : Fin (d₁ + (d - d₁)),
        ContinuousOn (fun t ↦ Fin.addCases (motive := fun _ ↦ ℝ → ℂ) r₁ r₂ k t) (Set.Icc u v) from
      this (e.symm j)
    intro k
    induction k using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using hr₁_cont i
    | right i => simpa only [Fin.addCases_right] using hr₂_cont i
  · have hsplit : monicCoeffPoly (c₁ t) * monicCoeffPoly (c₂ t) = monicCoeffPoly (c t) := by
      have htU : t ∈ U := huv ht
      let s₁ : Multiset ℂ := (monicCoeffPoly (c t)).roots.filter (· ∈ Metric.ball z₀ ε)
      let s₂ : Multiset ℂ := (monicCoeffPoly (c t)).roots.filter (· ∉ Metric.ball z₀ ε)
      have hs_add : s₁ + s₂ = (monicCoeffPoly (c t)).roots := Multiset.filter_add_not _ _
      have hs₁_card : s₁.card = d₁ := by
        rw [← Multiset.countP_eq_card_filter]; exact (hU_roots t htU).1
      have hs₂_card : s₂.card = d - d₁ := by
        have htot := congrArg Multiset.card hs_add
        rw [Multiset.card_add, hs₁_card, card_roots_monicCoeffPoly] at htot; omega
      have hM₁ : (fun k ↦ Min k t) = fun k ↦ (s₁.map (· ^ k)).sum :=
        _root_.funext fun k ↦ hMin_eq k t htU
      have hM₂ : (fun k ↦ Mall k t - Min k t) = fun k ↦ (s₂.map (· ^ k)).sum := by
        funext k
        have h1 : Min k t = (s₁.map (· ^ k)).sum := hMin_eq k t htU
        have h2 : Mall k t = ((s₁ + s₂).map (· ^ k)).sum := by rw [hMall_eq k t htU, hs_add]
        rw [h1, h2, Multiset.map_add, Multiset.sum_add]; ring
      have hq₁ : monicCoeffPoly (c₁ t) = (s₁.map fun z ↦ X - C z).prod := by
        rw [monicCoeffPoly_eq_monicOfCoeff, ← TauCeti.newtonPolynomial_eq_monicOfCoeff, hM₁,
          ← hs₁_card, TauCeti.newtonPolynomial_sum_map_pow]
      have hq₂ : monicCoeffPoly (c₂ t) = (s₂.map fun z ↦ X - C z).prod := by
        rw [monicCoeffPoly_eq_monicOfCoeff, ← TauCeti.newtonPolynomial_eq_monicOfCoeff, hM₂,
          ← hs₂_card, TauCeti.newtonPolynomial_sum_map_pow]
      rw [hq₁, hq₂, ← Multiset.prod_add, ← Multiset.map_add, hs_add, ← monicCoeffPoly_eq_prod_roots]
    calc monicCoeffPoly (c t) = monicCoeffPoly (c₁ t) * monicCoeffPoly (c₂ t) := hsplit.symm
      _ = (∏ i : Fin d₁, (X - C (r₁ i t))) * (∏ i : Fin (d - d₁), (X - C (r₂ i t))) := by
          rw [hr₁_prod t ht, hr₂_prod t ht]
      _ = ∏ k : Fin (d₁ + (d - d₁)),
            (X - C (Fin.addCases (motive := fun _ ↦ ℝ → ℂ) r₁ r₂ k t)) := by
          rw [Fin.prod_univ_add]
          congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
          · rw [Fin.addCases_left]
          · rw [Fin.addCases_right]
      _ = ∏ j : Fin d,
            (X - C (Fin.addCases (motive := fun _ ↦ ℝ → ℂ) r₁ r₂ (e.symm j) t)) :=
          (Equiv.prod_comp e.symm
            (fun k ↦ X - C (Fin.addCases (motive := fun _ ↦ ℝ → ℂ) r₁ r₂ k t))).symm

/-- Antitone exhaustion from an interior basepoint `x₀ ∈ S` toward `sInf S` inside a
bounded-below order-connected set `S`. -/
private theorem exists_antitone_exhaustion {S : Set ℝ} (hSne : S.Nonempty) (hSord : S.OrdConnected)
    (hSbdd : BddBelow S) {x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    ∃ l : ℕ → ℝ, l 0 = x₀ ∧ Antitone l ∧ (∀ n, l n ∈ S) ∧
      ∀ t ∈ S, ∃ n : ℕ, ∃ ρ > 0, ∀ y ∈ S ∩ Metric.ball t ρ, l n ≤ y := by
  classical
  let α : ℝ := sInf S
  have hα_le_x₀ : α ≤ x₀ := csInf_le hSbdd hx₀
  let l : ℕ → ℝ := fun n ↦
    if n = 0 then x₀ else if α ∈ S then α else α + (x₀ - α) / (n + 1 : ℝ)
  refine ⟨l, rfl, antitone_nat_of_succ_le fun n ↦ ?_, fun n ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · dsimp [l]; split_ifs <;> linarith
    · dsimp [l]; simp only [↓reduceIte, hn]; split_ifs
      · exact le_rfl
      · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
        have hdiv := div_le_div_of_nonneg_left (sub_nonneg.2 hα_le_x₀) hn1 hle
        push_cast at hdiv ⊢; linarith
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa [l] using hx₀
    · dsimp [l]; simp only [hn, ↓reduceIte]; split_ifs with hα
      · exact hα
      · have hα_lt : α < x₀ := lt_of_le_of_ne hα_le_x₀ fun h ↦ hα (h ▸ hx₀)
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn1 : (1 : ℝ) < (n : ℝ) + 1 := by
          have : 0 < n := Nat.pos_of_ne_zero hn
          exact_mod_cast Nat.succ_lt_succ this
        have hgt : α < α + (x₀ - α) / (n + 1 : ℝ) :=
          lt_add_of_pos_right α (div_pos (sub_pos.2 hα_lt) hn_pos)
        have hlt : α + (x₀ - α) / (n + 1 : ℝ) < x₀ := by
          have hdiv : (x₀ - α) / ((n : ℝ) + 1) < x₀ - α := (div_lt_iff₀ hn_pos).2 (by nlinarith)
          linarith
        obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hSne hgt
        exact hSord.out hyS hx₀ ⟨hylt.le, hlt.le⟩
  · rcases eq_or_lt_of_le (csInf_le hSbdd ht) with hαt | hαt
    · refine ⟨1, 1, zero_lt_one, fun y hy ↦ ?_⟩
      have hαS : α ∈ S := by simpa only [α, ← hαt] using ht
      simpa only [l, one_ne_zero, ↓reduceIte, hαS] using csInf_le hSbdd hy.1
    · have hex : ∃ n₁ : ℕ, l n₁ < t := by
        by_cases hαS : α ∈ S
        · exact ⟨1, by simpa [l, hαS] using hαt⟩
        · obtain ⟨N, hN⟩ := exists_nat_gt ((x₀ - α) / (t - α))
          refine ⟨N + 1, ?_⟩
          dsimp [l]; simp only [↓reduceIte, hαS]
          have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) + 1 := by positivity
          have hN1 : (x₀ - α) / (t - α) < ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
          have hdiv : (x₀ - α) / (((N + 1 : ℕ) : ℝ) + 1) < t - α :=
            (div_lt_iff₀ hden).2 ((div_lt_iff₀ (sub_pos.2 hαt)).1 hN1 |>.trans_eq (mul_comm _ _))
          push_cast at hdiv ⊢; linarith
      obtain ⟨n₁, hn₁⟩ := hex
      refine ⟨n₁, t - l n₁, sub_pos.2 hn₁, fun y hy ↦ ?_⟩
      have hdist := hy.2
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hdist; linarith

/-- Exhaustion of a nonempty bounded order-connected subset `S` across compact subintervals yields
a single continuous root family on all of `S`. -/
private theorem exists_continuousOn_roots_of_ordConnected {d : ℕ} (c : ℝ → Fin d → ℂ)
    {S : Set ℝ} (hSne : S.Nonempty) (hSord : S.OrdConnected) (hSbdd : BddBelow S ∧ BddAbove S)
    (hlocal : ∀ u v : ℝ, u ≤ v → Set.Icc u v ⊆ S →
      ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) (Set.Icc u v)) ∧
        ∀ t ∈ Set.Icc u v, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t))) :
    ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) S) ∧
      ∀ t ∈ S, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
  classical
  let x₀ : ℝ := hSne.some
  have hx₀ : x₀ ∈ S := hSne.some_mem
  obtain ⟨l, hl0, hl_anti, hl_mem, hl_nbhd⟩ := exists_antitone_exhaustion hSne hSord hSbdd.1 hx₀
  let Sneg : Set ℝ := Neg.neg '' S
  have hSneg_ne : Sneg.Nonempty := ⟨-x₀, x₀, hx₀, rfl⟩
  have hSneg_ord : Sneg.OrdConnected := ⟨by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ y hy
    refine ⟨-y, hSord.out hb ha ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg y⟩⟩
  have hSneg_bdd : BddBelow Sneg := by
    obtain ⟨B, hB⟩ := hSbdd.2
    exact ⟨-B, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hB hy)⟩
  obtain ⟨l', hl'0, hl'_anti, hl'_mem, hl'_nbhd⟩ :=
    exists_antitone_exhaustion hSneg_ne hSneg_ord hSneg_bdd ⟨x₀, hx₀, rfl⟩
  let m : ℕ → ℝ := fun n ↦ -l' n
  have hm_mono : Monotone m := fun _ _ h ↦ neg_le_neg (hl'_anti h)
  have hm_mem : ∀ n, m n ∈ S := fun n ↦ by
    obtain ⟨y, hy, hy_eq⟩ := hl'_mem n
    have hm_eq : m n = y := by dsimp [m]; linarith
    exact hm_eq ▸ hy
  obtain ⟨R, hR_cont, hR_prod, hR_coh⟩ := exists_coherent_roots_of_nested_Icc c (l := l) (m := m)
    (by simp [m, hl0, hl'0]) hl_anti hm_mono
    (fun n ↦ hlocal (l (n + 1)) (l n) (hl_anti (Nat.le_succ n)) fun _ ht ↦
      hSord.out (hl_mem (n + 1)) (hl_mem n) ht)
    (fun n ↦ hlocal (m n) (m (n + 1)) (hm_mono (Nat.le_succ n)) fun _ ht ↦
      hSord.out (hm_mem n) (hm_mem (n + 1)) ht)
  have hnbhd : ∀ t ∈ S, ∃ n : ℕ, ∃ ρ > 0, S ∩ Metric.ball t ρ ⊆ Set.Icc (l n) (m n) := by
    intro t ht
    obtain ⟨n₁, ρ₁, hρ₁, h1⟩ := hl_nbhd t ht
    obtain ⟨n₂, ρ₂, hρ₂, h2⟩ := hl'_nbhd (-t) ⟨t, ht, rfl⟩
    refine ⟨max n₁ n₂, min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun y hy ↦ ⟨?_, ?_⟩⟩
    · exact (hl_anti (le_max_left n₁ n₂)).trans
        (h1 y ⟨hy.1, Metric.ball_subset_ball (min_le_left _ _) hy.2⟩)
    · have hy_neg : -y ∈ Sneg ∩ Metric.ball (-t) ρ₂ := by
        refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
        simpa only [Metric.mem_ball, dist_neg_neg] using
          Metric.ball_subset_ball (min_le_right _ _) hy.2
      have hle := h2 (-y) hy_neg
      exact (le_neg_of_le_neg hle).trans (hm_mono (le_max_right n₁ n₂))
  have hmem_Icc : ∀ t ∈ S, ∃ n : ℕ, t ∈ Set.Icc (l n) (m n) := fun t ht ↦ by
    obtain ⟨n, ρ, hρ, hsub⟩ := hnbhd t ht
    exact ⟨n, hsub ⟨ht, Metric.mem_ball_self hρ⟩⟩
  let r : Fin d → ℝ → ℂ := fun j t ↦
    if ht : t ∈ S then R (Classical.choose (hmem_Icc t ht)) j t else 0
  have hr_eq : ∀ n j, ∀ t ∈ Set.Icc (l n) (m n), r j t = R n j t := fun n j t ht ↦ by
    have htS : t ∈ S := hSord.out (hl_mem n) (hm_mem n) ht
    dsimp [r]; rw [dite_eq_left htS]
    let n' := Classical.choose (hmem_Icc t htS)
    have hn' : t ∈ Set.Icc (l n') (m n') := Classical.choose_spec (hmem_Icc t htS)
    exact (hR_coh (le_max_right n n') j t hn').symm.trans (hR_coh (le_max_left n n') j t ht)
  refine ⟨r, fun j t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨n, ρ, hρ, hsub⟩ := hnbhd t ht
    have hcont : ContinuousWithinAt (R n j) (S ∩ Metric.ball t ρ) t :=
      (hR_cont n j t (hsub ⟨ht, Metric.mem_ball_self hρ⟩)).mono hsub
    have hcont_r : ContinuousWithinAt (r j) (S ∩ Metric.ball t ρ) t :=
      hcont.congr (fun s hs ↦ hr_eq n j s (hsub hs))
        (hr_eq n j t (hsub ⟨ht, Metric.mem_ball_self hρ⟩))
    exact hcont_r.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin S (Metric.ball_mem_nhds t hρ))
  · obtain ⟨n, hn⟩ := hmem_Icc t ht
    simpa only [hr_eq n _ t hn] using hR_prod n t hn

/-- Closedness of the coincidence locus where `monicCoeffPoly (c t)` equals `(X - C (μ t)) ^ d`. -/
private theorem isClosed_coincidenceLocus {d : ℕ} {a b : ℝ} (c : ℝ → Fin d → ℂ)
    (hc : ContinuousOn c (Set.Icc a b)) (μ : ℝ → ℂ) (hμ : ContinuousOn μ (Set.Icc a b)) :
    IsClosed {t ∈ Set.Icc a b | monicCoeffPoly (c t) = (X - C (μ t)) ^ d} := by
  let q : ℝ → Fin d → ℂ := fun t i ↦ ((X - C (μ t)) ^ d).coeff (i : ℕ)
  have hq_cont : ContinuousOn q (Set.Icc a b) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    have hpow : ∀ z : ℂ, ((X - C z) ^ d).coeff (i : ℕ) =
        (∏ _ : Fin d, (X - C z)).coeff (i : ℕ) := fun z ↦ by simp
    simp_rw [q, hpow]
    exact ((TauCeti.Polynomial.continuous_coeff_prod_X_sub_C Finset.univ (i : ℕ)).comp
      (continuous_pi fun _ ↦ continuous_id)).comp_continuousOn hμ
  have hE_eq : {t ∈ Set.Icc a b | monicCoeffPoly (c t) = (X - C (μ t)) ^ d} =
      Set.Icc a b ∩ (fun t ↦ (c t, q t)) ⁻¹' Set.diagonal (Fin d → ℂ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · ext i; rw [← coeff_monicCoeffPoly_of_lt (c t) i.isLt, h]
    · exact monicCoeffPoly_eq_of_forall_coeff_eq ((monic_X_sub_C (μ t)).pow d)
        (((monic_X_sub_C (μ t)).natDegree_pow d).trans (by simp))
        fun i ↦ congrFun h.symm i
  rw [hE_eq]
  exact (hc.prodMk hq_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal

end Helpers

section MainTheorems

/-- **Kato's 1D continuous root selection on a compact interval**: any continuous family
`c : ℝ → Fin d → ℂ` on `[a, b]` admits `d` continuous functions `r : Fin d → ℝ → ℂ` on `[a, b]`
such that `monicCoeffPoly (c t) = ∏ j, (X - C (r j t))` for all `t ∈ [a, b]`. -/
theorem exists_continuousOn_roots_of_monicCoeffPoly {d : ℕ} {a b : ℝ}
    (c : ℝ → Fin d → ℂ) (hc : ContinuousOn c (Set.Icc a b)) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j : Fin d, ContinuousOn (r j) (Set.Icc a b)) ∧
      ∀ t ∈ Set.Icc a b,
        monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
  classical
  induction d using Nat.strong_induction_on generalizing a b with
  | _ d ih =>
    rcases lt_or_ge d 2 with hd2 | hd2
    · interval_cases d
      · refine ⟨Fin.elim0, fun j ↦ j.elim0, fun t _ ↦ ?_⟩; simp [monicCoeffPoly_def]
      · refine ⟨fun _ t ↦ -c t 0, fun _ ↦ ((continuous_apply 0).comp_continuousOn hc).neg,
          fun t _ ↦ ?_⟩; simp [monicCoeffPoly_def, sub_neg_eq_add]
    · by_cases hab : a ≤ b
      swap
      · have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hab)
        refine ⟨fun _ _ ↦ 0, fun _ ↦ by rw [hemp]; exact continuousOn_empty _, fun t ht ↦ ?_⟩
        rw [hemp] at ht; exact False.elim ht
      let μ : ℝ → ℂ := fun t ↦ -(c t ⟨d - 1, by omega⟩) / (d : ℂ)
      have hμ_cont : ContinuousOn μ (Set.Icc a b) :=
        (((continuous_apply ⟨d - 1, by omega⟩).comp_continuousOn hc).neg).div_const _
      let E : Set ℝ := {t ∈ Set.Icc a b | monicCoeffPoly (c t) = (X - C (μ t)) ^ d}
      have hE_closed : IsClosed E := isClosed_coincidenceLocus c hc μ hμ_cont
      let U : Set ℝ := Set.Icc a b \ E
      have hcomp_roots : ∀ K : Set ℝ,
          K.Nonempty → K.OrdConnected → K ⊆ U →
          ∃ r : Fin d → ℝ → ℂ, (∀ j, ContinuousOn (r j) K) ∧
            ∀ t ∈ K, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
        intro K hKne hKord hKU
        have hKbdd : BddBelow K ∧ BddAbove K :=
          ⟨⟨a, fun t ht ↦ (hKU ht).1.1⟩, ⟨b, fun t ht ↦ (hKU ht).1.2⟩⟩
        refine exists_continuousOn_roots_of_ordConnected c hKne hKord hKbdd fun u v huv hsub ↦ ?_
        refine exists_continuousOn_roots_of_local c huv fun t₀ ht₀ ↦ ?_
        have ht₀U : t₀ ∈ U := hKU (hsub ht₀)
        obtain ⟨δ, hδ_pos, hδ⟩ := exists_continuousOn_roots_local_split hd2
          (fun m hm {_ _} c' hc' ↦ ih m hm c' hc') c hc ht₀U.1
          fun heq ↦ ht₀U.2 ⟨ht₀U.1, heq⟩
        exact ⟨δ, hδ_pos, fun x y hxy ↦ hδ x y (hxy.trans fun t ht ↦ ⟨(hKU (hsub ht.1)).1, ht.2⟩)⟩
      let compRoots : Set ℝ → Fin d → ℝ → ℂ := fun K ↦
        if hK : K.Nonempty ∧ K.OrdConnected ∧ K ⊆ U then
          Classical.choose (hcomp_roots K hK.1 hK.2.1 hK.2.2)
        else fun _ _ ↦ 0
      have hcomp_spec : ∀ t ∈ U,
          (∀ j, ContinuousOn (compRoots (connectedComponentIn U t) j)
            (connectedComponentIn U t)) ∧
          ∀ s ∈ connectedComponentIn U t,
            monicCoeffPoly (c s) =
              ∏ j : Fin d, (X - C (compRoots (connectedComponentIn U t) j s)) := by
        intro t htU
        have hCne : (connectedComponentIn U t).Nonempty := ⟨t, mem_connectedComponentIn htU⟩
        have hCord : (connectedComponentIn U t).OrdConnected :=
          isPreconnected_iff_ordConnected.1 isPreconnected_connectedComponentIn
        have hCU : connectedComponentIn U t ⊆ U := connectedComponentIn_subset U t
        have hspec := Classical.choose_spec (hcomp_roots _ hCne hCord hCU)
        have hcomp_eq : compRoots (connectedComponentIn U t) =
            Classical.choose (hcomp_roots _ hCne hCord hCU) :=
          dite_eq_left ⟨hCne, hCord, hCU⟩
        simpa only [hcomp_eq] using hspec
      let r : Fin d → ℝ → ℂ := fun j t ↦
        if ht : t ∈ U then compRoots (connectedComponentIn U t) j t else μ t
      refine ⟨r, fun j t₀ ht₀ ↦ ?_, fun t ht ↦ ?_⟩
      · by_cases ht₀U : t₀ ∈ U
        · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hE_closed.isOpen_compl t₀ ht₀U.2
          let S : Set ℝ := Set.Icc a b ∩ Metric.ball t₀ ρ
          have hS_ord : S.OrdConnected := Set.ordConnected_Icc.inter
            (by rw [Real.ball_eq_Ioo]; exact Set.ordConnected_Ioo)
          have hS_sub : S ⊆ U := fun s hs ↦ ⟨hs.1, hρ_sub hs.2⟩
          have hS_comp : S ⊆ connectedComponentIn U t₀ :=
            (isPreconnected_iff_ordConnected.2 hS_ord).subset_connectedComponentIn
              ⟨ht₀, Metric.mem_ball_self hρ_pos⟩ hS_sub
          have heq_S : Set.EqOn (r j) (compRoots (connectedComponentIn U t₀) j) S := fun s hs ↦ by
            change (if ht : s ∈ U then compRoots (connectedComponentIn U s) j s else μ s) = _
            rw [dite_eq_left (hS_sub hs), ← connectedComponentIn_eq (hS_comp hs)]
          have hcont_C := (hcomp_spec t₀ ht₀U).1 j t₀ (mem_connectedComponentIn ht₀U)
          have hcont_S : ContinuousWithinAt (r j) S t₀ :=
            (hcont_C.mono hS_comp).congr heq_S (heq_S ⟨ht₀, Metric.mem_ball_self hρ_pos⟩)
          exact hcont_S.mono_of_mem_nhdsWithin
            (inter_mem_nhdsWithin (Set.Icc a b) (Metric.ball_mem_nhds t₀ hρ_pos))
        · have ht₀E : t₀ ∈ E := by by_contra hnot; exact ht₀U ⟨ht₀, hnot⟩
          have hr₀ : r j t₀ = μ t₀ := dite_eq_right ht₀U
          rw [Metric.continuousWithinAt_iff, hr₀]
          intro ε hε
          have hroots₀ : (monicCoeffPoly (c t₀)).roots = Multiset.replicate d (μ t₀) := by
            rw [ht₀E.2, roots_pow, roots_X_sub_C, Multiset.nsmul_singleton]
          have hsep : ∀ z ∈ (monicCoeffPoly (c t₀)).roots,
              ∀ w ∈ (monicCoeffPoly (c t₀)).roots, z ≠ w → 2 * ε ≤ ‖z - w‖ := by
            intro z hz w hw hzw
            rw [hroots₀, Multiset.mem_replicate] at hz hw
            exact absurd (hz.2.trans hw.2.symm) hzw
          obtain ⟨δc, hδc_pos, hδc⟩ :=
            (monicCoeffPoly_monic (c t₀)).exists_countP_roots_mem_ball_eq_rootMultiplicity hε hsep
          rw [natDegree_monicCoeffPoly] at hδc
          obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.1 (hμ_cont t₀ ht₀) ε hε
          obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.1 (hc t₀ ht₀) δc hδc_pos
          refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht hdist ↦ ?_⟩
          by_cases htU : t ∈ U
          · have hprod : monicCoeffPoly (c t) = ∏ k : Fin d, (X - C (r k t)) := by
              have hp := (hcomp_spec t htU).2 t (mem_connectedComponentIn htU)
              have hr_eq_t : ∀ k, r k t = compRoots (connectedComponentIn U t) k t :=
                fun k ↦ dite_eq_left htU
              simpa only [hr_eq_t] using hp
            have hroot_mem : r j t ∈ (monicCoeffPoly (c t)).roots := by
              rw [mem_roots (monicCoeffPoly_ne_zero _), IsRoot.def, hprod, eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
            have hcoeff : ∀ i < d, ‖(monicCoeffPoly (c t)).coeff i -
                (monicCoeffPoly (c t₀)).coeff i‖ < δc := fun i hi ↦ by
              rw [coeff_monicCoeffPoly_of_lt _ hi, coeff_monicCoeffPoly_of_lt _ hi]
              have hdt := hδ₂ ht (hdist.trans_le (min_le_right _ _))
              rw [dist_pi_lt_iff hδc_pos] at hdt
              simpa only [dist_eq_norm] using hdt ⟨i, hi⟩
            obtain ⟨-, hball⟩ := hδc (monicCoeffPoly (c t)) (monicCoeffPoly_monic _)
              (natDegree_monicCoeffPoly _) hcoeff
            obtain ⟨z, hz, hwz⟩ := hball (r j t) hroot_mem
            rw [hroots₀, Multiset.mem_replicate] at hz
            simpa only [dist_eq_norm, hz.2] using hwz
          · dsimp [r]; rw [ite_eq_right htU]
            exact hδ₁ ht (hdist.trans_le (min_le_left _ _))
      · by_cases htU : t ∈ U
        · have hr_eq : ∀ j, r j t = compRoots (connectedComponentIn U t) j t :=
            fun j ↦ dite_eq_left htU
          simpa only [hr_eq] using (hcomp_spec t htU).2 t (mem_connectedComponentIn htU)
        · have htE : t ∈ E := by by_contra hnot; exact htU ⟨ht, hnot⟩
          have hr_eq : ∀ j, r j t = μ t := fun j ↦ dite_eq_right htU
          simpa only [hr_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using htE.2

/-- **Kato's 1D continuous root selection for an arbitrary monic family on `[a, b]`**: if
`p : ℝ → ℂ[X]` is monic of constant degree `d` on `[a, b]` and its coefficients of index `< d`
are continuous on `[a, b]`, then `p` admits `d` continuous root branches on `[a, b]`. -/
theorem exists_continuousOn_roots_of_monic {d : ℕ} {a b : ℝ} (p : ℝ → ℂ[X])
    (hp : ∀ t ∈ Set.Icc a b, (p t).Monic ∧ (p t).natDegree = d)
    (hc : ∀ i < d, ContinuousOn (fun t ↦ (p t).coeff i) (Set.Icc a b)) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j : Fin d, ContinuousOn (r j) (Set.Icc a b)) ∧
      ∀ t ∈ Set.Icc a b, p t = ∏ j : Fin d, (X - C (r j t)) := by
  let c : ℝ → Fin d → ℂ := fun t i ↦ (p t).coeff i
  have hc_cont : ContinuousOn c (Set.Icc a b) := continuousOn_pi.2 fun i ↦ hc i i.isLt
  obtain ⟨r, hr_cont, hr_prod⟩ := exists_continuousOn_roots_of_monicCoeffPoly c hc_cont
  refine ⟨r, hr_cont, fun t ht ↦ ?_⟩
  have hpt : monicCoeffPoly (c t) = p t :=
    monicCoeffPoly_eq_of_forall_coeff_eq (hp t ht).1 (hp t ht).2 fun _ ↦ rfl
  exact hpt ▸ hr_prod t ht

/-- **Kato's 1D continuous root selection on `ℝ`**: any continuous family `c : ℝ → Fin d → ℂ` on
all of `ℝ` admits `d` globally continuous functions `r : Fin d → ℝ → ℂ` factoring
`monicCoeffPoly (c t)` at every `t : ℝ`. -/
theorem exists_continuous_roots_of_monicCoeffPoly {d : ℕ}
    (c : ℝ → Fin d → ℂ) (hc : Continuous c) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j : Fin d, Continuous (r j)) ∧
      ∀ t : ℝ, monicCoeffPoly (c t) = ∏ j : Fin d, (X - C (r j t)) := by
  let l : ℕ → ℝ := fun n ↦ -(n : ℝ)
  let m : ℕ → ℝ := fun n ↦ (n : ℝ)
  obtain ⟨R, hR_cont, hR_prod, hR_coh⟩ := exists_coherent_roots_of_nested_Icc c (l := l) (m := m)
    (by simp [l, m]) (fun _ _ h ↦ neg_le_neg (Nat.cast_le.2 h)) (fun _ _ h ↦ Nat.cast_le.2 h)
    (fun _ ↦ exists_continuousOn_roots_of_monicCoeffPoly c hc.continuousOn)
    (fun _ ↦ exists_continuousOn_roots_of_monicCoeffPoly c hc.continuousOn)
  let N (t : ℝ) : ℕ := Nat.floor |t| + 1
  have hN_mem : ∀ t : ℝ, t ∈ Set.Ioo (l (N t)) (m (N t)) := fun t ↦ by
    have hlt : |t| < (N t : ℝ) := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one |t|
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  let r : Fin d → ℝ → ℂ := fun j t ↦ R (N t) j t
  have hr_eq : ∀ (n : ℕ) (j : Fin d), ∀ t ∈ Set.Icc (l n) (m n), r j t = R n j t :=
    fun n j t ht ↦ (hR_coh (le_max_right n (N t)) j t
      ⟨(hN_mem t).1.le, (hN_mem t).2.le⟩).symm.trans (hR_coh (le_max_left n (N t)) j t ht)
  refine ⟨r, fun j ↦ continuous_iff_continuousAt.2 fun t₀ ↦ ?_,
    fun t ↦ hR_prod (N t) t ⟨(hN_mem t).1.le, (hN_mem t).2.le⟩⟩
  have hcont := (hR_cont (N t₀) j).continuousAt (Icc_mem_nhds (hN_mem t₀).1 (hN_mem t₀).2)
  exact hcont.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (hN_mem t₀))
    fun s hs ↦ (hr_eq (N t₀) j s ⟨hs.1.le, hs.2.le⟩).symm)

/-- **Kato's 1D continuous root selection for an arbitrary monic family on `ℝ`**: if `p : ℝ → ℂ[X]`
is monic of constant degree `d` everywhere on `ℝ` and its coefficients of index `< d` are
continuous on `ℝ`, then `p` admits `d` globally continuous root branches on `ℝ`. -/
theorem exists_continuous_roots_of_monic {d : ℕ} (p : ℝ → ℂ[X])
    (hp : ∀ t : ℝ, (p t).Monic ∧ (p t).natDegree = d)
    (hc : ∀ i < d, Continuous fun t ↦ (p t).coeff i) :
    ∃ r : Fin d → ℝ → ℂ,
      (∀ j : Fin d, Continuous (r j)) ∧
      ∀ t : ℝ, p t = ∏ j : Fin d, (X - C (r j t)) := by
  let c : ℝ → Fin d → ℂ := fun t i ↦ (p t).coeff i
  have hc_cont : Continuous c := continuous_pi fun i ↦ hc i i.isLt
  obtain ⟨r, hr_cont, hr_prod⟩ := exists_continuous_roots_of_monicCoeffPoly c hc_cont
  refine ⟨r, hr_cont, fun t ↦ ?_⟩
  have hpt : monicCoeffPoly (c t) = p t :=
    monicCoeffPoly_eq_of_forall_coeff_eq (hp t).1 (hp t).2 fun _ ↦ rfl
  exact hpt ▸ hr_prod t

end MainTheorems

section Witnesses

/-- **Quadratic coalescence witness**: the continuous family `t ↦ X ^ 2 - t ^ 2` admits global
continuous root branches `t ↦ t` and `t ↦ -t` across the double-root coalescence at `t = 0`. -/
theorem monicCoeffPoly_quadratic_coalescence :
    (∀ j : Fin 2, Continuous fun t : ℝ ↦ (![(t : ℂ), -(t : ℂ)] j)) ∧
    ∀ t : ℝ, monicCoeffPoly ![-(t : ℂ) ^ 2, 0] =
      ∏ j : Fin 2, (X - C (![(t : ℂ), -(t : ℂ)] j)) := by
  refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
  · fin_cases j <;> fun_prop
  · rw [monicCoeffPoly_def, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      mul_one, pow_one, map_zero, zero_mul, add_zero, map_neg, map_pow]
    ring

/-- **Degree-2 constant/linear branch separation witness**: the family
`t ↦ X ^ 2 - (1 + t) X + t` admits global continuous root branches `t ↦ 1` and `t ↦ t`,
crossing at `t = 1` and separating for `t ≠ 1`. -/
theorem monicCoeffPoly_linear_separation :
    (∀ j : Fin 2, Continuous fun t : ℝ ↦ (![(1 : ℂ), (t : ℂ)] j)) ∧
    ∀ t : ℝ, monicCoeffPoly ![(t : ℂ), -(1 + (t : ℂ))] =
      ∏ j : Fin 2, (X - C (![(1 : ℂ), (t : ℂ)] j)) := by
  refine ⟨fun j ↦ ?_, fun t ↦ ?_⟩
  · fin_cases j <;> fun_prop
  · rw [monicCoeffPoly_def, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      mul_one, pow_one, map_neg, map_add, map_one]
    ring

end Witnesses

end Polynomial

namespace Complex

/-- **1D real parameter vs `ℂ^2` monodromy obstruction**: along the periodic loop
`γ(t) = (-e^{it}, 0)` used in `Complex.not_exists_continuous_rootSelector`, the polynomial
`X ^ 2 - e^{it}` admits global continuous root branches `±e^{it/2}` on `ℝ`, which exchange
branches over one period `2π` (`r 0 (2π) = -r 0 0`), explaining why no continuous selector descends
to `ℂ^2`. -/
theorem monicCoeffPoly_exp_loop_roots :
    let r : Fin 2 → ℝ → ℂ := fun j t ↦
      ![Complex.exp (Complex.I * (t : ℂ) / 2), -Complex.exp (Complex.I * (t : ℂ) / 2)] j
    (∀ j : Fin 2, Continuous (r j)) ∧
    (∀ t : ℝ, Polynomial.monicCoeffPoly ![-Complex.exp (Complex.I * (t : ℂ)), 0] =
      ∏ j : Fin 2, (Polynomial.X - Polynomial.C (r j t))) ∧
    r 0 (2 * Real.pi) = -r 0 0 := by
  intro r
  refine ⟨fun j ↦ ?_, fun t ↦ ?_, ?_⟩
  · fin_cases j
    · dsimp [r]; fun_prop
    · dsimp [r]; fun_prop
  · rw [Polynomial.monicCoeffPoly_def, Fin.sum_univ_two, Fin.prod_univ_two]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      mul_one, pow_one, map_zero, zero_mul, add_zero, map_neg]
    have hsq : Complex.exp (Complex.I * (t : ℂ) / 2) *
        Complex.exp (Complex.I * (t : ℂ) / 2) = Complex.exp (Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc Polynomial.X ^ 2 + -Polynomial.C (Complex.exp (Complex.I * (t : ℂ)))
        = Polynomial.X ^ 2 - Polynomial.C (Complex.exp (Complex.I * (t : ℂ))) :=
          (sub_eq_add_neg _ _).symm
      _ = (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (t : ℂ) / 2))) *
          (Polynomial.X - -Polynomial.C (Complex.exp (Complex.I * (t : ℂ) / 2))) := by
          rw [← hsq, map_mul]; ring
  · dsimp [r]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_zero, zero_div, Complex.exp_zero]
    have hpi : Complex.I * (2 * (Real.pi : ℂ)) / 2 = Real.pi * Complex.I := by ring
    rw [hpi, Complex.exp_pi_mul_I]

/-- **Sharpness of `C^0` regularity**: for `t ↦ X ^ 2 - t`, global continuous root branches exist
on `ℝ` by `Polynomial.exists_continuous_roots_of_monicCoeffPoly`, yet no root selector
`f : ℝ → ℂ` for `X ^ 2 - t` is differentiable at `t = 0`. -/
theorem not_differentiableAt_zero_root_of_sq_sub {f : ℝ → ℂ}
    (hf : ∀ t : ℝ, (Polynomial.monicCoeffPoly ![-(t : ℂ), 0]).IsRoot (f t)) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro hdiff
  have hsq : ∀ t : ℝ, (f t) ^ 2 = (t : ℂ) := fun t ↦ by
    have h := hf t
    rw [Polynomial.IsRoot.def, Polynomial.eval_monicCoeffPoly, Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero,
      mul_one, zero_mul, add_zero] at h
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h)
  have hf0 : f 0 = 0 := by
    have h0 := hsq 0
    simpa only [Complex.ofReal_zero, sq_eq_zero_iff] using h0
  have hd_lhs0 : HasDerivAt (fun t : ℝ ↦ (f t) ^ 2) 0 0 := by
    simpa [hf0] using (hdiff.hasDerivAt.fun_pow 2)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hfun : (fun t : ℝ ↦ (f t) ^ 2) = fun t : ℝ ↦ (t : ℂ) := funext hsq
  rw [hfun] at hd_lhs0
  exact zero_ne_one (hd_lhs0.unique hd_rhs)

end Complex
