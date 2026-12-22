module

public import PaperLib.NumberTheory.Equidistribution.TorusOrbit

import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import PaperLib.NumberTheory.Equidistribution.AlgebraicRootEnergy
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Bilu's Equidistribution Theorem for Small Points on Algebraic Tori

This module proves Bilu's qualitative equidistribution theorem for strict sequences of small
algebraic points on multiplicative tori $(\mathbb{C}^\times)^\iota$ (Y. Bilu, *Duke Math. J.*
**89** (1997), no. 3, 465–476, Theorem 2.1) under standard Lean axioms, together with unconditional
special cases, sharpness counterexamples, and measure-theoretic, polyannulus, and low-dimensional
corollaries:

- **One-dimensional Haar & torsion-height bridges**:
  `torusLogHeight_eq_zero_of_pow_eq_one`, `torusAverage_fin_one`, and
  `torusAverage_fin_one_eq_intervalIntegral`.
- **Direct low-dimensional base cases**:
  1. `bilu_equidistribution_of_isEmpty`: equidistribution on zero-dimensional tori (`[IsEmpty ι]`);
  2. `isStrictTorusSeq_prime_rootsOfUnity`, `torusLogHeight_prime_rootsOfUnity`, and
     `bilu_equidistribution_prime_rootsOfUnity`: equidistribution of primitive prime roots of unity
     $\exp(2\pi i / p_n)$ ($p_n \to \infty$) proved directly via cyclotomic irreducibility over
     $\mathbb{Q}$ and uniform-continuity Riemann-sum convergence on $[0, 1]$.
- **Hypothesis-sharpness counterexamples**:
  1. `exists_strict_nonSmallHeight_not_equidistributed`: a strict sequence in $\mathbb{C}^\times$
     failing `torusLogHeight → 0` whose Galois orbit averages fail to converge to `torusAverage` on
     a compactly supported continuous observable;
  2. `exists_smallHeight_nonStrict_not_equidistributed`: a sequence in $(\mathbb{C}^\times)^2$ of
     height $0$ and orbit cardinality tending to $\infty$ failing `IsStrictTorusSeq` whose Galois
     orbit averages fail to converge to `torusAverage` on a compactly supported continuous
     observable.
- **Bilu's equidistribution theorem and corollaries (all under standard Lean axioms)**:
  `bilu_equidistribution` (proved via Laurent-monomial height bounds, Northcott–Kronecker degree
  divergence, Galois-orbit pushforward, radial concentration, Stone–Weierstrass on the compact
  unit torus, and the quantitative one-dimensional trigonometric-polynomial discrepancy bound),
  the probability-measure integral form `bilu_equidistribution_measure`, the Tietze–cutoff
  polyannulus extension `bilu_equidistribution_of_eventually_annulus` for observables continuous on
  a closed polyannulus $\{z \mid \forall i,\, r \le \|z_i\| \le R\}$, one-dimensional
  equidistribution `bilu_equidistribution_one_dim` (and its annulus variant
  `bilu_equidistribution_one_dim_of_eventually_annulus`), and two-dimensional power-pair
  equidistribution `bilu_equidistribution_pair_pow` (and its annulus variant
  `bilu_equidistribution_pair_pow_of_eventually_annulus`).

## Main declarations

- `TorusEquidistribution.bilu_equidistribution_of_isEmpty`,
  `TorusEquidistribution.bilu_equidistribution_prime_rootsOfUnity`: direct zero-dimensional and
  prime-root-of-unity base cases.
- `TorusEquidistribution.exists_strict_nonSmallHeight_not_equidistributed`,
  `TorusEquidistribution.exists_smallHeight_nonStrict_not_equidistributed`: hypothesis-sharpness
  counterexamples.
- `TorusEquidistribution.bilu_equidistribution`: Bilu's qualitative equidistribution theorem on
  $(\mathbb{C}^\times)^\iota$, proved unconditionally under standard Lean axioms.
- `TorusEquidistribution.bilu_equidistribution_measure`,
  `TorusEquidistribution.bilu_equidistribution_of_eventually_annulus`,
  `TorusEquidistribution.bilu_equidistribution_one_dim`,
  `TorusEquidistribution.bilu_equidistribution_pair_pow`: measure, polyannulus, one-dimensional,
  and two-dimensional power-pair corollaries.

## Source correspondence

- `sec:torus-bilu`: module overview of Bilu's equidistribution theorem and its base cases,
  sharpness witnesses, and corollaries.
- `prop:torus-bilu-preliminaries`: `TorusEquidistribution.torusLogHeight_eq_zero_of_pow_eq_one`,
  `TorusEquidistribution.torusAverage_fin_one`,
  `TorusEquidistribution.torusAverage_fin_one_eq_intervalIntegral`,
  `TorusEquidistribution.bilu_equidistribution_of_isEmpty`.
- `thm:torus-bilu-prime-roots`: `TorusEquidistribution.isStrictTorusSeq_prime_rootsOfUnity`,
  `TorusEquidistribution.torusLogHeight_prime_rootsOfUnity`,
  `TorusEquidistribution.bilu_equidistribution_prime_rootsOfUnity`.
- `prop:torus-bilu-sharpness`:
  `TorusEquidistribution.exists_strict_nonSmallHeight_not_equidistributed`,
  `TorusEquidistribution.exists_smallHeight_nonStrict_not_equidistributed`.
- `thm:torus-bilu-equidistribution`: `TorusEquidistribution.bilu_equidistribution`.
- `cor:torus-bilu-corollaries`: `TorusEquidistribution.bilu_equidistribution_measure`,
  `TorusEquidistribution.bilu_equidistribution_of_eventually_annulus`,
  `TorusEquidistribution.bilu_equidistribution_one_dim`,
  `TorusEquidistribution.bilu_equidistribution_one_dim_of_eventually_annulus`,
  `TorusEquidistribution.bilu_equidistribution_pair_pow`,
  `TorusEquidistribution.bilu_equidistribution_pair_pow_of_eventually_annulus`.

## References

- Y. Bilu, *Limit distribution of small points on algebraic tori*, Duke Math. J. **89** (1997),
  no. 3, 465–476, DOI `10.1215/S0012-7094-97-08921-3`.
- C. D'Andrea, M. Narváez-Clauss, and M. Sombra, *Quantitative equidistribution of Galois orbits of
  small points in the $N$-dimensional torus*, Algebra & Number Theory **11** (2017), no. 7,
  1627–1654, DOI `10.2140/ant.2017.11.1627`.
- C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361, DOI `10.1007/s00208-005-0726-3`.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (CC BY 4.0).
-/

public section

open Filter MeasureTheory Polynomial

namespace TorusEquidistribution

/-! ### Torsion heights, one-dimensional Haar integrals, and unconditional base cases -/

section BaseCases

/-- Any torsion tuple $\xi \in (\mathbb{C}^\times)^\iota$ satisfying $\xi^m = 1$ ($m > 0$) has
affine logarithmic Weil height $0$. -/
theorem torusLogHeight_eq_zero_of_pow_eq_one {ι : Type*} [Fintype ι] {ξ : ι → ℂ} {m : ℕ}
    (hm : 0 < m) (hξ : ξ ^ m = 1) :
    torusLogHeight ξ = 0 := by
  have h := torusLogHeight_pow ξ m
  rw [hξ, torusLogHeight_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- One-dimensional `torusAverage` on `Fin 1 → ℂ` reduces to integration against Haar probability
measure on `UnitAddCircle`. -/
theorem torusAverage_fin_one (φ : (Fin 1 → ℂ) → ℝ) :
    torusAverage φ = ∫ θ : UnitAddCircle, φ (fun _ ↦ (AddCircle.fourier 1 θ : ℂ)) := by
  rw [torusAverage_def, volume_pi]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
      volume (Measure.pi fun _ : Fin 1 ↦ (volume : Measure UnitAddCircle)) :=
    (measurePreserving_funUnique (volume : Measure UnitAddCircle) (Fin 1)).symm
  rw [← hmp.integral_comp']
  congr 1
  ext θ
  congr 1
  ext _
  simp [torusEmbed_apply]

/-- Interval-integral formula on $[0, 1]$ for one-dimensional `torusAverage`. -/
theorem torusAverage_fin_one_eq_intervalIntegral (φ : (Fin 1 → ℂ) → ℝ) :
    torusAverage φ =
      ∫ t in (0 : ℝ)..1, φ (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * t)) := by
  rw [torusAverage_fin_one]
  have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun b : UnitAddCircle ↦ φ (fun _ ↦ (AddCircle.fourier 1 b : ℂ)))
  rw [zero_add] at hpre
  rw [← hpre]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  ext _
  simp only [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  ring_nf

/-- **Unconditional Base Case 1 (empty index type).** When $\iota$ is empty, `galoisOrbitAverage`
converges unconditionally to `torusAverage` for every sequence $\xi$ and observable $\varphi$. -/
theorem bilu_equidistribution_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (ξ : ℕ → ι → ℂ) (φ : (ι → ℂ) → ℝ) :
    Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ) atTop (nhds (torusAverage φ)) := by
  have hconst : φ = fun _ ↦ φ isEmptyElim := by
    ext z
    exact congrArg φ (Subsingleton.elim z isEmptyElim)
  rw [hconst]
  simp only [galoisOrbitAverage_const, torusAverage_const]
  exact tendsto_const_nhds

private lemma isAlgebraic_prime_exp {p : ℕ} (hp : Nat.Prime p) :
    IsAlgebraic ℚ (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) := by
  have hprim := Complex.isPrimitiveRoot_exp p hp.ne_zero
  refine ⟨X ^ p - 1, X_pow_sub_C_ne_zero hp.pos 1, ?_⟩
  simp [hprim.pow_eq_one]

private lemma minpoly_prime_exp {p : ℕ} (hp : Nat.Prime p) :
    minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) =
      Polynomial.cyclotomic p ℚ := by
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))) p :=
    Complex.isPrimitiveRoot_exp p hp.ne_zero
  exact (hprim.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm

private lemma natDegree_minpoly_prime_exp {p : ℕ} (hp : Nat.Prime p) :
    (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)))).natDegree = p - 1 := by
  rw [minpoly_prime_exp hp, Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]

private lemma aroots_minpoly_prime_exp {p : ℕ} (hp : Nat.Prime p) :
    ((minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ)))).aroots ℂ).toFinset =
      (Finset.Ico 1 p).image
        (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / p : ℝ) : ℂ))) := by
  classical
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
  have hprim : IsPrimitiveRoot ω p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have halg : IsAlgebraic ℚ ω := isAlgebraic_prime_exp hp
  have hmin : minpoly ℚ ω = Polynomial.cyclotomic p ℚ := minpoly_prime_exp hp
  have hpow_eq : ∀ k : ℕ,
      ω ^ k = Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / p : ℝ) : ℂ)) := by
    intro k
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hinj : Set.InjOn (fun k : ℕ ↦ ω ^ k) (Finset.Ico 1 p : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hk₁_lt : k₁ < p := (Finset.mem_Ico.mp hk₁).2
    have hk₂_lt : k₂ < p := (Finset.mem_Ico.mp hk₂).2
    have hne0 : ω ≠ 0 := Complex.exp_ne_zero _
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hsub : ω ^ (k₂ - k₁) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero k₁ hne0)
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
      have hdvd : p ∣ (k₂ - k₁) := hprim.dvd_of_pow_eq_one (k₂ - k₁) hsub
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (by omega) hdvd
    · rfl
    · exfalso
      have hsub : ω ^ (k₁ - k₂) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero k₂ hne0)
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, heq]
      have hdvd : p ∣ (k₁ - k₂) := hprim.dvd_of_pow_eq_one (k₁ - k₂) hsub
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hgt) (by omega) hdvd
  have hsub : (Finset.Ico 1 p).image (fun k : ℕ ↦ ω ^ k) ⊆
      ((minpoly ℚ ω).aroots ℂ).toFinset := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
    have hcop : k.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk1 hk2)).symm
    have hprim_k : IsPrimitiveRoot (ω ^ k) p := hprim.pow_of_coprime k hcop
    rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    rw [hmin]
    have hmap : Polynomial.aeval (ω ^ k) (Polynomial.cyclotomic p ℚ) =
        Polynomial.eval (ω ^ k) (Polynomial.cyclotomic p ℂ) := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    rw [hmap]
    exact hprim_k.isRoot_cyclotomic hp.pos
  have hcard_roots : ((minpoly ℚ ω).aroots ℂ).toFinset.card = p - 1 := by
    have hnodup : ((minpoly ℚ ω).aroots ℂ).Nodup :=
      Polynomial.nodup_roots ((minpoly.irreducible halg.isIntegral).separable.map)
    rw [Multiset.toFinset_card_of_nodup hnodup, Polynomial.aroots_def,
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map,
      natDegree_minpoly_prime_exp hp]
  have hcard_img : ((Finset.Ico 1 p).image (fun k : ℕ ↦ ω ^ k)).card = p - 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard_roots, hcard_img])
  simp_rw [← hpow_eq]
  exact heq.symm

private lemma tendsto_riemannSum_unitInterval {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, g ((k : ℝ) / m))
      atTop (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / δ))
  refine ⟨M, fun m hm ↦ ?_⟩
  have hm_gt : max 1 (1 / δ) < (m : ℝ) := hM.trans_le (Nat.cast_le.mpr hm)
  have hm_one : (1 : ℝ) < m := (le_max_left 1 (1 / δ)).trans_lt hm_gt
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm_one
  have hm_pos_nat : 0 < m := Nat.cast_pos.mp hm_pos
  have hinv_lt : (1 : ℝ) / m < δ := by
    have h1 : 1 / δ < (m : ℝ) := (le_max_right 1 (1 / δ)).trans_lt hm_gt
    exact (div_lt_iff₀ hm_pos).mpr ((div_lt_iff₀ hδ_pos).mp h1 |>.trans_eq (mul_comm _ _))
  let pts : ℕ → ℝ := fun k ↦ (k : ℝ) / m
  have hint_split : (∫ t in (0 : ℝ)..1, g t) =
      ∑ k ∈ Finset.range m, ∫ t in pts k..pts (k + 1), g t := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := pts) (μ := volume) (n := m) (fun k _ ↦ hg.intervalIntegrable _ _)
    have h0 : pts 0 = 0 := by simp [pts]
    have hm_eq : pts m = 1 := div_self hm_pos.ne'
    rw [h0, hm_eq] at hsum
    exact hsum.symm
  have hriem_split : (m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, g ((k : ℝ) / m)) =
      ∑ k ∈ Finset.range m, ∫ _t in pts k..pts (k + 1), g (pts k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pts (k + 1) - pts k = (m : ℝ)⁻¹ := by
      simp only [pts, Nat.cast_add, Nat.cast_one]
      ring
    rw [hlen]
  have hdiff : (m : ℝ)⁻¹ * (∑ k ∈ Finset.range m, g ((k : ℝ) / m)) -
      (∫ t in (0 : ℝ)..1, g t) =
      ∑ k ∈ Finset.range m, ∫ t in pts k..pts (k + 1), (g (pts k) - g t) := by
    rw [hriem_split, hint_split, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hg.intervalIntegrable _ _)).symm
  rw [Real.dist_eq, hdiff]
  have hterm_bound : ∀ k ∈ Finset.range m,
      |∫ t in pts k..pts (k + 1), (g (pts k) - g t)| ≤ (ε / 2) * (m : ℝ)⁻¹ := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    have hk_le : pts k ≤ pts (k + 1) := by
      simp only [pts, Nat.cast_add, Nat.cast_one]
      exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
    have hlen : |pts (k + 1) - pts k| = (m : ℝ)⁻¹ := by
      have h : pts (k + 1) - pts k = (m : ℝ)⁻¹ := by
        simp only [pts, Nat.cast_add, Nat.cast_one]
        ring
      rw [h, abs_of_pos (inv_pos.mpr hm_pos)]
    have hpt_mem : pts k ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg k) hm_pos.le, ?_⟩
      exact (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk_lt.le)
    have hbound_on : ∀ t ∈ Set.uIoc (pts k) (pts (k + 1)),
        ‖g (pts k) - g t‖ ≤ ε / 2 := by
      intro t ht
      rw [Set.uIoc_of_le hk_le] at ht
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨hpt_mem.1.trans ht.1.le, ht.2.trans ?_⟩
        simp only [pts]
        exact (div_le_one hm_pos).mpr (by exact_mod_cast hk_lt)
      have hdist_lt : dist (pts k) t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        have hle : t - pts k ≤ 1 / m := by
          have hstep : pts (k + 1) - pts k = 1 / m := by
            simp only [pts, Nat.cast_add, Nat.cast_one]
            ring
          linarith [ht.2]
        exact hle.trans_lt hinv_lt
      exact (hδ (pts k) hpt_mem t ht_mem hdist_lt).le
    simpa [Real.norm_eq_abs, hlen] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound_on
  calc |∑ k ∈ Finset.range m, ∫ t in pts k..pts (k + 1), (g (pts k) - g t)|
      ≤ ∑ k ∈ Finset.range m, |∫ t in pts k..pts (k + 1), (g (pts k) - g t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range m, (ε / 2) * (m : ℝ)⁻¹ := Finset.sum_le_sum hterm_bound
    _ = (m : ℝ) * ((ε / 2) * (m : ℝ)⁻¹) := by simp
    _ = ε / 2 := by field_simp [hm_pos.ne']
    _ < ε := half_lt_self hε

/-- For any sequence of primes $p_n \to \infty$, the primitive prime roots of unity
$\zeta_n = (\exp(2\pi i / p_n))$ form a strict sequence in the one-dimensional torus. -/
theorem isStrictTorusSeq_prime_rootsOfUnity {p : ℕ → ℕ} (hp : ∀ n, Nat.Prime (p n))
    (hp_lim : Tendsto p atTop atTop) :
    IsStrictTorusSeq (fun n (_ : Fin 1) ↦ Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))) := by
  refine isStrictTorusSeq_fin_one_of_tendsto_natDegree
    (fun n ↦ ⟨isAlgebraic_prime_exp (hp n), Complex.exp_ne_zero _⟩) ?_
  have hdeg : (fun n ↦
      (minpoly ℚ (Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ)))).natDegree) =
      fun n ↦ p n - 1 := funext fun n ↦ natDegree_minpoly_prime_exp (hp n)
  rw [hdeg, Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hp_lim (b + 1)
  exact ⟨N, fun n hn ↦ Nat.le_sub_of_add_le (hN n hn)⟩

/-- Every prime root of unity $\zeta_n = (\exp(2\pi i / p_n))$ has `torusLogHeight` equal to
$0$. -/
theorem torusLogHeight_prime_rootsOfUnity {p : ℕ → ℕ} (hp : ∀ n, Nat.Prime (p n)) (n : ℕ) :
    torusLogHeight (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))) = 0 := by
  refine torusLogHeight_eq_zero_of_pow_eq_one (hp n).pos ?_
  ext _
  rw [Pi.pow_apply, Pi.one_apply, ← Complex.exp_natCast_mul]
  have hp_ne : ((p n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp n).ne_zero
  have hexp : ((p n : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (p n : ℂ)) =
      2 * Real.pi * Complex.I := by
    field_simp
  rw [hexp, Complex.exp_two_pi_mul_I]

/-- **Unconditional Base Case 2 (prime roots of unity).** For any sequence of primes
$p_n \to \infty$ and every continuous observable $\varphi : (\mathrm{Fin}\, 1 \to \mathbb{C}) \to
\mathbb{R}$, the Galois orbit averages of $\zeta_n = (\exp(2\pi i / p_n))$ converge to
`torusAverage φ` under standard Lean axioms. -/
theorem bilu_equidistribution_prime_rootsOfUnity {p : ℕ → ℕ} (hp : ∀ n, Nat.Prime (p n))
    (hp_lim : Tendsto p atTop atTop) {φ : (Fin 1 → ℂ) → ℝ} (hcont : Continuous φ) :
    Tendsto
      (fun n ↦ galoisOrbitAverage
        (fun _ : Fin 1 ↦ Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))) φ)
      atTop (nhds (torusAverage φ)) := by
  let g : ℝ → ℝ := fun t ↦ φ (fun _ ↦ Complex.exp (2 * Real.pi * Complex.I * t))
  have hg : Continuous g := by
    refine hcont.comp (continuous_pi fun _ ↦ Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  let R : ℕ → ℝ := fun m ↦ (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, g ((k : ℝ) / m)
  have hR_lim : Tendsto (fun n ↦ R (p n)) atTop (nhds (torusAverage φ)) := by
    rw [torusAverage_fin_one_eq_intervalIntegral]
    exact (tendsto_riemannSum_unitInterval hg).comp hp_lim
  have hp_real : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp_lim
  have hinv_p : Tendsto (fun n ↦ (p n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hp_real
  have hpm1_atTop : Tendsto (fun n ↦ (p n : ℝ) - 1) atTop atTop :=
    Filter.tendsto_atTop_add_const_right atTop (-1) hp_real
  have hinv_pm1 : Tendsto (fun n ↦ ((p n : ℝ) - 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hpm1_atTop
  have hratio : Tendsto (fun n ↦ (p n : ℝ) / ((p n : ℝ) - 1)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦ (1 - (p n : ℝ)⁻¹)⁻¹) atTop (nhds ((1 - (0 : ℝ))⁻¹)) :=
      (tendsto_const_nhds.sub hinv_p).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [hp_lim.eventually_gt_atTop 1] with n hn
    have hp_pos : (0 : ℝ) < p n := Nat.cast_pos.mpr (zero_lt_one.trans hn)
    field_simp [hp_pos.ne']
  have htail : Tendsto (fun n ↦ g 0 * ((p n : ℝ) - 1)⁻¹) atTop (nhds 0) := by
    simpa using hinv_pm1.const_mul (g 0)
  have hcomb : Tendsto
      (fun n ↦ ((p n : ℝ) / ((p n : ℝ) - 1)) * R (p n) - g 0 * ((p n : ℝ) - 1)⁻¹)
      atTop (nhds (torusAverage φ)) := by
    simpa using (hratio.mul hR_lim).sub htail
  refine hcomb.congr' (Eventually.of_forall fun n ↦ ?_)
  symm
  set q := p n
  have hq : Nat.Prime q := hp n
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have halg : IsAlgebraic ℚ ω := isAlgebraic_prime_exp hq
  have hinj_exp : Set.InjOn
      (fun k : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / q : ℝ) : ℂ)))
      (Finset.Ico 1 q : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hprim : IsPrimitiveRoot ω q := Complex.isPrimitiveRoot_exp q hq.ne_zero
    have hpow : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / q : ℝ) : ℂ)) = ω ^ k := by
      intro k
      rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hpow k₁, hpow k₂] at heq
    have hk₁_lt : k₁ < q := (Finset.mem_Ico.mp hk₁).2
    have hk₂_lt : k₂ < q := (Finset.mem_Ico.mp hk₂).2
    have hne0 : ω ≠ 0 := Complex.exp_ne_zero _
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exfalso
      have hsub : ω ^ (k₂ - k₁) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero k₁ hne0)
        rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one, heq]
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hlt) (by omega)
        (hprim.dvd_of_pow_eq_one _ hsub)
    · rfl
    · exfalso
      have hsub : ω ^ (k₁ - k₂) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero k₂ hne0)
        rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one, heq]
      exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hgt) (by omega)
        (hprim.dvd_of_pow_eq_one _ hsub)
  change galoisOrbitAverage (fun _ : Fin 1 ↦ ω) φ = _
  rw [galoisOrbitAverage_fin_one halg, natDegree_minpoly_prime_exp hq,
    aroots_minpoly_prime_exp hq, Finset.sum_image hinj_exp]
  have hsum_ico :
      (∑ k ∈ Finset.Ico 1 q, g ((k : ℝ) / q)) =
        (∑ k ∈ Finset.range q, g ((k : ℝ) / q)) - g 0 := by
    have h := Finset.sum_Ico_eq_sub (fun k : ℕ ↦ g ((k : ℝ) / q)) hq.pos
    simpa [Finset.sum_range_one] using h
  have hcast_qm1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hq.one_lt.le
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hq.one_lt.ne')
  change ((q - 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Ico 1 q, g ((k : ℝ) / q) = _
  rw [hcast_qm1, hsum_ico]
  dsimp only [R]
  field_simp [hq_ne, hqm1_ne]

end BaseCases

/-! ### Hypothesis-sharpness counterexamples under standard Lean axioms -/

section SharpnessCounterexamples

/-- **Sharpness of the small-height hypothesis.** There exist a strict sequence
$\xi : \mathbb{N} \to \mathrm{Fin}\, 1 \to \mathbb{C}$ (of positive constant logarithmic height)
and a compactly supported continuous observable $\varphi$ whose Galois orbit averages do not
converge to `torusAverage φ`. -/
theorem exists_strict_nonSmallHeight_not_equidistributed :
    ∃ (ξ : ℕ → Fin 1 → ℂ) (φ : (Fin 1 → ℂ) → ℝ),
      IsStrictTorusSeq ξ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        ¬ Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ) atTop (nhds (torusAverage φ)) := by
  let ξ : ℕ → Fin 1 → ℂ := fun n _ ↦
    (2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))
  let φ : (Fin 1 → ℂ) → ℝ := fun z ↦ max 0 (3 / 2 - ‖z 0‖)
  refine ⟨ξ, φ, ?_, ?_, ?_, ?_⟩
  · rw [isStrictTorusSeq_iff]
    refine ⟨fun n ↦ ?_, fun a ha ↦ ?_⟩
    · rw [isAlgebraicTorusPoint_iff]
      intro _
      set m : ℕ := n + 1
      have hm : 0 < m := Nat.succ_pos n
      set α : ℂ := (2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
      have hα_pow : α ^ m = (2 : ℂ) ^ m := by
        rw [mul_pow, ← Complex.exp_natCast_mul]
        have hexp : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
            2 * Real.pi * Complex.I := by
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          field_simp
        rw [hexp, Complex.exp_two_pi_mul_I, mul_one]
      have halg : IsAlgebraic ℚ α := by
        refine ⟨X ^ m - C ((2 : ℚ) ^ m), X_pow_sub_C_ne_zero hm _, ?_⟩
        simp [hα_pow]
      exact ⟨halg, mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)⟩
    · refine Set.finite_empty.subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, Fin.prod_univ_one] at hn
      have hnorm : ‖ξ n 0‖ = 2 := by
        dsimp only [ξ]
        have hexp_eq : 2 * (Real.pi : ℂ) * Complex.I / ((n + 1 : ℕ) : ℂ) =
            ((2 * Real.pi / (n + 1 : ℕ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [norm_mul, Complex.norm_ofNat, hexp_eq, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hzpow_norm : (2 : ℝ) ^ (a 0) = 1 := by
        have h := congrArg norm hn
        rwa [norm_zpow, hnorm, norm_one] at h
      have ha0 : a 0 = 0 := by
        rcases lt_trichotomy (a 0) 0 with hlt | h0 | hgt
        · exfalso
          have hlt1 : (2 : ℝ) ^ (a 0) < 1 := zpow_lt_one_of_neg₀ (by norm_num) hlt
          linarith
        · exact h0
        · exfalso
          have hgt1 : 1 < (2 : ℝ) ^ (a 0) := one_lt_zpow₀ (by norm_num) hgt
          linarith
      exact ha (by ext i; fin_cases i; exact ha0)
  · exact continuous_const.max (continuous_const.sub (continuous_norm.comp (continuous_apply 0)))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 1 → ℂ) 2)
      fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    by_contra! hgt
    change 2 < ‖z 0‖ at hgt
    apply hz
    dsimp only [φ]
    exact max_eq_left (by linarith)
  · have hgal : ∀ n, galoisOrbitAverage (ξ n) φ = 0 := by
      intro n
      set m : ℕ := n + 1
      have hm : 0 < m := Nat.succ_pos n
      have hα_pow : (ξ n 0) ^ m = (2 : ℂ) ^ m := by
        dsimp only [ξ]
        rw [mul_pow, ← Complex.exp_natCast_mul]
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        have hexp : (m : ℂ) * (2 * Real.pi * Complex.I / (m : ℂ)) =
            2 * Real.pi * Complex.I := by
          field_simp
        rw [hexp, Complex.exp_two_pi_mul_I, mul_one]
      have hξ_alg : IsAlgebraicTuple (ξ n) := by
        rw [isAlgebraicTuple_iff]
        intro i
        fin_cases i
        change IsAlgebraic ℚ (ξ n 0)
        refine ⟨X ^ m - C ((2 : ℚ) ^ m), X_pow_sub_C_ne_zero hm _, ?_⟩
        simp [hα_pow]
      have hzero : ∀ z ∈ galoisOrbit (ξ n), φ z = 0 := by
        intro z hz
        obtain ⟨σ, rfl⟩ := (mem_galoisOrbit_iff_exists_embedding hξ_alg).mp hz
        let x₀ : IntermediateField.adjoin ℚ (Set.range (ξ n)) :=
          ⟨ξ n 0, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self 0)⟩
        have hx_pow : x₀ ^ m = (2 : IntermediateField.adjoin ℚ (Set.range (ξ n))) ^ m := by
          ext
          push_cast
          exact hα_pow
        have hσ_pow : (σ x₀) ^ m = (2 : ℂ) ^ m := by
          rw [← map_pow, hx_pow, map_pow, map_ofNat]
        have hnorm_pow : ‖σ x₀‖ ^ m = (2 : ℝ) ^ m := by
          have h := congrArg norm hσ_pow
          simpa [norm_pow] using h
        have hnorm2 : ‖σ x₀‖ = 2 :=
          (pow_left_inj₀ (norm_nonneg _) (by norm_num) hm.ne').mp hnorm_pow
        dsimp only [φ]
        rw [hnorm2]
        exact max_eq_left (by norm_num)
      rw [galoisOrbitAverage_congr hzero, galoisOrbitAverage_const]
    have htorus : torusAverage φ = 1 / 2 := by
      have hval : (fun θ : UnitAddTorus (Fin 1) ↦ φ (torusEmbed (Fin 1) θ)) =
          fun θ ↦ (fun _ : Fin 1 → ℂ ↦ (1 / 2 : ℝ)) (torusEmbed (Fin 1) θ) := by
        ext θ
        dsimp only [φ]
        rw [norm_torusEmbed_apply]
        norm_num
      rw [torusAverage_def, hval, ← torusAverage_def (fun _ : Fin 1 → ℂ ↦ (1 / 2 : ℝ)),
        torusAverage_const]
    simp_rw [hgal, htorus]
    rw [tendsto_const_nhds_iff]
    norm_num

/-- **Sharpness of the strictness hypothesis.** There exist a sequence
$\xi : \mathbb{N} \to \mathrm{Fin}\, 2 \to \mathbb{C}$ of algebraic torus points of height $0$
whose Galois orbit cardinalities tend to $\infty$, together with a compactly supported continuous
observable $\varphi$, such that `galoisOrbitAverage (ξ n) φ` fails to converge to
`torusAverage φ`. -/
theorem exists_smallHeight_nonStrict_not_equidistributed :
    ∃ (ξ : ℕ → Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℝ),
      (∀ n, IsAlgebraicTorusPoint (ξ n)) ∧
        Tendsto (fun n ↦ (galoisOrbit (ξ n)).card) atTop atTop ∧
        (∀ n, torusLogHeight (ξ n) = 0) ∧
        Continuous φ ∧ HasCompactSupport φ ∧
        ¬ Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ) atTop (nhds (torusAverage φ)) := by
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  have hp : ∀ n, Nat.Prime (p n) := Nat.prime_nth_prime
  have hp_mono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_lim : Tendsto p atTop atTop := hp_mono.tendsto_atTop
  let ω : ℕ → ℂ := fun n ↦ Complex.exp (2 * Real.pi * Complex.I / (p n : ℂ))
  have hω_alg : ∀ n, IsAlgebraic ℚ (ω n) := fun n ↦ isAlgebraic_prime_exp (hp n)
  let ξ : ℕ → Fin 2 → ℂ := fun n ↦ ![ω n, (ω n) ^ 0]
  let φ : (Fin 2 → ℂ) → ℝ :=
    fun z ↦ max 0 (2 - ‖z 0‖) * max 0 (2 - ‖z 1‖) * (z 1).re
  refine ⟨ξ, φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [isAlgebraicTorusPoint_iff]
    intro i
    fin_cases i
    · exact ⟨hω_alg n, Complex.exp_ne_zero _⟩
    · simp only [ξ, pow_zero]
      exact ⟨isAlgebraic_one, one_ne_zero⟩
  · have hcard : (fun n ↦ (galoisOrbit (ξ n)).card) = fun n ↦ p n - 1 := by
      ext n
      rw [card_galoisOrbit_pair_pow (hω_alg n) 0, natDegree_minpoly_prime_exp (hp n)]
    rw [hcard, Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hp_lim (b + 1)
    exact ⟨N, fun n hn ↦ Nat.le_sub_of_add_le (hN n hn)⟩
  · intro n
    refine torusLogHeight_eq_zero_of_pow_eq_one (hp n).pos ?_
    ext i
    fin_cases i
    · change (ξ n 0) ^ p n = 1
      simp only [ξ, Matrix.cons_val_zero, ω, ← Complex.exp_natCast_mul]
      have hp_ne : ((p n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hp n).ne_zero
      have hexp : ((p n : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (p n : ℂ)) =
          2 * Real.pi * Complex.I := by
        field_simp
      rw [hexp, Complex.exp_two_pi_mul_I]
    · simp [ξ]
  · refine ((continuous_const.max (continuous_const.sub
        (continuous_norm.comp (continuous_apply 0)))).mul
      (continuous_const.max (continuous_const.sub
        (continuous_norm.comp (continuous_apply 1))))).mul
      (Complex.continuous_re.comp (continuous_apply 1))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℂ) 2)
      fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · by_contra! hgt
      change 2 < ‖z 0‖ at hgt
      apply hz
      dsimp only [φ]
      rw [max_eq_left (by linarith : 2 - ‖z 0‖ ≤ 0)]
      ring
    · by_contra! hgt
      change 2 < ‖z 1‖ at hgt
      apply hz
      dsimp only [φ]
      rw [max_eq_left (by linarith : 2 - ‖z 1‖ ≤ 0)]
      ring
  · have hgal : ∀ n, galoisOrbitAverage (ξ n) φ = 1 := by
      intro n
      have hone : ∀ z ∈ galoisOrbit (ξ n), φ z = 1 := by
        intro z hz
        rw [galoisOrbit_pair_pow (hω_alg n) 0, Finset.mem_image] at hz
        rcases hz with ⟨β, hβ, rfl⟩
        rw [aroots_minpoly_prime_exp (hp n), Finset.mem_image] at hβ
        rcases hβ with ⟨k, _, rfl⟩
        have hnorm_β :
            ‖Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / p n : ℝ) : ℂ))‖ = 1 := by
          have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / p n : ℝ) : ℂ) =
              ((2 * Real.pi * ((k : ℝ) / p n) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [hexp]
          exact Complex.norm_exp_ofReal_mul_I _
        dsimp only [φ]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, hnorm_β, norm_one,
          Complex.one_re]
        norm_num
      rw [galoisOrbitAverage_congr hone, galoisOrbitAverage_const]
    have htorus : torusAverage φ = 0 := by
      have hfun : (fun θ : UnitAddTorus (Fin 2) ↦ φ (torusEmbed (Fin 2) θ)) =
          fun θ ↦ (torusEmbed (Fin 2) θ 1).re := by
        ext θ
        dsimp only [φ]
        rw [norm_torusEmbed_apply, norm_torusEmbed_apply]
        norm_num
      let a₀ : Fin 2 → ℤ := ![0, 1]
      have hmon := integral_torusEmbed_monomial a₀
      have hne : a₀ ≠ 0 := by
        intro h0
        have := congr_fun h0 1
        norm_num [a₀] at this
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim] at hmon
      have hprod : (fun θ : UnitAddTorus (Fin 2) ↦
          ∏ i : Fin 2, (torusEmbed (Fin 2) θ i) ^ (a₀ i)) =
          fun θ ↦ torusEmbed (Fin 2) θ 1 := by
        ext θ
        rw [Fin.prod_univ_two]
        simp [a₀]
      rw [hprod] at hmon
      have hint : Integrable (fun θ : UnitAddTorus (Fin 2) ↦ torusEmbed (Fin 2) θ 1) := by
        have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2))) := by
          rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
          infer_instance
        exact ((continuous_apply 1).comp
          (continuous_torusEmbed (Fin 2))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [torusAverage_def, hfun]
      have hre := Complex.reCLM.integral_comp_comm hint
      change ∫ θ : UnitAddTorus (Fin 2), Complex.reCLM (torusEmbed (Fin 2) θ 1) = 0
      rw [hre, hmon, map_zero]
    simp_rw [hgal, htorus]
    rw [tendsto_const_nhds_iff]
    norm_num

end SharpnessCounterexamples

/-! ### Proof of Bilu's equidistribution theorem under standard Lean axioms -/

section BiluProofHelpers

private lemma isAlgebraic_zpow {x : ℂ} (hx : IsAlgebraic ℚ x) (k : ℤ) : IsAlgebraic ℚ (x ^ k) := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ rfl; exact hx.isIntegral)
  let xK : K := ⟨x, IntermediateField.subset_adjoin ℚ _ rfl⟩
  have hval : (K.val.toRingHom (xK ^ k) : ℂ) = x ^ k := by rw [map_zpow₀]; rfl
  exact hval ▸ ((IsIntegral.of_finite ℚ (xK ^ k)).map K.val.toRatAlgHom).isAlgebraic

private lemma absLogHeight₁_mul_le {x y : ℂ} (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) :
    NumberField.absLogHeight₁ (x * y) ≤
      NumberField.absLogHeight₁ x + NumberField.absLogHeight₁ y := by
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({x, y} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro z (rfl | rfl); exacts [hx.isIntegral, hy.isIntegral])
  have : NumberField K := {}
  let xK : K := ⟨x, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert x {y})⟩
  let yK : K := ⟨y, IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem x rfl)⟩
  change NumberField.absLogHeight₁ (K.val.toRingHom (xK * yK)) ≤
    NumberField.absLogHeight₁ (K.val.toRingHom xK) + NumberField.absLogHeight₁ (K.val.toRingHom yK)
  simp_rw [NumberField.absLogHeight₁_map, NumberField.absLogHeight₁_eq_div]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le xK yK) (Nat.cast_nonneg _)

private lemma absLogHeight₁_zpow (x : ℂ) (k : ℤ) :
    NumberField.absLogHeight₁ (x ^ k) = (k.natAbs : ℝ) * NumberField.absLogHeight₁ x := by
  rcases Int.natAbs_eq k with hk | hk
  · conv_lhs => rw [hk, zpow_natCast, NumberField.absLogHeight₁_pow]
  · conv_lhs =>
      rw [hk, zpow_neg, zpow_natCast, NumberField.absLogHeight₁_inv, NumberField.absLogHeight₁_pow]

private lemma absLogHeight₁_coord_le_torusLogHeight {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : IsAlgebraicTuple ξ) (i : ι) : NumberField.absLogHeight₁ (ξ i) ≤ torusLogHeight ξ := by
  let f : Fin 2 → Option ι := ![some i, none]
  have hcomp : ![ξ i, (1 : ℂ)] = (fun o : Option ι ↦ o.elim 1 ξ) ∘ f := by
    ext j; fin_cases j <;> rfl
  have halg : ∀ o : Option ι, IsAlgebraic ℚ (o.elim 1 ξ) := by
    rintro (_ | j); exacts [isAlgebraic_one, (isAlgebraicTuple_iff ξ).mp hξ j]
  rw [NumberField.absLogHeight₁, torusLogHeight_def]
  refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (NumberField.one_le_absMulHeight₁ _)) ?_
  rw [TauCeti.absMulHeight₁_eq_absoluteProjectiveTupleHeight, hcomp]
  exact TauCeti.absoluteProjectiveTupleHeight_comp_le halg f

private lemma isAlgebraic_and_absLogHeight₁_finset_prod_zpow_le {ι : Type*} [Fintype ι]
    {ξ : ι → ℂ} (hξ : IsAlgebraicTuple ξ) (a : ι → ℤ) (s : Finset ι) :
    IsAlgebraic ℚ (∏ i ∈ s, (ξ i) ^ (a i)) ∧
      NumberField.absLogHeight₁ (∏ i ∈ s, (ξ i) ^ (a i)) ≤
        (∑ i ∈ s, ((a i).natAbs : ℝ)) * torusLogHeight ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isAlgebraic_one, NumberField.absLogHeight₁_one]
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, add_mul]
    have hj_alg := isAlgebraic_zpow ((isAlgebraicTuple_iff ξ).mp hξ j) (a j)
    refine ⟨(hj_alg.isIntegral.mul ih.1.isIntegral).isAlgebraic,
      (absLogHeight₁_mul_le hj_alg ih.1).trans ?_⟩
    rw [absLogHeight₁_zpow]
    exact add_le_add (mul_le_mul_of_nonneg_left (absLogHeight₁_coord_le_torusLogHeight hξ j)
      (Nat.cast_nonneg _)) ih.2

private lemma tendsto_absLogHeight₁_prod_zpow {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0)) (a : ι → ℤ) :
    Tendsto (fun n ↦ NumberField.absLogHeight₁ (∏ i, (ξ n i) ^ (a i))) atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ NumberField.zero_le_absLogHeight₁ _)
    (fun n ↦ (isAlgebraic_and_absLogHeight₁_finset_prod_zpow_le
      (hstrict.isAlgebraicTorusPoint n).isAlgebraicTuple a Finset.univ).2)
    (by simpa using hheight.const_mul (∑ i : ι, ((a i).natAbs : ℝ)))

private lemma tendsto_natDegree_minpoly_prod_zpow {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0))
    {a : ι → ℤ} (ha : a ≠ 0) :
    Tendsto (fun n ↦ (minpoly ℚ (∏ i, (ξ n i) ^ (a i))).natDegree) atTop atTop := by
  classical
  let α : ℕ → ℂ := fun n ↦ ∏ i, (ξ n i) ^ (a i)
  have hα_alg : ∀ n, IsAlgebraic ℚ (α n) := fun n ↦
    (isAlgebraic_and_absLogHeight₁_finset_prod_zpow_le
      (hstrict.isAlgebraicTorusPoint n).isAlgebraicTuple a Finset.univ).1
  have hα_ne : ∀ n, α n ≠ 0 := fun n ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
    zpow_ne_zero (a i) ((hstrict.isAlgebraicTorusPoint n).ne_zero i)
  have hα_h := tendsto_absLogHeight₁_prod_zpow hstrict hheight a
  rw [Filter.tendsto_atTop_atTop]
  intro D
  have hfin : {n : ℕ | (minpoly ℚ (α n)).natDegree ≤ D}.Finite := by
    let V : Set ℂ := {x : ℂ | IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree ≤ D ∧
      NumberField.absMulHeight₁ x ≤ Real.exp 1}
    have hV : V.Finite := TauCeti.finite_setOf_absMulHeight₁_le D (Real.exp 1)
    let Vpos : Finset ℂ := hV.toFinset.filter (fun x ↦ 0 < NumberField.absLogHeight₁ x)
    let V0 : Finset ℂ := hV.toFinset.filter (fun x ↦ x ≠ 0 ∧ NumberField.absLogHeight₁ x = 0)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (((hα_h.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le).and
        ((Filter.eventually_all_finset Vpos).mpr fun x hx ↦
          hα_h.eventually (Iio_mem_nhds (Finset.mem_filter.mp hx).2)))
    have hfiber_fin : ∀ x ∈ V0, {n : ℕ | α n = x}.Finite := fun x hx ↦ by
      have hxV : x ∈ V := hV.mem_toFinset.mp (Finset.mem_filter.mp hx).1
      obtain ⟨hx_ne, hx_h0⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨k, hk_pos, hxk⟩ := (((NumberField.absLogHeight₁_eq_zero_iff
        hxV.1.isIntegral).mp hx_h0).resolve_left hx_ne).exists_pow_eq_one
      have hka_ne : (fun i ↦ (k : ℤ) * a i) ≠ 0 := fun h0 ↦ ha (funext fun i ↦
        (mul_eq_zero.mp (congr_fun h0 i)).resolve_left (Int.natCast_ne_zero.mpr hk_pos.ne'))
      refine (((isStrictTorusSeq_iff ξ).mp hstrict).2 _ hka_ne).subset fun n hn ↦ ?_
      change ∏ i, (ξ n i) ^ ((k : ℤ) * a i) = 1
      have hpow : ∏ i, (ξ n i) ^ ((k : ℤ) * a i) = (α n) ^ k := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm, zpow_mul, zpow_natCast]
      rw [hpow, show α n = x from hn, hxk]
    have hsub : {n : ℕ | (minpoly ℚ (α n)).natDegree ≤ D} ⊆
        (Finset.range N₁ : Set ℕ) ∪ ⋃ x ∈ (V0 : Set ℂ), {n : ℕ | α n = x} := fun n hn ↦ by
      by_cases hlt : n < N₁
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt))
      · right
        obtain ⟨hle1, hlt_pos⟩ := hN₁ n (Nat.le_of_not_lt hlt)
        have hmul_le : NumberField.absMulHeight₁ (α n) ≤ Real.exp 1 := by
          rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one (NumberField.one_le_absMulHeight₁ (α n)))]
          exact Real.exp_le_exp.mpr hle1
        have hmemV : α n ∈ V := ⟨hα_alg n, hn, hmul_le⟩
        have hh0 : NumberField.absLogHeight₁ (α n) = 0 := by
          by_contra hne0
          have hpos := lt_of_le_of_ne (NumberField.zero_le_absLogHeight₁ _) (Ne.symm hne0)
          exact lt_irrefl _
            (hlt_pos (α n) (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hmemV, hpos⟩))
        exact Set.mem_biUnion (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hmemV, hα_ne n, hh0⟩)) rfl
    exact ((Finset.range N₁).finite_toSet.union
      (V0.finite_toSet.biUnion fun x hx ↦ hfiber_fin x (Finset.mem_coe.mp hx))).subset hsub
  refine ⟨hfin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
  by_contra hlt
  have hle : n ≤ hfin.toFinset.sup id :=
    Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hlt)))
  omega

private lemma avg_embeddings_eq_aroots_avg {K : Type*} [Field K] [NumberField K]
    [Fintype (K →+* ℂ)] (x : K) (f : ℂ → ℝ) :
    (Module.finrank ℚ K : ℝ)⁻¹ * ∑ σ : (K →+* ℂ), f (σ x) =
      ((minpoly ℚ x).natDegree : ℝ)⁻¹ * ∑ β ∈ ((minpoly ℚ x).aroots ℂ).toFinset, f β := by
  classical
  let E : IntermediateField ℚ K := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ E := Module.Finite.of_injective E.val.toLinearMap E.val.injective
  have : NumberField E := {}
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite ℚ E K
  let xE : E := ⟨x, IntermediateField.subset_adjoin ℚ _ rfl⟩
  let res : (K →+* ℂ) → (E →+* ℂ) := fun σ ↦ σ.comp E.val.toRingHom
  have hfiber_card : ∀ τ : (E →+* ℂ),
      (Finset.univ.filter (fun σ : (K →+* ℂ) ↦ res σ = τ)).card = Module.finrank E K := fun τ ↦ by
    let _ : Algebra E ℂ := τ.toAlgebra
    let e : {σ : (K →+* ℂ) // res σ = τ} ≃ (K →ₐ[E] ℂ) :=
      { toFun := fun ⟨σ, hσ⟩ ↦ { σ with commutes' := fun y ↦ congrFun (congrArg DFunLike.coe hσ) y }
        invFun := fun φ ↦ ⟨φ.toRingHom, RingHom.ext fun y ↦ φ.commutes y⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_subtype (fun σ : (K →+* ℂ) ↦ res σ = τ), Fintype.card_congr e,
      AlgHom.card E K ℂ]
  have hsum_group : ∑ σ : (K →+* ℂ), f (σ x) =
      (Module.finrank E K : ℝ) * ∑ τ : (E →+* ℂ), f (τ xE) := by
    rw [← Finset.sum_fiberwise Finset.univ res (fun σ ↦ f (σ x)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : (K →+* ℂ) ↦ res σ = τ), f (σ x) = f (τ xE) :=
      fun σ hσ ↦ congrArg f (congrFun (congrArg DFunLike.coe (Finset.mem_filter.mp hσ).2) xE)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfiber_card τ]
  have hxE_min : minpoly ℚ xE = minpoly ℚ x :=
    (minpoly.algHom_eq E.val.toRatAlgHom E.val.injective xE).symm
  have hfinrank_E : Module.finrank ℚ E = (minpoly ℚ x).natDegree := by
    simpa [E] using IntermediateField.adjoin.finrank (IsIntegral.of_finite ℚ x)
  have hinj_eval : Function.Injective (fun τ : (E →+* ℂ) ↦ τ xE) := fun τ₁ τ₂ h ↦
    RingHom.ext fun z ↦ congrFun (congrArg DFunLike.coe (IntermediateField.adjoin_algHom_ext ℚ
      (φ₁ := τ₁.toRatAlgHom) (φ₂ := τ₂.toRatAlgHom) (by rintro _ rfl; exact h))) z
  have himg_eval : (Finset.univ : Finset (E →+* ℂ)).image (fun τ ↦ τ xE) =
      ((minpoly ℚ x).aroots ℂ).toFinset := by
    ext β
    have hrange := NumberField.Embeddings.range_eval_eq_rootSet_minpoly E ℂ xE
    rw [hxE_min, Polynomial.rootSet_def, Polynomial.aroots_def] at hrange
    have hmem : β ∈ Set.range (fun τ : E →+* ℂ ↦ τ xE) ↔
        β ∈ (((minpoly ℚ x).aroots ℂ).toFinset : Set ℂ) := by rw [Polynomial.aroots_def, ← hrange]
    simpa using hmem
  have hsum_E : ∑ τ : (E →+* ℂ), f (τ xE) = ∑ β ∈ ((minpoly ℚ x).aroots ℂ).toFinset, f β := by
    rw [← himg_eval, Finset.sum_image (fun _ _ _ _ h ↦ hinj_eval h)]
  have hEK_ne : (Module.finrank E K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos (R := E) (M := K)).ne'
  rw [hsum_group, hsum_E, ← Module.finrank_mul_finrank ℚ E K, hfinrank_E, Nat.cast_mul]
  field_simp [hEK_ne]

private lemma galoisOrbitAverage_prod_zpow {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : IsAlgebraicTorusPoint ξ) (a : ι → ℤ) (f : ℂ → ℝ) :
    galoisOrbitAverage ξ (fun z ↦ f (∏ i, (z i) ^ (a i))) =
      ((minpoly ℚ (∏ i, (ξ i) ^ (a i))).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (∏ i, (ξ i) ^ (a i))).aroots ℂ).toFinset, f β := by
  classical
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ξ)
  have : NumberField K := numberField_adjoin_range hξ.isAlgebraicTuple
  let x : K := ∏ i, (⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩ : K) ^ (a i)
  have hx_val : (K.val.toRingHom x : ℂ) = ∏ i, (ξ i) ^ (a i) := by simp [x, map_prod, map_zpow₀]
  have hx_min : minpoly ℚ x = minpoly ℚ (∏ i, (ξ i) ^ (a i)) := by
    rw [← hx_val]; exact (minpoly.algHom_eq K.val.toRatAlgHom K.val.injective x).symm
  rw [galoisOrbitAverage_eq_sum_embeddings hξ.isAlgebraicTuple]
  simp_rw [show ∀ σ : K →+* ℂ,
      f (∏ i, (σ ⟨ξ i, IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i)⟩) ^ (a i)) =
        f (σ x) from fun σ ↦ congrArg f (by simp [x, map_prod, map_zpow₀])]
  rw [avg_embeddings_eq_aroots_avg x f, hx_min]

private lemma galoisOrbitAverage_abs_log_norm_coord_le {ι : Type*} [Fintype ι] {ξ : ι → ℂ}
    (hξ : IsAlgebraicTorusPoint ξ) (i : ι) :
    galoisOrbitAverage ξ (fun z ↦ |Real.log ‖z i‖|) ≤ 2 * torusLogHeight ξ := by
  classical
  have hprod : ∀ z : ι → ℂ, (∏ j : ι, (z j) ^ ((Pi.single i (1 : ℤ) : ι → ℤ) j)) = z i :=
    fun z ↦ by
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hpush := galoisOrbitAverage_prod_zpow hξ (Pi.single i (1 : ℤ)) (fun w ↦ |Real.log ‖w‖|)
  simp_rw [hprod] at hpush; rw [hpush]
  obtain ⟨hξ_alg, hξ_ne⟩ := (isAlgebraicTorusPoint_iff ξ).mp hξ i
  have hmah := PaperLib.TorusEquidistribution.sum_abs_log_norm_aroots_le hξ_alg hξ_ne
  have hcard : ((minpoly ℚ (ξ i)).aroots ℂ).toFinset.card = (minpoly ℚ (ξ i)).natDegree := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots
      ((minpoly.irreducible hξ_alg.isIntegral).separable.map)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map]
  have hd_pos : (0 : ℝ) < (minpoly ℚ (ξ i)).natDegree :=
    Nat.cast_pos.mpr (minpoly.natDegree_pos hξ_alg.isIntegral)
  rw [hcard] at hmah
  calc ((minpoly ℚ (ξ i)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (ξ i)).aroots ℂ).toFinset, |Real.log ‖β‖|
      ≤ ((minpoly ℚ (ξ i)).natDegree : ℝ)⁻¹ *
          (2 * ((minpoly ℚ (ξ i)).natDegree : ℝ) * NumberField.absLogHeight₁ (ξ i)) :=
        mul_le_mul_of_nonneg_left hmah (by positivity)
    _ = 2 * NumberField.absLogHeight₁ (ξ i) := by field_simp [hd_pos.ne']
    _ ≤ 2 * torusLogHeight ξ := mul_le_mul_of_nonneg_left
        (absLogHeight₁_coord_le_torusLogHeight hξ.isAlgebraicTuple i) zero_le_two

private noncomputable def radialProj {ι : Type*} (z : ι → ℂ) : ι → ℂ := fun i ↦ z i / (‖z i‖ : ℂ)

private lemma norm_sub_radialProj_le {w : ℂ} (hw : w ≠ 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hlog : |Real.log ‖w‖| ≤ δ) : ‖w - w / (‖w‖ : ℂ)‖ ≤ 2 * δ := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hdiff : w - w / (‖w‖ : ℂ) = ((‖w‖ - 1 : ℝ) : ℂ) * (w / (‖w‖ : ℂ)) := by
    have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    push_cast; field_simp [hn]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖w / (‖w‖ : ℂ)‖ = 1 by rw [norm_div, Complex.norm_real, norm_norm, div_self hpos.ne'],
    mul_one]
  have hexp_le : Real.exp δ ≤ 1 + 2 * δ := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have h2 : 0 < 1 - δ := by linarith
    have hmul : (1 - δ) * Real.exp δ ≤ 1 := by
      rw [Real.exp_neg] at h1
      have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos δ).le
      rwa [inv_mul_cancel₀ (Real.exp_pos δ).ne'] at this
    have h3 : Real.exp δ ≤ 1 / (1 - δ) := (le_div_iff₀ h2).mpr (by linarith)
    exact h3.trans ((div_le_iff₀ h2).mpr (by nlinarith))
  rw [abs_le] at hlog ⊢
  have hge : Real.exp (-δ) ≤ ‖w‖ := Real.exp_log hpos ▸ Real.exp_le_exp.mpr hlog.1
  have hle : ‖w‖ ≤ Real.exp δ := Real.exp_log hpos ▸ Real.exp_le_exp.mpr hlog.2
  exact ⟨by linarith [Real.add_one_le_exp (-δ), Real.add_one_le_exp δ], by linarith⟩

private lemma tendsto_galoisOrbitAverage_sub_radialProj {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0))
    {φ : (ι → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ -
      galoisOrbitAverage (ξ n) (fun z ↦ φ (radialProj z))) atTop (nhds 0) := by
  obtain ⟨M₀, hM₀⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  let M : ℝ := max 0 M₀
  have hφ_bd : ∀ z : ι → ℂ, |φ z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ tsupport φ
    · exact (by simpa [Real.norm_eq_abs] using hM₀ z hz : |φ z| ≤ M₀).trans (le_max_right 0 M₀)
    · rw [image_eq_zero_of_notMem_tsupport hz, abs_zero]; exact le_max_left 0 M₀
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hcont) (ε / 2) (half_pos hε)
  let δ : ℝ := min (1 / 2) (η / 3)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have h2δ_lt : 2 * δ < η := by linarith [min_le_right (1 / 2) (η / 3)]
  have h2Mδ_nn : 0 ≤ 2 * M / δ := div_nonneg (mul_nonneg zero_le_two (le_max_left 0 M₀)) hδ_pos.le
  let C : ℝ := (2 * M / δ) * (2 * (Fintype.card ι : ℝ))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (by simpa using hheight.const_mul C :
    Tendsto (fun n ↦ C * torusLogHeight (ξ n)) atTop (nhds 0)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, ← galoisOrbitAverage_sub]
  have hpt : ∀ z ∈ galoisOrbit (ξ n),
      |φ z - φ (radialProj z)| ≤ ε / 2 + (2 * M / δ) * ∑ i : ι, |Real.log ‖z i‖| := fun z hz ↦ by
    have hz_t := (hstrict.isAlgebraicTorusPoint n).of_mem_galoisOrbit hz
    by_cases hall : ∀ i : ι, |Real.log ‖z i‖| ≤ δ
    · have hdist : dist z (radialProj z) < η := by
        rw [dist_eq_norm]
        exact ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * δ)).mpr fun i ↦
          norm_sub_radialProj_le (hz_t.ne_zero i) hδ_pos.le (min_le_left _ _) (hall i)).trans_lt
          h2δ_lt
      have hφ_lt : |φ z - φ (radialProj z)| < ε / 2 := by simpa [Real.dist_eq] using hη hdist
      have hsum_nn : 0 ≤ (2 * M / δ) * ∑ i : ι, |Real.log ‖z i‖| :=
        mul_nonneg h2Mδ_nn (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      linarith
    · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
      have hsum_ge : δ ≤ ∑ i : ι, |Real.log ‖z i‖| := hi₀.le.trans
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (Real.log ‖z i‖)) (Finset.mem_univ i₀))
      have h2M_le : 2 * M ≤ (2 * M / δ) * ∑ i : ι, |Real.log ‖z i‖| :=
        le_trans (le_of_eq (by field_simp [hδ_pos.ne'])) (mul_le_mul_of_nonneg_left hsum_ge h2Mδ_nn)
      linarith [abs_sub (φ z) (φ (radialProj z)), hφ_bd z, hφ_bd (radialProj z)]
  have havg_sum : galoisOrbitAverage (ξ n) (fun z ↦ ∑ i : ι, |Real.log ‖z i‖|) ≤
      2 * (Fintype.card ι : ℝ) * torusLogHeight (ξ n) := by
    rw [galoisOrbitAverage_sum]
    calc ∑ i : ι, galoisOrbitAverage (ξ n) (fun z ↦ |Real.log ‖z i‖|)
        ≤ ∑ _i : ι, (2 * torusLogHeight (ξ n)) := Finset.sum_le_sum fun i _ ↦
          galoisOrbitAverage_abs_log_norm_coord_le (hstrict.isAlgebraicTorusPoint n) i
      _ = 2 * (Fintype.card ι : ℝ) * torusLogHeight (ξ n) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hbound : |galoisOrbitAverage (ξ n) (fun z ↦ φ z - φ (radialProj z))| ≤
      ε / 2 + C * torusLogHeight (ξ n) := by
    calc |galoisOrbitAverage (ξ n) (fun z ↦ φ z - φ (radialProj z))|
        ≤ galoisOrbitAverage (ξ n) (fun z ↦ |φ z - φ (radialProj z)|) :=
          abs_galoisOrbitAverage_le _ _
      _ ≤ galoisOrbitAverage (ξ n) (fun z ↦ ε / 2 + (2 * M / δ) * ∑ i : ι, |Real.log ‖z i‖|) :=
          galoisOrbitAverage_mono hpt
      _ = ε / 2 + (2 * M / δ) * galoisOrbitAverage (ξ n) (fun z ↦ ∑ i : ι, |Real.log ‖z i‖|) := by
          rw [galoisOrbitAverage_add, galoisOrbitAverage_const, galoisOrbitAverage_const_mul]
      _ ≤ ε / 2 + (2 * M / δ) * (2 * (Fintype.card ι : ℝ) * torusLogHeight (ξ n)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left havg_sum h2Mδ_nn) _
      _ = ε / 2 + C * torusLogHeight (ξ n) := by dsimp only [C]; ring
  have hCn : C * torusLogHeight (ξ n) < ε / 2 := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (mul_nonneg h2Mδ_nn (by positivity)) (torusLogHeight_nonneg _))] at h
  linarith

private noncomputable def torusChar {ι : Type*} [Fintype ι] (a : ι → ℤ) :
    C(UnitAddTorus ι, ℂ) :=
  ⟨fun θ ↦ ∏ i, (torusEmbed ι θ i) ^ (a i),
    continuous_finsetProd _ fun i _ ↦ by
      have h : (fun θ : UnitAddTorus ι ↦ (torusEmbed ι θ i) ^ (a i)) =
          fun θ ↦ (AddCircle.fourier (a i) (θ i) : ℂ) :=
              funext fun θ ↦ torusEmbed_apply_zpow θ i (a i)
      rw [h]; exact (AddCircle.fourier (a i)).continuous.comp (continuous_apply i)⟩

private lemma exists_trigPoly_approx_torus {ι : Type*} [Fintype ι] {φ : (ι → ℂ) → ℝ}
    (hcont : Continuous φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A : Finset (ι → ℤ)) (c : (ι → ℤ) → ℂ), ∀ θ : UnitAddTorus ι,
      |φ (torusEmbed ι θ) - ∑ a ∈ A, (c a * ∏ i, (torusEmbed ι θ i) ^ (a i)).re| ≤ ε := by
  let S : Submodule ℂ C(UnitAddTorus ι, ℂ) := Submodule.span ℂ (Set.range (torusChar (ι := ι)))
  have hone : (1 : C(UnitAddTorus ι, ℂ)) ∈ S := by
    have h0 : torusChar (0 : ι → ℤ) = 1 := by ext θ; simp [torusChar]
    exact h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  have hmul : ∀ {f g : C(UnitAddTorus ι, ℂ)}, f ∈ S → g ∈ S → f * g ∈ S := fun {f g} hf hg ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ u * g ∈ S) (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ hu hv ↦ by simpa [add_mul] using S.add_mem hu hv)
      (fun r _ _ hu ↦ by simpa [smul_mul_assoc] using S.smul_mem r hu) hf
    rcases hu with ⟨a, rfl⟩
    refine Submodule.span_induction (p := fun v _ ↦ torusChar a * v ∈ S) (fun v hv ↦ ?_) (by simp)
      (fun _ _ _ _ hu hv ↦ by simpa [mul_add] using S.add_mem hu hv)
      (fun r _ _ hv ↦ by simpa [mul_smul_comm] using S.smul_mem r hv) hg
    rcases hv with ⟨b, rfl⟩
    have hab : torusChar (a + b) = torusChar a * torusChar b := by
      ext θ; simp only [torusChar, ContinuousMap.coe_mk, mul_apply, Pi.add_apply,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ zpow_add₀ (torusEmbed_apply_ne_zero θ i) (a i) (b i)
    exact hab ▸ Submodule.subset_span ⟨a + b, rfl⟩
  have hstar : ∀ {f : C(UnitAddTorus ι, ℂ)}, f ∈ S → star f ∈ S := fun {f} hf ↦ by
    refine Submodule.span_induction (p := fun u _ ↦ star u ∈ S) (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ hu hv ↦ by simpa using S.add_mem hu hv)
      (fun r _ _ hu ↦ by simpa [star_smul] using S.smul_mem (star r) hu) hf
    rcases hu with ⟨a, rfl⟩
    have hst : star (torusChar a) = torusChar (-a) := by
      ext θ; simp only [ContinuousMap.star_apply, torusChar, ContinuousMap.coe_mk, Pi.neg_apply,
        Complex.star_def, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_zpow₀, zpow_neg, ← inv_zpow]
      exact congrArg (· ^ (a i)) (eq_inv_of_mul_eq_one_right (by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusEmbed_apply, one_pow,
          Complex.ofReal_one]))
    exact hst.symm ▸ Submodule.subset_span ⟨-a, rfl⟩
  let A : StarSubalgebra ℂ C(UnitAddTorus ι, ℂ) :=
    { carrier := S, add_mem' := S.add_mem, zero_mem' := S.zero_mem, one_mem' := hone,
      mul_mem' := hmul, star_mem' := hstar,
      algebraMap_mem' := fun r ↦ by
        have : algebraMap ℂ C(UnitAddTorus ι, ℂ) r = r • (1 : C(UnitAddTorus ι, ℂ)) := by
          ext θ; simp
        exact this ▸ S.smul_mem r hone }
  have hsep : A.SeparatesPoints := fun θ₁ θ₂ hne ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    classical
    refine ⟨_, ⟨torusChar (Pi.single i (1 : ℤ)),
      Submodule.subset_span ⟨Pi.single i (1 : ℤ), rfl⟩, rfl⟩, ?_⟩
    have heval : ∀ θ : UnitAddTorus ι,
        torusChar (Pi.single i (1 : ℤ)) θ = (AddCircle.fourier 1 (θ i) : ℂ) := fun θ ↦ by
      change ∏ j, (torusEmbed ι θ j) ^ ((Pi.single i (1 : ℤ) : ι → ℤ) j) = _
      rw [Finset.prod_eq_single i]
      · simp [torusEmbed_apply]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact (h (Finset.mem_univ i)).elim
    change torusChar (Pi.single i (1 : ℤ)) θ₁ ≠ torusChar (Pi.single i (1 : ℤ)) θ₂
    rw [heval, heval]; intro heq; rw [AddCircle.fourier_one, AddCircle.fourier_one] at heq
    exact hi (AddCircle.injective_toCircle one_ne_zero (Subtype.ext heq))
  have hdense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let f : C(UnitAddTorus ι, ℂ) := ⟨fun θ ↦ (φ (torusEmbed ι θ) : ℂ),
    Complex.continuous_ofReal.comp (hcont.comp (continuous_torusEmbed ι))⟩
  obtain ⟨g, hgA, hdist⟩ := Metric.mem_closure_iff.mp
    (show f ∈ A.topologicalClosure from hdense.symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hgA
  refine ⟨c.support, c, fun θ ↦ ?_⟩
  have hpt : ‖f θ - g θ‖ ≤ ε :=
    (ContinuousMap.norm_coe_le_norm (f - g) θ).trans (by simpa [dist_eq_norm] using hdist.le)
  have hg_eval : g θ = ∑ a ∈ c.support, c a * ∏ i, (torusEmbed ι θ i) ^ (a i) := by
    rw [← hc]; change (c.sum fun a r ↦ r • torusChar a) θ = _
    simp [Finsupp.sum, torusChar]
  have hre_sub : (f θ - g θ).re =
      φ (torusEmbed ι θ) - ∑ a ∈ c.support, (c a * ∏ i, (torusEmbed ι θ i) ^ (a i)).re := by
    rw [Complex.sub_re, hg_eval, Complex.re_sum]; simp [f]
  rw [← hre_sub]; exact (Complex.abs_re_le_norm _).trans hpt

private lemma exists_torusEmbed_eq_radialProj {ι : Type*} {z : ι → ℂ} (hz : ∀ i, z i ≠ 0) :
    ∃ θ : UnitAddTorus ι, torusEmbed ι θ = radialProj z := by
  refine ⟨fun i ↦ ((Complex.arg (z i) / (2 * Real.pi) : ℝ) : UnitAddCircle), funext fun i ↦ ?_⟩
  rw [torusEmbed_apply, radialProj, AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (1 : ℤ) *
      ((Complex.arg (z i) / (2 * Real.pi) : ℝ) : ℂ) = (Complex.arg (z i) : ℂ) * Complex.I := by
    push_cast; field_simp [Real.pi_ne_zero]
  rw [harg]
  exact (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hz i)))).mpr
    (by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I (z i))

private lemma tendsto_log_add_one_div_atTop {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) :
    Tendsto (fun n ↦ Real.log ((d n : ℝ) + 1) / (d n : ℝ)) atTop (nhds 0) := by
  have hupper : Tendsto (fun n ↦ 2 * Real.sqrt 2 / Real.sqrt (d n : ℝ)) atTop (nhds 0) := by
    have hsqrt := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul (2 * Real.sqrt 2)
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [hd.eventually_ge_atTop 1] with n hn
    exact div_nonneg (Real.log_nonneg (by have : (1 : ℝ) ≤ d n := Nat.one_le_cast.mpr hn; linarith))
      (Nat.cast_nonneg _)
  · filter_upwards [hd.eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ d n := Nat.one_le_cast.mpr hn
    have hx_pos : (0 : ℝ) < d n := by linarith
    have hlog_le : Real.log ((d n : ℝ) + 1) ≤ 2 * Real.sqrt ((d n : ℝ) + 1) := by
      have hsq : Real.log ((d n : ℝ) + 1) = 2 * Real.log (Real.sqrt ((d n : ℝ) + 1)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < d n + 1))]
    have hsqrt_le : Real.sqrt ((d n : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (d n : ℝ) := by
      rw [← Real.sqrt_mul zero_le_two]; exact Real.sqrt_le_sqrt (by linarith)
    calc Real.log ((d n : ℝ) + 1) / (d n : ℝ)
        ≤ (2 * (Real.sqrt 2 * Real.sqrt (d n : ℝ))) / (d n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hx_pos.le
      _ = 2 * Real.sqrt 2 / Real.sqrt (d n : ℝ) := by
          have hs_ne : Real.sqrt (d n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
          field_simp [hs_ne, hx_pos.ne']; linarith [Real.mul_self_sqrt hx_pos.le]

private lemma tendsto_galoisOrbitAverage_char_re {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0)) (a : ι → ℤ) (w : ℂ) :
    Tendsto (fun n ↦ galoisOrbitAverage (ξ n) (fun z ↦ (w * ∏ i, (radialProj z i) ^ (a i)).re))
      atTop (nhds (torusAverage (fun z ↦ (w * ∏ i, (radialProj z i) ^ (a i)).re))) := by
  by_cases ha : a = 0
  · subst ha; simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one,
      galoisOrbitAverage_const, torusAverage_const]; exact tendsto_const_nhds
  · have htorus0 : torusAverage (fun z ↦ (w * ∏ i, (radialProj z i) ^ (a i)).re) = 0 := by
      have hfun : (fun θ : UnitAddTorus ι ↦ (w * ∏ i, (radialProj (torusEmbed ι θ) i) ^ (a i)).re) =
          fun θ ↦ Complex.reCLM (w * ∏ i, (torusEmbed ι θ i) ^ (a i)) :=
        funext fun θ ↦ by simp [radialProj]
      have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
        rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
      have hint : Integrable (fun θ : UnitAddTorus ι ↦ w * ∏ i, (torusEmbed ι θ i) ^ (a i)) :=
        (continuous_const.mul (torusChar a).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [torusAverage_def, hfun, Complex.reCLM.integral_comp_comm hint, integral_const_mul,
        integral_torusEmbed_monomial a, ite_eq_right_iff.mpr fun h ↦ (ha h).elim, mul_zero,
        map_zero]
    rw [htorus0]
    let α : ℕ → ℂ := fun n ↦ ∏ i, (ξ n i) ^ (a i)
    have hα_alg : ∀ n, IsAlgebraic ℚ (α n) := fun n ↦
      (isAlgebraic_and_absLogHeight₁_finset_prod_zpow_le
        (hstrict.isAlgebraicTorusPoint n).isAlgebraicTuple a Finset.univ).1
    have hα_ne : ∀ n, α n ≠ 0 := fun n ↦ Finset.prod_ne_zero_iff.mpr fun i _ ↦
      zpow_ne_zero (a i) ((hstrict.isAlgebraicTorusPoint n).ne_zero i)
    have hα_h := tendsto_absLogHeight₁_prod_zpow hstrict hheight a
    have hrad_tend : Tendsto (fun n ↦ 4 * ‖2 * (Real.pi : ℂ) * Complex.I * w‖ *
        Real.sqrt (4 * NumberField.absLogHeight₁ (α n) +
          64 * Real.log (((minpoly ℚ (α n)).natDegree : ℝ) + 1) /
            ((minpoly ℚ (α n)).natDegree : ℝ))) atTop (nhds 0) := by
      have hinner : Tendsto (fun n ↦ 4 * NumberField.absLogHeight₁ (α n) +
          64 * Real.log (((minpoly ℚ (α n)).natDegree : ℝ) + 1) /
            ((minpoly ℚ (α n)).natDegree : ℝ)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n ↦ 4 * NumberField.absLogHeight₁ (α n)) atTop (nhds 0) := by
          simpa using hα_h.const_mul 4
        have h2 : Tendsto (fun n ↦ 64 * (Real.log (((minpoly ℚ (α n)).natDegree : ℝ) + 1) /
            ((minpoly ℚ (α n)).natDegree : ℝ))) atTop (nhds 0) := by
          simpa using (tendsto_log_add_one_div_atTop
            (tendsto_natDegree_minpoly_prod_zpow hstrict hheight ha)).const_mul 64
        simpa [mul_div_assoc] using h1.add h2
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hinner
      rw [Real.sqrt_zero] at hsqrt
      simpa using hsqrt.const_mul (4 * ‖2 * (Real.pi : ℂ) * Complex.I * w‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrad_tend)
    filter_upwards [hα_h.eventually (Iio_mem_nhds zero_lt_one)] with n hn
    have hcongr : galoisOrbitAverage (ξ n) (fun z ↦ (w * ∏ i, (radialProj z i) ^ (a i)).re) =
        galoisOrbitAverage (ξ n)
          (fun z ↦ (w * ((∏ i, (z i) ^ (a i)) / (‖∏ i, (z i) ^ (a i)‖ : ℂ))).re) :=
      galoisOrbitAverage_congr fun z _ ↦ by
        congr 2; simp only [radialProj, div_zpow, Finset.prod_div_distrib, norm_prod, norm_zpow,
          Complex.ofReal_prod, Complex.ofReal_zpow]
    rw [Real.norm_eq_abs, hcongr, galoisOrbitAverage_prod_zpow (hstrict.isAlgebraicTorusPoint n) a
      (fun u ↦ (w * (u / (‖u‖ : ℂ))).re)]
    let c : ℤ → ℂ := fun _ ↦ 2 * (Real.pi : ℂ) * Complex.I * w
    have htri := PaperLib.TorusEquidistribution.abs_aroots_avg_trigPolyEval_sub_le
      (hα_alg n) (hα_ne n) hn.le c (S := ({1} : Finset ℤ)) (by simp)
    simp only [Finset.sum_singleton] at htri
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heval : ∀ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset,
        PaperLib.Fourier.trigPolyEval (fun k ↦ c k / (2 * Real.pi * Complex.I * (k : ℂ))) {1}
          (β / (‖β‖ : ℂ)) = (w * (β / (‖β‖ : ℂ))).re := fun β hβ ↦ by
      have hβ_ne : β ≠ 0 := fun h0 ↦ by
        subst h0; rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hβ
        have hc0 : (minpoly ℚ (α n)).coeff 0 = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hβ.2
        have hmin_eq : minpoly ℚ (α n) = X := Polynomial.eq_of_monic_of_associated
          (minpoly.monic (hα_alg n).isIntegral) Polynomial.monic_X
          (Polynomial.irreducible_X.associated_of_dvd
            (minpoly.irreducible (hα_alg n).isIntegral) (Polynomial.X_dvd_iff.mpr hc0)).symm
        have hroot := minpoly.aeval ℚ (α n); rw [hmin_eq, Polynomial.aeval_X] at hroot
        exact hα_ne n hroot
      have hu_norm : ‖β / (‖β‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hβ_ne)]
      rw [PaperLib.Fourier.trigPolyEval_def]
      simp only [Finset.sum_singleton, Int.cast_one, mul_one, zero_le_one, ↓reduceIte, hu_norm,
        Complex.ofReal_one, div_one, Int.toNat_one, pow_one, c]
      rw [mul_div_cancel_left₀ _ h2piI]
    rwa [Finset.sum_congr rfl heval] at htri

end BiluProofHelpers

section BiluTheorem

/-- **Bilu's Equidistribution Theorem on Algebraic Tori** (Y. Bilu, *Limit distribution of small
points on algebraic tori*, Duke Math. J. **89** (1997), no. 3, 465–476, Theorem 2.1): if
$(\xi_n)_{n \in \mathbb{N}}$ is a strict sequence in $(\mathbb{C}^\times)^\iota$
whose affine logarithmic Weil height `torusLogHeight (ξ n)` tends to $0$, then for every
compactly supported continuous observable $\varphi : (\iota \to \mathbb{C}) \to \mathbb{R}$, the
normalized Galois orbit averages `galoisOrbitAverage (ξ n) φ` converge to the unit-torus Haar
average `torusAverage φ`. -/
theorem bilu_equidistribution {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Filter.Tendsto (fun n ↦ torusLogHeight (ξ n)) Filter.atTop (nhds 0))
    {φ : (ι → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Filter.Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ) Filter.atTop
      (nhds (torusAverage φ)) := by
  have hrad := tendsto_galoisOrbitAverage_sub_radialProj hstrict hheight hcont hsupp
  have hproj : Tendsto (fun n ↦ galoisOrbitAverage (ξ n) (fun z ↦ φ (radialProj z)))
      atTop (nhds (torusAverage φ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨A, c, happrox⟩ := exists_trigPoly_approx_torus hcont (by linarith : 0 < ε / 3)
    let ψ : (ι → ℤ) → (ι → ℂ) → ℝ := fun a z ↦ (c a * ∏ i, (radialProj z i) ^ (a i)).re
    let P : (ι → ℂ) → ℝ := fun z ↦ ∑ a ∈ A, ψ a z
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
      rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]; infer_instance
    have hψ_int : ∀ a : ι → ℤ, Integrable (fun θ : UnitAddTorus ι ↦ ψ a (torusEmbed ι θ)) :=
      fun a ↦ by
        have h : (fun θ : UnitAddTorus ι ↦ ψ a (torusEmbed ι θ)) =
            fun θ ↦ (c a * torusChar a θ).re := funext fun θ ↦ by simp [ψ, radialProj, torusChar]
        rw [h]; exact (Complex.continuous_re.comp
          (continuous_const.mul (torusChar a).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hP_gal : Tendsto (fun n ↦ galoisOrbitAverage (ξ n) P) atTop (nhds (torusAverage P)) := by
      rw [show (fun n ↦ galoisOrbitAverage (ξ n) P) = fun n ↦ ∑ a ∈ A, galoisOrbitAverage (ξ n)
            (ψ a) from funext fun n ↦ galoisOrbitAverage_sum A (ξ n) ψ,
        show torusAverage P = ∑ a ∈ A, torusAverage (ψ a) by
          simp only [torusAverage_def, P]
          exact MeasureTheory.integral_finsetSum A fun a _ ↦ hψ_int a]
      exact tendsto_finsetSum A fun a _ ↦ tendsto_galoisOrbitAverage_char_re hstrict hheight a (c a)
    have htorus_diff : |torusAverage φ - torusAverage P| ≤ ε / 3 := by
      have hφ_int : Integrable (fun θ : UnitAddTorus ι ↦ φ (torusEmbed ι θ)) :=
        (hcont.comp (continuous_torusEmbed ι)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hP_int : Integrable (fun θ : UnitAddTorus ι ↦ P (torusEmbed ι θ)) :=
        MeasureTheory.integrable_finsetSum A fun a _ ↦ hψ_int a
      rw [torusAverage_def, torusAverage_def, ← integral_sub hφ_int hP_int]
      calc |∫ θ : UnitAddTorus ι, (φ (torusEmbed ι θ) - P (torusEmbed ι θ))|
          ≤ ∫ θ : UnitAddTorus ι, |φ (torusEmbed ι θ) - P (torusEmbed ι θ)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _θ : UnitAddTorus ι, (ε / 3) :=
            integral_mono (hφ_int.sub hP_int).abs (integrable_const _) fun θ ↦ by
              simpa [P, ψ, radialProj] using happrox θ
        _ = ε / 3 := by simp
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hP_gal (ε / 3) (by linarith)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hgal_diff : |galoisOrbitAverage (ξ n) (fun z ↦ φ (radialProj z)) -
        galoisOrbitAverage (ξ n) P| ≤ ε / 3 := by
      rw [← galoisOrbitAverage_sub]
      calc |galoisOrbitAverage (ξ n) (fun z ↦ φ (radialProj z) - P z)|
          ≤ galoisOrbitAverage (ξ n) (fun z ↦ |φ (radialProj z) - P z|) :=
            abs_galoisOrbitAverage_le _ _
        _ ≤ galoisOrbitAverage (ξ n) (fun _ ↦ ε / 3) := galoisOrbitAverage_mono fun z hz ↦ by
            obtain ⟨θ, hθ⟩ := exists_torusEmbed_eq_radialProj
              ((hstrict.isAlgebraicTorusPoint n).of_mem_galoisOrbit hz).ne_zero
            rw [← hθ, show P z = ∑ a ∈ A, (c a * ∏ i, (torusEmbed ι θ i) ^ (a i)).re by
              simp only [P, ψ, hθ]]
            exact happrox θ
        _ = ε / 3 := galoisOrbitAverage_const _ _
    have hPn : |galoisOrbitAverage (ξ n) P - torusAverage P| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn
    rw [Real.dist_eq]
    have h1 := abs_add_le (galoisOrbitAverage (ξ n) (fun z ↦ φ (radialProj z)) -
      galoisOrbitAverage (ξ n) P) (galoisOrbitAverage (ξ n) P - torusAverage φ)
    have h2 := abs_add_le (galoisOrbitAverage (ξ n) P - torusAverage P)
      (torusAverage P - torusAverage φ)
    rw [sub_add_sub_cancel] at h1 h2; rw [abs_sub_comm (torusAverage P)] at h2; linarith
  simpa using hrad.add hproj

/-- Probability-measure integral formulation of `bilu_equidistribution` in terms of
`galoisOrbitMeasure` and `torusHaarMeasure`. -/
theorem bilu_equidistribution_measure {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0))
    {φ : (ι → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto (fun n ↦ ∫ z, φ z ∂(galoisOrbitMeasure (ξ n))) atTop
      (nhds (∫ z, φ z ∂(torusHaarMeasure ι))) := by
  simp_rw [integral_galoisOrbitMeasure, integral_torusHaarMeasure hcont]
  exact bilu_equidistribution hstrict hheight hcont hsupp

/-- **Polyannulus localization of Bilu's equidistribution theorem.** If all Galois conjugates in
`galoisOrbit (ξ n)` eventually lie in the closed polyannulus
$A(r, R) = \{z \in \mathbb{C}^\iota \mid \forall i,\, r \le \|z_i\| \le R\}$ with
$r \le 1 \le R$, then equidistribution holds for every observable $\varphi$ continuous on
$A(r, R)$ (even when $\varphi$ has singularities outside $A(r, R)$). -/
theorem bilu_equidistribution_of_eventually_annulus {ι : Type*} [Fintype ι] {ξ : ℕ → ι → ℂ}
    (hstrict : IsStrictTorusSeq ξ)
    (hheight : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0))
    {r R : ℝ} (hr1 : r ≤ 1) (h1R : 1 ≤ R)
    (hann : ∀ᶠ n in atTop, ∀ z ∈ galoisOrbit (ξ n), ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R)
    {φ : (ι → ℂ) → ℝ}
    (hcont : ContinuousOn φ {z : ι → ℂ | ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R}) :
    Tendsto (fun n ↦ galoisOrbitAverage (ξ n) φ) atTop (nhds (torusAverage φ)) := by
  set S : Set (ι → ℂ) := {z : ι → ℂ | ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R}
  have hS_closed : IsClosed S := by
    have hS_eq : S = ⋂ i : ι,
        {z : ι → ℂ | r ≤ ‖z i‖} ∩ {z : ι → ℂ | ‖z i‖ ≤ R} := by
      ext z
      simp [S]
    rw [hS_eq]
    exact isClosed_iInter fun i ↦
      (isClosed_le continuous_const (continuous_norm.comp (continuous_apply i))).inter
        (isClosed_le (continuous_norm.comp (continuous_apply i)) continuous_const)
  let f₀ : C(S, ℝ) := ⟨S.domRestrict φ, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hS_closed f₀
  let χ : (ι → ℂ) → ℝ := fun z ↦ max 0 (min 1 (R + 1 - ‖z‖))
  let ψ : (ι → ℂ) → ℝ := fun z ↦ χ z * g z
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))
  have hψ_cont : Continuous ψ := hχ_cont.mul g.continuous
  have hψ_supp : HasCompactSupport ψ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ι → ℂ) (R + 1)) fun z hz ↦ ?_
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    apply hz
    have hχ0 : χ z = 0 := by
      dsimp only [χ]
      have hmin : min 1 (R + 1 - ‖z‖) ≤ 0 := min_le_of_right_le (by linarith)
      exact max_eq_left hmin
    simp [ψ, hχ0]
  have hψ_eq_on_S : ∀ z ∈ S, ψ z = φ z := by
    intro z hz
    have hnorm_le : ‖z‖ ≤ R :=
      (pi_norm_le_iff_of_nonneg (zero_le_one.trans h1R)).mpr fun i ↦ (hz i).2
    have hχ1 : χ z = 1 := by
      dsimp only [χ]
      have hmin : min 1 (R + 1 - ‖z‖) = 1 := min_eq_left (by linarith)
      rw [hmin]
      exact max_eq_right zero_le_one
    have hg_eq : g z = φ z := ContinuousMap.congr_fun hg ⟨z, hz⟩
    simp [ψ, hχ1, hg_eq]
  have htorus_eq : torusAverage ψ = torusAverage φ := by
    rw [torusAverage_def, torusAverage_def]
    congr 1
    ext θ
    exact hψ_eq_on_S (torusEmbed ι θ) fun i ↦ by
      rw [norm_torusEmbed_apply]
      exact ⟨hr1, h1R⟩
  have hgal_eq : ∀ᶠ n in atTop, galoisOrbitAverage (ξ n) ψ = galoisOrbitAverage (ξ n) φ := by
    filter_upwards [hann] with n hn
    exact galoisOrbitAverage_congr fun z hz ↦ hψ_eq_on_S z (hn z hz)
  rw [← htorus_eq]
  exact (bilu_equidistribution hstrict hheight hψ_cont hψ_supp).congr' hgal_eq

/-- **One-dimensional Bilu equidistribution.** For a sequence of nonzero algebraic numbers
$\alpha_n \in \mathbb{C}^\times$ with $\deg_{\mathbb{Q}}(\alpha_n) \to \infty$ and
$h(\alpha_n) \to 0$, the averages of any compactly supported continuous $\varphi : \mathbb{C} \to
\mathbb{R}$ over the conjugates of $\alpha_n$ converge to $\int_{\mathbb{R}/\mathbb{Z}}
\varphi(e^{2\pi i \theta})\, d\theta$. -/
theorem bilu_equidistribution_one_dim {α : ℕ → ℂ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0)
    (hdeg : Tendsto (fun n ↦ (minpoly ℚ (α n)).natDegree) atTop atTop)
    (hheight : Tendsto (fun n ↦ NumberField.absLogHeight₁ (α n)) atTop (nhds 0))
    {φ : ℂ → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto
      (fun n ↦ ((minpoly ℚ (α n)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset, φ β)
      atTop (nhds (∫ θ : UnitAddCircle, φ (AddCircle.fourier 1 θ))) := by
  let ξ : ℕ → Fin 1 → ℂ := fun n _ ↦ α n
  let Φ : (Fin 1 → ℂ) → ℝ := φ ∘ Homeomorph.funUnique (Fin 1) ℂ
  have hstrict : IsStrictTorusSeq ξ := isStrictTorusSeq_fin_one_of_tendsto_natDegree hα hdeg
  have hheight' : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0) := by
    simpa only [ξ, torusLogHeight_fin_one] using hheight
  have hΦ_cont : Continuous Φ := hcont.comp (Homeomorph.funUnique (Fin 1) ℂ).continuous
  have hΦ_supp : HasCompactSupport Φ := hsupp.comp_homeomorph (Homeomorph.funUnique (Fin 1) ℂ)
  have hbilu := bilu_equidistribution hstrict hheight' hΦ_cont hΦ_supp
  rw [torusAverage_fin_one] at hbilu
  refine (hbilu.congr' (Eventually.of_forall fun n ↦ ?_))
  rw [galoisOrbitAverage_fin_one (hα n).1 Φ]
  rfl

/-- Annulus-localized one-dimensional Bilu equidistribution for observables continuous on
$\{z \in \mathbb{C} \mid r \le \|z\| \le R\}$. -/
theorem bilu_equidistribution_one_dim_of_eventually_annulus {α : ℕ → ℂ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0)
    (hdeg : Tendsto (fun n ↦ (minpoly ℚ (α n)).natDegree) atTop atTop)
    (hheight : Tendsto (fun n ↦ NumberField.absLogHeight₁ (α n)) atTop (nhds 0))
    {r R : ℝ} (hr1 : r ≤ 1) (h1R : 1 ≤ R)
    (hann : ∀ᶠ n in atTop, ∀ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset, r ≤ ‖β‖ ∧ ‖β‖ ≤ R)
    {φ : ℂ → ℝ} (hcont : ContinuousOn φ {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}) :
    Tendsto
      (fun n ↦ ((minpoly ℚ (α n)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset, φ β)
      atTop (nhds (∫ θ : UnitAddCircle, φ (AddCircle.fourier 1 θ))) := by
  let ξ : ℕ → Fin 1 → ℂ := fun n _ ↦ α n
  let Φ : (Fin 1 → ℂ) → ℝ := fun z ↦ φ (z 0)
  have hstrict : IsStrictTorusSeq ξ := isStrictTorusSeq_fin_one_of_tendsto_natDegree hα hdeg
  have hheight' : Tendsto (fun n ↦ torusLogHeight (ξ n)) atTop (nhds 0) := by
    simpa only [ξ, torusLogHeight_fin_one] using hheight
  have hann' : ∀ᶠ n in atTop, ∀ z ∈ galoisOrbit (ξ n), ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R := by
    filter_upwards [hann] with n hn z hz i
    fin_cases i
    rw [galoisOrbit_fin_one (hα n).1, Finset.mem_image] at hz
    rcases hz with ⟨β, hβ, rfl⟩
    exact hn β hβ
  have hΦ_cont : ContinuousOn Φ {z : Fin 1 → ℂ | ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R} :=
    hcont.comp (continuous_apply 0).continuousOn fun z hz ↦ hz 0
  have hbilu :=
    bilu_equidistribution_of_eventually_annulus hstrict hheight' hr1 h1R hann' hΦ_cont
  rw [torusAverage_fin_one] at hbilu
  exact hbilu.congr' (Eventually.of_forall fun n ↦ galoisOrbitAverage_fin_one (hα n).1 Φ)

/-- **Two-dimensional power-pair Bilu equidistribution.** If each $\alpha_n \in \mathbb{C}^\times$
is algebraic and not a root of unity, $d_n \to \infty$, and
`torusLogHeight ![α n, α n ^ d n] → 0`, then the conjugate averages of $(\beta, \beta^{d_n})$
equidistribute toward `torusAverage` on $(\mathbb{C}^\times)^2$. -/
theorem bilu_equidistribution_pair_pow {α : ℕ → ℂ} {d : ℕ → ℕ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0 ∧ ∀ k : ℕ, 0 < k → α n ^ k ≠ 1)
    (hd : Tendsto d atTop atTop)
    (hheight : Tendsto (fun n ↦ torusLogHeight ![α n, α n ^ d n]) atTop (nhds 0))
    {φ : (Fin 2 → ℂ) → ℝ} (hcont : Continuous φ) (hsupp : HasCompactSupport φ) :
    Tendsto
      (fun n ↦ ((minpoly ℚ (α n)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset, φ ![β, β ^ d n])
      atTop (nhds (torusAverage φ)) := by
  have hstrict := isStrictTorusSeq_pair_pow hα hd
  have hbilu := bilu_equidistribution hstrict hheight hcont hsupp
  exact hbilu.congr' (Eventually.of_forall fun n ↦
    galoisOrbitAverage_pair_pow (hα n).1 (d n) φ)

/-- Polyannulus-localized two-dimensional power-pair Bilu equidistribution for observables
continuous on $\{z : \mathrm{Fin}\, 2 \to \mathbb{C} \mid \forall i,\, r \le \|z_i\| \le R\}$. -/
theorem bilu_equidistribution_pair_pow_of_eventually_annulus {α : ℕ → ℂ} {d : ℕ → ℕ}
    (hα : ∀ n, IsAlgebraic ℚ (α n) ∧ α n ≠ 0 ∧ ∀ k : ℕ, 0 < k → α n ^ k ≠ 1)
    (hd : Tendsto d atTop atTop)
    (hheight : Tendsto (fun n ↦ torusLogHeight ![α n, α n ^ d n]) atTop (nhds 0))
    {r R : ℝ} (hr1 : r ≤ 1) (h1R : 1 ≤ R)
    (hann : ∀ᶠ n in atTop, ∀ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset,
      (r ≤ ‖β‖ ∧ ‖β‖ ≤ R) ∧ (r ≤ ‖β ^ d n‖ ∧ ‖β ^ d n‖ ≤ R))
    {φ : (Fin 2 → ℂ) → ℝ}
    (hcont : ContinuousOn φ {z : Fin 2 → ℂ | ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R}) :
    Tendsto
      (fun n ↦ ((minpoly ℚ (α n)).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ (α n)).aroots ℂ).toFinset, φ ![β, β ^ d n])
      atTop (nhds (torusAverage φ)) := by
  have hstrict := isStrictTorusSeq_pair_pow hα hd
  have hann' : ∀ᶠ n in atTop,
      ∀ z ∈ galoisOrbit ![α n, α n ^ d n], ∀ i, r ≤ ‖z i‖ ∧ ‖z i‖ ≤ R := by
    filter_upwards [hann] with n hn z hz i
    rw [galoisOrbit_pair_pow (hα n).1 (d n), Finset.mem_image] at hz
    rcases hz with ⟨β, hβ, rfl⟩
    fin_cases i
    · exact (hn β hβ).1
    · exact (hn β hβ).2
  have hbilu :=
    bilu_equidistribution_of_eventually_annulus hstrict hheight hr1 h1R hann' hcont
  exact hbilu.congr' (Eventually.of_forall fun n ↦
    galoisOrbitAverage_pair_pow (hα n).1 (d n) φ)

end BiluTheorem

end TorusEquidistribution
