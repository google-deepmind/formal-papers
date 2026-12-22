module

public import PaperLib.Topology.Separation.PSpace

/-!
# Pseudo-Rank and Rank Functions on Associative Rings

This module develops pseudo-rank functions (`Ring.IsPseudoRankFunction`) and rank functions
(`Ring.IsRankFunction`) on associative unital rings (Goodearl, *Von Neumann Regular Rings*,
Chapter 16 and Lemma 19.1), together with their elementary calculus, functoriality under ring
homomorphisms, automatic subadditivity on commutative von Neumann regular rings, induced
pseudometric/metric topological ring structures, uniform continuity, closed kernel ideals, and
concrete separation and sharpness witnesses.

## Main declarations

- `Ring.IsPseudoRankFunction`, `Ring.IsRankFunction`, `Ring.isPseudoRankFunction_def`,
  `Ring.isPseudoRankFunction_iff`, `Ring.isRankFunction_def`, `Ring.isRankFunction_iff`:
  axiomatic definitions and unfolding lemmas for pseudo-rank and rank functions.
- `Ring.N_nonneg`, `Ring.N_le_one`, `Ring.N_one`, `Ring.N_zero`, `Ring.N_neg`,
  `Ring.N_mul_le_left`, `Ring.N_mul_le_right`, `Ring.N_add_le`, `Ring.N_sub_le`,
  `Ring.abs_N_sub_le`, `Ring.IsPseudoRankFunction.comp_ringHom`,
  `Ring.IsRankFunction.comp_ringHom_of_injective`: basic calculus and pullback functoriality.
- `Ring.isPseudoRankFunction_of_commRing_isVonNeumannRegular`: automatic subadditivity on
  commutative von Neumann regular rings from axioms (i)–(iv) alone.
- `Ring.pseudoMetricSpaceOfIsPseudoRankFunction`, `Ring.metricSpaceOfIsRankFunction`,
  `Ring.isTopologicalRing_of_isPseudoRankFunction`,
  `Ring.uniformContinuous_of_isPseudoRankFunction`, `Ring.kerIdealOfIsPseudoRankFunction`,
  `Ring.isClosed_kerIdealOfIsPseudoRankFunction`, `Ring.t2Space_of_isPseudoRankFunction_iff`:
  Goodearl's Lemma 19.1 induced topological ring, uniform continuity of `N`, and closed kernel
  ideal.
- `Ring.divisionRingRank`, `Ring.isRankFunction_divisionRingRank`, `Ring.isRankFunction_realRank`,
  `Ring.realProdFstPseudoRank`, `Ring.isPseudoRankFunction_realProdFstPseudoRank`,
  `Ring.not_isRankFunction_realProdFstPseudoRank`, `Ring.constOne_real_sharpness`,
  `Ring.intNonSubadditiveMap`, `Ring.intNonSubadditiveMap_sharpness`: canonical rank, non-rank
  pseudo-rank, and hypothesis-sharpness witnesses.

## References

* Amrita Dey, *On the topology of convergence in measure, defined on the ring
  $\mathcal{M}(X,\mathscr{A},μ)$*, arXiv:2505.19780 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Ring

/-! ### 1. Definitions and Elementary Calculus -/

section Definitions

variable {R : Type*} [Ring R]

/-- A function `N : R → ℝ` on a unital ring `R` is a *pseudo-rank function* if it satisfies:
1. `N x ∈ Set.Icc (0 : ℝ) 1` for all `x : R`;
2. `N 1 = 1`;
3. `N (x * y) ≤ N x` and `N (x * y) ≤ N y` for all `x, y : R`;
4. `N (e + f) = N e + N f` for all orthogonal idempotents `e, f : R` (`e * e = e`, `f * f = f`,
   `e * f = 0`, `f * e = 0`);
5. `N (x + y) ≤ N x + N y` for all `x, y : R`. -/
def IsPseudoRankFunction (N : R → ℝ) : Prop :=
  (∀ x : R, N x ∈ Set.Icc (0 : ℝ) 1) ∧
    N 1 = 1 ∧
    (∀ x y : R, N (x * y) ≤ N x ∧ N (x * y) ≤ N y) ∧
    (∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → f * e = 0 →
      N (e + f) = N e + N f) ∧
    (∀ x y : R, N (x + y) ≤ N x + N y)

/-- Definitional unfolding of `Ring.IsPseudoRankFunction`. -/
lemma isPseudoRankFunction_def (N : R → ℝ) :
    IsPseudoRankFunction N =
      ((∀ x : R, N x ∈ Set.Icc (0 : ℝ) 1) ∧
        N 1 = 1 ∧
        (∀ x y : R, N (x * y) ≤ N x ∧ N (x * y) ≤ N y) ∧
        (∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → f * e = 0 →
          N (e + f) = N e + N f) ∧
        (∀ x y : R, N (x + y) ≤ N x + N y)) :=
  rfl

/-- Characterization of `Ring.IsPseudoRankFunction`. -/
@[simp, grind =]
theorem isPseudoRankFunction_iff {N : R → ℝ} :
    IsPseudoRankFunction N ↔
      (∀ x : R, N x ∈ Set.Icc (0 : ℝ) 1) ∧
        N 1 = 1 ∧
        (∀ x y : R, N (x * y) ≤ N x ∧ N (x * y) ≤ N y) ∧
        (∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → f * e = 0 →
          N (e + f) = N e + N f) ∧
        (∀ x y : R, N (x + y) ≤ N x + N y) :=
  Iff.rfl

/-- A pseudo-rank function `N : R → ℝ` on a unital ring `R` is a *rank function* if it is strictly
positive on every nonzero element (`∀ x : R, x ≠ 0 → 0 < N x`). -/
def IsRankFunction (N : R → ℝ) : Prop :=
  IsPseudoRankFunction N ∧ ∀ x : R, x ≠ 0 → 0 < N x

/-- Definitional unfolding of `Ring.IsRankFunction`. -/
lemma isRankFunction_def (N : R → ℝ) :
    IsRankFunction N = (IsPseudoRankFunction N ∧ ∀ x : R, x ≠ 0 → 0 < N x) :=
  rfl

/-- Characterization of `Ring.IsRankFunction`. -/
@[simp, grind =]
theorem isRankFunction_iff {N : R → ℝ} :
    IsRankFunction N ↔ IsPseudoRankFunction N ∧ ∀ x : R, x ≠ 0 → 0 < N x :=
  Iff.rfl

end Definitions

section BasicCalculus

variable {R : Type*} [Ring R] {N : R → ℝ}

/-- Every value `N x` of a pseudo-rank function is nonnegative. -/
theorem N_nonneg (hN : IsPseudoRankFunction N) (x : R) : 0 ≤ N x :=
  (hN.1 x).1

/-- Every value `N x` of a pseudo-rank function is at most `1`. -/
theorem N_le_one (hN : IsPseudoRankFunction N) (x : R) : N x ≤ 1 :=
  (hN.1 x).2

/-- A pseudo-rank function maps `1` to `1`. -/
theorem N_one (hN : IsPseudoRankFunction N) : N 1 = 1 :=
  hN.2.1

/-- A pseudo-rank function vanishes at `0`, deduced from orthogonal idempotency `0 + 0 = 0`. -/
theorem N_zero (hN : IsPseudoRankFunction N) : N 0 = 0 := by
  have h0_idem : IsIdempotentElem (0 : R) := by simp [IsIdempotentElem]
  have hadd := hN.2.2.2.1 0 0 h0_idem h0_idem (mul_zero 0) (mul_zero 0)
  rw [add_zero] at hadd
  linarith

/-- For a pseudo-rank function `N`, `N (x * y) ≤ N x`. -/
theorem N_mul_le_left (hN : IsPseudoRankFunction N) (x y : R) : N (x * y) ≤ N x :=
  (hN.2.2.1 x y).1

/-- For a pseudo-rank function `N`, `N (x * y) ≤ N y`. -/
theorem N_mul_le_right (hN : IsPseudoRankFunction N) (x y : R) : N (x * y) ≤ N y :=
  (hN.2.2.1 x y).2

/-- A pseudo-rank function is invariant under negation: `N (-x) = N x`. -/
theorem N_neg (hN : IsPseudoRankFunction N) (x : R) : N (-x) = N x := by
  refine le_antisymm ?_ ?_
  · calc
      N (-x) = N ((-1 : R) * x) := by rw [neg_one_mul]
      _ ≤ N x := N_mul_le_right hN (-1) x
  · calc
      N x = N ((-1 : R) * (-x)) := by rw [neg_one_mul, neg_neg]
      _ ≤ N (-x) := N_mul_le_right hN (-1) (-x)

/-- A pseudo-rank function is subadditive: `N (x + y) ≤ N x + N y`. -/
theorem N_add_le (hN : IsPseudoRankFunction N) (x y : R) : N (x + y) ≤ N x + N y :=
  hN.2.2.2.2 x y

/-- A pseudo-rank function satisfies `N (x - y) ≤ N x + N y`. -/
theorem N_sub_le (hN : IsPseudoRankFunction N) (x y : R) : N (x - y) ≤ N x + N y := by
  calc
    N (x - y) = N (x + -y) := by rw [sub_eq_add_neg]
    _ ≤ N x + N (-y) := N_add_le hN x (-y)
    _ = N x + N y := by rw [N_neg hN]

/-- Reverse triangle inequality for a pseudo-rank function: `|N x - N y| ≤ N (x - y)`. -/
theorem abs_N_sub_le (hN : IsPseudoRankFunction N) (x y : R) : |N x - N y| ≤ N (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h : N x ≤ N (x - y) + N y := by
      simpa only [sub_add_cancel] using N_add_le hN (x - y) y
    linarith
  · have h : N y ≤ N (y - x) + N x := by
      simpa only [sub_add_cancel] using N_add_le hN (y - x) x
    rw [← neg_sub x y, N_neg hN] at h
    linarith

/-- Every rank function is in particular a pseudo-rank function. -/
theorem IsRankFunction.isPseudoRankFunction (hN : IsRankFunction N) : IsPseudoRankFunction N :=
  hN.1

/-- A rank function is strictly positive on every nonzero element. -/
theorem IsRankFunction.pos_of_ne_zero (hN : IsRankFunction N) {x : R} (hx : x ≠ 0) : 0 < N x :=
  hN.2 x hx

/-- A rank function vanishes precisely at `0`. -/
theorem IsRankFunction.eq_zero_iff (hN : IsRankFunction N) {x : R} : N x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ N_zero hN.1⟩
  by_contra hne
  exact (hN.2 x hne).ne' hx

/-- Pullback of a pseudo-rank function along any unital ring homomorphism `φ : R →+* S` is a
pseudo-rank function on `R`. -/
theorem IsPseudoRankFunction.comp_ringHom {S : Type*} [Ring S] {N : S → ℝ}
    (hN : IsPseudoRankFunction N) (φ : R →+* S) : IsPseudoRankFunction (N ∘ φ) := by
  refine ⟨fun x ↦ hN.1 (φ x), ?_, fun x y ↦ ?_, fun e f he hf hef hfe ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Function.comp_apply, map_one, N_one hN]
  · simp only [Function.comp_apply, map_mul]
    exact hN.2.2.1 (φ x) (φ y)
  · simp only [Function.comp_apply, map_add]
    exact hN.2.2.2.1 (φ e) (φ f) (he.map φ) (hf.map φ)
      (by rw [← map_mul, hef, map_zero]) (by rw [← map_mul, hfe, map_zero])
  · simp only [Function.comp_apply, map_add]
    exact N_add_le hN (φ x) (φ y)

/-- Pullback of a rank function along an injective unital ring homomorphism `φ : R →+* S` is a
rank function on `R`. -/
theorem IsRankFunction.comp_ringHom_of_injective {S : Type*} [Ring S] {N : S → ℝ}
    (hN : IsRankFunction N) (φ : R →+* S) (hφ : Function.Injective φ) :
    IsRankFunction (N ∘ φ) :=
  ⟨hN.1.comp_ringHom φ, fun x hx ↦ hN.2 (φ x) fun h0 ↦ hx (hφ (h0.trans (map_zero φ).symm))⟩

end BasicCalculus

/-! ### 2. Automatic Subadditivity on Commutative Von Neumann Regular Rings -/

section CommVNR

/-- **Automatic subadditivity on commutative von Neumann regular rings**: on a commutative von
Neumann regular ring `R`, axioms (i)–(iv) alone force subadditivity `N (x + y) ≤ N x + N y` and
hence `Ring.IsPseudoRankFunction N`. -/
theorem isPseudoRankFunction_of_commRing_isVonNeumannRegular
    {R : Type*} [CommRing R] [Ring.IsVonNeumannRegular R] {N : R → ℝ}
    (hIcc : ∀ x : R, N x ∈ Set.Icc (0 : ℝ) 1)
    (hOne : N 1 = 1)
    (hMul : ∀ x y : R, N (x * y) ≤ N x ∧ N (x * y) ≤ N y)
    (hAdd : ∀ e f : R, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → f * e = 0 →
      N (e + f) = N e + N f) :
    IsPseudoRankFunction N := by
  refine ⟨hIcc, hOne, hMul, hAdd, fun x y ↦ ?_⟩
  obtain ⟨a, ha⟩ := Ring.IsVonNeumannRegular.exists_mul_self x
  obtain ⟨b, hb⟩ := Ring.IsVonNeumannRegular.exists_mul_self y
  let e : R := x * a
  let f : R := y * b
  let g : R := (1 - e) * f
  have he : IsIdempotentElem e := by
    change (x * a) * (x * a) = x * a
    calc
      (x * a) * (x * a) = (x * a * x) * a := by ring
      _ = x * a := by rw [ha]
  have hf : IsIdempotentElem f := by
    change (y * b) * (y * b) = y * b
    calc
      (y * b) * (y * b) = (y * b * y) * b := by ring
      _ = y * b := by rw [hb]
  have hg : IsIdempotentElem g := by
    change ((1 - e) * f) * ((1 - e) * f) = (1 - e) * f
    calc
      ((1 - e) * f) * ((1 - e) * f) = ((1 - e) * (1 - e)) * (f * f) := by ring
      _ = (1 - e) * f := by
        rw [hf.eq]
        have h1e : (1 - e) * (1 - e) = 1 - e := by
          calc
            (1 - e) * (1 - e) = 1 - e - e + e * e := by ring
            _ = 1 - e := by rw [he.eq]; ring
        rw [h1e]
  have heg : e * g = 0 := by
    calc
      e * g = (e * (1 - e)) * f := by ring
      _ = (e - e * e) * f := by ring
      _ = 0 := by rw [he.eq, sub_self, zero_mul]
  have hge : g * e = 0 := by rw [mul_comm, heg]
  have hxe : x * e = x := by
    calc
      x * e = x * a * x := by ring
      _ = x := ha
  have hyf : y * f = y := by
    calc
      y * f = y * b * y := by ring
      _ = y := hb
  have hfactor : (x + y) * (e + g) = x + y := by
    calc
      (x + y) * (e + g) = x * e + (x - x * e) * f + y * e + (1 - e) * (y * f) := by
        dsimp only [g]; ring
      _ = x + (x - x) * f + y * e + (1 - e) * y := by rw [hxe, hyf]
      _ = x + y := by ring
  calc
    N (x + y) = N ((x + y) * (e + g)) := by rw [hfactor]
    _ ≤ N (e + g) := (hMul (x + y) (e + g)).2
    _ = N e + N g := hAdd e g he hg heg hge
    _ ≤ N x + N f := add_le_add (hMul x a).1 (hMul (1 - e) f).2
    _ ≤ N x + N y := add_le_add le_rfl (hMul y b).1

end CommVNR

/-! ### 3. Goodearl Lemma 19.1: Induced Topological Ring and Kernel Ideal -/

section TopologicalRingAndKernel

open scoped Topology

/-- The pseudometric space structure on a unital ring `R` induced by a pseudo-rank function `N`
via `dist x y = N (x - y)` (explicitly a `def`, not an `instance`, to avoid typeclass diamonds). -/
@[instance_reducible]
noncomputable def pseudoMetricSpaceOfIsPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) : PseudoMetricSpace R where
  dist x y := N (x - y)
  dist_self x := by rw [sub_self, N_zero hN]
  dist_comm x y := by rw [← neg_sub y x, N_neg hN]
  dist_triangle x y z := by
    calc
      N (x - z) = N ((x - y) + (y - z)) := by rw [sub_add_sub_cancel]
      _ ≤ N (x - y) + N (y - z) := N_add_le hN (x - y) (y - z)

/-- Distance formula for `Ring.pseudoMetricSpaceOfIsPseudoRankFunction`. -/
@[simp]
theorem pseudoMetricSpaceOfIsPseudoRankFunction_dist {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) (x y : R) :
    @Dist.dist R (pseudoMetricSpaceOfIsPseudoRankFunction hN).toDist x y = N (x - y) :=
  rfl

/-- The metric space structure on a unital ring `R` induced by a rank function `N` via
`dist x y = N (x - y)` (explicitly a `def`, not an `instance`, to avoid typeclass diamonds). -/
@[instance_reducible]
noncomputable def metricSpaceOfIsRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsRankFunction N) : MetricSpace R :=
  { pseudoMetricSpaceOfIsPseudoRankFunction hN.1 with
    eq_of_dist_eq_zero := fun {x y} hxy ↦ by
      have hsub : x - y = 0 := hN.eq_zero_iff.mp hxy
      exact sub_eq_zero.mp hsub }

/-- Underlying pseudometric space of `Ring.metricSpaceOfIsRankFunction`. -/
theorem metricSpaceOfIsRankFunction_toPseudoMetricSpace {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsRankFunction N) :
    (metricSpaceOfIsRankFunction hN).toPseudoMetricSpace =
      pseudoMetricSpaceOfIsPseudoRankFunction hN.1 :=
  rfl

/-- Distance formula for `Ring.metricSpaceOfIsRankFunction`. -/
@[simp]
theorem metricSpaceOfIsRankFunction_dist {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsRankFunction N) (x y : R) :
    @Dist.dist R (metricSpaceOfIsRankFunction hN).toDist x y = N (x - y) :=
  rfl

/-- **Goodearl Lemma 19.1 (Topological ring structure)**: any unital ring `R` equipped with the
pseudometric topology induced by a pseudo-rank function `N` is a topological ring. -/
theorem isTopologicalRing_of_isPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) :
    @IsTopologicalRing R
      (pseudoMetricSpaceOfIsPseudoRankFunction hN).toUniformSpace.toTopologicalSpace _ := by
  let _ : PseudoMetricSpace R := pseudoMetricSpaceOfIsPseudoRankFunction hN
  refine IsTopologicalSemiring.toIsTopologicalRing { continuous_add := ?_, continuous_mul := ?_ }
  · refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : Metric.ball p.1 (ε / 2) ×ˢ Metric.ball p.2 (ε / 2) ∈ 𝓝 p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 (half_pos hε))
        (Metric.ball_mem_nhds p.2 (half_pos hε))
    refine Filter.mem_of_superset hmem fun q hq ↦ ?_
    have h1 : N (q.1 - p.1) < ε / 2 := hq.1
    have h2 : N (q.2 - p.2) < ε / 2 := hq.2
    calc
      dist (q.1 + q.2) (p.1 + p.2) = N ((q.1 + q.2) - (p.1 + p.2)) := rfl
      _ = N ((q.1 - p.1) + (q.2 - p.2)) := by
        rw [show (q.1 + q.2) - (p.1 + p.2) = (q.1 - p.1) + (q.2 - p.2) by abel]
      _ ≤ N (q.1 - p.1) + N (q.2 - p.2) := N_add_le hN (q.1 - p.1) (q.2 - p.2)
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  · refine continuous_iff_continuousAt.mpr fun p ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have hmem : Metric.ball p.1 (ε / 2) ×ˢ Metric.ball p.2 (ε / 2) ∈ 𝓝 p := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 (half_pos hε))
        (Metric.ball_mem_nhds p.2 (half_pos hε))
    refine Filter.mem_of_superset hmem fun q hq ↦ ?_
    have h1 : N (q.1 - p.1) < ε / 2 := hq.1
    have h2 : N (q.2 - p.2) < ε / 2 := hq.2
    have hmul_sub : q.1 * q.2 - p.1 * p.2 = q.1 * (q.2 - p.2) + (q.1 - p.1) * p.2 := by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]
    calc
      dist (q.1 * q.2) (p.1 * p.2) = N (q.1 * q.2 - p.1 * p.2) := rfl
      _ = N (q.1 * (q.2 - p.2) + (q.1 - p.1) * p.2) := by rw [hmul_sub]
      _ ≤ N (q.1 * (q.2 - p.2)) + N ((q.1 - p.1) * p.2) := N_add_le hN _ _
      _ ≤ N (q.2 - p.2) + N (q.1 - p.1) :=
        add_le_add (N_mul_le_right hN q.1 (q.2 - p.2)) (N_mul_le_left hN (q.1 - p.1) p.2)
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

/-- Any pseudo-rank function `N : R → ℝ` is 1-Lipschitz and hence uniformly continuous with respect
to its induced pseudometric uniformity. -/
theorem uniformContinuous_of_isPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) :
    @UniformContinuous R ℝ (pseudoMetricSpaceOfIsPseudoRankFunction hN).toUniformSpace
      inferInstance N := by
  let _ : PseudoMetricSpace R := pseudoMetricSpaceOfIsPseudoRankFunction hN
  refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {a b} hab ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_N_sub_le hN a b).trans_lt hab

/-- The kernel ideal `{x : R | N x = 0}` of a pseudo-rank function `N` on a unital ring `R`. -/
def kerIdealOfIsPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) : Ideal R where
  carrier := {x : R | N x = 0}
  zero_mem' := N_zero hN
  add_mem' {a b} ha hb := by
    change N a = 0 at ha
    change N b = 0 at hb
    change N (a + b) = 0
    have hle : N (a + b) ≤ 0 := by simpa only [ha, hb, add_zero] using N_add_le hN a b
    exact le_antisymm hle (N_nonneg hN (a + b))
  smul_mem' c {x} hx := by
    change N x = 0 at hx
    change N (c • x) = 0
    rw [smul_eq_mul]
    have hle : N (c * x) ≤ 0 := by simpa only [hx] using N_mul_le_right hN c x
    exact le_antisymm hle (N_nonneg hN (c * x))

/-- Membership characterization for `Ring.kerIdealOfIsPseudoRankFunction`. -/
@[simp, grind =]
theorem mem_kerIdealOfIsPseudoRankFunction_iff {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) {x : R} :
    x ∈ kerIdealOfIsPseudoRankFunction hN ↔ N x = 0 :=
  Iff.rfl

/-- Right multiplication closure of `Ring.kerIdealOfIsPseudoRankFunction`, showing it is a
two-sided ideal even when `R` is noncommutative. -/
theorem mul_mem_right_kerIdealOfIsPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) {x : R} (hx : x ∈ kerIdealOfIsPseudoRankFunction hN)
    (c : R) : x * c ∈ kerIdealOfIsPseudoRankFunction hN := by
  rw [mem_kerIdealOfIsPseudoRankFunction_iff] at hx ⊢
  have hle : N (x * c) ≤ 0 := by simpa only [hx] using N_mul_le_left hN x c
  exact le_antisymm hle (N_nonneg hN (x * c))

/-- The kernel ideal of a pseudo-rank function `N` is trivial (`⊥`) if and only if `N` is a rank
function. -/
theorem kerIdealOfIsPseudoRankFunction_eq_bot_iff {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) :
    kerIdealOfIsPseudoRankFunction hN = ⊥ ↔ IsRankFunction N := by
  rw [isRankFunction_iff, Submodule.eq_bot_iff]
  refine ⟨fun h ↦ ⟨hN, fun x hx ↦ lt_of_le_of_ne (N_nonneg hN x) fun h0 ↦ ?_⟩,
    fun ⟨_, hpos⟩ x hx ↦ ?_⟩
  · exact hx (h x ((mem_kerIdealOfIsPseudoRankFunction_iff hN).mpr h0.symm))
  · by_contra hne
    exact (hpos x hne).ne' ((mem_kerIdealOfIsPseudoRankFunction_iff hN).mp hx)

/-- **Goodearl Lemma 19.1 (Closedness of the kernel ideal)**: for any pseudo-rank function `N` on
a unital ring `R`, the kernel ideal `{x : R | N x = 0}` is closed in the pseudometric topology
induced by `N`. -/
theorem isClosed_kerIdealOfIsPseudoRankFunction {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) :
    @IsClosed R (pseudoMetricSpaceOfIsPseudoRankFunction hN).toUniformSpace.toTopologicalSpace
      (kerIdealOfIsPseudoRankFunction hN : Set R) := by
  let _ : PseudoMetricSpace R := pseudoMetricSpaceOfIsPseudoRankFunction hN
  change IsClosed (N ⁻¹' ({0} : Set ℝ))
  exact isClosed_singleton.preimage (uniformContinuous_of_isPseudoRankFunction hN).continuous

/-- The pseudometric topology induced by a pseudo-rank function `N` is Hausdorff (`T2Space`) if
and only if `N` is a rank function. -/
theorem t2Space_of_isPseudoRankFunction_iff {R : Type*} [Ring R] {N : R → ℝ}
    (hN : IsPseudoRankFunction N) :
    @T2Space R (pseudoMetricSpaceOfIsPseudoRankFunction hN).toUniformSpace.toTopologicalSpace ↔
      IsRankFunction N := by
  let _ : PseudoMetricSpace R := pseudoMetricSpaceOfIsPseudoRankFunction hN
  refine ⟨fun ht2 ↦ ⟨hN, fun x hx ↦ ?_⟩, fun hr ↦ ⟨fun {x y} hne ↦ ?_⟩⟩
  · by_contra hle
    have h0 : N x = 0 := le_antisymm (not_lt.mp hle) (N_nonneg hN x)
    have hdist0 : dist x 0 = 0 := by
      change N (x - 0) = 0
      simpa only [sub_zero] using h0
    have hmem : ∀ U : Set R, IsOpen U → x ∈ U → (0 : R) ∈ U := fun U hUo hxU ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
      exact hball (by simpa only [Metric.mem_ball, dist_comm, hdist0] using hε)
    obtain ⟨U, V, hUo, hVo, hxU, h0V, hdisj⟩ := t2_separation hx
    exact Set.disjoint_left.mp hdisj (hmem U hUo hxU) h0V
  · have hpos : 0 < dist x y := hr.pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (half_pos hpos),
      Metric.mem_ball_self (half_pos hpos), Metric.ball_disjoint_ball (add_halves (dist x y)).le⟩

end TopologicalRingAndKernel

/-! ### 4. Concrete Witnesses and Sharpness Obstructions -/

section Witnesses

/-- The canonical rank function on any division ring `K`, taking `0` to `0` and every nonzero
element to `1`. -/
noncomputable def divisionRingRank (K : Type*) [DivisionRing K] (x : K) : ℝ :=
  by classical exact if x = 0 then 0 else 1

/-- Definitional formula for `Ring.divisionRingRank`. -/
theorem divisionRingRank_def (K : Type*) [DivisionRing K] (x : K) :
    divisionRingRank K x = by classical exact if x = 0 then 0 else 1 :=
  rfl

/-- `Ring.divisionRingRank K` vanishes at `0`. -/
@[simp, grind =]
theorem divisionRingRank_zero (K : Type*) [DivisionRing K] : divisionRingRank K 0 = 0 := by
  classical simp [divisionRingRank_def]

/-- `Ring.divisionRingRank K` takes value `1` on every nonzero element. -/
@[simp, grind =]
theorem divisionRingRank_of_ne_zero (K : Type*) [DivisionRing K] {x : K} (hx : x ≠ 0) :
    divisionRingRank K x = 1 := by
  classical simp [divisionRingRank_def, hx]

/-- On every division ring `K`, `Ring.divisionRingRank K` is a rank function. -/
theorem isRankFunction_divisionRingRank (K : Type*) [DivisionRing K] :
    IsRankFunction (divisionRingRank K) := by
  classical
  refine ⟨⟨fun x ↦ ?_, ?_, fun x y ↦ ?_, fun e f he _ hef _ ↦ ?_, fun x y ↦ ?_⟩, fun x hx ↦ ?_⟩
  · by_cases hx : x = 0 <;> simp [hx]
  · simp
  · by_cases hxy : x * y = 0
    · simp only [hxy, divisionRingRank_zero]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    · have hx : x ≠ 0 := fun h ↦ hxy (by simp [h])
      have hy : y ≠ 0 := fun h ↦ hxy (by simp [h])
      simp [hxy, hx, hy]
  · have hcases : e = 0 ∨ f = 0 := by
      rcases eq_or_ne e 0 with rfl | he0
      · exact Or.inl rfl
      · have he_sub : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
        have he1 : e = 1 := sub_eq_zero.mp ((mul_eq_zero.mp he_sub).resolve_left he0)
        rw [he1, one_mul] at hef
        exact Or.inr hef
    rcases hcases with rfl | rfl <;> simp
  · by_cases hxy : x + y = 0
    · simp only [hxy, divisionRingRank_zero]
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_contra h
        push Not at h
        exact hxy (by rw [h.1, h.2, add_zero])
      rcases hne with hx | hy
      · rw [divisionRingRank_of_ne_zero K hxy, divisionRingRank_of_ne_zero K hx]
        by_cases hy0 : y = 0 <;> simp [hy0]
      · rw [divisionRingRank_of_ne_zero K hxy, divisionRingRank_of_ne_zero K hy]
        by_cases hx0 : x = 0 <;> simp [hx0]
  · rw [divisionRingRank_of_ne_zero K hx]
    norm_num

/-- On every division ring `K`, `Ring.divisionRingRank K` is a pseudo-rank function. -/
theorem isPseudoRankFunction_divisionRingRank (K : Type*) [DivisionRing K] :
    IsPseudoRankFunction (divisionRingRank K) :=
  (isRankFunction_divisionRingRank K).isPseudoRankFunction

/-- Specialization to `ℝ`: `Ring.divisionRingRank ℝ` is a rank function on `ℝ`. -/
theorem isRankFunction_realRank : IsRankFunction (divisionRingRank ℝ) :=
  isRankFunction_divisionRingRank ℝ

/-- Specialization to `ℝ`: `Ring.divisionRingRank ℝ` is a pseudo-rank function on `ℝ`. -/
theorem isPseudoRankFunction_realRank : IsPseudoRankFunction (divisionRingRank ℝ) :=
  isPseudoRankFunction_divisionRingRank ℝ

/-- Non-rank pseudo-rank witness on `ℝ × ℝ`, projecting onto the first factor before applying the
trivial rank function on `ℝ`. -/
noncomputable def realProdFstPseudoRank (p : ℝ × ℝ) : ℝ :=
  divisionRingRank ℝ p.1

/-- Definitional formula for `Ring.realProdFstPseudoRank`. -/
theorem realProdFstPseudoRank_def (p : ℝ × ℝ) :
    realProdFstPseudoRank p = divisionRingRank ℝ p.1 :=
  rfl

/-- Explicit piecewise formula for `Ring.realProdFstPseudoRank`. -/
@[simp, grind =]
theorem realProdFstPseudoRank_apply (p : ℝ × ℝ) :
    realProdFstPseudoRank p = by classical exact if p.1 = 0 then 0 else 1 :=
  rfl

/-- `Ring.realProdFstPseudoRank` is a pseudo-rank function on `ℝ × ℝ`. -/
theorem isPseudoRankFunction_realProdFstPseudoRank :
    IsPseudoRankFunction realProdFstPseudoRank :=
  isPseudoRankFunction_realRank.comp_ringHom (RingHom.fst ℝ ℝ)

/-- `Ring.realProdFstPseudoRank` is NOT a rank function on `ℝ × ℝ`, since `(0, 1) ≠ 0` yet
`realProdFstPseudoRank (0, 1) = 0`. -/
theorem not_isRankFunction_realProdFstPseudoRank :
    ¬ IsRankFunction realProdFstPseudoRank := by
  intro h
  have hne : ((0 : ℝ), (1 : ℝ)) ≠ 0 := by simp
  have hpos : 0 < realProdFstPseudoRank ((0 : ℝ), (1 : ℝ)) := h.pos_of_ne_zero hne
  have hzero : realProdFstPseudoRank ((0 : ℝ), (1 : ℝ)) = 0 := by simp
  linarith

/-- Sharpness witness on `ℝ`: the constant function `fun _ : ℝ ↦ (1 : ℝ)` satisfies axioms
(i)–(iii), subadditivity (v), and vacuously the orthogonal-involution variant of (iv)
(`e * e = 1`, `f * f = 1`, `e * f = 0`, `f * e = 0`), yet fails `N 0 = 0` and therefore is not a
pseudo-rank function. -/
theorem constOne_real_sharpness :
    (∀ x : ℝ, (fun _ : ℝ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1) ∧
    (fun _ : ℝ ↦ (1 : ℝ)) 1 = 1 ∧
    (∀ x y : ℝ, (fun _ : ℝ ↦ (1 : ℝ)) (x * y) ≤ (fun _ : ℝ ↦ (1 : ℝ)) x ∧
      (fun _ : ℝ ↦ (1 : ℝ)) (x * y) ≤ (fun _ : ℝ ↦ (1 : ℝ)) y) ∧
    (∀ e f : ℝ, e * e = 1 → f * f = 1 → e * f = 0 → f * e = 0 →
      (fun _ : ℝ ↦ (1 : ℝ)) (e + f) = (fun _ : ℝ ↦ (1 : ℝ)) e + (fun _ : ℝ ↦ (1 : ℝ)) f) ∧
    (∀ x y : ℝ, (fun _ : ℝ ↦ (1 : ℝ)) (x + y) ≤
      (fun _ : ℝ ↦ (1 : ℝ)) x + (fun _ : ℝ ↦ (1 : ℝ)) y) ∧
    (fun _ : ℝ ↦ (1 : ℝ)) 0 ≠ 0 ∧
    ¬ IsPseudoRankFunction (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    fun e f he hf hef _ ↦ False.elim ?_, fun _ _ ↦ by norm_num, one_ne_zero, fun h ↦ ?_⟩
  · have h0 : (1 : ℝ) = 0 := calc
      (1 : ℝ) = (e * e) * (f * f) := by rw [he, hf, one_mul]
      _ = e * (e * f) * f := by ring
      _ = 0 := by rw [hef, mul_zero, zero_mul]
    exact one_ne_zero h0
  · exact one_ne_zero (N_zero h)

/-- Sharpness witness on the non-regular commutative ring `ℤ`: sends `0 ↦ 0`, `±1 ↦ 1`, and every
integer with `|n| ≥ 2` to `1 / 3`. -/
noncomputable def intNonSubadditiveMap (n : ℤ) : ℝ :=
  if n = 0 then 0 else if n = 1 ∨ n = -1 then 1 else 1 / 3

/-- Definitional formula for `Ring.intNonSubadditiveMap`. -/
theorem intNonSubadditiveMap_def (n : ℤ) :
    intNonSubadditiveMap n = if n = 0 then 0 else if n = 1 ∨ n = -1 then 1 else 1 / 3 :=
  rfl

/-- Evaluation of `Ring.intNonSubadditiveMap` at `0`. -/
@[simp, grind =]
theorem intNonSubadditiveMap_zero : intNonSubadditiveMap 0 = 0 := by
  simp [intNonSubadditiveMap_def]

/-- Evaluation of `Ring.intNonSubadditiveMap` at `1`. -/
@[simp, grind =]
theorem intNonSubadditiveMap_one : intNonSubadditiveMap 1 = 1 := by
  simp [intNonSubadditiveMap_def]

/-- Evaluation of `Ring.intNonSubadditiveMap` at `-1`. -/
@[simp, grind =]
theorem intNonSubadditiveMap_neg_one : intNonSubadditiveMap (-1) = 1 := by
  simp [intNonSubadditiveMap_def]

/-- Evaluation of `Ring.intNonSubadditiveMap` away from `{-1, 0, 1}`. -/
theorem intNonSubadditiveMap_of_ne {n : ℤ} (h0 : n ≠ 0) (h1 : n ≠ 1) (hn1 : n ≠ -1) :
    intNonSubadditiveMap n = 1 / 3 := by
  simp [intNonSubadditiveMap_def, h0, h1, hn1]

/-- Sharpness of von Neumann regularity in
`Ring.isPseudoRankFunction_of_commRing_isVonNeumannRegular`: on `ℤ`, `Ring.intNonSubadditiveMap`
satisfies axioms (i)–(iv) yet fails subadditivity at `3 + (-2) = 1`, hence is not a pseudo-rank
function. -/
theorem intNonSubadditiveMap_sharpness :
    (∀ x : ℤ, intNonSubadditiveMap x ∈ Set.Icc (0 : ℝ) 1) ∧
    intNonSubadditiveMap 1 = 1 ∧
    (∀ x y : ℤ, intNonSubadditiveMap (x * y) ≤ intNonSubadditiveMap x ∧
      intNonSubadditiveMap (x * y) ≤ intNonSubadditiveMap y) ∧
    (∀ e f : ℤ, IsIdempotentElem e → IsIdempotentElem f → e * f = 0 → f * e = 0 →
      intNonSubadditiveMap (e + f) = intNonSubadditiveMap e + intNonSubadditiveMap f) ∧
    intNonSubadditiveMap 3 + intNonSubadditiveMap (-2) < intNonSubadditiveMap (3 + -2) ∧
    ¬ IsPseudoRankFunction intNonSubadditiveMap := by
  have hval_nonneg : ∀ x : ℤ, 0 ≤ intNonSubadditiveMap x := fun x ↦ by
    rw [intNonSubadditiveMap_def]; split_ifs <;> norm_num
  have hval_le_one : ∀ x : ℤ, intNonSubadditiveMap x ≤ 1 := fun x ↦ by
    rw [intNonSubadditiveMap_def]; split_ifs <;> norm_num
  have hge_third : ∀ {x : ℤ}, x ≠ 0 → 1 / 3 ≤ intNonSubadditiveMap x := fun {x} hx ↦ by
    rw [intNonSubadditiveMap_def]
    split_ifs with h0
    · exact False.elim (hx h0)
    · norm_num
    · norm_num
  have hmul : ∀ x y : ℤ, intNonSubadditiveMap (x * y) ≤ intNonSubadditiveMap x ∧
      intNonSubadditiveMap (x * y) ≤ intNonSubadditiveMap y := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hval_nonneg]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hval_nonneg]
    have hxy0 : x * y ≠ 0 := mul_ne_zero hx hy
    by_cases hxy1 : x * y = 1 ∨ x * y = -1
    · have hx1 : x = 1 ∨ x = -1 := by
        rcases hxy1 with h | h
        · exact Int.eq_one_or_neg_one_of_mul_eq_one h
        · have hneg : (-x) * y = 1 := by linear_combination -h
          rcases Int.eq_one_or_neg_one_of_mul_eq_one hneg with hx' | hx'
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
      have hy1 : y = 1 ∨ y = -1 := by
        rcases hxy1 with h | h
        · exact Int.eq_one_or_neg_one_of_mul_eq_one (by rw [mul_comm]; exact h)
        · have hneg : (-y) * x = 1 := by linear_combination -h
          rcases Int.eq_one_or_neg_one_of_mul_eq_one hneg with hy' | hy'
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
      have hx_val : intNonSubadditiveMap x = 1 := by
        rcases hx1 with rfl | rfl <;> simp
      have hy_val : intNonSubadditiveMap y = 1 := by
        rcases hy1 with rfl | rfl <;> simp
      rw [hx_val, hy_val]
      exact ⟨hval_le_one _, hval_le_one _⟩
    · push Not at hxy1
      rw [intNonSubadditiveMap_of_ne hxy0 hxy1.1 hxy1.2]
      exact ⟨hge_third hx, hge_third hy⟩
  have hfail : intNonSubadditiveMap 3 + intNonSubadditiveMap (-2) <
      intNonSubadditiveMap (3 + -2) := by
    have h1 : intNonSubadditiveMap (3 + -2) = 1 := by norm_num
    have h3 : intNonSubadditiveMap 3 = 1 / 3 := by
      apply intNonSubadditiveMap_of_ne <;> norm_num
    have hm2 : intNonSubadditiveMap (-2) = 1 / 3 := by
      apply intNonSubadditiveMap_of_ne <;> norm_num
    linarith
  refine ⟨fun x ↦ ⟨hval_nonneg x, hval_le_one x⟩, intNonSubadditiveMap_one, hmul,
    fun e f _ _ hef _ ↦ ?_, hfail, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp hef with rfl | rfl <;> simp
  · linarith [N_add_le h 3 (-2)]

end Witnesses

end Ring

section RingEquivIff

/-- Ring equivalences preserve and reflect pseudo-rank functions under composition. -/
theorem RingEquiv.isPseudoRankFunction_comp_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {N : S → ℝ} : Ring.IsPseudoRankFunction (N ∘ e) ↔ Ring.IsPseudoRankFunction N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_ringHom e.toRingHom⟩
  have heq : (N ∘ e) ∘ e.symm.toRingHom = N := by
    ext s; simp
  simpa only [heq] using h.comp_ringHom (φ := e.symm.toRingHom)

/-- Ring equivalences preserve and reflect rank functions under composition. -/
theorem RingEquiv.isRankFunction_comp_iff {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S)
    {N : S → ℝ} : Ring.IsRankFunction (N ∘ e) ↔ Ring.IsRankFunction N := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_ringHom_of_injective e.toRingHom e.injective⟩
  have heq : (N ∘ e) ∘ e.symm.toRingHom = N := by
    ext s; simp
  simpa only [heq] using h.comp_ringHom_of_injective e.symm.toRingHom e.symm.injective

end RingEquivIff
