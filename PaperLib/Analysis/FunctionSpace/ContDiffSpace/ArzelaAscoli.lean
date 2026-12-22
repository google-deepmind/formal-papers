module

public import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Basic

import PaperLib.Analysis.FunctionSpace.ContDiffSpace.Completeness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Arzelà--Ascoli Compactness, `C^{m,1}` Balls, and Infinite Dimensionality in `C^m(U, F)`

On a compact convex subset `U : Set E` of a finite-dimensional real normed space `E` with
`(interior U).Nonempty` and proper codomain `F`, this module establishes Arzelà--Ascoli
compactness in `PaperLib.ContDiffCompactMap m U F`: any closed, norm-bounded subset whose `m`-th
iterated Fréchet derivative is uniformly Lipschitz on `U` is compact
(`PaperLib.ContDiffCompactMap.isCompact_of_lipschitz`). In particular, the closed `C^{m,1}` ball
`PaperLib.ContDiffCompactMap.lipschitzBall m U F R L` is closed, convex, and compact.

Moreover, for `d ≥ 1` and `U : Set (EuclideanSpace ℝ (Fin d))` with `(interior U).Nonempty`,
multivariate monomials are linearly independent
(`PaperLib.ContDiffCompactMap.linearIndependent_monomial`), so the linear span of
`lipschitzBall m U ℝ R L` (`R > 0`, `L > 0`) is infinite-dimensional
(`PaperLib.ContDiffCompactMap.not_finite_span_lipschitzBall`), and likewise for any nontrivial `E`
and `F` (`PaperLib.ContDiffCompactMap.not_finite_span_lipschitzBall_of_nontrivial`). (For the
companion non-closedness / non-compactness counterexample of the `C^{m+1}` ball inside `C^m`, see
`PaperLib.Analysis.FunctionSpace.ContDiffSpace.Counterexample`.)

## Main definitions

* `PaperLib.ContDiffCompactMap.lipschitzBall`: the closed `C^{m,1}` ball of norm at most `R` and
  `m`-th derivative Lipschitz constant at most `L`.
* `PaperLib.ContDiffCompactMap.monomialMap`: the multivariate monomial `u ↦ ∏ j, u.1 j ^ α j` as
  an element of `PaperLib.ContDiffCompactMap m U ℝ`.

## Main results

* `PaperLib.ContDiffCompactMap.isCompact_of_lipschitz`,
  `PaperLib.ContDiffCompactMap.isCompact_of_isBounded_of_lipschitz`: Arzelà--Ascoli compactness in
  `PaperLib.ContDiffCompactMap m U F`.
* `PaperLib.ContDiffCompactMap.lipschitzBall_def`,
  `PaperLib.ContDiffCompactMap.mem_lipschitzBall_iff`,
  `PaperLib.ContDiffCompactMap.isClosed_lipschitzBall`,
  `PaperLib.ContDiffCompactMap.convex_lipschitzBall`,
  `PaperLib.ContDiffCompactMap.isCompact_lipschitzBall`: characterization, closedness, convexity,
  and compactness of the `C^{m,1}` ball.
* `PaperLib.ContDiffCompactMap.linearIndependent_monomial_on_nonempty_interior`,
  `PaperLib.ContDiffCompactMap.monomialMap_def`, `PaperLib.ContDiffCompactMap.monomialMap_apply`,
  `PaperLib.ContDiffCompactMap.linearIndependent_monomial`,
  `PaperLib.ContDiffCompactMap.not_finite_span_lipschitzBall`,
  `PaperLib.ContDiffCompactMap.not_finite_span_lipschitzBall_of_nontrivial`: linear independence of
  monomials and infinite dimensionality of `C^{m,1}` balls on domains with nonempty interior.

## References

* R. E. Megginson, *An Introduction to Banach Space Theory*, Springer, 1998,
  doi:10.1007/978-1-4612-0603-3.
* S. Lang, *Real and Functional Analysis*, Springer, 1993, doi:10.1007/978-1-4612-0897-6.
* J. B. Conway, *A Course in Functional Analysis*, Springer, 1985, doi:10.1007/978-1-4757-3828-5.
* H. Brézis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, doi:10.1007/978-0-387-70914-7.
* Jochen Schmid, Miltiadis Poursanidis, *Approximate solutions of convex semi-infinite
  optimization problems in finitely many iterations*, arXiv:2105.08417 (2021) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped BoundedContinuousFunction ContDiff

namespace PaperLib

namespace ContDiffCompactMap

section ArzelaAscoli

private lemma properSpace_continuousLinearMap {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [ProperSpace G] : ProperSpace (E →L[ℝ] G) := by
  let e : (E →L[ℝ] G) ≃L[ℝ] (Fin (Module.finrank ℝ E) → G) :=
    ((ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm).arrowCongr
      (ContinuousLinearEquiv.refl ℝ G)).trans (ContinuousLinearEquiv.piRing _)
  exact e.symm.antilipschitzWith.properSpace e.symm.continuous e.symm.surjective

private lemma properSpace_continuousMultilinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] (k : ℕ) : ProperSpace (E [×k]→L[ℝ] F) := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ E F
    exact e.symm.toContinuousLinearEquiv.antilipschitzWith.properSpace
      e.symm.continuous e.symm.surjective
  | succ k ih =>
    have : ProperSpace (E [×k]→L[ℝ] F) := ih
    have : ProperSpace (E →L[ℝ] (E [×k]→L[ℝ] F)) :=
      properSpace_continuousLinearMap (E := E) (G := E [×k]→L[ℝ] F)
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F
    exact e.symm.toContinuousLinearEquiv.antilipschitzWith.properSpace
      e.symm.continuous e.symm.surjective

private theorem norm_derivWithin_sub_le_of_lt {m k : ℕ} (hk : k < m)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompactSpace U] [hconv : Fact (Convex ℝ U)] [hint : Fact (m = 0 ∨ (interior U).Nonempty)]
    (f : ContDiffCompactMap m U F) (x y : U) :
    ‖f.derivWithin k x - f.derivWithin k y‖ ≤ ‖f‖ * dist x y := by
  have hm_ne : m ≠ 0 := Nat.ne_zero_of_lt hk
  have hU_uniq : UniqueDiffOn ℝ U := uniqueDiffOn_convex hconv.out (hint.out.resolve_left hm_ne)
  have hft : HasFTaylorSeriesUpToOn (m : WithTop ℕ∞) (Function.extend Subtype.val f 0)
      (ftaylorSeriesWithin ℝ (Function.extend Subtype.val f 0) U) U :=
    f.contDiffOn.ftaylorSeriesWithin hU_uniq
  have hderiv : ∀ (z : E) (hz : z ∈ U), HasFDerivWithinAt
      (fun w ↦ iteratedFDerivWithin ℝ k (Function.extend Subtype.val f 0) U w)
      ((f.derivWithin (k + 1) ⟨z, hz⟩).curryLeft) U z := fun z hz ↦
    hft.fderivWithin k (by exact_mod_cast hk) z hz
  have hbound : ∀ (z : E) (hz : z ∈ U), ‖(f.derivWithin (k + 1) ⟨z, hz⟩).curryLeft‖ ≤ ‖f‖ :=
    fun z hz ↦ by
      rw [ContinuousMultilinearMap.curryLeft_norm]
      exact f.norm_derivWithin_le hk ⟨z, hz⟩
  have hmvt := hconv.out.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound y.property
      x.property
  simpa only [derivWithin_def, Subtype.dist_eq, dist_eq_norm] using hmvt

/-- **Arzelà--Ascoli compactness in `C^m(U, F)`.** On a compact convex domain `U : Set E` with
nonempty interior (when `m ≥ 1`), where `E` is finite-dimensional and `F` is proper, any closed,
norm-bounded subset `S : Set (ContDiffCompactMap m U F)` whose `m`-th iterated derivative is
uniformly Lipschitz on `U` is compact. -/
theorem isCompact_of_lipschitz {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [CompactSpace U] [Fact (Convex ℝ U)]
    [Fact (m = 0 ∨ (interior U).Nonempty)]
    {S : Set (ContDiffCompactMap m U F)} (hclosed : IsClosed S)
    (hbdd : ∃ R : ℝ, ∀ f ∈ S, ‖f‖ ≤ R)
    (hlip : ∃ L : ℝ, ∀ f ∈ S, ∀ x y : U,
      ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y) :
    IsCompact S := by
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨L, hL⟩ := hlip
  let D (k : Fin (m + 1)) (f : ContDiffCompactMap m U F) : U →ᵇ (E [×k.val]→L[ℝ] F) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun u ↦ f.derivWithin k.val u, f.continuous_derivWithin (Nat.lt_succ_iff.mp k.isLt)⟩
  let K : ℝ := max (max L R) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hLK : L ≤ K := (le_max_left L R).trans (le_max_left _ _)
  have hRK : R ≤ K := (le_max_right L R).trans (le_max_left _ _)
  have hcomp_k : ∀ k : Fin (m + 1), IsCompact (closure (D k '' S)) := fun k ↦ by
    have hprop := properSpace_continuousMultilinearMap (E := E) (F := F) k.val
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall (0 : E [×k.val]→L[ℝ] F) R)
      (@isCompact_closedBall _ _ hprop _ _) (D k '' S) ?_ ?_
    · rintro _ x ⟨f, hfS, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (f.norm_derivWithin_le (Nat.lt_succ_iff.mp k.isLt) x).trans (hR f hfS)
    · have hKcont : Continuous (fun t : ℝ ↦ K * t) := continuous_const.mul continuous_id
      refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ K * t)
        (by simpa only [mul_zero] using hKcont.tendsto 0) _ fun x y ↦ ?_
      rintro ⟨_, f, hfS, rfl⟩
      simp only [dist_eq_norm, D, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk]
      rcases (Nat.lt_succ_iff.mp k.isLt).eq_or_lt with hkm | hkm
      · rw [hkm]
        exact (hL f hfS x y).trans (mul_le_mul_of_nonneg_right hLK dist_nonneg)
      · exact (norm_derivWithin_sub_le_of_lt hkm f x y).trans
          (mul_le_mul_of_nonneg_right ((hR f hfS).trans hRK) dist_nonneg)
  let Φ (f : ContDiffCompactMap m U F) : ∀ k : Fin (m + 1), (U →ᵇ (E [×k.val]→L[ℝ] F)) :=
    fun k ↦ D k f
  have hprod_comp : IsCompact (Set.pi Set.univ fun k : Fin (m + 1) ↦ closure (D k '' S)) :=
    isCompact_univ_pi hcomp_k
  have hΦ_tb : TotallyBounded (Φ '' S) := by
    refine hprod_comp.totallyBounded.subset ?_
    rintro _ ⟨f, hfS, rfl⟩ k _
    exact subset_closure ⟨f, hfS, rfl⟩
  have hS_tb : TotallyBounded S := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * ((m + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    obtain ⟨T, hTsub, hTfin, hTcov⟩ := Metric.finite_approx_of_totallyBounded hΦ_tb δ hδ
    classical
    let pick (t : ∀ k : Fin (m + 1), (U →ᵇ (E [×k.val]→L[ℝ] F))) : ContDiffCompactMap m U F :=
      if h : ∃ f ∈ S, Φ f = t then h.choose else 0
    refine ⟨pick '' T, hTfin.image pick, ?_⟩
    intro f hfS
    obtain ⟨t, htT, ht⟩ := Set.mem_iUnion₂.mp (hTcov (Set.mem_image_of_mem Φ hfS))
    have hex : ∃ g ∈ S, Φ g = t := hTsub htT
    have hΦpick : Φ (pick t) = t := by simpa [pick, hex] using hex.choose_spec.2
    refine Set.mem_iUnion₂.mpr ⟨pick t, Set.mem_image_of_mem pick htT, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hdist_k : ∀ k : Fin (m + 1), dist (D k f) (D k (pick t)) < δ := fun k ↦ by
      have hlt : dist (Φ f) t < δ := Metric.mem_ball.mp ht
      rw [← hΦpick] at hlt
      exact (dist_le_pi_dist (Φ f) (Φ (pick t)) k).trans_lt hlt
    have hbound : ‖f - pick t‖ ≤ ∑ k ∈ Finset.range (m + 1), δ := by
      refine norm_le_sum_bound (f - pick t) (fun _ _ ↦ hδ.le) fun k hk u ↦ ?_
      rw [derivWithin_sub hk]
      let k' : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
      have hpt : ‖f.derivWithin k u - (pick t).derivWithin k u‖ ≤
          dist (D k' f) (D k' (pick t)) := by
        simpa only [dist_eq_norm, _root_.sub_apply, D,
          BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using
          (D k' f - D k' (pick t)).norm_coe_le_norm u
      exact hpt.trans (hdist_k k').le
    have hsum : (∑ _k ∈ Finset.range (m + 1), δ) = ε / 2 := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, δ]
      field_simp
    linarith [hbound.trans_eq hsum]
  exact isCompact_iff_totallyBounded_isComplete.mpr ⟨hS_tb, hclosed.isComplete⟩

/-- Boundedness-hypothesis variant of `PaperLib.ContDiffCompactMap.isCompact_of_lipschitz`. -/
theorem isCompact_of_isBounded_of_lipschitz {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {U : Set E} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [ProperSpace F] [CompactSpace U] [Fact (Convex ℝ U)]
    [Fact (m = 0 ∨ (interior U).Nonempty)]
    {S : Set (ContDiffCompactMap m U F)} (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S)
    (hlip : ∃ L : ℝ, ∀ f ∈ S, ∀ x y : U,
      ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y) :
    IsCompact S :=
  isCompact_of_lipschitz hclosed (Metric.isBounded_iff_subset_closedBall 0 |>.mp hbdd |>
    fun ⟨R, hR⟩ ↦ ⟨R, fun f hf ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hf⟩)
    hlip

/-- The closed `C^{m,1}` ball of norm at most `R` and `m`-th derivative Lipschitz constant at most
`L` inside `ContDiffCompactMap m U F`. -/
@[expose] def lipschitzBall (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (R L : ℝ) :
    Set (ContDiffCompactMap m U F) :=
  {f | ‖f‖ ≤ R ∧ ∀ x y : U, ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y}

/-- Definitional expansion of `PaperLib.ContDiffCompactMap.lipschitzBall`. -/
theorem lipschitzBall_def (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (R L : ℝ) :
    lipschitzBall m U F R L =
      {f | ‖f‖ ≤ R ∧ ∀ x y : U, ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y} :=
  rfl

/-- Membership characterization for `PaperLib.ContDiffCompactMap.lipschitzBall`. -/
@[grind =]
theorem mem_lipschitzBall_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {R L : ℝ}
    {f : ContDiffCompactMap m U F} :
    f ∈ lipschitzBall m U F R L ↔
      ‖f‖ ≤ R ∧ ∀ x y : U, ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y :=
  Iff.rfl

/-- `lipschitzBall m U F R L` is closed in `ContDiffCompactMap m U F`. -/
theorem isClosed_lipschitzBall (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (R L : ℝ) :
    IsClosed (lipschitzBall m U F R L) := by
  have h1 : IsClosed {f : ContDiffCompactMap m U F | ‖f‖ ≤ R} :=
    isClosed_le continuous_norm continuous_const
  have h2 : IsClosed {f : ContDiffCompactMap m U F |
      ∀ x y : U, ‖f.derivWithin m x - f.derivWithin m y‖ ≤ L * dist x y} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le ?_ continuous_const
    have hx : Continuous (fun f : ContDiffCompactMap m U F ↦ f.derivWithin m x) :=
      (continuous_derivWithin_prod (le_refl m)).comp (continuous_id.prodMk continuous_const)
    have hy : Continuous (fun f : ContDiffCompactMap m U F ↦ f.derivWithin m y) :=
      (continuous_derivWithin_prod (le_refl m)).comp (continuous_id.prodMk continuous_const)
    exact (hx.sub hy).norm
  exact h1.inter h2

/-- `lipschitzBall m U F R L` is convex in `ContDiffCompactMap m U F`. -/
theorem convex_lipschitzBall (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompactSpace U] [Fact (m = 0 ∨ UniqueDiffOn ℝ U)] (R L : ℝ) :
    Convex ℝ (lipschitzBall m U F R L) := by
  intro f hf g hg a b ha hb hab
  refine ⟨?_, fun x y ↦ ?_⟩
  · calc ‖a • f + b • g‖
        ≤ ‖a • f‖ + ‖b • g‖ := norm_add_le _ _
      _ = a * ‖f‖ + b * ‖g‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R + b * R := add_le_add (mul_le_mul_of_nonneg_left hf.1 ha)
          (mul_le_mul_of_nonneg_left hg.1 hb)
      _ = R := by rw [← add_mul, hab, one_mul]
  · rw [derivWithin_add le_rfl, derivWithin_add le_rfl, derivWithin_smul le_rfl,
      derivWithin_smul le_rfl, derivWithin_smul le_rfl, derivWithin_smul le_rfl]
    have heq : (a • f.derivWithin m x + b • g.derivWithin m x) -
          (a • f.derivWithin m y + b • g.derivWithin m y) =
        a • (f.derivWithin m x - f.derivWithin m y) +
          b • (g.derivWithin m x - g.derivWithin m y) := by
      simp only [smul_sub]; abel
    rw [heq]
    calc ‖a • (f.derivWithin m x - f.derivWithin m y) +
            b • (g.derivWithin m x - g.derivWithin m y)‖
        ≤ ‖a • (f.derivWithin m x - f.derivWithin m y)‖ +
            ‖b • (g.derivWithin m x - g.derivWithin m y)‖ := norm_add_le _ _
      _ = a * ‖f.derivWithin m x - f.derivWithin m y‖ +
            b * ‖g.derivWithin m x - g.derivWithin m y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (L * dist x y) + b * (L * dist x y) :=
          add_le_add (mul_le_mul_of_nonneg_left (hf.2 x y) ha)
            (mul_le_mul_of_nonneg_left (hg.2 x y) hb)
      _ = L * dist x y := by rw [← add_mul, hab, one_mul]

/-- `lipschitzBall m U F R L` is compact on compact convex domains `U` when `E` is
finite-dimensional and `F` is proper. -/
theorem isCompact_lipschitzBall (m : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [CompactSpace U] [Fact (Convex ℝ U)]
    [Fact (m = 0 ∨ (interior U).Nonempty)] (R L : ℝ) :
    IsCompact (lipschitzBall m U F R L) :=
  isCompact_of_lipschitz (isClosed_lipschitzBall m U F R L) ⟨R, fun _ hf ↦ hf.1⟩
    ⟨L, fun _ hf ↦ hf.2⟩

end ArzelaAscoli

section InfiniteDimensional

private lemma finsupp_monomial_sum_eq_zero_of_box :
    ∀ (d : ℕ) (I : Fin d → Set ℝ), (∀ j, (I j).Infinite) →
      ∀ (c : (Fin d → ℕ) →₀ ℝ),
        (∀ x : Fin d → ℝ, (∀ j, x j ∈ I j) → c.sum (fun α a ↦ a * ∏ j, x j ^ α j) = 0) →
        c = 0 := by
  intro d
  induction d with
  | zero =>
    intro I _ c hc
    refine Finsupp.ext fun α ↦ ?_
    have hα : α = 0 := Subsingleton.elim α 0
    subst hα
    have h0 := hc (fun j ↦ Fin.elim0 j) (fun j ↦ Fin.elim0 j)
    rw [Finsupp.sum_eq_single (0 : Fin 0 → ℕ)] at h0
    · simpa using h0
    · intro β _ hβ
      exact absurd (Subsingleton.elim β 0) hβ
    · intro _; simp
  | succ d ih =>
    intro I hI c hc
    have hslice : ∀ y : Fin d → ℝ, (∀ j, y j ∈ I j.succ) →
        ∀ k : ℕ, ∑ α ∈ c.support with α 0 = k, c α * ∏ j : Fin d, y j ^ α j.succ = 0 := by
      intro y hy k
      let P : Polynomial ℝ :=
        ∑ α ∈ c.support, Polynomial.C (c α * ∏ j : Fin d, y j ^ α j.succ) * Polynomial.X ^ (α 0)
      have hPeval : ∀ t ∈ I 0, P.eval t = 0 := fun t ht ↦ by
        dsimp only [P]
        rw [Polynomial.eval_finsetSum]
        have heq := hc (Fin.cons t y) (Fin.cases ht hy)
        rw [Finsupp.sum] at heq
        rw [← heq]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        ring
      have hP0 : P = 0 := by
        by_contra hP
        obtain ⟨t, htI, htR⟩ := (hI 0).exists_notMem_finset P.roots.toFinset
        exact htR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hPeval t htI)))
      have hcoeff : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
      rw [show P = ∑ α ∈ c.support,
          Polynomial.C (c α * ∏ j : Fin d, y j ^ α j.succ) * Polynomial.X ^ (α 0) from rfl,
        Polynomial.finsetSum_coeff] at hcoeff
      simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_filter]
      trans ∑ α ∈ c.support, if k = α 0 then c α * ∏ j : Fin d, y j ^ α j.succ else 0
      · refine Finset.sum_congr rfl fun α _ ↦ ?_
        by_cases hα : α 0 = k
        · simp only [hα, ↓reduceIte]
        · simp only [hα, Ne.symm hα, ↓reduceIte]
      · exact hcoeff
    have hcoeff_zero : ∀ k : ℕ, ∀ β : Fin d → ℕ, c (Fin.cons k β) = 0 := fun k ↦ by
      classical
      let c_k : (Fin d → ℕ) →₀ ℝ :=
        Finsupp.onFinset (c.support.image Fin.tail) (fun β ↦ c (Fin.cons k β))
          fun β hβ ↦ Finset.mem_image.mpr ⟨Fin.cons k β, Finsupp.mem_support_iff.mpr hβ, rfl⟩
      have hck_sum : ∀ y : Fin d → ℝ, (∀ j, y j ∈ I j.succ) →
          c_k.sum (fun β a ↦ a * ∏ j, y j ^ β j) = 0 := fun y hy ↦ by
        rw [Finsupp.sum]
        have hsub : c_k.support ⊆ (c.support.filter (fun α ↦ α 0 = k)).image Fin.tail := by
          intro β hβ
          have hne : c (Fin.cons k β) ≠ 0 := by simpa [c_k] using hβ
          exact Finset.mem_image.mpr ⟨Fin.cons k β,
            Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩, rfl⟩
        rw [Finset.sum_subset hsub (fun β _ hnot ↦ by
          have : c_k β = 0 := Finsupp.notMem_support_iff.mp hnot
          simp [this])]
        rw [Finset.sum_image]
        · rw [← hslice y hy k]
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have ha0 : Fin.cons k (Fin.tail α) = α := by
            rw [← (Finset.mem_filter.mp hα).2, Fin.cons_self_tail]
          simp only [c_k, Finsupp.onFinset_apply, ha0]
          rfl
        · intro α₁ hα₁ α₂ hα₂ htail
          have h1 := (Finset.mem_filter.mp hα₁).2
          have h2 := (Finset.mem_filter.mp hα₂).2
          rw [← Fin.cons_self_tail α₁, ← Fin.cons_self_tail α₂, h1, h2, htail]
      have hck0 := ih (fun j ↦ I j.succ) (fun j ↦ hI j.succ) c_k hck_sum
      intro β
      simpa [c_k] using DFunLike.congr_fun hck0 β
    refine Finsupp.ext fun α ↦ ?_
    simpa [Fin.cons_self_tail] using hcoeff_zero (α 0) (Fin.tail α)

private lemma exists_box_subset_of_nonempty_interior {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : (interior U).Nonempty) :
    ∃ (I : Fin d → Set ℝ), (∀ j, (I j).Infinite) ∧
      ∀ x : Fin d → ℝ, (∀ j, x j ∈ I j) → WithLp.toLp 2 x ∈ U := by
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let δ : ℝ := r / ((d : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨fun j ↦ Set.Ioo (x₀ j - δ) (x₀ j + δ), fun j ↦ Set.Ioo_infinite (by linarith),
    fun x hx ↦ interior_subset (hball ?_)⟩
  rw [Metric.mem_ball, EuclideanSpace.dist_eq]
  refine Real.sqrt_lt' hr |>.mpr ?_
  have hle : ∑ j : Fin d, dist (WithLp.toLp 2 x j) (x₀ j) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc ∑ j : Fin d, dist (WithLp.toLp 2 x j) (x₀ j) ^ 2
        ≤ ∑ _j : Fin d, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have hxj : |x j - x₀ j| < δ := abs_sub_lt_iff.mpr ⟨by linarith [(hx j).2],
            by linarith [(hx j).1]⟩
          rw [Real.dist_eq]
          exact pow_le_pow_left₀ (abs_nonneg _) hxj.le 2
      _ = (d : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hd_lt : (d : ℝ) * δ ^ 2 < r ^ 2 := by
    have hd1 : (d : ℝ) < ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc (d : ℝ) * δ ^ 2
        < ((d : ℝ) + 1) ^ 2 * (r / ((d : ℝ) + 1)) ^ 2 :=
          mul_lt_mul_of_pos_right hd1 (pow_pos hδ 2)
      _ = r ^ 2 := by field_simp
  exact hle.trans_lt hd_lt

/-- On any domain `U : Set (EuclideanSpace ℝ (Fin d))` with nonempty interior, the multivariate
monomials `u ↦ ∏ j, u.1 j ^ α j` (`α : Fin d → ℕ`) are `ℝ`-linearly independent in `U → ℝ`. -/
theorem linearIndependent_monomial_on_nonempty_interior {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : (interior U).Nonempty) :
    LinearIndependent ℝ (fun (α : Fin d → ℕ) (u : U) ↦ ∏ j : Fin d, (u.val j) ^ (α j)) := by
  rw [linearIndependent_iff]
  intro c hc
  obtain ⟨I, hI_inf, hI_box⟩ := exists_box_subset_of_nonempty_interior hU
  refine finsupp_monomial_sum_eq_zero_of_box d I hI_inf c fun x hx ↦ ?_
  have hmem : WithLp.toLp 2 x ∈ U := hI_box x hx
  have hzero := congrFun hc ⟨WithLp.toLp 2 x, hmem⟩
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply] using hzero

/-- The monomial `u ↦ ∏ j, u.1 j ^ α j` as an element of `ContDiffCompactMap m U ℝ`. -/
@[expose] def monomialMap (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℕ) :
    ContDiffCompactMap m U ℝ :=
  mkOfContDiff m U (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j))
    (contDiff_prod (t := Finset.univ) fun j _ ↦
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) j).contDiff).pow (α j))

/-- Definitional expansion of `PaperLib.ContDiffCompactMap.monomialMap`. -/
theorem monomialMap_def (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (α : Fin d → ℕ) :
    monomialMap m U α =
      mkOfContDiff m U (g := fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, (x j) ^ (α j))
        (contDiff_prod (t := Finset.univ) fun j _ ↦
          ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) (𝕜 := ℝ) j).contDiff).pow (α j)) :=
  rfl

@[simp, grind =]
theorem monomialMap_apply (m : ℕ) {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (α : Fin d → ℕ) (u : U) :
    monomialMap m U α u = ∏ j : Fin d, (u.val j) ^ (α j) :=
  rfl

/-- Multivariate monomials `monomialMap m U α` are `ℝ`-linearly independent in
`ContDiffCompactMap m U ℝ` whenever `(interior U).Nonempty`. -/
theorem linearIndependent_monomial (m : ℕ) {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : (interior U).Nonempty) :
    LinearIndependent ℝ (monomialMap m U) := by
  let coeLM : ContDiffCompactMap m U ℝ →ₗ[ℝ] (U → ℝ) :=
    { toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact (linearIndependent_monomial_on_nonempty_interior hU).of_comp coeLM

private lemma not_finite_span_lipschitzBall_of_linearIndependent {m : ℕ} {ι : Type*} [Infinite ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompactSpace U] [Fact (Convex ℝ U)] [hint : Fact (interior U).Nonempty]
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (gSucc : ι → ContDiffCompactMap (m + 1) U F)
    (hg_li : LinearIndependent ℝ fun i ↦ ofLe (Nat.le_succ m) (gSucc i)) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (lipschitzBall m U F R L)) := by
  intro hfin
  let M (i : ι) : ℝ := ‖gSucc i‖ + 1
  have hM_pos (i : ι) : 0 < M i := by positivity
  let s (i : ι) : ℝˣ :=
    Units.mk0 (min R L / M i) (div_ne_zero (lt_min hR hL).ne' (hM_pos i).ne')
  let q (i : ι) : ContDiffCompactMap m U F := (s i : ℝ) • ofLe (Nat.le_succ m) (gSucc i)
  have hq_mem (i : ι) : q i ∈ lipschitzBall m U F R L := by
    have hs_pos : 0 ≤ (s i : ℝ) := by
      simp only [s, Units.val_mk0]
      exact div_nonneg (le_min hR.le hL.le) (hM_pos i).le
    have hnorm_m : ‖ofLe (Nat.le_succ m) (gSucc i)‖ ≤ M i := by
      have hle : ‖ofLeCLM (U := U) (F := F) (Nat.le_succ m) (gSucc i)‖ ≤ ‖gSucc i‖ := by
        simpa [one_mul] using (ofLeCLM (U := U) (F := F) (Nat.le_succ m)).le_of_opNorm_le
          (norm_ofLeCLM_le_one (Nat.le_succ m)) (gSucc i)
      exact hle.trans (by linarith)
    have hlip_m : ∀ x y : U,
        ‖(ofLe (Nat.le_succ m) (gSucc i)).derivWithin m x -
            (ofLe (Nat.le_succ m) (gSucc i)).derivWithin m y‖ ≤ M i * dist x y := fun x y ↦ by
      rw [derivWithin_ofLe, derivWithin_ofLe]
      exact (norm_derivWithin_sub_le_of_lt (Nat.lt_succ_self m) (gSucc i) x y).trans
        (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (gSucc i)]) dist_nonneg)
    refine ⟨?_, fun x y ↦ ?_⟩
    · calc ‖q i‖ = (s i : ℝ) * ‖ofLe (Nat.le_succ m) (gSucc i)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos]
        _ ≤ (min R L / M i) * M i := mul_le_mul_of_nonneg_left hnorm_m hs_pos
        _ = min R L := div_mul_cancel₀ _ (hM_pos i).ne'
        _ ≤ R := min_le_left R L
    · rw [derivWithin_smul le_rfl, derivWithin_smul le_rfl, ← smul_sub, norm_smul,
        Real.norm_of_nonneg hs_pos]
      calc (s i : ℝ) * ‖(ofLe (Nat.le_succ m) (gSucc i)).derivWithin m x -
              (ofLe (Nat.le_succ m) (gSucc i)).derivWithin m y‖
          ≤ (min R L / M i) * (M i * dist x y) := mul_le_mul_of_nonneg_left (hlip_m x y) hs_pos
        _ = min R L * dist x y := by field_simp [(hM_pos i).ne']
        _ ≤ L * dist x y := mul_le_mul_of_nonneg_right (min_le_right R L) dist_nonneg
  let Ssub := Submodule.span ℝ (lipschitzBall m U F R L)
  let qSub (i : ι) : Ssub := ⟨q i, Submodule.subset_span (hq_mem i)⟩
  have hqSub_li : LinearIndependent ℝ qSub := (hg_li.units_smul s).of_comp Ssub.subtype
  have : Finite ι := hqSub_li.finite
  exact not_finite ι

/-- **Infinite dimensionality on Euclidean sets with nonempty interior.** For `d ≥ 1` and compact
convex `U : Set (EuclideanSpace ℝ (Fin d))` with nonempty interior, the linear span of
`lipschitzBall m U ℝ R L` (`R > 0`, `L > 0`) is infinite-dimensional. -/
theorem not_finite_span_lipschitzBall (m : ℕ) {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace U] [Fact (Convex ℝ U)]
    [hint : Fact (interior U).Nonempty] {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (lipschitzBall m U ℝ R L)) := by
  have hd_ne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Infinite (Fin d → ℕ) :=
    Infinite.of_injective (fun n _ ↦ n) fun _ _ h ↦ congrFun h (Classical.arbitrary _)
  exact not_finite_span_lipschitzBall_of_linearIndependent hR hL (monomialMap (m + 1) U)
    (linearIndependent_monomial m hint.out)

/-- **Infinite dimensionality for general nontrivial spaces.** For nontrivial normed spaces `E` and
`F` and compact convex `U : Set E` with nonempty interior, the linear span of
`lipschitzBall m U F R L` (`R > 0`, `L > 0`) is infinite-dimensional. -/
theorem not_finite_span_lipschitzBall_of_nontrivial (m : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {U : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]
    [CompactSpace U] [Fact (Convex ℝ U)] [hint : Fact (interior U).Nonempty]
    {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    ¬ Module.Finite ℝ (Submodule.span ℝ (lipschitzBall m U F R L)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, -, hφv⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  obtain ⟨x₀, hx₀⟩ := hint.out
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hI : Set.Infinite (φ '' U) := by
    let δ : ℝ := r / 2
    have hδ : 0 < δ := half_pos hr
    refine (Set.Ioo_infinite (show φ x₀ - δ < φ x₀ + δ by linarith)).mono ?_
    rintro t ⟨ht1, ht2⟩
    refine ⟨x₀ + ((t - φ x₀) / ‖v‖) • v, interior_subset (hball ?_), ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_div, abs_of_pos (norm_pos_iff.mpr hv), div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne']
      have hlt : |t - φ x₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      dsimp only [δ] at hlt
      linarith
    · simp only [map_add, map_smul, smul_eq_mul, hφv, RCLike.ofReal_real_eq_id, id_eq]
      field_simp [(norm_pos_iff.mpr hv).ne']
      ring
  let gSucc (k : ℕ) : ContDiffCompactMap (m + 1) U F :=
    mkOfContDiff (m + 1) U (g := fun x ↦ (φ x) ^ k • w) ((φ.contDiff.pow k).smul_const w)
  have hg_li : LinearIndependent ℝ fun k ↦ ofLe (Nat.le_succ m) (gSucc k) := by
    rw [linearIndependent_iff]
    intro c hc
    have hsum_eval : ∀ y ∈ φ '' U, c.sum (fun k a ↦ a * y ^ k) = 0 := by
      rintro y ⟨x, hxU, rfl⟩
      have hzero := DFunLike.congr_fun hc ⟨x, hxU⟩
      rw [Finsupp.linearCombination_apply, Finsupp.sum, zero_apply] at hzero
      have hsum_apply : ∀ (s : Finset ℕ) (f : ℕ → ContDiffCompactMap m U F) (u : U),
          (∑ k ∈ s, f k) u = ∑ k ∈ s, f k u := fun s f u ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s has ih => simp [Finset.sum_insert has, ih]
      rw [hsum_apply] at hzero
      have hsmul : ∑ k ∈ c.support, c k • (φ x ^ k • w) = 0 := by
        simpa [gSucc] using hzero
      have hfactor : ∑ k ∈ c.support, c k • (φ x ^ k • w) =
          (∑ k ∈ c.support, c k * φ x ^ k) • w := by
        simp only [smul_smul, Finset.sum_smul]
      rw [hfactor, smul_eq_zero] at hsmul
      exact hsmul.resolve_right hw
    let P : Polynomial ℝ := c.sum fun k a ↦ Polynomial.C a * Polynomial.X ^ k
    have hP0 : P = 0 := by
      by_contra hP
      obtain ⟨y, hyI, hyR⟩ := hI.exists_notMem_finset P.roots.toFinset
      refine hyR (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr ?_))
      rw [Polynomial.IsRoot.def]
      dsimp only [P]
      rw [Finsupp.sum, Polynomial.eval_finsetSum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact hsum_eval y hyI
    refine Finsupp.ext fun k ↦ ?_
    have hcoeff : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
    dsimp only [P] at hcoeff
    rw [Finsupp.sum, Polynomial.finsetSum_coeff] at hcoeff
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff
    simpa using hcoeff
  exact not_finite_span_lipschitzBall_of_linearIndependent hR hL gSucc hg_li

end InfiniteDimensional

end ContDiffCompactMap

end PaperLib
